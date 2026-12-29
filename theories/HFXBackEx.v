(** * HF-X-IX, HFX87 to HFX89 (file HFXBackEx): one client, and HTTP/2 or
      HTTP/3 upstream

    The client asks for /a on stream 1 and for /b on stream 3 of an HTTP/2
    connection.  The intermediary sends both on one connection upstream,
    takes a response from each of the two streams there, and gives one of
    them on the client's stream 1.  What is spoken upstream, how much of the
    responses had been read, and what became of the streams there
    afterwards, are parameters ([Upstream]).

    - [any_run]: whichever response it gives, that is an execution;
      [any_made]: the first was made for the request on stream 1, the second
      for the one on stream 3; [any_wires]: the connections are the same,
      event for event.  So the execution allows the wrong response, and only
      its records tell;
    - [h2_whole], [h3_whole]: HTTP/2 and HTTP/3 upstream, with responses
      read to their ends, on HTTP/3 one of them after an interim response;
    - [h2_reset]: HTTP/2 upstream, with the responses taken in the middle;
      the server then resets the stream and sends GOAWAY, and the client
      still gets a response, to its end;
    - [client_gone]: the other way around: the client resets its stream, and
      the response goes on upstream to its end;
    - [unasked]: on HTTP/3 a response may be shown on a stream on which the
      intermediary has sent nothing;
    - [misplaced]: and at an octet where the server began none, if the
      intermediary cuts the stream into other frames than the server. *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFXProxy HFXPairEx HFXBack HFH2Control HFXH2Unit HFXH2Ends HFXH2Wire HFXH2Msg HFXH2Front HFXH2Ex HFXH2PairEx HFXBackH2.
From FvHttp Require HFH2Frames HFH2Message.
From FvHttp Require Import HFH3ControlWire HFH3Control HFH3Transport HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode.
From FvHttp Require HFXH3Free HFXBackH3.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".

Local Abbreviation F := (h2_front lim top).

(** ** Paths of the connections, computed *)
Lemma drive_goes : forall acts w es w', drive w acts = Some (es, w') -> Goes (h2_back lim top) w es w'.
Proof.
  induction acts as [|a acts IH]; intros w es w' D; cbn [drive] in D; [injection D as <- <-; constructor|].
  destruct (drive1 w a) as [[e w1]|] eqn:E; [|discriminate D]. destruct (drive w1 acts) as [[es1 w2]|] eqn:D1; [|discriminate D]. injection D as <- <-.
  exact (Go_step (h2_back lim top) _ _ _ _ _ (drive1_step _ _ _ _ E) (IH _ _ _ D1)).
Qed.
Lemma xgo_goes : forall l s s', HFXH3Free.xgo s l = Some s' -> Goes HFXBackH3.h3_back s l s'.
Proof.
  induction l as [|e l IH]; intros s s' G; cbn in G; [injection G as <-; constructor|]. destruct (HFXH3Free.xok s e) eqn:K; [|discriminate G].
  exact (Go_step HFXBackH3.h3_back _ _ _ _ _ (HFXH3Free.xok_step _ _ K) (IH _ _ G)).
Qed.
Lemma acts_down_b B (G : plan F B) : forall acts t tt w l u es w', BRun G hst0 t (mkBst (F := F) (Hst tt w l) u) -> drive w acts = Some (es, w') -> (forall i, Follows (for_ i l) (said_events i (tt ++ es))) ->
  BRun G hst0 (t ++ map (fun e => @BDown F B (HConn e)) es) (mkBst (F := F) (Hst (tt ++ es) w' l) u).
Proof.
  induction acts as [|a acts IH]; intros t tt w l u es w' R D Fo; cbn [drive] in D; [injection D as <- <-; cbn [map]; rewrite !app_nil_r; exact R|].
  destruct (drive1 w a) as [[e w1]|] eqn:E; [|discriminate D]. destruct (drive w1 acts) as [[es1 w2]|] eqn:D1; [|discriminate D]. injection D as <- <-.
  cbn [map]. change (t ++ @BDown F B (HConn e) :: map (fun e => @BDown F B (HConn e)) es1) with (t ++ [@BDown F B (HConn e)] ++ map (fun e => @BDown F B (HConn e)) es1).
  change (tt ++ e :: es1) with (tt ++ [e] ++ es1) in *. rewrite !app_assoc in *. refine (IH _ _ _ _ _ _ _ _ D1 Fo). refine (BR_step F B G hst0 _ _ _ _ R _). apply (BS_down F); [|reflexivity].
  constructor; [exact (drive1_step _ _ _ _ E)|]. intros i. destruct (said_events_more i (tt ++ [e]) es1) as (r & Er). specialize (Fo i). rewrite Er in Fo. exact (follows_less _ _ _ Fo).
Qed.

(** ** The intermediary
    A request is sent with the header section received.  A response in hand
    is given with the header section and what else of it was seen; what was
    not yet seen may be anything, unless it was seen whole. *)
Definition Conveys (v : seen) (a : answer2) : Prop := exists b tr, a = (se_fields v, se_body v ++ b, se_trailer v ++ tr) /\ (se_whole v = true -> b = [] /\ tr = []).
Section Upstream.
Variables (K : back) (see : b_rs K -> seen) (headed : b_ask K -> option (list field)).
Definition conveyor : plan F K := mkPlan F K (fun v a => exists fs, v = HWhole fs [] [] /\ headed a = Some fs) (fun _ => False) (fun h x => Conveys (see (tk_rs h)) (snd x)) (fun _ _ => False) (fun _ => False).
(** The connection upstream until the responses are taken, and after that. *)
Variables (wire later : list (b_ev K)) (w w' : b_st K) (r1 r2 : b_rs K) (a1 a2 : b_ask K).
Hypothesis Way : Goes K (b_new K) wire w.
Hypothesis After : Goes K w later w'.
Hypothesis Asked : HFXBack.asks_of K wire = [a1; a2].
Hypothesis Quiet : asks_from K wire later = [].
Hypothesis Head1 : headed a1 = Some (fields2 qa).
Hypothesis Head2 : headed a2 = Some (fields2 qb).
Hypothesis Shown1 : b_shows K wire w r1.
Hypothesis Shown2 : b_shows K wire w r2.
Hypothesis Fit1 : Conveys (see r1) ans.
Hypothesis Fit2 : Conveys (see r2) ans.
Local Abbreviation Run := (BRun conveyor hst0).
Definition downs2 (l : list wev) : list (bev F K) := map (fun e => @BDown F K (HConn e)) l.
Definition begin2 : list (bev F K) := downs2 (told two_asks) ++ [@BHold F K 1 (HWhole (fields2 qa) [] [])] ++ [@BHold F K 3 (HWhole (fields2 qb) [] [])] ++ [@BOpen F K].
Definition middle2 : list (bev F K) := (begin2 ++ tagged 0 [] wire [Some 0; Some 1]) ++ [@BPick F K (Taken 0 r1)] ++ [@BPick F K (Taken 0 r2)].
(** The response in hand [n] goes to stream 1, after all that happens
    upstream. *)
Definition story2 (n : nat) : list (bev F K) := ((middle2 ++ map (@BUp F K 0) later) ++ [@BGive F K (HGive 1 0 ans) [OfHand n]]) ++ downs2 replies.

Lemma ups_downs c l : ups_b c (downs2 l) = [].
Proof. induction l as [|e l IH]; [reflexivity|exact IH]. Qed.
Lemma ups_tagged past l srcs : ups_b 0 (tagged (F := F) (B := K) 0 past l srcs) = l.
Proof. revert past srcs. induction l as [|e l IH]; intros past srcs; [reflexivity|]. cbn [tagged]. unfold ups_b in *. destruct (b_asks K past e); [destruct srcs|]; cbn; rewrite IH; reflexivity. Qed.
Lemma begin2_run : Run begin2 (mkBst (F := F) (Hst (told two_asks) (ends_in two_asks) []) [b_new K]).
Proof.
  assert (D : drive wst0 two_asks = Some (told two_asks, ends_in two_asks)).
  { assert (G : goes two_asks = true) by (vm_compute; reflexivity). unfold told, ends_in, goes in *. destruct (drive wst0 two_asks) as [[? ?]|]; [reflexivity|discriminate G]. }
  pose proof (acts_down_b K conveyor _ _ _ _ _ _ _ _ (BR_here F K conveyor hst0) D ltac:(intros i; apply nothing_said; vm_compute; reflexivity)) as R. cbn [app] in R.
  unfold begin2. rewrite !app_assoc. refine (BR_step F K conveyor hst0 _ _ _ _ (BR_step F K conveyor hst0 _ _ _ _ (BR_step F K conveyor hst0 _ _ _ _ R _) _) (BS_open F K _ _ _ [])).
  - apply (BS_hold F K). eexists _, _. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. apply whole_last. vm_compute. reflexivity.
  - apply (BS_hold F K). eexists _, _. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. apply whole_last. vm_compute. reflexivity.
Qed.
Lemma begin2_holds : holds_b begin2 = [(1, HWhole (fields2 qa) [] []); (3, HWhole (fields2 qb) [] [])].
Proof. unfold begin2, holds_b, downs2. rewrite !flat_map_app. replace (flat_map _ (map _ _)) with (@nil (nat * hview)) by (induction (told two_asks); [reflexivity|assumption]). reflexivity. Qed.
Lemma begin2_ups : ups_b 0 begin2 = [].
Proof. unfold begin2. unfold ups_b. rewrite flat_map_app. fold (ups_b (F := F) (B := K) 0 (downs2 (told two_asks))). rewrite ups_downs. reflexivity. Qed.
Lemma middle2_run : Run middle2 (mkBst (F := F) (Hst (told two_asks) (ends_in two_asks) []) [w]).
Proof.
  assert (R : Run (begin2 ++ tagged 0 [] wire [Some 0; Some 1]) (mkBst (F := F) (Hst (told two_asks) (ends_in two_asks) []) [w])).
  { pose proof (up_goes F K conveyor hst0 _ _ _ Way begin2 _ [] [] [Some 0; Some 1] begin2_run) as Q. cbn [length app] in Q. rewrite begin2_ups in Q. apply Q. unfold HFXBack.asks_of in Asked. rewrite Asked.
    constructor; [|constructor; [|constructor]]; cbn [SentFor]; rewrite begin2_holds; eexists _, _; (split; [reflexivity|]); eexists; (split; [reflexivity|assumption]). }
  assert (U : ups_b 0 (begin2 ++ tagged 0 [] wire [Some 0; Some 1]) = wire) by (unfold ups_b; rewrite flat_map_app; fold (ups_b (F := F) (B := K) 0 begin2); rewrite begin2_ups; exact (ups_tagged _ _ _)).
  unfold middle2. rewrite app_assoc. refine (BR_step F K conveyor hst0 _ _ _ _ (BR_step F K conveyor hst0 _ _ _ _ R _) _); apply (BS_pick F K); exists w; (split; [reflexivity|]); cbn [tk_conn tk_rs].
  - rewrite U. exact Shown1.
  - unfold ups_b in *. rewrite flat_map_app, U. cbn. rewrite app_nil_r. exact Shown2.
Qed.
Lemma middle2_ups : ups_b 0 middle2 = wire.
Proof. unfold middle2, ups_b. rewrite !flat_map_app. fold (ups_b (F := F) (B := K) 0 begin2). rewrite begin2_ups. cbn. rewrite app_nil_r. exact (ups_tagged _ _ _). Qed.
Lemma middle2_picks l : picks_b (middle2 ++ map (@BUp F K 0) l) = [Taken 0 r1; Taken 0 r2].
Proof.
  assert (T : forall l past srcs, picks_b (tagged (F := F) (B := K) 0 past l srcs) = []).
  { clear. induction l as [|e l IH]; intros past srcs; [reflexivity|]. cbn [tagged]. unfold picks_b in *. destruct (b_asks K past e); [destruct srcs|]; cbn; apply IH. }
  assert (D : forall l, picks_b (downs2 l) = []) by (clear; induction l as [|e l IH]; [reflexivity|exact IH]). assert (M : picks_b (map (@BUp F K 0) l) = []) by (clear; induction l as [|e l IH]; [reflexivity|exact IH]).
  unfold middle2, begin2, picks_b in *. rewrite !flat_map_app, T, D, M. reflexivity.
Qed.
Theorem any_run n : n < 2 -> exists s, Run (story2 n) s.
Proof.
  intros L. pose proof (up_alone F K conveyor hst0 _ _ _ middle2 (Hst (told two_asks) (ends_in two_asks) []) [] [] After) as R. cbn [length app] in R. rewrite middle2_ups in R. specialize (R Quiet middle2_run).
  assert (R' : Run ((middle2 ++ map (@BUp F K 0) later) ++ [@BGive F K (HGive 1 0 ans) [OfHand n]]) (mkBst (F := F) (Hst (told two_asks) (ends_in two_asks) ([] ++ [((1, 0), ans)])) [w'])).
  { refine (BR_step F K conveyor hst0 _ _ _ _ R (BS_give F K _ _ _ _ _ _ _ _ _ _)); [exact (HS_give lim top _ _ [] 1 ans)|discriminate|]. constructor; [|constructor]. cbn [GivenFrom]. rewrite middle2_picks.
    destruct n as [|[|n]]; [eexists; split; [reflexivity|exact Fit1]|eexists; split; [reflexivity|exact Fit2]|lia]. }
  assert (E : drive (ends_in two_asks) one_answer = Some (replies, at_last)).
  { assert (G : match drive (ends_in two_asks) one_answer with Some _ => true | None => false end = true) by (vm_compute; reflexivity). unfold replies, at_last. destruct (drive _ one_answer) as [[? ?]|]; [reflexivity|discriminate G]. }
  eexists. refine (acts_down_b K conveyor _ _ _ _ _ _ _ _ R' E _). intros [|[|i]].
  - exists [], []. split; [vm_compute; reflexivity|constructor].
  - exists [], [[HFH2Frames.Head false [(B ":status", B "200")]; HFH2Frames.Chunk true (B "abc")]]. split; [vm_compute; reflexivity|]. constructor; [exact ans_renders|constructor].
  - exists [], []. split; [vm_compute; reflexivity|constructor].
Qed.
(** The client reads that response whole, on stream 1. *)
Theorem any_there n : exists m, Delivered (conn_of (downs_b (story2 n))) Client 1 0 m /\ Renders ans (events_of m).
Proof.
  assert (D : forall l, downs_b (downs2 l) = map HConn l) by (induction l as [|e l IH]; [reflexivity|]; cbn; f_equal; exact IH).
  assert (T : forall l past srcs, downs_b (tagged (F := F) (B := K) 0 past l srcs) = []) by (clear; induction l as [|e l IH]; intros past srcs; [reflexivity|]; cbn [tagged]; unfold downs_b in *; destruct (b_asks K past e); [destruct srcs|]; cbn; apply IH).
  assert (M : downs_b (map (@BUp F K 0) later) = []) by (clear; induction later as [|e l IH]; [reflexivity|exact IH]).
  assert (C : forall l, conn_of (map HConn l) = l) by (induction l as [|e l IH]; [reflexivity|]; cbn; f_equal; exact IH).
  assert (E : conn_of (downs_b (story2 n)) = told (two_asks ++ one_answer)).
  { transitivity (told two_asks ++ replies); [|vm_compute; reflexivity]. unfold story2, middle2, begin2, downs_b, conn_of in *. generalize (told two_asks), replies. intros u v. rewrite !flat_map_app, !D, T, M, ?flat_map_app, !C. cbn [flat_map app]. rewrite !app_nil_r. reflexivity. }
  rewrite E. exists (kept_units Client 1 (told (two_asks ++ one_answer))). split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|].
  replace (events_of _) with [HFH2Frames.Head false [(B ":status", B "200")]; HFH2Frames.Chunk true (B "abc")] by (vm_compute; reflexivity). exact ans_renders.
Qed.
(** Which request each response in hand was read for, and which response was
    given. *)
Theorem any_made n : gives_b (story2 n) = [(((1, 0), ans), OfHand n)] /\ picks_b (story2 n) = [Taken 0 r1; Taken 0 r2] /\
  MadeOfRequest (story2 n) 0 (b_at K a1) 1 /\ MadeOfRequest (story2 n) 0 (b_at K a2) 3.
Proof.
  assert (Td : forall l, gives_b (downs2 l) = [] /\ picks_b (downs2 l) = [] /\ holds_b (downs2 l) = []) by (clear; induction l as [|e l IH]; [auto|exact IH]).
  assert (Tt : forall l past srcs, gives_b (tagged (F := F) (B := K) 0 past l srcs) = []) by (clear; induction l as [|e l IH]; intros past srcs; [reflexivity|]; cbn [tagged]; unfold gives_b in *; destruct (b_asks K past e); [destruct srcs|]; cbn; apply IH).
  assert (Tu : gives_b (map (@BUp F K 0) later) = []) by (clear; induction later as [|e l IH]; [reflexivity|exact IH]).
  assert (Sd : forall l past srcs, length srcs = length (asks_from K past l) -> map (fun x => (sn_conn x, sn_ask x, sn_src x)) (sends_b (tagged (F := F) (B := K) 0 past l srcs)) = map (fun p => (0, fst p, snd p)) (combine (asks_from K past l) srcs)).
  { clear. induction l as [|e l IH]; intros past srcs L; [reflexivity|]. cbn [tagged asks_from] in *. unfold sends_b in *. destruct (b_asks K past e) as [a|]; cbn [opt app length] in *; [destruct srcs as [|src srcs]; [discriminate L|]; cbn; rewrite IH by (cbn in L; lia); reflexivity|cbn; apply IH; exact L]. }
  destruct (Td (told two_asks)) as (D1 & D2 & _). destruct (Td replies) as (E1 & E2 & _).
  split; [unfold story2, middle2, begin2, gives_b in *; rewrite !flat_map_app, D1, Tt, Tu, E1; reflexivity|].
  split; [pose proof (middle2_picks later) as P; unfold story2, picks_b in *; rewrite flat_map_app, flat_map_app, P, E2; reflexivity|].
  specialize (Sd wire [] [Some 0; Some 1]). unfold HFXBack.asks_of in Asked. rewrite Asked in Sd. specialize (Sd eq_refl). cbn [combine map fst snd] in Sd.
  assert (H : exists x r, story2 n = begin2 ++ tagged 0 [] wire [Some 0; Some 1] ++ r /\ x = r) by (unfold story2, middle2; rewrite <- !app_assoc; eauto). destruct H as (_ & r & E & _). rewrite E.
  assert (Sin : forall x, In x (sends_b (tagged (F := F) (B := K) 0 [] wire [Some 0; Some 1])) -> In x (sends_b (begin2 ++ tagged 0 [] wire [Some 0; Some 1] ++ r))) by (intros x I; unfold sends_b in *; rewrite !flat_map_app; apply in_or_app; right; apply in_or_app; left; exact I).
  assert (Hn : forall k v, nth_error (holds_b begin2) k = Some v -> nth_error (holds_b (begin2 ++ tagged 0 [] wire [Some 0; Some 1] ++ r)) k = Some v) by (intros k v N; unfold holds_b in *; rewrite flat_map_app; exact (nth_kept _ _ _ _ N)).
  rewrite begin2_holds in Hn. destruct (sends_b (tagged (F := F) (B := K) 0 [] wire [Some 0; Some 1])) as [|x [|y [|? ?]]]; try discriminate Sd. injection Sd as X1 X2 X3 Y1 Y2 Y3. split.
  - exists x, 0, (HWhole (fields2 qa) [] []). split; [apply Sin; left; reflexivity|]. split; [exact X1|]. split; [rewrite X2; reflexivity|]. split; [exact X3|]. apply Hn. reflexivity.
  - exists y, 1, (HWhole (fields2 qb) [] []). split; [apply Sin; right; left; reflexivity|]. split; [exact Y1|]. split; [rewrite Y2; reflexivity|]. split; [exact Y3|]. apply Hn. reflexivity.
Qed.
Theorem any_wires : conns_b (story2 0) = conns_b (story2 1).
Proof. unfold story2, conns_b. rewrite !flat_map_app. reflexivity. Qed.
(** So the second is the wrong one. *)
Corollary second_wrong : Once K -> ~ MadeOfRequest (story2 1) 0 (b_at K a2) 1.
Proof. intros O M. destruct (any_run 1 ltac:(lia)) as (s & R). discriminate (made_of_one _ _ _ _ _ _ _ _ _ _ O R M (proj2 (proj2 (proj2 (any_made 1))))). Qed.

(** *** The client goes, and the response goes on *)
Definition gone : list wev := match drive (ends_in two_asks) (pass_ Client 0 (reset_ 1 8)) with Some (es, _) => es | None => [] end.
Theorem goes_without : exists s, Run (((begin2 ++ tagged 0 [] wire [Some 0; Some 1]) ++ [@BPick F K (Taken 0 r1)] ++ [@BPick F K (Taken 0 r2)]) ++ downs2 gone ++ map (@BUp F K 0) later) s /\ nth_error (r_up s) 0 = Some w'.
Proof.
  fold middle2. assert (E : exists x, drive (ends_in two_asks) (pass_ Client 0 (reset_ 1 8)) = Some (gone, x)).
  { assert (G : match drive (ends_in two_asks) (pass_ Client 0 (reset_ 1 8)) with Some _ => true | None => false end = true) by (vm_compute; reflexivity). unfold gone. destruct (drive _ _) as [[? ?]|]; [eauto|discriminate G]. }
  destruct E as (x & E). pose proof (acts_down_b K conveyor _ _ _ _ _ _ _ _ middle2_run E ltac:(intros i; apply nothing_said; vm_compute; reflexivity)) as R. match type of R with BRun _ _ (_ ++ ?x) _ => change x with (downs2 gone) in R end.
  pose proof (fun t d => up_alone F K conveyor hst0 _ _ _ t d [] [] After) as Q. cbn [length app] in Q. eexists. split; [rewrite app_assoc; refine (Q _ _ _ R)|reflexivity].
  unfold ups_b. rewrite flat_map_app. pose proof middle2_ups as M. unfold ups_b in M. rewrite M. pose proof (ups_downs 0 gone) as D. unfold ups_b in D. rewrite D, app_nil_r. exact Quiet.
Qed.
End Upstream.

(** The conditions of these, each by what it is. *)
Ltac met full way := match goal with
  | |- Conveys _ _ => exact full
  | |- Goes _ _ [] _ => constructor
  | |- Goes _ _ _ _ => way
  | |- b_shows _ _ _ _ => idtac
  | |- _ = _ => vm_compute; reflexivity end.

(** ** HTTP/2 upstream *)
Lemma unfinished us : match rev us with u :: _ => fin_of (u_item u) || (interim_unit u && (length us =? 1)) | [] => false end = false -> ~ Whole_ us.
Proof.
  intros H (m0 & u & -> & W). rewrite rev_app_distr in H. cbn in H. apply orb_false_iff in H as [H1 H2]. destruct W as [W|[-> W]]; [congruence|]. rewrite W in H2. discriminate H2.
Qed.
Definition answer_on (i : nat) := pass_ Server 0 (head_ i 4 ok_) ++ pass_ Server 0 (data_ i 1 (B "abc")).
(** Both responses read whole. *)
Definition up2 := two_asks ++ answer_on 1 ++ answer_on 3.
(** Of each the header section and one octet of the content; then the server
    resets stream 1 and sends GOAWAY, and stream 3 goes on to its end. *)
Definition up2_part := two_asks ++ pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (data_ 1 0 (B "a")) ++ pass_ Server 0 (head_ 3 4 ok_) ++ pass_ Server 0 (data_ 3 0 (B "a")).
Definition up2_after := pass_ Server 0 (reset_ 1 2) ++ pass_ Server 0 (bye_ 3) ++ pass_ Server 0 (data_ 3 1 (B "bc")).
Definition runs_from (l l' : list act) : list wev * wst := match drive (ends_in l) l' with Some r => r | None => ([], wst0) end.
Definition ok_fields : list field := [(B ":status", B "200")].
Definition full_ := Seen ok_fields (B "abc") [] true.
Definition part_ := Seen ok_fields (B "a") [] false.
Lemma told_goes l : goes l = true -> Goes (h2_back lim top) wst0 (told l) (ends_in l).
Proof. unfold goes, told, ends_in. destruct (drive wst0 l) as [[t s]|] eqn:D; [|discriminate]. intros _. exact (drive_goes _ _ _ _ D). Qed.
Lemma runs_goes l l' : match drive (ends_in l) l' with Some _ => true | None => false end = true -> Goes (h2_back lim top) (ends_in l) (fst (runs_from l l')) (snd (runs_from l l')).
Proof. unfold runs_from. destruct (drive (ends_in l) l') as [[t s]|] eqn:D; [|discriminate]. intros _. exact (drive_goes _ _ _ _ D). Qed.
Local Ltac seen_ := eexists; split; [vm_compute; reflexivity|]; eexists _, _; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|].
Lemma seen_full i : i = 1 \/ i = 3 -> shows2 (told up2) (Response2 i 0 full_).
Proof. intros [-> | ->]; seen_; (split; [intros _; apply whole_last; vm_compute; reflexivity|reflexivity]). Qed.
Lemma seen_part i : i = 1 \/ i = 3 -> shows2 (told up2_part) (Response2 i 0 part_).
Proof. intros [-> | ->]; seen_; (split; [discriminate|intros W; exfalso; revert W; apply unfinished; vm_compute; reflexivity]). Qed.
Lemma fits_full : Conveys full_ ans.
Proof. exists [], []. split; [reflexivity|auto]. Qed.
Lemma fits_part : Conveys part_ ans.
Proof. exists (B "bc"), []. split; [reflexivity|discriminate]. Qed.

Definition over_h2 (wire later : list wev) (v : seen) := story2 (h2_back lim top) wire later (Response2 1 0 v) (Response2 3 0 v).
Definition plan_h2 := conveyor (h2_back lim top) p2_seen q2_head.
Theorem h2_whole n : n < 2 -> exists s, BRun plan_h2 hst0 (over_h2 (told up2) [] full_ n) s.
Proof.
  apply (any_run (h2_back lim top) p2_seen q2_head (told up2) [] (ends_in up2) (ends_in up2) _ _ (Request2 1 (Some (fields2 qa))) (Request2 3 (Some (fields2 qb))));
    met fits_full ltac:(apply told_goes; vm_compute; reflexivity); apply seen_full; auto.
Qed.
Theorem h2_reset n : n < 2 -> exists s, BRun plan_h2 hst0 (over_h2 (told up2_part) (fst (runs_from up2_part up2_after)) part_ n) s.
Proof.
  apply (any_run (h2_back lim top) p2_seen q2_head (told up2_part) _ (ends_in up2_part) (snd (runs_from up2_part up2_after)) _ _ (Request2 1 (Some (fields2 qa))) (Request2 3 (Some (fields2 qb))));
    met fits_part ltac:(first [apply told_goes|apply runs_goes]; vm_compute; reflexivity); apply seen_part; auto.
Qed.
(** The response on stream 1 upstream has not been read whole there, and
    never will be; the client has read one whole. *)
Theorem reset_never : ResetBy Server 1 (units_of (told (up2_part ++ up2_after))) /\ told up2_part ++ fst (runs_from up2_part up2_after) = told (up2_part ++ up2_after) /\
  ~ Whole_ (kept_units Client 1 (told (up2_part ++ up2_after))) /\ Whole_ (kept_units Client 3 (told (up2_part ++ up2_after))).
Proof.
  split; [|split; [vm_compute; reflexivity|split; [apply unfinished; vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]]].
  assert (E : existsb (fun e => match e with USay Server 4 1 Rst => true | _ => false end) (units_of (told (up2_part ++ up2_after))) = true) by (vm_compute; reflexivity).
  apply existsb_exists in E as (e & I & E). exists 4. destruct e as [w n i x| | |]; try discriminate E. destruct w; [discriminate E|]. destruct n as [|[|[|[|[|?]]]]]; try discriminate E. destruct i as [|[|?]]; try discriminate E. destruct x; try discriminate E. exact I.
Qed.
(** The client resets its stream, and the rest of the response comes in
    upstream. *)
Theorem client_gone : exists t s, BRun plan_h2 hst0 t s /\ ResetBy Client 1 (units_of (conn_of (downs_b t))) /\ Whole_ (kept_units Client 1 (ups_b 0 t)).
Proof.
  destruct (goes_without (h2_back lim top) p2_seen q2_head (told up2_part) (fst (runs_from up2_part (pass_ Server 0 (data_ 1 1 (B "bc"))))) (ends_in up2_part) (snd (runs_from up2_part (pass_ Server 0 (data_ 1 1 (B "bc")))))
    (Response2 1 0 part_) (Response2 3 0 part_) (Request2 1 (Some (fields2 qa))) (Request2 3 (Some (fields2 qb)))) as (s & R & _);
    try (met fits_part ltac:(first [apply told_goes|apply runs_goes]; vm_compute; reflexivity); apply seen_part; auto; fail).
  eexists _, s. split; [exact R|]. split.
  - match goal with |- ResetBy Client 1 ?l => assert (E : existsb (fun e => match e with USay Client 2 1 Rst => true | _ => false end) l = true) by (vm_compute; reflexivity) end.
    apply existsb_exists in E as (e & I & E). exists 2. destruct e as [w n i x| | |]; try discriminate E. destruct w; [|discriminate E]. destruct n as [|[|[|?]]]; try discriminate E. destruct i as [|[|?]]; try discriminate E. destruct x; try discriminate E. exact I.
  - apply whole_last. vm_compute. reflexivity.
Qed.

(** ** HTTP/3 upstream *)
Import HFXH3Free HFXBackH3.
Definition frame3 (ty : nat) (pl : bytes) : bytes := o ty :: o (length pl) :: pl.
(** Field blocks by the static table alone (RFC 9204 Appendix A). *)
Definition get3 (p : bytes) : bytes := map o [0; 0; 209; 214; 81; length p] ++ p ++ o 80 :: o 1 :: B "a".
Definition ok3b : bytes := map o [0; 0; 217].
Definition hints3b : bytes := map o [0; 0; 216].
Definition sec3 (sid : nat) (b : bytes) : section := match parse_section unlimited (start 0) sid b with Some s => s | None => SectionData sid 0 0 [] end.
(** What the ends take these blocks for is what QPACK makes of them. *)
Definition means (sid : nat) (b : bytes) (fs : list field) : Prop := parse_section unlimited (start 0) sid b = Some (sec3 sid b) /\ decode_section (start 0) true (sec3 sid b) = Decoded fs.
Definition hint_fields : list field := [(B ":status", B "103")].
Theorem blocks3 : means 0 (get3 (B "/a")) (fields2 qa) /\ means 4 (get3 (B "/b")) (fields2 qb) /\ means 0 ok3b ok_fields /\ means 4 ok3b ok_fields /\ means 4 hints3b hint_fields.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Written, arrived and read, as the same frame. *)
Definition moves3 (w : side) (sid : nat) (txt : bytes) (u : unit3) (fs : option (list field)) : list HFXH3Free.xev := [XSay w sid txt u fs; XArrive w sid (length txt); XRead (opposite w) sid txt u].
Definition headers3 w sid b fs := moves3 w sid (frame3 1 b) (UFrame (FHeaders b)) (Some fs).
Definition content3 w sid b := moves3 w sid (frame3 0 b) (UFrame (FData b)) None.
Definition decodes3 who sid b fs j : HFXH3Free.xev := XDec who (Deliver (sec3 sid b) fs None) j.
Definition asks_3 := headers3 AtClient 0 (get3 (B "/a")) (fields2 qa) ++ [XFin AtClient 0] ++ headers3 AtClient 4 (get3 (B "/b")) (fields2 qb) ++ [XFin AtClient 4; decodes3 AtServer 4 (get3 (B "/b")) (fields2 qb) 0; decodes3 AtServer 0 (get3 (B "/a")) (fields2 qa) 0].
(** Stream 4 is answered first, with an interim response before the final
    one. *)
Definition up3 := asks_3 ++ headers3 AtServer 4 hints3b hint_fields ++ headers3 AtServer 4 ok3b ok_fields ++ content3 AtServer 4 (B "abc") ++ [XFin AtServer 4] ++
  headers3 AtServer 0 ok3b ok_fields ++ content3 AtServer 0 (B "abc") ++ [XFin AtServer 0; decodes3 AtClient 0 ok3b ok_fields 0; decodes3 AtClient 4 hints3b hint_fields 0; decodes3 AtClient 4 ok3b ok_fields 1].
Definition end3 : ist := match xgo ist0 up3 with Some s => s | None => ist0 end.
Lemma up3_goes : Goes h3_back ist0 up3 end3.
Proof. apply xgo_goes. unfold end3. assert (G : match xgo ist0 up3 with Some _ => true | None => false end = true) by (vm_compute; reflexivity). destruct (xgo ist0 up3); [reflexivity|discriminate G]. Qed.
Definition knows (l : list (list field)) (j : nat) : option (list field) := nth_error l j.
Lemma seen3_a : shows3 up3 end3 (Response2 0 0 full_).
Proof.
  split; [reflexivity|]. exists (knows [ok_fields]), true. split; [|split].
  - intros [|[|j]] fs E; try discriminate E. injection E as <-. exists (sec3 0 ok3b), None. split; [vm_compute; tauto|vm_compute; reflexivity].
  - intros _. split; vm_compute; reflexivity.
  - vm_compute. left. reflexivity.
Qed.
Lemma seen3_b : shows3 up3 end3 (Response2 4 5 full_).
Proof.
  split; [reflexivity|]. exists (knows [hint_fields; ok_fields]), true. split; [|split].
  - intros [|[|[|j]]] fs E; try discriminate E; injection E as <-; [exists (sec3 4 hints3b), None|exists (sec3 4 ok3b), None]; (split; [vm_compute; tauto|vm_compute; reflexivity]).
  - intros _. split; vm_compute; reflexivity.
  - vm_compute. right. left. reflexivity.
Qed.
Definition plan_h3 := conveyor h3_back p2_seen q2_head.
Definition over_h3 := story2 h3_back up3 [] (Response2 0 0 full_) (Response2 4 5 full_).
Theorem h3_whole n : n < 2 -> exists s, BRun plan_h3 hst0 (over_h3 n) s.
Proof.
  apply (any_run h3_back p2_seen q2_head up3 [] end3 end3 _ _ (Request2 0 (Some (fields2 qa))) (Request2 4 (Some (fields2 qb))));
    met fits_full ltac:(exact up3_goes); [exact seen3_a|exact seen3_b].
Qed.
(** The response given in the second was made for the request on stream 3,
    and in no reading for the one on stream 1. *)
Theorem h3_wrong : MadeOfRequest (over_h3 1) 0 (4, 0) 3 /\ ~ MadeOfRequest (over_h3 1) 0 (4, 0) 1 /\ conns_b (over_h3 0) = conns_b (over_h3 1).
Proof.
  assert (A : HFXBack.asks_of h3_back up3 = [Request2 0 (Some (fields2 qa)); Request2 4 (Some (fields2 qb))]) by (vm_compute; reflexivity).
  split; [|split; [|apply any_wires]].
  - exact (proj2 (proj2 (proj2 (any_made h3_back up3 [] (Response2 0 0 full_) (Response2 4 5 full_) _ _ A 1)))).
  - refine (second_wrong h3_back p2_seen q2_head up3 [] end3 end3 _ _ (Request2 0 (Some (fields2 qa))) (Request2 4 (Some (fields2 qb))) _ _ _ _ _ _ _ _ _ _ h3_once);
      met fits_full ltac:(exact up3_goes); [exact seen3_a|exact seen3_b].
Qed.

(** ** What HTTP/3's executions do not exclude *)
Definition alone3 := headers3 AtServer 0 ok3b ok_fields ++ [decodes3 AtClient 0 ok3b ok_fields 0].
Lemma goes_conn B l s : Goes B (b_new B) l s -> BConn B l s.
Proof.
  assert (H : forall b l s, Goes B b l s -> forall p, BConn B p b -> BConn B (p ++ l) s).
  { induction 1 as [b|b e b1 l0 b2 S _ IH]; intros p C; [rewrite app_nil_r; exact C|]. change (e :: l0) with ([e] ++ l0). rewrite app_assoc. apply IH. exact (BC_step _ _ _ _ _ C S). }
  intros G. exact (H _ _ _ G [] (BC_here B)).
Qed.
Lemma xgo_conn l : match xgo ist0 l with Some _ => true | None => false end = true -> exists s, BConn h3_back l s.
Proof. destruct (xgo ist0 l) as [s|] eqn:G; [|discriminate]. intros _. exists s. exact (goes_conn _ _ _ (xgo_goes _ _ _ G)). Qed.
Theorem unasked : exists s, BConn h3_back alone3 s /\ shows3 alone3 s (Response2 0 0 (Seen ok_fields [] [] false)) /\ HFXBack.asks_of h3_back alone3 = [].
Proof.
  destruct (xgo_conn alone3 ltac:(vm_compute; reflexivity)) as (s & C). exists s. split; [exact C|]. split; [|vm_compute; reflexivity].
  split; [reflexivity|]. exists (knows [ok_fields]), false. split; [|split; [discriminate|vm_compute; left; reflexivity]].
  intros [|[|j]] fs E; try discriminate E. injection E as <-. exists (sec3 0 ok3b), None. split; [vm_compute; tauto|vm_compute; reflexivity].
Qed.
(** The server writes one frame of a type that is not known, with something in
    it that reads as a HEADERS frame; the intermediary takes the two octets
    before that for a frame of their own. *)
Definition inner3 : bytes := frame3 1 ok3b.
Definition shifted := [XSay AtServer 0 (frame3 33 inner3) (UFrame (FUnknown 33 inner3)) None; XArrive AtServer 0 (length (frame3 33 inner3));
  XRead AtClient 0 (firstn 2 (frame3 33 inner3)) (UFrame (FUnknown 33 [])); XRead AtClient 0 inner3 (UFrame (FHeaders ok3b)); decodes3 AtClient 0 ok3b ok_fields 1].
Theorem misplaced : exists s, BConn h3_back shifted s /\ shows3 shifted s (Response2 0 2 (Seen ok_fields [] [] false)) /\ forall e, responses3 e (frames3 0 0 (meant 0 shifted) (said AtServer 0 shifted)) = [].
Proof.
  destruct (xgo_conn shifted ltac:(vm_compute; reflexivity)) as (s & C). exists s. split; [exact C|]. split; [|intros e; vm_compute; reflexivity].
  split; [reflexivity|]. exists (fun j => if j =? 1 then Some ok_fields else None), false. split; [|split; [discriminate|vm_compute; left; reflexivity]].
  intros j fs E. destruct (Nat.eqb_spec j 1) as [->|]; [|discriminate E]. injection E as <-. exists (sec3 0 ok3b), None. split; [vm_compute; tauto|vm_compute; reflexivity].
Qed.
