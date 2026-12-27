(** One run of HF's server machine with all of its states, and what the
    server does in it as a list of events.

    [Walk c dec ss]: the states of the run, newest first.  Every step is a
    step of [HFServerConn.SStep] and in addition keeps what HF asks of
    single steps elsewhere: a refusal is framed for the method that the
    octets fix ([HFLimits.RefusalStep]), a request that expects 100 is
    answered before its content is read ([HFExpectConn.ExpectStep], at its
    strongest level), an early final response rests on the header section
    ([HFExpectConn.EarlyDec]), and the entry of a new request is made only
    when the one before has been answered.

    From these states alone, and so for one and the same run:

    - [walk_refusals], [walk_expects]: it is an [RfcRefusalPath] and an
      [EPath];
    - [walk_life]: its requests, responses and closing are in an order that
      [HFH1Lifetime.server_lifetime] accepts;
    - [walk_closed]: once the server has closed its side, nothing has to
      be added to them;
    - [walk_serial], [walk_completed]: the requests are processed one after
      the other, and once all of them are answered the events as they
      happened are a schedule that [HFPipe.MayProcess] accepts; before that,
      or if the connection ends first, only the last one lacks its end
      ([walk_unfinished], [walk_process]);
    - [walk_begun]: the requests of all these are those of the log;
    - [walk_gives]: all of this together ([duties]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFContext HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFLimits HFExpect HFExpectConn.
From FvHttp Require H1Ser HFH1Lifetime HFPipe.
Import ListNotations.

(** ** What a step does *)
Definition fresh_entry s s' := skipn (length (s_log s)) (s_log s').
(** The request that the server begins: its header section is read, or
    all of it at once. *)
Definition begun s s' : list request :=
  match s_mode s with
  | Bodying _ => []
  | _ => match s_mode s' with
         | Bodying q => [q]
         | _ => match fresh_entry s s' with [Took q] => [q] | _ => [] end end end.
(** The request whose final response it decides, with that response. *)
Definition finished s s' : list (request * response) :=
  match skipn (length (s_said s)) (s_said s') with
  | ws :: _ => if pre_final (s_pre s) then [] else
      match nth_error (s_log s) (s_done s) with Some (Took q) => [(q, last ws none_yet)] | _ => [] end
  | [] => if pre_final (s_pre s') && negb (pre_final (s_pre s)) then
      match s_mode s with Bodying q => [(q, last (map fst (s_pre s')) none_yet)] | _ => [] end else [] end.
Definition shut w := match w with WShut | WGone => true | _ => false end.
Definition ending_marks s s' :=
  (if shut (s_write s') && negb (shut (s_write s)) then [HFH1Lifetime.Initiate] else []) ++
  match s_end s, s_end s' with EOpen, ELost => [HFH1Lifetime.Lost] | _, _ => [] end.
Definition marks s s' : list HFH1Lifetime.event :=
  map HFH1Lifetime.Start (begun s s') ++
  map (fun p => HFH1Lifetime.Complete (fst p) (snd p)) (finished s s') ++ ending_marks s s'.
(** The same for the processing, by number. *)
Definition turns s s' : list HFPipe.event :=
  map (fun _ => HFPipe.Start (length (s_log s))) (begun s s') ++
  map (fun _ => HFPipe.Finish (s_done s)) (finished s s').

(** Along the states of a run, newest first. *)
Fixpoint along {A} (f : sconn -> sconn -> list A) (ss : list sconn) : list A :=
  match ss with s' :: ((s :: _) as t) => along f t ++ f s s' | _ => [] end.
Definition events := along marks.
Definition begun_in := along begun.
Definition finished_in := along finished.
Definition schedule := along turns.
Lemma along_step {A} (f : sconn -> sconn -> list A) s' s t : along f (s' :: s :: t) = along f (s :: t) ++ f s s'.
Proof. reflexivity. Qed.

(** ** The care taken at each step *)
(** A response that ends with its header section, by a Content-Length of
    zero, and so reads the same whether or not it answers a HEAD. *)
Definition brief r := field_values s_transfer_encoding (rsp_fields r) = [] /\ field_values s_content_length (rsp_fields r) = [H1Ser.dec 0].
Definition all_taken l := Forall (fun a => exists q, a = Took q) l.
Record careful (c : scfg) (dec : dec_t) (s s' : sconn) : Prop := {
  ca_refusal : RefusalStep c s s';
  ca_early : EarlyDec dec s s';
  (** an early final response, and one that hands the connection over, says
      "close" where the request does *)
  ca_last : forall q r, In (q,r) (finished s s') -> s_write s' <> WOpen \/ says_close (rsp_fields r) = false /\ says_close (req_fields q) = false;
  ca_says : forall q r, In (q,r) (finished s s') -> says_close (req_fields q) = true -> says_close (rsp_fields r) = true;
  ca_turn : begun s s' <> [] -> s_done s = length (s_log s) /\ s_pre s = [] /\ all_taken (s_log s);
  (** a message that is refused gets one response, and a brief one *)
  ca_brief : forall st m g, nth_error (s_log s) (s_done s) = Some (Refused st m) -> s_said s' = s_said s ++ [g] -> exists r, g = [r] /\ brief r }.
Lemma unsaid s s' : s_said s' = s_said s -> forall st m g, nth_error (s_log s) (s_done s) = Some (Refused st m) -> s_said s' = s_said s ++ [g] -> exists r, g = [r] /\ brief r.
Proof. intros E st m g _ S. rewrite E in S. apply (f_equal (@length _)) in S. rewrite length_app in S. cbn in S. lia. Qed.
Inductive Walk (c : scfg) (dec : dec_t) : list sconn -> Prop :=
| WK_one : Walk c dec [sfresh]
| WK_step s ss s' : Walk c dec (s :: ss) -> SStep c s s' -> careful c dec s s' -> ExpectStep c BySent (s :: ss) s' ->
    Walk c dec (s' :: s :: ss).

Lemma walk_run c dec s ss : Walk c dec (s :: ss) -> SRun c sfresh s.
Proof.
  remember (s :: ss) as l eqn:E. intros W. revert s ss E. induction W as [|s0 ss0 s' W IH H _ _]; intros s ss E; injection E as <- <-; [constructor|].
  eapply SR_step; [exact (IH _ _ eq_refl)|exact H].
Qed.
Theorem walk_refusals c dec s ss : LimitsOk (k_lim c) -> Walk c dec (s :: ss) -> RfcRefusalPath c (s :: ss).
Proof.
  intros L W. split; [exact L|]. induction W as [|s0 ss0 s' W IH H C _]; [constructor|]. apply KP_step; [exact IH|exact H|exact (ca_refusal _ _ _ _ C)].
Qed.
Theorem walk_expects c dec ss : Walk c dec ss -> EPath c dec BySent ss.
Proof. induction 1 as [|s ss s' W IH H C X]; [constructor|]. exact (EP_step _ _ _ _ _ _ IH H X (ca_early _ _ _ _ C)). Qed.

Lemma skip_all {A} (l : list A) : skipn (length l) l = [].
Proof. apply skipn_all. Qed.
(** A step that logs, answers and begins nothing needs no care. *)
Lemma careful_quiet c dec s s' : s_log s' = s_log s -> s_said s' = s_said s -> s_pre s' = s_pre s -> begun s s' = [] -> careful c dec s s'.
Proof.
  intros L S P B.
  assert (F : finished s s' = []) by (unfold finished; rewrite S, P, skip_all; now destruct (pre_final _)).
  constructor.
  - exact (proj1 (refusal_quiet c _ _ L)).
  - now apply dec_same.
  - rewrite F. intros q r [].
  - rewrite F. intros q r [].
  - congruence.
  - now apply unsaid.
Qed.
Lemma begun_same s s' : s_log s' = s_log s -> s_mode s' = s_mode s \/ s_mode s' = Halted -> begun s s' = [].
Proof. intros L M. unfold begun, fresh_entry. rewrite L, skip_all. destruct M as [->| ->]; now destruct (s_mode s). Qed.

(** ** The life of the connection *)
Lemma skip_app {A} (l m : list A) : skipn (length l) (l ++ m) = m.
Proof. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.
Lemma walk_inv c dec s ss : Walk c dec (s :: ss) -> SInv c s.
Proof. intros W. exact (run_inv _ _ _ (fresh_inv c) (walk_run _ _ _ _ W)). Qed.

(** A step begins a request, or finishes one, or neither. *)
Lemma quiet {A} b (x : list A) : (if b && negb b then x else []) = [].
Proof. now destruct b. Qed.
Lemma begins_one c s s' : SStep c s s' ->
  begun s s' = [] \/ exists q, begun s s' = [q] /\ s_mode s = Reading /\ finished s s' = [] /\ ending_marks s s' = [] /\
    s_done s' = s_done s /\ s_pre s' = s_pre s /\
    (s_mode s' = Bodying q /\ s_log s' = s_log s \/
     s_log s' = s_log s ++ [Took q] /\ (s_mode s' = Halted \/ s_mode s' = Reading /\ ReqPersists (k_proxy c) q)).
Proof.
  intros H. destruct H as [y E G|e E Ne|a m z b O R En|m z O R|a ws w k0 cl O L N Rp T Cc Cd To Sa Pf|a ws w O L N Ls Rp Sa Sw Pf|q r t k0 cl O L Mq Dn F Ro T Ir Cc Cl|v u L O|G|G];
    unfold begun, finished, ending_marks, fresh_entry; cbn [s_mode s_log s_said s_write s_end s_pre s_done s_in s_all]; rewrite ?skip_all, ?skip_app; cbv beta iota; rewrite ?quiet.
  3,4: inversion R as [|q r c0 m0 z0 Rq D|st a0 m0 z0 r F D| | |q0 z0 Hq0|q r c0 m0 z0 Rq D|]; subst; cbv beta iota; rewrite ?quiet;
    try (left; reflexivity); try (left; destruct m; reflexivity); try (left; destruct (s_mode s); reflexivity).
  3: right; exists q; do 3 (split; [destruct D as [->|[-> G]]; reflexivity|]); split; [now destruct (s_end s)|]; do 2 (split; [reflexivity|]); right; split; [reflexivity|]; destruct D as [->|[-> G]]; [auto|right; split; [reflexivity|exact (proj2 G)]].
  3: left; destruct D as [[_ [->| ->]]|[_ ->]]; reflexivity.
  3: right; exists q0; do 3 (split; [reflexivity|]); split; [now destruct (s_end s)|]; auto.
  all: left; try rewrite Mq; try destruct (s_mode s); try destruct cl; reflexivity.
Qed.
Lemma own_stops px q : HFH1Lifetime.own q -> ~ ReqPersists px q.
Proof. intros O P. apply persists_close in P. unfold HFH1Lifetime.own in O. congruence. Qed.

Local Abbreviation Began := HFH1Lifetime.Start.
Local Abbreviation Ended := HFH1Lifetime.Complete.
Definition closing q r := HFH1Lifetime.peer_close r \/ (HFH1Lifetime.own q /\ is_final q r = true).
Definition no_start (tail : list HFH1Lifetime.event) := forall q, ~ In (Began q) tail.
Definition orderly evs :=
  (forall p q t, evs = p ++ Began q :: t -> HFH1Lifetime.own q -> no_start t) /\
  (forall p q r t, evs = p ++ Ended q r :: t -> (HFH1Lifetime.own q -> HFH1Lifetime.peer_close r) /\ (closing q r -> no_start t)).
Lemma orderly_more evs es : orderly evs -> no_start es -> (forall q r, In (Ended q r) es -> HFH1Lifetime.own q -> HFH1Lifetime.peer_close r) -> orderly (evs ++ es).
Proof.
  intros [A B] N P.
  assert (Sp : forall p x t, evs ++ es = p ++ x :: t -> (exists u, evs = p ++ x :: u /\ t = u ++ es) \/ (exists u v, es = u ++ x :: v /\ t = v)).
  { intros p x t E. clear - E. revert p E. induction evs as [|a evs IH]; intros p E; [right; exists p,t; auto|].
    destruct p as [|b p]; injection E as <- E; [left; exists evs; rewrite E; auto|]. destruct (IH _ E) as [(u & -> & ->)|X]; [left; exists u; auto|right; exact X]. }
  split.
  - intros p q t E O. destruct (Sp _ _ _ E) as [(u & E1 & ->)|(u & v & E1 & ->)].
    + intros q' I. apply in_app_iff in I as [I|I]; [exact (A _ _ _ E1 O q' I)|exact (N q' I)].
    + destruct (N q). rewrite E1. apply in_elt.
  - intros p q r t E. destruct (Sp _ _ _ E) as [(u & E1 & ->)|(u & v & E1 & ->)].
    + destruct (B _ _ _ _ E1) as [B1 B2]. split; [exact B1|]. intros C q' I. apply in_app_iff in I as [I|I]; [exact (B2 C q' I)|exact (N q' I)].
    + split; [apply P; rewrite E1; apply in_elt|]. intros _ q' I. apply (N q'). rewrite E1. apply in_app_iff. right. now right.
Qed.
Lemma orderly_start evs q : orderly evs -> (forall q0, In (Began q0) evs -> ~ HFH1Lifetime.own q0) -> (forall q0 r, In (Ended q0 r) evs -> ~ closing q0 r) -> orderly (evs ++ [Began q]).
Proof.
  intros [A B] N P.
  assert (Sp : forall p x t, evs ++ [Began q] = p ++ x :: t -> (In x evs /\ exists u, evs = p ++ x :: u /\ t = u ++ [Began q]) \/ (x = Began q /\ t = [])).
  { intros p x t E. destruct t as [|y t _] using rev_ind.
    - apply app_inj_tail in E as [_ <-]. auto.
    - left. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> <-]. split; [apply in_elt|eauto]. }
  split.
  - intros p q0 t E O. destruct (Sp _ _ _ E) as [[I _]|[_ ->]]; [destruct (N _ I O)|intros ? []].
  - intros p q0 r t E. destruct (Sp _ _ _ E) as [[I (u & E1 & _)]|[X _]]; [|discriminate]. split; [exact (proj1 (B _ _ _ _ E1))|]. intros C. destruct (P _ _ I C).
Qed.

Lemma finish_marks s s' e : In e (map (fun p => Ended (fst p) (snd p)) (finished s s') ++ ending_marks s s') ->
  (exists q r, e = Ended q r /\ In (q,r) (finished s s')) \/ e = HFH1Lifetime.Initiate \/ e = HFH1Lifetime.Lost.
Proof.
  intros I. apply in_app_iff in I as [I|I].
  - apply in_map_iff in I as ([q r] & <- & I). left. exists q,r. auto.
  - unfold ending_marks in I. apply in_app_iff in I as [I|I]; [destruct (_ && _); [destruct I as [<-|[]]; auto|destruct I]|].
    destruct (s_end s), (s_end s'); first [contradiction|destruct I as [<-|[]]; auto].
Qed.

Record ordered s evs : Prop := {
  od_order : orderly evs;
  od_start : forall q, In (Began q) evs -> HFH1Lifetime.own q -> s_mode s = Halted \/ s_mode s = Bodying q;
  od_end : forall q r, In (Ended q r) evs -> closing q r -> s_mode s = Halted }.
Lemma bodying_keeps c s s' q : SStep c s s' -> s_mode s = Bodying q -> HFH1Lifetime.own q -> s_mode s' = Halted \/ s_mode s' = Bodying q.
Proof.
  intros H M O. destruct (bodying_next _ _ _ _ H M) as [[M' _]|[(_ & c0 & _ & [M'|[_ G]])|[M' _]]]; auto.
  destruct (own_stops _ _ O (proj2 G)).
Qed.
Lemma halted_keeps c s s' : SStep c s s' -> s_mode s = Halted -> s_mode s' = Halted.
Proof. intros H M. exact (proj2 (halted_step _ _ _ M H)). Qed.

Theorem walk_ordered c dec s ss : Walk c dec (s :: ss) -> ordered s (events (s :: ss)).
Proof.
  remember (s :: ss) as l eqn:E. intros W. revert s ss E. induction W as [|s0 ss0 s' W IH H C X]; intros s ss E; injection E as <- <-.
  { constructor; try (intros; contradiction). split; intros [|? ?]; discriminate. }
  specialize (IH _ _ eq_refl). unfold events in *. rewrite along_step. destruct IH as [O S F]. unfold marks.
  destruct (begins_one _ _ _ H) as [B|(q & B & M & Fi & En & _ & _ & D)]; rewrite B.
  - cbn [map app].
    assert (Nh : s_write s' <> WOpen -> s_mode s' = Halted) by exact (si_mode _ _ (step_inv _ _ _ (walk_inv _ _ _ _ W) H)).
    constructor.
    + apply orderly_more; [exact O| |].
      * intros q I. destruct (finish_marks _ _ _ I) as [(? & ? & A & _)|[A|A]]; discriminate.
      * intros q r I Ow. destruct (finish_marks _ _ _ I) as [(? & ? & A & J)|[A|A]]; try discriminate. injection A as <- <-. exact (ca_says _ _ _ _ C _ _ J Ow).
    + intros q I Ow. apply in_app_iff in I as [I|I]; [|destruct (finish_marks _ _ _ I) as [(? & ? & A & _)|[A|A]]; discriminate].
      destruct (S _ I Ow) as [M|M]; [left; exact (halted_keeps _ _ _ H M)|exact (bodying_keeps _ _ _ _ H M Ow)].
    + intros q r I Cl. apply in_app_iff in I as [I|I]; [exact (halted_keeps _ _ _ H (F _ _ I Cl))|].
      destruct (finish_marks _ _ _ I) as [(? & ? & A & J)|[A|A]]; try discriminate. injection A as <- <-.
      destruct (ca_last _ _ _ _ C _ _ J) as [Nw|[P1 P2]]; [exact (Nh Nw)|]. exfalso. destruct Cl as [Cl|[Cl _]]; unfold HFH1Lifetime.peer_close, HFH1Lifetime.own in Cl; congruence.
  - rewrite Fi, En. cbn [map app]. rewrite ?app_nil_r.
    assert (N1 : forall q0, In (Began q0) (along marks (s0 :: ss0)) -> ~ HFH1Lifetime.own q0) by (intros q0 I Ow; destruct (S _ I Ow); congruence).
    assert (N2 : forall q0 r, In (Ended q0 r) (along marks (s0 :: ss0)) -> ~ closing q0 r) by (intros q0 r I Cl; pose proof (F _ _ I Cl); congruence).
    constructor.
    + apply orderly_start; assumption.
    + intros q0 I Ow. apply in_app_iff in I as [I|[I|[]]]; [destruct (N1 _ I Ow)|]. injection I as <-.
      destruct D as [[M' _]|[_ [M'|[_ P]]]]; auto. destruct (own_stops _ _ Ow P).
    + intros q0 r I Cl. apply in_app_iff in I as [I|[I|[]]]; [destruct (N2 _ _ I Cl)|discriminate].
Qed.

(** What the server has done so far is the beginning of a life that HF
    accepts: closing the connection now completes it.  Once it has closed
    its side, nothing has to be added. *)
Lemma orderly_life evs tail : orderly (evs ++ tail) -> (forall q r, ~ In (Ended q r) tail) -> In HFH1Lifetime.Initiate tail ->
  HFH1Lifetime.server_lifetime Should (evs ++ tail).
Proof.
  intros [A B] N I. split; [exact A|]. intros p q r t E. destruct (B _ _ _ _ E) as [B1 B2]. split; [intros [O _] _; exact (B1 O)|]. intros C. split; [|exact (B2 C)].
  left. clear - E N I. revert p E. induction evs as [|a evs IH]; intros p E.
  - destruct (N q r). cbn in E. rewrite E. apply in_elt.
  - destruct p as [|b p]; injection E as Ea E; [rewrite <- E; apply in_app_iff; auto|exact (IH _ E)].
Qed.
Theorem walk_life c dec s ss : Walk c dec (s :: ss) -> HFH1Lifetime.server_lifetime Should (events (s :: ss) ++ [HFH1Lifetime.Initiate]).
Proof.
  intros W. apply orderly_life; [|intros q r [I|[]]; discriminate|now left].
  apply orderly_more; [exact (od_order _ _ (walk_ordered _ _ _ _ W))|intros q [I|[]]; discriminate|intros q r [I|[]]; discriminate].
Qed.

(** After it has closed its side it begins and finishes nothing. *)
Lemma shut_quiet c s s' : SInv c s -> SStep c s s' -> shut (s_write s) = true -> shut (s_write s') = true /\ begun s s' = [] /\ finished s s' = [].
Proof.
  intros I H W. assert (M : s_mode s = Halted) by (apply (si_mode _ _ I); intros E; rewrite E in W; discriminate).
  destruct (begins_one _ _ _ H) as [B|(q & _ & M' & _)]; [|congruence]. split; [|split; [exact B|]].
  - destruct H; cbn [s_write]; auto; try (match goal with E : s_write s = _ |- _ => rewrite E in W; discriminate end).
  - unfold finished. rewrite M. destruct H; cbn [s_said s_pre]; rewrite ?skip_all; try (destruct (_ && _); reflexivity);
      match goal with E : s_write s = _ |- _ => rewrite E in W; discriminate end.
Qed.
Theorem walk_closed c dec s ss : Walk c dec (s :: ss) -> shut (s_write s) = true -> HFH1Lifetime.server_lifetime Should (events (s :: ss)).
Proof.
  intros W Sh. enough (X : exists a b, events (s :: ss) = a ++ b /\ (forall q r, ~ In (Ended q r) b) /\ In HFH1Lifetime.Initiate b).
  { destruct X as (a & b & E & N & I). rewrite E. apply orderly_life; try assumption. rewrite <- E. exact (od_order _ _ (walk_ordered _ _ _ _ W)). }
  remember (s :: ss) as l eqn:E. revert s ss E Sh. induction W as [|s0 ss0 s' W IH H C X]; intros s ss E Sh; injection E as <- <-; [discriminate|].
  unfold events in *. rewrite along_step. destruct (shut (s_write s0)) eqn:S0.
  - destruct (IH _ _ eq_refl S0) as (a & b & -> & N & I). destruct (shut_quiet _ _ _ (walk_inv _ _ _ _ W) H S0) as (_ & B & F).
    exists a,(b ++ marks s0 s'). split; [now rewrite app_assoc|]. split; [|apply in_app_iff; auto].
    intros q r J. apply in_app_iff in J as [J|J]; [exact (N _ _ J)|]. unfold marks in J. rewrite B, F in J. destruct (finish_marks s0 s' (Ended q r)) as [(? & ? & A & K)|[A|A]]; try discriminate.
    + rewrite F. exact J.
    + rewrite F in K. destruct K.
  - assert (F : finished s0 s' = [] /\ begun s0 s' = []).
    { destruct H; cbn [s_write] in Sh; try congruence; try (destruct cl; discriminate); try discriminate; try (rewrite S0 in Sh; discriminate).
      - split; [unfold finished; cbn [s_said s_pre]; rewrite skip_all; now destruct (pre_final _)|]. unfold begun, fresh_entry. cbn [s_mode s_log]. rewrite skip_all. now destruct (s_mode s0).
      - rewrite H in S0. discriminate. }
    destruct F as [F B]. exists (along marks (s0 :: ss0)),(marks s0 s'). split; [reflexivity|]. unfold marks. rewrite B, F. cbn [map app]. unfold ending_marks. rewrite Sh, S0. cbn [negb andb app].
    split; [|now left]. intros q r [J|J]; [discriminate|]. destruct (s_end s0), (s_end s'); first [contradiction|destruct J as [J|[]]; discriminate].
Qed.

(** ** The processing of the requests, as it happened *)
Lemma skip_step {A} (l : list A) a : skipn (length l) (l ++ [a]) = [a].
Proof. apply skip_app. Qed.
(** A step finishes a request only where one is open. *)
Definition opened s := pre_final (s_pre s) = false /\
  ((exists q, s_mode s = Bodying q) \/ exists q, nth_error (s_log s) (s_done s) = Some (Took q)).
Lemma finishes_one c s s' : SStep c s s' ->
  finished s s' = [] /\ s_done s' = s_done s /\ s_pre s' = s_pre s \/
  finished s s' = [] /\ s_done s' = s_done s /\ pre_final (s_pre s) = false /\ pre_final (s_pre s') = false /\ s_pre s' <> [] /\ s_log s' = s_log s /\ s_mode s' = s_mode s \/
  begun s s' = [] /\ s_log s' = s_log s /\ s_done s' = S (s_done s) /\ s_pre s' = [] /\ (s_mode s' = Halted \/ s_mode s' = s_mode s) /\
    (exists a, nth_error (s_log s) (s_done s) = Some a /\
      (finished s s' = [] /\ (pre_final (s_pre s) = true \/ forall q, a <> Took q) \/
       exists q r, a = Took q /\ pre_final (s_pre s) = false /\ finished s s' = [(q,r)])) \/
  begun s s' = [] /\ s_log s' = s_log s /\ s_done s' = s_done s /\ (s_mode s' = Halted \/ s_mode s' = s_mode s) /\
    pre_final (s_pre s) = false /\ pre_final (s_pre s') = true /\ exists q r, s_mode s = Bodying q /\ finished s s' = [(q,r)].
Proof.
  intros H.
  destruct H as [y E G|e E Ne|a m z b O R En|m z O R|a ws w k0 cl O L N Rp T Cc Cd To Sa Pf|a ws w O L N Ls Rp Sa Sw Pf|q r t k0 cl O L Mq Dn F Ro T Ir Cc Cl|v u L O|G|G];
    unfold finished; cbn [s_said s_pre s_done s_log s_mode]; rewrite ?skip_all, ?skip_step; cbv beta iota; rewrite ?quiet; auto.
  - right. right. left. split; [unfold begun, fresh_entry; cbn [s_mode s_log]; rewrite skip_all; destruct cl, (s_mode s); reflexivity|]. do 3 (split; [reflexivity|]).
    split; [destruct cl; auto|]. exists a. split; [exact N|]. destruct (pre_final (s_pre s)); [auto|]. rewrite N. destruct a as [q| |]; [right; eauto|left; split; [reflexivity|right; discriminate]..].
  - right. right. left. split; [unfold begun, fresh_entry; cbn [s_mode s_log]; rewrite skip_all; destruct (s_mode s); reflexivity|]. do 3 (split; [reflexivity|]).
    split; [auto|]. exists a. split; [exact N|]. rewrite Pf, N. destruct a as [q| |]; [right; eauto|left; split; [reflexivity|right; discriminate]..].
  - rewrite F, Mq. unfold pre_final in *. rewrite existsb_app, F. cbn [existsb fst orb negb andb]. rewrite orb_false_r. destruct (interim (rsp_status r)) eqn:I; cbn [negb andb].
    + right. left. repeat split; auto; [destruct (s_pre s); discriminate|]. destruct (Ir eq_refl) as (_ & _ & ->). reflexivity.
    + right. right. right. split; [unfold begun; rewrite Mq; reflexivity|]. do 2 (split; [reflexivity|]). split; [destruct cl; auto|]. do 2 (split; [reflexivity|]). eauto.
Qed.

Lemma answers_past (l : list entry) n q : all_taken l -> nth_error l n = Some q -> exists r, q = Took r.
Proof. intros A N. exact (proj1 (Forall_forall _ _) A _ (nth_error_In _ _ N)). Qed.

Record paced_as s (sch : list HFPipe.event) (n : nat) : Prop := {
  pa_body : forall q, s_mode s = Bodying q -> s_done s = length (s_log s);
  pa_next : forall i q, nth_error (s_log s) i = Some (Took q) -> i <= s_done s;
  pa_open : opened s -> sch = HFPipe.serial (s_done s) ++ [HFPipe.Start (s_done s)] /\ n = S (s_done s);
  pa_early : pre_final (s_pre s) = true -> sch = HFPipe.serial (S (s_done s)) /\ n = S (s_done s);
  pa_ready : s_mode s = Reading \/ s_mode s = Passing -> s_done s = length (s_log s) -> s_pre s = [] -> all_taken (s_log s) ->
    sch = HFPipe.serial (s_done s) /\ n = s_done s;
  pa_all : exists k, sch = HFPipe.serial k /\ n = k \/
    sch = HFPipe.serial k ++ [HFPipe.Start k] /\ n = S k }.
Definition paced s ss := paced_as s (schedule (s :: ss)) (length (begun_in (s :: ss))).
Lemma grows_one c s s' : SStep c s s' ->
  s_log s' = s_log s /\ (begun s s' = [] /\ (s_mode s' = s_mode s \/ s_mode s' = Halted \/ s_mode s = Passing /\ s_mode s' = Reading) \/
    exists q, begun s s' = [q] /\ s_mode s = Reading /\ s_mode s' = Bodying q) \/
  exists a, s_log s' = s_log s ++ [a] /\ s_done s' = s_done s /\ s_pre s' = s_pre s /\ finished s s' = [] /\ (forall q, s_mode s' <> Bodying q) /\
    (begun s s' = [] /\ s_mode s = Reading /\ (forall q, a <> Took q) \/
     exists q, a = Took q /\ (begun s s' = [q] /\ s_mode s = Reading \/ begun s s' = [] /\ s_mode s = Bodying q)).
Proof.
  intros H. destruct H as [y E G|e E Ne|a m z b O R En|m z O R|a ws w k0 cl O L N Rp T Cc Cd To Sa Pf|a ws w O L N Ls Rp Sa Sw Pf|q r t k0 cl O L Mq Dn F Ro T Ir Cc Cl|v u L O|G|G];
    unfold begun, fresh_entry, finished; cbn [s_mode s_log s_done s_pre s_said]; rewrite ?skip_all, ?skip_step; cbv beta iota; rewrite ?quiet.
  3: { right. exists a. do 4 (split; [reflexivity|]).
    inversion R as [|q r c0 m0 z0 Rq D|st a0 m0 z0 r F D| |z0 a0 B| |q r c0 m0 z0 Rq D|]; subst.
    - split; [destruct D as [->|[-> _]]; discriminate|]. right. exists q. split; [reflexivity|]. left. destruct D as [->|[-> _]]; auto.
    - split; [destruct D as [[_ [->| ->]]|[_ ->]]; discriminate|]. left. split; [destruct D as [[_ [->| ->]]|[_ ->]]; reflexivity|]. split; [auto|discriminate].
    - split; [discriminate|]. left. repeat split; auto. discriminate.
    - split; [destruct D as [->|[-> _]]; discriminate|]. right. exists q. auto. }
  3: { left. split; [reflexivity|]. inversion R as [| | |z0 r P| |q z0 Hq| |q z0]; subst; [left; destruct (s_mode s); auto|auto 6|right; eauto|auto]. }
  all: left; split; [reflexivity|]; left; split; [destruct (s_mode s); try destruct cl; reflexivity|]; try destruct cl; auto.
Qed.

Theorem walk_paced c dec s ss : Walk c dec (s :: ss) -> paced s ss.
Proof.
  remember (s :: ss) as l eqn:E. intros W. revert s ss E. induction W as [|s0 ss0 s' W IH H C X]; intros s ss E; injection E as <- <-.
  { unfold paced. constructor; cbn; try discriminate.
    - intros i q N. destruct i; discriminate N.
    - intros [_ [[q Q]|[q Q]]]; discriminate Q.
    - auto.
    - exists 0. auto. }
  specialize (IH _ _ eq_refl). destruct IH as [Bd Nx Op Er Rd (k & All)].
  assert (Sc : schedule (s' :: s0 :: ss0) = schedule (s0 :: ss0) ++ turns s0 s') by reflexivity.
  assert (Bg : length (begun_in (s' :: s0 :: ss0)) = length (begun_in (s0 :: ss0)) + length (begun s0 s')) by (unfold begun_in; rewrite along_step; apply length_app).
  unfold turns in Sc.
  cut (forall S0 S1 n0 n1, S0 = schedule (s0 :: ss0) -> S1 = schedule (s' :: s0 :: ss0) -> n0 = length (begun_in (s0 :: ss0)) -> n1 = length (begun_in (s' :: s0 :: ss0)) -> paced_as s' S1 n1).
  { intros Y. exact (Y _ _ _ _ eq_refl eq_refl eq_refl eq_refl). }
  intros S0 S1 n0 n1 E1 E2 E3 E4. rewrite <- E1, <- E2 in Sc. rewrite <- E3, <- E4 in Bg. rewrite <- E1, <- E3 in *. clear E1 E2 E3 E4 W X.
  destruct (grows_one _ _ _ H) as [(Lg & G)|(a & Lg & Dn & Pr & Fi & Nb & G)].
  - destruct G as [(B & Mo)|(q & B & M & M')].
    + destruct (finishes_one _ _ _ H) as [(F & Dn & Pr)|[(F & Dn & P1 & P2 & P3 & _ & Me)|[(_ & _ & Dn & Pr & Mo' & a & N & F)|(_ & _ & Dn & Mo' & P1 & P2 & q & r & M & F)]]].
      * rewrite B, F in Sc. rewrite B in Bg. cbn in Sc, Bg. rewrite app_nil_r in Sc. rewrite Nat.add_0_r in Bg.
        constructor; unfold opened; rewrite ?Sc, ?Bg, ?Lg, ?Dn, ?Pr.
        -- intros q M. destruct Mo as [Mo|[Mo|[_ Mo]]]; rewrite Mo in M; try discriminate M. exact (Bd _ M).
        -- exact Nx.
        -- intros [P O]. apply Op. split; [exact P|]. destruct O as [[q M]|O]; [|auto]. destruct Mo as [Mo|[Mo|[_ Mo]]]; rewrite Mo in M; try discriminate M. eauto.
        -- exact Er.
        -- intros M. apply Rd. destruct Mo as [Mo|[Mo|[Mo _]]]; [rewrite <- Mo; exact M|rewrite Mo in M; destruct M; discriminate|auto].
        -- eauto.
      * rewrite B, F in Sc. rewrite B in Bg. cbn in Sc, Bg. rewrite app_nil_r in Sc. rewrite Nat.add_0_r in Bg.
        constructor; unfold opened; rewrite ?Sc, ?Bg, ?Lg, ?Dn, ?Me, ?P2.
        -- exact Bd.
        -- exact Nx.
        -- intros [_ O]. apply Op. split; assumption.
        -- discriminate.
        -- intros _ _ Z. contradiction.
        -- eauto.
      * assert (Lt : s_done s0 < length (s_log s0)) by (apply nth_error_Some; congruence).
        assert (Nm : forall q, s_mode s' <> Bodying q).
        { intros q M. destruct Mo' as [Mo'|Mo']; rewrite Mo' in M; [discriminate|]. rewrite (Bd _ M) in Lt. lia. }
        assert (No : forall q, nth_error (s_log s0) (S (s_done s0)) <> Some (Took q)) by (intros q Q; pose proof (Nx _ _ Q); lia).
        rewrite B in Sc, Bg. cbn in Sc, Bg. rewrite Nat.add_0_r in Bg.
        constructor; unfold opened; rewrite ?Bg, ?Lg, ?Dn, ?Pr.
        -- intros q M. destruct (Nm q M).
        -- intros i q Q. pose proof (Nx _ _ Q). lia.
        -- intros [_ [[q M]|[q Q]]]; [destruct (Nm q M)|destruct (No q Q)].
        -- discriminate.
        -- intros _ L _ T. destruct (answers_past _ _ _ T N) as [q ->]. destruct F as [(F & [P|P])|(q0 & r & _ & P & F)]; [|destruct (P q eq_refl)|].
           ++ rewrite Sc, F. cbn. rewrite app_nil_r. exact (Er P).
           ++ destruct Op as [O1 O2]; [split; [exact P|eauto]|]. rewrite Sc, F, O1, HFPipe.serial_app, <- app_assoc. auto.
        -- destruct F as [(F & _)|(q0 & r & -> & P & F)].
           ++ rewrite Sc, F. cbn. rewrite app_nil_r. eauto.
           ++ destruct Op as [O1 O2]; [split; [exact P|eauto]|]. exists (S (s_done s0)). left. rewrite Sc, F, O1, HFPipe.serial_app, <- app_assoc. auto.
      * destruct Op as [O1 O2]; [split; [exact P1|eauto]|].
        assert (Sd : S1 = HFPipe.serial (S (s_done s0))) by (rewrite Sc, B, F, O1, HFPipe.serial_app, <- app_assoc; reflexivity).
        rewrite B in Bg. cbn in Bg. rewrite Nat.add_0_r in Bg.
        constructor; unfold opened; rewrite ?Sd, ?Bg, ?Lg, ?Dn, ?P2.
        -- intros q0 _. exact (Bd _ M).
        -- exact Nx.
        -- intros [Z _]. discriminate Z.
        -- auto.
        -- intros _ _ Z. rewrite Z in P2. discriminate P2.
        -- eauto.
    + destruct (ca_turn _ _ _ _ C) as (D0 & P0 & T0); [rewrite B; discriminate|]. destruct Rd as [R1 R2]; auto.
      destruct (begins_one _ _ _ H) as [B'|(q' & B' & _ & F & _ & Dn & Pr & _)]; [congruence|].
      assert (Sd : S1 = HFPipe.serial (s_done s0) ++ [HFPipe.Start (s_done s0)]) by (rewrite Sc, B, F, R1, D0; reflexivity).
      rewrite B in Bg. cbn in Bg. rewrite R2, Nat.add_1_r in Bg.
      constructor; unfold opened; rewrite ?Sd, ?Bg, ?Lg, ?Dn, ?Pr, ?P0.
      * auto.
      * exact Nx.
      * auto.
      * discriminate.
      * intros [Z|Z]; congruence.
      * eauto.
  - rewrite Fi in Sc.
    destruct G as [(B & M & Na)|(q & -> & G)].
    + rewrite B in Sc, Bg. cbn in Sc, Bg. rewrite app_nil_r in Sc. rewrite Nat.add_0_r in Bg.
      assert (Nt : forall i q, nth_error (s_log s0 ++ [a]) i = Some (Took q) -> nth_error (s_log s0) i = Some (Took q)).
      { intros i q N. destruct (Nat.lt_ge_cases i (length (s_log s0))) as [L|L]; [rewrite nth_error_app1 in N by exact L; exact N|].
        rewrite nth_error_app2 in N by exact L. destruct (i - length (s_log s0)) as [|n]; [injection N as N; destruct (Na _ N)|destruct n; discriminate N]. }
      constructor; unfold opened; rewrite ?Sc, ?Bg, ?Lg, ?Dn, ?Pr.
      * intros q Q. destruct (Nb _ Q).
      * intros i q N. exact (Nx _ _ (Nt _ _ N)).
      * intros [P [[q Q]|[q Q]]]; [destruct (Nb _ Q)|]. apply Op. split; [exact P|]. right. exists q. exact (Nt _ _ Q).
      * exact Er.
      * intros _ _ _ T. apply Forall_app in T as [_ T]. inversion T as [|? ? [q Q] _]. destruct (Na _ Q).
      * eauto.
    + assert (D0 : s_done s0 = length (s_log s0)).
      { destruct G as [[B M]|[B M]]; [|exact (Bd _ M)]. apply (ca_turn _ _ _ _ C). rewrite B. discriminate. }
      assert (Nx' : forall i q0, nth_error (s_log s0 ++ [Took q]) i = Some (Took q0) -> i <= s_done s0).
      { intros i q0 N. rewrite D0. assert (i < length (s_log s0 ++ [Took q])) by (apply nth_error_Some; congruence). rewrite length_app in *. cbn in *. lia. }
      assert (Ln : s_done s0 = length (s_log s0 ++ [Took q]) -> False) by (rewrite length_app; cbn; lia).
      destruct G as [[B M]|[B M]].
      * destruct (ca_turn _ _ _ _ C) as (_ & P0 & T0); [rewrite B; discriminate|]. destruct Rd as [R1 R2]; auto.
        assert (Sd : S1 = HFPipe.serial (s_done s0) ++ [HFPipe.Start (s_done s0)]) by (rewrite Sc, B, R1, <- D0; reflexivity).
        rewrite B in Bg. cbn in Bg. rewrite R2, Nat.add_1_r in Bg.
        constructor; unfold opened; rewrite ?Sd, ?Bg, ?Lg, ?Dn, ?Pr, ?P0; auto; try discriminate; eauto.
        -- intros q0 Q. destruct (Nb _ Q).
        -- intros _ Z. destruct (Ln Z).
      * rewrite B in Sc, Bg. cbn in Sc, Bg. rewrite app_nil_r in Sc. rewrite Nat.add_0_r in Bg.
        constructor; unfold opened; rewrite ?Sc, ?Bg, ?Lg, ?Dn, ?Pr; auto; eauto.
        -- intros q0 Q. destruct (Nb _ Q).
        -- intros [P _]. apply Op. split; [exact P|eauto].
        -- intros _ Z. destruct (Ln Z).
Qed.

(** One request after the other, the last one perhaps not yet done. *)
Theorem walk_serial c dec s ss : Walk c dec (s :: ss) -> exists k,
  schedule (s :: ss) = HFPipe.serial k /\ length (begun_in (s :: ss)) = k \/
  schedule (s :: ss) = HFPipe.serial k ++ [HFPipe.Start k] /\ length (begun_in (s :: ss)) = S k.
Proof. intros W. exact (pa_all _ _ _ (walk_paced _ _ _ _ W)). Qed.
Theorem walk_process c dec s ss reg : Walk c dec (s :: ss) ->
  HFPipe.MayProcess reg (begun_in (s :: ss)) (schedule (s :: ss)) \/
  exists k, length (begun_in (s :: ss)) = S k /\ HFPipe.MayProcess reg (begun_in (s :: ss)) (schedule (s :: ss) ++ [HFPipe.Finish k]).
Proof.
  intros W. destruct (walk_serial _ _ _ _ W) as (k & [[S L]|[S L]]).
  - left. rewrite S, <- L. apply HFPipe.serial_may.
  - right. exists k. split; [exact L|]. rewrite S, <- app_assoc. change ([HFPipe.Start k] ++ [HFPipe.Finish k]) with [HFPipe.Start k; HFPipe.Finish k].
    rewrite <- HFPipe.serial_app, <- L. apply HFPipe.serial_may.
Qed.
(** What was finished is what the schedule says was finished. *)
Definition is_finish (e : HFPipe.event) := match e with HFPipe.Finish _ => true | _ => false end.
Lemma finish_count ss : length (filter is_finish (schedule ss)) = length (finished_in ss).
Proof.
  unfold schedule, finished_in. induction ss as [|s' [|s t] IH]; [reflexivity|reflexivity|]. rewrite !along_step, filter_app, !length_app, IH. f_equal.
  unfold turns. rewrite filter_app, length_app. replace (filter is_finish (map _ (begun s s'))) with (@nil HFPipe.event) by (induction (begun s s'); auto).
  cbn [length Nat.add]. induction (finished s s') as [|p l IHl]; [reflexivity|]. cbn. now rewrite IHl.
Qed.
Lemma serial_finishes k : length (filter is_finish (HFPipe.serial k)) = k.
Proof. induction k as [|k IH]; [reflexivity|]. rewrite HFPipe.serial_app, filter_app, length_app, IH. cbn. lia. Qed.
(** Once every request that was begun has its final response, the events as
    they happened are a whole schedule: nothing is added to them. *)
Theorem walk_completed c dec s ss reg : Walk c dec (s :: ss) -> length (finished_in (s :: ss)) = length (begun_in (s :: ss)) ->
  HFPipe.MayProcess reg (begun_in (s :: ss)) (schedule (s :: ss)).
Proof.
  intros W E. rewrite <- finish_count in E. destruct (walk_serial _ _ _ _ W) as (k & [[S L]|[S L]]); rewrite S, L in *.
  - rewrite <- L. apply HFPipe.serial_may.
  - rewrite filter_app, length_app, serial_finishes in E. cbn in E. lia.
Qed.
(** Between two requests this is so. *)
Lemma between_done c dec s ss : Walk c dec (s :: ss) -> s_mode s = Reading -> s_done s = length (s_log s) -> s_pre s = [] -> all_taken (s_log s) ->
  length (finished_in (s :: ss)) = length (begun_in (s :: ss)).
Proof.
  intros W M D P A. destruct (pa_ready _ _ _ (walk_paced _ _ _ _ W) (or_introl M) D P A) as [S L]. now rewrite <- finish_count, S, serial_finishes, L.
Qed.
(** Otherwise there is exactly one request without its final response, the
    last. That is so while it is being read or answered, and it stays so if
    the connection ends first. The events are then those of a whole
    schedule of the requests before it, and its beginning; they are no
    [MayProcess] of all the requests, and none is claimed. *)
Theorem walk_unfinished c dec s ss reg : Walk c dec (s :: ss) -> length (finished_in (s :: ss)) <> length (begun_in (s :: ss)) ->
  exists qs q done, begun_in (s :: ss) = qs ++ [q] /\ schedule (s :: ss) = done ++ [HFPipe.Start (length qs)] /\ HFPipe.MayProcess reg qs done /\
    length (finished_in (s :: ss)) = length qs /\ ~ HFPipe.MayProcess reg (begun_in (s :: ss)) (schedule (s :: ss)).
Proof.
  intros W E. rewrite <- finish_count in *. destruct (walk_serial _ _ _ _ W) as (k & [[S L]|[S L]]).
  - rewrite S, serial_finishes in E. congruence.
  - destruct (begun_in (s :: ss)) as [|q qs _] eqn:Q using rev_ind; [discriminate|]. rewrite length_app in L. cbn in L. assert (K : length qs = k) by lia.
    exists qs, q, (HFPipe.serial k). split; [reflexivity|]. split; [now rewrite K|]. split; [rewrite <- K; apply HFPipe.serial_may|].
    split; [rewrite S, filter_app, length_app, serial_finishes; cbn; lia|].
    intros [(_ & _ & B) _]. destruct (B k ltac:(rewrite length_app; cbn; lia)) as (l1 & l2 & l3 & X). rewrite S in X.
    assert (I : In (HFPipe.Finish k) (HFPipe.serial k ++ [HFPipe.Start k])) by (rewrite X; apply in_app_iff; right; right; apply in_app_iff; right; now left).
    apply in_app_iff in I as [I|[I|[]]]; [|discriminate]. apply HFPipe.in_serial in I as (i & Li & [Z|Z]); [discriminate|]. injection Z as <-. lia.
Qed.
(** The requests begun are the requests in the log, and possibly one whose
    content never came. *)
Definition taken_of (l : list entry) := flat_map (fun a => match a with Took q => [q] | _ => [] end) l.
Lemma taken_app l m : taken_of (l ++ m) = taken_of l ++ taken_of m.
Proof. apply flat_map_app. Qed.
Lemma taken_all qs : taken_of (map Took qs) = qs.
Proof. induction qs as [|q qs IH]; [reflexivity|]. cbn. now rewrite <- IH at 2. Qed.
Theorem walk_begun c dec s ss : Walk c dec (s :: ss) ->
  (s_mode s = Reading \/ s_mode s = Passing -> begun_in (s :: ss) = taken_of (s_log s)) /\
  (forall q, s_mode s = Bodying q -> begun_in (s :: ss) = taken_of (s_log s) ++ [q]) /\
  (begun_in (s :: ss) = taken_of (s_log s) \/ exists q, begun_in (s :: ss) = taken_of (s_log s) ++ [q]).
Proof.
  remember (s :: ss) as l eqn:E. intros W. revert s ss E. induction W as [|s0 ss0 s' W IH H C X]; intros s ss E; injection E as <- <-.
  { cbn. repeat split; auto. discriminate. }
  destruct (IH _ _ eq_refl) as (R & Bd & Al).
  assert (Bg : begun_in (s' :: s0 :: ss0) = begun_in (s0 :: ss0) ++ begun s0 s') by apply along_step.
  rewrite Bg. clear Bg W C X IH.
  destruct (grows_one _ _ _ H) as [(Lg & G)|(a & Lg & _ & _ & _ & Nb & G)]; rewrite Lg.
  - destruct G as [(B & Mo)|(q & B & M & M')]; rewrite B; rewrite ?app_nil_r.
    + split; [|split; [|exact Al]].
      * intros M. apply R. destruct Mo as [Mo|[Mo|[Mo _]]]; [rewrite <- Mo; exact M|rewrite Mo in M; destruct M; discriminate|auto].
      * intros q M. destruct Mo as [Mo|[Mo|[_ Mo]]]; rewrite Mo in M; try discriminate M. exact (Bd _ M).
    + rewrite (R (or_introl M)), M'. split; [intros [Z|Z]; discriminate Z|]. split; [intros q0 [= <-]; reflexivity|eauto].
  - assert (Eq : begun_in (s0 :: ss0) ++ begun s0 s' = taken_of (s_log s0 ++ [a])).
    { rewrite taken_app. destruct G as [(-> & M & Na)|(q & -> & [[-> M]|[-> M]])].
      - rewrite (R (or_introl M)). destruct a as [q| |]; [destruct (Na q eq_refl)|reflexivity|reflexivity].
      - rewrite (R (or_introl M)). reflexivity.
      - rewrite (Bd _ M). apply app_nil_r. }
    split; [auto|]. split; [|auto]. intros q M. destruct (Nb _ M).
Qed.

(** ** All of it, for one run *)
Record duties (c : scfg) (dec : dec_t) (s : sconn) (ss : list sconn) : Prop := {
  (** refusals are framed for the method that is fixed, and no limit is
      met without its ground; *)
  du_refusals : RfcRefusalPath c (s :: ss);
  (** the 100, or a final response, is sent while the header section is
      still alone, and early decisions are the program's own; *)
  du_expects : EPath c dec BySent (s :: ss);
  (** the order of requests, responses and closing: complete once the
      server closes, and as it stands when it has closed; *)
  du_life : HFH1Lifetime.server_lifetime Should (events (s :: ss) ++ [HFH1Lifetime.Initiate]);
  du_closed : shut (s_write s) = true -> HFH1Lifetime.server_lifetime Should (events (s :: ss));
  (** the processing as it happened. When every request begun has its final
      response, these very events are a whole schedule; otherwise only the
      last request lacks its end, and the events before its beginning are
      one of the others. ([du_process]: as if it had ended.) *)
  du_completed : forall reg, length (finished_in (s :: ss)) = length (begun_in (s :: ss)) -> HFPipe.MayProcess reg (begun_in (s :: ss)) (schedule (s :: ss));
  du_unfinished : forall reg, length (finished_in (s :: ss)) <> length (begun_in (s :: ss)) ->
    exists qs q done, begun_in (s :: ss) = qs ++ [q] /\ schedule (s :: ss) = done ++ [HFPipe.Start (length qs)] /\ HFPipe.MayProcess reg qs done /\
      length (finished_in (s :: ss)) = length qs /\ ~ HFPipe.MayProcess reg (begun_in (s :: ss)) (schedule (s :: ss));
  du_process : forall reg, HFPipe.MayProcess reg (begun_in (s :: ss)) (schedule (s :: ss)) \/
    exists k, length (begun_in (s :: ss)) = S k /\ HFPipe.MayProcess reg (begun_in (s :: ss)) (schedule (s :: ss) ++ [HFPipe.Finish k]);
  (** the requests of all this: those in the record, and one more if its
      content never came. *)
  du_begun : begun_in (s :: ss) = taken_of (s_log s) \/ exists q, begun_in (s :: ss) = taken_of (s_log s) ++ [q] }.
Theorem walk_gives c dec s ss : LimitsOk (k_lim c) -> Walk c dec (s :: ss) -> duties c dec s ss.
Proof.
  intros L W. constructor.
  - now apply walk_refusals with (dec := dec).
  - now apply walk_expects.
  - eapply walk_life. exact W.
  - now apply (walk_closed _ _ _ _ W).
  - intros reg. exact (walk_completed _ _ _ _ reg W).
  - intros reg. exact (walk_unfinished _ _ _ _ reg W).
  - intros reg. exact (walk_process _ _ _ _ reg W).
  - apply (walk_begun _ _ _ _ W).
Qed.
