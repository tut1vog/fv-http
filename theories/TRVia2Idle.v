(** * SD-2.0-VII: a response that answers no request, on an HTTP/2 stream

    The origin has taken no request and says 408 on its own; the
    intermediary has sent it one, and gives what it reads as the response
    on stream 1.

    - [idle2_run]: this is an execution;
    - [idle2_unknown]: nothing in it contradicts itself, so it is not out
      of step; and whose response that was is not known, so it is not in
      step either.  [TRVia2Ex.turned_wrong] is the other case: there the
      cause is known, and it is another request. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx
  HFXRun HFXInst HFXProxy HFXHops HFXLink HFXWhole HFXPairEx HFXOctets HFH2Control HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Front HFXH2Ex HFXH2PairEx QARead QAPair TRWholeEx TRSafe TRBook TRSurplusEx TRCommon TRHop TRNumber TROrigin TRActualEx TRCheck TRObserve TRStreams HSH2Proj TRLinkedEx TRGate TRVia2 TRVia2Ex.
From FvHttp Require HFH2Frames HFH2Message.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Set Default Goal Selector "!".
Local Abbreviation F := (h2_front lim top).
Local Abbreviation InStep_ := (InStep2 lim top).
Local Abbreviation All_ := (All2 lim top).

Definition its : bytes := map o [8; 3] ++ B "408".
Definition one_408 := pass_ Server 0 (head_ 1 4 its) ++ pass_ Server 0 (data_ 1 1 (B "hello")).
Definition ans4 : answer2 := ([(B ":status", B "408")], B "hello", []).
Definition replies4 : list wev := match drive (ends_in two_asks) one_408 with Some (es, _) => es | None => [] end.
Definition last4 : wst := match drive (ends_in two_asks) one_408 with Some (_, s) => s | None => wst0 end.
Definition passer : program F := mkProgram F (fun v q => v = HWhole (fields2 q) [] []) (fun _ => False) (fun h x => (exists hd, h_view h = Arriving hd) /\ snd x = ans4) (fun _ _ => False) (fun _ => False).
Definition hand_i := mkHand 0 0 0 qa (Arriving late_h).
Definition idle2 (m : bytes) : list (pev F) := (downs (told two_asks) ++ [@PHold F 1 (HWhole (fields2 qa) [] []); @POpen F;
   @PSend F 0 (XcStart 0 qa ga 0) (Some 0); @PUp F 0 (XcWrite ga); @PUp F 0 (XsTake 0 (Idled m) 0 0 Halted true); @PUp F 0 (XsAnswer 0 [late_g] true); @PUp F 0 (XsWrite late_t); @PUp F 0 (XcArrive late_t);
   @PPick F hand_i] ++ [@PGive F (HGive 1 0 ans4) [OfHand 0]]) ++ downs replies4.
Lemma ans4_renders : Renders ans4 [HFH2Frames.Head false [(B ":status", B "408")]; HFH2Frames.Chunk true (B "hello")].
Proof.
  unfold Renders, ans4. replace (interim_fields [(B ":status", B "408")]) with false by (vm_compute; reflexivity). eexists _, _. split; [reflexivity|]. do 2 (split; [reflexivity|]).
  intros [|x [|y [|z l1]]] v l2 E; try discriminate E; injection E; intros; subst; cbn; split; intros H; congruence || reflexivity || discriminate H || idtac.
  all: match goal with X : _ ++ _ :: _ = [] |- _ => destruct (app_cons_not_nil _ _ _ (eq_sym X)) end.
Qed.
Ltac yes ::= first [reflexivity | discriminate | left; reflexivity | exact fine_a | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Ltac upi e tac := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b [?b0]) |- _ => let X := fresh "X" in let b' := eval vm_compute in (xapply e b0) in assert (X : XStep cx origin_idle b0 e b'); [tac|
    let R' := fresh "R" in pose proof (PR_step F G c d hst0 _ _ _ _ R (PS_up F G c d t b [] b0 e b' [] X eq_refl)) as R'; clear R X; cbn [app List.length] in R'] end.
Lemma idle2_run m : HFDuplex.AnswersFor [] m -> exists s, PRun (F := F) passer cx origin_idle hst0 (idle2 m) s.
Proof.
  intros Am. pose proof (PR_here F passer cx origin_idle hst0) as R.
  assert (D : drive wst0 two_asks = Some (told two_asks, ends_in two_asks)).
  { assert (G : goes two_asks = true) by (vm_compute; reflexivity). unfold told, ends_in, goes in *. destruct (drive wst0 two_asks) as [[? ?]|]; [reflexivity|discriminate G]. }
  apply (acts_down _ _ _ _ _ _ _ _ _ _ _ R) in D; [|intros i; apply nothing_said; vm_compute; reflexivity]. clear R. cbn [app] in D. fold (downs (told two_asks)) in D.
  hold2 1 (HWhole (fields2 qa) [] []). open2.
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b [?b1]) |- _ => let X := fresh "X" in let b' := eval vm_compute in (xapply (XcStart 0 qa ga 0) b1) in assert (X : XStep cx origin_idle b1 (XcStart 0 qa ga 0) b');
    [match b1 with (?k, ?s) => refine (x_start cx origin_idle k s qa _ _ _ _ _ _ _) end; yes|];
    let Y := fresh "Y" in assert (Y : MadeOf G t (Some 0) qa) by (eexists _, _; split; [vm_compute; reflexivity|reflexivity]);
    pose proof (PR_step F G c d hst0 _ _ _ _ R (PS_send F G c d t b [] b1 (XcStart 0 qa ga 0) b' [] (mkQinst 0 qa ga 0) (Some 0) X eq_refl Y)) as R'; clear R X Y; cbn [app List.length] in R' end.
  upi (XcWrite ga) ltac:(match goal with |- XStep ?c ?d (?k, ?s) (XcWrite ?v) _ => refine (x_write c d k s v _ _ _ _) end; yes).
  upi (XsTake 0 (Idled m) 0 0 Halted true) ltac:(idtac).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|repeat split; vm_compute; lia].
    split; [reflexivity|]. split; [exact (R1_idle _ _ _ [] m eq_refl)|]. exact (E_idle origin_idle EOpen [] m eq_refl I Am). }
  destruct (idle_framed [] m eq_refl Am) as [Nh Nc].
  assert (Wr : HFDuplex.Wrote m false [late_r] late_t false CClose).
  { apply (wrote_method (B "GET") m false false); [| |discriminate|exact (W_final _ _ _ _ _ late_text eq_refl ltac:(discriminate))]; destruct (refused_framing m 408 ltac:(cbn; tauto)) as [T N]; cbn [rsp_status late_r]; [rewrite T; reflexivity|rewrite N; vm_compute (no_body _ _); symmetry; destruct (bytes_eqb m s_HEAD) eqn:E; [apply bytes_eqb_eq in E; contradiction|reflexivity]]. }
  upi (XsAnswer 0 [late_g] true) ltac:(idtac).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|].
    - split; [reflexivity|]. split; [reflexivity|]. exists (Idled m), CClose. split; [reflexivity|]. split; [exists late_r, false; split; [reflexivity|]; split; [reflexivity|exact Wr]|]. split; [discriminate|]. split; [auto|]. split; [auto|]. split; [intros _ _; vm_compute; reflexivity|]. split; [discriminate|discriminate].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Idled m). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ Wr) as (us & C & E). pose proof (cut_len _ _ _ C) as L. destruct us as [|u [|]]; try discriminate L. cbn in E. rewrite app_nil_r in E. subst u. exact C. }
  upi (XsWrite late_t) ltac:(idtac).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|exists []; reflexivity]. split; [exists []; reflexivity|auto]. }
  upi (XcArrive late_t) ltac:(match goal with |- XStep ?c ?d (?k, ?s) (XcArrive ?v) _ => refine (x_arrive c d k s v _ _ _) end; yes).
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => assert (R1 : PRun G c d hst0 (t ++ [@PPick F hand_i]) (mkPst (F := F) b u)) end.
  { refine (PR_step F _ _ _ hst0 _ _ _ _ ltac:(eassumption) (PS_pick F _ _ _ _ _ _ hand_i _)). eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|]. split; [discriminate|]. do 2 (split; [vm_compute; reflexivity|]).
    pose proof (resp_exec_sound rlenient false 200 (B "GET") late_t late_r [] CClose ltac:(vm_compute; reflexivity)) as W. exact (rsp_part_less _ _ _ [] _ (HFGiven.rsp_part_whole _ _ _ _ _ _ W)). }
  match type of R1 with PRun ?G ?c ?d _ ?t (mkPst (Hst ?a ?b ?l) ?u) => assert (R2 : PRun (F := F) G c d hst0 (t ++ [@PGive F (HGive 1 0 ans4) [OfHand 0]]) (mkPst (F := F) (Hst a b (l ++ [((1, 0), ans4)])) u)) end.
  { refine (PR_step F _ _ _ hst0 _ _ _ _ R1 (PS_give F _ _ _ _ _ _ _ _ _ _ _ _)); [exact (HS_give lim top _ _ [] 1 ans4)|discriminate|].
    constructor; [|constructor]. exists hand_i. split; [vm_compute; reflexivity|]. split; [exists late_h; reflexivity|reflexivity]. }
  assert (E : drive (ends_in two_asks) one_408 = Some (replies4, last4)).
  { assert (G : match drive (ends_in two_asks) one_408 with Some _ => true | None => false end = true) by (vm_compute; reflexivity). unfold replies4, last4. destruct (drive _ one_408) as [[? ?]|]; [reflexivity|discriminate G]. }
  eexists. unfold idle2. refine (acts_down _ _ _ _ _ _ _ _ _ _ _ _ E _); [|].
  - match type of R2 with PRun _ _ _ _ ?t _ => match goal with |- PRun _ _ _ _ ?t' _ => replace t' with t; [exact R2|] end end. rewrite <- !app_assoc. reflexivity.
  - intros [|[|i]].
    + exists [], []. split; [vm_compute; reflexivity|constructor].
    + exists [], [[HFH2Frames.Head false [(B ":status", B "408")]; HFH2Frames.Chunk true (B "hello")]]. split; [vm_compute; reflexivity|]. constructor; [exact ans4_renders|constructor].
    + exists [], []. split; [vm_compute; reflexivity|constructor].
Qed.
Lemma idle2_ups m c : Up_ok (up_ev c (idle2 m)).
Proof.
  destruct c as [|c]; (split; [apply boundaryb_iff; vm_compute; reflexivity|]); (split; [apply hopb_right; vm_compute; reflexivity|]); (apply endsb_right; [vm_compute; reflexivity|intros g I_; vm_compute in I_; first [contradiction|destruct I_ as [<-|[]]; apply Nat.ltb_lt; vm_compute; reflexivity]]).
Qed.
Lemma idle2_straight m c : Straight_ (up_ev c (idle2 m)).
Proof. destruct c as [|c]; vm_compute; reflexivity. Qed.
Lemma idle2_gives m : gives (idle2 m) = [(((1, 0), ans4), OfHand 0)].
Proof. vm_compute. reflexivity. Qed.
Lemma idle2_uncaused m o : ~ CausedBy F (idle2 m) hand_i o.
Proof. intros (j & z & (a & n & L & _) & _). vm_compute in L. discriminate L. Qed.
Theorem idle2_unknown : exists m s, PRun (F := F) passer cx origin_idle hst0 (idle2 m) s /\ Core (All_ (idle2 m)) /\ ~ Known (All_ (idle2 m)) /\ ~ InStep_ (idle2 m) /\ DeliveredAs2 lim top (idle2 m) 1 0 ans4.
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am). exists m. destruct (idle2_run m Am) as (s & R). exists s. split; [exact R|].
  assert (C : Core (All_ (idle2 m))).
  { apply (via_exact _ _ _ _ _ _ _ R (idle2_straight m)). split; [exact (idle2_ups m)|]. split.
    - intros i k a src h o v I H _ Ca. rewrite idle2_gives in I. destruct I as [I|[]]. injection I as <- <- <- <-. vm_compute in H. injection H as <-. destruct (idle2_uncaused _ _ Ca).
    - intros x src h w c g l s0 I _ H _ _ _ _ Ig _. rewrite idle2_gives in I. destruct I as [I|[]]. injection I as <- <-. vm_compute in H. injection H as <-. vm_compute in Ig. destruct Ig as [Ig|[]]. now injection Ig. }
  assert (U : ~ InStep_ (idle2 m) /\ (Core (All_ (idle2 m)) -> ~ Known (All_ (idle2 m)))).
  { refine (via_unknown lim top _ _ _ _ _ 1 0 ans4 (OfHand 0) hand_i (0, 2, true, true) R (idle2_straight m) _ _ _ (idle2_uncaused m)); [rewrite idle2_gives; now left|vm_compute; reflexivity|vm_compute; reflexivity]. }
  destruct U as [N K]. split; [exact C|]. split; [exact (K C)|]. split; [exact N|].
  exists (kept_units Client 1 (told (two_asks ++ one_408))). assert (E : down_conn lim top (idle2 m) = told (two_asks ++ one_408)) by (vm_compute; reflexivity). rewrite E.
  split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|]. replace (events_of _) with [HFH2Frames.Head false [(B ":status", B "408")]; HFH2Frames.Chunk true (B "hello")] by (vm_compute; reflexivity). exact ans4_renders.
Qed.
