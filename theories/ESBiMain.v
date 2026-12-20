(** * ES-VI-D3, part 3: the method context from the execution
      (ES238–ES240, INV125–INV130)

    ES-VI-D2 validated a delivered response against [meth x], a function
    the environment supplied.  Here [meth] is gone: the method is read
    from the request the same execution delivered on the same stream.

    - [RequestMethod s x g m]: in state [s], [x] is the key of a core
      stream of submission [g], and the request record of [x] has
      processed its header section, which passed [ESReq.req_head] with
      method [m] ([ESReq.HeadOK]).  [rm_unique]: [g] and [m] are
      determined by [s] and [x].  [rm_stable]: once true it stays true
      along the execution.
    - ES239 [bresp_sound]: a validated response delivery [bresp] of a
      step carries the method of its stream's request, which is a
      [RequestMethod] of the state; the response is [ESMsg.RespValid] for
      it.  [delivered_has_method]: every response [ESFrame] delivers is
      checked against such a method (the server cannot respond before
      the request's header section is verified).
    - ES240 [es240]: over every finite run, the joint invariant holds, the
      response direction is an [ESFrame] run (so ES230 applies), and
      every validated response delivery satisfies
      [VerifiedResponse(x, r) ⇒ ∃ g m. RequestMethod(x, g, m) ∧
      RespValid(p, m, r)], with [g] and [m] unique in the final state;
      every delivered request is [ESReq.ReqValid] and its method is the
      same [RequestMethod].
    - INV130 [es240_meth]: ES230's [meth] instantiated with the methods
      the execution itself verified ([bmeth]) gives exactly the validated
      deliveries of ES240.

    Stages (requirement 1 of ES-VI-D3): [HeadVerified], [BodyInTransit],
    [ReqComplete], [RespStarted], [RespComplete].  A started response
    implies a verified head ([resp_needs_head]); nothing requires the
    request to be complete (see [ESBiWitness.bw_early]). *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESMuxMain ESFlow INVFlow
  ESFrame INVFrame ESFrameMain ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi.
Import ListNotations.

Section Main.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W : nat.


Definition core_of (s : bstate Q D E) : list strm := mstr (core (base (fl (bx s)))).

(** ** ES238: submission, stream identity, request method *)

Definition RequestMethod (s : bstate Q D E) (x : key) (g : nat) (m : bytes) : Prop :=
  (exists t, In t (core_of s) /\ skey t = x /\ ssub t = g) /\
  exists y, qfind (bqs s) x = Some y /\ qsub y = g /\ qph y <> RHead /\ HeadOK p (mhead (qacc y)) m.

Lemma qmeth_some y m : qmeth p y = Some m <-> qph y <> RHead /\ HeadOK p (mhead (qacc y)) m.
Proof.
  unfold qmeth. rewrite <- hmeth_iff. destruct (qph y); [|split; [intros H; split; [discriminate|exact H]|intros (_ & H); exact H]..].
  split; [discriminate|intros (N & _); exfalso; exact (N eq_refl)].
Qed.

Lemma rm_iff (s : bstate Q D E) x g m : RequestMethod s x g m <->
  (exists t, In t (core_of s) /\ skey t = x /\ ssub t = g) /\ exists y, qfind (bqs s) x = Some y /\ qsub y = g /\ qmeth p y = Some m.
Proof.
  unfold RequestMethod. split; intros (C & y & Y & G & R); split; auto; exists y; repeat split; auto;
    [apply qmeth_some; auto|apply (proj1 (qmeth_some y m) R)|apply (proj1 (qmeth_some y m) R)].
Qed.

(** ES238: the submission and the method of a stream's request are
    unique. *)
Theorem rm_unique (s : bstate Q D E) x g1 m1 g2 m2 : RequestMethod s x g1 m1 -> RequestMethod s x g2 m2 -> g1 = g2 /\ m1 = m2.
Proof.
  intros (_ & y1 & Y1 & G1 & _ & (q1 & H1 & M1)) (_ & y2 & Y2 & G2 & _ & (q2 & H2 & M2)).
  rewrite Y1 in Y2. injection Y2 as <-. rewrite H1 in H2. injection H2 as <-. split; congruence.
Qed.

(** ES238 / INV126: request record, response record and core stream
    share the key; the core stream with that key is unique and carries
    the request record's submission. *)
Theorem shared_identity (s : bstate Q D E) x y : INVBi.BInv lim p W s -> qfind (bqs s) x = Some y ->
  qkey y = x /\ (exists z, xfind (xss (bx s)) x = Some z) /\
  (exists t, In t (core_of s) /\ skey t = x /\ ssub t = qsub y) /\
  (forall t, In t (core_of s) -> skey t = x -> ssub t = qsub y).
Proof.
  intros I Y. destruct (qfind_in _ _ _ Y) as (Hy & Ky). split; [exact Ky|].
  split.
  - apply xfind_some_iff. rewrite <- (bi_keys _ _ _ _ I), <- Ky. apply in_map. exact Hy.
  - destruct (bi_sub _ _ _ _ I y Hy) as (t0 & Ht0 & Kt0 & Gt0). split; [exists t0; split; [exact Ht0|split; congruence]|].
    intros t Ht Kt. assert (Mi : MInv lim (core (base (fl (bx s))))) by exact (ti_core _ _ (fi_t _ _ (xi_f _ _ (bi_x _ _ _ _ I)))).
    rewrite (key_unique lim _ t t0 Mi Ht Ht0 ltac:(congruence)). exact Gt0.
Qed.

(** ES239: a known method is a [RequestMethod]. *)
Theorem meth_rm (s : bstate Q D E) x m : INVBi.BInv lim p W s -> qmeth_at p (bqs s) x = Some m -> exists g, RequestMethod s x g m.
Proof.
  intros I M. unfold qmeth_at in M. destruct (qfind (bqs s) x) as [y|] eqn:Y; [|discriminate].
  destruct (shared_identity s x y I Y) as (_ & _ & C & _). exists (qsub y). apply rm_iff. split; [exact C|]. exists y. auto.
Qed.

(** ** INV125: stability *)

Lemma qfind_app_none l m z : qfind l z = None -> qfind (l ++ m) z = qfind m z.
Proof. unfold qfind. induction l as [|y l IH]; cbn; [reflexivity|]. destruct (keyeq (qkey y) z); [discriminate|exact IH]. Qed.

Lemma bstep_rec (s : bstate Q D E) e s' l x y : ESBi.bstep lim d0 dec info qd0 qdec p W s e = Some (s', l) -> qfind (bqs s) x = Some y ->
  exists y', qfind (bqs s') x = Some y' /\ qsub y' = qsub y /\ (forall m, qmeth p y = Some m -> qmeth p y' = Some m).
Proof.
  intros H Y. destruct (qfind_in _ _ _ Y) as (Hy & Ky).
  assert (Gen : forall x0 y0 y1, qfind (bqs s) x0 = Some y0 -> qkey y1 = x0 -> qsub y1 = qsub y0 ->
             (forall m, qmeth p y0 = Some m -> qmeth p y1 = Some m) ->
             exists y', qfind (qset (bqs s) x0 y1) x = Some y' /\ qsub y' = qsub y /\ (forall m, qmeth p y = Some m -> qmeth p y' = Some m)).
  { intros x0 y0 y1 Y0 K1 S1 M1. destruct (keyeq x0 x) eqn:Ex.
    - apply keyeq_iff in Ex. rewrite Ex in Y0, K1 |- *. assert (Ey : y0 = y) by congruence. subst y0. exists y1. rewrite (qfind_qset_same _ _ _ _ Y K1). auto.
    - exists y. rewrite qfind_qset_other; [|exact K1|intros C; rewrite C, keyeq_refl in Ex; discriminate]. auto. }
  destruct e as [e0|k f|k|k o n|k]; cbn [ESBi.bstep] in H.
  - unfold bxstep in H. destruct (bx_ok p s e0); [|discriminate]. destruct (xstep _ _ _ _ _ _) as [(x', l0)|]; [|discriminate].
    injection H as <- _. exists y. cbn [bqs]. rewrite (qfind_app _ _ _ _ Y). auto.
  - destruct (qsend_shape s k f s' l H) as (sl & qc & y0 & st' & p' & _ & _ & _ & _ & Y0 & _ & _ & _ & _ & _ & -> & _).
    cbn [bqs]. exact (Gen _ y0 (qs_snd y0 p' f) Y0 (proj2 (qfind_in _ _ _ Y0)) eq_refl (fun m M => M)).
  - destruct (qrecv_shape qdec p s k s' l H) as (sl & qc & f & rest & y0 & st1 & _ & _ & _ & _ & _ & Y0 & _ & _ & _ & Br).
    destruct Br as [(_ & -> & _)|(_ & _ & _ & ro' & e' & ev & blk & _ & Rest)]; [exists y; auto|].
    cbv zeta in Rest. destruct (qmsg (qlate (base (fl (bx s))) (k, sgen sl, xsid f)) y0 ev) as [[r m] evs] eqn:Qm. destruct Rest as (_ & Qs & _). rewrite Qs.
    exact (Gen _ y0 (qs_rcv y0 f r m evs) Y0 (proj2 (qfind_in _ _ _ Y0)) eq_refl (fun mt M => qmsg_meth p y0 f _ ev r m evs mt Qm M)).
  - unfold qupd in H. destruct (slot_at _ k) as [sl|]; [|discriminate]. destruct (nth_error (bqc s) k) as [qc|]; [|discriminate].
    destruct (_ && _ && _); [|discriminate]. destruct o as [sid|].
    + destruct (qfind (bqs s) _) as [y0|] eqn:Y0; [|discriminate]. injection H as <- _.
      cbn [bqs]. exact (Gen _ y0 (qs_upd y0 n) Y0 (proj2 (qfind_in _ _ _ Y0)) eq_refl (fun m M => M)).
    + injection H as <- _. exists y. auto.
  - unfold qarr in H. destruct (slot_at _ k) as [sl|]; [|discriminate]. destruct (nth_error (bqc s) k) as [qc|]; [|discriminate].
    destruct (_ && _); [|discriminate]. destruct (qup qc) as [|(o, n) rest]; [discriminate|]. destruct o as [sid|].
    + destruct (qfind (bqs s) _) as [y0|] eqn:Y0; [|discriminate]. injection H as <- _.
      cbn [bqs]. exact (Gen _ y0 (qs_arr y0 n) Y0 (proj2 (qfind_in _ _ _ Y0)) eq_refl (fun m M => M)).
    + injection H as <- _. exists y. auto.
Qed.

Lemma bstep_core (s : bstate Q D E) e s' l t : ESBi.bstep lim d0 dec info qd0 qdec p W s e = Some (s', l) -> In t (core_of s) ->
  exists t', In t' (core_of s') /\ skey t' = skey t /\ ssub t' = ssub t.
Proof.
  intros H Ht. destruct e as [e0|k f|k|k o n|k]; cbn [ESBi.bstep] in H.
  - unfold bxstep in H. destruct (bx_ok p s e0); [|discriminate].
    destruct (xstep lim d0 dec info (bx s) e0) as [(x', l0)|] eqn:X; [|discriminate]. injection H as <- _.
    exact (xstep_core lim d0 dec info _ _ _ _ t X Ht).
  - destruct (qsend_shape s k f s' l H) as (sl & qc & y0 & st' & p' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & -> & _). exists t. auto.
  - destruct (qrecv_shape qdec p s k s' l H) as (sl & qc & f & rest & y0 & st1 & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
    exists t. unfold core_of. rewrite Bx. auto.
  - unfold qupd in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error (bqc s) k); [|discriminate].
    destruct (_ && _ && _); [|discriminate]. destruct o; [destruct (qfind _ _); [|discriminate]|]; injection H as <- _; exists t; auto.
  - unfold qarr in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error (bqc s) k) as [qc|]; [|discriminate].
    destruct (_ && _); [|discriminate]. destruct (qup qc) as [|(o, n) rest]; [discriminate|].
    destruct o; [destruct (qfind _ _); [|discriminate]|]; injection H as <- _; exists t; auto.
Qed.

(** INV125: a [RequestMethod] stays true along the execution: the method
    of a stream's request, once verified, never changes. *)
Theorem rm_step (s : bstate Q D E) e s' l x g m : ESBi.bstep lim d0 dec info qd0 qdec p W s e = Some (s', l) -> RequestMethod s x g m -> RequestMethod s' x g m.
Proof.
  intros H R. apply rm_iff in R. destruct R as ((t & Ht & Kt & Gt) & y & Y & G & M). apply rm_iff.
  destruct (bstep_core s e s' l t H Ht) as (t' & Ht' & K' & G'). split; [exists t'; split; [exact Ht'|split; congruence]|].
  destruct (bstep_rec s e s' l x y H Y) as (y' & Y' & G1 & M1). exists y'. split; [exact Y'|]. split; [congruence|]. exact (M1 m M).
Qed.

Theorem rm_run (s : bstate Q D E) es s' ls x g m : ESBi.brun lim d0 dec info qd0 qdec p W s es = Some (s', ls) -> RequestMethod s x g m -> RequestMethod s' x g m.
Proof.
  revert s ls. induction es as [|e es IH]; cbn -[ESBi.bstep]; intros s ls H R.
  - injection H as <- _. exact R.
  - destruct (ESBi.bstep lim d0 dec info qd0 qdec p W s e) as [(s1, l)|] eqn:E1; [|discriminate].
    destruct (ESBi.brun lim d0 dec info qd0 qdec p W s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    exact (IH s1 ls' F (rm_step s e s1 l x g m E1 R)).
Qed.

(** INV127: a stream's method context changes only when a frame of that
    stream's own request is received, and then only from unknown to the
    method of the header section just verified. *)
Lemma qmsg_meth_change y f late ev r m evs : qmsg late y ev = (r, m, evs) -> qmeth p (qs_rcv y f r m evs) <> qmeth p y ->
  qph y = RHead /\ qmeth p y = None.
Proof.
  intros Qm N. destruct (qph y) eqn:Ph.
  { split; [reflexivity|]. unfold qmeth. rewrite Ph. reflexivity. }
  all: exfalso; apply N.
  all: assert (Nh : qph y <> RHead) by (rewrite Ph; discriminate).
  all: destruct (qmsg_head late y ev r m evs Nh Qm) as (Nr & Mh); unfold qmeth; cbn [qs_rcv qph qacc]; rewrite Ph, Mh;
    destruct r; [exfalso; exact (Nr eq_refl)|reflexivity..].
Qed.

Theorem meth_isolation (s : bstate Q D E) e s' l z : ESBi.bstep lim d0 dec info qd0 qdec p W s e = Some (s', l) -> qmeth_at p (bqs s') z <> qmeth_at p (bqs s) z ->
  qmeth_at p (bqs s) z = None /\ exists k f mt, e = BQRecv k /\ bqf l = Some (z, f) /\ bqhead l = Some (z, mt) /\
    qmeth_at p (bqs s') z = Some mt.
Proof.
  intros H N. unfold qmeth_at in *.
  assert (Gen : forall x0 y0 y1, qfind (bqs s) x0 = Some y0 -> qkey y1 = x0 -> qmeth p y1 = qmeth p y0 ->
             match qfind (qset (bqs s) x0 y1) z with Some y => qmeth p y | None => None end =
             match qfind (bqs s) z with Some y => qmeth p y | None => None end).
  { intros x0 y0 y1 Y0 K1 M1. destruct (keyeq x0 z) eqn:Ex.
    - apply keyeq_iff in Ex. rewrite Ex in Y0, K1 |- *. rewrite (qfind_qset_same _ _ _ _ Y0 K1), Y0. exact M1.
    - rewrite qfind_qset_other; [reflexivity|exact K1|intros C; rewrite C, keyeq_refl in Ex; discriminate]. }
  destruct e as [e0|k f|k|k o n|k]; cbn [ESBi.bstep] in H.
  - exfalso. apply N. unfold bxstep in H. destruct (bx_ok p s e0); [|discriminate].
    destruct (xstep _ _ _ _ _ _) as [(x', l0)|]; [|discriminate]. injection H as <- _. cbn [bqs].
    destruct (qfind (bqs s) z) as [y|] eqn:Y; [rewrite (qfind_app _ _ _ _ Y); reflexivity|].
    rewrite (qfind_app_none _ _ _ Y). destruct (qfind (qnew W s e0) z) as [y|] eqn:Fy; [|reflexivity].
    destruct (qfind_in _ _ _ Fy) as (Hy & _). unfold qnew in Hy.
    destruct e0 as [[[[c0 q|k|g k|k sid|k sid r fin|k sid|k]|k sid|k sid rf|k L|k|k sid]| | | | | |]|k f|k];
      try (exfalso; exact Hy). destruct (slot_at (fl (bx s)) k), (fc_at (fl (bx s)) k); try (exfalso; exact Hy).
    destruct Hy as [<-|[]]. reflexivity.
  - exfalso. apply N. destruct (qsend_shape s k f s' l H) as (sl & qc & y0 & st' & p' & _ & _ & _ & _ & Y0 & _ & _ & _ & _ & _ & -> & _).
    cbn [bqs]. exact (Gen _ y0 (qs_snd y0 p' f) Y0 (proj2 (qfind_in _ _ _ Y0)) eq_refl).
  - destruct (qrecv_shape qdec p s k s' l H) as (sl & qc & f & rest & y0 & st1 & _ & _ & _ & _ & _ & Y0 & _ & Bf & _ & Br).
    destruct Br as [(_ & Qs & _)|(_ & _ & _ & ro' & e' & ev & blk & _ & Rest)]; [exfalso; apply N; rewrite Qs; reflexivity|].
    cbv zeta in Rest. destruct (qmsg (qlate (base (fl (bx s))) (k, sgen sl, xsid f)) y0 ev) as [[r m] evs] eqn:Qm. destruct Rest as (_ & Qs & _ & Hd & _). rewrite Qs in N |- *.
    destruct (qfind_in _ _ _ Y0) as (Hy0 & Ky0).
    destruct (keyeq (k, sgen sl, xsid f) z) eqn:Ex.
    + apply keyeq_iff in Ex. subst z. rewrite (qfind_qset_same _ _ y0 (qs_rcv y0 f r m evs) Y0 Ky0) in N |- *. rewrite Y0 in N |- *.
      destruct (qmsg_meth_change y0 f _ ev r m evs Qm N) as (Ph & Mn). split; [exact Mn|].
      destruct (qmeth p (qs_rcv y0 f r m evs)) as [mt|] eqn:Mt; [|rewrite Mn in N; exfalso; exact (N eq_refl)].
      exists k, f, mt. split; [reflexivity|]. split; [exact Bf|]. split; [|reflexivity].
      rewrite Hd. unfold qhd. rewrite Ph, Mt. reflexivity.
    + exfalso. apply N. rewrite (qfind_qset_other _ _ (qs_rcv y0 f r m evs)); [reflexivity|exact Ky0|intros C; rewrite C, keyeq_refl in Ex; discriminate].
  - exfalso. apply N. unfold qupd in H. destruct (slot_at _ k) as [sl|]; [|discriminate].
    destruct (nth_error (bqc s) k) as [qc|]; [|discriminate]. destruct (_ && _ && _); [|discriminate]. destruct o as [sid|].
    + destruct (qfind (bqs s) _) as [y0|] eqn:Y0; [|discriminate]. injection H as <- _.
      cbn [bqs]. exact (Gen _ y0 (qs_upd y0 n) Y0 (proj2 (qfind_in _ _ _ Y0)) eq_refl).
    + injection H as <- _. reflexivity.
  - exfalso. apply N. unfold qarr in H. destruct (slot_at _ k) as [sl|]; [|discriminate].
    destruct (nth_error (bqc s) k) as [qc|]; [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (qup qc) as [|(o, n) rest]; [discriminate|]. destruct o as [sid|].
    + destruct (qfind (bqs s) _) as [y0|] eqn:Y0; [|discriminate]. injection H as <- _.
      cbn [bqs]. exact (Gen _ y0 (qs_arr y0 n) Y0 (proj2 (qfind_in _ _ _ Y0)) eq_refl).
    + injection H as <- _. reflexivity.
Qed.

(** ** ES239: validated responses *)

Theorem bresp_sound (s : bstate Q D E) e s' l x m r : INVBi.BInv lim p W s -> ESBi.bstep lim d0 dec info qd0 qdec p W s e = Some (s', l) -> bresp l = Some (x, m, r) ->
  exists e0 l0 g, e = BX e0 /\ bxl l = Some l0 /\ xstep lim d0 dec info (bx s) e0 = Some (bx s', l0) /\
    xdel l0 = Some (x, r) /\ RespValid p m r /\ qmeth_at p (bqs s) x = Some m /\
    RequestMethod s x g m /\ RequestMethod s' x g m.
Proof.
  intros I H B. pose proof H as H0. destruct e as [e0|k f|k|k o n|k]; cbn [ESBi.bstep] in H.
  2: { unfold qsend in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k); [|discriminate].
       destruct (qfind _ _); [|discriminate]. destruct (cstep _ _); [|discriminate]. destruct (sauto _ _); [|discriminate].
       destruct (_ && _); [|discriminate]. injection H as _ <-. discriminate. }
  2: { unfold qrecv in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k) as [qc|]; [|discriminate].
       destruct (qwq qc); [discriminate|]. destruct (qfind _ _); [|discriminate]. destruct (cstep _ _); [|discriminate].
       destruct (_ && _); [|discriminate]. destruct (_ && _); [|injection H as _ <-; discriminate].
       destruct (qrout _ _ _) as [? ? ev ?|?]; [|injection H as _ <-; discriminate].
       destruct (qmsg _ _ ev) as [[? ?] ?]. injection H as _ <-. discriminate. }
  2: { unfold qupd in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k); [|discriminate].
       destruct (_ && _ && _); [|discriminate]. destruct o; [destruct (qfind _ _); [|discriminate]|]; injection H as _ <-; discriminate. }
  2: { unfold qarr in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k) as [qc|]; [|discriminate].
       destruct (_ && _); [|discriminate]. destruct (qup qc) as [|(o, n) rest]; [discriminate|].
       destruct o; [destruct (qfind _ _); [|discriminate]|]; injection H as _ <-; discriminate. }
  unfold bxstep in H. destruct (bx_ok p s e0); [|discriminate].
  destruct (xstep lim d0 dec info (bx s) e0) as [(x', l0)|] eqn:X; [|discriminate]. injection H as <- <-.
  cbn [bresp bxl bx] in B |- *. unfold bresp_of in B. destruct (xdel l0) as [[x1 r1]|] eqn:Dl; [|discriminate].
  destruct (qmeth_at p (bqs s) x1) as [m1|] eqn:M; [|discriminate]. destruct (resp_check p m1 r1) eqn:C; [|discriminate].
  injection B as <- <- <-. apply resp_check_iff in C. destruct (meth_rm s x1 m1 I M) as (g & R).
  exists e0, l0, g. split; [reflexivity|]. split; [reflexivity|]. split; [exact X|]. split; [exact Dl|].
  split; [exact C|]. split; [exact M|]. split; [exact R|]. exact (rm_step s _ _ _ x1 g m1 H0 R).
Qed.

(** Every response [ESFrame] delivers is checked against the verified
    method of its own stream's request: the server cannot have answered
    before that method was known, so there is no fallback, no default
    method, no external context. *)
Theorem delivered_has_method (s : bstate Q D E) e0 s' l l0 x r : INVBi.BInv lim p W s ->
  bxstep lim d0 dec info qd0 p W s e0 = Some (s', l) -> bxl l = Some l0 -> xdel l0 = Some (x, r) ->
  exists m, qmeth_at p (bqs s) x = Some m /\ (bresp l = Some (x, m, r) <-> RespValid p m r).
Proof.
  intros I H Bl Dl. pose proof H as H0. unfold bxstep in H. destruct (bx_ok p s e0) eqn:Ok; [|discriminate].
  destruct (xstep lim d0 dec info (bx s) e0) as [(x', l1)|] eqn:X; [|discriminate]. injection H as <- <-.
  cbn [bxl] in Bl. injection Bl as ->.
  pose proof (binv_step lim d0 dec info qd0 qdec p W s (BX e0) _ _ I H0) as I'.
  destruct (xstep_del lim d0 dec info _ _ _ _ _ _ X Dl) as (k & Hk).
  destruct (recv_deliver lim d0 dec info _ _ _ _ _ _ Hk Dl) as (sl & xc & f & rest & y & _ & _ & _ & _ & -> & _ & _ & _ & Xs & _).
  destruct (deliver_complete lim d0 dec info _ _ _ _ _ _ (bi_x _ _ _ _ I) Hk Dl) as (sl' & xc' & y' & _ & _ & _ & Y' & _ & _ & _ & Gs & _).
  destruct (xfind_in _ _ _ Y') as (Hy' & Ky'). rewrite Xs in Hy'.
  destruct (in_xset _ _ _ _ Hy') as [Ey|(_ & Ne)]; [|exfalso; exact (Ne Ky')].
  assert (Sn : sent y' <> []) by (rewrite <- Gs, Ey; cbn; intros C; destruct (got y); discriminate).
  assert (Hy'' : In y' (xss x')) by exact (proj1 (xfind_in _ _ _ Y')).
  destruct (bi_gate _ _ _ _ I' y' Hy'' Sn) as (m & M). cbn [bqs] in M. rewrite Ky' in M.
  assert (M0 : qmeth_at p (bqs s) (k, sgen sl, xsid f) = Some m).
  { unfold qmeth_at in M |- *. destruct (qfind (bqs s) (k, sgen sl, xsid f)) as [y0|] eqn:Y0.
    - rewrite (qfind_app _ _ _ _ Y0) in M. exact M.
    - rewrite (qfind_app_none _ _ _ Y0) in M. destruct (qfind (qnew W s e0) _) as [y1|] eqn:Y1; [|discriminate].
      destruct (qfind_in _ _ _ Y1) as (Hy1 & _). destruct (qnew_fresh W s e0 y1 Hy1) as (_ & _ & _ & _ & _ & _).
      unfold qnew in Hy1. destruct e0 as [[[[c0 q|j|g j|j sid|j sid r0 fin|j sid|j]|j sid|j sid rf|j L|j|j sid]| | | | | |]|j f0|j];
        try (exfalso; exact Hy1). destruct (slot_at (fl (bx s)) j), (fc_at (fl (bx s)) j); try (exfalso; exact Hy1).
      destruct Hy1 as [<-|[]]. discriminate. }
  exists m. split; [exact M0|]. cbn [bresp]. unfold bresp_of. rewrite Dl, M0.
  rewrite <- resp_check_iff. destruct (resp_check p m r); split; intros C; try reflexivity; discriminate.
Qed.

(** ** Request deliveries *)

Lemma bq_no_resp (s : bstate Q D E) e s' l : ESBi.bstep lim d0 dec info qd0 qdec p W s e = Some (s', l) ->
  (forall e0, e <> BX e0) -> bxl l = None /\ bresp l = None /\ bx s' = bx s.
Proof.
  intros H N. destruct e as [e0|k f|k|k o n|k]; cbn [ESBi.bstep] in H; [exfalso; exact (N e0 eq_refl)|..].
  - unfold qsend in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k); [|discriminate].
    destruct (qfind _ _); [|discriminate]. destruct (cstep _ _); [|discriminate]. destruct (sauto _ _); [|discriminate].
    destruct (_ && _); [|discriminate]. injection H as <- <-. auto.
  - unfold qrecv in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k) as [qc|]; [|discriminate].
    destruct (qwq qc); [discriminate|]. destruct (qfind _ _); [|discriminate]. destruct (cstep _ _); [|discriminate].
    destruct (_ && _); [|discriminate]. destruct (_ && _); [|injection H as <- <-; auto].
    destruct (qrout _ _ _) as [? ? ev ?|?]; [|injection H as <- <-; auto].
    destruct (qmsg _ _ ev) as [[? ?] ?]. injection H as <- <-. auto.
  - unfold qupd in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k); [|discriminate].
    destruct (_ && _ && _); [|discriminate]. destruct o; [destruct (qfind _ _); [|discriminate]|]; injection H as <- <-; auto.
  - unfold qarr in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k) as [qc|]; [|discriminate].
    destruct (_ && _); [|discriminate]. destruct (qup qc) as [|(o, n) rest]; [discriminate|].
    destruct o; [destruct (qfind _ _); [|discriminate]|]; injection H as <- <-; auto.
Qed.

(** ES235: a delivered request is valid ([ESReq.ReqValid]); it is the
    reassembly of its stream's own frames; its method is the stream's
    [RequestMethod]. *)
Theorem bqdel_sound (s : bstate Q D E) e s' l x m q : INVBi.BInv lim p W s -> ESBi.bstep lim d0 dec info qd0 qdec p W s e = Some (s', l) ->
  bqdel l = Some (x, m, q) ->
  ReqValid p m q /\ (exists g, RequestMethod s' x g (H2Msg.q_method q)) /\
  exists y, qfind (bqs s') x = Some y /\ qph y = RDone /\ qacc y = m /\ (RDone, m) = mfold nf s0 (qevs y) /\
    mbody m = concat (map dcon (qgot y)).
Proof.
  intros I H Dq. pose proof (binv_step lim d0 dec info qd0 qdec p W s e s' l I H) as I'.
  destruct e as [e0|k f|k|k o n|k]; cbn [ESBi.bstep] in H.
  - unfold bxstep in H. destruct (bx_ok p s e0); [|discriminate]. destruct (xstep _ _ _ _ _ _) as [(x', l0)|]; [|discriminate].
    injection H as _ <-. discriminate.
  - unfold qsend in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k); [|discriminate].
    destruct (qfind _ _); [|discriminate]. destruct (cstep _ _); [|discriminate]. destruct (sauto _ _); [|discriminate].
    destruct (_ && _); [|discriminate]. injection H as _ <-. discriminate.
  - destruct (qrecv_shape qdec p s k s' l H) as (sl & qc & f & rest & y0 & st1 & _ & _ & _ & _ & _ & Y0 & _ & _ & _ & Br).
    destruct Br as [(_ & _ & _ & Dn & _)|(_ & _ & _ & ro' & e' & ev & blk & _ & Rest)]; [rewrite Dn in Dq; discriminate|].
    cbv zeta in Rest. destruct (qmsg (qlate (base (fl (bx s))) (k, sgen sl, xsid f)) y0 ev) as [[r m1] evs] eqn:Qm.
    destruct Rest as (_ & Qs & _ & _ & Dl). rewrite Dl in Dq. apply qdel_iff in Dq as (-> & <- & _ & _ & -> & Rq).
    destruct (qfind_in _ _ _ Y0) as (Hy0 & Ky0).
    assert (Y' : qfind (bqs s') (k, sgen sl, xsid f) = Some (qs_rcv y0 f RDone m evs))
      by (rewrite Qs; exact (qfind_qset_same _ _ y0 (qs_rcv y0 f RDone m evs) Y0 Ky0)).
    destruct (qfind_in _ _ _ Y') as (Hy' & _). destruct (bi_rec _ _ _ _ I' _ Hy') as [_ _ Fo Bo In0].
    cbn [qs_rcv qph qacc qevs qgot] in Fo, Bo, In0.
    split; [split; [exact In0|exact Rq]|]. split.
    + apply (meth_rm s' _ _ I'). unfold qmeth_at. rewrite Y'. unfold qmeth. cbn. exact (accept_hmeth p _ _ _ q Rq).
    + exists (qs_rcv y0 f RDone m evs). split; [exact Y'|]. cbn. split; [reflexivity|]. split; [reflexivity|].
      split; [apply Fo; discriminate|apply Bo; discriminate].
  - unfold qupd in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k); [|discriminate].
    destruct (_ && _ && _); [|discriminate]. destruct o; [destruct (qfind _ _); [|discriminate]|]; injection H as _ <-; discriminate.
  - unfold qarr in H. destruct (slot_at _ k); [|discriminate]. destruct (nth_error _ k) as [qc|]; [|discriminate].
    destruct (_ && _); [|discriminate]. destruct (qup qc) as [|(o, n) rest]; [discriminate|].
    destruct o; [destruct (qfind _ _); [|discriminate]|]; injection H as _ <-; discriminate.
Qed.

(** ** Stages *)

Definition HeadVerified (s : bstate Q D E) (x : key) : Prop := exists m, qmeth_at p (bqs s) x = Some m.
Definition BodyInTransit (s : bstate Q D E) (x : key) : Prop :=
  HeadVerified s x /\ exists y, qfind (bqs s) x = Some y /\ qph y = RBody.
Definition ReqComplete (s : bstate Q D E) (x : key) : Prop :=
  exists y q, qfind (bqs s) x = Some y /\ qph y = RDone /\ req_of p (qacc y) = Some q.
Definition RespStarted (s : bstate Q D E) (x : key) : Prop := exists z, xfind (xss (bx s)) x = Some z /\ sent z <> [].
Definition RespComplete (s : bstate Q D E) (x : key) : Prop := exists z, xfind (xss (bx s)) x = Some z /\ rp z = RDone.

(** A started response needs a verified request header section; a
    complete request has one.  Nothing more is required: a response may
    start, and complete, while the request body is in transit. *)
Theorem resp_needs_head (s : bstate Q D E) x : INVBi.BInv lim p W s -> RespStarted s x -> HeadVerified s x.
Proof.
  intros I (z & Z & Sn). destruct (xfind_in _ _ _ Z) as (Hz & Kz). destruct (bi_gate _ _ _ _ I z Hz Sn) as (m & M).
  exists m. rewrite <- Kz. exact M.
Qed.

Theorem complete_has_head (s : bstate Q D E) x : ReqComplete s x -> HeadVerified s x.
Proof.
  intros (y & q & Y & Ph & Rq). exists (H2Msg.q_method q). unfold qmeth_at. rewrite Y. unfold qmeth. rewrite Ph.
  exact (accept_hmeth p _ _ _ q Rq).
Qed.

(** ** INV129: resets, closing, reopening *)

Lemma mfold_not_head st (L : list dev) : fst st <> RHead -> fst (mfold nf st L) <> RHead.
Proof.
  revert st. induction L as [|e L IH]; intros st N; [exact N|]. apply IH. exact (proj1 (mev_head st e N)).
Qed.

Lemma mfold_head (L : list dev) m : mfold nf s0 L = (RHead, m) -> L = [] /\ m = m0.
Proof.
  destruct L as [|e L]; [intros H; injection H as <-; auto|]. intros H. exfalso.
  assert (N : fst (mev nf s0 e) <> RHead) by (destruct e as [es fs|es d]; cbn; [destruct es|]; discriminate).
  pose proof (mfold_not_head _ L N) as N'. unfold mfold in H. cbn in H. unfold mfold in N'. rewrite H in N'. exact (N' eq_refl).
Qed.

Lemma hmeth_nil : hmeth p [] = None.
Proof. reflexivity. Qed.

(** A frame of a stream the core has reset delivers no request and
    changes no method context. *)
Theorem late_isolation (s : bstate Q D E) k s' l x f : INVBi.BInv lim p W s -> qrecv qdec p s k = Some (s', l) -> bqf l = Some (x, f) ->
  qlate (base (fl (bx s))) x = true -> bqdel l = None /\ forall z, qmeth_at p (bqs s') z = qmeth_at p (bqs s) z.
Proof.
  intros I H Bf Lt. destruct (qrecv_shape qdec p s k s' l H) as (sl & qc & f0 & rest & y0 & st1 & _ & _ & _ & _ & _ & Y0 & _ & Bf0 & _ & Br).
  rewrite Bf in Bf0. injection Bf0 as Ex Ef. subst f0. subst x.
  destruct Br as [(_ & Qs & _ & Dn & _)|(_ & _ & _ & ro' & e' & ev & blk & _ & Rest)]; [split; [exact Dn|intros z; rewrite Qs; reflexivity]|].
  cbv zeta in Rest. rewrite Lt in Rest. destruct (qmsg true y0 ev) as [[r m] evs] eqn:Qm.
  destruct Rest as (_ & Qs & _ & _ & Dl). split.
  - rewrite Dl. unfold qdel. cbn. rewrite andb_false_r. reflexivity.
  - intros z. rewrite Qs. destruct (qfind_in _ _ _ Y0) as (Hy0 & Ky0).
    assert (Same : qmeth p (qs_rcv y0 f r m evs) = qmeth p y0).
    { unfold qmsg in Qm. destruct ev as [v|].
      - injection Qm as <- <- <-. unfold qmeth. cbn [qs_rcv qph qacc]. destruct (qph y0) eqn:Ph; try reflexivity.
        destruct (bi_rec _ _ _ _ I y0 Hy0) as [_ _ Fo _ _]. rewrite Ph in Fo.
        destruct (mfold_head (qevs y0) (qacc y0) (eq_sym (Fo ltac:(discriminate)))) as (_ & ->). reflexivity.
      - injection Qm as <- <- <-. reflexivity. }
    unfold qmeth_at. destruct (keyeq (k, sgen sl, xsid f) z) eqn:Ex.
    + apply keyeq_iff in Ex. rewrite <- Ex. rewrite (qfind_qset_same _ _ y0 (qs_rcv y0 f r m evs) Y0 Ky0), Y0. exact Same.
    + rewrite (qfind_qset_other _ _ (qs_rcv y0 f r m evs)); [reflexivity|exact Ky0|intros C; rewrite C, keyeq_refl in Ex; discriminate].
Qed.

(** On a closed or dropped connection the request direction does not
    move. *)
Theorem dead_slot (s : bstate Q D E) k sl : slot_at (fl (bx s)) k = Some sl -> slive sl = false ->
  (forall f, qsend s k f = None) /\ qrecv qdec p s k = None /\ (forall o n, qupd s k o n = None) /\ qarr s k = None.
Proof.
  intros S L. unfold qsend, qrecv, qupd, qarr. rewrite S, L. cbn [andb].
  split; [intros f; destruct (nth_error _ k); [destruct (qfind _ _); [destruct (cstep _ _); [destruct (sauto _ _)|]|]|]; reflexivity|].
  split; [destruct (nth_error _ k) as [qc|]; [destruct (qwq qc); [|destruct (qfind _ _); [destruct (cstep _ _)|]]|]; reflexivity|].
  split; [intros o n; destruct (nth_error _ k); reflexivity|]. destruct (nth_error _ k); reflexivity.
Qed.

(** Reopening a connection gives the request direction a fresh state
    (decoder [qd0], windows [W], nothing in flight) and a new
    generation: every existing request record of the slot is older, so
    no method context, field block or window of the old connection can
    be reached through a key of the new one. *)
Theorem reopen_isolation (s : bstate Q D E) k s' l sl' : INVBi.BInv lim p W s ->
  ESBi.bstep lim d0 dec info qd0 qdec p W s (BX (XLift (FT (TCore (MOpen k))))) = Some (s', l) ->
  slot_at (fl (bx s')) k = Some sl' -> slive sl' = true ->
  bqs s' = bqs s /\ nth_error (bqc s') k = option_map (fun _ => qc0 qd0 W) (nth_error (bqc s) k) /\
  (forall y, In y (bqs s') -> kslot (qkey y) = k -> kgen (qkey y) < sgen sl').
Proof.
  intros I H S' L'. cbn [ESBi.bstep] in H. unfold bxstep in H. destruct (bx_ok p s _); [|discriminate].
  destruct (xstep lim d0 dec info (bx s) _) as [(x', l0)|] eqn:X; [|discriminate]. injection H as <- _.
  cbn [bqs bqc bx] in *. rewrite app_nil_r. split; [reflexivity|]. split.
  - unfold qlift. rewrite nth_set_nth, Nat.eqb_refl. reflexivity.
  - destruct (xstep_slot lim d0 dec info _ _ _ _ k sl' (bi_x _ _ _ _ I) X S' L') as (sl & S & [(R & _)|(_ & G)]);
      [cbn in R; rewrite Nat.eqb_refl in R; discriminate|].
    intros y Hy K1. assert (Hk : In (qkey y) (map xkey (xss (bx s)))) by (rewrite <- (bi_keys _ _ _ _ I); apply in_map; exact Hy).
    apply in_map_iff in Hk. destruct Hk as (z & Kz & Hz).
    destruct (xinv_gen lim _ z (bi_x _ _ _ _ I) Hz) as (slz & Sz & Gz). rewrite Kz, K1, S in Sz. injection Sz as <-.
    rewrite Kz in Gz. lia.
Qed.

(** ** Runs *)

Lemma brun_label (s0 : bstate Q D E) es s ls l : ESBi.brun lim d0 dec info qd0 qdec p W s0 es = Some (s, ls) -> In l ls ->
  exists es1 si ls1 e si' es2 ls2, ESBi.brun lim d0 dec info qd0 qdec p W s0 es1 = Some (si, ls1) /\
    ESBi.bstep lim d0 dec info qd0 qdec p W si e = Some (si', l) /\ ESBi.brun lim d0 dec info qd0 qdec p W si' es2 = Some (s, ls2).
Proof.
  revert s0 ls. induction es as [|e es IH]; cbn -[ESBi.bstep]; intros s0 ls H Hl.
  - injection H as _ <-. contradiction.
  - destruct (ESBi.bstep lim d0 dec info qd0 qdec p W s0 e) as [(s1, l1)|] eqn:E1; [|discriminate].
    destruct (ESBi.brun lim d0 dec info qd0 qdec p W s1 es) as [(s2, ls2)|] eqn:R; [|discriminate]. injection H as -> <-.
    destruct Hl as [<-|Hl].
    + exists [], s0, [], e, s1, es, ls2. split; [reflexivity|]. split; [exact E1|exact R].
    + destruct (IH s1 ls2 R Hl) as (es1 & si & ls1 & e' & si' & es2 & ls3 & R1 & E2 & R2).
      exists (e :: es1), si, (l1 :: ls1), e', si', es2, ls3. split; [cbn -[ESBi.bstep]; rewrite E1, R1; reflexivity|auto].
Qed.

Definition bxls (ls : list (blbl Q)) : list (xlbl Q) := flat_map (fun l => match bxl l with Some a => [a] | None => [] end) ls.

(** INV130 (projection): the response direction of a bidirectional run
    is an [ESFrame] run. *)
Theorem brun_proj (s : bstate Q D E) es s' ls : ESBi.brun lim d0 dec info qd0 qdec p W s es = Some (s', ls) ->
  exists xes, xrun lim d0 dec info (bx s) xes = Some (bx s', bxls ls).
Proof.
  revert s ls. induction es as [|e es IH]; cbn -[ESBi.bstep]; intros s ls H.
  - injection H as <- <-. exists []. reflexivity.
  - destruct (ESBi.bstep lim d0 dec info qd0 qdec p W s e) as [(s1, l1)|] eqn:E1; [|discriminate].
    destruct (ESBi.brun lim d0 dec info qd0 qdec p W s1 es) as [(s2, ls2)|] eqn:R; [|discriminate]. injection H as <- <-.
    destruct (IH s1 ls2 R) as (xes & Xr). destruct e as [e0|k f|k|k o n|k].
    + cbn [ESBi.bstep] in E1. unfold bxstep in E1. destruct (bx_ok p s e0); [|discriminate].
      destruct (xstep lim d0 dec info (bx s) e0) as [(x', l0)|] eqn:X; [|discriminate]. injection E1 as <- <-.
      exists (e0 :: xes). cbn -[xstep]. rewrite X. cbn [bx] in Xr. rewrite Xr. reflexivity.
    + destruct (bq_no_resp s _ s1 l1 E1 ltac:(intros ? ?; discriminate)) as (Bn & _ & Bx).
      exists xes. cbn [bxls flat_map]. rewrite Bn. cbn [app]. rewrite <- Bx. exact Xr.
    + destruct (bq_no_resp s _ s1 l1 E1 ltac:(intros ? ?; discriminate)) as (Bn & _ & Bx).
      exists xes. cbn [bxls flat_map]. rewrite Bn. cbn [app]. rewrite <- Bx. exact Xr.
    + destruct (bq_no_resp s _ s1 l1 E1 ltac:(intros ? ?; discriminate)) as (Bn & _ & Bx).
      exists xes. cbn [bxls flat_map]. rewrite Bn. cbn [app]. rewrite <- Bx. exact Xr.
    + destruct (bq_no_resp s _ s1 l1 E1 ltac:(intros ? ?; discriminate)) as (Bn & _ & Bx).
      exists xes. cbn [bxls flat_map]. rewrite Bn. cbn [app]. rewrite <- Bx. exact Xr.
Qed.

(** The method context the execution itself produced, as a function of
    the key (the default is never used for a delivered response). *)
Definition bmeth (s : bstate Q D E) (x : key) : bytes := match qmeth_at p (bqs s) x with Some m => m | None => [] end.

Lemma binit_xinit (s : bstate Q D E) : BInit d0 qd0 W s -> XInit d0 (bx s).
Proof. intros (X & _). exact X. Qed.

(** ** ES240 *)

(** Over every finite run from an initial state:
    1. the joint invariant [BInv] (INV121);
    2. the response direction is an [ESFrame] run;
    3. every validated response delivery is valid for a method [m] that
       is the [RequestMethod] of its stream for a submission [g], both
       unique, and ES230's validated delivery with [meth] := [bmeth s]
       delivers the same message;
    4. every delivered request is [ESReq.ReqValid] and its method is its
       stream's [RequestMethod];
    5. a response and a request delivered on the same stream agree on
       the method, in whichever order they were delivered (INV128). *)
Theorem es240 (s0 : bstate Q D E) es s ls : BInit d0 qd0 W s0 -> ESBi.brun lim d0 dec info qd0 qdec p W s0 es = Some (s, ls) ->
  INVBi.BInv lim p W s /\
  (exists xes, xrun lim d0 dec info (bx s0) xes = Some (bx s, bxls ls)) /\
  (forall l x m r, In l ls -> bresp l = Some (x, m, r) ->
     RespValid p m r /\ (exists g, RequestMethod s x g m) /\
     (forall g1 m1 g2 m2, RequestMethod s x g1 m1 -> RequestMethod s x g2 m2 -> g1 = g2 /\ m1 = m2) /\
     exists l0, bxl l = Some l0 /\ xdel l0 = Some (x, r) /\ vdel p (bmeth s) l0 = Some (x, r)) /\
  (forall l x m q, In l ls -> bqdel l = Some (x, m, q) -> ReqValid p m q /\ exists g, RequestMethod s x g (H2Msg.q_method q)) /\
  (forall l l' x m r m' q, In l ls -> In l' ls -> bresp l = Some (x, m, r) -> bqdel l' = Some (x, m', q) -> m = H2Msg.q_method q).
Proof.
  intros Hi H. pose proof (binv_reach lim d0 dec info qd0 qdec p W s0 es s ls Hi H) as I.
  assert (Resp : forall l x m r, In l ls -> bresp l = Some (x, m, r) ->
     RespValid p m r /\ (exists g, RequestMethod s x g m) /\ exists l0, bxl l = Some l0 /\ xdel l0 = Some (x, r)).
  { intros l x m r Hl B. destruct (brun_label s0 es s ls l H Hl) as (es1 & si & ls1 & e & si' & es2 & ls2 & R1 & E1 & R2).
    pose proof (binv_reach lim d0 dec info qd0 qdec p W s0 es1 si ls1 Hi R1) as Ii.
    destruct (bresp_sound si e si' l x m r Ii E1 B) as (e0 & l0 & g & _ & Bl & _ & Dl & V & _ & _ & Rm').
    split; [exact V|]. split; [exists g; exact (rm_run si' es2 s ls2 x g m R2 Rm')|]. exists l0. auto. }
  assert (Req : forall l x m q, In l ls -> bqdel l = Some (x, m, q) -> ReqValid p m q /\ exists g, RequestMethod s x g (H2Msg.q_method q)).
  { intros l x m q Hl Dq. destruct (brun_label s0 es s ls l H Hl) as (es1 & si & ls1 & e & si' & es2 & ls2 & R1 & E1 & R2).
    pose proof (binv_reach lim d0 dec info qd0 qdec p W s0 es1 si ls1 Hi R1) as Ii.
    destruct (bqdel_sound si e si' l x m q Ii E1 Dq) as (V & (g & Rm) & _).
    split; [exact V|]. exists g. exact (rm_run si' es2 s ls2 x g _ R2 Rm). }
  split; [exact I|]. split; [exact (brun_proj s0 es s ls H)|].
  split; [|split; [exact Req|]].
  - intros l x m r Hl B. destruct (Resp l x m r Hl B) as (V & (g & Rm) & l0 & Bl & Dl).
    split; [exact V|]. split; [exists g; exact Rm|]. split; [intros g1 m1 g2 m2; apply rm_unique|].
    exists l0. split; [exact Bl|]. split; [exact Dl|]. unfold vdel. rewrite Dl.
    assert (Bm : bmeth s x = m).
    { unfold bmeth. apply rm_iff in Rm. destruct Rm as (_ & y & Y & _ & M). unfold qmeth_at. rewrite Y, M. reflexivity. }
    rewrite Bm. apply resp_check_iff in V. rewrite V. reflexivity.
  - intros l l' x m r m' q Hl Hl' B Dq. destruct (Resp l x m r Hl B) as (_ & (g & Rm) & _).
    destruct (Req l' x m' q Hl' Dq) as (_ & g' & Rm'). exact (proj2 (rm_unique s x g m g' _ Rm Rm')).
Qed.

(** INV130: ES230 holds for the response direction of every
    bidirectional run, with its [meth] parameter instantiated by the
    methods the run itself verified. *)
Corollary es240_es230 (s0 : bstate Q D E) es s ls : BInit d0 qd0 W s0 -> ESBi.brun lim d0 dec info qd0 qdec p W s0 es = Some (s, ls) ->
  exists xes, xrun lim d0 dec info (bx s0) xes = Some (bx s, bxls ls) /\
    MsgInv lim info (bx s) /\
    (forall l x r, In l (bxls ls) -> vdel p (bmeth s) l = Some (x, r) -> RespValid p (bmeth s x) r /\ xdel l = Some (x, r)).
Proof.
  intros Hi H. destruct (brun_proj s0 es s ls H) as (xes & Xr). exists xes. split; [exact Xr|].
  destruct (es230 lim d0 dec info p (bmeth s) (bx s0) xes (bx s) (bxls ls) (binit_xinit s0 Hi) Xr) as (M & _ & _ & _ & V).
  split; [exact M|]. intros l x r Hl Vd. destruct (V l x r Hl Vd) as (Rv & Dl & _). auto.
Qed.

End Main.
