(** * ES08 (file ESSeg): what carries over while the queue is not empty

    Three kinds of carry-over, from weakest to strongest assumption on
    the property.

    1. Hop-2 state properties ([es_transfer_state]).  Any property of
       hop 2's state that holds at every state of every synchronous run
       holds at every asynchronous state: by [ESSim.es_sim] the
       asynchronous hop 2 is literally the hop 2 of a synchronous run.
       This is the shape [E_c ⊑ E_a /\ Safe(E_a) => Safe(E_c)] for the
       observation "hop 2's state".

    2. Hop-2 trace properties ([es_transfer_trace]).  Any property of
       the sequence of hop-2 events that holds for every synchronous run
       holds for every asynchronous run (same events, [es_sim]).  Front
       trace properties transfer only to a prefix of the front's steps
       ([es_transfer_front]): the synchronous run has taken [fsteps t]
       minus the pending part.

    3. The segment hop 1 -> hop 2 at the asynchronous state itself
       ([es_seg]): with hop 1 taken at the asynchronous front [ax a] (the
       front that has run ahead) and hop 2 at [ab a], the conclusions of
       [SDTransJoint.joint_seg] hold: [TransSource], [TransInj], hop 2's
       [HopSI] and [Exclusive] (boundary integrity and uniqueness of what
       has been written), [MidSafe] of hop 1 for [MidR], and [SemFull]
       for [RelF].  The proof does not go through [kinv]'s
       [W = map fwd C], which fails while the queue is not empty
       ([ESWitness]); it uses only [ESAsync]'s [W = map fwd (firstn k C)]
       ([seg_prefix], for any [k]).  [joint_seg] is the case [k = |C|].

    What does not carry over: properties that tie the front's commits to
    hop 2's writes position for position at the same moment
    ([kinv]'s [W = map fwd C]; [joint_trace]'s single [ktrace], in which
    a commit on hop 1 and its write on hop 2 are adjacent events).  They
    hold again at drained states ([ESSim.es_drained_reach]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompStream CompTrace InstH1 SDH1 SDMsg SDGeneric SDGenericH1
  SDObsJoint SDTrans SDTransChain SDTransMulti SDTransStrong SDTransH23 SDTransJoint ESAsync ESSim.
Import ListNotations.

Section Seg.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Hypothesis X0 : s_got _ _ _ (s1 x0) = [].
  Variables (wb1 : qwrite -> bytes) (view1 : qwrite -> request) (R1 : request -> request -> Prop) (P1 : qwrite -> Prop).
  Variable mr1 : mreader request byte.
  Hypotheses (Hf1 : faithful_tr wb1 view1 R1 P1 mr1) (Hs1 : accept_stable mr1).
  Variable me1 : list byte -> nat.
  Hypothesis Hmf1 : MsgFaithful byte qwrite request wb1 P1 mr1 me1.
  Hypothesis Hne1 : forall w, P1 w -> wb1 w <> [].
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Variable me3 : list byte -> nat.
  Hypothesis Hmf3 : MsgFaithful byte qwrite request wb3 P3 mr3 me3.
  Hypothesis Hne3 : forall w, P3 w -> wb3 w <> [].

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation KS := (KStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation K0 := (k0 X x0).
  Local Abbreviation ARun := (ARun X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation KRun := (KRun X x0 StpX s1 fwd wb3 P3 mr3).

  (** ** 1-2. Transfer through the simulation *)
  Theorem es_transfer_state (Phi : St -> Prop) :
    (forall K h, ReachH _ K0 KS K h -> Phi (snd K)) -> forall a t, ARun a t -> Phi (ab X a).
  Proof.
    intros Sf a t H. destruct (es_sim_reach X x0 StpX s1 fwd wb3 P3 mr3 X0 a t H) as (y & h & _ & Hh & _).
    exact (Sf _ _ Hh).
  Qed.

  Theorem es_transfer_trace (Psi : list (ev qwrite) -> Prop) :
    (forall K tk, KRun K tk -> Psi (hevs X tk)) -> forall a t, ARun a t -> Psi (hevs X t).
  Proof.
    intros Sf a t H. destruct (es_sim X x0 StpX s1 fwd wb3 P3 mr3 X0 a t H) as (K & tk & _ & Hk & _ & _ & Eh & _).
    rewrite <- Eh. exact (Sf _ _ Hk).
  Qed.

  Theorem es_transfer_front (Psi : list (X * X) -> Prop) :
    (forall K tk, KRun K tk -> Psi (fsteps X tk)) -> forall a t, ARun a t ->
    exists pre pend, fsteps X t = pre ++ pend /\ Psi pre.
  Proof.
    intros Sf a t H. destruct (es_sim X x0 StpX s1 fwd wb3 P3 mr3 X0 a t H) as (K & tk & pend & Hk & _ & _ & _ & Ef).
    exists (fsteps X tk), pend. split; [symmetry; exact Ef|exact (Sf _ _ Hk)].
  Qed.

  (** Example of 1: hop 2's reader is safe at every asynchronous state,
      read off [kinv] through the simulation. *)
  Corollary es_hop2_reach a t : ARun a t -> Reach byte qwrite request wb3 P3 mr3 (ab X a).
  Proof.
    apply (es_transfer_state (Reach byte qwrite request wb3 P3 mr3)).
    intros K h H. exact (proj1 (kinv X x0 StpX s1 fwd wb3 P3 mr3 X0 K h H)).
  Qed.

  (** ** 3. The segment at a state whose hop 2 has written a prefix *)
  Definition hop1a (x : X) (t1 : list St) : hop nat := h1hop byte qwrite request wb1 me1 (s1 x :: t1) (s1 x).
  Definition hop2a (s : St) (t3 : list St) : hop nat := h1hop byte qwrite request wb3 me3 (s :: t3) s.

  Variables (cv1 cv3 : qwrite -> request).
  Definition cr1a (x : X) (p : nat) : option request := nth_error (got (s1 x)) p.
  Definition cw1a (x : X) (j : nat) : option request := option_map cv1 (nth_error (fwds (s1 x)) j).
  Definition cw2a (s : St) (j : nat) : option request := option_map cv3 (nth_error (fwds s) j).
  Definition MidRa (b b' : request) : Prop := exists w, P1 w /\ b = cv1 w /\ R1 b' (view1 w).
  Definition RelFa (a c : request) : Prop := c = cv3 (fwd a).

  Definition SegConcl (x : X) (s : St) (t1 t3 : list St) : Prop :=
    let B1 := hop1a x t1 in let B2 := hop2a s t3 in let src := srcw (fwds s) in
    TransSource B1 B2 src /\ TransInj B2 src /\ HopSI B2 /\ Exclusive (hr B2) /\
    (forall p j b, Own B1 p j -> cw1a x j = Some b -> exists b', cr1a x p = Some b' /\ MidRa b b') /\
    SemFull _ _ _ B2 src (cr1a x) (cw2a s) RelFa.

  Theorem seg_prefix x s t1 t3 k : fwds s = map fwd (firstn k (got (s1 x))) ->
    Exec byte qwrite request wb1 P1 mr1 (s1 x :: t1) -> Exec byte qwrite request wb3 P3 mr3 (s :: t3) ->
    SegConcl x s t1 t3.
  Proof.
    intros Ef X1 X3. unfold SegConcl. set (B1 := hop1a x t1). set (B2 := hop2a s t3). set (src := srcw (fwds s)).
    destruct (h1_bridge wb1 view1 R1 P1 mr1 Hf1 Hs1 me1 Hmf1 Hne1 _ _ X1) as (_ & Own1 & LR1 & _).
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((SI2 & XB2 & _) & _ & _ & _).
    pose proof (trace_safe _ _ _ _ wb1 view1 R1 P1 mr1 Hf1 Hs1 _ (exec_reach _ _ _ _ _ _ _ _ X1)) as (Fp & (kk & Lk & F2) & _).
    assert (Lf : length (fwds s) <= length (got (s1 x))) by (rewrite Ef, length_map, length_firstn; lia).
    assert (Src : forall w, In w (hw B2) -> w_id _ w < length (fwds s) /\ src (w_id _ w) = Some (w_id _ w)).
    { intros w Iw. unfold B2, hop2a, h1hop in Iw. cbn [hw] in Iw.
      destruct (h1w_form wb3 s w Iw) as (j & Lj & Ej & _). rewrite Ej. split; [lia|].
      unfold src, srcw. destruct (Nat.ltb_spec j (length (fwds s))); [reflexivity|lia]. }
    split; [|split; [|split; [exact SI2|split; [exact XB2|split]]]].
    - intros w Iw. destruct (Src w Iw) as (L & E). exists (w_id _ w). split; [exact E|]. unfold B1, hop1a. rewrite LR1. lia.
    - intros w w' i Iw Iw' E E'. destruct (Src w Iw) as (_ & S). destruct (Src w' Iw') as (_ & S').
      rewrite S in E. rewrite S' in E'. unfold B2, hop2a, h1hop in Iw, Iw'. cbn [hw] in Iw, Iw'.
      apply (h1w_eq wb3 s); [exact Iw|exact Iw'|congruence].
    - intros p j b O E. apply Own1 in O as (<- & Lp). unfold cw1a in E.
      destruct (nth_error (fwds (s1 x)) p) as [w|] eqn:Ew; [|discriminate E]. injection E as <-.
      destruct (nth_error (got (s1 x)) p) as [b'|] eqn:Eb; [|apply nth_error_None in Eb; lia].
      exists b'. split; [exact Eb|]. exists w. split; [rewrite Forall_forall in Fp; exact (Fp w (nth_error_In _ _ Ew))|].
      split; [reflexivity|].
      assert (Lp' : p < kk) by (pose proof (Forall2_length F2) as L2; rewrite length_firstn, length_map in L2; lia).
      assert (Ev : nth_error (firstn kk (map view1 (fwds (s1 x)))) p = Some (view1 w))
        by (rewrite nth_error_firstn; destruct (Nat.ltb_spec p kk); [rewrite nth_error_map, Ew; reflexivity|lia]).
      exact (Forall2_nth_error_local _ _ _ F2 p b' (view1 w) Eb Ev).
    - split; [|split].
      + intros w i Iw E. destruct (Src w Iw) as (L & S). rewrite S in E. injection E as <-.
        unfold cr1a. destruct (nth_error (got (s1 x)) (w_id _ w)) eqn:Eg; [eauto|apply nth_error_None in Eg; lia].
      + intros w Iw. destruct (Src w Iw) as (L & _). unfold cw2a.
        destruct (nth_error (fwds s) (w_id _ w)) eqn:Eg; [cbn; eauto|apply nth_error_None in Eg; lia].
      + intros w i c Iw E Ec. destruct (Src w Iw) as (L & S). rewrite S in E. injection E as <-.
        unfold cw2a in Ec. rewrite Ef, nth_error_map, nth_error_firstn in Ec. unfold cr1a.
        destruct (Nat.ltb_spec (w_id _ w) k); [|discriminate Ec].
        destruct (nth_error (got (s1 x)) (w_id _ w)) as [a|]; [|discriminate Ec]. cbn in Ec. injection Ec as <-.
        exists a. split; reflexivity.
  Qed.

  (** ES08: the segment at the asynchronous state, the front ahead, the
      queue possibly not empty. *)
  Theorem es_seg a t t1 t3 : ARun a t ->
    Exec byte qwrite request wb1 P1 mr1 (s1 (ax X a) :: t1) -> Exec byte qwrite request wb3 P3 mr3 (ab X a :: t3) ->
    SegConcl (ax X a) (ab X a) t1 t3.
  Proof.
    intros H X1 X3. destruct (proj1 (es_qinv X x0 StpX s1 fwd wb3 P3 mr3 a t H)) as (Ws & E & F & _).
    assert (L : length Ws <= an X a)
      by (pose proof (f_equal (@length _) E) as E'; rewrite length_firstn, length_app in E'; lia).
    apply (seg_prefix _ _ _ _ (length Ws)); [|exact X1|exact X3].
    rewrite F. f_equal. apply (f_equal (firstn (length Ws))) in E.
    rewrite firstn_firstn, Nat.min_l in E by exact L. rewrite E, firstn_app, Nat.sub_diag, firstn_O, app_nil_r.
    symmetry. apply firstn_all.
  Qed.

  (** Hop 2's written part, as [hw]: exactly the [|W|] writes made,
      never a queued one; the queue holds the next [|Q|] commits. *)
  Corollary es_written_count a t t3 : ARun a t -> Exec byte qwrite request wb3 P3 mr3 (ab X a :: t3) ->
    length (hw (hop2a (ab X a) t3)) + length (aq X a) = an X a.
  Proof.
    intros H X3. destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as (_ & _ & _ & LW).
    unfold hop2a. rewrite LW. exact (proj1 (es_source_map X x0 StpX s1 fwd wb3 P3 mr3 a t H)).
  Qed.
End Seg.
