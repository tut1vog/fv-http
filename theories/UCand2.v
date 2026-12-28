(** * SD-II-V F265, F266: Changed split; Dangling and Unrelayed as record checks

    Candidates only: HCC-X v0.1 is not changed and nothing here is applied.

    F265 (classification ruled by the user, F276).  [XOneH1B.hok]
    compares ten components.  Eight are communication semantics ([hsem]:
    role, method, target, fields, content, trailers, the method a response
    answers, and whether the message closes the connection, which bears on
    reuse and on the lifecycle of unfinished exchanges); two are
    delimitation evidence ([hframe]: a request's content start, a
    response's body rule).  [Changed] splits into [ChangedSem] and
    [ChangedFrame] (the semantics agree, only the delimitation evidence
    differs): [sem_changed], [frame_changed], [changed_split] (without
    axioms, so up to double negation).  A different close is a semantic
    difference, not by itself a communication error with security
    consequence: the protocol asking for a close, a component deciding
    it, the close happening and the peer seeing it are four facts, for
    HF-X's lifecycle interface.
    - The L3 witnesses that rest on Changed are semantic differences
      ([f30_sem], [f29_sem], [f28_sem]; PH-25, PH-26 differ in the target,
      [UFaith2.f25], [UFaith2.f26]).
    - [frame_witness] (F277): there is a well-formed hop whose two records
      cover the same octets with views that differ only in the content
      start, a v0.1 violation, a [ChangedFrame] and no [ChangedSem].  It is
      one abstract witness; no general claim about framing differences is
      made.  By the V-C8 ruling no global change to [hok] is proposed.

    F266.  [TConflictV] drops [Unrelayed] and [Dangling]; [TWFV] asks
    their absence as a record check.  [tsafe_iff], [tgap_iff]: Safe and
    Gap do not change; [tviolV_tviol], [tviol_V]: the violations kept are
    the v0.1 violations whose records pass the two checks;
    [faithful_same]: on a faithful observation of a physical proxy the
    two judgments agree ([UErr2.dangling_unfaithful],
    [UErr2.unrelayed_unfaithful]).  The verdicts that change are those
    whose records fail the checks: [m30_changes], [m29_changes],
    [t77_changes] (v0.1 Viol, candidate ill-recorded); the faithful
    rebuilds keep their violations ([f30_kept], [f29_kept], [f21_kept]).
    The user approved V-C9 as a v0.2 candidate (F278).  An ill-recorded
    observation cannot serve for a full verdict; it does not mean there is
    no real communication error in it (F279, [mixed_kept]: PH-30's old
    observation fails the record check, is neither Safe nor Gap, and keeps
    its hop conflict as a diagnosis). *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec XOneView XOneH1B XOneH1Ex XOne XOneDec XTwo XTwoHF UErr UErr2 UMech UFaith.
From FvHttp Require HFUri RField5 SFinal UFaith2.
From FvHttp Require Import RHop4.
From FvHttp Require Import Stream Downgrade H2Msg H2Trans.
From FvHttp Require DowngradeUnchecked.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** ** F265: semantic and framing differences *)
Definition hsem (a b : hv) : Prop :=
  agree eq (h1k a) (h1k b) /\ agree eq (h1m a) (h1m b) /\ agree SFinal.tok_u (h1t a) (h1t b) /\
  agree RField5.fsame (h1f a) (h1f b) /\ agree eq (h1c a) (h1c b) /\ agree RField5.fsame (h1tr a) (h1tr b) /\
  agree eq (h1me a) (h1me b) /\ agree eq (h1cl a) (h1cl b).
Definition hframe (a b : hv) : Prop :=
  agree eq (h1st a) (h1st b) /\ agree eq (h1bd a) (h1bd b).

Lemma hok_split a b : hok a b <-> hsem a b /\ hframe a b.
Proof.
  unfold hok, hsem, hframe. split.
  - intros (K & M & T & F & C & Tr & S & Me & Bd & Cl). repeat split; assumption.
  - intros ((K & M & T & F & C & Tr & Me & Cl) & S & Bd). repeat split; assumption.
Qed.

Section Split.
  Context (d : @dir hv).
  Definition ChangedSem : Prop :=
    exists x y, In x (r d) /\ In y (w d) /\ rs x = Some (wi y) /\ rk x = wk y /\ ~ hsem (wv y) (rv x).
  Definition ChangedFrame : Prop :=
    exists x y, In x (r d) /\ In y (w d) /\ rs x = Some (wi y) /\ rk x = wk y /\ hsem (wv y) (rv x) /\ ~ hframe (wv y) (rv x).

  Theorem sem_changed : ChangedSem -> Changed hok d.
  Proof. intros (x & y & X & Y & S & K & N). exists x, y. split; [exact X|split; [exact Y|split; [exact S|split; [exact K|]]]]. intros H. apply N. apply hok_split. exact H. Qed.
  Theorem frame_changed : ChangedFrame -> Changed hok d.
  Proof. intros (x & y & X & Y & S & K & _ & N). exists x, y. split; [exact X|split; [exact Y|split; [exact S|split; [exact K|]]]]. intros H. apply N. apply hok_split. exact H. Qed.
  Theorem changed_split : Changed hok d -> ~ ~ (ChangedSem \/ ChangedFrame).
  Proof.
    intros (x & y & X & Y & S & K & N) Z. apply Z. left. exists x, y. split; [exact X|split; [exact Y|split; [exact S|split; [exact K|]]]]. intros H. apply Z. right.
    exists x, y. split; [exact X|split; [exact Y|split; [exact S|split; [exact K|split; [exact H|]]]]]. intros G. apply N. apply hok_split. split; assumption.
  Qed.
End Split.

(** The L3 witnesses that rest on Changed are semantic differences. *)
Lemma fhop_sem n q r : ~ hsem (reqv q) (reqv r) -> ChangedSem (rqs (xone (fhop n q r))).
Proof.
  intros N. exists (Rd 0 (Some 0) (srcof [((0, n), Some 0, reqv q)] (0, n)) (reqv r)), (Wr (0, 0) (Some 0) (reqv q)).
  split; [cbn; left; reflexivity|split; [cbn; left; reflexivity|split; [|split; [reflexivity|exact N]]]].
  unfold srcof. cbn. rewrite !Nat.eqb_refl. reflexivity.
Qed.
Theorem f30_sem : ChangedSem (rqs (xone (fhop 75 req30 (nth 0 rd30 dreq)))).
Proof. apply fhop_sem. intros (_ & _ & _ & F & _). specialize (F _ _ eq_refl eq_refl (HFUri.B "foo")). vm_compute in F. discriminate F. Qed.
Theorem f29_sem : ChangedSem (rqs (xone (fhop 68 req29 (nth 0 rd29 dreq)))).
Proof. apply fhop_sem. intros (_ & M & _). specialize (M _ _ eq_refl eq_refl). vm_compute in M. discriminate M. Qed.
Theorem f28_sem : ChangedSem (rqs (xone (fhop 65 UFaith2.req28 (nth 0 wr28 dreq)))).
Proof. apply fhop_sem. intros (_ & _ & _ & F & _). specialize (F _ _ eq_refl eq_refl (HFUri.B "x-host")). vm_compute in F. discriminate F. Qed.

(** A framing-only difference: the same view but a different request
    content start ([h1st]), the delimitation evidence of a request. *)
Definition vshift (a : hv) : hv :=
  HV (h1k a) (h1m a) (h1t a) (h1f a) (h1c a) (h1tr a) (option_map S (h1st a)) (h1me a) (h1bd a) (h1cl a).
Definition ghop (a b : hv) : hobs :=
  HObs (BDir [((0, 68), Some 0, a)] [((0, 68), Some 0, b)] None true true) (BDir [] [] None true true)
       [] [(0, XOne.Ended)] [] [(0, XOne.Ended)] [] External External false.
Definition qf : hv := reqv req29.

Lemma hsem_self a : hsem a a.
Proof. exact (proj1 (proj1 (hok_split a a) (hok_refl a))). Qed.

Theorem frame_witness : HWF (ghop qf (vshift qf)) /\ HViol (ghop qf (vshift qf)) /\
  ChangedFrame (rqs (xone (ghop qf (vshift qf)))) /\ ~ ChangedSem (rqs (xone (ghop qf (vshift qf)))).
Proof.
  assert (W : HWF (ghop qf (vshift qf))) by hwf.
  assert (F : ChangedFrame (rqs (xone (ghop qf (vshift qf))))).
  { exists (Rd 0 (Some 0) (srcof [((0, 68), Some 0, qf)] (0, 68)) (vshift qf)), (Wr (0, 0) (Some 0) qf).
    split; [cbn; left; reflexivity|split; [cbn; left; reflexivity|split; [vm_compute; reflexivity|split; [reflexivity|split]]]].
    - exact (hsem_self qf).
    - intros (S & _). specialize (S _ _ eq_refl eq_refl). vm_compute in S. lia. }
  split; [exact W|split; [apply req_viol; [exact W|right; left; exact (frame_changed _ F)]|split; [exact F|]]].
  intros (x & y & X & Y & _ & _ & N). cbn in X, Y. destruct Y as [<-|[]].
  unfold srcof in X. cbn in X. destruct X as [<-|[]]. exact (N (hsem_self qf)).
Qed.

(** ** F266: Dangling and Unrelayed as record checks *)
Section Valid.
  Context {HA HB VA VB : Type} (J : judge HA HB VA VB).

  Definition TConflictV (t : two HA HB) : Prop :=
    HopConf J t \/ ConvQ J t \/ ConvR J t \/ Assoc J t \/ Orphan J t \/ DupRelay J t.
  Definition TWFV (t : two HA HB) : Prop := TWF J t /\ ~ Unrelayed J t /\ ~ Dangling J t.
  Definition TSafeV t := TWFV t /\ ~ TConflictV t /\ TComplete J t.
  Definition TViolV t := TWFV t /\ TConflictV t.
  Definition TGapV t := TWFV t /\ ~ TConflictV t /\ ~ TComplete J t.

  Lemma conflictV_conflict t : TConflictV t -> TConflict J t.
  Proof. unfold TConflictV, TConflict. tauto. Qed.
  Lemma conflict_V t : ~ Unrelayed J t -> ~ Dangling J t -> TConflict J t -> TConflictV t.
  Proof. unfold TConflictV, TConflict. tauto. Qed.

  (** Safe is unchanged. *)
  Theorem tsafe_iff t : TSafe J t <-> TSafeV t.
  Proof.
    unfold TSafe, TSafeV, TWFV, TConflict, TConflictV. split.
    - intros (W & N & C). split; [split; [exact W|split; intros X; apply N; tauto]|split; [intros X; apply N; tauto|exact C]].
    - intros ((W & U & D) & N & C). split; [exact W|split; [intros X; apply N; tauto|exact C]].
  Qed.
  (** Every candidate violation is a v0.1 violation, and every v0.1
      violation whose records pass the two checks is a candidate one. *)
  Theorem tviolV_tviol t : TViolV t -> TViol J t.
  Proof. intros ((W & _) & C). split; [exact W|exact (conflictV_conflict t C)]. Qed.
  Theorem tviol_V t : TViol J t -> ~ Unrelayed J t -> ~ Dangling J t -> TViolV t.
  Proof. intros (W & C) U D. split; [split; [exact W|split; assumption]|exact (conflict_V t U D C)]. Qed.
  Theorem tgap_iff t : TGap J t <-> TGapV t.
  Proof.
    unfold TGap, TGapV, TWFV, TConflict, TConflictV. split.
    - intros (W & N & C). split; [split; [exact W|split; intros X; apply N; tauto]|split; [intros X; apply N; tauto|exact C]].
    - intros ((W & U & D) & N & C). split; [exact W|split; [intros X; apply N; tauto|exact C]].
  Qed.

  (** On faithful observations of a physical proxy nothing changes. *)
  Theorem faithful_same t p : Physical p -> FaithfulP J t p -> (TViol J t <-> TViolV t).
  Proof.
    intros P F. split; [|apply tviolV_tviol].
    intros V. exact (tviol_V t V (unrelayed_unfaithful J t p P F) (dangling_unfaithful J t p P F)).
  Qed.
End Valid.

(** The verdicts that change: v0.1 violations that rest on a dangling
    forwarding become ill-recorded. *)
Theorem m30_changes : TViol J21 t30 /\ ~ TWFV J21 t30.
Proof. destruct m30 as (V & _ & _ & D). split; [exact V|intros (_ & _ & N); exact (N D)]. Qed.
Theorem m29_changes : TViol J21 t29 /\ ~ TWFV J21 t29.
Proof. destruct m29_viol as (V & _ & _ & D). split; [exact V|intros (_ & _ & N); exact (N D)]. Qed.
Theorem t77_changes : exists t, downgrade XTwoHF.ws_q 1 DowngradeUnchecked.fl_method_ws t_base DowngradeUnchecked.b_ws = Some t /\
  TViol J21 t /\ ~ TWFV J21 t.
Proof.
  destruct t77_ph24_ws as (t & E & V & _ & _ & D). exists t. split; [exact E|split; [exact V|intros (_ & _ & N); exact (N D)]].
Qed.

(** The faithful rebuilds keep their violations. *)
Theorem f30_kept : TViolV J21 (ftwo va30 75 req30 (nth 0 rd30 dreq)).
Proof.
  destruct f30_two as (V & D). apply (tviol_V _ _ V); [|exact D].
  intros (_ & y & i & Y & _). cbn in Y. destruct Y.
Qed.
Theorem f29_kept : TViolV J21 (ftwo va29 68 req29 (nth 0 rd29 dreq)).
Proof.
  destruct f29_two as (V & D). apply (tviol_V _ _ V); [|exact D].
  intros (_ & y & i & Y & _). cbn in Y. destruct Y.
Qed.
Theorem f21_kept : TViolV J21 UFaith2.f21two.
Proof.
  destruct UFaith2.f21_two as (V & D). apply (tviol_V _ _ V); [|exact D].
  intros (_ & y & i & Y & _). cbn in Y. destruct Y.
Qed.

(** F279: a record error together with an independent conflict. *)
Theorem mixed_kept : Dangling J21 t30 /\ HopConf J21 t30 /\ ~ TWFV J21 t30 /\ ~ TSafeV J21 t30 /\ ~ TGapV J21 t30 /\ TConflictV J21 t30.
Proof.
  destruct m30 as (_ & _ & C & D). assert (N : ~ TWFV J21 t30) by (intros (_ & _ & X); exact (X D)).
  split; [exact D|split; [right; exact C|split; [exact N|split; [intros (W & _); exact (N W)|split; [intros (W & _); exact (N W)|left; right; exact C]]]]].
Qed.
