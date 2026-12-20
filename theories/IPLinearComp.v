(** * IP87 (file IPLinearComp): sequential composition of resource-sensitive authorised preservation

    Intent Preservation (IP), phase IV-D.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    Two segments [X -> Y] (attribution [R1], policy [Q1]) and [Y -> Z]
    ([R2], [Q2]) share the middle list [Y].  Composition reuses IP-IV-C:
    IPAttrComp.acomp for attributions, IPSeqRIComp.mcomp (and
    IPAuthComp.rcomp on intents) for policies.

    - [lmatch_acomp]: matchings compose by function composition
      ([fun k => f (g k)]): injectivity of the composite on the outputs
      of [Z] needs injectivity of [f] only on the middle positions that
      [g] reaches, which are real occurrences of [Y]; no other
      hypothesis.  [linear_acomp]: [LinearSound] composes, with policy
      [mcomp Q1 Q2]; [lmatch_acomp_via]: the middle witness of [mcomp]
      is the actual middle occurrence at position [g k] (level 3 of
      IP-IV-C, IPSeqRIComp.PairsInVia, not merely some middle content).
    - [lasound_comp]: the generic intent form composes ([rcomp]), the
      linear analogue of IPAuthComp.asound_comp; [idlsound_acomp]: the
      identity-carrying form composes, the linear analogue of
      IPSeqRIComp.idasound_acomp.
    - [complete_acomp], [exact_acomp]: completeness and exactness
      compose.
    - Middle agreement.  [linear_acomp_agree]: if the second segment
      reads a middle list [Y'] of the same length related pointwise to
      [Y] by [Bm], the composite holds for [mcomp Q1 (mcomp Bm Q2)];
      [linear_acomp_needs_agree]: without agreement (first segment ends
      in [[true]], second starts from [[false]]) both segments are
      linearly sound for [eq] and the composite is not.
    - [linear_not_reflect]: the converse fails: a duplication followed
      by a merge composes to the one-position identity, which is
      linearly sound, while the first segment is not (it has more
      outputs than inputs).
    - [linear_N]: n segments, per-stage content types [C k], the
      n-fold policy IPSeqRIComp.polN and the n-fold attribution
      IPPathN.acompN. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPIntent IPAuth IPAuthComp IPSeq IPSeqAuth IPOrigin3 IPSeqIntent IPAttrComp IPPathN IPSeqRIComp IPLinear.
Import ListNotations.

Theorem lmatch_acomp {M1 M2 M3} (Q1 : M1 -> M2 -> Prop) (Q2 : M2 -> M3 -> Prop) X Y Z R1 R2 f g :
  LMatch Q1 X Y R1 f -> LMatch Q2 Y Z R2 g -> LMatch (mcomp Q1 Q2) X Z (acomp R1 R2) (fun k => f (g k)).
Proof.
  intros (If & Hf) (Ig & Hg). split.
  - intros k k' L L' E. destruct (lt_nth Z k L) as (z & Ez). destruct (lt_nth Z k' L') as (z' & Ez').
    destruct (Hg k z Ez) as (y & Ey & _). destruct (Hg k' z' Ez') as (y' & Ey' & _).
    apply Ig; [exact L|exact L'|]. exact (If _ _ (nth_lt Y _ y Ey) (nth_lt Y _ y' Ey') E).
  - intros k z Ez. destruct (Hg k z Ez) as (y & Ey & R2k & Q2k). destruct (Hf (g k) y Ey) as (x & Ex & R1k & Q1k).
    exists x. split; [exact Ex|]. split; [exists (g k); auto|exists y; auto].
Qed.

Theorem linear_acomp {M1 M2 M3} (Q1 : M1 -> M2 -> Prop) (Q2 : M2 -> M3 -> Prop) X Y Z R1 R2 :
  LinearSound Q1 X Y R1 -> LinearSound Q2 Y Z R2 -> LinearSound (mcomp Q1 Q2) X Z (acomp R1 R2).
Proof. intros (f & F) (g & G). exists (fun k => f (g k)). exact (lmatch_acomp Q1 Q2 X Y Z R1 R2 f g F G). Qed.

Theorem lmatch_acomp_via {M1 M2 M3} (Q1 : M1 -> M2 -> Prop) (Q2 : M2 -> M3 -> Prop) X Y Z R1 R2 f g :
  LMatch Q1 X Y R1 f -> LMatch Q2 Y Z R2 g ->
  forall k z, nth_error Z k = Some z ->
    exists x y, nth_error X (f (g k)) = Some x /\ nth_error Y (g k) = Some y /\
      R1 (f (g k)) (g k) /\ R2 (g k) k /\ Q1 x y /\ Q2 y z.
Proof.
  intros (_ & Hf) (_ & Hg) k z Ez. destruct (Hg k z Ez) as (y & Ey & R2k & Q2k).
  destruct (Hf (g k) y Ey) as (x & Ex & R1k & Q1k). exists x, y. auto 7.
Qed.

Theorem lasound_comp {I M1 M2 M3} (A1 A2 : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) x y z :
  LASound A1 S1 S2 x y -> LASound A2 S2 S3 y z -> LASound (rcomp A1 A2) S1 S3 x z.
Proof.
  intros (g1 & H1 & I1) (g2 & H2 & I2). exists (fun k => g1 (g2 k)). split.
  - intros k Sk. destruct (H2 k Sk) as (S & A). destruct (H1 (g2 k) S) as (S' & A'). split; [exact S'|exists (g2 k); auto].
  - intros k k' Sk Sk' E. apply I2; [exact Sk|exact Sk'|].
    exact (I1 _ _ (proj1 (H2 k Sk)) (proj1 (H2 k' Sk')) E).
Qed.

Theorem idlsound_acomp {C} (Q1 Q2 : Auth C) (X Y Z : list C) R1 R2 :
  IdLSound Q1 X Y R1 -> IdLSound Q2 Y Z R2 -> IdLSound (rcomp Q1 Q2) X Z (acomp R1 R2).
Proof.
  intros H K. apply idlsound_linear. apply idlsound_linear in H, K.
  apply (linear_qmono (mcomp Q1 Q2)); [intros a c (b & A & B); exists b; auto|exact (linear_acomp Q1 Q2 X Y Z R1 R2 H K)].
Qed.

Theorem complete_acomp {M1 M2 M3} (Q1 : M1 -> M2 -> Prop) (Q2 : M2 -> M3 -> Prop) X Y Z R1 R2 :
  LinearComplete Q1 X Y R1 -> LinearComplete Q2 Y Z R2 -> LinearComplete (mcomp Q1 Q2) X Z (acomp R1 R2).
Proof.
  intros (g1 & I1 & H1) (g2 & I2 & H2). exists (fun i => g2 (g1 i)). split.
  - intros i i' L L' E. destruct (lt_nth X i L) as (x & Ex). destruct (lt_nth X i' L') as (x' & Ex').
    destruct (H1 i x Ex) as (y & Ey & _). destruct (H1 i' x' Ex') as (y' & Ey' & _).
    apply I1; [exact L|exact L'|]. exact (I2 _ _ (nth_lt Y _ y Ey) (nth_lt Y _ y' Ey') E).
  - intros i x Ex. destruct (H1 i x Ex) as (y & Ey & R1i & Q1i). destruct (H2 (g1 i) y Ey) as (z & Ez & R2i & Q2i).
    exists z. split; [exact Ez|]. split; [exists (g1 i); auto|exists y; auto].
Qed.

Theorem exact_acomp {M1 M2 M3} (Q1 : M1 -> M2 -> Prop) (Q2 : M2 -> M3 -> Prop) X Y Z R1 R2 :
  LinearExact Q1 X Y R1 -> LinearExact Q2 Y Z R2 -> LinearExact (mcomp Q1 Q2) X Z (acomp R1 R2).
Proof.
  intros H K. apply linear_exact_iff in H as (H & E1). apply linear_exact_iff in K as (K & E2).
  apply linear_exact_iff. split; [exact (linear_acomp Q1 Q2 X Y Z R1 R2 H K)|congruence].
Qed.

(** ** Middle agreement *)
Theorem linear_acomp_agree {M1 M2 M2' M3} (Q1 : M1 -> M2 -> Prop) (Bm : M2 -> M2' -> Prop) (Q2 : M2' -> M3 -> Prop)
  X (Y : list M2) (Y' : list M2') Z R1 R2 :
  length Y = length Y' -> (forall j y y', nth_error Y j = Some y -> nth_error Y' j = Some y' -> Bm y y') ->
  LinearSound Q1 X Y R1 -> LinearSound Q2 Y' Z R2 -> LinearSound (mcomp Q1 (mcomp Bm Q2)) X Z (acomp R1 R2).
Proof.
  intros L B (f & If & Hf) (g & Ig & Hg). exists (fun k => f (g k)). split.
  - intros k k' Lk Lk' E. destruct (lt_nth Z k Lk) as (z & Ez). destruct (lt_nth Z k' Lk') as (z' & Ez').
    destruct (Hg k z Ez) as (y & Ey & _). destruct (Hg k' z' Ez') as (y' & Ey' & _).
    apply Ig; [exact Lk|exact Lk'|]. apply If; [rewrite L; exact (nth_lt _ _ _ Ey)|rewrite L; exact (nth_lt _ _ _ Ey')|exact E].
  - intros k z Ez. destruct (Hg k z Ez) as (y' & Ey' & R2k & Q2k).
    assert (Ly : g k < length Y) by (rewrite L; exact (nth_lt _ _ _ Ey')).
    destruct (lt_nth Y (g k) Ly) as (y & Ey). destruct (Hf (g k) y Ey) as (x & Ex & R1k & Q1k).
    exists x. split; [exact Ex|]. split; [exists (g k); auto|]. exists y. split; [exact Q1k|]. exists y'. split; [exact (B _ _ _ Ey Ey')|exact Q2k].
Qed.

Theorem linear_acomp_needs_agree :
  LinearSound eq [true] [true] (rdiag 1) /\ LinearSound eq [false] [false] (rdiag 1) /\
  ~ LinearSound eq [true] [false] (acomp (rdiag 1) (rdiag 1)).
Proof.
  assert (D : forall b : bool, LinearSound eq [b] [b] (rdiag 1)).
  { intros b. exists (fun j => j). split; [intros j j' _ _ E; exact E|]. intros j y Ey. exists y. split; [exact Ey|].
    split; [split; [reflexivity|exact (nth_lt _ _ _ Ey)]|reflexivity]. }
  split; [apply D|]. split; [apply D|].
  intros (f & _ & H). destruct (H 0 false eq_refl) as (x & Ex & (j & (E1 & _) & (E2 & _)) & Q).
  subst x. rewrite E1, E2 in Ex. discriminate Ex.
Qed.

(** ** The converse fails *)
Theorem linear_not_reflect :
  LinearSound eq [true] [true] (acomp r_fork r_join) /\ LinearSound eq [true; true] [true] r_join /\
  ~ LinearSound eq [true] [true; true] r_fork.
Proof.
  split; [|split; [|exact (proj2 idsound_not_linear)]].
  - exists (fun _ => 0). split; [intros j j' L L' _; cbn in *; lia|]. intros j y Ey.
    destruct j as [|j]; [|destruct j; discriminate]. cbn in Ey. injection Ey as <-. exists true.
    split; [reflexivity|]. split; [apply acomp_fork_join; unfold rdiag; lia|reflexivity].
  - exists (fun _ => 0). split; [intros j j' L L' _; cbn in *; lia|]. intros j y Ey.
    destruct j as [|j]; [|destruct j; discriminate]. cbn in Ey. injection Ey as <-. exists true.
    split; [reflexivity|]. split; [unfold r_join; lia|reflexivity].
Qed.

(** ** n segments *)
Section NHops.
  Variable C : nat -> Type.
  Variable Pol : forall k, C k -> C (S k) -> Prop.
  Variable Xs : forall k, list (C k).

  Theorem linear_N (Rs : nat -> Attr) n :
    (forall k, k <= n -> LinearSound (Pol k) (Xs k) (Xs (S k)) (Rs k)) ->
    LinearSound (polN C Pol n) (Xs 0) (Xs (S n)) (acompN Rs n).
  Proof.
    induction n as [|n IH]; intros H; [apply H; lia|].
    exact (linear_acomp _ _ _ _ _ _ _ (IH (fun k L => H k ltac:(lia))) (H (S n) (le_n _))).
  Qed.

  Theorem exact_N (Rs : nat -> Attr) n :
    (forall k, k <= n -> LinearExact (Pol k) (Xs k) (Xs (S k)) (Rs k)) ->
    LinearExact (polN C Pol n) (Xs 0) (Xs (S n)) (acompN Rs n).
  Proof.
    induction n as [|n IH]; intros H; [apply H; lia|].
    exact (exact_acomp _ _ _ _ _ _ _ (IH (fun k L => H k ltac:(lia))) (H (S n) (le_n _))).
  Qed.
End NHops.
