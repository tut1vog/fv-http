(** * IP20 (file IPInstance2): the relational reading, degenerate cases, non-vacuity of IP-II

    The relational reading (the owner's formulation).  A message is a
    relation [R : A -> B -> Prop] read as the set of intents
    [{(a, b) | R a b}] ([srel]); the two observers are the coordinate
    kernels [KA], [KB].  Then
    - the component observations are the projections [PiA R], [PiB R]
      ([seen_rel_l], [seen_rel_r]) and component-wise preservation is
      equality of projections ([margeq_comp]);
    - joint preservation is equality of relations ([req_meet]);
    - [JRect] is [Rect R]: [R] is the product of its projections
      ([rect_jrect]); [JThin] is [Thin R] ([thin_jthin]);
    - [rel_rect_lift]: both rectangular and equal projections, equal;
    - [rel_det_iff]: with decidable equality on [A] and [B], [R] is
      determined by its projections among all relations ([MargDet R])
      iff [Thin R], i.e. iff for any four pairs of [R] the first two
      share their [A]-coordinate or the last two share their
      [B]-coordinate (classically: one projection has at most one
      element).  [rel_thin_det] is the direction without decidability.

    Degenerate cases ([ip2_degenerate]): an uninterpretable message (the
    empty relation) is rectangular, thin and family-rectangular, so it
    lifts trivially; a trivial second observer ([obs_total]) makes every
    message thin and is independent of any observer, so with a trivial
    field component-wise preservation is joint preservation; the empty
    observer family is excluded from [IPFamily.frect_lift] by an explicit
    hypothesis ([IPFamily.frect_lift_nil_fails]).

    [ip2_nonvacuous]: each core definition of IP-II ([CompEq], the joint
    [IEq], [JRect], [JThin], [MUnamb], [Indep], [Lifts], [FRect], [Rect],
    [Thin], [MargDet]) holds on some interpretable message and fails on
    another. *)
From Stdlib Require Import List Setoid Bool.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPJoint IPRect IPLift IPFamily.
Import ListNotations.

Section Rel.
  Context {A B : Type}.

  Definition srel : Sem (A -> B -> Prop) (A * B) := fun R p => R (fst p) (snd p).
  Definition KA : Observer (A * B) := obs_ker fst.
  Definition KB : Observer (A * B) := obs_ker snd.

  Definition PiA (R : A -> B -> Prop) (a : A) : Prop := exists b, R a b.
  Definition PiB (R : A -> B -> Prop) (b : B) : Prop := exists a, R a b.
  Definition MargEq (R S : A -> B -> Prop) : Prop := (forall a, PiA R a <-> PiA S a) /\ (forall b, PiB R b <-> PiB S b).
  Definition REq (R S : A -> B -> Prop) : Prop := forall a b, R a b <-> S a b.
  Definition Rect (R : A -> B -> Prop) : Prop := forall a b, PiA R a -> PiB R b -> R a b.
  Definition Thin (R : A -> B -> Prop) : Prop :=
    forall a1 b1 a2 b2 a3 b3 a4 b4, R a1 b1 -> R a2 b2 -> R a3 b3 -> R a4 b4 -> a1 = a2 \/ b3 = b4.
  Definition MargDet (R : A -> B -> Prop) : Prop := forall S, MargEq R S -> REq R S.

  Lemma seen_rel_l R p : Seen srel KA R p <-> PiA R (fst p).
  Proof.
    split; [intros (k & Rk & E); exists (snd k); cbn in E; rewrite <- E; exact Rk|].
    intros (b & Rb). exists (fst p, b). split; [exact Rb|reflexivity].
  Qed.

  Lemma seen_rel_r R p : Seen srel KB R p <-> PiB R (snd p).
  Proof.
    split; [intros (k & Rk & E); exists (fst k); cbn in E; rewrite <- E; exact Rk|].
    intros (a & Ra). exists (a, snd p). split; [exact Ra|reflexivity].
  Qed.

  Lemma seen_rel_meet R p : Seen srel (obs_meet KA KB) R p <-> R (fst p) (snd p).
  Proof.
    split; [intros (k & Rk & E1 & E2); cbn in E1, E2; rewrite <- E1, <- E2; exact Rk|].
    intros H. exists p. split; [exact H|split; reflexivity].
  Qed.

  Theorem margeq_comp R S : MargEq R S <-> CompEq KA KB srel srel R S.
  Proof.
    split.
    - intros [HA HB]. split; intros p; rewrite ?seen_rel_l, ?seen_rel_r; [apply HA|apply HB].
    - intros [HA HB]. split.
      + intros a. split; intros (b & H); apply (seen_rel_l _ (a, b)); [apply HA|apply HA]; apply seen_rel_l; exists b; exact H.
      + intros b. split; intros (a & H); apply (seen_rel_r _ (a, b)); [apply HB|apply HB]; apply seen_rel_r; exists a; exact H.
  Qed.

  Theorem req_meet R S : REq R S <-> IEq srel srel (obs_meet KA KB) R S.
  Proof.
    split; [intros H p; rewrite !seen_rel_meet; apply H|].
    intros H a b. pose proof (H (a, b)) as K. rewrite !seen_rel_meet in K. exact K.
  Qed.

  Theorem rect_jrect R : Rect R <-> JRect KA KB srel R.
  Proof.
    split.
    - intros H k k' Rk Rk'. exists (fst k, snd k'). split; [|split; reflexivity].
      apply H; [exists (snd k); exact Rk|exists (fst k'); exact Rk'].
    - intros H a b (b0 & Ra) (a0 & Rb). destruct (H (a, b0) (a0, b) Ra Rb) as (c & Rc & E1 & E2).
      cbn in *. rewrite <- E1, <- E2. exact Rc.
  Qed.

  Theorem thin_jthin R : Thin R <-> JThin KA KB srel R.
  Proof.
    split.
    - intros H k1 k2 k3 k4. apply H.
    - intros H a1 b1 a2 b2 a3 b3 a4 b4 R1 R2 R3 R4. exact (H (a1, b1) (a2, b2) (a3, b3) (a4, b4) R1 R2 R3 R4).
  Qed.

  Theorem rel_rect_lift R S : Rect R -> Rect S -> MargEq R S -> REq R S.
  Proof.
    intros HR HS HM. apply req_meet. apply rect_lift; [apply rect_jrect, HR|apply rect_jrect, HS|apply margeq_comp, HM].
  Qed.

  Theorem rel_thin_det R : Thin R -> MargDet R.
  Proof. intros T S HM. apply req_meet. apply thin_l_lift; [apply thin_jthin, T|apply margeq_comp, HM]. Qed.

  (** Any interpretation into [A * B] is, as far as observers see, a relation. *)
  Lemma seen_rel_of {M} (S2 : Sem M (A * B)) y O p : Seen srel O (fun a b => S2 y (a, b)) p <-> Seen S2 O y p.
  Proof. split; intros ([a b] & H & E); exists (a, b); split; assumption. Qed.

  Theorem rel_det_iff R : (forall a a' : A, a = a' \/ a <> a') -> (forall b b' : B, b = b' \/ b <> b') ->
    (MargDet R <-> Thin R).
  Proof.
    intros DA DB. split; [|apply rel_thin_det].
    intros H. apply thin_jthin. apply (lifts_thin KA KB srel R jpair_indep); [intros i j; apply DA|intros i j; apply DB|].
    intros M2 S2 y [C1 C2].
    assert (E : REq R (fun a b => S2 y (a, b))).
    { apply H, margeq_comp. split; intros p; rewrite seen_rel_of; [apply C1|apply C2]. }
    apply req_meet in E. intros p. rewrite (E p). apply seen_rel_of.
  Qed.
End Rel.

(** ** Degenerate cases *)
Theorem total_thin {M I} (O : Observer I) (S : Sem M I) x : JThin O (obs_total I) S x.
Proof. intros k1 k2 k3 k4 _ _ _ _. right. exact Logic.I. Qed.

Theorem total_indep {I} (O : Observer I) : Indep O (obs_total I).
Proof. intros k k'. exists k. split; [apply o_refl|exact Logic.I]. Qed.

Theorem ip2_degenerate {M I} (O1 O2 : Observer I) (S : Sem M I) x Os :
  (~ Interpretable S x -> JRect O1 O2 S x /\ JThin O1 O2 S x /\ FRect S Os x /\ Lifts O1 O2 S x) /\
  JThin O1 (obs_total I) S x /\ Lifts O1 (obs_total I) S x /\ Indep O1 (obs_total I).
Proof.
  split; [intros N; split; [apply uninterp_rect, N|split; [apply uninterp_thin, N|split; [apply uninterp_frect, N|apply thin_lifts, uninterp_thin, N]]]|].
  split; [apply total_thin|]. split; [apply thin_lifts, total_thin|apply total_indep].
Qed.

Theorem rel_empty {A B : Type} : Rect (fun (_ : A) (_ : B) => False) /\ Thin (fun (_ : A) (_ : B) => False).
Proof. split; [intros a b (_ & [])|intros a1 b1 a2 b2 a3 b3 a4 b4 []]. Qed.

(** ** Non-vacuity *)
Definition rrow : bool -> bool -> Prop := fun a _ => a = false.
Definition rdiag : bool -> bool -> Prop := fun a b => a = b.

Lemma bool_dec' (a b : bool) : a = b \/ a <> b.
Proof. destruct a, b; auto; right; discriminate. Qed.

Theorem ip2_nonvacuous :
  (CompEq OA OB sshape sshape Full Diag /\ ~ CompEq OA OB sshape sshape Pt Full) /\
  (IEq sshape sshape (obs_meet OA OB) Diag Diag /\ ~ IEq sshape sshape (obs_meet OA OB) Full Diag) /\
  (JRect OA OB sshape Full /\ ~ JRect OA OB sshape Diag) /\
  (JThin OA OB sshape Row /\ ~ JThin OA OB sshape Full) /\
  (MUnamb OA OB sshape Pt /\ ~ MUnamb OA OB sshape Row) /\
  (Indep OA OB /\ ~ Indep (obs_eq bool) (obs_eq bool)) /\
  (Lifts OA OB sshape Row /\ ~ Lifts OA OB sshape Full) /\
  (FRect parity [P1; P2] false /\ ~ FRect parity [P1; P2; P3] false) /\
  (Rect rrow /\ ~ Rect rdiag) /\ (Thin rrow /\ ~ Thin rdiag) /\ (MargDet rrow /\ ~ MargDet rdiag).
Proof.
  destruct strict_chain as (Th & NMu & Re & NTh & _ & _).
  destruct jpair_strict as (_ & _ & (Dg & NRe) & _ & Cf & NJ).
  assert (NThd : ~ Thin rdiag).
  { intros T. destruct (T false false true true false false true true eq_refl eq_refl eq_refl eq_refl) as [E|E]; discriminate E. }
  split; [split; [exact Cf|]|].
  { intros [H _]. destruct (proj2 (H (true, true)) (seen_intro _ _ _ _ Logic.I)) as (k & E & E'). cbn in E, E'. subst k. cbn in E'. discriminate E'. }
  split; [split; [exact Dg|exact NJ]|]. split; [split; [exact Re|exact NRe]|]. split; [split; [exact Th|exact NTh]|].
  split; [split; [apply unamb_munamb; intros k k' A B; cbn in *; congruence|exact NMu]|].
  split; [split; [apply jpair_indep|exact (proj2 (proj2 lifts_needs_indep))]|].
  split; [exact shape_lifts|]. split; [split; [apply frect_pair, parity_pair_rect|apply parity_not_frect]|].
  split; [split|].
  - intros a b (b0 & H) _. exact H.
  - intros R. assert (D : rdiag false true) by (apply R; [exists false|exists true]; reflexivity). discriminate D.
  - split; [split; [intros a1 b1 a2 b2 a3 b3 a4 b4 H1 H2 _ _; left; unfold rrow in *; congruence|exact NThd]|].
    split; [apply rel_thin_det; intros a1 b1 a2 b2 a3 b3 a4 b4 H1 H2 _ _; left; unfold rrow in *; congruence|].
    intros H. apply NThd. apply (rel_det_iff rdiag bool_dec' bool_dec'). exact H.
Qed.
