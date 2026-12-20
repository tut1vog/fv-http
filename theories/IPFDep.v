(** * IP28 (file IPFDep): where the finite-family NS condition stops -- dependent observers

    Intent Preservation (IP), phase II-B.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    [IPFLift.flifts_iff] has two halves.  Sufficiency
    ([IPFLift.fthin_flifts]) needs no independence at all, so it holds
    for every non-empty family.  Necessity ([IPFLift.flifts_thin]) uses,
    of joint independence, exactly that each position is independent of
    the meet of the other positions ([SIndep]); [findep_iff_split]: that
    is joint independence again, so the hypothesis is not weakened by
    stating it this way ([flifts_thin_split] is the necessity under
    [SIndep]).

    Boundary for dependent families:
    - Pairwise independence is not enough ([xor_boundary]).  The XOR
      family on [bool * bool]: the two coordinates [OA], [OB] and their
      exclusive or [X3].  Any two of them are independent ([xor_pindep]),
      the three are not ([xor_not_findep]).  The diagonal message
      [IPRect.Diag] is ambiguous in [OA] and in [OB] ([xor_diag_not_fthin],
      so not [FThin]) and yet lifts for the family ([xor_diag_flifts]):
      the third observer's class (xor = 0) and one coordinate determine
      the other.  It does not lift for the pair [OA], [OB] alone
      ([xor_diag_not_lifts]), so under pairwise independence family
      lifting does not imply pairwise lifting either.
    - Redundant members ([flifts_drop]): a member coarser than another
      member can be removed without changing [FLifts]; in particular a
      duplicated member ([dup_flifts]: [[O; O]] lifts every message).
      [FThin] is positional and does change: [[OA; OA]] on [Full] is not
      [FThin] ([dup_boundary]) -- the two positions are two ambiguous
      "dimensions" carrying the same information; independence fails
      for them ([dup_boundary]: not even pairwise independent).  So the
      NS condition is about dimensions that are independent; for a
      family with redundancy, remove the redundant members first
      ([flifts_drop]) -- this is how [FThin] of a reduced family can
      still decide lifting ([refined_boundary]). *)
From Stdlib Require Import List Setoid Bool.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPJoint IPRect IPLift IPFamily IPFLift.
Import ListNotations.

(** ** Split independence *)
Section Split.
  Context {I : Type}.

  Definition SIndep (Os : list (Observer I)) : Prop :=
    forall l1 l2 Oi, Os = l1 ++ Oi :: l2 -> Indep Oi (obs_meets (l1 ++ l2)).

  Lemma indep_coarser (O A B : Observer I) : Finer A B -> Indep O A -> Indep O B.
  Proof. intros F H k k'. destruct (H k k') as (c & C1 & C2). exists c. split; [exact C1|apply F, C2]. Qed.

  Theorem findep_iff_split Os : FIndep Os <-> SIndep Os.
  Proof.
    split; [intros H l1 l2 Oi ->; apply findep_split, H|].
    induction Os as [|O Os IH]; intros H.
    - intros f. exists (f 0). intros [|m] O Hm; discriminate Hm.
    - apply findep_cons. split; [exact (H [] Os O eq_refl)|]. apply IH.
      intros l1 l2 Oi E. subst Os. apply (indep_coarser Oi (obs_meets (O :: l1 ++ l2))).
      + intros i j [_ E]. exact E.
      + exact (H (O :: l1) l2 Oi eq_refl).
  Qed.

  Theorem flifts_thin_split Os {M} (S : Sem M I) x : SIndep Os -> ODec Os -> FLifts Os S x -> FThin Os S x.
  Proof. intros H. apply flifts_thin, findep_iff_split, H. Qed.

  (** ** Redundant members *)
  Theorem flifts_drop O O' Os {M} (S : Sem M I) x :
    In O' Os -> Finer O' O -> (FLifts (O :: Os) S x <-> FLifts Os S x).
  Proof.
    intros K F. split.
    - intros L M2 S2 y E. apply (ieq_finer _ _ (meets_incl (O :: Os) Os (fun O0 K0 => or_intror K0))).
      apply L. intros O0 [<-|K0]; [exact (ieq_finer _ _ F _ _ _ _ (E O' K))|exact (E O0 K0)].
    - intros L M2 S2 y E. refine (ieq_finer (obs_meets Os) _ _ _ _ _ _ (L M2 S2 y (fun O0 K0 => E O0 (or_intror K0)))).
      intros i j e. split; [exact (F i j (meets_finer Os O' K i j e))|exact e].
  Qed.

  Theorem dup_flifts (O : Observer I) {M} (S : Sem M I) x : FLifts [O; O] S x.
  Proof. apply (flifts_drop O O [O] S x (or_introl eq_refl) (finer_refl O)), flifts_single. Qed.
End Split.

(** ** The XOR family: pairwise but not jointly independent *)
Definition X3 : Observer (bool * bool) := obs_ker (fun p : bool * bool => xorb (fst p) (snd p)).
Definition xfam : list (Observer (bool * bool)) := [OA; OB; X3].

Ltac bb_witness :=
  first [ exists (false, false); split; reflexivity | exists (false, true); split; reflexivity
        | exists (true, false); split; reflexivity | exists (true, true); split; reflexivity ].

Theorem xor_pindep : PIndep xfam.
Proof.
  intros [|[|[|i]]] [|[|[|j]]] Oi Oj N Hi Hj; cbn in Hi, Hj; try discriminate;
    try (match goal with H : nth_error [] ?n = Some _ |- _ => destruct n; discriminate H end);
    try (exfalso; apply N; reflexivity);
    injection Hi as <-; injection Hj as <-; intros [a b] [a' b']; destruct a, b, a', b'; bb_witness.
Qed.

Theorem xor_not_findep : ~ FIndep xfam.
Proof.
  intros H. destruct (H (fun m => match m with 0 | 1 => (false, false) | _ => (true, false) end)) as ([a b] & C).
  pose proof (C 0 OA eq_refl) as A. pose proof (C 1 OB eq_refl) as B. pose proof (C 2 X3 eq_refl) as E.
  cbn in A, B, E. subst. discriminate E.
Qed.

Theorem xor_diag_flifts : FLifts xfam sshape Diag.
Proof.
  intros M2 S2 y E. pose proof (E OA (or_introl eq_refl)) as EA. pose proof (E X3 (or_intror (or_intror (or_introl eq_refl)))) as EX.
  assert (Z : forall j, S2 y j -> fst j = snd j).
  { intros j Sj. destruct (proj2 (EX j) (seen_intro _ _ _ _ Sj)) as ([a b] & D & X). cbn in D, X. subst b.
    destruct j as [c d]. cbn in X |- *. destruct a, c, d; cbn in X; congruence. }
  apply ieq_lift. split.
  - intros i Di. destruct (proj1 (EA i) (seen_intro _ _ _ _ Di)) as (j & Sj & A). exists j. split; [exact Sj|].
    pose proof (Z j Sj) as Zj. cbn in Di, A |- *. destruct i as [a b], j as [c d]. cbn in *. subst. repeat split.
  - intros j Sj. exists j. split; [exact (Z j Sj)|]. repeat split.
Qed.

Theorem xor_diag_not_fthin : ~ FThin xfam sshape Diag.
Proof.
  intros T. destruct (T 0 1 OA OB ltac:(discriminate) eq_refl eq_refl (false, false) (true, true) (false, false) (true, true)
    eq_refl eq_refl eq_refl eq_refl) as [A|A]; discriminate A.
Qed.

Theorem xor_diag_not_lifts : ~ Lifts OA OB sshape Diag.
Proof.
  intros L. destruct diag_anti_loss as (C & N & _). exact (N (L _ sshape Anti C)).
Qed.

Theorem xor_boundary :
  xfam <> [] /\ ODec xfam /\ PIndep xfam /\ ~ FIndep xfam /\
  FLifts xfam sshape Diag /\ ~ FThin xfam sshape Diag /\ ~ Lifts OA OB sshape Diag.
Proof.
  split; [discriminate|]. split.
  { intros O [<-|[<-|[<-|[]]]] [a b] [c d]; cbn; destruct a, b, c, d; (left; reflexivity) || (right; discriminate). }
  split; [exact xor_pindep|]. split; [exact xor_not_findep|]. split; [exact xor_diag_flifts|].
  split; [exact xor_diag_not_fthin|exact xor_diag_not_lifts].
Qed.

(** ** Duplicated and refined members *)
Lemma oa_not_indep_self : ~ Indep OA OA.
Proof. intros H. destruct (H (false, false) (true, false)) as (c & A & B). cbn in A, B. congruence. Qed.

Theorem dup_boundary :
  FLifts [OA; OA] sshape Full /\ ~ FThin [OA; OA] sshape Full /\ ~ PIndep [OA; OA] /\ ~ FIndep [OA; OA].
Proof.
  split; [apply dup_flifts|]. split.
  - intros T. destruct (T 0 1 OA OA ltac:(discriminate) eq_refl eq_refl (false, false) (true, false) (false, false) (true, false)
      Logic.I Logic.I Logic.I Logic.I) as [A|A]; discriminate A.
  - split; [intros P; exact (oa_not_indep_self (P 0 1 OA OA ltac:(discriminate) eq_refl eq_refl))|].
    intros H. apply oa_not_indep_self, findep_two, H.
Qed.

(** A member finer than another: the coarser one is redundant; after dropping it the NS condition applies again. *)
Theorem refined_boundary :
  FLifts [OA; obs_eq (bool * bool)] sshape Full /\ ~ FThin [OA; obs_eq (bool * bool)] sshape Full /\
  (FLifts [OA; obs_eq (bool * bool)] sshape Full <-> FLifts [obs_eq (bool * bool)] sshape Full) /\
  FThin [obs_eq (bool * bool)] sshape Full.
Proof.
  assert (D : FLifts [OA; obs_eq (bool * bool)] sshape Full <-> FLifts [obs_eq (bool * bool)] sshape Full).
  { apply (flifts_drop OA (obs_eq _) [obs_eq _]); [left; reflexivity|apply finer_eq]. }
  split; [apply D, flifts_single|]. split; [|split; [exact D|apply fthin_single]].
  intros T. destruct (T 0 1 OA (obs_eq _) ltac:(discriminate) eq_refl eq_refl (false, false) (true, false) (false, false) (true, false)
    Logic.I Logic.I Logic.I Logic.I) as [A|A]; discriminate A.
Qed.
