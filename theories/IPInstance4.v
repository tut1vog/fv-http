(** * IP39-IP40 (file IPInstance4): strict separations and the summary of IP-III-A

    IP39, instances.  All on small finite intent spaces; every message
    used to separate two properties is interpretable unless stated.
    - Independent family (three bits [IPInstance3.pfam], jointly
      independent with decidable equivalences):
      [Line] (one ambiguous coordinate) is [FThin], lifts exactly and
      soundly, and does not lift completeness ([line_asym]);
      [Plane] (two ambiguous coordinates) is [FRect] and [FRelRect],
      lifts soundness, does not lift exactly ([plane_asym]);
      parity is rectangular for every pair of coordinates, so soundness
      lifts for each pair, and not for the family ([parity_sound]).
    - XOR family [IPFDep.xfam] (pairwise, not jointly independent):
      the full message [Full] is [FRelRect] (soundness lifts) and not
      [FRect], and it does not lift exactly (witness [stri], the three
      points other than (1,0)) ([xor_full]); the diagonal [Diag] is
      [FRelRect] and lifts exactly, and is neither [FRect] nor [FThin]
      ([xor_diag]); [stri] itself is not [FRelRect] ([xor_tri]).
    - Duplicated member [[OA; OA]]: [FRelRect] and completeness lifting
      hold for every message; [Full] is not [FRect] ([dup_asym]).
    - Uninterpretable message and empty family ([empty_asym]): [Void]
      is [FRect], [FRelRect] and lifts completeness for [pfam]; for the
      empty family [FRect] still holds (its guard) while [FRelRect]
      fails; an interpretable message is [FRelRect] for the empty family
      and does not lift completeness.
    - A family where completeness lifts on an interpretable message that
      is not [FRelRect] ([pinned_case]: two observers on [bool * bool]
      that each pin one point of the diagonal).
    - An explicit realisability constraint ([v_case]): with the
      constraint "both coordinates equal", [Diag] is [FRelRectV] for
      the coordinate pair and not [FRelRect].
    [strict_asym] collects the strict inclusions; [ip4_nonvacuous]: each
    new property holds and fails on interpretable instances.

    IP40, summary.  [asym_table]: exact lifting <-> [FThin] (non-empty,
    jointly independent, decidable; sufficiency needs only non-empty);
    source-side soundness lifting <-> [FRelRect] (no hypothesis)
    <-> [FRect] (non-empty, jointly independent); target-side
    completeness lifting <-> [FRelRect] of the target (no hypothesis);
    source-side completeness lifting <-> [FNoEscape] (decidable);
    sound and complete => exact => sound. *)
From Stdlib Require Import List Setoid Bool.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPJoint IPRect IPLift IPFamily IPFLift IPFDep IPInstance3 IPAsym IPRelRect IPDual.
Import ListNotations.

(** ** Independent family *)
Lemma line_frect : FRect s3 pfam Line.
Proof. apply fthin_frect, (proj1 (proj2 line_case)). Qed.

Theorem line_asym :
  FThin pfam s3 Line /\ FLifts pfam s3 Line /\ FRect s3 pfam Line /\ FRelRect pfam s3 Line /\ FSoundLifts pfam s3 Line /\
  FCompleteEq pfam s3 Line /\ ~ FCompleteLifts pfam s3 Line /\ ~ FNoEscape pfam s3 Line.
Proof.
  destruct line_case as (_ & T & L & _).
  assert (NC : ~ FCompleteLifts pfam s3 Line).
  { apply (fcomplete_degenerate pfam 0 1 P1 P2 s3 Line pfam_findep pfam_odec ltac:(discriminate) eq_refl eq_refl).
    - exists (false, false, false), (true, false, false). cbn. discriminate.
    - exists (false, false, false), (false, true, false). cbn. discriminate.
    - exists (false, false, false). reflexivity. }
  split; [exact T|]. split; [exact L|]. split; [exact line_frect|].
  split; [apply flifts_relrect, L|]. split; [apply flifts_sound, L|].
  split; [exact (proj2 (proj1 (flifts_split pfam s3 Line) L))|]. split; [exact NC|].
  intros N. apply NC, noescape_complete; [exact pfam_odec|exact N].
Qed.

Theorem plane_relrect : FRelRect pfam s3 Plane.
Proof.
  intros [[a b] c] H. apply seen_intro. destruct (H P1 (or_introl eq_refl)) as ([[a' b'] c'] & Sk & E).
  cbn in Sk, E |- *. subst. exact Sk.
Qed.

Theorem plane_asym :
  FRect s3 pfam Plane /\ FRelRect pfam s3 Plane /\ FSoundLifts pfam s3 Plane /\ FCompleteInto pfam s3 Plane /\
  ~ FThin pfam s3 Plane /\ ~ FLifts pfam s3 Plane /\ ~ FCompleteEq pfam s3 Plane.
Proof.
  destruct plane_case as (NT & NL & _).
  split; [apply relrect_frect; [exact pfam_findep|exact plane_relrect]|]. split; [exact plane_relrect|].
  split; [apply fsound_relrect_iff, plane_relrect|]. split; [apply fcomplete_into_iff, plane_relrect|].
  split; [exact NT|]. split; [exact NL|].
  intros C. apply NL, flifts_sound_completeeq. split; [apply fsound_relrect_iff, plane_relrect|exact C].
Qed.

Theorem parity_sound m :
  FSoundLifts [P1; P2] parity m /\ FSoundLifts [P1; P3] parity m /\ FSoundLifts [P2; P3] parity m /\
  ~ FSoundLifts pfam parity m /\ ~ FRelRect pfam parity m.
Proof.
  destruct (parity_pair_rect m) as (A & B & C).
  assert (N : ~ FRelRect pfam parity m) by (intros R; exact (parity_not_frect m (relrect_frect pfam parity m pfam_findep R))).
  split; [apply frect_sound; [discriminate|apply frect_pair, A]|].
  split; [apply frect_sound; [discriminate|apply frect_pair, B]|].
  split; [apply frect_sound; [discriminate|apply frect_pair, C]|].
  split; [intros L; apply N, fsound_relrect_iff, L|exact N].
Qed.

(** ** The XOR family *)
Definition stri : Sem unit (bool * bool) := fun _ p => p <> (true, false).

Lemma xor_full_relrect : FRelRect xfam sshape Full.
Proof. intros c _. apply seen_intro. exact Logic.I. Qed.

Lemma stri_comp : forall O, In O xfam -> IEq sshape stri O Full tt.
Proof.
  intros O [<-|[<-|[<-|[]]]]; apply ieq_lift; (split; [|intros j Sj; exists j; split; [exact Logic.I|apply o_refl]]).
  - intros [a b] _. exists (a, a). split; [destruct a; discriminate|reflexivity].
  - intros [a b] _. exists (b, b). split; [destruct b; discriminate|reflexivity].
  - intros [a b] _. exists (false, xorb a b). split; [discriminate|cbn; destruct a, b; reflexivity].
Qed.

Lemma stri_not_joint : ~ IEq sshape stri (obs_meets xfam) Full tt.
Proof.
  intros H. destruct (proj1 (H (true, false)) (seen_intro sshape _ Full (true, false) Logic.I)) as ([a b] & Sk & E1 & E2 & _).
  cbn in Sk, E1, E2. subst. apply Sk. reflexivity.
Qed.

Theorem xor_full :
  FRelRect xfam sshape Full /\ FSoundLifts xfam sshape Full /\ ~ FRect sshape xfam Full /\
  ~ FLifts xfam sshape Full /\ ~ FThin xfam sshape Full.
Proof.
  assert (NL : ~ FLifts xfam sshape Full) by (intros L; exact (stri_not_joint (L _ stri tt stri_comp))).
  split; [exact xor_full_relrect|]. split; [apply fsound_relrect_iff, xor_full_relrect|]. split.
  - intros R. destruct (R (ex_intro _ (false, false) Logic.I) [(false, false); (false, false); (true, false)] ltac:(repeat constructor))
      as ([a b] & _ & F).
    inversion F as [|? ? ? ? A F1]; subst. inversion F1 as [|? ? ? ? B F2]; subst. inversion F2 as [|? ? ? ? C _]; subst.
    cbn in A, B, C. subst. discriminate C.
  - split; [exact NL|]. intros T. exact (NL (fthin_flifts xfam sshape Full ltac:(discriminate) T)).
Qed.

Theorem xor_diag :
  FRelRect xfam sshape Diag /\ FLifts xfam sshape Diag /\ ~ FRect sshape xfam Diag /\ ~ FThin xfam sshape Diag.
Proof.
  split; [apply flifts_relrect, xor_diag_flifts|]. split; [exact xor_diag_flifts|]. split; [|exact xor_diag_not_fthin].
  intros R. destruct (R (ex_intro _ (false, false) eq_refl) [(false, false); (true, true); (false, false)] ltac:(repeat constructor))
    as ([a b] & D & F).
  inversion F as [|? ? ? ? A F1]; subst. inversion F1 as [|? ? ? ? B _]; subst.
  cbn in D, A, B. congruence.
Qed.

Theorem xor_tri : ~ FRelRect xfam stri tt /\ ~ FSoundLifts xfam stri tt.
Proof.
  assert (N : ~ FRelRect xfam stri tt).
  { intros R. destruct (R (true, false)) as ([a b] & Sk & E1 & E2 & _).
    - intros O [<-|[<-|[<-|[]]]]; [exists (true, true)|exists (false, false)|exists (false, true)];
        (split; [discriminate|reflexivity]).
    - cbn in Sk, E1, E2. subst. apply Sk. reflexivity. }
  split; [exact N|intros L; apply N, fsound_relrect_iff, L].
Qed.

(** ** Duplicated member *)
Theorem dup_asym :
  (forall {M} (S : Sem M (bool * bool)) x, FRelRect [OA; OA] S x /\ FCompleteLifts [OA; OA] S x) /\
  ~ FRect sshape [OA; OA] Full /\ FLifts [OA; OA] sshape Full /\ ~ FThin [OA; OA] sshape Full.
Proof.
  split.
  { intros M S x. split.
    - apply (relrect_members [OA]); [intros O; cbn; tauto|apply relrect_single].
    - apply (fcomplete_finest OA); [left; reflexivity|intros O' [<-|[<-|[]]]; apply finer_refl]. }
  split.
  - intros R. destruct (R (ex_intro _ (false, false) Logic.I) [(false, false); (true, false)] ltac:(repeat constructor))
      as ([a b] & _ & F).
    inversion F as [|? ? ? ? A F1]; subst. inversion F1 as [|? ? ? ? B _]; subst. cbn in A, B. congruence.
  - destruct dup_boundary as (A & B & _). split; assumption.
Qed.

(** ** Uninterpretable message and empty family *)
Lemma void_uninterp : ~ Interpretable s3 Void.
Proof. intros ([[a b] c] & E). discriminate E. Qed.

Theorem empty_asym :
  (FRect s3 pfam Void /\ FRelRect pfam s3 Void /\ FSoundLifts pfam s3 Void /\ FCompleteLifts pfam s3 Void) /\
  (FRect s3 [] Void /\ ~ FRelRect [] s3 Void /\ FCompleteLifts [] s3 Void) /\
  (FRelRect [] s3 Line /\ ~ FCompleteLifts [] s3 Line).
Proof.
  assert (NE : pfam <> []) by discriminate.
  split; [split; [apply uninterp_frect, void_uninterp|]|].
  { split; [apply relrect_uninterp; [exact NE|exact void_uninterp]|].
    split; [apply fsound_relrect_iff, relrect_uninterp; [exact NE|exact void_uninterp]|apply fcomplete_uninterp, void_uninterp]. }
  split; [split; [apply uninterp_frect, void_uninterp|split]|].
  - intros R. apply void_uninterp. exact (proj1 (relrect_nil s3 Void) R (false, false, false)).
  - apply fcomplete_nil, void_uninterp.
  - split; [apply relrect_nil; intros _; exists (false, false, false); reflexivity|].
    intros C. apply (proj1 (fcomplete_nil s3 Line) C). exists (false, false, false). reflexivity.
Qed.

(** ** Completeness lifts on an interpretable message that is not relatively rectangular *)
Definition h1 (p : bool * bool) : nat := match p with (false, _) => 0 | (true, true) => 1 | (true, false) => 2 end.
Definition h2 (p : bool * bool) : nat := match p with (_, true) => 0 | (false, false) => 1 | (true, false) => 2 end.
Definition Q1 : Observer (bool * bool) := obs_ker h1.
Definition Q2 : Observer (bool * bool) := obs_ker h2.
Definition qfam : list (Observer (bool * bool)) := [Q1; Q2].

Theorem pinned_case :
  Interpretable sshape Diag /\ FPinned qfam sshape Diag /\ FCompleteLifts qfam sshape Diag /\
  ~ FRelRect qfam sshape Diag /\ ~ FSoundLifts qfam sshape Diag.
Proof.
  assert (P : FPinned qfam sshape Diag).
  { intros [a b] Sk. cbn in Sk. subst b. destruct a.
    - exists Q1. split; [left; reflexivity|]. intros [c d] E. destruct c, d; cbn in E; try discriminate E. apply o_refl.
    - exists Q2. split; [right; left; reflexivity|]. intros [c d] E. destruct c, d; cbn in E; try discriminate E. apply o_refl. }
  assert (N : ~ FRelRect qfam sshape Diag).
  { intros R. destruct (R (false, true)) as ([a b] & Sk & E1 & E2 & _).
    - intros O [<-|[<-|[]]]; [exists (false, false)|exists (true, true)]; split; reflexivity.
    - cbn in Sk, E1, E2. subst b. destruct a; cbn in E1, E2; discriminate. }
  split; [exists (false, false); reflexivity|]. split; [exact P|]. split; [apply pinned_complete, P|].
  split; [exact N|intros L; apply N, fsound_relrect_iff, L].
Qed.

(** ** An explicit realisability constraint *)
Definition Vdiag (p : bool * bool) : Prop := fst p = snd p.

Theorem v_case :
  FRelRectV Vdiag [OA; OB] sshape Diag /\ FSoundLiftsV Vdiag [OA; OB] sshape Diag /\
  ~ FRelRect [OA; OB] sshape Diag /\ ~ FSoundLifts [OA; OB] sshape Diag.
Proof.
  assert (V : FRelRectV Vdiag [OA; OB] sshape Diag) by (intros c Vc _; apply seen_intro; exact Vc).
  assert (N : ~ FRelRect [OA; OB] sshape Diag) by (rewrite (relrect_two OA OB sshape Diag jpair_indep); exact diag_not_rect).
  split; [exact V|]. split; [apply fsound_v_iff, V|]. split; [exact N|intros L; apply N, fsound_relrect_iff, L].
Qed.

(** ** Strict inclusions *)
Theorem strict_asym :
  (FRect s3 pfam Plane /\ ~ FThin pfam s3 Plane) /\
  (FRelRect xfam sshape Full /\ ~ FRect sshape xfam Full) /\
  (FRelRect [OA; OA] sshape Full /\ ~ FRect sshape [OA; OA] Full) /\
  (FSoundLifts pfam s3 Plane /\ ~ FLifts pfam s3 Plane) /\
  (FLifts xfam sshape Diag /\ ~ FThin xfam sshape Diag) /\
  (FLifts pfam s3 Line /\ ~ (FSoundLifts pfam s3 Line /\ FCompleteLifts pfam s3 Line)) /\
  (FCompleteLifts qfam sshape Diag /\ ~ FSoundLifts qfam sshape Diag) /\
  (FCompleteEq pfam s3 Line /\ ~ FCompleteLifts pfam s3 Line) /\
  (FRelRectV Vdiag [OA; OB] sshape Diag /\ ~ FRelRect [OA; OB] sshape Diag).
Proof.
  destruct line_asym as (_ & LL & _ & _ & _ & LE & LC & _). destruct plane_asym as (PR & _ & PS & _ & PT & PL & _).
  destruct xor_full as (XR & _ & XN & _). destruct xor_diag as (_ & DL & _ & DT). destruct dup_asym as (DA & DN & _).
  destruct pinned_case as (_ & _ & QC & _ & QS). destruct v_case as (V & _ & VN & _).
  split; [split; assumption|]. split; [split; assumption|]. split; [split; [apply DA|exact DN]|].
  split; [split; assumption|]. split; [split; assumption|]. split; [split; [exact LL|intros [_ C]; exact (LC C)]|].
  split; [split; assumption|]. split; [split; assumption|]. split; assumption.
Qed.

(** ** IP40: the summary *)
Theorem asym_table {I M} (Os : list (Observer I)) (S : Sem M I) (x : M) :
  ((Os <> [] -> FIndep Os -> ODec Os -> (FLifts Os S x <-> FThin Os S x)) /\ (Os <> [] -> FThin Os S x -> FLifts Os S x)) /\
  ((FSoundLifts Os S x <-> FRelRect Os S x) /\ (Os <> [] -> FIndep Os -> (FSoundLifts Os S x <-> FRect S Os x)) /\
   (Os <> [] -> FRect S Os x -> FSoundLifts Os S x)) /\
  ((FCompleteInto Os S x <-> FRelRect Os S x) /\ (ODec Os -> (FCompleteLifts Os S x <-> FNoEscape Os S x)) /\
   (FPinned Os S x -> FCompleteLifts Os S x)) /\
  ((FSoundLifts Os S x /\ FCompleteLifts Os S x -> FLifts Os S x) /\ (FLifts Os S x -> FSoundLifts Os S x) /\
   (FLifts Os S x <-> FSoundLifts Os S x /\ FCompleteEq Os S x)).
Proof.
  split; [split; [apply flifts_iff|apply fthin_flifts]|].
  split; [split; [apply fsound_relrect_iff|split; [apply fsound_lifts_iff|apply frect_sound]]|].
  split; [split; [apply fcomplete_into_iff|split; [apply fcomplete_lifts_iff|apply pinned_complete]]|].
  split; [intros [A B]; apply fsound_complete_flifts; assumption|split; [apply flifts_sound|apply flifts_sound_completeeq]].
Qed.

(** ** Non-vacuity *)
Theorem ip4_nonvacuous :
  (FRelRect pfam s3 Plane /\ ~ FRelRect pfam parity false) /\
  (FSoundLifts xfam sshape Full /\ ~ FSoundLifts xfam stri tt) /\
  (FCompleteInto pfam s3 Plane /\ ~ FCompleteInto pfam parity true) /\
  (FCompleteLifts qfam sshape Diag /\ ~ FCompleteLifts pfam s3 Line) /\
  (FPinned qfam sshape Diag /\ ~ FNoEscape pfam s3 Line) /\
  (FRelRectV Vdiag [OA; OB] sshape Diag /\ ~ FRelRectV (fun _ => True) [OA; OB] sshape Diag) /\
  (FSoundLiftsV Vdiag [OA; OB] sshape Diag /\ ~ FSoundLiftsV (fun _ => True) [OA; OB] sshape Diag) /\
  (Interpretable s3 Plane /\ Interpretable parity false /\ Interpretable s3 Line /\ Interpretable sshape Diag /\
   Interpretable sshape Full /\ Interpretable stri tt).
Proof.
  destruct plane_asym as (_ & PR & _ & PI & _). destruct line_asym as (_ & _ & _ & _ & _ & _ & LC & LN).
  destruct xor_full as (_ & XS & _). destruct xor_tri as (_ & TS). destruct pinned_case as (_ & QP & QC & _).
  destruct v_case as (V & VS & VN & VSN).
  split; [split; [exact PR|exact (proj2 (proj2 (proj2 (proj2 (parity_sound false)))))]|].
  split; [split; assumption|].
  split; [split; [exact PI|intros C; apply (proj2 (proj2 (proj2 (proj2 (parity_sound true))))), fcomplete_into_iff, C]|].
  split; [split; assumption|]. split; [split; assumption|].
  split; [split; [exact V|intros H; apply VN, relrect_v_true, H]|].
  split; [split; [exact VS|intros H; apply VSN, fsound_v_true, H]|].
  split; [exists (false, false, false); reflexivity|]. split; [exists (false, false, false); reflexivity|].
  split; [exists (false, false, false); reflexivity|]. split; [exists (false, false); reflexivity|].
  split; [exists (false, false); exact Logic.I|]. exists (false, false). discriminate.
Qed.
