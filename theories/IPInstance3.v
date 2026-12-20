(** * IP29 (file IPInstance3): degenerate cases and non-vacuous instances of IP-II-B

    Three bits [IPFamily.bits] with the coordinate observers
    [IPFamily.P1], [IPFamily.P2], [IPFamily.P3] (the family [pfam]):
    jointly independent ([pfam_findep]) with decidable equivalences
    ([pfam_odec]), so [IPFLift.flifts_iff] applies to it.  Messages
    ([s3], all interpretable except [Void]):
    - [Line]  = {(0,0,c)}: ambiguous in the third coordinate only;
      [FThin], [FOne], lifts ([line_case]).
    - [Plane] = {(0,b,c)}: ambiguous in two coordinates; not [FThin]
      and does not lift; the witness of non-lifting is explicit:
      [PDiag] = {(0,b,b)} has the same observation for each of the three
      coordinates and a different joint observation ([plane_case]).
    - parity ([IPFamily.parity]): neither message is [FThin]
      ([parity_not_fthin]), so neither lifts ([parity_not_flifts]),
      consistently with [IPFamily.parity_not_joint]; each is rectangular
      for every pair of coordinates ([IPFamily.parity_pair_rect]) but
      not thin for the pair (P1, P2).  Pairwise rectangularity is
      a condition on pairs of messages, pairwise thinness a condition
      on the input alone: parity separates them.
    Degenerate cases ([degenerate_cases]):
    - the empty family: [FThin] and [FIndep] hold, [FLifts] fails on the
      inhabited intent space [bits] ([IPFLift.flifts_nil]), so
      [flifts_iff] needs [Os <> []];
    - a singleton family lifts every message and is always [FThin]
      (here on [Cube], ambiguous in its only dimension);
    - an uninterpretable message ([Void]) is [FThin] and lifts;
    - a duplicated observer: [IPFDep.dup_boundary].
    [ambdec_line]: [IPFLift.ambdec_finite] on a finite message.
    [ip3_nonvacuous]: [FLifts], [FThin], [FOne], [FNoTwo], [FIndep],
    [PIndep], [Amb] each hold on some interpretable instance and fail
    on another. *)
From Stdlib Require Import List Setoid Bool.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPJoint IPRect IPLift IPFamily IPFLift IPFDep.
Import ListNotations.

Definition pfam : list (Observer bits) := [P1; P2; P3].

Inductive shape3 := Line | Plane | PDiag | Cube | Void.

Definition sbit (m : shape3) (a b c : bool) : bool :=
  match m with
  | Line => negb a && negb b
  | Plane => negb a
  | PDiag => negb a && eqb b c
  | Cube => true
  | Void => false
  end.

Definition s3 : Sem shape3 bits := fun m t => sbit m (fst (fst t)) (snd (fst t)) (snd t) = true.

Theorem pfam_findep : FIndep pfam.
Proof.
  intros f. exists (fst (fst (f 0)), snd (fst (f 1)), snd (f 2)).
  intros [|[|[|m]]] O Hm; cbn in Hm; [injection Hm as <-; reflexivity|injection Hm as <-; reflexivity|injection Hm as <-; reflexivity|].
  destruct m; discriminate Hm.
Qed.

Theorem pfam_odec : ODec pfam.
Proof. intros O [<-|[<-|[<-|[]]]] [[a b] c] [[a' b'] c']; cbn; destruct a, b, c, a', b', c'; (left; reflexivity) || (right; discriminate). Qed.

Lemma pfam_nonempty : pfam <> [].
Proof. discriminate. Qed.

Ltac s3_ieq f :=
  apply ieq_lift; split; intros [[a b] c] H; exists (f a b c); destruct a, b, c; cbn in *; try discriminate H; split; reflexivity.

(** ** One ambiguous dimension *)
Theorem line_case : FOne pfam s3 Line /\ FThin pfam s3 Line /\ FLifts pfam s3 Line /\ Amb P3 s3 Line.
Proof.
  assert (F : FOne pfam s3 Line).
  { exists 2. intros [|[|[|j]]] Oj N Hj; cbn in Hj; [injection Hj as <-|injection Hj as <-|exfalso; apply N; reflexivity|destruct j; discriminate Hj];
      intros [[a b] c] [[a' b'] c'] H H'; destruct a, b, c, a', b', c'; cbn in *; try discriminate H; try discriminate H'; reflexivity. }
  split; [exact F|]. split; [apply fone_fthin, F|]. split; [apply fthin_flifts; [exact pfam_nonempty|apply fone_fthin, F]|].
  exists (false, false, false), (false, false, true). repeat split; cbn; discriminate.
Qed.

(** ** Two ambiguous dimensions *)
Theorem plane_comp : forall O, In O pfam -> IEq s3 s3 O Plane PDiag.
Proof.
  intros O [<-|[<-|[<-|[]]]].
  - s3_ieq (fun a b c : bool => (a, b, b)).
  - s3_ieq (fun a b c : bool => (a, b, b)).
  - s3_ieq (fun a b c : bool => (a, c, c)).
Qed.

Theorem plane_not_joint : ~ IEq s3 s3 (obs_meets pfam) Plane PDiag.
Proof.
  intros H. destruct (proj1 (H (false, false, true)) (seen_intro s3 _ Plane (false, false, true) eq_refl)) as ([[a b] c] & E & A & B & C & _).
  cbn in *. subst. discriminate E.
Qed.

Theorem plane_case :
  ~ FThin pfam s3 Plane /\ ~ FLifts pfam s3 Plane /\ ~ FOne pfam s3 Plane /\ ~ FNoTwo pfam s3 Plane /\
  (forall O, In O pfam -> IEq s3 s3 O Plane PDiag) /\ ~ IEq s3 s3 (obs_meets pfam) Plane PDiag.
Proof.
  assert (NT : ~ FThin pfam s3 Plane).
  { intros T. destruct (T 1 2 P2 P3 ltac:(discriminate) eq_refl eq_refl (false, false, false) (false, true, false) (false, false, false) (false, false, true)
      eq_refl eq_refl eq_refl eq_refl) as [E|E]; discriminate E. }
  split; [exact NT|]. split; [intros L; exact (plane_not_joint (L _ s3 PDiag plane_comp))|].
  split; [intros F; exact (NT (fone_fthin _ _ _ F))|]. split; [intros F; exact (NT (notwo_fthin _ _ _ pfam_odec F))|].
  split; [exact plane_comp|exact plane_not_joint].
Qed.

(** ** Parity is not pairwise thin, hence (by IP26) does not lift -- consistent with [parity_not_joint] *)
Theorem parity_not_fthin m : ~ FThin pfam parity m.
Proof.
  intros T. destruct m.
  - destruct (T 0 1 P1 P2 ltac:(discriminate) eq_refl eq_refl (true, false, false) (false, true, false) (true, false, false) (true, true, true)
      eq_refl eq_refl eq_refl eq_refl) as [E|E]; discriminate E.
  - destruct (T 0 1 P1 P2 ltac:(discriminate) eq_refl eq_refl (false, false, false) (true, true, false) (false, false, false) (false, true, true)
      eq_refl eq_refl eq_refl eq_refl) as [E|E]; discriminate E.
Qed.

Theorem parity_not_flifts m : ~ FLifts pfam parity m.
Proof. intros L. exact (parity_not_fthin m (flifts_thin pfam parity m pfam_findep pfam_odec L)). Qed.

(** ** Degenerate cases *)
Theorem degenerate_cases :
  (FThin [] s3 Line /\ FIndep (@nil (Observer bits)) /\ ODec (@nil (Observer bits)) /\ ~ FLifts [] s3 Line) /\
  (FLifts [P3] s3 Cube /\ FThin [P3] s3 Cube /\ Amb P3 s3 Cube) /\
  (~ Interpretable s3 Void /\ FThin pfam s3 Void /\ FLifts pfam s3 Void) /\
  (FLifts [OA; OA] sshape Full /\ ~ FThin [OA; OA] sshape Full).
Proof.
  split; [split; [intros i j Oi Oj _ Hi; destruct i; discriminate Hi|]|].
  { split; [intros f; exists (f 0); intros [|m] O Hm; discriminate Hm|]. split; [intros O []|].
    intros L. exact (proj1 (flifts_nil s3 Line) L (false, false, false)). }
  split; [split; [apply flifts_single|split; [apply fthin_single|]]|].
  { exists (false, false, false), (false, false, true). repeat split; cbn; discriminate. }
  assert (NV : ~ Interpretable s3 Void) by (intros ([[a b] c] & E); discriminate E).
  split; [split; [exact NV|split; [apply fthin_uninterp, NV|apply fthin_flifts; [exact pfam_nonempty|apply fthin_uninterp, NV]]]|].
  destruct dup_boundary as (A & B & _). split; assumption.
Qed.

Theorem ambdec_line : AmbDec pfam s3 Line.
Proof.
  intros O K. apply (ambdec_finite O s3 Line [(false, false, false); (false, false, true)]).
  - exact (pfam_odec O K).
  - intros [[a b] c]. destruct a, b, c; cbn; split; intros H;
      first [discriminate H | (left; reflexivity) | (right; left; reflexivity) | reflexivity
            | (repeat destruct H as [H|H]); try discriminate H; contradiction].
Qed.

(** ** Non-vacuity *)
Theorem ip3_nonvacuous :
  (FLifts pfam s3 Line /\ ~ FLifts pfam s3 Plane) /\
  (FThin pfam s3 Line /\ ~ FThin pfam s3 Plane) /\
  (FOne pfam s3 Line /\ ~ FOne pfam s3 Plane) /\
  (FNoTwo pfam s3 Line /\ ~ FNoTwo pfam s3 Plane) /\
  (FIndep pfam /\ ~ FIndep xfam) /\
  (PIndep xfam /\ ~ PIndep [OA; OA]) /\
  (Amb P3 s3 Line /\ ~ Amb P1 s3 Line).
Proof.
  destruct line_case as (F & T & L & A). destruct plane_case as (NT & NL & NF & NN & _).
  split; [split; assumption|]. split; [split; assumption|]. split; [split; assumption|].
  split; [split; [apply fthin_notwo, T|exact NN]|]. split; [split; [exact pfam_findep|exact xor_not_findep]|].
  split; [split; [exact xor_pindep|exact (proj1 (proj2 (proj2 dup_boundary)))]|].
  split; [exact A|]. intros (k & k' & H & H' & N). apply N.
  destruct k as [[a b] c], k' as [[a' b'] c']. destruct a, b, c, a', b', c'; cbn in *; try discriminate H; try discriminate H'; reflexivity.
Qed.
