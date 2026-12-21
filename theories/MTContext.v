(** * MT04 (file MTContext): contextual security equivalence

    A test context is a legal context [C] of the universe together with an
    environment [e]; the components plugged into it are either all
    implementations or all profiles.  Because the context is a value of
    the universe's own type [Ctx U], read by [IExec] on one side and by
    [PExec] on the other, implementation and profile contexts cannot be
    confused, and no mixed composition (some slots implementations, some
    profiles) is ever formed.  The other slots of a context are filled by
    components related by the same relation [R]:

      [CompOver R]  : every legal [C, cs, e] and every [ps] with
                      [Forall2 R cs ps] give [IObs ⊆ PObs];
      [CompUnder R] : the same with [PObs ⊆ IObs];
      [CompExact R] : the same with equality of observation sets.

    [SecRel R] (a security relation) is [CompExact R] for a relation that
    sends domain members into the space.  [I ≈sec P] ([SecEq]) holds when
    some security relation relates them; this is the relation of the
    README formula, read in all contexts at once.  It is the uniform
    relation, not each pair separately, that makes the context closed:
    [MonoEq] (equality in contexts of arity one only) is strictly weaker
    ([secrel_mono], [mono_not_ctx]).

    The three levels support different conclusions:

    | relation | conclusion |
    | [CompOver]  | model safety transfers to the implementation ([over_safe]) |
    | [CompUnder] | model violations are realised ([under_viol]) |
    | [CompExact] | both, and safety is equivalent ([secrel_substitution]) |

    and neither one-way relation gives the other ([over_not_under],
    [under_not_over]): a one-way conformance proof is not an equivalence.
    The transfers reuse [PFTrace.safe_antitone] and
    [PFTrace.violation_monotone] on the observation systems [osysI],
    [osysP]. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import PFTrace MTUniverse MTSemantics.
Import ListNotations.

Section Context.
  Variables (U : Universe) (PS : ProfileSpace U).

  Definition CompOver (R : Corr U PS) : Prop :=
    forall C cs ps e, LegalI C cs e -> Forall2 R cs ps -> ObsLeIP C cs ps e.
  Definition CompUnder (R : Corr U PS) : Prop :=
    forall C cs ps e, LegalI C cs e -> Forall2 R cs ps -> ObsLePI C cs ps e.
  Definition CompExact (R : Corr U PS) : Prop :=
    forall C cs ps e, LegalI C cs e -> Forall2 R cs ps -> ObsEqv C cs ps e.

  Definition SecRel (R : Corr U PS) : Prop := DomPreserving R /\ CompExact R.
  Definition SecEq (i : Impl U) (p : Prof PS) : Prop := exists R, SecRel R /\ R i p.

  (** Equivalence in isolation: contexts of arity one only. *)
  Definition MonoEq (i : Impl U) (p : Prof PS) : Prop :=
    forall C e, LegalI C [i] e -> ObsEqv C [i] [p] e.

  Theorem exact_iff (R : Corr U PS) : CompExact R <-> CompOver R /\ CompUnder R.
  Proof.
    split.
    - intros H. split; intros C cs ps e L F; apply (obseqv_iff U PS), H; assumption.
    - intros (A & B) C cs ps e L F. apply (obseqv_iff U PS). split; [apply A|apply B]; assumption.
  Qed.

  (** ** Observation systems, for the PF transfer theorems *)
  Definition OS : Sys := {| Tr := Ob U; Allows := fun _ => True |}.
  Definition osysI C cs e : Sys := PFTrace.restrict OS (IObs C cs e).
  Definition osysP C (ps : list (Prof PS)) e : Sys := PFTrace.restrict OS (PObs C ps e).

  Theorem isafe_sys C cs e : ISafe C cs e <-> Safe (osysI C cs e) (Crit U).
  Proof. rewrite isafe_iobs. reflexivity. Qed.

  Theorem psafe_sys C (ps : list (Prof PS)) e : PSafe C ps e <-> Safe (osysP C ps e) (Crit U).
  Proof. rewrite (psafe_pobs U PS). reflexivity. Qed.

  Theorem iviol_sys C cs e : IViol C cs e <-> Violation (osysI C cs e) (Crit U).
  Proof.
    split.
    - intros (t & T & N). exists (obsI U t). split; [exists t; auto|exact N].
    - intros (o & (t & T & <-) & N). exists t. auto.
  Qed.

  Theorem pviol_sys C (ps : list (Prof PS)) e : PViol C ps e <-> Violation (osysP C ps e) (Crit U).
  Proof.
    split.
    - intros (t & T & N). exists (obsP PS t). split; [exists t; auto|exact N].
    - intros (o & (t & T & <-) & N). exists t. auto.
  Qed.

  (** ** Transfer along one-way inclusion *)
  Theorem over_safe (R : Corr U PS) C cs ps e :
    CompOver R -> LegalI C cs e -> Forall2 R cs ps -> PSafe C ps e -> ISafe C cs e.
  Proof.
    intros H L F S. apply isafe_sys. apply psafe_sys in S.
    exact (safe_antitone OS (IObs C cs e) (PObs C ps e) (Crit U) (H C cs ps e L F) S).
  Qed.

  Theorem under_viol (R : Corr U PS) C cs ps e :
    CompUnder R -> LegalI C cs e -> Forall2 R cs ps -> PViol C ps e -> IViol C cs e.
  Proof.
    intros H L F V. apply iviol_sys. apply pviol_sys in V.
    exact (violation_monotone OS (PObs C ps e) (IObs C cs e) (Crit U) (H C cs ps e L F) V).
  Qed.

  (** ** Substitution in context-closed relations *)
  Theorem secrel_substitution (R : Corr U PS) C cs ps e :
    SecRel R -> LegalI C cs e -> Forall2 R cs ps ->
    LegalP C ps e /\ (ISafe C cs e <-> PSafe C ps e) /\ (IViol C cs e <-> PViol C ps e).
  Proof.
    intros (DP & X) L F. pose proof (proj1 (exact_iff R) X) as (O & Un).
    split; [exact (legal_lift U PS R C cs ps e DP F L)|]. split; split.
    - intros S. apply isafe_sys in S. apply psafe_sys. intros o Po. apply S, (Un C cs ps e L F), Po.
    - exact (over_safe R C cs ps e O L F).
    - intros V. apply iviol_sys in V. apply pviol_sys.
      destruct V as (o & Io & N). exists o. split; [exact (O C cs ps e L F o Io)|exact N].
    - exact (under_viol R C cs ps e Un L F).
  Qed.

  (** Context closure gives equivalence in isolation. *)
  Theorem secrel_mono (R : Corr U PS) i p : SecRel R -> R i p -> MonoEq i p.
  Proof. intros (_ & X) Rip C e L. apply (X C [i] [p] e L). constructor; [exact Rip|constructor]. Qed.

  Theorem seceq_mono i p : SecEq i p -> MonoEq i p.
  Proof. intros (R & S & Rip). exact (secrel_mono R i p S Rip). Qed.
End Context.

Arguments CompOver {U PS}. Arguments CompUnder {U PS}. Arguments CompExact {U PS}.
Arguments SecRel {U PS}. Arguments SecEq {U PS}. Arguments MonoEq {U PS}.

(** ** Separating examples *)

(** A universe on [bool] observations; [ie] gives the observations every
    composition of implementations produces. *)
Definition ubool (ie : bool -> Prop) : Universe := {|
  Impl := bool; InDom := fun _ => True;
  Env := unit; EnvOK := fun _ => True;
  Ctx := nat; arity := fun n => n; LegalCtx := fun _ => True;
  ITr := bool; IExec := fun _ _ _ t => ie t;
  Ob := bool; obsI := fun t => t;
  Crit := fun o => o = true
|}.

Definition pbool (ie : bool -> Prop) (pe : bool -> Prop) : ProfileSpace (ubool ie) :=
  Build_ProfileSpace (ubool ie) unit (fun _ => True) bool (fun _ _ _ t => pe t) (fun t => t).

Definition only_true (b : bool) : Prop := b = true.
Definition any_bool (_ : bool) : Prop := True.

Definition rall {U : Universe} {PS : ProfileSpace U} : Corr U PS := fun _ _ => True.

Lemma legal_ubool ie (cs : list bool) : cs <> [] -> @LegalI (ubool ie) (length cs) cs tt.
Proof.
  intros N. destruct cs as [|b cs]; [contradiction|].
  refine (conj Logic.I (conj _ (conj eq_refl (conj _ Logic.I)))).
  - cbn. apply le_n_S, le_0_n.
  - apply Forall_forall. intros. exact Logic.I.
Qed.

(** The model allows a violating observation the implementation never
    shows: the inclusion holds, the violation does not transfer, and the
    relation is not exact. *)
Theorem over_not_under :
  let U := ubool only_true in let PS := pbool only_true any_bool in
  CompOver (@rall U PS) /\ ~ CompUnder (@rall U PS) /\
  PViol (U := U) (PS := PS) 1 [tt] tt /\ ~ IViol (U := U) 1 [true] tt.
Proof.
  cbn. split; [|split; [|split]].
  - intros C cs ps e _ _ o (t & T & <-). exists t. split; [exact Logic.I|reflexivity].
  - intros H. assert (P : PObs (U := ubool only_true) (PS := pbool only_true any_bool) 1 [tt] tt false)
      by (exists false; split; [exact Logic.I|reflexivity]).
    destruct (H 1 [true] [tt] tt (legal_ubool only_true [true] ltac:(discriminate))
                (Forall2_cons _ _ Logic.I (Forall2_nil _)) false P) as (t & T & E).
    cbn in T, E. unfold only_true in T. congruence.
  - exists false. split; [exact Logic.I|discriminate].
  - intros (t & T & N). apply N. exact T.
Qed.

(** The converse: the model is safe, the implementation is not. *)
Theorem under_not_over :
  let U := ubool any_bool in let PS := pbool any_bool only_true in
  CompUnder (@rall U PS) /\ ~ CompOver (@rall U PS) /\
  PSafe (U := U) (PS := PS) 1 [tt] tt /\ ~ ISafe (U := U) 1 [true] tt.
Proof.
  cbn. split; [|split; [|split]].
  - intros C cs ps e _ _ o (t & T & <-). exists t. split; [exact Logic.I|reflexivity].
  - intros H. assert (P : IObs (U := ubool any_bool) 1 [true] tt false)
      by (exists false; split; [exact Logic.I|reflexivity]).
    destruct (H 1 [true] [tt] tt (legal_ubool any_bool [true] ltac:(discriminate))
                (Forall2_cons _ _ Logic.I (Forall2_nil _)) false P) as (t & T & E).
    cbn in T, E. unfold only_true in T. congruence.
  - intros t T. exact T.
  - intros S. specialize (S false Logic.I). discriminate S.
Qed.

(** ** Monolithic equivalence is not contextual *)

(** Observation of a composition: do all components agree. *)
Definition alleq (l : list bool) : bool := forallb (Bool.eqb (hd true l)) l.

Definition uagree : Universe := {|
  Impl := bool; InDom := fun _ => True;
  Env := unit; EnvOK := fun _ => True;
  Ctx := nat; arity := fun n => n; LegalCtx := fun _ => True;
  ITr := bool; IExec := fun _ cs _ t => t = alleq cs;
  Ob := bool; obsI := fun t => t;
  Crit := fun o => o = true
|}.

Definition pagree : ProfileSpace uagree :=
  Build_ProfileSpace uagree bool (fun _ => True) bool (fun _ ps _ t => t = alleq ps) (fun t => t).

Lemma alleq_single b : alleq [b] = true.
Proof. destruct b; reflexivity. Qed.

Lemma mono_all : forall i p, MonoEq (U := uagree) (PS := pagree) i p.
Proof.
  intros i p C e _ o. split; intros (t & T & E); exists t; split; try exact E.
  - change (t = alleq [p]). change (t = alleq [i]) in T. rewrite T, !alleq_single. reflexivity.
  - change (t = alleq [i]). change (t = alleq [p]) in T. rewrite T, !alleq_single. reflexivity.
Qed.

(** Every implementation is equivalent in isolation to every profile, yet
    [MonoEq] is not context closed: two agreeing components against a
    disagreeing pair. *)
Theorem mono_not_ctx :
  (forall i p, MonoEq (U := uagree) (PS := pagree) i p) /\ ~ CompExact (@MonoEq uagree pagree).
Proof.
  split.
  - exact mono_all.
  - intros H. pose proof mono_all as M.
    assert (L2 : @LegalI uagree 2 [true; true] tt).
    { refine (conj Logic.I (conj _ (conj eq_refl (conj _ Logic.I)))); cbn; repeat constructor. }
    assert (I : IObs (U := uagree) 2 [true; true] tt true) by (exists true; split; reflexivity).
    destruct (proj1 (H 2 [true; true] [false; true] tt
                       (L2 : @LegalI uagree 2 [true; true] tt)
                       (Forall2_cons _ _ (M true false) (Forall2_cons _ _ (M true true) (Forall2_nil _)))
                       true) I) as (t & T & E).
    cbn in T, E. rewrite E in T. cbn in T. discriminate T.
Qed.

(** The identity relation is a security relation here: [SecRel] is not
    vacuous. *)
Theorem agree_eq_secrel : SecRel (U := uagree) (PS := pagree) (fun i p => p = i).
Proof.
  split; [intros i p _ _; exact Logic.I|].
  intros C cs ps e _ F.
  assert (E : ps = cs).
  { induction F as [|i p cs' ps' Rip F IH]; [reflexivity|cbn in Rip; subst; f_equal; exact IH]. }
  subst ps. intros o. reflexivity.
Qed.
