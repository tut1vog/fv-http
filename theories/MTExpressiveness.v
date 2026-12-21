(** * MT06 (file MTExpressiveness): the expressiveness predicate

    For a universe [U] and a candidate space [PS], three strengths:

    | predicate | requirement |
    | [Overapprox]    | a total relation under which every composition's implementation observations are included in the profile composition's ([CompOver]) |
    | [Expressive]    | a total security relation ([SecRel]: observation sets equal in every context) |
    | [EffExpressive] | the relation is the graph of a function [f : Impl U -> Prof PS] |

    [Expressive] is Expressive(𝓟) of the README: [expressive_pointwise]
    gives ∀ I ∈ 𝓘, ∃ P ∈ 𝓟, I ≈sec P.  It asks for one relation for all
    components at once; that uniformity is what makes it context closed
    (MT04).

    Relations: [eff_expressive] (Eff ⇒ Exact), [expressive_over]
    (Exact ⇒ Over); [over_not_expressive]: a single profile that allows
    everything over-approximates every implementation and represents none
    exactly.  From Exact to Eff: [expressive_sig] constructively when the
    witnesses are given as data on a decidable domain;
    [expressive_eff_classical] with excluded middle and functional choice
    as explicit premises ([PFLogic.LEM], [ChoiceFor]); no choice axiom is
    assumed.  A function here is a Rocq term on the carrier [Impl U];
    whether it is an algorithm depends on how implementations are
    presented, which is MT08's subject.

    Profile-space expressiveness (how well 𝓟 represents implementations)
    is not property expressiveness (whether the criterion is a function of
    the SD observation, PS branch, [MTObservation.CritFactors]):
    [profile_not_property] has an exactly expressive space with an α under
    which the criterion is not expressible, and [oracle] makes the
    criterion expressible under any space. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import PFLogic PSRealize MTUniverse MTSemantics MTObservation MTContext MTCriterion.
Import ListNotations.

Definition ChoiceFor (A B : Type) : Prop :=
  forall T : A -> B -> Prop, (forall a, exists b, T a b) -> exists f : A -> B, forall a, T a (f a).

Section Expressiveness.
  Variables (U : Universe) (PS : ProfileSpace U).

  Definition Total (R : Corr U PS) : Prop := forall i, InDom U i -> exists p, R i p.

  Definition Overapprox : Prop := exists R : Corr U PS, DomPreserving R /\ Total R /\ CompOver R.
  Definition Expressive : Prop := exists R : Corr U PS, Total R /\ SecRel R.
  Definition EffExpressive : Prop :=
    exists f : Impl U -> Prof PS, (forall i, InDom U i -> InP PS (f i)) /\ CompExact (fun i p => p = f i).

  Theorem expressive_pointwise : Expressive -> forall i, InDom U i -> exists p, InP PS p /\ SecEq i p.
  Proof.
    intros (R & T & S) i D. destruct (T i D) as (p & Rp). exists p. split.
    - exact (proj1 S i p Rp D).
    - exists R. auto.
  Qed.

  Theorem eff_expressive : EffExpressive -> Expressive.
  Proof.
    intros (f & D & X). exists (fun i p => p = f i). split; [|split].
    - intros i _. exists (f i). reflexivity.
    - intros i p -> Di. exact (D i Di).
    - exact X.
  Qed.

  Theorem expressive_over : Expressive -> Overapprox.
  Proof.
    intros (R & T & (DP & X)). exists R. split; [exact DP|split; [exact T|]].
    exact (proj1 (proj1 (exact_iff U PS R) X)).
  Qed.

  (** A graph inside a security relation, defined on the domain, is a
      security relation. *)
  Lemma graph_sub (R : Corr U PS) (f : Impl U -> Prof PS) :
    SecRel R -> (forall i, InDom U i -> R i (f i)) -> CompExact (fun i p => p = f i).
  Proof.
    intros (_ & X) G C cs ps e L F. apply (X C cs ps e L).
    destruct L as (_ & _ & _ & D & _). clear X. induction F as [|i p cs' ps' -> F IH]; constructor.
    - inversion D. exact (G i H1).
    - inversion D. exact (IH H2).
  Qed.

  Theorem expressive_sig (R : Corr U PS) (p0 : Prof PS) :
    SecRel R -> (forall i, {InDom U i} + {~ InDom U i}) ->
    (forall i, InDom U i -> {p | R i p}) -> EffExpressive.
  Proof.
    intros S Dd W.
    exists (fun i => match Dd i with left D => proj1_sig (W i D) | right _ => p0 end). split.
    - intros i Di. destruct (Dd i) as [D|N]; [|contradiction].
      exact (proj1 S i _ (proj2_sig (W i D)) Di).
    - apply (graph_sub R); [exact S|]. intros i Di. destruct (Dd i) as [D|N]; [|contradiction].
      exact (proj2_sig (W i D)).
  Qed.

  Theorem expressive_eff_classical (XM : LEM) (AC : ChoiceFor (Impl U) (Prof PS)) (p0 : Prof PS) :
    Expressive -> EffExpressive.
  Proof.
    intros (R & T & S).
    destruct (AC (fun i p => InDom U i -> R i p)) as (f & F).
    - intros i. destruct (XM (InDom U i)) as [D|N].
      + destruct (T i D) as (p & Rp). exists p. auto.
      + exists p0. intros D. contradiction.
    - exists f. split.
      + intros i D. exact (proj1 S i (f i) (F i D) D).
      + apply (graph_sub R); [exact S|exact F].
  Qed.
End Expressiveness.

Arguments Total {U PS}. Arguments Overapprox {U PS}. Arguments Expressive {U PS}. Arguments EffExpressive {U PS}.

(** ** Over-approximation is not expressiveness *)
Theorem over_not_expressive :
  Overapprox (PS := pbool only_true any_bool) /\ ~ Expressive (PS := pbool only_true any_bool).
Proof.
  split.
  - exists rall. split; [intros i p _ _; exact Logic.I|split].
    + intros i _. exists tt. exact Logic.I.
    + exact (proj1 over_not_under).
  - intros (R & T & (_ & X)). destruct (T true Logic.I) as ([] & Rp).
    assert (P : PObs (U := ubool only_true) (PS := pbool only_true any_bool) 1 [tt] tt false)
      by (exists false; split; [exact Logic.I|reflexivity]).
    destruct (proj2 (X 1 [true] [tt] tt (legal_ubool only_true [true] ltac:(discriminate))
                (Forall2_cons _ _ Rp (Forall2_nil _)) false) P) as (t & Tt & E).
    cbn in Tt, E. unfold only_true in Tt. congruence.
Qed.

(** ** Profile expressiveness is not property expressiveness *)
Definition sd_const (U : Universe) : SecDef U := {| OSD := unit; alpha := fun _ => tt; SDsafe := fun _ => True |}.

Theorem uagree_expressive : Expressive (PS := pagree).
Proof. exists (fun i p => p = i). split; [intros i _; exists i; reflexivity|exact agree_eq_secrel]. Qed.

Theorem profile_not_property :
  Expressive (PS := pagree) /\ ~ CritFactors (PReach (PS := pagree)) (sd_const uagree) /\
  CritFactors (PReach (PS := pagree)) oracle.
Proof.
  split; [exact uagree_expressive|split].
  - intros (F & H).
    assert (L1 : LegalP (PS := pagree) 1 [true] tt)
      by (refine (conj Logic.I (conj _ (conj eq_refl (conj _ Logic.I)))); cbn; repeat constructor).
    assert (L2 : LegalP (PS := pagree) 2 [true; false] tt)
      by (refine (conj Logic.I (conj _ (conj eq_refl (conj _ Logic.I)))); cbn; repeat constructor).
    assert (R1 : PReach (PS := pagree) true) by (exists 1, [true], tt; split; [exact L1|exists true; split; reflexivity]).
    assert (R2 : PReach (PS := pagree) false) by (exists 2, [true; false], tt; split; [exact L2|exists false; split; reflexivity]).
    pose proof (proj1 (H true R1) eq_refl) as Ft. pose proof (proj2 (H false R2) Ft) as Ff. discriminate Ff.
  - exists (Crit uagree). intros o _. reflexivity.
Qed.
