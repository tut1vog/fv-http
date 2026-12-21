(** * MT07 (file MTAdequacy): soundness and completeness of SD against the criterion

    With S(o) := SDsafe(α(o)) ([SDverdict]), on the observations reachable
    by legal profile compositions ([PReach], the reachability condition is
    carried explicitly):

      [SafetySound]    : ∀ o reachable, S(o) → Q(o)
      [SafetyComplete] : ∀ o reachable, Q(o) → S(o)
      [Adequate]       : both.

    - [adequate_iff]: adequacy is pointwise agreement on reachable
      observations; [adequate_traces]: it is the README formula, for every
      arity, legal composition and trace.
    - [adequate_factors]: adequacy makes the criterion a function of the
      SD observation on reachable observations (PS: [ConstW]); an α that
      merges a safe and an unsafe reachable observation rules adequacy out
      ([merge_not_adequate]).
    - Safety and violation directions: [sound_contra] (constructive: a
      criterion violation is an SD violation) and [contra_sound_stable]
      (the converse needs [PFLogic.Stable] of the criterion);
      [contra_dne]: the converse for all propositions is exactly
      [PFLogic.DNE].
    - Systems: [adequate_system] (safety of a composition under the
      criterion and under SD coincide), [sound_system], [complete_system]
      (each direction alone); violations: [sound_viol], [complete_viol]
      (constructive transfer of a witness trace); from a negated safety to
      a witness: [not_safe_viol] needs [PFLogic.LEM] as a premise,
      [finite_not_safe_viol] needs only a finite list of traces and a
      decidable verdict (reusing [PFDual.finite_dec_not_safe_violation]).
    - [adequate_transfer]: with a security relation (MT04) adequacy carries
      from profile compositions to the implementation compositions they
      represent: an implementation composition is safe under the
      criterion exactly when the profile composition is SD safe. *)
From Stdlib Require Import List.
From FvHttp Require Import PFTrace PFLogic PFDual PSRealize MTUniverse MTSemantics MTObservation MTContext MTCriterion.
Import ListNotations.

Section Adequacy.
  Variables (U : Universe) (PS : ProfileSpace U) (SD : SecDef U).

  Definition SafetySound : Prop := forall o, PReach (PS := PS) o -> SDverdict SD o -> Crit U o.
  Definition SafetyComplete : Prop := forall o, PReach (PS := PS) o -> Crit U o -> SDverdict SD o.
  Definition Adequate : Prop := SafetySound /\ SafetyComplete.

  Theorem adequate_iff : Adequate <-> AgreesOn (PReach (PS := PS)) SD.
  Proof.
    split.
    - intros (S & Cp) o R. split; [apply S|apply Cp]; exact R.
    - intros A. split; intros o R; apply (A o R).
  Qed.

  Theorem adequate_traces : Adequate <->
    forall n C ps e t, arity U C = n -> LegalP C ps e -> PExec PS C ps e t ->
      (Crit U (obsP PS t) <-> SDverdict SD (obsP PS t)).
  Proof.
    rewrite adequate_iff. split.
    - intros A n C ps e t _ L T. symmetry. apply A. exists C, ps, e. split; [exact L|exists t; auto].
    - intros H o (C & ps & e & L & (t & T & <-)). symmetry. exact (H _ C ps e t eq_refl L T).
  Qed.

  Theorem adequate_factors : Adequate -> CritFactors (PReach (PS := PS)) SD.
  Proof. intros A. exists (SDsafe SD). intros o R. symmetry. apply (proj1 adequate_iff A o R). Qed.

  Theorem adequate_const : Adequate -> ConstW (PReach (PS := PS)) (alpha SD) (Crit U).
  Proof. intros A. apply crit_factors_iff, adequate_factors, A. Qed.

  Theorem merge_not_adequate o1 o2 :
    PReach (PS := PS) o1 -> PReach (PS := PS) o2 -> alpha SD o1 = alpha SD o2 ->
    Crit U o1 -> ~ Crit U o2 -> ~ Adequate.
  Proof. intros R1 R2 E C1 C2 A. exact (C2 (proj1 (adequate_const A o1 o2 R1 R2 E) C1)). Qed.

  (** ** Safety and violation directions *)
  Theorem sound_contra : SafetySound -> forall o, PReach (PS := PS) o -> ~ Crit U o -> ~ SDverdict SD o.
  Proof. intros S o R N V. exact (N (S o R V)). Qed.

  Theorem contra_sound_stable :
    (forall o, PReach (PS := PS) o -> ~ Crit U o -> ~ SDverdict SD o) ->
    (forall o, PReach (PS := PS) o -> Stable (Crit U o)) -> SafetySound.
  Proof. intros H St o R V. apply (St o R). intros N. exact (H o R N V). Qed.

  (** ** Systems *)
  Definition SDSafeP (C : Ctx U) (ps : list (Prof PS)) (e : Env U) : Prop :=
    forall t, PExec PS C ps e t -> SDverdict SD (obsP PS t).
  Definition SDViolP (C : Ctx U) (ps : list (Prof PS)) (e : Env U) : Prop :=
    exists t, PExec PS C ps e t /\ ~ SDverdict SD (obsP PS t).

  Lemma reach_of C ps e t : LegalP C ps e -> PExec PS C ps e t -> PReach (PS := PS) (obsP PS t).
  Proof. intros L T. exists C, ps, e. split; [exact L|exists t; auto]. Qed.

  Theorem sound_system C ps e : SafetySound -> LegalP C ps e -> SDSafeP C ps e -> PSafe C ps e.
  Proof. intros S L H t T. exact (S _ (reach_of C ps e t L T) (H t T)). Qed.

  Theorem complete_system C ps e : SafetyComplete -> LegalP C ps e -> PSafe C ps e -> SDSafeP C ps e.
  Proof. intros Cp L H t T. exact (Cp _ (reach_of C ps e t L T) (H t T)). Qed.

  Theorem adequate_system C ps e : Adequate -> LegalP C ps e -> (PSafe C ps e <-> SDSafeP C ps e).
  Proof.
    intros (S & Cp) L. split; [exact (complete_system C ps e Cp L)|exact (sound_system C ps e S L)].
  Qed.

  Theorem sound_viol C ps e : SafetySound -> LegalP C ps e -> PViol C ps e -> SDViolP C ps e.
  Proof. intros S L (t & T & N). exists t. split; [exact T|exact (sound_contra S _ (reach_of C ps e t L T) N)]. Qed.

  Theorem complete_viol C ps e : SafetyComplete -> LegalP C ps e -> SDViolP C ps e -> PViol C ps e.
  Proof. intros Cp L (t & T & N). exists t. split; [exact T|intros Q; exact (N (Cp _ (reach_of C ps e t L T) Q))]. Qed.

  Theorem not_safe_viol (XM : LEM) C ps e : ~ SDSafeP C ps e -> SDViolP C ps e.
  Proof.
    intros N. destruct (XM (SDViolP C ps e)) as [V|V]; [exact V|].
    exfalso. apply N. intros t T. destruct (XM (SDverdict SD (obsP PS t))) as [H|H]; [exact H|].
    exfalso. apply V. exists t. auto.
  Qed.

  Theorem finite_not_safe_viol C ps e (l : list (PTr PS)) :
    (forall t, PExec PS C ps e t <-> In t l) ->
    (forall t, In t l -> Dec (SDverdict SD (obsP PS t))) ->
    ~ SDSafeP C ps e -> SDViolP C ps e.
  Proof.
    intros Lst D N.
    assert (N' : ~ Safe (list_sys (PTr PS) l) (fun t => SDverdict SD (obsP PS t))).
    { intros S. apply N. intros t T. apply S. cbn. apply Lst, T. }
    destruct (finite_dec_not_safe_violation (PTr PS) l _ D N') as (t & I & V).
    exists t. split; [apply Lst, I|exact V].
  Qed.

  (** ** Transfer to implementations *)
  Theorem adequate_transfer (R : Corr U PS) C cs ps e :
    SecRel R -> Adequate -> LegalI C cs e -> Forall2 R cs ps -> (ISafe C cs e <-> SDSafeP C ps e).
  Proof.
    intros S A L F. destruct (secrel_substitution U PS R C cs ps e S L F) as (Lp & E & _).
    rewrite E. exact (adequate_system C ps e A Lp).
  Qed.
End Adequacy.

Arguments SafetySound {U} PS SD. Arguments SafetyComplete {U} PS SD. Arguments Adequate {U} PS SD.
Arguments SDSafeP {U PS} SD. Arguments SDViolP {U PS} SD.

(** The converse of contraposition, for all propositions, is double
    negation elimination. *)
Theorem contra_dne : (forall A B : Prop, (~ A -> ~ B) -> B -> A) <-> DNE.
Proof.
  split.
  - intros H P NN. apply (H P True); [intros N _; exact (NN N)|exact Logic.I].
  - intros D A B H Hb. apply D. intros N. exact (H N Hb).
Qed.

(** The oracle definition is adequate for every space. *)
Theorem oracle_adequate (U : Universe) (PS : ProfileSpace U) : Adequate PS oracle.
Proof. apply adequate_iff, oracle_agrees. Qed.
