(** * MT10 (file MTCentral): the central research proposition

    [CentralQuestion U]: for the fixed universe [U] there are a Profile
    space, a security definition, a presentation and a decider with

      Admissible ∧ Expressive ∧ Adequate ∧ Decidable.

    [Admissible] carries the research constraints on the candidates that
    are not one of the three properties: the presentation is sound and
    complete for legal profile compositions and its validity is decided.
    It assumes none of the three properties.  Independence of SD from the
    criterion and of the codes from the verdict are not in [Admissible]:
    they are not extensional (MT03, MT05, MT09) and are audited on the
    sources.

    Results:
    1. [central_decompose], [cq_for_cq], [central_projections]: the
       proposition splits into the three properties for one pair (𝓟, SD)
       and recombines from them.
    2. [CQFor U PS SD]: the proposition specialised to a fixed candidate
       pair (for Profile v3 and SD v1.0: docs/mt-v1.md MT10, obligations).
    3. [central_system]: Expressive ∧ Adequate give, for every legal
       composition of implementations, a legal profile composition whose
       SD safety is the implementation's safety under the criterion.
    4. [impl_decision]: an effective translation of implementations, an
       encoding of compositions and a decider give a decider for the
       criterion on implementation compositions.
    5. [central_nontrivial]: on a universe with a non-trivial criterion,
       every solution's decider answers both [true] and [false] on valid
       codes.  The finite instance with all three properties is
       [MTToy.toy_central].
    6. [id_expressive_adequate]: the universe's own implementations, as a
       Profile space, with the oracle definition satisfy Expressive and
       Adequate for every universe.  The two semantic properties alone are
       therefore always satisfiable by a degenerate choice; the content of
       the question lies in [Decidable] together with the construction
       constraints (an SD written independently of the criterion, a
       Profile space with an effective presentation). *)
From Stdlib Require Import List.
From FvHttp Require Import MTUniverse MTSemantics MTObservation MTContext MTCriterion
  MTExpressiveness MTAdequacy MTDecision.
Import ListNotations.

Record Admissible (U : Universe) (PS : ProfileSpace U) (pr : Pres U PS) : Prop := {
  adm_sound : PresSound pr;
  adm_complete : PresComplete pr;
  adm_valid : ValidDec pr
}.

Definition CentralQuestion (U : Universe) : Prop :=
  exists (PS : ProfileSpace U) (SD : SecDef U) (pr : Pres U PS) (D : Code pr -> bool),
    Admissible U PS pr /\ Expressive (PS := PS) /\ Adequate PS SD /\ Decidable SD pr D.

Definition CQFor (U : Universe) (PS : ProfileSpace U) (SD : SecDef U) : Prop :=
  Expressive (PS := PS) /\ Adequate PS SD /\
  exists (pr : Pres U PS) (D : Code pr -> bool), Admissible U PS pr /\ Decidable SD pr D.

Section Central.
  Variable U : Universe.

  Theorem central_decompose : CentralQuestion U <-> exists PS SD, CQFor U PS SD.
  Proof.
    split.
    - intros (PS & SD & pr & D & Ad & E & A & Dc). exists PS, SD. split; [exact E|split; [exact A|]].
      exists pr, D. auto.
    - intros (PS & SD & E & A & pr & D & Ad & Dc). exists PS, SD, pr, D. auto.
  Qed.

  Theorem cq_for_cq PS SD : CQFor U PS SD -> CentralQuestion U.
  Proof. intros H. apply central_decompose. exists PS, SD. exact H. Qed.

  Theorem central_projections : CentralQuestion U ->
    (exists PS : ProfileSpace U, Expressive (PS := PS)) /\
    (exists (PS : ProfileSpace U) (SD : SecDef U), Adequate PS SD) /\
    (exists (PS : ProfileSpace U) (SD : SecDef U) (pr : Pres U PS) (D : Code pr -> bool),
       Admissible U PS pr /\ Decidable SD pr D).
  Proof.
    intros (PS & SD & pr & D & Ad & E & A & Dc). split; [exists PS; exact E|split].
    - exists PS, SD. exact A.
    - exists PS, SD, pr, D. auto.
  Qed.

  (** ** System-level transfer *)
  Theorem central_system (PS : ProfileSpace U) (SD : SecDef U) :
    Expressive (PS := PS) -> Adequate PS SD ->
    forall C cs e, LegalI C cs e -> exists ps : list (Prof PS), LegalP C ps e /\ (ISafe C cs e <-> SDSafeP SD C ps e).
  Proof.
    intros (R & T & S) A C cs e L.
    destruct (lift_total U PS R cs T (proj1 (proj2 (proj2 (proj2 L))))) as (ps & F).
    exists ps. split.
    - exact (legal_lift U PS R C cs ps e (proj1 S) F L).
    - exact (adequate_transfer U PS SD R C cs ps e S A L F).
  Qed.

  (** ** Conditional decision for implementations *)
  Theorem impl_decision (PS : ProfileSpace U) (SD : SecDef U) (pr : Pres U PS) (D : Code pr -> bool)
    (f : Impl U -> Prof PS) (enc : Ctx U -> list (Prof PS) -> Env U -> Code pr) :
    (forall i, InDom U i -> InP PS (f i)) -> CompExact (fun i p => p = f i) ->
    Adequate PS SD -> Decidable SD pr D ->
    (forall C ps e, LegalP C ps e ->
       Valid pr (enc C ps e) /\ dctx pr (enc C ps e) = C /\ dprof pr (enc C ps e) = ps /\ denv pr (enc C ps e) = e) ->
    forall C cs e, LegalI C cs e -> (D (enc C (map f cs) e) = true <-> ISafe C cs e).
  Proof.
    intros Df X A Dc Enc C cs e L.
    assert (S : SecRel (fun i p => p = f i)) by (split; [intros i p -> Di; exact (Df i Di)|exact X]).
    pose proof (lift_fun U PS f cs) as F.
    pose proof (legal_lift U PS _ C cs (map f cs) e (proj1 S) F L) as Lp.
    destruct (Enc C (map f cs) e Lp) as (V & E1 & E2 & E3).
    rewrite (Dc _ V). unfold SafeCode. rewrite E1, E2, E3.
    symmetry. exact (adequate_transfer U PS SD _ C cs (map f cs) e S A L F).
  Qed.

  (** ** Non-triviality of the decider *)
  Theorem central_nontrivial (PS : ProfileSpace U) (SD : SecDef U) (pr : Pres U PS) (D : Code pr -> bool) :
    CritNonTrivial (U := U) -> Admissible U PS pr -> Expressive (PS := PS) -> Adequate PS SD ->
    Decidable SD pr D ->
    exists x1 x2, Valid pr x1 /\ Valid pr x2 /\ D x1 = true /\ D x2 = false.
  Proof.
    intros ((C & cs & e & t & L & T & Sf) & (C' & cs' & e' & L' & V)) Ad E A Dc.
    destruct (central_system PS SD E A C cs e L) as (ps & Lp & Eq).
    destruct (central_system PS SD E A C' cs' e' L') as (ps' & Lp' & Eq').
    destruct (adm_complete U PS pr Ad C ps e Lp) as (x1 & V1 & A1 & B1 & C1).
    destruct (adm_complete U PS pr Ad C' ps' e' Lp') as (x2 & V2 & A2 & B2 & C2).
    exists x1, x2. split; [exact V1|split; [exact V2|split]].
    - apply (Dc x1 V1). unfold SafeCode. rewrite A1, B1, C1. apply Eq, Sf.
    - destruct (D x2) eqn:H; [|reflexivity]. exfalso.
      apply (proj1 (Dc x2 V2)) in H. unfold SafeCode in H. rewrite A2, B2, C2 in H.
      apply Eq' in H. exact (isafe_not_iviol U C' cs' e' H V).
  Qed.

  (** ** The degenerate solution of the semantic properties *)
  Definition idspace : ProfileSpace U :=
    Build_ProfileSpace U (Impl U) (InDom U) (ITr U) (IExec U) (obsI U).

  Theorem id_expressive_adequate : Expressive (PS := idspace) /\ Adequate idspace oracle.
  Proof.
    split; [|exact (oracle_adequate U idspace)].
    exists (fun i p => p = i). split; [intros i _; exists i; reflexivity|split].
    - intros i p -> D. exact D.
    - intros C cs ps e _ F.
      assert (E : ps = cs).
      { induction F as [|i p cs' ps' Rip F IH]; [reflexivity|subst; f_equal; exact IH]. }
      subst ps. intros o. reflexivity.
  Qed.
End Central.
