(** * MT-F01 (file MTSemanticStrength): the strength of the semantic central question

    [CentralQuestion U] (MTCentral) asks for a Profile space, an SD, a
    presentation and a function [D : Code -> bool].  [Admissible] requires
    decidable validity, which blocks the NV6 annotation of MTNonVacuity
    ([nv6_blocked]).  It does not block NV6b: make the verdict part of the
    code *type*.  A code is a dependent pair of a legal composition, a bit
    and a proof that the bit is the SD verdict; validity is [True] and
    [D] reads the bit.

    - [sigpres_sound], [sigpres_valid], [sigpres_decidable]: for any
      Profile space and SD, the NV6b presentation is sound, has decidable
      validity, and [D := π_b] decides it, with no hypothesis at all;
    - [sigpres_complete_iff]: it is complete exactly when the SD verdict
      of every legal profile composition is logically decided
      ([P ∨ ¬P]);
    - [cq_iff_logical]: [CentralQuestion U] is *equivalent* to "every
      legal implementation composition is safe or not safe";
    - [lem_central]: excluded middle gives [CentralQuestion U] for every
      universe.  The semantic question therefore has the strength of
      pointwise excluded middle on [ISafe]; it carries no computational
      content.  The effective version is in MTEffective ([EffectiveCQ]):
      there the code type, the raw inputs and the translation are first
      order data and functions, and an [EffectiveCQ] instance yields a
      decider as a Rocq term ([effective_raw_decider]).

    [CentralQuestion] is kept unchanged as [SemanticCQ]; adding a further
    boolean validity check would not help, because the dependent code
    type makes every code valid. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import PFLogic MTUniverse MTSemantics MTObservation MTContext MTCriterion
  MTExpressiveness MTAdequacy MTDecision MTCentral.
Import ListNotations.

Definition SemanticCQ := CentralQuestion.

Section NV6b.
  Variables (U : Universe) (PS : ProfileSpace U) (SD : SecDef U).

  Definition Comp : Type := (Ctx U * list (Prof PS) * Env U)%type.
  Definition cC (x : Comp) : Ctx U := fst (fst x).
  Definition cP (x : Comp) : list (Prof PS) := snd (fst x).
  Definition cE (x : Comp) : Env U := snd x.

  Definition SigCode : Type :=
    { xb : Comp * bool | LegalP (cC (fst xb)) (cP (fst xb)) (cE (fst xb)) /\
        (snd xb = true <-> SDSafeP SD (cC (fst xb)) (cP (fst xb)) (cE (fst xb))) }.

  Definition sigpres : Pres U PS :=
    Build_Pres U PS SigCode (fun _ => True)
      (fun x => cC (fst (proj1_sig x))) (fun x => cP (fst (proj1_sig x))) (fun x => cE (fst (proj1_sig x))).

  Definition sigD (x : Code sigpres) : bool := snd (proj1_sig x).

  Theorem sigpres_sound : PresSound sigpres.
  Proof. intros x _. destruct x as [xb H]. exact (proj1 H). Qed.

  Theorem sigpres_valid : ValidDec sigpres.
  Proof. exists (fun _ => true). intros x. split; intros _; [exact I|reflexivity]. Qed.

  Theorem sigpres_decidable : Decidable SD sigpres sigD.
  Proof. intros x _. destruct x as [xb H]. exact (proj2 H). Qed.

  Theorem sigpres_complete_iff :
    PresComplete sigpres <->
    forall C (ps : list (Prof PS)) e, LegalP C ps e -> SDSafeP SD C ps e \/ ~ SDSafeP SD C ps e.
  Proof.
    split.
    - intros Cp C ps e L. destruct (Cp C ps e L) as (x & _ & E1 & E2 & E3).
      pose proof (sigpres_decidable x I) as H. unfold SafeCode in H. cbn in E1, E2, E3, H.
      rewrite E1, E2, E3 in H. destruct (sigD x); [left; apply H; reflexivity|].
      right. intros S. apply H in S. discriminate.
    - intros Dx C ps e L. destruct (Dx C ps e L) as [S|N].
      + unshelve eexists (exist _ ((C, ps, e), true) _); [split; [exact L|split; auto]|].
        cbn. auto.
      + unshelve eexists (exist _ ((C, ps, e), false) _).
        * split; [exact L|split; [discriminate|intros S; contradiction]].
        * cbn. auto.
  Qed.

  Theorem sigpres_admissible :
    (forall C (ps : list (Prof PS)) e, LegalP C ps e -> SDSafeP SD C ps e \/ ~ SDSafeP SD C ps e) ->
    Admissible U PS sigpres.
  Proof.
    intros Dx. split; [exact sigpres_sound|apply sigpres_complete_iff, Dx|exact sigpres_valid].
  Qed.
End NV6b.

Arguments sigpres {U} PS SD. Arguments sigD {U PS SD}.

Section Strength.
  Variable U : Universe.

  (** The semantic question is pointwise logical decidability of [ISafe]. *)
  Definition LogicalImplDec : Prop :=
    forall (C : Ctx U) (cs : list (Impl U)) (e : Env U), LegalI C cs e -> ISafe C cs e \/ ~ ISafe C cs e.

  Theorem cq_logical : CentralQuestion U -> LogicalImplDec.
  Proof.
    intros (PS & SD & pr & D & Ad & E & A & Dc) C cs e L.
    destruct (central_system U PS SD E A C cs e L) as (ps & Lp & Eq).
    destruct (adm_complete U PS pr Ad C ps e Lp) as (x & V & E1 & E2 & E3).
    pose proof (Dc x V) as H. unfold SafeCode in H. rewrite E1, E2, E3, <- Eq in H.
    destruct (D x); [left; apply H; reflexivity|right; intros S; apply H in S; discriminate].
  Qed.

  Theorem logical_cq : LogicalImplDec -> CentralQuestion U.
  Proof.
    intros Dx. pose proof (id_expressive_adequate U) as (E & A).
    exists (idspace U), oracle, (sigpres (idspace U) oracle), sigD.
    split; [|split; [exact E|split; [exact A|apply sigpres_decidable]]].
    apply sigpres_admissible. intros C ps e L. exact (Dx C ps e L).
  Qed.

  Theorem cq_iff_logical : CentralQuestion U <-> LogicalImplDec.
  Proof. split; [exact cq_logical|exact logical_cq]. Qed.

  (** NV6b uses the universe's own implementations and its own criterion:
      the witness says nothing about Profile abstraction. *)
  Theorem nv6b_witness : LogicalImplDec ->
    Admissible U (idspace U) (sigpres (idspace U) oracle) /\
    Decidable oracle (sigpres (idspace U) oracle) sigD.
  Proof.
    intros Dx. split; [apply sigpres_admissible; exact Dx|apply sigpres_decidable].
  Qed.
End Strength.

Theorem lem_central : LEM -> forall U, CentralQuestion U.
Proof. intros XM U. apply logical_cq. intros C cs e _. apply XM. Qed.

(** Conversely, the semantic question for every universe gives excluded
    middle: for a proposition [P], the one-implementation universe whose
    only trace has the criterion [P] has [ISafe ↔ P]. *)
Definition upred (P : Prop) : Universe :=
  {| Impl := unit; InDom := fun _ => True; Env := unit; EnvOK := fun _ => True;
     Ctx := unit; arity := fun _ => 1; LegalCtx := fun _ => True;
     ITr := unit; IExec := fun _ _ _ _ => True; Ob := unit; obsI := fun _ => tt;
     Crit := fun _ => P |}.

Theorem upred_safe (P : Prop) : ISafe (U := upred P) tt [tt] tt <-> P.
Proof. split; [intros H; exact (H tt I)|intros p t _; exact p]. Qed.

Theorem central_lem : (forall U, CentralQuestion U) -> LEM.
Proof.
  intros H P. destruct (cq_logical (upred P) (H (upred P)) tt [tt] tt) as [S|N].
  - repeat split; auto. constructor; [exact I|constructor].
  - left. apply upred_safe, S.
  - right. intros p. apply N, upred_safe, p.
Qed.

Theorem central_all_iff_lem : (forall U, CentralQuestion U) <-> LEM.
Proof. split; [exact central_lem|exact lem_central]. Qed.
