(** * MT-F03 (file MTEffective): the effective central question

    [SemanticCQ] (= [CentralQuestion], MTCentral) is equivalent to
    pointwise excluded middle on [ISafe] ([MTSemanticStrength.cq_iff_logical]).
    [EffectiveCQ U R] strengthens it with first-order data and functions:

    - [RawRep U]: an independent raw representation of the inputs, fixed
      together with the universe and before any Profile space or SD:
      raw inputs are [list nat], validity is a boolean [rvalid], decoding
      functions give a context, a list of implementations and an
      environment; raw codes decode to exactly the legal compositions
      ([r_sound], [r_complete]);
    - Profile codes are [list nat] with a boolean validity and decoding
      functions, sound and complete for legal profile compositions;
    - the translation [e_tr : list nat -> list nat] takes a raw input to a
      Profile code, keeps the context and the environment, and relates
      component by component through a total security-preserving
      correspondence [e_R];
    - the decider [e_D : list nat -> bool] is decidable in the sense of
      MTDecision on the Profile codes.

    The code types are fixed ([list nat]), so a candidate cannot put the
    verdict in the type of its codes (NV6b, MTSemanticStrength).  A
    translation may compute the verdict and write it into the Profile
    code; it is then itself a decider of the raw question, and
    [effective_raw_decider] says exactly that: an [EffectiveCQ] instance
    is data, and [fun r => e_D (e_tr r)] is a decider for the raw inputs,
    given as a Σ-type ([{d | ...}]), not as an existence proof.

    Theorems:
    - [effective_semantic]: [EffectiveCQ U R -> SemanticCQ U];
    - [effective_raw_decider]: a Σ-typed boolean decider of [ISafe] on raw
      inputs;
    - [unat P]: for any [P : nat -> Prop], the universe of one-hop
      compositions [n] with [ISafe ↔ P n]; [unat_semantic_iff]:
      [SemanticCQ (unat P) ↔ ∀ n, P n ∨ ¬ P n];
      [unat_effective_decider] and [unat_decider_effective]: an
      [EffectiveCQ] instance for [unat P] gives, and is given by, a
      Σ-typed decider of [P].

    Internal and meta-level guarantees.  Inside Rocq: every field and
    theorem above, including that [e_D ∘ e_tr] meets its specification.
    Meta-level: that a closed, axiom-free Rocq term of type
    [list nat -> bool] is an algorithm (normalisation of the calculus);
    the instances in MTToyEffective are closed terms ([Print Assumptions]
    in [scripts/check-mt.sh]) and are evaluated with [vm_compute].
    Separation: with [P] a halting predicate, excluded middle gives
    [SemanticCQ (unat P)], while an [EffectiveCQ] instance would be a
    Rocq term deciding halting; that no such term exists is a meta-level
    fact (undecidability of halting together with the reading of closed
    terms as algorithms) and is not a Rocq theorem here.  Rocq's [Prop]
    premises cannot produce the Σ-typed decider: excluded middle or
    choice as premises give [SemanticCQ] only.  No Turing machine is
    formalised. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import PFLogic MTUniverse MTSemantics MTObservation MTContext MTCriterion
  MTExpressiveness MTAdequacy MTDecision MTCentral MTSemanticStrength.
Import ListNotations.

Record RawRep (U : Universe) : Type := {
  rvalid : list nat -> bool;
  rctx : list nat -> Ctx U;
  rimpl : list nat -> list (Impl U);
  renv : list nat -> Env U;
  r_sound : forall r, rvalid r = true -> LegalI (rctx r) (rimpl r) (renv r);
  r_complete : forall C cs e, LegalI C cs e ->
    exists r, rvalid r = true /\ rctx r = C /\ rimpl r = cs /\ renv r = e
}.
Arguments rvalid {U}. Arguments rctx {U}. Arguments rimpl {U}. Arguments renv {U}.
Arguments r_sound {U}. Arguments r_complete {U}.

Record EffectiveCQ (U : Universe) (R : RawRep U) : Type := {
  e_PS : ProfileSpace U;
  e_SD : SecDef U;
  e_pvalid : list nat -> bool;
  e_pctx : list nat -> Ctx U;
  e_pprof : list nat -> list (Prof e_PS);
  e_penv : list nat -> Env U;
  e_psound : forall c, e_pvalid c = true -> LegalP (e_pctx c) (e_pprof c) (e_penv c);
  e_pcomplete : forall C (ps : list (Prof e_PS)) e, LegalP C ps e ->
    exists c, e_pvalid c = true /\ e_pctx c = C /\ e_pprof c = ps /\ e_penv c = e;
  e_R : Corr U e_PS;
  e_total : Total e_R;
  e_secrel : SecRel e_R;
  e_adequate : Adequate e_PS e_SD;
  e_tr : list nat -> list nat;
  e_tr_valid : forall r, rvalid R r = true -> e_pvalid (e_tr r) = true;
  e_tr_ctx : forall r, rvalid R r = true -> e_pctx (e_tr r) = rctx R r;
  e_tr_env : forall r, rvalid R r = true -> e_penv (e_tr r) = renv R r;
  e_tr_rel : forall r, rvalid R r = true -> Forall2 e_R (rimpl R r) (e_pprof (e_tr r));
  e_D : list nat -> bool;
  e_dec : forall c, e_pvalid c = true -> (e_D c = true <-> SDSafeP e_SD (e_pctx c) (e_pprof c) (e_penv c))
}.
Arguments e_PS {U R}. Arguments e_SD {U R}. Arguments e_pvalid {U R}. Arguments e_pctx {U R}.
Arguments e_pprof {U R}. Arguments e_penv {U R}. Arguments e_psound {U R}. Arguments e_pcomplete {U R}.
Arguments e_R {U R}. Arguments e_total {U R}. Arguments e_secrel {U R}. Arguments e_adequate {U R}.
Arguments e_tr {U R}. Arguments e_tr_valid {U R}. Arguments e_tr_ctx {U R}. Arguments e_tr_env {U R}.
Arguments e_tr_rel {U R}. Arguments e_D {U R}. Arguments e_dec {U R}.

Section Effective.
  Variables (U : Universe) (R : RawRep U).

  (** The presentation underlying an effective instance. *)
  Definition epres (E : EffectiveCQ U R) : Pres U (e_PS E) :=
    Build_Pres U (e_PS E) (list nat) (fun c => e_pvalid E c = true) (e_pctx E) (e_pprof E) (e_penv E).

  Theorem effective_semantic : EffectiveCQ U R -> SemanticCQ U.
  Proof.
    intros E. exists (e_PS E), (e_SD E), (epres E), (e_D E). split; [|split; [|split]].
    - split.
      + exact (e_psound E).
      + exact (e_pcomplete E).
      + exists (e_pvalid E). intros c. reflexivity.
    - exists (e_R E). exact (conj (e_total E) (e_secrel E)).
    - exact (e_adequate E).
    - intros c V. exact (e_dec E c V).
  Qed.

  Lemma raw_spec (E : EffectiveCQ U R) r : rvalid R r = true ->
    (e_D E (e_tr E r) = true <-> ISafe (rctx R r) (rimpl R r) (renv R r)).
  Proof.
    intros V. rewrite (e_dec E _ (e_tr_valid E r V)), (e_tr_ctx E r V), (e_tr_env E r V).
    symmetry. exact (adequate_transfer U (e_PS E) (e_SD E) (e_R E) _ _ _ _
      (e_secrel E) (e_adequate E) (r_sound R r V) (e_tr_rel E r V)).
  Qed.

  Definition effective_raw_decider (E : EffectiveCQ U R) :
    { d : list nat -> bool | forall r, rvalid R r = true -> (d r = true <-> ISafe (rctx R r) (rimpl R r) (renv R r)) } :=
    exist _ (fun r => e_D E (e_tr E r)) (raw_spec E).

  (** Every legal composition is reached by a raw input, so the raw
      decider answers for all of them. *)
  Theorem effective_decides_all (E : EffectiveCQ U R) :
    forall (C : Ctx U) (cs : list (Impl U)) (e : Env U), LegalI C cs e -> exists r, rvalid R r = true /\
      (proj1_sig (effective_raw_decider E) r = true <-> ISafe C cs e).
  Proof.
    intros C cs e L. destruct (r_complete R C cs e L) as (r & V & E1 & E2 & E3).
    exists r. split; [exact V|]. cbn. rewrite (raw_spec E r V), E1, E2, E3. reflexivity.
  Qed.
End Effective.

(** ** Separation universe: one hop, safety is a predicate on [nat] *)
Section Unat.
  Variable P : nat -> Prop.

  Definition unat : Universe := {|
    Impl := nat; InDom := fun _ => True; Env := unit; EnvOK := fun _ => True;
    Ctx := unit; arity := fun _ => 1; LegalCtx := fun _ => True;
    ITr := nat; IExec := fun _ cs _ t => cs = [t]; Ob := nat; obsI := fun t => t;
    Crit := P |}.

  Lemma unat_legal C cs e : @LegalI unat C cs e <-> exists n, cs = [n].
  Proof.
    split.
    - intros (_ & _ & L & _). destruct cs as [|n [|m cs]]; try discriminate L. exists n. reflexivity.
    - intros (n & ->). repeat split; auto. constructor; [exact I|constructor].
  Qed.

  Lemma unat_safe n : @ISafe unat tt [n] tt <-> P n.
  Proof.
    split.
    - intros H. exact (H n eq_refl).
    - intros p t T. cbn in T. injection T as <-. exact p.
  Qed.

  Theorem unat_semantic_iff : SemanticCQ unat <-> forall n, P n \/ ~ P n.
  Proof.
    rewrite (cq_iff_logical unat). split.
    - intros H n. destruct (H tt [n] tt (proj2 (unat_legal tt [n] tt) (ex_intro _ n eq_refl))) as [S|N].
      + left. apply unat_safe, S.
      + right. intros p. apply N, unat_safe, p.
    - intros H C cs e L. destruct C, e. apply unat_legal in L as (n & ->).
      destruct (H n) as [p|N]; [left; apply unat_safe, p|right; intros S; apply N, unat_safe, S].
  Qed.

  Definition uraw_valid (r : list nat) : bool := match r with [_] => true | _ => false end.

  Definition unat_raw : RawRep unat.
  Proof.
    refine (Build_RawRep unat uraw_valid (fun _ => tt) (fun r => r) (fun _ => tt) _ _).
    - intros r V. apply unat_legal. destruct r as [|n [|m r]]; try discriminate V. exists n. reflexivity.
    - intros C cs e L. destruct C, e. apply unat_legal in L as (n & ->). exists [n]. auto.
  Defined.

  Definition unat_effective_decider (E : EffectiveCQ unat unat_raw) :
    { d : nat -> bool | forall n, d n = true <-> P n }.
  Proof.
    destruct (effective_raw_decider unat unat_raw E) as (d & H).
    exists (fun n => d [n]). intros n. rewrite (H [n] eq_refl). apply unat_safe.
  Defined.

  Definition unat_dec (d : nat -> bool) (c : list nat) : bool := match c with [n] => d n | _ => false end.

  Definition unat_decider_effective (d : nat -> bool) (Hd : forall n, d n = true <-> P n) :
    EffectiveCQ unat unat_raw.
  Proof.
    refine (Build_EffectiveCQ unat unat_raw (idspace unat) oracle uraw_valid (fun _ => tt) (fun c => c) (fun _ => tt)
      _ _ (fun i p => p = i) _ _ (oracle_adequate unat (idspace unat)) (fun r => r) _ _ _ _ (unat_dec d) _).
    - intros c V. apply (r_sound unat_raw c V).
    - intros C ps e L. exact (r_complete unat_raw C ps e L).
    - intros i _. exists i. reflexivity.
    - split; [intros i p -> Di; exact Di|]. intros C cs ps e _ F.
      assert (E : ps = cs) by (induction F as [|i p cs' ps' Rip F IH]; [reflexivity|subst; f_equal; exact IH]).
      subst ps. intros o. reflexivity.
    - intros r V. exact V.
    - reflexivity.
    - reflexivity.
    - intros r _. cbn. induction r as [|n r IH]; constructor; [reflexivity|exact IH].
    - intros c V. destruct c as [|n [|m c]]; try discriminate V. cbn [unat_dec].
      rewrite Hd. symmetry. exact (unat_safe n).
  Defined.
End Unat.
