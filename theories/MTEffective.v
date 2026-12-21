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

    MT-F05 and MT-F06 (end of file):
    - [RawDecidable R]: a Σ-typed boolean decider of [ISafe] on raw
      inputs; [effective_to_raw] and [raw_to_effective] are constructions
      both ways ([raw_to_effective] takes the universe itself as profile
      space, the oracle as SD, the raw codes as profile codes and the
      identity as translation), [raw_roundtrip] says the decider survives
      unchanged, [effective_iff_raw] is the propositional equivalence.
      So [EffectiveCQ U R] is exactly effective decidability of
      implementation safety on [R]; like [SemanticCQ] it says nothing
      about any particular Profile space.
    - [EffectiveCQFor U R PS SD]: the same with the Profile space and the
      SD fixed; [for_to_effective], [effective_to_for] (the candidates an
      instance chose, [effective_for_candidates], [for_roundtrip]),
      [for_cq_for] (to the semantic [MTCentral.CQFor]);
      [for_id_iff_raw]: for the degenerate pair (the universe, the
      oracle) the fixed question is again raw decidability.  The
      question about fv-http's own candidates is
      [EffectiveCQFor U_HTTP R_HTTP P3 SD_v1.0].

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

(** ** MT-F05: the effective question is raw decidability *)
Section Reduction.
  Variables (U : Universe) (R : RawRep U).

  Definition RawDecidable : Type :=
    { d : list nat -> bool | forall r, rvalid R r = true -> (d r = true <-> ISafe (rctx R r) (rimpl R r) (renv R r)) }.

  Lemma id_secrel : SecRel (U := U) (PS := idspace U) (fun i p => p = i).
  Proof.
    split; [intros i p -> Di; exact Di|]. intros C cs ps e _ F.
    assert (E : ps = cs) by (induction F as [|i p cs' ps' Rip F IH]; [reflexivity|subst; f_equal; exact IH]).
    subst ps. intros o. reflexivity.
  Qed.

  Definition effective_to_raw (E : EffectiveCQ U R) : RawDecidable := effective_raw_decider U R E.

  (** With the universe's own implementations as profiles, the oracle as
      SD, the raw codes as profile codes and the identity as translation,
      a raw decider is an effective instance. *)
  Definition raw_to_effective (D : RawDecidable) : EffectiveCQ U R.
  Proof.
    refine (Build_EffectiveCQ U R (idspace U) oracle (rvalid R) (rctx R) (rimpl R) (renv R)
      (r_sound R) (r_complete R) (fun i p => p = i) _ id_secrel (oracle_adequate U (idspace U))
      (fun r => r) (fun r V => V) (fun r _ => eq_refl) (fun r _ => eq_refl) _ (proj1_sig D) _).
    - intros i _. exists i. reflexivity.
    - intros r _. cbn. induction (rimpl R r) as [|i l IH]; constructor; [reflexivity|exact IH].
    - intros c V. exact (proj2_sig D c V).
  Defined.

  (** The decider survives the round trip unchanged. *)
  Theorem raw_roundtrip (D : RawDecidable) r :
    proj1_sig (effective_to_raw (raw_to_effective D)) r = proj1_sig D r.
  Proof. reflexivity. Qed.

  Theorem effective_iff_raw : inhabited (EffectiveCQ U R) <-> inhabited RawDecidable.
  Proof.
    split; intros [X]; constructor; [exact (effective_to_raw X)|exact (raw_to_effective X)].
  Qed.
End Reduction.

Arguments RawDecidable {U} R.

(** ** MT-F06: the effective question for fixed candidates *)
Record EffectiveCQFor (U : Universe) (R : RawRep U) (PS : ProfileSpace U) (SD : SecDef U) : Type := {
  f_pvalid : list nat -> bool;
  f_pctx : list nat -> Ctx U;
  f_pprof : list nat -> list (Prof PS);
  f_penv : list nat -> Env U;
  f_psound : forall c, f_pvalid c = true -> LegalP (f_pctx c) (f_pprof c) (f_penv c);
  f_pcomplete : forall C (ps : list (Prof PS)) e, LegalP C ps e ->
    exists c, f_pvalid c = true /\ f_pctx c = C /\ f_pprof c = ps /\ f_penv c = e;
  f_R : Corr U PS;
  f_total : Total f_R;
  f_secrel : SecRel f_R;
  f_adequate : Adequate PS SD;
  f_tr : list nat -> list nat;
  f_tr_valid : forall r, rvalid R r = true -> f_pvalid (f_tr r) = true;
  f_tr_ctx : forall r, rvalid R r = true -> f_pctx (f_tr r) = rctx R r;
  f_tr_env : forall r, rvalid R r = true -> f_penv (f_tr r) = renv R r;
  f_tr_rel : forall r, rvalid R r = true -> Forall2 f_R (rimpl R r) (f_pprof (f_tr r));
  f_D : list nat -> bool;
  f_dec : forall c, f_pvalid c = true -> (f_D c = true <-> SDSafeP SD (f_pctx c) (f_pprof c) (f_penv c))
}.

Section Fixed.
  Variables (U : Universe) (R : RawRep U).

  Definition for_to_effective PS SD (F : EffectiveCQFor U R PS SD) : EffectiveCQ U R :=
    Build_EffectiveCQ U R PS SD (f_pvalid _ _ _ _ F) (f_pctx _ _ _ _ F) (f_pprof _ _ _ _ F) (f_penv _ _ _ _ F)
      (f_psound _ _ _ _ F) (f_pcomplete _ _ _ _ F) (f_R _ _ _ _ F) (f_total _ _ _ _ F) (f_secrel _ _ _ _ F)
      (f_adequate _ _ _ _ F) (f_tr _ _ _ _ F) (f_tr_valid _ _ _ _ F) (f_tr_ctx _ _ _ _ F) (f_tr_env _ _ _ _ F)
      (f_tr_rel _ _ _ _ F) (f_D _ _ _ _ F) (f_dec _ _ _ _ F).

  (** Every effective instance is one for the candidates it chose. *)
  Definition effective_to_for (E : EffectiveCQ U R) : EffectiveCQFor U R (e_PS E) (e_SD E) :=
    Build_EffectiveCQFor U R (e_PS E) (e_SD E) (e_pvalid E) (e_pctx E) (e_pprof E) (e_penv E)
      (e_psound E) (e_pcomplete E) (e_R E) (e_total E) (e_secrel E) (e_adequate E) (e_tr E)
      (e_tr_valid E) (e_tr_ctx E) (e_tr_env E) (e_tr_rel E) (e_D E) (e_dec E).

  Theorem effective_for_candidates (E : EffectiveCQ U R) :
    { PS : ProfileSpace U & { SD : SecDef U & EffectiveCQFor U R PS SD } }.
  Proof. exists (e_PS E), (e_SD E). exact (effective_to_for E). Defined.

  Theorem for_roundtrip (E : EffectiveCQ U R) : for_to_effective _ _ (effective_to_for E) = E.
  Proof. destruct E. reflexivity. Qed.

  Theorem for_cq_for PS SD : EffectiveCQFor U R PS SD -> CQFor U PS SD.
  Proof.
    intros F. split; [exists (f_R _ _ _ _ F); exact (conj (f_total _ _ _ _ F) (f_secrel _ _ _ _ F))|].
    split; [exact (f_adequate _ _ _ _ F)|].
    exists (Build_Pres U PS (list nat) (fun c => f_pvalid _ _ _ _ F c = true) (f_pctx _ _ _ _ F) (f_pprof _ _ _ _ F) (f_penv _ _ _ _ F)),
      (f_D _ _ _ _ F). split; [split|].
    - exact (f_psound _ _ _ _ F).
    - exact (f_pcomplete _ _ _ _ F).
    - exists (f_pvalid _ _ _ _ F). intros c. reflexivity.
    - intros c V. exact (f_dec _ _ _ _ F c V).
  Qed.

  (** Fixing candidates is what gives the question content: for the
      degenerate pair (the universe itself, the oracle) the fixed question
      is again raw decidability. *)
  Theorem for_id_iff_raw :
    inhabited (EffectiveCQFor U R (idspace U) oracle) <-> inhabited (RawDecidable R).
  Proof.
    split; intros [X].
    - constructor. exact (effective_to_raw U R (for_to_effective _ _ X)).
    - constructor. exact (effective_to_for (raw_to_effective U R X)).
  Qed.
End Fixed.
