(** * MT81–MT87 (file MTSystem): property preservation for systems

    A system is its set of traces [M : T -> Prop]; the system-level
    reading of a trace property [Q] is [SafeS M Q := forall t, M t -> Q t]
    ([safe_pf]: [PFTrace.Safe] of a PF system).

    - MT81, what a system property is.  [safe_form]: a system property
      [P] is of the form "every trace satisfies Q" exactly when [P M] is
      equivalent to [P] holding of each one-trace subsystem.
      [nonempty_not_safe]: "the system has a trace" is not of this form.
    - MT82, equivalence relative to a family [Qf]: [SysEq].
      [syseq_iff_closure]: necessary and sufficient condition on traces.
    - MT83, trace equality gives [SysEq] for every family
      ([traces_syseq]); for the family of all properties the two coincide
      ([all_props_iff_traces]); for a smaller family they do not
      ([syseq_not_traces], non-constant property).
    - Per-trace and system-level sufficiency: over a class [L] of systems,
      [SysSuff].  Per-trace sufficiency gives it ([obs_syssuff]); if [L]
      contains every one-trace system of [W] the converse holds
      ([syssuff_obs]); for a smaller [L] it fails ([syssuff_not_obs]).
    - MT84, one-way transfer.  [transfer_one_way] reuses
      [PFTransfer.safe_transfer].  [transfer_all_iff]: transfer of every
      abstract predicate is exactly inclusion of the image;
      [exact_all_iff]: two-way transfer of every abstract predicate is
      exactly equality of the image.  [no_converse_spurious],
      [no_converse_verdict]: with only inclusion, or only a sound verdict,
      the converse fails.  [preserve_without_inclusion]: one given
      property can be preserved without inclusion.
    - MT85, several models.  On one system per model, per-model system
      sufficiency is trivial ([single_trivial]), so the model-by-model
      statement says nothing; [uniform_sys_iff]: one predicate for all
      models exactly when legal systems with the same image have the same
      verdict; [uniform_from_traces], [per_not_uniform].
    - MT86, contexts as images of a relation [R]: [syseq_ctx] (the family
      is closed under weakest preconditions), [traces_ctx] (trace equality
      is preserved by every such context), [syseq_not_ctx] (family
      equivalence is not).
    - MT87, finite evidence: [cover_safe] (all traces listed),
      [repr_safe] (every image listed and an independent sufficiency
      theorem), [repr_needs_suff].

    Constructive; no axiom. *)
From Stdlib Require Import List.
From FvHttp Require Import PFTrace PFTransfer MTSufficiency.
Import ListNotations.

Definition SafeS {T} (M Q : T -> Prop) : Prop := forall t, M t -> Q t.
Definition SubS {T} (M1 M2 : T -> Prop) : Prop := forall t, M1 t -> M2 t.
Definition TrEq {T} (M1 M2 : T -> Prop) : Prop := forall t, M1 t <-> M2 t.

Theorem safe_pf (M : Sys) (P : Prop_on M) : Safe M P <-> SafeS (Allows M) P.
Proof. reflexivity. Qed.

Theorem safe_anti {T} (M1 M2 Q : T -> Prop) : SubS M1 M2 -> SafeS M2 Q -> SafeS M1 Q.
Proof. intros I S t H. exact (S t (I t H)). Qed.

(** ** MT81 *)
Definition one {T} (t : T) : T -> Prop := fun u => t = u.

Theorem safe_form {T} (P : (T -> Prop) -> Prop) :
  (exists Q, forall M, P M <-> SafeS M Q) <-> (forall M, P M <-> forall t, M t -> P (one t)).
Proof.
  split.
  - intros (Q & H) M. rewrite (H M). split; intros S t Mt.
    + apply H. intros u <-. exact (S t Mt).
    + exact (proj1 (H (one t)) (S t Mt) t eq_refl).
  - intros H. exists (fun t => P (one t)). exact H.
Qed.

Theorem nonempty_not_safe : ~ exists Q : bool -> Prop, forall M, (exists t, M t) <-> SafeS M Q.
Proof.
  intros (Q & H). destruct (proj2 (H (fun _ => False)) (fun t F => match F with end)) as (t & []).
Qed.

(** ** MT82, MT83 *)
Section Equiv.
  Variables (T J : Type) (Qf : J -> T -> Prop).

  Definition SysEq (M1 M2 : T -> Prop) : Prop := forall i, SafeS M1 (Qf i) <-> SafeS M2 (Qf i).

  (** The traces a system is committed to by its guarantees. *)
  Definition cl (M : T -> Prop) (t : T) : Prop := forall i, SafeS M (Qf i) -> Qf i t.

  Theorem syseq_iff_closure M1 M2 : SysEq M1 M2 <-> SubS M1 (cl M2) /\ SubS M2 (cl M1).
  Proof.
    split.
    - intros E. split; intros t H i S.
      + exact (proj2 (E i) S t H).
      + exact (proj1 (E i) S t H).
    - intros (A & B) i. split; intros S t H.
      + exact (B t H i S).
      + exact (A t H i S).
  Qed.

  Theorem traces_syseq M1 M2 : TrEq M1 M2 -> SysEq M1 M2.
  Proof. intros E i. split; intros S t H; apply S, E; exact H. Qed.
End Equiv.

Theorem all_props_iff_traces {T} (M1 M2 : T -> Prop) :
  SysEq T (T -> Prop) (fun Q => Q) M1 M2 <-> TrEq M1 M2.
Proof.
  split; [|apply traces_syseq].
  intros E t. split; intros H.
  - exact (proj2 (E M2) (fun u M => M) t H).
  - exact (proj1 (E M1) (fun u M => M) t H).
Qed.

(** ** MT-F28: when does a family separate all systems?

    [cl] is a closure operator, and family equivalence implies trace
    equality for all systems exactly when every system is closed. *)
Section Closure.
  Variables (T J : Type) (Qf : J -> T -> Prop).

  Theorem cl_extensive M : SubS M (cl T J Qf M).
  Proof. intros t H i S. exact (S t H). Qed.

  Theorem cl_monotone M N : SubS M N -> SubS (cl T J Qf M) (cl T J Qf N).
  Proof. intros I t C i S. apply C. exact (safe_anti M N (Qf i) I S). Qed.

  Theorem safe_cl M i : SafeS (cl T J Qf M) (Qf i) <-> SafeS M (Qf i).
  Proof.
    split.
    - exact (safe_anti _ _ _ (cl_extensive M)).
    - intros S t C. exact (C i S).
  Qed.

  Theorem cl_idempotent M : TrEq (cl T J Qf (cl T J Qf M)) (cl T J Qf M).
  Proof.
    intros t. split.
    - intros C i S. apply C. apply safe_cl. exact S.
    - apply cl_extensive.
  Qed.

  Theorem separates_iff_closed :
    (forall M N, SysEq T J Qf M N -> TrEq M N) <-> (forall M, TrEq (cl T J Qf M) M).
  Proof.
    split.
    - intros H M. apply H. intros i. apply safe_cl.
    - intros H M N E t. destruct (proj1 (syseq_iff_closure T J Qf M N) E) as (A & B). split; intros X.
      + apply H. exact (A t X).
      + apply H. exact (B t X).
  Qed.
End Closure.

(** A proper family that still separates all systems: "if the trace is
    [b] then [R]".  The constant-false property is not one of them. *)
Definition excl (i : bool * Prop) (t : bool) : Prop := t = fst i -> snd i.

Theorem proper_family_separates :
  (forall M N, SysEq bool (bool * Prop) excl M N -> TrEq M N) /\
  ~ exists i, forall t, excl i t <-> False.
Proof.
  split.
  - apply separates_iff_closed. intros M u. split; [|apply cl_extensive].
    intros C. assert (S : SafeS M (excl (u, M u))) by (intros t Mt E; cbn in *; subst; exact Mt).
    exact (C (u, M u) S eq_refl).
  - intros ([b R] & H). apply (H (negb b)). intros E. cbn in E. destruct b; discriminate E.
Qed.

Definition fstq (_ : unit) (p : bool * bool) : Prop := fst p = true.

Theorem syseq_not_traces :
  SysEq (bool * bool) unit fstq (one (true, true)) (one (true, false)) /\
  ~ TrEq (one (true, true)) (one (true, false)) /\
  fstq tt (true, true) /\ ~ fstq tt (false, true).
Proof.
  split.
  { intros i. split; intros S t <-; [pose proof (S _ eq_refl) as H|pose proof (S _ eq_refl) as H]; reflexivity. }
  split.
  { intros E. pose proof (proj1 (E (true, true)) eq_refl) as H. discriminate H. }
  split; [reflexivity|discriminate].
Qed.

(** ** Per-trace and system-level sufficiency *)
Definition image {T O} (alpha : T -> O) (M : T -> Prop) : O -> Prop := fun o => exists t, M t /\ alpha t = o.

Definition Extensional {O} (F : (O -> Prop) -> Prop) : Prop :=
  forall A B : O -> Prop, (forall o, A o <-> B o) -> (F A <-> F B).

Section SysSuff.
  Variables (T O : Type) (W Q : T -> Prop) (alpha : T -> O) (L : (T -> Prop) -> Prop).

  Definition SysSuff : Prop :=
    exists F, Extensional F /\ forall M, L M -> (SafeS M Q <-> F (image alpha M)).

  Theorem obs_syssuff : (forall M, L M -> SubS M W) -> ObsSufficient T O W alpha Q -> SysSuff.
  Proof.
    intros LW (f & H). exists (fun A => forall o, A o -> f o). split.
    - intros A B E. split; intros S o X; apply S, E; exact X.
    - intros M LM. split.
      + intros S o (t & Mt & <-). apply H; [exact (LW M LM t Mt)|exact (S t Mt)].
      + intros S t Mt. apply H; [exact (LW M LM t Mt)|]. apply S. exists t. split; [exact Mt|reflexivity].
  Qed.

  Theorem syssuff_obs : (forall x, W x -> L (one x)) -> SysSuff -> ObsSufficient T O W alpha Q.
  Proof.
    intros L1 (F & Ex & H). exists (fun o => F (fun o' => o = o')). intros x Wx.
    assert (E : F (image alpha (one x)) <-> F (fun o' => alpha x = o')).
    { apply Ex. intros o. split; [intros (t & <- & <-); reflexivity|intros <-; exists x; split; reflexivity]. }
    rewrite <- E, <- (H _ (L1 x Wx)). split; [intros Qx t <-; exact Qx|intros S; exact (S x eq_refl)].
  Qed.
End SysSuff.

Theorem syssuff_not_obs :
  SysSuff bool unit (fun b => b = true) (fun _ => tt) (fun M => forall b, M b) /\
  ~ ObsSufficient bool unit (fun _ => True) (fun _ => tt) (fun b => b = true).
Proof.
  split.
  - exists (fun _ => False). split; [intros A B _; reflexivity|].
    intros M Full. split; [intros S; discriminate (S false (Full false))|intros []].
  - intros (f & H). pose proof (proj1 (H true I) eq_refl) as A. pose proof (proj2 (H false I) A) as E. discriminate E.
Qed.

(** ** MT84: one-way transfer *)
Theorem transfer_one_way (R M : Sys) (alpha : Tr R -> Tr M) (Q : Prop_on R) (Qhat : Prop_on M) :
  Covers alpha -> Preserves alpha Q Qhat -> Safe M Qhat -> Safe R Q.
Proof. apply safe_transfer. Qed.

Section Transfer.
  Variables (T O : Type) (I : T -> Prop) (P : O -> Prop) (alpha : T -> O).

  Theorem transfer_all_iff :
    (forall Qhat : O -> Prop, SafeS P Qhat -> SafeS I (fun t => Qhat (alpha t))) <->
    (forall t, I t -> P (alpha t)).
  Proof.
    split.
    - intros H. exact (H P (fun o X => X)).
    - intros C Qhat S t It. exact (S _ (C t It)).
  Qed.

  Theorem exact_all_iff :
    (forall Qhat : O -> Prop, SafeS P Qhat <-> SafeS I (fun t => Qhat (alpha t))) <->
    (forall o, P o <-> image alpha I o).
  Proof.
    split.
    - intros H o. split.
      + intros Po. refine (proj2 (H (image alpha I)) _ o Po). intros t It. exists t. split; [exact It|reflexivity].
      + intros (t & It & <-). exact (proj1 (H P) (fun o X => X) t It).
    - intros E Qhat. split.
      + intros S t It. apply S, E. exists t. split; [exact It|reflexivity].
      + intros S o Po. apply E in Po. destruct Po as (t & It & <-). exact (S t It).
  Qed.
End Transfer.

(** MT-F27: exactness is not needed to carry one given guarantee back:
    reflection of behaviours and of the property is enough
    ([PFTransfer.safe_reflect]); here the abstraction does not cover. *)
Theorem reverse_without_exact :
  (forall o : bool, one true o -> exists t : bool, True /\ t = o) /\
  (SafeS (fun _ : bool => True) (fun _ => True) -> SafeS (one true) (fun _ => True)) /\
  ~ SubS (fun _ : bool => True) (one true).
Proof.
  split; [intros o <-; exists true; split; [exact Logic.I|reflexivity]|].
  split; [intros _ t _; exact Logic.I|]. intros H. discriminate (H false Logic.I).
Qed.

(** Inclusion and an exact verdict, but a spurious abstract trace. *)
Theorem no_converse_spurious :
  (forall t : bool, t = true -> True) /\
  SafeS (one true) (fun b => b = true) /\ ~ SafeS (fun _ : bool => True) (fun b => b = true).
Proof.
  split; [intros; exact Logic.I|]. split; [intros t <-; reflexivity|].
  intros H. discriminate (H false Logic.I).
Qed.

(** Exact image, but a verdict that is only sound. *)
Theorem no_converse_verdict :
  (forall o : bool, one true o <-> image (fun b => b) (one true) o) /\
  (forall t : bool, False -> t = true) /\
  SafeS (one true) (fun b => b = true) /\ ~ SafeS (one true) (fun _ => False).
Proof.
  split; [intros o; split; [intros <-; exists true; split; reflexivity|intros (t & <- & <-); reflexivity]|].
  split; [intros t []|]. split; [intros t <-; reflexivity|]. intros H. exact (H true eq_refl).
Qed.

(** One given non-constant property can be preserved without inclusion. *)
Theorem preserve_without_inclusion :
  (SafeS (one (true, true)) (fstq tt) -> SafeS (one (true, false)) (fstq tt)) /\
  SafeS (one (true, true)) (fstq tt) /\
  ~ SubS (one (true, false)) (one (true, true)).
Proof.
  split; [intros _ t <-; reflexivity|]. split; [intros t <-; reflexivity|].
  intros H. discriminate (H (true, false) eq_refl).
Qed.

(** ** MT85: uniform guarantees across models *)
Theorem single_trivial (T O : Type) (Q M0 : T -> Prop) (alpha : T -> O) :
  SysSuff T O Q alpha (fun M => TrEq M M0).
Proof.
  exists (fun _ => SafeS M0 Q). split; [intros A B _; reflexivity|].
  intros M E. split; intros S t H; apply S, E; exact H.
Qed.

Section Uniform.
  Variables (K T O : Type) (Q : K -> T -> Prop) (alpha : K -> T -> O) (L : K -> (T -> Prop) -> Prop).

  Definition PerModelSys : Prop := forall k, SysSuff T O (Q k) (alpha k) (L k).
  Definition UniformSys : Prop :=
    exists F, Extensional F /\ forall k M, L k M -> (SafeS M (Q k) <-> F (image (alpha k) M)).
  Definition ImageRespects : Prop :=
    forall k k' M M', L k M -> L k' M' -> (forall o, image (alpha k) M o <-> image (alpha k') M' o) ->
      (SafeS M (Q k) <-> SafeS M' (Q k')).

  Theorem uniform_per_sys : UniformSys -> PerModelSys.
  Proof. intros (F & Ex & H) k. exists F. split; [exact Ex|intros M; apply H]. Qed.

  Theorem uniform_sys_iff : UniformSys <-> ImageRespects.
  Proof.
    split.
    - intros (F & Ex & H) k k' M M' LM LM' E. rewrite (H k M LM), (H k' M' LM'). apply Ex. exact E.
    - intros R. exists (fun A => exists k M, L k M /\ (forall o, image (alpha k) M o <-> A o) /\ SafeS M (Q k)).
      split.
      + intros A B E. split; intros (k & M & LM & I & S); exists k, M; (split; [exact LM|split; [|exact S]]);
          intros o; rewrite (I o); [|symmetry]; apply E.
      + intros k M LM. split.
        * intros S. exists k, M. split; [exact LM|split; [intros o; reflexivity|exact S]].
        * intros (k' & M' & LM' & I & S). exact (proj1 (R k' k M' M LM' LM I) S).
  Qed.

  (** A uniform per-trace predicate gives a uniform system predicate. *)
  Theorem uniform_from_traces (f : O -> Prop) :
    (forall k M t, L k M -> M t -> (Q k t <-> f (alpha k t))) -> UniformSys.
  Proof.
    intros H. exists (fun A => forall o, A o -> f o). split.
    - intros A B E. split; intros S o X; apply S, E; exact X.
    - intros k M LM. split.
      + intros S o (t & Mt & <-). apply (H k M t LM Mt). exact (S t Mt).
      + intros S t Mt. apply (H k M t LM Mt). apply S. exists t. split; [exact Mt|reflexivity].
  Qed.
End Uniform.

(** Two models, one system each, the same image and different verdicts. *)
Theorem per_not_uniform :
  PerModelSys bool unit unit (fun k _ => k = true) (fun _ _ => tt) (fun _ M => TrEq M (fun _ => True)) /\
  ~ UniformSys bool unit unit (fun k _ => k = true) (fun _ _ => tt) (fun _ M => TrEq M (fun _ => True)).
Proof.
  split; [intros k; apply single_trivial|].
  intros U. apply uniform_sys_iff in U.
  assert (L : TrEq (fun _ : unit => True) (fun _ => True)) by (intros t; reflexivity).
  pose proof (U true false (fun _ => True) (fun _ => True) L L (fun o => iff_refl _)) as E.
  assert (S : SafeS (fun _ : unit => True) (fun _ => true = true)) by (intros t _; reflexivity).
  discriminate (proj1 E S tt Logic.I).
Qed.

(** ** MT86: contexts *)
Definition ctx {T U} (R : T -> U -> Prop) (M : T -> Prop) : U -> Prop := fun u => exists t, M t /\ R t u.

Theorem safe_ctx {T U} (R : T -> U -> Prop) M Q : SafeS (ctx R M) Q <-> SafeS M (fun t => forall u, R t u -> Q u).
Proof.
  split.
  - intros S t Mt u Ru. apply S. exists t. split; assumption.
  - intros S u (t & Mt & Ru). exact (S t Mt u Ru).
Qed.

Theorem syseq_ctx {T U J J'} (Qf : J -> T -> Prop) (Qg : J' -> U -> Prop) (R : T -> U -> Prop) M1 M2 :
  (forall j, exists i, forall t, Qf i t <-> forall u, R t u -> Qg j u) ->
  SysEq T J Qf M1 M2 -> SysEq U J' Qg (ctx R M1) (ctx R M2).
Proof.
  intros Cl E j. destruct (Cl j) as (i & Wp).
  assert (X : forall M, SafeS (ctx R M) (Qg j) <-> SafeS M (Qf i)).
  { intros M. rewrite safe_ctx. split; intros S t Mt; apply Wp; exact (S t Mt). }
  rewrite (X M1), (X M2). exact (E i).
Qed.

Theorem traces_ctx {T U} (R : T -> U -> Prop) M1 M2 : TrEq M1 M2 -> TrEq (ctx R M1) (ctx R M2).
Proof. intros E u. split; intros (t & M & H); exists t; (split; [apply E; exact M|exact H]). Qed.

Definition swap (p u : bool * bool) : Prop := u = (snd p, fst p).

Theorem syseq_not_ctx :
  SysEq (bool * bool) unit fstq (one (true, true)) (one (true, false)) /\
  ~ SysEq (bool * bool) unit fstq (ctx swap (one (true, true))) (ctx swap (one (true, false))).
Proof.
  split; [exact (proj1 syseq_not_traces)|].
  intros E. assert (S : SafeS (ctx swap (one (true, true))) (fstq tt)).
  { intros u (t & <- & ->). reflexivity. }
  assert (X : ctx swap (one (true, false)) (false, true)) by (exists (true, false); split; reflexivity).
  discriminate (proj1 (E tt) S _ X).
Qed.

(** ** MT87: finite evidence *)
Theorem cover_safe {T} (M Q : T -> Prop) (ls : list T) :
  (forall t, M t -> In t ls) -> (forall t, In t ls -> Q t) -> SafeS M Q.
Proof. intros C H t Mt. exact (H t (C t Mt)). Qed.

Theorem repr_safe {T O} (W M Q : T -> Prop) (alpha : T -> O) (ls : list T) :
  ObsSufficient T O W alpha Q -> SubS M W -> (forall s, In s ls -> W s /\ Q s) ->
  (forall t, M t -> exists s, In s ls /\ alpha s = alpha t) -> SafeS M Q.
Proof.
  intros (f & H) MW S C t Mt. destruct (C t Mt) as (s & Is & E). destruct (S s Is) as (Ws & Qs).
  apply (H t (MW t Mt)). rewrite <- E. apply (H s Ws). exact Qs.
Qed.

Theorem repr_needs_suff :
  (forall s : bool, In s [true] -> s = true) /\
  (forall t : bool, True -> exists s, In s [true] /\ (fun _ : bool => tt) s = tt) /\
  ~ SafeS (fun _ : bool => True) (fun b => b = true).
Proof.
  split; [intros s [<-|[]]; reflexivity|].
  split; [intros t _; exists true; split; [left; reflexivity|reflexivity]|].
  intros H. discriminate (H false Logic.I).
Qed.
