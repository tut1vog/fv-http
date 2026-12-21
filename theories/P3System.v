(** * P3-III-B (P351-P360): implementation contracts and the system Profile

    From component Profiles to a system Profile.  A system implementation
    [I] is one P3 object with its own state space; a decomposition
    contract says how its state is owned by two component implementations
    [I1], [I2] and how each of its steps factors into a step of each,
    connected by one interface message.  It mentions no reference object:
    the system refinement is a conclusion, never part of the contract.
    Scope: lockstep, one direction, finite executions, state owned by the
    two components (extra state of [I] that neither owns is allowed and
    ignored).  Everything is a model: no implementation, version or
    configuration is checked here.

    - P352 [scoped_mono], [scope_no_extrapolation], [meta_not_evidence]:
      a refinement claim restricted to a scope of configurations; a scope
      can be narrowed, not extended; a check on scope metadata alone that
      is sound for refinement holds of no metadata at all.
    - P353 three relations: a model satisfies a contract ([ModelSat]), an
      implementation refines a model ([ImplRef]), recorded observations
      agree with a model ([ObsAgree]).  [sat_chain]: the first two
      compose; [ref_agree]: refinement makes the implementation's records
      agree; [agree_not_ref]: agreement on every trace up to any fixed
      length does not give refinement; [sat_not_ref]: two models of one
      contract need not refine each other.
    - P354 [RKind], [Refines]: the component implementation contract,
      parameterised by the refinement relation (trace inclusion, inclusion
      up to an output relation, lockstep simulation), reusing
      [P3Compose]; [CompContract], [Meets].  [step_trace], [trace_by]:
      the hierarchy; [trace_not_step], [by_not_trace]: it is strict;
      [refines_trans].
    - P355 [SDecomp]: the decomposition contract (state ownership by
      projections, initial states, step factoring through one interface
      message).  [seq_decomp]: a composite decomposes into its parts;
      [shared_no_decomp]: two components that share one state have no
      decomposition; [IContract]: the interface contract per pair of
      refinement kinds.
    - P356 [decomp_stepsim], [decomp_sobs]: a decomposition is a lockstep
      simulation of the system by the composite of its components, so it
      gives trace inclusion; [TDecomp]: trace-level decomposition;
      [tdecomp_not_sdecomp]: it is strictly weaker.
    - P357 [system_refines]: component refinements, a decomposition and
      the interface contract give the system refinement against the
      composite reference [seq P1 P2]; [sys_trace], [sys_by], [sys_step]:
      the three cases with explicit relations.
    - P358 completed observations: [sys_fin] (needs the decomposition to
      map final states, [fin_map_needed]); [fle_not_sobsle] and
      [sobsle_not_fle]: neither system-level relation gives the other;
      [fle_sobsle], [sys_fin_prefix]: completed inclusion gives prefix
      inclusion when every run of the system can be completed.
    - P359 [sys_inst]: a non-empty instance with two stateful components
      and a monolithic system state; [indep_h1], [indep_h2], [indep_dec],
      [indep_ic]: each premise of [system_refines] can fail while the
      others hold, and then the conclusion fails; [decomp_not_necessary]:
      the decomposition is sufficient, not necessary.
    - P360 [P3SystemBaseline], [p3_system_baseline].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore IPCompose P3Core P3Compose P3Audit.
Import ListNotations.

(** ** P352: scope of a claim *)
Section Scope.
  Context {In Out Cfg Meta : Type}.

  (** A family of implementations indexed by configurations (version,
      configuration, build), and a scope: the configurations a claim is
      made for. *)
  Definition Scoped (Impl : Cfg -> @SP In Out) (Sc : Cfg -> Prop) (Q : @SP In Out) : Prop :=
    forall c, Sc c -> SObsLe (Impl c) Q.

  Theorem scoped_mono Impl (Sc Sc' : Cfg -> Prop) Q : (forall c, Sc' c -> Sc c) -> Scoped Impl Sc Q -> Scoped Impl Sc' Q.
  Proof. intros N H c C. exact (H c (N c C)). Qed.

  (** Select one of two implementations by two propositions, without
      deciding them. *)
  Definition sel (G B : @SP In Out) (A C : Prop) : @SP In Out :=
    mkSP (sp_st G + sp_st B)
      (fun s => match s with inl g => A /\ sp_init G g | inr b => C /\ sp_init B b end)
      (fun s x o s' => match s, s' with
                       | inl g, inl g' => sp_step G g x o g'
                       | inr b, inr b' => sp_step B b x o b'
                       | _, _ => False end).

  Lemma sel_l G B A C g xs os : SRun (sel G B A C) (inl g) xs os -> SRun G g xs os.
  Proof.
    intros R. remember (inl g) as s eqn:E. revert g E.
    induction R as [s|s x o s' xs os St _ IH]; intros g E; subst; [constructor|].
    destruct s' as [g'|b']; [|destruct St]. exact (SCons G g x o g' xs os St (IH _ eq_refl)).
  Qed.

  Lemma sel_r G B A C b xs os : SRun (sel G B A C) (inr b) xs os -> SRun B b xs os.
  Proof.
    intros R. remember (inr b) as s eqn:E. revert b E.
    induction R as [s|s x o s' xs os St _ IH]; intros b E; subst; [constructor|].
    destruct s' as [g'|b']; [destruct St|]. exact (SCons B b x o b' xs os St (IH _ eq_refl)).
  Qed.

  Lemma r_sel G B A C b xs os : SRun B b xs os -> SRun (sel G B A C) (inr b) xs os.
  Proof.
    induction 1 as [b|b x o b' xs os St _ IH]; [constructor|].
    exact (SCons (sel G B A C) (inr b) x o (inr b') xs os St IH).
  Qed.

  (** A claim on a scope says nothing about a configuration outside it:
      whatever the scope, some family meets the claim on it and fails it
      at a given configuration outside. *)
  Theorem scope_no_extrapolation (G B Q : @SP In Out) (Sc : Cfg -> Prop) c :
    SObsLe G Q -> ~ SObsLe B Q -> ~ Sc c ->
    Scoped (fun c' => sel G B (Sc c') (c' = c)) Sc Q /\ ~ SObsLe (sel G B (Sc c) (c = c)) Q.
  Proof.
    intros HG HB N. split.
    - intros c' C xs os (s & I & R). destruct s as [g|b].
      + apply HG. exists g. split; [exact (proj2 I)|exact (sel_l _ _ _ _ _ _ _ R)].
      + destruct I as (E & _). subst c'. contradiction.
    - intros H. apply HB. intros xs os (b & I & R).
      destruct (H xs os) as (t & It & Rt); [exists (inr b); split; [split; [reflexivity|exact I]|exact (r_sel _ _ _ _ _ _ _ R)]|].
      exists t. split; assumption.
  Qed.

  (** Metadata (version, configuration, build) do not determine the
      behaviour: a check on metadata alone that is sound for refinement
      accepts no metadata, as soon as some implementation fails the
      claim. *)
  Definition MetaSound (Ok : Meta -> Prop) (Q : @SP In Out) : Prop := forall m (I : @SP In Out), Ok m -> SObsLe I Q.

  Theorem meta_not_evidence Ok Q : (exists B : @SP In Out, ~ SObsLe B Q) -> MetaSound Ok Q -> forall m, ~ Ok m.
  Proof. intros (B & HB) H m Om. exact (HB (H m B Om)). Qed.
End Scope.

(** ** P353: three relations *)
Section Three.
  Context {In Out : Type}.

  (** A model satisfies a contract given by a reference object. *)
  Definition ModelSat (M Q : @SP In Out) : Prop := SObsLe M Q.
  (** An implementation refines a model. *)
  Definition ImplRef (I M : @SP In Out) : Prop := SObsLe I M.
  (** Recorded observations agree with a model; [FromImpl]: they were
      produced by the implementation. *)
  Definition ObsAgree (E : list (list In * list Out)) (M : @SP In Out) : Prop := Forall (fun e => SObs M (fst e) (snd e)) E.
  Definition FromImpl (E : list (list In * list Out)) (I : @SP In Out) : Prop := Forall (fun e => SObs I (fst e) (snd e)) E.

  Theorem sat_chain I M Q : ImplRef I M -> ModelSat M Q -> ModelSat I Q.
  Proof. intros H1 H2 xs os O. exact (H2 _ _ (H1 _ _ O)). Qed.

  Theorem ref_agree I M E : ImplRef I M -> FromImpl E I -> ObsAgree E M.
  Proof. intros H F. induction F as [|e E O _ IH]; constructor; [exact (H _ _ O)|exact IH]. Qed.
End Three.

(** Agreement on every trace up to a fixed length is not refinement. *)
Definition late_flip (n : nat) : @SP unit bool := mkSP nat (fun k => k = 0) (fun k _ o k' => o = Nat.leb n k /\ k' = S k).
Definition always_false : @SP unit bool := of_rel (fun _ o => o = false).

Lemma late_flip_run n k xs os : SRun (late_flip n) k xs os -> k + length xs <= n -> Forall2 (fun _ o => o = false) xs os.
Proof.
  induction 1 as [k|k x o k' xs os (E & ->) _ IH]; intros L; [constructor|]. cbn in L.
  constructor; [subst o; apply Nat.leb_gt; lia|apply IH; lia].
Qed.

Lemma late_flip_reach n : SRun (late_flip n) 0 (repeat tt (S n)) (repeat false n ++ [true]).
Proof.
  assert (G : forall k, k <= n -> SRun (late_flip n) k (repeat tt (S (n - k))) (repeat false (n - k) ++ [true])).
  { intros k. remember (n - k) as d eqn:D. revert k D. induction d as [|d IH]; intros k D L.
    - assert (k = n) by lia. subst k. cbn.
      apply (SCons (late_flip n) n tt true (S n) [] []); [split; [symmetry; apply Nat.leb_refl|reflexivity]|constructor].
    - cbn. apply (SCons (late_flip n) k tt false (S k)); [split; [symmetry; apply Nat.leb_gt; lia|reflexivity]|].
      apply IH; lia. }
  pose proof (G 0 (Nat.le_0_l n)) as R. rewrite Nat.sub_0_r in R. exact R.
Qed.

Theorem agree_not_ref n :
  (forall xs os, length xs <= n -> SObs (late_flip n) xs os -> SObs always_false xs os) /\
  ~ ImplRef (late_flip n) always_false.
Proof.
  split.
  - intros xs os L (k & I & R). cbn in I. subst k. apply of_rel_sobs. exact (late_flip_run _ _ _ _ R L).
  - intros H. pose proof (H _ _ (ex_intro _ 0 (conj eq_refl (late_flip_reach n)))) as O.
    apply of_rel_sobs in O. apply Forall2_app_inv_r in O. destruct O as (l1 & l2 & _ & F & _).
    inversion F as [|a b l1' l2' Eb]; subst. discriminate.
Qed.

(** Two models of one contract need not refine each other. *)
Theorem sat_not_ref :
  ModelSat always_false (of_rel (fun (_ : unit) (_ : bool) => True)) /\
  ModelSat (of_rel (fun (_ : unit) o => o = true)) (of_rel (fun (_ : unit) (_ : bool) => True)) /\
  ~ ImplRef (of_rel (fun (_ : unit) o => o = true)) always_false.
Proof.
  split; [|split].
  - intros xs os O. apply of_rel_sobs in O. apply of_rel_sobs. induction O; constructor; [exact I|exact IHO].
  - intros xs os O. apply of_rel_sobs in O. apply of_rel_sobs. induction O; constructor; [exact I|exact IHO].
  - intros H. assert (O : SObs (of_rel (fun (_ : unit) o => o = true)) [tt] [true]) by (apply of_rel_sobs; repeat constructor).
    apply H, of_rel_sobs in O. inversion O as [|a b l l' E]; discriminate E.
Qed.

(** ** P354: the component implementation contract *)
Inductive RKind {I O : Type} : Type :=
| KTrace
| KBy (R : O -> O -> Prop)
| KStep.
Arguments RKind : clear implicits.

Definition Refines {I O} (k : RKind I O) (Impl Spec : @SP I O) : Prop :=
  match k with
  | KTrace => SObsLe Impl Spec
  | KBy R => SObsLeBy R Impl Spec
  | KStep => exists Rel, StepSim Impl Spec Rel
  end.

(** A component contract: metadata (scope), refinement kind, reference. *)
Record CompContract {I O Meta : Type} := mkCC { cc_meta : Meta; cc_kind : RKind I O; cc_spec : @SP I O }.
Arguments CompContract : clear implicits.

Definition Meets {I O Meta} (Impl : @SP I O) (cc : CompContract I O Meta) : Prop := Refines (cc_kind cc) Impl (cc_spec cc).

Section Kinds.
  Context {I O : Type}.

  Theorem step_trace (P Q : @SP I O) : Refines KStep P Q -> Refines KTrace P Q.
  Proof. intros (Rel & S). exact (stepsim_sobs P Q Rel S). Qed.

  Theorem trace_by (R : O -> O -> Prop) (P Q : @SP I O) : (forall o, R o o) -> Refines KTrace P Q -> Refines (KBy R) P Q.
  Proof.
    intros Rf H xs os O1. exists os. split; [exact (H _ _ O1)|].
    clear O1 H. induction os; constructor; [apply Rf|exact IHos].
  Qed.

  Definition StepTrans (P Q T : @SP I O) R1 R2 : StepSim P Q R1 -> StepSim Q T R2 ->
    StepSim P T (fun s u => exists t, R1 s t /\ R2 t u).
  Proof.
    intros (I1 & S1) (I2 & S2). split.
    - intros s Is. destruct (I1 s Is) as (t & It & R). destruct (I2 t It) as (u & Iu & R').
      exists u. split; [exact Iu|exists t; split; assumption].
    - intros s u x o s' (t & R & R') St. destruct (S1 _ _ _ _ _ R St) as (t' & St' & Rt).
      destruct (S2 _ _ _ _ _ R' St') as (u' & Su & Ru). exists u'. split; [exact Su|exists t'; split; assumption].
  Defined.

  Theorem refines_trans k (P Q T : @SP I O) :
    match k with KBy R => forall a b c, R a b -> R b c -> R a c | _ => True end ->
    Refines k P Q -> Refines k Q T -> Refines k P T.
  Proof.
    destruct k as [|R|]; cbn; intros Tr H1 H2.
    - intros xs os O1. exact (H2 _ _ (H1 _ _ O1)).
    - intros xs os O1. destruct (H1 _ _ O1) as (os1 & O2 & F1). destruct (H2 _ _ O2) as (os2 & O3 & F2).
      exists os2. split; [exact O3|exact (forall2_trans R Tr _ _ _ F1 F2)].
    - destruct H1 as (R1 & S1), H2 as (R2 & S2). eexists. exact (StepTrans P Q T R1 R2 S1 S2).
  Qed.
End Kinds.

Theorem trace_not_step : Refines KTrace late3 early3 /\ ~ Refines KStep late3 early3.
Proof.
  destruct sobsle_not_stepsim as (A & B). split; [exact A|]. intros (Rel & S). exact (B Rel S).
Qed.

Theorem by_not_trace : Refines (KBy (fun _ _ => True)) (emit 0) (emit 1) /\ ~ Refines KTrace (emit 0) (emit 1).
Proof.
  destruct resp_needed as (A & _). split; [exact A|]. intros H.
  assert (O : SObs (emit 0) [tt] [0]) by (apply of_rel_sobs; repeat constructor).
  apply H, of_rel_sobs in O. inversion O as [|a b l l' E]; discriminate E.
Qed.

(** ** P355: the decomposition contract *)
Section Decomp.
  Context {In Mid Out : Type}.

  (** State ownership by projections; initial states; every system step
      factors into one step of each component, connected by one interface
      message.  No reference object appears. *)
  Record SDecomp (I : @SP In Out) (I1 : @SP In Mid) (I2 : @SP Mid Out) : Type := mkDec {
    d1 : sp_st I -> sp_st I1;
    d2 : sp_st I -> sp_st I2;
    d_init : forall s, sp_init I s -> sp_init I1 (d1 s) /\ sp_init I2 (d2 s);
    d_step : forall s x o s', sp_step I s x o s' -> exists m, sp_step I1 (d1 s) x m (d1 s') /\ sp_step I2 (d2 s) m o (d2 s')
  }.
  Arguments d1 {I I1 I2}. Arguments d2 {I I1 I2}.

  Definition seq_decomp (I1 : @SP In Mid) (I2 : @SP Mid Out) : SDecomp (seq I1 I2) I1 I2.
  Proof.
    refine (mkDec (seq I1 I2) I1 I2 fst snd _ _).
    - intros s Is. exact Is.
    - intros s x o s' St. exact St.
  Defined.

  (** ** P356 *)
  Theorem decomp_stepsim I I1 I2 (D : SDecomp I I1 I2) :
    StepSim I (seq I1 I2) (fun s t => t = (d1 D s, d2 D s)).
  Proof.
    split.
    - intros s Is. exists (d1 D s, d2 D s). split; [exact (d_init _ _ _ D s Is)|reflexivity].
    - intros s t x o s' -> St. exists (d1 D s', d2 D s'). split; [exact (d_step _ _ _ D _ _ _ _ St)|reflexivity].
  Qed.

  Theorem decomp_sobs I I1 I2 : SDecomp I I1 I2 -> SObsLe I (seq I1 I2).
  Proof. intros D. exact (stepsim_sobs _ _ _ (decomp_stepsim I I1 I2 D)). Qed.

  (** Trace-level decomposition. *)
  Definition TDecomp (I : @SP In Out) (I1 : @SP In Mid) (I2 : @SP Mid Out) : Prop := SObsLe I (seq I1 I2).

  Theorem sdecomp_tdecomp I I1 I2 : SDecomp I I1 I2 -> TDecomp I I1 I2.
  Proof. exact (decomp_sobs I I1 I2). Qed.

  (** The interface contract, per pair of refinement kinds. *)
  Definition IContract (k1 : RKind In Mid) (k2 : RKind Mid Out) (P2 : @SP Mid Out) : Prop :=
    match k1, k2 with
    | KTrace, KTrace | KStep, KStep | KTrace, KStep | KStep, KTrace => True
    | KBy R1, KBy R2 => Resp R1 R2 P2 /\ forall a b c, R2 a b -> R2 b c -> R2 a c
    | _, _ => False
    end.

  Definition ksys (k1 : RKind In Mid) (k2 : RKind Mid Out) : RKind In Out :=
    match k1, k2 with
    | KStep, KStep => KStep
    | KBy _, KBy R2 => KBy R2
    | _, _ => KTrace
    end.

  (** ** P357 *)
  Theorem sys_trace I I1 I2 P1 P2 :
    SObsLe I1 P1 -> SObsLe I2 P2 -> SDecomp I I1 I2 -> SObsLe I (seq P1 P2).
  Proof. intros H1 H2 D xs os O. exact (seq_mono _ _ _ _ H1 H2 _ _ (decomp_sobs _ _ _ D _ _ O)). Qed.

  Theorem sys_by R1 R2 I I1 I2 P1 P2 : (forall a b c, R2 a b -> R2 b c -> R2 a c) ->
    SObsLeBy R1 I1 P1 -> SObsLeBy R2 I2 P2 -> SDecomp I I1 I2 -> Resp R1 R2 P2 -> SObsLeBy R2 I (seq P1 P2).
  Proof.
    intros T H1 H2 D Rs xs os O. exact (seq_mono_by R1 R2 _ _ _ _ T H1 H2 Rs _ _ (decomp_sobs _ _ _ D _ _ O)).
  Qed.

  Theorem sys_step I I1 I2 P1 P2 R1 R2 (D : SDecomp I I1 I2) :
    StepSim I1 P1 R1 -> StepSim I2 P2 R2 ->
    StepSim I (seq P1 P2) (fun s t => R1 (d1 D s) (fst t) /\ R2 (d2 D s) (snd t)).
  Proof.
    intros S1 S2. pose proof (StepTrans _ _ _ _ _ (decomp_stepsim I I1 I2 D) (stepsim_seq _ _ _ _ _ _ S1 S2)) as (Hi & Hs).
    split.
    - intros s Is. destruct (Hi s Is) as (t & It & u & -> & R). exists t. split; [exact It|exact R].
    - intros s t x o s' R St. destruct (Hs s t x o s' (ex_intro _ (d1 D s, d2 D s) (conj eq_refl R)) St) as (t' & St' & u & -> & R').
      exists t'. split; [exact St'|exact R'].
  Qed.

  Theorem system_refines k1 k2 I I1 I2 P1 P2 :
    Refines k1 I1 P1 -> Refines k2 I2 P2 -> SDecomp I I1 I2 -> IContract k1 k2 P2 -> Refines (ksys k1 k2) I (seq P1 P2).
  Proof.
    intros H1 H2 D C.
    destruct k1 as [|R1|], k2 as [|R2|]; cbn in C |- *; try contradiction.
    - exact (sys_trace _ _ _ _ _ H1 H2 D).
    - exact (sys_trace _ _ _ _ _ H1 (step_trace _ _ H2) D).
    - destruct C as (Rs & T). exact (sys_by R1 R2 _ _ _ _ _ T H1 H2 D Rs).
    - exact (sys_trace _ _ _ _ _ (step_trace _ _ H1) H2 D).
    - destruct H1 as (Q1 & S1), H2 as (Q2 & S2). eexists. exact (sys_step _ _ _ _ _ _ _ D S1 S2).
  Qed.

  (** ** P358: completed observations *)
  Lemma decomp_runto I I1 I2 (D : SDecomp I I1 I2) s xs os s' :
    SRunTo I s xs os s' -> SRunTo (seq I1 I2) (d1 D s, d2 D s) xs os (d1 D s', d2 D s').
  Proof.
    induction 1 as [s|s x o s' xs os s'' St _ IH]; [constructor|].
    exact (STCons (seq I1 I2) (d1 D s, d2 D s) x o (d1 D s', d2 D s') xs os _ (d_step _ _ _ D _ _ _ _ St) IH).
  Qed.

  Theorem sys_fin I I1 I2 P1 P2 F F1 F2 G1 G2 (D : SDecomp I I1 I2) :
    (forall s, F s -> F1 (d1 D s) /\ F2 (d2 D s)) ->
    FLe I1 P1 F1 G1 -> FLe I2 P2 F2 G2 -> FLe I (seq P1 P2) F (fun t => G1 (fst t) /\ G2 (snd t)).
  Proof.
    intros Fm H1 H2 xs os (s & s' & Is & R & Fs).
    apply (fseq_mono _ _ _ _ _ _ _ _ H1 H2). exists (d1 D s, d2 D s), (d1 D s', d2 D s').
    split; [exact (d_init _ _ _ D s Is)|split; [exact (decomp_runto _ _ _ D _ _ _ _ R)|exact (Fm _ Fs)]].
  Qed.
End Decomp.
Arguments d1 {In Mid Out I I1 I2}. Arguments d2 {In Mid Out I I1 I2}.

(** Two components that read and write one shared state have no
    decomposition, whatever the projections. *)
Theorem shared_no_decomp : SDecomp (shared (fun s => s = false) set_flag say_flag) flag1 flag2 -> False.
Proof.
  intros D. destruct shared_breaks as (O & _ & _ & N). exact (N (decomp_sobs _ _ _ D _ _ O)).
Qed.

(** Trace-level decomposition does not give a lockstep decomposition. *)
Theorem tdecomp_not_sdecomp : TDecomp late3 early3 idP /\ (SDecomp late3 early3 idP -> False).
Proof.
  split.
  - intros xs os O. apply (proj2 (seq_unit_r early3)). exact (proj1 sobsle_not_stepsim _ _ O).
  - intros D. apply (proj2 sobsle_not_stepsim (fun s u => exists t, t = (d1 D s, d2 D s) /\ fst t = u)).
    apply (StepTrans _ _ _ _ _ (decomp_stepsim _ _ _ D)). split.
    + intros (s1, s2) (I1 & _). exists s1. split; [exact I1|reflexivity].
    + intros (s1, s2) u x o (s1', s2') E (m & St1 & St2). cbn in E, St1, St2. subst u. unfold idP in St2. cbn in St2. subst m.
      exists s1'. split; [exact St1|reflexivity].
Qed.

(** The final-state map is needed. *)
Theorem fin_map_needed :
  let D := seq_decomp (@idP nat) (@idP nat) in
  FLe (@idP nat) (@idP nat) (fun _ => False) (fun _ => False) /\
  ~ FLe (seq (@idP nat) (@idP nat)) (seq (@idP nat) (@idP nat)) (fun _ => True) (fun t => False /\ False).
Proof.
  intros D. split.
  - intros xs os (s & s' & _ & _ & []).
  - intros H. destruct (H [] []) as (s & s' & _ & _ & ([] & _)).
    exists (tt, tt), (tt, tt). split; [split; exact I|split; [constructor|exact I]].
Qed.

(** Neither system-level relation gives the other. *)
Definition dead : @SP unit bool := mkSP bool (fun s => s = false) (fun s _ o s' => s = false /\ o = true /\ s' = true).

Theorem fle_not_sobsle :
  FLe dead always_false (fun s => s = false) (fun _ => True) /\ ~ SObsLe dead always_false.
Proof.
  split.
  - intros xs os (s & s' & Is & R & Fs). cbn in Is, Fs. subst s s'.
    inversion R as [s0|s0 x0 o0 s1 xs1 os1 s2 St R1]; subst.
    + exists tt, tt. split; [exact I|split; [constructor|exact I]].
    + exfalso. destruct St as (_ & _ & ->).
      inversion R1 as [|s3 x3 o3 s4 xs3 os3 s5 (E3 & _) _]; subst; discriminate.
  - intros H. assert (O : SObs dead [tt] [true]).
    { exists false. split; [reflexivity|]. apply (SCons dead false tt true true); [repeat split|constructor]. }
    apply H, of_rel_sobs in O. inversion O as [|a b l l' E]; discriminate E.
Qed.

Theorem sobsle_not_fle :
  SObsLe always_false always_false /\ ~ FLe always_false always_false (fun _ => True) (fun _ => False).
Proof.
  split; [intros xs os O; exact O|]. intros H. destruct (H [] []) as (s & s' & _ & _ & []).
  exists tt, tt. split; [exact I|split; [constructor|exact I]].
Qed.

Section Prefix.
  Context {In Out : Type}.

  Lemma runto_srun (P : @SP In Out) s xs os s' : SRunTo P s xs os s' -> SRun P s xs os.
  Proof. induction 1; econstructor; eassumption. Qed.

  Lemma srun_prefix (P : @SP In Out) s xs ys os ps :
    length xs = length os -> SRun P s (xs ++ ys) (os ++ ps) -> SRun P s xs os.
  Proof.
    revert s os. induction xs as [|x xs IH]; intros s os L R; destruct os as [|o os]; try discriminate L; [constructor|].
    inversion R as [|s1 x1 o1 s' xs1 os1 St R1]; subst. exact (SCons P s x o s' xs os St (IH _ _ (f_equal pred L) R1)).
  Qed.

  (** Every run of [P] from an initial state can be completed. *)
  Definition FExt (P : @SP In Out) (F : sp_st P -> Prop) : Prop :=
    forall s xs os, sp_init P s -> SRun P s xs os -> exists ys ps s', SRunTo P s (xs ++ ys) (os ++ ps) s' /\ F s'.

  Theorem fle_sobsle (P Q : @SP In Out) F G : FExt P F -> FLe P Q F G -> SObsLe P Q.
  Proof.
    intros E H xs os (s & Is & R). destruct (E _ _ _ Is R) as (ys & ps & s' & R' & Fs).
    destruct (H _ _ (ex_intro _ s (ex_intro _ s' (conj Is (conj R' Fs))))) as (t & t' & It & Rt & _).
    exists t. split; [exact It|]. apply (srun_prefix _ _ _ ys _ ps); [exact (srun_len _ _ _ _ R)|exact (runto_srun _ _ _ _ _ Rt)].
  Qed.
End Prefix.

Theorem sys_fin_prefix {In Mid Out} (I : @SP In Out) (I1 : @SP In Mid) (I2 : @SP Mid Out) P1 P2 F F1 F2 G1 G2 (D : SDecomp I I1 I2) :
  FExt I F -> (forall s, F s -> F1 (d1 D s) /\ F2 (d2 D s)) ->
  FLe I1 P1 F1 G1 -> FLe I2 P2 F2 G2 -> SObsLe I (seq P1 P2).
Proof. intros E Fm H1 H2. exact (fle_sobsle _ _ _ _ E (sys_fin _ _ _ _ _ _ _ _ _ _ D Fm H1 H2)). Qed.

(** ** P359: a non-empty instance *)
(** Component 1 alternates between forwarding [x] and [x + 1]; component 2
    keeps a running sum.  The system keeps both in one state together with
    a step counter that neither component owns. *)
Definition alt1 : @SP nat nat := mkSP bool (fun b => b = false) (fun b x m b' => m = (if b then S x else x) /\ b' = negb b).
Definition spec1 : @SP nat nat := of_rel (fun x m => m = x \/ m = S x).
Definition acc2 : @SP nat nat := mkSP nat (fun a => a = 0) (fun a m o a' => o = a + m /\ a' = o).
Definition spec2 : @SP nat nat := of_rel (fun m o => m <= o).
Definition sysI : @SP nat nat :=
  mkSP (bool * nat * nat) (fun s => s = (false, 0, 0))
    (fun s x o s' => let '(b, a, k) := s in o = a + (if b then S x else x) /\ s' = (negb b, o, S k)).

Definition sys_dec : SDecomp sysI alt1 acc2.
Proof.
  refine (mkDec sysI alt1 acc2 (fun s => fst (fst s)) (fun s => snd (fst s)) _ _).
  - intros s E. cbn in E. subst s. split; reflexivity.
  - intros ((b, a), k) x o s' (E & ->). cbn. exists (if b then S x else x). split; split; [reflexivity|reflexivity|exact E|reflexivity].
Defined.

Lemma alt1_sim : StepSim alt1 spec1 (fun _ _ => True).
Proof.
  split; [intros s _; exists tt; split; exact I|].
  intros b t x m b' _ (E & _). exists tt. split; [|exact I]. cbn. destruct b; subst m; [right|left]; reflexivity.
Qed.

Lemma acc2_sim : StepSim acc2 spec2 (fun _ _ => True).
Proof.
  split; [intros s _; exists tt; split; exact I|].
  intros a t m o a' _ (E & _). exists tt. split; [cbn; lia|exact I].
Qed.

Theorem sys_inst :
  Refines KStep alt1 spec1 /\ Refines KStep acc2 spec2 /\ inhabited (SDecomp sysI alt1 acc2) /\
  Refines KStep sysI (seq spec1 spec2) /\
  SObs sysI [0; 0] [0; 1] /\ ~ SObs sysI [0] [1] /\ ~ SStateless sysI.
Proof.
  assert (O : SObs sysI [0; 0] [0; 1]).
  { exists (false, 0, 0). split; [reflexivity|].
    apply (SCons sysI (false, 0, 0) 0 0 (true, 0, 1)); [split; reflexivity|].
    apply (SCons sysI (true, 0, 1) 0 1 (false, 1, 2)); [split; reflexivity|constructor]. }
  assert (N : ~ SObs sysI [0] [1]).
  { intros (s & E & R). cbn in E. subst s. inversion R as [|s x o s' xs os St _]; subst. cbn in St. destruct St as (E & _). discriminate E. }
  split; [exists (fun _ _ => True); exact alt1_sim|]. split; [exists (fun _ _ => True); exact acc2_sim|].
  split; [exact (inhabits sys_dec)|]. split.
  - exact (system_refines KStep KStep sysI alt1 acc2 spec1 spec2
             (ex_intro _ _ alt1_sim) (ex_intro _ _ acc2_sim) sys_dec I).
  - split; [exact O|]. split; [exact N|]. intros (R & H). apply H in O. inversion O as [|a b l l' R0 F]; subst.
    inversion F as [|a' b' l1 l1' R1 _]; subst. apply N, H. constructor; [exact R1|constructor].
Qed.

(** Each premise of [system_refines] can fail while the others hold. *)
Lemma seq_emit_id n : SObs (seq (emit n) (@idP nat)) [tt] [n].
Proof. apply seq_sobs. exists [n]. split; [apply of_rel_sobs; repeat constructor|apply sobs_id; reflexivity]. Qed.

Lemma seq_emit_id_inv n xs os : SObs (seq (emit n) (@idP nat)) xs os -> Forall (fun o => o = n) os.
Proof.
  intros H. apply seq_sobs in H. destruct H as (ms & O1 & O2). apply sobs_id in O2. subst os.
  apply of_rel_sobs in O1. induction O1; constructor; assumption.
Qed.

Theorem indep_h1 :
  ~ Refines KTrace (emit 1) (emit 0) /\ Refines KTrace (@idP nat) (@idP nat) /\
  inhabited (SDecomp (seq (emit 1) (@idP nat)) (emit 1) (@idP nat)) /\ IContract (In := unit) KTrace KTrace (@idP nat) /\
  ~ Refines KTrace (seq (emit 1) (@idP nat)) (seq (emit 0) (@idP nat)).
Proof.
  split; [|split; [intros xs os O; exact O|split; [exact (inhabits (seq_decomp _ _))|split; [exact I|]]]].
  - intros H. assert (O : SObs (emit 1) [tt] [1]) by (apply of_rel_sobs; repeat constructor).
    apply H, of_rel_sobs in O. inversion O as [|a b l l' E]; discriminate E.
  - intros H. pose proof (seq_emit_id_inv 0 _ _ (H _ _ (seq_emit_id 1))) as F. inversion F; discriminate.
Qed.

Definition succP : @SP nat nat := of_rel (fun m o => o = S m).

Theorem indep_h2 :
  Refines KTrace (emit 0) (emit 0) /\ ~ Refines KTrace succP (@idP nat) /\
  inhabited (SDecomp (seq (emit 0) succP) (emit 0) succP) /\ IContract (In := unit) KTrace KTrace (@idP nat) /\
  ~ Refines KTrace (seq (emit 0) succP) (seq (emit 0) (@idP nat)).
Proof.
  assert (O : SObs (seq (emit 0) succP) [tt] [1]).
  { apply seq_sobs. exists [0]. split; apply of_rel_sobs; repeat constructor. }
  split; [intros xs os O'; exact O'|]. split.
  - intros H. assert (O' : SObs succP [0] [1]) by (apply of_rel_sobs; repeat constructor).
    apply H, sobs_id in O'. discriminate O'.
  - split; [exact (inhabits (seq_decomp _ _))|split; [exact I|]].
    intros H. pose proof (seq_emit_id_inv 0 _ _ (H _ _ O)) as F. inversion F; discriminate.
Qed.

(** A loose decomposition: steps factor, but the message component 1
    emits need not be the one component 2 reads. *)
Definition DLoose {In Mid Out} (I : @SP In Out) (I1 : @SP In Mid) (I2 : @SP Mid Out) : Prop :=
  exists (f1 : sp_st I -> sp_st I1) (f2 : sp_st I -> sp_st I2),
    (forall s, sp_init I s -> sp_init I1 (f1 s) /\ sp_init I2 (f2 s)) /\
    forall s x o s', sp_step I s x o s' -> exists m1 m2, sp_step I1 (f1 s) x m1 (f1 s') /\ sp_step I2 (f2 s) m2 o (f2 s').

Definition yes : @SP unit bool := of_rel (fun _ o => o = true).

Theorem indep_dec :
  Refines KTrace (emit 1) (emit 1) /\ Refines KTrace test0 test0 /\ DLoose yes (emit 1) test0 /\
  (SDecomp yes (emit 1) test0 -> False) /\ ~ Refines KTrace yes (seq (emit 1) test0).
Proof.
  assert (N : ~ SObsLe yes (seq (emit 1) test0)).
  { intros H. assert (O : SObs yes [tt] [true]) by (apply of_rel_sobs; repeat constructor).
    apply H, seq_sobs in O. destruct O as (ms & O1 & O2). apply of_rel_sobs in O1, O2.
    inversion O1; subst. inversion H4; subst. inversion O2 as [|a b l l' E]; subst. discriminate E. }
  split; [intros xs os O; exact O|]. split; [intros xs os O; exact O|]. split.
  - exists (fun _ => tt), (fun _ => tt). split; [intros; split; exact I|].
    intros s x o s' E. exists 1, 0. split; [reflexivity|exact E].
  - split; [intros D; exact (N (decomp_sobs _ _ _ D))|exact N].
Qed.

Theorem indep_ic :
  Refines (KBy (fun _ _ => True)) (emit 0) (emit 1) /\ Refines (KBy eq) test0 test0 /\
  inhabited (SDecomp (seq (emit 0) test0) (emit 0) test0) /\ ~ IContract (In := unit) (KBy (fun _ _ => True)) (KBy eq) test0 /\
  ~ Refines (KBy eq) (seq (emit 0) test0) (seq (emit 1) test0).
Proof.
  destruct resp_needed as (A & B & C). split; [exact A|]. split; [exact B|].
  split; [exact (inhabits (seq_decomp _ _))|]. split; [|exact C].
  intros (Rs & T). exact (C (sys_by _ _ _ _ _ _ _ T A B (seq_decomp _ _) Rs)).
Qed.

(** The decomposition is sufficient, not necessary. *)
Lemma free_seq xs os : SRun free tt xs os -> SRun (seq free free) (tt, tt) xs os.
Proof.
  intros R. remember tt as s eqn:E. revert E. induction R as [s|s x o s' xs os St _ IH]; intros E; [constructor|].
  subst s. destruct s'. exact (SCons (seq free free) (tt, tt) x o (tt, tt) xs os (ex_intro _ tt (conj I I)) (IH eq_refl)).
Qed.

Theorem decomp_not_necessary :
  Refines KTrace halt free /\ Refines KTrace free free /\ Refines KTrace free (seq free free) /\
  (SDecomp free halt free -> False).
Proof.
  split; [|split; [intros xs os O; exact O|split]].
  - intros xs os (s & _ & R). inversion R as [|s0 x o s' xs1 os1 []]; subst. exists tt. split; [exact I|constructor].
  - intros xs os (s & _ & R). destruct s. exists (tt, tt). split; [split; exact I|exact (free_seq _ _ R)].
  - intros D. destruct (d_step _ _ _ D tt tt tt tt I) as (m & [] & _).
Qed.

(** ** P360: summary *)
Definition P3SystemBaseline : Prop :=
  (forall (In Mid Out : Type) (k1 : RKind In Mid) (k2 : RKind Mid Out) I I1 I2 P1 P2,
     Refines k1 I1 P1 -> Refines k2 I2 P2 -> SDecomp I I1 I2 -> IContract k1 k2 P2 -> Refines (ksys k1 k2) I (seq P1 P2)) /\
  (forall (In Mid Out : Type) (I : @SP In Out) (I1 : @SP In Mid) (I2 : @SP Mid Out), SDecomp I I1 I2 -> SObsLe I (seq I1 I2)) /\
  (TDecomp late3 early3 idP /\ (SDecomp late3 early3 idP -> False)) /\
  (SDecomp (shared (fun s => s = false) set_flag say_flag) flag1 flag2 -> False) /\
  (forall (In Mid Out : Type) (I : @SP In Out) (I1 : @SP In Mid) (I2 : @SP Mid Out) P1 P2 F F1 F2 G1 G2 (D : SDecomp I I1 I2),
     (forall s, F s -> F1 (d1 D s) /\ F2 (d2 D s)) ->
     FLe I1 P1 F1 G1 -> FLe I2 P2 F2 G2 -> FLe I (seq P1 P2) F (fun t => G1 (fst t) /\ G2 (snd t))) /\
  (forall (In Out : Type) (P Q : @SP In Out) F G, FExt P F -> FLe P Q F G -> SObsLe P Q) /\
  (FLe dead always_false (fun s => s = false) (fun _ => True) /\ ~ SObsLe dead always_false) /\
  (SObsLe always_false always_false /\ ~ FLe always_false always_false (fun _ => True) (fun _ => False)) /\
  (forall n, (forall xs os, length xs <= n -> SObs (late_flip n) xs os -> SObs always_false xs os) /\
             ~ ImplRef (late_flip n) always_false) /\
  (forall (In Out Meta : Type) (Ok : Meta -> Prop) (Q : @SP In Out),
     (exists B : @SP In Out, ~ SObsLe B Q) -> MetaSound Ok Q -> forall m, ~ Ok m) /\
  (Refines KTrace late3 early3 /\ ~ Refines KStep late3 early3) /\
  (Refines KStep alt1 spec1 /\ Refines KStep acc2 spec2 /\ inhabited (SDecomp sysI alt1 acc2) /\
   Refines KStep sysI (seq spec1 spec2) /\ SObs sysI [0; 0] [0; 1] /\ ~ SObs sysI [0] [1] /\ ~ SStateless sysI) /\
  (DLoose yes (emit 1) test0 /\ ~ Refines KTrace yes (seq (emit 1) test0)) /\
  (~ IContract (In := unit) (KBy (fun _ _ => True)) (KBy eq) test0 /\ ~ Refines (KBy eq) (seq (emit 0) test0) (seq (emit 1) test0)) /\
  (Refines KTrace free (seq free free) /\ (SDecomp free halt free -> False)).

Theorem p3_system_baseline : P3SystemBaseline.
Proof.
  split; [intros; eapply system_refines; eassumption|].
  split; [intros; apply decomp_sobs; assumption|]. split; [exact tdecomp_not_sdecomp|].
  split; [exact shared_no_decomp|]. split; [intros; eapply sys_fin; eassumption|].
  split; [intros; eapply fle_sobsle; eassumption|]. split; [exact fle_not_sobsle|].
  split; [exact sobsle_not_fle|]. split; [exact agree_not_ref|].
  split; [intros; eapply meta_not_evidence; eassumption|]. split; [exact trace_not_step|].
  split; [exact sys_inst|].
  split; [destruct indep_dec as (_ & _ & A & _ & B); exact (conj A B)|].
  split; [destruct indep_ic as (_ & _ & _ & A & B); exact (conj A B)|].
  destruct decomp_not_necessary as (_ & _ & A & B). exact (conj A B).
Qed.
