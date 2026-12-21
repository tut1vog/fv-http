(** * PC31–PC38: what evidence about an implementation suffices

    PC-I and PC-II prove that hand-written connection models conform to
    the profile.  This file says what has to be shown about an
    implementation [I] (its states, its steps, its environment) so that
    [I] conforms to a connection model [M], and then, through the
    PC-II theorems, to the profile.

    - PC31 ([Evidence]): the correspondence is a map [pi] from
      implementation states to model states, a labelling [lab] of
      implementation steps by model steps ([None]: internal), an
      invariant [Inv], and an environment assumption [Env].  Version,
      configuration and environment are explicit: they are the
      parameters of [InitI], [StepI], [Env]; nothing else is assumed.
    - PC32: [pi] is the state projection.  [evidence_pi_ext]: only its
      values on [Inv] matter.  The instances list what their projection
      reads ([PCEvidNginx.a1_reads], [PCEvidHap.relh_gave]); we do not
      claim that it is the least projection.
    - PC33 [InitCorr], PC34 [InternalPres], PC35 [ObsStepSim]: the three
      local obligations; PC37 [EnvBack]: the environment only grows back
      towards the start of a run.
    - PC36 ([evidence_sub], [evidence_contract]): an implementation step
      parameterised by a callee relation [g] inherits the evidence of
      the step with the callee's model function [f], when [g] is
      contained in [graph f] (PC08's partial-correctness reading).
    - PC37 ([evidence_weaken], [envback_and], [conforms_on_mono],
      [conforms_on_discharge], [evidence_par]): environment assumptions
      can be strengthened, conjoined, discharged by a guarantee that
      holds on every reachable state, and composed under [Par].
    - PC38 ([evidence_sufficient], [evidence_to_profile]): the four
      obligations give [I ⊑ M] on [Env]; with [M ⊑ P] on a model domain
      [DM] that [Env] implies, [I ⊑ P] on [Env].

    The obligations are sufficient, not necessary:
    [evidence_not_necessary] gives an implementation that conforms to a
    model but has no [Evidence] for any [pi] and [Inv] (the model
    chooses a branch earlier than the implementation).  None of this
    says anything about termination or memory safety: [Evidence] is
    about the steps an implementation takes, and a step that crashes
    must be a step of [StepI] to be caught ([PCCore.contract_crash]).

    No axiom. *)
From Stdlib Require Import List.
From FvHttp Require Import INVCore INVEvent PCCore.
Import ListNotations.

Section Evid.
  Variables (SI EI SM EM : Type).
  Variables (InitI : SI -> Prop) (StepI : SI -> EI -> SI -> Prop) (lab : EI -> option EM).
  Variables (InitM : SM -> Prop) (StepM : SM -> EM -> SM -> Prop).
  Variables (pi : SI -> SM) (Inv : SI -> Prop) (Env : SI -> Prop).

  (** ** PC33 *)
  Definition InitCorr : Prop := forall i, InitI i -> InitM (pi i) /\ Inv i.

  (** ** PC34 *)
  Definition InternalPres : Prop :=
    forall i e i', Inv i -> StepI i e i' -> Env i' -> lab e = None -> pi i' = pi i /\ Inv i'.

  (** ** PC35 *)
  Definition ObsStepSim : Prop :=
    forall i e i' v, Inv i -> StepI i e i' -> Env i' -> lab e = Some v -> StepM (pi i) v (pi i') /\ Inv i'.

  (** ** PC37 *)
  Definition EnvBack : Prop := forall i e i', StepI i e i' -> Env i' -> Env i.

  (** ** PC31 *)
  Record Evidence : Prop := {
    ev_init : InitCorr;
    ev_int : InternalPres;
    ev_obs : ObsStepSim;
    ev_env : EnvBack }.

  Definition RelE (i : SI) (m : SM) : Prop := m = pi i /\ Inv i.

  Theorem evidence_sim : Evidence ->
    ObsFwdSim SM EM SI EI EM InitM StepM InitI (fun i e i' => StepI i e i' /\ Env i') (@Some EM) lab RelE.
  Proof.
    intros [Hi Hn Ho _]. split.
    - intros i Ii. destruct (Hi i Ii) as (Im & Vi). exists (pi i). split; [exact Im|split; [reflexivity|exact Vi]].
    - intros i m e i' _ (-> & Vi) (St & Ei). destruct (lab e) as [v|] eqn:L.
      + destruct (Ho i e i' v Vi St Ei L) as (Sm & Vi'). exists [v], (pi i').
        split; [eapply STStep; [exact Sm|apply STRefl]|]. split; [split; [reflexivity|exact Vi']|].
        unfold proj. cbn. rewrite L. reflexivity.
      + destruct (Hn i e i' Vi St Ei L) as (Ep & Vi'). exists [], (pi i). split; [apply STRefl|].
        split; [split; [symmetry; exact Ep|exact Vi']|]. unfold proj. cbn. rewrite L. reflexivity.
  Qed.

  Lemma hreach_env (Ev : Evidence) h i : HReach SI EI InitI StepI h i -> Env i ->
    HReach SI EI InitI (fun i e i' => StepI i e i' /\ Env i') h i.
  Proof.
    induction 1 as [i Ii|h i e i' Hh IH St]; intros Ei; [apply HInit; exact Ii|].
    apply HNext; [exact (IH (ev_env Ev i e i' St Ei))|split; [exact St|exact Ei]].
  Qed.

  (** The model run ends in [pi i]. *)
  Theorem evidence_reach : Evidence -> forall h i, HReach SI EI InitI StepI h i -> Env i ->
    Inv i /\ exists h', HReach SM EM InitM StepM h' (pi i) /\ proj EM (@Some EM) (evs h') = proj EM lab (evs h).
  Proof.
    intros Ev h i Hh Ei.
    destruct (obs_trace_sim _ _ _ _ _ _ _ _ _ _ _ _ (evidence_sim Ev) h i (hreach_env Ev h i Hh Ei))
      as (h' & m & Hm & (-> & Vi) & E).
    split; [exact Vi|]. exists h'. split; [exact Hm|exact E].
  Qed.

  (** ** PC38 *)
  Theorem evidence_sufficient : Evidence ->
    ConformsOn SI EI SM EM EM InitI StepI lab InitM StepM (@Some EM) (fun _ i => Env i).
  Proof.
    intros Ev h i Hh Ei. destruct (evidence_reach Ev h i Hh Ei) as (_ & h' & Hm & E).
    exists h', (pi i). split; [exact Hm|exact E].
  Qed.

  Section Profile.
    Variables (SP EP O : Type) (InitP : SP -> Prop) (StepP : SP -> EP -> SP -> Prop).
    Variables (oM : EM -> option O) (oP : EP -> option O) (DM : SM -> Prop).

    Theorem evidence_to_profile : Evidence -> (forall i, Env i -> DM (pi i)) ->
      ConformsOn SM EM SP EP O InitM StepM oM InitP StepP oP (fun _ m => DM m) ->
      ConformsOn SI EI SP EP O InitI StepI (obind EI EM O lab oM) InitP StepP oP (fun _ i => Env i).
    Proof.
      intros Ev Hd Hm h i Hh Ei. destruct (evidence_reach Ev h i Hh Ei) as (_ & h' & Hr & E).
      rewrite <- proj_proj, <- E, proj_some. exact (Hm h' (pi i) Hr (Hd i Ei)).
    Qed.

    Theorem evidence_to_profile_all : Evidence ->
      Conforms SM EM SP EP O InitM StepM oM InitP StepP oP ->
      ConformsOn SI EI SP EP O InitI StepI (obind EI EM O lab oM) InitP StepP oP (fun _ i => Env i).
    Proof.
      intros Ev Hm h i Hh Ei. destruct (evidence_reach Ev h i Hh Ei) as (_ & h' & Hr & E).
      rewrite <- proj_proj, <- E, proj_some. apply Hm. exists h', (pi i). split; [exact Hr|reflexivity].
    Qed.
  End Profile.

End Evid.

Arguments Evidence SI EI SM EM InitI StepI lab InitM StepM pi Inv Env : clear implicits.

(** Changing the steps, the projection or the environment. *)
Section Change.
  Variables (SI EI SM EM : Type).
  Variables (InitI : SI -> Prop) (StepI : SI -> EI -> SI -> Prop) (lab : EI -> option EM).
  Variables (InitM : SM -> Prop) (StepM : SM -> EM -> SM -> Prop).
  Variables (pi : SI -> SM) (Inv : SI -> Prop) (Env : SI -> Prop).

  Abbreviation Ev St p E := (Evidence SI EI SM EM InitI St lab InitM StepM p Inv E).

  (** ** PC32: only [pi] on [Inv] matters *)
  Theorem evidence_pi_ext (pi' : SI -> SM) : Ev StepI pi Env -> (forall i, Inv i -> pi' i = pi i) -> Ev StepI pi' Env.
  Proof.
    intros [Hi Hn Ho Hb] Ep. split; [| | |exact Hb].
    - intros i Ii. destruct (Hi i Ii) as (Im & Vi). rewrite (Ep i Vi). split; [exact Im|exact Vi].
    - intros i e i' Vi St Ei L. destruct (Hn i e i' Vi St Ei L) as (P & Vi').
      rewrite (Ep i Vi), (Ep i' Vi'). split; [exact P|exact Vi'].
    - intros i e i' v Vi St Ei L. destruct (Ho i e i' v Vi St Ei L) as (Sm & Vi').
      rewrite (Ep i Vi), (Ep i' Vi'). split; [exact Sm|exact Vi'].
  Qed.

  (** ** PC36: fewer implementation steps *)
  Theorem evidence_sub (StepI' : SI -> EI -> SI -> Prop) : (forall i e i', StepI' i e i' -> StepI i e i') ->
    Ev StepI pi Env -> Ev StepI' pi Env.
  Proof.
    intros Sub [Hi Hn Ho Hb]. split; [exact Hi|..].
    - intros i e i' Vi St. exact (Hn i e i' Vi (Sub _ _ _ St)).
    - intros i e i' v Vi St. exact (Ho i e i' v Vi (Sub _ _ _ St)).
    - intros i e i' St. exact (Hb i e i' (Sub _ _ _ St)).
  Qed.

  (** ** PC37: a stronger environment *)
  Theorem evidence_weaken (Env' : SI -> Prop) : (forall i, Env' i -> Env i) ->
    EnvBack SI EI StepI Env' -> Ev StepI pi Env -> Ev StepI pi Env'.
  Proof.
    intros W Hb' [Hi Hn Ho _]. split; [exact Hi| | |exact Hb'].
    - intros i e i' Vi St Ei. exact (Hn i e i' Vi St (W i' Ei)).
    - intros i e i' v Vi St Ei. exact (Ho i e i' v Vi St (W i' Ei)).
  Qed.

  Theorem envback_and (E1 E2 : SI -> Prop) : EnvBack SI EI StepI E1 -> EnvBack SI EI StepI E2 ->
    EnvBack SI EI StepI (fun i => E1 i /\ E2 i).
  Proof. intros B1 B2 i e i' St (H1 & H2). split; [exact (B1 i e i' St H1)|exact (B2 i e i' St H2)]. Qed.
End Change.

(** ** PC36: callee contracts

    The implementation's step calls a callee through a relation [g]
    between its inputs and outputs.  Evidence proved with the callee's
    model function [f] ([graph f]) carries over to every [g] contained
    in [graph f]: a partial-correctness contract of the callee, read as
    "every return is [f]'s value" (PC08, [PCCore.contract_sim]).  A
    callee that can crash needs its own step for the crash, and then
    the containment fails ([PCCore.contract_crash]). *)
Section Lift.
  Variables (SI EI SM EM In Out : Type).
  Variables (InitI : SI -> Prop) (StepG : (In -> Out -> Prop) -> SI -> EI -> SI -> Prop) (lab : EI -> option EM).
  Variables (InitM : SM -> Prop) (StepM : SM -> EM -> SM -> Prop).
  Variables (pi : SI -> SM) (Inv : SI -> Prop) (Env : SI -> Prop).
  Hypothesis Mono : forall (g g' : In -> Out -> Prop), (forall x y, g x y -> g' x y) ->
    forall s e s', StepG g s e s' -> StepG g' s e s'.

  Theorem evidence_contract (g : In -> Out -> Prop) (f : In -> Out) : (forall x y, g x y -> y = f x) ->
    Evidence SI EI SM EM InitI (StepG (graph In Out f)) lab InitM StepM pi Inv Env ->
    Evidence SI EI SM EM InitI (StepG g) lab InitM StepM pi Inv Env.
  Proof. intros Hg. apply evidence_sub. apply Mono. exact Hg. Qed.
End Lift.

(** ** PC37: discharging part of a domain *)
Section Discharge.
  Variables (SC EC SA EA O : Type).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (oC : EC -> option O).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop) (oA : EA -> option O).

  Theorem conforms_on_mono (D1 D2 : list (tr SC EC) -> SC -> Prop) :
    (forall h c, HReach SC EC InitC StepC h c -> D2 h c -> D1 h c) ->
    ConformsOn SC EC SA EA O InitC StepC oC InitA StepA oA D1 -> ConformsOn SC EC SA EA O InitC StepC oC InitA StepA oA D2.
  Proof. intros W H h c Hh D. exact (H h c Hh (W h c Hh D)). Qed.

  (** A guarantee [G] that implies the assumption [A] on every reachable
      state removes [A] from the domain. *)
  Theorem conforms_on_discharge (G A : SC -> Prop) :
    (forall h c, HReach SC EC InitC StepC h c -> G c -> A c) ->
    ConformsOn SC EC SA EA O InitC StepC oC InitA StepA oA (fun _ c => G c /\ A c) ->
    ConformsOn SC EC SA EA O InitC StepC oC InitA StepA oA (fun _ c => G c).
  Proof. intros W. apply conforms_on_mono. intros h c Hh Gc. split; [exact Gc|exact (W h c Hh Gc)]. Qed.
End Discharge.

(** ** PC37: composition

    Evidence for two implementations gives evidence for the two side by
    side, against the two models side by side; the environment is the
    conjunction.  An implementation event may run alone, or
    synchronise, exactly when its label may. *)
Section EvPar.
  Variables (SI1 EI1 SM1 EM1 SI2 EI2 SM2 EM2 : Type).
  Variables (InitI1 : SI1 -> Prop) (StepI1 : SI1 -> EI1 -> SI1 -> Prop) (lab1 : EI1 -> option EM1).
  Variables (InitM1 : SM1 -> Prop) (StepM1 : SM1 -> EM1 -> SM1 -> Prop).
  Variables (pi1 : SI1 -> SM1) (Inv1 Env1 : SI1 -> Prop).
  Variables (InitI2 : SI2 -> Prop) (StepI2 : SI2 -> EI2 -> SI2 -> Prop) (lab2 : EI2 -> option EM2).
  Variables (InitM2 : SM2 -> Prop) (StepM2 : SM2 -> EM2 -> SM2 -> Prop).
  Variables (pi2 : SI2 -> SM2) (Inv2 Env2 : SI2 -> Prop).
  Variables (AloneM1 : EM1 -> Prop) (AloneM2 : EM2 -> Prop) (SyncM : EM1 -> EM2 -> Prop).

  Definition AloneI1 (e : EI1) : Prop := match lab1 e with Some v => AloneM1 v | None => True end.
  Definition AloneI2 (e : EI2) : Prop := match lab2 e with Some v => AloneM2 v | None => True end.
  Definition SyncI (e1 : EI1) (e2 : EI2) : Prop :=
    match lab1 e1, lab2 e2 with Some a, Some b => SyncM a b | _, _ => False end.

  Definition lab_par (p : pev EI1 EI2) : option (pev EM1 EM2) :=
    match p with
    | PL e => match lab1 e with Some v => Some (PL v) | None => None end
    | PR e => match lab2 e with Some v => Some (PR v) | None => None end
    | PS e1 e2 => match lab1 e1, lab2 e2 with Some a, Some b => Some (PS a b) | _, _ => None end
    end.

  Definition pi_par (x : SI1 * SI2) : SM1 * SM2 := (pi1 (fst x), pi2 (snd x)).
  Definition inv_par (x : SI1 * SI2) : Prop := Inv1 (fst x) /\ Inv2 (snd x).
  Definition env_par (x : SI1 * SI2) : Prop := Env1 (fst x) /\ Env2 (snd x).

  Theorem evidence_par :
    Evidence SI1 EI1 SM1 EM1 InitI1 StepI1 lab1 InitM1 StepM1 pi1 Inv1 Env1 ->
    Evidence SI2 EI2 SM2 EM2 InitI2 StepI2 lab2 InitM2 StepM2 pi2 Inv2 Env2 ->
    Evidence (SI1 * SI2) (pev EI1 EI2) (SM1 * SM2) (pev EM1 EM2)
      (ParInit SI1 SI2 InitI1 InitI2) (Par SI1 EI1 SI2 EI2 StepI1 StepI2 AloneI1 AloneI2 SyncI) lab_par
      (ParInit SM1 SM2 InitM1 InitM2) (Par SM1 EM1 SM2 EM2 StepM1 StepM2 AloneM1 AloneM2 SyncM)
      pi_par inv_par env_par.
  Proof.
    intros [Hi1 Hn1 Ho1 Hb1] [Hi2 Hn2 Ho2 Hb2].
    unfold InitCorr, InternalPres, ObsStepSim, EnvBack in *. split.
    - intros [i1 i2] [I1 I2]. cbn in *. destruct (Hi1 i1 I1) as (M1 & V1). destruct (Hi2 i2 I2) as (M2 & V2).
      split; split; assumption.
    - intros x p x' (V1 & V2) St (E1 & E2) L.
      destruct St as [s1 s1' s2 e Al S1|s1 s2 s2' e Al S2|s1 s1' s2 s2' e1 e2 Sy S1 S2]; cbn in *.
      + destruct (lab1 e) as [w|] eqn:L1; [discriminate L|].
        destruct (Hn1 s1 e s1' V1 S1 E1 L1) as (P & V1'). unfold pi_par. cbn. rewrite P.
        split; [reflexivity|split; assumption].
      + destruct (lab2 e) as [w|] eqn:L2; [discriminate L|].
        destruct (Hn2 s2 e s2' V2 S2 E2 L2) as (P & V2'). unfold pi_par. cbn. rewrite P.
        split; [reflexivity|split; assumption].
      + unfold SyncI in Sy. destruct (lab1 e1), (lab2 e2); cbn in Sy, L; [discriminate L|destruct Sy..].
    - intros x p x' v (V1 & V2) St (E1 & E2) L.
      destruct St as [s1 s1' s2 e Al S1|s1 s2 s2' e Al S2|s1 s1' s2 s2' e1 e2 Sy S1 S2]; cbn in *; unfold pi_par; cbn.
      + destruct (lab1 e) as [w|] eqn:L1; [|discriminate L]. injection L as <-.
        unfold AloneI1 in Al. rewrite L1 in Al. destruct (Ho1 s1 e s1' w V1 S1 E1 L1) as (Sm & V1').
        split; [apply ParL; assumption|split; assumption].
      + destruct (lab2 e) as [w|] eqn:L2; [|discriminate L]. injection L as <-.
        unfold AloneI2 in Al. rewrite L2 in Al. destruct (Ho2 s2 e s2' w V2 S2 E2 L2) as (Sm & V2').
        split; [apply ParR; assumption|split; assumption].
      + unfold SyncI in Sy. destruct (lab1 e1) as [a|] eqn:L1; [|destruct Sy].
        destruct (lab2 e2) as [b|] eqn:L2; [|destruct Sy]. injection L as <-.
        destruct (Ho1 s1 e1 s1' a V1 S1 E1 L1) as (Sm1 & V1'). destruct (Ho2 s2 e2 s2' b V2 S2 E2 L2) as (Sm2 & V2').
        split; [apply ParS; assumption|split; assumption].
    - intros x p x' St (E1 & E2).
      destruct St as [s1 s1' s2 e Al S1|s1 s2 s2' e Al S2|s1 s1' s2 s2' e1 e2 Sy S1 S2]; cbn in *.
      + split; [exact (Hb1 s1 e s1' S1 E1)|exact E2].
      + split; [exact E1|exact (Hb2 s2 e s2' S2 E2)].
      + split; [exact (Hb1 s1 e1 s1' S1 E1)|exact (Hb2 s2 e2 s2' S2 E2)].
  Qed.
End EvPar.

(** ** Sufficient, not necessary

    [I] takes [a] and then offers [b] and [c]; [M] chooses between [b]
    and [c] when it takes [a].  Every trace of [I] is a trace of [M],
    but no [pi] maps [I]'s state after [a] to one model state that can
    do both. *)
Section NotNecessary.
  Inductive istep : nat -> nat -> nat -> Prop :=
  | IA : istep 0 0 1
  | IB : istep 1 1 2
  | IC : istep 1 2 3.

  Inductive mstep : nat -> nat -> nat -> Prop :=
  | MA1 : mstep 0 0 1
  | MA2 : mstep 0 0 2
  | MB : mstep 1 1 3
  | MC : mstep 2 2 4.

  Definition z0 (s : nat) : Prop := s = 0.

  Lemma ireach h s : HReach nat nat z0 istep h s ->
    (evs h = [] /\ s = 0) \/ (evs h = [0] /\ s = 1) \/ (evs h = [0; 1] /\ s = 2) \/ (evs h = [0; 2] /\ s = 3).
  Proof.
    induction 1 as [s Is|h s e s' _ IH St]; [left; split; [reflexivity|exact Is]|].
    destruct St; destruct IH as [(E & Es)|[(E & Es)|[(E & Es)|(E & Es)]]]; try discriminate Es; rewrite evs_app, E.
    - right; left; split; reflexivity.
    - right; right; left; split; reflexivity.
    - right; right; right; split; reflexivity.
  Qed.

  Lemma m_reach2 x y z : mstep 0 0 x -> mstep x y z -> HReach nat nat z0 mstep ([(0, 0, x)] ++ [(x, y, z)]) z.
  Proof.
    intros S1 S2. apply (HNext _ _ _ _ [(0, 0, x)] x y z); [|exact S2].
    apply (HNext _ _ _ _ [] 0 0 x); [apply HInit; reflexivity|exact S1].
  Qed.

  Theorem evidence_not_necessary :
    Conforms nat nat nat nat nat z0 istep (@Some nat) z0 mstep (@Some nat) /\
    forall (pi : nat -> nat) (Inv : nat -> Prop),
      ~ Evidence nat nat nat nat z0 istep (@Some nat) z0 mstep pi Inv (fun _ => True).
  Proof.
    split.
    - intros t (h & s & Hh & <-). destruct (ireach h s Hh) as [(E & _)|[(E & _)|[(E & _)|(E & _)]]]; rewrite E.
      + exists [], 0. split; [apply HInit; reflexivity|reflexivity].
      + exists [(0, 0, 1)], 1. split; [|reflexivity].
        apply (HNext _ _ _ _ [] 0 0 1); [apply HInit; reflexivity|constructor].
      + exists ([(0, 0, 1)] ++ [(1, 1, 3)]), 3. split; [apply m_reach2; constructor|reflexivity].
      + exists ([(0, 0, 2)] ++ [(2, 2, 4)]), 4. split; [apply m_reach2; constructor|reflexivity].
    - intros pi Inv [Hi _ Ho _]. unfold InitCorr, ObsStepSim in *.
      destruct (Hi 0 eq_refl) as (P0 & V0). unfold z0 in P0.
      destruct (Ho 0 0 1 0 V0 IA I eq_refl) as (S1 & V1). rewrite P0 in S1.
      destruct (Ho 1 1 2 1 V1 IB I eq_refl) as (S2 & _). destruct (Ho 1 2 3 2 V1 IC I eq_refl) as (S3 & _).
      assert (P1 : pi 1 = 1 \/ pi 1 = 2) by (inversion S1; auto).
      destruct P1 as [P1|P1]; rewrite P1 in S2, S3; [inversion S3|inversion S2].
  Qed.
End NotNecessary.
