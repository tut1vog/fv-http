(** * EA2: property-preserving refinement

    [ImplEA.impl_secure] concludes [IntSafe] of a model state related to
    the implementation state, not anything about the implementation state
    itself: coverage alone does not say that the relation keeps what the
    safety property is about.  This file closes that gap.

    - EA2-02 [degenerate_fsim], [degenerate_intsafe],
      [degenerate_covered_raw], [degenerate_impl_secure]: the relation
      that sends every implementation state to [rinit] is a forward
      simulation (with zero model steps) for any implementation, covers
      every reachable [ImplRaw] state, and [IntSafe rinit] holds vacuously
      (no upstream connection).  So [impl_secure] holds for it, about
      nothing.  [degenerate_not_preserving]: that relation does not keep
      the implementation's observation; one client send already tells
      them apart.
    - EA2-03 [RObs]: the safety observation of one client connection and
      one upstream connection, as plain data: the client's bytes, the
      requests nginx accepted, the bytes nginx wrote upstream, the back
      end's reader state.  [SafeObs] is the safety property on it: the
      back end's record is the unique one, it is SD-safe (K3 as
      [SmugglingFree], K5, K1), and message [j] is the [j]-th request
      nginx accepted, cut from the client's own bytes, read by the back
      end as an image of what nginx wrote for it, and exactly those bytes.
    - EA2-04 [oi], [om]: the observation of an [ImplRaw] state and of a
      pool state, defined separately (client 0, upstream connection 0).
    - EA2-05 [ObsPreserved], [SafetyReflected]: the relation keeps the
      observation on reachable related states (or, weaker, model safety
      of the observation implies implementation safety of it).
    - EA2-06 [transfer], [ea2_transfer]: step coverage, observation
      preservation, model security and the transfer of the deployment
      assumptions give [ImplSecure]: every reachable implementation state
      in its deployment has a safe observation.  The conclusion is about
      the implementation state.
    - EA2-07 [pi_rr], [rr_obs_sufficient]: on states of the
      request/response model, the projection to what the components
      [IntSafe] reads (client bytes and commits, the forwarding record,
      each upstream connection's bytes and back-end state, the responses
      handed out, the back end's answers) suffices for [IntSafe]; leases,
      buffers, positions and marks do not matter.
    - EA2-08 [raw_stepcov], [emb_obs], [raw_model_secure],
      [raw_deploy_transfer], [raw_impl_secure]: the instance with
      implementation [ImplRaw] and model the pool. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompRefine CompTrace ReqFwd ReqFwdSp
  InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDExecution SDCorrespondence SDCarrier SDH1 SDMsg SDContract SDSyntax SDControls SDSpec SDCausal.
From FvNgxBridge Require ImplDecide ImplTarget ImplConn ImplScope ImplTiles ImplRaw ImplPool ImplRR ImplSD ImplEA.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR FvNgxBridge.ImplSD FvNgxBridge.ImplEA.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module S := FvNgxBridge.ImplScope.
Module T := FvNgxBridge.ImplTarget.
Module R := FvNgxBridge.ImplRaw.

(** ** EA2-03, EA2-05, EA2-06: observation-preserving transfer *)

Section Transfer.
  (** An implementation [I], a model [M], a type of observations [O]; the
      reachable states of each, a relation, an observation of each side,
      the safety property on observations, the deployment assumptions on
      each side. *)
  Variables (Im M O : Type) (IReach : Im -> Prop) (MReach : M -> Prop) (Rel : Im -> M -> Prop).
  Variables (oi : Im -> O) (om : M -> O) (SafeO : O -> Prop) (DepI : Im -> Prop) (DepM : M -> Prop).

  Definition Covered : Prop := forall x, IReach x -> exists s, MReach s /\ Rel x s.

  (** EA2-05: the relation keeps the observation. *)
  Definition ObsPreserved : Prop := forall x s, IReach x -> MReach s -> Rel x s -> oi x = om s.

  (** EA2-05, weaker: the relation reflects safety of the observation. *)
  Definition SafetyReflected : Prop :=
    forall x s, IReach x -> MReach s -> Rel x s -> SafeO (om s) -> SafeO (oi x).

  Definition ModelSecure : Prop := forall s, MReach s -> DepM s -> SafeO (om s).

  (** The deployment of the implementation is a deployment of the model
      on related states. *)
  Definition DeployTransfer : Prop := forall x s, IReach x -> MReach s -> Rel x s -> DepI x -> DepM s.

  (** The goal: a property of the implementation's own states. *)
  Definition ImplSecure : Prop := forall x, IReach x -> DepI x -> SafeO (oi x).

  Lemma obs_reflects : ObsPreserved -> SafetyReflected.
  Proof. intros H x s Rx Rs E Sf. rewrite (H x s Rx Rs E). exact Sf. Qed.

  Theorem transfer_reflect : Covered -> SafetyReflected -> ModelSecure -> DeployTransfer -> ImplSecure.
  Proof.
    intros Cv Rf Ms Dt x Rx Dx. destruct (Cv x Rx) as (s & Rs & E).
    exact (Rf x s Rx Rs E (Ms s Rs (Dt x s Rx Rs E Dx))).
  Qed.

  Theorem transfer : Covered -> ObsPreserved -> ModelSecure -> DeployTransfer -> ImplSecure.
  Proof. intros Cv Op. exact (transfer_reflect Cv (obs_reflects Op)). Qed.
End Transfer.

(** Step coverage, for an implementation given by an initial state and a
    step relation.  (EA3-01: this was called [FwdSim]; it does not say
    that the new model state is reached from the old one, and it is
    equivalent to [Covered], [stepcov_iff_covered].  The forward
    simulation with model steps is [ImplEA3.FSimStd].) *)
Section StepCov.
  Variables (Im M O : Type) (MReach : M -> Prop) (Rel : Im -> M -> Prop).
  Variables (oi : Im -> O) (om : M -> O) (SafeO : O -> Prop) (DepI : Im -> Prop) (DepM : M -> Prop).
  Variables (init : Im) (step : Im -> Im -> Prop).

  Inductive IR : Im -> Prop :=
  | IR0 : IR init
  | IR1 x x' : IR x -> step x x' -> IR x'.

  (** One implementation step from a related pair is matched by some
      reachable related model state, not necessarily one reached from the
      current model state. *)
  Definition StepCoverage : Prop :=
    (exists s0, MReach s0 /\ Rel init s0) /\
    forall x x' s, IR x -> MReach s -> Rel x s -> step x x' -> exists s', MReach s' /\ Rel x' s'.

  Theorem stepcov_covered : StepCoverage -> Covered Im M IR MReach Rel.
  Proof.
    intros [(s0 & R0 & E0) H1]. induction 1 as [|x x' Rx IH St].
    - exists s0. split; assumption.
    - destruct IH as (s & Rs & E). exact (H1 x x' s Rx Rs E St).
  Qed.

  (** EA3-01: the converse; the current model state is never used. *)
  Theorem covered_stepcov : Covered Im M IR MReach Rel -> StepCoverage.
  Proof.
    intros Cv. split; [exact (Cv init IR0)|].
    intros x x' s Rx _ _ St. exact (Cv x' (IR1 x x' Rx St)).
  Qed.

  Theorem stepcov_iff_covered : StepCoverage <-> Covered Im M IR MReach Rel.
  Proof. split; [exact stepcov_covered|exact covered_stepcov]. Qed.

  (** EA2-06: StepCoverage /\ ObservationPreservation /\ ModelSecure
      /\ DeploymentAssumptions ==> ImplementationSecure. *)
  Theorem ea2_transfer :
    StepCoverage -> ObsPreserved Im M O IR MReach Rel oi om -> ModelSecure M O MReach om SafeO DepM ->
    DeployTransfer Im M IR MReach Rel DepI DepM -> ImplSecure Im O IR oi SafeO DepI.
  Proof. intros Fs. exact (transfer Im M O IR MReach Rel oi om SafeO DepI DepM (stepcov_covered Fs)). Qed.
End StepCov.

(** [ImplEA.FSim] is an instance. *)
Lemma fsim_stepcov early hostv part mr2 xr Sig init step Rel :
  FSim early hostv part mr2 xr Sig init step Rel ->
  StepCoverage Sig rrs (RRReach early hostv part mr2 xr) Rel init step.
Proof.
  intros [H0 H1]. split; [exists rinit; split; [apply RR0|exact H0]|].
  intros x x' s Rx Rs E St.
  assert (Tx : TReach Sig init step x).
  { clear -Rx. induction Rx as [|y y' _ IH Sy]; [exact (T0 Sig init step)|exact (T1 Sig init step y y' IH Sy)]. }
  destruct (H1 x x' s Tx Rs E St) as (s' & S' & E'). exists s'. split; [exact (rrstar_reach _ _ _ _ _ _ _ Rs S')|exact E'].
Qed.

(** ** EA2-03, EA2-04: the observation, on each side *)

Record RObs := RO { o_wire : bytes; o_reqs : list D.creq; o_out : list Z;
                    o_dlv : nat; o_got : list request; o_pos : nat; o_bclosed : bool }.

Section Obs.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).
  Abbreviation mr := (spec_full_mr prof).

  (** What nginx should have written for the accepted requests. *)
  Definition ows (o : RObs) : list qwrite := map (fun q => I.fw hostv part (T.fwq q)) (o_reqs o).

  (** The back end, reading those writes. *)
  Definition obeta (o : RObs) : CompTrace.st byte qwrite request :=
    St byte qwrite request (ows o) [] false (o_dlv o) (o_got o) (o_pos o) (o_bclosed o).

  Definition ORec (o : RObs) (es : list nat) : Prop := RunRec byte qwrite request qw_bytes_sp qw_ok mr (obeta o) es.

  (** EA2-03: the safety property of an observation. *)
  Definition SafeObs (o : RObs) : Prop :=
    exists es, ORec o es /\ (forall es', ORec o es' -> es' = es) /\
      SDSafe (ends byte qwrite qw_bytes_sp (ows o)) es es /\
      forall j, j < length es -> exists q a,
        nth_error (o_reqs o) j = Some q /\ R.FromWire early (o_wire o) q /\
        nth_error (o_got o) j = Some a /\ req_sim a (qw_full (I.fw hostv part (T.fwq q))) /\
        firstn (nth j es 0 - prev es j) (skipn (prev es j) (D.bs (o_out o))) =
          qw_bytes_sp (I.fw hostv part (T.fwq q)).
End Obs.

(** EA2-04: the implementation's observation, read off an [ImplRaw]
    state. *)
Definition oi (c : R.rst) : RObs :=
  RO (R.r_wire (R.rkk c)) (I.n_reqs (R.rn c)) (I.n_out (R.rn c))
     (I.u_dlv (R.ru c)) (I.u_got (R.ru c)) (I.u_pos (R.ru c)) (I.u_bclosed (R.ru c)).

(** EA2-04: the model's observation, read off client 0 and upstream
    connection 0 of a pool state. *)
Definition om (p : pst) : RObs :=
  let y := p_up p 0 in
  RO (cwire (p_cl p 0)) (map snd (u_fq y)) (u_out y)
     (I.u_dlv (u_be y)) (I.u_got (u_be y)) (I.u_pos (u_be y)) (I.u_bclosed (u_be y)).

(** The implementation's deployment: the wire is shorter than 10^64 bytes
    and every accepted request is in [RawScope]. *)
Definition DepI (c : R.rst) : Prop :=
  (Z.of_nat (length (R.r_wire (R.rkk c))) < 10 ^ 64)%Z /\
  (forall r, In r (I.n_reqs (R.rn c)) -> R.RawScope r = true).

(** The model's deployment for this observation: one client, a connection,
    and the pool's [Bound] and [Scope]. *)
Definition DepM (p : pst) : Prop := p_nc p = 1 /\ 0 < p_nu p /\ Bound p /\ Scope p.

(** ** EA2-02: coverage without observation preservation proves nothing *)

Theorem degenerate_fsim early hostv part mr2 xr Sig init step :
  FSim early hostv part mr2 xr Sig init step (fun _ s => s = rinit).
Proof.
  split; [reflexivity|]. intros x x' s _ _ -> _. exists rinit. split; [apply RS0|reflexivity].
Qed.

Theorem degenerate_intsafe early hostv part prof : IntSafe early hostv part prof rinit.
Proof. intros u Hu. cbn in Hu. lia. Qed.

Theorem degenerate_covered_raw early hostv part prof xr :
  CoveredRR early hostv part prof xr R.rst (R.RReach early hostv (spec_full_mr prof)) (fun _ s => s = rinit).
Proof. intros x _. exists rinit. split; [apply RR0|reflexivity]. Qed.

(** [impl_secure], applied to the degenerate relation: every reachable
    [ImplRaw] state "inherits" [IntSafe], from [rinit]. *)
Theorem degenerate_impl_secure early hostv part prof rp xr c :
  Deploy hostv part rp xr -> R.RReach early hostv (spec_full_mr prof) c ->
  exists s, s = rinit /\ RRReach early hostv part (spec_full_mr prof) xr s /\ IntSafe early hostv part prof s.
Proof.
  intros Dp Rc. apply (impl_secure early hostv part prof rp xr R.rst _ (fun _ s => s = rinit) c Dp
                         (degenerate_covered_raw early hostv part prof xr) Rc).
  intros s ->. split; [intros i Hi|intros i q Hi]; cbn in Hi; lia.
Qed.

(** ... but it does not keep the observation: after one send the
    implementation's client bytes are not those of the related model
    state. *)
Theorem degenerate_not_preserving early hostv part prof xr :
  ~ ObsPreserved R.rst rrs RObs (R.RReach early hostv (spec_full_mr prof))
      (RRReach early hostv part (spec_full_mr prof) xr) (fun _ s => s = rinit) oi (fun s => om (r_p s)).
Proof.
  intros H.
  set (c1 := R.RS (R.RK ([] ++ [x41]) false 0) (I.Nn [] 0 [] false [] []) (I.U 0 [] 0 false)).
  assert (R1 : R.RReach early hostv (spec_full_mr prof) c1).
  { eapply R.RRStep; [apply R.RRInit|]. exact (R.RSend early hostv (spec_full_mr prof) [] 0 _ _ [x41]). }
  pose proof (f_equal o_wire (H c1 rinit R1 (RR0 _ _ _ _ _) eq_refl)) as E. cbn in E. discriminate E.
Qed.

(** ** EA2-07: sufficiency on executions of the request/response model *)

(** What [IntSafe] reads of a state. *)
Record RRObs := RRO {
  q_nc : nat; q_wire : nat -> bytes; q_reqs : nat -> list D.creq;
  q_nu : nat; q_fq : nat -> list (nat * D.creq); q_out : nat -> list Z; q_be : nat -> I.ust;
  q_log : list (nat * nat * D.creq); q_ev : list ev;
  q_in : nat -> bytes; q_ans : nat -> list (list response); q_bad : nat -> bool }.

Definition pi_rr (s : rrs) : RRObs :=
  RRO (p_nc (r_p s)) (fun i => cwire (p_cl (r_p s) i)) (fun i => c_reqs (p_cl (r_p s) i))
      (p_nu (r_p s)) (fun u => u_fq (p_up (r_p s) u)) (fun u => u_out (p_up (r_p s) u)) (fun u => u_be (p_up (r_p s) u))
      (p_log (r_p s)) (r_ev s)
      (fun u => r_in (r_u s u)) (fun u => r_ans (r_u s u)) (fun u => r_bad (r_u s u)).

(** A canonical state with a given observation: empty buffers, idle
    leases, nothing read, no marks. *)
Definition canon (o : RRObs) : rrs :=
  ImplRR.RR (PS (q_nc o) (fun i => CC (R.RK (q_wire o i) false 0) [] 0 (q_reqs o i) false)
                (q_nu o) (fun u => CU (q_fq o u) (q_out o u) (q_be o u) LIdle) (q_log o))
            (fun u => RU (q_in o u) 0 [] false false (q_ans o u) [] (q_bad o u)) (q_ev o) [].

Lemma int_safe_canon early hostv part prof s :
  IntSafe early hostv part prof s <-> IntSafe early hostv part prof (canon (pi_rr s)).
Proof. split; intros H; exact H. Qed.

(** EA2-07: [pi_rr] suffices for [IntSafe] on any states, reachable or
    not.  The SD offsets alone do not ([ImplEA.off_not_sufficient_owner],
    [ImplEA.off_not_sufficient_k4]). *)
Theorem rr_obs_sufficient early hostv part prof : Sufficient pi_rr (IntSafe early hostv part prof).
Proof.
  intros x y E. rewrite (int_safe_canon early hostv part prof x), (int_safe_canon early hostv part prof y), E.
  reflexivity.
Qed.

(** ** EA2-08: [ImplRaw], refined by the pool *)

Section Raw.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).
  Hypothesis Hc : S.HostCfg hostv.
  Hypothesis Hp : forall b, concat (part b) = b.
  Abbreviation mr := (spec_full_mr prof).

  Lemma raw_ir c : R.RReach early hostv mr c -> IR R.rst R.rinit (R.RStep early hostv mr) c.
  Proof. induction 1 as [|c c' _ IH St]; [apply IR0|exact (IR1 _ _ _ _ _ IH St)]. Qed.

  Lemma ir_raw c : IR R.rst R.rinit (R.RStep early hostv mr) c -> R.RReach early hostv mr c.
  Proof. induction 1 as [|c c' _ IH St]; [apply R.RRInit|exact (R.RRStep _ _ _ _ _ IH St)]. Qed.

  (** EA2-08: [Emb] gives step coverage from [ImplRaw] to the pool (the forward
      simulation with pool steps is [ImplEA3.raw_fsim_std]). *)
  Theorem raw_stepcov : StepCoverage R.rst pst (PReach early hostv mr) Emb R.rinit (R.RStep early hostv mr).
  Proof.
    split; [exact (emb_init early hostv mr)|].
    intros c c' p _ Rp E St. exact (raw_step_emb early hostv mr c c' p St Rp E).
  Qed.

  (** EA2-05: [Emb] keeps the observation (on all states). *)
  Lemma emb_obs c p : Emb c p -> oi c = om p.
  Proof. intros (Nc & Nu & E1 & fq & E2 & Ef). unfold oi, om, cwire. rewrite E1, E2. cbn. rewrite Ef. reflexivity. Qed.

  Theorem raw_obs_preserved :
    ObsPreserved R.rst pst RObs (IR R.rst R.rinit (R.RStep early hostv mr)) (PReach early hostv mr) Emb oi om.
  Proof. intros c p _ _ E. exact (emb_obs c p E). Qed.

  Lemma om_ows p : ows hostv part (om p) = up_ws hostv part p 0.
  Proof. unfold ows, om, up_ws, wr. cbn [o_reqs]. rewrite map_map. reflexivity. Qed.

  Lemma om_beta p : obeta hostv part (om p) = betau hostv part (p_up p 0).
  Proof. unfold obeta. rewrite om_ows. reflexivity. Qed.

  (** The model is secure for the observation: from [pool_req_safe]. *)
  Theorem raw_model_secure : ModelSecure pst RObs (PReach early hostv mr) om (SafeObs early hostv part prof) DepM.
  Proof.
    intros p Rp (Nc & Nu & Bd & Sc).
    destruct (pool_req_safe early hostv part prof Hc Hp p 0 Rp Bd Sc Nu) as (es & Hr & Un & Sf & Src).
    pose proof (proj2 (proj2 (pool_log early hostv mr p Rp)) 0 Nu) as Lg.
    exists es. split; [unfold ORec; rewrite om_beta; exact Hr|].
    split; [intros es' H'; apply Un; unfold ORec in H'; rewrite om_beta in H'; exact H'|].
    split; [rewrite om_ows; exact Sf|].
    intros j Lj. destruct (Src j Lj) as (i & q & a & El & Hi & Hq & Fw & Ea & Sa & Sl).
    assert (i = 0) by lia. subst i.
    exists q, a. split.
    { cbn [om o_reqs]. rewrite <- Lg, map_map, nth_error_map, El. reflexivity. }
    split; [exact Fw|]. split; [exact Ea|]. split; [exact Sa|exact Sl].
  Qed.

  (** The deployment of [ImplRaw] is a deployment of the pool. *)
  Theorem raw_deploy_transfer :
    DeployTransfer R.rst pst (IR R.rst R.rinit (R.RStep early hostv mr)) (PReach early hostv mr) Emb DepI DepM.
  Proof.
    intros c p _ _ (Nc & Nu & E1 & _) (Hb & Hs).
    split; [exact Nc|]. split; [lia|]. split.
    - intros i Hi. rewrite Nc in Hi. assert (i = 0) by lia. subst i. unfold cwire. rewrite E1. exact Hb.
    - intros i q Hi Hq. rewrite Nc in Hi. assert (i = 0) by lia. subst i. rewrite E1 in Hq. exact (Hs q Hq).
  Qed.

  (** EA2-08: every reachable [ImplRaw] state in its deployment is safe,
      as a statement about that state's own observation. *)
  Theorem raw_impl_secure c : R.RReach early hostv mr c -> DepI c -> SafeObs early hostv part prof (oi c).
  Proof.
    intros Rc Dc.
    exact (ea2_transfer R.rst pst RObs (PReach early hostv mr) Emb oi om (SafeObs early hostv part prof) DepI DepM
             R.rinit (R.RStep early hostv mr) raw_stepcov raw_obs_preserved raw_model_secure raw_deploy_transfer
             c (raw_ir c Rc) Dc).
  Qed.
End Raw.
