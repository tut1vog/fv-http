(** * P3-IV-C (P3-155): Profile 3.0 pre-freeze baseline

    One entry for the candidate freeze of Profile 3.0.  It adds no new
    model; it collects the stage baselines and states, in one place, the
    implication matrix of the observation and refinement relations
    (P3-148) that the reports cite.

    - [P3Stages]: the conjunction of every stage baseline, P3-I to
      P3-IV-B ([p3_i_baseline] … [p3_chain_baseline], [p3_audit_baseline]).
    - [P3Matrix]: the machine-checked part of the relation matrix of
      [docs/p3-v17.md]:
      - on one observation domain (an [SP] over [option In] and
        [option Out]): [StepSim] ⇒ [SObsLe] ⇒ [OObsLe] ⇒ [VObsLe], and
        each arrow is strict ([sobsle_not_stepsim], [oobs_not_sobs],
        [vobs_loses_order]);
      - [SObsLeBy eq] is [SObsLe]; the refinement kinds
        [KStep] ⇒ [KTrace] ⇒ [KBy R] (reflexive [R]), the second strict
        ([by_not_trace]);
      - on the input-stream observation of P3-II-A: [PObsLe] ⇒ [ObsLe],
        strict ([obsLe_not_pobsLe]).
      Relations on different observation domains (the stream
      observation [Obs] and the step observation [SObs]) are not related
      here; the report marks them NOT_COMPARABLE.
    - [p3_prefreeze]: both hold.

    P3-FINAL freezes this entry through [P3Final]: the frozen texts are
    in [docs/p3-v3-frozen.txt], checked by [scripts/check-p3-freeze.py]
    (the P3-IV-C candidate list it replaces is removed).

    Model only.  No axiom. *)
From FvHttp Require Import P3Core.
From FvHttp Require P3Baseline P3Refine P3RefineH P3Inc P3Contract P3PContract P3Compose P3System P3Own P3Codec P3Joint
  P3Async P3Stream P3Resp P3ADec P3Ord P3PC P3Chain P3Audit.

Definition P3Stages : Prop :=
  (P3Baseline.P3Stateless /\ P3Baseline.P3Conservative /\ P3Baseline.P3Strict) /\
  (P3RefineH.P3Refinement /\ P3RefineH.P3RefineEmbed) /\
  P3Inc.P3IncBaseline /\ P3Contract.P3ContractBaseline /\
  (P3PContract.P3PrefixBaseline /\ P3Compose.P3ComposeBaseline) /\
  P3System.P3SystemBaseline /\ P3Own.P3OwnBaseline /\ P3Codec.P3CodecBaseline /\ P3Joint.P3JointBaseline /\
  P3Async.P3AsyncBaseline /\ P3Stream.P3StreamBaseline /\ P3Resp.P3RespBaseline /\ P3ADec.P3ADecBaseline /\
  P3Ord.P3OrdBaseline /\ P3PC.P3PCBaseline /\ P3Chain.P3ChainBaseline /\ P3Audit.P3AuditBaseline.

Theorem p3_stages : P3Stages.
Proof.
  exact (conj (conj P3Baseline.p3_stateless_baseline (conj P3Baseline.p3_conservative_baseline P3Baseline.p3_strict_baseline))
    (conj (conj P3RefineH.p3_refinement_baseline P3RefineH.p3_refine_embed_baseline)
    (conj P3Inc.p3_iib_baseline (conj P3Contract.p3_iic_baseline
    (conj (conj P3PContract.p3_prefix_baseline P3Compose.p3_compose_baseline)
    (conj P3System.p3_system_baseline (conj P3Own.p3_own_baseline (conj P3Codec.p3_codec_baseline (conj P3Joint.p3_joint_baseline
    (conj P3Async.p3_async_baseline (conj P3Stream.p3_stream_baseline (conj P3Resp.p3_resp_baseline (conj P3ADec.p3_adec_baseline
    (conj P3Ord.p3_ord_baseline (conj P3PC.p3_pc_baseline (conj P3Chain.p3_chain_baseline P3Audit.p3_audit_baseline)))))))))))))))).
Qed.

Definition P3Matrix : Prop :=
  (* step observation: the chain and its strictness *)
  (forall I O (P Q : @SP I O) Rel, P3Compose.StepSim P Q Rel -> P3Compose.SObsLe P Q) /\
  (forall In Out (P Q : @SP (option In) (option Out)), P3Compose.SObsLe P Q -> P3Ord.OObsLe P Q) /\
  (forall In Out (P Q : @SP (option In) (option Out)), P3Ord.OObsLe P Q -> P3ADec.VObsLe P Q) /\
  (P3Compose.SObsLe P3Audit.late3 P3Audit.early3 /\ forall Rel, ~ P3Compose.StepSim P3Audit.late3 P3Audit.early3 Rel) /\
  (P3Ord.OObsLe P3Ord.idle P3Ord.mute /\ ~ P3Compose.SObsLe P3Ord.idle P3Ord.mute) /\
  (P3ADec.VObsLe (P3Ord.scr P3Ord.sP) (P3Ord.scr P3Ord.sQ) /\ ~ P3Ord.OObsLe (P3Ord.scr P3Ord.sP) (P3Ord.scr P3Ord.sQ)) /\
  (* relaxed inclusion and the refinement kinds *)
  (forall I O (P Q : @SP I O), P3Compose.SObsLeBy eq P Q <-> P3Compose.SObsLe P Q) /\
  (forall I O (P Q : @SP I O), P3System.Refines P3System.KStep P Q -> P3System.Refines P3System.KTrace P Q) /\
  (forall I O (R : O -> O -> Prop) (P Q : @SP I O), (forall o, R o o) ->
     P3System.Refines P3System.KTrace P Q -> P3System.Refines (P3System.KBy R) P Q) /\
  (P3System.Refines (P3System.KBy (fun _ _ => True)) (P3Compose.emit 0) (P3Compose.emit 1) /\
   ~ P3System.Refines P3System.KTrace (P3Compose.emit 0) (P3Compose.emit 1)) /\
  (* input-stream observation (P3-II-A) *)
  (forall In Out (cont : Out -> option In) (P Q : @SP In Out), P3Refine.PObsLe cont P Q -> P3Refine.ObsLe cont P Q) /\
  (P3Refine.ObsLe P3Refine.go (P3Refine.says true) (P3Refine.says false) /\
   ~ P3Refine.PObsLe P3Refine.go (P3Refine.says true) (P3Refine.says false)).

Theorem p3_matrix : P3Matrix.
Proof.
  split; [intros I O P Q Rel; exact (P3Compose.stepsim_sobs P Q Rel)|].
  split; [intros In Out P Q; exact (P3Ord.sobs_oobs P Q)|].
  split; [intros In Out P Q; exact (P3Ord.oobsle_vobsle P Q)|].
  split; [exact P3Audit.sobsle_not_stepsim|].
  split; [exact P3Ord.oobs_not_sobs|].
  split; [destruct P3Ord.vobs_loses_order as (A & B & _); exact (conj A B)|].
  split; [intros I O P Q; exact (P3Audit.sobsLeBy_eq_iff P Q)|].
  split; [intros I O P Q; exact (P3System.step_trace P Q)|].
  split; [intros I O R P Q; exact (P3System.trace_by R P Q)|].
  split; [exact P3System.by_not_trace|].
  split; [intros In Out cont P Q; exact (P3Refine.pobsLe_obsLe cont P Q)|].
  destruct P3Refine.obsLe_not_pobsLe as (A & _ & _ & B). exact (conj A B).
Qed.

Definition P3PreFreeze : Prop := P3Stages /\ P3Matrix.

Theorem p3_prefreeze : P3PreFreeze.
Proof. exact (conj p3_stages p3_matrix). Qed.
