(** Compose post-processing and sender obligations with the existing
    connection and relay relations. Body length alone is not a reuse test. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Grammar Spec Response H1Ser HFContext HFClientConn
  HFPersist HFH1Receive HFH1PersistenceReview HFH1CloseAudit HFProxy HFRenegotiate.
Import ListNotations.

Definition processed c s r marked closed :=
  after_response r marked (c_mode closed) /\
  (closed = s \/ KStep c s closed).
Theorem terminate c s r :
  old_transfer (rsp_version r) (rsp_fields r) ->
  processed c s r true (stop_client s).
Proof. intros _. split; [intros _;split;reflexivity|right; constructor]. Qed.
Theorem fault_blocks_reuse c s r marked closed t :
  old_transfer (rsp_version r) (rsp_fields r) ->
  processed c s r marked closed -> KRun c closed t ->
  marked = true /\ c_mode t = MClosed /\
  c_sent t = c_sent closed /\ c_out t = c_out closed.
Proof.
  intros O [H _] R. destruct (H O) as [M C].
  destruct (closed_ends _ _ _ C R) as (_ & A & B & _ & D). auto.
Qed.
Theorem no_persistence c s r marked closed t :
  rsp_version r = (1,0) -> field_values s_transfer_encoding (rsp_fields r) <> [] ->
  RspPersists false r ->
  processed c s r marked closed -> KRun c closed t -> c_mode t = MClosed.
Proof.
  intros V F _ P R. exact (proj1 (proj2 (fault_blocks_reuse _ _ _ _ _ _ (conj V F) P R))).
Qed.

Definition relayed lv px p pref q before r s pending :=
  FwdResp lv px (req_method q) r s /\ outcome p pref q before s pending.
Theorem required_downstream lv px p pref q before r s pending :
  relayed lv px p pref q before r s pending ->
  rsp_status s = 426 -> named (rsp_fields r) ->
  Own px (rsp_fields s) s_upgrade /\ present (rsp_fields s) /\ named (rsp_fields s).
Proof.
  intros [F O] S N. destruct (required_advertised _ _ _ _ _ _ O S) as [A [B _]].
  split; [exact (downstream_own _ _ _ _ _ F N A)|auto].
Qed.
Theorem cannot_strip lv px p pref q before r s pending :
  rsp_status s = 426 -> field_values s_upgrade (rsp_fields s) = [] ->
  ~relayed lv px p pref q before r s pending.
Proof.
  intros S E [_ O]. exact (proj1 (required_advertised _ _ _ _ _ _ O S) E).
Qed.

(** A framing decision need not be a control option. TE still must be
    announced and Upgrade remains subject to its own restrictions. *)
Theorem control_option px fs n :
  Own px fs n -> n <> s_transfer_encoding -> In n (conn_options fs).
Proof. intros [_ [I|[D _]]] N; tauto. Qed.
Theorem te_control px fs :
  Own px fs s_te_n -> In s_te_n (conn_options fs).
Proof. intros H. apply (control_option _ _ _ H). discriminate. Qed.

From FvHttp Require Import HFClientStream HFSend HFFlowEx HFDecode FwdSer HFDuplexEx.
Definition reframe px :=
  px_own px s_transfer_encoding = true /\
  px_gen px s_transfer_encoding = [s_chunked].
Theorem local_chunked px :
  reframe px -> Own px (snd post_head) s_transfer_encoding /\
  ~ In s_transfer_encoding (conn_options (snd post_head)).
Proof.
  intros [O G]. split; [split; [now rewrite G|right; auto]|].
  vm_compute. tauto.
Qed.
Theorem streamed px c u d :
  reframe px -> Chunks u d ->
  Own px (req_fields (example d)) s_transfer_encoding /\
  outgoing Should c true false (example d) (lines post ++ u) (chunk_enc hex [] []).
Proof.
  intros R C. split; [exact (proj1 (local_chunked _ R))|exact (proj1 (chunked_client c _ _ C))].
Qed.
