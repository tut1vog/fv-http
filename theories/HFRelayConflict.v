(** RFC 9110 §§6.6.1, 7.6.1 and 13.2.1. A non-cache relay has to
    satisfy both rules on the same message. Clearing an incoming hop
    option cannot silently turn a conditional update into an unconditional
    one. This does not select a particular local failure response. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache HFContext HFProcessing HFProxy.
From FvHttp Require HFFieldPolicyDate HFFieldPolicyRoute.
Import ListNotations.

Definition conflict fs n :=
  In n cond_names /\ In n (conn_options fs) /\ field_values n fs <> [].

Definition relay x lv px q q' :=
  HopOk lv px remade_req (req_fields q) (req_fields q') /\
  FwdKeeps x q q'.

Lemma ordinary_condition n : In n cond_names -> ~ In n remade_req.
Proof.
  cbn. intros I. repeat (destruct I as [<-|I];
    [intros J; repeat (destruct J as [J|J]; [discriminate|]); exact J|]).
  exact (False_rect _ I).
Qed.

Theorem removed_first fs ts h t n :
  conflict fs n -> HFFieldPolicyRoute.Removed fs ts h t ->
  field_values n h = [] /\ field_values n t = [].
Proof.
  intros [_ [N _]] R. eapply HFFieldPolicyRoute.both_sections; eauto.
  right. exact N.
Qed.

Theorem requires_own x lv px q q' n :
  conflict (req_fields q) n -> relay x lv px q q' ->
  px_own px n = true /\ px_gen px n = field_values n (req_fields q).
Proof.
  intros [C [N V]] [[A [H _]] [_ [K _]]].
  specialize (K n C). destruct (H n N (ordinary_condition n C)) as [E|O].
  - congruence.
  - split; [eapply own_enabled; eauto|]. destruct O as [E _]. congruence.
Qed.

Theorem no_silent_drop x lv px q n :
  conflict (req_fields q) n -> px_own px n = false ->
  ~ exists q', relay x lv px q q'.
Proof.
  intros C F [q' H]. destruct (requires_own x lv px q q' n C H). congruence.
Qed.

Theorem unblocked x lv px q q' :
  FwdReq lv px q q' ->
  (forall n, In n (s_range :: cond_names) ->
    px_blocks px n = false /\ ~ In n (conn_options (req_fields q))) ->
  relay x lv px q q'.
Proof.
  intros F K. split; [exact (fq_hop _ _ _ _ F)|eapply fwd_keeps_conditions; eauto].
Qed.

(** Missing Date is handled at receipt. Subsequent hop edits may
    change the field section while retaining that Date value. *)
Definition dated t recorded received prepared sent :=
  HFFieldPolicyDate.MissingDate t false true recorded received prepared /\
  field_values s_date sent = field_values s_date prepared.

Theorem receipt_date t recorded fs mid out :
  dated t recorded fs mid out ->
  recorded = Some t /\ field_values s_date out = [Origin.imf_render t].
Proof.
  intros [M E]. destruct (HFFieldPolicyDate.recorded_on_relay _ _ _ _ _ M) as [R H].
  split; [exact R|]. rewrite E,H,Cache.field_values_app,(proj1 M). reflexivity.
Qed.
