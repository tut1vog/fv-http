(** RFC 9110 §§5.2–5.3, 7.6.1, 13.2.1. Non-cache forwarding with
    list combination. Exact line equality is a sufficient special case.
    A hop-local option cannot discharge end-to-end condition forwarding. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec Conditional HFContext HFProcessing
  HFProxy HFFieldPolicySyntax HFRelayConflict.
Import ListNotations.

Definition tag_condition n := n = s_if_match \/ n = s_if_none_match.
Inductive grouping : list bytes -> list bytes -> Prop :=
| no_lines : grouping [] []
| grouped vs v rest result :
    JoinValues vs v -> grouping rest result ->
    grouping (vs ++ rest) (v :: result).

Definition preserved n before after :=
  after = before \/ (tag_condition n /\ grouping before after /\
    etag_list before <> None /\ etag_list after = etag_list before).

Definition conditions fs gs :=
  forall n, In n cond_names ->
    preserved n (field_values n fs) (field_values n gs) /\
    ~ In n (conn_options gs).

Lemma retains n vs out :
  preserved n vs out -> vs <> [] -> out <> [].
Proof.
  intros [->|[_ [G _]]] N; auto. intro E. subst out. inversion G; subst; congruence.
Qed.
Lemma not_transfer n : In n cond_names -> n <> s_transfer_encoding.
Proof. cbn. intros I. repeat (destruct I as [<-|I]; [discriminate|]). contradiction. Qed.

Theorem no_conflicting_option lv px fs gs n :
  conflict fs n -> HopOk lv px remade_req fs gs ->
  ~ conditions fs gs.
Proof.
  intros [C [O V]] [_ [R _]] P.
  destruct (P n C) as [K W].
  pose proof (retains _ _ _ K V) as N.
  destruct (R n O (ordinary_condition n C)) as [E|[_ [I|[E _]]]].
  - contradiction.
  - exact (W I).
  - exact (not_transfer n C E).
Qed.
Theorem exact_suffices x q q' :
  FwdKeeps x q q' ->
  (forall n, In n cond_names -> ~ In n (conn_options (req_fields q'))) ->
  conditions (req_fields q) (req_fields q').
Proof.
  intros [_ [H _]] N n I. split; [left; now apply H|auto].
Qed.
Example join_two_tags :
  preserved s_if_match [[x22;x61;x22];[x22;x62;x22]]
    [[x22;x61;x22;COMMA;x22;x62;x22]].
Proof.
  right. split; [left; reflexivity|]. split.
  - apply (grouped [[x22;x61;x22];[x22;x62;x22]] _ [] []).
    exact (MoreValues [x22;x61;x22] [[x22;x62;x22]] [] [x22;x62;x22]
      (MStarNil _) (SingleValue _)).
    constructor.
  - split; [discriminate|reflexivity].
Qed.
