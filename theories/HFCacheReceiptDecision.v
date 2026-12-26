(** RFC 9111 §§4,4.3.2,4.3.4. Incoming request dates, the stored Date
    and the stored Last-Modified each have their own receipt instant.
    Selection is over the supplied full live snapshot, before any
    conditional result is chosen. Resolve the request target first. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache CacheMore
  HFContext HFConditional HFConditionalDate HFCacheRangeHeaders
  HFCacheValidate HFCacheValidateRequest HFCacheValidateDate HFCacheReceipt.
From FvHttp Require HFConditionalDateEx.
Import ListNotations.
Module R := HFCacheReceipt.
Module D := HFCacheValidateDate.

Definition timestamp c e := D.stamp (R.received e s_date) c (R.value e).
Definition rep_at c trusted e (fallback : bool) :=
  mkRep true (stored_etag (R.value e))
    (match R.date c s_last_modified e with
     | Some d => Some d
     | None => if fallback then Some (timestamp c e) else None end)
    (R.reliable c (fun _ => trusted) e).

Definition tests now c q :=
  mkConds None None (inm_field (req_fields q))
    (single_date now s_if_modified_since q) (range_field now q)
    (c_range (received_conditions c (req_fields q))).
Definition evaluate now c trusted e fallback q :=
  eval_pre (req_method q) (rep_at c trusted e fallback) (tests now c q).

Theorem single_instant t c trusted s fallback q :
  evaluate t c trusted (R.initial s t) fallback q =
  D.decision_at t c trusted s fallback q.
Proof. reflexivity. Qed.
Theorem weak_fallback c trusted e d :
  R.date c s_last_modified e = None ->
  if_range_true (rep_at c trusted e true) (inr d) = false.
Proof. intros H. unfold rep_at,R.reliable. rewrite H. reflexivity. Qed.
Theorem unchanged_lm p fs e sent t c trusted fallback d :
  field_values s_last_modified fs = [] ->
  R.date c s_last_modified e = Some d ->
  r_lm (rep_at c trusted (R.update p fs e sent t) fallback) = Some d.
Proof.
  intros F L. unfold rep_at. rewrite (R.retained_lm _ _ _ _ _ _ F),L. reflexivity.
Qed.

Definition fits r q e :=
  usable r (req_target q) (req_method q) (req_fields q) (R.value e).
Definition choice r q db rank (known : (stored -> nat) -> Prop)
    (why : Prop) chosen :=
  let valid e := valid_vary (R.value e) in
  let any_missing := exists e, In e db /\ missing (R.value e) in
  let date := timestamp (config r) in
  let prefer := any_missing -> (exists e, In e db /\ fits r q e /\ valid e) ->
    valid chosen /\ forall e, In e db -> fits r q e -> valid e -> date e <= date chosen in
  let rating e := score rank (R.value e) in
  In chosen db /\ fits r q chosen /\ (forall f, rank = Some f -> known f) /\
  (prefer \/ why) /\
  forall e, In e db -> fits r q e ->
    (any_missing /\ valid chosen /\ ~valid e /\ prefer) \/
    rating e < rating chosen \/ (rating chosen = rating e /\ date e <= date chosen).

Theorem latest r q db rank known why e other :
  choice r q db rank known why e -> In other db -> fits r q other ->
  valid_vary (R.value other) -> score rank (R.value e) = score rank (R.value other) ->
  timestamp (config r) other <= timestamp (config r) e.
Proof.
  intros (_&_&_&_&P) I F V E. destruct (P other I F) as [[_ [_ [N _]]]|[L|[_ D0]]].
  - contradiction.
  - lia.
  - exact D0.
Qed.

Definition result now c x q e trusted fallback skip :=
  if admitb x q then Some (if skip : bool then
    step5 (req_method q) (rep_at c trusted e fallback) (tests now c q)
    else evaluate now c trusted e fallback q) else None.
Record hit now lv x q r db rank known why e trusted fallback skip
    (date_reason skip_reason : Prop) answer : Prop := Hit {
  clock : civil_ok now = true;
  snapshot : Forall R.history db;
  selected : choice r q db rank known why e;
  context : x_role x = RCacheHit /\ x_uri x = req_target q /\ x_pre x = s_status (R.value e);
  representation : x_rep x = rep_at (config r) trusted e fallback;
  omit : skip = true -> Admit x q -> lv = Lax /\ skip_reason;
  use_date : Admit x q -> skip = false -> R.date (config r) s_last_modified e = None ->
    fallback = true \/ (lv <> Should /\ date_reason);
  conditional : answer = result now (config r) x q e trusted fallback skip
}.

Theorem applied now lv x q r db rank known why e trusted fallback skip dr sr answer :
  hit now lv x q r db rank known why e trusted fallback skip dr sr answer ->
  lv <> Lax -> Admit x q ->
  R.history e /\ answer = Some (evaluate now (config r) trusted e fallback q).
Proof.
  intros [_ H [I _] _ _ O _ ->] L A. split.
  - rewrite Forall_forall in H. exact (H e I).
  - unfold result. rewrite (proj2 (admitb_spec _ _) A).
    destruct skip; [exact (False_rect _ (L (proj1 (O eq_refl A))))|reflexivity].
Qed.
Theorem ignores_redirect now lv x q r db rank known why e trusted fallback skip dr sr answer :
  hit now lv x q r db rank known why e trusted fallback skip dr sr answer ->
  s_status (R.value e) = 301 -> answer = None.
Proof.
  intros [_ _ _ [_ [_ E]] _ _ _ ->] T. unfold result,admitb,pre_ok.
  rewrite E,T,andb_false_r. reflexivity.
Qed.

Module Ex := HFConditionalDateEx.
Definition cfg := mkCfg true true false false 2025 0 true false false None.
Definition late := mkCivil 2025 1 1 0 0 1.
Definition old_item := R.initial
  (mkSt [] s_GET [] 200 [(s_last_modified,Ex.obsolete)] 0 (to_seconds Ex.clock)) Ex.clock.

(** The same RFC 850 date text crosses the exact fifty-year boundary
    between two receipts. Its stored meaning must not move with the
    request's comparison clock. *)
Example boundary :
  R.date cfg s_last_modified old_item = Some (to_seconds Ex.past) /\
  D.modified late cfg (R.fields old_item) = Some (to_seconds Ex.future) /\
  to_seconds Ex.past < to_seconds Ex.future.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. apply Ex.stamp_increase. lia.
Qed.

Example retained p fs sent :
  field_values s_last_modified fs = [] ->
  r_lm (rep_at cfg false (R.update p fs old_item sent late) true) =
    Some (to_seconds Ex.past).
Proof. intros F. apply unchanged_lm; [exact F|exact (proj1 boundary)]. Qed.

Theorem validation_result r u m q db reply conf pol sent t pool hits changes e f :
  R.validation r u m q db reply conf pol sent t pool hits changes ->
  In (e,f) changes ->
  R.history f /\ (field_values s_last_modified (rfields reply) = [] ->
    R.date (config r) s_last_modified f = R.date (config r) s_last_modified e).
Proof.
  intros V I. split; [exact (proj1 (proj2 (R.preserved _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V I)))|].
  destruct V as (_&_&_&_&_&_&_&E). rewrite E in I.
  apply in_map_iff in I as (x&K&_). injection K as <- <-.
  apply R.retained_lm.
Qed.
