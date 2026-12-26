(** RFC 9111 §§4,4.2,5.1. Direct reuse with the standard UTC reader
    for each stored field's own receipt. No validation shortcut. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Grammar Spec Server Conditional Cache CacheMore
  HFContext HFMethod HFCacheAge HFCacheAgeFresh HFCacheAgeServe
  HFCacheRangeInvalidation HFCacheValidate HFCacheValidateUpdate
  HFCachePolicy HFCachePolicyStore HFCachePolicyUse.
From FvHttp Require HFCacheReceipt HFCacheReceiptDecision.
Import ListNotations.
Module R := HFCacheReceipt.
Module D := HFCacheReceiptDecision.

Inductive duration_at p c e (can_estimate : Prop) : lifetime_result -> Prop :=
| Exact n : R.lifetime p c e = Some n -> duration_at p c e can_estimate (Given n)
| Estimate n : R.lifetime p c e = None -> can_estimate ->
    duration_at p c e can_estimate (Estimated (cap (arithmetic p) n))
| Unset : R.lifetime p c e = None -> duration_at p c e can_estimate NotAssigned.

Theorem priority_at p c e ok life n :
  R.lifetime p c e = Some n -> duration_at p c e ok life -> life = Given n.
Proof. intros E L. destruct L; congruence. Qed.
Theorem common_clock p c e ok life :
  R.same_reading p c e s_date -> R.same_reading p c e s_expires ->
  duration_at p c e ok life ->
  determine p (R.fields e) (N.of_nat (s_resp_time (R.value e))) ok life.
Proof.
  intros A B L. pose proof (R.same_lifetime _ _ _ A B).
  destruct L; [constructor|apply heuristic_lifetime|apply no_estimate]; congruence.
Qed.

Definition reuse ctx p c q e instant model pref v life out :=
  let st := R.value e in
  let t := R.series c e instant in
  let a := current (arithmetic p) model t v in
  R.history e /\ other ctx /\ shared p = k_shared c /\ ordered t /\
  interpretation (arithmetic p) (R.latest e) (list_reason ctx) (invalid_reason ctx) v /\
  cap (arithmetic p) v = v /\
  duration_at p c e (eligible c st (extra_heuristic ctx)) life /\
  k_clock c = true /\ condition standard ctx (arithmetic p) c q st out life a /\
  preferred (arithmetic p) pref q a life /\ field_values s_age out = [wire a].

Theorem same_clock_direct ctx p c q e instant model pref v life out :
  field_values s_age (R.latest e) = field_values s_age (R.fields e) ->
  dated ctx c (R.value e) -> calendar_read p = date_reader ctx (zone ctx) ->
  R.same_reading p c e s_date -> R.same_reading p c e s_expires ->
  reuse ctx p c q e instant model pref v life out ->
  direct standard ctx p c q (R.value e) instant model pref v life out.
Proof.
  intros Age D0 C A B H. unfold reuse in H. rewrite (R.same_series p c e instant A) in H.
  destruct H as (_&O&S&T&I&K&L&F). unfold direct. cbn zeta.
  unfold interpretation in I. rewrite Age in I.
  split; [exact O|]. split; [exact S|]. split; [exact D0|]. split; [exact C|].
  split; [exact T|]. split; [exact I|]. split; [exact K|]. split; [|exact F].
  exact (common_clock _ _ _ _ _ A B L).
Qed.

Definition direct_slot r q obs s e out :=
  value s = R.value e /\ coherent s /\ invalid s = false /\
  key_matches standard r (req_target q) (req_method q) (req_fields q) (value s) /\
  all_no_cache (config r) (s_resp (value s)) out /\
  exists v life, reuse (evidence obs) (freshness_policy obs) (config r)
    (req_fields q) e (at_time obs) (age_model obs) (wishes obs) v life out.

Theorem clock_and_age r q obs s e out :
  direct_slot r q obs s e out ->
  k_clock (config r) = true /\ exists a, field_values s_age out = [wire a].
Proof.
  intros (_&_&_&_&_&v&life&_&_&_&_&_&_&_&T&_&_&A). split; [exact T|eauto].
Qed.
Theorem requires_validation r q obs s e out :
  invalid s = true \/ In (mkDir d_no_cache None) (cc (s_resp (value s))) ->
  ~ direct_slot r q obs s e out.
Proof.
  intros [I|N] (_&_&K&_&A&_); [congruence|].
  destruct (A None N) as [v [E _]]. discriminate.
Qed.

Definition served now lv x q r db rank known why e trusted fallback skip dr sr answer obs s out :=
  D.hit now lv x q r db rank known why e trusted fallback skip dr sr answer /\
  direct_slot r q obs s e out /\ (N.of_nat (to_seconds now) <= at_time obs)%N.

Theorem binding now lv x q r db rank known why e trusted fallback skip dr sr answer obs s out :
  served now lv x q r db rank known why e trusted fallback skip dr sr answer obs s out ->
  In e db /\ value s = R.value e /\ invalid s = false /\
  (lv <> Lax -> HFConditional.Admit x q ->
    answer = Some (D.evaluate now (config r) trusted e fallback q)).
Proof.
  intros [H [[E [_ [V _]]] _]]. pose proof H as H'.
  destruct H' as [_ _ [I _] _ _ _ _ _]. split; [exact I|].
  split; [exact E|]. split; [exact V|]. intros L A.
  exact (proj2 (D.applied _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H L A)).
Qed.

(** RFC 9111 §4.2.3. The validation response supplies age_value,
    even when a previous Age survives the stored header merge. *)
Theorem absent_after_update ctx p c q policy fs old sent t instant model pref v life out :
  field_values s_age fs = [] ->
  reuse ctx p c q (R.update policy fs old sent t) instant model pref v life out ->
  v = 0%N.
Proof.
  intros A (_&_&_&_&I&_). exact (absent_age _ fs _ _ _ A I).
Qed.
Example restarted_age :
  let time := Times 100 101 101 102 in
  forall model, current HFCacheAge.Exact model time 0 = 2%N /\ current HFCacheAge.Exact model time 90 = 92%N.
Proof. cbv zeta. intros []; split; reflexivity. Qed.
