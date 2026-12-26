(** RFC 9110 §§5.6.7 and 13.1.3–13.2.2. Full receipt clock at
    conditional evaluation. [x_year] is only used in the comparison
    with the older relation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Conditional HFContext HFConditional
  HFFieldPolicyDate.
Import ListNotations.

Definition seconds now v := option_map to_seconds (ReadDate now v).
Definition single_date now n q :=
  match field_values n (req_fields q) with
  | [v] => seconds now v
  | _ => None
  end.

Definition range_field now q : option (option (etag + nat)) :=
  match field_values s_if_range (req_fields q) with
  | [] => None
  | [v] =>
      match read_etag v with
      | Some (e, []) => Some (Some (inl e))
      | _ => Some (option_map inr (seconds now v))
      end
  | _ => Some None
  end.

(** Only the two fields read by [step5] are needed. *)
Definition last_step now x q :=
  let c := mkConds None None None None (range_field now q) (presentb s_range q) in
  match step5 (req_method q) (x_rep x) c with
  | PProceed b => VGo b
  | _ => VGo false
  end.

Definition modified now x q :=
  match single_date now s_if_modified_since q, r_lm (x_rep x) with
  | Some d, Some lm => if get_or_head (req_method q) && (lm <=? d)
                       then VNotModified else last_step now x q
  | _, _ => last_step now x q
  end.

Definition none_match now x q :=
  if presentb s_if_none_match q then
    if match_any weak_cmp (x_rep x) (listval (field_values s_if_none_match (req_fields q)))
    then (if get_or_head (req_method q) then VNotModified else VFail false)
    else last_step now x q
  else modified now x q.

Definition unmodified now x q :=
  if is_origin x then
    match single_date now s_if_unmodified_since q, r_lm (x_rep x) with
    | Some d, Some lm => if d <? lm then VFail true else none_match now x q
    | _, _ => none_match now x q
    end
  else none_match now x q.

Definition decide now x q :=
  if is_origin x && presentb s_if_match q then
    if match_any strong_cmp (x_rep x) (listval (field_values s_if_match (req_fields q)))
    then none_match now x q else VFail true
  else unmodified now x q.

(** Same reference order and optional branches as HFConditional.prec_iff.
    An If-Match/IUS failure cannot be bypassed by the cache exception. *)
Definition optional_skip now lv x q :=
  (lv = Lax /\ x_role x = RCacheHit) \/
  (lv <> Should /\ x_role x = ROrigin /\ ~ present s_if_none_match q /\
    exists d lm, (get_or_head (req_method q) = true /\
      single_date now s_if_modified_since q = Some d /\
      r_lm (x_rep x) = Some lm) /\ lm <= d).

Definition PrecAt now lv x q v :=
  v = decide now x q \/
  ((match decide now x q with VFail true => false | _ => true end) = true /\
   optional_skip now lv x q /\ v = last_step now x q).

Definition admitted now lv x q v := civil_ok now = true /\ Admit x q /\ PrecAt now lv x q v.

Theorem strict_order now x q v :
  PrecAt now Should x q v <-> v = decide now x q.
Proof.
  unfold PrecAt, optional_skip. split; [intros [V|(_ & [[E _]|[E _]] & _)]; congruence|auto].
Qed.

(** Recovering the old relation needs agreement only for singleton
    conditional dates. Tag-valued If-Range is independent of the clock. *)
Definition compatible now x q :=
  single_date now s_if_unmodified_since q =
    date_field (x_year x) s_if_unmodified_since (req_fields q) /\
  single_date now s_if_modified_since q =
    date_field (x_year x) s_if_modified_since (req_fields q) /\
  range_field now q = if_range_field (x_year x) (req_fields q).

Lemma last_same now x q : compatible now x q -> last_step now x q = v5 x q.
Proof.
  intros [_ [_ E]]. unfold last_step, v5, step5.
  rewrite hf_conds_ir, hf_conds_range, E. reflexivity.
Qed.

Lemma decision_same now x q : compatible now x q -> decide now x q = v1 x q.
Proof.
  intros H. pose proof (last_same _ _ _ H) as L. destruct H as [U [M _]].
  unfold decide, unmodified, none_match, modified. rewrite U,M,L. reflexivity.
Qed.

Theorem compatible_prec now lv x q v :
  compatible now x q -> (PrecAt now lv x q v <-> Prec lv x q S1 v).
Proof.
  intros H. unfold PrecAt. rewrite prec_iff, (decision_same _ _ _ H), (last_same _ _ _ H).
  unfold optional_skip, skip3, IMS_applies, passed12.
  rewrite (proj1 (proj2 H)). setoid_rewrite date_field_spec. reflexivity.
Qed.

(** When the RFC850 parser succeeds, [finish] has already checked
    civil validity and full consumption. *)
Lemma parsed_valid y v c : rfc850_date y v = Some c -> civil_ok c = true.
Proof.
  unfold rfc850_date.
  repeat match goal with
  | |- context [match ?u with Some _ => _ | None => _ end] =>
      destruct u as [?|]; [try match goal with p : prod _ _ |- _ =>
        repeat match goal with z : prod _ _ |- _ => destruct z end end|discriminate]
  end.
  match goal with |- finish _ ?r = _ -> _ => destruct r; [|discriminate] end.
  unfold finish. match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:E; [|discriminate] end.
  intros H. injection H as <-. exact E.
Qed.

Definition stable now v :=
  imf_fixdate v = None -> forall c, rfc850_date (c_year now) v = Some c ->
  beyond now c = false.

Lemma stable_read now v :
  stable now v -> ReadDate now v = http_date_civil (c_year now) v.
Proof.
  intros S. unfold ReadDate. rewrite three_readers.
  destruct (imf_fixdate v) eqn:I; [reflexivity|].
  destruct (rfc850_date _ _) eqn:R; [|reflexivity].
  unfold resolve. rewrite (S I _ R). unfold finish. rewrite (parsed_valid _ _ _ R). reflexivity.
Qed.

Definition safe_field now n q :=
  forall v, field_values n (req_fields q) = [v] -> stable now v.

Lemma safe_single now n q :
  safe_field now n q ->
  single_date now n q = date_field (c_year now) n (req_fields q).
Proof.
  unfold single_date, date_field, safe_field, seconds, http_date.
  destruct (field_values _ _) as [|v [|w l]]; try reflexivity.
  intros H. rewrite (stable_read _ _ (H _ eq_refl)). reflexivity.
Qed.

Theorem safe_domain now x q :
  x_year x = c_year now ->
  safe_field now s_if_unmodified_since q ->
  safe_field now s_if_modified_since q ->
  safe_field now s_if_range q ->
  compatible now x q.
Proof.
  intros Y U M R. unfold compatible. rewrite Y, (safe_single _ _ _ U), (safe_single _ _ _ M).
  split; [reflexivity|]. split; [reflexivity|].
  unfold range_field, if_range_field, seconds, http_date. unfold safe_field in R.
  destruct (field_values _ _) as [|v [|w l]]; try reflexivity.
  rewrite (stable_read _ _ (R _ eq_refl)). reflexivity.
Qed.
