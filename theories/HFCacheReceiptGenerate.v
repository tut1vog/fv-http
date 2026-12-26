(** RFC 9110 §§5.6.7,6.6.1 and RFC 9111 §§3.2,4.3.1-4.3.4.
    Generate a validator from the received meaning of each field.
    The outbound date is checked at the time of generation. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache CacheMore Origin HFContext
  HFConditionalDate HFFieldPolicyDate HFCacheRangeHeaders HFCacheValidate
  HFCacheValidateRequest HFCacheValidateUpdate HFCacheValidateDate.
From FvHttp Require HFCacheReceipt.
Import ListNotations.
Module R := HFCacheReceipt.

Definition generating now c trusted base validating before after (reason : Prop) :=
  start_from base before /\ conditions_only before after /\
  Forall R.history validating /\
  (forall e, In e validating -> s_uri (R.value e) = req_target before) /\
  ((exists e tag, In e validating /\ stored_etag (R.value e) = Some tag /\ carries c after tag) \/
   (exists e lm, validating = [e] /\ R.date c s_last_modified e = Some lm /\
    ((~subrange after /\ single_date now s_if_modified_since after = Some lm) \/
     (subrange after /\ stored_etag (R.value e) = None /\
      (single_date now s_if_unmodified_since after = Some lm \/
       (R.reliable c (fun _ => trusted) e = true /\
        range_field now after = Some (Some (inr lm)))))))) /\
  (forall e tag, In e validating -> stored_etag (R.value e) = Some tag -> carries c after tag) /\
  (forall e lm, validating = [e] -> ~subrange after ->
    R.date c s_last_modified e = Some lm ->
    single_date now s_if_modified_since after = Some lm \/ reason).

Theorem conflicting_date now c trusted base e before after reason lm :
  generating now c trusted base [e] before after reason ->
  ~ subrange after -> R.date c s_last_modified e = Some lm ->
  single_date now s_if_modified_since after <> Some lm ->
  reason /\ exists tag, stored_etag (R.value e) = Some tag /\ carries c after tag.
Proof.
  intros (_&_&_&_&G&_&F) N L D. split; [destruct (F e lm eq_refl N L); tauto|].
  destruct G as [(x&tag&[E|[]]&T&A)|(x&k&E&M&[[U H]|[U _]])].
  - subst. eauto.
  - injection E as <-. congruence.
  - contradiction.
Qed.

(** A partial entry can license inclusion in a union. It cannot
    discharge the full-response obligation by itself. Avoiding the
    optional union is one way to avoid that situation. *)
Theorem cannot_answer_from_parts complete data tags reply changes out tag :
  cache_only_tag tags reply tag ->
  (forall e updated, In (e,updated) changes -> ~ complete e (data e)) ->
  ~ answer_304 complete data tags reply changes out.
Proof.
  intros K P A. destruct (A tag K) as (e&f&I&_&C&_). exact (P e f I C).
Qed.

(** A clocked intermediary can normalize a missing Date once before
    using that same message for a refresh or downstream forwarding.
    MissingDate applies whenever the message is stored or relayed. *)
Definition dated_list t fs gs :=
  (field_values s_date fs <> [] /\ gs = fs) \/
  MissingDate t true false (Some t) fs gs.
Theorem dated_append t fs gs :
  dated_list t fs gs -> field_values s_date fs = [] ->
  gs = fs ++ [(s_date,imf_render t)].
Proof.
  intros [[N _]|[_ [_ M]]] E; [contradiction|].
  destruct (M (or_introl eq_refl)) as (v&[_ [_ ->]]&F). exact F.
Qed.

Theorem refreshed_clock p fs gs old sent t :
  dated_list t fs gs -> field_values s_date fs = [] -> skipped p s_date = false ->
  R.received (R.update p gs old sent t) s_date = t.
Proof.
  intros H M K. rewrite (dated_append _ _ _ H M).
  cbn [R.update R.received]. unfold R.replace. rewrite K.
  assert (A : field_values s_date (fs ++ [(s_date,imf_render t)]) = [imf_render t]).
  { rewrite field_values_app,M. reflexivity. } now rewrite A.
Qed.
