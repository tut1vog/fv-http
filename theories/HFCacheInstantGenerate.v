(** RFC 9111 §4.3.1, RFC 9110 §§5.6.7,13.1.5.
    Keep the civil validator through generation. Unchanged client
    fields can retain their original wire syntax. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache CacheMore Origin
  HFContext HFCacheValidate HFCacheValidateRequest HFFieldPolicyDate.
From FvHttp Require HFCacheInstant HFCacheReceipt.
Import ListNotations.
Module I := HFCacheInstant.
Module R := HFCacheReceipt.

Definition supplies now before after n t :=
  I.incoming now n after = Some t /\
  (field_values n (req_fields after) = field_values n (req_fields before) \/
   field_values n (req_fields after) = [imf_render t]).

Definition date_path now c trust before after e t :=
  I.field c s_last_modified e = Some t /\
  ((~ subrange after /\ supplies now before after s_if_modified_since t) \/
   (subrange after /\ stored_etag (R.value e) = None /\
     (supplies now before after s_if_unmodified_since t \/
      (I.strong c trust e = true /\ supplies now before after s_if_range t)))).

Definition tagged c after e :=
  exists tag, stored_etag (R.value e) = Some tag /\ carries c after tag.
Definition generating now c trust base validating before after (why : Prop) :=
  civil_ok now = true /\ start_from base before /\ conditions_only before after /\
  Forall R.history validating /\
  (forall e, In e validating -> s_uri (R.value e) = req_target before) /\
  ((exists e, In e validating /\ tagged c after e) \/
   (exists e t, validating = [e] /\ date_path now c trust before after e t)) /\
  (forall e tag, In e validating -> stored_etag (R.value e) = Some tag -> carries c after tag) /\
  (forall e t, validating = [e] -> ~subrange after ->
    I.field c s_last_modified e = Some t ->
    supplies now before after s_if_modified_since t \/ why).

Theorem only_date now c trust base e before after why :
  generating now c trust base [e] before after why ->
  stored_etag (R.value e) = None ->
  exists t, date_path now c trust before after e t.
Proof.
  intros (_&_&_&_&_&[(x&[E|[]]&tag&T&_)|(x&t&E&D)]&_) N.
  - subst. congruence.
  - injection E as <-. eauto.
Qed.

Theorem exact_date now c trust base e before after why t :
  generating now c trust base [e] before after why ->
  stored_etag (R.value e) = None -> ~subrange after ->
  I.field c s_last_modified e = Some t ->
  supplies now before after s_if_modified_since t.
Proof.
  intros G N U T. destruct (only_date _ _ _ _ _ _ _ _ G N)
    as (d&L&[[_ S]|[R0 _]]); [congruence|contradiction].
Qed.

Theorem changed_date now before after n t :
  supplies now before after n t ->
  field_values n (req_fields after) <> field_values n (req_fields before) ->
  field_values n (req_fields after) = [imf_render t].
Proof. intros [_ H]. tauto. Qed.

Example next_minute_not_interchangeable before :
  ~ supplies I.midnight before I.ims s_if_modified_since I.midnight.
Proof. intros [H _]. discriminate. Qed.
