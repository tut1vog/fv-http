(** RFC 9111 §§3.1 and 3.2. All field-name inputs to the policy are
    lowercase. Field instances are kept in order. The functions giving
    reasons for omission are supplied by field definitions, processing
    dependencies and the implementation's actual cache key. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Grammar Spec H1Ser Conditional Cache
  Origin Server HFProxy.
Import ListNotations.

Definition proxy_specific n :=
  In n [s_proxy_auth; s_proxy_auth_info; s_proxy_authorization].

Record field_policy := Policy {
  proxy_keyed : bool;
  directive_forbids : bytes -> Prop;
  directive_omission : bytes -> Prop;
  strip_before_forward : bytes -> Prop;
  affects_processing : bytes -> Prop;
  necessary : bytes -> Prop;
  justified : bytes -> Prop;
  automatic : bytes -> Prop;
  omit_storage : bytes -> bool;
  omit_refresh : bytes -> bool
}.

Definition excluded p n :=
  directive_forbids p n \/ (proxy_specific n /\ proxy_keyed p = false).

Definition hop_field (fs : list field) n :=
  n = s_connection \/ In n (conn_options fs).

Definition storage_ok p fs :=
  forall n, field_values n fs <> [] ->
    (excluded p n -> omit_storage p n = true) /\
    (omit_storage p n = true ->
      excluded p n \/ directive_omission p n \/ hop_field fs n \/
      strip_before_forward p n).

Definition select_fields (omit : bytes -> bool) fs :=
  filter (fun f : field => negb (omit (lower (fst f)))) fs.
Definition store_headers p := select_fields (omit_storage p).

Lemma selected omit fs n :
  field_values n (select_fields omit fs) =
  if omit n then [] else field_values n fs.
Proof.
  unfold select_fields.
  rewrite (field_values_filter_name (fun x => negb (omit x))).
  destruct (omit n); reflexivity.
Qed.

Theorem required_stored p fs n :
  storage_ok p fs -> ~ excluded p n -> ~ directive_omission p n ->
  ~ hop_field fs n -> ~ strip_before_forward p n ->
  field_values n (store_headers p fs) = field_values n fs.
Proof.
  intros S A B C D. unfold store_headers. rewrite selected.
  destruct (omit_storage p n) eqn:E; [|reflexivity].
  destruct (field_values n fs) eqn:F; [reflexivity|].
  destruct (S n ltac:(congruence)) as [_ X]. specialize (X E). tauto.
Qed.

Theorem excluded_missing p fs n :
  storage_ok p fs -> excluded p n ->
  field_values n (store_headers p fs) = [].
Proof.
  intros S X. unfold store_headers. rewrite selected.
  destruct (field_values n fs) eqn:F; [destruct (omit_storage p n); reflexivity|].
  rewrite (proj1 (S _ ltac:(rewrite F; discriminate)) X). reflexivity.
Qed.

Theorem proxy_needs_key p fs n :
  storage_ok p fs -> proxy_specific n ->
  field_values n (store_headers p fs) <> [] -> proxy_keyed p = true.
Proof.
  intros S P H. destruct (proxy_keyed p) eqn:E; [reflexivity|].
  exfalso. apply H, excluded_missing; [exact S|right; auto].
Qed.

(** Either keep a separate trailer section or discard it. Never feed
    trailer fields to header selection. *)
Definition record_fields p fs (ts : list field) (keep : bool) :=
  (store_headers p fs, if keep then Some ts else None).

Theorem trailer_separation p fs ts keep :
  fst (record_fields p fs ts keep) = store_headers p fs /\
  (snd (record_fields p fs ts keep) = Some ts \/
   snd (record_fields p fs ts keep) = None).
Proof. destruct keep; cbn [record_fields fst snd]; auto. Qed.

(** The exception for processing dependencies is discretionary. Limiting
    it to integrity needs is a SHOULD, hence a justified exception also
    has to be represented. Automatic removal does not depend on whether
    this individual response has actually been processed. *)
Definition discretionary p n :=
  automatic p n \/ (affects_processing p n /\ (necessary p n \/ justified p n)).
Definition refresh_ok p fs :=
  storage_ok p fs /\
  forall n, field_values n fs <> [] -> omit_refresh p n = true ->
    discretionary p n.

Definition skipped p n :=
  bytes_eqb n s_content_length || omit_storage p n || omit_refresh p n.
Definition refresh p old new := update_raw old (select_fields (skipped p) new).

Theorem replaced p old new n :
  skipped p n = false -> field_values n new <> [] ->
  field_values n (refresh p old new) = field_values n new.
Proof.
  intros K N. unfold refresh. rewrite update_raw_replaces; rewrite selected, K; auto.
Qed.

Theorem retained p old new n :
  skipped p n = true \/ field_values n new = [] ->
  field_values n (refresh p old new) = field_values n old.
Proof.
  intros H. apply update_raw_keeps. rewrite selected.
  destruct (skipped p n); intuition discriminate.
Qed.

Theorem preserve_length p old new :
  field_values s_content_length (refresh p old new) =
  field_values s_content_length old.
Proof.
  apply retained. left. unfold skipped.
  rewrite (proj2 (bytes_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Theorem omission_reason p old new n :
  refresh_ok p new -> field_values n new <> [] ->
  omit_storage p n = false -> n <> s_content_length ->
  field_values n (refresh p old new) <> field_values n new ->
  discretionary p n.
Proof.
  intros [_ R] N S L D. apply R; [assumption|].
  destruct (omit_refresh p n) eqn:O; [reflexivity|].
  exfalso. apply D. apply replaced; [|exact N].
  unfold skipped. rewrite O, S. destruct (bytes_eqb n s_content_length) eqn:E;
    [apply bytes_eqb_eq in E; contradiction|reflexivity].
Qed.
