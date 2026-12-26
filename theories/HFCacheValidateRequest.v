(** RFC 9111 §§4.3.1-2. Generate validators, evaluate received
    conditions, and combine If-None-Match lists without losing provenance. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Conditional Range Cache CacheMore
  HFContext HFField HFAccept HFVary HFPartial HFCacheRange HFCacheValidate.
Import ListNotations.

(** Request targets in this interface are already resolved. A forwarded
    seed may subsequently receive the normal intermediary transformations. *)
Inductive seed := Forwarded (q : request) | Independent (s : stored).
Definition start_from base (q : request) :=
  match base with
  | Forwarded q0 => q = q0
  | Independent s =>
      req_method q = s_req_method s /\ req_target q = s_uri s /\
      forall n, In n (vary_names (s_resp s)) ->
        field_values n (req_fields q) = field_values n (s_req s)
  end.

Definition conditions_only before after :=
  req_method after = req_method before /\ req_target after = req_target before /\
  req_version after = req_version before /\ req_body after = req_body before /\
  req_trailers after = req_trailers before /\
  forall n, ~ In n cond_names ->
    field_values n (req_fields after) = field_values n (req_fields before).

Definition subrange q :=
  req_method q = s_GET /\ field_values s_range (req_fields q) <> [].

Definition listed name fs tag :=
  exists l, etag_list (field_values name fs) = Some (Some l) /\ In tag l.

Definition carries c q tag :=
  listed s_if_match (req_fields q) tag \/
  listed s_if_none_match (req_fields q) tag \/
  (subrange q /\ weak tag = false /\
    if_range_field (k_year c) (req_fields q) = Some (Some (inl tag))).

Definition dates_for_range c trusted s q lm :=
  subrange q /\ stored_etag s = None /\ stored_lm c s = Some lm /\
  (date_field (k_year c) s_if_unmodified_since (req_fields q) = Some lm \/
   (cache_lm_strong c trusted s = true /\
    if_range_field (k_year c) (req_fields q) = Some (Some (inr lm)))).

(** This is a set of responses chosen for validation, not necessarily
    the set that can answer the current request. All share its URI. *)
Record generating c trusted base validating before after (reason : Prop) : Prop := Generating {
  begin_validation : start_from base before;
  conditional_changes : conditions_only before after;
  relevant_uri : forall s, In s validating -> s_uri s = req_target before;
  at_least_one : (exists s t, In s validating /\ stored_etag s = Some t /\ carries c after t) \/
    (exists s lm, validating = [s] /\ stored_lm c s = Some lm /\
      ((~ subrange after /\ date_field (k_year c) s_if_modified_since (req_fields after) = Some lm) \/
       dates_for_range c trusted s after lm));
  every_tag : forall s t, In s validating -> stored_etag s = Some t -> carries c after t;
  include_lm : forall s lm, validating = [s] -> ~ subrange after ->
    stored_lm c s = Some lm ->
    date_field (k_year c) s_if_modified_since (req_fields after) = Some lm \/ reason
}.

Theorem copies_nominated c k s xs b a why n :
  generating c k (Independent s) xs b a why ->
  In n (vary_names (s_resp s)) -> ~ In n cond_names ->
  field_values n (req_fields a) = field_values n (s_req s).
Proof.
  intros [[_ [_ N]] [_ [_ [_ [_ [_ F]]]]]] V C.
  rewrite (F n C). apply N, V.
Qed.

Theorem weak_requires_list c k base xs b a why s t :
  generating c k base xs b a why -> In s xs -> stored_etag s = Some t ->
  weak t = true ->
  listed s_if_match (req_fields a) t \/ listed s_if_none_match (req_fields a) t.
Proof.
  intros [_ _ _ _ T _] I E W. destruct (T s t I E) as [L|[L|[_ [N _]]]]; auto; congruence.
Qed.

Theorem one_date c k base s b a lm :
  generating c k base [s] b a False -> ~ subrange a ->
  stored_lm c s = Some lm ->
  date_field (k_year c) s_if_modified_since (req_fields a) = Some lm.
Proof.
  intros [_ _ _ _ _ D] N L. destruct (D s lm eq_refl N L); tauto.
Qed.

(** Only cache-applicable conditionals reach eval_pre. Without the
    relevant validator Last-Modified, use Date, falling back to receipt
    time. This fallback never supplies a strong If-Range date. *)
Definition cache_rep c trusted st (use_fallback : bool) :=
  if use_fallback then stored_rep c trusted st
  else mkRep true (stored_etag st) (stored_lm c st) (cache_lm_strong c trusted st).

Definition received_conditions c fs :=
  let v := cache_conds c fs in
  mkConds None None (c_inm v) (c_ims v) (c_ir v) (k_range c && c_range v).

Definition decision c trusted st fallback m fs :=
  eval_pre m (cache_rep c trusted st fallback) (received_conditions c fs).

Definition evaluation r uri m fs db trusted
    (skip_reason date_reason : Prop) (answer : option (stored * bool * pre)) :=
  match answer with
  | None =>
      (exists s, In s db /\ usable r uri m fs s /\ (s_status s = 200 \/ s_status s = 206)) ->
      skip_reason
  | Some (s,fallback,v) =>
      In s db /\ usable r uri m fs s /\
      (stored_lm (config r) s = None -> fallback = true \/ date_reason) /\
      v = decision (config r) trusted s fallback m fs
  end.

Theorem cannot_evaluate r uri m fs db trusted why date_ s fallback v :
  (forall x, In x db -> ~ usable r uri m fs x) ->
  ~ evaluation r uri m fs db trusted why date_ (Some (s,fallback,v)).
Proof. intros N [I [U _]]. exact (N _ I U). Qed.

Theorem no_origin_conditions c fs :
  c_im (received_conditions c fs) = None /\ c_ius (received_conditions c fs) = None.
Proof. split; reflexivity. Qed.

Theorem date_substitute c trusted s :
  stored_lm c s = None ->
  r_lm (cache_rep c trusted s true) = Some (date_value c s) /\
  forall d, if_range_true (cache_rep c trusted s true) (inr d) = false.
Proof.
  intros L. split; [apply cache_date_for_missing_lm|intros d; apply cache_if_range_no_lm]; exact L.
Qed.

Theorem tag_before_date c fs m r d :
  c_inm (received_conditions c fs) <> None ->
  eval_pre m r (received_conditions c fs) =
    eval_pre m r (with_ims (received_conditions c fs) d).
Proof. apply ims_ignored_with_inm. Qed.

Theorem if_range_mismatch c trusted s fallback fs v :
  c_inm (received_conditions c fs) = None ->
  c_ims (received_conditions c fs) = None ->
  c_ir (received_conditions c fs) = Some (Some v) ->
  if_range_true (cache_rep c trusted s fallback) v = false ->
  decision c trusted s fallback s_GET fs = PProceed false.
Proof.
  intros I M R F. unfold decision, eval_pre, ius_step, step34, ims_step, step5.
  rewrite I, M. cbn [received_conditions c_im c_ius].
  destruct (bytes_eqb s_GET s_GET && c_range _); [rewrite R, F|]; reflexivity.
Qed.

(** Partial records include interrupted 200s. The complete length here
    is the length for resolving the requested ranges, not Content-Length
    of an individual 206. *)
Record held_response := Held {
  metadata : stored;
  total : nat;
  parts : option (list piece)
}.

Definition fully_satisfies cfg trusted q h ps :=
  exists rs, range_decision (k_range cfg)
    (cache_range cfg trusted (req_method q) (req_fields q) (metadata h)) (req_method q)
    (field_values s_range (req_fields q)) (total h) = RPartial rs /\
    rs <> [] /\ Forall (fun az => held_span ps (fst az) (snd az)) rs.

Definition eligible_tag cfg trusted q h :=
  s_uri (metadata h) = req_target q /\
  match parts h with
  | None => s_status (metadata h) <> 206
  | Some ps => fully_satisfies cfg trusted q h ps
  end.

Definition union cfg trusted q db client tags :=
  (forall t, In t client -> In t tags) /\
  forall t, In t tags -> In t client \/
    exists h, In h db /\ eligible_tag cfg trusted q h /\ stored_etag (metadata h) = Some t.

(** RFC 9111 §4.3.2. An empty list parser result is also returned
    for an absent field. Only a physically present client list can be
    combined. Generating a cache's own validator remains separate. *)
Definition present_list q :=
  match field_values s_if_none_match (req_fields q) with
  | [] => None
  | vs => etag_list vs
  end.

Definition combined_request cfg trusted q db client forwarded :=
  present_list q = Some (Some client) /\
  conditions_only q forwarded /\
  exists tags, present_list forwarded = Some (Some tags) /\
    union cfg trusted q db client tags.

Theorem absent_not_combined cfg trusted q db client forwarded :
  field_values s_if_none_match (req_fields q) = [] ->
  ~combined_request cfg trusted q db client forwarded.
Proof. intros N [P _]. unfold present_list in P. rewrite N in P. discriminate. Qed.

Example absence_distinct :
  etag_list [] = Some (Some []) /\
  present_list (mkRequest s_GET [x2f] (1,1) [] [] []) = None.
Proof. split; reflexivity. Qed.

Theorem no_added_tags cfg trusted q db client : union cfg trusted q db client client.
Proof. unfold union. auto. Qed.

Theorem add_one cfg trusted q db client h t :
  In h db -> eligible_tag cfg trusted q h -> stored_etag (metadata h) = Some t ->
  union cfg trusted q db client (t :: client).
Proof.
  intros I E T. split; [intros; right; assumption|].
  intros v [<-|V]; [right; exists h; auto|auto].
Qed.

Theorem partial_exception cfg trusted q db client tags t :
  union cfg trusted q db client tags -> In t tags -> ~ In t client ->
  (forall h, In h db -> stored_etag (metadata h) = Some t -> s_status (metadata h) = 206) ->
  exists h ps, In h db /\ parts h = Some ps /\ fully_satisfies cfg trusted q h ps /\
    stored_etag (metadata h) = Some t.
Proof.
  intros [_ U] I N P. destruct (U _ I) as [C|(h & H & [_ E] & T)]; [contradiction|].
  destruct (parts h) as [ps|] eqn:D.
  - exists h,ps. auto.
  - contradiction (E (P h H T)).
Qed.
