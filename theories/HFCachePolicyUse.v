(** RFC 9111 §4. Inputs refer to actual exchanges. [validated] is a
    relation on the exact slot; a validation of a sibling never suffices. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Grammar Spec Server Conditional Cache HFContext HFMethod
  HFCacheAge HFCacheAgeFresh HFCacheAgeServe HFCacheRangeInvalidation
  HFCacheValidate HFCacheValidateUpdate HFCachePolicy HFCachePolicyStore.
Import ListNotations.

Definition compatible r m st :=
  permits_method r m st /\
  (is_standard_method (s_req_method st) = true ->
    method_ok m st = true \/ (s_req_method st = s_POST_h /\ get_or_head m = true)).

Definition key_matches ext r u m q st :=
  check ext st Target (same_target r u (s_uri st)) /\
  check ext st ReuseMethod (compatible r m st) /\
  check ext st Vary (variant (dictionary r) (semantic r) q st) /\
  check ext st Authorization (grant_policy ext r st) /\ other_key r st.

Definition success304 r u m q db reply confidence policy sent received
    pool hits changes slot_ updated :=
  validation r u m q db reply confidence policy sent received pool hits changes /\
  In (value slot_,updated) changes.
Theorem real_update r u m q db reply conf pol t t' pool hits changes s updated :
  success304 r u m q db reply conf pol t t' pool hits changes s updated ->
  status reply = 304 /\ In (value s) db /\ initial r u m q (value s) /\
  s_resp_time updated = t'.
Proof.
  intros [V I]. destruct (changed_only _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V I) as [H [_ [_ T]]].
  destruct (changed_applicable _ _ _ _ _ _ _ _ _ _ _ _ _ _ V H).
  split; [exact (not_modified _ _ _ _ _ _ _ _ _ _ _ _ _ V)|auto].
Qed.

(** For an unvalidated hit, an extension modifying one condition does
    not release the other conditions. Age and a clock are still required. *)
Definition condition ext ctx p c q st out life age :=
  let fs := s_resp st in
  check ext st Validation (no_cache_ok c fs out) /\
  check ext st Freshness
    (fresh_at life age \/
      (stale_at (eligible c st (extra_heuristic ctx)) life age /\
       ~ forbids_stale c fs /\ ~ additional_ban ctx /\
       permission p c q (elapsed p age (duration life)) (explicit_permission ctx))).
Definition direct ext ctx p c q st instant model pref v life out :=
  let t := timeline p st instant in
  let a := current (arithmetic p) model t v in
  other ctx /\ shared p = k_shared c /\
  date_policy c (case_reason ctx) (date_exception ctx) (date_reader ctx) /\
  calendar_read p = date_reader ctx (zone ctx) /\ ordered t /\
  interpretation (arithmetic p) (s_resp st) (list_reason ctx) (invalid_reason ctx) v /\
  cap (arithmetic p) v = v /\
  determine p (s_resp st) (N.of_nat (s_resp_time st)) (eligible c st (extra_heuristic ctx)) life /\
  k_clock c = true /\ condition ext ctx (arithmetic p) c q st out life a /\
  preferred (arithmetic p) pref q a life /\ field_values s_age out = [wire a].

Theorem ordinary_hit ctx p c q st instant model pref v life out :
  direct standard ctx p c q st instant model pref v life out <->
  hit ctx p c q st instant model pref v life out.
Proof.
  unfold direct, condition. rewrite !base_only. unfold gate.
  split.
  - intros [A [B [C [D [E [F [G [H [I [[J K] [L M]]]]]]]]]]].
    constructor; try assumption. unfold gate. auto.
  - intros [A B C D E F G H [I [J K]] L M]. repeat (split; [assumption|]); auto.
Qed.

(** The environment fixes the observed clock, freshness policy,
    permissions and exceptions before the cache attempts reuse. *)
Record observation := Observed {
  evidence : circumstances;
  freshness_policy : policy;
  at_time : N;
  age_model : estimator;
  wishes : preferences
}.
(** First-argument decoding alone cannot discharge later no-cache
    restrictions. Apply the same field-list rule to every occurrence. *)
Definition all_no_cache c fs out :=
  forall arg, In (mkDir d_no_cache arg) (cc fs) ->
    exists v, arg = Some v /\ list_elems [v] <> [] /\ k_qualified c = true /\
      forall name, In name (list_elems [v]) -> field_values (lower name) out = [].
Definition permission_to_use ext r u m q (validated : slot -> list field -> Prop) obs s out :=
  key_matches ext r u m q (value s) /\
  (validated s out \/
   (invalid s = false /\
    check ext (value s) Validation (all_no_cache (config r) (s_resp (value s)) out) /\
    exists v life,
      direct ext (evidence obs) (freshness_policy obs) (config r) q (value s)
        (at_time obs) (age_model obs) (wishes obs) v life out)).

Theorem repeated_no_cache r u m q valid obs s out :
  permission_to_use standard r u m q valid obs s out ->
  In (mkDir d_no_cache None) (cc (s_resp (value s))) -> valid s out.
Proof.
  intros [_ [V|[_ [C _]]]] I; auto. apply base_only in C.
  destruct (C None I) as [v [E _]]. discriminate.
Qed.
Theorem prior_invalidation ext r u m q valid obs s out :
  permission_to_use ext r u m q valid obs s out -> invalid s = true -> valid s out.
Proof. intros [_ [V|[I _]]] B; congruence. Qed.
Theorem no_clock ext r u m q valid obs s out :
  permission_to_use ext r u m q valid obs s out -> k_clock (config r) = false -> valid s out.
Proof.
  intros [_ [V|[_ [_ (v & life & D)]]]] C; auto.
  destruct D as [_ [_ [_ [_ [_ [_ [_ [_ [K _]]]]]]]]]. congruence.
Qed.
Theorem must_match r u m q valid obs s out :
  permission_to_use standard r u m q valid obs s out -> initial r u m q (value s).
Proof.
  intros [[T [M [V [A O]]]] _].
  apply base_only in T,M,V,A. unfold initial. destruct M,A. auto.
Qed.
Theorem age_required r u m q valid obs s out :
  permission_to_use standard r u m q valid obs s out -> ~ valid s out ->
  exists n, field_values s_age out = [wire n].
Proof.
  intros [_ [V|[_ [_ (v & life & D)]]]] C; [contradiction|].
  apply ordinary_hit in D. destruct (hit_age _ _ _ _ _ _ _ _ _ _ _ D). eauto.
Qed.

(** A transaction ID is fresh for each incoming request. [Return]
    records receipt of the corresponding upstream response. *)
Inductive event := Forward (id : nat) | Return (id : nat) | Reply (id : nat).
Definition through (reg : bytes -> option props) (method : nat -> bytes) trace :=
  forall prefix id suffix, trace = prefix ++ Reply id :: suffix ->
    c_safe (classify reg (method id)) = false ->
    exists earlier middle later,
      prefix = earlier ++ Forward id :: middle ++ Return id :: later.

Theorem no_early_reply reg method id tail :
  c_safe (classify reg (method id)) = false -> ~ through reg method (Reply id :: tail).
Proof.
  intros U W. destruct (W [] id tail eq_refl U) as [[|a l] [m [s E]]]; discriminate.
Qed.
Theorem unknown_write reg method id tail :
  is_standard_method (method id) = false -> reg (method id) = None ->
  ~ through reg method (Reply id :: tail).
Proof. intros M R. apply no_early_reply. unfold classify. rewrite M,R. reflexivity. Qed.

(** A collapsed miss may share only with individually eligible requests.
    Other requests must still be satisfied separately. *)
Definition collapse (eligible_for : request -> stored -> Prop) st group :=
  Forall (fun q => eligible_for q st) group.
Theorem no_ineligible fits st qs q :
  In q qs -> ~ fits q st -> ~ collapse fits st qs.
Proof. intros I F A. apply F. exact (proj1 (Forall_forall _ _) A q I). Qed.

Inductive answer := Cached (s : slot) (out : list field) | Generated (code : nat) | Forwarded.
Definition only_cached (honor : bool) q (fits : slot -> list field -> Prop)
    (exception : Prop) a :=
  honor = true -> Cache.has d_only_if_cached (cc q) = true ->
  (match a with Cached s out => fits s out | Generated code => code = 504
              | Forwarded => False end) \/ exception.
Theorem honored q fits a :
  Cache.has d_only_if_cached (cc q) = true -> only_cached true q fits False a ->
  a = Generated 504 \/ exists s out, a = Cached s out /\ fits s out.
Proof.
  intros O H. destruct (H eq_refl O) as [A|F]; [|contradiction].
  destruct a; [right; eauto|left; congruence|contradiction].
Qed.
Theorem advisory q fits a : only_cached false q fits False a.
Proof. discriminate. Qed.
