(** RFC 9111. Conservative refinements for ordinary, non-extension reuse.
    The input exchange and event trace are observations, not choices
    made by a cache after seeing the required conclusion. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec H1Ser Conditional Range Cache CacheMore
  Origin Client206 HFContext HFReceive HFPartial HFUri HFCacheAge HFCacheAgeFresh
  HFCacheAgeServe HFCacheRangeHeaders HFCacheRange HFCacheRangeInvalidation
  HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate HFCachePolicy
  HFCachePolicyStore HFCachePolicyUse HFCacheReview HFCacheRangeEx HFCachePolicyEx.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.

(** §3.3. This path serves complete requested intervals without
    coalescing. [requested] is the result of evaluating Range. *)
Definition exact_part ps requested (p : nat * bytes) :=
  exists z, In (fst p,z) requested /\ held_span ps (fst p) z /\
    length (snd p) = S z - fst p.

Definition range_reply ps requested r :=
  exists out, out <> [] /\ Holds206 r (placements out) /\
    subset_bytes out ps /\ Forall (exact_part ps requested) (placements out).

Theorem range_refines ps requested r :
  range_reply ps requested r -> partial_use ps requested r /\ status r = 206.
Proof.
  intros (out & N & H & S & A). split; [|exact (proj1 H)].
  split; [|exists out; auto].
  destruct out as [|p rest]; [contradiction|].
  inversion A as [|x l [z [R [V _]]] _]. eauto.
Qed.

Theorem returned_interval ps requested r decoded a data :
  range_reply ps requested r -> Holds206 r decoded -> In (a,data) decoded ->
  exists z, In (a,z) requested /\ held_span ps a z /\ length data = S z - a.
Proof.
  intros (out & _ & H & _ & A) D I.
  rewrite (holds_one _ _ _ D H) in I.
  exact (proj1 (Forall_forall _ _) A _ I).
Qed.

Lemma second_decoded : Holds206 last_response [(1,[x62])].
Proof. split; [reflexivity|]. left. exists (1,[x62]). split; reflexivity. Qed.

Example second_requested :
  range_reply [mkPiece 1 [x62]] [(1,1)] last_response.
Proof.
  exists [mkPiece 1 [x62]]. split; [discriminate|]. split; [exact second_decoded|].
  split; [intros i v I; exact I|]. constructor; [|constructor].
  exists 1. split; [left; reflexivity|]. split; [apply span_single|]; reflexivity.
Qed.

(** Both bytes held, but only the first requested. The old local
    precondition alone permits the second as a response. *)
Example wrong_interval :
  let ps := [mkPiece 0 [x61];mkPiece 1 [x62]] in
  partial_use ps [(0,0)] last_response /\ ~ range_reply ps [(0,0)] last_response.
Proof.
  cbv zeta. split.
  - split.
    + exists 0,0. split; [left; reflexivity|]. split; [lia|].
      intros i L. assert (i=0) by lia. subst.
      exists x61, (mkPiece 0 [x61]), 0. auto using in_eq.
    + exists [mkPiece 1 [x62]]. split; [discriminate|]. split; [exact second_decoded|].
      intros i v (p & j & I & E & V). exists p,j. auto using in_cons.
  - intros R. destruct (returned_interval _ _ _ _ 1 [x62] R second_decoded (or_introl eq_refl))
      as [z [[E|[]] _]]. discriminate.
Qed.

(** §4. The input batch contains the followers of a collapsed miss,
    with distinct transaction IDs. Forwardable requests only. Each retry
    forwards the original request associated with its ID. *)
Inductive route := Shared | RetryUpstream.
Definition batch (fits : request -> stored -> Prop) st (q : nat -> request)
    (ids : list nat) (path : nat -> route) (trace : list (nat * request)) :=
  NoDup ids /\
  Forall (fun i => match path i with
    | Shared => fits (q i) st
    | RetryUpstream => In (i,q i) trace
    end) ids.

Theorem retry_required fits st q ids path trace i :
  batch fits st q ids path trace -> In i ids -> ~ fits (q i) st ->
  path i = RetryUpstream /\ In (i,q i) trace.
Proof.
  intros [_ F] I N. pose proof (proj1 (Forall_forall _ _) F i I) as A.
  cbn beta in A. destruct (path i); [contradiction|split; auto].
Qed.

Theorem shared_eligible fits st q ids path trace :
  batch fits st q ids path trace ->
  collapse fits st (map q (filter (fun i => match path i with
     Shared => true | RetryUpstream => false end) ids)).
Proof.
  intros [_ F]. apply Forall_forall. intros x I.
  apply in_map_iff in I as (i & <- & K). apply filter_In in K as [J B].
  pose proof (proj1 (Forall_forall _ _) F i J) as A.
  cbn beta in A. destruct (path i); [exact A|discriminate].
Qed.

Example empty_group_loses_request st (q : nat -> request) :
  collapse (fun _ _ => False) st [] /\
  forall path, ~ batch (fun _ _ => False) st q [0] path [].
Proof.
  split; [constructor|]. intros path H.
  exact (proj2 (retry_required _ _ _ _ _ _ 0 H (or_introl eq_refl) (fun x => x))).
Qed.

(** §4, paragraph 8. This optional forwarding path adds one directive
    to an already forwardable request. Ordinary hop rewriting is separate. *)
Definition clarify (zero : bool) q :=
  mkRequest (req_method q) (req_target q) (req_version q)
    ((s_cache_control, if zero then B "max-age=0" else B "no-cache") :: req_fields q)
    (req_body q) (req_trailers q).

Example clarify_zero :
  first_arg d_max_age (cc (req_fields (clarify true first_get))) = Some (Some (B "0")).
Proof. reflexivity. Qed.
Example clarify_no_cache :
  Cache.has d_no_cache (cc (req_fields (clarify false first_get))) = true.
Proof. reflexivity. Qed.


(** §§4, 4.3, 5.2.2.4. Bind a successful revalidation to the exact
    forwarded request and changed pair. [u] is the resolved target.
    Only conditional fields change on this intermediary path. *)
Definition named fs d n :=
  exists v name, In (mkDir d (Some v)) (cc fs) /\
    In name (list_elems [v]) /\ n = lower name.

Definition remove_or_replace old reply p (omit : bytes -> bool) :=
  forall n, named old d_no_cache n ->
    omit n = true \/ (skipped p n = false /\ field_values n reply <> []).

Section Exchange.
Variable r : rules.
Variable q sentq : request.
Variable db candidates hits : list stored.
Variable reply : resp.
Variable conf : list field -> bool.
Variable policies : stored -> field_policy.
Variable sent received : nat.
Variable changes : list (stored * stored).
Variable trusted : bool.
Variable validating : list stored.
Variable reason : Prop.
Variable omit : bytes -> bool.

Definition confirmed (s : slot) out :=
  generating (config r) trusted (HFCacheValidateRequest.Forwarded q)
    validating q sentq reason /\
  (In (value s) validating /\ incl validating db) /\
  (exists updated,
    success304 r (req_target sentq) (req_method sentq) (req_fields sentq)
      db reply conf policies sent received candidates hits changes s updated /\
    out = select_fields omit (s_resp updated)) /\
  remove_or_replace (s_resp (value s)) (rfields reply) (policies (value s)) omit.

Definition serve obs s out :=
  permission_to_use standard r (req_target q) (req_method q) (req_fields q)
    confirmed obs s out.

Theorem actual_validation obs s out :
  serve obs s out ->
  (invalid s = true \/ k_clock (config r) = false \/
    In (mkDir d_no_cache None) (cc (s_resp (value s)))) ->
  status reply = 304 /\ In (value s) db /\ In (value s) hits /\
    req_target sentq = req_target q /\ req_method sentq = req_method q /\
    out = select_fields omit (refresh (policies (value s))
      (s_resp (value s)) (rfields reply)).
Proof.
  intros P trigger. assert (C : confirmed s out).
  { destruct trigger as [I|[K|N]].
    - eapply prior_invalidation; eauto.
    - eapply no_clock; eauto.
    - eapply repeated_no_cache; eauto. }
  destruct C as [G [_ [[updated [U ->]] _]]].
  destruct (real_update _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U) as [R [D _]].
  destruct U as [V I].
  destruct (changed_only _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V I) as [H [E _]].
  destruct G as [_ [M [T _]] _ _ _ _]. rewrite E. auto 8.
Qed.

Theorem qualified_result obs s out n :
  serve obs s out -> named (s_resp (value s)) d_no_cache n ->
  field_values n out = [] \/
    (status reply = 304 /\ In (value s) hits /\ field_values n (rfields reply) <> [] /\
      field_values n out = field_values n (rfields reply)).
Proof.
  intros [_ [[_ [_ [[updated [[V I] ->]] K]]]|[_ [A _]]]] N.
  - destruct (changed_only _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V I) as [H [E _]].
    rewrite selected, E. destruct (omit n) eqn:F; [auto|].
    destruct (K n N) as [B|[S P]]; [congruence|].
    right. split; [exact (not_modified _ _ _ _ _ _ _ _ _ _ _ _ _ V)|].
    split; [exact H|]. split; [exact P|]. apply replaced; assumption.
  - apply base_only in A. destruct N as (v & name & I & J & ->).
    destruct (A _ I) as (w & E & _ & _ & D). injection E as ->. left; auto.
Qed.
End Exchange.

Example inherited_no_cache (p : field_policy) :
  let fs := [(s_cache_control,B "no-cache=""X""");(B "X",B "old")] in
  ~ remove_or_replace fs [] p (fun _ => false).
Proof.
  cbv zeta. intros K.
  assert (N : named [(s_cache_control,B "no-cache=""X""");(B "X",B "old")] d_no_cache (B "x")).
  { exists (B "X"),(B "X"). split; [left; reflexivity|]. split; [left|]; reflexivity. }
  destruct (K _ N) as [E|[_ N']]; [discriminate|apply N'; reflexivity].
Qed.


Theorem clarify_preserves zero q :
  forwards (req_fields q) (req_fields (clarify zero q)) /\
  req_method (clarify zero q) = req_method q /\
  req_target (clarify zero q) = req_target q /\
  (if zero then first_arg d_max_age (cc (req_fields (clarify zero q))) = Some (Some (B "0"))
   else Cache.has d_no_cache (cc (req_fields (clarify zero q))) = true).
Proof.
  assert (P : forall ds, HFCachePolicy.carries ds ds).
  { induction ds; constructor; auto. }
  destruct zero; split; try (apply Add; apply P); repeat split; reflexivity.
Qed.

(** §3.1. Conservative storage policy for field-name arguments. *)
Definition restricted c fs n :=
  named fs d_no_cache n \/ (k_shared c = true /\ named fs d_private n).
Definition screened c fs p :=
  storage_ok p fs /\ forall n, restricted c fs n -> directive_forbids p n.

Theorem no_named_storage c fs p n :
  screened c fs p -> restricted c fs n -> field_values n (store_headers p fs) = [].
Proof.
  intros [S D] N. unfold store_headers. rewrite selected.
  destruct (omit_storage p n) eqn:O; [reflexivity|].
  destruct (field_values n fs) eqn:E; [reflexivity|].
  assert (K : field_values n fs <> []) by (rewrite E; discriminate).
  pose proof (proj1 (S n K) (or_introl (D n N))). congruence.
Qed.

Example unfiltered_private : ~ screened cfg (s_resp subset) HFCacheRangeEx.raw.
Proof.
  intros [_ H]. apply (H (B "set-cookie")). right. split; [reflexivity|].
  exists (B "Set-Cookie"),(B "Set-Cookie"). split; [left; reflexivity|].
  split; [left|]; reflexivity.
Qed.

(** §§1.2.2, 4.2.1. An implementation profile, not a minimum imposed
    on every recipient. This profile treats bad seconds as stale. *)
Definition wide p := forall n, (n < marker)%N -> cap p n = n.
Theorem at_least_31 top how :
  (2147483647 <= Npos top)%N -> wide (Finite top how).
Proof.
  unfold wide, marker, cap. intros T n L.
  destruct (Npos top <? n)%N eqn:F;
    try reflexivity; apply N.ltb_lt in F; lia.
Qed.
Example small_word : ~ wide (Finite 255 Greatest).
Proof. intros W. specialize (W 256%N eq_refl). discriminate. Qed.

Definition strict_lifetime (p : HFCacheAgeFresh.policy) :=
  duplicate p = TreatStale /\ (forall bad, recovery p bad = 0%N).

Theorem malformed_stale p fs receipt v :
  strict_lifetime p -> priority (shared p) fs = [Some v] ->
  parse (arithmetic p) v = None ->
  lifetime_source p fs receipt = Some 0%N.
Proof.
  intros [_ R] V E. unfold lifetime_source. rewrite V.
  cbn [choose seconds]. rewrite E,R. destruct (arithmetic p); reflexivity.
Qed.

Theorem private_stale_rule c fs :
  k_shared c = false ->
  (forbids_stale c fs <-> Cache.has d_must_reval (cc fs) = true).
Proof. intros E. unfold forbids_stale. rewrite E. intuition discriminate. Qed.

(** §4.2.2. A configurable fraction of the elapsed interval since
    Last-Modified. Times are parsed UTC seconds, in one epoch. *)
Definition bounded_estimate p fs received modified now num den n :=
  lifetime_source p fs received = None /\
  (0 < num < den)%N /\
  (n * den <= (now - modified) * num)%N.

Theorem tenth p fs received modified now :
  lifetime_source p fs received = None ->
  bounded_estimate p fs received modified now 1 10 ((now - modified) / 10).
Proof.
  intros L. split; [exact L|]. split; [lia|].
  rewrite N.mul_1_r, N.mul_comm. apply N.Div0.mul_div_le.
Qed.

Theorem estimate_allowed p fs received modified now num den n :
  bounded_estimate p fs received modified now num den n ->
  forall eligible_ : Prop, eligible_ ->
    determine p fs received eligible_ (Estimated (cap (arithmetic p) n)).
Proof. intros [E _] ok O. apply heuristic_lifetime; assumption. Qed.

Example future_not_fresh p receipt :
  ~ bounded_estimate p [] receipt 11 10 1 10 1.
Proof. intros [_ [_ L]]. vm_compute in L. contradiction. Qed.

(** §§4.2.2, 5.2.2.2, 7.3. Recommendations for origins. The origin
    chooses a goal; disagreement with a recommendation needs a reason.
    In this profile no-store without must-understand is a hard stop. *)
Inductive goal := RequireContact | PreventStorage | ForOneUser.
Definition indicates g fs :=
  match g with
  | RequireContact => In (mkDir d_no_cache None) (cc fs)
  | PreventStorage => In (mkDir d_no_store None) (cc fs) /\
                      Cache.has d_must_understand (cc fs) = false
  | ForOneUser => In (mkDir d_private None) (cc fs)
  end.

Definition origin_advice (query avoid_reuse unsafe_without_check : bool)
    (cookie_goal : option goal) fs (reason : Prop) :=
  ((query = true -> avoid_reuse = true ->
    indicates RequireContact fs \/ indicates PreventStorage fs) /\
   (field_values (B "set-cookie") fs <> [] ->
     forall g, cookie_goal = Some g -> indicates g fs) /\
   Cache.has d_must_reval (cc fs) = unsafe_without_check) \/ reason.

Theorem risk_iff query avoid risk g fs :
  origin_advice query avoid risk g fs False ->
  (Cache.has d_must_reval (cc fs) = true <-> risk = true).
Proof. intros [[_ [_ E]]|[]]. rewrite E. reflexivity. Qed.

Example query_without_directives :
  ~ origin_advice true true false None [] False.
Proof. intros [[Q _]|[]]. destruct (Q eq_refl eq_refl) as [[]|[[] _]]. Qed.

Example cookie_without_control :
  ~ origin_advice false false false (Some ForOneUser) [cookie] False.
Proof.
  intros [[_ [C _]]|[]]. exact (C ltac:(discriminate) _ eq_refl).
Qed.
Example controlled_cookie :
  origin_advice false false false (Some ForOneUser)
    [cookie;(s_cache_control,B "private")] False.
Proof.
  left. split; [discriminate|]. split; [|reflexivity].
  intros _ g E. injection E as <-. left; reflexivity.
Qed.


(** §5.2.3. A documentation profile for extensions. An action is
    specified for every relevant exceptional shape, not for impossible
    combinations. Information-only extensions can use Ignore. *)
Inductive arity := NoArgument | NeedsArgument | OptionalArgument.
Inductive scope := RequestsOnly | ResponsesOnly | BothDirections.
Inductive handling := Ignore | Reject | UseFirst | UseLast | Combine | DefinedBy (ref : bytes).
Record design := Design {
  arguments_expected : arity;
  applies_to : option scope;
  repeated : option handling;
  unexpected_value : option handling;
  missing_value : option handling
}.
Definition specified a :=
  match a with None => False | Some (DefinedBy ref) => ref <> [] | Some _ => True end.
Definition documented d :=
  applies_to d <> None /\ specified (repeated d) /\
  (arguments_expected d = NoArgument -> specified (unexpected_value d)) /\
  (arguments_expected d = NeedsArgument -> specified (missing_value d)).

Theorem missing_argument_policy d :
  documented d -> arguments_expected d = NeedsArgument ->
  exists a, missing_value d = Some a.
Proof.
  intros [_ [_ [_ H]]] E. specialize (H E).
  destruct (missing_value d); [eauto|contradiction].
Qed.
Example omitted_repetition :
  ~ documented (Design OptionalArgument (Some BothDirections) None None None).
Proof. intros [_ [H _]]. exact H. Qed.

(** §6. Applications which hide caching, or give no effective control,
    record their treatment of HTTP directives for each reuse purpose. *)
Inductive treatment := HonorHttp | SameLoadOnly | IndependentPolicy (ref : bytes).
Definition described x :=
  match x with None => False | Some (IndependentPolicy ref) => ref <> [] | Some _ => True end.
Definition app_advice (visible controllable : bool) policy (why : Prop) :=
  (visible = true /\ controllable = true) \/
  (forall purpose : HFCachePolicyEx.purpose, described (policy purpose)) \/ why.

Theorem hidden_policy visible controllable policy :
  app_advice visible controllable policy False ->
  visible = false \/ controllable = false ->
  forall purpose, exists t, policy purpose = Some t.
Proof.
  intros [[A B]|[D|[]]] E purpose; [destruct E; congruence|].
  specialize (D purpose). destruct (policy purpose); [eauto|contradiction].
Qed.

(** §7. A private-cache access interface. [allowed] accounts for
    access to retained data, including inspection outside ordinary
    HTTP use. [belongs] selects one or more origins, or all entries. *)
Definition inspect (allowed : nat -> stored -> bool) user (db : list stored) :=
  filter (allowed user) db.
Definition locked owner (allowed : nat -> stored -> bool) :=
  forall user st, allowed user st = true -> user = owner.
Definition erase (owner user : nat) belongs (db : list stored) :=
  if Nat.eqb owner user then purge belongs db else db.

Theorem other_user_empty owner allowed user db :
  locked owner allowed -> user <> owner -> inspect allowed user db = [].
Proof.
  intros A N. induction db as [|x xs IH]; [reflexivity|].
  unfold inspect in *. cbn [filter].
  destruct (allowed user x) eqn:E; [exfalso; apply N; eauto|exact IH].
Qed.
Theorem user_purge owner belongs db st :
  In st (erase owner owner belongs db) <-> In st db /\ belongs st = false.
Proof.
  unfold erase,purge. rewrite Nat.eqb_refl, filter_In, negb_true_iff. reflexivity.
Qed.
Theorem no_foreign_erase owner user belongs db :
  user <> owner -> erase owner user belongs db = db.
Proof. intros N. unfold erase. destruct (Nat.eqb_spec owner user); congruence. Qed.
Example unlocked_leaks :
  inspect (fun _ _ => true) 1 [with_cookie] = [with_cookie] /\
  ~ locked 0 (fun _ _ => true).
Proof. split; [reflexivity|]. intros H. specialize (H 1 with_cookie eq_refl). discriminate. Qed.


(** Concrete witness for the validated branch. Reuse the two-entry
    exchange of HFCacheValidateEx, including its actual outgoing tags. *)
From FvHttp Require Import HFCacheValidateEx.
Section Witness.
Local Open Scope list_scope.
Definition witness_slot := Slot root_uri HFCacheValidateEx.original true.
Example validated_hit obs :
  serve local_rules user forwarded [HFCacheValidateEx.original;previous]
    [HFCacheValidateEx.original;previous] [HFCacheValidateEx.original]
    reply always_untrusted (fun _ => HFCacheRangeEx.raw) 10 11
    [(HFCacheValidateEx.original,updated)] false [HFCacheValidateEx.original]
    False (fun _ => false) obs witness_slot (s_resp updated).
Proof.
  split.
  - unfold key_matches. rewrite !base_only.
    split; [reflexivity|]. split; [split; [reflexivity|intros; left; reflexivity]|].
    split; [apply conservative_match; reflexivity|].
    split; [split; [intros n N; contradiction|intros K; discriminate]|exact I].
  - left. split.
    + constructor.
      * reflexivity.
      * exact (proj1 (proj2 merge_request)).
      * intros x [<-|[]]. reflexivity.
      * left. exists HFCacheValidateEx.original,t2.
        split; [left; reflexivity|]. split; [reflexivity|].
        right. left. exists [t2;t1]. split; [reflexivity|left; reflexivity].
      * intros x t [<-|[]] T. change (Some t2 = Some t) in T. injection T as <-.
        right. left. exists [t2;t1]. split; [reflexivity|left; reflexivity].
      * intros x lm E _ L. injection E as <-. discriminate.
    + split; [split; [left; reflexivity|intros x [<-|[]]; left; reflexivity]|].
      split.
      * exists updated. split; [split; [exact strong_update|left; reflexivity]|reflexivity].
      * intros n (v & name & I & _). contradiction.
Qed.
End Witness.
