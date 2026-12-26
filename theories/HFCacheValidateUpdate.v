(** RFC 9111 §§4.3.2-5. Identify the entries actually updated by
    validation. An absent validator and an unmatched one are different. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec H1Ser Conditional Cache CacheMore HFContext
  HFCacheRangeHeaders HFCacheValidate HFCacheValidateRequest.
Import ListNotations.

(** Stable filtering by a semantic predicate, preserving multiplicity.
    The candidate set for a 304 excludes the final freshness requirement. *)
Inductive restrict (P : stored -> Prop) : list stored -> list stored -> Prop :=
| none : restrict P [] []
| use_it s xs ys : P s -> restrict P xs ys -> restrict P (s :: xs) (s :: ys)
| skip_it s xs ys : ~ P s -> restrict P xs ys -> restrict P (s :: xs) ys.

Theorem restricted P xs ys s :
  restrict P xs ys -> (In s ys <-> In s xs /\ P s).
Proof. intros R. induction R; cbn [In]; intuition; congruence. Qed.

(** Strength is checked independently for ETag and Last-Modified.
    Confidence concerns the Date and Last-Modified clocks of a message. *)
Definition strong_time c confidence fs :=
  match cache_date_field c s_last_modified fs, cache_date_field c s_date fs with
  | Some lm, Some d => confidence fs && (S lm <=? d)
  | _, _ => false
  end.

Definition has_strong c confidence fs :=
  (match resp_etag fs with Some t => negb (weak t) | None => false end) ||
  strong_time c confidence fs.

Definition any_validator c fs :=
  is_some (resp_etag fs) || is_some (cache_date_field c s_last_modified fs).

Definition tags_match (cmp : etag -> etag -> bool) a b :=
  match resp_etag a, resp_etag b with
  | Some x, Some y => cmp x y
  | _, _ => false
  end.

Definition times_match c a b :=
  match cache_date_field c s_last_modified a, cache_date_field c s_last_modified b with
  | Some x, Some y => x =? y
  | _, _ => false
  end.

Definition strong_match c confidence fs s :=
  tags_match strong_cmp fs (s_resp s) ||
  (strong_time c confidence fs && strong_time c confidence (s_resp s) &&
    times_match c fs (s_resp s)).

Definition weak_match c fs s :=
  tags_match weak_cmp fs (s_resp s) || times_match c fs (s_resp s).

Definition unvalidated c pool :=
  match pool with
  | [s] => if any_validator c (s_resp s) then [] else [s]
  | _ => []
  end.

(** A tie in Date does not impose an ordering by cache insertion,
    memory address, or any particular storage convention. *)
Inductive latest c : list stored -> list stored -> Prop :=
| no_weak : latest c [] []
| best xs x : In x xs ->
    (forall y, In y xs -> date_value c y <= date_value c x) ->
    latest c xs [x].

Theorem latest_exists c xs : latest c xs (opt_list (newest c xs)).
Proof.
  destruct (newest c xs) as [s|] eqn:N.
  - apply best; [eapply newest_in|eapply newest_max]; eassumption.
  - destruct xs as [|x xs]; [constructor|]. cbn [newest] in N.
    destruct (newest c xs) as [y|]; [destruct (_ <=? _)|]; discriminate.
Qed.

Definition targets c confidence fs pool hits :=
  if has_strong c confidence fs then
    hits = filter (strong_match c confidence fs) pool
  else if any_validator c fs then
    latest c (filter (weak_match c fs) pool) hits
  else hits = unvalidated c pool.

Theorem strong_exactly c confidence fs pool hits s :
  targets c confidence fs pool hits -> has_strong c confidence fs = true ->
  (In s hits <-> In s pool /\ strong_match c confidence fs s = true).
Proof. unfold targets. intros H S. rewrite S in H. subst. apply filter_In. Qed.

Theorem no_strong_fallback c confidence fs pool hits :
  targets c confidence fs pool hits -> has_strong c confidence fs = true ->
  (forall s, In s pool -> strong_match c confidence fs s = false) ->
  hits = [].
Proof.
  intros H S M. destruct hits as [|x xs]; [reflexivity|].
  destruct (proj1 (strong_exactly _ _ _ _ _ x H S) (or_introl eq_refl)) as [I E].
  rewrite (M _ I) in E. discriminate.
Qed.

Theorem weak_latest c confidence fs pool hits s :
  targets c confidence fs pool hits ->
  has_strong c confidence fs = false -> any_validator c fs = true ->
  In s hits ->
  hits = [s] /\ In s pool /\ weak_match c fs s = true /\
  forall x, In x pool -> weak_match c fs x = true -> date_value c x <= date_value c s.
Proof.
  unfold targets. intros T S A I. rewrite S, A in T.
  inversion T as [|xs x X R]; subst; [contradiction|].
  destruct I as [<-|[]]. apply filter_In in X as [P M]. repeat split; try assumption.
  intros y Y H. apply R, filter_In. auto.
Qed.

Theorem bare_singleton c confidence fs pool hits s :
  targets c confidence fs pool hits ->
  has_strong c confidence fs = false -> any_validator c fs = false ->
  In s hits -> pool = [s] /\ any_validator c (s_resp s) = false.
Proof.
  unfold targets. intros T S A. rewrite S, A in T. subst hits.
  destruct pool as [|x [|y xs]]; [intros []| |intros []].
  unfold unvalidated. destruct (any_validator c (s_resp x)) eqn:B; [intros []|].
  intros [<-|[]]. auto.
Qed.

Definition refreshed p fs s sent received :=
  mkSt (s_uri s) (s_req_method s) (s_req s) (s_status s)
    (refresh p (s_resp s) fs) sent received.

(** [db] is the pre-update cache. [changes] is exactly the ordered list
    of old/new pairs to replace. Entries not selected stay unchanged. *)
Record validation r uri m q db response confidence (policy : stored -> field_policy)
    sent received pool hits changes : Prop := Validation {
  not_modified : status response = 304;
  elapsed_request : sent <= received;
  choose_candidates : restrict (initial r uri m q) db pool;
  use_validators : targets (config r) confidence (rfields response) pool hits;
  field_rules : forall s, In s hits -> refresh_ok (policy s) (rfields response);
  changes_exact : changes =
    map (fun s => (s,refreshed (policy s) (rfields response) s sent received)) hits
}.

Theorem each_updated r u m q db reply clock policy sent received pool hits changes s :
  validation r u m q db reply clock policy sent received pool hits changes ->
  In s hits -> In (s,refreshed (policy s) (rfields reply) s sent received) changes.
Proof.
  intros [_ _ _ _ _ ->] I. apply in_map_iff. exists s. auto.
Qed.

Theorem changed_only r u m q db reply clock policy sent received pool hits changes s s' :
  validation r u m q db reply clock policy sent received pool hits changes ->
  In (s,s') changes ->
  In s hits /\ s_resp s' = refresh (policy s) (s_resp s) (rfields reply) /\
  s_req_time s' = sent /\ s_resp_time s' = received.
Proof.
  intros [_ _ _ _ _ ->] I. apply in_map_iff in I as [x [E X]].
  injection E as <- <-. auto.
Qed.

Theorem only_initial c confidence fs pool hits s :
  targets c confidence fs pool hits -> In s hits -> In s pool.
Proof.
  intros H I. destruct (has_strong c confidence fs) eqn:S.
  - exact (proj1 (proj1 (strong_exactly _ _ _ _ _ _ H S) I)).
  - destruct (any_validator c fs) eqn:A.
    + exact (proj1 (proj2 (weak_latest _ _ _ _ _ _ H S A I))).
    + destruct (bare_singleton _ _ _ _ _ _ H S A I) as [-> _]. left. reflexivity.
Qed.

Theorem changed_applicable r u m q db reply clock policy sent received pool hits changes s :
  validation r u m q db reply clock policy sent received pool hits changes ->
  In s hits -> In s db /\ initial r u m q s.
Proof.
  intros [_ _ R T _ _] I. apply (restricted _ _ _ _ R). eapply only_initial; eassumption.
Qed.

(** Completion of the combined client/cache If-None-Match request.
    The response below is the selected representation before hop-specific
    rewriting. The caller supplies its actual stored body. *)
Definition cache_only_tag client reply tag :=
  status reply = 304 /\ resp_etag (rfields reply) = Some tag /\
  existsb (weak_cmp tag) client = false.

Definition answer_304 (complete : stored -> bytes -> Prop) (data : stored -> bytes) client reply changes output :=
  forall t, cache_only_tag client reply t ->
  exists s s', In (s,s') changes /\
    (exists v, stored_etag s = Some v /\ weak_cmp t v = true) /\
    complete s (data s) /\ output = mkResp 200 (s_resp s') (data s).

Theorem needs_full complete data client reply changes output tag :
  answer_304 complete data client reply changes output -> cache_only_tag client reply tag ->
  status output = 200 /\ exists s s', In (s,s') changes /\
    rfields output = s_resp s' /\ rbody output = data s.
Proof.
  intros H T. destruct (H _ T) as (s & s' & I & _ & _ & ->).
  split; [reflexivity|]. exists s,s'. auto.
Qed.

(** The content-bearing full-response branch excludes 304 and the
    exceptional 5xx paths. Store only if ordinary admission allows it. *)
Inductive action := UseFull (reply : resp) (keep : bool)
  | RelayError (reply : resp) | Retry | UsePrevious (s : stored) | TreatAsFailure.

Inductive outcome (can_store : resp -> Prop) (stale_allowed : stored -> Prop)
    (has_content : resp -> Prop) (reply : resp) : action -> Prop :=
| full keep : has_content reply -> status reply <> 304 ->
    ~ (500 <= status reply < 600) ->
    (keep = true -> can_store reply) ->
    outcome can_store stale_allowed has_content reply (UseFull reply keep)
| error_forward : 500 <= status reply < 600 ->
    outcome can_store stale_allowed has_content reply (RelayError reply)
| failed : 500 <= status reply < 600 ->
    outcome can_store stale_allowed has_content reply TreatAsFailure
| retry : 500 <= status reply < 600 ->
    outcome can_store stale_allowed has_content reply Retry
| previous s : 500 <= status reply < 600 -> stale_allowed s ->
    outcome can_store stale_allowed has_content reply (UsePrevious s).

Theorem full_used can_store allowed body reply act :
  outcome can_store allowed body reply act -> ~ (500 <= status reply < 600) ->
  exists keep, act = UseFull reply keep /\ (keep = true -> can_store reply).
Proof. intros H N. inversion H; subst; try contradiction; eauto. Qed.

Theorem store_optional can_store allowed body reply :
  body reply -> status reply <> 304 -> ~ (500 <= status reply < 600) -> can_store reply ->
  outcome can_store allowed body reply (UseFull reply false) /\
  outcome can_store allowed body reply (UseFull reply true).
Proof.
  intros B N S A. split; apply full; auto.
Qed.

Theorem server_failure can_store allowed body reply s :
  500 <= status reply < 600 -> allowed s ->
  outcome can_store allowed body reply (RelayError reply) /\
  outcome can_store allowed body reply Retry /\
  outcome can_store allowed body reply (UsePrevious s).
Proof. intros S A. split; [constructor|split; constructor]; assumption. Qed.

(** Validated field equivalence may use parsed dates or numeric values.
    If the field is present in HEAD, a stored value must be present. *)
Definition same_header (eq : bytes -> list bytes -> list bytes -> Prop) head s n :=
  let a := field_values n head in let b := field_values n (s_resp s) in
  a = [] \/ (b <> [] /\ eq n a b).

Definition head_matches eq head s :=
  forall n, In n [s_etag;s_last_modified;s_content_length] -> same_header eq head s n.

Inductive effect := Updated (s : stored) | Stale | Invalidated | Untouched.

Definition head_effect eq head s policy sent received (why : Prop) what :=
  ((head_matches eq head s /\
    what = Updated (refreshed policy head s sent received)) \/
   (~ head_matches eq head s /\ (what = Stale \/ what = Invalidated)) \/ why) /\
  (forall s', what = Updated s' ->
    refresh_ok policy head /\ s' = refreshed policy head s sent received).

Definition head_batch r uri q db reply eq (policy : stored -> field_policy)
    sent received (why : stored -> Prop) (effects : stored -> effect) :=
  status reply = 200 /\ sent <= received /\
  forall s, In s db -> s_req_method s = s_GET ->
    usable r uri s_HEAD_c q s ->
    head_effect eq (rfields reply) s (policy s) sent received (why s) (effects s).

Theorem head_agrees eq head s p sent received act :
  head_effect eq head s p sent received False act ->
  head_matches eq head s -> act = Updated (refreshed p head s sent received).
Proof. unfold head_effect. tauto. Qed.

Theorem head_conflict eq head s p sent received act :
  head_effect eq head s p sent received False act ->
  ~ head_matches eq head s -> act = Stale \/ act = Invalidated.
Proof. unfold head_effect. tauto. Qed.

Theorem head_updated eq head s p sent received why s' :
  head_effect eq head s p sent received why (Updated s') ->
  s_resp s' = refresh p (s_resp s) head.
Proof.
  intros [_ H]. destruct (H s' eq_refl) as [_ ->]. reflexivity.
Qed.

(** Link the union on the outgoing wire with an actual 304 update. The
    updated metadata is used before normal per-hop field generation. *)
Definition union_exchange r trusted q db client forwarded reply clock policy
    sent received pool hits changes complete data output :=
  combined_request (config r) trusted q db client forwarded /\
  validation r (req_target forwarded) (req_method forwarded) (req_fields forwarded)
    (map metadata db) reply clock policy sent received pool hits changes /\
  answer_304 complete data client reply changes output.

Theorem union_reuses_update r trusted q db client forwarded reply clock policy
    sent received pool hits changes complete data output tag :
  union_exchange r trusted q db client forwarded reply clock policy
    sent received pool hits changes complete data output ->
  cache_only_tag client reply tag ->
  status output = 200 /\
  exists h, In h db /\ In (metadata h) hits /\
    rfields output = refresh (policy (metadata h)) (s_resp (metadata h)) (rfields reply) /\
    rbody output = data (metadata h).
Proof.
  intros [_ [V A]] T.
  destruct (needs_full _ _ _ _ _ _ _ A T) as [S (s & s' & I & F & D)].
  destruct (changed_only _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V I) as [H [U _]].
  destruct (changed_applicable _ _ _ _ _ _ _ _ _ _ _ _ _ _ V H) as [B _].
  apply in_map_iff in B as [h [<- M]]. split; [exact S|]. exists h. intuition congruence.
Qed.
