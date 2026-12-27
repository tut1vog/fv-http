(** RFC 9110 §9. Permissions and obligations at the application boundary
    of HFMethod and HFClient. Action and storage evidence comes from the
    application, not from a guessed interpretation of message bytes. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response Conditional Cache HFContext HFStatus
  HFMethod HFTarget HFClient.
Import ListNotations.

Definition support (general : bool) (implemented : bytes -> bool) :=
  general = true -> implemented s_GET = true /\ implemented s_HEAD_c = true.
Theorem server_policy {St} (a : app St) :
  ServerOk a <-> support (a_general a) (a_implemented a).
Proof. reflexivity. Qed.
Theorem optional_methods m :
  get_or_head m = false ->
  (exists f, support true f /\ f m = false) /\
  (exists f, support true f /\ f m = true).
Proof.
  intros N. split.
  - exists get_or_head. split; [intro; split; reflexivity|exact N].
  - exists (fun _ => true). split; [intro; split|]; reflexivity.
Qed.

(** Keep both readings of "non-idempotent requests" exposed.
    The method-based rule is a conservative subrelation. *)
Inductive criterion := ByMethod | ByRequest.
Definition automatic interpretation lv reg who k again q :=
  (who = RProxy ->
    match interpretation with
    | ByMethod => c_idempotent (classify reg (req_method q)) = true
    | ByRequest => proxy_by_request reg k q
    end) /\
  (lv = Should -> proxy_by_request reg k q \/ k_unapplied k = true) /\
  (lv = Should -> again = false).
Theorem method_case lv reg who k again q :
  automatic ByMethod lv reg who k again q <-> MayRetry lv reg who k again q.
Proof. unfold automatic, MayRetry, proxy_by_request. tauto. Qed.
Theorem conservative lv reg who k again q :
  MayRetry lv reg who k again q -> automatic ByRequest lv reg who k again q.
Proof. unfold automatic, MayRetry, proxy_by_request. tauto. Qed.
Theorem distinct_readings lv reg k q :
  k_idempotent k = true -> c_idempotent (classify reg (req_method q)) = false ->
  automatic ByRequest lv reg RProxy k false q /\
  ~ automatic ByMethod lv reg RProxy k false q.
Proof.
  intros K M. destruct (proxy_reading_gap reg k q K M) as [Y N].
  split; [unfold automatic; tauto|rewrite method_case; apply N].
Qed.
Theorem unapplied_insufficient lv reg k q mode again :
  k_idempotent k = false -> c_idempotent (classify reg (req_method q)) = false ->
  ~ automatic mode lv reg RProxy k again q.
Proof.
  intros K M [H _]. specialize (H eq_refl). destruct mode;
    unfold proxy_by_request in *; intuition congruence.
Qed.
Theorem no_second mode reg who k q :
  ~ automatic mode Should reg who k true q.
Proof. intros [_ [_ H]]. specialize (H eq_refl). discriminate. Qed.

Definition reliance lv m (private_agreement_required : Prop) :=
  lv = Should -> In m no_content_methods -> ~ private_agreement_required.
Example no_private_requirement :
  ~ reliance Should s_GET True /\ ~ reliance Should s_HEAD_c True /\
  ~ reliance Should s_DELETE_h True.
Proof. unfold reliance, no_content_methods. simpl. tauto. Qed.

(** Method dimension only. Storage, freshness, cache directives and
    validation remain independent preconditions. *)
Definition reuse_as (prior next : bytes) :=
  get_or_head next = true /\
  (prior = s_GET \/ prior = s_POST_h \/ (prior = s_HEAD_c /\ next = s_HEAD_c)).
Example read_choices :
  reuse_as s_GET s_GET /\ reuse_as s_GET s_HEAD_c /\
  reuse_as s_HEAD_c s_HEAD_c /\ ~ reuse_as s_HEAD_c s_GET /\
  reuse_as s_POST_h s_GET /\ reuse_as s_POST_h s_HEAD_c /\ ~ reuse_as s_POST_h s_POST_h.
Proof. unfold reuse_as. intuition discriminate. Qed.
Theorem unsafe_not_served prior next :
  get_or_head next = false -> ~ reuse_as prior next.
Proof. intros N [Y _]. congruence. Qed.

(** §9.3.3. Bind the Location value to the primary creation and the
    representation to the status and the list of new resources. *)
Definition post_creation lv created primary
    (identifies : bytes -> bytes -> Prop) (describes : bytes -> list bytes -> Prop)
    (r : resp) :=
  lv = Should -> created <> [] ->
    In primary created /\ status r = 201 /\
    (exists loc, values s_location r = [loc] /\ identifies loc primary) /\
    describes (rbody r) created.
Definition see_other (equivalent : Prop) (identifies_existing : bytes -> Prop) r :=
  equivalent /\ status r = 303 /\
  exists loc, values s_location r = [loc] /\ identifies_existing loc.
Theorem primary_location created primary identifies describes r :
  post_creation Should created primary identifies describes r -> created <> [] ->
  exists loc, values s_location r = [loc] /\ identifies loc primary.
Proof. intros P N. exact (proj1 (proj2 (proj2 (P eq_refl N)))). Qed.
Theorem post_redirect_open id loc r :
  status r = 303 -> values s_location r = [loc] -> id loc ->
  see_other True id r.
Proof. intros H L S. split; [exact I|]. split; [exact H|exists loc; auto]. Qed.

(** §9.3.4. Level controls recommendations only. The successful
    validator rule covers all validator fields, including extensions. *)
Definition choose_target lv (service_selects : Prop) method_ :=
  lv = Should -> service_selects -> method_ = s_POST_h.
Definition put_review lv (checked consistent transformed reconfigured
    reconciled rejected sufficient_explanation : Prop) :=
  lv = Should -> checked /\
    (~ consistent -> ((transformed \/ reconfigured) /\ reconciled) \/
                     (rejected /\ sufficient_explanation)).
Definition stored_fields lv q (known : bytes -> bool) (saved_from_request : field -> Prop) :=
  lv = Should -> forall f, In f (req_fields q ++ req_trailers q) ->
    saved_from_request f -> known (lower (fst f)) = true.
Definition put_validator (validator : bytes -> Prop) (q : request) r (unchanged : bytes -> Prop)
    (reflects_new : bytes -> list bytes -> Prop) :=
  is_2xx (status r) = true -> forall n, validator n -> values n r <> [] ->
    unchanged (req_body q) /\ reflects_new n (values n r).
Theorem no_transformed_validator isv q r reflects n :
  put_validator isv q r (fun _ => False) reflects ->
  is_2xx (status r) = true -> isv n -> values n r = [].
Proof.
  intros H S V. destruct (values n r) eqn:E; [reflexivity|].
  exfalso. apply (proj1 (H S n V ltac:(congruence))).
Qed.
Theorem ignore_unknown_trailer q known saved f :
  stored_fields Should q known saved -> In f (req_trailers q) ->
  known (lower (fst f)) = false -> ~ saved f.
Proof.
  intros H T N Y. specialize (H eq_refl f (in_or_app _ _ _ (or_intror T)) Y).
  congruence.
Qed.
Example consistency_choices :
  put_review Should True False True False True False False /\
  put_review Should True False False True True False False /\
  put_review Should True False False False False True True.
Proof. unfold put_review. tauto. Qed.

Inductive redirect_action := Decline | Follow.
Definition on_moved_put (target_valid follow_permitted : Prop) action :=
  match action with Decline => True | Follow => target_valid /\ follow_permitted end.
Example moved_choice :
  on_moved_put True True Follow /\ on_moved_put True True Decline.
Proof. split; simpl; auto. Qed.

Inductive deletion := LikelyPending | EnactedSilently | EnactedWithStatus.
Definition delete_reply lv event r (describes : bytes -> Prop) :=
  lv = Should ->
  match event with
  | LikelyPending => status r = 202
  | EnactedSilently => status r = 204
  | EnactedWithStatus => status r = 200 /\ describes (rbody r)
  end.
Theorem distinct_delete r d :
  delete_reply Should LikelyPending r d ->
  ~ delete_reply Should EnactedSilently r d /\ ~ delete_reply Should EnactedWithStatus r d.
Proof. unfold delete_reply. intros H. specialize (H eq_refl). intuition congruence. Qed.
