(** RFC 9111 §§3, 3.2, 4, 4.3.3-4, 5.2.2.5, 5.2.2.7.
    A conservative composition for the standard directives. Intermediate
    headers are logical values, not permission to persist any bytes. *)
From Stdlib Require Import List Bool Arith.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache HFUri HFContext
  HFCacheStorage HFCacheRangeHeaders HFCacheRangeInvalidation
  HFCacheValidate HFCacheValidateUpdate HFCachePolicyStore HFCachePolicyUse.
Import ListNotations String.StringSyntax.

(** The observed 304 itself has status 304, while the merged entry keeps
    the stored status. Never borrow the latter's must-understand support. *)
Definition persist304 impl r reply updated policy ignore304 reason304 ignore reason kept :=
  status reply = 304 /\
  disposition (config r) 304 (cc_view (cc (rfields reply))) ignore304 reason304 /\
  enforced (cc_view (cc (rfields reply))) ignore304 = false /\
  limited (config r) (rfields reply) kept /\
  storage_ok policy (s_resp updated) /\
  kept = store_headers policy (s_resp updated) /\
  admission impl standard r updated kept ignore reason.

Theorem blocked304 impl r reply updated policy i why j why' kept :
  Cache.has d_no_store (cc (rfields reply)) = true ->
  override_ready (config r) 304 (cc_view (cc (rfields reply))) = false ->
  ~ persist304 impl r reply updated policy i why j why' kept.
Proof.
  intros H N [_ [D [E _]]].
  rewrite (no_unearned_override _ _ _ _ _ D N) in E.
  change (Cache.has d_no_store (cc (rfields reply)) = false) in E. congruence.
Qed.

Theorem merged_private impl r reply updated policy i why j why' kept v n :
  persist304 impl r reply updated policy i why j why' kept ->
  k_shared (config r) = true ->
  In (mkDir d_private (Some v)) (cc (s_resp updated)) ->
  In n (list_elems [v]) -> field_values (lower n) kept = [].
Proof.
  intros [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [P _]]]]]]]]]]].
  apply base_only in P. exact (qualified_removed _ _ _ _ _ P).
Qed.

(** The caller fixes the entire exchange. Only the changed pair supplies
    the logical output headers before any downstream rewriting. *)
Section NotModified.
Variable r : rules.
Variable u m : bytes.
Variable q : list field.
Variable db : list stored.
Variable reply : resp.
Variable confidence : list field -> bool.
Variable policies : stored -> field_policy.
Variable sent received : nat.
Variable pool hits : list stored.
Variable changes : list (stored * stored).

Definition validated_headers s out :=
  exists updated,
    success304 r u m q db reply confidence policies sent received
      pool hits changes s updated /\ out = s_resp updated.

Definition reuse304 obs s out :=
  validated_headers s out /\
  permission_to_use standard r u m q validated_headers obs s out.

Theorem refreshed_output obs s out :
  reuse304 obs s out ->
  status reply = 304 /\ In (value s) hits /\
  out = refresh (policies (value s)) (s_resp (value s)) (rfields reply).
Proof.
  intros [[updated [[V C] ->]] _].
  destruct (changed_only _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V C) as [H [E _]].
  split; [exact (not_modified _ _ _ _ _ _ _ _ _ _ _ _ _ V)|auto].
Qed.

(** Eviction is always possible. A surviving copy derives from that
    same pair. Storage does not depend on serving the current client. *)
Definition post304 impl s policy i why j why' (next : option (list field)) :=
  exists updated,
    success304 r u m q db reply confidence policies sent received
      pool hits changes s updated /\
    match next with
    | None => True
    | Some kept => persist304 impl r reply updated policy i why j why' kept
    end.

Theorem new_private_removes_old impl s policy i why j why' kept v n :
  post304 impl s policy i why j why' (Some kept) ->
  k_shared (config r) = true ->
  In (mkDir d_private (Some v)) (cc (rfields reply)) ->
  In n (list_elems [v]) -> field_values (lower n) kept = [].
Proof.
  intros [updated [_ [_ [_ [_ [P _]]]]]]. exact (qualified_removed _ _ _ _ _ P).
Qed.
End NotModified.

(** 5xx does not establish successful validation. Use the same entry,
    clock and outgoing fields in the fallback as in the ordinary gate. *)
Definition fallback5xx r u m q obs s out reply :=
  outcome (fun _ => False)
    (fun st => st = value s /\
      permission_to_use standard r u m q (fun _ _ => False) obs s out)
    (fun _ => False) reply (UsePrevious (value s)).

Theorem fallback_iff r u m q obs s out reply :
  fallback5xx r u m q obs s out reply <->
  500 <= status reply < 600 /\
  permission_to_use standard r u m q (fun _ _ => False) obs s out.
Proof.
  split.
  - intros H. inversion H; subst. tauto.
  - intros [E A]. apply previous; auto.
Qed.

Theorem fallback_no_cache r u m q obs s out reply :
  In (mkDir d_no_cache None) (cc (s_resp (value s))) ->
  ~ fallback5xx r u m q obs s out reply.
Proof.
  intros N F. apply fallback_iff in F as [_ A].
  exact (repeated_no_cache _ _ _ _ _ _ _ _ A N).
Qed.

Theorem fallback_checked r u m q obs s out reply :
  fallback5xx r u m q obs s out reply ->
  500 <= status reply < 600 /\ invalid s = false /\
  k_clock (config r) = true /\
  exists n, field_values s_age out = [HFCacheAge.wire n].
Proof.
  intros H. apply fallback_iff in H as [E A].
  split; [assumption|].
  split; [destruct A as [_ [F|[B _]]]; tauto|].
  split.
  - destruct (k_clock (config r)) eqn:C; [reflexivity|].
    exact (False_rect _ (no_clock _ _ _ _ _ _ _ _ _ A C)).
  - eapply age_required; [exact A|tauto].
Qed.

(** A name absent on the 304 can still be present in the intermediate
    result, so filtering only the newly received fields is insufficient. *)
Local Open Scope string_scope.
Example inherited_field (p : field_policy) :
  field_values (B "x") (refresh p [(B "X", B "old")]
    [(s_cache_control, B "private=""X""")]) = [B "old"].
Proof. rewrite retained; [reflexivity|right; reflexivity]. Qed.
