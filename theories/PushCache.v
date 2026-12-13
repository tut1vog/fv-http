(** * Storing pushed responses (RFC 9113 §8.4, RFC 9114 §4.6)

    Both documents say the same thing: "Pushed responses that are
    cacheable (see Section 3 of [CACHING]) can be stored by the client,
    if it implements an HTTP cache", and "Pushed responses that are not
    cacheable MUST NOT be stored by any HTTP cache."

    So the storage decision for a pushed response is RFC 9111's own
    [Cache.may_store], with the promised request in the role of the
    request.  This file states that, and shows that the push layers
    already pass the one condition of [may_store] that depends on the
    request alone: a promise is accepted only for GET or HEAD, which is
    exactly [may_store]'s method check.  What remains of the decision is
    about the response, the same as for any other response. *)

From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Spec Conditional Cache.
From FvHttp Require H2Frame H2Msg H2Push H3Push.
Import ListNotations.

(** [m] and [q] are the method and the fields of the promised request
    (from PUSH_PROMISE); [status] and [fs] those of the pushed response. *)
Definition store_pushed (c : cache_cfg) (m : bytes) (q : list field)
  (status : nat) (fs : list field) : bool :=
  may_store c m status q fs.

(** "MUST NOT be stored": a response RFC 9111 would not store is not
    stored when it arrives by push either. *)
Theorem uncacheable_pushed_not_stored c m q status fs :
  may_store c m status q fs = false -> store_pushed c m q status fs = false.
Proof. exact (fun H => H). Qed.

(** "can be stored": and push adds no condition of its own. *)
Theorem cacheable_pushed_may_be_stored c m q status fs :
  may_store c m status q fs = true -> store_pushed c m q status fs = true.
Proof. exact (fun H => H). Qed.

Theorem pushed_no_store_not_stored c m q status fs :
  resp_no_store c status (cc_view (cc fs)) = true \/ v_no_store (cc_view (cc q)) = true ->
  store_pushed c m q status fs = false.
Proof. apply no_store_not_stored. Qed.

(** The push layers' "safe and cacheable" method check is RFC 9111's. *)
Theorem safe_cacheable_is_get_or_head m :
  H2Push.safe_cacheable m = get_or_head m.
Proof. reflexivity. Qed.

(** HTTP/2: a promise the client accepted names GET or HEAD. *)
Theorem h2_accepted_promise_is_get_or_head p promised fs :
  H2Push.promised_verdict p promised fs = H2Frame.VAccept ->
  exists r, H2Msg.accept p fs [] [] = Some r /\ get_or_head (H2Msg.q_method r) = true.
Proof.
  unfold H2Push.promised_verdict. destruct (H2Msg.accept p fs [] []) as [r|]; [|discriminate].
  destruct (H2Push.safe_cacheable (H2Msg.q_method r)) eqn:S; cbn; [|discriminate].
  intros _. exists r. split; [reflexivity|]. rewrite <- safe_cacheable_is_get_or_head. exact S.
Qed.

(** HTTP/3: the same, for what a server may push. *)
Theorem h3_pushable_is_get_or_head m fs tr :
  H3Push.pushable m fs tr = true -> get_or_head m = true.
Proof.
  unfold H3Push.pushable. intros H. apply andb_prop in H as [H _].
  rewrite <- safe_cacheable_is_get_or_head. exact H.
Qed.

(** And conversely an unsafe promised method can never be stored, even
    by a client that accepted the promise against the rules. *)
Theorem unsafe_promise_never_stored c m q status fs :
  H2Push.safe_cacheable m = false -> store_pushed c m q status fs = false.
Proof.
  intros S. apply not_true_iff_false. intros H.
  apply store_only_get_head in H. rewrite <- safe_cacheable_is_get_or_head, S in H.
  discriminate.
Qed.
