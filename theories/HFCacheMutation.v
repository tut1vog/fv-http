(** RFC 9111 §§4, 4.4. A received response acts on the old variants
    before optional insertion. Targets are resolved as in [original].
    The observed request table uses one fresh id per transaction. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Spec Conditional Cache HFContext HFMethod
  HFUri HFOrigin HFCacheRangeInvalidation HFCachePolicyStore HFCachePolicyUse
  HFCacheCompletion HFCacheDuties.
Import ListNotations.

Definition insert p q response t (candidate : option insertion) old final :=
  match candidate with
  | None => final = old
  | Some i =>
      ask i = q /\ reply i = response /\ save p i /\
      identity (admitted_slot i) = t /\ final = admitted_slot i :: old
  end.

Record received p (requests : nat -> request) id response history t others
    before old candidate final : Prop := Received {
  observed : In (Return id) history;
  ordered_replies : through (methods (impl p)) (fun n => req_method (requests n)) history;
  resolved : ident_of (parse_ref (req_target (requests id))) = Some t;
  consistent : Forall coherent before;
  apply_write : HFCacheRangeInvalidation.event (methods (impl p))
    (req_method (requests id)) (status response) t others before old;
  retain_after : insert p (requests id) response t candidate old final
}.

Section Receipt.
Variables (p : policy_set) (requests : nat -> request) (id : nat) (response : resp)
  (history : list HFCachePolicyUse.event) (t : ident) (others : list ident)
  (before old : list slot) (candidate : option insertion) (final : list slot).
Hypothesis step : received p requests id response history t others before old candidate final.

Theorem write_order prefix suffix :
  history = prefix ++ Reply id :: suffix ->
  c_safe (classify (methods (impl p)) (req_method (requests id))) = false ->
  exists earlier middle later, prefix = earlier ++
    HFCachePolicyUse.Forward id :: middle ++ Return id :: later.
Proof. destruct step as [_ W _ _ _ _]. exact (W prefix id suffix). Qed.

Theorem consistent_after : Forall coherent final.
Proof.
  destruct step as [_ _ R C E I]. pose proof (coherent_after _ _ _ E C) as K.
  destruct candidate as [i|]; cbn [insert] in I.
  - destruct I as (Q & _ & [S _] & T & ->). constructor; [|exact K].
    apply saved_exchange in S. destruct S as (_ & _ & _ & _ & U).
    unfold coherent. rewrite <- U,Q,T. exact R.
  - now rewrite I.
Qed.

(** Any unmarked target in the final cache must be the new response.
    No assumptions about method, Vary or freshness of old copies. *)
Theorem surviving_target s :
  c_safe (classify (methods (impl p)) (req_method (requests id))) = false ->
  200 <= status response < 400 ->
  In s final -> identity s = t ->
  (exists i, candidate = Some i /\ s = admitted_slot i /\ save p i) \/
  invalid s = true.
Proof.
  destruct step as [_ _ _ _ E I]. intros U N A T.
  assert (K : In s old -> invalid s = true).
  { intros J. eapply every_variant; [exact E|apply non_error; auto|exact J|exact T]. }
  destruct candidate as [i|]; cbn [insert] in I.
  - destruct I as (_ & _ & S & _ & ->). destruct A as [L|L].
    + left. exists i. auto.
    + right. auto.
  - rewrite I in A. auto.
Qed.

Theorem subsequent_use e s b a :
  c_safe (classify (methods (impl p)) (req_method (requests id))) = false ->
  200 <= status response < 400 ->
  action p final (Serve e s b a) -> identity s = t ->
  (exists i, candidate = Some i /\ s = admitted_slot i /\ save p i) \/
  verified e s (result_fields e).
Proof.
  intros U N [I [_ [P _]]] T. destruct (surviving_target s U N I T) as [H|H].
  - now left.
  - right. eapply prior_invalidation; eauto.
Qed.
End Receipt.

From FvHttp Require Import HFCacheRangeEx HFCachePolicyEx HFCacheAgeEx.
Local Definition sample_policy := PolicySet client standard (test_rules local_cache) [] [].
Local Definition post_at u := mkRequest s_POST_h u (1,1) [] [] [].
Local Definition post_history := [HFCachePolicyUse.Forward 0; Return 0; Reply 0].

Example wrong_target :
  ~ original (post_at uri) (mkResp 200 [] [])
    (mkSt (s_uri (value c)) s_POST_h [] 200 [] 0 1).
Proof. intros (_ & _ & _ & _ & E). discriminate. Qed.

Example post_without_storage :
  received sample_policy (fun _ => post_at uri) 0 (mkResp 204 [] [])
    post_history root_uri [second_uri;other_uri] [a;b;c;d]
    [mark b;mark c;d] None [mark b;mark c;d].
Proof.
  constructor.
  - right. left. reflexivity.
  - intros [|x [|y [|z [|w l]]]] n tail E _; try discriminate.
    injection E as X Y L M. subst. exists [],[],[]. reflexivity.
  - reflexivity.
  - exact normalized_keys.
  - exact mark_or_evict.
  - reflexivity.
Qed.
