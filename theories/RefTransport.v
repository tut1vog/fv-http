(** The socket adapter reuses a connection conservatively even for
    responses that are bodiless because of their status or method. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import RefClient RefJoint RefOutbound.
Import ListNotations.

Definition unsafe_reuse r :=
  let fs := rsp_fields r in
  negb (is_nil_list (field_values s_transfer_encoding fs)) &&
    (negb (is_nil_list (field_values s_content_length fs)) || (snd (rsp_version r) =? 0)).
Lemma reuse_guard r : unsafe_reuse r = false ->
  ~ Suspect (snd (rsp_version r)) (rsp_fields r).
Proof.
  unfold unsafe_reuse, Suspect. destruct (field_values s_transfer_encoding _) as [|x xs];
    [intros _ [H _]; contradiction|].
  destruct (field_values s_content_length _) as [|y ys]; [|discriminate].
  intros F [_ [H|H]]; [contradiction|rewrite H in F; discriminate].
Qed.
Lemma paced_duplex k a e o b ev : Duplex k a e o b -> receives k ev o b ->
  Duplex (paced_client k ev) a e o b.
Proof.
  intros D R. destruct ev; cbn [paced_client]; try (apply Peer; assumption).
  destruct (may_start k); [apply Peer; assumption|exact D].
Qed.

Lemma unsafe_suspect r :
  unsafe_reuse r = true <-> Suspect (snd (rsp_version r)) (rsp_fields r).
Proof.
  split.
  - unfold unsafe_reuse, Suspect.
    destruct (field_values s_transfer_encoding _) as [|x xs]; [discriminate|].
    destruct (field_values s_content_length _) as [|y ys].
    + cbn [is_nil_list negb andb orb]. intros H. split; [discriminate|right; now apply Nat.eqb_eq].
    + intros _. split; [discriminate|left; discriminate].
  - intros S. destruct (unsafe_reuse r) eqn:E; [reflexivity|].
    exfalso. exact (reuse_guard r E S).
Qed.

(** Poll adds at most one entry. Only that entry can schedule Abort.
    Return it to the socket loop even if the connection is now closed. *)
Definition guarded_poll k :=
  let t := paced_client k Poll in
  let fresh := nth_error (c_got t) (length (c_got k)) in
  match fresh with
  | Some (_,r) => (if unsafe_reuse r then paced_client t Abort else t, fresh)
  | None => (t, None)
  end.

Lemma poll_log k : let t := paced_client k Poll in
  c_got t = c_got k \/ exists r, c_got t = c_got k ++ [(c_owner k,r)].
Proof.
  cbn [paced_client]. unfold client.
  destruct (c_mode k); try (left; reflexivity);
    unfold poll; destruct (c_wait k); try (left; reflexivity);
    destruct (client_says _ _ _ _); try (left; reflexivity); right; eexists; reflexivity.
Qed.

Theorem guarded_delivery k i r :
  snd (guarded_poll k) = Some (i,r) <->
  c_got (paced_client k Poll) = c_got k ++ [(i,r)].
Proof.
  unfold guarded_poll.
  assert (A : forall a, nth_error (c_got k ++ [a]) (length (c_got k)) = Some a).
  { intros a. rewrite nth_error_app2 by reflexivity. rewrite Nat.sub_diag. reflexivity. }
  split.
  - destruct (poll_log k) as [E|[s E]]; rewrite E.
    + rewrite (proj2 (nth_error_None _ _) (Nat.le_refl _)). discriminate.
    + rewrite A. intros [= <- <-]. reflexivity.
  - intros E. rewrite E,A. reflexivity.
Qed.

Theorem guarded_abort k i r :
  c_got (paced_client k Poll) = c_got k ++ [(i,r)] ->
  Suspect (snd (rsp_version r)) (rsp_fields r) ->
  guarded_poll k = (paced_client (paced_client k Poll) Abort, Some (i,r)) /\
  (c_mode (fst (guarded_poll k)) = MClosed \/ c_mode (fst (guarded_poll k)) = MSwitched).
Proof.
  intros E S. apply unsafe_suspect in S.
  unfold guarded_poll. rewrite E, nth_error_app2 by reflexivity.
  rewrite Nat.sub_diag. cbn [nth_error]. rewrite S. split; [reflexivity|].
  remember (paced_client k Poll) as t. cbn [fst paced_client]. unfold client.
  destruct (c_mode t) eqn:M; [left|left|left|right]; try reflexivity; exact M.
Qed.

Theorem guarded_duplex k a e o b : Duplex k a e o b ->
  Duplex (fst (guarded_poll k)) a e o b.
Proof.
  intros D. pose proof (paced_duplex _ _ _ _ _ Poll D I) as T.
  unfold guarded_poll. destruct (nth_error _ _) as [[i r]|]; [|exact T].
  destruct (unsafe_reuse r); [exact (paced_duplex _ _ _ _ _ Abort T I)|exact T].
Qed.

Theorem guarded_run k : KRun ua k (fst (guarded_poll k)).
Proof.
  assert (R : KRun ua k (paced_client k Poll)).
  { destruct (client_step k Poll) as [E|S].
    - change (KRun ua k (client k Poll)). rewrite E. constructor.
    - eapply KR_step; [constructor|exact S]. }
  unfold guarded_poll. destruct (nth_error _ _) as [[i r]|]; [|exact R].
  destruct (unsafe_reuse r); [|exact R].
  destruct (client_step (paced_client k Poll) Abort) as [E|S].
  - cbn [fst]. change (KRun ua k (client (paced_client k Poll) Abort)).
    rewrite E. exact R.
  - eapply KR_step; [exact R|exact S].
Qed.

Theorem guarded_no_reuse k i r t :
  snd (guarded_poll k) = Some (i,r) ->
  Suspect (snd (rsp_version r)) (rsp_fields r) ->
  KRun ua (fst (guarded_poll k)) t ->
  c_sent t = c_sent k /\ c_mode t <> MSend.
Proof.
  intros E S R. apply guarded_delivery in E.
  destruct (guarded_abort _ _ _ E S) as [A M].
  destruct (client_shut ua (fst (guarded_poll k)) t ltac:(destruct M; congruence) R) as [C N].
  split; [|exact N]. rewrite C,A. cbn [fst paced_client].
  rewrite !no_start by discriminate. reflexivity.
Qed.
