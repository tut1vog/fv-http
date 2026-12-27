(** RFC 9111 §§5.2.1.5, 5.2.2.3, 5.2.2.5.
    One immediate exchange. Observations range over all fragments and
    copies, including metadata. No assumption that cleanup succeeds. *)
From Stdlib Require Import Bool Arith.
From FvHttp Require Import Cache.

Definition paired (v : ccv) (justified_omission : Prop) :=
  v_must_understand v = true ->
  v_no_store v = true \/ justified_omission.

(** The status list certifies both understanding and conformance. *)
Definition override_ready c status v :=
  mu_active c v && mu_status_ok c status.

Definition disposition c status v (ignore : bool) (justified_retention : Prop) :=
  (ignore = true -> override_ready c status v = true) /\
  (override_ready c status v = true -> v_no_store v = true ->
   ignore = true \/ justified_retention).

Definition enforced v ignore := v_no_store v && negb ignore.

Theorem normal_choice c status v :
  disposition c status v (override_ready c status v) False /\
  enforced v (override_ready c status v) = resp_no_store c status v.
Proof. unfold disposition. intuition. Qed.

Theorem no_unearned_override c status v ignore reason :
  disposition c status v ignore reason ->
  override_ready c status v = false -> enforced v ignore = v_no_store v.
Proof.
  intros [H _] F. destruct ignore.
  - specialize (H eq_refl). congruence.
  - unfold enforced. apply andb_true_r.
Qed.

Theorem justified_stricter c status v :
  override_ready c status v = true -> v_no_store v = true ->
  disposition c status v false True /\ enforced v false = true /\
  ~ disposition c status v false False.
Proof.
  intros H V. unfold disposition, enforced. rewrite V.
  split; [intuition discriminate|]. split; [reflexivity|].
  intros [_ D]. destruct (D H eq_refl); [discriminate|contradiction].
Qed.

Inductive source := ImmediateRequest | NewResponse | PriorHit.
Record observation := {
  origin : source;
  deliberate_disk_write : Prop;
  forwarded_in_memory : nat -> Prop;
  cleanup_attempt : nat -> Prop;
  reused_for_another : Prop
}.

(** prompt t u is supplied by the execution environment. u must be an
    earliest feasible best-effort attempt for this copy after forwarding
    at t. Simultaneous timestamps permit coarse clocks. *)
Definition respectful (prompt : nat -> nat -> Prop) (o : observation) :=
  ~ deliberate_disk_write o /\
  forall t, forwarded_in_memory o t ->
    exists u, t <= u /\ prompt t u /\ cleanup_attempt o u.

Definition fragment (qblock rblock : bool) prompt o : Prop :=
  match origin o with
  | PriorHit => True
  | ImmediateRequest => qblock || rblock = true -> respectful prompt o
  | NewResponse =>
      (qblock || rblock = true -> respectful prompt o) /\
      (rblock = true -> ~ reused_for_another o)
  end.

(** The caller supplies a complete observation set and a per-copy
    scheduling contract. A prior hit is an existing cache entry, never
    a new write of the current exchange. *)
Definition storage c status q v ignore reason
    (observed : observation -> Prop) (prompt : observation -> nat -> nat -> Prop) :=
  disposition c status v ignore reason /\
  forall o, observed o -> fragment (v_no_store q) (enforced v ignore) (prompt o) o.

Theorem any_part q r prompt o :
  fragment q r prompt o -> origin o <> PriorHit ->
  q || r = true -> respectful prompt o.
Proof. unfold fragment. destruct (origin o); intuition. Qed.

Theorem prior_unaffected q r prompt o :
  origin o = PriorHit -> fragment q r prompt o.
Proof. intros H. unfold fragment. rewrite H. exact I. Qed.

Theorem response_reuse q prompt o :
  origin o = NewResponse -> fragment q true prompt o -> ~ reused_for_another o.
Proof. intros H. unfold fragment. rewrite H. intros [_ R]. apply R. reflexivity. Qed.

Theorem missing_attempt q r prompt o t :
  origin o <> PriorHit -> q || r = true -> forwarded_in_memory o t ->
  (forall u, t <= u -> prompt t u -> ~ cleanup_attempt o u) ->
  ~ fragment q r prompt o.
Proof.
  intros O B F M G. destruct (any_part _ _ _ _ G O B) as [_ C].
  destruct (C t F) as [u [L [P A]]]. exact (M u L P A).
Qed.

Theorem ordinary_admission c m status q fs :
  v_no_store (cc_view (cc q)) ||
    enforced (cc_view (cc fs)) (override_ready c status (cc_view (cc fs))) = true ->
  may_store c m status q fs = false.
Proof.
  rewrite (proj2 (normal_choice _ _ _)). intros H.
  apply no_store_not_stored. apply orb_true_iff in H. intuition.
Qed.

Example prompt_attempt :
  fragment true false (fun t u => u = S t)
    {| origin := NewResponse; deliberate_disk_write := False;
       forwarded_in_memory := fun t => t = 4;
       cleanup_attempt := fun u => u = 5; reused_for_another := False |}.
Proof.
  split; [|discriminate]. intros _. split; [tauto|].
  cbn. intros t ->. exists 5. repeat split. apply Nat.le_succ_diag_r.
Qed.
