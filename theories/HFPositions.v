(** HF-R5: derive the starts of requests and individual responses from
    wire evidence. No list of spans chosen by a caller. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response Server HFContext HFOctets HFDuplex
  HFSeq HFServerConn HFClientConn HFConn HFMulti HFExpectConn HFRoles HFInterleave HFRelayFlow.
Import ListNotations.

Definition request_at k i n :=
  exists u tail, c_out k ++ c_left k = u ++ tail /\
    Texts (firstn i (c_sent k)) u /\ length u = n.

Lemma request_index c k i q : KRun c cfresh k -> nth_error (c_sent k) i = Some q ->
  exists n, request_at k i n.
Proof.
  intros R N. destruct (texts_nth _ _ _ _ (client_texts _ _ R) N)
    as (u & v & t & cl & E & T & _).
  exists (length u),u,(v ++ t). auto.
Qed.

Lemma request_unique k i n n' : request_at k i n -> request_at k i n' -> n = n'.
Proof.
  intros (u & v & E & T & <-) (u' & v' & F & U & <-).
  rewrite (texts_unique _ _ _ _ _ T U (eq_trans (eq_sym E) F)). reflexivity.
Qed.

(** [inside] splits a response group just before the h-th response.
    The last response may be close-delimited. All preceding ones are
    self-delimiting, irrespective of whether they were written early. *)
Inductive inside (m : bytes) : list response -> bytes -> nat -> nat -> Prop :=
| first_response r rs w : inside m (r :: rs) w 0 0
| later_response r rs w u c h n : RspOctets rstrict m u r c ->
    inside m rs w h n -> inside m (r :: rs) (u ++ w) (S h) (length u + n).

Lemma inside_unique m g w w' h n n' x y :
  inside m g w h n -> inside m g w' h n' -> w ++ x = w' ++ y -> n = n'.
Proof.
  intros A. revert w' n' x y. induction A as [|r rs w u c h n U I IH];
    intros w' n' x y B E; inversion B; subst; [reflexivity|].
  rewrite <- !app_assoc in E.
  match goal with V : RspOctets _ _ _ _ _ |- _ =>
    destruct (rsp_text_unique _ _ _ _ _ _ _ _ _ U V E) as [-> F]
  end. f_equal. eapply IH; eassumption.
Qed.

Lemma inside_exists m up g w d c h r : Wrote m up g w d c ->
  nth_error g h = Some r -> exists n, inside m g w h n.
Proof.
  intros W. revert h. induction W; intros [|h] N; try (eexists; apply first_response);
    try (destruct h; discriminate).
  destruct (IHW h N) as [n A]. eexists. eapply later_response; eassumption.
Qed.

Definition in_group a g w h n :=
  exists m up d k, Wrote m up g w d k /\
    m = match a with Took q => req_method q | Refused _ x | Idled x => x end /\
    inside m g w h n.

Lemma split_group a g w k h r : Replied a g w k -> nth_error g h = Some r ->
  exists n, in_group a g w h n.
Proof.
  intros R N. destruct a as [q|st m|m]; cbn in R.
  - destruct R as [d W]. destruct (inside_exists _ _ _ _ _ _ _ _ W N) as [n B].
    exists n,(req_method q),(offers_upgrade q),d,k. auto.
  - destruct R as (x & d & -> & _ & W). destruct (inside_exists _ _ _ _ _ _ _ _ W N) as [n B].
    exists n,m,false,d,k. auto.
  - destruct R as (x & d & -> & _ & W). destruct (inside_exists _ _ _ _ _ _ _ _ W N) as [n B].
    exists n,m,false,d,k. auto.
Qed.

(** A split of the actual server serialization, including the unlogged
    group. Offsets are measured in the whole stream, not in s_left. *)
Inductive response_at (s : sconn) (i h : nat) : nat -> Prop :=
| logged k u v w tail a g n :
    Replies (firstn (s_done s) (s_log s)) (s_said s) u k ->
    s_out s ++ s_left s = u ++ pre_text (s_pre s) ->
    u = v ++ w ++ tail ->
    Replies (firstn i (firstn (s_done s) (s_log s))) (firstn i (s_said s)) v CKeep ->
    nth_error (firstn (s_done s) (s_log s)) i = Some a ->
    nth_error (s_said s) i = Some g ->
    in_group a g w h n -> response_at s i h (length v + n)
| early k u : i = length (s_said s) -> h < length (s_pre s) ->
    Replies (firstn (s_done s) (s_log s)) (s_said s) u k ->
    s_out s ++ s_left s = u ++ pre_text (s_pre s) ->
    response_at s i h (length u + length (pre_text (firstn h (s_pre s)))).

Theorem response_index c s i g h r : SRun c sfresh s ->
  nth_error (vgroups s) i = Some g -> nth_error g h = Some r ->
  exists n, response_at s i h n.
Proof.
  intros R G H. destruct (server_replies _ _ R) as (k & u & E & A & _).
  unfold vgroups in G. destruct (Nat.lt_ge_cases i (length (s_said s))) as [L|L].
  - rewrite nth_error_app1 in G by exact L.
    destruct (replies_split _ _ _ _ _ A L) as (v & w & t & a & g' & c' & F & P & X & Y & Z).
    rewrite G in Y. injection Y as <-.
    destruct (split_group _ _ _ _ _ _ Z H) as [n B]. eexists. eapply logged; eassumption.
  - rewrite nth_error_app2 in G by exact L.
    destruct (s_pre s) as [|e es] eqn:D; [rewrite nth_error_nil in G; discriminate|].
    destruct (i - length (s_said s)) as [|j] eqn:J; [|destruct j; discriminate].
    injection G as <-. eexists. eapply early; [lia| |exact A|rewrite D; exact E].
    rewrite D, <- (length_map fst (e :: es)). apply nth_error_Some. cbn [map]. rewrite H. discriminate.
Qed.

(** Source indices refer to recorded reads. A skipped response can move
    the input cursor without adding an entry to c_got. Record the cursor
    at the read itself, never infer it by counting server groups. *)
Definition cursor k := length (c_all k) - length (c_in k).
Definition records (pos : nat -> nat) k k' :=
  c_got k' <> c_got k -> pos (length (c_got k)) = cursor k.

Lemma current_suffix c k : KRun c cfresh k -> skipn (cursor k) (c_all k) = c_in k.
Proof.
  intros R. destruct (ki_suffix _ _ (krun_inv _ _ _ (cfresh_inv _) R)) as [u E].
  unfold cursor. rewrite E,length_app,Nat.add_sub,skipn_app,skipn_all,Nat.sub_diag. reflexivity.
Qed.

Definition req_span x y := Span RequestFlow x y.
Definition rsp_span m x y := Span (ResponseFlow m) x y.
Definition checked (C : contract) a b f := C f (input f a b) (output f a b).

Record indexed (p : link) (pos : nat -> nat) (C : contract) (a b : point) : Prop := {
  source_ok : live p a b;
  routed_req : forall j q x y, nth_error (c_sent (reader b)) j = Some q ->
    request_at (reader a) (route p j) x -> request_at (reader b) j y ->
    checked C a b (req_span x y);
  routed_rsp : forall i g h r j n q y, nth_error (vgroups (writer a)) i = Some g ->
    nth_error g h = Some r -> origin p i h = Relayed j n ->
    nth_error (c_sent (reader b)) j = Some q -> response_at (writer a) i h y ->
    (n = length (c_got (reader b)) -> pos n = cursor (reader b)) /\
    checked C a b (rsp_span (req_method q) (pos n) y)
}.

Inductive chain (p : link) (pos : nat -> nat) (C : contract) : point -> point -> Prop :=
| empty_chain : roles p -> chain p pos C start start
| step_down a b a' : chain p pos C a b -> move (down p) a a' ->
    indexed p pos C a' b -> chain p pos C a' b
| step_up a b b' : chain p pos C a b -> move (up p) b b' ->
    records pos (reader b) (reader b') -> indexed p pos C a b' -> chain p pos C a b'.

Lemma at_state p pos C a b : chain p pos C a b -> indexed p pos C a b.
Proof.
  destruct 1; try assumption. constructor.
  - constructor; intros [|i]; discriminate.
  - intros [|j]; discriminate.
  - intros [|i]; discriminate.
Qed.

Theorem chain_paths p pos C a b : chain p pos C a b ->
  valid (down p) a /\ valid (up p) b.
Proof.
  induction 1 as [|a b a' _ [D U] M|a b b' _ [D U] M].
  - split; apply EJ_one.
  - exact (conj (extend _ _ _ M D) U).
  - exact (conj D (extend _ _ _ M U)).
Qed.

Lemma client_run l a : valid l a -> KRun (cli l) cfresh (reader a).
Proof. intros V. exact (proj1 (conn_ends _ _ _ _ (ejpath_jrun _ _ _ _ _ _ V))). Qed.

Lemma observed_sent l a i q : valid l a -> observed a i q ->
  exists x, nth_error (c_sent (reader a)) i = Some x.
Proof.
  intros V [T|(_ & s & I & L & M)].
  - destruct (conn_requests _ _ _ _ _ _ (ejpath_jrun _ _ _ _ _ _ V) T) as (x & X & _). eauto.
  - rewrite <- L. destruct (historical _ _ _ _ _ _ V s q I M) as (x & X & _). eauto.
Qed.

Theorem every_request p pos C a b j q : chain p pos C a b ->
  nth_error (c_sent (reader b)) j = Some q ->
  exists x y, request_at (reader a) (route p j) x /\ request_at (reader b) j y /\
    checked C a b (req_span x y).
Proof.
  intros R N. destruct (chain_paths _ _ _ _ _ R) as [D U].
  destruct (at_state _ _ _ _ _ R) as [[Q _] B _].
  destruct (Q _ _ N) as (q0 & O & _).
  destruct (observed_sent _ _ _ _ D O) as [v V].
  destruct (request_index _ _ _ _ (client_run _ _ D) V) as [x X].
  destruct (request_index _ _ _ _ (client_run _ _ U) N) as [y Y].
  exists x,y. exact (conj X (conj Y (B _ _ _ _ N X Y))).
Qed.

Theorem every_response p pos C a b i g h r j n : chain p pos C a b ->
  nth_error (vgroups (writer a)) i = Some g -> nth_error g h = Some r ->
  origin p i h = Relayed j n ->
  exists q y, nth_error (c_sent (reader b)) j = Some q /\ response_at (writer a) i h y /\
    (n = length (c_got (reader b)) -> pos n = cursor (reader b)) /\
    checked C a b (rsp_span (req_method q) (pos n) y).
Proof.
  intros R G H E. destruct (chain_paths _ _ _ _ _ R) as [D U].
  destruct (at_state _ _ _ _ _ R) as [[_ A] _ B].
  destruct (conn_ends _ _ _ _ (ejpath_jrun _ _ _ _ _ _ D)) as (_ & S & _).
  destruct (response_index _ _ _ _ _ _ S G H) as [y Y].
  assert (Q : exists q, nth_error (c_sent (reader b)) j = Some q).
  { destruct (A _ _ _ _ G H) as [F|(k & l & O & _ & _ & _ & q0 & q & tail & u & _ & N & _)].
    - unfold reply in F. rewrite E in F. destruct F as (_ & q0 & q & u & _ & N & _). eauto.
    - rewrite E in O. injection O as <- _. eauto. }
  destruct Q as [q N]. exists q,y. exact (conj N (conj Y (B _ _ _ _ _ _ _ _ G H E N Y))).
Qed.

Theorem pending_content p pos a b i g h r j n : chain p pos identity_flow a b ->
  nth_error (vgroups (writer a)) i = Some g -> nth_error g h = Some r ->
  origin p i h = Relayed j n -> n = length (c_got (reader b)) ->
  exists q y, nth_error (c_sent (reader b)) j = Some q /\ response_at (writer a) i h y /\
    copied (ResponseFlow (req_method q)) (c_in (reader b)) (skipn y (s_out (writer a))).
Proof.
  intros R G H O N. destruct (every_response _ _ _ _ _ _ _ _ _ _ _ R G H O)
    as (q & y & Q & Y & P & B).
  exists q,y. split; [exact Q|]. split; [exact Y|].
  unfold checked, identity_flow, input, output, rsp_span in B. cbn [way incoming_at outgoing_at] in B.
  rewrite (P N), (current_suffix _ _ (client_run _ _ (proj2 (chain_paths _ _ _ _ _ R)))) in B. exact B.
Qed.

(** A recorded slot has a real pre-read cursor, even after the buffer
    is consumed or later reads append to c_got. *)
Lemma got_delta c k k' : KStep c k k' ->
  c_got k' = c_got k \/ exists r, c_got k' = c_got k ++ [(c_owner k,r)].
Proof.
  destruct 1; cbn [c_got]; try (left; reflexivity); try (right; eexists; reflexivity).
  destruct (interim_up _ _); left; reflexivity.
Qed.

Lemma read_delta l b b' : move l b b' ->
  c_got (reader b') = c_got (reader b) \/
  exists r, c_got (reader b') = c_got (reader b) ++ [(c_owner (reader b),r)].
Proof.
  destruct 1 as [k k' s ss J|]; [|left; reflexivity].
  inversion J; subst; [eapply got_delta; eassumption|left; reflexivity].
Qed.

Theorem read_position p pos C a b n e : chain p pos C a b ->
  nth_error (c_got (reader b)) n = Some e ->
  exists a0 b0 b1, chain p pos C a0 b0 /\ move (up p) b0 b1 /\
    c_got (reader b1) = c_got (reader b0) ++ [e] /\
    length (c_got (reader b0)) = n /\ skipn (pos n) (c_all (reader b0)) = c_in (reader b0).
Proof.
  induction 1 as [|a b a' R IH M A|a b b' R IH M F A]; intros N.
  - destruct n; discriminate.
  - exact (IH N).
  - destruct (read_delta _ _ _ M) as [E|[r E]]; rewrite E in N; [exact (IH N)|].
    destruct (Nat.lt_ge_cases n (length (c_got (reader b)))) as [L|L].
    + rewrite nth_error_app1 in N by exact L. exact (IH N).
    + rewrite nth_error_app2 in N by exact L.
      destruct (n - length (c_got (reader b))) as [|i] eqn:D; [|destruct i; discriminate].
      injection N as <-. assert (L0 : length (c_got (reader b)) = n) by lia.
      exists a,b,b'. split; [exact R|]. split; [exact M|]. split; [exact E|]. split; [exact L0|].
      rewrite <- L0,F.
      * exact (current_suffix _ _ (client_run _ _ (proj2 (chain_paths _ _ _ _ _ R)))).
      * rewrite E. intros Z. apply (f_equal (@length _)) in Z. rewrite length_app in Z. cbn in Z. lia.
Qed.
