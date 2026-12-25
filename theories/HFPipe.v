(** * Pipelining: processing, pacing and retrying (RFC 9112 §9.3.1, §9.3.2)

    HF-III-D, HF125–HF128.  Requests may be sent before the earlier ones
    are answered ([HFClientConn.K_start]), and the responses are matched
    to them by position ([HFMulti.conn_responses]).  What §9.3.2 adds:

    - [MayProcess]: a server may process pipelined requests in parallel,
      or not in order, only when they have safe methods; whatever the
      order of processing, the responses go out in the order the requests
      came ([HFServerConn.server_replies] does not mention it);
    - [Pace]: a client does not pipeline right after it opened a
      connection to retry requests that a failed connection left
      unanswered (MUST NOT), and a user agent does not pipeline after a
      request with a method that is not idempotent until its final
      response has come, unless it can recover (SHOULD NOT);
    - [RetryPlan]: a client whose connection closed before all responses
      came retries the unanswered requests (SHOULD), as far as
      [HFClient.MayRetry] (RFC 9110 §9.2.2) lets it.

    Not pipelining at all always meets them ([serial_may], [serial_pace]),
    and a run that keeps to them is a run of [HFClientConn]
    ([prun_krun]), so that everything proved of those runs holds. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFContext HFMethod HFClient HFOctets HFServerRead HFClientRead HFSeq HFClientConn.
Import ListNotations.

(** ** Processing (item 104) *)

(** The server's application starts and finishes each request it took. *)
Inductive event := Start (i : nat) | Finish (i : nat).
Definition Before (ev : list event) (a b : event) : Prop := exists l1 l2 l3, ev = l1 ++ a :: l2 ++ b :: l3.
Lemma before_index ev a b : Before ev a b -> exists i j, i < j /\ nth_error ev i = Some a /\ nth_error ev j = Some b.
Proof.
  intros (l1 & l2 & l3 & ->). exists (length l1), (length l1 + S (length l2)). split; [lia|]. split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|].
  rewrite nth_error_app2 by lia. replace (length l1 + S (length l2) - length l1) with (S (length l2)) by lia. cbn. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.
Definition Schedule (n : nat) (ev : list event) : Prop :=
  NoDup ev /\ (forall i, In (Start i) ev \/ In (Finish i) ev -> i < n) /\ forall i, i < n -> Before ev (Start i) (Finish i).
(** Request [j] may start before an earlier [i] is done only when both
    methods are safe. *)
Definition MayProcess (reg : bytes -> option props) (qs : list request) (ev : list event) : Prop :=
  Schedule (length qs) ev /\ forall i j qi qj, i < j -> nth_error qs i = Some qi -> nth_error qs j = Some qj ->
    Before ev (Finish i) (Start j) \/ (c_safe (classify reg (req_method qi)) = true /\ c_safe (classify reg (req_method qj)) = true).

Definition serial (n : nat) : list event := flat_map (fun i => [Start i; Finish i]) (seq 0 n).

Lemma serial_app n : serial (S n) = serial n ++ [Start n; Finish n].
Proof. unfold serial. rewrite seq_S, flat_map_app. reflexivity. Qed.
Lemma in_serial n e : In e (serial n) <-> exists i, i < n /\ (e = Start i \/ e = Finish i).
Proof.
  unfold serial. rewrite in_flat_map. split.
  - intros (i & I & H). apply in_seq in I. exists i. split; [lia|]. destruct H as [<-|[<-|[]]]; auto.
  - intros (i & L & H). exists i. split; [apply in_seq; lia|]. destruct H as [->| ->]; cbn; auto.
Qed.
Lemma serial_nodup n : NoDup (serial n).
Proof.
  induction n as [|n IH]; [constructor|]. rewrite serial_app. apply NoDup_app; [exact IH| |].
  - constructor; [intros [E|[]]; discriminate E|constructor; [intros []|constructor]].
  - intros e I1 I2. apply in_serial in I1 as (i & L & E). destruct I2 as [<-|[<-|[]]]; destruct E as [E|E]; try discriminate E; injection E as ->; lia.
Qed.
Lemma serial_before n i j : i < j -> j < n -> Before (serial n) (Finish i) (Start j).
Proof.
  intros L M. induction n as [|n IH]; [lia|]. rewrite serial_app. destruct (Nat.eq_dec j n) as [->|N].
  - assert (I : In (Finish i) (serial n)) by (apply in_serial; exists i; auto). apply in_split in I as (l1 & l2 & E).
    exists l1, l2, [Finish n]. rewrite E, <- app_assoc. reflexivity.
  - destruct (IH ltac:(lia)) as (l1 & l2 & l3 & E). exists l1, l2, (l3 ++ [Start n; Finish n]). rewrite E, <- app_assoc. cbn. rewrite <- app_assoc. reflexivity.
Qed.
Lemma serial_start n i : i < n -> Before (serial n) (Start i) (Finish i).
Proof.
  intros L. induction n as [|n IH]; [lia|]. rewrite serial_app. destruct (Nat.eq_dec i n) as [->|N].
  - exists (serial n), [], []. reflexivity.
  - destruct (IH ltac:(lia)) as (l1 & l2 & l3 & E). exists l1, l2, (l3 ++ [Start n; Finish n]). rewrite E, <- app_assoc. cbn. rewrite <- app_assoc. reflexivity.
Qed.

(** One request at a time, in order: always permitted. *)
Theorem serial_may reg qs : MayProcess reg qs (serial (length qs)).
Proof.
  split; [split; [apply serial_nodup|split]|].
  - intros i [I|I]; apply in_serial in I as (j & L & [E|E]); try discriminate E; injection E as ->; exact L.
  - intros i L. exact (serial_start _ _ L).
  - intros i j qi qj L _ Qj. left. apply serial_before; [exact L|]. apply nth_error_Some. congruence.
Qed.
(** With safe methods only, any schedule. *)
Theorem safe_may reg qs ev : Schedule (length qs) ev -> (forall q, In q qs -> c_safe (classify reg (req_method q)) = true) -> MayProcess reg qs ev.
Proof. intros S F. split; [exact S|]. intros i j qi qj _ Qi Qj. right. split; apply F; eapply nth_error_In; eauto. Qed.
(** A request with a method that is not safe is processed alone: every
    earlier request is done before it starts, and it is done before any
    later one starts. *)
Theorem unsafe_alone reg qs ev i q j qj : MayProcess reg qs ev -> nth_error qs i = Some q -> c_safe (classify reg (req_method q)) = false -> nth_error qs j = Some qj ->
  (j < i -> Before ev (Finish j) (Start i)) /\ (i < j -> Before ev (Finish i) (Start j)).
Proof.
  intros [_ P] Q U Qj. split; intros L.
  - destruct (P j i qj q L Qj Q) as [B|[_ X]]; [exact B|congruence].
  - destruct (P i j q qj L Q Qj) as [B|[X _]]; [exact B|congruence].
Qed.

(** ** Pacing a client (items 106, 107)

    [retried]: the connection was opened to retry requests that a failed
    connection left unanswered.  [recovers]: the user agent has a means
    to detect and recover from partial failure of the pipelined sequence;
    both are facts outside the connection.  [Pace] is asked of the client
    each time it starts a request while others wait. *)
Definition Pace (lv : level) (reg : bytes -> option props) (retried recovers : bool) (k : cconn) : Prop :=
  (retried = true -> length (c_sent k) = 1 -> c_wait k = []) /\
  (obeys lv Should -> recovers = false -> forall q, In q (c_wait k) -> c_idempotent (classify reg (req_method q)) = true).

Definition PStep (c : ccfg) (reg : bytes -> option props) (retried recovers : bool) (k k' : cconn) : Prop :=
  KStep c k k' /\ (length (c_sent k) < length (c_sent k') -> Pace (c_lv c) reg retried recovers k).
Inductive PRun (c : ccfg) (reg : bytes -> option props) (retried recovers : bool) (k : cconn) : cconn -> Prop :=
| PR_here : PRun c reg retried recovers k k
| PR_step k1 k2 : PRun c reg retried recovers k k1 -> PStep c reg retried recovers k1 k2 -> PRun c reg retried recovers k k2.

Theorem prun_krun c reg a b k k' : PRun c reg a b k k' -> KRun c k k'.
Proof. induction 1 as [|k1 k2 _ IH [S _]]; [apply KR_here|exact (KR_step _ _ _ _ IH S)]. Qed.

(** Not pipelining is always permitted. *)
Theorem serial_pace lv reg a b k : c_wait k = [] -> Pace lv reg a b k.
Proof. intros W. split; [auto|]. intros _ _ q I. rewrite W in I. destruct I. Qed.
(** Pipelining idempotent requests is permitted, except right after a
    connection opened for a retry. *)
Theorem idempotent_pace lv reg b k : (forall q, In q (c_wait k) -> c_idempotent (classify reg (req_method q)) = true) -> Pace lv reg false b k.
Proof. intros I. split; [discriminate|auto]. Qed.
Theorem pace_obeys a b' reg r v k : obeys a b' -> Pace a reg r v k -> Pace b' reg r v k.
Proof. intros O [P Q]. split; [exact P|]. intros S. apply Q. destruct a, b'; cbn in *; tauto. Qed.

(** Only a start can need it. *)
Lemma kstep_sent c k k' : KStep c k k' -> length (c_sent k) < length (c_sent k') -> exists q, c_sent k' = c_sent k ++ [q] /\ c_wait k' = c_wait k ++ [q] /\ c_mode k = MSend.
Proof. destruct 1; intros L; try (cbn in L; lia); [exists q; cbn; auto|destruct (interim_up _ _); cbn in L; lia]. Qed.

(** On a connection opened for a retry, the second request waits for the
    final response to the first. *)
Theorem retried_second c reg b k k' : PStep c reg true b k k' -> length (c_sent k) = 1 -> length (c_sent k') = 2 -> c_wait k = [].
Proof. intros [_ P] L1 L2. exact (proj1 (P ltac:(lia)) eq_refl L1). Qed.
(** At the SHOULD level, without a way to recover, a request is never
    started while one with a method that is not idempotent waits. *)
Theorem no_pipe_after_unsafe c reg a k k' q : c_lv c = Should -> PStep c reg a false k k' -> length (c_sent k) < length (c_sent k') -> In q (c_wait k) ->
  c_idempotent (classify reg (req_method q)) = true.
Proof. intros V [_ P] L Iq. rewrite V in P. refine (proj2 (P L) _ eq_refl q Iq). cbn. auto. Qed.

(** ** Retrying (items 105 and §9.3.1)

    The connection was explicitly closed by the server when the last
    response read said so; otherwise it failed. *)
Definition ServerClosed (k : cconn) : Prop := exists l i r, c_got k = l ++ [(i, r)] /\ says_close (rsp_fields r) = true.

(** The connection failed: it closed without the server saying so. *)
Definition Failed (k : cconn) : Prop := c_mode k = MClosed /\ ~ ServerClosed k.
Lemma failed_closed_differ k : Failed k -> ~ ServerClosed k.
Proof. intros [_ N]. exact N. Qed.

(** [next]: the places, in the old connection, of the requests that the
    client sends again on a new one (HF-F73).  A place names one request
    sent, so two requests with the same content are two places, and each
    retry comes from exactly one of them ([NoDup]).  It retries only what
    was left unanswered (the places from [c_owner] on), only what may be
    retried automatically ([HFClient.MayRetry]), with the history of each
    request: [again j] says that the request at [j] was itself an
    automatic retry (HF-F74, RFC 9110 §9.2.2); at the SHOULD level it
    retries each of those that may be retried.  RFC 9112 §9.3.1 does not
    fix the order of the retries; the plan leaves it free. *)
Definition RetryPlan (lv : level) (reg : bytes -> option props) (kn : nat -> knowledge) (again : nat -> bool) (k : cconn) (next : list nat) : Prop :=
  NoDup next /\
  (forall j, In j next -> c_owner k <= j /\ exists q, nth_error (c_sent k) j = Some q /\ MayRetry lv reg HFClient.RClient (kn j) (again j) q) /\
  (obeys lv Should -> forall j q, c_owner k <= j -> nth_error (c_sent k) j = Some q -> MayRetry lv reg HFClient.RClient (kn j) (again j) q -> In j next).

(** The requests of a plan, one for each place, in its order. *)
Definition RetryOf (k : cconn) (next : list nat) (qs : list request) : Prop := Forall2 (fun j q => nth_error (c_sent k) j = Some q) next qs.

(** Each place is one that waits: unanswered. *)
Lemma retry_waits c lv reg kn again k next j : KRun c cfresh k -> RetryPlan lv reg kn again k next -> In j next ->
  exists q, nth_error (c_sent k) j = Some q /\ nth_error (c_wait k) (j - c_owner k) = Some q.
Proof.
  intros R [_ [P _]] I. destruct (P j I) as (L & q & Q & _). exists q. split; [exact Q|].
  destruct (client_waits _ _ R) as [W _]. rewrite W, nth_error_skipn. replace (c_owner k + (j - c_owner k)) with j by lia. exact Q.
Qed.

(** Retrying nothing is always permitted below SHOULD. *)
Theorem retry_none reg kn again k : RetryPlan Lax reg kn again k [].
Proof. split; [constructor|split; [intros j []|intros []]]. Qed.
(** A POST is retried only by a client that knows its semantics are
    idempotent or that it was never applied. *)
Theorem retry_post reg kn again k next j q : RetryPlan Should reg kn again k next -> In j next -> nth_error (c_sent k) j = Some q -> req_method q = s_POST_h ->
  k_idempotent (kn j) = true \/ k_unapplied (kn j) = true.
Proof.
  intros [_ [P _]] I Q M. destruct (P j I) as (_ & q' & Q' & R). rewrite Q in Q'. injection Q' as <-. rewrite (proj2 (proj2 R) eq_refl) in R. exact (proj1 (retry_post_client reg (kn j) q M) R).
Qed.
(** A request that was itself an automatic retry is not retried again at
    the SHOULD level (RFC 9110 §9.2.2). *)
Theorem retry_once reg kn again k next j : RetryPlan Should reg kn again k next -> In j next -> again j = false.
Proof. intros [_ [P _]] I. destruct (P j I) as (_ & q & _ & _ & _ & A). exact (A eq_refl). Qed.

(** ** The new connection (HF-F74)

    The requests the client starts on the connection opened for the retry
    are, in order, a beginning of the plan's.  A client that waits for
    each final response before it starts the next keeps [Pace] on it, so
    its run is a [PRun] with [retried = true]. *)
Definition Resends (k : cconn) (next : list nat) (k2 : cconn) : Prop := exists qs t, RetryOf k next qs /\ qs = c_sent k2 ++ t.
Theorem serial_resend c reg b k2 k2' : KStep c k2 k2' -> (length (c_sent k2) < length (c_sent k2') -> c_wait k2 = []) -> PStep c reg true b k2 k2'.
Proof. intros H W. split; [exact H|]. intros L. apply serial_pace. exact (W L). Qed.
(** On the new connection the first retried request is answered before
    the second is started. *)
Corollary resend_second c reg b k next k2 k2' : Resends k next k2 -> PStep c reg true b k2 k2' -> length (c_sent k2) = 1 -> length (c_sent k2') = 2 -> c_wait k2 = [].
Proof. intros _. exact (retried_second c reg b k2 k2'). Qed.

(** ** Two connections, one retry (HF-F74-R1)

    [RetryRun c reg kn again recovers k next k2]: [k] is a connection
    run from its start that has ended, by failure or because the server
    said it would close; [next] is a plan for it; [k2] is a connection
    opened for the retry, run from its start with [Pace] (and so
    [retried = true]), whose requests are, in order, a beginning of the
    plan's. *)
Definition RetryRun (c : ccfg) (reg : bytes -> option props) (kn : nat -> knowledge) (again : nat -> bool) (recovers : bool)
    (k : cconn) (next : list nat) (k2 : cconn) : Prop :=
  KRun c cfresh k /\ c_mode k = MClosed /\ (Failed k \/ ServerClosed k) /\ RetryPlan (c_lv c) reg kn again k next /\
  PRun c reg true recovers cfresh k2 /\ Resends k next k2.

Lemma forall2_nth {A B : Type} (P : A -> B -> Prop) l l' j b : Forall2 P l l' -> nth_error l' j = Some b -> exists a, nth_error l j = Some a /\ P a b.
Proof. intros F. revert j. induction F as [|a b0 l l' H _ IH]; intros [|j] N; cbn in N |- *; try discriminate N; [injection N as <-; eauto|exact (IH j N)]. Qed.

(** Each request on the new connection is one request of the old: the
    one at its place in the plan, sent there and left unanswered there,
    and one that may be retried. *)
Theorem retry_identity c reg kn again recovers k next k2 j q : RetryRun c reg kn again recovers k next k2 -> nth_error (c_sent k2) j = Some q ->
  exists p, nth_error next j = Some p /\ nth_error (c_sent k) p = Some q /\ c_owner k <= p /\ nth_error (c_wait k) (p - c_owner k) = Some q /\
    MayRetry (c_lv c) reg HFClient.RClient (kn p) (again p) q.
Proof.
  intros (R & _ & _ & Pl & _ & qs & t & Ro & E) N. assert (Nq : nth_error qs j = Some q) by (rewrite E, nth_error_app1; [exact N|apply nth_error_Some; congruence]).
  destruct (forall2_nth _ _ _ _ _ Ro Nq) as (p & Np & Sp). exists p. split; [exact Np|]. split; [exact Sp|].
  assert (Ip : In p next) by exact (nth_error_In _ _ Np). pose proof Pl as (_ & P & _). destruct (P p Ip) as (L & q' & Q' & M). rewrite Sp in Q'. injection Q' as <-.
  split; [exact L|]. split; [|exact M]. destruct (retry_waits _ _ _ _ _ _ _ _ R Pl Ip) as (q2 & Q2 & W2). rewrite Sp in Q2. injection Q2 as <-. exact W2.
Qed.
(** Two requests on the new connection come from two places of the old,
    even when their contents are the same. *)
Theorem retry_distinct c reg kn again recovers k next k2 j1 j2 p1 p2 : RetryRun c reg kn again recovers k next k2 ->
  nth_error next j1 = Some p1 -> nth_error next j2 = Some p2 -> j1 <> j2 -> p1 <> p2.
Proof.
  intros (_ & _ & _ & (ND & _) & _) N1 N2 Ne E. subst p2. apply Ne. apply (proj1 (NoDup_nth_error next) ND j1 j2); [apply nth_error_Some; congruence|congruence].
Qed.
(** On the new connection the second request is started only once the
    first has its final response: the run has a step that starts it, and
    before it nothing waits. *)
Theorem retry_second c reg kn again recovers k next k2 : RetryRun c reg kn again recovers k next k2 -> 2 <= length (c_sent k2) ->
  exists k1 k1', PRun c reg true recovers cfresh k1 /\ PStep c reg true recovers k1 k1' /\ length (c_sent k1) = 1 /\ length (c_sent k1') = 2 /\ c_wait k1 = [].
Proof.
  intros (_ & _ & _ & _ & P & _). induction P as [|k1 k1' P IH H]; intros L; [cbn in L; lia|].
  destruct (Nat.le_gt_cases 2 (length (c_sent k1))) as [L1|L1]; [exact (IH L1)|].
  destruct (kstep_sent _ _ _ (proj1 H) ltac:(lia)) as (q & E & _). rewrite E, length_app in L. cbn in L.
  assert (E1 : length (c_sent k1) = 1) by lia. exists k1, k1'. split; [exact P|]. split; [exact H|]. split; [exact E1|].
  split; [rewrite E, length_app; cbn; lia|]. exact (retried_second _ _ _ _ _ H E1 ltac:(rewrite E, length_app; cbn; lia)).
Qed.
