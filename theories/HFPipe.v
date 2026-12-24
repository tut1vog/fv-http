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

(** [next]: the requests that the client sends again on a new connection.
    It retries only what may be retried automatically ([HFClient.MayRetry]),
    only what was left unanswered, and, at the SHOULD level, each of those
    that may be retried. *)
Definition RetryPlan (lv : level) (reg : bytes -> option props) (kn : request -> knowledge) (k : cconn) (next : list request) : Prop :=
  (forall q, In q next -> In q (c_wait k) /\ MayRetry lv reg HFClient.RClient (kn q) false q) /\
  (obeys lv Should -> forall q, In q (c_wait k) -> MayRetry lv reg HFClient.RClient (kn q) false q -> In q next).

(** Retrying nothing is always permitted below SHOULD; retrying exactly
    the unanswered requests that may be retried is always permitted. *)
Theorem retry_none reg kn k : RetryPlan Lax reg kn k [].
Proof. split; [intros q []|intros []]. Qed.
(** A POST is retried only by a client that knows its semantics are
    idempotent or that it was never applied. *)
Theorem retry_post reg kn k next q : RetryPlan Should reg kn k next -> In q next -> req_method q = s_POST_h -> k_idempotent (kn q) = true \/ k_unapplied (kn q) = true.
Proof. intros [P _] I M. destruct (P q I) as [_ R]. exact (proj1 (retry_post_client reg (kn q) q M) R). Qed.
