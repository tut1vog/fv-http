(** RFC 9112 §§9, 11. Completed connection lifetimes, projected onto
    HTTP actions. A finite prefix alone cannot discharge eventual close.
    A transport loss ends the obligation to write further bytes. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFContext HFOctets HFPersist
  HFClient HFClientConn HFServerConn HFH1DetailTransport HFH1CloseAudit
  HFH1Recovery HFH1CoverageLifecycle HFPipe HFAssoc HFClientRead.
Import ListNotations.

(** An index is local to a lifetime. Response events carry the matching
    request, including when the server answered from its header section.
    FIN of an HTTP body is distinct from TCP shutdown. *)
Inductive event :=
| Start (q : request) | WriteRequest (x : bytes)
| Observed (r : response) | Complete (q : request) (r : response)
| Initiate | Closed | Lost.
Definition writing e := (exists q, e = Start q) \/ (exists x, e = WriteRequest x).
Definition stopped tail := forall e, In e tail -> ~writing e.
Definition end_by action tail := In action tail \/ In Lost tail.
Definition own q := says_close (req_fields q) = true.
Definition peer_close r := says_close (rsp_fields r) = true.
Definition client_lifetime events :=
  (forall pre r tail, events = pre ++ Observed r :: tail -> peer_close r -> stopped tail) /\
  (forall pre q tail, events = pre ++ Start q :: tail -> own q ->
     forall q', ~In (Start q') tail) /\
  forall pre q r tail, events = pre ++ Complete q r :: tail ->
    (peer_close r \/ (own q /\ is_final q r = true)) -> stopped tail /\ end_by Closed tail.
Definition server_lifetime lv events :=
  (forall pre q tail, events = pre ++ Start q :: tail -> own q ->
     forall q', ~In (Start q') tail) /\
  forall pre q r tail, events = pre ++ Complete q r :: tail ->
    (own q /\ is_final q r = true -> lv = Should -> peer_close r) /\
    (peer_close r \/ (own q /\ is_final q r = true) ->
      end_by Initiate tail /\ forall q', ~In (Start q') tail).

Theorem cease pre r tail :
  client_lifetime (pre ++ Observed r :: tail) -> peer_close r ->
  forall q b, ~In (Start q) tail /\ ~In (WriteRequest b) tail.
Proof.
  intros [H _] P q b. specialize (H pre r tail eq_refl P).
  split; intros I; apply (H _ I); unfold writing; eauto.
Qed.
Theorem client_done pre q r tail :
  client_lifetime (pre ++ Complete q r :: tail) -> ~In Lost tail ->
  peer_close r \/ (own q /\ is_final q r = true) -> In Closed tail.
Proof. intros [_ [_ H]] L P. destruct (H pre q r tail eq_refl P) as [_ [C|C]]; tauto. Qed.
Theorem after_reply lv pre q r tail :
  server_lifetime lv (pre ++ Complete q r :: tail) -> ~In Lost tail ->
  peer_close r \/ (own q /\ is_final q r = true) ->
  In Initiate tail /\ forall q', ~ In (Start q') tail.
Proof. intros [_ H] L P. destruct (H pre q r tail eq_refl) as [_ A].
  destruct (A P) as [[I|I] N]; tauto.
Qed.
Theorem final_signal pre q r tail :
  server_lifetime Should (pre ++ Complete q r :: tail) ->
  own q -> is_final q r = true -> peer_close r.
Proof. intros [_ H] Q F. exact (proj1 (H pre q r tail eq_refl) (conj Q F) eq_refl). Qed.

(** Each acquired channel is tied to the machine run on that channel.
    Retiring it removes both the binding and its reusable state. *)
Definition linked c live (state : nat -> option cconn) :=
  (forall b, In b live -> exists s, state (http_id b) = Some s /\ KRun c cfresh s) /\
  (forall i s, state i = Some s -> exists b, In b live /\ http_id b = i).
Definition remove state b (id : nat) : option cconn :=
  if id =? http_id b then None else state id.
Theorem disconnected c live state b :
  linked c live state ->
  linked c (retire b live) (remove state b) /\ remove state b (http_id b) = None.
Proof.
  intros [H R]. split; [split|unfold remove; now rewrite Nat.eqb_refl].
  - intros a I. apply filter_In in I as [I N]. destruct (H a I) as [s [E K]].
    exists s. unfold remove. apply negb_true_iff in N. rewrite Nat.eqb_sym,N. auto.
  - intros i s. unfold remove. destruct (i =? http_id b) eqn:N; [discriminate|].
    intros E. destruct (R i s E) as [a [I <-]]. exists a. split; [|reflexivity].
    apply filter_In. now rewrite Nat.eqb_sym,N.
Qed.
Definition advance c live state b t next :=
  linked c live state /\ In b live /\
  (exists s, state (http_id b) = Some s /\ KStep c s t) /\
  forall i, next i = if i =? http_id b then Some t else state i.
Theorem linked_step c live state b t next :
  advance c live state b t next -> linked c live next.
Proof.
  intros [[H R] [I [[s [S K]] E]]]. split.
  - intros a J. destruct (H a J) as [u [U L]]. rewrite E.
    destruct (http_id a =? http_id b) eqn:N; [|eauto].
    apply Nat.eqb_eq in N. rewrite N,S in U. injection U as <-.
    exists t. split; [reflexivity|econstructor; eauto].
  - intros i u. rewrite E. destruct (i =? http_id b) eqn:N; [|apply R].
    apply Nat.eqb_eq in N. intros _. exists b. auto.
Qed.

(** Preparedness is a total policy on failures. A request for which a
    new connection is unavailable can be reported instead of replayed. *)
Inductive handling := Retry | ReportFailure.
Definition prepared lv reg kn again k (policy : nat -> handling) :=
  forall j q, c_owner k <= j -> nth_error (c_sent k) j = Some q ->
    (policy j = Retry -> MayRetry lv reg RClient (kn j) (again j) q).
Definition recover lv reg kn again k policy (reported retried : nat -> Prop) :=
  prepared lv reg kn again k policy /\
  (forall j q, c_owner k <= j -> nth_error (c_sent k) j = Some q ->
    match policy j with Retry => retried j \/ reported j | ReportFailure => reported j end) /\
  (forall j, retried j -> c_owner k <= j /\ policy j = Retry /\ j < length (c_sent k)).
Theorem lost_pending lv reg kn again k policy reported retried j q :
  c_end k = tls_end false -> recover lv reg kn again k policy reported retried ->
  c_owner k <= j -> nth_error (c_sent k) j = Some q ->
  reported j \/ (retried j /\ MayRetry lv reg RClient (kn j) (again j) q).
Proof.
  intros _ [P [A _]] J Q. specialize (P _ _ J Q). specialize (A _ _ J Q).
  destruct (policy j); tauto.
Qed.
Theorem all_failures lv reg kn again k :
  recover lv reg kn again k (fun _ => ReportFailure)
    (fun j => c_owner k <= j /\ j < length (c_sent k)) (fun _ => False).
Proof.
  split; [intros j q J Q E; discriminate|]. split; [|tauto].
  intros j q J Q. split; auto. apply nth_error_Some. congruence.
Qed.

Inductive writer := Core | Application.
Definition mediated fields (writes : list (writer * bytes)) :=
  exists wire, core_fields fields wire /\ writes = [(Core,wire)].
Theorem only_core fields writes :
  mediated fields writes ->
  (forall b, ~In (Application,b) writes) /\
  exists raw, length raw = length fields /\
    Forall (fun l => ~In CR l /\ ~In LF l) raw /\
    writes = [(Core, concat (map (fun l => l ++ [CR;LF]) raw) ++ [CR;LF])].
Proof.
  intros [w [W ->]]. split; [cbn; intuition discriminate|].
  destruct (core_boundary _ _ W) as (raw & L & F & ->). exists raw. auto.
Qed.

Definition assign state b (id : nat) : option cconn :=
  if id =? http_id b then Some cfresh else state id.
Definition attached state live b :=
  if existsb (fun a => http_id a =? http_id b) live then state else assign state b.
Theorem acquired c limit resolve proxy uri live b active state :
  linked c live state -> acquire limit resolve proxy uri live b active ->
  (~In b live -> forall a, In a live -> http_id a <> http_id b) ->
  linked c active (attached state live b).
Proof.
  intros L A F. unfold attached. destruct A as [b I _|b N _ _].
  - assert (E : existsb (fun a => http_id a =? http_id b) live = true).
    { apply existsb_exists. exists b. now rewrite Nat.eqb_refl. }
    now rewrite E.
  - destruct (existsb _ live) eqn:E.
    { apply existsb_exists in E as [a [I E]]. apply Nat.eqb_eq in E. now destruct (F N a I E). }
    destruct L as [H R]. split.
    + intros a [<-|I]; unfold assign.
      * rewrite Nat.eqb_refl. exists cfresh. split; constructor.
      * rewrite (proj2 (Nat.eqb_neq _ _) (F N a I)). auto.
    + intros i s. unfold assign. destruct (i =? http_id b) eqn:E'.
      * apply Nat.eqb_eq in E'. intros _. exists b. cbn. auto.
      * intros S. destruct (R i s S) as [a [I V]]. exists a. cbn. auto.
Qed.
