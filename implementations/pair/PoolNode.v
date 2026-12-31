(** * IV1363 (file PoolNode): one pool of connections to Node.js

    [PoolSource] with the source of [DMSource.NodeSource], Node.js as it was
    read there, and with the two rules of [DMSource.EarlyPool] for using a
    connection again.  The connections may go to servers of different kinds.

    - [node_pool_quiet]: servers whose [clientError] listener only closes.  A
      proxy that uses a connection again after any request gives each octet to
      the client that it was made for;
    - [node_pool_bare]: servers as they come, with the first request in time.
      A proxy that does not use a connection again after a request with a
      body does so too;
    - [node_pool_wrong]: servers as they come, and a proxy that does.  There is
      an execution where a client is given an octet that was not made for it,
      and each request in it is that of another client.
    What Node.js does is read from its source and not proved (NodeSource).
    No axiom. *)
From Stdlib Require Import List.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe EarlyExact EarlyPool NodeSource.
From IVPair Require Import PoolSource.
Import ListNotations.

(** Whom something is for: a client, and which of its requests. *)
Definition owner : Type := (nat * nat)%type.
Theorem node_pool_quiet careful (w : nat -> bool) g : wrun (pool careful) (fun c => node false (w c)) owner g -> Whole_right owner g.
Proof. apply whole_right; [apply pool_orderly|]. intros c ph sh. apply node_quiet_right, pool_orderly. Qed.
Theorem node_pool_bare (Sv : nat -> source) g : (forall c, Sv c = node true false \/ exists w, Sv c = node false w) -> wrun (pool true) Sv owner g -> Whole_right owner g.
Proof.
  intros H. apply whole_right; [apply pool_orderly|]. intros c ph sh. destruct (H c) as [->|(w & ->)]; [apply node_right; [apply pool_orderly|apply pool_bare]|apply node_quiet_right, pool_orderly].
Qed.
(** IV1363 *)
Theorem node_pool_wrong : exists g n, wrun (pool false) (fun _ => node true false) owner g /\ w_sent owner g 0 = map (fun k => (k, 0)) (seq 0 n) /\ ~ Whole_right owner g.
Proof.
  destruct node_wrong as (ph & sh & J & N).
  destruct (whole_wrong (pool false) (fun _ => node true false) owner (pool_orderly false) (fun k => (k, 0)) (fun a b E => f_equal fst E) 0 ph sh J N) as (g & n & R & E & W). exists g, n. auto.
Qed.
