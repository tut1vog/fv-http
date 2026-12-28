(** * SD-II-V-3: the independent meaning of the two-hop clauses of HCC-X v0.1

    [UErr] reads the one-hop conflicts against the truth of one direction.
    Here the truth is the proxy's: what it really did between hop A (client
    to proxy) and hop B (proxy to origin), stated without HCC-X:

    - [pfwd]: the pairs (A exchange, B exchange) that it really forwarded;
    - [preadA]: the A exchanges whose request it really read;
    - [pwroteB]: the B exchanges for which it really wrote a request;
    - [pown]: the B exchanges it really opened on its own;
    - [ptookB]: the B response instances it really received;
    - [prelay]: the pairs (A response instance, B response instance) where
      the first was really made from the second.

    Two physical facts of a proxy, not records: a forwarding reads on A and
    writes on B ([Physical]); a relay is made from an instance received.
    [FaithfulP] says what the records of the observation must satisfy to be
    read as evidence of this truth: each recorded forwarding, relay and own
    exchange is real, a list marked complete lists all, and the hop records
    marked complete list what was really read and written.

    Results:

    - [dangling_unfaithful], [unrelayed_unfaithful]: on a faithful
      observation of a physical proxy, Dangling and Unrelayed never hold.
      These two clauses are checks of the records' consistency: a verdict
      that rests on them says that the observation is not faithful, not
      that the communication went wrong;
    - [duprelay_err]: DupRelay is a real double delivery of one upstream
      response ([EDupRelay]);
    - [orphan2_err]: the two-hop Orphan is a request written to the origin
      that no client exchange asked for and that is not the proxy's own
      ([EUnasked]);
    - [convq_err]: ConvQ is a real forwarding whose written request is not
      a conversion of the read one by the forwarding rules ([EBadConv]: the
      forwarding, the proxy's read of its source and the instance it
      generated for it, in one witness; F261).
      The rules are the judge's relations [fwdq], [fwdqx]: the error is as
      independent as those relations are of the conflict definitions (they
      are the protocol's conversions, V-6);
    - HopConf is a one-hop conflict on one hop, read by [UErr]. *)
From Stdlib Require Import List Arith Bool.
From FvHttp Require Import XOne XTwo UErr.
Import ListNotations.

Section Proxy.
  Context {HA HB VA VB : Type} (J : judge HA HB VA VB).
  Local Notation two := (two HA HB).

  Record ptruth := PT { pfwd : list (nat * nat); preadA : list nat; pwroteB : list nat; pown : list nat;
                        ptookB : list iid; prelay : list (iid * iid) }.

  Definition Physical (p : ptruth) : Prop :=
    (forall kA kB, In (kA, kB) (pfwd p) -> In kA (preadA p) /\ In kB (pwroteB p)) /\
    (forall j i, In (j, i) (prelay p) -> In i (ptookB p)).

  Definition FaithfulP (t : two) (p : ptruth) : Prop :=
    (forall f, In f (fq t) -> In f (pfwd p)) /\ (fqc t = true -> forall f, In f (pfwd p) -> In f (fq t)) /\
    (forall j i, In (j, Relayed i) (fr t) -> In (j, i) (prelay p)) /\
    (forall k, In k (pown p) -> In k (fo t)) /\
    (rc (rqs (oa J t)) = true -> forall k, In k (preadA p) -> In k (rkeys (rqs (oa J t)))) /\
    (wc (rqs (ob J t)) = true -> forall k, In k (pwroteB p) -> In k (wkeys (rqs (ob J t)))) /\
    (forall k, In k (wkeys (rqs (ob J t))) -> In k (pwroteB p)) /\
    (rc (rsp (ob J t)) = true -> forall i, In i (ptookB p) -> exists x, In x (r (rsp (ob J t))) /\ rs x = Some i).

  (** ** Record checks *)
  Theorem dangling_unfaithful t p : Physical p -> FaithfulP t p -> ~ Dangling J t.
  Proof.
    intros (P1 & _) (F1 & _ & _ & _ & F5 & F6 & _) (kA & kB & I & [(C & N)|(C & N)]);
      destruct (P1 kA kB (F1 _ I)) as (RA & WB); [exact (N (F6 C kB WB))|exact (N (F5 C kA RA))].
  Qed.

  Theorem unrelayed_unfaithful t p : Physical p -> FaithfulP t p -> ~ Unrelayed J t.
  Proof.
    intros (_ & P2) (_ & _ & F3 & _ & _ & _ & _ & F8) (C & y & i & _ & R & N).
    exact (N (F8 C i (P2 _ _ (F3 _ _ R)))).
  Qed.

  (** ** Errors of the proxy *)
  Definition EDupRelay (p : ptruth) : Prop :=
    exists j j' i, j <> j' /\ In (j, i) (prelay p) /\ In (j', i) (prelay p).

  Theorem duprelay_err t p : FaithfulP t p -> DupRelay J t -> EDupRelay p.
  Proof.
    intros (_ & _ & F3 & _) (y & y' & i & _ & _ & N & R & R'). exists (wi y), (wi y'), i.
    split; [exact N|split; [exact (F3 _ _ R)|exact (F3 _ _ R')]].
  Qed.

  Definition EUnasked (p : ptruth) : Prop :=
    exists kB, In kB (pwroteB p) /\ ~ In kB (map snd (pfwd p)) /\ ~ In kB (pown p).

  Theorem orphan2_err t p : FaithfulP t p -> XTwo.Orphan J t -> EUnasked p.
  Proof.
    intros (_ & F2 & _ & F4 & _ & _ & F7 & _) (C & _ & kB & W & N & No). exists kB.
    split; [exact (F7 kB W)|split].
    - intros I. apply in_map_iff in I as (f & E & I). apply N. apply in_map_iff. exists f. split; [exact E|exact (F2 C f I)].
    - intros I. exact (No (F4 kB I)).
  Qed.

  (** F261: one forwarding, the read and the write bound together.  The
      proxy really forwarded A exchange [kA] as B exchange [kB]; [x] is its
      own read of [kA] on hop A (a fact of its execution, as the reader's
      records are in [UErr]) and the forwarding's source; [y] is the
      instance it really generated on hop B for [kB].  The comparison uses
      the view of that read and of that instance. *)
  Definition EBadConv (t : two) (p : ptruth) (gB : @gt VB) : Prop :=
    exists kA kB x y, In (kA, kB) (pfwd p) /\ In kA (preadA p) /\
      In x (r (rqs (oa J t))) /\ rk x = Some kA /\
      In y (sent gB) /\ wk y = Some kB /\
      ~ fwdq J (rv x) (wv y) /\ ~ fwdqx J (rv x) (wv y).

  Theorem convq_err t p gB : Physical p -> FaithfulP t p -> Faithful (rqs (ob J t)) gB -> ConvQ J t -> EBadConv t p gB.
  Proof.
    intros (P1 & _) (F1 & _) (G1 & _) (kA & kB & x & y & I & X & Kx & Y & Ky & N & Nx).
    exists kA, kB, x, y. pose proof (F1 _ I) as I'. destruct (P1 _ _ I') as (RA & _).
    repeat split; first [exact I'|exact RA|exact X|exact Kx|exact (G1 _ Y)|exact Ky|exact N|exact Nx].
  Qed.
End Proxy.

(** Not vacuous: a physical proxy and a faithful record exist; the record
    checks are not vacuously true of every observation either, since an
    unfaithful one can have Dangling ([UErr2] registers it as such). *)
Example physical_empty : Physical (PT [] [] [] [] [] []).
Proof. split; intros ? ? []. Qed.
