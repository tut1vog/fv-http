(** * IV1352, IV1353 (file PoolRight): what a proxy has to keep, with many
      clients

    [TRMany] has many clients of one intermediary, on any versions of HTTP, and
    says when there is no desync: what a client is given for its request must
    have been made upstream for a request sent for it ([TRMany.Sourced]).
    That is of the whole.  A proxy does not see what a response was made for;
    it sees what it takes it for.  Here is what can be asked of the proxy
    alone, and what is left for the connections.

    - [Ledger], the proxy's part: an octet that it gives to request [i] of
      client [k] is drawn from one that it took itself for the response to a
      request that it sent for the same [(k, i)].  This compares two records
      of the proxy, and says nothing of whether they are true of the server;
    - the part of each connection: there is no desync on it.  On a connection
      to a server this says that what the proxy took for the response to its
      request [j] was made for [j].  It is of two ends, and no client is in it;
    - [ledger_safe] (IV1352): together there is no desync;
    - [ledger_exact] (IV1353): if each connection is without a desync, all is on
      record, and nothing is given that was not taken for some response, then
      there is no desync if and only if [Ledger] holds.

    So [Ledger] is not one way among others to be safe: under these conditions
    it is what being safe comes to, seen from the proxy.  How a proxy gets
    there is open, and there are several ways ([PoolRule]).

    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRLink TRMany.
From FvHttp Require TRLinkDuty.
Import ListNotations.
Set Default Goal Selector "!".

Section RIGHT.
Variables (a b : engine).
Hypotheses (La : Lawful a) (St : Steady a) (Lb : Lawful b).
Variable t : list (jev (many a) b).
Hypotheses (R : JRun (many a) b t) (G : Goods (many a) b t).
Local Abbreviation D := (fun k => g_side a (at_c k (dn (many a) b t))).
Local Abbreviation U := (fun c => g_side b (ups (many a) b c t)).
Local Abbreviation drew := (drew_ (many a) b t).

(** Octet [p] of [x] was given to client [k] for its request [i]. *)
Definition Given_to (k : nat) (x : g_X a) (p i : nat) : Prop := exists q, s_for (D k) x p q /\ s_deeds (D k) (Asked q i).
(** The proxy took octet [p'] of [y] on [c] for the response to the request
    that it sent there for [(k, i)]. *)
Definition Taken_for (c : nat) (y : g_X b) (p' k i : nat) : Prop := exists j, s_takes (U c) y p' j /\ Sent_for a b t c j k i.
Definition Ledger : Prop := forall k x p i c y p', Given_to k x p i -> drew (k, x) p c y p' -> Taken_for c y p' k i.
(** What was taken for the response to [j] was made for [j]. *)
Lemma made_right c y p' j : ~ Desync_on (U c) -> s_takes (U c) y p' j -> exists q, s_for (U c) y p' q /\ s_deeds (U c) (Asked q j).
Proof.
  intros N T. pose proof (fair_up _ _ Lb _ R G c) as F. rewrite (side_desync _ F) in N. unfold Acts_of in N. rewrite (acts_desync _ _ _ _ (f_plain _ F)) in N.
  destruct (f_cause _ F ltac:(tauto) _ _ _ T) as [(q & Fq)|Z]; [|destruct N; left; right; exists y, p', j; auto].
  destruct (f_req _ F _ _ _ Fq) as (i & A & _). exists q. split; [exact Fq|]. destruct (Nat.eq_dec i j) as [->|Ne]; [exact A|]. destruct N. left. right. exists y, p', j. split; [exact T|]. right. exists q, i. auto.
Qed.
Theorem ledger_sourced : (forall c, ~ Desync_on (U c)) -> Ledger -> Sourced a b t.
Proof.
  intros Nu Le k x p q i c y p' F A Dr. destruct (Le k x p i c y p' (ex_intro _ q (conj F A)) Dr) as (j & T & S). destruct (made_right c y p' j (Nu c) T) as (q' & F' & A'). exists q', j. auto.
Qed.
(** IV1352 *)
Theorem ledger_safe : Ledger -> (forall k, ~ Desync_on (D k)) -> (forall c, ~ Desync_on (U c)) -> ~ Link_desync (many a) b t.
Proof. intros Le Nd Nu. exact (many_links a La St b Lb t R G (ledger_sourced Nu Le) Nd Nu). Qed.
(** Nothing is given to a client that was not taken for a response. *)
Definition All_taken : Prop := forall k x p i c y p', Given_to k x p i -> drew (k, x) p c y p' -> exists j, s_takes (U c) y p' j.
(** IV1353 *)
Theorem ledger_exact : On_record (many a) b t -> All_taken -> (forall k, ~ Desync_on (D k)) -> (forall c, ~ Desync_on (U c)) -> (~ Link_desync (many a) b t <-> Ledger).
Proof.
  intros [_ Rs] At Nd Nu. split; [|intros Le; exact (ledger_safe Le Nd Nu)]. intros N k x p i c y p' Gi Dr. destruct (At _ _ _ _ _ _ _ Gi Dr) as (j & T). exists j. split; [exact T|]. destruct (made_right c y p' j (Nu c) T) as (q' & F' & A').
  destruct (sent_there _ _ Lb _ c j R (ex_intro _ q' A')) as ([o|] & So); [|destruct (Rs _ _ So)]. destruct Gi as (q & F & A).
  enough (o = ClientRequest (code k i)) as -> by exact So. destruct (TRLinkDuty.origin_dec o (ClientRequest (code k i))) as [E|Ne]; [exact E|]. destruct N. apply (many_is a La St b Lb t R G). right. right. apply crosswise_is.
  exists (k, x), p, (on k q), (code k i), c, y, p'. cbn [many g_side sides s_for s_deeds]. split; [exists q; auto|]. split; [apply d_asked_on; now exists i|]. split; [exact Dr|]. right. exists q', j, o. auto.
Qed.
End RIGHT.
