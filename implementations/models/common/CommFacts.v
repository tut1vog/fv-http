(** * DELTA31: the facts of a communication, for whoever judges it

    What an execution of a client, a proxy and an origin tells to somebody who
    wants to know if they understood each other: the interface between the
    models and a judgement.  No implementation is named, and no judgement: a
    fact is about what one role did or holds, and which two roles agree is for
    the reader to find out.

    - A [line] is one direction of one connection; a connection is named as the
      proxy names it.  Places are octets from the start of the line.
    - Five things happen to an octet on a line, and each has its own fact:
      its writer has made it ([Generated]), and put it on the connection
      ([Written]); the network has brought it ([Delivered]); the reader's
      program has it ([Arrived]); and has taken it as part of a message
      ([Consumed]).  This last is said of one octet, and of a message that has it:
      that a reader went on in its buffer is not enough.  One that it took away
      and that is in no message is [Dropped].
    - A message has a number on its line, for its writer ([Put]) and for its
      reader ([Got]).  That the two numbers mean the same is not said.
    - [Quit]: the reader will not go on with a message that it has begun and
      has not read to its end: it refused it, or it is closing.
    - [Decided]: the reader holds that the message ends at this place.  This is
      its decision on the framing, and not that it has read so far.
    - [Answer], [Paired], [Behalf], [Source], [SelfMade]: what each role has on
      its own books about which message is for which.
    - [Shuts]: the end that writes in this direction has closed its side.

    [Lasting] facts are for ever, once they are so.  The others tell of
    something that goes on: a message that still grows, or one that is still
    read.  A judge sees them at their moments ([Hist.Known]).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMCommon Require Import Facts.

Inductive way := ToServer | ToClient.
Record line := Line { ln_conn : conn; ln_way : way }.
(** How far a writer is with a message: more is to come; that was all; it gave
    the message up there. *)
Inductive grade := SoFar | Complete | GivenUp.

Inductive cfact :=
| Generated (l : line) (n : nat)           (* at least so many octets: these four *)
| Written (l : line) (n : nat)
| Delivered (l : line) (n : nat)
| Arrived (l : line) (n : nat)
| Consumed (l : line) (p : nat)            (* the octet at [p], as a part of a message *)
| Dropped (l : line) (p : nat)             (* that one was taken away, and is in no message *)
| Put (l : line) (i a z : nat) (g : grade) (fin : bool)   (* its writer has made message [i], from [a] to [z] *)
| Got (l : line) (i a z : nat) (g : grade) (fin : bool)   (* its reader took from [a] to [z] for message [i] *)
| Quit (l : line) (i : nat)                (* and it will take nothing more for [i], which it did not read to its end *)
| Decided (l : line) (i a z : nat)         (* and holds that [i], from [a], ends at [z] *)
| Answer (c : conn) (i j : nat)            (* the server of [c] gave response [i] when it was at request [j] *)
| Paired (c : conn) (i j : nat)            (* the client of [c] takes response [i] for its request [j] *)
| Behalf (k j n : nat)                     (* request [j] on [Up k] was made of request [n] of the client *)
| Source (i k m : nat)                     (* response [i] to the client was made of response [m] of [Up k] *)
| SelfMade (i : nat)                       (* or by the proxy itself *)
| Shuts (l : line).

Definition Lasting (f : cfact) : bool := match f with Consumed _ _ | Dropped _ _ | Decided _ _ _ _ | Quit _ _ => false | Put _ _ _ _ g _ | Got _ _ _ _ g _ => match g with SoFar => false | _ => true end | _ => true end.

(** Facts can be compared, so a moment can be looked for. *)
Lemma grade_dec (a b : grade) : {a = b} + {a <> b}. Proof. decide equality. Qed.
Definition span : Type := (nat * nat * grade * bool)%type.
Lemma span_dec (a b : span) : {a = b} + {a <> b}. Proof. repeat (decide equality). Qed.
Lemma opt_dec {T : Type} (D : forall a b : T, {a = b} + {a <> b}) (a b : option T) : {a = b} + {a <> b}. Proof. decide equality. Qed.
Lemma ospan_dec (a b : option span) : a = b \/ a <> b. Proof. destruct (opt_dec span_dec a b); auto. Qed.
Lemma opair_dec (a b : option (nat * nat)) : a = b \/ a <> b. Proof. assert (D : {a = b} + {a <> b}) by repeat (decide equality). destruct D; auto. Qed.
Lemma onat_dec (a b : option nat) : a = b \/ a <> b. Proof. destruct (opt_dec Nat.eq_dec a b); auto. Qed.
Lemma src_dec (x : nat * option (nat * nat)) l : In x l \/ ~ In x l. Proof. assert (D : {In x l} + {~ In x l}) by (apply in_dec; repeat (decide equality)). destruct D; auto. Qed.
