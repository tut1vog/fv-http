(** * Message readers on a connection, and prefix agreement of their streams

    Part of phase two of the composition theory (see [CompAgree] for the
    link to [Observe]).  Kept apart from [Observe] so that the HTTP/1.1
    files ([Stream], [ReqFwd], ...) can be proved as instances.

    - [mreader]: takes one request off the front of a carrier, with what
      is left and whether the connection closes after it;
    - [mstream]: the requests a receiver takes from one connection;
    - [mstream_comparable]: if two message readers agree whenever both
      accept (same request up to [R], same remainder), their request
      sequences on any carrier are prefix comparable.
      [Stream.stream_comparable] is the HTTP/1.1 instance. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec.
Import ListNotations.

(** ** Message readers: one request off the front of a carrier *)
Inductive mres (Q A : Type) := MAcc (q : Q) (rest : list A) (close : bool) | MRej | MMore.
Arguments MAcc {Q A}. Arguments MRej {Q A}. Arguments MMore {Q A}.

Definition mreader (Q A : Type) := list A -> mres Q A.

(** The requests a receiver takes from one connection, one after the
    other, until it rejects, waits, or closes after a request. *)
Fixpoint mstream {Q A} (mr : mreader Q A) (fuel : nat) (x : list A) : list Q :=
  match fuel with
  | 0 => []
  | S f =>
      match mr x with
      | MAcc q rest c => q :: (if c then [] else mstream mr f rest)
      | _ => []
      end
  end.

Definition comparable {X Y} (R : X -> Y -> Prop) (l1 : list X) (l2 : list Y) : Prop :=
  prefix_by R l1 l2 \/ prefix_by (fun b a => R a b) l2 l1.

Lemma prefix_by_cons {X Y} (R : X -> Y -> Prop) a b l1 l2 :
  R a b -> prefix_by R l1 l2 -> prefix_by R (a :: l1) (b :: l2).
Proof. intros H (k & Hk & F). exists (S k). split; [cbn; lia|]. cbn. constructor; assumption. Qed.

Lemma comparable_cons {X Y} (R : X -> Y -> Prop) a b l1 l2 :
  R a b -> comparable R l1 l2 -> comparable R (a :: l1) (b :: l2).
Proof.
  intros H [P|P]; [left|right]; apply prefix_by_cons; assumption.
Qed.

(** Two message readers agree on boundaries when, whenever both accept
    from the same carrier, they take related requests and leave the same
    remainder. *)
Definition BoundaryAgree {Q1 Q2 A} (R : Q1 -> Q2 -> Prop) (mr1 : mreader Q1 A) (mr2 : mreader Q2 A) : Prop :=
  forall x q1 r1 c1 q2 r2 c2, mr1 x = MAcc q1 r1 c1 -> mr2 x = MAcc q2 r2 c2 -> R q1 q2 /\ r1 = r2.

Theorem mstream_comparable {Q1 Q2 A} (R : Q1 -> Q2 -> Prop) (mr1 : mreader Q1 A) (mr2 : mreader Q2 A) :
  BoundaryAgree R mr1 mr2 -> forall fuel x, comparable R (mstream mr1 fuel x) (mstream mr2 fuel x).
Proof.
  intros B. induction fuel as [|f IH]; intros x; [left; apply prefix_by_nil|].
  cbn [mstream].
  destruct (mr1 x) as [q1 r1 c1| |] eqn:E1; [|left; apply prefix_by_nil|left; apply prefix_by_nil].
  destruct (mr2 x) as [q2 r2 c2| |] eqn:E2; [|right; apply prefix_by_nil|right; apply prefix_by_nil].
  destruct (B _ _ _ _ _ _ _ E1 E2) as [Hq <-].
  apply comparable_cons; [exact Hq|].
  destruct c1, c2; [left; apply prefix_by_nil|left; apply prefix_by_nil|right; apply prefix_by_nil|apply IH].
Qed.

