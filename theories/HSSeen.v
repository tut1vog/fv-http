(** * HS685 (file HSSeen): what a view of an execution settles

    A property of an execution is *settled* by a way of looking at
    executions when any two runs that this way cannot tell apart agree on
    it.  The view is given as the relation "these two look the same", so
    that a view given by a set of facts, and not by a value, can be said
    as well.

    Nothing here is about HTTP: the file is the protocol-free part of
    HS682, moved out of [HSH3Seen] so that the HTTP/2 side ([HSH2Seen])
    can use the same four lemmas without taking the HTTP/3 closure with
    them.  [HSH3Seen] keeps the HTTP/3 instance. *)
From Stdlib Require Import List.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The definition and its four lemmas *)

Section Split.
Context {T : Type}.
Variables (run : T -> Prop) (same : T -> T -> Prop).

Definition Settles (P : T -> Prop) : Prop :=
  forall t1 t2, run t1 -> run t2 -> same t1 t2 -> (P t1 <-> P t2).

(** A property read off a value the view determines is settled by it. *)
Lemma view_settles {V} (view : T -> V) (P : T -> Prop) (Q : V -> Prop) :
  (forall t1 t2, same t1 t2 -> view t1 = view t2) ->
  (forall t, run t -> (P t <-> Q (view t))) -> Settles P.
Proof.
  intros Vw F t1 t2 R1 R2 S. rewrite (F _ R1), (F _ R2), (Vw _ _ S). reflexivity.
Qed.

(** And the other way round: a settled property agrees, on runs, with a
    property that the view alone decides, off runs as well. *)
Lemma settles_read (P : T -> Prop) :
  (forall t, same t t) -> (forall t1 t2, same t1 t2 -> same t2 t1) ->
  (forall t1 t2 t3, same t1 t2 -> same t2 t3 -> same t1 t3) ->
  Settles P -> exists Q : T -> Prop,
    (forall t1 t2, same t1 t2 -> (Q t1 <-> Q t2)) /\ (forall t, run t -> (P t <-> Q t)).
Proof.
  intros Rf Sy Tr S. exists (fun t => exists t', run t' /\ same t t' /\ P t').
  split.
  - intros t1 t2 E. split.
    + intros (t' & R' & S' & P'). exists t'. split; [exact R'|split; [exact (Tr _ _ _ (Sy _ _ E) S')|exact P']].
    + intros (t' & R' & S' & P'). exists t'. split; [exact R'|split; [exact (Tr _ _ _ E S')|exact P']].
  - intros t R. split.
    + intros Pt. exists t. split; [exact R|split; [exact (Rf t)|exact Pt]].
    + intros (t' & R' & S' & P'). exact (proj1 (S t' t R' R (Sy _ _ S')) P').
Qed.
End Split.

(** A coarser view settles no more than a finer one. *)
Lemma settles_finer {T} (run : T -> Prop) (same fine : T -> T -> Prop) (P : T -> Prop) :
  (forall t1 t2, fine t1 t2 -> same t1 t2) -> Settles run same P -> Settles run fine P.
Proof. intros Le S t1 t2 R1 R2 F. exact (S t1 t2 R1 R2 (Le _ _ F)). Qed.

(** A property settled on a set of runs is settled on any smaller set.
    This is the one-way street of HS-F383: what a view settles carries
    down to every sub-domain, while what it leaves open has to be left
    open by a witness of the sub-domain itself. *)
Lemma settles_domain {T} (run run' : T -> Prop) (same : T -> T -> Prop) (P : T -> Prop) :
  (forall t, run' t -> run t) -> Settles run same P -> Settles run' same P.
Proof. intros Le S t1 t2 R1 R2 E. exact (S t1 t2 (Le _ R1) (Le _ R2) E). Qed.

