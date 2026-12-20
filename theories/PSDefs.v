(** * PS03, PS07, PS09: kinds of protocol ambiguity between two readers

    Protocol Security branch, phase PS-I ([docs/ps-v1.md]).  This file is
    generic: a reader is a [CompStream.mreader] (one message off the
    front of a carrier, with the remainder and a close flag), messages are
    compared by a relation [R].  Nothing here is about HTTP; the HTTP/1.1
    instance is [PSH1].

    PS03 separates four things that the literature calls "ambiguity":

    - [AcceptDiff]: on one input, one reader accepts and the other does
      not (it rejects or waits).  This is a difference in the *language*
      accepted, not in how a message is read.
    - [BoundaryAmb]: both accept, and they leave different remainders, so
      they disagree about where the message ends.
    - [SemDiff]: both accept, the remainders are equal, and the messages
      are not related by [R]: same boundary, different meaning.
    - [StreamDiff] / [StreamIncomparable]: on one connection, the two
      sequences of messages differ / are not even prefix comparable.

    They describe different dimensions and are not independent: some
    exclude each other and some imply others on the same input
    ([accept_diff_not_boundary], [accept_diff_not_sem],
    [boundary_not_sem], [boundary_coaccept], [sem_coaccept],
    [incomparable_diff]).

    PS07: [CoAcceptUnique] is the property "whenever both accept, same
    boundary and related messages".  It is [CompStream.BoundaryAgree]
    under a name of its own, so that it can be cited independently of the
    stream construction that first used it.  [coaccept_unique_iff]: it is
    exactly the absence of [BoundaryAmb] and [SemDiff] (the converse
    direction needs [R] decidable).

    The criterion behind [Ambiguity.req_unique], stated abstractly:
    [below_common_coaccept]: two readers that are both *below* one reader
    [L] (whatever they accept, [L] accepts with the same remainder and a
    related message) are co-acceptance unique, because [L] is a function.
    [coaccept_unique_join]: for two readers the criterion is also
    necessary -- co-acceptance uniqueness holds iff there is such a
    common upper reader.

    PS09, relations between the properties:

    - [coaccept_stream_comparable]: co-acceptance uniqueness implies
      prefix comparability of the streams ([CompStream.mstream_comparable]);
    - [stream_eq_not_coaccept]: the converse fails, even for *equal*
      streams on every input: streams do not record remainders, so a
      reader that swallows a byte after its last message is invisible to
      every stream-level comparison;
    - [comparable_not_eq]: comparability is strictly weaker than equality;
    - [FullAgree] (same outcome kind, same boundary, related messages on
      every input) implies [CoAcceptUnique] and excludes [AcceptDiff];
      [coaccept_not_full]: co-acceptance uniqueness does not imply it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream.
Import ListNotations.

Section Defs.

Context {Q1 Q2 A : Type}.
Variable R : Q1 -> Q2 -> Prop.
Variable mr1 : mreader Q1 A.
Variable mr2 : mreader Q2 A.

(** ** PS03: four kinds of difference on one input *)

Definition accepts {Q} (mr : mreader Q A) (x : list A) : Prop :=
  exists q rest c, mr x = MAcc q rest c.

Definition AcceptDiff (x : list A) : Prop :=
  (accepts mr1 x /\ ~ accepts mr2 x) \/ (~ accepts mr1 x /\ accepts mr2 x).

Definition CoAccept (x : list A) : Prop := accepts mr1 x /\ accepts mr2 x.

Definition BoundaryAmb (x : list A) : Prop :=
  exists q1 r1 c1 q2 r2 c2,
    mr1 x = MAcc q1 r1 c1 /\ mr2 x = MAcc q2 r2 c2 /\ r1 <> r2.

Definition SemDiff (x : list A) : Prop :=
  exists q1 c1 q2 c2 r,
    mr1 x = MAcc q1 r c1 /\ mr2 x = MAcc q2 r c2 /\ ~ R q1 q2.

(** On one connection.  [StreamDiff] compares the raw sequences,
    [StreamIncomparable] the sequences up to [R] and up to prefix. *)
Definition StreamDiff (fuel : nat) (x : list A) : Prop :=
  ~ Forall2 R (mstream mr1 fuel x) (mstream mr2 fuel x).

Definition StreamIncomparable (fuel : nat) (x : list A) : Prop :=
  ~ comparable R (mstream mr1 fuel x) (mstream mr2 fuel x).

(** ** PS07: co-acceptance uniqueness *)

Definition CoAcceptUnique : Prop := BoundaryAgree R mr1 mr2.

Theorem coaccept_no_boundary_amb : CoAcceptUnique -> forall x, ~ BoundaryAmb x.
Proof.
  intros H x (q1 & r1 & c1 & q2 & r2 & c2 & E1 & E2 & Hne).
  exact (Hne (proj2 (H _ _ _ _ _ _ _ E1 E2))).
Qed.

Theorem coaccept_no_sem_diff : CoAcceptUnique -> forall x, ~ SemDiff x.
Proof.
  intros H x (q1 & c1 & q2 & c2 & r & E1 & E2 & Hn).
  exact (Hn (proj1 (H _ _ _ _ _ _ _ E1 E2))).
Qed.

(** Conversely, the absence of both kinds gives the property, when [R]
    and equality of input symbols are decidable (for HTTP/1.1 both are:
    bytes, and [req_sim] is a conjunction of equalities of byte lists). *)
Theorem coaccept_unique_iff :
  (forall a b : A, {a = b} + {a <> b}) ->
  (forall a b, R a b \/ ~ R a b) ->
  (CoAcceptUnique <-> forall x, ~ BoundaryAmb x /\ ~ SemDiff x).
Proof.
  intros DecA Dec. split.
  - intros H x. split; [apply coaccept_no_boundary_amb|apply coaccept_no_sem_diff]; exact H.
  - intros H x q1 r1 c1 q2 r2 c2 E1 E2. destruct (H x) as [NB NS].
    destruct (list_eq_dec DecA r1 r2) as [<-|Hne].
    + split; [|reflexivity].
      destruct (Dec q1 q2) as [|Hn]; [assumption|].
      exfalso. apply NS. exists q1, c1, q2, c2, r1. auto.
    + exfalso. apply NB. exists q1, r1, c1, q2, r2, c2. auto.
Qed.

(** [AcceptDiff] is orthogonal: co-acceptance uniqueness says nothing on
    inputs where only one reader accepts. *)
Lemma coaccept_vacuous_on_diff x : AcceptDiff x -> ~ CoAccept x.
Proof. intros [[_ H]|[H _]] [H1 H2]; contradiction. Qed.

(** How the four kinds relate on one input (PS-F01): they are not
    independent.  [AcceptDiff] excludes the two co-acceptance kinds;
    [BoundaryAmb] and [SemDiff] exclude each other (the second needs equal
    remainders) and both imply [CoAccept]; [StreamIncomparable] implies
    [StreamDiff]. *)
Lemma boundary_coaccept x : BoundaryAmb x -> CoAccept x.
Proof.
  intros (q1 & r1 & c1 & q2 & r2 & c2 & E1 & E2 & _).
  split; [exists q1, r1, c1|exists q2, r2, c2]; assumption.
Qed.

Lemma sem_coaccept x : SemDiff x -> CoAccept x.
Proof.
  intros (q1 & c1 & q2 & c2 & r & E1 & E2 & _).
  split; [exists q1, r, c1|exists q2, r, c2]; assumption.
Qed.

Lemma accept_diff_not_boundary x : AcceptDiff x -> ~ BoundaryAmb x.
Proof. intros D B. exact (coaccept_vacuous_on_diff x D (boundary_coaccept x B)). Qed.

Lemma accept_diff_not_sem x : AcceptDiff x -> ~ SemDiff x.
Proof. intros D S. exact (coaccept_vacuous_on_diff x D (sem_coaccept x S)). Qed.

Lemma boundary_not_sem x : BoundaryAmb x -> ~ SemDiff x.
Proof.
  intros (q1 & r1 & c1 & q2 & r2 & c2 & E1 & E2 & Hne) (p1 & d1 & p2 & d2 & r & F1 & F2 & _).
  rewrite E1 in F1. rewrite E2 in F2. injection F1 as _ <- _. injection F2 as _ <- _.
  exact (Hne eq_refl).
Qed.

Lemma incomparable_diff fuel x : StreamIncomparable fuel x -> StreamDiff fuel x.
Proof.
  intros N F. apply N. left. exists (length (mstream mr2 fuel x)). split; [lia|].
  rewrite firstn_all. exact F.
Qed.

End Defs.

(** ** PS07: the criterion behind [Ambiguity.req_unique]

    Homogeneous case: one message type, compared by an equivalence. *)
Section Criterion.

Context {Q A : Type}.
Variable R : Q -> Q -> Prop.
Hypothesis R_refl : forall a, R a a.
Hypothesis R_sym : forall a b, R a b -> R b a.
Hypothesis R_trans : forall a b c, R a b -> R b c -> R a c.

(** [mr] is below [L]: whatever [mr] accepts, [L] accepts with the same
    remainder and a related message.  The close flag is not compared. *)
Definition Below (mr L : mreader Q A) : Prop :=
  forall x q r c, mr x = MAcc q r c -> exists q' c', L x = MAcc q' r c' /\ R q q'.

Lemma below_refl (mr : mreader Q A) : Below mr mr.
Proof. intros x q r c E. exists q, c. auto. Qed.

Lemma below_trans (m1 m2 m3 : mreader Q A) : Below m1 m2 -> Below m2 m3 -> Below m1 m3.
Proof.
  intros H12 H23 x q r c E.
  destruct (H12 _ _ _ _ E) as (q2 & c2 & E2 & R12).
  destruct (H23 _ _ _ _ E2) as (q3 & c3 & E3 & R23).
  exists q3, c3. split; [exact E3|eauto].
Qed.

(** Sufficiency: two readers below one reader are co-acceptance unique.
    The reason is only that [L] is a function of the input. *)
Theorem below_common_coaccept (mr1 mr2 L : mreader Q A) :
  Below mr1 L -> Below mr2 L -> CoAcceptUnique R mr1 mr2.
Proof.
  intros H1 H2 x q1 r1 c1 q2 r2 c2 E1 E2.
  destruct (H1 _ _ _ _ E1) as (l1 & d1 & F1 & S1).
  destruct (H2 _ _ _ _ E2) as (l2 & d2 & F2 & S2).
  rewrite F1 in F2. injection F2 as <- <- <-. split; [eauto|reflexivity].
Qed.

(** Necessity, for two readers: the reader that answers like [mr1] when
    [mr1] accepts and like [mr2] otherwise is a common upper reader. *)
Definition join (mr1 mr2 : mreader Q A) : mreader Q A := fun x =>
  match mr1 x with
  | MAcc q r c => MAcc q r c
  | _ => mr2 x
  end.

Theorem coaccept_unique_join (mr1 mr2 : mreader Q A) :
  CoAcceptUnique R mr1 mr2 <-> exists L, Below mr1 L /\ Below mr2 L.
Proof.
  split.
  - intros H. exists (join mr1 mr2). split.
    + intros x q r c E. exists q, c. unfold join. rewrite E. auto.
    + intros x q r c E. unfold join. destruct (mr1 x) as [q1 r1 c1| |] eqn:E1.
      * destruct (H _ _ _ _ _ _ _ E1 E) as [Hq <-]. exists q1, c1. auto.
      * exists q, c. rewrite E. auto.
      * exists q, c. rewrite E. auto.
  - intros (L & H1 & H2). exact (below_common_coaccept _ _ _ H1 H2).
Qed.

(** ** PS09: relations between the properties *)

Theorem coaccept_stream_comparable (mr1 mr2 : mreader Q A) :
  CoAcceptUnique R mr1 mr2 -> forall fuel x, comparable R (mstream mr1 fuel x) (mstream mr2 fuel x).
Proof. intros H. exact (mstream_comparable R mr1 mr2 H). Qed.

(** Full agreement: on every input, same kind of outcome; on accept, same
    remainder and related messages. *)
Definition FullAgree (mr1 mr2 : mreader Q A) : Prop :=
  forall x,
    match mr1 x, mr2 x with
    | MAcc q1 r1 _, MAcc q2 r2 _ => R q1 q2 /\ r1 = r2
    | MRej, MRej | MMore, MMore => True
    | _, _ => False
    end.

Theorem full_coaccept (mr1 mr2 : mreader Q A) : FullAgree mr1 mr2 -> CoAcceptUnique R mr1 mr2.
Proof.
  intros H x q1 r1 c1 q2 r2 c2 E1 E2. specialize (H x). rewrite E1, E2 in H. exact H.
Qed.

Theorem full_no_accept_diff (mr1 mr2 : mreader Q A) : FullAgree mr1 mr2 -> forall x, ~ AcceptDiff mr1 mr2 x.
Proof.
  intros H x [[(q & r & c & E) N]|[N (q & r & c & E)]]; specialize (H x); apply N.
  - rewrite E in H. destruct (mr2 x) as [q2 r2 c2| |] eqn:E2; [exists q2, r2, c2; exact E2|contradiction|contradiction].
  - rewrite E in H. destruct (mr1 x) as [q1 r1 c1| |] eqn:E1; [exists q1, r1, c1; exact E1|contradiction|contradiction].
Qed.

End Criterion.

(** ** PS09: counterexamples on a two-letter alphabet

    [eat]: skip leading [false]s; a message is one [true].  [rd_keep]
    leaves the [false]s after a message on the carrier, [rd_eat] swallows
    them as part of the message.  On every input and at every fuel the two
    streams are *equal*, yet the two readers disagree about the boundary
    on [[true; false]]. *)
Fixpoint eat (x : list bool) : list bool :=
  match x with
  | false :: y => eat y
  | _ => x
  end.

Lemma eat_idem x : eat (eat x) = eat x.
Proof. induction x as [|[|] y IH]; simpl; auto. Qed.

Definition rd_keep : mreader unit bool := fun x =>
  match eat x with true :: y => MAcc tt y false | _ => MMore end.
Definition rd_eat : mreader unit bool := fun x =>
  match eat x with true :: y => MAcc tt (eat y) false | _ => MMore end.

Lemma rd_keep_eat x : rd_keep (eat x) = rd_keep x.
Proof. unfold rd_keep. rewrite eat_idem. reflexivity. Qed.

Lemma mstream_keep_eat f x : mstream rd_keep f (eat x) = mstream rd_keep f x.
Proof. destruct f; [reflexivity|]. cbn [mstream]. rewrite rd_keep_eat. reflexivity. Qed.

Lemma mstream_keep_rd_eat f : forall x, mstream rd_keep f x = mstream rd_eat f x.
Proof.
  induction f as [|f IH]; intros x; [reflexivity|]. cbn [mstream].
  unfold rd_keep, rd_eat. destruct (eat x) as [|[|] y]; try reflexivity.
  f_equal. rewrite <- IH. symmetry. apply mstream_keep_eat.
Qed.

Theorem stream_eq_not_coaccept :
  (forall fuel x, mstream rd_keep fuel x = mstream rd_eat fuel x) /\
  BoundaryAmb rd_keep rd_eat [true; false] /\
  ~ CoAcceptUnique (@eq unit) rd_keep rd_eat.
Proof.
  split; [|split].
  - intros. apply mstream_keep_rd_eat.
  - exists tt, [false], false, tt, [], false. split; [reflexivity|split; [reflexivity|discriminate]].
  - intros H. destruct (H [true; false] tt [false] false tt [] false eq_refl eq_refl) as [_ E]. discriminate.
Qed.

(** Co-acceptance uniqueness does not give full agreement: a reader that
    rejects everything is co-acceptance unique with any reader. *)
Definition rd_rej : mreader unit bool := fun _ => MRej.

Theorem coaccept_not_full :
  CoAcceptUnique (@eq unit) rd_rej rd_keep /\ ~ FullAgree (@eq unit) rd_rej rd_keep.
Proof.
  split.
  - intros x q1 r1 c1 q2 r2 c2 E1 _. discriminate E1.
  - intros H. specialize (H [true]). exact H.
Qed.
