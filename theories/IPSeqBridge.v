(** * IP60 (file IPSeqBridge): the relation layer against the sequence layer

    Intent Preservation (IP), phase IV-A.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    An execution [(X, Y, R)] induces a transformation in the sense of
    IP-I ([IPPreserve.Trans]): [Induced X Y R a c] holds when some
    attributed pair of occurrences carries the contents [a] and [c].

    What the relation layer sees.
    - [pin_induced]: a property of every attributed pair is exactly
      the same property of every pair of the induced relation.  So
      [taexact_induced]: [TAExact A S1 S2 (Induced X Y R)] is
      [AuthExactContent]; [tasound_induced] the same for [TASound];
      [ipexact_induced]: [IPExact] of the induced relation is
      [PairsIn (IEq ...)].
    - [pin_of_trans]: an execution whose induced relation lies in
      [T] inherits every guarantee proved for [T] at the relation layer
      (IP-I..III results apply to executions through this).

    What it does not see (the sequence analogue of
    [IPBridge.csi_not_relational]).  For every property [P] of relations
    that is invariant under extensional equality:
    - [bij_not_relational]: no [P] of the induced relation is equivalent
      to [Bij] on all executions;
    - [count_not_relational]: none is equivalent to [length X = length Y];
    - [idpres_not_relational]: none is equivalent to [IdPres].
    Witnesses: [[true]] to [[true]] with the identity, and [[true]] to
    [[true; true]] with a duplicated output, have the same induced
    relation ([induced_fork], [induced_one]); [[true; true]] to [[true;
    true]] with the identity and with the exchange as well
    ([induced_swap], [induced_diag2]).

    The shape of SD's [CommitSemIntegrity] (abstract mirror, no SD
    import).  [SeqCSI Q X Y R]: every output occurrence has a source,
    every source of it is that one, and the pair satisfies [Q].
    [seqcsi_decompose]: [SeqCSI Q] is exactly [OExists], [OUnique] and
    [PairsIn Q] (the abstract counterpart of
    [IPBridge.csi_decompose]: boundary part plus relational part); the
    relational part is [pin_induced], the boundary part is not
    relational.  Neither [OExcl] (SD: [E2EExclusive], which
    [RequestIntegrity] adds), nor [OCover] (SD leaves rejection legal),
    nor [OrderPres] is part of it ([seqcsi_not_excl]).

    Positions as messages.  [semat_ieq_nth]: intent equivalence of two
    positions read through [IPSeq.SemAt] is intent equivalence of their
    contents; [idpres_seqieq]: under [IdPres], IP-I exactness along the
    attribution ([PairsIn (IEq ...)]) is positionwise intent equivalence
    of the two sequences. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPIntent IPPreserve IPAuth IPSeq IPSeqAuth IPSeqCount IPSeqOrder.
Import ListNotations.

Definition Induced {M1 M2} (X : list M1) (Y : list M2) (R : Attr) : Trans M1 M2 :=
  fun a c => exists i j, R i j /\ nth_error X i = Some a /\ nth_error Y j = Some c.

Theorem pin_induced {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  PairsIn Q X Y R <-> forall a c, Induced X Y R a c -> Q a c.
Proof.
  split; [intros P a c (i & j & Rij & Ex & Ey); exact (P i j a c Rij Ex Ey)|].
  intros H i j x y Rij Ex Ey. apply H. exists i, j. auto.
Qed.

Theorem taexact_induced {M1 M2 I} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) X Y R :
  TAExact A S1 S2 (Induced X Y R) <-> AuthExactContent A S1 S2 X Y R.
Proof. unfold AuthExactContent. rewrite pin_induced. reflexivity. Qed.

Theorem tasound_induced {M1 M2 I} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) X Y R :
  TASound A S1 S2 (Induced X Y R) <-> AuthContent A S1 S2 X Y R.
Proof. unfold AuthContent. rewrite pin_induced. reflexivity. Qed.

Theorem ipexact_induced {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) (O : Observer I) X Y R :
  IPExact S1 S2 O (Induced X Y R) <-> PairsIn (IEq S1 S2 O) X Y R.
Proof. rewrite pin_induced. reflexivity. Qed.

Theorem pin_of_trans {M1 M2} (Q : M1 -> M2 -> Prop) (T : Trans M1 M2) X Y R :
  (forall a c, Induced X Y R a c -> T a c) -> (forall a c, T a c -> Q a c) -> PairsIn Q X Y R.
Proof. intros S H. apply pin_induced. intros a c L. apply H, S, L. Qed.

Theorem induced_sub {M1 M2} (X : list M1) (Y : list M2) (R R' : Attr) :
  (forall i j, R i j -> R' i j) -> forall a c, Induced X Y R a c -> Induced X Y R' a c.
Proof. intros S a c (i & j & Rij & Ex & Ey). exists i, j. auto. Qed.

(** ** What the induced relation does not see *)
Definition tt_rel : Trans bool bool := fun a c => a = true /\ c = true.

Lemma induced_one : forall a c, Induced [true] [true] (rdiag 1) a c <-> tt_rel a c.
Proof.
  intros a c. unfold tt_rel. split.
  - intros (i & j & (<- & L) & Ex & Ey). destruct i; [|lia]. cbn in Ex, Ey. split; congruence.
  - intros (-> & ->). exists 0, 0. split; [unfold rdiag; lia|]. auto.
Qed.

Lemma induced_fork : forall a c, Induced [true] [true; true] r_fork a c <-> tt_rel a c.
Proof.
  intros a c. unfold tt_rel. split.
  - intros (i & j & (-> & L) & Ex & Ey). cbn in Ex. destruct j as [|[|j]]; cbn in Ey; [split; congruence|split; congruence|lia].
  - intros (-> & ->). exists 0, 0. split; [unfold r_fork; lia|]. auto.
Qed.

Lemma induced_diag2 : forall a c, Induced [true; true] [true; true] (rdiag 2) a c <-> tt_rel a c.
Proof.
  intros a c. unfold tt_rel. split.
  - intros (i & j & (<- & L) & Ex & Ey). destruct i as [|[|i]]; [| |lia]; cbn in Ex, Ey; split; congruence.
  - intros (-> & ->). exists 0, 0. split; [unfold rdiag; lia|]. auto.
Qed.

Lemma induced_swap : forall a c, Induced [true; true] [true; true] r_swap a c <-> tt_rel a c.
Proof.
  intros a c. unfold tt_rel. split.
  - intros (i & j & [[-> ->]|[-> ->]] & Ex & Ey); cbn in Ex, Ey; split; congruence.
  - intros (-> & ->). exists 0, 1. split; [unfold r_swap; lia|]. auto.
Qed.

Definition ExtInv (P : Trans bool bool -> Prop) : Prop :=
  forall T T', (forall a c, T a c <-> T' a c) -> P T -> P T'.

Lemma ext_move (P : Trans bool bool -> Prop) T T' :
  ExtInv P -> (forall a c, T a c <-> tt_rel a c) -> (forall a c, T' a c <-> tt_rel a c) -> P T -> P T'.
Proof. intros Ext A B H. apply (Ext tt_rel); [intros a c; symmetry; apply B|]. apply (Ext T); [exact A|exact H]. Qed.

Theorem bij_not_relational (P : Trans bool bool -> Prop) :
  ExtInv P -> ~ (forall X Y R, Bij (length X) (length Y) R <-> P (Induced X Y R)).
Proof.
  intros Ext H. apply (proj1 (proj2 (proj2 bij_needs_each))).
  apply (proj2 (H [true] [true; true] r_fork)). apply (ext_move P _ _ Ext induced_one induced_fork).
  apply (proj1 (H [true] [true] (rdiag 1))). apply bij_rdiag.
Qed.

Theorem count_not_relational (P : Trans bool bool -> Prop) :
  ExtInv P -> ~ (forall X Y R, AttrWF (length X) (length Y) R -> (length X = length Y <-> P (Induced X Y R))).
Proof.
  intros Ext H.
  assert (E : length [true] = length [true; true]).
  { apply (proj2 (H [true] [true; true] r_fork (proj1 indep_excl))). apply (ext_move P _ _ Ext induced_one induced_fork).
    apply (proj1 (H [true] [true] (rdiag 1) (proj1 (rdiag_all 1)))). reflexivity. }
  discriminate E.
Qed.

Theorem idpres_not_relational (P : Trans bool bool -> Prop) :
  ExtInv P -> ~ (forall X Y R, IdPres (length X) (length Y) R <-> P (Induced X Y R)).
Proof.
  intros Ext H. apply (proj2 (proj2 (proj2 (proj2 (swap_same_content true))))).
  apply (proj2 (H [true; true] [true; true] r_swap)). apply (ext_move P _ _ Ext induced_diag2 induced_swap).
  apply (proj1 (H [true; true] [true; true] (rdiag 2))). apply diag_idpres.
Qed.

(** ** The shape of SD's [CommitSemIntegrity] *)
Definition SeqCSI {M1 M2} (Q : M1 -> M2 -> Prop) (X : list M1) (Y : list M2) (R : Attr) : Prop :=
  forall j, j < length Y -> exists i x y, R i j /\ nth_error X i = Some x /\ nth_error Y j = Some y /\ Q x y /\
    forall i', R i' j -> i' = i.

Theorem seqcsi_decompose {M1 M2} (Q : M1 -> M2 -> Prop) X Y R :
  AttrWF (length X) (length Y) R ->
  (SeqCSI Q X Y R <-> OExists (length Y) R /\ OUnique R /\ PairsIn Q X Y R).
Proof.
  intros W. split.
  - intros H. assert (U : OUnique R).
    { intros i i' j A B. destruct (H j (proj2 (W i j A))) as (i0 & _ & _ & _ & _ & _ & _ & V).
      rewrite (V i A), (V i' B). reflexivity. }
    split; [intros j L; destruct (H j L) as (i & _ & _ & Rij & _); exists i; exact Rij|]. split; [exact U|].
    apply (srcauth_pairs Q X Y R U). intros j y Ey. assert (L : j < length Y) by (apply nth_error_Some; congruence).
    destruct (H j L) as (i & x & y' & Rij & Ex & Ey' & Qxy & _). rewrite Ey in Ey'. injection Ey' as <-.
    exists i, x. auto.
  - intros (E & U & P) j L. destruct (E j L) as (i & Rij). destruct (W i j Rij) as (Li & _).
    destruct (nth_error X i) as [x|] eqn:Ex; [|apply nth_error_None in Ex; lia].
    destruct (nth_error Y j) as [y|] eqn:Ey; [|apply nth_error_None in Ey; lia].
    exists i, x, y. split; [exact Rij|]. split; [first [exact Ex|reflexivity]|]. split; [first [exact Ey|reflexivity]|]. split; [exact (P i j x y Rij Ex Ey)|].
    intros i' Ri'. exact (U i' i j Ri' Rij).
Qed.

(** [SeqCSI] allows a duplicated output and a dropped input. *)
Theorem seqcsi_not_excl :
  SeqCSI eq [true; true] [true; true] r_fork /\ ~ OExcl r_fork /\ ~ OCover 2 r_fork.
Proof.
  destruct (same_content_dupdrop true) as (_ & P & W & E & U & _ & NX & NC).
  split; [|split; assumption]. apply seqcsi_decompose; [exact W|]. auto.
Qed.

(** ** Positions as messages (IP53 with IP-I) *)
Lemma seen_semat {M I} (S : Sem M I) (O : Observer I) X i x k :
  nth_error X i = Some x -> (Seen (SemAt S X) O i k <-> Seen S O x k).
Proof.
  intros E. split; intros (k' & H & Q); exists k'; split; try exact Q; [exact (proj1 (semat_nth S X i x k' E) H)|exact (proj2 (semat_nth S X i x k' E) H)].
Qed.

Theorem semat_ieq_nth {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) (O : Observer I) X Y i j x y :
  nth_error X i = Some x -> nth_error Y j = Some y ->
  (IEq (SemAt S1 X) (SemAt S2 Y) O i j <-> IEq S1 S2 O x y).
Proof.
  intros Ex Ey. unfold IEq. split; intros H k; [rewrite <- (seen_semat S1 O X i x k Ex), <- (seen_semat S2 O Y j y k Ey)|rewrite (seen_semat S1 O X i x k Ex), (seen_semat S2 O Y j y k Ey)]; apply H.
Qed.

(** Under identity preservation, content preservation along the attribution is positionwise intent equivalence. *)
Theorem idpres_seqieq {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) (O : Observer I) X Y R :
  IdPres (length X) (length Y) R ->
  (PairsIn (IEq S1 S2 O) X Y R <-> forall i, i < length X -> IEq (SemAt S1 X) (SemAt S2 Y) O i i).
Proof.
  intros Id. rewrite (idpres_pairs _ X Y R Id). destruct (idpres_diag _ _ R Id) as (L & _). split.
  - intros H i Li. destruct (nth_error X i) as [x|] eqn:Ex; [|apply nth_error_None in Ex; lia].
    destruct (nth_error Y i) as [y|] eqn:Ey; [|apply nth_error_None in Ey; lia].
    apply (semat_ieq_nth S1 S2 O X Y i i x y Ex Ey). exact (H i x y Ex Ey).
  - intros H i x y Ex Ey. apply (semat_ieq_nth S1 S2 O X Y i i x y Ex Ey), H. apply nth_error_Some. congruence.
Qed.
