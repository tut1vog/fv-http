(** * IP60 (file IPInstance6): instances, degenerate data and the summary of IP-IV-A

    Intent Preservation (IP), phase IV-A.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    - [dup_realised], [merge_realised]: the relation-level witnesses of
      IP50 ([IPInstance5.taexact_duplicates], [taexact_merges]) only show
      that an authorised-exact relation may be one-to-many or
      many-to-one.  Here one execution realises each: the induced
      relation of [IPSeqAuth.seq_duplicates] is authorised-exact
      ([TAExact]), the execution has one input occurrence and two output
      occurrences; dually for [seq_merges].  All messages are
      interpretable ([SeqInterp]).
    - [degenerate_seq]: empty sequences (every origin property holds,
      [m = n = 0]); the empty attribution (exists iff no output, cover
      iff no input); meaningless outputs (authorised content holds for
      every [A], so [SeqInterp] should be required with it).
    - [ip6_nonvacuous]: each new notion holds on a meaningful nonempty
      execution and fails on another. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPIntent IPPreserve IPCompose IPAuth IPInstance5.
From FvHttp Require Import IPSeq IPSeqAuth IPSeqCount IPSeqOrder IPSeqBridge.
Import ListNotations.

Lemma sid_seqinterp X : SeqInterp sid X.
Proof. apply seqinterp_iff. intros x _. apply fsem_interpretable. Qed.

(** ** The executions behind IP50 *)
Theorem dup_realised :
  TAExact from_false sid sid (Induced [false] [false; true] r_fork) /\
  Induced [false] [false; true] r_fork false false /\ Induced [false] [false; true] r_fork false true /\
  SeqInterp sid [false] /\ SeqInterp sid [false; true] /\
  OExists 2 r_fork /\ ~ OExcl r_fork /\ length [false; true] = 2 /\ length [false] = 1.
Proof.
  destruct seq_duplicates as (A & _ & E & _ & _ & N & _).
  split; [apply taexact_induced, A|].
  split; [exists 0, 0; split; [unfold r_fork; lia|auto]|].
  split; [exists 0, 1; split; [unfold r_fork; lia|auto]|].
  split; [apply sid_seqinterp|]. split; [apply sid_seqinterp|]. auto.
Qed.

Theorem merge_realised :
  TAExact to_true sid sid (Induced [false; true] [true] r_join) /\
  Induced [false; true] [true] r_join false true /\ Induced [false; true] [true] r_join true true /\
  SeqInterp sid [false; true] /\ SeqInterp sid [true] /\
  OExists 1 r_join /\ ~ OUnique r_join /\ length [true] = 1 /\ length [false; true] = 2.
Proof.
  destruct seq_merges as (A & _ & E & N & _).
  split; [apply taexact_induced, A|].
  split; [exists 0, 0; split; [unfold r_join; lia|auto]|].
  split; [exists 1, 0; split; [unfold r_join; lia|auto]|].
  split; [apply sid_seqinterp|]. split; [apply sid_seqinterp|]. auto.
Qed.

(** ** Degenerate data *)
Theorem degenerate_seq {M1 M2 I} (A : Auth I) (S1 : Sem M1 I) (S2 : Sem M2 I) (X : list M1) (Y : list M2) (R : Attr) :
  (AttrWF 0 0 R -> Bij 0 0 R /\ IdPres 0 0 R) /\
  (OExists (length Y) (fun _ _ => False) <-> Y = []) /\
  (OCover (length X) (fun _ _ => False) <-> X = []) /\
  PairsIn (AExact A S1 S2) X Y (fun _ _ => False) /\
  ((forall y, In y Y -> ~ Interpretable S2 y) -> AuthContent A S1 S2 X Y R).
Proof.
  split.
  - intros W. assert (B : Bij 0 0 R).
    { split; [exact W|]. split; [intros j L; lia|]. split; [intros i i' j H; destruct (W i j H); lia|].
      split; [intros i j j' H; destruct (W i j H); lia|intros i L; lia]. }
    split; [exact B|]. split; [exact B|]. intros i i' j j' H; destruct (W i j H); lia.
  - split; [|split; [|split]].
    + destruct (rempty_props 0 (length Y)) as (_ & _ & _ & _ & E & _). rewrite E. destruct Y; cbn; split; congruence.
    + destruct (rempty_props (length X) 0) as (_ & _ & _ & _ & _ & C). rewrite C. destruct X; cbn; split; congruence.
    + intros i j x y [].
    + apply authcontent_uninterp.
Qed.

(** ** Non-vacuity *)
Theorem ip6_nonvacuous :
  (OExists 1 r_one /\ ~ OExists 2 r_one) /\
  (OUnique r_one /\ ~ OUnique r_join) /\
  (OExcl r_one /\ ~ OExcl r_fork) /\
  (OCover 1 r_one /\ ~ OCover 2 r_one) /\
  (OrderPres (rdiag 2) /\ ~ OrderPres r_swap) /\
  (Bij 2 2 r_swap /\ ~ Bij 1 2 r_fork) /\
  (IdPres 2 2 (rdiag 2) /\ ~ IdPres 2 2 r_swap) /\
  (AuthContent eq sid sid [false; true] [false; true] (rdiag 2) /\ ~ AuthContent eq sid sid [false; true] [true; false] (rdiag 2)) /\
  (AuthExactContent from_false sid sid [false] [false; true] r_fork /\ ~ AuthContent eq sid sid [true] [false] (rdiag 1)) /\
  (SrcAuth (ASound eq sid sid) [true; false] [true] r_join /\ ~ SrcAuth (ASound eq sid sid) [false; true] [true; false] (rdiag 2)) /\
  (SeqInterp sid [false; true] /\ ~ SeqInterp (fun (_ : bool) (_ : bool) => False) [true]).
Proof.
  destruct indep_exists as (_ & NE & U1 & X1 & _). destruct indep_cover as (_ & E1 & _ & _ & NC & _).
  destruct indep_unique as (_ & _ & NU & _). destruct indep_excl as (_ & _ & _ & NX & _).
  destruct (swap_same_content true) as (_ & BS & _ & NO & NI).
  destruct (rdiag_all 2) as (_ & _ & _ & _ & _ & O2).
  destruct sep_not_shared as (_ & _ & _ & _ & _ & _ & _ & NS & NA).
  split; [split; assumption|]. split; [split; assumption|]. split; [split; assumption|].
  split; [split; [intros i L; exists 0; unfold r_one; lia|exact NC]|].
  split; [split; assumption|]. split; [split; [exact BS|exact (proj1 (proj2 (proj2 bij_needs_each)))]|].
  split; [split; [apply diag_idpres|exact NI]|].
  split; [split; [|exact NA]|].
  { intros i j x y (<- & _) Ex Ey. apply asound_sid. congruence. }
  split; [split; [exact (proj1 seq_duplicates)|exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 count_not_auth)))))))]|].
  split; [split; [exact (proj1 (proj2 srcauth_not_pairs))|exact NS]|].
  split; [apply sid_seqinterp|]. intros H. destruct (H 0 ltac:(cbn; lia)) as (k & x & _ & []).
Qed.
