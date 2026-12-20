(** * IP63, IP67, IP68 (file IPSeqCSI): the extended sequence-level CSI and its exclusive form

    Intent Preservation (IP), phase IV-B.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    Contents as partial maps.  SD gives contents as maps [nat -> option
    C] (commit contents [c0], [cf]), not as lists; a list [X] is the map
    [nth_error X].
    - [PairsInF Q cx cy R]: every attributed pair whose two contents
      exist is in [Q]; [pinf_lists]: on lists it is IP-IV-A's
      [PairsIn] (by definition).
    - [CExists cx cy R] (IP63, content existence): both contents of
      every attributed pair exist.  [cexists_lists]: on lists it is
      exactly [AttrWF]; for arbitrary maps it is an independent
      condition (IPInstance7.cexists_needed).

    IP67, [SeqCSIPlus n m Q cx cy R3] on a ternary attribution, a
    conjunction of named attribution properties (none of them mentions
    SD):
      [O3Exists m R3] (existence), [O3Unique R3] (double uniqueness:
      source and intermediate identity), [SrcIn (< n) (proj3 R3)]
      (source validity), [CExists cx cy (proj3 R3)] (content
      existence), [PairsInF Q cx cy (proj3 R3)] (content policy along
      the attribution).
    [SeqCSI3] is the same in pointwise form (per final position: a pair
    with valid source, existing contents, in [Q], and unique);
    [seqcsi3_plus]: the two agree when attributed final positions are
    below [m].  [seqcsi_plus_lists]: on lists with a well-formed
    attribution, [SeqCSIPlus] is IP-IV-A's [SeqCSI] of the projection
    plus [WUnique] (what the projection forgets, IPOrigin3).

    IP68 (abstract part), [SeqRI := SeqCSIPlus /\ O3Excl].
    - [seqri_binary]: under [WUnique], [SeqRI] is a property of the
      binary projection: [OExists], [OUnique], [OExcl], source
      validity, content existence and [PairsInF];
    - [seqri_lists]: on lists with [Attr3WF] and [WUnique], it is
      [OExists], [OUnique], [OExcl] and [PairsIn] of the projection,
      the owner's target form ([AttrWF] then supplies validity and
      content existence);
    - neither [OCover] nor [OrderPres] is part of it
      ([seqri_not_cover_order]: a dropped input and an exchange). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPSeq IPSeqAuth IPSeqBridge IPOrigin3.
Import ListNotations.

(** ** Contents as partial maps (IP63) *)
Definition PairsInF {M1 M2} (Q : M1 -> M2 -> Prop) (cx : nat -> option M1) (cy : nat -> option M2) (R : Attr) : Prop :=
  forall i j a c, R i j -> cx i = Some a -> cy j = Some c -> Q a c.

Definition CExists {M1 M2} (cx : nat -> option M1) (cy : nat -> option M2) (R : Attr) : Prop :=
  forall i j, R i j -> (exists a, cx i = Some a) /\ (exists c, cy j = Some c).

Theorem pinf_lists {M1 M2} (Q : M1 -> M2 -> Prop) X Y R : PairsInF Q (nth_error X) (nth_error Y) R <-> PairsIn Q X Y R.
Proof. reflexivity. Qed.

Lemma nth_some {M} (X : list M) i : (exists x, nth_error X i = Some x) <-> i < length X.
Proof.
  split; [intros (x & E); apply nth_error_Some; congruence|].
  intros L. destruct (nth_error X i) as [x|] eqn:E; [exists x; reflexivity|apply nth_error_None in E; lia].
Qed.

Theorem cexists_lists {M1 M2} (X : list M1) (Y : list M2) R : CExists (nth_error X) (nth_error Y) R <-> AttrWF (length X) (length Y) R.
Proof.
  split; intros H i j Rij; destruct (H i j Rij) as [A B]; split; apply nth_some; assumption.
Qed.

Theorem pinf_mono {M1 M2} (Q Q' : M1 -> M2 -> Prop) cx cy R :
  (forall a c, Q a c -> Q' a c) -> PairsInF Q cx cy R -> PairsInF Q' cx cy R.
Proof. intros S H i j a c Rij A C. apply S, (H i j a c Rij A C). Qed.

(** ** IP67 *)
Definition SeqCSIPlus {M1 M2} (n m : nat) (Q : M1 -> M2 -> Prop) (cx : nat -> option M1) (cy : nat -> option M2) (R3 : Attr3) : Prop :=
  O3Exists m R3 /\ O3Unique R3 /\ SrcIn (fun i => i < n) (proj3 R3) /\ CExists cx cy (proj3 R3) /\ PairsInF Q cx cy (proj3 R3).

Definition SeqCSI3 {M1 M2} (n m : nat) (Q : M1 -> M2 -> Prop) (cx : nat -> option M1) (cy : nat -> option M2) (R3 : Attr3) : Prop :=
  forall p, p < m -> exists j i a c, R3 i j p /\ i < n /\ cx i = Some a /\ cy p = Some c /\ Q a c /\
    forall j' i', R3 i' j' p -> j' = j /\ i' = i.

Theorem seqcsi3_plus {M1 M2} n m (Q : M1 -> M2 -> Prop) cx cy R3 :
  DstIn m (proj3 R3) -> (SeqCSI3 n m Q cx cy R3 <-> SeqCSIPlus n m Q cx cy R3).
Proof.
  intros D. split.
  - intros H.
    assert (U : O3Unique R3).
    { intros i j p i' j' A B. destruct (H p (D i p (ex_intro _ j A))) as (j0 & i0 & _ & _ & _ & _ & _ & _ & _ & V).
      destruct (V j i A) as [-> ->]. exact (V j' i' B). }
    split; [intros p L; destruct (H p L) as (j & i & _ & _ & Rp & _); exists i, j; exact Rp|]. split; [exact U|].
    split; [|split].
    + intros i p (j & Rp). destruct (H p (D i p (ex_intro _ j Rp))) as (j0 & i0 & _ & _ & R0 & L0 & _).
      rewrite (proj2 (U i0 j0 p i j R0 Rp)). exact L0.
    + intros i p (j & Rp). destruct (H p (D i p (ex_intro _ j Rp))) as (j0 & i0 & a & c & R0 & _ & A & C & _).
      rewrite (proj2 (U i0 j0 p i j R0 Rp)). split; [exists a; exact A|exists c; exact C].
    + intros i p a c (j & Rp) A C. destruct (H p (D i p (ex_intro _ j Rp))) as (j0 & i0 & a0 & c0 & R0 & _ & A0 & C0 & Q0 & _).
      rewrite <- (proj2 (U i0 j0 p i j R0 Rp)) in A0. rewrite A in A0. injection A0 as <-. rewrite C in C0. injection C0 as <-. exact Q0.
  - intros (E & U & S & C & P) p L. destruct (E p L) as (i & j & Rp).
    destruct (C i p (ex_intro _ j Rp)) as [(a & A) (c & Cc)].
    exists j, i, a, c. split; [exact Rp|]. split; [exact (S i p (ex_intro _ j Rp))|]. split; [exact A|]. split; [exact Cc|].
    split; [exact (P i p a c (ex_intro _ j Rp) A Cc)|]. intros j' i' B. exact (U i j p i' j' Rp B).
Qed.

Theorem seqcsi_plus_mono {M1 M2} n m (Q Q' : M1 -> M2 -> Prop) cx cy R3 :
  (forall a c, Q a c -> Q' a c) -> SeqCSIPlus n m Q cx cy R3 -> SeqCSIPlus n m Q' cx cy R3.
Proof. intros S (E & U & V & C & P). repeat (split; [assumption|]). exact (pinf_mono Q Q' cx cy _ S P). Qed.

Theorem seqcsi_plus_lists {M1 M2} (Q : M1 -> M2 -> Prop) X Y R3 :
  Attr3WF (length X) (length Y) R3 ->
  (SeqCSIPlus (length X) (length Y) Q (nth_error X) (nth_error Y) R3 <-> SeqCSI Q X Y (proj3 R3) /\ WUnique R3).
Proof.
  intros W. pose proof (proj1 (attr3wf_proj _ _ R3) W) as W'.
  unfold SeqCSIPlus. rewrite (seqcsi_decompose Q X Y _ W'), o3exists_proj, o3unique_iff, cexists_lists, pinf_lists.
  pose proof (proj1 (proj1 (attrwf_split _ _ _) W')) as S. tauto.
Qed.

(** ** IP68 (abstract part) *)
Definition SeqRI {M1 M2} (n m : nat) (Q : M1 -> M2 -> Prop) (cx : nat -> option M1) (cy : nat -> option M2) (R3 : Attr3) : Prop :=
  SeqCSIPlus n m Q cx cy R3 /\ O3Excl R3.

Theorem seqri_binary {M1 M2} n m (Q : M1 -> M2 -> Prop) cx cy R3 :
  WUnique R3 ->
  (SeqRI n m Q cx cy R3 <->
   OExists m (proj3 R3) /\ OUnique (proj3 R3) /\ OExcl (proj3 R3) /\
   SrcIn (fun i => i < n) (proj3 R3) /\ CExists cx cy (proj3 R3) /\ PairsInF Q cx cy (proj3 R3)).
Proof.
  intros W. unfold SeqRI, SeqCSIPlus. rewrite o3exists_proj, o3excl_proj, (o3unique_iff R3). tauto.
Qed.

Theorem seqri_lists {M1 M2} (Q : M1 -> M2 -> Prop) X Y R3 :
  Attr3WF (length X) (length Y) R3 -> WUnique R3 ->
  (SeqRI (length X) (length Y) Q (nth_error X) (nth_error Y) R3 <->
   OExists (length Y) (proj3 R3) /\ OUnique (proj3 R3) /\ OExcl (proj3 R3) /\ PairsIn Q X Y (proj3 R3)).
Proof.
  intros W U. rewrite (seqri_binary _ _ Q _ _ R3 U), cexists_lists, pinf_lists.
  pose proof (proj1 (attr3wf_proj _ _ R3) W) as W'. pose proof (proj1 (proj1 (attrwf_split _ _ _) W')) as S. tauto.
Qed.

Theorem seqri_lists_seqcsi {M1 M2} (Q : M1 -> M2 -> Prop) X Y R3 :
  Attr3WF (length X) (length Y) R3 -> WUnique R3 ->
  (SeqRI (length X) (length Y) Q (nth_error X) (nth_error Y) R3 <-> SeqCSI Q X Y (proj3 R3) /\ OExcl (proj3 R3)).
Proof.
  intros W U. rewrite (seqri_lists Q X Y R3 W U), (seqcsi_decompose Q X Y _ (proj1 (attr3wf_proj _ _ R3) W)). tauto.
Qed.

(** [SeqRI] holds on a dropped input and on an exchange: neither coverage nor order is part of it. *)
Definition r3_drop : Attr3 := fun i j p => i = 0 /\ j = 0 /\ p = 0.
Definition r3_swap : Attr3 := fun i j p => j = p /\ ((i = 0 /\ p = 1) \/ (i = 1 /\ p = 0)).

Lemma proj3_drop i p : proj3 r3_drop i p <-> r_one i p.
Proof. unfold proj3, r3_drop, r_one. split; [intros (j & ? & ? & ?); lia|intros (-> & ->); exists 0; lia]. Qed.

Lemma proj3_swap i p : proj3 r3_swap i p <-> r_swap i p.
Proof. unfold proj3, r3_swap, r_swap. split; [intros (j & _ & H); exact H|intros H; exists p; auto]. Qed.

Theorem seqri_not_cover_order :
  SeqRI 2 1 eq (nth_error [true; true]) (nth_error [true]) r3_drop /\ ~ OCover 2 (proj3 r3_drop) /\
  SeqRI 2 2 eq (nth_error [true; true]) (nth_error [true; true]) r3_swap /\ ~ OrderPres (proj3 r3_swap) /\
  OCover 2 (proj3 r3_swap).
Proof.
  split; [|split; [|split; [|split]]].
  - split; [split; [intros p L; exists 0, 0; unfold r3_drop; lia|]|].
    + split; [intros i j p i' j'; unfold r3_drop; lia|]. split; [intros i p H; apply proj3_drop in H; unfold r_one in H; lia|].
      split; [intros i p H; apply proj3_drop in H as (-> & ->); split; eexists; reflexivity|].
      intros i p a c H A C. apply proj3_drop in H as (-> & ->). cbn in A, C. congruence.
    + intros i j j' p p'. unfold r3_drop. lia.
  - intros C. destruct (C 1 ltac:(lia)) as (p & H). apply proj3_drop in H. unfold r_one in H. lia.
  - split; [split; [intros p L; destruct p as [|[|p]]; [exists 1, 0|exists 0, 1|lia]; unfold r3_swap; lia|]|].
    + split; [intros i j p i' j'; unfold r3_swap; lia|].
      split; [intros i p H; apply proj3_swap in H; unfold r_swap in H; lia|].
      split; [intros i p H; apply proj3_swap in H as [[-> ->]|[-> ->]]; split; eexists; reflexivity|].
      intros i p a c H A C. apply proj3_swap in H as [[-> ->]|[-> ->]]; cbn in A, C; congruence.
    + intros i j j' p p'. unfold r3_swap. lia.
  - intros O. specialize (O 0 1 1 0 ltac:(apply proj3_swap; unfold r_swap; lia) ltac:(apply proj3_swap; unfold r_swap; lia) ltac:(lia)). lia.
  - intros i L. destruct i as [|[|i]]; [exists 1|exists 0|lia]; apply proj3_swap; unfold r_swap; lia.
Qed.
