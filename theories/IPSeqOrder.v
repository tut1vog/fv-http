(** * IP59 (file IPSeqOrder): order preservation against identity preservation

    Intent Preservation (IP), phase IV-A.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    [IdPres n m R := Bij n m R /\ OrderPres R]: the attribution is a
    bijection that keeps the order.  It is the formal reading of
    "message identity is preserved" used here: each input occurrence
    corresponds to exactly one output occurrence, at the same rank.

    - [order_reflect]: [OExcl] and [OrderPres] make the attribution
      order-reflecting.
    - [order_diag]: [AttrWF], [OExists], [OExcl], [OCover], [OrderPres]
      force [m = n] and [R i j <-> i = j /\ i < n] ([OUnique] follows);
      [idpres_diag]: under [IdPres] the attribution is the identity on
      positions.  [diag_idpres]: the identity satisfies [IdPres].
    - [idpres_pairs]: under [IdPres], a property of the attributed pairs
      is the positionwise property; [idpres_content]: [IdPres] and equal
      attributed contents give [X = Y].

    Separations (identity is a property of the attribution, contents do
    not see it, IPSeq.semat_blind):
    - [swap_same_content]: [X = Y = [a; a]], the two equal inputs
      exchanged: a bijection, every attributed pair has equal content,
      the content sequences are equal, identity is not preserved;
    - [same_content_dupdrop]: [X = Y = [a; a]], both outputs from the
      first input, the second input dropped: equal content sequences,
      equal attributed contents, order kept, neither exclusive nor
      covering;
    - [reorder_not_order]: [[a; b]] to [[b; a]] with the exchange: a
      bijection with equal attributed contents, not order preserving;
    - [drop_order]: a dropped input (no coverage), the rest preserved;
    - [dup_order]: a duplicated output (no exclusivity), the rest
      preserved;
    - [idpres_not_content]: identity preserved, contents differ;
    - [content_eq_diag]: equal contents allow the identity attribution
      (so "content equal" says only that some identity-preserving
      attribution exists, not that the actual one is). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPSeq IPSeqAuth IPSeqCount.
Import ListNotations.

Definition IdPres (n m : nat) (R : Attr) : Prop := Bij n m R /\ OrderPres R.

Lemma order_reflect R i i' j j' : OExcl R -> OrderPres R -> R i j -> R i' j' -> j < j' -> i < i'.
Proof.
  intros X O A B L. destruct (lt_eq_lt_dec i i') as [[H|H]|H]; [exact H| |].
  - subst i'. pose proof (X i j j' A B). lia.
  - pose proof (O i' i j' j B A H). lia.
Qed.

Theorem order_diag n m R :
  AttrWF n m R -> OExists m R -> OExcl R -> OCover n R -> OrderPres R ->
  m = n /\ forall i j, R i j <-> i = j /\ i < n.
Proof.
  intros W E X C O.
  assert (GE : forall j, j < m -> forall i, R i j -> j <= i).
  { induction j as [|j IH]; intros L i Rij; [lia|].
    destruct (E j ltac:(lia)) as (i' & Ri'). pose proof (IH ltac:(lia) i' Ri').
    pose proof (order_reflect R i' i j (S j) X O Ri' Rij ltac:(lia)). lia. }
  assert (LE : forall i, i < n -> forall j, R i j -> i <= j).
  { induction i as [|i IH]; intros L j Rij; [lia|].
    destruct (C i ltac:(lia)) as (j' & Rj'). pose proof (IH ltac:(lia) j' Rj').
    pose proof (O i (S i) j' j Rj' Rij ltac:(lia)). lia. }
  assert (D : forall i j, R i j -> i = j).
  { intros i j Rij. destruct (W i j Rij) as (Li & Lj). pose proof (GE j Lj i Rij). pose proof (LE i Li j Rij). lia. }
  assert (Emn : m = n).
  { destruct (lt_eq_lt_dec m n) as [[H|H]|H]; [|exact H|].
    - destruct (C m H) as (j & Rmj). destruct (W m j Rmj). pose proof (D m j Rmj). lia.
    - destruct (E n H) as (i & Rin). destruct (W i n Rin). pose proof (D i n Rin). lia. }
  split; [exact Emn|]. intros i j. split.
  - intros Rij. split; [exact (D i j Rij)|exact (proj1 (W i j Rij))].
  - intros (<- & L). destruct (C i L) as (j & Rij). rewrite (D i j Rij) in Rij |- *. exact Rij.
Qed.

Theorem idpres_diag n m R : IdPres n m R -> m = n /\ forall i j, R i j <-> i = j /\ i < n.
Proof. intros ((W & E & _ & X & C) & O). exact (order_diag n m R W E X C O). Qed.

(** [OUnique] is implied by the other four properties. *)
Theorem order_unique n m R : AttrWF n m R -> OExists m R -> OExcl R -> OCover n R -> OrderPres R -> OUnique R.
Proof.
  intros W E X C O i i' j A B. destruct (order_diag n m R W E X C O) as (_ & D).
  apply D in A as (-> & _). apply D in B as (-> & _). reflexivity.
Qed.

Theorem diag_idpres n : IdPres n n (rdiag n).
Proof. split; [apply bij_rdiag|exact (proj2 (proj2 (proj2 (proj2 (proj2 (rdiag_all n))))))]. Qed.

Theorem idpres_pairs {M1 M2} (Q : M1 -> M2 -> Prop) (X : list M1) (Y : list M2) R :
  IdPres (length X) (length Y) R ->
  (PairsIn Q X Y R <-> forall i x y, nth_error X i = Some x -> nth_error Y i = Some y -> Q x y).
Proof.
  intros I. destruct (idpres_diag _ _ R I) as (_ & D). split.
  - intros P i x y Ex Ey. apply (P i i x y); [apply D; split; [reflexivity|apply nth_error_Some; congruence]|exact Ex|exact Ey].
  - intros H i j x y Rij Ex Ey. apply D in Rij as (<- & _). exact (H i x y Ex Ey).
Qed.

Theorem idpres_content {M} (X Y : list M) R : IdPres (length X) (length Y) R -> PairsIn eq X Y R -> X = Y.
Proof.
  intros I P. destruct (idpres_diag _ _ R I) as (Lxy & _). apply nth_error_ext. intros i.
  destruct (nth_error X i) as [x|] eqn:Ex; destruct (nth_error Y i) as [y|] eqn:Ey.
  - f_equal. exact (proj1 (idpres_pairs eq X Y R I) P i x y Ex Ey).
  - apply nth_error_None in Ey. assert (i < length X) by (apply nth_error_Some; congruence). lia.
  - apply nth_error_None in Ex. assert (i < length Y) by (apply nth_error_Some; congruence). lia.
  - reflexivity.
Qed.

(** ** Separations *)
Theorem swap_same_content {M} (a : M) :
  [a; a] = [a; a] /\ Bij 2 2 r_swap /\ PairsIn eq [a; a] [a; a] r_swap /\ ~ OrderPres r_swap /\ ~ IdPres 2 2 r_swap.
Proof.
  assert (NO : ~ OrderPres r_swap).
  { intros O. specialize (O 0 1 1 0 ltac:(unfold r_swap; lia) ltac:(unfold r_swap; lia) ltac:(lia)). lia. }
  split; [reflexivity|]. split; [exact bij_swap|]. split; [|split; [exact NO|intros (_ & O); exact (NO O)]].
  intros i j x y [[-> ->]|[-> ->]] Ex Ey; cbn in Ex, Ey; congruence.
Qed.

Theorem same_content_dupdrop {M} (a : M) :
  [a; a] = [a; a] /\ PairsIn eq [a; a] [a; a] r_fork /\ AttrWF 2 2 r_fork /\
  OExists 2 r_fork /\ OUnique r_fork /\ OrderPres r_fork /\ ~ OExcl r_fork /\ ~ OCover 2 r_fork.
Proof.
  unfold PairsIn, AttrWF, OExists, OUnique, OrderPres, OExcl, OCover, r_fork.
  split; [reflexivity|]. split; [intros i j x y (-> & L) Ex Ey; cbn in Ex; destruct j as [|[|j]]; cbn in Ey; congruence || lia|].
  split; [intros; lia|]. split; [intros j L; exists 0; lia|]. split; [intros; lia|]. split; [intros; lia|].
  split; [intros H; specialize (H 0 0 1 ltac:(lia) ltac:(lia)); discriminate H|].
  intros H. destruct (H 1 ltac:(lia)) as (j & E & _). discriminate E.
Qed.

Theorem reorder_not_order {M} (a b : M) :
  Bij 2 2 r_swap /\ PairsIn eq [a; b] [b; a] r_swap /\ ~ OrderPres r_swap.
Proof.
  destruct (swap_same_content a) as (_ & B & _ & N & _). split; [exact B|]. split; [|exact N].
  intros i j x y [[-> ->]|[-> ->]] Ex Ey; cbn in Ex, Ey; congruence.
Qed.

Theorem drop_order {M} (a b : M) :
  PairsIn eq [a; b] [a] r_one /\ AttrWF 2 1 r_one /\ OExists 1 r_one /\ OUnique r_one /\ OExcl r_one /\
  OrderPres r_one /\ ~ OCover 2 r_one.
Proof.
  destruct indep_cover as (W & E & U & X & N & _).
  split; [intros i j x y (-> & ->) Ex Ey; cbn in Ex, Ey; congruence|]. repeat (split; [assumption|]).
  split; [intros i i' j j' (-> & _) (-> & _) L; lia|exact N].
Qed.

Theorem dup_order {M} (a : M) :
  PairsIn eq [a] [a; a] r_fork /\ AttrWF 1 2 r_fork /\ OExists 2 r_fork /\ OUnique r_fork /\ OCover 1 r_fork /\
  OrderPres r_fork /\ ~ OExcl r_fork.
Proof.
  destruct indep_excl as (W & E & U & N & C & _).
  split; [intros i j x y (-> & L) Ex Ey; cbn in Ex; destruct j as [|[|j]]; cbn in Ey; congruence || lia|].
  repeat (split; [assumption|]). split; [intros i i' j j' (-> & _) (-> & _) L; lia|exact N].
Qed.

Theorem idpres_not_content : IdPres 1 1 (rdiag 1) /\ PairsIn (fun x y => x <> y) [true] [false] (rdiag 1) /\ [true] <> [false].
Proof.
  split; [apply diag_idpres|]. split; [|discriminate].
  intros i j x y (<- & L) Ex Ey. destruct i as [|i]; [|lia]. cbn in Ex, Ey. injection Ex as <-. injection Ey as <-. discriminate.
Qed.

Theorem content_eq_diag {M} (X : list M) : IdPres (length X) (length X) (rdiag (length X)) /\ PairsIn eq X X (rdiag (length X)).
Proof. split; [apply diag_idpres|]. intros i j x y (<- & _) Ex Ey. congruence. Qed.

(** Order preservation and bijectivity are independent. *)
Theorem order_bij_indep : (Bij 2 2 r_swap /\ ~ OrderPres r_swap) /\ (OrderPres r_one /\ ~ Bij 2 1 r_one).
Proof.
  destruct (reorder_not_order 0 0) as (B & _ & N). split; [split; assumption|].
  destruct (drop_order 0 0) as (_ & _ & _ & _ & _ & O & _). split; [exact O|exact (proj2 (proj2 (proj2 bij_needs_each)))].
Qed.
