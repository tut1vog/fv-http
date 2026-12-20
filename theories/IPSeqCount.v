(** * IP58 (file IPSeqCount): the attribution as a bijection; count preservation

    Intent Preservation (IP), phase IV-A.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    [Bij n m R]: [R] stays inside [n] inputs and [m] outputs and
    satisfies the four origin properties.  This is a definition, not a
    safety notion: it is used to state what the four properties give
    together, each still being studied on its own in IPSeq.

    - [origin_fun]: [AttrWF], [OExists], [OUnique] give a source function
      [f] with [R i j <-> f j = i] on every output position.  The
      function is obtained without choice: the goal is a proposition, the
      list of sources of IPSeq.srcs_list is built by induction and [f j]
      is its [j]-th entry.
    - [bij_funs]: [Bij n m R] gives [m = n] and two functions [f]
      (output to input) and [g] (input to output), each the graph of [R]
      on its side, mutually inverse on the bounded positions.
    - [funs_bij]: conversely two mutually inverse bounded functions give
      a [Bij] relation (their graph [fgraph]), so [Bij] is exactly the
      relational form of a bijection between [{0..n-1}] and [{0..m-1}].
    - [bij_count]: [Bij n m R -> m = n] (IPSeq.origin_count_eq). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPSeq.
Import ListNotations.

Definition Bij (n m : nat) (R : Attr) : Prop :=
  AttrWF n m R /\ OExists m R /\ OUnique R /\ OExcl R /\ OCover n R.

Theorem origin_fun n m R :
  AttrWF n m R -> OExists m R -> OUnique R ->
  exists f : nat -> nat, forall j, j < m -> f j < n /\ forall i, R i j <-> f j = i.
Proof.
  intros W E U. destruct (srcs_list n m R) as (l & Ll & Hl).
  { intros j L. destruct (E j L) as (i & Rij). exists i. split; [exact (proj1 (W i j Rij))|exact Rij]. }
  exists (fun j => nth j l 0). intros j L.
  destruct (nth_error l j) as [i|] eqn:Ej; [|apply nth_error_None in Ej; lia].
  rewrite (nth_error_nth l j 0 Ej). destruct (Hl j i Ej) as (Li & Rij). split; [exact Li|].
  intros i'. split; [intros Ri'; exact (U i i' j Rij Ri')|intros <-; exact Rij].
Qed.

Theorem bij_count n m R : Bij n m R -> m = n.
Proof. intros (W & E & U & X & C). exact (origin_count_eq n m R W E U X C). Qed.

Theorem bij_funs n m R :
  Bij n m R ->
  m = n /\ exists f g : nat -> nat,
    (forall j, j < m -> f j < n /\ forall i, R i j <-> f j = i) /\
    (forall i, i < n -> g i < m /\ forall j, R i j <-> g i = j) /\
    (forall j, j < m -> g (f j) = j) /\ (forall i, i < n -> f (g i) = i).
Proof.
  intros B. split; [exact (bij_count n m R B)|]. destruct B as (W & E & U & X & C).
  destruct (origin_fun n m R W E U) as (f & Hf).
  destruct (origin_fun m n (rflip R) (rflip_wf n m R W) C (proj2 (rflip_unique R) X)) as (g & Hg).
  exists f, g. split; [exact Hf|]. split; [exact Hg|]. split.
  - intros j L. destruct (Hf j L) as (Lf & Ef). destruct (Hg (f j) Lf) as (_ & Eg). apply Eg, Ef. reflexivity.
  - intros i L. destruct (Hg i L) as (Lg & Eg). destruct (Hf (g i) Lg) as (_ & Ef). apply Ef, Eg. reflexivity.
Qed.

Definition fgraph (m : nat) (f : nat -> nat) : Attr := fun i j => j < m /\ f j = i.

Theorem funs_bij n m (f g : nat -> nat) :
  (forall j, j < m -> f j < n) -> (forall i, i < n -> g i < m) ->
  (forall j, j < m -> g (f j) = j) -> (forall i, i < n -> f (g i) = i) ->
  Bij n m (fgraph m f) /\ m = n.
Proof.
  intros Bf Bg GF FG. assert (B : Bij n m (fgraph m f)).
  { unfold Bij, AttrWF, OExists, OUnique, OExcl, OCover, fgraph. split; [intros i j (L & <-); split; [apply Bf, L|exact L]|].
    split; [intros j L; exists (f j); auto|]. split; [intros i i' j (_ & <-) (_ & <-); reflexivity|].
    split; [intros i j j' (L & E) (L' & E'); rewrite <- (GF j L), <- (GF j' L'); congruence|].
    intros i L. exists (g i). split; [apply Bg, L|apply FG, L]. }
  split; [exact B|exact (bij_count n m _ B)].
Qed.

Theorem bij_rdiag n : Bij n n (rdiag n).
Proof. destruct (rdiag_all n) as (W & E & U & X & C & _). exact (conj W (conj E (conj U (conj X C)))).  Qed.

Theorem bij_swap : Bij 2 2 r_swap.
Proof.
  unfold Bij, AttrWF, OExists, OUnique, OExcl, OCover, r_swap.
  split; [intros; lia|]. split; [intros j L; destruct j as [|[|j]]; [exists 1|exists 0|lia]; lia|].
  split; [intros; lia|]. split; [intros; lia|]. intros i L; destruct i as [|[|i]]; [exists 1|exists 0|lia]; lia.
Qed.

(** Each of the four properties is needed for [Bij]. *)
Theorem bij_needs_each :
  ~ Bij 1 2 r_one /\ ~ Bij 2 1 r_join /\ ~ Bij 1 2 r_fork /\ ~ Bij 2 1 r_one.
Proof.
  destruct indep_exists as (_ & N1 & _). destruct indep_unique as (_ & _ & N2 & _).
  destruct indep_excl as (_ & _ & _ & N3 & _). destruct indep_cover as (_ & _ & _ & _ & N4 & _).
  split; [intros (_ & E & _); exact (N1 E)|]. split; [intros (_ & _ & U & _); exact (N2 U)|].
  split; [intros (_ & _ & _ & X & _); exact (N3 X)|intros (_ & _ & _ & _ & C); exact (N4 C)].
Qed.
