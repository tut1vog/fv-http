(** * IP52-IP55 (file IPSeq): occurrences, finite message sequences, attribution, origin properties

    Intent Preservation (IP), phase IV-A (multi-message intent and
    message identity).  Abstract; depends only on IP files and Stdlib.
    No axiom is used.  There is no connection state, scheduling or time
    here (those belong to the ES branch): an execution is a finite input
    sequence [X], a finite output sequence [Y] and an attribution
    relation between their positions.

    IP52, occurrence.  An occurrence is a position of a sequence together
    with the message found there ([occ], [OccOf]).  Two occurrences are
    the same occurrence iff their positions are equal ([SameOcc]); in a
    given sequence the position determines the content
    ([occ_pos_det], [occ_same_content]), the content does not determine
    the position ([content_not_occ]: [x; x] has two different occurrences
    with the same content).  The occurrences of [X] are exactly the
    positions below [length X] ([occ_bound]).

    IP53, sequence interpretation.  [SemAt S X : Sem nat I] reads a
    position by the message found there: positions are messages of a new
    message space, so every IP-I notion applies to them unchanged.
    [semat_nth]: on an occurrence it is [S] of the content;
    [semat_out]: outside the sequence a position means nothing;
    [semat_blind]: two positions with the same content have the same
    intents, so no interpretation of contents can tell two occurrences
    apart ([semat_ieq]: they are intent-equivalent for every observer).
    This is why identity, number and attribution have to be stated on
    positions, not on intents.

    IP54, attribution.  [Attr := nat -> nat -> Prop]: [R i j] says that
    output position [j] was produced from input position [i].  It is an
    arbitrary relation; [AttrWF n m R] says it stays inside [n] inputs
    and [m] outputs.

    IP55, origin properties (studied separately, never bundled):
    - [OExists m R]: every output has a source;
    - [OUnique R]: every output has at most one source;
    - [OExcl R]: every input produces at most one output;
    - [OCover n R]: every input produces an output;
    - [OrderPres R]: the attribution is strictly monotone.
    Independence ([indep_exists], [indep_unique], [indep_excl],
    [indep_cover]): each of the four fails while the other three hold, on
    two- or one-message sequences; [OCover] failing is the shape of a
    legal rejection, [OExcl] failing is a duplicated output, [OUnique]
    failing is a merge, [OExists] failing is an output from nowhere.

    Counting (constructive).  [inj_le]: if every output below [m] has a
    source below [n] and no input has two outputs, then [m <= n].  The
    proof does not extract a function from the relation by choice: since
    the goal is a proposition, it builds by induction on [m] a list of
    sources ([srcs_list]), shows that list has no duplicate, and applies
    [NoDup_incl_length] against [seq 0 n] (pigeonhole on bounded nats).
    - [origin_le]: [AttrWF], [OExists], [OExcl] give [m <= n] (the
      owner's statement [origin_count_le] also assumes [OUnique], which
      is not needed);
    - [cover_le]: [AttrWF], [OCover], [OUnique] give [n <= m];
    - [origin_count_eq]: all four give [m = n].
    The independence witnesses show that none of the hypotheses can be
    dropped: [indep_exists] and [indep_excl] have [m > n],
    [indep_unique] and [indep_cover] have [n > m]. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPIntent.
Import ListNotations.

(** ** IP52 *)
Record occ (M : Type) := Occ { o_pos : nat; o_msg : M }.
Arguments Occ {M}. Arguments o_pos {M}. Arguments o_msg {M}.

Definition OccOf {M} (X : list M) (o : occ M) : Prop := nth_error X (o_pos o) = Some (o_msg o).
Definition SameOcc {M} (o o' : occ M) : Prop := o_pos o = o_pos o'.
Definition SameContent {M} (o o' : occ M) : Prop := o_msg o = o_msg o'.

Theorem occ_same_content {M} (X : list M) o o' : OccOf X o -> OccOf X o' -> SameOcc o o' -> SameContent o o'.
Proof. unfold OccOf, SameOcc, SameContent. intros A B E. rewrite E in A. congruence. Qed.

Theorem occ_pos_det {M} (X : list M) o o' : OccOf X o -> OccOf X o' -> SameOcc o o' -> o = o'.
Proof.
  intros A B E. pose proof (occ_same_content X o o' A B E) as C.
  destruct o as [p x], o' as [p' x']. unfold SameOcc, SameContent in *. cbn in *. subst. reflexivity.
Qed.

Theorem content_not_occ {M} (x : M) :
  OccOf [x; x] (Occ 0 x) /\ OccOf [x; x] (Occ 1 x) /\ SameContent (Occ 0 x) (Occ 1 x) /\ ~ SameOcc (Occ 0 x) (Occ 1 x).
Proof. repeat split; unfold SameOcc; cbn; discriminate. Qed.

Theorem occ_bound {M} (X : list M) i : i < length X <-> exists x, OccOf X (Occ i x).
Proof.
  unfold OccOf. cbn. split.
  - intros L. destruct (nth_error X i) as [x|] eqn:E; [exists x; reflexivity|apply nth_error_None in E; lia].
  - intros (x & E). apply nth_error_Some. congruence.
Qed.

(** ** IP53 *)
Definition SemAt {M I} (S : Sem M I) (X : list M) : Sem nat I :=
  fun i k => exists x, nth_error X i = Some x /\ S x k.

(** Every position of the sequence means something. *)
Definition SeqInterp {M I} (S : Sem M I) (X : list M) : Prop :=
  forall i, i < length X -> Interpretable (SemAt S X) i.

Theorem semat_nth {M I} (S : Sem M I) X i x k : nth_error X i = Some x -> (SemAt S X i k <-> S x k).
Proof.
  intros E. split; [intros (x' & E' & H); rewrite E in E'; injection E' as <-; exact H|].
  intros H. exists x. auto.
Qed.

Theorem semat_out {M I} (S : Sem M I) X i : length X <= i -> ~ Interpretable (SemAt S X) i.
Proof. intros L (k & x & E & _). apply nth_error_None in L. congruence. Qed.

Theorem seqinterp_iff {M I} (S : Sem M I) X : SeqInterp S X <-> forall x, In x X -> Interpretable S x.
Proof.
  split.
  - intros H x Ix. apply In_nth_error in Ix as (i & E).
    assert (L : i < length X) by (apply nth_error_Some; congruence).
    destruct (H i L) as (k & x' & E' & Sk). rewrite E in E'. injection E' as <-. exists k. exact Sk.
  - intros H i L. destruct (nth_error X i) as [x|] eqn:E; [|apply nth_error_None in E; lia].
    destruct (H x (nth_error_In _ _ E)) as (k & Sk). exists k, x. auto.
Qed.

Theorem semat_blind {M I} (S : Sem M I) X i i' :
  nth_error X i = nth_error X i' -> forall k, SemAt S X i k <-> SemAt S X i' k.
Proof. intros E k. unfold SemAt. rewrite E. reflexivity. Qed.

Theorem semat_ieq {M I} (S : Sem M I) (O : Observer I) X i i' :
  nth_error X i = nth_error X i' -> IEq (SemAt S X) (SemAt S X) O i i'.
Proof. intros E k. unfold Seen. split; intros (k' & H & Q); exists k'; split; try exact Q; apply (semat_blind S X i i' E); exact H. Qed.

(** ** IP54 *)
Definition Attr : Type := nat -> nat -> Prop.

Definition AttrWF (n m : nat) (R : Attr) : Prop := forall i j, R i j -> i < n /\ j < m.

(** ** IP55 *)
Definition OExists (m : nat) (R : Attr) : Prop := forall j, j < m -> exists i, R i j.
Definition OUnique (R : Attr) : Prop := forall i i' j, R i j -> R i' j -> i = i'.
Definition OExcl (R : Attr) : Prop := forall i j j', R i j -> R i j' -> j = j'.
Definition OCover (n : nat) (R : Attr) : Prop := forall i, i < n -> exists j, R i j.
Definition OrderPres (R : Attr) : Prop := forall i i' j j', R i j -> R i' j' -> i < i' -> j < j'.

(** The converse relation: output-to-input. *)
Definition rflip (R : Attr) : Attr := fun j i => R i j.

Lemma rflip_wf n m R : AttrWF n m R -> AttrWF m n (rflip R).
Proof. intros W j i H. destruct (W i j H). auto. Qed.

Lemma rflip_exists n R : OExists n (rflip R) <-> OCover n R.
Proof. reflexivity. Qed.

Lemma rflip_unique R : OUnique (rflip R) <-> OExcl R.
Proof. split; intros H a b c; [intros A B; exact (H b c a A B)|intros A B; exact (H c a b A B)]. Qed.

Lemma rflip_excl R : OExcl (rflip R) <-> OUnique R.
Proof. split; intros H a b c; [intros A B; exact (H c a b A B)|intros A B; exact (H b c a A B)]. Qed.

(** ** Counting *)
Lemma srcs_list n m (R : Attr) :
  (forall j, j < m -> exists i, i < n /\ R i j) ->
  exists l, length l = m /\ forall j i, nth_error l j = Some i -> i < n /\ R i j.
Proof.
  induction m as [|m IH]; intros H.
  - exists []. split; [reflexivity|]. intros [|j] i E; discriminate.
  - destruct IH as (l & Ll & Hl); [intros j L; apply H; lia|].
    destruct (H m (Nat.lt_succ_diag_r m)) as (i0 & L0 & R0).
    exists (l ++ [i0]). split; [rewrite length_app; cbn; lia|].
    intros j i E. destruct (Nat.lt_ge_cases j (length l)) as [L|L].
    + rewrite nth_error_app1 in E by exact L. exact (Hl j i E).
    + rewrite nth_error_app2 in E by exact L. destruct (j - length l) as [|k] eqn:D.
      * cbn in E. injection E as <-. replace j with m by lia. auto.
      * destruct k; discriminate.
Qed.

(** Pigeonhole on bounded positions, for a relation. *)
Theorem inj_le n m (R : Attr) :
  (forall j, j < m -> exists i, i < n /\ R i j) -> (forall i j j', R i j -> R i j' -> j = j') -> m <= n.
Proof.
  intros H X. destruct (srcs_list n m R H) as (l & Ll & Hl).
  assert (N : NoDup l).
  { apply NoDup_nth_error. intros a b La E.
    destruct (nth_error l a) as [i|] eqn:Ea; [|apply nth_error_None in Ea; lia].
    destruct (Hl a i Ea) as (_ & Ra). destruct (Hl b i (eq_sym E)) as (_ & Rb). exact (X i a b Ra Rb). }
  assert (Inc : incl l (seq 0 n)).
  { intros i Ii. apply In_nth_error in Ii as (j & Ej). apply in_seq. destruct (Hl j i Ej). lia. }
  pose proof (NoDup_incl_length N Inc) as Le. rewrite length_seq in Le. lia.
Qed.

Theorem origin_le n m R : AttrWF n m R -> OExists m R -> OExcl R -> m <= n.
Proof.
  intros W E X. apply (inj_le n m R); [|exact X].
  intros j L. destruct (E j L) as (i & Rij). exists i. split; [exact (proj1 (W i j Rij))|exact Rij].
Qed.

(** The owner's statement; [OUnique] is not used. *)
Theorem origin_count_le n m R : AttrWF n m R -> OExists m R -> OUnique R -> OExcl R -> m <= n.
Proof. intros W E _ X. exact (origin_le n m R W E X). Qed.

Theorem cover_le n m R : AttrWF n m R -> OCover n R -> OUnique R -> n <= m.
Proof. intros W C U. exact (origin_le m n (rflip R) (rflip_wf n m R W) C (proj2 (rflip_excl R) U)). Qed.

Theorem origin_count_eq n m R : AttrWF n m R -> OExists m R -> OUnique R -> OExcl R -> OCover n R -> m = n.
Proof.
  intros W E U X C. pose proof (origin_le n m R W E X). pose proof (cover_le n m R W C U). lia.
Qed.

(** ** Witness attributions *)
(** One input to the first output only. *)
Definition r_one : Attr := fun i j => i = 0 /\ j = 0.
(** The first input to the first two outputs (a duplicated output). *)
Definition r_fork : Attr := fun i j => i = 0 /\ j <= 1.
(** The first two inputs to the first output (a merge). *)
Definition r_join : Attr := fun i j => i <= 1 /\ j = 0.
(** The first two positions exchanged (a reordering). *)
Definition r_swap : Attr := fun i j => (i = 0 /\ j = 1) \/ (i = 1 /\ j = 0).
(** The identity on the first [n] positions. *)
Definition rdiag (n : nat) : Attr := fun i j => i = j /\ i < n.

(** ** Independence of the four origin properties *)
Theorem indep_exists :
  AttrWF 1 2 r_one /\ ~ OExists 2 r_one /\ OUnique r_one /\ OExcl r_one /\ OCover 1 r_one /\ ~ 2 <= 1.
Proof.
  unfold AttrWF, OExists, OUnique, OExcl, OCover, r_one.
  split; [intros; lia|]. split; [intros H; destruct (H 1 ltac:(lia)) as (i & _ & E); discriminate E|].
  split; [intros; lia|]. split; [intros; lia|]. split; [intros i L; exists 0; lia|lia].
Qed.

Theorem indep_unique :
  AttrWF 2 1 r_join /\ OExists 1 r_join /\ ~ OUnique r_join /\ OExcl r_join /\ OCover 2 r_join /\ ~ 2 <= 1.
Proof.
  unfold AttrWF, OExists, OUnique, OExcl, OCover, r_join.
  split; [intros; lia|]. split; [intros j L; exists 0; lia|].
  split; [intros H; specialize (H 0 1 0 ltac:(lia) ltac:(lia)); discriminate H|].
  split; [intros; lia|]. split; [intros i L; exists 0; lia|lia].
Qed.

Theorem indep_excl :
  AttrWF 1 2 r_fork /\ OExists 2 r_fork /\ OUnique r_fork /\ ~ OExcl r_fork /\ OCover 1 r_fork /\ ~ 2 <= 1.
Proof.
  unfold AttrWF, OExists, OUnique, OExcl, OCover, r_fork.
  split; [intros; lia|]. split; [intros j L; exists 0; lia|]. split; [intros; lia|].
  split; [intros H; specialize (H 0 0 1 ltac:(lia) ltac:(lia)); discriminate H|].
  split; [intros i L; exists 0; lia|lia].
Qed.

Theorem indep_cover :
  AttrWF 2 1 r_one /\ OExists 1 r_one /\ OUnique r_one /\ OExcl r_one /\ ~ OCover 2 r_one /\ ~ 2 <= 1.
Proof.
  unfold AttrWF, OExists, OUnique, OExcl, OCover, r_one.
  split; [intros; lia|]. split; [intros j L; exists 0; lia|]. split; [intros; lia|]. split; [intros; lia|].
  split; [intros H; destruct (H 1 ltac:(lia)) as (j & E & _); discriminate E|lia].
Qed.

(** All four (and order preservation) hold on the identity. *)
Theorem rdiag_all n :
  AttrWF n n (rdiag n) /\ OExists n (rdiag n) /\ OUnique (rdiag n) /\ OExcl (rdiag n) /\ OCover n (rdiag n) /\ OrderPres (rdiag n).
Proof.
  unfold AttrWF, OExists, OUnique, OExcl, OCover, OrderPres, rdiag.
  split; [intros; lia|]. split; [intros j L; exists j; lia|]. split; [intros; lia|]. split; [intros; lia|].
  split; [intros i L; exists i; lia|intros; lia].
Qed.

(** The empty attribution. *)
Theorem rempty_props n m :
  AttrWF n m (fun _ _ => False) /\ OUnique (fun _ _ => False) /\ OExcl (fun _ _ => False) /\ OrderPres (fun _ _ => False) /\
  (OExists m (fun _ _ => False) <-> m = 0) /\ (OCover n (fun _ _ => False) <-> n = 0).
Proof.
  split; [intros i j []|]. split; [intros i i' j []|]. split; [intros i j j' []|]. split; [intros i i' j j' []|].
  split.
  - split; [|intros -> j L; lia]. intros H. destruct m as [|m]; [reflexivity|]. destruct (H 0 ltac:(lia)) as (_ & []).
  - split; [|intros -> i L; lia]. intros H. destruct n as [|n]; [reflexivity|]. destruct (H 0 ltac:(lia)) as (_ & []).
Qed.
