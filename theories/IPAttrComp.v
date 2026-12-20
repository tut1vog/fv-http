(** * IP72-IP73, IP79 (attribution part) (file IPAttrComp): composition of binary attributions

    Intent Preservation (IP), phase IV-C (multi-hop attribution and exact
    composition).  Abstract; depends only on IP files and Stdlib.  No
    axiom is used.

    Direction convention (as in IPSeq): [R i j] says that output
    position [j] was produced from input position [i].  A two-segment
    chain has a first segment [R1] (input positions -> middle positions)
    and a second segment [R2] (middle positions -> output positions);
    the composite is
      [acomp R1 R2 i k := exists j, R1 i j /\ R2 j k]
    (first segment first, the order of IPCompose.comp and
    IPAuthComp.rcomp).

    IP72, the category laws.
    - [acomp_assoc]: associativity, pointwise, no hypothesis.
    - The identity attribution on [n] positions is IPSeq's [rdiag n];
      it is an identity only on bounded positions:
      [acomp_diag_l]: [acomp (rdiag n) R] is [R] restricted to sources
      below [n]; [acomp_diag_r]: [acomp R (rdiag m)] is [R] restricted to
      outputs below [m] (no hypothesis); [acomp_id_l], [acomp_id_r]:
      with [SrcIn] (resp. [DstIn]) they are [R]; [acomp_id_wf]: both under
      [AttrWF]; [acomp_id_needs_wf]: an attribution outside the bounds is
      cut by the identity.
    - [rflip_acomp]: the converse of a composite is the composite of the
      converses, in the opposite order.

    IP73, closure, each property on its own.
    - [acomp_srcin], [acomp_dstin], [acomp_wf]: well-formedness composes,
      and only the outer bounds are used: the middle bound of neither
      segment is needed.
    - [acomp_unique], [acomp_excl], [acomp_order]: uniqueness,
      exclusivity and order preservation compose with no hypothesis.
    - [acomp_exists]: existence composes when the second segment's
      sources lie inside the part of the middle the first segment
      reaches ([SrcIn (< l) R2] and [OExists l R1]);
      [acomp_exists_needs_bound]: a second segment that reads a middle
      position the first segment never produced (a middle message from
      nowhere) breaks it, although each segment has existence.
    - [acomp_cover]: dually, coverage composes when the first segment's
      outputs lie inside the part the second segment consumes;
      [acomp_cover_needs_bound].
    - [acomp_existsin]: existence with a shared witness
      (IPOrigin3.OExistsIn) composes when the second segment's predicate
      implies the middle bound; this is the form SD's [E2EOrigin] takes.
    - [acomp_bij], [acomp_idpres]: bijections and identity preservation
      compose.

    IP79 (attribution part), the converse: what the composite says about
    each segment.
    - [acomp_exists_last]: existence of the composite gives existence of
      the last segment; [acomp_cover_first]: coverage of the composite
      gives coverage of the first segment (no hypothesis).
    - [acomp_unique_first]: uniqueness of the composite gives uniqueness
      of the first segment on the middle positions the second segment
      consumes ([OCover l R2], [DstIn l R1]); [acomp_unique_last]:
      uniqueness of the last segment when every middle source of [R2]
      has a source ([OExists l R1], [SrcIn (< l) R2]) and the first
      segment is exclusive; [acomp_excl_last], [acomp_excl_first]: the
      duals.
    - [acomp_not_reflect]: a duplication followed by a merge
      ([r_fork] then [r_join]) composes to the one-position identity, on
      which all origin properties and order hold; the first segment is
      not exclusive, the second not unique.  So the end-to-end origin
      properties do not give the per-hop ones without the hypotheses
      above. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPSeq IPSeqCount IPSeqOrder IPOrigin3.
Import ListNotations.

(** ** IP72 *)
Definition acomp (R1 R2 : Attr) : Attr := fun i k => exists j, R1 i j /\ R2 j k.

Theorem acomp_assoc (R1 R2 R3 : Attr) i k : acomp (acomp R1 R2) R3 i k <-> acomp R1 (acomp R2 R3) i k.
Proof.
  unfold acomp. split.
  - intros (j' & (j & A & B) & C). exists j. split; [exact A|exists j'; auto].
  - intros (j & A & (j' & B & C)). exists j'. split; [exists j; auto|exact C].
Qed.

Theorem acomp_mono (R1 R1' R2 R2' : Attr) :
  (forall i j, R1 i j -> R1' i j) -> (forall j k, R2 j k -> R2' j k) -> forall i k, acomp R1 R2 i k -> acomp R1' R2' i k.
Proof. intros S T i k (j & A & B). exists j. auto. Qed.

Theorem acomp_ext (R1 R1' R2 R2' : Attr) :
  (forall i j, R1 i j <-> R1' i j) -> (forall j k, R2 j k <-> R2' j k) -> forall i k, acomp R1 R2 i k <-> acomp R1' R2' i k.
Proof.
  intros S T i k. split; apply acomp_mono; intros a b; first [apply S|apply T].
Qed.

Theorem acomp_diag_l n R i k : acomp (rdiag n) R i k <-> i < n /\ R i k.
Proof. unfold acomp, rdiag. split; [intros (j & (<- & L) & H); auto|intros (L & H); exists i; auto]. Qed.

Theorem acomp_diag_r m R i k : acomp R (rdiag m) i k <-> R i k /\ k < m.
Proof. unfold acomp, rdiag. split; [intros (j & H & (-> & L)); auto|intros (H & L); exists k; auto]. Qed.

Theorem acomp_id_l n R : SrcIn (fun i => i < n) R -> forall i k, acomp (rdiag n) R i k <-> R i k.
Proof. intros S i k. rewrite acomp_diag_l. split; [tauto|intros H; exact (conj (S i k H) H)]. Qed.

Theorem acomp_id_r m R : DstIn m R -> forall i k, acomp R (rdiag m) i k <-> R i k.
Proof. intros D i k. rewrite acomp_diag_r. split; [tauto|intros H; exact (conj H (D i k H))]. Qed.

Theorem acomp_id_wf n m R :
  AttrWF n m R -> forall i k, (acomp (rdiag n) R i k <-> R i k) /\ (acomp R (rdiag m) i k <-> R i k).
Proof.
  intros W. apply attrwf_split in W as (S & D). intros i k. exact (conj (acomp_id_l n R S i k) (acomp_id_r m R D i k)).
Qed.

(** The identity on zero positions cuts everything: the laws need the bounds. *)
Theorem acomp_id_needs_wf :
  r_one 0 0 /\ ~ acomp (rdiag 0) r_one 0 0 /\ ~ acomp r_one (rdiag 0) 0 0.
Proof.
  split; [unfold r_one; auto|]. split; [rewrite acomp_diag_l; lia|rewrite acomp_diag_r; lia].
Qed.

Theorem rflip_acomp R1 R2 k i : rflip (acomp R1 R2) k i <-> acomp (rflip R2) (rflip R1) k i.
Proof. unfold rflip, acomp. split; intros (j & A & B); exists j; auto. Qed.

(** ** IP73 *)
Theorem acomp_srcin (G : nat -> Prop) R1 R2 : SrcIn G R1 -> SrcIn G (acomp R1 R2).
Proof. intros S i k (j & A & _). exact (S i j A). Qed.

Theorem acomp_dstin m R1 R2 : DstIn m R2 -> DstIn m (acomp R1 R2).
Proof. intros D i k (j & _ & B). exact (D j k B). Qed.

(** Only the outer bounds are used: [l] and [l'] need not agree. *)
Theorem acomp_wf n l l' m R1 R2 : AttrWF n l R1 -> AttrWF l' m R2 -> AttrWF n m (acomp R1 R2).
Proof.
  intros W1 W2. apply attrwf_split. apply attrwf_split in W1 as (S & _). apply attrwf_split in W2 as (_ & D).
  exact (conj (acomp_srcin _ R1 R2 S) (acomp_dstin m R1 R2 D)).
Qed.

Theorem acomp_unique R1 R2 : OUnique R1 -> OUnique R2 -> OUnique (acomp R1 R2).
Proof.
  intros U1 U2 i i' k (j & A & B) (j' & A' & B'). pose proof (U2 j j' k B B') as <-. exact (U1 i i' j A A').
Qed.

Theorem acomp_excl R1 R2 : OExcl R1 -> OExcl R2 -> OExcl (acomp R1 R2).
Proof.
  intros X1 X2 i k k' (j & A & B) (j' & A' & B'). pose proof (X1 i j j' A A') as <-. exact (X2 j k k' B B').
Qed.

Theorem acomp_order R1 R2 : OrderPres R1 -> OrderPres R2 -> OrderPres (acomp R1 R2).
Proof. intros O1 O2 i i' k k' (j & A & B) (j' & A' & B') L. exact (O2 j j' k k' B B' (O1 i i' j j' A A' L)). Qed.

Theorem acomp_exists l m R1 R2 :
  OExists l R1 -> OExists m R2 -> SrcIn (fun j => j < l) R2 -> OExists m (acomp R1 R2).
Proof.
  intros E1 E2 S k L. destruct (E2 k L) as (j & B). destruct (E1 j (S j k B)) as (i & A). exists i, j. auto.
Qed.

Theorem acomp_existsin l m (G1 G2 : nat -> Prop) R1 R2 :
  OExistsIn l G1 R1 -> OExistsIn m G2 R2 -> (forall j, G2 j -> j < l) -> OExistsIn m G1 (acomp R1 R2).
Proof.
  intros E1 E2 B k L. destruct (E2 k L) as (j & R & G). destruct (E1 j (B j G)) as (i & A & Gi).
  exists i. split; [exists j; auto|exact Gi].
Qed.

(** The second segment reads middle position 1, which the first segment never produced. *)
Definition r_from1 : Attr := fun j k => j = 1 /\ k = 0.

Theorem acomp_exists_needs_bound :
  OExists 1 r_one /\ AttrWF 1 1 r_one /\ OExists 1 r_from1 /\ AttrWF 2 1 r_from1 /\ ~ OExists 1 (acomp r_one r_from1).
Proof.
  unfold OExists, AttrWF, r_one, r_from1. split; [intros j L; exists 0; lia|]. split; [intros; lia|].
  split; [intros j L; exists 1; lia|]. split; [intros; lia|].
  intros H. destruct (H 0 ltac:(lia)) as (i & j & (_ & ->) & (E & _)). discriminate E.
Qed.

Theorem acomp_cover n l R1 R2 :
  OCover n R1 -> OCover l R2 -> DstIn l R1 -> OCover n (acomp R1 R2).
Proof.
  intros C1 C2 D i L. destruct (C1 i L) as (j & A). destruct (C2 j (D i j A)) as (k & B). exists k, j. auto.
Qed.

(** The first segment writes middle position 1, which the second segment never consumes. *)
Definition r_to1 : Attr := fun i j => i = 0 /\ j = 1.

Theorem acomp_cover_needs_bound :
  OCover 1 r_to1 /\ AttrWF 1 2 r_to1 /\ OCover 1 r_one /\ AttrWF 1 1 r_one /\ ~ OCover 1 (acomp r_to1 r_one).
Proof.
  unfold OCover, AttrWF, r_one, r_to1. split; [intros i L; exists 1; lia|]. split; [intros; lia|].
  split; [intros i L; exists 0; lia|]. split; [intros; lia|].
  intros H. destruct (H 0 ltac:(lia)) as (k & j & (_ & ->) & (E & _)). discriminate E.
Qed.

Theorem acomp_bij n l m R1 R2 : Bij n l R1 -> Bij l m R2 -> Bij n m (acomp R1 R2).
Proof.
  intros (W1 & E1 & U1 & X1 & C1) (W2 & E2 & U2 & X2 & C2).
  pose proof (proj1 (attrwf_split _ _ _) W1) as (_ & D1). pose proof (proj1 (attrwf_split _ _ _) W2) as (S2 & _).
  split; [exact (acomp_wf n l l m R1 R2 W1 W2)|]. split; [exact (acomp_exists l m R1 R2 E1 E2 S2)|].
  split; [exact (acomp_unique R1 R2 U1 U2)|]. split; [exact (acomp_excl R1 R2 X1 X2)|exact (acomp_cover n l R1 R2 C1 C2 D1)].
Qed.

Theorem acomp_idpres n l m R1 R2 : IdPres n l R1 -> IdPres l m R2 -> IdPres n m (acomp R1 R2).
Proof. intros (B1 & O1) (B2 & O2). exact (conj (acomp_bij n l m R1 R2 B1 B2) (acomp_order R1 R2 O1 O2)). Qed.

(** ** IP79 (attribution part) *)
Theorem acomp_exists_last m R1 R2 : OExists m (acomp R1 R2) -> OExists m R2.
Proof. intros E k L. destruct (E k L) as (i & j & _ & B). exists j. exact B. Qed.

Theorem acomp_cover_first n R1 R2 : OCover n (acomp R1 R2) -> OCover n R1.
Proof. intros C i L. destruct (C i L) as (k & j & A & _). exists j. exact A. Qed.

Theorem acomp_unique_first l R1 R2 : OUnique (acomp R1 R2) -> OCover l R2 -> DstIn l R1 -> OUnique R1.
Proof.
  intros U C D i i' j A A'. destruct (C j (D i j A)) as (k & B).
  apply (U i i' k); exists j; auto.
Qed.

Theorem acomp_excl_last l R1 R2 : OExcl (acomp R1 R2) -> OExists l R1 -> SrcIn (fun j => j < l) R2 -> OExcl R2.
Proof.
  intros X E S j k k' B B'. destruct (E j (S j k B)) as (i & A).
  apply (X i); exists j; auto.
Qed.

Theorem acomp_unique_last l R1 R2 :
  OUnique (acomp R1 R2) -> OExists l R1 -> SrcIn (fun j => j < l) R2 -> OExcl R1 -> OUnique R2.
Proof.
  intros U E S X j j' k B B'. destruct (E j (S j k B)) as (i & A). destruct (E j' (S j' k B')) as (i' & A').
  assert (Ei : i = i') by (apply (U i i' k); [exists j|exists j']; auto). subst i'. exact (X i j j' A A').
Qed.

Theorem acomp_excl_first l R1 R2 :
  OExcl (acomp R1 R2) -> OCover l R2 -> DstIn l R1 -> OUnique R2 -> OExcl R1.
Proof.
  intros X C D U i j j' A A'. destruct (C j (D i j A)) as (k & B). destruct (C j' (D i j' A')) as (k' & B').
  assert (Ek : k = k') by (apply (X i); [exists j|exists j']; auto). subst k'. exact (U j j' k B B').
Qed.

Lemma acomp_fork_join i k : acomp r_fork r_join i k <-> rdiag 1 i k.
Proof.
  unfold acomp, r_fork, r_join, rdiag. split; [intros (j & (-> & _) & (_ & ->)); lia|intros (<- & L)].
  exists 0. lia.
Qed.

Theorem acomp_not_reflect :
  Bij 1 1 (acomp r_fork r_join) /\ IdPres 1 1 (acomp r_fork r_join) /\
  AttrWF 1 2 r_fork /\ AttrWF 2 1 r_join /\ ~ OExcl r_fork /\ ~ OUnique r_join.
Proof.
  assert (B : Bij 1 1 (acomp r_fork r_join)).
  { destruct (bij_rdiag 1) as (W & E & U & X & C).
    split; [intros i k H; apply acomp_fork_join in H; exact (W i k H)|].
    split; [intros k L; destruct (E k L) as (i & H); exists i; apply acomp_fork_join, H|].
    split; [intros i i' k A B; apply acomp_fork_join in A, B; exact (U i i' k A B)|].
    split; [intros i k k' A B; apply acomp_fork_join in A, B; exact (X i k k' A B)|].
    intros i L. destruct (C i L) as (k & H). exists k. apply acomp_fork_join, H. }
  split; [exact B|]. split.
  - split; [exact B|]. intros i i' k k' A A' L. apply acomp_fork_join in A, A'. unfold rdiag in *. lia.
  - split; [exact (proj1 indep_excl)|]. split; [exact (proj1 indep_unique)|].
    split; [exact (proj1 (proj2 (proj2 (proj2 indep_excl))))|exact (proj1 (proj2 (proj2 indep_unique)))].
Qed.
