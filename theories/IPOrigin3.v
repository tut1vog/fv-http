(** * IP62, IP66 (file IPOrigin3): ternary attribution and its binary projection

    Intent Preservation (IP), phase IV-B (formal correspondence between
    SD's boundary definitions and multi-message IP).  Abstract; depends
    only on IP files and Stdlib.  No axiom is used.

    IP62, ternary attribution.  [Attr3 := nat -> nat -> nat -> Prop]:
    [R3 i j p] says that the final position [p] was produced from the
    source position [i] through the intermediate identity [j] (in SD:
    the writer id of the last hop, IPSDBridge.Origin3).  [proj3 R3] is
    the binary attribution of IP-IV-A that forgets [j]
    ([proj3 R3 i p := exists j, R3 i j p]).

    Properties of the ternary attribution:
    - [O3Exists m R3]: every final position below [m] has a pair
      [(i, j)] (it is [OExists] of the projection, [o3exists_proj]);
    - [O3Unique R3]: SD's double uniqueness, at most one pair [(j, i)]
      per final position;
    - [WUnique R3]: at most one intermediate identity per final position
      (whatever the source); [JFun R3]: at most one intermediate
      identity per (source, final) pair;
    - [O3Excl R3]: a source reaches at most one final position (it is
      [OExcl] of the projection, [o3excl_proj]).

    IP66, what the projection loses.
    - [o3unique_iff]: [O3Unique R3] is exactly [OUnique (proj3 R3)] and
      [WUnique R3]; [o3unique_jfun]: equally [OUnique (proj3 R3)] and
      [JFun R3] (the weakest lossless condition);
    - [wunique_srcfun]: [WUnique] and [SrcFun] (the source is a function
      of the intermediate identity) give [O3Unique] outright;
    - [proj_lossless]: under [WUnique] (in SD: [WellAnchored] writers,
      IPSDBridge.wa_wunique) the projection's uniqueness is the double
      uniqueness;
    - [proj_loses]: [r3_two], one source and one final position through
      two intermediate identities: its projection is the identity on one
      position (all four origin properties hold), [O3Unique], [WUnique]
      and [JFun] fail;
    - [o3unique_not_proj]: no property of the binary projection that is
      invariant under extensional equality is equivalent to [O3Unique]
      ([r3_two] and [r3_diag 1] have the same projection);
    - [jfun_not_wunique], [wunique_jfun]: [JFun] is strictly weaker than
      [WUnique], they agree when the projection is unique.

    IP64 (abstract part), existence with a shared witness.
    [OExistsIn m G R]: every output has a source satisfying [G] (one
    witness for both); [SrcIn G R]: every attributed source satisfies
    [G]; [DstIn m R]: every attributed output is below [m]
    ([attrwf_split]: [AttrWF] is [SrcIn] and [DstIn] for the bounds).
    [oexistsin_unique]: with [OUnique] the shared form is [OExists] and
    [SrcIn]; [oexistsin_not_srcin]: without it, a merge with one good and
    one bad source has the shared form and not [SrcIn]. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPSeq.
Import ListNotations.

(** ** IP62 *)
Definition Attr3 : Type := nat -> nat -> nat -> Prop.

Definition proj3 (R3 : Attr3) : Attr := fun i p => exists j, R3 i j p.

Definition Attr3WF (n m : nat) (R3 : Attr3) : Prop := forall i j p, R3 i j p -> i < n /\ p < m.
Definition O3Exists (m : nat) (R3 : Attr3) : Prop := forall p, p < m -> exists i j, R3 i j p.
Definition O3Unique (R3 : Attr3) : Prop := forall i j p i' j', R3 i j p -> R3 i' j' p -> j' = j /\ i' = i.
Definition WUnique (R3 : Attr3) : Prop := forall i j p i' j', R3 i j p -> R3 i' j' p -> j' = j.
Definition JFun (R3 : Attr3) : Prop := forall i j j' p, R3 i j p -> R3 i j' p -> j' = j.
Definition O3Excl (R3 : Attr3) : Prop := forall i j j' p p', R3 i j p -> R3 i j' p' -> p = p'.
(** The source is a function of the intermediate identity (in SD: the source map [s]). *)
Definition SrcFun (R3 : Attr3) : Prop := forall i i' j p p', R3 i j p -> R3 i' j p' -> i' = i.

Theorem attr3wf_proj n m R3 : Attr3WF n m R3 <-> AttrWF n m (proj3 R3).
Proof.
  split; [intros W i p (j & H); exact (W i j p H)|]. intros W i j p H. apply W. exists j. exact H.
Qed.

Theorem o3exists_proj m R3 : O3Exists m R3 <-> OExists m (proj3 R3).
Proof.
  split; intros H p L; destruct (H p L) as (i & HH); [destruct HH as (j & Q); exists i, j; exact Q|].
  destruct HH as (j & Q). exists i, j. exact Q.
Qed.

Theorem o3excl_proj R3 : O3Excl R3 <-> OExcl (proj3 R3).
Proof.
  split; [intros X i p p' (j & A) (j' & B); exact (X i j j' p p' A B)|].
  intros X i j j' p p' A B. apply (X i); [exists j|exists j']; assumption.
Qed.

(** ** IP66 *)
Theorem o3unique_proj R3 : O3Unique R3 -> OUnique (proj3 R3).
Proof. intros U i i' p (j & A) (j' & B). exact (eq_sym (proj2 (U i j p i' j' A B))). Qed.

Theorem o3unique_wunique R3 : O3Unique R3 -> WUnique R3.
Proof. intros U i j p i' j' A B. exact (proj1 (U i j p i' j' A B)). Qed.

Theorem o3unique_iff R3 : O3Unique R3 <-> OUnique (proj3 R3) /\ WUnique R3.
Proof.
  split; [intros U; exact (conj (o3unique_proj R3 U) (o3unique_wunique R3 U))|].
  intros (U & W) i j p i' j' A B. split; [exact (W i j p i' j' A B)|].
  apply (U i' i p); [exists j'|exists j]; assumption.
Qed.

Theorem o3unique_jfun R3 : O3Unique R3 <-> OUnique (proj3 R3) /\ JFun R3.
Proof.
  split.
  - intros U. split; [exact (o3unique_proj R3 U)|]. intros i j j' p A B. exact (proj1 (U i j p i j' A B)).
  - intros (U & J) i j p i' j' A B. assert (E : i' = i) by (apply (U i' i p); [exists j'|exists j]; assumption).
    subst i'. split; [exact (J i j j' p A B)|reflexivity].
Qed.

(** Writer uniqueness and a source function give double uniqueness (so the projection's uniqueness is automatic). *)
Theorem wunique_srcfun R3 : WUnique R3 -> SrcFun R3 -> O3Unique R3.
Proof.
  intros W F i j p i' j' A B. pose proof (W i j p i' j' A B) as ->. split; [reflexivity|exact (F i i' j p p A B)].
Qed.

Theorem proj_lossless R3 : WUnique R3 -> (OUnique (proj3 R3) <-> O3Unique R3).
Proof. intros W. rewrite o3unique_iff. tauto. Qed.

Theorem wunique_jfun R3 : OUnique (proj3 R3) -> (WUnique R3 <-> JFun R3).
Proof.
  intros U. split; [intros W i j j' p A B; exact (W i j p i j' A B)|].
  intros J. apply o3unique_wunique, o3unique_jfun. auto.
Qed.

(** One source, one final position, two intermediate identities. *)
Definition r3_two : Attr3 := fun i j p => i = 0 /\ j <= 1 /\ p = 0.
(** The identity, with the intermediate identity equal to the position. *)
Definition r3_diag (n : nat) : Attr3 := fun i j p => i = p /\ j = p /\ p < n.

Lemma proj3_r3_two i p : proj3 r3_two i p <-> rdiag 1 i p.
Proof.
  unfold proj3, r3_two, rdiag. split; [intros (j & -> & _ & ->); lia|intros (<- & L)]. exists 0. lia.
Qed.

Lemma proj3_r3_diag n i p : proj3 (r3_diag n) i p <-> rdiag n i p.
Proof. unfold proj3, r3_diag, rdiag. split; [intros (j & -> & _ & L); lia|intros (<- & L)]. exists i. lia. Qed.

Theorem r3_diag_props n :
  Attr3WF n n (r3_diag n) /\ O3Exists n (r3_diag n) /\ O3Unique (r3_diag n) /\ O3Excl (r3_diag n).
Proof.
  unfold Attr3WF, O3Exists, O3Unique, O3Excl, r3_diag.
  split; [intros; lia|]. split; [intros p L; exists p, p; lia|]. split; intros; lia.
Qed.

Theorem proj_loses :
  Attr3WF 1 1 r3_two /\ O3Exists 1 r3_two /\
  OUnique (proj3 r3_two) /\ OExcl (proj3 r3_two) /\ OCover 1 (proj3 r3_two) /\ OrderPres (proj3 r3_two) /\
  ~ O3Unique r3_two /\ ~ WUnique r3_two /\ ~ JFun r3_two.
Proof.
  unfold r3_two. split; [intros i j p; lia|]. split; [intros p L; exists 0, 0; lia|].
  split; [intros i i' p A B; apply proj3_r3_two in A; apply proj3_r3_two in B; unfold rdiag in *; lia|].
  split; [intros i p p' A B; apply proj3_r3_two in A; apply proj3_r3_two in B; unfold rdiag in *; lia|].
  split; [intros i L; exists 0; apply proj3_r3_two; unfold rdiag; lia|].
  split; [intros i i' p p' A B; apply proj3_r3_two in A; apply proj3_r3_two in B; unfold rdiag in *; lia|].
  split; [intros U; destruct (U 0 0 0 0 1 ltac:(cbv beta; lia) ltac:(cbv beta; lia)) as [E _]; discriminate E|].
  split; [intros U; specialize (U 0 0 0 0 1 ltac:(cbv beta; lia) ltac:(cbv beta; lia)); discriminate U|].
  intros U. specialize (U 0 0 1 0 ltac:(cbv beta; lia) ltac:(cbv beta; lia)). discriminate U.
Qed.

Theorem o3unique_not_proj (P : Attr -> Prop) :
  (forall R R', (forall i p, R i p <-> R' i p) -> P R -> P R') ->
  ~ (forall R3, O3Unique R3 <-> P (proj3 R3)).
Proof.
  intros Ext H. destruct proj_loses as (_ & _ & _ & _ & _ & _ & N & _). apply N, H.
  apply (Ext (proj3 (r3_diag 1))); [|apply H, (r3_diag_props 1)].
  intros i p. rewrite proj3_r3_diag, proj3_r3_two. reflexivity.
Qed.

(** [JFun] without [WUnique]: two sources, two identities, one final position. *)
Definition r3_jfun : Attr3 := fun i j p => p = 0 /\ i = j /\ i <= 1.

Theorem jfun_not_wunique : JFun r3_jfun /\ ~ WUnique r3_jfun /\ ~ OUnique (proj3 r3_jfun).
Proof.
  unfold r3_jfun. split; [intros i j j' p A B; lia|]. split.
  - intros W. specialize (W 0 0 0 1 1 ltac:(cbv beta; lia) ltac:(cbv beta; lia)). discriminate W.
  - intros U. specialize (U 0 1 0 ltac:(exists 0; lia) ltac:(exists 1; lia)). discriminate U.
Qed.

(** ** IP64 (abstract part): existence with a shared witness *)
Definition OExistsIn (m : nat) (G : nat -> Prop) (R : Attr) : Prop := forall j, j < m -> exists i, R i j /\ G i.
Definition SrcIn (G : nat -> Prop) (R : Attr) : Prop := forall i j, R i j -> G i.
Definition DstIn (m : nat) (R : Attr) : Prop := forall i j, R i j -> j < m.

Theorem attrwf_split n m R : AttrWF n m R <-> SrcIn (fun i => i < n) R /\ DstIn m R.
Proof.
  split; [intros W; split; intros i j H; destruct (W i j H); assumption|].
  intros (S & D) i j H. exact (conj (S i j H) (D i j H)).
Qed.

Theorem oexistsin_oexists m G R : OExistsIn m G R -> OExists m R.
Proof. intros H j L. destruct (H j L) as (i & Rij & _). exists i. exact Rij. Qed.

Theorem oexistsin_of m G R : OExists m R -> SrcIn G R -> OExistsIn m G R.
Proof. intros E S j L. destruct (E j L) as (i & Rij). exists i. exact (conj Rij (S i j Rij)). Qed.

Theorem oexistsin_unique m G R :
  DstIn m R -> OUnique R -> (OExistsIn m G R <-> OExists m R /\ SrcIn G R).
Proof.
  intros D U. split; [|intros (E & S); exact (oexistsin_of m G R E S)].
  intros H. split; [exact (oexistsin_oexists m G R H)|]. intros i j Rij.
  destruct (H j (D i j Rij)) as (i' & Ri' & G'). rewrite (U i i' j Rij Ri'). exact G'.
Qed.

Theorem srcin_mono (G G' : nat -> Prop) R : (forall i, G i -> G' i) -> SrcIn G R -> SrcIn G' R.
Proof. intros S H i j Rij. apply S, (H i j Rij). Qed.

Theorem oexistsin_not_srcin :
  OExistsIn 1 (fun i => i = 0) r_join /\ OExists 1 r_join /\ ~ SrcIn (fun i => i = 0) r_join /\ ~ OUnique r_join.
Proof.
  unfold OExistsIn, SrcIn, r_join. split; [intros j L; exists 0; lia|].
  split; [exact (proj1 (proj2 indep_unique))|]. split; [intros S; specialize (S 1 0 ltac:(cbv beta; lia)); discriminate S|].
  exact (proj1 (proj2 (proj2 indep_unique))).
Qed.
