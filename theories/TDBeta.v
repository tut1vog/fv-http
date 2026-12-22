(** * TD38, TD39 (file TDBeta): how two readings of one stream lie to each other

    Concept TD-beta, docs/td-iii-a-v1.md.  An internal concept, not a
    registered candidate.

    The object is a pair of segmentations of the same bytes.  [rel2] places
    two intervals to each other by the order of their ends (the relations of
    Allen's interval algebra); [table]: one entry for each message read and
    each message written.  No component, no byte, no length and no position
    is in it, and nothing is asked of how the segmentations came about.
    - [table_cross], [table_end]: both targets can be read off, on every
      execution.  [tab_order]: the table depends on the order of the
      positions alone.
    - [origin]: from which written messages does each message read take
      bytes?  A question stated without the targets.  [table_origin]: the
      table answers it.  [joint_no_origin]: the joint observation, and so
      the two answers, do not.  [origin_not_enough]: nor does it answer the
      targets: the two needs differ.
    - [table_below_t1]: strictly less than T1; [table_joint]: incomparable
      with the joint observation; [table_not_local]: not two one-sided
      observations; [table_not_ext]: it cannot be continued.
    - Reuse.  [no_compose]: the tables of A to B and of B to C do not give
      that of A to C, also for segmentations of the same bytes
      ([no_compose_chain]).  [aligned_trans]: they do in one case, when every
      message read is a message written.  [aligned_safe]: that case is
      exactly the case where both targets hold off.
    - Between readers.  [Compat M h r]: wherever both take a message of
      [M], they take the same length.  [compat_not_trans]: readers cannot be
      compared along a chain.  [hub]: they can through one that takes every
      message, and being compatible with it is meeting the contract of
      TD-alpha; [hub_rfc].

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Prefix PSRealize MTSufficiency JDDomain JDProfile JCOrder JCLocal JCComp TDContext TDJoint TDLayer TDContract TDAlpha.
Import ListNotations.

(** ** The table *)
Definition place : Type := comparison * comparison * comparison * comparison.
(** Starts, ends, start of the first to end of the second, end of the first to start of the second. *)
Definition rel2 (w r : nat * nat) : place := (fst w ?= fst r, snd w ?= snd r, fst w ?= snd r, snd w ?= fst r).
Definition tab (w r : list (nat * nat)) : list (list place) := map (fun y => map (fun x => rel2 x y) w) r.
Definition table (e : exec) : list (list place) := tab (wr e) (marks (rd e)).

Definition begins (p : place) : bool := match p with (Eq, (Eq | Gt), _, _) => true | _ => false end.
Definition misends (p : place) : bool := match p with (Eq, (Lt | Gt), _, _) => true | _ => false end.
Definition meets (p : place) : bool := match p with (_, _, Lt, Gt) => true | _ => false end.

Lemma existsb_map {X Y} (f : X -> Y) (g : Y -> bool) l : existsb g (map f l) = existsb (fun x => g (f x)) l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Theorem table_cross e : existsb (fun row => negb (existsb begins row)) (table e) = true <-> QCross e.
Proof.
  rewrite <- qcrossb_spec. unfold table, tab, qcrossb, marks. rewrite !existsb_map. erewrite existsb_same; [reflexivity|].
  intros ((s, m), c). cbn beta. rewrite existsb_map. f_equal. apply existsb_same. intros (a, b). unfold begins, rel2. cbn [fst snd].
  destruct (Nat.compare_spec a s) as [->|L|L].
  - rewrite Nat.eqb_refl. cbn [andb]. destruct (Nat.compare_spec b m); symmetry; [apply Nat.leb_le|apply Nat.leb_gt|apply Nat.leb_le]; lia.
  - replace (a =? s) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
  - replace (a =? s) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
Qed.

Theorem table_end e : existsb (existsb misends) (table e) = true <-> QEnd e.
Proof.
  rewrite <- qendb_spec. unfold table, tab, qendb, marks. rewrite !existsb_map. erewrite existsb_same; [reflexivity|].
  intros ((s, m), c). cbn beta. rewrite existsb_map. apply existsb_same. intros (a, b). unfold misends, rel2. cbn [fst snd].
  destruct (Nat.compare_spec a s) as [->|L|L].
  - rewrite Nat.eqb_refl. cbn [andb]. destruct (Nat.compare_spec b m); symmetry; [apply negb_false_iff, Nat.eqb_eq|apply negb_true_iff, Nat.eqb_neq|apply negb_true_iff, Nat.eqb_neq]; lia.
  - replace (a =? s) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
  - replace (a =? s) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
Qed.

(** Only the order counts: any strictly increasing change of the positions,
    a shift or another unit, leaves the table as it is. *)
Definition remap (f : nat -> nat) (l : list (nat * nat)) : list (nat * nat) := map (fun x => (f (fst x), f (snd x))) l.
Theorem tab_order f w r : (forall a b, a < b -> f a < f b) -> tab (remap f w) (remap f r) = tab w r.
Proof.
  intros M. assert (H : forall a b, (f a ?= f b) = (a ?= b)).
  { intros a b. destruct (Nat.compare_spec a b) as [->|L|L]; [apply Nat.compare_refl|apply Nat.compare_lt_iff, M, L|apply Nat.compare_gt_iff, M, L]. }
  unfold tab, remap. rewrite map_map. apply map_ext. intros y. rewrite map_map. apply map_ext. intros x. unfold rel2. cbn [fst snd]. rewrite !H. reflexivity.
Qed.

(** ** The origin of the bytes of a message read *)
Definition origin (e : exec) : list (list bool) :=
  map (fun y => map (fun x => (fst x <? snd y) && (fst y <? snd x)) (wr e)) (marks (rd e)).
Theorem table_origin e : origin e = map (map meets) (table e).
Proof.
  unfold origin, table, tab. rewrite map_map. apply map_ext. intros (s, m). rewrite map_map. apply map_ext. intros (a, b). unfold meets, rel2. cbn [fst snd].
  destruct (Nat.compare_spec a m), (Nat.compare_spec b s), (Nat.ltb_spec a m), (Nat.ltb_spec s b); try reflexivity; lia.
Qed.

Definition eo1 : exec := Ex [(0, 2); (2, 4)] [(0, 1, 1); (1, 4, 4)].
Definition eo2 : exec := Ex [(0, 2); (2, 4)] [(0, 3, 3); (3, 4, 4)].
Theorem joint_no_origin : Legal eo1 /\ Legal eo2 /\ wr eo1 = wr eo2 /\ joint eo1 = joint eo2 /\ origin eo1 <> origin eo2.
Proof. split; [legal|]. split; [legal|]. split; [reflexivity|]. split; [reflexivity|discriminate]. Qed.

Theorem origin_not_enough : ~ ObsSufficient exec _ Legal origin QEnd.
Proof.
  intros S. apply obs_sufficient_iff in S. assert (L : Legal (Ex [(0, 2)] [(0, 1, 1)])) by legal. assert (L' : Legal (Ex [(0, 2)] [(0, 2, 2)])) by legal.
  pose proof (proj1 (S _ _ L L' eq_refl)) as K. rewrite <- !qendb_spec in K. discriminate (K eq_refl).
Qed.

(** ** Comparison *)
Theorem table_below_t1 : Finer Legal t1_obs table /\ ~ Finer Legal table t1_obs.
Proof.
  split.
  - intros e e' _ _ E. injection E as Ew Em. unfold table. rewrite Ew, Em. reflexivity.
  - intros F. assert (L : Legal (Ex [(0, 1)] [(0, 1, 1)])) by legal. assert (L' : Legal (Ex [(0, 2)] [(0, 2, 2)])) by legal. discriminate (F _ _ L L' eq_refl).
Qed.

Definition ex1 : exec := Ex [(0, 2); (2, 4)] [(0, 2, 2)].
Definition ex2 : exec := Ex [(0, 2); (2, 5)] [(0, 2, 2)].
Theorem table_joint : InfoInc Legal table joint.
Proof.
  destruct joint_no_origin as (L1 & L2 & _ & E & N). split; intros F.
  - assert (A : Legal ex1) by legal. assert (B : Legal ex2) by legal. discriminate (F _ _ A B eq_refl).
  - apply N. rewrite !table_origin, (F _ _ L1 L2 E). reflexivity.
Qed.

Theorem table_not_ext : Legal ex1 /\ Legal ex2 /\ table ex1 = table ex2 /\ Legal (ext ex1 (2, 2)) /\ Legal (ext ex2 (2, 2)) /\ ~ QEnd (ext ex1 (2, 2)) /\ QEnd (ext ex2 (2, 2)).
Proof.
  split; [legal|]. split; [legal|]. split; [reflexivity|]. split; [legal|]. split; [legal|]. rewrite <- !qendb_spec. split; [discriminate|reflexivity].
Qed.

Theorem table_not_local : ~ Local wr rd Legal table.
Proof.
  intros Lo. assert (Lx : Legal (Ex [(0, 4)] [(0, 4, 4)])) by legal. assert (Ly : Legal (Ex [(0, 2)] [(0, 2, 2)])) by legal.
  assert (Lz : Legal (Ex [(0, 4)] [(0, 2, 2)])) by legal. discriminate (local_rect _ _ _ _ Lo _ _ _ Lx Ly Lz eq_refl eq_refl eq_refl).
Qed.

(** ** TD39: reuse *)
Theorem no_compose : exists a b c c', tab b c = tab b c' /\ tab a c <> tab a c'.
Proof. exists [(0, 2)], [(0, 3)], [(0, 2)], [(0, 1)]. split; [reflexivity|discriminate]. Qed.

(** TD-F18.  The same with three segmentations of the same bytes.  Only
    the relation table is refuted as a means of composing; a relation with
    more in it is not. *)
Theorem no_compose_chain : exists a b c c', WChain 0 a /\ WChain 0 b /\ WChain 0 c /\ WChain 0 c' /\
  wend a = 3 /\ wend b = 3 /\ wend c = 3 /\ wend c' = 3 /\ tab b c = tab b c' /\ tab a c <> tab a c'.
Proof.
  exists [(0, 2); (2, 3)], [(0, 3)], [(0, 2); (2, 3)], [(0, 1); (1, 3)].
  repeat split; try reflexivity; try lia. discriminate.
Qed.

(** Every message of [r] is a message of [w]. *)
Definition Aligned (w r : list (nat * nat)) : Prop := forall y, In y r -> In y w.
Theorem aligned_trans a b c : Aligned a b -> Aligned b c -> Aligned a c.
Proof. intros H K y I. apply H, K, I. Qed.

Theorem aligned_safe e : Legal e -> (Aligned (wr e) (marks (rd e)) <-> ~ QCross e /\ ~ QEnd e).
Proof.
  intros (W & _ & _). split; [intros A|intros (Nc & Ne) (s, m) I].
  2: { unfold marks in I. apply in_map_iff in I as (((s', m'), c) & E & I). injection E as -> ->.
    destruct (existsb (fun x => (fst x =? s) && (m <=? snd x)) (wr e)) eqn:X.
    - apply existsb_exists in X as ((a, b) & J & X). cbn in X. apply andb_true_iff in X as (X & Y). apply Nat.eqb_eq in X. subst a.
      destruct (Nat.eq_dec m b) as [->|N]; [exact J|]. exfalso. apply Ne. exists s, m, c, b. auto.
    - exfalso. apply Nc. exists s, m, c. split; [exact I|]. intros a b J (-> & L).
      assert (Y : existsb (fun x => (fst x =? s) && (m <=? snd x)) (wr e) = true) by (apply existsb_exists; exists (s, b); split; [exact J|]; cbn; rewrite Nat.eqb_refl; apply Nat.leb_le, L).
      congruence. } assert (H : forall s m c, In (s, m, c) (rd e) -> In (s, m) (wr e)).
  { intros s m c I. apply A. unfold marks. apply in_map_iff. exists (s, m, c). auto. }
  split.
  - intros (s & m & c & I & N). exact (N s m (H s m c I) (conj eq_refl (le_n _))).
  - intros (s & m & c & b & I & J & N). destruct (wchain_apart _ _ _ _ _ _ W (H s m c I) J) as (_ & E); [|exact (N E)].
    destruct (wchain_low _ _ _ _ W (H s m c I)). destruct (wchain_low _ _ _ _ W J). lia.
Qed.

(** ** TD39: a relation between readers *)
Definition Compat (M : bytes -> Prop) (h r : rdesc) : Prop := forall x ts, M x -> Forall M ts ->
  match h (concat (x :: ts)), r (concat (x :: ts)) with Some (m, _, _), Some (m', _, _) => m = m' | _, _ => True end.
Definition Takes (M : bytes -> Prop) (h : rdesc) : Prop := forall x ts, M x -> Forall M ts -> exists c k, h (concat (x :: ts)) = Some (length x, c, k).

Theorem hub M h r : Takes M h -> (Compat M h r <-> Reads M r).
Proof.
  intros T. split; intros H x ts Mx Mt; specialize (H x ts Mx Mt); destruct (T x ts Mx Mt) as (c & k & E); [rewrite E in H|rewrite E];
    destruct (r (concat (x :: ts))) as [((m, c'), k')|]; auto.
Qed.

Theorem hub_rfc : Takes RfcMsg (rfc_read lenient_req).
Proof.
  intros x ts Mx _. apply rfc_lenient in Mx as (r & k & E). apply (spec_prefix_accept lenient_req x (concat ts)) in E. cbn [app] in E.
  unfold rfc_read. cbn [concat]. rewrite E. cbn zeta. rewrite length_app, Nat.add_sub. eauto.
Qed.

Theorem compat_not_trans : exists a b c, Compat Counted a b /\ Compat Counted b c /\ ~ Compat Counted a c.
Proof.
  exists lenb, silent, (interp (Fixed 1)). split; [|split].
  - intros x ts _ _. destruct (lenb (concat (x :: ts))) as [((m, c), k)|]; exact I.
  - intros x ts _ _. exact I.
  - intros H. assert (A : Counted [one; ax]) by (exists one, [ax]; split; reflexivity). specialize (H [one; ax] [] A (Forall_nil _)). vm_compute in H. discriminate H.
Qed.
