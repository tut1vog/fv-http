(** * Region lists: reordering, splitting a region, calls that write several regions *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1 Require Import Lib Exec Sep.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Lemma perm_cons_nth {A} (a : A) l r i :
  nth_error r i = Some a -> Permutation l (rm_nth i r) -> Permutation (a :: l) r.
Proof.
  intros Hn Hp. eapply perm_trans; [apply perm_skip; exact Hp|]. symmetry. apply perm_pull. exact Hn.
Qed.

(** Find [a] in the list [r], syntactically. *)
Ltac find_idx a r n :=
  lazymatch r with
  | a :: _ => n
  | _ :: ?r' => find_idx a r' (S n)
  end.

(** [Permutation l r] for lists that differ only in the order of their
    elements (an abstract tail must be the same on both sides). *)
Ltac perm_solve :=
  repeat
    lazymatch goal with
    | |- Permutation ?l ?l => reflexivity
    | |- Permutation (?a :: ?l) ?r =>
        let i := find_idx a r O in
        apply (perm_cons_nth a l r i); [reflexivity|]; cbn [rm_nth]
    end.

(** The list [r] without the elements of [w] (one occurrence each). *)
Ltac rm_all w r :=
  lazymatch w with
  | [] => r
  | ?a :: ?w' =>
      let i := find_idx a r O in
      let r' := eval cbn [rm_nth] in (rm_nth i r) in
      rm_all w' r'
  end.

Lemma mb_app_eqv p b o A B :
  0 <= o -> o + Z.of_nat (length (A ++ B)) < Ptrofs.modulus ->
  massert_eqv (mb p b o (A ++ B)) (mb p b o A ** mb p b (o + Z.of_nat (length A)) B).
Proof.
  intros Ho Hhi. rewrite length_app in Hhi. split; split.
  - intros m (_ & _ & [Hl Hp]). rewrite length_app in Hl, Hp.
    rewrite Nat2Z.inj_add in Hl. apply Mem.loadbytes_split in Hl; try lia.
    destruct Hl as (a & c & La & Lc & E).
    pose proof (Mem.loadbytes_length _ _ _ _ _ La) as Ha. pose proof (Mem.loadbytes_length _ _ _ _ _ Lc) as Hc.
    rewrite Nat2Z.id in Ha, Hc.
    assert (a = A /\ c = B) as [-> ->] by (apply app_eq_app_len; [symmetry; exact E|exact Ha]).
    split; [|split].
    + split; [lia|split; [lia|split; [exact La|]]]. intros i Hi. apply Hp. lia.
    + split; [lia|split; [lia|split; [exact Lc|]]]. intros i Hi. apply Hp. lia.
    + intros b1 o1 [-> H1] [_ H2]. lia.
  - intros b1 o1 [[-> H]|[-> H]]; simpl; rewrite length_app; split; auto; lia.
  - intros m ((_ & _ & [La Pa]) & (_ & _ & [Lb Pb]) & _). split; [lia|split; [rewrite length_app; lia|split]].
    + rewrite length_app, Nat2Z.inj_add. apply Mem.loadbytes_concat; try lia; assumption.
    + intros i Hi. rewrite length_app in Hi. destruct (zlt i (o + Z.of_nat (length A))); [apply Pa|apply Pb]; lia.
  - intros b1 o1 [-> H]. rewrite length_app in H. simpl.
    destruct (zlt o1 (o + Z.of_nat (length A))); [left|right]; split; auto; lia.
Qed.

Lemma minv_split3 m0 fpw L m p b o A B C :
  minv m0 fpw (mb p b o (A ++ B ++ C) :: L) m ->
  minv m0 fpw (mb p b o A :: mb p b (o + Z.of_nat (length A)) B ::
               mb p b (o + Z.of_nat (length A) + Z.of_nat (length B)) C :: L) m.
Proof.
  intros [Hm Hu]. split; [|exact Hu].
  pose proof (mb_bounds _ _ _ _ _ (sep_proj1 _ _ _ Hm)) as [B1 B2].
  cbn [seps] in *. rewrite (mb_app_eqv p b o A (B ++ C)) in Hm by lia.
  rewrite (mb_app_eqv p b (o + Z.of_nat (length A)) B C) in Hm by (rewrite !length_app in B2; rewrite ?length_app; lia).
  rewrite !sep_assoc in Hm. exact Hm.
Qed.

Lemma minv_merge3 m0 fpw L m p b o A B C :
  0 <= o -> o + Z.of_nat (length (A ++ B ++ C)) < Ptrofs.modulus ->
  minv m0 fpw (mb p b o A :: mb p b (o + Z.of_nat (length A)) B ::
               mb p b (o + Z.of_nat (length A) + Z.of_nat (length B)) C :: L) m ->
  minv m0 fpw (mb p b o (A ++ B ++ C) :: L) m.
Proof.
  intros B1 B2 [Hm Hu]. split; [|exact Hu].
  cbn [seps] in *. rewrite (mb_app_eqv p b o A (B ++ C)) by lia.
  rewrite (mb_app_eqv p b (o + Z.of_nat (length A)) B C) by (rewrite !length_app in B2; rewrite ?length_app; lia).
  rewrite !sep_assoc. exact Hm.
Qed.

(** The regions a callee reads and writes, from the caller's list. *)
Lemma minv_seps_pre m0 fpw L m W F :
  minv m0 fpw L m -> Permutation L (W ++ F) -> m |= seps W.
Proof.
  intros Hm Hp. pose proof (minv_seps _ _ _ _ (minv_perm _ _ _ _ _ Hp Hm)) as H.
  apply seps_app in H. exact (sep_proj1 _ _ _ H).
Qed.

Lemma fp_seps_app W1 W2 b o :
  m_footprint (seps (W1 ++ W2)) b o <-> m_footprint (seps W1) b o \/ m_footprint (seps W2) b o.
Proof. induction W1 as [|X W1 IH]; simpl; [tauto|]. rewrite IH. tauto. Qed.

(** A callee given [W ++ RO] that rewrote [W] into [W'] and left the rest. *)
Lemma minv_call_w m0 fpw L m m' W RO W' F :
  minv m0 fpw L m -> Permutation L (W ++ RO ++ F) ->
  m' |= seps W' -> fp_eqv W W' ->
  Mem.unchanged_on (fun b o => ~ m_footprint (seps W) b o) m m' ->
  (forall b o, m_footprint (seps W) b o -> Mem.valid_block m0 b -> fpw b o) ->
  minv m0 fpw (W' ++ RO ++ F) m'.
Proof.
  intros Hm Hp Hm' Hfp Hu Hw. eapply minv_after_call; eassumption.
Qed.
