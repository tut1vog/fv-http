(** * Helper lemmas for the request body filter proofs (no compspecs). *)

Require Import VST.floyd.proofauto.

Lemma ptrofs_to_int64_repr z : Ptrofs.to_int64 (Ptrofs.repr z) = Int64.repr z.
Proof.
  unfold Ptrofs.to_int64. apply Int64.eqm_samerepr.
  unfold Int64.eqm. rewrite Ptrofs.unsigned_repr_eq.
  unfold Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize.
  change (if Archi.ptr64 then 64%nat else 32%nat) with 64%nat.
  apply Zbits.eqmod_sym, Zbits.eqmod_mod. reflexivity.
Qed.

Lemma sub_offsets cs bb bo a c :
  force_val (@sem_binary_operation' cs Osub (tptr tuchar) (tptr tuchar)
    (Vptr bb (Ptrofs.add bo (Ptrofs.repr a))) (Vptr bb (Ptrofs.add bo (Ptrofs.repr c))))
  = Vlong (Int64.repr (a - c)).
Proof.
  unfold sem_binary_operation', sem_sub. simpl. unfold sem_sub_pp. simpl.
  destruct (eq_block bb bb); [|congruence]. simpl.
  rewrite !(Ptrofs.add_commut bo), Ptrofs.sub_shifted.
  unfold Ptrofs.divs. rewrite (Ptrofs.signed_repr 1) by rep_lia. rewrite Z.quot_1_r.
  rewrite Ptrofs.repr_signed. unfold Vptrofs. simpl.
  unfold Ptrofs.sub. rewrite ptrofs_to_int64_repr.
  f_equal. apply Int64.eqm_samerepr.
  assert (Hm : forall z, Int64.eqm z (Ptrofs.unsigned (Ptrofs.repr z))).
  { intro z. unfold Int64.eqm. rewrite <- (Ptrofs.modulus_eq64 eq_refl).
    apply Ptrofs.eqm_unsigned_repr. }
  apply Int64.eqm_sub; apply Int64.eqm_sym; apply Hm.
Qed.

Lemma add64_repr a b : Int64.add (Int64.repr a) (Int64.repr b) = Int64.repr (a + b).
Proof.
  unfold Int64.add. apply Int64.eqm_samerepr.
  apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma sub64_repr a b : Int64.sub (Int64.repr a) (Int64.repr b) = Int64.repr (a - b).
Proof.
  unfold Int64.sub. apply Int64.eqm_samerepr.
  apply Int64.eqm_sub; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma ptrofs_add_long bo a n :
  Ptrofs.add (Ptrofs.add bo (Ptrofs.repr a)) (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_int64 (Int64.repr n)))
  = Ptrofs.add bo (Ptrofs.repr (a + n)).
Proof.
  rewrite Ptrofs.mul_commut, Ptrofs.mul_one, Ptrofs.add_assoc. f_equal.
  unfold Ptrofs.add, Ptrofs.of_int64. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr|].
  apply Ptrofs.eqm_trans with (Int64.unsigned (Int64.repr n));
    [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr|].
  unfold Ptrofs.eqm. rewrite (Ptrofs.modulus_eq64 eq_refl).
  apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma ptrofs_add_long_l bo a n :
  Ptrofs.add (Ptrofs.add bo (Ptrofs.repr a)) (Ptrofs.of_int64 (Int64.repr n))
  = Ptrofs.add bo (Ptrofs.repr (a + n)).
Proof.
  rewrite <- (Ptrofs.mul_one (Ptrofs.of_int64 _)), Ptrofs.mul_commut. apply ptrofs_add_long.
Qed.

Lemma int64_lt_repr a b :
  Int64.min_signed <= a <= Int64.max_signed -> Int64.min_signed <= b <= Int64.max_signed ->
  Int64.lt (Int64.repr a) (Int64.repr b) = (a <? b).
Proof.
  intros. unfold Int64.lt. rewrite !Int64.signed_repr by auto.
  destruct (zlt a b), (Z.ltb_spec a b); auto; lia.
Qed.
