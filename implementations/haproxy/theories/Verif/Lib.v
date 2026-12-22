(** Helper lemmas and tactics for the VST proofs. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs.
Local Open Scope logic.

(** [end + ridx] with [end] one past an array and [ridx = j - n]. *)
Lemma end_ridx_addr n p j :
  field_compatible (tarray tschar n) nil p -> 0 <= j < n -> n <= Ptrofs.max_signed ->
  force_val (sem_add_ptr_long tschar (offset_val n p) (Vlong (Int64.repr (j - n))))
  = field_address (tarray tschar n) (SUB j) p.
Proof.
  intros FC Hj Hn. rewrite field_address_offset by auto with field_compatible.
  destruct p; try (destruct FC; contradiction). simpl.
  unfold sem_add_ptr_long. simpl. f_equal.
  rewrite Ptrofs.add_assoc. f_equal.
  rewrite Z.add_0_l, Z.mul_1_l.
  unfold Ptrofs.of_int64. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_trans with (n + (j - n)); [|replace (n + (j - n)) with j by lia; apply Ptrofs.eqm_refl].
  apply Ptrofs.eqm_add; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr|].
  apply Ptrofs.eqm_trans with (Int64.unsigned (Int64.repr (j - n))).
  - apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
  - unfold Ptrofs.eqm. change Ptrofs.modulus with Int64.modulus.
    apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

(** Load [end[ridx]] when the LOCALs say [end = offset_val n p] and
    [ridx = j - n]. *)
Ltac load_end :=
  match goal with
  | |- semax _ (PROPx _ (LOCALx ?Q (SEPx ?R))) _ _ =>
    match Q with context [temp _ridx (Vlong (Int64.repr (?j - ?n)))] =>
    match R with context [data_at ?sh (tarray tschar ?n) _ ?p] =>
      let HA := fresh "HA" in
      assert_PROP (force_val (sem_add_ptr_long tschar (offset_val n p) (Vlong (Int64.repr (j - n))))
                   = field_address (tarray tschar n) (SUB j) p) as HA
        by (entailer!; first [apply end_ridx_addr; auto; lia
                             | rewrite field_address_offset by auto with field_compatible;
                               simpl; f_equal; lia]);
      forward; clear HA
    end end
  end.

Require Import FvHap.Verif.Classes.

(** Signed C chars against their unsigned value (adapted from
    fv-picohttpparser's Lib.v). *)
Lemma signed_of_ub (c : byte) :
  Byte.signed c = if Byte.unsigned c <? 128 then Byte.unsigned c else Byte.unsigned c - 256.
Proof.
  unfold Byte.signed. change Byte.half_modulus with 128. change Byte.modulus with 256.
  destruct (zlt (Byte.unsigned c) 128); destruct (Z.ltb_spec (Byte.unsigned c) 128); lia.
Qed.

Lemma Int_eq_byte_ascii (c : byte) (k : Z) :
  0 <= k < 128 -> Int.eq (Int.repr (Byte.signed c)) (Int.repr k) = (Byte.unsigned c =? k).
Proof.
  intros Hk. pose proof (Byte.signed_range c) as R.
  change Byte.min_signed with (-128) in R. change Byte.max_signed with 127 in R.
  pose proof (ub_range c) as U. unfold ub in U. rewrite signed_of_ub in *.
  destruct (Z.ltb_spec (Byte.unsigned c) 128).
  - destruct (Z.eqb_spec (Byte.unsigned c) k) as [E|E].
    + subst. apply Int.eq_true.
    + apply Int.eq_false. intro X. apply repr_inj_signed in X; rep_lia.
  - rewrite (proj2 (Z.eqb_neq _ _)) by lia. apply Int.eq_false.
    intro X. apply repr_inj_signed in X; rep_lia.
Qed.

Lemma zext_byte (c : byte) : Int.zero_ext 8 (Int.repr (Byte.signed c)) = Int.repr (Byte.unsigned c).
Proof.
  pose proof (byte_bool (fun c => Int.eq (Int.zero_ext 8 (Int.repr (Byte.signed c))) (Int.repr (Byte.unsigned c)))
    ltac:(vm_compute; reflexivity) c) as H. cbv beta in H.
  apply Int.same_if_eq in H. exact H.
Qed.

(** The byte [tob c] against an ASCII constant. *)
Lemma tob_eqb (c : byte) (b : Corelib.Init.Byte.byte) :
  HapFV.HapOct.oct_eqb (tob c) b = (Byte.unsigned c =? Z.of_nat (HapFV.HapOct.oct_nat b)).
Proof. unfold tob, ub. apply FvHap.Model.Conv.zb_eqb. apply ub_range. Qed.

Lemma Vbyte_inj (a b : byte) : Vbyte a = Vbyte b -> a = b.
Proof.
  unfold Vbyte. intros H.
  assert (E : Int.repr (Byte.signed a) = Int.repr (Byte.signed b)) by congruence.
  apply repr_inj_signed in E; try rep_lia.
  rewrite <- (Byte.repr_signed a), <- (Byte.repr_signed b). congruence.
Qed.

(** 0/1 flags. *)
Lemma repr01_zero z : z = 0 \/ z = 1 -> Int.repr z = Int.zero -> z = 0.
Proof. intros [->| ->] H; auto. inv H. Qed.
Lemma repr01_nonzero z : z = 0 \/ z = 1 -> Int.repr z <> Int.zero -> z = 1.
Proof. intros [->| ->] H; auto. contradiction. Qed.

Ltac flag01 :=
  repeat match goal with
  | H : Int.repr ?z = Int.zero, H01 : ?z = 0 \/ ?z = 1 |- _ =>
      apply (repr01_zero z H01) in H; subst z
  | H : Int.repr ?z <> Int.zero, H01 : ?z = 0 \/ ?z = 1 |- _ =>
      apply (repr01_nonzero z H01) in H; subst z
  end.

(** Split 0/1 flags into cases. *)
Ltac zo :=
  repeat match goal with H : ?z = 0 \/ ?z = 1 |- _ => is_var z; destruct H; subst z end.

(** Side conditions of [return -ridx]. *)
Ltac neg_ok := try (try change (Int64.signed Int64.zero) with 0;
  try change Int64.max_signed with 9223372036854775807 in *;
  try change Int64.min_signed with (-9223372036854775808) in *;
  try change Ptrofs.max_signed with 9223372036854775807 in *; lia).

(** [forward] over [return -ridx], discharging the overflow check. *)
Ltac fwd_neg := forward; try (entailer!; neg_ok; fail).
