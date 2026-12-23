(** * From C octets to the octets of the model.

    The VST side sees memory as CompCert bytes; the model works on the
    standard library's [Strings.Byte.byte].  [zb] maps an octet value
    (0..255, CompCert's [Byte.unsigned]) to the model's byte. *)

From Stdlib Require Import List Bool ZArith Lia.
From HapFV Require Import HapOct.
Import ListNotations.

Definition zb (z : Z) : byte :=
  match Byte.of_nat (Z.to_nat z) with Some b => b | None => x00 end.

Lemma zb_bnat z : (0 <= z < 256)%Z -> Z.of_nat (oct_nat (zb z)) = z.
Proof.
  intros Hz. unfold zb, oct_nat.
  destruct (Byte.of_nat (Z.to_nat z)) as [b|] eqn:E.
  - apply Byte.to_of_nat in E. rewrite E. lia.
  - exfalso. assert (Z.to_nat z < 256)%nat by lia.
    destruct (Byte.of_nat (Z.to_nat z)) eqn:E2; [discriminate|].
    pose proof (Byte.of_nat_None_iff (Z.to_nat z)) as [H1 _]. specialize (H1 E2). lia.
Qed.

Lemma zb_inj a b : (0 <= a < 256)%Z -> (0 <= b < 256)%Z -> zb a = zb b -> a = b.
Proof. intros Ha Hb E. rewrite <- (zb_bnat a Ha), <- (zb_bnat b Hb), E. reflexivity. Qed.

(** A property of all 256 octet values, checked by computation. *)
Lemma all_octets (P : Z -> bool) :
  forallb (fun n => P (Z.of_nat n)) (seq 0 256) = true -> forall z, (0 <= z < 256)%Z -> P z = true.
Proof.
  intros H z Hz. rewrite forallb_forall in H.
  specialize (H (Z.to_nat z)). rewrite Z2Nat.id in H by lia. apply H.
  apply in_seq. lia.
Qed.

Lemma zb_eqb z c : (0 <= z < 256)%Z -> oct_eqb (zb z) c = (z =? Z.of_nat (oct_nat c))%Z.
Proof.
  intros Hz. destruct (oct_eqb (zb z) c) eqn:E.
  - apply oct_eqb_eq in E. subst c. rewrite zb_bnat by exact Hz. symmetry. apply Z.eqb_refl.
  - symmetry. apply Z.eqb_neq. intros X. subst z.
    assert (zb (Z.of_nat (oct_nat c)) = c).
    { apply oct_nat_inj. apply Nat2Z.inj. rewrite zb_bnat; [reflexivity|]. unfold oct_nat.
      pose proof (Byte.to_nat_bounded c). lia. }
    rewrite H in E. rewrite (proj2 (oct_eqb_eq c c) eq_refl) in E. discriminate.
Qed.
