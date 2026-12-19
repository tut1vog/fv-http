(** * Program-independent VST helpers (no [compspecs] instance here). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecHost.

Definition bytes (s : list byte) : list Z := map Byte.unsigned s.

(** [tolower] as a C value. *)
Definition vlow (c : Z) : val := Vint (Int.repr (tolower c)).
Definition lowered (n : Z) (s : list byte) : list val :=
  map vlow (bytes (sublist 0 n s)).

(** ** Lemmas and tactics *)

Lemma array_len_fits {cs : compspecs} n p :
  field_compatible (tarray tuchar n) [] p -> n <= Int64.max_unsigned.
Proof.
  intros (Hp & _ & Hsz & _). destruct p; try contradiction.
  simpl in Hsz. pose proof (Ptrofs.unsigned_range i).
  unfold Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize in *.
  simpl in *. change (two_power_nat 64) with Int64.modulus in *.
  unfold Int64.max_unsigned. lia.
Qed.

Lemma ze8 c : 0 <= c <= 255 -> Int.zero_ext 8 (Int.repr c) = Int.repr c.
Proof.
  intro. apply Int.same_bits_eq. intros k Hk.
  rewrite Int.bits_zero_ext by lia.
  destruct (zlt k 8); auto.
  rewrite Int.testbit_repr by auto.
  symmetry. apply (Z.bits_above_log2 c k); [lia|].
  destruct (Z.eq_dec c 0); [subst; simpl; lia|].
  assert (Z.log2 c < 8) by (apply Z.log2_lt_pow2; simpl; lia). lia.
Qed.

Lemma or32_upper c : 65 <= c <= 90 -> Z.lor c 32 = c + 32.
Proof.
  intro H.
  assert (forallb (fun c => Z.lor c 32 =? c + 32) (map Z.of_nat (seq 65 26)) = true)
    as E by reflexivity.
  rewrite forallb_forall in E.
  apply Z.eqb_eq, E. replace c with (Z.of_nat (Z.to_nat c)) by lia.
  apply in_map, in_seq. lia.
Qed.

Lemma tolower_range c : 0 <= c <= 255 -> 0 <= tolower c <= 255.
Proof.
  unfold tolower, is_upper. intro.
  destruct (Z.leb_spec 65 c), (Z.leb_spec c 90); simpl; lia.
Qed.

Lemma lowered_snoc n s :
  0 <= n < Zlength s ->
  lowered (n + 1) s = lowered n s ++ [vlow (Byte.unsigned (Znth n s))].
Proof.
  intro. unfold lowered, bytes.
  rewrite (sublist_split 0 n (n + 1)) by lia.
  rewrite sublist_len_1 by lia. rewrite !map_app. reflexivity.
Qed.

Lemma Zlength_lowered n s : 0 <= n <= Zlength s -> Zlength (lowered n s) = n.
Proof.
  intro. unfold lowered, bytes. rewrite !Zlength_map, Zlength_sublist; lia.
Qed.

(** Load one byte of a [map Vubyte s] array, discharging the range check. *)
Ltac load_byte :=
  forward; try (entailer!!; rewrite ?Znth_map by lia; unfold Vubyte; simpl;
                rewrite Int.unsigned_repr; rep_lia).

(** Decide [Z] comparisons in the goal and finish. *)
Ltac zdec :=
  repeat (match goal with
  | |- context [zlt ?a ?b] => destruct (zlt a b)
  | |- context [zeq ?a ?b] => destruct (zeq a b)
  | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b)
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
  end; simpl; try lia); try reflexivity.

