(** * Lemmas for the adapters of the libc string ideals

    Program-independent facts used to derive callers' forms of
    [strlen], [strcmp], [strncmp] and [strchr] from the renderings in
    [LibcGeneral]: a window of an array of [char] as an array of its own,
    byte values written as [Vint (Int.repr z)], and the zero test of a
    [strcmp] result. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral.

(** ** Byte values *)

Definition byte_range (sg : signedness) (z : Z) : Prop :=
  0 <= z <= match sg with Signed => 127 | Unsigned => 255 end.

Lemma cval_repr sg z : byte_range sg z -> Vint (Int.repr z) = cval sg (Byte.repr z).
Proof.
  unfold byte_range. intro H. destruct sg; simpl.
  - unfold Vbyte. rewrite Byte.signed_repr; [reflexivity|].
    unfold Byte.min_signed, Byte.max_signed, Byte.half_modulus, Byte.modulus, Byte.wordsize,
      Wordsize_8.wordsize. simpl. lia.
  - unfold Vubyte. rewrite Byte.unsigned_repr; [reflexivity|].
    unfold Byte.max_unsigned, Byte.modulus, Byte.wordsize, Wordsize_8.wordsize. simpl. lia.
Qed.

Lemma map_cval_repr sg zs :
  Forall (byte_range sg) zs ->
  map (fun z => Vint (Int.repr z)) zs = map (cval sg) (map Byte.repr zs).
Proof.
  induction 1; simpl; auto. rewrite IHForall, (cval_repr sg) by auto. reflexivity.
Qed.

Lemma byte_range_255 sg z : byte_range sg z -> 0 <= z <= 255.
Proof. unfold byte_range. destruct sg; lia. Qed.

Lemma ub_repr z : 0 <= z <= 255 -> Byte.unsigned (Byte.repr z) = z.
Proof.
  intro. apply Byte.unsigned_repr.
  unfold Byte.max_unsigned, Byte.modulus, Byte.wordsize, Wordsize_8.wordsize. simpl. lia.
Qed.

Lemma map_ub_repr zs :
  Forall (fun z => 0 <= z <= 255) zs -> map Byte.unsigned (map Byte.repr zs) = zs.
Proof. induction 1; simpl; auto. rewrite IHForall, ub_repr by auto. reflexivity. Qed.

Lemma In_zero_repr zs : In 0 zs -> In Byte.zero (map Byte.repr zs).
Proof. intro H. change Byte.zero with (Byte.repr 0). apply in_map, H. Qed.

Lemma repr_nonzero z : 0 < z <= 255 -> Byte.repr z <> Byte.zero.
Proof.
  intros H E. apply (f_equal Byte.unsigned) in E. rewrite ub_repr in E by lia.
  rewrite Byte.unsigned_zero in E. lia.
Qed.

Lemma ub_inj a b : Byte.unsigned a = Byte.unsigned b -> a = b.
Proof. intro H. rewrite <- (Byte.repr_unsigned a), <- (Byte.repr_unsigned b), H. reflexivity. Qed.

Lemma ub_zero b : Byte.unsigned b = 0 <-> b = Byte.zero.
Proof.
  split; intro H; [apply ub_inj; rewrite H; reflexivity | subst; reflexivity].
Qed.

Lemma map_ub_inj l1 l2 : map Byte.unsigned l1 = map Byte.unsigned l2 -> l1 = l2.
Proof.
  revert l2; induction l1 as [|a l1 IH]; intros [|b l2] H; simpl in H; try discriminate; auto.
  injection H as Hab H. f_equal; auto using ub_inj.
Qed.

(** ** The [strcmp] result *)

Lemma cmp_zero r : Z.compare (Int.signed r) 0 = Eq <-> r = Int.zero.
Proof.
  rewrite Z.compare_eq_iff. split; intro H.
  - rewrite <- (Int.repr_signed r), H. reflexivity.
  - subst. reflexivity.
Qed.

(** [strcmp] is 0 exactly when the two strings are equal. *)
Lemma scmp_eq l1 l2 :
  In Byte.zero l1 -> In Byte.zero l2 -> (scmp l1 l2 = Eq <-> cstr l1 = cstr l2).
Proof.
  revert l2; induction l1 as [|a l1 IH]; intros [|b l2] H1 H2; try contradiction.
  simpl. unfold ub.
  destruct (Z.eq_dec (Byte.unsigned a) (Byte.unsigned b)) as [E|E].
  - apply ub_inj in E. subst b. destruct (Byte.eq_dec a Byte.zero).
    + split; auto.
    + destruct H1 as [H1|H1]; [congruence|]. destruct H2 as [H2|H2]; [congruence|].
      rewrite IH by auto. split; [intros ->; reflexivity | intro H; injection H; auto].
  - split; intro H.
    + rewrite Z.compare_eq_iff in H. contradiction.
    + exfalso. apply E.
      destruct (Byte.eq_dec a Byte.zero), (Byte.eq_dec b Byte.zero); subst; try reflexivity;
        try discriminate; injection H as -> _; reflexivity.
Qed.

(** ** Arrays *)

Lemma fc_tch_len {cs : compspecs} sg n p :
  0 <= n -> field_compatible (tarray (tch sg) n) [] p -> n < Ptrofs.modulus.
Proof.
  intros Hn (Hp & _ & Hsz & _). destruct p; try contradiction.
  simpl in Hsz. rewrite Z.max_r in Hsz by lia. pose proof (Ptrofs.unsigned_range i).
  destruct sg; lia.
Qed.

(** An array of [n] [char] at [p] is three arrays: [o] elements at [p],
    [m] elements at [p + o] and the rest at [p + o + m]. *)
Lemma split3_tch {cs : compspecs} sg sh n o m (v : list val) p :
  0 <= o -> 0 <= m -> o + m <= n -> Zlength v = n ->
  data_at sh (tarray (tch sg) n) v p =
  (!! field_compatible (tarray (tch sg) n) [] p &&
   (data_at sh (tarray (tch sg) o) (sublist 0 o v) p *
    data_at sh (tarray (tch sg) m) (sublist o (o + m) v) (offset_val o p) *
    data_at sh (tarray (tch sg) (n - (o + m))) (sublist (o + m) n v) (offset_val (o + m) p))%logic).
Proof.
  intros Ho Hm Hn Hv.
  assert (E : forall q, field_compatible (tarray (tch sg) n) [] q ->
            data_at sh (tarray (tch sg) n) v q =
            (data_at sh (tarray (tch sg) o) (sublist 0 o v) q *
            data_at sh (tarray (tch sg) m) (sublist o (o + m) v) (offset_val o q) *
            data_at sh (tarray (tch sg) (n - (o + m))) (sublist (o + m) n v) (offset_val (o + m) q))%logic).
  { intros q FC.
    assert (Hv' : @Zlength (reptype (tch sg)) v = n) by exact Hv.
    assert (Hna : naturally_aligned (tch sg)) by (split; [reflexivity | exact I]).
    rewrite (split3_data_at_Tarray sh (tch sg) n o (o + m) v v (sublist 0 o v)
               (sublist o (o + m) v) (sublist (o + m) n v) q Hna);
      [| lia | lia | rewrite sublist_same by lia; reflexivity | reflexivity..].
    replace (o + m - o) with m by lia.
    rewrite !field_address0_offset.
    - simpl. rewrite !Z.add_0_l, !Z.mul_1_l. destruct sg; reflexivity.
    - apply field_compatible0_cons; split; first [exact FC | lia].
    - apply field_compatible0_cons; split; first [exact FC | lia]. }
  apply pred_ext.
  - assert_PROP (field_compatible (tarray (tch sg) n) [] p) as FC by entailer!.
    rewrite (E p FC). entailer!.
  - Intros. rewrite (E p H). auto.
Qed.
