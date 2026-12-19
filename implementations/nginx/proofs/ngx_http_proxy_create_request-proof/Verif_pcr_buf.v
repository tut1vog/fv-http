(** * The header buffer while the function writes it

    [obuf d n W]: the block [d] of [n] bytes from [ngx_create_temp_buf],
    its first [Zlength W] bytes written with [W], the rest not yet. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs.

Definition ucs (sh : share) (l : list val) (p : val) : mpred :=
  data_at sh (tarray tuchar (Zlength l)) l p.

Lemma fc_sub n d j m :
  field_compatible (tarray tuchar n) [] d -> 0 <= j -> 0 <= m -> j + m <= n ->
  field_compatible (tarray tuchar m) [] (offset_val j d).
Proof.
  intros Hd Hj Hm Hjm.
  assert (Hn : 0 <= j <= n) by lia.
  destruct (field_compatible_Tarray_split tuchar j n d Hn) as [H1 _].
  destruct (H1 Hd) as [_ H2].
  rewrite field_address0_offset in H2.
  2:{ eapply field_compatible0_cons_Tarray; [reflexivity | exact Hd | lia]. }
  replace (nested_field_offset (tarray tuchar n) [ArraySubsc j]) with j in H2
    by (unfold nested_field_offset; simpl; lia).
  eapply field_compatible_array_smaller0; [exact H2 | lia].
Qed.

Lemma ucs_split sh n d j a b :
  field_compatible (tarray tuchar n) [] d -> 0 <= j -> j + Zlength a + Zlength b <= n ->
  ucs sh (a ++ b) (offset_val j d) =
  (ucs sh a (offset_val j d) * ucs sh b (offset_val (j + Zlength a) d))%logic.
Proof.
  intros Hd Hj Hn.
  pose proof (Zlength_nonneg a). pose proof (Zlength_nonneg b).
  assert (Hf : field_compatible (tarray tuchar (Zlength a + Zlength b)) [] (offset_val j d))
    by (apply (fc_sub n); [exact Hd | lia | lia | lia]).
  unfold ucs. rewrite Zlength_app.
  rewrite (split2_data_at_Tarray sh tuchar (Zlength a + Zlength b) (Zlength a) (a ++ b) (a ++ b) a b)
    by list_solve.
  rewrite field_address0_offset by (eapply field_compatible0_cons_Tarray; [reflexivity | exact Hf | lia]).
  replace (nested_field_offset (Tarray tuchar (Zlength a + Zlength b) noattr) [ArraySubsc (Zlength a)])
    with (Zlength a) by (unfold nested_field_offset; simpl; lia).
  rewrite offset_offset_val. replace (Zlength a + Zlength b - Zlength a) with (Zlength b) by lia.
  reflexivity.
Qed.

Lemma bytes_ucs sh l p : bytes_at sh l p = ucs sh (map vz l) p.
Proof. unfold bytes_at, ucs. rewrite Zlength_map. reflexivity. Qed.

Lemma undef_ucs sh m p : 0 <= m -> data_at_ sh (tarray tuchar m) p = ucs sh (Zrepeat Vundef m) p.
Proof.
  intro Hm. unfold ucs. rewrite Zlength_Zrepeat by lia. unfold data_at_, field_at_, data_at.
  f_equal.
Qed.

(** The buffer: [W] written, the rest not. *)
Definition obuf (d : val) (n : Z) (W : list Z) : mpred :=
  (bytes_at Tsh W d * data_at_ Tsh (tarray tuchar (n - Zlength W)) (offset_val (Zlength W) d))%logic.

Lemma obuf_init n d :
  field_compatible (tarray tuchar n) [] d -> 0 <= n ->
  data_at_ Tsh (tarray tuchar n) d = obuf d n [].
Proof.
  intros Hd Hn. unfold obuf. rewrite Zlength_nil, Z.sub_0_r.
  assert (isptr d) by (destruct Hd; auto).
  rewrite isptr_offset_val_zero by auto.
  rewrite bytes_ucs. simpl map. rewrite !undef_ucs by lia.
  pose proof (ucs_split Tsh n d 0 [] (Zrepeat Vundef n) Hd) as E.
  rewrite Zlength_nil, Zlength_Zrepeat, !Z.add_0_r, !isptr_offset_val_zero in E by (auto; lia).
  apply E; lia.
Qed.

(** Take room for [k] more bytes. *)
Lemma obuf_room n d W k :
  field_compatible (tarray tuchar n) [] d -> 0 <= k -> Zlength W + k <= n ->
  obuf d n W =
  (bytes_at Tsh W d * data_at_ Tsh (tarray tuchar k) (offset_val (Zlength W) d) *
   data_at_ Tsh (tarray tuchar (n - Zlength W - k)) (offset_val (Zlength W + k) d))%logic.
Proof.
  intros Hd Hk Hn. unfold obuf. pose proof (Zlength_nonneg W).
  rewrite sepcon_assoc. f_equal.
  rewrite !undef_ucs by lia.
  replace (Zrepeat Vundef (n - Zlength W)) with (Zrepeat Vundef k ++ Zrepeat Vundef (n - Zlength W - k))
    by (rewrite Zrepeat_app by lia; f_equal; lia).
  rewrite (ucs_split Tsh n d (Zlength W)) by (first [assumption | rewrite ?Zlength_Zrepeat by lia; lia]).
  rewrite Zlength_Zrepeat by lia. reflexivity.
Qed.

(** Put the [l] written into that room back. *)
Lemma obuf_put n d W l :
  field_compatible (tarray tuchar n) [] d -> Zlength W + Zlength l <= n ->
  (bytes_at Tsh W d * bytes_at Tsh l (offset_val (Zlength W) d) *
   data_at_ Tsh (tarray tuchar (n - Zlength W - Zlength l)) (offset_val (Zlength W + Zlength l) d))%logic =
  obuf d n (W ++ l).
Proof.
  intros Hd Hn. unfold obuf. pose proof (Zlength_nonneg W). pose proof (Zlength_nonneg l).
  assert (isptr d) by (destruct Hd; auto).
  rewrite Zlength_app. replace (n - (Zlength W + Zlength l)) with (n - Zlength W - Zlength l) by lia.
  f_equal.
  rewrite !bytes_ucs, map_app.
  rewrite <- (isptr_offset_val_zero d) at 1 3 by auto.
  rewrite (ucs_split Tsh n d 0) by (first [assumption | rewrite ?Zlength_map; lia]).
  rewrite Zlength_map. reflexivity.
Qed.

(** One byte. *)
Lemma uchar1_ sh p : data_at_ sh (tarray tuchar 1) p = data_at_ sh tuchar p.
Proof.
  unfold data_at_, field_at_. fold (data_at sh (tarray tuchar 1) (default_val (tarray tuchar 1)) p).
  fold (data_at sh tuchar (default_val tuchar) p).
  apply data_at_singleton_array_eq. reflexivity.
Qed.

Lemma uchar1 sh z p : bytes_at sh [z] p = data_at sh tuchar (vz z) p.
Proof. unfold bytes_at. apply data_at_singleton_array_eq. reflexivity. Qed.

(** A buffer from [ngx_create_temp_buf] with [last] at byte [k]; [fl] its
    [flush] bit. *)
Definition bufat (d : val) (n k : Z) (fl : bool) : reptype tbuf :=
  (d, (offset_val k d, (vl 0, (vl 0, (d, (offset_val n d, (nullval, (nullval, (nullval,
   (vz 1, (vz 0, (vz 0, (vz 0, (vz 0, (bv fl, (vz 0, (vz 0, (vz 0, (vz 0, (vz 0,
   vz 0)))))))))))))))))))).

Lemma tmpbuf_bufat d n : isptr d -> tmpbuf d n = bufat d n 0 false.
Proof. intro. unfold tmpbuf, bufat. rewrite isptr_offset_val_zero by auto. reflexivity. Qed.

(** A literal: its bytes, then the NUL. *)
Lemma lit_split sh l p :
  field_compatible (tarray tschar (Zlength l + 1)) [] p ->
  data_at sh (tarray tschar (Zlength l + 1)) (map vz (l ++ [0])) p =
  (data_at sh (tarray tschar (Zlength l)) (map vz l) p *
   data_at sh (tarray tschar 1) [vz 0] (offset_val (Zlength l) p))%logic.
Proof.
  intro Hf. pose proof (Zlength_nonneg l).
  rewrite map_app.
  rewrite (split2_data_at_Tarray sh tschar (Zlength l + 1) (Zlength l) (map vz l ++ [vz 0])
             (map vz l ++ [vz 0]) (map vz l) [vz 0]) by list_solve.
  rewrite field_address0_offset by (eapply field_compatible0_cons_Tarray; [reflexivity | exact Hf | lia]).
  replace (nested_field_offset (Tarray tschar (Zlength l + 1) noattr) [ArraySubsc (Zlength l)])
    with (Zlength l) by (unfold nested_field_offset; simpl; lia).
  replace (Zlength l + 1 - Zlength l) with 1 by lia.
  reflexivity.
Qed.

Lemma obuf_put' n d W l :
  field_compatible (tarray tuchar n) [] d -> Zlength W + Zlength l <= n ->
  (bytes_at Tsh W d * bytes_at Tsh l (offset_val (Zlength W) d) *
   data_at_ Tsh (tarray tuchar (n - Zlength W - Zlength l)) (offset_val (Zlength W + Zlength l) d))%logic
  |-- obuf d n (W ++ l).
Proof. intros. rewrite obuf_put by auto. apply derives_refl. Qed.

Lemma obuf_room' n d W k :
  field_compatible (tarray tuchar n) [] d -> 0 <= k -> Zlength W + k <= n ->
  obuf d n W |--
  (bytes_at Tsh W d * data_at_ Tsh (tarray tuchar k) (offset_val (Zlength W) d) *
   data_at_ Tsh (tarray tuchar (n - Zlength W - k)) (offset_val (Zlength W + k) d))%logic.
Proof. intros. rewrite (obuf_room n d W k) by auto. apply derives_refl. Qed.

(** One byte [z] at the end of [W]. *)
Lemma obuf_room1 n d W :
  field_compatible (tarray tuchar n) [] d -> Zlength W + 1 <= n ->
  obuf d n W |--
  (bytes_at Tsh W d * data_at_ Tsh tuchar (offset_val (Zlength W) d) *
   data_at_ Tsh (tarray tuchar (n - Zlength W - 1)) (offset_val (Zlength W + 1) d))%logic.
Proof. intros. rewrite (obuf_room n d W 1) by (auto; lia). rewrite uchar1_. apply derives_refl. Qed.

Lemma obuf_put1 n d W z :
  field_compatible (tarray tuchar n) [] d -> Zlength W + 1 <= n ->
  (bytes_at Tsh W d * data_at Tsh tuchar (vz z) (offset_val (Zlength W) d) *
   data_at_ Tsh (tarray tuchar (n - Zlength W - 1)) (offset_val (Zlength W + 1) d))%logic
  |-- obuf d n (W ++ [z]).
Proof.
  intros. rewrite <- uchar1. rewrite <- obuf_put by (auto; rewrite Zlength_cons, Zlength_nil; lia).
  rewrite Zlength_cons, Zlength_nil. apply derives_refl.
Qed.

(** [b->last + n] and [b->last++]. *)
Lemma ptr_step d k n :
  isptr d -> 0 <= n <= Int64.max_unsigned ->
  force_val (sem_add_ptr_long tuchar (offset_val k d) (Vlong (Int64.repr n))) = offset_val (k + n) d.
Proof.
  intros Pd Hn. destruct d; try contradiction. unfold sem_add_ptr_long. simpl.
  f_equal. rewrite Ptrofs.add_assoc. f_equal.
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by lia.
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  rewrite Ptrofs.add_unsigned. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr | apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr].
Qed.

Lemma ptr_step1 d k :
  isptr d ->
  force_val (sem_add_ptr_int tuchar Signed (offset_val k d) (Vint (Int.repr 1))) = offset_val (k + 1) d.
Proof.
  intros Pd. destruct d; try contradiction. unfold sem_add_ptr_int. simpl.
  f_equal. rewrite Ptrofs.add_assoc. f_equal.
  change (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints (Int.repr 1))) with (Ptrofs.repr 1).
  rewrite Ptrofs.add_unsigned. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr | apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr].
Qed.

(** [b->last - u->uri.data]. *)
Lemma ptr_sub d a b' :
  isptr d ->
  force_val (sem_sub_pp tuchar (offset_val a d) (offset_val b' d)) = Vlong (Int64.repr (a - b')).
Proof.
  intro Pd. destruct d; try contradiction. unfold sem_sub_pp. simpl.
  rewrite dec_eq_true. simpl.
  unfold Vptrofs. simpl. f_equal.
  rewrite (Ptrofs.add_commut i (Ptrofs.repr a)), (Ptrofs.add_commut i (Ptrofs.repr b')).
  rewrite Ptrofs.sub_shifted.
  change (Ptrofs.repr 1) with Ptrofs.one.
  unfold Ptrofs.divs. rewrite (Ptrofs.signed_one) by (unfold Ptrofs.zwordsize, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize; simpl; lia). rewrite Z.quot_1_r. rewrite Ptrofs.repr_signed.
  replace (Ptrofs.sub (Ptrofs.repr a) (Ptrofs.repr b')) with (Ptrofs.repr (a - b'))
    by (unfold Ptrofs.sub; apply Ptrofs.eqm_samerepr;
        apply Ptrofs.eqm_sub; apply Ptrofs.eqm_unsigned_repr).
  unfold Ptrofs.to_int64. apply Int64.eqm_samerepr.
  unfold Int64.eqm. rewrite <- Ptrofs.modulus_eq64 by reflexivity.
  apply Zbits.eqmod_sym. apply Ptrofs.eqm_unsigned_repr.
Qed.
