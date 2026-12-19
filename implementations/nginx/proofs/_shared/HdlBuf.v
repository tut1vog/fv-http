(** * Key and value bytes of an element, out of its header buffer

    For the adapters (nginx/ngx_http_header_handler_pt-ideal): the bytes
    [c .. c + m) of a header buffer's array, as an array of their own,
    and the [value] field of an element as its [len] and [data]. *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs HdlList HdlLib.
From NginxFV Require HdrDefs ngx_http_header_handlers.
Local Open Scope logic.

(** The bytes of the buffer [B] ([buf_rep] and [ob_rep] hold them at [Tsh]). *)
Definition arr (sh : share) (B : bf) : mpred :=
  data_at sh (tarray tuchar (b_cap B)) (map Vubyte (b_bs B) ++ b_tl B) (b_base B).

Lemma buf_rep_arr B : buf_rep B = data_at Tsh tbuf (buf_val B) (b_ptr B) * arr Tsh B.
Proof. reflexivity. Qed.

Lemma arr_fc sh B : arr sh B |-- !! (field_compatible (tarray tuchar (b_cap B)) [] (b_base B) /\
                                     Zlength (map Vubyte (b_bs B) ++ b_tl B) = Z.max 0 (b_cap B)).
Proof.
  unfold arr. eapply derives_trans; [apply data_at_local_facts|].
  apply prop_derives. intros [F V]. split; [exact F|]. destruct V as [V _]. exact V.
Qed.

Lemma arr_len (V : list val) cap : Zlength V = Z.max 0 cap -> 0 < Zlength V -> Zlength V = cap.
Proof. lia. Qed.

(** [arr] with the [m] bytes at [c] apart. *)
Definition arr_out (sh : share) (B : bf) (c m : Z) : mpred :=
  let V := map Vubyte (b_bs B) ++ b_tl B in
  data_at sh (tarray tuchar c) (sublist 0 c V) (b_base B) *
  data_at sh (tarray tuchar (b_cap B - (c + m))) (sublist (c + m) (b_cap B) V) (offset_val (c + m) (b_base B)).

Definition bytes_at (sh : share) (p : val) (s : list byte) : mpred :=
  data_at sh (tarray tuchar (Zlength s)) (map Vubyte s) p.

Lemma arr_carve sh B c m :
  field_compatible (tarray tuchar (b_cap B)) [] (b_base B) ->
  Zlength (map Vubyte (b_bs B) ++ b_tl B) = b_cap B ->
  0 <= c -> 0 <= m -> c + m <= b_last B ->
  arr sh B = arr_out sh B c m * bytes_at sh (offset_val c (b_base B)) (sublist c (c + m) (b_bs B)).
Proof.
  intros FC ZV Hc Hm Hl. unfold b_last in Hl.
  assert (Hcap : Zlength (b_bs B) <= b_cap B)
    by (rewrite Zlength_app, Zlength_map in ZV; pose proof (Zlength_nonneg (b_tl B)); lia).
  unfold arr, arr_out, bytes_at.
  rewrite (split3_data_at_Tarray_tuchar sh (b_cap B) c (c + m)) by lia.
  change (Tarray tuchar (b_cap B) noattr) with (tarray tuchar (b_cap B)).
  rewrite !arr_field_address0 by (auto; lia). simpl sizeof. rewrite !Z.mul_1_l.
  rewrite Zlength_sublist by lia.
  replace (sublist c (c + m) (map Vubyte (b_bs B) ++ b_tl B)) with (map Vubyte (sublist c (c + m) (b_bs B)))
    by (rewrite sublist_app1 by (rewrite ?Zlength_map; lia); rewrite sublist_map; reflexivity).
  replace (c + m - c) with m by lia.
  apply pred_ext; cancel.
Qed.

(** The [value] field of an element: [len] and [data]. *)
Lemma value_split sh (vn : val) (vd : val) p :
  field_at sh telt (DOT _value) (vn, vd) p =
  field_at sh telt (DOT _value DOT _len) vn p * field_at sh telt (DOT _value DOT _data) vd p.
Proof. unfold_field_at (field_at _ _ (DOT _value) _ _). reflexivity. Qed.

Lemma key_split sh (vn : val) (vd : val) p :
  field_at sh telt (DOT _key) (vn, vd) p =
  field_at sh telt (DOT _key DOT _len) vn p * field_at sh telt (DOT _key DOT _data) vd p.
Proof. unfold_field_at (field_at _ _ (DOT _key) _ _). reflexivity. Qed.

(** An element but its [hash], [next] and [value.data]. *)
Definition el_core_nv (E : el) : mpred :=
  field_at Tsh telt (DOT _key) (vl (e_klen E), e_kp E) (e_p E) *
  field_at Tsh telt (DOT _value DOT _len) (vl (e_vlen E)) (e_p E) *
  field_at Tsh telt (DOT _lowcase_key) (e_lk E) (e_p E) *
  data_at Tsh (tarray tuchar (e_klen E)) (map Vubyte (e_lkb E)) (e_lk E).

Lemma el_core_vsplit E :
  el_core E = el_core_nv E * field_at Tsh telt (DOT _value DOT _data) (e_vp E) (e_p E).
Proof. unfold el_core, el_core_nv. rewrite value_split. apply pred_ext; cancel. Qed.

Lemma bytes_x sh p s :
  bytes_at sh p s = @data_at HD.CompSpecs sh (tarray tuchar (Zlength s)) (map Vubyte s) p.
Proof. unfold bytes_at. xc. Qed.

(** ** Shares: a buffer read by several handler arguments at once *)

Lemma arr_join sh1 sh2 sh B : sepalg.join sh1 sh2 sh -> arr sh B = arr sh1 B * arr sh2 B.
Proof. intro J. unfold arr. symmetry. apply data_at_share_join; auto. Qed.

Lemma fa_join {cs : compspecs} sh1 sh2 sh t gfs v p :
  sepalg.join sh1 sh2 sh -> @field_at cs sh t gfs v p = field_at sh1 t gfs v p * field_at sh2 t gfs v p.
Proof. intro J. symmetry. apply field_at_share_join; auto. Qed.

(** The buffer that holds an element's key and value, among the current
    one and the old ones. *)
Lemma ob_pick sh sh' B Bs Bq :
  sepalg.join sh sh' Tsh -> In Bq (B :: Bs) ->
  arr sh B * ob_rep Bs |-- EX R : mpred, arr sh Bq * R.
Proof.
  intros J [<- | Hin].
  - Exists (ob_rep Bs). cancel.
  - destruct (in_split _ _ Hin) as (l1 & l2 & ->).
    unfold ob_rep. rewrite iter_sepcon_app. simpl.
    change (data_at Tsh (tarray tuchar (b_cap Bq)) (map Vubyte (b_bs Bq) ++ b_tl Bq) (b_base Bq))
      with (arr Tsh Bq).
    rewrite (arr_join sh sh' Tsh Bq J).
    Exists (arr sh B * arr sh' Bq * iter_sepcon (fun B => arr Tsh B) l1 * iter_sepcon (fun B => arr Tsh B) l2).
    unfold arr. cancel.
Qed.

(** An element's key or value as the handler contracts see it ([vrep]). *)
Lemma key_vrep sh E kb : Zlength kb = e_klen E ->
  field_at sh telt (DOT _key) (vl (e_klen E), e_kp E) (e_p E) * bytes_at sh (e_kp E) kb =
  HD.vrep (HD.key_vs sh (e_p E) (e_kp E) kb).
Proof.
  intro Z. unfold HD.vrep, HD.key_vs. cbn [HD.v_sh HD.v_p HD.v_d HD.v_b]. rewrite bytes_x, Z. f_equal.
  transitivity (@field_at HD.CompSpecs sh HD.telt (DOT HU._key) (vl (e_klen E), e_kp E) (e_p E)).
  { xc. }
  rewrite field_at_data_at. reflexivity.
Qed.

Lemma val_vrep sh E vb : Zlength vb = e_vlen E ->
  field_at sh telt (DOT _value) (vl (e_vlen E), e_vp E) (e_p E) * bytes_at sh (e_vp E) vb =
  HD.vrep (HD.val_vs sh (e_p E) (e_vp E) vb).
Proof.
  intro Z. unfold HD.vrep, HD.val_vs. cbn [HD.v_sh HD.v_p HD.v_d HD.v_b]. rewrite bytes_x, Z. f_equal.
  transitivity (@field_at HD.CompSpecs sh HD.telt (DOT HU._value) (vl (e_vlen E), e_vp E) (e_p E)).
  { xc. }
  rewrite field_at_data_at. reflexivity.
Qed.

Lemma hash_x sh (v : val) p :
  field_at sh telt (DOT _hash) v p = @field_at HD.CompSpecs sh HD.telt (DOT HU._hash) v p.
Proof. xc. Qed.

(** [n] bytes at [p] in [B]: carve them out of [arr sh B]. *)
Lemma arr_carve_in sh B p n :
  in_buf B p n ->
  field_compatible (tarray tuchar (b_cap B)) [] (b_base B) ->
  Zlength (map Vubyte (b_bs B) ++ b_tl B) = Z.max 0 (b_cap B) ->
  exists bs, Zlength bs = n /\
    arr sh B |-- bytes_at sh p bs * EX R : mpred, R.
Proof.
  intros (a & Ha & Hn & Hl & ->) FC ZV.
  exists (sublist a (a + n) (b_bs B)). split.
  { unfold b_last in Hl. rewrite Zlength_sublist; lia. }
  destruct (Z.eq_dec (Zlength (map Vubyte (b_bs B) ++ b_tl B)) 0) as [Z0|Z0].
  - (* an empty buffer: no bytes *)
    assert (Hz : Zlength (b_bs B) = 0).
    { rewrite Zlength_app, Zlength_map in Z0. pose proof (Zlength_nonneg (b_tl B)).
      pose proof (Zlength_nonneg (b_bs B)). lia. }
    unfold b_last in Hl. assert (n = 0 /\ a = 0) as [-> ->] by lia.
    rewrite sublist_nil' by lia. unfold bytes_at. simpl.
    assert (P : isptr (b_base B)) by auto with field_compatible.
    rewrite isptr_offset_val_zero by auto.
    rewrite data_at_zero_array_eq by auto.
    Exists (arr sh B). cancel.
  - assert (ZV' : Zlength (map Vubyte (b_bs B) ++ b_tl B) = b_cap B).
    { apply arr_len; auto. pose proof (Zlength_nonneg (map Vubyte (b_bs B) ++ b_tl B)). lia. }
    rewrite (arr_carve sh B a n FC ZV') by (unfold b_last in *; lia).
    Exists (arr_out sh B a n). cancel.
Qed.
