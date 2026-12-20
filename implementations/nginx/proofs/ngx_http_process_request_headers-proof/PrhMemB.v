(** * ngx_http_process_request_headers: [*r] and [*b] as the parser's
    contract holds them *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhLemmas.
Local Open Scope logic.

(** What the parser does not see: the other fields of [*r], [b->start],
    [b->end] and the bytes after [b->last]. *)
Definition rest_rep (G : gl) (S : rs) : mpred :=
  let r := g_r G in let B := s_buf S in
  field_at Tsh treq (DOT _main_conf) (g_mc G) r *
  field_at Tsh treq (DOT _srv_conf) (c_sc (s_cf S)) r *
  field_at Tsh treq (DOT _pool) (g_pool G) r *
  field_at Tsh treq (DOT _header_in) (b_ptr B) r *
  field_at Tsh treq (DOT _headers_in DOT _headers) (s_lv S) r *
  field_at Tsh treq (DOT _headers_in DOT _count) (vl (s_cnt S)) r *
  field_at Tsh treq (DOT _request_length) (vl (s_rl S)) r *
  field_at Tsh treq (DOT _http_state) (s_hst S) r *
  field_at Tsh treq (DOT _lingering_close) (s_ling S) r *
  field_at Tsh tbuf (DOT _start) (b_base B) (b_ptr B) *
  field_at Tsh tbuf (DOT _end) (offset_val (b_cap B) (b_base B)) (b_ptr B) *
  data_at Tsh (tarray tuchar (b_cap B - b_last B)) (b_tl B) (offset_val (b_last B) (b_base B)).

(** What the parser sees, in the terms of this unit: the ten fields of
    [*r] ([pfx_at]), [b->pos], [b->last] and the bytes up to [b->last]
    (the callee's unit's [data_at] for the array: an array of bytes is
    the same in both). *)
Definition parse_rep (G : gl) (S : rs) : mpred :=
  let B := s_buf S in
  pfx_at Tsh (pre_of S) (g_r G) *
  field_at Tsh tbuf (DOT _pos) (offset_val (b_pos B) (b_base B)) (b_ptr B) *
  field_at Tsh tbuf (DOT _last) (offset_val (b_last B) (b_base B)) (b_ptr B) *
  PH.dat Tsh (tarray tuchar (Zlength (b_bs B))) (map Vubyte (b_bs B)) (b_base B).

Lemma fc_req (G : gl) S :
  req_fields G S |-- !! @field_compatible CompSpecs treq [] (g_r G).
Proof.
  unfold req_fields, pfx_fields.
  sep_apply (field_at_compatible' Tsh treq (DOT _upstream) nullval (g_r G)).
  Intros. apply prop_right. destruct H as (? & ? & ? & ? & _). repeat split; auto.
Qed.

Lemma arr_split sh n m (v1 v2 : list val) p :
  0 <= m <= n -> Zlength v1 = m -> Zlength v2 = n - m ->
  data_at sh (tarray tuchar n) (v1 ++ v2) p |--
  data_at sh (tarray tuchar m) v1 p * data_at sh (tarray tuchar (n - m)) v2 (offset_val m p).
Proof.
  intros Hm H1 H2.
  assert_PROP (field_compatible (tarray tuchar n) [] p) as FC by entailer!.
  rewrite (split2_data_at_Tarray_app m n) by auto.
  rewrite field_address0_offset by (apply arr_field_compatible0; auto).
  simpl nested_field_offset. replace (0 + 1 * m) with m by lia. cancel.
Qed.

Lemma fc_merge sh n m (v1 v2 : list val) p :
  0 <= m <= n ->
  data_at sh (tarray tuchar m) v1 p * data_at sh (tarray tuchar (n - m)) v2 (offset_val m p) |--
  !! field_compatible (tarray tuchar n) [] p.
Proof.
  intros Hm.
  assert_PROP (field_compatible (tarray tuchar m) [] p) as F1 by entailer!.
  assert_PROP (field_compatible (tarray tuchar (n - m)) [] (offset_val m p)) as F2 by entailer!.
  apply prop_right.
  destruct F1 as (Hp & Hl & Hs & Ha & _). destruct F2 as (_ & _ & Hs2 & _ & _).
  destruct p; try contradiction.
  split; [exact I|]. split; [reflexivity|]. split; [|split; [|exact I]].
  - simpl in Hs, Hs2 |- *. rewrite Z.max_r in * by lia.
    pose proof (Ptrofs.unsigned_range i).
    unfold Ptrofs.add in Hs2. rewrite (Ptrofs.unsigned_repr m) in Hs2 by rep_lia.
    rewrite Ptrofs.unsigned_repr in Hs2 by rep_lia. lia.
  - hnf. apply align_compatible_rec_Tarray. intros.
    eapply align_compatible_rec_by_value; [reflexivity|]. apply Z.divide_1_l.
Qed.

Lemma arr_merge sh n m (v1 v2 : list val) p :
  0 <= m <= n -> Zlength v1 = m -> Zlength v2 = n - m ->
  data_at sh (tarray tuchar m) v1 p * data_at sh (tarray tuchar (n - m)) v2 (offset_val m p) |--
  data_at sh (tarray tuchar n) (v1 ++ v2) p.
Proof.
  intros Hm H1 H2.
  eapply derives_trans; [apply andp_right; [apply (fc_merge sh n m v1 v2 p Hm) | apply derives_refl]|].
  apply derives_extract_prop; intro FC.
  rewrite (split2_data_at_Tarray_app m n) by auto.
  rewrite field_address0_offset by (apply arr_field_compatible0; auto).
  simpl nested_field_offset. replace (0 + 1 * m) with m by lia. cancel.
Qed.

Lemma req_to_parse P G S k :
  sinv S ->
  req_mem P G S k |-- parse_rep G S * rest_rep G S * iter_sepcon el_rep (s_els S) *
    hin_rep G (s_h S) * ob_rep (s_ob S) * RR P G (b_ptr (s_buf S)) k.
Proof.
  intros (Pb & Pbp & Hpos & Hlast & Hcap & Htl & _).
  unfold req_mem.
  assert_PROP (@field_compatible CompSpecs treq [] (g_r G)) as FC.
  { sep_apply (fc_req G S). entailer!. }
  unfold req_fields, parse_rep, rest_rep, buf_rep, pre_of. cbn [pfx_at prefix].
  assert (A1 : 0 <= b_last (s_buf S) <= b_cap (s_buf S)) by (unfold b_last in *; lia).
  assert (A2 : Zlength (map Vubyte (b_bs (s_buf S))) = b_last (s_buf S))
    by (rewrite Zlength_map; reflexivity).
  sep_apply (arr_split Tsh (b_cap (s_buf S)) (b_last (s_buf S)) (map Vubyte (b_bs (s_buf S)))
               (b_tl (s_buf S)) (b_base (s_buf S)) A1 A2 Htl).
  rewrite <- arr_cross_uchar. unfold b_last. cancel.
Qed.

Lemma parse_to_req P G S S' k :
  sinv S ->
  s_buf S' = set_pos (b_pos (s_buf S')) (s_buf S) ->
  0 <= b_pos (s_buf S') <= b_last (s_buf S) ->
  s_cf S' = s_cf S -> s_rl S' = s_rl S -> s_cnt S' = s_cnt S -> s_ling S' = s_ling S ->
  s_hst S' = s_hst S -> s_lv S' = s_lv S -> s_els S' = s_els S ->
  s_h S' = s_h S -> s_ob S' = s_ob S ->
  parse_rep G S' * rest_rep G S * iter_sepcon el_rep (s_els S) *
    hin_rep G (s_h S) * ob_rep (s_ob S) * RR P G (b_ptr (s_buf S)) k |-- req_mem P G S' k.
Proof.
  intros (Pb & Pbp & Hpos & Hlast & Hcap & Htl & _) EB Hp' E1 E2 E3 E4 E5 E6 E7 E8 E9.
  unfold req_mem, req_fields, parse_rep, rest_rep, buf_rep, pre_of. cbn [pfx_at prefix].
  rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, EB. unfold set_pos; cbn [b_ptr b_base b_cap b_bs b_tl b_pos].
  unfold b_last in *. cbn [b_bs] in *.
  assert_PROP (@field_compatible CompSpecs treq [] (g_r G)) as FC.
  { sep_apply (field_at_compatible' Tsh treq (DOT _main_conf) (g_mc G) (g_r G)).
    Intros. apply prop_right. destruct H as (? & ? & ? & ? & _). repeat split; auto. }
  rewrite <- arr_cross_uchar.
  assert (A1 : 0 <= Zlength (b_bs (s_buf S)) <= b_cap (s_buf S)) by lia.
  assert (A2 : Zlength (map Vubyte (b_bs (s_buf S))) = Zlength (b_bs (s_buf S)))
    by (rewrite Zlength_map; reflexivity).
  sep_apply (arr_merge Tsh (b_cap (s_buf S)) (Zlength (b_bs (s_buf S))) (map Vubyte (b_bs (s_buf S)))
               (b_tl (s_buf S)) (b_base (s_buf S)) A1 A2 Htl).
  cancel.
Qed.
