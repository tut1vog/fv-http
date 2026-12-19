Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs Verif_pcr_spec Verif_pcr_lemmas
  Verif_pcr_hlen Verif_pcr_clen Verif_pcr_buf Verif_pcr_seq Verif_pcr_head Verif_pcr_vals
  Verif_pcr_hcopy Verif_pcr_chain Verif_pcr_tail Verif_pcr_fin.

Ltac err_ret := forward; Exists (-1); destruct (Z.eq_dec (-1) 0) as [?|_]; [lia|]; entailer!.

Section Body.
Variable Rv : mpred.
Variable gv : Z -> bool -> Z -> option (list Z).
Variable Rh : val -> mpred.
Variable hkey : list Z -> Z.
Variable hidden : list (list Z).

Lemma body_pcr :
  semax_body Vprog (Gprog Rv Rh hkey hidden) f_ngx_http_proxy_create_request
    (ngx_http_proxy_create_request_spec Rv gv Rh hkey hidden).
Proof.
  start_function.
  pose proof (host_len_ge hv) as Lhv.
  destruct (out_len_parts gv hidden (q_cln q) ich (q_m q) (q_t q) hv (k_es k)
              (all_lines (q_cs0 q) (q_ps q))) as (Lm & Lt & Lh & Le & Lhd & Ltot).
  forward. (* u *)
  forward. (* t'232 = r->loc_conf *)
  forward. (* ctx_index *)
  forward. (* plcf *)
  match goal with |- context [temp _plcf ?x] => replace x with plcf by (rewrite <- H1; reflexivity) end.
  forward. (* t'231 = u->cacheable *)
  if_seq; forward_if; [dead|].
  forward. forward.
  assert_PROP (field_compatible tplcf (DOT _body_flushes) plcf) as FCp by entailer!.
  assert (FCh : field_compatible tplcf (DOT _headers) plcf)
    by (destruct FCp as (? & ? & ? & ? & ? & ?); repeat split; auto; simpl; repeat (first [left; reflexivity | right])).
  match goal with |- context [temp _headers ?x] =>
    replace x with (field_address tplcf (DOT _headers) plcf)
      by (rewrite field_address_offset by exact FCh; reflexivity) end.
  forward. (* u->method.len *)
  if_seq; forward_if; [dead|].
  forward. (* plcf->method *)
  if_seq; forward_if; [dead|].
  forward. forward. forward. forward.
  forward. forward. forward. (* ctx *)
  match goal with |- context [temp _ctx ?x] => replace x with c by (rewrite <- H0; reflexivity) end.
  forward. (* host.len = 0 *)
  forward. (* plcf->host_value *)
  if_seq; forward_if; [dead|].
  forward.
  if_seq; forward_if; [dead|].
  forward.
  if_seq; forward_if; [|dead].
  forward.
  if_seq; forward_if; [|dead].
  forward. forward. forward. forward.
  set (hp := field_address tplcf (DOT _headers) plcf).
  freeze FR := - (data_at _ tstr _ v_method) (bytes_at _ (q_m q) _)
                 (data_at _ (tarray tschar 5) _ _) (field_at _ tctx (DOT _head) _ _).
  forward. (* method.len *)
  forward_if (PROP ()
    LOCAL (temp _t'6 (Vint (Int.repr (if is_head (q_m q) then 1 else 0)));
           temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
           lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
           lvar _le teng v_le; gvars gvs)
    SEP (FRZL FR; data_at Tsh tstr (vl (Zlength (q_m q)), q_mp q) v_method;
         bytes_at sh (q_m q) (q_mp q);
         data_at shg (tarray tschar 5) (map vz (s_HEAD ++ [0])) (gvs ___stringlit_1);
         field_at Tsh tctx (DOT _head) (bv hd) c)).
  { assert (Hm4 : Zlength (q_m q) = 4)
      by (match goal with H : Int64.eq _ _ = true |- _ => apply eq64_true in H; [exact H|rep_lia|rep_lia] end).
    forward.
    forward_call (q_mp q, sh, q_m q, gvs ___stringlit_1, shg).
    Intros z.
    forward.
    match goal with H : z = 0 <-> _ |- _ => rewrite (is_head_z _ z Hm4 H) end.
    entailer!.
    rewrite bool2val_eq0 by assumption. reflexivity. }
  { forward. entailer!.
    rewrite is_head_len; [reflexivity|].
    match goal with H : Int64.repr _ <> Int64.repr 4 |- _ => intro C; apply H; rewrite C; reflexivity end. }
  forward_if (PROP ()
    LOCAL (temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
           lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
           lvar _le teng v_le; gvars gvs)
    SEP (FRZL FR; data_at Tsh tstr (vl (Zlength (q_m q)), q_mp q) v_method;
         bytes_at sh (q_m q) (q_mp q);
         data_at shg (tarray tschar 5) (map vz (s_HEAD ++ [0])) (gvs ___stringlit_1);
         field_at Tsh tctx (DOT _head) (bv (hd || is_head (q_m q))) c)).
  { destruct (is_head (q_m q)); [|dead].
    forward. rewrite orb_true_r. entailer!. }
  { destruct (is_head (q_m q)); [dead|].
    forward. rewrite orb_false_r. entailer!. }
  thaw FR.
  forward. forward. (* len *)
  forward. forward. forward. forward. forward.
  forward. (* proxy_lengths *)
  if_seq; forward_if; [dead|].
  forward.
  if_seq; forward_if; [dead|].
  forward.
  if_seq; forward_if; [|dead].
  forward. forward.
  if_seq; forward_if; [|dead].
  forward. forward.
  if_seq; forward_if.
  { exfalso. match goal with H : Int64.repr (Zlength (q_t q)) = Int64.zero |- _ =>
      change Int64.zero with (Int64.repr 0) in H; apply repr_inj_unsigned64 in H; rep_lia end. }
  forward. (* len += uri_len *)
  forward_call v_le.
  forward. forward_call (r, k_bfl k).
  forward. forward_call (r, k_hfl k).
  forward. (* body_lengths *)
  if_seq; forward_if; [dead|].
  forward.
  set_temp _len (vl (Zlength (q_m q) + 14 + Zlength (q_t q))).
  freeze FR1 := - (field_at _ treq (DOT _reading_body) _ _).
  forward_if (PROP ()
    LOCAL (temp _t'15 (Vint (Int.repr 0));
           temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
           temp _len (vl (Zlength (q_m q) + 14 + Zlength (q_t q)));
           temp _unparsed_uri (vl 1); temp _escape (vl 0); temp _headers_len (vl 0);
           lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
           lvar _le teng v_le; gvars gvs)
    SEP (FRZL FR1; field_at sh treq (DOT _reading_body) (bv false) r)).
  { forward. forward. entailer!. }
  { forward. entailer!. }
  thaw FR1.
  if_seq; forward_if; [dead|].
  forward.
  if_seq; forward_if; [dead|].
  forward. unfold ctx_vars. Intros. forward.
  forward. (* host.len *)
  freeze FR2 := - (data_at _ tstr _ v_host).
  forward_if (PROP ()
    LOCAL (temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
           temp _len (vl (Zlength (q_m q) + 14 + Zlength (q_t q) + S.host_len hv));
           temp _unparsed_uri (vl 1); temp _escape (vl 0); temp _headers_len (vl 0);
           lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
           lvar _le teng v_le; gvars gvs)
    SEP (FRZL FR2; data_at Tsh tstr (vl (Zlength hv), hvp) v_host)).
  { forward. forward. entailer!.
    match goal with H : Zlength hv <> 0 |- _ =>
      rewrite host_len_cons by (intro E; apply H; rewrite E; reflexivity) end.
    do 2 f_equal. unfold sizeof; simpl Ctypes.sizeof. lia. }
  { forward. entailer!.
    assert (Hv0 : hv = []).
    { apply Zlength_nil_inv.
      match goal with H : Int64.repr (Zlength hv) = Int64.zero |- _ =>
        change Int64.zero with (Int64.repr 0) in H; apply repr_inj_unsigned64 in H; [exact H|rep_lia|rep_lia] end. }
    subst hv. rewrite host_len_nil, Z.add_0_r. reflexivity. }
  thaw FR2.
  forward. forward. forward. forward. forward.
  match goal with |- context [data_at Tsh teng ?v v_le] =>
    replace v with (eng_val (g_len (k_lcp k) r)) by (unfold eng_val, g_len, g_zero; reflexivity) end.
  sep_apply (ctx_vars_fold Tsh c (q_cln q) ich).
  assert_PROP (isptr r) as Pr by entailer!.
  assert (Hsum_e : S.sum (S.ent_len (gv (q_cln q) ich)) (k_es k) <= Int.max_signed) by lia.
  freeze FR3 := - (data_at _ teng _ v_le) (lents_rep _ _ _ _) (fps_rep _ _ _) Rv (ctx_vars _ _ _ _).
  eapply semax_seq'.
  { eapply semax_pre; [|apply (hlen_loop Rv gv Rh hkey hidden Espec gvs sh r u plcf hp c
       v_method v_host v_e v_le (k_f k) (k_es k) (k_lcp k) (q_cln q) ich
       (Zlength (q_m q) + 14 + Zlength (q_t q) + S.host_len hv) (FRZL FR3)); auto].
    entailer!. }
  abbreviate_semax.
  thaw FR3.
  forward. (* len += headers_len *)
  forward. (* pass_request_headers *)
  if_seq; forward_if; [|dead].
  set (p0 := field_address treq (DOT _headers_in DOT _headers DOT _part) r).
  assert_PROP (isptr p0) as Pp0 by entailer!.
  assert (FCr : field_compatible treq (DOT _headers_in DOT _headers DOT _part) r)
    by (unfold p0, field_address in Pp0; destruct (field_compatible_dec _ _ _); [assumption|contradiction]).
  forward.
  match goal with |- context [temp _part ?x] =>
    replace x with p0 by (unfold p0; rewrite field_address_offset by exact FCr;
                          unfold eval_field; simpl; rewrite ?offset_offset_val; reflexivity) end.
  forward. forward.
  set (L0 := Zlength (q_m q) + 14 + Zlength (q_t q) + S.host_len hv +
             S.sum (S.ent_len (gv (q_cln q) ich)) (k_es k)).
  set_temp _len (vl L0).
  assert (FChp : field_compatible thdrs [] hp)
    by (unfold hp; rewrite field_compatible_field_address by exact FCh;
        apply (field_compatible_nested_field tplcf (DOT _headers) plcf FCh)).
  assert (Hclen : L0 + hsum hidden (lines_of ((p0, q_es0 q, q_cs0 q) :: q_ps q)) <= Int.max_signed)
    by (unfold L0, hsum; rewrite <- all_lines_of; lia).
  freeze FR4 := - (Rh _) (data_at _ tpart _ p0) (elts_rep _ _ _) (parts_rep _ _).
  eapply semax_seq'.
  { eapply semax_pre; [|apply (clen_loop Rv Rh hkey hidden Espec gvs sh r u plcf hp c
       v_method v_host v_e v_le (S.sum (S.ent_len (gv (q_cln q) ich)) (k_es k))
       p0 (q_es0 q) (q_cs0 q) (q_ps q) L0 (FRZL FR4));
       first [assumption | rewrite <- all_lines_of; assumption | unfold L0; lia]].
    cbn [parts_rep]. entailer!. }
  abbreviate_semax.
  thaw FR4.
  set (L := L0 + hsum hidden (lines_of ((p0, q_es0 q, q_cs0 q) :: q_ps q))).
  assert (HL : 0 <= L <= Int.max_signed)
    by (unfold L, L0; split; [pose proof (hsum_nonneg hidden (lines_of ((p0, q_es0 q, q_cs0 q) :: q_ps q))); lia | lia]).
  forward. (* t'158 = r->pool *)
  forward_call (q_pool q, L).
  Intros b.
  forward.
  destruct (eq_dec b nullval) as [Eb|Eb].
  { (* NULL: NGX_ERROR *)
    subst b. if_seq; forward_if; [|dead]. err_tail v_method v_host v_e v_le. }
  Intros d.
  if_seq; forward_if; [contradiction|].
  forward. (* t'157 = r->pool *)
  forward_call (q_pool q).
  Intros cl.
  forward. (* cl = t'20 *)
  destruct (eq_dec cl nullval) as [Ec|Ec].
  { subst cl. if_seq; forward_if; [|dead]. err_tail v_method v_host v_e v_le. }
  if_seq; forward_if; [contradiction|].
  (* items 33 .. 57: the head, the proxy_set_header lines, the client lines and the body chain *)
  assert_PROP (isptr (k_va k) /\ isptr (k_la k) /\ field_compatible (tarray tuchar L) [] d) as Hvla.
  { entailer!. }
  destruct Hvla as (Pva & Pla & Fd).
  set (hl := S.sum (S.ent_len (gv (q_cln q) ich)) (k_es k)) in *.
  match goal with |- semax _ _ ?s _ =>
    change s with (rk (piece 33 48) (Ssequence vals_stmt (rk (piece 49 57) (nth 57 items Sskip)))) end.
  freeze [4;5;6;7;8;9;11;12;13;14;16;17;18;19;21;22;23;25;26;27;28;29;30;31;32;35;37;41;46;47;48;51;52;53;54;55;56] FRH.
  pose proof (hsum_nonneg hidden (lines_of ((p0, q_es0 q, q_cs0 q) :: q_ps q))) as Hhs.
  eapply semax_pre; [|apply (head_write Rv Rh hkey hidden Espec gvs sh shg r u plcf hp c
     v_method v_host v_e v_le b cl d L (q_m q) (q_mp q) (q_t q) (q_tp q) hv hvp hl
     (k_va k) (k_vcp k) (k_la k) (k_lcp k) (offset_val (40 * Zlength (k_es k)) (k_lcp k)) (FRZL FRH))].
  { entailer!. }
  all: try assumption.
  1: { rewrite head_len. unfold L, L0 in *. lia. }
  thaw FRH.
  match goal with |- context [eng_val (g_e ?a ?x ?y ?z)] =>
    replace (g_e a x y z) with (g_ev a x y z false) by reflexivity end.
  freeze FV := - (data_at Tsh teng _ v_le) (data_at Tsh teng _ v_e) (obuf _ _ _) (lents_rep _ _ _ _)
    (vents_rep _ _ _ _) (fps_rep _ _ _) Rv (ctx_vars _ _ _ _).
  eapply semax_seq'.
  { eapply semax_pre; [|apply (vals_loop Rv gv Rh hkey hidden Espec gvs sh r u plcf hp c v_method v_host v_e v_le
       (k_f k) (k_es k) (k_lcp k) (k_vcp k) (q_cln q) ich cl b d L (head_bytes (q_m q) (q_t q) hv) hl (FRZL FV));
       first [assumption | reflexivity | rewrite head_len; unfold L, L0 in *; lia | lia]].
    entailer!. }
  abbreviate_semax.
  thaw FV.
  set (W1 := head_bytes (q_m q) (q_t q) hv ++ flat_map (S.ent_line (gv (q_cln q) ich)) (k_es k)) in *.
  assert (HW1 : Zlength W1 = Zlength (head_bytes (q_m q) (q_t q) hv) + hl)
    by (unfold W1; rewrite Zlength_app, fm_len; reflexivity).
  match goal with |- context [g_ev ?a (offset_val (Zlength (head_bytes (q_m q) (q_t q) hv) + hl) d) ?y ?rr false] =>
    replace (g_ev a (offset_val (Zlength (head_bytes (q_m q) (q_t q) hv) + hl) d) y rr false)
      with (g_ev a (offset_val (Zlength W1) d) y rr false) by (rewrite HW1; reflexivity) end.
  freeze [0;1;2;4;5;6;7;8;10;11;12;13;14;16;17;21;22;24;25;26;27;28;29;35;36;37;38;39;40;41;43;44;45;46;47;48;52;53;54;55;56] FT.
  match goal with |- context [data_at Tsh tstr ?m1 v_method] =>
  match goal with |- context [data_at Tsh tstr ?h1 v_host] =>
  match goal with |- context [data_at Tsh teng ?l1 v_le] =>
  eapply semax_pre; [|apply (tail_write Rv Rh hkey hidden Espec gvs sh r u plcf hp c v_method v_host v_e v_le hl cl b d L W1
     (Zlength (head_bytes (q_m q) (q_t q) hv)) (offset_val (vsum (k_es k)) (k_vcp k))
     (offset_val (Zlength (head_bytes (q_m q) (q_t q) hv) + hl) d) (q_pool q) p0 (q_es0 q) (q_cs0 q) (q_ps q) bs
     m1 h1 l1 (FRZL FT))] end end end.
  { entailer!. }
  all: try assumption.
  1: { rewrite HW1, head_len. unfold L, L0, hsum in *. rewrite <- all_lines_of. lia. }
  1: { reflexivity. }
  match goal with |- semax _ _ ?s _ => let s' := eval vm_compute in s in change s with s' end.
  thaw FT. Intros outs.
  unfold W1.
  rewrite <- (out_bytes_split gv hidden (q_cln q) ich (q_m q) (q_t q) hv (k_es k) (q_cs0 q) (q_ps q) p0 (q_es0 q)).
  assert (HOB : Zlength (out_bytes gv hidden (q_cln q) ich (q_m q) (q_t q) hv (k_es k) (all_lines (q_cs0 q) (q_ps q))) = L).
  { rewrite Ltot. unfold L, L0, hsum. rewrite <- all_lines_of. lia. }
  assert (Pd : isptr d) by (destruct Fd; auto).
  sep_apply (obuf_full d L _ HOB Pd).
  rewrite HOB, bufat_hdrbuf.
  forward.
  Exists 0.
  destruct (Z.eq_dec 0 0) as [_|C]; [|congruence].
  apply andp_right; [apply prop_right; split; [left; reflexivity | reflexivity]|].
  unfold ok_state. Intros. Exists cl b d outs.
  rewrite HOB.
  rewrite prop_true_andp by assumption.
  cbn [parts_rep].
  repeat match goal with |- context [data_at Tsh ?t ?v ?p] =>
    first [constr_eq p v_method | constr_eq p v_host | constr_eq p v_e | constr_eq p v_le];
    sep_apply (data_at_data_at_ Tsh t v p) end.
  cancel.
  all: unfold hp; apply derives_refl.
Qed.
End Body.
