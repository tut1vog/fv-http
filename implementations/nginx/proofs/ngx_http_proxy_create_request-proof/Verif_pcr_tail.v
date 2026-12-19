Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs Verif_pcr_spec
  Verif_pcr_lemmas Verif_pcr_buf Verif_pcr_seq Verif_pcr_clen Verif_pcr_head Verif_pcr_vals
  Verif_pcr_hcopy Verif_pcr_chain Verif_pcr_hlen.

Definition ret_m1 : statement := Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint) tint)).

Lemma set_flush_bufat d n k : set_flush (bufat d n k false) = bufat d n k true.
Proof. reflexivity. Qed.

Ltac err_tail vm vh ve vl :=
  repeat match goal with |- context [data_at Tsh ?t ?v ?p] =>
    first [constr_eq p vm | constr_eq p vh | constr_eq p ve | constr_eq p vl];
    sep_apply (data_at_data_at_ Tsh t v p) end;
  freeze FX := - (data_at_ _ _ vm) (data_at_ _ _ vh) (data_at_ _ _ vl) (data_at_ _ _ ve);
  forward; Exists (-1); destruct (Z.eq_dec (-1) 0) as [?|_]; [lia|];
  apply andp_right; [apply prop_right; split; [right; reflexivity | reflexivity] |]; cancel.

Section Tail.
Variable Rv : mpred.
Variable Rh : val -> mpred.
Variable hkey : list Z -> Z.
Variable hidden : list (list Z).
Lemma tail_write Espec gvs sh (r u plcf hp c v_method v_host v_e v_le : val) hl (cl b d : val) L W k0
    (eip een pool p0 es0 : val) cs0 ps (bs : list (val * val * reptype tbuf)) mv hvv lev Fr :
  readable_share sh ->
  Forall (hc_ok hkey) (lines_of ((p0, es0, cs0) :: ps)) -> Forall part_ok ps ->
  Zlength cs0 <= Int.max_signed -> field_compatible thdrs [] hp ->
  field_compatible (tarray tuchar L) [] d ->
  Zlength W + hsum hidden (lines_of ((p0, es0, cs0) :: ps)) + 2 <= L -> L <= Int.max_signed ->
  p0 = field_address treq (DOT _headers_in DOT _headers DOT _part) r ->
  field_compatible treq (DOT _headers_in DOT _headers DOT _part) r ->
  is_pointer_or_null pool ->
  let Delta := func_tycontext f_ngx_http_proxy_create_request Vprog (Gprog Rv Rh hkey hidden) nil in
  let Wf := W ++ hbytes hidden (lines_of ((p0, es0, cs0) :: ps)) ++ [13; 10] in
  forall cont (Q : mpred),
  let R := frame_ret_assert
             (function_body_ret_assert tlong
                (EX z : Z, PROP (z = 0 \/ z = -1) RETURN (vl z)
                 SEP (if Z.eq_dec z 0 then Q else TT))%assert)
             (stackframe_of f_ngx_http_proxy_create_request) in
  @semax CompSpecs Espec Delta
    (PROP ()
     LOCAL (temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
            lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
            lvar _le teng v_le; gvars gvs)
     SEP (Fr; Rh (field_address thdrs (DOT _hash) hp); parts_rep sh ((p0, es0, cs0) :: ps);
          obuf d L Wf;
          EX outs : list (val * val),
            !! (Zlength outs = Zlength bs) &&
            (field_at Tsh tups (DOT _request_bufs) cl u *
             data_at Tsh tchain (b, next_of outs) cl *
             data_at Tsh tbuf (bufat d L (Zlength Wf) (match bs with [] => true | _ => false end)) b *
             out_rep bs outs);
          chain_rep sh bs;
          field_at sh treq (DOT _pool) pool r;
          field_at sh treq (DOT _request_body_no_buffering) (bv false) r;
          field_at sh tplcf (DOT _upstream DOT _pass_request_headers) (vl 1) plcf;
          field_at sh tplcf (DOT _upstream DOT _pass_request_body) (vl 1) plcf;
          field_at sh tplcf (DOT _body_values) nullval plcf;
          data_at Tsh teng (eng_val (g_ev eip (offset_val (Zlength W) d) een r false)) v_e;
          data_at Tsh tstr mv v_method; data_at Tsh tstr hvv v_host; data_at Tsh teng lev v_le))
    cont R ->
  @semax CompSpecs Espec Delta
    (PROP ()
     LOCAL (temp _cl cl; temp _b b; temp _r r; temp _u u; temp _plcf plcf; temp _headers hp;
            temp _ctx c; temp _unparsed_uri (vl 1); temp _escape (vl 0);
            temp _headers_len (vl hl);
            lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
            lvar _le teng v_le; gvars gvs)
     SEP (Fr; Rh (field_address thdrs (DOT _hash) hp); parts_rep sh ((p0, es0, cs0) :: ps);
          obuf d L W; data_at Tsh tbuf (bufat d L k0 false) b;
          data_at Tsh tchain (b, Vundef) cl;
          field_at Tsh tups (DOT _request_bufs) (chain_next bs) u;
          chain_rep sh bs;
          field_at sh treq (DOT _pool) pool r;
          field_at sh treq (DOT _request_body_no_buffering) (bv false) r;
          field_at sh tplcf (DOT _upstream DOT _pass_request_headers) (vl 1) plcf;
          field_at sh tplcf (DOT _upstream DOT _pass_request_body) (vl 1) plcf;
          field_at sh tplcf (DOT _body_values) nullval plcf;
          data_at Tsh teng (eng_val (g_ev eip (offset_val (Zlength W) d) een r false)) v_e;
          data_at Tsh tstr mv v_method; data_at Tsh tstr hvv v_host; data_at Tsh teng lev v_le))
    (rk (piece 49 57) cont) R.
Proof.
  intros SH Hok Hpo Hcs0 Hfc Fd HL HLm Ep0 FCr Ppool Delta Wf cont Q R Hc.
  assert (Pd : isptr d) by (destruct Fd; auto).
  assert (Pk : forall k, is_pointer_or_null (offset_val k d))
    by (intro; destruct d; try contradiction; simpl; auto).
  subst p0. set (p0 := field_address treq (DOT _headers_in DOT _headers DOT _part) r) in *.
  set (allp := (p0, es0, cs0) :: ps) in *.
  pose proof (hsum_nonneg hidden (lines_of allp)) as Hs0.
  pose proof (Zlength_nonneg W) as HW0.
  cbv [piece items rk spine firstn skipn Nat.sub fn_body f_ngx_http_proxy_create_request].
  abbreviate_semax.
  unfold eng_val, g_ev. cbn [g_ip g_pos g_end g_sp g_buf g_line g_args g_flushed g_skip g_quote g_isargs g_log g_status g_req].
  forward.
  unfold bufat. forward.
  forward.
  if_seq; forward_if; [|dead].
  forward.
  match goal with |- context [temp _part ?x] =>
    replace x with p0 by (unfold p0; rewrite field_address_offset by exact FCr;
                          unfold eval_field; simpl; rewrite ?offset_offset_val; reflexivity) end.
  unfold allp at 1. cbn [parts_rep]. Intros.
  assert_PROP (isptr p0) as Pp0 by entailer!.
  forward.
  { unfold elts_rep. entailer!. }
  forward.
  match goal with |- context [data_at Tsh tbuf ?v b] => change v with (bufat d L (Zlength W) false) end.
  freeze FT := - (Rh _) (data_at _ tpart _ p0) (elts_rep _ _ _) (parts_rep _ ps) (data_at Tsh tbuf _ b) (obuf _ _ _).
  eapply semax_seq'.
  { eapply semax_pre; [|apply (hcopy_loop Rv Rh hkey hidden Espec gvs sh r u plcf hp c v_method v_host v_e v_le hl cl b p0 es0 cs0 ps d L W (FRZL FT)); first [assumption | unfold allp in *; lia]].
    cbn [parts_rep]. entailer!. }
  abbreviate_semax.
  thaw FT.
  set (W1 := W ++ hbytes hidden (lines_of ((p0, es0, cs0) :: ps))).
  assert (HW1 : Zlength W1 = Zlength W + hsum hidden (lines_of allp))
    by (subst W1; rewrite Zlength_app, hbytes_len; reflexivity).
  sep_apply (obuf_room1 L d W1 Fd ltac:(lia)). Intros.
  unfold bufat. forward. forward. forward.
  put1 d L Fd W1 13.
  sep_apply (obuf_room1 L d (W1 ++ [13]) Fd ltac:(rewrite Zlength_app_1; lia)). Intros.
  unfold bufat. forward. forward. forward.
  put1 d L Fd (W1 ++ [13]) 10.
  assert (EWf : (W1 ++ [13]) ++ [10] = Wf) by (subst W1 Wf allp; rewrite <- !app_assoc; reflexivity).
  rewrite EWf.
  forward.
  if_seq; forward_if; [dead|].
  forward.
  if_seq; forward_if; [dead|].
  forward.
  if_seq; forward_if; [|dead].
  forward. forward.
  if_seq; forward_if; [|dead].
  forward.
  { destruct bs as [|[[l0 bp0] v0] bs']; [cbn [chain_next]; entailer! | cbn [chain_rep chain_next]; Intros; entailer!]. }
  forward.
  match goal with |- context [data_at Tsh teng ?v v_e] => set (ev := v) end.
  set (hbv := bufat d L (Zlength Wf) false).
  freeze FB := Fr (obuf _ _ _) (field_at _ treq (DOT _request_body_no_buffering) _ _)
    (field_at _ tplcf [StructField _pass_request_headers; StructField _upstream] _ _)
    (field_at _ tplcf [StructField _pass_request_body; StructField _upstream] _ _)
    (field_at _ tplcf (DOT _body_values) _ _) (Rh _) (parts_rep _ _).
  forward_while (EX bs1 : list (val * val * reptype tbuf), EX bs2 : list (val * val * reptype tbuf),
      EX outs1 : list (val * val), EX pre : list (val * val * reptype tbuf),
      EX clv : val, EX bv0 : val, EX vv : reptype tbuf,
    PROP (bs = bs1 ++ bs2; Zlength outs1 = Zlength bs1;
          pre ++ [(clv, bv0, vv)] = (cl, b, hbv) :: mk outs1 bs1)
    LOCAL (temp _body (chain_next bs2); temp _cl clv; temp _b bv0; temp _r r; temp _u u;
           temp _plcf plcf; temp _headers hp; temp _ctx c;
           lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
           lvar _le teng v_le; gvars gvs)
    SEP (FRZL FB; segg sh bs1 (chain_next bs2); chain_rep sh bs2;
         segg Tsh pre clv; data_at Tsh tchain (bv0, Vundef) clv; data_at Tsh tbuf vv bv0;
         field_at Tsh tups (DOT _request_bufs) cl u; field_at sh treq (DOT _pool) pool r;
         data_at Tsh tstr mv v_method; data_at Tsh tstr hvv v_host; data_at Tsh teng lev v_le;
         data_at Tsh teng ev v_e))%assert.
  - Exists (@nil (val * val * reptype tbuf)) bs (@nil (val * val)) (@nil (val * val * reptype tbuf)) cl b hbv.
    cbn [segg mk]. entailer!.
  - destruct bs2 as [|[[l0 bp0] v0] bs2']; [cbn [chain_next]; entailer! | cbn [chain_rep chain_next]; Intros; entailer!].
  - match goal with Hx : bs = _ ++ _ |- _ => rename Hx into Ebs end.
    match goal with Hx : Zlength outs1 = _ |- _ => rename Hx into Ezo end.
    match goal with Hx : pre ++ _ = _ |- _ => rename Hx into Epre end.
    destruct bs2 as [|[[l0 bp0] v0] bs2'].
    { cbn [chain_next] in HRE. simpl in HRE. contradiction. }
    cbn [chain_rep chain_next]. Intros.
    forward.
    forward_call (pool).
    Intros nb.
    forward.
    destruct (eq_dec nb nullval) as [Enb|Enb].
    { subst nb. if_seq; forward_if; [|dead].
      err_tail v_method v_host v_e v_le.
    }
    if_seq; forward_if; [contradiction|].
    forward.
    forward_call (Tsh, nb, sh, bp0, (inr v0 : (list Z * signedness) + reptype tbuf)).
    unfold mc_dst.
    forward.
    forward_call (pool).
    Intros nl.
    forward.
    forward.
    destruct (eq_dec nl nullval) as [Enl|Enl].
    { subst nl. if_seq; forward_if; [|dead].
      err_tail v_method v_host v_e v_le.
    }
    if_seq; forward_if; [contradiction|].
    forward.
    forward.
    forward.
    { destruct bs2' as [|[[l1 bp1] v1] bs3]; [cbn [chain_next]; entailer! | cbn [chain_rep chain_next]; Intros; entailer!]. }
    Exists (bs1 ++ [(l0, bp0, v0)], bs2', outs1 ++ [(nl, nb)], pre ++ [(clv, bv0, vv)], nl, nb, v0).
    cbn [fst snd].
    rewrite (segg_snoc sh bs1 l0 bp0 v0), (segg_snoc Tsh pre clv bv0 vv).
    assert (Hn : (pre ++ [(clv, bv0, vv)]) ++ [(nl, nb, v0)] = (cl, b, hbv) :: mk (outs1 ++ [(nl, nb)]) (bs1 ++ [(l0, bp0, v0)])).
    { rewrite mk_snoc by exact Ezo. rewrite Epre. reflexivity. }
    entailer!.
    { split; [rewrite <- app_assoc; reflexivity|]. rewrite !Zlength_app, Ezo. reflexivity. }
    unfold mc_src. apply derives_refl.
  - destruct bs2 as [|[[l2 bp2] v2] bs2'].
    2: { cbn [chain_rep chain_next] in *. Intros. assert_PROP (isptr l2) as Pl2 by entailer!. rewrite HRE in Pl2. contradiction. }
    clear HRE. rewrite app_nil_r in H4. subst bs. cbn [chain_next chain_rep].
    rewrite <- chain_segg.
    assert_PROP (isptr bv0) as Pbv0 by entailer!.
    forward.
    match goal with |- context [data_at Tsh tbuf ?x bv0] =>
      replace x with (set_flush vv)
        by (revert vv H6; intros vv _; destruct vv as (a1 & a2 & a3 & a4 & a5 & a6 & a7 & a8 & a9 & a10 & a11 & a12 & a13 & a14 & a15 & a16 & a17 & a18 & a19 & a20 & a21); reflexivity) end.
    forward.
    replace (vl (Int.signed (Int.repr 0))) with nullval by reflexivity.
    sep_apply (chain_close bs1 outs1 cl b hbv pre clv bv0 vv H5 H6).
    thaw FB.
    eapply semax_pre; [|exact Hc].
    Exists outs1.
    unfold hbv. destruct bs1 as [|x bs1']; [rewrite set_flush_bufat|]; entailer!.
    all: unfold allp; apply derives_refl.
    Unshelve. exact 0.
Qed.

End Tail.
