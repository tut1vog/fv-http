(** * ngx_http_request_body_chunked_filter: a small chunk moved in place *)
Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters
  RbDefs RbSpecDiscard RbSpecChunked Verif_rb_ck_defs.
Local Open Scope logic.

Section P.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.
Context {Espec : OracleKind}.

Definition IPJ a i vout st f pinit oinit lp bv mid st0 bl (j rem : Z) : environ -> mpred :=
  PROP (0 <= j <= k_sz st)
   LOCAL (temp _b bv; temp _p (offset_val (a_pos a) (a_base a)); temp _cl (a_in a);
          temp _ll (field_address tchain (DOT _next) lp);
          temp _rb (q_rb (a_rv a)); lvar _out (tptr tchain) vout; gvars (a_gv a);
          temp _r (a_r a); temp _in (a_in a))
   SEP (oseg (olinks a pinit oinit) vout mid; data_at Tsh (tptr tchain) lp mid;
        field_at Tsh tchain (DOT _buf) bv lp;
        data_at Tsh tbuf
          (offset_val st0 (a_base a), (offset_val (bl + j) (a_base a), ((vl 0), ((vl 0), (offset_val st0 (a_base a), (b_end (a_cb a), (a_tag a, (nullval, (nullval, (vi 1, ((vi 0), ((vi 0), ((vi 0), ((vi 0), (vi (q_nb (a_rv a)), ((vi 0), (vi 0, ((vi 0), ((vi 0), ((vi 0), (vi 0))))))))))))))))))))) bv;
        data_at Tsh (tptr tchain) nullval (field_address tchain (DOT _next) lp);
        field_at Tsh treq (DOT _srv_conf) (q_srv (a_rv a)) (a_r a);
        field_at Tsh treq (DOT _loc_conf) (q_loc (a_rv a)) (a_r a);
        field_at Tsh treq (DOT _pool) (q_pool (a_rv a)) (a_r a);
        field_at Tsh treq (DOT _headers_in DOT _content_length_n) (vl (k_cln st + k_sz st)) (a_r a);
        field_at Tsh treq (DOT _headers_in DOT _chunked) (vi (q_chk (a_rv a))) (a_r a);
        field_at Tsh treq (DOT _request_body) (q_rb (a_rv a)) (a_r a);
        field_at Tsh treq (DOT _request_body_no_buffering) (vi (q_nb (a_rv a))) (a_r a);
        field_at Tsh treq (DOT _lingering_close) (vi (q_lc (a_rv a))) (a_r a);
        data_at Tsh trb (vl (i_rest0 i), (vl (rb_recv (a_x a)), (f, (rb_busy (a_x a), i_ch i)))) (q_rb (a_rv a));
        data_at Tsh tctx (vl (cst_code (k_q st)), (vl rem, k_len st)) (i_ch i);
        ST f (rb_busy (a_x a));
        data_at (a_shl a) tchain (a_bufp a, nullval) (a_in a);
        data_at Tsh tbuf
          (offset_val (k_pos st + j) (a_base a), (b_last (a_cb a), ((b_fp (a_cb a)), ((b_fl (a_cb a)), (b_start (a_cb a), (b_end (a_cb a), (b_tag (a_cb a), ((b_file (a_cb a)), ((b_shadow (a_cb a)), (b_temp (a_cb a), ((b_mem (a_cb a)), ((b_mmap (a_cb a)), ((b_rec (a_cb a)), ((b_infile (a_cb a)), (b_flush (a_cb a), ((b_sync (a_cb a)), (b_lb (a_cb a), ((b_lic (a_cb a)), ((b_ls (a_cb a)), ((b_tf (a_cb a)), (b_num (a_cb a)))))))))))))))))))))) (a_bufp a);
        data_at Tsh (tarray tuchar (Zlength (a_s a))) (map Vubyte (move (k_s st) bl (k_pos st) j)) (a_base a);
        CFG (a_gv a) (a_rv a) (a_c a);
        ghost_var gsh1 (a_h a ++ i_ev0 i ++ map EAlloc (k_ev st)) (a_g a);
        data_at Ers (tptr tfilter) (a_fp a) (a_gv a _ngx_http_top_request_body_filter);
        func_ptr' (filter_pt_spec ST PASSED) (a_fp a)).

Lemma ip_part a i vout st f pinit oinit lp bv mid st0 bl :
  aok a i -> ini_ok a i -> a_hasin a = true -> ipfacts a i st (pinit ++ [(lp, bv)]) bl ->
  k_outs st = oinit ++ [(st0, bl)] -> Zlength pinit = Zlength oinit ->
  semax (Delta_ck ST PASSED) (IPPRE ST PASSED a i vout st f pinit oinit lp bv mid st0 bl) ipstmt
    (overridePost FF (IRET ST PASSED a i vout)).
Proof.
  intros HA Hini Hh HF Eo Ep. unfold IPPRE, ipstmt, IRET, Delta_ck, RETck, POSTck.
  abbreviate_semax.
  pose proof HA as HA0.
  destruct HA as (Hrq & Hcf & Hrbp & Hch & Hshl & Hbase & Hin & Hpos & Hs0 & Hen & Hlast & Hend & Hen2 & Hr0 & Hr1 & Hc0 & Hc1 & Hw0).
  pose proof HF as [KI ((Kp & Kq & Ksz & (l & Kl & Hl) & Kb & Ks & Kps & Kouts & Kcln & Kd) & Eb & H128 & Hav)].
  pose proof (Kb bl Eb) as Hbl.
  assert (Hst0 : a_pos a <= st0 <= bl /\ bl <= Zlength (a_s a)).
  { unfold outs_ok in Kouts. rewrite Eo in Kouts. apply Forall_app in Kouts as [_ K].
    inversion K; subst. cbn in *. lia. }
  assert (HMX : MAXOFF = 9223372036854775807) by reflexivity.
  pose proof (ip_kfacts a i st pinit lp bv oinit st0 bl ltac:(lia) HF Eo) as KF.
  unfold rb_val, set_cln, ctx_val, buf_val, set_pos, dbuf;
    cbn [rb_rest rb_recv rb_free rb_busy rb_ch q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc
         b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num fst snd].
  Intros. forward. forward. forward. forward.
  rewrite add64_repr.
  forward. forward.
  set (sz := k_sz st) in *. set (pos := k_pos st) in *. set (s := k_s st) in *.
  assert (Hbl2 : bl + sz <= pos + sz) by lia.
  forward_if (IPJ a i vout st f pinit oinit lp bv mid st0 bl (k_sz st) 0).
  { (* the byte loop *)
    forward_loop (EX j : Z, IPJ a i vout st f pinit oinit lp bv mid st0 bl j (k_sz st - j))%assert
      break: (IPJ a i vout st f pinit oinit lp bv mid st0 bl (k_sz st) 0).
    { Exists 0. unfold IPJ. fold sz pos s. rewrite move_0 by lia. rewrite !Z.add_0_r, Z.sub_0_r. entailer!. }
    Intros j. unfold IPJ. fold sz pos s. Intros. forward. forward.
    forward_if.
    match goal with H : sz - j <> 0 |- _ => rename H into Hj0 end.
    assert (Hj : j < sz) by lia.
    forward. forward. rewrite add_ptr_int1 by auto.
    forward. forward. forward. forward. rewrite add_ptr_int1 by auto.
    assert (Hlm : Zlength (move s bl pos j) = Zlength (a_s a)) by (rewrite Zlength_move by lia; auto).
    assert_PROP (offset_val (pos + j) (a_base a) =
       field_address (tarray tuchar (Zlength (a_s a))) (SUB (pos + j)) (a_base a)) as Ea.
    { entailer!. rewrite arr_field_address by (auto; lia). simpl sizeof. f_equal. lia. }
    assert_PROP (offset_val (bl + j) (a_base a) =
       field_address (tarray tuchar (Zlength (a_s a))) (SUB (bl + j)) (a_base a)) as Eb2.
    { entailer!. rewrite arr_field_address by (auto; lia). simpl sizeof. f_equal. lia. }
    rewrite Ea, Eb2. forward.
    { rewrite Znth_map by lia. rewrite Znth_move_src by lia. entailer!.
      pose proof (Byte.unsigned_range_2 (Znth (pos + j) s)); lia. }
    rewrite Znth_map by lia. rewrite Znth_move_src by lia.
    forward.
    rewrite zext_ubyte, upd_Znth_map, move_step by lia.
    forward. forward. forward. forward.
    change (Int.signed (Int.repr 1)) with 1. rewrite sub64_repr.
    Exists (j + 1). unfold IPJ. fold sz pos s.
    replace (sz - j - 1) with (sz - (j + 1)) by lia. rewrite <- !Z.add_assoc.
    entailer!.
  - match goal with H : Int64.repr (sz - j) = Int64.zero |- _ => rename H into Hz end.
    apply (f_equal Int64.signed) in Hz. rewrite Int64.signed_repr in Hz by rep_lia.
    change (Int64.signed Int64.zero) with 0 in Hz.
    assert (j = sz) by lia.
    forward.
    subst j. unfold IPJ. fold sz pos s. rewrite Z.sub_diag. entailer!. }
  { (* memmove *)
    forward. forward. forward. forward. forward.
    forward_call (Tsh, a_base a, bl, pos, sz, Zlength (a_s a), map Vubyte s).
    { rewrite Zlength_map. lia. }
    assert (Em : sublist 0 bl (map Vubyte s) ++ sublist pos (pos + sz) (map Vubyte s) ++
                 sublist (bl + sz) (Zlength (a_s a)) (map Vubyte s) = map Vubyte (move s bl pos sz)).
    { rewrite map_move by lia. unfold move. rewrite Zlength_map, Ks. reflexivity. }
    rewrite Em.
    forward. forward. forward. forward. rewrite add_ptr_vl by auto.
    forward. forward. forward. forward. forward. forward.
    rewrite add_ptr_vl by auto.
    forward. forward.
    unfold IPJ. fold sz pos s. entailer!. }
  unfold IPJ. fold sz pos s. Intros.
  forward.
  unfold IINV. Exists (k_inplace st bl) f (pinit ++ [(lp, bv)]) (field_address tchain (DOT _next) lp) bv.
  unfold k_inplace in KF |- *. cbn [k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done] in KF |- *.
  fold s pos sz in KF |- *.
  rewrite Eo, set_last_snoc in KF |- *. cbn [fst] in KF |- *.
  rewrite olinks_app by auto.
  change (olinks a [(lp, bv)] [(st0, bl + sz)]) with
    [mkol lp bv (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a)) (st0, bl + sz))].
  rewrite oseg_snoc. Exists mid. cbn [o_link o_bufp o_buf].
  unfold set_cln, rb_val, ctx_val, buf_val, set_pos, dbuf.
  cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch
       b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num fst snd].
  rewrite Kq. entailer!.
Qed.
End P.
