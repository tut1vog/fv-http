(** * VST proof: ngx_http_request_body_length_filter (nginx-1.31.10), the
    loop body after a successful allocation: the output buffer is filled
    from input link [j], [cl->buf->pos] and [rb->rest] move, and the link
    is appended to the output chain. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel ngx_http_request_body_filters RbDefs RbChainLib RbSpecLength Verif_rb_length_defs.
Local Open Scope logic.

Section V.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

Lemma len_tail_ok {Espec : OracleKind} (gv : globals) (r : val) (shl shm : share) (L : list ib)
    (rv : rq) (rbv : rbs) (fp : val) (h : list ev) (g : gname) (v_out : val)
    (j rj : Z) (f2 : val) (O : list olink) (ll tl bp : val) :
  readable_share shl -> rq_ok rv -> isptr (q_rb rv) ->
  Int64.min_signed <= rb_recv rbv <= Int64.max_signed -> Forall ib_ok L ->
  0 <= j <= Zlength (lplanr rv rbv L gv) -> j < Zlength L -> j < Zlength (lplanr rv rbv L gv) ->
  Znth j (lplanr rv rbv L gv) = ostep (Znth j L) rj (vi (q_nb rv)) (gv _ngx_http_rb_tag) ->
  0 <= rj <= Int64.max_signed -> rj <> 0 ->
  map o_buf O = linit (rb_rest rbv) (q_cln rv) ++ map pbuf (sublist 0 j (lplanr rv rbv L gv)) ->
  tl <> nullval ->
  semax (func_tycontext f_ngx_http_request_body_length_filter Vprog (Gprog ST PASSED) nil)
    (PROP ()
     LOCAL (temp _tl tl; temp _rb (q_rb rv); temp _r r; temp _cl (i_link (Znth j L));
            lvar _out (tptr tchain) v_out; temp _ll ll; gvars gv)
     SEP (data_at_ Tsh tbuf bp;
          data_at Tsh (tptr tchain) f2 (field_address trb (DOT _free) (q_rb rv));
          ST f2 (rb_busy rbv);
          ghost_var gsh1 ((h ++ repeat (EAlloc true) (Z.to_nat (Zlength O))) ++ [EAlloc true]) g;
          field_at Tsh tchain (DOT _buf) bp tl;
          data_at Tsh (tptr tchain) nullval (field_address tchain (DOT _next) tl);
          rq_at rv r;
          data_at Tsh (tptr tchain) (rb_busy rbv) (field_address trb (DOT _busy) (q_rb rv));
          rb_others rj (rb_recv rbv) (rb_ch rbv) (q_rb rv);
          ilseg shl (sublist 0 j L) (i_link (Znth j L));
          data_at shl tchain (i_buf (Znth j L), inext (sublist (j + 1) (Zlength L) L)) (i_link (Znth j L));
          ilseg shl (sublist (j + 1) (Zlength L) L) nullval;
          ibufs (combine (sublist 0 j L) (sublist 0 j (map ppos (lplanr rv rbv L gv))));
          data_at Tsh tbuf (buf_val (ib_cbuf (Znth j L) (i_pos (Znth j L)))) (i_buf (Znth j L));
          ibufs (ipos0 (sublist (j + 1) (Zlength L) L));
          mems shm (imem L); oseg O v_out ll; data_at Tsh (tptr tchain) nullval ll;
          data_at Ers (tptr tfilter) fp (gv _ngx_http_top_request_body_filter);
          func_ptr' (filter_pt_spec ST PASSED) fp))
    len_tail
    (normal_ret_assert
(EX j : Z, EX f : val, EX O : list olink, EX ll : val,
      PROP (0 <= j < Zlength (lplanr rv rbv L gv); j < Zlength L;
            map o_buf O = linit (rb_rest rbv) (q_cln rv) ++ map pbuf (sublist 0 (j + 1) (lplanr rv rbv L gv));
            0 <= plast (sublist 0 (j + 1) (lplanr rv rbv L gv)) (lrest1v rv rbv) <= Int64.max_signed)
      LOCAL (temp _rb (q_rb rv); temp _r r; temp _cl (i_link (Znth j L));
             lvar _out (tptr tchain) v_out; temp _ll ll; gvars gv)
      SEP (rq_at rv r;
           data_at Tsh trb (rbat rbv (plast (sublist 0 (j + 1) (lplanr rv rbv L gv)) (lrest1v rv rbv)) f) (q_rb rv);
           ST f (rb_busy rbv);
           ilseg shl (sublist 0 j L) (i_link (Znth j L));
           data_at shl tchain (i_buf (Znth j L), inext (sublist (j + 1) (Zlength L) L)) (i_link (Znth j L));
           ilseg shl (sublist (j + 1) (Zlength L) L) nullval;
           ibufs (combine (sublist 0 (j + 1) L) (sublist 0 (j + 1) (map ppos (lplanr rv rbv L gv))) ++
                  ipos0 (sublist (j + 1) (Zlength L) L));
           mems shm (imem L); oseg O v_out ll; data_at Tsh (tptr tchain) nullval ll;
           data_at Ers (tptr tfilter) fp (gv _ngx_http_top_request_body_filter);
           func_ptr' (filter_pt_spec ST PASSED) fp;
           ghost_var gsh1 (h ++ repeat (EAlloc true) (Z.to_nat (Zlength O))) g))%assert).
Proof.
  intros SH Hrq Hrbn Hrecv HL HO Hlt HjP HZ Hr3 Erj Hrj Htl.
  destruct Hrq as (Hcln & Hchk & Hnb & Hlc & Hrbp & Hpool).
  unfold len_tail, abbreviate. Intros.
  freeze FR := (ilseg shl (sublist 0 j L) _) (ilseg shl (sublist (j + 1) (Zlength L) L) _)
    (ibufs (combine _ _)) (ibufs (ipos0 _)) (mems _ _) (oseg _ _ _) (data_at Ers _ _ _)
    (func_ptr' _ _).
  forward.
      forward_call bp.
      forward. forward.
      pose proof (proj1 (Forall_Znth _ _) HL j ltac:(lia)) as (Hb & Hp & He & Hm).
      set (x := Znth j L) in *.
      destruct (i_base x) as [| | | | |bb bo] eqn:Ebase; try contradiction.
      unfold ib_cbuf, buf_val. rewrite Ebase. simpl offset_val.
      cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
      unfold zbuf. cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
      forward. forward. forward. forward. forward. forward. forward. forward. forward. forward.
      forward. forward. forward. forward. forward. forward. forward. forward. forward.
      { entailer!. unfold is_true, sameblock; destruct (peq bb bb); [reflexivity|congruence]. }
      rewrite sub_offsets. deadvars!.
      unfold rb_others. Intros. forward.
      forward_if (PROP ()
        LOCAL (temp _b bp; temp _tl tl; temp _rb (q_rb rv); temp _r r; temp _cl (i_link x);
               lvar _out (tptr tchain) v_out; temp _ll ll; gvars gv)
        SEP (data_at Tsh tbuf (buf_val (pbuf (Znth j (lplanr rv rbv L gv)))) bp;
             data_at Tsh tbuf (buf_val (ib_cbuf x (ppos (Znth j (lplanr rv rbv L gv))))) (i_buf x);
             field_at Tsh trb (DOT _rest) (vl (prest (Znth j (lplanr rv rbv L gv)))) (q_rb rv);
             data_at Tsh (tptr tchain) f2 (field_address trb (DOT _free) (q_rb rv));
             ST f2 (rb_busy rbv);
             ghost_var gsh1 ((h ++ repeat (EAlloc true) (Z.to_nat (Zlength O))) ++ [EAlloc true]) g;
             field_at Tsh tchain (DOT _buf) bp tl;
             data_at Tsh (tptr tchain) nullval (field_address tchain (DOT _next) tl);
             rq_at rv r;
             data_at Tsh (tptr tchain) (rb_busy rbv) (field_address trb (DOT _busy) (q_rb rv));
             field_at Tsh trb (DOT _received) (vl (rb_recv rbv)) (q_rb rv);
             field_at Tsh trb (DOT _chunked) (rb_ch rbv) (q_rb rv);
             data_at shl tchain (i_buf x, inext (sublist (j + 1) (Zlength L) L)) (i_link x);
             data_at Tsh (tptr tchain) nullval ll; FRZL FR)).
      * (* the whole buffer is body *)
        forward. forward. forward. forward. forward. forward.
        match goal with H : Int64.lt _ _ = true |- _ => rename H into Hc end.
        rewrite int64_lt_repr in Hc by (rep_lia). apply Z.ltb_lt in Hc.
        rewrite HZ. unfold ostep. cbv zeta.
        match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b); [|lia] end.
        unfold pbuf, ppos, prest, obuf, ib_cbuf, buf_val. cbn [fst snd b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
        rewrite Ebase. simpl offset_val. rewrite sub64_repr. unfold vl, vi. entailer!.
      * (* the body ends in this buffer *)
        forward. forward. forward. forward. forward. forward. forward. forward. forward. forward.
        match goal with H : Int64.lt _ _ = false |- _ => rename H into Hc end.
        rewrite int64_lt_repr in Hc by (rep_lia). apply Z.ltb_ge in Hc.
        rewrite HZ. unfold ostep. cbv zeta.
        match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b); [lia|] end.
        unfold pbuf, ppos, prest, obuf, ib_cbuf, buf_val. cbn [fst snd b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
        rewrite Ebase. simpl offset_val. rewrite ptrofs_add_long. unfold vl, vi. entailer!.
      * Intros. forward. forward. thaw FR.
        assert (Hsz : 0 <= Zlength (i_s x) - i_pos x) by lia.
        assert (Hrj0 : 0 < rj) by (lia).
        pose proof (ostep_rest (vi (q_nb rv)) (gv _ngx_http_rb_tag) x rj Hrj0 Hsz) as Hpr.
        assert (Hpr' : 0 <= prest (Znth j (lplanr rv rbv L gv)) <= rj) by (rewrite HZ; exact Hpr).
        clear Hpr.
        Exists j f2 (O ++ [mkol tl bp (pbuf (Znth j (lplanr rv rbv L gv)))]) (field_address tchain (DOT _next) tl).
        unfold rbat, rb_val. cbn [rb_rest rb_recv rb_free rb_busy rb_ch].
        rewrite (plast_snoc _ j) by lia. rewrite rb_split. unfold rb_others.
        rewrite (ibufs_step L _ j) by (rewrite ?Zlength_map; lia).
        rewrite Znth_map by lia.
        rewrite Zlength_app, Zlength_cons, Zlength_nil, <- hist_snoc by (apply Zlength_nonneg).
        sep_apply (oseg_app1 O (mkol tl bp (pbuf (Znth j (lplanr rv rbv L gv)))) v_out ll).
        cbn [o_link o_bufp o_buf].
        entailer!.
        { rewrite map_app, Hrj, (sublist_split 0 j (j + 1)) by lia. rewrite sublist_len_1 by lia.
          rewrite map_app, app_assoc. reflexivity. }
        apply derives_refl.
Qed.

End V.
