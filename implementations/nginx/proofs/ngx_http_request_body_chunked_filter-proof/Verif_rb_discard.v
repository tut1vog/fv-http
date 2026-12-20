(** * VST proof: ngx_http_discard_request_body_filter (nginx-1.31.10). *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel ngx_http_request_body_filters RbDefs RbSpecDiscard.
Local Open Scope logic.

Definition Gprog : funspecs := [parse_chunked_spec; pcalloc_spec].

Lemma body_discard :
  semax_body Vprog Gprog f_ngx_http_discard_request_body_filter discard_spec.
Proof.
  start_function.
  destruct H as (Hcln & Hchk & Hnb & Hlc & Hrbp & Hpool).
  Intros. forward.
  forward_if (EX pos' : Z, EX cln' : Z, EX rbp' : val,
    EX o' : option (rbs * (Z * Z * val)), EX lk : option val, EX h' : list ev,
    PROP (dpost (q_chk rv) (q_cln rv) s pos (q_rb rv) o (c_lchb c) h NGX_OK pos' cln' rbp' o' lk h')
    LOCAL ()
    SEP (rq_at (set_rb (set_cln rv cln') rbp') r;
         data_at shb tbuf (buf_val (set_pos cb (offset_val pos' buf))) b;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf;
         rbrep rbp' o'; leakrep lk; CFG gv rv c; ghost_var gsh1 h' g)).
  - (* chunked *)
    assert (Hc1 : q_chk rv <> 0).
    { intro E. rewrite E in H. contradiction. }
    specialize (H7 Hc1). clear H6.
    forward.
    forward_if (EX rbp1 : val, EX x : rbs, EX q0 : cst, EX sz0 : Z, EX len0 : val, EX h1 : list ev,
      PROP (cwf q0 sz0; rbp1 <> nullval;
            (o = None /\ h1 = h ++ [EAlloc true; EAlloc true] /\
             x = mkrb 0 0 nullval nullval (rb_ch x) /\ q0 = CStart /\ sz0 = 0 /\ len0 = vl 0) \/
            (o = Some (x, (cst_code q0, sz0, len0)) /\ rbp1 = q_rb rv /\ h1 = h))
      LOCAL (temp _rb rbp1; gvars gv; temp _r r; temp _b b)
      SEP (rq_at (set_rb rv rbp1) r; data_at shb tbuf (buf_val cb) b;
           data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf;
           data_at Tsh trb (rb_val x) rbp1; data_at Tsh tctx (ctx_val (cst_code q0) sz0 len0) (rb_ch x);
           CFG gv rv c; ghost_var gsh1 h1 g)).
    { destruct H7 as [[Hn ->]|(x & st & sz & len & -> & Hn & _)]; unfold rbrep.
      - rewrite Hn. entailer!.
      - apply denote_tc_test_eq_split; [|auto with valid_pointer]. entailer!. }
    + (* allocate *)
      destruct H7 as [[Hn ->]|(x & st & sz & len & -> & Hn & _)]; [|congruence].
      simpl rbrep. forward.
      forward_call (q_pool rv, true, h, g).
      Intros p.
      forward.
      forward_if.
      { destruct (eq_dec p nullval); [subst; entailer!|].
        unfold pc_zero. apply denote_tc_test_eq_split; [|auto with valid_pointer]. entailer!. }
      { (* NULL *)
        forward. Exists NGX_HTTP_INTERNAL_SERVER_ERROR pos (q_cln rv) (q_rb rv)
          (@None (rbs * (Z * Z * val))) (@None val) (h ++ [EAlloc false]).
        rewrite set_rb_cln_same, set_pos_same by auto. unfold alloc_ev.
        rewrite if_true by auto. unfold dpost, rbrep, leakrep.
        rewrite (proj2 (Z.eqb_neq _ _) Hc1). entailer!. left; repeat split; auto. }
      rewrite if_false by auto. unfold pc_zero, alloc_ev; rewrite if_false by auto.
      forward. forward_call (q_pool rv, false, h ++ [EAlloc true], g). Intros chp.
      unfold rb_val. forward. forward.
      forward_if.
      { destruct (eq_dec chp nullval); [subst; entailer!|].
        unfold pc_zero. apply denote_tc_test_eq_split; [|auto with valid_pointer]. entailer!. }
      { (* NULL *)
        forward. Exists NGX_HTTP_INTERNAL_SERVER_ERROR pos (q_cln rv) (q_rb rv)
          (@None (rbs * (Z * Z * val))) (Some p) (h ++ [EAlloc true; EAlloc false]).
        rewrite set_rb_cln_same, set_pos_same by auto. unfold alloc_ev.
        rewrite if_true by auto. rewrite <- app_assoc. simpl app. unfold dpost, rbrep, leakrep.
        rewrite (proj2 (Z.eqb_neq _ _) Hc1). entailer!.
        right; left; repeat split; eauto. }
      rewrite if_false by auto. unfold pc_zero, alloc_ev; rewrite if_false by auto.
      forward.
      Exists p (mkrb 0 0 nullval nullval chp) CStart 0 (vl 0) (h ++ [EAlloc true; EAlloc true]).
      rewrite <- app_assoc. unfold set_rb, rb_val, ctx_val. simpl app. entailer!.
      split; [apply cwf_start|left; repeat split; auto].
    + destruct H7 as [[Hn _]|(x & st & sz & len & -> & Hn & Hw & Hst)].
      { rewrite Hn in *. contradiction. }
      simpl rbrep. forward. Exists (q_rb rv) x (cst_of st) sz len h.
      rewrite set_rb_same. unfold ctx_val. rewrite <- Hst. entailer!.
    + Intros rbp1 x q0 sz0 len0 h1.
      assert_PROP (isptr buf) by entailer!.
      destruct buf as [| | | | |bb bo]; try contradiction.
      forward_loop (EX pos1 : Z, EX q1 : cst, EX sz1 : Z, EX len1 : val,
        PROP (pos <= pos1 <= Zlength s; cwf q1 sz1;
              dfinal s pos1 q1 sz1 len1 = dfinal s pos q0 sz0 len0)
        LOCAL (temp _rb rbp1; gvars gv; temp _r r; temp _b b)
        SEP (rq_at (set_rb rv rbp1) r;
             data_at shb tbuf (buf_val (set_pos cb (offset_val pos1 (Vptr bb bo)))) b;
             data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) (Vptr bb bo);
             data_at Tsh trb (rb_val x) rbp1;
             data_at Tsh tctx (ctx_val (cst_code q1) sz1 len1) (rb_ch x);
             CFG gv rv c; ghost_var gsh1 h1 g))
      break: (EX pos' : Z, EX cln' : Z, EX o' : option (rbs * (Z * Z * val)),
        PROP (dchunk s pos x q0 sz0 len0 (q_cln rv) (c_lchb c) NGX_OK pos' cln' o')
        LOCAL (temp _rb rbp1; gvars gv; temp _r r; temp _b b)
        SEP (rq_at (set_rb (set_cln rv cln') rbp1) r;
             data_at shb tbuf (buf_val (set_pos cb (offset_val pos' (Vptr bb bo)))) b;
             data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) (Vptr bb bo);
             rbrep rbp1 o'; CFG gv rv c; ghost_var gsh1 h1 g)).
      { Exists pos q0 sz0 len0. rewrite set_pos_same by auto. entailer!. }
      { Intros pos1 q1 sz1 len1.
        rename H11 into Hp1, H12 into Hw1, H13 into Hd1.
        unfold rb_val, ctx_val. forward. forward.
        forward_call (shb, Tsh, shs, r, b, rb_ch x, Vptr bb bo, s, pos1, 0, q1, sz1, len1,
                      set_pos cb (offset_val pos1 (Vptr bb bo))).
        { destruct Hw1 as [Hs _]. repeat split; auto; rep_lia. }
        rewrite res_of_pc, opt_pos_eq, opt_l_state, opt_l_len.
        pose proof (pc_facts s pos1 q1 sz1 ltac:(lia) Hw1) as (F1 & F2 & F3 & FOK & FAG & FDN).
        pose proof (dfinal_eq s pos1 q1 sz1 len1 ltac:(lia) Hw1) as [Edf _].
        rewrite Hd1 in Edf.
        set (R := pc s pos1 q1 sz1) in *.
        forward.
        rewrite set_pos_set_pos. unfold buf_val, set_pos. cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
        rewrite H5. simpl offset_val.
        destruct F3 as [Eok|[Eag|[Edn|Eer]]].
        - (* NGX_OK *)
          destruct (FOK Eok) as (O1 & O2 & O3 & O4 & l & Ol & Hl).
          rewrite Eok in *. unfold NGX_OK in *.
          forward_if.
          2:{ exfalso. congruence. }
          rewrite (ost_code_ost R q1 CData O3), O2.
          forward. forward. forward.
          { entailer!. unfold is_true, sameblock; destruct (peq bb bb); [reflexivity|congruence]. }
          rewrite sub_offsets.
          forward. forward.
          forward_if (PROP () LOCAL (temp _rb rbp1; gvars gv; temp _r r; temp _b b)
            SEP (data_at Tsh tctx (vl (cst_code CData),
                   (vl (if Zlength s - opos R pos1 >? r_size R then 0
                        else r_size R - (Zlength s - opos R pos1)), olen R len1)) (rb_ch x);
                 data_at shb tbuf
                   (offset_val (if Zlength s - opos R pos1 >? r_size R then opos R pos1 + r_size R else Zlength s) (Vptr bb bo), (Vptr bb (Ptrofs.add bo (Ptrofs.repr (Zlength s))), ((b_fp cb), ((b_fl cb), (b_start cb, (b_end cb, (b_tag cb, ((b_file cb), ((b_shadow cb), (b_temp cb, ((b_mem cb), ((b_mmap cb), ((b_rec cb), ((b_infile cb), (b_flush cb, ((b_sync cb), (b_lb cb, ((b_lic cb), ((b_ls cb), ((b_tf cb), (b_num cb))))))))))))))))))))) b;
                 data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) (Vptr bb bo);
                 rq_at (set_rb rv rbp1) r;
                 data_at Tsh trb (vl (rb_rest x), (vl (rb_recv x), (rb_free x, (rb_busy x, rb_ch x)))) rbp1;
                 CFG gv rv c; ghost_var gsh1 h1 g)).
          + forward. forward. forward. forward. forward. forward.
            match goal with H : Int64.lt _ _ = true |- _ => rename H into Hlt end.
            rewrite int64_lt_repr in Hlt by (unfold MAXOFF in *; rep_lia). apply Z.ltb_lt in Hlt.
            rewrite (proj2 (Z.gtb_lt _ _) Hlt), ptrofs_add_long. unfold vl. entailer!.
          + forward. forward. forward. forward. forward. forward.
            match goal with H : Int64.lt _ _ = false |- _ => rename H into Hlt end.
            rewrite int64_lt_repr in Hlt by (unfold MAXOFF in *; rep_lia). apply Z.ltb_ge in Hlt.
            rewrite Z.gtb_ltb, (proj2 (Z.ltb_ge _ _) Hlt), sub64_repr. unfold vl. entailer!.
          + forward.
            Exists (if Zlength s - opos R pos1 >? r_size R then opos R pos1 + r_size R else Zlength s)
                   CData (if Zlength s - opos R pos1 >? r_size R then 0
                          else r_size R - (Zlength s - opos R pos1)) (olen R len1).
            unfold rb_val, ctx_val, buf_val, set_pos.
            cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num]. rewrite H5. simpl offset_val.
            entailer!.
            split; [destruct (Z.gtb_spec (Zlength s - opos R pos1) (r_size R)); lia|].
            split; [apply cwf_data_taken; destruct (Z.gtb_spec (Zlength s - opos R pos1) (r_size R));
                    unfold MAXOFF in *; lia|].
            rewrite Edf. cbv zeta. rewrite O2, Eok. simpl Z.eqb. cbv iota.
            destruct (Zlength s - opos R pos1 >? r_size R); reflexivity.
        - (* NGX_AGAIN *)
          destruct (FAG Eag) as (A1 & A2 & (cq & Ac) & l & Al & Hl).
          rewrite Eag in *. unfold NGX_AGAIN in *.
          rewrite (ost_code_ost R q1 cq Ac). unfold olen. rewrite Al.
          forward_if; [exfalso; int64_neq|].
          forward_if; [exfalso; int64_neq|].
          forward_if; [|exfalso; int64_neq].
          unfold CFG. destruct H0 as (Ci & Ci2 & Cs & Cl & Clchb & Ccmbs).
          unfold set_rb. cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc].
          Intros. forward. unfold vl. forward. forward.
          { entailer!. change (@Znth val Vundef) with (@Znth val Inhabitant_val). rewrite Cs. auto. }
          change (@Znth val Vundef) with (@Znth val Inhabitant_val). rewrite Cs. forward. forward. forward.
          forward_if (PROP () LOCAL (temp _t'4 (vl (Z.max l (c_lchb c))); temp _rb rbp1; gvars gv;
                                     temp _r r; temp _b b)
            SEP (data_at Tsh tctx (vl (cst_code (ost R q1)), (vl (r_size R), vl l)) (rb_ch x);
                 data_at shb tbuf
                   (offset_val (opos R pos1) (Vptr bb bo), (Vptr bb (Ptrofs.add bo (Ptrofs.repr (Zlength s))), ((b_fp cb), ((b_fl cb), (b_start cb, (b_end cb, (b_tag cb, ((b_file cb), ((b_shadow cb), (b_temp cb, ((b_mem cb), ((b_mmap cb), ((b_rec cb), ((b_infile cb), (b_flush cb, ((b_sync cb), (b_lb cb, ((b_lic cb), ((b_ls cb), ((b_tf cb), (b_num cb))))))))))))))))))))) b;
                 data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) (Vptr bb bo);
                 field_at Tsh treq (DOT _srv_conf) (q_srv rv) r;
                 field_at Tsh treq (DOT _loc_conf) (q_loc rv) r;
                 field_at Tsh treq (DOT _pool) (q_pool rv) r;
                 field_at Tsh treq (DOT _headers_in DOT _content_length_n) (vl (q_cln rv)) r;
                 field_at Tsh treq (DOT _headers_in DOT _chunked) (vi (q_chk rv)) r;
                 field_at Tsh treq (DOT _request_body) (rbp1) r;
                 field_at Tsh treq (DOT _request_body_no_buffering) (vi (q_nb rv)) r;
                 field_at Tsh treq (DOT _lingering_close) (vi (q_lc rv)) r;
                 data_at Tsh trb (vl (rb_rest x), (vl (rb_recv x), (rb_free x, (rb_busy x, rb_ch x)))) rbp1;
                 data_at Ers tmod (vl (c_idx c)) (gv _ngx_http_core_module);
                 data_at Ers (tarray (tptr tvoid) (Zlength (c_srv c))) (c_srv c) (q_srv rv);
                 data_at Ers (tarray (tptr tvoid) (Zlength (c_loc c))) (c_loc c) (q_loc rv);
                 field_at Ers tscf (DOT _large_client_header_buffers) (c_num c, vl (c_lchb c)) (c_cscf c);
                 data_at Ers tlcf (vl (c_cmbs c)) (c_clcf c);
                 ghost_var gsh1 h1 g)).
          + forward. forward.
            match goal with H : Int64.lt _ _ = true |- _ => rename H into Hlt end.
            rewrite int64_lt_repr in Hlt by (unfold MAXOFF in *; rep_lia). apply Z.ltb_lt in Hlt.
            rewrite Z.max_r by lia. unfold vl. entailer!.
          + forward. forward. forward.
            match goal with H : Int64.lt _ _ = false |- _ => rename H into Hlt end.
            rewrite int64_lt_repr in Hlt by (unfold MAXOFF in *; rep_lia). apply Z.ltb_ge in Hlt.
            rewrite Z.max_l by lia. unfold vl. entailer!.
          + forward. forward.
            Exists (opos R pos1) (Z.max l (c_lchb c)) (Some (x, (cst_code (ost R q1), r_size R, vl l))).
            unfold CFG, rbrep, set_rb, set_cln, buf_val, set_pos, rb_val, ctx_val.
            cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc].
            rewrite H5. simpl offset_val. entailer!.
            unfold dchunk. rewrite Edf. cbv zeta. rewrite Eag. simpl Z.eqb. cbv iota.
            unfold olen. rewrite Al. repeat split; eauto.
        - (* NGX_DONE *)
          rewrite Edn in *. unfold NGX_DONE in *.
          forward_if; [exfalso; int64_neq|].
          forward_if; [|exfalso; int64_neq].
          unfold set_rb. cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc].
          forward. forward.
          Exists (opos R pos1) 0 (Some (x, (0, r_size R, olen R len1))).
          unfold ost_code. rewrite (FDN eq_refl).
          unfold rbrep, set_rb, set_cln, buf_val, set_pos, rb_val, ctx_val.
          cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc].
          rewrite H5. simpl offset_val. unfold vl. entailer!.
          unfold dchunk. rewrite Edf. cbv zeta. rewrite Edn. simpl Z.eqb. cbv iota.
          repeat split; eauto.
        - (* invalid *)
          rewrite Eer in *. unfold NGX_ERROR in *.
          forward_if; [exfalso; int64_neq|].
          forward_if; [exfalso; int64_neq|].
          forward_if; [exfalso; int64_neq|].
          forward.
          Exists NGX_HTTP_BAD_REQUEST (opos R pos1) (q_cln rv) rbp1
                 (Some (x, (ost_code R q1, r_size R, olen R len1))) (@None val) h1.
          rewrite set_cln_same.
          unfold rbrep, leakrep, buf_val, set_pos, rb_val, ctx_val.
          cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
          rewrite H5. simpl offset_val. entailer!.
          eapply dpost_chunk; eauto.
          unfold dchunk. rewrite Edf. cbv zeta. rewrite Eer. simpl Z.eqb. cbv iota.
          repeat split; eauto. }
      Intros pos' cln' o'.
      Exists pos' cln' rbp1 o' (@None val) h1.
      unfold leakrep. entailer!.
      eapply dpost_chunk; eauto.
  - (* Content-Length *)
    assert (Hc0 : q_chk rv = 0).
    { apply repr_inj_unsigned; [rep_lia|rep_lia|exact H]. }
    destruct (H6 Hc0) as [Hcl Ho]; subst o.
    unfold buf_val, rbrep. rewrite H4, H5. assert_PROP (isptr buf) by entailer!. destruct buf as [| | | | |bb bo]; try contradiction. forward. forward. forward.
    { entailer!. unfold is_true, sameblock; destruct (peq bb bb); [reflexivity|congruence]. }
    simpl offset_val. rewrite sub_offsets.
    forward. forward_if.
    + forward. forward. forward. forward.
      match goal with H : Int64.lt _ _ = true |- _ => rename H into Hlt end.
      rewrite int64_lt_repr in Hlt by rep_lia. apply Z.ltb_lt in Hlt.
      Exists (pos + q_cln rv) 0 (q_rb rv) (@None (rbs * (Z * Z * val))) (@None val) h.
      unfold dpost, set_rb, set_cln, buf_val, set_pos, rbrep, leakrep.
      rewrite Hc0, ptrofs_add_long, H5. cbn [b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc offset_val Z.eqb]. unfold vl, vi.
      entailer!.
    + forward. forward. forward. forward.
      match goal with H : Int64.lt _ _ = false |- _ => rename H into Hlt end.
      rewrite int64_lt_repr in Hlt by rep_lia. apply Z.ltb_ge in Hlt.
      Exists (Zlength s) (q_cln rv - (Zlength s - pos)) (q_rb rv) (@None (rbs * (Z * Z * val))) (@None val) h.
      unfold dpost, set_rb, set_cln, buf_val, set_pos, rbrep, leakrep.
      rewrite Hc0, H5. cbn [b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc offset_val Z.eqb]. unfold vl, vi.
      entailer!.
  - Intros pos' cln' rbp' o' lk h'. forward. Exists NGX_OK pos' cln' rbp' o' lk h'. entailer!.
Qed.
