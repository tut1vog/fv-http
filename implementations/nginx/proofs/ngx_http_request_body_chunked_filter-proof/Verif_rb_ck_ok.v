(** * ngx_http_request_body_chunked_filter: after a chunk header *)
Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters
  RbDefs RbSpecDiscard RbSpecChunked Verif_rb_ck_defs Verif_rb_ck_take Verif_rb_ck_ip.
Local Open Scope logic.

Section P.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.
Context {Espec : OracleKind}.

Lemma ok_part a i vout st f ps ll bv :
  aok a i -> ini_ok a i -> a_hasin a = true -> okfacts a i st ps bv ->
  semax (Delta_ck ST PASSED) (OKPRE ST PASSED a i vout st f ps ll bv) okstmt (overridePost FF (IRET ST PASSED a i vout)).
Proof.
  intros HA Hini Hh HF. pose proof HA as HA0. unfold OKPRE, okstmt, IRET, Delta_ck, RETck, POSTck.
  abbreviate_semax.
  destruct HA as (Hrq & Hcf & Hrbp & Hch & Hshl & Hbase & Hin & Hpos & Hs0 & Hen & Hlast & Hend & Hen2 & Hr0 & Hr1 & Hc0 & Hc1 & Hw0).
  destruct HF as (KI & Kp & Kq & Ksz & (l & Kl & Hl) & Kb & Ks & Kps & Kb0 & Kb1 & Kouts & Kcln & Kd).
  pose proof Hcf as (Ci & Cl & Cs & Cc & Clchb & Ccmbs).
  unfold rb_val, set_cln, ctx_val; cbn [rb_rest rb_recv rb_free rb_busy rb_ch q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc].
  unfold CFG. Intros. unfold vl.
  forward. forward. forward.
  { entailer!. change (@Znth val Vundef) with (@Znth val Inhabitant_val). rewrite Cc. auto. }
  change (@Znth val Vundef) with (@Znth val Inhabitant_val). rewrite Cc.
  assert (Hcl : 0 <= k_cln st <= MAXOFF - 1048576) by lia.
  assert (HMX : MAXOFF = 9223372036854775807) by reflexivity.
  forward.
  forward_if (temp _t'3 (bool2val (andb (negb (c_cmbs (a_c a) =? 0)) (c_cmbs (a_c a) - k_cln st <? k_sz st)))).
  { forward. forward. forward. forward. forward.
    entailer!. unfold Int64.cmp. rewrite lt_bool by rep_lia.
    match goal with Hn : c_cmbs _ <> 0 |- _ => rewrite (proj2 (Z.eqb_neq _ _) Hn) end. reflexivity. }
  { forward. entailer!. match goal with Hn : Int64.repr (c_cmbs _) = _ |- _ => zero64 Hn; rewrite Hn end. reflexivity. }
  forward_if.
  { forward. forward.
    assert (E : kfinal (a_cmbs a) (i_start a i (k_ev (with_or st []))) = K413 (with_or st [])).
    { cbn [k_ev with_or]. rewrite <- (app_nil_r (k_ev st)), KI. unfold kfinal_ok, k_ok, a_cmbs.
      cbn [k_cln k_sz with_or]. rewrite H. reflexivity. }
    Exists NGX_HTTP_REQUEST_ENTITY_TOO_LARGE (k_cln st) 1 (i_rest0 i) (rb_recv (a_x a)) (i_ch i)
      (Some (cst_code (k_q st), k_sz st, k_len st)) (k_pos st) (Some (k_s st))
      (a_h a ++ i_ev0 i ++ map EAlloc (k_ev st)) f (rb_busy (a_x a)).
    rewrite Hh. unfold inrep, ctxrep, set_lc, set_cln, rb_val, ctx_val, CFG.
    cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch].
    entailer!.
    { rewrite <- Hh.
      apply (cpost_ini a i _ _ _ _ _ _ _ _ (k_ev (with_or st [])) None); auto.
      apply (kpost_early a i (with_or st [])); auto. left. auto. }
    sep_apply (oseg_cell (olinks a ps (k_outs st)) vout ll nullval). cancel. }
  assert (Hsz : 0 < k_sz st <= MAXOFF) by exact Ksz.
  destruct (k_b st) as [bl|] eqn:Eb.
  - (* a data buffer of this input buffer before *)
    destruct (Kb1 bl eq_refl) as (pinit & lp & oinit & st0 & Eps & Eouts).
    assert (Epl : Zlength pinit = Zlength oinit).
    { rewrite Eps, Eouts, !Zlength_app in Kps. rewrite !Zlength_cons, !Zlength_nil in Kps. lia. }
    rewrite Eps, Eouts, olinks_app by auto.
    change (olinks a [(lp, bv)] [(st0, bl)]) with
      [mkol lp bv (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a)) (st0, bl))].
    rewrite oseg_snoc. Intros mid. cbn [o_link o_bufp o_buf] in *. subst ll.
    forward_if (temp _t'6 (bool2val (k_sz st <=? 128))).
    { forward. forward. forward. entailer!. unfold Int64.cmp. rewrite lt_bool by rep_lia.
      rewrite Z.ltb_antisym, negb_involutive. reflexivity. }
    { match goal with H0 : bv = nullval |- _ => rename H0 into Hbn end.
      assert_PROP (isptr bv) by entailer!. subst bv. contradiction. }
    unfold buf_val, set_pos; cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
    rewrite Hlast.
    forward_if (temp _t'7 (bool2val (andb (k_sz st <=? 128) (k_sz st <=? Zlength (a_s a) - k_pos st)))).
    { forward. forward. forward. forward. forward. forward. forward.
      { entailer!. apply prop_right. apply sameblock_offval; auto. }
      rewrite eval_sub_offval by auto. entailer!.
      rewrite lt_bool by rep_lia. match goal with Hc : (k_sz st <=? 128) = true |- _ => rewrite Hc end.
      simpl andb. destruct (Z.ltb_spec (Zlength (a_s a) - k_pos st) (k_sz st));
        [rewrite (proj2 (Z.leb_gt _ _)) by lia | rewrite (proj2 (Z.leb_le _ _)) by lia]; reflexivity. }
    { forward. entailer!. match goal with Hc : (k_sz st <=? 128) = false |- _ => rewrite Hc end. reflexivity. }
    forward_if.
    { unfold POSTCONDITION, abbreviate in *. subst Delta Delta_specs.
      match goal with |- semax ?D ?P ?c ?R =>
        change c with (Ssequence ipstmt takestmt);
        change R with (overridePost FF (IRET ST PASSED a i vout));
        change D with (Delta_ck ST PASSED) end.
      apply semax_seq with (Q := FF); [|apply semax_ff].
      rewrite overridePost_overridePost.
      match goal with Hc : andb (k_sz st <=? 128) _ = true |- _ => rename Hc into Hip end.
      eapply semax_pre; [|apply (ip_part ST PASSED a i vout st f pinit oinit lp bv mid st0 bl); auto].
      2:{ split; [|split; [|split; [exact Eb|]]].
          - intro o. rewrite KI. apply kfinal_ok_ip; auto. rewrite Ks. exact Hip.
          - unfold okcommon. rewrite <- Eps. split; [lia|]. split; [auto|]. split; [lia|]. split; [exists l; auto|]. split; [exact Kb|]. repeat split; auto; lia.
          - apply andb_prop in Hip as [Hip1 Hip2]. apply Z.leb_le in Hip1, Hip2. lia. }
      { unfold IPPRE, CFG, buf_val, set_pos, set_cln, rb_val, ctx_val.
        cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch].
        rewrite Hlast. entailer!. }
      }
    unfold POSTCONDITION, abbreviate in *. subst Delta Delta_specs.
    match goal with |- semax ?D ?P ?c ?R =>
      change c with takestmt; change R with (overridePost FF (IRET ST PASSED a i vout));
      change D with (Delta_ck ST PASSED) end.
    match goal with Hc : andb (k_sz st <=? 128) _ = false |- _ => rename Hc into Hnip end.
    eapply semax_pre; [|apply (take_part ST PASSED a i vout st f ps (field_address tchain (DOT _next) lp)); auto].
    2:{ split.
        - intro o. rewrite KI. apply kfinal_ok_take; auto. right. rewrite Ks. exact Hnip.
        - unfold okcommon. split; [lia|]. split; [auto|]. split; [lia|]. split; [exists l; auto|].
          split; [exact Kb|]. repeat split; auto; lia. }
    unfold TAKEPRE, CFG, set_cln, rb_val, ctx_val. rewrite Eps, Eouts, olinks_app by auto.
    change (olinks a [(lp, bv)] [(st0, bl)]) with
      [mkol lp bv (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a)) (st0, bl))].
    rewrite oseg_snoc. Exists mid. cbn [o_link o_bufp o_buf]. unfold buf_val, set_pos.
    cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch].
    rewrite Hlast. entailer!.
  - (* no data buffer of this input buffer yet *)
    specialize (Kb0 eq_refl). subst bv.
    forward_if (temp _t'6 (Vint Int.zero)).
    { match goal with Hn : isptr (Vlong _) |- _ => destruct Hn end. }
    { forward. entailer!. }
    forward_if (temp _t'7 (Vint Int.zero)).
    { match goal with Hn : 0 <> 0 |- _ => contradiction Hn; reflexivity end. }
    { forward. entailer!. }
    forward_if.
    { match goal with Hn : 0 <> 0 |- _ => contradiction Hn; reflexivity end. }
    unfold POSTCONDITION, abbreviate in *. subst Delta Delta_specs.
    match goal with |- semax ?D ?P ?c ?R =>
      change c with takestmt; change R with (overridePost FF (IRET ST PASSED a i vout));
      change D with (Delta_ck ST PASSED) end.
    eapply semax_pre; [|apply (take_part ST PASSED a i vout st f ps ll); auto].
    2:{ split.
        - intro o. rewrite KI. apply kfinal_ok_take; auto.
        - unfold okcommon. split; [lia|]. split; [auto|]. split; [lia|]. split; [exists l; auto|].
          split; [exact Kb|]. repeat split; auto; lia. }
    unfold TAKEPRE, CFG, set_cln, rb_val, ctx_val.
    cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch].
    entailer!.
Unshelve. all: exact 0.
Qed.
End P.
