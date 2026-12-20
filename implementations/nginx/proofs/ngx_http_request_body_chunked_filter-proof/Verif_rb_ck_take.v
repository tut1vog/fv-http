(** * ngx_http_request_body_chunked_filter: a new data buffer *)
Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters
  RbDefs RbSpecDiscard RbSpecChunked Verif_rb_ck_defs.
Local Open Scope logic.

Section P.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.
Context {Espec : OracleKind}.

Lemma take_part a i vout st f ps ll :
  aok a i -> ini_ok a i -> a_hasin a = true -> takefacts a i st ps ->
  semax (Delta_ck ST PASSED) (TAKEPRE ST PASSED a i vout st f ps ll) takestmt (overridePost FF (IRET ST PASSED a i vout)).
Proof.
  intros HA Hini Hh HF. unfold TAKEPRE, takestmt, IRET, Delta_ck, RETck, POSTck.
  abbreviate_semax.
  pose proof HA as HA0.
  destruct HA as (Hrq & Hcf & Hrbp & Hch & Hshl & Hbase & Hin & Hpos & Hs0 & Hen & Hlast & Hend & Hen2 & Hr0 & Hr1 & Hc0 & Hc1 & Hw0).
  pose proof HF as [KI (Kp & Kq & Ksz & (l & Kl & Hl) & Kb & Ks & Kps & Kouts & Kcln & Kd)].
  assert (HMX : MAXOFF = 9223372036854775807) by reflexivity.
  unfold rb_val, set_cln, ctx_val; cbn [rb_rest rb_recv rb_free rb_busy rb_ch q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc].
  assert_PROP (field_compatible trb [] (q_rb (a_rv a))) as Hfc by entailer!.
  assert (Hfc' : field_compatible trb (DOT _free) (q_rb (a_rv a))).
  { apply field_compatible_cons. simpl. split; [unfold in_members; simpl; auto 10 | exact Hfc]. }
  rewrite rb_split. unfold rbrest. Intros.
  assert (Hpool : is_pointer_or_null (q_pool (a_rv a))) by apply Hrq.
  forward.
  forward_call (q_pool (a_rv a), field_address trb (DOT _free) (q_rb (a_rv a)), f, rb_busy (a_x a),
                a_h a ++ i_ev0 i ++ map EAlloc (k_ev st), a_g a).
  Intros vret. destruct vret as [[tl bp] f']. cbn [fst snd] in *.
  forward.
  forward_if.
  { destruct (eq_dec tl nullval); [subst; entailer!|].
    apply denote_tc_test_eq_split; [|auto with valid_pointer]. entailer!. }
  { (* allocation failed *)
    subst tl. rewrite if_true by auto. unfold alloc_ev. rewrite if_true by auto.
    forward.
    set (stF := k_fail (with_or st [false]) []).
    assert (E : kfinal (a_cmbs a) (i_start a i (k_ev stF)) = K500 stF) by (apply (KI [false])).
    Exists NGX_HTTP_INTERNAL_SERVER_ERROR (k_cln stF) (q_lc (a_rv a)) (i_rest0 i) (rb_recv (a_x a)) (i_ch i)
      (@None ctx3) (k_pos stF) (Some (k_s stF)) (a_h a ++ i_ev0 i ++ map EAlloc (k_ev stF)) f' (rb_busy (a_x a)).
    unfold inrep, ctxrep, set_lc, set_cln, rb_val, ctx_val. rewrite Hh.
    cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch].
    rewrite rb_split. unfold rbrest.
    Exists (cst_code (k_q st)) (k_sz st) (k_len st). rewrite if_false by (intro E0; rewrite E0 in Hch; destruct Hch).
    subst stF. cbn [k_fail with_or k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done].
    rewrite map_app, !app_assoc. simpl map.
    entailer!.
    { rewrite <- Hh.
      apply (cpost_ini a i _ _ _ _ _ _ _ _ (k_ev st ++ [false]) None); auto.
      2:{ simpl. rewrite map_app, !app_assoc. reflexivity. }
      apply (kpost_early a i (k_fail (with_or st [false]) [])); auto. right. right. split; [apply (KI [false])|]. cbn [k_fail with_or k_done]. rewrite Kd. auto. }
    sep_apply (oseg_cell (olinks a ps (k_outs st)) vout ll nullval). cancel. }
  match goal with Hn : tl <> nullval |- _ => rename Hn into Htl end.
  rewrite if_false by auto. unfold alloc_ev. rewrite if_false by auto. Intros.
  forward.
  forward_call bp.
  unfold buf_val, zbuf, set_pos.
  cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num]. rewrite Hlast, Hend.
  forward. forward. forward. forward. forward. forward. forward. forward. forward. forward.
  forward. forward. forward. forward. forward. forward. forward. forward. forward.
  forward. forward. forward.
  forward.
  { entailer!. apply prop_right. apply sameblock_offval; auto. }
  rewrite sub_offval by auto.
  forward. forward.
  unfold MORE_COMMANDS, abbreviate.
  apply semax_if_seq.
  assert (Hsz : 0 < k_sz st <= MAXOFF) by exact Ksz.
  assert (Hpk : a_pos a <= k_pos st < Zlength (a_s a)) by exact Kp.
  assert_PROP (field_compatible tchain [] tl) as Hfct by entailer!.
  assert (Ell : offset_val (align (next_field cenv_cs 0 (Member_plain _buf (tptr tbuf)))
             (bitalignof cenv_cs (tptr tchain)) / 8) tl = field_address tchain (DOT _next) tl).
  { unfold field_address. rewrite if_true by auto with field_compatible. reflexivity. }
  rewrite Ell. rewrite chain_split. Intros.
  forward_if.
  { forward. forward. forward. forward. forward.
    forward. rewrite add_ptr_vl by auto.
    match goal with Hg : Int64.lt _ _ = true |- _ => rename Hg into Hgt end.
    rewrite lt_bool in Hgt by rep_lia. apply Z.ltb_lt in Hgt.
    forward. forward. forward. forward.
    forward. forward. forward. forward. forward.
    pose proof (take_kfacts a i st ps tl bp ltac:(lia) HF) as KF.
    rewrite k_take_gt in KF by lia.
    forward. unfold IINV. Exists (k_take st []) f' (ps ++ [(tl, bp)]) (field_address tchain (DOT _next) tl) bp.
    rewrite k_take_gt by lia.
    cbn [k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done].
    rewrite olinks_app by lia.
    change (olinks a [(tl, bp)] [(k_pos st, k_pos st + k_sz st)]) with
      [mkol tl bp (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a)) (k_pos st, k_pos st + k_sz st))].
    assert (Eb : buf_val (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a)) (k_pos st, k_pos st + k_sz st)) =
      (offset_val (k_pos st) (a_base a), (offset_val (k_pos st + k_sz st) (a_base a), ((vl 0), ((vl 0), (offset_val (k_pos st) (a_base a), (offset_val (a_en a) (a_base a), (a_gv a _ngx_http_rb_tag, (nullval, (nullval, (Vint (Int.repr 1), ((vi 0), ((vi 0), ((vi 0), ((vi 0), (Vint (Int.repr (q_nb (a_rv a))), ((vi 0), (vi 0, ((vi 0), ((vi 0), ((vi 0), (vi 0)))))))))))))))))))))).
    { rewrite Hend. reflexivity. }
    rewrite <- Eb.
    sep_apply (oseg_push (olinks a ps (k_outs st))
      (mkol tl bp (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a)) (k_pos st, k_pos st + k_sz st))) vout ll).
    cbn [o_link o_bufp o_buf].
    unfold set_cln, rb_val, ctx_val, buf_val, set_pos.
    cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch
         b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
    rewrite rb_split. unfold rbrest. rewrite Hlast, Hend, Kq, map_app, !app_assoc.
    rewrite add64_repr.
    entailer!. }
  { match goal with Hg : Int64.lt _ _ = false |- _ => rename Hg into Hle end.
    rewrite lt_bool in Hle by rep_lia. apply Z.ltb_ge in Hle.
    forward. forward. forward. forward.
    forward. forward. forward. forward. forward. forward. forward. forward. forward. forward.
    pose proof (take_kfacts a i st ps tl bp ltac:(lia) HF) as KF.
    rewrite k_take_le in KF by lia. rewrite Ks in KF.
    unfold IINV. Exists (k_take st []) f' (ps ++ [(tl, bp)]) (field_address tchain (DOT _next) tl) bp.
    rewrite k_take_le by lia. rewrite Ks.
    cbn [k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done].
    rewrite olinks_app by lia.
    change (olinks a [(tl, bp)] [(k_pos st, Zlength (a_s a))]) with
      [mkol tl bp (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a)) (k_pos st, Zlength (a_s a)))].
    assert (Eb : buf_val (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a)) (k_pos st, Zlength (a_s a))) =
      (offset_val (k_pos st) (a_base a), (offset_val (Zlength (a_s a)) (a_base a), ((vl 0), ((vl 0), (offset_val (k_pos st) (a_base a), (offset_val (a_en a) (a_base a), (a_gv a _ngx_http_rb_tag, (nullval, (nullval, (Vint (Int.repr 1), ((vi 0), ((vi 0), ((vi 0), ((vi 0), (Vint (Int.repr (q_nb (a_rv a))), ((vi 0), (vi 0, ((vi 0), ((vi 0), ((vi 0), (vi 0)))))))))))))))))))))).
    { rewrite Hend. reflexivity. }
    rewrite <- Eb.
    sep_apply (oseg_push (olinks a ps (k_outs st))
      (mkol tl bp (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a)) (k_pos st, Zlength (a_s a)))) vout ll).
    cbn [o_link o_bufp o_buf].
    unfold set_cln, rb_val, ctx_val, buf_val, set_pos.
    cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch
         b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
    rewrite rb_split. unfold rbrest. rewrite Hlast, Hend, Kq, map_app, !app_assoc.
    rewrite add64_repr, sub64_repr.
    entailer!. }
Qed.
End P.
