(** * ngx_http_request_body_chunked_filter: the end of the body (NGX_DONE) *)
Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters
  RbDefs RbSpecDiscard RbSpecChunked Verif_rb_ck_defs.
Local Open Scope logic.

Section P.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.
Context {Espec : OracleKind}.

Lemma done_part a i vout st f ps ll :
  aok a i -> ini_ok a i -> a_hasin a = true -> donefacts a i st ps ->
  semax (Delta_ck ST PASSED) (DONEPRE ST PASSED a i vout st f ps ll) donestmt
    (overridePost FF (IRET ST PASSED a i vout)).
Proof.
  intros HA Hini Hh HF. unfold DONEPRE, donestmt, IRET, Delta_ck, RETck, POSTck.
  abbreviate_semax.
  pose proof HA as HA0.
  destruct HA as (Hrq & Hcf & Hrbp & Hch & Hshl & Hbase & Hin & Hpos & Hs0 & Hen & Hlast & Hend & Hen2 & Hr0 & Hr1 & Hc0 & Hc1 & Hw0).
  destruct HF as (KI & Kp & Ks & Kps & Kouts & Kap & Kcln & Kd).
  unfold rb_val, set_cln, ctx_val; cbn [rb_rest rb_recv rb_free rb_busy rb_ch q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc].
  Intros. forward.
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
    set (stF := k_setdone (k_fail (with_or st [false]) [])).
    Exists NGX_HTTP_INTERNAL_SERVER_ERROR (k_cln stF) (q_lc (a_rv a)) 0 (rb_recv (a_x a)) (i_ch i)
      (@None ctx3) (k_pos stF) (Some (k_s stF)) (a_h a ++ i_ev0 i ++ map EAlloc (k_ev stF)) f' (rb_busy (a_x a)).
    unfold inrep, ctxrep, set_lc, set_cln, rb_val, ctx_val. rewrite Hh.
    cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch].
    rewrite rb_split. unfold rbrest.
    Exists 0 (k_sz st) (k_len st). rewrite if_false by (intro E0; rewrite E0 in Hch; destruct Hch).
    subst stF. cbn [k_setdone k_fail with_or k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done].
    rewrite map_app, !app_assoc. simpl map.
    entailer!.
    { rewrite <- Hh.
      apply (cpost_ini a i _ _ _ _ _ _ _ _ (k_ev st ++ [false]) None); auto.
      2:{ simpl. rewrite map_app, !app_assoc. reflexivity. }
      apply (kpost_early a i (k_setdone (k_fail (with_or st [false]) []))); auto. right. right.
      split; [apply (KI [false])|]. auto. }
    sep_apply (oseg_cell (olinks a ps (k_outs st)) vout ll nullval). cancel. }
  match goal with Hn : tl <> nullval |- _ => rename Hn into Htl end.
  rewrite if_false by auto. unfold alloc_ev. rewrite if_false by auto. Intros.
  forward.
  forward_call bp.
  unfold buf_val, zbuf. cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
  forward.
  assert_PROP (field_compatible tchain [] tl) as Hfct by entailer!.
  assert (Ell : offset_val (align (next_field cenv_cs 0 (Member_plain _buf (tptr tbuf)))
             (bitalignof cenv_cs (tptr tchain)) / 8) tl = field_address tchain (DOT _next) tl).
  { unfold field_address. rewrite if_true by auto with field_compatible. reflexivity. }
  rewrite chain_split. Intros.
  forward. forward. rewrite Ell.
  forward.
  set (stD := k_end (with_or st [true]) []).
  unfold IBRK. Exists stD f' ps (field_address tchain (DOT _next) tl) (Some (tl, bp)) 0 0.
  subst stD. cbn [k_end with_or k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done].
  sep_apply (oseg_push (olinks a ps (k_outs st)) (mkol tl bp lastbuf) vout ll).
  cbn [o_link o_bufp o_buf].
  unfold set_cln, rb_val, ctx_val, buf_val, lastbuf.
  cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch
       b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
  rewrite rb_split. unfold rbrest. rewrite map_app, !app_assoc. simpl map.
  entailer!.
Qed.
End P.
