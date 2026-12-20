(** * ngx_http_request_body_chunked_filter: the bytes received and the
      framing overhead check, after the walk over one buffer *)
Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters
  RbDefs RbSpecDiscard RbSpecChunked Verif_rb_ck_defs.
Local Open Scope logic.

Lemma divs8 x : 0 <= x <= Int64.max_signed ->
  Int64.divs (Int64.repr x) (Int64.repr 8) = Int64.repr (x / 8).
Proof.
  intros H. unfold Int64.divs. rewrite !Int64.signed_repr by rep_lia.
  rewrite Z.quot_div_nonneg by lia. reflexivity.
Qed.

Lemma sub_pp_offval p x y : isptr p ->
  force_val (sem_sub_pp tuchar (offset_val x p) (offset_val y p)) = Vlong (Int64.repr (x - y)).
Proof.
  destruct p; try contradiction. intros _. simpl offset_val.
  rewrite <- (sub_offsets CompSpecs b i x y). reflexivity.
Qed.

(** [kpost] once the walk over the buffer ended with [NGX_DONE] or
    [NGX_AGAIN]. *)
Lemma kpost_brk a i st (dn : option (val * val)) rest' stc rc s' call :
  a_hasin a = true ->
  kfinal (a_cmbs a) (i_start a i (k_ev st)) = (match dn with Some _ => KDone st | None => KAgain st end) ->
  (match dn with
   | Some _ => rest' = 0 /\ stc = 0
   | None => (exists l, k_len st = vl l /\ rest' = Z.max l (a_lchb a)) /\ stc = cst_code (k_q st)
   end) ->
  (if (rb_recv (a_x a) + (k_pos st - a_pos a)) / 8 >? k_cln st + 1048576
   then rc = NGX_HTTP_BAD_REQUEST /\ s' = Some (k_s st) /\ call = None
   else s' = None /\
        call = Some (map (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a))) (k_outs st) ++
                     (match dn with Some _ => [lastbuf] | None => [] end), [(a_base a, k_s st)])) ->
  kpost (a_cmbs a) (a_lchb a) (q_nb (a_rv a)) (a_base a) (b_end (a_cb a)) (a_tag a) (a_hasin a)
        (a_s a) (a_pos a) (i_q0 i) (i_sz0 i) (i_len0 i) (i_cln0 i) (i_rest0 i)
        (rb_recv (a_x a)) (q_lc (a_rv a))
        rc (k_cln st) (q_lc (a_rv a)) rest' (rb_recv (a_x a) + (k_pos st - a_pos a))
        (Some (stc, k_sz st, k_len st)) (k_pos st) s' (k_ev st) call.
Proof.
  intros Hh E Hd Hc. unfold kpost. rewrite Hh. exists (k_ev st). unfold i_start in E. cbv zeta. rewrite E.
  destruct dn as [p|]; cbn [kst].
  - destruct Hd as [-> ->]. split; [discriminate|]. repeat (split; [reflexivity|]). auto.
  - destruct Hd as [Hl ->]. split; [discriminate|]. repeat (split; [reflexivity|]). auto.
Qed.

Section P.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.
Context {Espec : OracleKind}.

Lemma rcv_part a i vout :
  aok a i -> ini_ok a i -> a_hasin a = true ->
  semax (Delta_ck ST PASSED) (IBRK ST PASSED a i vout) rcvstmt
    (overridePost (OAFT ST PASSED a i vout (a_in a)) (RETck ST a)).
Proof.
  intros HA Hini Hh. unfold IBRK, rcvstmt, Delta_ck, RETck, POSTck.
  Intros st f ps ll dn rest' stc.
  abbreviate_semax.
  pose proof HA as HA0.
  destruct HA as (Hrq & Hcf & Hrbp & Hch & Hshl & Hbase & Hin & Hpos & Hs0 & Hen & Hlast & Hend & Hen2 & Hr0 & Hr1 & Hc0 & Hc1 & Hw0).
  match goal with H : kfinal _ _ = _ |- _ => rename H into KF end.
  assert (HMX : MAXOFF = 9223372036854775807) by reflexivity.
  unfold rb_val, buf_val, set_pos, set_cln;
    cbn [rb_rest rb_recv rb_free rb_busy rb_ch b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num
         q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc].
  forward. forward. forward.
  assert (Hd : 0 <= k_pos st - a_pos a <= Zlength (a_s a)) by lia.
  forward.
  { entailer!. pose proof (sub_pp_offval (a_base a) (k_pos st) (a_pos a) Hbase) as Esp.
    rewrite Esp. apply andp_right; apply prop_right.
    - rewrite Int64.signed_repr by rep_lia. rep_lia.
    - apply sameblock_offval; auto. }
  rewrite sub_pp_offval by auto. simpl force_val. rewrite add64_repr.
  forward. forward.
  set (rv' := rb_recv (a_x a) + (k_pos st - a_pos a)).
  assert (Hrv : 0 <= rv' <= MAXOFF) by (subst rv'; lia).
  forward_if.
  { entailer!. match goal with H : _ /\ Int.repr 8 = Int.mone |- _ => destruct H as [_ E] end. apply (f_equal Int.signed) in E. vm_compute in E. discriminate. }
  { match goal with H : Int64.signed _ < Int64.signed _ |- _ => rename H into Hov end.
    rewrite divs8, add64_repr, !Int64.signed_repr in Hov by (pose proof (Z.div_pos rv' 8); pose proof (Z.div_le_upper_bound rv' 8 rv'); rep_lia).
    forward.
    Exists NGX_HTTP_BAD_REQUEST (k_cln st) (q_lc (a_rv a)) rest' rv' (i_ch i) (Some (stc, k_sz st, k_len st))
      (k_pos st) (Some (k_s st)) (a_h a ++ i_ev0 i ++ map EAlloc (k_ev st)) f (rb_busy (a_x a)).
    unfold inrep, ctxrep, set_lc, set_cln, rb_val, buf_val, set_pos. rewrite Hh.
    cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch
         b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
    entailer!.
    { rewrite <- Hh. apply (cpost_ini a i _ _ _ _ _ _ _ _ (k_ev st) None); auto.
      apply (kpost_brk a i st dn rest' stc); auto. unfold rv' in Hov. rewrite (proj2 (Z.gtb_lt _ _)) by lia. auto. }
    sep_apply (oseg_cell (olinks a ps (k_outs st) ++
       match dn with Some (l, bp) => [mkol l bp lastbuf] | None => [] end) vout ll nullval). cancel. }
  match goal with H : Int64.signed _ >= Int64.signed _ |- _ => rename H into Hov end.
  rewrite divs8, add64_repr, !Int64.signed_repr in Hov by (pose proof (Z.div_pos rv' 8); pose proof (Z.div_le_upper_bound rv' 8 rv'); rep_lia).
  forward.
  unfold OAFT. Exists st f ps ll dn rest' stc.
  unfold set_cln, rb_val, buf_val, set_pos.
  cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch
       b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
  entailer!. unfold rv' in Hov. lia.
Qed.
End P.
