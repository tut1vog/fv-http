(** * ngx_http_request_body_chunked_filter: the loop over the input chain
      and the end of the function *)
Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters
  RbDefs RbSpecDiscard RbSpecChunked Verif_rb_ck_defs Verif_rb_ck_loop Verif_rb_ck_rcv Verif_rb_ck_tail.
Local Open Scope logic.

Lemma lbs_app l1 l2 : lbs (l1 ++ l2) = lbs l1 + lbs l2.
Proof. induction l1 as [|e l1 IH]; simpl; [lia|]. destruct e; rewrite ?IH; lia. Qed.

Lemma lbs_allocs l : lbs (map EAlloc l) = 0.
Proof. induction l; simpl; auto. Qed.

Lemma count_lb_dbufs base endv tag nb outs :
  count_lb (map (dbuf base endv tag nb) outs) = 0.
Proof. induction outs; unfold count_lb in *; simpl; auto. Qed.

Lemma dbufs_ok a outs :
  isptr (a_base a) -> 0 <= a_pos a -> Zlength (a_s a) <= a_en a ->
  b_end (a_cb a) = offset_val (a_en a) (a_base a) ->
  outs_ok (a_pos a) (Zlength (a_s a)) outs ->
  Forall (fun b => buf_ok b) (map (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a))) outs).
Proof.
  intros Hb Hp Hen Hend Ho. unfold outs_ok in Ho. induction Ho as [|[s l] outs Hx Ho IH]; constructor; auto.
  right. exists (a_base a), s, s, l, (a_en a). cbn in Hx |- *. rewrite Hend. repeat split; auto; lia.
Qed.

Section P.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.
Context {Espec : OracleKind}.

(** After the parser state is there. *)
Definition OPRE (a : cka) (i : ini) (vout : val) : environ -> mpred :=
  (PROP ()
   LOCAL (temp _rb (q_rb (a_rv a)); lvar _out (tptr tchain) vout; temp _ll vout; gvars (a_gv a);
          temp _r (a_r a); temp _in (a_in a))
   SEP (data_at Tsh (tptr tchain) nullval vout;
        rq_at (set_cln (a_rv a) (i_cln0 i)) (a_r a);
        data_at Tsh trb (rb_val (mkrb (i_rest0 i) (rb_recv (a_x a)) (rb_free (a_x a)) (rb_busy (a_x a)) (i_ch i)))
          (q_rb (a_rv a));
        data_at Tsh tctx (ctx_val (cst_code (i_q0 i)) (i_sz0 i) (i_len0 i)) (i_ch i);
        ST (rb_free (a_x a)) (rb_busy (a_x a));
        inrep (a_hasin a) (a_in a) (a_shl a) (a_bufp a) (a_cb a) (a_pos a) (a_base a) (Zlength (a_s a)) (Some (a_s a));
        CFG (a_gv a) (a_rv a) (a_c a); ghost_var gsh1 (a_h a ++ i_ev0 i) (a_g a);
        data_at Ers (tptr tfilter) (a_fp a) (a_gv a _ngx_http_top_request_body_filter);
        func_ptr' (filter_pt_spec ST PASSED) (a_fp a)))%assert.

Definition OPREc (a : cka) (i : ini) (vout clv : val) : environ -> mpred :=
  (PROP ()
   LOCAL (temp _cl clv; temp _rb (q_rb (a_rv a)); lvar _out (tptr tchain) vout; temp _ll vout; gvars (a_gv a);
          temp _r (a_r a); temp _in (a_in a))
   SEP (data_at Tsh (tptr tchain) nullval vout;
        rq_at (set_cln (a_rv a) (i_cln0 i)) (a_r a);
        data_at Tsh trb (rb_val (mkrb (i_rest0 i) (rb_recv (a_x a)) (rb_free (a_x a)) (rb_busy (a_x a)) (i_ch i)))
          (q_rb (a_rv a));
        data_at Tsh tctx (ctx_val (cst_code (i_q0 i)) (i_sz0 i) (i_len0 i)) (i_ch i);
        ST (rb_free (a_x a)) (rb_busy (a_x a));
        inrep (a_hasin a) (a_in a) (a_shl a) (a_bufp a) (a_cb a) (a_pos a) (a_base a) (Zlength (a_s a)) (Some (a_s a));
        CFG (a_gv a) (a_rv a) (a_c a); ghost_var gsh1 (a_h a ++ i_ev0 i) (a_g a);
        data_at Ers (tptr tfilter) (a_fp a) (a_gv a _ngx_http_top_request_body_filter);
        func_ptr' (filter_pt_spec ST PASSED) (a_fp a)))%assert.

Definition OINV (a : cka) (i : ini) (vout : val) (d : bool) : environ -> mpred :=
  if d then OAFT ST PASSED a i vout nullval else OPREc a i vout (a_in a).

Lemma outer_part a i vout :
  ini_ok a i -> (a_hasin a = true -> aok a i) -> (a_hasin a = false -> a_in a = nullval) ->
  isptr (q_rb (a_rv a)) -> rq_ok (a_rv a) -> lbs (a_h a) <= 1 -> (a_hasin a = true -> lbs (a_h a) = 0) ->
  semax (Delta_ck ST PASSED) (OPRE a i vout) sfx4 (RETck ST a).
Proof.
  intros Hini HA Hnull Hrbp Hrq Hlb Hlb0.
  unfold OPRE, sfx4, Delta_ck, RETck, POSTck.
  abbreviate_semax.
  destruct (a_hasin a) eqn:Hh.
  - (* one input link *)
    specialize (HA eq_refl). specialize (Hlb0 eq_refl).
    pose proof HA as HA0.
    destruct HA as (_ & Hcf & _ & Hch & Hshl & Hbase & Hin & Hpos & Hs0 & Hen & Hlast & Hend & Hen2 & Hr0 & Hr1 & Hc0 & Hc1 & Hw0).
    Intros. forward.
    match goal with |- context [temp _cl ?v] => change v with (a_in a) end.
    forward_loop (@exp (environ -> mpred) _ bool (fun d => OINV a i vout d))
      continue: (OAFT ST PASSED a i vout (a_in a))
      break: (OAFT ST PASSED a i vout nullval).
    + Exists false. unfold OINV, OPREc. rewrite Hh. entailer!.
    + Intros d. destruct d; unfold OINV.
      * unfold OAFT. Intros st f ps ll dn rest' stc.
        forward_if.
        { match goal with H : isptr (Vlong _) |- _ => destruct H end. }
        forward. unfold OAFT. Exists st f ps ll dn rest' stc. entailer!.
      * unfold OPREc. rewrite Hh. unfold inrep. Intros.
        forward_if.
        2:{ match goal with H : _ = nullval |- _ => assert (E : a_in a = nullval) by exact H end.
            rewrite E in Hin. destruct Hin. }
        forward.
        unfold buf_val, set_pos. cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
        forward. forward.
        unfold MORE_COMMANDS, abbreviate.
        apply semax_seq with (Q := IBRK ST PASSED a i vout).
        { unfold POSTCONDITION, abbreviate in *. subst Delta Delta_specs.
          match goal with |- semax ?D ?P ?c ?R =>
            change c with iloop; change D with (Delta_ck ST PASSED) end.
          eapply semax_pre; [| eapply semax_post; [| | | | apply (iloop_part ST PASSED a i vout); auto]].
          1:{ assert (KF0 : kfacts a i (i_start a i []) [] nullval).
              { unfold kfacts, i_start, kstart, kok, kbok, outs_ok;
                  cbn [k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done].
                refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
                - intro o; reflexivity.
                - split; [lia|exact Hw0].
                - intros bl E; discriminate.
                - reflexivity.
                - reflexivity.
                - auto.
                - intros bl E; discriminate.
                - constructor.
                - lia.
                - lia.
                - reflexivity. }
              unfold IINV. Exists (i_start a i []) (rb_free (a_x a)) (@nil (val * val)) vout nullval.
              unfold i_start, kstart, buf_val, set_pos.
              cbn [k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done olinks combine map oseg
                   b_pos b_last b_start b_end b_tag b_temp b_flush b_lb b_fp b_fl b_file b_shadow b_mem b_mmap b_rec b_infile b_sync b_lic b_ls b_tf b_num].
              rewrite app_nil_r. entailer!. }
          all: intros; cbv [RETck frame_ret_assert function_body_ret_assert RA_break RA_continue RA_normal RA_return overridePost loop1_ret_assert].
          { apply andp_left2, derives_refl. }
          { apply andp_left2. rewrite FF_sepcon. apply FF_left. }
          { apply andp_left2. rewrite FF_sepcon. apply FF_left. }
          { unfold POSTck. rewrite Hh. apply andp_left2, derives_refl. } }
        unfold POSTCONDITION, abbreviate in *. subst Delta Delta_specs.
        match goal with |- semax ?D ?P ?c ?R =>
          change c with rcvstmt; change D with (Delta_ck ST PASSED) end.
        eapply semax_post; [| | | | apply (rcv_part ST PASSED a i vout); auto].
        all: intros; cbv [RETck frame_ret_assert function_body_ret_assert RA_break RA_continue RA_normal RA_return overridePost loop1_ret_assert].
        { apply andp_left2, derives_refl. }
        { apply andp_left2. rewrite FF_sepcon. apply FF_left. }
        { apply andp_left2. rewrite FF_sepcon. apply FF_left. }
        { unfold POSTck. rewrite Hh. apply andp_left2, derives_refl. }
    + unfold OAFT. Intros st f ps ll dn rest' stc.
      forward.
      Exists true. unfold OINV, OAFT. Exists st f ps ll dn rest' stc. entailer!.
    + unfold OAFT. Intros st f ps ll dn rest' stc.
      match goal with H : kfinal _ _ = _ |- _ => rename H into KF end.
      unfold MORE_COMMANDS, POSTCONDITION, abbreviate in *. subst Delta Delta_specs.
      match goal with |- semax ?D ?P ?c ?R => change c with otail; change D with (Delta_ck ST PASSED) end.
      set (L := olinks a ps (k_outs st) ++ match dn with Some (l, bp) => [mkol l bp lastbuf] | None => [] end).
      assert (EL : map o_buf L = map (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a))) (k_outs st) ++
                     match dn with Some _ => [lastbuf] | None => [] end).
      { subst L. rewrite map_app, map_o_buf_olinks by auto. destruct dn as [[]|]; reflexivity. }
      assert (Hev0 : lbs (i_ev0 i) = 0).
      { destruct Hini as [(_ & _ & _ & _ & _ & _ & _ & ->)|(_ & _ & _ & _ & _ & _ & _ & ->)]; reflexivity. }
      eapply semax_pre; [| eapply semax_post; [| | | |
        apply (tail_part ST PASSED a vout L ll (k_s st) (a_h a ++ i_ev0 i ++ map EAlloc (k_ev st)) rest'
                 (rb_recv (a_x a) + (k_pos st - a_pos a)) (k_cln st) (q_lc (a_rv a)) (i_ch i)
                 (stc, k_sz st, k_len st) (k_pos st) f)]].
      { unfold TAILPRE, inrep, ctxrep, set_lc, set_cln. rewrite Hh.
        cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc]. entailer!. }
      all: try (intros; cbv [RETck frame_ret_assert function_body_ret_assert RA_break RA_continue RA_normal RA_return overridePost loop1_ret_assert]).
      { unfold POSTck. rewrite Hh. apply andp_left2, derives_refl. }
      { apply andp_left2. rewrite FF_sepcon. apply FF_left. }
      { apply andp_left2. rewrite FF_sepcon. apply FF_left. }
      { unfold POSTck. rewrite Hh. apply andp_left2, derives_refl. }
      { apply (proj1 (Forall_map buf_ok o_buf L)). rewrite EL. apply Forall_app. split.
        - apply dbufs_ok; auto; lia.
        - destruct dn as [[]|]; repeat constructor; left; repeat split. }
      { rewrite EL, !lbs_app, lbs_allocs, Hev0, Hlb0. unfold count_lb. rewrite filter_app, Zlength_app.
        fold (count_lb (map (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a))) (k_outs st))).
        rewrite count_lb_dbufs. destruct dn as [[]|]; simpl; rep_lia. }
      { auto. }
      { auto. }
      { auto. }
      {
        apply (cpost_ini a i _ _ _ _ _ _ _ _ (k_ev st) (Some (map o_buf L, tmem a (k_s st)))); auto.
        - apply (kpost_brk a i st dn rest' stc); auto.
          destruct (Z.gtb_spec ((rb_recv (a_x a) + (k_pos st - a_pos a)) / 8) (k_cln st + 1048576)); [lia|].
          split; auto. rewrite EL. unfold tmem. rewrite Hh. reflexivity.
        - split; auto. rewrite <- !app_assoc. reflexivity. }
  - (* no input *)
    specialize (Hnull eq_refl).
    Intros. forward.
    match goal with |- context [temp _cl ?v] => change v with (a_in a) end.
    rewrite Hnull.
    forward_loop (OPREc a i vout nullval) continue: (PROP (False) LOCAL () SEP ()) break: (OPREc a i vout nullval).
    + unfold OPREc. rewrite Hh, Hnull. entailer!.
    + unfold OPREc. forward_if.
      { match goal with H : isptr (Vlong _) |- _ => destruct H end. }
      forward. unfold OPREc. entailer!.
    + unfold OPREc.
      unfold MORE_COMMANDS, POSTCONDITION, abbreviate in *. subst Delta Delta_specs.
      match goal with |- semax ?D ?P ?c ?R => change c with otail; change D with (Delta_ck ST PASSED) end.
      assert (Hev0 : lbs (i_ev0 i) = 0).
      { destruct Hini as [(_ & _ & _ & _ & _ & _ & _ & ->)|(_ & _ & _ & _ & _ & _ & _ & ->)]; reflexivity. }
      eapply semax_pre; [| eapply semax_post; [| | | |
        apply (tail_part ST PASSED a vout [] vout (a_s a) (a_h a ++ i_ev0 i) (i_rest0 i) (rb_recv (a_x a))
                 (i_cln0 i) (q_lc (a_rv a)) (i_ch i) (cst_code (i_q0 i), i_sz0 i, i_len0 i) (a_pos a)
                 (rb_free (a_x a)))]].
      { unfold TAILPRE, ctxrep, set_lc, set_cln.
        cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc oseg]. entailer!. }
      all: try (intros; cbv [RETck frame_ret_assert function_body_ret_assert RA_break RA_continue RA_normal RA_return overridePost loop1_ret_assert]).
      { unfold POSTck. rewrite Hh. apply andp_left2, derives_refl. }
      { apply andp_left2. rewrite FF_sepcon. apply FF_left. }
      { apply andp_left2. rewrite FF_sepcon. apply FF_left. }
      { unfold POSTck. rewrite Hh. apply andp_left2, derives_refl. }
      { constructor. }
      { rewrite lbs_app, Hev0. unfold count_lb. simpl filter. rewrite Zlength_nil. lia. }
      { auto. }
      { auto. }
      { auto. }
      { apply (cpost_ini a i _ _ _ _ _ _ _ _ [] (Some ([], tmem a (a_s a)))); auto.
        - unfold kpost, tmem. rewrite Hh. repeat split; auto.
        - split; auto. simpl. rewrite <- !app_assoc. reflexivity. }
Qed.
End P.
