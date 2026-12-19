(** * VST proof: ngx_http_request_body_chunked_filter (nginx-1.31.10). *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters
  RbDefs RbSpecDiscard RbSpecChunked Verif_rb_ck_defs Verif_rb_ck_outer.
Local Open Scope logic.

Section P.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

Definition OPREP (a : cka) (i : ini) (vout : val) : environ -> mpred :=
  (PROP (ini_ok a i; isptr (i_ch i); cwf (i_q0 i) (i_sz0 i); 0 <= i_cln0 i;
         i_cln0 i = (if rb_rest (a_x a) =? -1 then 0 else q_cln (a_rv a)))
   LOCAL (temp _rb (q_rb (a_rv a)); lvar _out (tptr tchain) vout; temp _ll vout; gvars (a_gv a);
          temp _r (a_r a); temp _in (a_in a))
   SEP (data_at Tsh (tptr tchain) nullval vout;
        data_at Tsh treq (rq_val (set_cln (a_rv a) (i_cln0 i))) (a_r a);
        data_at Tsh trb (rb_val (mkrb (i_rest0 i) (rb_recv (a_x a)) (rb_free (a_x a)) (rb_busy (a_x a)) (i_ch i)))
          (q_rb (a_rv a));
        data_at Tsh tctx (ctx_val (cst_code (i_q0 i)) (i_sz0 i) (i_len0 i)) (i_ch i);
        ST (rb_free (a_x a)) (rb_busy (a_x a));
        inrep (a_hasin a) (a_in a) (a_shl a) (a_bufp a) (a_cb a) (a_pos a) (a_base a) (Zlength (a_s a)) (Some (a_s a));
        CFG (a_gv a) (a_rv a) (a_c a); ghost_var gsh1 (a_h a ++ i_ev0 i) (a_g a);
        data_at Ers (tptr tfilter) (a_fp a) (a_gv a _ngx_http_top_request_body_filter);
        func_ptr' (filter_pt_spec ST PASSED) (a_fp a)))%assert.

Lemma body_chunked :
  semax_body Vprog (Gprog ST PASSED) f_ngx_http_request_body_chunked_filter (chunked_filter_spec ST PASSED).
Proof.
  start_function.
  forward. forward. forward.
  match goal with |- context [temp _rb ?v] => change v with (q_rb rv) end.
  unfold rb_val. forward.
  forward_if (EX i : ini, OPREP (mkcka gv r rv x c cx hasin inl shl bufp cb base s pos en fp h g) i v_out).
  - (* first call: allocate the parser state *)
    assert (Er : rb_rest x = -1).
    { match goal with H : Int64.eq _ _ = true |- _ => apply Int64.same_if_eq in H; rename H into He end.
      change (Int.signed (Int.neg (Int.repr 1))) with (-1) in He.
      apply repr_inj_signed64 in He; auto; [destruct H3 as [->|]; unfold MAXOFF in *; rep_lia | rep_lia]. }
    rewrite Er. simpl (-1 =? -1). cbv iota.
    unfold rq_val. forward.
    { entailer!. destruct H as (_&_&_&_&_&?); auto. }
    forward_call (q_pool rv, false, h, g). Intros chp.
    forward. forward.
    forward_if.
    { destruct (eq_dec chp nullval); [subst; entailer!|].
      unfold pc_zero. apply denote_tc_test_eq_split; [|auto with valid_pointer]. entailer!. }
    { (* NULL *)
      forward.
      Exists NGX_HTTP_INTERNAL_SERVER_ERROR (q_cln rv) (q_lc rv) (rb_rest x) (rb_recv x) nullval
        (@None ctx3) pos (Some s) (h ++ [EAlloc false]) (rb_free x) (rb_busy x).
      unfold ctxrep, alloc_ev.
      destruct (eq_dec nullval nullval) as [_|C]; [|contradiction C; auto].
      Exists 0 0 (vl 0).
      unfold rb_val. rewrite Er.
      replace (set_lc (set_cln rv (q_cln rv)) (q_lc rv)) with rv by (destruct rv; reflexivity).
      entailer!.
      unfold cpost. left. repeat split; auto. }
    unfold alloc_ev, pc_zero. rewrite !if_false by auto.
    unfold CFG. destruct H0 as (Ci & Ci2 & Cs & Cl & Clchb & Ccmbs).
    Intros. forward. unfold vl. forward. forward.
    { entailer!. change (@Znth val Vundef) with (@Znth val Inhabitant_val). rewrite Cs. auto. }
    change (@Znth val Vundef) with (@Znth val Inhabitant_val). rewrite Cs.
    forward. forward. forward.
    Exists (mkini chp CStart 0 (vl 0) 0 (c_lchb c) [EAlloc true]).
    unfold OPREP, CFG, rq_val, set_cln, rb_val, ctx_val. cbn [a_gv a_r a_rv a_x a_c a_cx a_hasin a_in a_shl a_bufp a_cb a_base a_s a_pos a_en a_fp a_h a_g i_ch i_q0 i_sz0 i_len0 i_cln0 i_rest0 i_ev0].
    rewrite Er. simpl (-1 =? -1). cbv iota. unfold vl. entailer!.
    split; [|apply cwf_start]. left. cbn. repeat split; auto.
  - (* later call *)
    assert (Er : rb_rest x <> -1).
    { intro E. rewrite E in *. contradiction. }
    rewrite (proj2 (Z.eqb_neq _ _) Er). cbv iota.
    destruct (H4 Er) as (Hw & Hst & Hcln).
    forward.
    destruct cx as [[st sz] len]. cbn [fst snd] in Hw, Hst.
    assert_PROP (isptr (rb_ch x)) by entailer!.
    Exists (mkini (rb_ch x) (cst_of st) sz len (q_cln rv) (rb_rest x) []).
    unfold OPREP. cbn [a_gv a_r a_rv a_x a_c a_cx a_hasin a_in a_shl a_bufp a_cb a_base a_s a_pos a_en a_fp a_h a_g i_ch i_q0 i_sz0 i_len0 i_cln0 i_rest0 i_ev0 fst snd].
    rewrite (proj2 (Z.eqb_neq _ _) Er). rewrite set_cln_same, app_nil_r. unfold ctx_val. rewrite <- Hst.
    entailer!. right. repeat split; auto.
  - Intros i.
    set (a := mkcka gv r rv x c cx hasin inl shl bufp cb base s pos en fp h g).
    unfold OPREP. Intros.
    assert_PROP (a_hasin a = true -> isptr (a_in a)).
    { unfold inrep. destruct (a_hasin a); [entailer!|apply prop_right; discriminate]. }
    match goal with H : ini_ok _ _ |- _ => rename H into Hini end.
    match goal with H : a_hasin a = true -> isptr _ |- _ => rename H into Hinp end.
    match goal with H : isptr (i_ch i) |- _ => rename H into Hchp end.
    match goal with H : cwf _ _ |- _ => rename H into Hcw end.
    match goal with H : 0 <= i_cln0 i |- _ => rename H into Hc0 end.
    match goal with H : i_cln0 i = _ |- _ => rename H into Hc1 end.
    unfold MORE_COMMANDS, POSTCONDITION, abbreviate in *. subst Delta Delta_specs.
    match goal with |- semax ?D ?P ?c ?R => change c with sfx4; change D with (Delta_ck ST PASSED) end.
    eapply semax_pre; [| apply (outer_part ST PASSED a i v_out)].
    + unfold OPRE. entailer!.
    + exact Hini.
    + intro Hh. pose proof (H8 Hh) as HH. decompose [and] HH. clear HH.
      unfold aok. subst a. cbn [a_gv a_r a_rv a_x a_c a_cx a_hasin a_in a_shl a_bufp a_cb a_base a_s a_pos a_en a_fp a_h a_g] in *.
      rewrite Hc1 in Hc0 |- *.
      do 4 (split; [assumption|]). repeat (split; [solve [auto | lia]|]). exact Hcw.
    + intro Hh. subst a. cbn [a_hasin a_in] in Hh |- *. rewrite Hh in H7. exact H7.
    + exact H2.
    + exact H.
    + exact H9.
    + intro Hh. apply H10, H6, Hh.
Qed.
End P.
