(** * The length pass over the header script

    The first [while] over [headers->lengths]: for every
    entry, the name's length, then the value's length; an entry whose
    value is empty adds nothing, any other adds
    [key_len + 2 + val_len + 2] to [headers_len]. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs Verif_pcr_spec
  Verif_pcr_lemmas.

Definition hlen_stmt : statement :=
  Eval cbv beta iota delta [pcr_loop loops nth app fn_body f_ngx_http_proxy_create_request]
  in pcr_loop 1.

Ltac eng_fields :=
  cbn [g_ip g_pos g_end g_sp g_buf g_line g_args g_flushed g_skip g_quote g_isargs g_log
       g_status g_req].

Ltac ctra :=
  first [contradiction | discriminate
        | exfalso;
          match goal with H : _ |- _ =>
            solve [discriminate H | inversion H | apply H; reflexivity]
          end].

Ltac nulx := exfalso; match goal with H : isptr (Vlong _) |- _ => exact H end.

Section Hlen.
Variable Rv : mpred.
Variable gv : Z -> bool -> Z -> option (list Z).
Variable Rh : val -> mpred.
Variable hkey : list Z -> Z.
Variable hidden : list (list Z).

Lemma hlen_loop Espec gvs sh r u plcf hp c v_method v_host v_e v_le f es lcp cln ich len0 Fr :
  readable_share sh -> isptr lcp -> isptr r ->
  Forall ent_ok es -> Forall (fun e => vok (gv cln ich (S.eidx e))) es ->
  S.sum (S.ent_len (gv cln ich)) es <= Int.max_signed ->
  @semax CompSpecs Espec
    (func_tycontext f_ngx_http_proxy_create_request Vprog (Gprog Rv Rh hkey hidden) nil)
    (PROP ()
     LOCAL (temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
            temp _len (vl len0); temp _unparsed_uri (vl 1); temp _escape (vl 0);
            temp _headers_len (vl 0);
            lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
            lvar _le teng v_le; gvars gvs)
     SEP (Fr; data_at Tsh teng (eng_val (g_len lcp r)) v_le; lents_rep sh f es lcp;
          fps_rep Rv gv f; Rv; ctx_vars Tsh c cln ich))
    hlen_stmt
    (normal_ret_assert
     (PROP ()
      LOCAL (temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
             temp _len (vl len0); temp _unparsed_uri (vl 1); temp _escape (vl 0);
             temp _headers_len (vl (S.sum (S.ent_len (gv cln ich)) es));
             lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
             lvar _le teng v_le; gvars gvs)
      SEP (Fr; data_at Tsh teng (eng_val (g_len (offset_val (40 * Zlength es) lcp) r)) v_le;
           lents_rep sh f es lcp; fps_rep Rv gv f; Rv; ctx_vars Tsh c cln ich))).
Proof.
  intros SH Pl Pr Hes Hvo Hsum.
  unfold hlen_stmt, fps_rep. Intros.
  forward_loop (EX es1 : list S.hent, EX es2 : list S.hent,
    PROP (es = es1 ++ es2)
    LOCAL (temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
           temp _len (vl len0); temp _unparsed_uri (vl 1); temp _escape (vl 0);
           temp _headers_len (vl (S.sum (S.ent_len (gv cln ich)) es1));
           lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
           lvar _le teng v_le; gvars gvs)
    SEP (Fr; data_at Tsh teng (eng_val (g_len (offset_val (40 * Zlength es1) lcp) r)) v_le;
         lents_seg sh f es1 lcp; lents_rep sh f es2 (offset_val (40 * Zlength es1) lcp);
         func_ptr' copy_len_spec (f_cl f); func_ptr' (var_len_spec Rv gv) (f_vl f);
         func_ptr' copy_spec (f_c f); func_ptr' (var_spec Rv gv) (f_v f);
         Rv; ctx_vars Tsh c cln ich))
  break: (PROP ()
    LOCAL (temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
           temp _len (vl len0); temp _unparsed_uri (vl 1); temp _escape (vl 0);
           temp _headers_len (vl (S.sum (S.ent_len (gv cln ich)) es));
           lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
           lvar _le teng v_le; gvars gvs)
    SEP (Fr; data_at Tsh teng (eng_val (g_len (offset_val (40 * Zlength es) lcp) r)) v_le;
         lents_rep sh f es lcp;
         func_ptr' copy_len_spec (f_cl f); func_ptr' (var_len_spec Rv gv) (f_vl f);
         func_ptr' copy_spec (f_c f); func_ptr' (var_spec Rv gv) (f_v f);
         Rv; ctx_vars Tsh c cln ich)).
  - Exists (@nil S.hent) es. cbn [lents_seg S.sum]. rewrite Zlength_nil, Z.mul_0_r.
    rewrite isptr_offset_val_zero by auto. entailer!.
  - Intros es1 es2. rename H into Hsplit.
    unfold eng_val, g_len, bv. eng_fields.
    forward.
    destruct es2 as [|e es2'].
    + (* the 0 that ends the array *)
      cbn [lents_rep].
      forward.
      forward_if; [exfalso; match goal with H : isptr (Vlong _) |- _ => exact H end|].
      forward.
      rewrite app_nil_r in Hsplit. subst es1.
      replace (lents_rep sh f es lcp)
        with (lents_seg sh f es lcp * lents_rep sh f [] (offset_val (40 * Zlength es) lcp))%logic
        by (rewrite <- lents_split, app_nil_r by auto; reflexivity).
      cbn [lents_rep]. unfold eng_val, g_len, bv. eng_fields.
      entailer!.
    + (* an entry *)
      cbn [lents_rep]. unfold lent_rep. Intros.
      set (ip := offset_val (40 * Zlength es1) lcp).
      assert (Pip : isptr ip) by (subst ip; destruct lcp; try contradiction; exact I).
      assert (Hin : In e es) by (rewrite Hsplit; apply in_or_app; right; left; reflexivity).
      assert (He : ent_ok e) by (rewrite Forall_forall in Hes; auto).
      assert (Hv : vok (gv cln ich (S.eidx e))) by (rewrite Forall_forall in Hvo; apply (Hvo e Hin)).
      destruct He as (Hkb & Hkl & Hix).
      assert (Hs1 : S.sum (S.ent_len (gv cln ich)) es =
                    S.sum (S.ent_len (gv cln ich)) es1 + S.ent_len (gv cln ich) e +
                    S.sum (S.ent_len (gv cln ich)) es2')
        by (rewrite Hsplit, sum_app; simpl; lia).
      pose proof (sum_nonneg (S.ent_len (gv cln ich)) es1 (ent_len_nonneg _)).
      pose proof (sum_nonneg (S.ent_len (gv cln ich)) es2' (ent_len_nonneg _)).
      pose proof (ent_len_nonneg (gv cln ich) e).
      sep_apply (copy_lcell sh (f_cl f) (vl (Zlength (S.ekey e))) ip). Intros.
      assert_PROP (isptr (f_cl f)) as Pcl by entailer!.
      forward.
      forward_if; [|match goal with H : ?x = nullval |- _ =>
                      change x with (f_cl f) in H; rewrite H in Pcl; exfalso; exact Pcl end].
      forward. forward.
      sep_apply (modus_ponens_wand (data_at sh (tptr tlfun) (f_cl f) ip)
                   (data_at sh tcopy (f_cl f, vl (Zlength (S.ekey e))) ip)).
      match goal with |- context [data_at Tsh teng ?v v_le] => change v with (eng_val (g_len ip r)) end.
      forward_call (v_le, g_len ip r, sh, f_cl f, Zlength (S.ekey e)).
      forward.
      set (o := gv cln ich (S.eidx e)).
      assert (Ho : 0 <= vlen o <= Int.max_signed)
        by (unfold o; unfold vok in Hv; unfold vlen;
            destruct (gv cln ich (S.eidx e)); [destruct Hv; split; [apply Zlength_nonneg|lia] | lia]).
      forward_loop (EX b : bool,
        PROP ()
        LOCAL (temp _val_len (vl (if b then vlen o else 0)); temp _key_len (vl (Zlength (S.ekey e)));
               temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
               temp _len (vl len0); temp _unparsed_uri (vl 1); temp _escape (vl 0);
               temp _headers_len (vl (S.sum (S.ent_len (gv cln ich)) es1));
               lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
               lvar _le teng v_le; gvars gvs)
        SEP (Fr; data_at Tsh teng (eng_val (g_len (offset_val (if b then 32 else 16) ip) r)) v_le;
             lents_seg sh f es1 lcp;
             data_at sh tcopy (f_cl f, vl (Zlength (S.ekey e))) ip;
             data_at sh tvarc (f_vl f, vl (S.eidx e)) (offset_val 16 ip);
             data_at sh (tptr tlfun) nullval (offset_val 32 ip);
             lents_rep sh f es2' (offset_val 40 ip);
             func_ptr' copy_len_spec (f_cl f); func_ptr' (var_len_spec Rv gv) (f_vl f);
             func_ptr' copy_spec (f_c f); func_ptr' (var_spec Rv gv) (f_v f);
             Rv; ctx_vars Tsh c cln ich))%assert
      continue: (PROP ()
        LOCAL (temp _lcode (f_vl f); temp _val_len (vl 0); temp _key_len (vl (Zlength (S.ekey e)));
               temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
               temp _len (vl len0); temp _unparsed_uri (vl 1); temp _escape (vl 0);
               temp _headers_len (vl (S.sum (S.ent_len (gv cln ich)) es1));
               lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
               lvar _le teng v_le; gvars gvs)
        SEP (Fr; data_at Tsh teng (eng_val (g_len (offset_val 16 ip) r)) v_le;
             lents_seg sh f es1 lcp;
             data_at sh tcopy (f_cl f, vl (Zlength (S.ekey e))) ip;
             data_at sh tvarc (f_vl f, vl (S.eidx e)) (offset_val 16 ip);
             data_at sh (tptr tlfun) nullval (offset_val 32 ip);
             lents_rep sh f es2' (offset_val 40 ip);
             func_ptr' copy_len_spec (f_cl f); func_ptr' (var_len_spec Rv gv) (f_vl f);
             func_ptr' copy_spec (f_c f); func_ptr' (var_spec Rv gv) (f_v f);
             Rv; ctx_vars Tsh c cln ich))
      break: (PROP ()
        LOCAL (temp _val_len (vl (vlen o)); temp _key_len (vl (Zlength (S.ekey e)));
               temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
               temp _len (vl len0); temp _unparsed_uri (vl 1); temp _escape (vl 0);
               temp _headers_len (vl (S.sum (S.ent_len (gv cln ich)) es1));
               lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
               lvar _le teng v_le; gvars gvs)
        SEP (Fr; data_at Tsh teng (eng_val (g_len (offset_val 32 ip) r)) v_le;
             lents_seg sh f es1 lcp;
             data_at sh tcopy (f_cl f, vl (Zlength (S.ekey e))) ip;
             data_at sh tvarc (f_vl f, vl (S.eidx e)) (offset_val 16 ip);
             data_at sh (tptr tlfun) nullval (offset_val 32 ip);
             lents_rep sh f es2' (offset_val 40 ip);
             func_ptr' copy_len_spec (f_cl f); func_ptr' (var_len_spec Rv gv) (f_vl f);
             func_ptr' copy_spec (f_c f); func_ptr' (var_spec Rv gv) (f_v f);
             Rv; ctx_vars Tsh c cln ich)).
      { Exists false. unfold eng_val, g_set_ip, g_len. eng_fields. entailer!. }
      { Intros b. destruct b.
        - (* at the 0 *)
          unfold eng_val, g_len, bv. eng_fields.
          forward. forward.
          forward_if; [exfalso; match goal with H : isptr (Vlong _) |- _ => exact H end|].
          forward. entailer!.
        - (* at the variable code *)
          sep_apply (var_lcell sh (f_vl f) (vl (S.eidx e)) (offset_val 16 ip)). Intros.
          assert_PROP (isptr (f_vl f)) as Pvl by entailer!.
          unfold eng_val, g_len, bv. eng_fields.
          forward. forward.
          forward_if; [|match goal with H : ?x = nullval |- _ =>
                          change x with (f_vl f) in H; rewrite H in Pvl; exfalso; exact Pvl end].
          forward. forward.
          sep_apply (modus_ponens_wand (data_at sh (tptr tlfun) (f_vl f) (offset_val 16 ip))
                       (data_at sh tvarc (f_vl f, vl (S.eidx e)) (offset_val 16 ip))).
          entailer!. }
      { (* val_len += lcode(&le) *)
        match goal with |- context [data_at Tsh teng ?v v_le] =>
          change v with (eng_val (g_len (offset_val 16 ip) r)) end.
        unfold ctx_vars.
        forward_call (v_le, g_len (offset_val 16 ip) r, sh, f_vl f, S.eidx e, c, Tsh, cln, ich).
        { unfold ctx_vars. cancel. }
        forward.
        Exists true. unfold eng_val, g_set_ip, g_len. eng_fields.
        rewrite offset_offset_val. entailer!. }
      unfold eng_val, g_len, bv. eng_fields.
      forward. forward.
      assert (Hip : force_val (sem_add_ptr_long tuchar (offset_val 32 ip) (Vptrofs (Ptrofs.repr 8)))
                    = offset_val (40 * Zlength (es1 ++ [e])) lcp).
      { change (Vptrofs (Ptrofs.repr 8)) with (vl 8).
        rewrite add_ptr_long by (auto; rep_lia).
        subst ip. rewrite !offset_offset_val, Zlength_app, Zlength_cons, Zlength_nil.
        f_equal. lia. }
      rewrite Hip.
      forward_if (vlen o <> 0).
      { forward.
        assert (E0 : vlen o = 0).
        { match goal with H : Int64.repr (vlen o) = ?z |- _ =>
            change z with (Int64.repr 0) in H; apply repr_inj_unsigned64 in H; [exact H|rep_lia|rep_lia] end. }
        Exists (es1 ++ [e]) es2'.
        rewrite lents_seg_snoc by auto. unfold lent_rep.
        change (offset_val (40 * Zlength es1) lcp) with ip.
        replace (offset_val (40 * Zlength (es1 ++ [e])) lcp) with (offset_val 40 ip)
          by (subst ip; rewrite offset_offset_val, Zlength_app, Zlength_cons, Zlength_nil; f_equal; lia).
        unfold eng_val, g_len, bv. eng_fields.
        rewrite sum_app. cbn [S.sum]. rewrite (ent_len_eq (gv cln ich) e). fold o. rewrite E0.
        rewrite Z.eqb_refl, !Z.add_0_r.
        entailer!. rewrite <- app_assoc. reflexivity. }
      { forward. entailer!. }
      forward.
      Exists (es1 ++ [e]) es2'.
      rewrite lents_seg_snoc by auto. unfold lent_rep.
      change (offset_val (40 * Zlength es1) lcp) with ip.
      replace (offset_val (40 * Zlength (es1 ++ [e])) lcp) with (offset_val 40 ip)
        by (subst ip; rewrite offset_offset_val, Zlength_app, Zlength_cons, Zlength_nil; f_equal; lia).
      unfold eng_val, g_len, bv. eng_fields.
      rewrite sum_app. cbn [S.sum]. rewrite (ent_len_eq (gv cln ich) e). fold o.
      match goal with H : vlen o <> 0 |- _ => rewrite (proj2 (Z.eqb_neq _ _) H) end.
      rewrite !Z.add_0_r.
      entailer!.
      split; [rewrite <- app_assoc; reflexivity|].
      do 2 f_equal. unfold sizeof; simpl Ctypes.sizeof. lia.
  - unfold fps_rep, normal_ret_assert. cbn [RA_normal]. entailer!.
Qed.

End Hlen.
