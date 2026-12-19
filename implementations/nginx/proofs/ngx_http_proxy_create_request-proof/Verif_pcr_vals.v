(** * The value pass over the header script

    The second [while]: the two engines walk [headers->lengths] and
    [headers->values] together; an entry whose value is empty is skipped
    (the values engine runs with [skip] set), any other writes
    [name ": " value CRLF] at [e.pos]. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs Verif_pcr_spec
  Verif_pcr_lemmas Verif_pcr_buf Verif_pcr_hlen.

Definition vals_stmt : statement :=
  Eval cbv beta iota delta [pcr_loop loops nth app fn_body f_ngx_http_proxy_create_request]
  in pcr_loop 3.

Definition g_ev (ip pos en r : val) (sk : bool) : engv :=
  {| g_ip := ip; g_pos := pos; g_end := en; g_sp := nullval;
     g_buf := (vl 0, nullval); g_line := (vl 0, nullval); g_args := nullval;
     g_flushed := true; g_skip := sk; g_quote := false; g_isargs := false;
     g_log := Vint (Int.repr 0); g_status := 0; g_req := r |}.

Lemma set_ip_ev ip' ip pos en r sk : g_set_ip ip' (g_ev ip pos en r sk) = g_ev ip' pos en r sk.
Proof. reflexivity. Qed.
Lemma set_pos_ev pos' ip pos en r sk : g_set_pos pos' (g_ev ip pos en r sk) = g_ev ip pos' en r sk.
Proof. reflexivity. Qed.
Lemma skip_ev ip pos en r sk : g_skip (g_ev ip pos en r sk) = sk.
Proof. reflexivity. Qed.

Definition vsum (es : list S.hent) : Z := S.sum vsize es.

Lemma vsize_pos e : 0 <= Zlength (S.ekey e) -> 40 <= vsize e.
Proof. intro. unfold vsize. pose proof (align8_nonneg _ H). lia. Qed.

Lemma vents_app sh f es1 es2 ip :
  isptr ip ->
  vents_rep sh f (es1 ++ es2) ip =
  (vents_rep sh f es1 ip * vents_rep sh f es2 (offset_val (vsum es1) ip))%logic.
Proof.
  revert ip. induction es1 as [|e es1 IH]; intros ip Pi; simpl.
  - rewrite emp_sepcon. unfold vsum; simpl. rewrite isptr_offset_val_zero by auto. reflexivity.
  - rewrite IH by (destruct ip; try contradiction; exact I).
    rewrite offset_offset_val, sepcon_assoc. reflexivity.
Qed.

Lemma vents_snoc sh f es1 e ip :
  isptr ip ->
  vents_rep sh f (es1 ++ [e]) ip =
  (vents_rep sh f es1 ip * vent_rep sh f e (offset_val (vsum es1) ip))%logic.
Proof. intro. rewrite vents_app by auto. simpl. rewrite sepcon_emp. reflexivity. Qed.

Lemma vsum_snoc es e : vsum (es ++ [e]) = vsum es + vsize e.
Proof. unfold vsum. rewrite sum_app. simpl. lia. Qed.

Lemma fm_len vf es : Zlength (flat_map (S.ent_line vf) es) = S.sum (S.ent_len vf) es.
Proof. apply S.flat_map_len. apply S.ent_line_len. Qed.

Lemma ent_line_nil vf e : vlen (vf (S.eidx e)) = 0 -> S.ent_line vf e = [].
Proof.
  intro H. rewrite vlen_vval in H. unfold S.ent_line.
  destruct (S.vval vf (S.eidx e)) as [|x v]; [reflexivity|].
  rewrite Zlength_cons in H. pose proof (Zlength_nonneg v). lia.
Qed.

Lemma ent_line_cons vf e :
  vlen (vf (S.eidx e)) <> 0 -> S.ent_line vf e = S.line (S.ekey e) (S.vval vf (S.eidx e)).
Proof.
  intro H. rewrite vlen_vval in H. unfold S.ent_line.
  destruct (S.vval vf (S.eidx e)); [exfalso; apply H; reflexivity | reflexivity].
Qed.

Lemma ent_len_nil vf e : vlen (vf (S.eidx e)) = 0 -> S.ent_len vf e = 0.
Proof. intro H. rewrite <- S.ent_line_len, ent_line_nil by auto. reflexivity. Qed.

Lemma ent_len_cons vf e :
  vlen (vf (S.eidx e)) <> 0 -> S.ent_len vf e = Zlength (S.ekey e) + 2 + vlen (vf (S.eidx e)) + 2.
Proof.
  intro H. rewrite <- S.ent_line_len, ent_line_cons by auto. unfold S.line, S.colon_sp, S.crlf.
  rewrite vlen_vval, !Zlength_app, !Zlength_cons, Zlength_nil. lia.
Qed.
Lemma fm_snoc vf es e :
  flat_map (S.ent_line vf) (es ++ [e]) = flat_map (S.ent_line vf) es ++ S.ent_line vf e.
Proof.
  induction es as [|x es IH]; simpl; [rewrite app_nil_r; reflexivity|].
  rewrite IH, app_assoc. reflexivity.
Qed.
Lemma Zlength_app_1 (l : list Z) z : Zlength (l ++ [z]) = Zlength l + 1.
Proof. rewrite Zlength_app, Zlength_cons, Zlength_nil. reflexivity. Qed.
Lemma ip_ev ip pos en r sk : g_ip (g_ev ip pos en r sk) = ip.
Proof. reflexivity. Qed.
Lemma pos_ev ip pos en r sk : g_pos (g_ev ip pos en r sk) = pos.
Proof. reflexivity. Qed.
Lemma end_ev ip pos en r sk : g_end (g_ev ip pos en r sk) = en.
Proof. reflexivity. Qed.
Ltac nev := rewrite ?skip_ev, ?ip_ev, ?pos_ev, ?end_ev; cbv beta iota; rewrite ?set_pos_ev, ?set_ip_ev.

Section Vals.
Variable Rv : mpred.
Variable gv : Z -> bool -> Z -> option (list Z).
Variable Rh : val -> mpred.
Variable hkey : list Z -> Z.
Variable hidden : list (list Z).

Lemma vals_loop Espec gvs sh r u plcf hp c v_method v_host v_e v_le f es lcp vcp cln ich
    cl b d L W hl Fr :
  readable_share sh -> isptr lcp -> isptr vcp -> isptr r ->
  Forall ent_ok es -> Forall (fun e => vok (gv cln ich (S.eidx e))) es ->
  hl = S.sum (S.ent_len (gv cln ich)) es ->
  field_compatible (tarray tuchar L) [] d ->
  Zlength W + hl <= L -> L <= Int.max_signed ->
  @semax CompSpecs Espec
    (func_tycontext f_ngx_http_proxy_create_request Vprog (Gprog Rv Rh hkey hidden) nil)
    (PROP ()
     LOCAL (temp _cl cl; temp _b b; temp _r r; temp _u u; temp _plcf plcf; temp _headers hp;
            temp _ctx c; temp _unparsed_uri (vl 1); temp _escape (vl 0);
            temp _headers_len (vl hl);
            lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
            lvar _le teng v_le; gvars gvs)
     SEP (Fr; data_at Tsh teng (eng_val (g_len lcp r)) v_le;
          data_at Tsh teng (eng_val (g_ev vcp (offset_val (Zlength W) d)
                                       (offset_val (Zlength W + hl) d) r false)) v_e;
          obuf d L W;
          lents_rep sh f es lcp; vents_rep sh f es vcp;
          fps_rep Rv gv f; Rv; ctx_vars Tsh c cln ich))
    vals_stmt
    (normal_ret_assert
     (PROP ()
      LOCAL (temp _cl cl; temp _b b; temp _r r; temp _u u; temp _plcf plcf; temp _headers hp;
             temp _ctx c; temp _unparsed_uri (vl 1); temp _escape (vl 0);
             temp _headers_len (vl hl);
             lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
             lvar _le teng v_le; gvars gvs)
      SEP (Fr; data_at Tsh teng (eng_val (g_len (offset_val (40 * Zlength es) lcp) r)) v_le;
           data_at Tsh teng (eng_val (g_ev (offset_val (vsum es) vcp)
                 (offset_val (Zlength W + hl) d) (offset_val (Zlength W + hl) d) r false)) v_e;
           obuf d L (W ++ flat_map (S.ent_line (gv cln ich)) es);
           lents_rep sh f es lcp; vents_rep sh f es vcp;
           fps_rep Rv gv f; Rv; ctx_vars Tsh c cln ich))).
Proof.
  intros SH Pl Pv Pr Hes Hvo Hhl Fd HL HLm.
  assert (Pd : isptr d) by (destruct Fd; auto).
  assert (Pk : forall k, is_pointer_or_null (offset_val k d))
    by (intro; destruct d; try contradiction; simpl; auto).
  unfold vals_stmt, fps_rep. Intros.
  forward_loop (EX es1 : list S.hent, EX es2 : list S.hent,
    PROP (es = es1 ++ es2)
    LOCAL (temp _cl cl; temp _b b; temp _r r; temp _u u; temp _plcf plcf; temp _headers hp;
           temp _ctx c; temp _unparsed_uri (vl 1); temp _escape (vl 0);
           temp _headers_len (vl hl);
           lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
           lvar _le teng v_le; gvars gvs)
    SEP (Fr; data_at Tsh teng (eng_val (g_len (offset_val (40 * Zlength es1) lcp) r)) v_le;
         data_at Tsh teng (eng_val (g_ev (offset_val (vsum es1) vcp)
            (offset_val (Zlength W + S.sum (S.ent_len (gv cln ich)) es1) d)
            (offset_val (Zlength W + hl) d) r false)) v_e;
         obuf d L (W ++ flat_map (S.ent_line (gv cln ich)) es1);
         lents_seg sh f es1 lcp; lents_rep sh f es2 (offset_val (40 * Zlength es1) lcp);
         vents_rep sh f es1 vcp; vents_rep sh f es2 (offset_val (vsum es1) vcp);
         func_ptr' copy_len_spec (f_cl f); func_ptr' (var_len_spec Rv gv) (f_vl f);
         func_ptr' copy_spec (f_c f); func_ptr' (var_spec Rv gv) (f_v f);
         Rv; ctx_vars Tsh c cln ich))
  break: (PROP ()
      LOCAL (temp _cl cl; temp _b b; temp _r r; temp _u u; temp _plcf plcf; temp _headers hp;
             temp _ctx c; temp _unparsed_uri (vl 1); temp _escape (vl 0);
             temp _headers_len (vl hl);
             lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
             lvar _le teng v_le; gvars gvs)
      SEP (Fr; data_at Tsh teng (eng_val (g_len (offset_val (40 * Zlength es) lcp) r)) v_le;
           data_at Tsh teng (eng_val (g_ev (offset_val (vsum es) vcp)
                 (offset_val (Zlength W + hl) d) (offset_val (Zlength W + hl) d) r false)) v_e;
           obuf d L (W ++ flat_map (S.ent_line (gv cln ich)) es);
           lents_rep sh f es lcp; vents_rep sh f es vcp;
           func_ptr' copy_len_spec (f_cl f); func_ptr' (var_len_spec Rv gv) (f_vl f);
           func_ptr' copy_spec (f_c f); func_ptr' (var_spec Rv gv) (f_v f);
           Rv; ctx_vars Tsh c cln ich)).
  - Exists (@nil S.hent) es. cbn [lents_seg S.sum vents_rep flat_map]. rewrite Zlength_nil, Z.mul_0_r, app_nil_r.
    unfold vsum; cbn [S.sum]. rewrite !isptr_offset_val_zero by auto. rewrite Z.add_0_r. entailer!.
  - Intros es1 es2. rename H into Hsplit.
    freeze FE := (data_at Tsh teng _ v_e) (obuf _ _ _) (vents_rep _ _ es1 _) (vents_rep _ _ es2 _).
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
      thaw FE.
      rewrite <- Hhl. cbn [lents_rep vents_rep]. unfold eng_val, g_len, bv. eng_fields.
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
      rewrite <- Hhl in Hs1.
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
      forward_loop (EX bb : bool,
        PROP ()
        LOCAL (temp _val_len (vl (if bb then vlen o else 0));
               temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
               temp _cl cl; temp _b b; temp _unparsed_uri (vl 1); temp _escape (vl 0);
               temp _headers_len (vl hl);
               lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
               lvar _le teng v_le; gvars gvs)
        SEP (FRZL FE; Fr; data_at Tsh teng (eng_val (g_len (offset_val (if bb then 32 else 16) ip) r)) v_le;
             lents_seg sh f es1 lcp;
             data_at sh tcopy (f_cl f, vl (Zlength (S.ekey e))) ip;
             data_at sh tvarc (f_vl f, vl (S.eidx e)) (offset_val 16 ip);
             data_at sh (tptr tlfun) nullval (offset_val 32 ip);
             lents_rep sh f es2' (offset_val 40 ip);
             func_ptr' copy_len_spec (f_cl f); func_ptr' (var_len_spec Rv gv) (f_vl f);
             func_ptr' copy_spec (f_c f); func_ptr' (var_spec Rv gv) (f_v f);
             Rv; ctx_vars Tsh c cln ich))%assert
      continue: (PROP ()
        LOCAL (temp _lcode (f_vl f); temp _val_len (vl 0);
               temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
               temp _cl cl; temp _b b; temp _unparsed_uri (vl 1); temp _escape (vl 0);
               temp _headers_len (vl hl);
               lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
               lvar _le teng v_le; gvars gvs)
        SEP (FRZL FE; Fr; data_at Tsh teng (eng_val (g_len (offset_val 16 ip) r)) v_le;
             lents_seg sh f es1 lcp;
             data_at sh tcopy (f_cl f, vl (Zlength (S.ekey e))) ip;
             data_at sh tvarc (f_vl f, vl (S.eidx e)) (offset_val 16 ip);
             data_at sh (tptr tlfun) nullval (offset_val 32 ip);
             lents_rep sh f es2' (offset_val 40 ip);
             func_ptr' copy_len_spec (f_cl f); func_ptr' (var_len_spec Rv gv) (f_vl f);
             func_ptr' copy_spec (f_c f); func_ptr' (var_spec Rv gv) (f_v f);
             Rv; ctx_vars Tsh c cln ich))
      break: (PROP ()
        LOCAL (temp _val_len (vl (vlen o));
               temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
               temp _cl cl; temp _b b; temp _unparsed_uri (vl 1); temp _escape (vl 0);
               temp _headers_len (vl hl);
               lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
               lvar _le teng v_le; gvars gvs)
        SEP (FRZL FE; Fr; data_at Tsh teng (eng_val (g_len (offset_val 32 ip) r)) v_le;
             lents_seg sh f es1 lcp;
             data_at sh tcopy (f_cl f, vl (Zlength (S.ekey e))) ip;
             data_at sh tvarc (f_vl f, vl (S.eidx e)) (offset_val 16 ip);
             data_at sh (tptr tlfun) nullval (offset_val 32 ip);
             lents_rep sh f es2' (offset_val 40 ip);
             func_ptr' copy_len_spec (f_cl f); func_ptr' (var_len_spec Rv gv) (f_vl f);
             func_ptr' copy_spec (f_c f); func_ptr' (var_spec Rv gv) (f_v f);
             Rv; ctx_vars Tsh c cln ich)).
      { Exists false. unfold eng_val, g_set_ip, g_len. eng_fields. entailer!. }
      { Intros bb. destruct bb.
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
      thaw FE. cbn [vents_rep]. unfold vent_rep. Intros.
      set (vp := offset_val (vsum es1) vcp).
      assert (Pvp : isptr vp) by (subst vp; destruct vcp; try contradiction; exact I).
      set (W1 := W ++ flat_map (S.ent_line (gv cln ich)) es1).
      assert (HW1 : Zlength W1 = Zlength W + S.sum (S.ent_len (gv cln ich)) es1)
        by (subst W1; rewrite Zlength_app, fm_len; reflexivity).
      set (a := align8 (Zlength (S.ekey e))).
      assert (Ha : Zlength (S.ekey e) <= a <= Zlength (S.ekey e) + 7)
        by (subst a; split; [apply align8_ge | apply align8_le]; lia).
      destruct (Z.eq_dec (vlen o) 0) as [Z0|Z0].
      { if_seq. forward_if.
        set (k := Zlength W + S.sum (S.ent_len (gv cln ich)) es1).
        set (cap := Zlength W + hl).
        unfold eng_val, g_ev. eng_fields.
        forward.
        forward_loop (EX st : Z,
          PROP (0 <= st <= 2)
          LOCAL (temp _r r; temp _u u; temp _plcf plcf; temp _headers hp;
                 temp _ctx c; temp _cl cl; temp _b b; temp _unparsed_uri (vl 1);
                 temp _escape (vl 0); temp _headers_len (vl hl);
                 lvar _method tstr v_method; lvar _host tstr v_host;
                 lvar _e teng v_e; lvar _le teng v_le; gvars gvs)
          SEP (data_at Tsh teng (eng_val (g_ev (offset_val (Znth st [0; 16 + a; 32 + a]) vp)
                 (offset_val k d) (offset_val cap d) r true)) v_e;
               obuf d L W1; vents_rep sh f es1 vcp;
               data_at sh tcopy (f_c f, vl (Zlength (S.ekey e))) vp;
               bytes_at sh (S.ekey e) (offset_val 16 vp);
               data_at sh tvarc (f_v f, vl (S.eidx e)) (offset_val (16 + a) vp);
               data_at sh (tptr tvfun) nullval (offset_val (32 + a) vp);
               vents_rep sh f es2' (offset_val (vsize e) vp); Fr;
               data_at Tsh teng (eng_val (g_len (offset_val (40 * Zlength (es1 ++ [e])) lcp) r)) v_le;
               lents_seg sh f es1 lcp;
               data_at sh tcopy (f_cl f, vl (Zlength (S.ekey e))) ip;
               data_at sh tvarc (f_vl f, vl (S.eidx e)) (offset_val 16 ip);
               data_at sh (tptr tlfun) nullval (offset_val 32 ip);
               lents_rep sh f es2' (offset_val 40 ip); func_ptr' copy_len_spec (f_cl f);
               func_ptr' (var_len_spec Rv gv) (f_vl f); func_ptr' copy_spec (f_c f);
               func_ptr' (var_spec Rv gv) (f_v f); Rv; ctx_vars Tsh c cln ich))%assert
        break: (PROP ()
          LOCAL (temp _r r; temp _u u; temp _plcf plcf; temp _headers hp;
                 temp _ctx c; temp _cl cl; temp _b b; temp _unparsed_uri (vl 1);
                 temp _escape (vl 0); temp _headers_len (vl hl);
                 lvar _method tstr v_method; lvar _host tstr v_host;
                 lvar _e teng v_e; lvar _le teng v_le; gvars gvs)
          SEP (data_at Tsh teng (eng_val (g_ev (offset_val (32 + a) vp)
                 (offset_val k d) (offset_val cap d) r true)) v_e;
               obuf d L W1; vents_rep sh f es1 vcp;
               data_at sh tcopy (f_c f, vl (Zlength (S.ekey e))) vp;
               bytes_at sh (S.ekey e) (offset_val 16 vp);
               data_at sh tvarc (f_v f, vl (S.eidx e)) (offset_val (16 + a) vp);
               data_at sh (tptr tvfun) nullval (offset_val (32 + a) vp);
               vents_rep sh f es2' (offset_val (vsize e) vp); Fr;
               data_at Tsh teng (eng_val (g_len (offset_val (40 * Zlength (es1 ++ [e])) lcp) r)) v_le;
               lents_seg sh f es1 lcp;
               data_at sh tcopy (f_cl f, vl (Zlength (S.ekey e))) ip;
               data_at sh tvarc (f_vl f, vl (S.eidx e)) (offset_val 16 ip);
               data_at sh (tptr tlfun) nullval (offset_val 32 ip);
               lents_rep sh f es2' (offset_val 40 ip); func_ptr' copy_len_spec (f_cl f);
               func_ptr' (var_len_spec Rv gv) (f_vl f); func_ptr' copy_spec (f_c f);
               func_ptr' (var_spec Rv gv) (f_v f); Rv; ctx_vars Tsh c cln ich)).
        { Exists 0. unfold eng_val, g_ev. rewrite isptr_offset_val_zero by auto.
          entailer!. }
        { Intros st.
          assert (Hst : st = 0 \/ st = 1 \/ st = 2) by lia.
          destruct Hst as [ -> | [ -> | -> ] ].
          - change (Znth 0 [0; 16 + a; 32 + a]) with 0.
            rewrite isptr_offset_val_zero by auto.
            sep_apply (copy_cell sh (f_c f) (vl (Zlength (S.ekey e))) vp). Intros.
            assert_PROP (isptr (f_c f)) as Pc by entailer!.
            unfold eng_val, g_ev. eng_fields.
            forward. forward.
            forward_if; [|match goal with H : ?x = nullval |- _ =>
                            change x with (f_c f) in H; rewrite H in Pc; exfalso; exact Pc end].
            forward. forward.
            sep_apply (modus_ponens_wand (data_at sh (tptr tvfun) (f_c f) vp)
                         (data_at sh tcopy (f_c f, vl (Zlength (S.ekey e))) vp)).
            match goal with |- context [data_at Tsh teng ?v v_e] =>
              change v with (eng_val (g_ev vp (offset_val k d) (offset_val cap d) r true)) end.
            forward_call (v_e, g_ev vp (offset_val k d) (offset_val cap d) r true, sh, f_c f,
                          S.ekey e, d, k, cap).
            { unfold g_ev; cbn [g_ip g_skip g_pos g_end]. cancel. }
            { unfold g_ev; cbn [g_ip g_skip g_pos g_end]. split; [auto | discriminate]. }
            Exists 1. change (Znth 1 [0; 16 + a; 32 + a]) with (16 + a).
            unfold eng_val, g_set_ip, g_set_pos, g_ev. eng_fields. cbv beta iota.
            entailer!.
          - change (Znth 1 [0; 16 + a; 32 + a]) with (16 + a).
            sep_apply (var_cell sh (f_v f) (vl (S.eidx e)) (offset_val (16 + a) vp)). Intros.
            assert_PROP (isptr (f_v f)) as Pvf by entailer!.
            unfold eng_val, g_ev. eng_fields.
            forward. forward.
            forward_if; [|match goal with H : ?x = nullval |- _ =>
                            change x with (f_v f) in H; rewrite H in Pvf; exfalso; exact Pvf end].
            forward. forward.
            sep_apply (modus_ponens_wand (data_at sh (tptr tvfun) (f_v f) (offset_val (16 + a) vp))
                         (data_at sh tvarc (f_v f, vl (S.eidx e)) (offset_val (16 + a) vp))).
            match goal with |- context [data_at Tsh teng ?v v_e] =>
              change v with (eng_val (g_ev (offset_val (16 + a) vp) (offset_val k d)
                                           (offset_val cap d) r true)) end.
            unfold ctx_vars.
            forward_call (v_e, g_ev (offset_val (16 + a) vp) (offset_val k d) (offset_val cap d) r true,
                          sh, f_v f, S.eidx e, c, Tsh, cln, ich, d, k, cap).
            { unfold g_ev, ctx_vars; cbn [g_ip g_skip g_pos g_end]. cancel. }
            { unfold g_ev; cbn [g_ip g_skip g_pos g_end]. split; [auto | discriminate]. }
            Exists 2. change (Znth 2 [0; 16 + a; 32 + a]) with (32 + a).
            unfold eng_val, g_set_ip, g_set_pos, g_ev. eng_fields. cbv beta iota.
            rewrite offset_offset_val. replace (16 + a + 16) with (32 + a) by lia.
            unfold ctx_vars. entailer!.
          - change (Znth 2 [0; 16 + a; 32 + a]) with (32 + a).
            unfold eng_val, g_ev. eng_fields.
            forward. forward.
            forward_if; [exfalso; match goal with H : isptr (Vlong _) |- _ => exact H end|].
            forward. entailer!. }
        unfold eng_val, g_ev. eng_fields.
        forward. forward. forward. forward.
        assert (Hvip : force_val (sem_add_ptr_long tuchar (offset_val (32 + a) vp) (Vptrofs (Ptrofs.repr 8)))
                       = offset_val (vsum (es1 ++ [e])) vcp).
        { change (Vptrofs (Ptrofs.repr 8)) with (vl 8).
          rewrite add_ptr_long by (auto; rep_lia).
          subst vp. rewrite !offset_offset_val, vsum_snoc. unfold vsize. fold a. f_equal. lia. }
        rewrite Hvip.
        Exists (es1 ++ [e]) es2'.
        rewrite lents_seg_snoc by auto. unfold lent_rep.
        change (offset_val (40 * Zlength es1) lcp) with ip.
        replace (offset_val (40 * Zlength (es1 ++ [e])) lcp) with (offset_val 40 ip)
          by (subst ip; rewrite offset_offset_val, Zlength_app, Zlength_cons, Zlength_nil; f_equal; lia).
        rewrite vents_snoc by auto. unfold vent_rep. fold vp. fold a.
        replace (offset_val (vsum (es1 ++ [e])) vcp) with (offset_val (vsize e) vp)
          by (subst vp; rewrite offset_offset_val, vsum_snoc; reflexivity).
        rewrite fm_snoc, sum_app. cbn [S.sum].
        rewrite (ent_line_nil (gv cln ich) e Z0), (ent_len_nil (gv cln ich) e Z0).
        rewrite !app_nil_r, !Z.add_0_r. fold W1. fold k.
        unfold eng_val, g_len, g_ev, bv. eng_fields.
        entailer!.
        rewrite <- app_assoc. reflexivity.
        rewrite Z0 in *. dead. }
      pose proof (ent_len_cons (gv cln ich) e Z0) as Hel. fold o in Hel.
      pose proof (sum_nonneg (S.ent_len (gv cln ich)) es2' (ent_len_nonneg _)).
      set (k := Zlength W + S.sum (S.ent_len (gv cln ich)) es1).
      set (cap := Zlength W + hl).
      if_seq. forward_if.
      { exfalso. match goal with H : Int64.repr (vlen o) = _ |- _ =>
          apply (f_equal Int64.unsigned) in H; rewrite Int64.unsigned_repr in H by rep_lia;
          exact (Z0 H) end. }
      sep_apply (copy_cell sh (f_c f) (vl (Zlength (S.ekey e))) vp). Intros.
      assert_PROP (isptr (f_c f)) as Pc by entailer!.
      unfold eng_val, g_ev. eng_fields.
      forward. forward.
      sep_apply (modus_ponens_wand (data_at sh (tptr tvfun) (f_c f) vp)
                   (data_at sh tcopy (f_c f, vl (Zlength (S.ekey e))) vp)).
      match goal with |- context [data_at Tsh teng ?v v_e] =>
        change v with (eng_val (g_ev vp (offset_val k d) (offset_val cap d) r false)) end.
      sep_apply (obuf_room' L d W1 (Zlength (S.ekey e)) Fd ltac:(lia) ltac:(lia)). Intros.
      rewrite HW1. fold k.
      forward_call (v_e, g_ev vp (offset_val k d) (offset_val cap d) r false, sh, f_c f,
                    S.ekey e, d, k, cap).
      { nev. cancel. }
      { nev. split; [auto | intros _]. unfold k, cap. repeat split; auto; rep_lia. }
      nev. unfold k. rewrite <- HW1.
      sep_apply (obuf_put' L d W1 (S.ekey e) Fd ltac:(lia)).
      set (W2 := W1 ++ S.ekey e).
      assert (HW2 : Zlength W2 = Zlength W1 + Zlength (S.ekey e)) by (subst W2; apply Zlength_app).
      rewrite <- HW2. fold a.
      unfold eng_val, g_ev. eng_fields.
      forward.
      if_seq. forward_if; [dead|].
      match goal with |- context [data_at Tsh teng ?v v_e] =>
        change v with (eng_val (g_ev (offset_val (16 + a) vp) (offset_val (Zlength W2) d)
                                     (offset_val cap d) r false)) end.
      forward_call (v_e, g_ev (offset_val (16 + a) vp) (offset_val (Zlength W2) d)
                              (offset_val cap d) r false, d, Zlength W2, cap, 2).
      if_seq. forward_if; [dead|].
      sep_apply (obuf_room1 L d W2 Fd ltac:(lia)). Intros.
      unfold eng_val, g_ev. eng_fields.
      forward. forward. forward.
      rewrite ptr_step1 by auto.
      try change (Vint (Int.zero_ext 8 (Int.repr 58))) with (vz 58).
      sep_apply (obuf_put1 L d W2 58 Fd ltac:(lia)).
      sep_apply (obuf_room1 L d (W2 ++ [58]) Fd ltac:(rewrite Zlength_app, Zlength_cons, Zlength_nil; lia)). Intros.
      replace (Zlength (W2 ++ [58])) with (Zlength W2 + 1) by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
      forward. forward. forward.
      rewrite ptr_step1 by auto.
      try change (Vint (Int.zero_ext 8 (Int.repr 32))) with (vz 32).
      rewrite <- !(Zlength_app_1 W2 58).
      sep_apply (obuf_put1 L d (W2 ++ [58]) 32 Fd ltac:(rewrite Zlength_app, Zlength_cons, Zlength_nil; lia)).
      set (W3 := (W2 ++ [58]) ++ [32]).
      assert (HW3 : Zlength W3 = Zlength W2 + 2)
        by (subst W3; rewrite !Zlength_app, !Zlength_cons, !Zlength_nil; lia).
      replace (Zlength (W2 ++ [58]) + 1) with (Zlength W3) by (rewrite HW3, Zlength_app_1; lia).
      set (vv := S.vval (gv cln ich) (S.eidx e)).
      assert (Hvv : vlen o = Zlength vv) by (subst vv o; apply vlen_vval).
      forward_loop (EX bb : bool,
        PROP ()
        LOCAL (temp _r r; temp _u u; temp _plcf plcf; temp _headers hp;
               temp _ctx c; temp _cl cl; temp _b b; temp _unparsed_uri (vl 1);
               temp _escape (vl 0); temp _headers_len (vl hl);
               lvar _method tstr v_method; lvar _host tstr v_host;
               lvar _e teng v_e; lvar _le teng v_le; gvars gvs)
        SEP (obuf d L (W3 ++ if bb then vv else []);
             data_at Tsh teng (eng_val (g_ev (offset_val (if bb then 32 + a else 16 + a) vp)
                (offset_val (Zlength (W3 ++ if bb then vv else [])) d) (offset_val cap d) r false)) v_e;
             data_at sh tcopy (f_c f, vl (Zlength (S.ekey e))) vp;
             bytes_at sh (S.ekey e) (offset_val 16 vp); vents_rep sh f es1 vcp;
             data_at sh tvarc (f_v f, vl (S.eidx e)) (offset_val (16 + a) vp);
             data_at sh (tptr tvfun) nullval (offset_val (32 + a) vp);
             vents_rep sh f es2' (offset_val (vsize e) vp); Fr;
             data_at Tsh teng (eng_val (g_len (offset_val (40 * Zlength (es1 ++ [e])) lcp) r)) v_le;
             lents_seg sh f es1 lcp;
             data_at sh tcopy (f_cl f, vl (Zlength (S.ekey e))) ip;
             data_at sh tvarc (f_vl f, vl (S.eidx e)) (offset_val 16 ip);
             data_at sh (tptr tlfun) nullval (offset_val 32 ip);
             lents_rep sh f es2' (offset_val 40 ip); func_ptr' copy_len_spec (f_cl f);
             func_ptr' (var_len_spec Rv gv) (f_vl f); func_ptr' copy_spec (f_c f);
             func_ptr' (var_spec Rv gv) (f_v f); Rv; ctx_vars Tsh c cln ich))%assert
      break: (PROP ()
        LOCAL (temp _r r; temp _u u; temp _plcf plcf; temp _headers hp;
               temp _ctx c; temp _cl cl; temp _b b; temp _unparsed_uri (vl 1);
               temp _escape (vl 0); temp _headers_len (vl hl);
               lvar _method tstr v_method; lvar _host tstr v_host;
               lvar _e teng v_e; lvar _le teng v_le; gvars gvs)
        SEP (obuf d L (W3 ++ vv);
             data_at Tsh teng (eng_val (g_ev (offset_val (32 + a) vp)
                (offset_val (Zlength (W3 ++ vv)) d) (offset_val cap d) r false)) v_e;
             data_at sh tcopy (f_c f, vl (Zlength (S.ekey e))) vp;
             bytes_at sh (S.ekey e) (offset_val 16 vp); vents_rep sh f es1 vcp;
             data_at sh tvarc (f_v f, vl (S.eidx e)) (offset_val (16 + a) vp);
             data_at sh (tptr tvfun) nullval (offset_val (32 + a) vp);
             vents_rep sh f es2' (offset_val (vsize e) vp); Fr;
             data_at Tsh teng (eng_val (g_len (offset_val (40 * Zlength (es1 ++ [e])) lcp) r)) v_le;
             lents_seg sh f es1 lcp;
             data_at sh tcopy (f_cl f, vl (Zlength (S.ekey e))) ip;
             data_at sh tvarc (f_vl f, vl (S.eidx e)) (offset_val 16 ip);
             data_at sh (tptr tlfun) nullval (offset_val 32 ip);
             lents_rep sh f es2' (offset_val 40 ip); func_ptr' copy_len_spec (f_cl f);
             func_ptr' (var_len_spec Rv gv) (f_vl f); func_ptr' copy_spec (f_c f);
             func_ptr' (var_spec Rv gv) (f_v f); Rv; ctx_vars Tsh c cln ich)).
      { Exists false. rewrite app_nil_r. unfold eng_val, g_ev. entailer!. }
      { Intros bb. destruct bb.
        - unfold eng_val, g_ev. eng_fields.
          forward.
          forward.
          forward_if; [exfalso; match goal with H : isptr (Vlong _) |- _ => exact H end|].
          forward.
          entailer!.
        - rewrite app_nil_r.
          sep_apply (var_cell sh (f_v f) (vl (S.eidx e)) (offset_val (16 + a) vp)). Intros.
          assert_PROP (isptr (f_v f)) as Pvf by entailer!.
          unfold eng_val, g_ev. eng_fields.
          forward. forward.
          forward_if; [|match goal with H : ?x = nullval |- _ => change x with (f_v f) in H; rewrite H in Pvf; exfalso; exact Pvf end].
          forward. forward.
          sep_apply (modus_ponens_wand (data_at sh (tptr tvfun) (f_v f) (offset_val (16 + a) vp)) (data_at sh tvarc (f_v f, vl (S.eidx e)) (offset_val (16 + a) vp))).
          match goal with |- context [data_at Tsh teng ?v v_e] => change v with (eng_val (g_ev (offset_val (16 + a) vp) (offset_val (Zlength W3) d) (offset_val cap d) r false)) end.
          sep_apply (obuf_room' L d W3 (vlen o) Fd ltac:(lia) ltac:(lia)). Intros.
          unfold ctx_vars.
          forward_call (v_e, g_ev (offset_val (16 + a) vp) (offset_val (Zlength W3) d) (offset_val cap d) r false, sh, f_v f, S.eidx e, c, Tsh, cln, ich, d, Zlength W3, cap).
          { unfold ctx_vars. cancel. }
          { nev. split; [auto | intros _]. fold o. unfold cap. repeat split; auto; rep_lia. }
          Exists true. nev. fold o. rewrite Hvv.
          fold vv. sep_apply (obuf_put' L d W3 vv Fd ltac:(lia)).
          rewrite <- Zlength_app.
          rewrite offset_offset_val. replace (16 + a + 16) with (32 + a) by lia.
          unfold eng_val, g_ev, ctx_vars. entailer!. }
      unfold eng_val, g_ev. eng_fields.
      forward. forward.
      assert (Hvip : force_val (sem_add_ptr_long tuchar (offset_val (32 + a) vp) (Vptrofs (Ptrofs.repr 8))) = offset_val (vsum (es1 ++ [e])) vcp).
      { change (Vptrofs (Ptrofs.repr 8)) with (vl 8). rewrite add_ptr_long by (auto; rep_lia). subst vp. rewrite !offset_offset_val, vsum_snoc. unfold vsize. fold a. f_equal. lia. }
      rewrite Hvip.
      forward.
      if_seq. forward_if; [dead|].
      set (W4 := W3 ++ vv).
      assert (HW4 : Zlength W4 = Zlength W3 + vlen o) by (subst W4; rewrite Zlength_app, Hvv; reflexivity).
      match goal with |- context [data_at Tsh teng ?v v_e] => change v with (eng_val (g_ev (offset_val (vsum (es1 ++ [e])) vcp) (offset_val (Zlength W4) d) (offset_val cap d) r false)) end.
      forward_call (v_e, g_ev (offset_val (vsum (es1 ++ [e])) vcp) (offset_val (Zlength W4) d) (offset_val cap d) r false, d, Zlength W4, cap, 2).
      unfold cap. rewrite HW4, HW3, HW2, HW1.
      if_seq. forward_if; [dead|].
      sep_apply (obuf_room1 L d W4 Fd ltac:(lia)). Intros.
      unfold eng_val, g_ev. eng_fields.
      forward. forward.
      replace (Zlength W + S.sum (S.ent_len (gv cln ich)) es1 + Zlength (S.ekey e) + 2 + vlen o) with (Zlength W4) by lia.
      forward.
      forward.
      rewrite ptr_step1 by auto.
      change (Vint (Int.zero_ext 8 (Int.zero_ext 8 (Int.repr 13)))) with (vz 13).
      fold (bytes_at Tsh W4 d).
      sep_apply (obuf_put1 L d W4 13 Fd ltac:(lia)).
      sep_apply (obuf_room1 L d (W4 ++ [13]) Fd ltac:(rewrite Zlength_app_1; lia)).
      Intros.
      rewrite Zlength_app_1.
      forward.
      forward.
      rewrite ptr_step1 by auto.
      change (Vint (Int.zero_ext 8 (Int.zero_ext 8 (Int.repr 10)))) with (vz 10).
      rewrite <- !(Zlength_app_1 W4 13).
      fold (bytes_at Tsh (W4 ++ [13]) d).
      sep_apply (obuf_put1 L d (W4 ++ [13]) 10 Fd ltac:(rewrite Zlength_app_1; lia)).
      assert (Hfin : W ++ flat_map (S.ent_line (gv cln ich)) (es1 ++ [e]) = (W4 ++ [13]) ++ [10]).
      { rewrite fm_snoc, app_assoc. fold W1. rewrite ent_line_cons by (fold o; auto). fold vv. subst W4 W3 W2. unfold S.line, S.colon_sp, S.crlf. rewrite <- !app_assoc. reflexivity. }
      assert (Hpos : Zlength W + S.sum (S.ent_len (gv cln ich)) (es1 ++ [e]) = Zlength (W4 ++ [13]) + 1).
      { rewrite sum_app. cbn [S.sum]. rewrite Hel, Zlength_app_1, HW4, HW3, HW2, HW1. lia. }
      Exists (es1 ++ [e]) es2'.
      rewrite Hfin, Hpos.
      rewrite lents_seg_snoc by auto. unfold lent_rep.
      change (offset_val (40 * Zlength es1) lcp) with ip.
      replace (offset_val (40 * Zlength (es1 ++ [e])) lcp) with (offset_val 40 ip) by (subst ip; rewrite offset_offset_val, Zlength_app, Zlength_cons, Zlength_nil; f_equal; lia).
      rewrite vents_snoc by auto. unfold vent_rep. fold vp. fold a.
      replace (offset_val (vsum (es1 ++ [e])) vcp) with (offset_val (vsize e) vp) by (subst vp; rewrite offset_offset_val, vsum_snoc; reflexivity).
      unfold eng_val, g_len, g_ev, bv. eng_fields.
      entailer!.
      rewrite <- app_assoc. reflexivity.
  - unfold fps_rep, normal_ret_assert. cbn [RA_normal]. entailer!.
Qed.

End Vals.
