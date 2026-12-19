(** * VST proof: ngx_http_request_body_length_filter (nginx-1.31.10). *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel ngx_http_request_body_filters RbDefs RbChainLib RbSpecLength Verif_rb_length_defs Verif_rb_length_tail.
Local Open Scope logic.

Section V.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

Lemma body_length :
  semax_body Vprog (Gprog ST PASSED) f_ngx_http_request_body_length_filter (length_spec ST PASSED).
Proof.
  start_function.
  destruct H as (Hcln & Hchk & Hnb & Hlc & Hrbp & Hpool).
  rename H0 into Hrbn, H1 into Hrest, H2 into Hrmax, H3 into Hrecv, H4 into HL, H5 into Hh1, H6 into Hh2.
  unfold rq_val, rb_val. forward. forward. forward.
  forward.
  forward_if (EX f : val, EX O : list olink, EX ll : val,
    PROP (map o_buf O = linit (rb_rest rbv) (q_cln rv))
    LOCAL (temp _rb (q_rb rv); temp _r r; temp _in (inext L); lvar _out (tptr tchain) v_out;
           temp _ll ll; gvars gv)
    SEP (data_at Tsh treq (rq_val rv) r; data_at Tsh trb (rbat rbv (lrest1v rv rbv) f) (q_rb rv);
         ST f (rb_busy rbv); ilseg shl L nullval; ibufs (ipos0 L); mems shm (imem L);
         oseg O v_out ll; data_at Tsh (tptr tchain) nullval ll;
         data_at Ers (tptr tfilter) fp (gv _ngx_http_top_request_body_filter);
         func_ptr' (filter_pt_spec ST PASSED) fp;
         ghost_var gsh1 (h ++ repeat (EAlloc true) (Z.to_nat (Zlength O))) g)).
  - (* first call *)
    match goal with H : Int64.eq _ _ = true |- _ => rename H into E1 end.
    apply Int64.same_if_eq in E1. apply (f_equal Int64.signed) in E1.
    change (Int.signed (Int.neg (Int.repr 1))) with (-1) in E1.
    rewrite !Int64.signed_repr in E1 by (unfold rbat; rep_lia).
    forward. forward. forward.
    forward_if.
    + (* content_length_n == 0: the end-of-body marker *)
      match goal with H : Int64.repr (q_cln rv) = Int64.zero |- _ => rename H into E2 end.
      apply (f_equal Int64.signed) in E2. rewrite Int64.signed_repr in E2 by rep_lia.
      change (Int64.signed Int64.zero) with 0 in E2.
      forward.
      assert_PROP (field_compatible trb (DOT _free) (q_rb rv)) by entailer!.
      rewrite rb_split. Intros.
      forward_call (q_pool rv, field_address trb (DOT _free) (q_rb rv), rb_free rbv, rb_busy rbv, h, g).
      Intros vret. destruct vret as [[tl bp] f2]. cbn [fst snd].
      forward.
      forward_if.
      { destruct (eq_dec tl nullval); [subst; entailer!|].
        apply denote_tc_test_eq_split; [|auto with valid_pointer]. entailer!. }
      { (* allocation failed *)
        subst tl. rewrite if_true by auto. rewrite alloc_ev_false.
        assert (Hli : linit (rb_rest rbv) (q_cln rv) = [lastbuf]).
        { unfold linit. rewrite E1, E2. reflexivity. }
        forward.
        Exists NGX_HTTP_INTERNAL_SERVER_ERROR 0 f2 (rb_busy rbv) (@nil (list byte)) (@nil olink).
        pose proof (louts_len rv rbv L gv) as Hlen. rewrite Hli in Hlen.
        pose proof (Zlength_nonneg (lplanr rv rbv L gv)). change (Zlength [lastbuf]) with 1 in Hlen.
        rewrite (lrestk_j _ _ _ _ 0 0) by apply ljk_0.
        rewrite (lposk_j _ _ _ _ 0 0) by apply ljk_0.
        rewrite ltrace_fail by lia.
        rewrite (proj2 (Z.eqb_neq 0 _)) by lia.
        rewrite sublist_nil_ib, ipos0_sublist_all. simpl sublist. 
        unfold rb_val, lrest1. rewrite E1. simpl Z.eqb. cbv iota. rewrite rb_split.
        simpl repeat. simpl plast. simpl combine. simpl ochain. unfold vl.
        cbn [rb_rest rb_recv rb_free rb_busy rb_ch]. entailer!. simpl app. cancel. }
      match goal with H : tl <> nullval |- _ => rename H into Htl end.
      rewrite if_false by auto. rewrite alloc_ev_true by auto. Intros.
      rewrite chain_split. Intros.
      forward.
      forward_call bp.
      forward. forward. forward.
      Exists f2 [mkol tl bp lastbuf] (field_address tchain (DOT _next) tl).
      unfold rq_val, rbat, rb_val, lrest1v, lrest1, linit. rewrite E1, E2. simpl Z.eqb. cbv iota.
      cbn [rb_rest rb_recv rb_free rb_busy rb_ch]. rewrite rb_split. simpl oseg.
      unfold buf_val, zbuf, lastbuf. cbn [b_pos b_last b_start b_end b_tag b_temp b_flush b_lb fst snd].
      entailer!.
    + match goal with H : Int64.repr (q_cln rv) <> Int64.repr 0 |- _ => rename H into E2 end.
      assert (E2' : q_cln rv <> 0) by (intro X; apply E2; rewrite X; reflexivity).
      forward.
      Exists (rb_free rbv) (@nil olink) v_out.
      unfold rq_val, rbat, rb_val, lrest1v, lrest1, linit. rewrite E1.
      rewrite (proj2 (Z.eqb_neq _ _) E2'). simpl Z.eqb. simpl andb. cbv iota.
      cbn [rb_rest rb_recv rb_free rb_busy rb_ch]. simpl oseg. simpl repeat. rewrite app_nil_r.
      entailer!.
  - match goal with H : Int64.repr (rb_rest rbv) <> _ |- _ => rename H into E1 end.
    assert (E1' : rb_rest rbv <> -1) by (intro X; apply E1; rewrite X; reflexivity).
    forward.
    Exists (rb_free rbv) (@nil olink) v_out.
    unfold rq_val, rbat, rb_val, lrest1v, lrest1, linit.
    rewrite (proj2 (Z.eqb_neq _ _) E1'). simpl andb. cbv iota.
    cbn [rb_rest rb_recv rb_free rb_busy rb_ch]. simpl oseg. simpl repeat. rewrite app_nil_r.
    destruct rbv. entailer!.
  - Intros f0 O0 ll0.
    pose proof (louts_ok rv rbv L gv h Hrest HL Hh1 Hh2) as [Hok Hcnt].
    assert (R1 : 0 <= lrest1v rv rbv <= Int64.max_signed).
    { unfold lrest1v, lrest1. destruct (Z.eqb_spec (rb_rest rbv) (-1)); lia. }
    forward_loop (EX j : Z, EX f : val, EX O : list olink, EX ll : val,
      PROP (0 <= j <= Zlength (lplanr rv rbv L gv);
            map o_buf O = linit (rb_rest rbv) (q_cln rv) ++ map pbuf (sublist 0 j (lplanr rv rbv L gv));
            0 <= plast (sublist 0 j (lplanr rv rbv L gv)) (lrest1v rv rbv) <= Int64.max_signed)
      LOCAL (temp _rb (q_rb rv); temp _r r; temp _cl (inext (sublist j (Zlength L) L));
             lvar _out (tptr tchain) v_out; temp _ll ll; gvars gv)
      SEP (data_at Tsh treq (rq_val rv) r;
           data_at Tsh trb (rbat rbv (plast (sublist 0 j (lplanr rv rbv L gv)) (lrest1v rv rbv)) f) (q_rb rv);
           ST f (rb_busy rbv); ilseg shl L nullval;
           ibufs (combine (sublist 0 j L) (sublist 0 j (map ppos (lplanr rv rbv L gv))) ++
                  ipos0 (sublist j (Zlength L) L));
           mems shm (imem L); oseg O v_out ll; data_at Tsh (tptr tchain) nullval ll;
           data_at Ers (tptr tfilter) fp (gv _ngx_http_top_request_body_filter);
           func_ptr' (filter_pt_spec ST PASSED) fp;
           ghost_var gsh1 (h ++ repeat (EAlloc true) (Z.to_nat (Zlength O))) g))
    continue: (EX j : Z, EX f : val, EX O : list olink, EX ll : val,
      PROP (0 <= j < Zlength (lplanr rv rbv L gv); j < Zlength L;
            map o_buf O = linit (rb_rest rbv) (q_cln rv) ++ map pbuf (sublist 0 (j + 1) (lplanr rv rbv L gv));
            0 <= plast (sublist 0 (j + 1) (lplanr rv rbv L gv)) (lrest1v rv rbv) <= Int64.max_signed)
      LOCAL (temp _rb (q_rb rv); temp _r r; temp _cl (i_link (Znth j L));
             lvar _out (tptr tchain) v_out; temp _ll ll; gvars gv)
      SEP (data_at Tsh treq (rq_val rv) r;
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
           ghost_var gsh1 (h ++ repeat (EAlloc true) (Z.to_nat (Zlength O))) g))%assert
    break: (EX j : Z, EX f : val, EX O : list olink, EX ll : val,
      PROP (j = Zlength (lplanr rv rbv L gv);
            map o_buf O = linit (rb_rest rbv) (q_cln rv) ++ map pbuf (sublist 0 j (lplanr rv rbv L gv));
            0 <= plast (sublist 0 j (lplanr rv rbv L gv)) (lrest1v rv rbv) <= Int64.max_signed)
      LOCAL (temp _rb (q_rb rv); temp _r r; lvar _out (tptr tchain) v_out; temp _ll ll; gvars gv)
      SEP (data_at Tsh treq (rq_val rv) r;
           data_at Tsh trb (rbat rbv (plast (sublist 0 j (lplanr rv rbv L gv)) (lrest1v rv rbv)) f) (q_rb rv);
           ST f (rb_busy rbv); ilseg shl L nullval;
           ibufs (combine (sublist 0 j L) (sublist 0 j (map ppos (lplanr rv rbv L gv))) ++
                  ipos0 (sublist j (Zlength L) L));
           mems shm (imem L); oseg O v_out ll; data_at Tsh (tptr tchain) nullval ll;
           data_at Ers (tptr tfilter) fp (gv _ngx_http_top_request_body_filter);
           func_ptr' (filter_pt_spec ST PASSED) fp;
           ghost_var gsh1 (h ++ repeat (EAlloc true) (Z.to_nat (Zlength O))) g))%assert.
    + (* entry *)
      forward. Exists 0 f0 O0 ll0.
      rewrite !sublist_nil. cbn [plast combine app]. rewrite app_nil_r, sublist_same by auto.
      entailer!.
    + (* body *)
      Intros j f O ll.
      match goal with H : 0 <= j <= Zlength (lplanr rv rbv L gv) |- _ => rename H into HO end.
      match goal with H : map o_buf O = _ |- _ => rename H into Hrj end.
      match goal with H : 0 <= plast _ _ <= _ |- _ => rename H into Hr3 end.
      assert (HjL : j <= Zlength L) by (pose proof (lplanr_len rv rbv L gv); lia).
      assert_PROP (j < Zlength L -> isptr (inext (sublist j (Zlength L) L))) as Hcl.
      { destruct (Z_lt_le_dec j (Zlength L)) as [Hlt|Hge]; [|entailer!; lia].
        rewrite (ilseg_focus shl L j) by lia. rewrite (sub_cons L j) by lia.
        unfold inext; cbn [inext']. entailer!. }
      forward_if.
      { apply denote_tc_test_eq_split; [|auto with valid_pointer].
        sep_apply (ilseg_valid shl L j SH ltac:(lia)). apply sepcon_valid_pointer1, derives_refl. }
      2:{ (* cl == NULL: the end of the input *)
        assert (j = Zlength L).
        { destruct (Z_lt_le_dec j (Zlength L)) as [Hlt|]; [|lia].
          specialize (Hcl Hlt). unfold inext, inext' in Hcl.
          match goal with H : _ = nullval |- _ => rewrite H in Hcl end.
          contradiction. }
        forward. Exists j f O ll. entailer!.
        unfold lplanr in *. symmetry. apply lplan_end; auto. }
      assert (Hlt : j < Zlength L).
      { destruct (Z.eq_dec j (Zlength L)) as [E|]; [|lia].
        match goal with H : isptr _ |- _ => rename H into Ht end.
        rewrite E, sublist_nil in Ht. contradiction. }
      set (rj := plast (sublist 0 j (lplanr rv rbv L gv)) (lrest1v rv rbv)) in *.
      unfold rbat, rb_val. cbn [rb_rest rb_recv rb_free rb_busy rb_ch].
      forward.
      forward_if.
      { (* rest == 0: the body is complete *)
        match goal with H : Int64.repr rj = _ |- _ => rename H into E end.
        apply (f_equal Int64.signed) in E. rewrite Int64.signed_repr in E by rep_lia.
        change (Int64.signed (Int64.repr (Int.signed (Int.repr 0)))) with 0 in E.
        forward. Exists j f O ll. unfold rbat, rb_val. entailer!.
        change (Int64.signed Int64.zero) with 0 in E. symmetry. apply lplan_stop; auto. }
      match goal with H : Int64.repr rj <> _ |- _ => rename H into E end.
      assert (Erj : rj <> 0) by (intro X; apply E; rewrite X; reflexivity).
      destruct (lplan_step (vi (q_nb rv)) (gv _ngx_http_rb_tag) (lrest1v rv rbv) L j HO Hlt Erj)
        as [HjP HZ].
      change (lplan (lrest1v rv rbv) L (vi (q_nb rv)) (gv _ngx_http_rb_tag)) with (lplanr rv rbv L gv) in HjP, HZ.
      assert (Ecl : inext (sublist j (Zlength L) L) = i_link (Znth j L)) by (rewrite (sub_cons L j) by lia; reflexivity).
      rewrite Ecl.
      rewrite (ilseg_focus shl L j) by lia. rewrite (ibufs_focus L _ j) by lia. Intros.
      freeze FR := (ilseg shl (sublist 0 j L) _) (ilseg shl (sublist (j + 1) (Zlength L) L) _)
        (ibufs (combine _ _)) (ibufs (ipos0 _)) (mems _ _) (oseg _ _ _) (data_at Ers _ _ _)
        (func_ptr' _ _).
      forward.
      assert_PROP (field_compatible trb (DOT _free) (q_rb rv)) by entailer!.
      rewrite rb_split. Intros.
      forward_call (q_pool rv, field_address trb (DOT _free) (q_rb rv), f, rb_busy rbv,
                    h ++ repeat (EAlloc true) (Z.to_nat (Zlength O)), g).
      Intros vret. destruct vret as [[tl bp] f2]. cbn [fst snd].
      forward.
      forward_if.
      { destruct (eq_dec tl nullval); [subst; entailer!|].
        apply denote_tc_test_eq_split; [|auto with valid_pointer]. entailer!. }
      { (* allocation failed *)
        subst tl. rewrite if_true by auto. rewrite alloc_ev_false.
        forward. thaw FR.
        assert (Ek : Zlength O = Zlength (linit (rb_rest rbv) (q_cln rv)) + j).
        { rewrite <- (Zlength_map _ _ o_buf), Hrj, Zlength_app, Zlength_map, Zlength_sublist by lia. lia. }
        pose proof (louts_len rv rbv L gv). pose proof (linit_len (rb_rest rbv) (q_cln rv)).
        Exists NGX_HTTP_INTERNAL_SERVER_ERROR (Zlength O) f2 (rb_busy rbv) (@nil (list byte)) O.
        rewrite (lrestk_j _ _ _ _ _ j) by (rewrite Ek; apply ljk_j; lia).
        rewrite (lposk_j _ _ _ _ _ j) by (rewrite Ek; apply ljk_j; lia).
        rewrite ltrace_fail by lia.
        rewrite (proj2 (Z.eqb_neq _ _)) by lia.
        rewrite <- sublist_map, (ibufs_focus L _ j) by lia.
        rewrite (ilseg_focus shl L j) by lia.
        rewrite app_assoc, ZtoNat_Zlength.
        sep_apply (oseg_close O v_out ll).
        unfold rb_val. cbn [rb_rest rb_recv rb_free rb_busy rb_ch]. rewrite rb_split.
        entailer!. apply derives_refl. }
      match goal with H : tl <> nullval |- _ => rename H into Htl end.
      rewrite if_false by auto. rewrite alloc_ev_true by auto. Intros.
      rewrite chain_split. Intros.
      thaw FR.
      eapply semax_pre;
        [|apply (len_tail_ok ST PASSED gv r shl shm L rv rbv fp h g v_out j rj f2 O ll tl bp
                   SH (conj Hcln (conj Hchk (conj Hnb (conj Hlc (conj Hrbp Hpool))))) Hrbn Hrecv HL HO Hlt HjP HZ Hr3 Erj Hrj Htl)].
      entailer!.
    + (* cl = cl->next *)
      apply extract_exists_pre; intro j1. apply extract_exists_pre; intro f1.
      apply extract_exists_pre; intro O1. apply extract_exists_pre; intro ll1.
      Intros.
      assert_PROP (is_pointer_or_null (inext (sublist (j1 + 1) (Zlength L) L))).
      { sep_apply (ilseg_ptr shl (sublist (j1 + 1) (Zlength L) L) SH). entailer!. }
      forward.
      Exists (j1 + 1) f1 O1 ll1. rewrite (ilseg_focus shl L j1) by lia. entailer!.
    + (* after the loop *)
      apply extract_exists_pre; intro j. apply extract_exists_pre; intro f.
      apply extract_exists_pre; intro O. apply extract_exists_pre; intro ll.
      Intros. subst j.
      match goal with H : map o_buf O = _ |- _ => rename H into HO end.
      rewrite sublist_same in HO by auto. fold (louts rv rbv L gv) in HO.
      sep_apply (oseg_close O v_out ll). Intros.
      assert_PROP (is_pointer_or_null (onext O)) by (sep_apply (ochain_ptr O (onext O)); entailer!).
      forward. forward.
      unfold rbat.
      forward_call (r, onext O, rv,
                    mkrb (plast (sublist 0 (Zlength (lplanr rv rbv L gv)) (lplanr rv rbv L gv)) (lrest1v rv rbv))
                         (rb_recv rbv) f (rb_busy rbv) (rb_ch rbv),
                    O, imem L, shm, h ++ repeat (EAlloc true) (Z.to_nat (Zlength O)), g).
      { cbn [rb_free rb_busy]. cancel. }
      { split.
        - apply (proj1 (Forall_map buf_ok o_buf O)). rewrite HO. exact Hok.
        - rewrite lbs_allocs, HO. lia. }
      Intros vret. destruct vret as [[rc f3] m']. cbn [fst snd] in *.
      forward.
      match goal with H : rc = NGX_OK \/ _ |- _ => rename H into Hrc end.
      match goal with H : map (@Zlength byte) m' = _ |- _ => rename H into Hm' end.
      unfold rb_val, set_free, rq_val. cbn [rb_rest rb_recv rb_free rb_busy rb_ch].
      forward.
      assert_PROP (field_compatible trb (DOT _free) (q_rb rv)) by entailer!.
      assert_PROP (field_compatible trb (DOT _busy) (q_rb rv)) by entailer!.
      rewrite rb_split. Intros.
      forward_call (q_pool rv, field_address trb (DOT _free) (q_rb rv),
                    field_address trb (DOT _busy) (q_rb rv), v_out, gv _ngx_http_rb_tag,
                    f3, rb_busy rbv, onext O,
                    (h ++ repeat (EAlloc true) (Z.to_nat (Zlength O))) ++ [ECall (map o_buf O) (imem L) rc], g).
      Intros vret. destruct vret as [f4 bz4]. cbn [fst snd].
      forward.
      assert (Ek : Zlength O = Zlength (louts rv rbv L gv)) by (rewrite <- HO, Zlength_map; reflexivity).
      pose proof (louts_len rv rbv L gv). pose proof (linit_len (rb_rest rbv) (q_cln rv)).
      pose proof (Zlength_nonneg (lplanr rv rbv L gv)).
      Exists rc (Zlength O) f4 bz4 m' (@nil olink).
      rewrite (lrestk_j _ _ _ _ _ (Zlength (lplanr rv rbv L gv))) by (rewrite Ek, louts_len; apply ljk_j; lia).
      rewrite (lposk_j _ _ _ _ _ (Zlength (lplanr rv rbv L gv))) by (rewrite Ek, louts_len; apply ljk_j; lia).
      rewrite ltrace_done by lia. rewrite Ek, Z.eqb_refl, <- sublist_map, <- HO.
      rewrite <- !app_assoc. simpl app.
      unfold rb_val, rq_val. cbn [rb_rest rb_recv rb_free rb_busy rb_ch]. rewrite rb_split.
      simpl ochain.
      entailer!.
      unfold lrest1v. rewrite length_map. cancel.
Qed.
End V.
