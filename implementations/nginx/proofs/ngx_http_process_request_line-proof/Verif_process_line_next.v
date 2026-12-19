(** * ngx_http_process_request_line, part: post-next (the version test and
    what follows, lines 1205-1232) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_parts.

Set Printing Depth 300.
Section Next.
Context {Espec : OracleKind}.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (t : Z) (rd_msg rd_act : val) (F0 : fx) (S0 : xs) (mi : st) (gv : globals)
          (tr : list ev) (hp pp : val).
Local Notation Delta :=
  (func_tycontext f_ngx_http_process_request_line Vprog (Gprog rec CONF t rd_msg rd_act) nil).
Local Notation BRKA := (BRK rec CONF t rd_msg rd_act F0 S0 mi gv tr hp pp).

Lemma next_block F S ver Eacc hv pw X sb :
  f_r F = f_r F0 -> f_c F = f_c F0 -> f_rev F = f_rev F0 -> f_fp F = f_fp F0 -> f_sc F = f_sc F0 ->
  (forall E fin, Next F gv S ver E fin -> RUN t rd_msg rd_act F0 S0 mi gv (Eacc ++ E) fin) ->
  p_ver (x_P S) = vl ver -> 0 <= ver <= Int64.max_unsigned ->
  (exists sl sd, l_srv (x_L S) = (vl sl, sd)) ->
  isptr (f_pool F) -> p_state (x_P S) = vl 0 -> hdr_buf S sb -> len_ok S ->
  semax Delta
    (PROPx [] (LOCALx (LOCS F gv hp pp)
      (SEPx (rec (tr ++ Eacc) :: REQ F S :: junk X :: data_at Tsh t_str hv hp ::
             data_at Tsh tushort pw pp :: FR rec CONF F gv))))
    s_next (BR FF BRKA).
Proof.
  intros HFr HFc HFv HFp HFs K Hver Hvr (sl & sd & Hsrv) Hpool Hst0 Hbuf Hlen.
  unfold s_next, LOCS, FR, BR. abbreviate_semax.
  unfold REQ at 1. unfold REQL at 1. unfold GLOB. simpl fold_right_sepcon. simpl app. Intros.
  rewrite Hver. forward.
  forward_if.
  - (* HTTP/0.9 *)
    assert (V9 : ver < 1000).
    { rewrite !Int64.unsigned_repr in H by rep_lia. lia. }
    rewrite Hsrv. forward.
    destruct (eq_dec (vl sl) (vl 0)) as [Z0 | Z0].
    + (* no host yet: ngx_http_set_virtual_server(r, &r->headers_in.server) *)
      forward_if (EX rcv : Z, EX lv : Z,
        PROP (Int64.min_signed <= rcv <= Int64.max_signed)
        LOCAL (temp _t'7 (bool2val (Int64.cmp Ceq (Int64.repr rcv) (Int64.repr (- (1)))));
               temp _r (f_r F); temp _c (f_c F); temp _rev (f_rev F);
               lvar _port tushort pp; lvar _host t_str hp; gvars gv)
        (SEPx (rec (tr ++ Eacc ++ [EvVS (l_srv (x_L S)) rcv]) ::
             (if rcv =? NGX_ERROR then emp else REQ (with_lvl F lv) S * junk X) ::
             data_at Tsh t_str hv hp :: data_at Tsh tushort pw pp :: FR rec CONF F gv))).
      * assert_PROP (field_compatible t_req (DOT _headers_in DOT _server) (f_r F)) by entailer!.
        forward_call (F, S, field_address t_req (DOT _headers_in DOT _server) (f_r F),
                      l_srv (x_L S), true, X, tr ++ Eacc, gv).
        { req_unf. rewrite Hsrv, Hver. cancel. }
        Intros vret. destruct vret as [rcv lv]. cbn [fst snd] in *. forward.
        Exists rcv lv. unfold FR, GLOB; simpl app. rewrite <- app_assoc. entailer!!.
      * exfalso. apply H0. unfold vl in Z0. congruence.
      * Intros rcv lv. unfold FR, GLOB; simpl app.
        destruct (Z.eq_dec rcv NGX_ERROR) as [Er | Er].
        -- rewrite Er. simpl (NGX_ERROR =? NGX_ERROR). unfold NGX_ERROR.
           forward_if; [| exfalso; congruence].
           forward. unfold BRK.
           Exists (Eacc ++ [EvVS (l_srv (x_L S)) (-1)]) (@None xs) hv pw.
           unfold LOCS, FR, GLOB, fin_at; simpl app. rewrite <- ?HFr, <- ?HFc, <- ?HFv, <- ?HFp, <- ?HFs. rewrite app_assoc. entailer!!.
           apply K. apply next_09_vs_error; [exact V9 | unfold hlen; rewrite Hsrv; exact Z0].
        -- assert (Ne : rcv =? NGX_ERROR = false) by (apply Z.eqb_neq; exact Er).
           rewrite Ne.
           forward_if; [exfalso; apply Er; unfold NGX_ERROR;
             apply Int64.same_if_eq in H1; apply (f_equal Int64.signed) in H1; rewrite !Int64.signed_repr in H1 by rep_lia; lia|].
           forward_call (with_lvl F lv, S, X, tr ++ Eacc ++ [EvVS (l_srv (x_L S)) rcv], gv);
             [change (f_sc (with_lvl F lv)) with (f_sc F); cancel|].
           change (f_sc (with_lvl F lv)) with (f_sc F).
           forward. unfold BRK.
           Exists (Eacc ++ [EvVS (l_srv (x_L S)) rcv; EvProcess S]) (@None xs) hv pw.
           unfold LOCS, FR, GLOB, fin_at; simpl app. rewrite <- ?HFr, <- ?HFc, <- ?HFv, <- ?HFp, <- ?HFs.
           replace ((tr ++ Eacc ++ [EvVS (l_srv (x_L S)) rcv]) ++ [EvProcess S])
             with (tr ++ Eacc ++ [EvVS (l_srv (x_L S)) rcv; EvProcess S])
             by (rewrite <- !app_assoc; reflexivity).
           entailer!!.
           apply K. apply next_09_vs; [exact V9 | unfold hlen; rewrite Hsrv; exact Z0 | exact Er].
    + (* a host already *)
      forward_if (PROP () LOCAL (temp _t'7 (Vint Int.zero);
               temp _r (f_r F); temp _c (f_c F); temp _rev (f_rev F);
               lvar _port tushort pp; lvar _host t_str hp; gvars gv)
        SEP (rec (tr ++ Eacc); REQ F S; junk X; data_at Tsh t_str hv hp;
               data_at Tsh tushort pw pp; func_ptr' (recv_spec rec) (f_fp F); CONF (f_sc F) gv;
               fold_right_sepcon (GLOB gv))).
      * exfalso. apply Z0. unfold vl. f_equal. exact H0.
      * forward. entailer!!. req_unf. rewrite Hsrv, Hver. cancel.
      * unfold GLOB. simpl fold_right_sepcon. Intros.
        forward_if. { exfalso. lia. }
        forward_call (F, S, X, tr ++ Eacc, gv).
        forward. unfold BRK.
        Exists (Eacc ++ [EvProcess S]) (@None xs) hv pw.
        unfold LOCS, FR, GLOB, fin_at; simpl app. rewrite <- ?HFr, <- ?HFc, <- ?HFv, <- ?HFp, <- ?HFs. rewrite app_assoc. entailer!!.
        apply K. apply next_09; [exact V9 | unfold hlen; rewrite Hsrv; exact Z0].
  - (* HTTP/1.0 and later *)
    assert (V1 : 1000 <= ver).
    { rewrite !Int64.unsigned_repr in H by rep_lia. lia. }
    forward.
    assert_PROP (field_compatible t_req (DOT _headers_in DOT _headers) (f_r F)) by entailer!.
    sep_apply (field_at_data_at Tsh t_req (DOT _headers_in DOT _headers) (l_list (x_L S)) (f_r F)).
    forward_call (field_address t_req (DOT _headers_in DOT _headers) (f_r F), f_pool F, 20, 56,
                  l_list (x_L S)).
    Intros vret. destruct vret as [[rc e] v]. simpl fst in *; simpl snd in *.
    match goal with Hx : _ \/ rc = -1 |- _ => destruct Hx as [(-> & Pe & ->) | ->] end.
    + simpl (0 =? 0).
      forward_if; [exfalso; congruence|].
      unfold conn_at, log_at, ev_at. Intros. forward. forward. forward.
      rewrite <- (field_at_data_at Tsh t_req [StructField _headers; StructField _headers_in]
        (list_ok_val (field_address t_req [StructField _headers; StructField _headers_in] (f_r F)) (f_pool F) e 20 56)
        (f_r F)).
      set (lv := list_ok_val (field_address t_req [StructField _headers; StructField _headers_in] (f_r F))
                   (f_pool F) e 20 56).
      set (S' := act_set (list_set S lv) (gv ___stringlit_7) (gv _ngx_http_process_request_headers)).
      sep_apply (func_ptr'_dup (recv_spec rec) (f_fp F)).
      forward_call (F, S', e, sb, X ++ [(e, 20 * 56)], tr ++ Eacc, gv).
      { rewrite junk_snoc. req_unf. rewrite Hver. cancel. }
      { apply in_or_app; right; left; reflexivity. }
      forward. unfold BRK.
      Exists (Eacc ++ [EvHeaders S']) (@None xs) hv pw.
      unfold LOCS, FR, GLOB, fin_at; simpl app. rewrite <- ?HFr, <- ?HFc, <- ?HFv, <- ?HFp, <- ?HFs. rewrite app_assoc. entailer!!.
      apply K. apply next_headers; [exact V1 | exact Pe].
    + simpl (-1 =? 0).
      forward_if; [|exfalso; congruence].
      assert (Hf : data_at Tsh t_list v (field_address t_req [StructField _headers; StructField _headers_in] (f_r F))
                   |-- field_at Tsh t_req [StructField _headers; StructField _headers_in] v (f_r F))
        by (rewrite field_at_data_at; apply derives_refl).
      sep_apply Hf.
      forward_call (F, list_set S v, X, 500, tr ++ Eacc).
      { req_unf. rewrite Hver. cancel. }
      forward. unfold BRK.
      Exists (Eacc ++ [EvClose 500 (list_set S v)]) (@None xs) hv pw.
      unfold LOCS, FR, GLOB, fin_at; simpl app. rewrite <- ?HFr, <- ?HFc, <- ?HFv, <- ?HFp, <- ?HFs. rewrite app_assoc. entailer!!.
      apply K. apply next_list_error. exact V1.
Qed.

End Next.
