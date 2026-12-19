(** * ngx_http_process_request_header: from the Host check to the end *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib VsDefs VsSetDefs PrhVsConf.
From NginxFV Require VsHash.
From NginxFV Require Import SpecPrhHeader.
From NginxFV Require Import ngx_http_process_request_header PrhVsLayout PrhDefs PrhLemmas PrhRest
  Verif_prh_rest2.

Section TeChk.
Variable RQ : val -> list ev -> mpred.
Variable REG : val -> mpred.
Variable LG : val -> mpred.
Context {Espec : OracleKind}.
Variables (gv : globals) (shw shq sh sh_ro : share) (r : val) (V : rview)
  (p_host p_cl p_te p_ka p_srv : val) (x : prh_in) (ci : Z) (arr : list val)
  (h1 : list ev) (FR : mpred).
Hypotheses (SHW : writable_share shw) (SHQ : readable_share shq) (SH : readable_share sh)
  (SHR : readable_share sh_ro) (VALID : prh_in_valid x)
  (AC : 0 <= in_allow_connect x <= Int.max_unsigned) (CI : 0 <= ci < Zlength arr)
  (LS : log_strings_ok gv)
  (FCV : @field_compatible VsHash.CompSpecs treq [] r) (FCP : field_compatible treq [] r)
  (Hvs_pass : andb (in_server_len x =? 0) (negb (in_vs_ok x)) = false).

Local Definition S1 (cl ch : Z) (hq : list ev) :=
  rest_sep RQ LG gv shw shq sh sh_ro r V p_host p_cl p_te p_ka p_srv x ci arr
    cl (in_keep_alive_n x) ch hq FR.

Lemma prh_te_chk_ok (Hhost_pass : andb (negb (in_has_host x)) (NGX_HTTP_VERSION_10 <? in_http_version x) = false) (Hcl_err_false : cl_err x = false) (Hcl_n1_rep : Int64.min_signed <= cl_n1 x <= Int64.max_signed)
  (te_bs : list byte) (Ete : in_transfer_encoding x = Some te_bs)
  (Hver_ge11 : (in_http_version x <? NGX_HTTP_VERSION_11) = false) :
  semax (func_tycontext f_ngx_http_process_request_header Vprog (Gprog RQ REG LG) nil)
    (PROPx [] (LOCALx [temp _t'5 (Val.of_bool (is_chunked te_bs)); temp _r r; gvars gv]
      (SEPx (S1 (cl_n1 x) (in_chunked x) h1))))
    prh_te_chk
    (overridePost
       (PROPx [te_ok x; 0 <= chunked1 x <= Int.max_unsigned]
          (LOCALx [temp _r r; gvars gv] (SEPx (S1 (cl_n1 x) (chunked1 x) h1))))
       (frame_ret_assert
          (function_body_ret_assert tlong
             (rest_post RQ LG gv shw shq sh sh_ro r V p_host p_cl p_te p_ka p_srv x ci arr h1 FR))
          (stackframe_of f_ngx_http_process_request_header))).
Proof.
  pose proof VALID as VALID'.
  destruct VALID' as [Hsrv_len [Hver [Hcln [Hchk [Hct [Hkan Hmeth]]]]]].
  pose proof LS as LS'.
  destruct LS' as [Hs1 [Hs2 [Hs3 [Hs5 [Hs6 [Hs7 [Hs8 Hs9]]]]]]].
  unfold rest_post. unfold prh_te_chk. simplify_func_tycontext. abbreviate_semax.
  unfold S1, rest_sep.
  assert_PROP (isptr (rv_clog V)) as Hclog by entailer!.
  assert_PROP (is_pointer_or_null p_cl /\ (in_content_length x = None <-> p_cl = nullval)) as Hcl_facts.
  { sep_apply (opt_header_rep_local_facts sh_ro p_cl (in_content_length x)); auto; entailer!. }
  destruct Hcl_facts as [Hcl_ptr Hcl_iff].
  sep_apply (derives_refl' _ _ (f_equal (opt_header_rep sh_ro p_te) Ete)).
  sep_apply (derives_refl' _ _ (opt_header_rep_Some_eq sh_ro p_te te_bs)).
  Intros te_h te_k te_vdata te_lck te_nxt.
    forward_if (PROPx [is_chunked te_bs = true; in_content_length x = None]
                (LOCALx [temp _r r; gvars gv]
                  (SEPx (S1 (cl_n1 x) 1 h1)))).
    { destruct (is_chunked te_bs) eqn:Echk; [| discriminate].
      forward.
      forward_if (PROPx [in_content_length x = None]
                  (LOCALx [temp _r r; gvars gv]
                    (SEPx (S1 (cl_n1 x) (in_chunked x) h1)))).
      { destruct (in_content_length x) as [cl_bs |] eqn:Ecl.
        2: { exfalso; assert (Hp : p_cl = nullval) by (apply Hcl_iff; reflexivity);
             rewrite Hp in *; unfold nullval in *; simpl in *; try contradiction; try congruence; try discriminate. }
        forward. forward.
        rewrite (lit_cstring gv _ _ s_cl_te_nz).
        forward_call (7, rv_clog V, 0, gv ___stringlit_6, Ers, s_cl_te).
        rewrite <- (lit_cstring gv _ _ s_cl_te_nz).
        sep_apply (fold_reqb shw shq r V FCV FCP).
        forward_call (r, h1, 400, shw, shq, V).
        forward.
        unfold rest_post, spec_process_request_header.
        rewrite Hvs_pass, Hhost_pass.
        unfold cl_err, cl_n1 in *. rewrite Ecl in *.
        rewrite Hcl_err_false, Ete, Hver_ge11, Echk. simpl_res. rewrite fin_evs_vs. simpl fin_evs. unfold NGX_HTTP_NOT_ALLOWED, NGX_HTTP_BAD_REQUEST, NGX_HTTP_NOT_IMPLEMENTED in *.
        try (sep_apply (opt_header_rep_Some sh_ro p_te te_h te_k te_vdata te_lck te_nxt te_bs); auto). try rewrite Ete.
        entailer!. }
      { assert (Ecl : in_content_length x = None) by (apply Hcl_iff; unfold nullval in *; auto; try reflexivity).
        forward. try (sep_apply (opt_header_rep_Some sh_ro p_te te_h te_k te_vdata te_lck te_nxt te_bs); auto).
        unfold S1, rest_sep. try rewrite Ete. entailer!. }
      Intros. unfold S1, rest_sep. forward. entailer!. }
    { destruct (is_chunked te_bs) eqn:Echk; [discriminate |].
      forward. forward. forward.
      assert_PROP (field_compatible ttable [StructField _value] p_te) as HFC_te by entailer!.
      unfold_data_at (data_at sh_ro ttable _ p_te).
      rewrite (field_at_data_at sh_ro ttable [StructField _value] _ p_te).
      rewrite (lit_cstring gv _ _ s_te_unknown_nz).
      forward_call (7, rv_clog V, 0, gv ___stringlit_5, Ers, s_te_unknown, sh_ro, te_bs, te_vdata,
                    field_address ttable [StructField _value] p_te).
      rewrite <- (lit_cstring gv _ _ s_te_unknown_nz).
      sep_apply (data_at_str_to_field_at sh_ro (vl (Zlength te_bs), te_vdata) p_te).
      sep_apply (fold_reqb shw shq r V FCV FCP).
      forward_call (r, h1, 501, shw, shq, V).
      forward.
      unfold rest_post, spec_process_request_header.
      rewrite Hvs_pass, Hhost_pass.
      unfold cl_err, cl_n1 in *.
      rewrite Hcl_err_false, Ete, Hver_ge11, Echk. simpl_res. rewrite fin_evs_vs. simpl fin_evs. unfold NGX_HTTP_NOT_ALLOWED, NGX_HTTP_BAD_REQUEST, NGX_HTTP_NOT_IMPLEMENTED in *.
      sep_apply (fold_ttable sh_ro te_h te_k (vl (Zlength te_bs), te_vdata) te_lck te_nxt p_te).
      try (sep_apply (opt_header_rep_Some sh_ro p_te te_h te_k te_vdata te_lck te_nxt te_bs); auto).
      entailer!. }
    Intros. unfold chunked1, te_ok. rewrite Ete. unfold S1, rest_sep, chunked1. rewrite Ete.
    try (sep_apply (opt_header_rep_Some sh_ro p_te te_h te_k te_vdata te_lck te_nxt te_bs); auto). try rewrite Ete.
    entailer!.
Qed.

End TeChk.
