(** * ngx_http_process_request_header: from the Keep-Alive check to the end *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib VsDefs VsSetDefs PrhVsConf.
From NginxFV Require VsHash.
From NginxFV Require Import SpecPrhHeader.
From NginxFV Require Import ngx_http_process_request_header PrhVsLayout PrhDefs PrhLemmas PrhRest.

Section Trace.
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
  (Hvs_pass : andb (in_server_len x =? 0) (negb (in_vs_ok x)) = false)
  (Hhost_pass : andb (negb (in_has_host x)) (NGX_HTTP_VERSION_10 <? in_http_version x) = false)
  (Hcl_err_false : cl_err x = false)
  (Hcl_rep : Int64.min_signed <= cl_n1 x <= Int64.max_signed)
  (Hte_ok : te_ok x)
  (Hch_rep : 0 <= chunked1 x <= Int.max_unsigned).

Local Definition S2 (ka : Z) (hq : list ev) :=
  rest_sep RQ LG gv shw shq sh sh_ro r V p_host p_cl p_te p_ka p_srv x ci arr
    (cl_n1 x) ka (chunked1 x) hq FR.

Local Ltac finish_err :=
  unfold spec_process_request_header;
  rewrite Hvs_pass, Hhost_pass;
  unfold cl_err in Hcl_err_false; unfold cl_n1, chunked1, ka_n1 in *;
  rewrite Hcl_err_false.
Lemma prh_trace_ok (Hconnect_ok : in_method x <> NGX_HTTP_CONNECT \/ (in_http_version x = NGX_HTTP_VERSION_11 /\ in_allow_connect x <> 0 /\ cl_n1 x <= 0 /\ chunked1 x = 0)):
  semax (func_tycontext f_ngx_http_process_request_header Vprog (Gprog RQ REG LG) nil)
    (PROPx [] (LOCALx [temp _cscf (Znth ci arr); temp _r r; gvars gv] (SEPx (S2 (ka_n1 x) h1))))
    prh_trace
    (frame_ret_assert
       (function_body_ret_assert tlong
          (rest_post RQ LG gv shw shq sh sh_ro r V p_host p_cl p_te p_ka p_srv x ci arr h1 FR))
       (stackframe_of f_ngx_http_process_request_header)).
Proof.
  pose proof VALID as VALID'; destruct VALID' as [Hsrv_len [Hver [Hcln [Hchk [Hct [Hkan Hmeth]]]]]].
  pose proof LS as LS'; destruct LS' as [Hs1 [Hs2 [Hs3 [Hs5 [Hs6 [Hs7 [Hs8 Hs9]]]]]]].
  unfold rest_post. unfold prh_trace. simplify_func_tycontext. abbreviate_semax.
  unfold S2, rest_sep.
  assert_PROP (isptr (rv_clog V)) as Hclog by entailer!.
  assert (Hka1 : Int64.min_signed <= ka_n1 x <= Int64.max_signed).
  { unfold ka_n1. destruct (in_connection_type x =? NGX_HTTP_CONNECTION_KEEP_ALIVE); [destruct (in_keep_alive x)|]; auto; apply spec_atotm_repable. }
  forward.
  forward_if (PROPx [in_method x <> NGX_HTTP_TRACE]
              (LOCALx [temp _cscf (Znth ci arr); temp _r r; gvars gv]
                (SEPx (S2 (ka_n1 x) h1)))).
  { assert (Htr : in_method x = NGX_HTTP_TRACE) by (unfold NGX_HTTP_TRACE in *; solve_z_eq).
    forward. forward.
    rewrite (lit_cstring gv _ _ s_trace_nz).
    forward_call (7, rv_clog V, 0, gv ___stringlit_9, Ers, s_trace).
    rewrite <- (lit_cstring gv _ _ s_trace_nz).
    sep_apply (fold_reqb shw shq r V FCV FCP).
    forward_call (r, h1, 405, shw, shq, V).
    forward.
    unfold rest_post. finish_err.
    destruct (in_transfer_encoding x) as [te_bs |] eqn:Ete.
    - pose proof Hte_ok as Hte_ok'; unfold te_ok in Hte_ok'; rewrite Ete in Hte_ok'; destruct Hte_ok' as [Hge11 [Hchk_te Hcl_none]].
      rewrite Hge11, Hchk_te, Hcl_none, Htr.
      replace (NGX_HTTP_TRACE =? NGX_HTTP_CONNECT) with false by reflexivity.
      rewrite Z.eqb_refl. try rewrite Hcl_none in *.
      simpl_res. rewrite fin_evs_vs. simpl. unfold NGX_HTTP_NOT_ALLOWED, NGX_HTTP_BAD_REQUEST, NGX_HTTP_NOT_IMPLEMENTED in *. entailer!.
    - rewrite Htr.
      replace (NGX_HTTP_TRACE =? NGX_HTTP_CONNECT) with false by reflexivity.
      rewrite Z.eqb_refl.
      simpl_res. rewrite fin_evs_vs. simpl. unfold NGX_HTTP_NOT_ALLOWED, NGX_HTTP_BAD_REQUEST, NGX_HTTP_NOT_IMPLEMENTED in *. entailer!. }
  { assert (Hntr : in_method x <> NGX_HTTP_TRACE) by solve_z_neq.
    forward. unfold S2, rest_sep. entailer!. }
  Intros. unfold S2, rest_sep.
  match goal with H : in_method x <> NGX_HTTP_TRACE |- _ => rename H into Hntr end.
  (* Step 9: return NGX_OK *)
  sep_apply (fold_reqb shw shq r V FCV FCP).
  forward.
  unfold rest_post. finish_err.
  assert (Htr_f : (in_method x =? NGX_HTTP_TRACE) = false) by (apply Z.eqb_neq; auto).
  destruct (in_transfer_encoding x) as [te_bs |] eqn:Ete.
  { pose proof Hte_ok as Hte_ok'; unfold te_ok in Hte_ok'; rewrite Ete in Hte_ok'; destruct Hte_ok' as [Hge11 [Hchk_te Hcl_none]].
    rewrite Hge11, Hchk_te, Hcl_none. try rewrite Hcl_none in *.
    destruct Hconnect_ok as [Hnconn | [Hv11 [Hac_nz [Hle0 Hchk0]]]].
    - rewrite (proj2 (Z.eqb_neq _ _) Hnconn), Htr_f. simpl_res.
      rewrite fin_evs_vs0, app_nil_r. rewrite ?Z.eqb_refl. entailer!.
    - discriminate. }
  { destruct Hconnect_ok as [Hnconn | [Hv11 [Hac_nz [Hle0 Hchk0]]]].
    - rewrite (proj2 (Z.eqb_neq _ _) Hnconn), Htr_f. simpl_res.
      rewrite fin_evs_vs0, app_nil_r. rewrite ?Z.eqb_refl. entailer!.
    - destruct (in_method x =? NGX_HTTP_CONNECT).
      + rewrite Hv11, Z.eqb_refl.
        rewrite (proj2 (Z.eqb_neq _ _) Hac_nz), (proj2 (Z.ltb_ge _ _) Hle0), Hchk0, Z.eqb_refl.
        try rewrite Htr_f. simpl_res.
        rewrite fin_evs_vs0, app_nil_r. rewrite ?Z.eqb_refl. entailer!.
      + rewrite Htr_f. simpl_res. rewrite fin_evs_vs0, app_nil_r. rewrite ?Z.eqb_refl. entailer!. }
Qed.

End Trace.
