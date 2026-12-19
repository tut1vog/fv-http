(** * ngx_http_process_request_header: from the Host check to the end *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib VsDefs VsSetDefs PrhVsConf.
From NginxFV Require VsHash.
From NginxFV Require Import SpecPrhHeader.
From NginxFV Require Import ngx_http_process_request_header PrhVsLayout PrhDefs PrhLemmas PrhRest
  Verif_prh_rest2 Verif_prh_te.

Section Cl.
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

Lemma prh_cl_ok (Hhost_pass : andb (negb (in_has_host x)) (NGX_HTTP_VERSION_10 <? in_http_version x) = false):
  semax (func_tycontext f_ngx_http_process_request_header Vprog (Gprog RQ REG LG) nil)
    (PROPx [] (LOCALx [temp _r r; gvars gv]
      (SEPx (S1 (in_content_length_n x) (in_chunked x) h1))))
    prh_cl
    (frame_ret_assert
       (function_body_ret_assert tlong
          (rest_post RQ LG gv shw shq sh sh_ro r V p_host p_cl p_te p_ka p_srv x ci arr h1 FR))
       (stackframe_of f_ngx_http_process_request_header)).
Proof.
  pose proof VALID as VALID'.
  destruct VALID' as [Hsrv_len [Hver [Hcln [Hchk [Hct [Hkan Hmeth]]]]]].
  pose proof LS as LS'.
  destruct LS' as [Hs1 [Hs2 [Hs3 [Hs5 [Hs6 [Hs7 [Hs8 Hs9]]]]]]].
  unfold rest_post. unfold prh_cl. simplify_func_tycontext. abbreviate_semax.
  unfold S1, rest_sep.
  assert_PROP (isptr (rv_clog V)) as Hclog by entailer!.
  (* Step 3: Content-Length *)
  assert_PROP (is_pointer_or_null p_cl /\ (in_content_length x = None <-> p_cl = nullval)) as Hcl_facts.
  { sep_apply (opt_header_rep_local_facts sh_ro p_cl (in_content_length x)); auto; entailer!. }
  destruct Hcl_facts as [Hcl_ptr Hcl_iff].
  forward.
  forward_if (PROPx [cl_err x = false; Int64.min_signed <= cl_n1 x <= Int64.max_signed]
              (LOCALx [temp _r r; gvars gv]
                (SEPx (S1 (cl_n1 x) (in_chunked x) h1)))).
  { destruct (in_content_length x) as [cl_bs |] eqn:Ecl.
    2: { exfalso; assert (Hp : p_cl = nullval) by (apply Hcl_iff; reflexivity);
         rewrite Hp in *; unfold nullval in *; simpl in *; try contradiction; try congruence; try discriminate. }
    unfold opt_header_rep at 1. Intros cl_h cl_k cl_vdata cl_lck cl_nxt.
    forward. forward. forward. forward.
    forward_call (sh_ro, cl_vdata, cl_bs).
    forward. forward.
    pose proof (spec_atoof_repable cl_bs) as Hcl_rep.
    forward_if (PROPx [spec_atoof cl_bs <> SpecPrhHeader.NGX_ERROR]
      (LOCALx [temp _r r; gvars gv]
        (SEPx (S1 (spec_atoof cl_bs) (in_chunked x) h1)))).
    { assert (Hcle : spec_atoof cl_bs = SpecPrhHeader.NGX_ERROR) by (unfold SpecPrhHeader.NGX_ERROR in *; solve_z_eq).
      forward. forward.
      rewrite (lit_cstring gv _ _ s_bad_cl_nz).
      forward_call (7, rv_clog V, 0, gv ___stringlit_2, Ers, s_bad_cl).
      rewrite <- (lit_cstring gv _ _ s_bad_cl_nz).
      sep_apply (fold_reqb shw shq r V FCV FCP).
      forward_call (r, h1, 400, shw, shq, V).
      forward.
      unfold rest_post, spec_process_request_header.
      rewrite Hvs_pass, Hhost_pass, Ecl, Hcle, Z.eqb_refl. simpl_res.
      rewrite fin_evs_vs. simpl fin_evs. unfold NGX_HTTP_NOT_ALLOWED, NGX_HTTP_BAD_REQUEST, NGX_HTTP_NOT_IMPLEMENTED in *.
      sep_apply (opt_header_rep_Some sh_ro p_cl cl_h cl_k cl_vdata cl_lck cl_nxt cl_bs); auto.
      entailer!. }
    { assert (Hcl_ok : spec_atoof cl_bs <> SpecPrhHeader.NGX_ERROR) by solve_z_neq.
      forward. unfold S1, rest_sep, opt_header_rep. rewrite Ecl.
      Exists cl_h cl_k cl_vdata cl_lck cl_nxt. entailer!. }
    Intros.
    unfold S1, rest_sep, cl_err, cl_n1. rewrite Ecl.
    match goal with Hn : spec_atoof cl_bs <> _ |- _ => rewrite (proj2 (Z.eqb_neq _ _) Hn) end. entailer!. }
  { assert (Ecl : in_content_length x = None) by (apply Hcl_iff; unfold nullval in *; auto; try reflexivity).
    forward.
    unfold S1, rest_sep, cl_err, cl_n1. rewrite Ecl. entailer!. }
  Intros. unfold S1, rest_sep.
  match goal with H : cl_err x = false |- _ => rename H into Hcl_err_false end.
  match goal with H : Int64.min_signed <= cl_n1 x <= _ |- _ => rename H into Hcl_n1_rep end.
  eapply semax_pre; [| apply prh_te_ok; auto].
  unfold S1, Verif_prh_te.S1, rest_sep. entailer!.
Qed.

End Cl.
