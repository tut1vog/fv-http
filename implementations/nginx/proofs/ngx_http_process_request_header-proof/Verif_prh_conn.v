(** * ngx_http_process_request_header: from the Keep-Alive check to the end *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib VsDefs VsSetDefs PrhVsConf.
From NginxFV Require VsHash.
From NginxFV Require Import SpecPrhHeader.
From NginxFV Require Import ngx_http_process_request_header PrhVsLayout PrhDefs PrhLemmas PrhRest Verif_prh_trace.

Section Conn.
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
Lemma prh_conn_ok :
  semax (func_tycontext f_ngx_http_process_request_header Vprog (Gprog RQ REG LG) nil)
    (PROPx [] (LOCALx [temp _cscf (Znth ci arr); temp _r r; gvars gv] (SEPx (S2 (ka_n1 x) h1))))
    prh_conn
    (frame_ret_assert
       (function_body_ret_assert tlong
          (rest_post RQ LG gv shw shq sh sh_ro r V p_host p_cl p_te p_ka p_srv x ci arr h1 FR))
       (stackframe_of f_ngx_http_process_request_header)).
Proof.
  pose proof VALID as VALID'; destruct VALID' as [Hsrv_len [Hver [Hcln [Hchk [Hct [Hkan Hmeth]]]]]].
  pose proof LS as LS'; destruct LS' as [Hs1 [Hs2 [Hs3 [Hs5 [Hs6 [Hs7 [Hs8 Hs9]]]]]]].
  unfold rest_post. unfold prh_conn. simplify_func_tycontext. abbreviate_semax.
  unfold S2, rest_sep.
  assert_PROP (isptr (rv_clog V)) as Hclog by entailer!.
  assert (Hka1 : Int64.min_signed <= ka_n1 x <= Int64.max_signed).
  { unfold ka_n1. destruct (in_connection_type x =? NGX_HTTP_CONNECTION_KEEP_ALIVE); [destruct (in_keep_alive x)|]; auto; apply spec_atotm_repable. }
  forward.
  forward_if (PROPx [in_method x <> NGX_HTTP_CONNECT \/
                     (in_http_version x = NGX_HTTP_VERSION_11 /\ in_allow_connect x <> 0 /\
                      cl_n1 x <= 0 /\ chunked1 x = 0)]
              (LOCALx [temp _cscf (Znth ci arr); temp _r r; gvars gv]
                (SEPx (S2 (ka_n1 x) h1)))).
  { (* CONNECT *)
    assert (Hconn_m : in_method x = NGX_HTTP_CONNECT) by (unfold NGX_HTTP_CONNECT in *; solve_z_eq).
    forward.
    forward_if (EX b8 : bool,
      PROPx [b8 = orb (negb (in_http_version x =? NGX_HTTP_VERSION_11)) (in_allow_connect x =? 0)]
      (LOCALx [temp _t'8 (Val.of_bool b8); temp _cscf (Znth ci arr); temp _r r; gvars gv]
        (SEPx (S2 (ka_n1 x) h1)))).
    { assert (Hver_n11 : in_http_version x <> NGX_HTTP_VERSION_11) by solve_z_neq.
      forward. Exists true.
      rewrite (proj2 (Z.eqb_neq _ _) Hver_n11). unfold S2, rest_sep. entailer!. }
    { assert (Hver_11 : in_http_version x = NGX_HTTP_VERSION_11)
        by (unfold NGX_HTTP_VERSION_11 in *; solve_z_eq).
      forward. forward.
      Exists (in_allow_connect x =? 0).
      replace (in_http_version x =? NGX_HTTP_VERSION_11) with true by (symmetry; apply Z.eqb_eq; auto). simpl_res. unfold S2, rest_sep. entailer!.
      destruct (in_allow_connect x =? 0) eqn:Eac.
      - apply Z.eqb_eq in Eac. rewrite Eac. reflexivity.
      - apply Z.eqb_neq in Eac.
        unfold Int.eq. rewrite ?Int.unsigned_repr by rep_lia.
        rewrite ?Int.unsigned_zero. rewrite ?zeq_false by rep_lia. reflexivity. }
    Intros b8. subst b8. unfold S2, rest_sep.
    forward_if (PROPx [in_http_version x = NGX_HTTP_VERSION_11 /\ in_allow_connect x <> 0]
                (LOCALx [temp _cscf (Znth ci arr); temp _r r; gvars gv]
                  (SEPx (S2 (ka_n1 x) h1)))).
    { (* 405 *)
      destruct (orb _ _) eqn:Ebad; [| discriminate].
      forward. forward.
      rewrite (lit_cstring gv _ _ s_connect_nz).
      forward_call (7, rv_clog V, 0, gv ___stringlit_7, Ers, s_connect).
      rewrite <- (lit_cstring gv _ _ s_connect_nz).
      sep_apply (fold_reqb shw shq r V FCV FCP).
      forward_call (r, h1, 405, shw, shq, V).
      forward.
      unfold rest_post. finish_err.
      destruct (in_transfer_encoding x) as [te_bs |] eqn:Ete.
      - pose proof Hte_ok as Hte_ok'; unfold te_ok in Hte_ok'; rewrite Ete in Hte_ok'; destruct Hte_ok' as [Hge11 [Hchk_te Hcl_none]].
        rewrite Hge11, Hchk_te, Hcl_none, Hconn_m, Z.eqb_refl, Ebad.
        try rewrite Hcl_none in *.
        simpl_res. rewrite fin_evs_vs. simpl. unfold NGX_HTTP_NOT_ALLOWED, NGX_HTTP_BAD_REQUEST, NGX_HTTP_NOT_IMPLEMENTED in *. entailer!.
      - rewrite Hconn_m, Z.eqb_refl, Ebad.
        simpl_res. rewrite fin_evs_vs. simpl. unfold NGX_HTTP_NOT_ALLOWED, NGX_HTTP_BAD_REQUEST, NGX_HTTP_NOT_IMPLEMENTED in *. entailer!. }
    { destruct (orb _ _) eqn:Ebad; [discriminate |].
      apply orb_false_elim in Ebad; destruct Ebad as [Hv11 Hac_nz].
      apply negb_false_iff in Hv11; apply Z.eqb_eq in Hv11.
      apply Z.eqb_neq in Hac_nz.
      forward. unfold S2, rest_sep. entailer!. }
    Intros. unfold S2, rest_sep.
    assert (Hver_11 : in_http_version x = NGX_HTTP_VERSION_11) by tauto. assert (Hac_nz : in_allow_connect x <> 0) by tauto.
    forward.
    forward_if (EX b9 : bool,
      PROPx [b9 = orb (0 <? cl_n1 x) (negb (chunked1 x =? 0))]
      (LOCALx [temp _t'9 (Val.of_bool b9); temp _cscf (Znth ci arr); temp _r r; gvars gv]
        (SEPx (S2 (ka_n1 x) h1)))).
    { assert (Hpos : 0 < cl_n1 x).
      { match goal with H : Int64.signed _ < Int64.signed _ |- _ =>
          rewrite !Int64.signed_repr in H by rep_lia; lia end. }
      forward. Exists true.
      rewrite (proj2 (Z.ltb_lt _ _) Hpos). unfold S2, rest_sep. entailer!. }
    { assert (Hnpos : cl_n1 x <= 0).
      { match goal with
        | H : Int64.signed _ >= Int64.signed _ |- _ => rewrite !Int64.signed_repr in H by rep_lia; lia
        | H : ~ (Int64.signed _ < Int64.signed _) |- _ => rewrite !Int64.signed_repr in H by rep_lia; lia
        | H : Int64.signed _ <= Int64.signed _ |- _ => rewrite !Int64.signed_repr in H by rep_lia; lia end. }
      forward. forward.
      Exists (negb (chunked1 x =? 0)).
      rewrite (proj2 (Z.ltb_ge _ _) Hnpos). simpl_res. unfold S2, rest_sep. entailer!.
      destruct (chunked1 x =? 0) eqn:Ech.
      - apply Z.eqb_eq in Ech. rewrite Ech. reflexivity.
      - apply Z.eqb_neq in Ech.
        unfold Int.eq. rewrite ?Int.unsigned_repr by rep_lia.
        rewrite ?Int.unsigned_zero. rewrite ?zeq_false by rep_lia. reflexivity. }
    Intros b9. subst b9. unfold S2, rest_sep.
    forward_if (PROPx [cl_n1 x <= 0 /\ chunked1 x = 0]
                (LOCALx [temp _cscf (Znth ci arr); temp _r r; gvars gv]
                  (SEPx (S2 (ka_n1 x) h1)))).
    { (* CONNECT with body: 400 *)
      destruct (orb _ _) eqn:Ebody; [| discriminate].
      forward. forward.
      rewrite (lit_cstring gv _ _ s_connect_body_nz).
      forward_call (7, rv_clog V, 0, gv ___stringlit_8, Ers, s_connect_body).
      rewrite <- (lit_cstring gv _ _ s_connect_body_nz).
      sep_apply (fold_reqb shw shq r V FCV FCP).
      forward_call (r, h1, 400, shw, shq, V).
      forward.
      unfold rest_post. finish_err.
      assert (Hac_f : (in_allow_connect x =? 0) = false) by (apply Z.eqb_neq; auto).
      destruct (in_transfer_encoding x) as [te_bs |] eqn:Ete.
      - pose proof Hte_ok as Hte_ok'; unfold te_ok in Hte_ok'; rewrite Ete in Hte_ok'; destruct Hte_ok' as [Hge11 [Hchk_te Hcl_none]].
        rewrite Hge11, Hchk_te, Hcl_none, Hconn_m, Z.eqb_refl, Hver_11, Z.eqb_refl, Hac_f.
        try rewrite Hcl_none in *.
        simpl_res. rewrite Ebody. simpl_res. rewrite fin_evs_vs. simpl. unfold NGX_HTTP_NOT_ALLOWED, NGX_HTTP_BAD_REQUEST, NGX_HTTP_NOT_IMPLEMENTED in *. entailer!.
      - rewrite Hconn_m, Z.eqb_refl, Hver_11, Z.eqb_refl, Hac_f.
        simpl_res. rewrite Ebody. simpl_res. rewrite fin_evs_vs. simpl. unfold NGX_HTTP_NOT_ALLOWED, NGX_HTTP_BAD_REQUEST, NGX_HTTP_NOT_IMPLEMENTED in *. entailer!. }
    { destruct (orb _ _) eqn:Ebody; [discriminate |].
      apply orb_false_elim in Ebody; destruct Ebody as [Hle0 Hchk0].
      apply Z.ltb_ge in Hle0; apply negb_false_iff in Hchk0; apply Z.eqb_eq in Hchk0.
      forward. unfold S2, rest_sep. entailer!. }
    Intros. unfold S2, rest_sep. entailer!. }
  { assert (Hnconn : in_method x <> NGX_HTTP_CONNECT) by solve_z_neq.
    forward. unfold S2, rest_sep. entailer!. }
  Intros. unfold S2, rest_sep.
  eapply semax_pre; [| apply prh_trace_ok; auto].
  unfold S2, Verif_prh_trace.S2, rest_sep. entailer!.
Qed.

End Conn.
