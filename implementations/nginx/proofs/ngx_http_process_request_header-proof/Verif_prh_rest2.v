(** * ngx_http_process_request_header: from the Keep-Alive check to the end *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib VsDefs VsSetDefs PrhVsConf.
From NginxFV Require VsHash.
From NginxFV Require Import SpecPrhHeader.
From NginxFV Require Import ngx_http_process_request_header PrhVsLayout PrhDefs PrhLemmas PrhRest Verif_prh_conn.

Section Rest2.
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
Lemma prh_rc_ok :
  semax (func_tycontext f_ngx_http_process_request_header Vprog (Gprog RQ REG LG) nil)
    (PROPx [] (LOCALx [temp _r r; gvars gv] (SEPx (S2 (in_keep_alive_n x) h1))))
    prh_rc
    (frame_ret_assert
       (function_body_ret_assert tlong
          (rest_post RQ LG gv shw shq sh sh_ro r V p_host p_cl p_te p_ka p_srv x ci arr h1 FR))
       (stackframe_of f_ngx_http_process_request_header)).
Proof.
  pose proof VALID as VALID'; destruct VALID' as [Hsrv_len [Hver [Hcln [Hchk [Hct [Hkan Hmeth]]]]]].
  pose proof LS as LS'; destruct LS' as [Hs1 [Hs2 [Hs3 [Hs5 [Hs6 [Hs7 [Hs8 Hs9]]]]]]].
  unfold rest_post. unfold prh_rc. simplify_func_tycontext. abbreviate_semax.
  unfold S2, rest_sep.
  assert_PROP (isptr (rv_clog V)) as Hclog by entailer!.
  assert_PROP (is_pointer_or_null p_ka /\ (in_keep_alive x = None <-> p_ka = nullval)) as Hka_facts.
  { sep_apply (opt_header_rep_local_facts sh_ro p_ka (in_keep_alive x)); auto; entailer!. }
  destruct Hka_facts as [Hka_ptr Hka_iff].
  (* Step 5: if (r->headers_in.connection_type == NGX_HTTP_CONNECTION_KEEP_ALIVE) *)
  forward.
  forward_if (PROPx [] (LOCALx [temp _r r; gvars gv] (SEPx (S2 (ka_n1 x) h1)))).
  { (* KEEP_ALIVE *)
    assert (Hct_ka : in_connection_type x = NGX_HTTP_CONNECTION_KEEP_ALIVE)
      by (unfold NGX_HTTP_CONNECTION_KEEP_ALIVE in *; solve_z_eq).
    forward.
    forward_if (PROPx [] (LOCALx [temp _r r; gvars gv] (SEPx (S2 (ka_n1 x) h1)))).
    { destruct (in_keep_alive x) as [ka_bs |] eqn:Eka.
      2: { exfalso; assert (Hp : p_ka = nullval) by (apply Hka_iff; reflexivity);
           rewrite Hp in *; unfold nullval in *; simpl in *; try contradiction; try congruence; try discriminate. }
      unfold opt_header_rep at 3. Intros ka_h ka_k ka_vdata ka_lck ka_nxt.
      forward. forward. forward. forward.
      forward_call (sh_ro, ka_vdata, ka_bs).
      forward.
      unfold S2, rest_sep, ka_n1. rewrite Hct_ka, Z.eqb_refl, Eka.
      sep_apply (opt_header_rep_Some sh_ro p_ka ka_h ka_k ka_vdata ka_lck ka_nxt ka_bs); auto.
      entailer!. }
    { assert (Eka : in_keep_alive x = None) by (apply Hka_iff; unfold nullval in *; auto; try reflexivity).
      forward.
      unfold S2, rest_sep, ka_n1. rewrite Hct_ka, Z.eqb_refl, Eka. entailer!. } }
  { assert (Hct_nka : in_connection_type x <> NGX_HTTP_CONNECTION_KEEP_ALIVE) by solve_z_neq.
    forward.
    unfold S2, rest_sep, ka_n1.
    rewrite (proj2 (Z.eqb_neq _ _) Hct_nka). entailer!. }
  unfold S2, rest_sep.
  assert (Hka1 : Int64.min_signed <= ka_n1 x <= Int64.max_signed).
  { unfold ka_n1. destruct (in_connection_type x =? NGX_HTTP_CONNECTION_KEEP_ALIVE); [destruct (in_keep_alive x)|]; auto; apply spec_atotm_repable. }
  (* Step 6: cscf = r->srv_conf[ngx_http_core_module.ctx_index] *)
  forward. forward. forward.
  eapply semax_pre; [| apply prh_conn_ok; auto].
  unfold S2, Verif_prh_conn.S2, rest_sep. entailer!.
Qed.

End Rest2.
