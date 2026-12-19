(** * ngx_http_process_request_header: from the Host check to the end *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib VsDefs VsSetDefs PrhVsConf.
From NginxFV Require VsHash.
From NginxFV Require Import SpecPrhHeader.
From NginxFV Require Import ngx_http_process_request_header PrhVsLayout PrhDefs PrhLemmas PrhRest
  Verif_prh_rest2 Verif_prh_cl.

Section Rest1.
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

Lemma prh_rest_ok :
  semax (func_tycontext f_ngx_http_process_request_header Vprog (Gprog RQ REG LG) nil)
    (PROPx [] (LOCALx [temp _r r; gvars gv]
      (SEPx (S1 (in_content_length_n x) (in_chunked x) h1))))
    prh_rest
    (frame_ret_assert
       (function_body_ret_assert tlong
          (rest_post RQ LG gv shw shq sh sh_ro r V p_host p_cl p_te p_ka p_srv x ci arr h1 FR))
       (stackframe_of f_ngx_http_process_request_header)).
Proof.
  pose proof VALID as VALID'.
  destruct VALID' as [Hsrv_len [Hver [Hcln [Hchk [Hct [Hkan Hmeth]]]]]].
  pose proof LS as LS'.
  destruct LS' as [Hs1 [Hs2 [Hs3 [Hs5 [Hs6 [Hs7 [Hs8 Hs9]]]]]]].
  unfold rest_post. unfold prh_rest. simplify_func_tycontext. abbreviate_semax.
  unfold S1, rest_sep.
  assert_PROP (isptr (rv_clog V)) as Hclog by entailer!.
  assert_PROP (is_pointer_or_null p_host /\ (in_has_host x = false <-> p_host = nullval)) as Hhost_facts.
  { sep_apply (opt_host_rep_local_facts p_host (in_has_host x)); entailer!. }
  destruct Hhost_facts as [Hhost_ptr Hhost_iff].
  (* Step 2: Host *)
  forward.
  forward_if (EX b3 : bool,
    PROPx [b3 = andb (negb (in_has_host x)) (NGX_HTTP_VERSION_10 <? in_http_version x)]
    (LOCALx [temp _t'3 (Val.of_bool b3); temp _r r; gvars gv]
      (SEPx (S1 (in_content_length_n x) (in_chunked x) h1)))).
  { assert (Hno_host : in_has_host x = false) by (apply Hhost_iff; unfold nullval in *; auto; try reflexivity).
    forward. forward.
    Exists (NGX_HTTP_VERSION_10 <? in_http_version x).
    rewrite Hno_host. simpl_res. unfold S1, rest_sep. entailer!.
    2: rewrite Hno_host; apply derives_refl.
    unfold NGX_HTTP_VERSION_10.
    destruct (1000 <? in_http_version x) eqn:Hlt.
    - apply Z.ltb_lt in Hlt. unfold Int64.cmpu, Int64.ltu. rewrite ?Int64.unsigned_repr by rep_lia.
      destruct (zlt 1000 (in_http_version x)); try lia; reflexivity.
    - apply Z.ltb_ge in Hlt. unfold Int64.cmpu, Int64.ltu. rewrite ?Int64.unsigned_repr by rep_lia.
      destruct (zlt 1000 (in_http_version x)); try lia; reflexivity. }
  { assert (Hhas_host : in_has_host x = true).
    { destruct (in_has_host x) eqn:Eh; [reflexivity |].
      exfalso. assert (Hp : p_host = nullval) by (apply Hhost_iff; reflexivity).
      unfold nullval in *; congruence. }
    forward.
    Exists false. unfold S1, rest_sep. rewrite Hhas_host. entailer!. }
  Intros b3. subst b3. unfold S1, rest_sep.
  forward_if (PROPx [andb (negb (in_has_host x)) (NGX_HTTP_VERSION_10 <? in_http_version x) = false]
              (LOCALx [temp _r r; gvars gv]
                (SEPx (S1 (in_content_length_n x) (in_chunked x) h1)))).
  { destruct (andb (negb (in_has_host x)) (NGX_HTTP_VERSION_10 <? in_http_version x)) eqn:Hbad_host; [| discriminate].
    forward. forward.
    rewrite (lit_cstring gv _ _ s_no_host_nz).
    forward_call (7, rv_clog V, 0, gv ___stringlit_1, Ers, s_no_host).
    rewrite <- (lit_cstring gv _ _ s_no_host_nz).
    sep_apply (fold_reqb shw shq r V FCV FCP).
    forward_call (r, h1, 400, shw, shq, V).
    forward.
    unfold rest_post, spec_process_request_header.
    rewrite Hvs_pass, Hbad_host. simpl_res. rewrite fin_evs_vs. simpl fin_evs. unfold NGX_HTTP_NOT_ALLOWED, NGX_HTTP_BAD_REQUEST, NGX_HTTP_NOT_IMPLEMENTED in *. entailer!. }
  { destruct (andb (negb (in_has_host x)) (NGX_HTTP_VERSION_10 <? in_http_version x)) eqn:Hbad_host; [discriminate |].
    forward. unfold S1, rest_sep. entailer!. }
  Intros. unfold S1, rest_sep.
  match goal with H : andb (negb (in_has_host x)) _ = false |- _ => rename H into Hhost_pass end.
  eapply semax_pre; [| apply prh_cl_ok; auto].
  unfold S1, Verif_prh_cl.S1, rest_sep. entailer!.
Qed.

End Rest1.
