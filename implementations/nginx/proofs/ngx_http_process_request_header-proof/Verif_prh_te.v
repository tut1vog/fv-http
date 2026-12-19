(** * ngx_http_process_request_header: from the Host check to the end *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib VsDefs VsSetDefs PrhVsConf.
From NginxFV Require VsHash.
From NginxFV Require Import SpecPrhHeader.
From NginxFV Require Import ngx_http_process_request_header PrhVsLayout PrhDefs PrhLemmas PrhRest
  Verif_prh_rest2 Verif_prh_techk.

Section Te.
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

Lemma prh_te_ok (Hhost_pass : andb (negb (in_has_host x)) (NGX_HTTP_VERSION_10 <? in_http_version x) = false) (Hcl_err_false : cl_err x = false) (Hcl_n1_rep : Int64.min_signed <= cl_n1 x <= Int64.max_signed):
  semax (func_tycontext f_ngx_http_process_request_header Vprog (Gprog RQ REG LG) nil)
    (PROPx [] (LOCALx [temp _r r; gvars gv]
      (SEPx (S1 (cl_n1 x) (in_chunked x) h1))))
    prh_te
    (frame_ret_assert
       (function_body_ret_assert tlong
          (rest_post RQ LG gv shw shq sh sh_ro r V p_host p_cl p_te p_ka p_srv x ci arr h1 FR))
       (stackframe_of f_ngx_http_process_request_header)).
Proof.
  pose proof VALID as VALID'.
  destruct VALID' as [Hsrv_len [Hver [Hcln [Hchk [Hct [Hkan Hmeth]]]]]].
  pose proof LS as LS'.
  destruct LS' as [Hs1 [Hs2 [Hs3 [Hs5 [Hs6 [Hs7 [Hs8 Hs9]]]]]]].
  unfold rest_post. unfold prh_te. simplify_func_tycontext. abbreviate_semax.
  unfold S1, rest_sep.
  assert_PROP (isptr (rv_clog V)) as Hclog by entailer!.
  (* Step 4: Transfer-Encoding *)
  assert_PROP (is_pointer_or_null p_cl /\ (in_content_length x = None <-> p_cl = nullval)) as Hcl_facts.
  { sep_apply (opt_header_rep_local_facts sh_ro p_cl (in_content_length x)); auto; entailer!. }
  destruct Hcl_facts as [Hcl_ptr Hcl_iff].
  assert_PROP (is_pointer_or_null p_te /\ (in_transfer_encoding x = None <-> p_te = nullval)) as Hte_facts.
  { sep_apply (opt_header_rep_local_facts sh_ro p_te (in_transfer_encoding x)); auto; entailer!. }
  destruct Hte_facts as [Hte_ptr Hte_iff].
  forward.
  forward_if (PROPx [te_ok x; 0 <= chunked1 x <= Int.max_unsigned]
              (LOCALx [temp _r r; gvars gv]
                (SEPx (S1 (cl_n1 x) (chunked1 x) h1)))).
  { destruct (in_transfer_encoding x) as [te_bs |] eqn:Ete.
    2: { exfalso; assert (Hp : p_te = nullval) by (apply Hte_iff; reflexivity);
         rewrite Hp in *; unfold nullval in *; simpl in *; try contradiction; try congruence; try discriminate. }
    forward.
    forward_if (PROPx [(in_http_version x <? NGX_HTTP_VERSION_11) = false]
                (LOCALx [temp _r r; gvars gv]
                  (SEPx (S1 (cl_n1 x) (in_chunked x) h1)))).
    { assert (Hlt : (in_http_version x <? NGX_HTTP_VERSION_11) = true)
        by (apply Z.ltb_lt; unfold NGX_HTTP_VERSION_11 in *;
            match goal with H : Int64.unsigned _ < Int64.unsigned _ |- _ =>
              rewrite !Int64.unsigned_repr in H by rep_lia; lia end).
      forward. forward.
      rewrite (lit_cstring gv _ _ s_te_10_nz).
      forward_call (7, rv_clog V, 0, gv ___stringlit_3, Ers, s_te_10).
      rewrite <- (lit_cstring gv _ _ s_te_10_nz).
      sep_apply (fold_reqb shw shq r V FCV FCP).
      forward_call (r, h1, 400, shw, shq, V).
      forward.
      unfold rest_post, spec_process_request_header.
      rewrite Hvs_pass, Hhost_pass.
      unfold cl_err, cl_n1 in *.
      rewrite Hcl_err_false, Ete, Hlt. simpl_res. rewrite fin_evs_vs. simpl fin_evs. unfold NGX_HTTP_NOT_ALLOWED, NGX_HTTP_BAD_REQUEST, NGX_HTTP_NOT_IMPLEMENTED in *. entailer!. }
    { assert (Hge : (in_http_version x <? NGX_HTTP_VERSION_11) = false)
        by (apply Z.ltb_ge; unfold NGX_HTTP_VERSION_11 in *;
            match goal with H : Int64.unsigned _ >= Int64.unsigned _ |- _ =>
              rewrite !Int64.unsigned_repr in H by rep_lia; lia end).
      forward. unfold S1, rest_sep. try rewrite Ete. entailer!. }
    Intros. unfold S1, rest_sep. rewrite Ete.
    match goal with H : (in_http_version x <? NGX_HTTP_VERSION_11) = false |- _ => rename H into Hver_ge11 end.
    unfold opt_header_rep at 2. Intros te_h te_k te_vdata te_lck te_nxt.
    forward. forward.
    forward_if (EX b5 : bool,
      PROPx [b5 = is_chunked te_bs]
      (LOCALx [temp _t'5 (Val.of_bool b5); temp _r r; gvars gv]
        (SEPx (S1 (cl_n1 x) (in_chunked x) h1)))).
    { assert (Hlen7 : Zlength te_bs = 7) by solve_z_eq.
      forward. forward.
      forward_call (sh_ro, sh_ro, te_vdata, gv ___stringlit_4, te_bs).
      { rewrite Hlen7. entailer!. }
      Intros res_cmp.
      forward.
      Exists (Z.eqb res_cmp 0).
      try rewrite <- Hlen7.
      sep_apply (opt_header_rep_Some sh_ro p_te te_h te_k te_vdata te_lck te_nxt te_bs); auto.
      unfold S1, rest_sep. try rewrite Ete. entailer!. split.
      - unfold is_chunked. rewrite <- Zlength_of_nat, Hlen7. simpl.
        destruct (Z.eqb res_cmp 0) eqn:Ez.
        + apply Z.eqb_eq in Ez. symmetry.
          first [ solve [auto] | match goal with H : _ <-> _ |- _ => apply H; auto end ].
        + apply Z.eqb_neq in Ez. destruct (bytes_ci_eq te_bs chunked_bytes) eqn:Eci; auto.
          exfalso. apply Ez.
          first [ solve [auto] | match goal with H : _ <-> _ |- _ => apply H; auto end ].
      - destruct (Z.eqb res_cmp 0) eqn:Ez.
        + apply Z.eqb_eq in Ez. subst. reflexivity.
        + apply Z.eqb_neq in Ez.
          destruct (Int64.eq (Int64.repr res_cmp) (Int64.repr 0)) eqn:E64;
            [ | unfold Int64.cmp; rewrite E64; reflexivity ].
          exfalso. apply Int64.same_if_eq in E64.
          apply (f_equal Int64.signed) in E64. rewrite !Int64.signed_repr in E64 by rep_lia.
          contradiction. }
    { assert (Hlen_n7 : Zlength te_bs <> 7) by solve_z_neq.
      forward.
      Exists false.
      sep_apply (opt_header_rep_Some sh_ro p_te te_h te_k te_vdata te_lck te_nxt te_bs); auto.
      unfold S1, rest_sep. try rewrite Ete. entailer!.
      unfold is_chunked. rewrite <- Zlength_of_nat.
      rewrite (proj2 (Z.eqb_neq _ _) Hlen_n7). reflexivity. }
    Intros b5. subst b5.
    subst POSTCONDITION; unfold abbreviate. rewrite <- Ete.
    eapply semax_pre; [| apply (prh_te_chk_ok RQ REG LG gv shw shq sh sh_ro r V p_host p_cl p_te p_ka p_srv x ci arr h1 FR) with (te_bs := te_bs); auto].
    unfold S1, Verif_prh_techk.S1, rest_sep. rewrite Ete.
    try (sep_apply (opt_header_rep_Some sh_ro p_te te_h te_k te_vdata te_lck te_nxt te_bs); auto).
    entailer!. }
  { assert (Ete : in_transfer_encoding x = None) by (apply Hte_iff; unfold nullval in *; auto; try reflexivity).
    forward.
    unfold S1, rest_sep, chunked1, te_ok. rewrite Ete. entailer!. }
  Intros.
  eapply semax_pre; [| apply prh_rc_ok; auto].
  unfold S1, Verif_prh_rest2.S2, rest_sep. entailer!.
Qed.

End Te.
