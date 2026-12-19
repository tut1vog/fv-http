(** * ngx_http_process_request_header proved against its contract *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib VsDefs VsSetDefs PrhVsConf.
From NginxFV Require VsHash.
From NginxFV Require Import SpecPrhHeader.
From NginxFV Require Import ngx_http_process_request_header PrhVsLayout PrhDefs PrhLemmas PrhRest
  PrhGlue Verif_prh_rest1.

(** The model when the call failed. *)
Lemma spec_err x V xs acs :
  in_server_len x = 0 -> scode xs <> VsDefs.NGX_OK ->
  spec_process_request_header (prh_x x V xs acs) =
  mkPrhOut SpecPrhHeader.NGX_ERROR (in_content_length_n x) (in_chunked x) (in_keep_alive_n x)
    [EvSetVirtualServer false].
Proof.
  intros L E. unfold spec_process_request_header, prh_x, with_vs. simpl.
  rewrite L. replace (scode xs =? VsDefs.NGX_OK) with false
    by (symmetry; apply Z.eqb_neq; auto). reflexivity.
Qed.

Lemma ev_eq (h evs l : list ev) (b : bool) :
  (b = false -> evs = []) -> (h ++ evs) ++ l = h ++ ((if b then evs else []) ++ l).
Proof. intros E. destruct b; [rewrite app_assoc; reflexivity | rewrite E by auto; rewrite !app_nil_r; reflexivity]. Qed.

Lemma semax_post_body {Espec : OracleKind} {cs : compspecs} Delta P c t (A B F : environ -> mpred) :
  A |-- B ->
  semax Delta P c (frame_ret_assert (function_body_ret_assert t A) F) ->
  semax Delta P c (frame_ret_assert (function_body_ret_assert t B) F).
Proof.
  intros AB H. destruct (frame_body_mono t A B F AB) as [R N].
  eapply semax_post; [ | | | | exact H ].
  - apply andp_left2. exact N.
  - apply andp_left2. apply derives_refl.
  - apply andp_left2. apply derives_refl.
  - intros. apply andp_left2. apply R.
Qed.

Section Main.
Variable RQ : val -> list ev -> mpred.
Variable REG : val -> mpred.
Variable LG : val -> mpred.

Lemma body_ngx_http_process_request_header :
  semax_body Vprog (Gprog RQ REG LG) f_ngx_http_process_request_header
    (ngx_http_process_request_header_spec RQ REG LG).
Proof.
  start_function.
  match goal with H : prh_in_valid x |- _ => rename H into VALID end.
  match goal with H : in_server_len x = 0 -> is_pointer_or_null p_srv /\ _ |- _ =>
    rename H into Hsrv end.
  match goal with H : log_strings_ok gv |- _ => rename H into LS end.
  match goal with H : Forall (core_ok ci acs) srvs |- _ => rename H into Hcore end.
  match goal with H : In (rv_sc V) (map sv_sc srvs) |- _ => rename H into Hin end.
  assert_PROP (@field_compatible VsHash.CompSpecs treq [] r) as FCV by (unfold reqb; entailer!).
  assert_PROP (field_compatible treq [] r) as FCP.
  { entailer!. eapply field_compatible_root; eassumption. }
  pose proof VALID as VALID'.
  destruct VALID' as [Hsrv_len [Hver [Hcln [Hchk [Hct [Hkan Hmeth]]]]]].
  (* Step 1: if (server.len == 0 && ngx_http_set_virtual_server(r, &server) == NGX_ERROR) *)
  forward.
  forward_if ((EX xs : sres, EX evs : list ev,
    PROP (vs_site x VNo V ds srvs lgs evs xs)
    LOCAL (temp _t'1 (Val.of_bool (negb (scode xs =? VsDefs.NGX_OK))); temp _r r; gvars gv)
    SEP (RQ r (h ++ evs); LG (rv_clog V); post_req shw shq r V xs;
         field_at shw treq (DOT _headers_in)
           (headers_in_val p_host p_cl p_te p_ka (in_server_len x) p_srv
              (in_content_length_n x) (in_keep_alive_n x)
              (in_connection_type x) (in_chunked x)) r;
         field_at shw treq (DOT _method) (vl (in_method x)) r;
         field_at shw treq (DOT _http_version) (vl (in_http_version x)) r;
         vconf REG gv sh (rv_ac V) ds vn VNo srvs lgs si ci;
         iter_sepcon (ac_rep sh acs) srvs;
         opt_host_rep p_host (in_has_host x); opt_header_rep sh_ro p_cl (in_content_length x);
         opt_header_rep sh_ro p_te (in_transfer_encoding x);
         opt_header_rep sh_ro p_ka (in_keep_alive x);
         data_at sh_ro (tarray tschar 8)
           (map Vbyte (chunked_bytes ++ [Byte.zero])) (gv ___stringlit_4);
         lit gv ___stringlit_1 s_no_host; lit gv ___stringlit_2 s_bad_cl;
         lit gv ___stringlit_3 s_te_10; lit gv ___stringlit_5 s_te_unknown;
         lit gv ___stringlit_6 s_cl_te; lit gv ___stringlit_7 s_connect;
         lit gv ___stringlit_8 s_connect_body; lit gv ___stringlit_9 s_trace))%assert).
  { (* server.len == 0 *)
    assert (Hlen0 : in_server_len x = 0).
    { match goal with H : Int64.repr _ = Int64.zero |- _ =>
        apply (f_equal Int64.unsigned) in H;
        rewrite Int64.unsigned_repr, Int64.unsigned_zero in H by rep_lia; exact H end. }
    rewrite Hlen0.
    destruct (Hsrv Hlen0) as [Psrv Nsrv].
    forward_call (gv, sh, shw, shq, r, V, ds, vn, VNo, srvs, lgs, si, ci,
                  (p_host, (p_cl, (p_te, p_ka))), p_srv,
                  (vl (in_content_length_n x), (vl (in_keep_alive_n x),
                    (vi (in_connection_type x), vi (in_chunked x)))), h).
    Intros vret. destruct vret as [xs evs].
    forward.
    Exists xs evs.
    assert (vs_site x VNo V ds srvs lgs evs xs) by (unfold vs_site; rewrite Hlen0; simpl; auto).
    rewrite Hlen0.
    entailer!.
    all: try (destruct xs; reflexivity).
    all: apply derives_refl. }
  { (* server.len != 0 *)
    assert (Hlen_nz : in_server_len x <> 0) by solve_z_neq.
    forward.
    Exists RSame (@nil ev).
    unfold vs_site. rewrite (proj2 (Z.eqb_neq _ _) Hlen_nz). simpl post_req.
    rewrite app_nil_r. entailer!. }
  Intros xs evs.
  match goal with H : vs_site _ _ _ _ _ _ _ _ |- _ => rename H into Hsite end.
  forward_if (PROP (scode xs = VsDefs.NGX_OK)
    LOCAL (temp _r r; gvars gv)
    SEP (RQ r (h ++ evs); LG (rv_clog V); post_req shw shq r V xs;
         field_at shw treq (DOT _headers_in)
           (headers_in_val p_host p_cl p_te p_ka (in_server_len x) p_srv
              (in_content_length_n x) (in_keep_alive_n x)
              (in_connection_type x) (in_chunked x)) r;
         field_at shw treq (DOT _method) (vl (in_method x)) r;
         field_at shw treq (DOT _http_version) (vl (in_http_version x)) r;
         vconf REG gv sh (rv_ac V) ds vn VNo srvs lgs si ci;
         iter_sepcon (ac_rep sh acs) srvs;
         opt_host_rep p_host (in_has_host x); opt_header_rep sh_ro p_cl (in_content_length x);
         opt_header_rep sh_ro p_te (in_transfer_encoding x);
         opt_header_rep sh_ro p_ka (in_keep_alive x);
         data_at sh_ro (tarray tschar 8)
           (map Vbyte (chunked_bytes ++ [Byte.zero])) (gv ___stringlit_4);
         lit gv ___stringlit_1 s_no_host; lit gv ___stringlit_2 s_bad_cl;
         lit gv ___stringlit_3 s_te_10; lit gv ___stringlit_5 s_te_unknown;
         lit gv ___stringlit_6 s_cl_te; lit gv ___stringlit_7 s_connect;
         lit gv ___stringlit_8 s_connect_body; lit gv ___stringlit_9 s_trace)).
  { (* return NGX_ERROR *)
    assert (Herr : scode xs <> VsDefs.NGX_OK).
    { intro E. rewrite E in *. simpl in *. discriminate. }
    assert (Hlen0 : in_server_len x = 0).
    { unfold vs_site in Hsite. destruct (in_server_len x =? 0) eqn:E.
      - apply Z.eqb_eq; auto.
      - destruct Hsite as [-> _]. contradiction. }
    forward.
    Exists xs evs.
    rewrite (spec_err x V xs acs Hlen0 Herr), (post_req_err shw shq r V xs Herr).
    simpl. rewrite app_nil_r. entailer!. }
  { forward. entailer!.
    destruct (scode xs =? VsDefs.NGX_OK) eqn:E; [apply Z.eqb_eq; auto | discriminate]. }
  Intros. rename H into Hok.
  (* the installed server *)
  destruct (installed_in VNo V ds srvs lgs evs xs Hin) as [S [HS HscS]]; auto.
  { unfold vs_site in Hsite. destruct (in_server_len x =? 0).
    - right; auto.
    - left; tauto. }
  apply In_Znth in HS. destruct HS as [i [Hi HiS]].
  assert (Hcs : core_ok ci acs S) by (rewrite Forall_forall in Hcore; apply Hcore; subst S; apply Znth_In; auto).
  destruct Hcs as [Hci [Hsa Hac]].
  rewrite (post_req_ok shw shq r V xs Hok).
  sep_apply (derives_refl' _ _ (vconf_pick REG gv sh (rv_ac V) ds vn VNo srvs lgs si ci acs i Hi)).
  rewrite HiS.
  rewrite (reqb_unfold shw shq r (final_view V xs) FCV FCP).
  rewrite hin_split.
  set (V' := final_view V xs).
  set (x' := prh_x x V xs acs).
  set (FR := vrest REG gv sh (rv_ac V) ds vn VNo srvs lgs si ci acs i).
  match goal with |- semax ?D ?P ?c ?R => change c with prh_rest end.
  eapply semax_post_body.
  2: { eapply semax_pre.
       2: { apply (prh_rest_ok RQ REG LG gv shw shq sh sh_ro r V' p_host p_cl p_te p_ka p_srv x'
                     ci (sv_scl S) (h ++ evs) FR); auto.
            all: try (apply prh_x_valid; auto).
            all: try (unfold x', prh_x, with_vs; simpl; rewrite <- HscS; auto).
            all: try (unfold x', prh_x, with_vs; simpl; rewrite Hok; simpl;
                      rewrite andb_false_r; reflexivity). }
       unfold Verif_prh_rest1.S1, rest_sep, ac_rep, V', x', prh_x, with_vs; cbn [in_server_len in_vs_ok in_has_host in_http_version in_content_length in_content_length_n in_transfer_encoding in_chunked in_connection_type in_keep_alive in_keep_alive_n in_method in_allow_connect].
       rewrite ?clog_final, <- ?HscS, ?Hsa.
       entailer!. }
  (* the postcondition *)
  unfold rest_post. Exists xs evs.
  subst V' x' FR.
  rewrite (prh_events_split evs).
  unfold prh_x, with_vs; cbn [in_server_len in_vs_ok in_has_host in_http_version in_content_length in_content_length_n in_transfer_encoding in_chunked in_connection_type in_keep_alive in_keep_alive_n in_method in_allow_connect].
  rewrite clog_final, <- HscS, Hsa.
  fold (ac_rep sh acs S).
  rewrite (ev_eq h evs _ (in_server_len x =? 0)).
  2: { intro E. unfold vs_site in Hsite. rewrite E in Hsite. tauto. }
  rewrite hin_split.
  go_lowerx. entailer!.
  rewrite (vconf_pick REG gv sh (rv_ac V) ds vn VNo srvs lgs si ci acs i Hi).
  cancel.
Qed.

End Main.
