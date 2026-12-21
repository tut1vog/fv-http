(** * MC05: the [ngx_strncasecmp] contract of [ngx_http_proxy_create_request] is closed

    [Verif_pcr_main] assumes [Verif_pcr_defs.ngx_strncasecmp_spec]
    ([nginx/ngx_strncasecmp-ideal-proxy-request]):
    [ngx_strncasecmp(r->method_name.data, "HEAD", 4)] returns 0 exactly
    when the 4 bytes are "HEAD" up to the case of A-Z.

    The body proof is the one ported for [ngx_http_process_request_header]
    (fv-nginx [ngx_strncasecmp-proof-process-header], local checkout
    7605ab8: [c/ngx_strncasecmp.c], [StrncasecmpDefs], [StrncasecmpLemmas],
    [Verif_strncasecmp.body_ngx_strncasecmp]); the files are shared with
    that unit.  [StrncasecmpAdaptPcr.strncasecmp_pcr_sub] is new: the
    general contract implies this caller's form.

    As in [LinkStrncasecmp]: the body meets the caller's contract
    ([body_strncasecmp_as_pcr]), in the caller's composite environment
    ([body_strncasecmp_pcr_env]), and CompCert's linker accepts the
    caller's program with the callee's ([prog_link_strncasecmp_pcr]).
    [strncasecmp_in_gprog]: the contract is the one in the [Gprog] of
    [Verif_pcr_main.body_pcr]. *)
Require Import VST.floyd.proofauto.
Require Import compcert.common.Linking.
From NginxFV Require Import LinkProg.
From NginxFV Require StrncasecmpDefs Verif_strncasecmp StrncasecmpAdaptPcr Verif_pcr_defs Verif_pcr_spec
  ngx_strncasecmp ngx_http_proxy_create_request.
Module D := StrncasecmpDefs.
Module PD := Verif_pcr_defs.

Corollary body_strncasecmp_as_pcr :
  @semax_body D.Vprog D.Gprog D.CompSpecs ngx_strncasecmp.f_ngx_strncasecmp PD.ngx_strncasecmp_spec.
Proof.
  destruct PD.ngx_strncasecmp_spec as [i phi] eqn:E.
  assert (Hi : i = ngx_strncasecmp._ngx_strncasecmp) by (inversion E; reflexivity). subst i.
  eapply semax_body_funspec_sub; [exact Verif_strncasecmp.body_ngx_strncasecmp | |].
  - replace phi with (snd PD.ngx_strncasecmp_spec) by (rewrite E; reflexivity).
    exact StrncasecmpAdaptPcr.strncasecmp_pcr_sub.
  - compute. repeat constructor; simpl; intuition discriminate.
Qed.

Lemma cs_sub : cspecs_sub D.CompSpecs PD.CompSpecs.
Proof.
  split; [|split]; intros i; unfold sub_option; cbn; rewrite ?Maps.PTree.gempty; trivial.
Qed.

Corollary body_strncasecmp_pcr_env :
  @semax_body D.Vprog D.Gprog PD.CompSpecs ngx_strncasecmp.f_ngx_strncasecmp PD.ngx_strncasecmp_spec.
Proof.
  eapply semax_body_cenv_sub; [exact cs_sub | | exact body_strncasecmp_as_pcr].
  simpl. repeat constructor.
Qed.

Lemma prog_link_strncasecmp_pcr :
  exists p, link ngx_http_proxy_create_request.prog ngx_strncasecmp.prog = Some p.
Proof. link_ok. Qed.

Lemma strncasecmp_in_gprog Rv Rh hkey hidden :
  In PD.ngx_strncasecmp_spec (Verif_pcr_spec.Gprog Rv Rh hkey hidden).
Proof. unfold Verif_pcr_spec.Gprog. simpl. repeat (first [left; reflexivity | right]). Qed.
