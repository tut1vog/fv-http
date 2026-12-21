(** * MC05: the [ngx_strncasecmp] contract of [ngx_http_process_request_header] is closed

    [Verif_prh_header.body_ngx_http_process_request_header] assumes
    [PrhDefs.ngx_strncasecmp_spec] ([nginx/ngx_strncasecmp-ideal-process-header]):
    [ngx_strncasecmp(h->value.data, "chunked", 7)] returns 0 exactly when
    the 7-byte value is "chunked" up to the case of A-Z.

    Ported unchanged from fv-nginx [ngx_strncasecmp-proof-process-header]
    (local checkout 7605ab8): the C copy [c/ngx_strncasecmp.c] (nginx's
    function, verbatim), [StrncasecmpDefs] (its environment and the general
    contract [SpecStrn.strncasecmp_fs]), [StrncasecmpLemmas],
    [Verif_strncasecmp.body_ngx_strncasecmp] (the body meets the general
    contract; it calls nothing) and [StrncasecmpAdaptPrh.strncasecmp_prh_sub]
    (the general contract implies the caller's form).  The files they import
    are byte-identical to this unit's.

    Here, as for the CL edges: the body meets the caller's contract
    ([body_strncasecmp_as_caller]), in the caller's composite environment
    ([body_strncasecmp_caller_env]; [ngx_strncasecmp.c] declares no struct),
    and CompCert's linker accepts the caller's program with the callee's
    ([prog_link_strncasecmp]).  [strncasecmp_in_gprog]: the contract is
    the one in the [Gprog] of [Verif_prh_header.body_ngx_http_process_request_header]. *)
Require Import VST.floyd.proofauto.
Require Import compcert.common.Linking.
From NginxFV Require Import LinkProg.
From NginxFV Require StrncasecmpDefs Verif_strncasecmp StrncasecmpAdaptPrh PrhDefs PrhVsLayout VsDefs
  ngx_strncasecmp ngx_http_process_request_header.
From NginxFV Require Verif_prh_header.
Module D := StrncasecmpDefs.
Module PD := PrhDefs.

Corollary body_strncasecmp_as_caller :
  @semax_body D.Vprog D.Gprog D.CompSpecs ngx_strncasecmp.f_ngx_strncasecmp PD.ngx_strncasecmp_spec.
Proof.
  destruct PD.ngx_strncasecmp_spec as [i phi] eqn:E.
  assert (Hi : i = ngx_strncasecmp._ngx_strncasecmp) by (inversion E; reflexivity). subst i.
  eapply semax_body_funspec_sub; [exact Verif_strncasecmp.body_ngx_strncasecmp | |].
  - replace phi with (snd PD.ngx_strncasecmp_spec) by (rewrite E; reflexivity).
    exact StrncasecmpAdaptPrh.strncasecmp_prh_sub.
  - compute. repeat constructor; simpl; intuition discriminate.
Qed.

Lemma cs_sub : cspecs_sub D.CompSpecs PrhVsLayout.CompSpecs.
Proof.
  split; [|split]; intros i; unfold sub_option; cbn; rewrite ?Maps.PTree.gempty; trivial.
Qed.

Corollary body_strncasecmp_caller_env :
  @semax_body D.Vprog D.Gprog PrhVsLayout.CompSpecs ngx_strncasecmp.f_ngx_strncasecmp PD.ngx_strncasecmp_spec.
Proof.
  eapply semax_body_cenv_sub; [exact cs_sub | | exact body_strncasecmp_as_caller].
  simpl. repeat constructor.
Qed.

Lemma prog_link_strncasecmp :
  exists p, link ngx_http_process_request_header.prog ngx_strncasecmp.prog = Some p.
Proof. link_ok. Qed.

Lemma strncasecmp_in_gprog RQ REG LG :
  In PD.ngx_strncasecmp_spec (PD.Gprog RQ REG LG).
Proof. unfold PD.Gprog. simpl. repeat (first [left; reflexivity | right]). Qed.

(** MC-F01: the closure matches the caller.  The caller's [Gprog] [G] and
    composite environment [c] are read off the caller's own [semax_body]
    theorem (no restatement): the contract is an entry of [G], the body
    proved is the callee program's definition of the contract's
    identifier, and the body proof holds in [c]. *)
Section F01.
Variables (RQ : val -> list VsDefs.ev -> mpred) (REG LG : val -> mpred).
Theorem strncasecmp_matches_caller :
  ltac:(let t := type of (Verif_prh_header.body_ngx_http_process_request_header RQ REG LG) in
        lazymatch t with @semax_body _ ?G ?c _ _ =>
          exact (In PD.ngx_strncasecmp_spec G /\
                 In (fst PD.ngx_strncasecmp_spec, Gfun (Ctypes.Internal ngx_strncasecmp.f_ngx_strncasecmp))
                    (prog_defs ngx_strncasecmp.prog) /\
                 @semax_body D.Vprog D.Gprog c ngx_strncasecmp.f_ngx_strncasecmp PD.ngx_strncasecmp_spec) end).
Proof.
  split; [|split].
  - unfold PD.Gprog. simpl. repeat (first [left; reflexivity | right]).
  - simpl. repeat (first [left; reflexivity | right]).
  - exact body_strncasecmp_caller_env.
Qed.
End F01.
