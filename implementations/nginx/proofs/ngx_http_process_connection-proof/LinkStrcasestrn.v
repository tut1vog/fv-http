(** * MC04: the [ngx_strcasestrn] contract of [ngx_http_process_connection] is closed

    [Verif_conn.body_ngx_http_process_connection] assumes
    [HdrDefs.ngx_strcasestrn_spec] ([nginx/ngx_strcasestrn-ideal]:
    [SpecStrn.strstrn_fs true] in this unit's environment).

    Ported unchanged from fv-nginx [ngx_strcasestrn-proof] (local checkout
    7605ab8): [StrnDefs] (the environment of [c/ngx_string_strn.c], already
    this unit's C copy, and its contracts) and
    [Verif_strcasestrn.body_ngx_strcasestrn].  That body calls
    [ngx_strncasecmp], assumed there as [SpecStrn.strncasecmp_fs]
    ([nginx/ngx_strncasecmp-ideal-strcasestrn]); its body proof
    [Verif_strncasecmp.body_ngx_strncasecmp] is the one MC05 ports for
    [ngx_http_process_request_header] (fv-nginx [ngx_strncasecmp-proof],
    [c/ngx_strncasecmp.c]).

    Both contracts are stated over [{cs : compspecs}] and mention only
    arrays of [unsigned char]/[char], so they mean the same in every
    environment; [strcasestrn_x] and [strncasecmp_x] say so.  The bodies
    then hold in this unit's environment ([cs_sub_strn], [cs_sub_ncase]),
    and the three Clight programs link ([prog_link_strcasestrn]).  The
    third entry of [StrnDefs.Gprog], [strncmp], is used by [ngx_strstrn]
    only; [ngx_strcasestrn] calls [ngx_strncasecmp] alone.
    [strcasestrn_in_gprog], [strncasecmp_in_strn_gprog]: the two contracts
    are the ones in [HdrDefs.Gprog] and [StrnDefs.Gprog]. *)
Require Import VST.floyd.proofauto.
Require Import compcert.common.Linking.
From NginxFV Require Import LinkProg LibcGeneral SpecStrn.
From NginxFV Require HdrDefs StrnDefs StrncasecmpDefs Verif_strcasestrn Verif_strncasecmp
  ngx_http_header_handlers ngx_string_strn ngx_strncasecmp.
From NginxFV Require Verif_conn.
Module H := HdrDefs.
Module S := StrnDefs.
Module N := StrncasecmpDefs.
Local Open Scope logic.

Section X.
Context (cs1 cs2 : compspecs) (CCE : change_composite_env cs1 cs2).

Lemma da_u sh n (v : list val) p :
  @data_at cs1 sh (tarray tuchar n) v p = @data_at cs2 sh (tarray tuchar n) v p.
Proof. apply (f_equal (fun F => F p)); apply data_at_change_composite; [apply JMeq_refl | reflexivity]. Qed.

Lemma da_s sh n (v : list val) p :
  @data_at cs1 sh (tarray tschar n) v p = @data_at cs2 sh (tarray tschar n) v p.
Proof. apply (f_equal (fun F => F p)); apply data_at_change_composite; [apply JMeq_refl | reflexivity]. Qed.

Lemma strstrn_x ci : funspec_sub (@strstrn_fs cs2 ci) (@strstrn_fs cs1 ci).
Proof.
  apply NDsubsume_subsume.
  { split; reflexivity. }
  split; [split; reflexivity|].
  intros [[[[[[sh1 p1] l1] sh2] p2] l2] n] gargs.
  normalize. unfold_for_go_lower. simpl. Intros.
  Exists (sh1, p1, l1, sh2, p2, l2, n) emp.
  rewrite !da_u, !da_s.
  apply andp_right.
  - entailer!.
  - apply prop_right. intro rho. unfold_for_go_lower; simpl.
    rewrite ?da_u, ?da_s. entailer!.
Qed.

Lemma strncasecmp_x : funspec_sub (@strncasecmp_fs cs2) (@strncasecmp_fs cs1).
Proof.
  apply NDsubsume_subsume.
  { split; reflexivity. }
  split; [split; reflexivity|].
  intros [[[[[[sh1 p1] l1] sh2] p2] l2] n] gargs.
  normalize. unfold_for_go_lower. simpl. Intros.
  Exists (sh1, p1, l1, sh2, p2, l2, n) emp.
  rewrite !da_u, !da_s.
  apply andp_right.
  - entailer!.
  - apply prop_right. intro rho. unfold_for_go_lower; simpl. Intros v. Exists v.
    rewrite ?da_u, ?da_s. entailer!.
Qed.
End X.

#[local] Instance CCE_HS : change_composite_env H.CompSpecs S.CompSpecs.
Proof. make_cs_preserve H.CompSpecs S.CompSpecs. Defined.
#[local] Instance CCE_SN : change_composite_env S.CompSpecs N.CompSpecs.
Proof. make_cs_preserve S.CompSpecs N.CompSpecs. Defined.

Lemma cs_sub_strn : cspecs_sub S.CompSpecs H.CompSpecs.
Proof.
  split; [|split]; intros i; unfold sub_option; cbn; rewrite ?Maps.PTree.gempty; trivial.
Qed.

Lemma cs_sub_ncase : cspecs_sub N.CompSpecs H.CompSpecs.
Proof.
  split; [|split]; intros i; unfold sub_option; cbn; rewrite ?Maps.PTree.gempty; trivial.
Qed.

(** [ngx_strcasestrn]'s body meets this unit's contract, in this unit's environment. *)
Corollary body_strcasestrn_caller_env :
  @semax_body S.Vprog S.Gprog H.CompSpecs ngx_string_strn.f_ngx_strcasestrn H.ngx_strcasestrn_spec.
Proof.
  eapply semax_body_cenv_sub; [exact cs_sub_strn | |].
  - simpl. repeat constructor.
  - eapply semax_body_funspec_sub; [exact Verif_strcasestrn.body_ngx_strcasestrn | |].
    + exact (strstrn_x H.CompSpecs S.CompSpecs CCE_HS true).
    + compute. repeat constructor; simpl; intuition discriminate.
Qed.

(** The [ngx_strncasecmp] entry of [StrnDefs.Gprog] has a body proof, in the same environment. *)
Corollary body_strncasecmp_strn_env :
  @semax_body N.Vprog N.Gprog H.CompSpecs ngx_strncasecmp.f_ngx_strncasecmp S.ngx_strncasecmp_spec.
Proof.
  eapply semax_body_cenv_sub; [exact cs_sub_ncase | |].
  - simpl. repeat constructor.
  - eapply semax_body_funspec_sub; [exact Verif_strncasecmp.body_ngx_strncasecmp | |].
    + exact (strncasecmp_x S.CompSpecs N.CompSpecs CCE_SN).
    + compute. repeat constructor; simpl; intuition discriminate.
Qed.

Lemma prog_link_strcasestrn :
  exists p, link_all ngx_http_header_handlers.prog [ngx_string_strn.prog; ngx_strncasecmp.prog] = Some p.
Proof. link_all_ok. Qed.

Lemma strcasestrn_in_gprog {X : Type} (Rq : X -> mpred) :
  In H.ngx_strcasestrn_spec (H.Gprog Rq).
Proof. unfold H.Gprog. simpl. repeat (first [left; reflexivity | right]). Qed.

Lemma strncasecmp_in_strn_gprog : In S.ngx_strncasecmp_spec S.Gprog.
Proof. unfold S.Gprog. simpl. repeat (first [left; reflexivity | right]). Qed.

(** MC-F01: the closure matches the caller.  The caller's [Gprog] [G] and
    composite environment [c] are read off the caller's own [semax_body]
    theorem (no restatement): the contract is an entry of [G], the body
    proved is the callee program's definition of the contract's
    identifier, and the body proof holds in [c]. *)
Section F01.
Context {XR : Type} (Rq : XR -> mpred).
Theorem strcasestrn_matches_caller :
  ltac:(let t := type of (Verif_conn.body_ngx_http_process_connection Rq) in
        lazymatch t with @semax_body _ ?G ?c _ _ =>
          exact (In H.ngx_strcasestrn_spec G /\
                 In (fst H.ngx_strcasestrn_spec, Gfun (Ctypes.Internal ngx_string_strn.f_ngx_strcasestrn))
                    (prog_defs ngx_string_strn.prog) /\
                 @semax_body S.Vprog S.Gprog c ngx_string_strn.f_ngx_strcasestrn H.ngx_strcasestrn_spec) end).
Proof.
  split; [|split].
  - unfold H.Gprog. simpl. repeat (first [left; reflexivity | right]).
  - simpl. repeat (first [left; reflexivity | right]).
  - exact body_strcasestrn_caller_env.
Qed.
End F01.

(** The caller of [ngx_strncasecmp] here is [ngx_strcasestrn]'s body, as
    placed in this unit's environment by [body_strcasestrn_caller_env]. *)
Theorem strncasecmp_strn_matches_caller :
  ltac:(let t := type of body_strcasestrn_caller_env in
        lazymatch t with @semax_body _ ?G ?c _ _ =>
          exact (In S.ngx_strncasecmp_spec G /\
                 In (fst S.ngx_strncasecmp_spec, Gfun (Ctypes.Internal ngx_strncasecmp.f_ngx_strncasecmp))
                    (prog_defs ngx_strncasecmp.prog) /\
                 @semax_body N.Vprog N.Gprog c ngx_strncasecmp.f_ngx_strncasecmp S.ngx_strncasecmp_spec) end).
Proof.
  split; [|split].
  - unfold S.Gprog. simpl. repeat (first [left; reflexivity | right]).
  - simpl. repeat (first [left; reflexivity | right]).
  - exact body_strncasecmp_strn_env.
Qed.
