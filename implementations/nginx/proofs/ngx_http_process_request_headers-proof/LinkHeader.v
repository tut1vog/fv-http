(** * CL04: the parse_header_line call edge

    ngx_http_process_request_headers's proof (this unit) calls
    ngx_http_parse_header_line through [Gprog P], whose entry for it is the
    parser's proved contract itself ([Verif_header.ngx_http_parse_header_line_spec],
    the contract of unit ngx_http_parse_header_line-proof-1.31.9, file
    shared with this unit).  Since UL both C files include
    [clight/_shared/ngx_http_shim.h]; the contract holds the ten fields of
    [*r] and the two of [*b] it uses one [field_at] each, and the call site
    moves them between the two units' environments
    ([PrhCross.req_at_cross], [fx_pos], [fx_last]) inside the VST proof.
    So the edge needs no adapter (L1: [parse_header_line_linked]).  The
    callee's composite environment (the structs the parser's C uses) is
    contained in this unit's ([cs_sub_header]), so the body proof holds in
    this unit's environment too ([body_parse_header_line_caller_env], L2).
    Before UL the callee's [ngx_http_request_t] was a 10-field prefix of
    this unit's and the environments were not contained in each other. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import PrhCross PrhDefs.
From NginxFV Require Verif_header ngx_http_parse_header_line ShimEnv.

Theorem parse_header_line_assumed P :
  initial_world.find_id ngx_http_parse_header_line._ngx_http_parse_header_line (Gprog P) =
  Some (snd Verif_header.ngx_http_parse_header_line_spec).
Proof. reflexivity. Qed.

Corollary parse_header_line_linked P :
  initial_world.find_id ngx_http_parse_header_line._ngx_http_parse_header_line (Gprog P) =
    Some (snd Verif_header.ngx_http_parse_header_line_spec) /\
  @semax_body Verif_header.Vprog Verif_header.Gprog Verif_header.CompSpecs
    ngx_http_parse_header_line.f_ngx_http_parse_header_line Verif_header.ngx_http_parse_header_line_spec.
Proof. split; [apply parse_header_line_assumed | exact Verif_header.body_ngx_http_parse_header_line]. Qed.

(** The parser's composite environment is part of this unit's (UL: both
    from [ngx_http_shim.h]). *)
Lemma cs_sub_header : cspecs_sub Verif_header.CompSpecs PrhCross.CompSpecs.
Proof.
  split; [|split]; intros i; unfold sub_option; simpl;
  destruct (Maps.PTree.get i _) eqn:E; auto;
  revert E; compute; repeat (destruct i; try (intro E; discriminate E)); intro E; inversion E; reflexivity.
Qed.

(** L2: the parser's body meets the contract this unit assumes, in this
    unit's composite environment. *)
Corollary body_parse_header_line_caller_env :
  @semax_body Verif_header.Vprog Verif_header.Gprog PrhCross.CompSpecs
    ngx_http_parse_header_line.f_ngx_http_parse_header_line Verif_header.ngx_http_parse_header_line_spec.
Proof.
  apply (@semax_body_cenv_sub Verif_header.CompSpecs PrhCross.CompSpecs cs_sub_header);
    [| exact Verif_header.body_ngx_http_parse_header_line].
  simpl. repeat constructor.
Qed.

(** CL2-09: the parser's body in the shared environment [ShimEnv] (UL09),
    where CL07b and the caller's own body
    ([LinkReadHeaderB.body_process_headers_shared_env]) hold. *)
Lemma cs_sub_shim : cspecs_sub Verif_header.CompSpecs ShimEnv.CompSpecs.
Proof. ShimEnv.shim_sub. Qed.

Corollary body_parse_header_line_shared_env :
  @semax_body Verif_header.Vprog Verif_header.Gprog ShimEnv.CompSpecs
    ngx_http_parse_header_line.f_ngx_http_parse_header_line Verif_header.ngx_http_parse_header_line_spec.
Proof.
  apply (@semax_body_cenv_sub Verif_header.CompSpecs ShimEnv.CompSpecs cs_sub_shim);
    [| exact Verif_header.body_ngx_http_parse_header_line].
  simpl. repeat constructor.
Qed.
