(** * CL2-03: the request-line path's global resources are satisfiable

    The precondition of [ngx_http_process_request_line]
    ([Verif_process_line_defs.process_line_spec]) holds [GLOB gv]: the
    parser's [usual] table, the client error array and the eight message
    strings.  Instantiated for CL07a ([LinkReadHeader.RCONF]) it also holds
    the callee's format string [ngx_rrh_fmt_closed].  These are the global
    resources of the frames at the CL03, CL06 and CL07a calls
    ([parse_spec] and [read_spec] hold [usual_at] and [CONF]).

    [group_vars_eq]: the variables of the five programs linked into one
    (CL2-02, [LinkProgReqLine.prog_link_reqline]) are [linked_vars].
    [glob_wit_reqline]: their initial values ([globvars2pred]) give
    [GLOB gv] and the format string.  So the global part of these
    instantiated preconditions is satisfiable, and their contents are
    the C initialisers byte for byte.  Before UL06 the format string and
    the first message were at one identifier ([___stringlit_1]) with
    different bytes, and no such witness exists.

    Not covered (docs/impl-closure.md, CL2-01): [ngx_http_core_module],
    which every unit declares extern (it is defined in nginx's
    ngx_http_core_module.c, outside the verified units); the objects the
    caller is handed by pointer (the request, connection, buffer, pool,
    configuration arrays); the abstract predicates ([rec], [K]). *)

Require Import VST.floyd.proofauto.
Require Import compcert.common.Linking.
From NginxFV Require Import LinkProg GlobWit.
From NginxFV Require ngx_http_process_request_line ngx_http_read_request_header ngx_http_parse_request_line
  ngx_http_host_extract ngx_http_alloc_large_header_buffer Verif_process_line_defs SpecReadHeader.
Module C := ngx_http_process_request_line.
Module RC := ngx_http_read_request_header.
Module P := ngx_http_parse_request_line.
Module D := Verif_process_line_defs.
Module V := SpecReadHeader.
#[local] Existing Instance D.CompSpecs.

Definition group_vars : option (list (ident * globvar type)) :=
  match link_all_parts (program_of_program C.prog) C.prog.(prog_types)
          [P.prog; ngx_http_host_extract.prog; RC.prog; ngx_http_alloc_large_header_buffer.prog] with
  | Some (q, _) => Some (vars_of q) | None => None end.

Definition linked_vars : list (ident * globvar type) :=
  [(P._usual, P.v_usual); (C.___stringlit_8, C.v___stringlit_8); (C.___stringlit_4, C.v___stringlit_4);
   (C.___stringlit_2, C.v___stringlit_2); (C.___stringlit_6, C.v___stringlit_6);
   (C.___stringlit_1, C.v___stringlit_1); (C.___stringlit_5, C.v___stringlit_5);
   (C.___stringlit_3, C.v___stringlit_3); (C.___stringlit_7, C.v___stringlit_7);
   (RC._ngx_http_core_module, RC.v_ngx_http_core_module);
   (C._ngx_http_client_errors, C.v_ngx_http_client_errors);
   (RC._ngx_rrh_action, RC.v_ngx_rrh_action); (RC._ngx_rrh_fmt_closed, RC.v_ngx_rrh_fmt_closed)].

Lemma group_vars_eq : group_vars = Some linked_vars.
Proof. vm_compute. reflexivity. Qed.

Definition Vlinked : varspecs := map (fun iv => (fst iv, gvar_info (snd iv))) linked_vars.

Lemma glob_wit_reqline (gv : globals) :
  @semax D.CompSpecs NullExtension.Espec (func_tycontext C.f_ngx_http_process_request_line Vlinked nil nil)
    ((PROPx [] (LOCALx [gvars gv] (SEPx [])) * liftx (globvars2pred gv linked_vars) * emp)%logic)
    Sskip
    (normal_ret_assert (PROP () LOCAL () SEP (fold_right_sepcon (D.GLOB gv);
       @cstring D.CompSpecs Ers V.msg_closed (gv RC._ngx_rrh_fmt_closed); TT))).
Proof.
  unfold linked_vars. start_glob_wit.
  sep_apply (four_ptrs Ews (gv C._ngx_http_client_errors)); auto.
  unfold D.GLOB, D.usual_at. simpl fold_right_sepcon.
  to_cstr V.msg_closed (gv RC._ngx_rrh_fmt_closed).
  to_cstr D.msg1 (gv C.___stringlit_1). to_cstr D.msg2 (gv C.___stringlit_2).
  to_cstr D.msg3 (gv C.___stringlit_3). to_cstr D.msg4 (gv C.___stringlit_4).
  to_cstr D.msg5 (gv C.___stringlit_5). to_cstr D.msg6 (gv C.___stringlit_6).
  to_cstr D.msg7 (gv C.___stringlit_7). to_cstr D.msg8 (gv C.___stringlit_8).
  rewrite !isptr_offset_val_zero by auto.
  match goal with |- ?L |-- ?R =>
    match R with context [data_at Ews (tarray tuint 8) ?v' _] =>
    match L with context [data_at Ews (tarray tuint 8) ?v (gv P._usual)] =>
      sep_apply (data_at_val_eq Ews (tarray tuint 8) v v' (gv P._usual) ltac:(vint_list_eq)) end end end.
  change (gv D._usual) with (gv P._usual).
  cancel.
Qed.
