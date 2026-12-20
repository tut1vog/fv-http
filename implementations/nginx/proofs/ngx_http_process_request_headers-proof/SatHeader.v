(** * CL2-03: the header path's global resources are satisfiable

    The contract of [ngx_http_process_request_headers] holds, in
    [frame_rep] ([PrhDefs]), the parser's [lowcase] table and "HTTP"
    literal (CL04: [parse_header_line]'s contract holds them) and the six
    log formats ([fmts_rep]).  [group_vars_eq]: the variables of the four
    programs linked into one (CL2-02, [LinkProgHeader.prog_link_header]).
    [glob_wit_header]: their initial values give these resources (the
    table at the share its C definition has, [Ews]).  So the global part
    of the instantiated preconditions is satisfiable and matches the C
    initialisers.

    Not covered: [ngx_http_core_module] (extern in every unit), the
    objects handed by pointer, the abstract predicates (docs/impl-closure.md,
    CL2-01). *)

Require Import VST.floyd.proofauto.
Require Import compcert.common.Linking.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import LinkProg GlobWit SpecHeader.
From NginxFV Require ngx_http_process_request_headers ngx_http_parse_header_line ngx_http_read_request_header
  ngx_http_alloc_large_header_buffer PrhCross PrhDefs Verif_header.
Module C := ngx_http_process_request_headers.
Module PHL := ngx_http_parse_header_line.
Module RC := ngx_http_read_request_header.
Module PH := Verif_header.
#[local] Existing Instance PrhCross.CompSpecs.

#[local] Instance CCE : change_composite_env PH.CompSpecs PrhCross.CompSpecs.
Proof. make_cs_preserve PH.CompSpecs PrhCross.CompSpecs. Defined.

Lemma arr_u sh n (l : list val) p :
  @data_at PH.CompSpecs sh (tarray tuchar n) l p = @data_at PrhCross.CompSpecs sh (tarray tuchar n) l p.
Proof. erewrite (@data_at_change_composite PH.CompSpecs PrhCross.CompSpecs _ sh (tarray tuchar n)); [reflexivity | apply JMeq_refl | reflexivity]. Qed.

Lemma arr_s sh n (l : list val) p :
  @data_at PH.CompSpecs sh (tarray tschar n) l p = @data_at PrhCross.CompSpecs sh (tarray tschar n) l p.
Proof. erewrite (@data_at_change_composite PH.CompSpecs PrhCross.CompSpecs _ sh (tarray tschar n)); [reflexivity | apply JMeq_refl | reflexivity]. Qed.

Definition group_vars : option (list (ident * globvar type)) :=
  match link_all_parts (program_of_program C.prog) C.prog.(prog_types)
          [PHL.prog; RC.prog; ngx_http_alloc_large_header_buffer.prog] with
  | Some (q, _) => Some (vars_of q) | None => None end.

Definition linked_vars : list (ident * globvar type) :=
  [(PHL.___stringlit_1, PHL.v___stringlit_1); (PHL._lowcase, PHL.v_lowcase);
   (C._ngx_http_core_module, C.v_ngx_http_core_module);
   (RC._ngx_rrh_action, RC.v_ngx_rrh_action); (RC._ngx_rrh_fmt_closed, RC.v_ngx_rrh_fmt_closed);
   (C._ngx_fmt_invalid_x, C.v_ngx_fmt_invalid_x); (C._ngx_fmt_invalid, C.v_ngx_fmt_invalid);
   (C._ngx_fmt_too_many, C.v_ngx_fmt_too_many); (C._ngx_fmt_too_long, C.v_ngx_fmt_too_long);
   (C._ngx_fmt_too_large, C.v_ngx_fmt_too_large); (C._ngx_fmt_timed_out, C.v_ngx_fmt_timed_out)].

Lemma group_vars_eq : group_vars = Some linked_vars.
Proof. vm_compute. reflexivity. Qed.

Definition Vlinked : varspecs := map (fun iv => (fst iv, gvar_info (snd iv))) linked_vars.

Lemma glob_wit_header (gv : globals) :
  @semax PrhCross.CompSpecs NullExtension.Espec
    (func_tycontext C.f_ngx_http_process_request_headers Vlinked nil nil)
    ((PROPx [] (LOCALx [gvars gv] (SEPx [])) * liftx (globvars2pred gv linked_vars) * emp)%logic)
    Sskip
    (normal_ret_assert (PROP () LOCAL () SEP (
       PH.dat Ews (tarray tuchar 256) (map PH.vb lowcase_table) (gv PHL._lowcase);
       PH.dat Ers (tarray tschar 5) (map Vbyte PH.http_lit) (gv PHL.___stringlit_1);
       PrhDefs.fmts_rep gv; TT))).
Proof.
  unfold linked_vars. start_glob_wit.
  unfold PrhDefs.fmts_rep, PrhDefs.FMTS. simpl iter_sepcon.
  to_cstr PrhDefs.fmt_timed_out (gv C._ngx_fmt_timed_out).
  to_cstr PrhDefs.fmt_too_large (gv C._ngx_fmt_too_large).
  to_cstr PrhDefs.fmt_too_long (gv C._ngx_fmt_too_long).
  to_cstr PrhDefs.fmt_invalid (gv C._ngx_fmt_invalid).
  to_cstr PrhDefs.fmt_too_many (gv C._ngx_fmt_too_many).
  to_cstr PrhDefs.fmt_invalid_x (gv C._ngx_fmt_invalid_x).
  match goal with |- ?L |-- ?R =>
    match R with context [data_at Ews (tarray tuchar 256) ?v' _] =>
    match L with context [data_at Ews (tarray tuchar 256) ?v (gv PHL._lowcase)] =>
      sep_apply (data_at_val_eq Ews (tarray tuchar 256) v v' (gv PHL._lowcase) ltac:(vint_list_eq)) end end end.
  match goal with |- ?L |-- ?R =>
    match R with context [data_at Ers (tarray tschar 5) ?v' _] =>
    match L with context [data_at Ers (tarray tschar 5) ?v (gv PHL.___stringlit_1)] =>
      sep_apply (data_at_val_eq Ers (tarray tschar 5) v v' (gv PHL.___stringlit_1) ltac:(vint_list_eq)) end end end.
  rewrite arr_u, arr_s.
  cancel.
Qed.
