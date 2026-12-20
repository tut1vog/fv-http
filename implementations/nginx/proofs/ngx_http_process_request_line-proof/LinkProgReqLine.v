(** * CL2-02: the request-line path's units link

    [link] of CompCert's Clight programs ([proofs/_shared/LinkProg.v]) on
    the request-line processing unit and each of its four callees' units.
    Each succeeds, so the two units agree on every global identifier they
    both have (no name with two definitions, no private symbol of one named
    in the other, externals with their definitions' signatures) and on
    every struct and union of the same name.  [prog_link_reqline] links
    the five programs into one.

    [ul06_clash_detected]: the copy of [ngx_http_read_request_header] from
    before the UL06 fix (two string literals clightgen names
    [___stringlit_1], [___stringlit_2], as it names the caller's first two)
    does not link with the caller: the check finds the clash that made
    CL07a's instantiated precondition unsatisfiable.

    This is a precondition of program-level linking (L3), not L3 itself. *)

Require Import Coq.Lists.List. Import ListNotations.
Require Import compcert.common.Linking compcert.common.AST.
Require Import compcert.cfrontend.Ctypes compcert.cfrontend.Clight.
From NginxFV Require Import LinkProg.
From NginxFV Require ngx_http_process_request_line ngx_http_parse_request_line
  ngx_http_host_extract ngx_http_read_request_header
  ngx_http_alloc_large_header_buffer rrh_ul06_regress.
Module C := ngx_http_process_request_line.

(** CL03 *)
Lemma prog_link_CL03 : exists p, link C.prog ngx_http_parse_request_line.prog = Some p.
Proof. link_ok. Qed.

(** CL06 *)
Lemma prog_link_CL06 : exists p, link C.prog ngx_http_host_extract.prog = Some p.
Proof. link_ok. Qed.

(** CL07a *)
Lemma prog_link_CL07a : exists p, link C.prog ngx_http_read_request_header.prog = Some p.
Proof. link_ok. Qed.

(** CL08a (the edge is still A: its contract is not linked) *)
Lemma prog_link_CL08a : exists p, link C.prog ngx_http_alloc_large_header_buffer.prog = Some p.
Proof. link_ok. Qed.

Lemma prog_link_reqline : exists p,
  link_all C.prog [ngx_http_parse_request_line.prog; ngx_http_host_extract.prog;
                   ngx_http_read_request_header.prog; ngx_http_alloc_large_header_buffer.prog] = Some p.
Proof. link_all_ok. Qed.

Lemma ul06_clash_detected :
  link (program_of_program C.prog) (program_of_program rrh_ul06_regress.prog) = None.
Proof. vm_compute. reflexivity. Qed.
