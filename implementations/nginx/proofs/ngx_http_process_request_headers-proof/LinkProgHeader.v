(** * CL2-02: the header processing unit links with its callees' units

    [link] of CompCert's Clight programs ([proofs/_shared/LinkProg.v]) on
    the header processing unit and each of its three callees' units: they
    agree on every global identifier they both have and on every struct and
    union of the same name.  [prog_link_header] links the four programs
    into one.

    Before CL2-02 the caller's C copy declared the parser unit's static
    [lowcase] table and its "HTTP" literal [__stringlit_1] extern (with two
    never-called functions returning them), so that its contract could name
    them; [link] refused it, those symbols being private in the parser's
    program.  The contract now names them by the parser unit's identifiers
    and the declarations are gone (copy note 6).

    A precondition of program-level linking (L3), not L3 itself. *)

Require Import Coq.Lists.List. Import ListNotations.
Require Import compcert.common.Linking compcert.cfrontend.Ctypes compcert.cfrontend.Clight.
From NginxFV Require Import LinkProg.
From NginxFV Require ngx_http_process_request_headers ngx_http_parse_header_line
  ngx_http_read_request_header ngx_http_alloc_large_header_buffer.
Module C := ngx_http_process_request_headers.

(** CL04 *)
Lemma prog_link_CL04 : exists p, link C.prog ngx_http_parse_header_line.prog = Some p.
Proof. link_ok. Qed.

(** CL07b (the edge is still A: its contract is not linked) *)
Lemma prog_link_CL07b : exists p, link C.prog ngx_http_read_request_header.prog = Some p.
Proof. link_ok. Qed.

(** CL08b (the edge is still A) *)
Lemma prog_link_CL08b : exists p, link C.prog ngx_http_alloc_large_header_buffer.prog = Some p.
Proof. link_ok. Qed.

Lemma prog_link_header : exists p,
  link_all C.prog [ngx_http_parse_header_line.prog; ngx_http_read_request_header.prog;
                   ngx_http_alloc_large_header_buffer.prog] = Some p.
Proof. link_all_ok. Qed.
