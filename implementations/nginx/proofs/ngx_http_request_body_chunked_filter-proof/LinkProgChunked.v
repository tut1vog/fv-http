(** * CL2-02: the request body filters' unit links with parse_chunked's

    [link] of CompCert's Clight programs ([proofs/_shared/LinkProg.v]): the
    two units agree on every global identifier they both have and on every
    struct and union of the same name.  A precondition of program-level
    linking (L3), not L3 itself. *)

Require Import compcert.common.Linking compcert.cfrontend.Ctypes compcert.cfrontend.Clight.
From NginxFV Require Import LinkProg.
From NginxFV Require ngx_http_request_body_filters ngx_http_parse_chunked.

(** CL05 *)
Lemma prog_link_CL05 :
  exists p, link ngx_http_request_body_filters.prog ngx_http_parse_chunked.prog = Some p.
Proof. link_ok. Qed.
