(** * CL04: the parse_header_line call edge

    ngx_http_process_request_headers's proof (this unit) calls
    ngx_http_parse_header_line through [Gprog P], whose entry for it is the
    parser's proved contract itself ([Verif_header.ngx_http_parse_header_line_spec],
    the contract of unit ngx_http_parse_header_line-proof-1.31.9, file
    shared with this unit): the caller's struct [ngx_http_request_t] has the
    parser's ten fields as its first ten, and the call site
    ([PrhLemmas.parse_link]) moves between the two views inside the VST
    proof.  So the edge needs no adapter: the contract the caller assumes is
    the one the callee's body is proved against, in this unit's build. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import PrhDefs.
From NginxFV Require Verif_header ngx_http_parse_header_line.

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
