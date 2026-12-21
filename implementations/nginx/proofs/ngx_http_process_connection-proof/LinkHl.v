(** * MC06: the [ngx_http_process_header_line] contract of
    [ngx_http_process_connection] is closed

    [Verif_conn.body_ngx_http_process_connection] assumes
    [HdrDefs.ngx_http_process_header_line_spec] (an entry of [Gprog Rq];
    [nginx/ngx_http_process_header_line-ideal] in [callee-contracts.tsv]).
    [Verif_hl.body_ngx_http_process_header_line] is fv-nginx's proof of that
    body (ported unchanged from [ngx_http_process_header_line-proof]; its C
    copy and every file it imports are byte-identical to this unit's).  It
    proves the body against exactly that spec, with the same [Vprog],
    [Gprog Rq] and composite environment.  The function makes no calls (a
    loop over the header list), so no entry of [Gprog Rq] is used by it. *)
Require Import VST.floyd.proofauto.
From NginxFV Require Import HdrDefs Verif_hl ngx_http_header_handlers.

Theorem hl_linked {XR : Type} (Rq : XR -> mpred) :
  In ngx_http_process_header_line_spec (Gprog Rq) /\
  semax_body Vprog (Gprog Rq) f_ngx_http_process_header_line ngx_http_process_header_line_spec.
Proof.
  split.
  - unfold Gprog. simpl. repeat (first [left; reflexivity | right]).
  - exact (body_ngx_http_process_header_line Rq).
Qed.
