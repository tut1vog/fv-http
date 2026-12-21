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
From NginxFV Require Verif_conn.

Theorem hl_linked {XR : Type} (Rq : XR -> mpred) :
  In ngx_http_process_header_line_spec (Gprog Rq) /\
  semax_body Vprog (Gprog Rq) f_ngx_http_process_header_line ngx_http_process_header_line_spec.
Proof.
  split.
  - unfold Gprog. simpl. repeat (first [left; reflexivity | right]).
  - exact (body_ngx_http_process_header_line Rq).
Qed.

(** MC-F01: the closure matches the caller.  The caller's [Gprog] [G] and
    composite environment [c] are read off the caller's own [semax_body]
    theorem (no restatement): the contract is an entry of [G], the body
    proved is the callee program's definition of the contract's
    identifier, and the body proof holds in [c]. *)
Section F01.
Context {XR : Type} (Rq : XR -> mpred).
Theorem hl_matches_caller :
  ltac:(let t := type of (Verif_conn.body_ngx_http_process_connection Rq) in
        lazymatch t with @semax_body _ ?G ?c _ _ =>
          exact (In ngx_http_process_header_line_spec G /\
                 In (fst ngx_http_process_header_line_spec,
                     Gfun (Ctypes.Internal f_ngx_http_process_header_line)) (prog_defs prog) /\
                 @semax_body Vprog (Gprog Rq) c f_ngx_http_process_header_line
                   ngx_http_process_header_line_spec) end).
Proof.
  split; [|split].
  - unfold Gprog. simpl. repeat (first [left; reflexivity | right]).
  - simpl. repeat (first [left; reflexivity | right]).
  - exact (body_ngx_http_process_header_line Rq).
Qed.
End F01.
