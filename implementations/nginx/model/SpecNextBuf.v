(** * The buffer that the next request begins in (IV252-IV254)

    [nextbuf]: [r->header_in] when [ngx_http_set_keepalive] has returned.

    - [nb_hand]: the bytes from [start] to [last] with the number of them
      before [pos], what lies behind [pos], and the request's fields
      ([SpecHandoff.handoff]);
    - [nb_cap]: [end - start].

    [nextbuf_ok]: the bytes and the fields are those that keepalive was
    called with ([SpecHandoff.handed]), something is unread, and the bytes
    fit.  Proved for the release's C text in
    proofs/ngx_http_create_request-proof ([NextBuf.buf_model]).  This is what
    the invariant of the request line's loop asks of the buffer
    ([Verif_process_line_new.line_inv_next]). *)

From Stdlib Require Import ZArith List.
From NginxFV Require SpecHandoff.
Local Open Scope Z_scope.
Module SH := NginxFV.SpecHandoff.

Record nextbuf := mkNextBuf { nb_hand : SH.handoff; nb_cap : Z }.
Definition nextbuf_ok (x : nextbuf) : Prop :=
  SH.handed (nb_hand x) /\ (SH.hd_used (nb_hand x) < length (SH.hd_before (nb_hand x)))%nat /\
  Z.of_nat (length (SH.hd_before (nb_hand x))) <= nb_cap x.
