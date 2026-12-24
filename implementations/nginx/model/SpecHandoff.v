(** * What one call of [ngx_http_set_keepalive] hands to the next request

    [handoff]: one pipelined step on a kept connection.

    - [hd_before]: the bytes of the buffer [r->header_in] of the request
      that ends, from any place before [pos] up to [last];
    - [hd_used]: how many of them lie before [pos]: the request that ends
      has consumed them;
    - [hd_next]: the bytes from [pos] to [last] of the next request's
      [header_in], as [ngx_http_process_request_line] finds them;
    - [hd_init]: what that request's fields hold there
      ([SpecRequestInit.req_init]).

    [handed]: no byte is lost, repeated or changed, and the fields are those
    of a new request.  Proved for the release's C text in
    proofs/ngx_http_create_request-proof ([Handoff.hand_model]); used by
    implementations/lifecycle/NgxHand.v. *)

From Stdlib Require Import ZArith List.
From NginxFV Require SpecRequestInit.
Import ListNotations.

Record handoff := mkHand {
  hd_before : list Z;
  hd_used : nat;
  hd_next : list Z;
  hd_init : SpecRequestInit.req_init }.

Definition handed (h : handoff) : Prop :=
  hd_next h = skipn (hd_used h) (hd_before h) /\ hd_init h = SpecRequestInit.new_request.
