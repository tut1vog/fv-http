(** * From the end of one request's body to the next request

    [kept]: one request whose body ended in the buffer that the header was
    parsed in ([ngx_http_discard_request_body], or no body at all).

    - [kp_parsed]: the bytes of [r->header_in] when the header had been
      parsed;
    - [kp_head]: how many of them lie before [pos] then;
    - [kp_body]: [content_length_n] (negative: no such field);
    - [kp_hand]: what [ngx_http_set_keepalive] then found and handed on
      ([SpecHandoff.handoff]).

    [copied]: one request whose body was read into a buffer of its own
    ([ngx_http_copy_pipelined_header] at its end).

    - [cp_unread]: the bytes that [r->header_in] still held;
    - [cp_extra]: the bytes behind the body in the body's buffer.

    [kept_ok], [copied_ok]: the bytes that keepalive finds are those behind
    the body, and the next request gets them.  Proved for the release's C
    text in proofs/ngx_http_create_request-proof ([BodyModel.kept_model],
    [BodyModel.copied_model]); used by implementations/lifecycle/NgxBody.v. *)

From Stdlib Require Import ZArith List.
From NginxFV Require SpecHandoff.
Import ListNotations.
Local Open Scope Z_scope.
Module SH := NginxFV.SpecHandoff.

Definition found (h : SH.handoff) : list Z := skipn (SH.hd_used h) (SH.hd_before h).

Record kept := mkKept { kp_parsed : list Z; kp_head : nat; kp_body : Z; kp_hand : SH.handoff }.
Definition kept_ok (x : kept) : Prop := found (kp_hand x) = skipn (kp_head x + Z.to_nat (kp_body x)) (kp_parsed x) /\ SH.handed (kp_hand x).
(** The body, if there is one, was all in the buffer when the header had been
    parsed: nothing more of the request was read ([BodyModel.kept_inside]). *)
Definition kept_in (x : kept) : Prop := (kp_head x + Z.to_nat (kp_body x) <= length (kp_parsed x))%nat.

Record copied := mkCopied { cp_unread : list Z; cp_extra : list Z; cp_hand : SH.handoff }.
Definition copied_ok (x : copied) : Prop := found (cp_hand x) = cp_unread x ++ cp_extra x /\ SH.handed (cp_hand x).
