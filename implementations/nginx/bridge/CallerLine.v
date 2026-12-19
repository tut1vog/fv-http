(** * CC02-CC05, CPJ: the request-line caller, composed

    [ngx_http_process_request_line] loops: [ngx_http_read_request_header]
    appends bytes to the header buffer, [ngx_http_parse_request_line] runs
    on them from the state the previous call left, and when a call returns
    NGX_AGAIN on a full buffer [ngx_http_alloc_large_header_buffer] either
    empties it (only CR and LF read so far) or moves the line read so far
    to the start of a new buffer and relocates the parser's pointers.

    The pure caller over the client's byte stream ([cfg], [LStep],
    [LStar], the invariant [Inv] and [line_caller]) is fv-nginx's
    [SpecLineCaller.v], pinned in [bridge/nginx/] (it was written here in
    CC02-CC05 and moved there).  fv-nginx proves, in the same Rocq
    development as the VST proof of the C function, that the function's
    contract relation [Run] is simulated by these steps
    ([Verif_process_line_proj.run_proj]) and that a request handed to
    ngx_http_process_request_headers was ended at a caller state reached
    from [Cfg w 0 p0 PNull p0 fresh] with NGX_OK
    ([Verif_process_line_proj.run_headers_stream]).  The two repositories
    share the definitions byte for byte (MANIFEST.sha256), so the
    [LStar] here is the one that theorem concludes.

    This file keeps the two theorems the composition and the dependency
    audit name ([scripts/impl-deps.py]). *)

From Stdlib Require Import ZArith List.
From NginxFV Require Import SpecRequestLine SpecProcessLine SpecProcessLineMove SpecLineCaller.
Open Scope Z_scope.

(** The caller from the start of a request: whatever reads, NGX_AGAIN
    calls, emptied and moved buffers came before, the call that does not
    return NGX_AGAIN returns the code and version of one call on the whole
    stream from the start of the request [o], and [b->pos] at the same
    byte of the stream. *)
Theorem line_caller o w c : 0 <= o <= blen w -> LStar (Cfg w 0 o PNull o fresh) c ->
  r_rc (parse (cbuf c) (c_pos c) (c_m c)) <> NGX_AGAIN ->
  let R := parse (cbuf c) (c_pos c) (c_m c) in let G := parse (c_w c) o fresh in
  r_rc R = r_rc G /\ r_version R = r_version G /\ r_pos G = option_map (fun k => k + c_d c) (r_pos R).
Proof. exact (SpecLineCaller.line_caller o w c). Qed.

(** The fields saved in [*r]: those of the call on the whole stream,
    moved to the buffer's offsets. *)
Theorem line_caller_state o w c : 0 <= o <= blen w -> LStar (Cfg w 0 o PNull o fresh) c ->
  r_rc (parse (cbuf c) (c_pos c) (c_m c)) <> NGX_AGAIN ->
  r_st (parse (cbuf c) (c_pos c) (c_m c)) = shift (c_d c) (r_st (parse (c_w c) o fresh)).
Proof. exact (SpecLineCaller.line_caller_state o w c). Qed.
