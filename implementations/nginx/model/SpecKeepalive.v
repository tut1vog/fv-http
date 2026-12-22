(** * ngx_http_handler: what it leaves in [r->keepalive]

    Independent of C, CompCert and VST.  The fields of [r] the function
    reads before it calls [ngx_http_core_run_phases], as unsigned values,
    and the value of the bitfield [r->keepalive] at that call (nginx
    1.31.10, src/http/ngx_http_core_module.c:855-870):
<<
    if (!r->internal) {
        if (r->method != NGX_HTTP_CONNECT) {
            switch (r->headers_in.connection_type) {
            case 0: r->keepalive = (r->http_version > NGX_HTTP_VERSION_10); break;
            case NGX_HTTP_CONNECTION_CLOSE: r->keepalive = 0; break;
            case NGX_HTTP_CONNECTION_KEEP_ALIVE: r->keepalive = 1; break;
>>
    [KaRun.ka_run_model] (proofs/ngx_http_handler-proof) proves that every
    Clight execution of the function up to that call leaves
    [handler_keepalive] of the fields.  It is stated on the fields, not on
    fv-http's reader: the comparison with [ImplDecide.t_close] is a
    theorem of bridge/IVNgxClose.v. *)

From Stdlib Require Import ZArith.
Open Scope Z_scope.

Definition NGX_HTTP_VERSION_10 : Z := 1000.
Definition NGX_HTTP_CONNECT : Z := 65536.
Definition NGX_HTTP_CONNECTION_CLOSE : Z := 1.
Definition NGX_HTTP_CONNECTION_KEEP_ALIVE : Z := 2.

(** The fields read when [r->internal] is 0 (a client's request; the branch
    of internal redirects is not modelled): [r->method],
    [r->headers_in.connection_type] (2 bits), [r->http_version], and
    [r->keepalive] (1 bit) before the call. *)
Record ka_in : Type := mkKaIn {
  ka_method   : Z;
  ka_ctype    : Z;
  ka_version  : Z;
  ka_old      : Z
}.

Definition handler_keepalive (i : ka_in) : Z :=
  if ka_method i =? NGX_HTTP_CONNECT then ka_old i
  else if ka_ctype i =? 0 then (if NGX_HTTP_VERSION_10 <? ka_version i then 1 else 0)
  else if ka_ctype i =? NGX_HTTP_CONNECTION_CLOSE then 0
  else if ka_ctype i =? NGX_HTTP_CONNECTION_KEEP_ALIVE then 1
  else ka_old i.
