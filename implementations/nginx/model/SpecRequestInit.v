(** * What a new request holds in the fields that the later code reads first

    [req_init]: the values of the fields of [ngx_http_request_t] that are
    read before the code that handles the request has written them:

    - [headers_in]: the length of [server], [connection_type],
      [content_length_n], [chunked], [keep_alive_n];
    - [keepalive];
    - the request line parser's fields: [method], [http_version], [state],
      the four URI flags, [http_minor], [http_major];
    - [ri_set]: which of the pointers named in [ptr_names] are not NULL.
      [header_names]: the header fields of [headers_in], in the order of the
      struct, for a default configuration (without the realip and DAV
      modules, whose five fields the struct then does not have).
      [parser_names]: the pointers of the request line parser.

    [new_request] is what [ngx_http_create_request] leaves.  Proved for the
    release's C text in proofs/ngx_http_create_request-proof; used by
    implementations/lifecycle/NgxInit.v and, for the parser's part, by
    proofs/ngx_http_process_request_line-proof/Verif_process_line_new.v. *)

From Stdlib Require Import String ZArith List.
Import ListNotations.
Local Open Scope Z_scope.

Record req_init := mkInit {
  ri_server_len : Z;
  ri_ctype : Z;
  ri_clen : Z;
  ri_chunked : Z;
  ri_ka_n : Z;
  ri_keepalive : Z;
  ri_method : Z;
  ri_version : Z;
  ri_state : Z;
  ri_complex : Z;
  ri_quoted : Z;
  ri_plus : Z;
  ri_empty : Z;
  ri_minor : Z;
  ri_major : Z;
  ri_set : list string }.

Definition header_names : list string :=
  ["host"; "connection"; "if_modified_since"; "if_unmodified_since"; "if_match"; "if_none_match"; "user_agent"; "referer";
   "content_length"; "content_range"; "content_type"; "range"; "if_range"; "transfer_encoding"; "te"; "expect"; "upgrade";
   "accept_encoding"; "via"; "authorization"; "proxy_authorization"; "keep_alive"; "x_forwarded_for"; "accept";
   "accept_language"; "cookie"]%string.
Definition parser_names : list string :=
  ["http_protocol.data"; "uri_start"; "uri_end"; "uri_ext"; "args_start"; "request_start"; "request_end"; "method_end";
   "schema_start"; "schema_end"; "host_start"; "host_end"]%string.
Definition ptr_names : list string := header_names ++ parser_names.

(** [NGX_HTTP_UNKNOWN] is 1, [NGX_HTTP_VERSION_10] is 1000. *)
Definition new_request : req_init := mkInit 0 0 (-1) 0 (-1) 0 1 1000 0 0 0 0 0 0 0 [].
