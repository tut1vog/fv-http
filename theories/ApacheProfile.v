(** * Apache httpd 2.4.72: the H1 request profile (read from source, tested)

    This file is data, not a proof.  [apache_profile] records the RFC
    choice Apache httpd's HTTP/1.1 request reader makes at each decision
    point of the catalogue ([Catalogue.Point]), and [apache_cdev] /
    [apache_hdev] give its values in the chunk and field-line deviation
    vocabularies of [Deviation.v].  Each value was read from the httpd
    source (tag 2.4.72, commit bb4b9b7c) and checked against an httpd
    2.4.72 built from the release tarball, as a server and as a reverse
    proxy (mod_proxy_http): see [docs/apache-profile.md].

    Like [EnvoyProfile.v] and [TomcatProfile.v], and unlike [NgxReq.v] or
    [HapReq.v], there is no function model of the C parser and no
    refinement theorem, so nothing here says the profile is complete.
    httpd's reader is C, but it is spread over the input filter chain
    (bucket brigades, [ap_rgetline_core]'s folding by speculative reads,
    the HTTP_IN filter's chunk state machine); a VST model is future work.

    Configuration: the defaults.  [HttpProtocolOptions Strict
    LenientMethods Allow0.9] (the compiled-in default: conformance unset
    is not "Unsafe"), [MergeTrailers off], no [StrictHostCheck].

    Source tags in the comments below:
    PR = server/protocol.c, HF = modules/http/http_filters.c,
    UT = server/util.c, VH = server/vhost.c,
    TC = server/gen_test_char.c (the byte classes). *)

From FvHttp Require Import Spec Deviation.

Definition apache_profile : Profile :=
  {| bare_lf_start := false;
       (* PR read_request_line passes AP_GETLINE_CRLF in strict mode:
          ap_rgetline_core returns APR_EINVAL (400) on a line that ends in
          LF without CR.  Empty lines before the request line too. *)
     bare_lf_fields := false;
       (* PR ap_get_mime_headers_core: the same AP_GETLINE_CRLF. *)
     bare_lf_trailer := false;
       (* HF read_chunked_trailers calls ap_get_mime_headers: the same. *)
     skip_leading_empty := true;
       (* PR read_request_line: up to DEFAULT_LIMIT_BLANK_LINES (10) empty
          lines are skipped (the limit is in [apache_limits]). *)
     lenient_request_line := false;
       (* PR ap_parse_request_line, strict: one SP between the parts;
          HTAB, VT, FF, CR or a run of SP is rrl_badwhitespace or
          rrl_excesswhitespace, 400. *)
     consume_ws_lines := false;
       (* PR: a folded line before the first field line is APLOGNO 03442,
          400. *)
     unfold_obs_fold_fields := true;
       (* PR: an obs-fold line is appended to the previous line with its
          leading SP/HTAB dropped and one SP in their place ("Replace
          obs-fold w/ SP per RFC 7230 3.2.4").  A fold that is only
          whitespace is 400 (03443). *)
     unfold_obs_fold_trailer := true;
       (* Same code for trailers. *)
     te_with_cl := true;
       (* PR ap_read_request: Transfer-Encoding chunked with
          Content-Length unsets Content-Length and sets
          conn->keepalive = AP_CONN_CLOSE. *)
     cl_duplicates := false;
       (* Two Content-Length lines are merged by apr_table_compress into
          "3, 3", which ap_parse_strict_length (UT) refuses: 400. *)
     te_in_http10 := true;
       (* No version check on Transfer-Encoding: an HTTP/1.0 request is
          read as chunked.  httpd does not close afterwards: deviation A3. *)
     other_codings := true;
       (* UT ap_is_chunked accepts any value whose last element is
          "chunked" ("gzip, chunked"); the content is de-chunked and the
          other codings are left to the application. *)
     bare_cr_start := false;
     bare_cr_fields := false;
     bare_cr_trailer := false;
     bare_cr_chunk := false;
       (* A line ends at LF only.  A CR elsewhere in the request line is
          whitespace other than SP (400), in a field value a CTL (400,
          TC T_HTTP_CTRLS), in a chunk line "LF expected" (HF
          parse_chunk_size, 400). *)
     nul_sp_fields := false;
     nul_sp_trailer := false;
       (* PR ap_rgetline_core, PR#43039: a line holding a NUL is
          APR_EINVAL, 400 ("NULL bytes in header"). *)
     ctl_fields := false;
     ctl_trailer := false;
       (* PR: ap_scan_http_field_content stops at a CTL other than HTAB;
          the value is "malformed", 400 (02427). *)
     userinfo_ok := false;
       (* PR ap_parse_request_line, strict: a target with user or
          password is 400 (02422). *)
     chunked_params := false;
       (* UT ap_is_chunked: "chunked;a=b" does not end in "chunked": the
          request is 400 (02539). *)
     ws_colon := false;
       (* PR, strict: the name must be token characters up to ":" (02426). *)
     comp_params := true
       (* ap_is_chunked looks at nothing before the last element:
          "gzip;a=b, chunked" is accepted (and more, deviation A1). *) |}.

(** Chunk lines (HF parse_chunk_size, strict): after the hex digits up to
    ten SP/HTAB may come (an errata of RFC 7230), then ";" opens an
    extension whose bytes are not checked except that a CTL other than
    HTAB is refused; the line ends in CRLF.  So "3 " CRLF and "3;;;=="
    CRLF are accepted, which [chunk_ext] is not: [ext_skip] (deviation
    A2).  Trailers are read as field lines and a bad one is 400, so not
    [trailer_skip].  The size is accumulated in a signed 64-bit apr_off_t;
    overflow is 413: [size_limit] 2^63 - 1. *)
Definition apache_cdev : ChunkDev := mkChunkDev true false (Some 9223372036854775807) false false.

(** Field lines: names are tokens (a bad name is 400, never dropped),
    values end at CRLF, OWS is trimmed from both ends.  No deviation. *)
Definition apache_hdev : HeaderDev := rfc_hdev.
