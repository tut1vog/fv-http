(** * Go 1.27.5 net/http: the H1 request profile (read from source)

    This file is data, not a proof.  [go_profile] records the RFC choice
    Go's HTTP/1.1 server makes at each decision point of the catalogue
    ([Catalogue.Point]), and [go_cdev] / [go_hdev] give its values in the
    chunk and field-line deviation vocabularies of [Deviation.v].  Each
    value was read from the Go source, tag go1.27.5 (commit f5502b77).
    The same reader is used by every Go program that serves HTTP/1.1
    with the standard library: Caddy, Traefik, and Go services behind or
    in front of other proxies.

    Like [EnvoyProfile.v] and [TomcatProfile.v], there is no function model
    of the parser and no refinement theorem.  [GoReq.v] turns this data
    into a reading relation and proves what the pair theorems need from
    it; the deviations that fall outside the schema are written there, with
    a witness each.  Unlike the Envoy profile, this one has not been
    checked by differential testing against a running Go binary yet (see
    [docs/go-profile.md]).

    Source tags in the comments below (all under src/):
    RQ = net/http/request.go, TR = net/http/transfer.go,
    SV = net/http/server.go, CH = net/http/internal/chunked.go,
    TP = net/textproto/reader.go,
    HG = vendor/golang.org/x/net/http/httpguts/httplex.go. *)

From FvHttp Require Import Spec Deviation.

Definition go_profile : Profile :=
  {| bare_lf_start := true;
       (* RQ:1109 tp.ReadLine -> TP:60 readLineSlice -> bufio ReadLine,
          which drops a final "\r\n" or "\n": a request line may end in
          LF alone. *)
     bare_lf_fields := true;
       (* TP:523 readMIMEHeader reads each field line with readLineSlice:
          LF alone ends a line, and an empty line (CRLF or LF) ends the
          section. *)
     bare_lf_trailer := true;
       (* TR:956 the trailer section is read by the same readMIMEHeader
          (after a CRLF CRLF has been seen in the buffer, TR:952). *)
     skip_leading_empty := true;
       (* SV:1045 only after a POST on the same connection, and at most
          four bytes of CR or LF (numLeadingCRorLF on Peek(4)); the first
          request of a connection gets 400 on a leading empty line.  That
          narrowing only rejects: a limit, see [docs/go-profile.md]. *)
     lenient_request_line := false;
       (* RQ:1040 parseRequestLine cuts at the first two SP, nothing else
          separates; a second SP, HTAB or VT lands in the target or the
          version and is then rejected. *)
     consume_ws_lines := false;
       (* TP:546 a first field line starting with SP or HTAB is "malformed
          MIME header initial line", 400. *)
     unfold_obs_fold_fields := true;
       (* TP:136 readContinuedLineSlice: a line starting with SP or HTAB is
          a continuation; the value is the previous part trimmed, one SP,
          and the continuation trimmed: obs-fold replaced by SP. *)
     unfold_obs_fold_trailer := true;
       (* Same reader for trailers. *)
     te_with_cl := true;
       (* TR:715 fixLength: with chunked the Content-Length is deleted and
          the content is read by chunked.  The Content-Length must still be
          a valid number (TR:690).  Go does not close the connection
          afterwards: deviation G5 ([GoReq.go_d5_witness]). *)
     cl_duplicates := true;
       (* TR:674 several Content-Length lines whose trimmed values are
          equal strings are folded into one; different strings (also "5"
          and "05") are rejected, and a comma list "5, 5" is not a number
          (TR:1108 ParseUint): those are limits. *)
     te_in_http10 := false;
       (* TR:646 on HTTP/1.0 the Transfer-Encoding field is deleted and
          ignored: the content is framed by Content-Length or is empty.
          Neither RFC choice: deviation G4 ([GoReq.go_d4_witness]). *)
     other_codings := false;
       (* TR:655 exactly one Transfer-Encoding line whose value is
          "chunked" (ASCII case-insensitive); anything else is an
          unsupportedTEError, 501. *)
     bare_cr_start := false;
     bare_cr_fields := false;
     bare_cr_trailer := false;
     bare_cr_chunk := false;
       (* A CR not before LF stays in the line.  In the request line it
          fails the method token, url.ParseRequestURI's control-byte check,
          or ParseHTTPVersion; in a field line it fails TP:733
          validHeaderValueByte or the token check of the name; in a chunk
          line CH:186 rejects any CR before the final CRLF. *)
     nul_sp_fields := false;
     nul_sp_trailer := false;
       (* TP:733 validHeaderValueByte: NUL is a CTL, the line is rejected. *)
     ctl_fields := false;
     ctl_trailer := false;
       (* TP:733 validHeaderValueByte accepts HTAB, SP, VCHAR and obs-text
          only; SV:1078 checks again with httpguts.ValidHeaderFieldValue. *)
     userinfo_ok := true;
       (* url.ParseRequestURI accepts "http://u@h/p" and puts "u" in
          URL.User; req.Host is "h" (RQ:1175). *)
     chunked_params := false;
       (* TR:658 the whole value must equal "chunked": "chunked;a=b" is
          501. *)
     ws_colon := false;
       (* TP:778 canonicalMIMEHeaderKey lets "Name : v" through with the
          name "Name ", but SV:1074 httpguts.ValidHeaderFieldName then
          rejects the key: 400.  (Trailers have no such second check: that
          is deviation G7, [GoReq.go_d7_witness].) *)
     comp_params := false
       (* No coding other than chunked is accepted (TR:658). *) |}.

(** Chunk lines (CH:157 readChunkLine, CH:180 removeChunkExtension): the
    line must end in CRLF with no other CR; trailing SP and HTAB are cut,
    then everything from the first ";" on is dropped unchecked, and what
    is left must be 1 to 16 hex digits.  So "5;anything" and "5 " are
    accepted ([ext_skip], whose extension starts with ";", SP or HTAB and
    holds no CR), while "5 ;x" is not (BWS before ";": a limit).  The size
    is a uint64 of at most 16 digits; [size_limit] can only bound the
    value. *)
Definition go_cdev : ChunkDev := mkChunkDev true false (Some 18446744073709551615) false false.

(** Field lines in the header section: names are tokens (SV:1074),
    values are VCHAR, obs-text, SP and HTAB (TP:733, SV:1078) with OWS
    trimmed (TP:108 trim, TP:567 TrimLeft), and obs-fold is replaced by SP.
    That is the RFC reading for [go_profile] with no deviation. *)
Definition go_hdev : HeaderDev := rfc_hdev.
