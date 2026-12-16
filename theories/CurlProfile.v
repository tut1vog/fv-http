(** * curl 8.24.0 (libcurl, HTTP/1.1): the response profile of a client

    curl is a user agent, so its profile is a response profile
    ([Response.RProfile]): how it reads the status line, the header
    section, the body (Content-Length, chunked, until close) and the
    trailer section of a response.  [curl_rprofile] records curl's choice
    at each decision point, and [curl_cdev] / [curl_hdev] its values in the
    chunk and field-line deviation vocabularies of [Deviation.v].

    Each value was read from the curl source (tag curl-8_24_0, commit
    e84766b6), checked by serving generated and hand-written responses to
    the curl command-line tool built from that tag and reading the same
    bytes with [fvh_resp curl] (the extracted [rstream curl_rprofile]), and
    is now backed by a function model of curl's response reader:
    - [CurlCore], [CurlResp]: the model ([curl_resp]);
    - [CurlRespDev]: each deviation (C1-C14 in [docs/curl-profile.md]),
      limit and note proved on the model against the response profiles;
    - [CurlRespAgree], [CurlChunkAgree]: where curl and an RFC recipient
      both accept, they read the same status line and the same chunked
      body, ending at the same byte.
    The model is written from the source, not derived from it; the link
    to the C code is the differential testing, plus VST proofs in vst/:
    curl's C [str_num_base] and its callers (which read Content-Length
    and chunk sizes), the Content-Length value loop of http_header_c
    ([CurlCore.cl_loop], where C7 lives) and Curl_verify_header compute
    what the model says.

    Paths are relative to lib/ in the curl tree:
    H = http.c, C = http_chunks.c, E = content_encoding.c,
    S = sendf.c, P = conncache.c. *)

From FvHttp Require Import Spec Deviation Response.

Definition curl_profile : Profile :=
  {| bare_lf_start := true;
     bare_lf_fields := true;
       (* H:4349 a header line ends at the first LF; H:3701-3706 a CR may
          stand only right before it *)
     bare_lf_trailer := true;
       (* C:245-330 a trailer line, and the empty line that ends the
          trailer section, may end in a lone LF *)
     skip_leading_empty := false;
       (* H:4402 the first line must start with "HTTP/"; an empty line before
          the status line is "Received HTTP/0.9 when not allowed".  Between
          responses RStream.drop_crlf already drops CRLF, and P:1044-1074
          never reuses an idle connection with pending input *)
     lenient_request_line := false;
       (* request side only *)
     consume_ws_lines := true;
       (* H:3713-3721 a first field line that starts with SP/HTAB and holds a
          colon is kept as a field whose name starts with SP; it is never
          used for framing, so the boundaries are those of discarding it.
          Without a colon it is "Header without colon" (limit L4) *)
     unfold_obs_fold_fields := true;
       (* H:4424-4431 an obs-fold becomes one SP (unfold_header) *)
     unfold_obs_fold_trailer := false;
       (* C:264 trailer lines are not unfolded: a line that starts with
          SP/HTAB passes Curl_verify_header (H:3713) as a continuation only
          when the header section had two or more field lines, else it needs
          a colon.  Rejecting is the nearer RFC choice; the other case is
          gap G2 *)
     te_with_cl := true;
       (* H:3679 chunked wins over Content-Length (http_size); curl does not
          close the connection afterwards (C3) *)
     cl_duplicates := true;
       (* H:3096-3130 "3, 3" and repeated lines of one value are one length;
          different values fail the transfer *)
     te_in_http10 := true;
       (* H:3480-3498 Transfer-Encoding is decoded whatever the version;
          HTTP/1.0 closes afterwards (H:3641) unless it said keep-alive
          (H:3173), and then the connection is reused (C3) *)
     other_codings := true;
       (* E:817-934 "identity" is skipped and a second "chunked" is ignored,
          so "identity, chunked" and "chunked, chunked" are framed by the
          final chunked, as this choice says.  Codings curl does not decode
          ("gzip, chunked", "gzip") fail the transfer
          (CURLE_BAD_CONTENT_ENCODING): limit L2.  Before this was proved
          the value was false, which made "chunked, chunked" look like a
          deviation (the old C11); CurlRespDev.curl_note_te_twice *)
     bare_cr_start := false;
     bare_cr_fields := false;
     bare_cr_trailer := false;
       (* H:3701-3706 "Carriage return found in header"; C:264 for trailers *)
     bare_cr_chunk := false;
       (* C:230-243 after the chunk data a run of CR then LF; on the size
          line every byte up to LF is skipped (C1, C2) *)
     nul_sp_fields := false;
     nul_sp_trailer := false;
       (* H:3707-3711 "NUL byte in header" *)
     ctl_fields := true;
     ctl_trailer := true;
       (* no check: other CTL bytes stay in the value *)
     userinfo_ok := false;
       (* request side only *)
     chunked_params := false;
       (* E:836-847 "chunked;a=b" is not the name chunked, so it is an
          unsolicited coding and the transfer fails *)
     ws_colon := false;
       (* H:3034-3039 fields are recognised by the prefix "Name:"; "Name :" is
          neither rejected nor stripped, it is an unknown field (C5) *)
     comp_params := false
       (* request side only *) |}.

(** Status line (H:4142-4228): "HTTP/1." then 0 or 1, one SP or HTAB, three
    digits from 100 up; nothing after the digits is checked.  One SP/HTAB is
    a lenient separator; a run of them, leading whitespace, bare CR as
    whitespace and versions other than 1.0 and 1.1 are rejected (limit L1);
    digits followed by anything but whitespace is C4, and a line starting
    with "HTTP/" (any case) that is not parsed is read as "HTTP/1.0 200"
    (C10). *)
Definition curl_rprofile : RProfile := mkRProfile curl_profile true.

(** Chunk lines (C:140-228): after the hex digits every byte up to LF is
    skipped, so the extension is never checked and the line may end in a
    lone LF or hold a bare CR (C1): [ext_to_lf].  After the data any run of
    CR may come before the LF (C2): [data_crs].  Both are read by
    [Deviation.XChunkedL] (gap G4, closed).  The
    size limit is 17 hex digits (CHUNK_MAXNUM_LEN, leading zeros count, L3)
    and a value up to 2^63 - 1. *)
Definition curl_cdev : ChunkDev := mkChunkDev true false (Some 9223372036854775807) true true.

(** Field lines: names are not checked beyond holding a colon, and a line
    with a bad name is kept, neither dropped ([ignore_bad_names]) nor
    rejected (C6, gap G6): [keep_bad_names].  Values end at LF with at most
    one CR before it. *)
Definition curl_hdev : HeaderDev := mkHeaderDev false false false true false false.
