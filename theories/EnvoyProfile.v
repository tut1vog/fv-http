(** * Envoy 1.40.2: the H1 request profile (read from source, tested)

    This file is data, not a proof.  [envoy_profile] records the RFC choice
    Envoy's HTTP/1.1 codec makes at each decision point of the catalogue
    ([Catalogue.Point]), and [envoy_cdev] / [envoy_hdev] give its values in
    the chunk and field-line deviation vocabularies of [Deviation.v].  Each
    value was read from the Envoy source (tag v1.40.2, commit b2d89e0a) and
    its vendored QUICHE BalsaFrame (quiche bazel dep
    0.0.0-261006-9e60ac2.envoy, commit 9e60ac2), then checked by sending
    generated and HTTP Garden payloads through the official envoy
    v1.40.2-linux-x86_64 binary (as a reverse proxy, default HTTP/1.1
    codec) and comparing the requests it forwards to an upstream against
    [fvh_server envoy] (the extracted [spec envoy_profile]): see
    [docs/envoy-profile.md] and [diff/envoy.py].

    Like [TomcatProfile.v] and [CurlProfile.v], and unlike [NgxReq.v] or
    [HapReq.v], there is no function model of the parser and no refinement
    theorem, so nothing here says the profile is complete.  Envoy's H1 codec
    is C++ on top of QUICHE's BalsaFrame; there is no VST or Aeneas path
    from it to Rocq, so the profile is read from source and checked by
    differential testing, not proven (see the next steps in
    [docs/envoy-profile.md]).  Deviations found by reading and testing are
    listed there with a witness each; the ones the schema cannot express are
    listed there too.

    Envoy's H1 codec always uses QUICHE's BalsaParser since v1.33; the
    legacy nodejs/http-parser path (CI:526 used to select it by runtime
    guard) is gone.  Envoy never used llhttp, so there is no shared llhttp
    layer with the Node.js profile (whose [theories/Llhttp.v] models the
    real llhttp).

    Source tags in the comments below:
    BF = quiche/balsa/balsa_frame.cc,
    BP = source/common/http/http1/balsa_parser.cc,
    CI = source/common/http/http1/codec_impl.cc,
    VP = quiche/balsa/http_validation_policy.h (default member values),
    HP = quiche/balsa/header_properties.h.
    Envoy sets the validation policy at BP:180-205. *)

From FvHttp Require Import Spec Deviation.

Definition envoy_profile : Profile :=
  {| bare_lf_start := true;
       (* BF ProcessHeaders: LineFramingFound/HeaderFramingFound fire on a
          lone '\n'; a first line ending in LF alone is accepted. *)
     bare_lf_fields := true;
       (* BF HeaderFramingFound: '\n\n' (kValidTerm2) ends the header
          section, so a header line may end in a lone LF. *)
     bare_lf_trailer := true;
       (* BF READING_TRAILER uses the same HeaderFramingFound: a trailer
          line and the terminating line may end in a lone LF. *)
     skip_leading_empty := true;
       (* BF ProcessHeaders saw_non_newline_char_ loop skips any run of CR
          and LF before the request line (a lone CR too: deviation D1). *)
     lenient_request_line := true;
       (* BF ParseOneIsland splits the line into three islands separated by
          runs of bytes <= ' ': SP, HTAB, VT, FF and bare CR all separate,
          and runs of them are collapsed.  Envoy leaves
          sanitize_cr_tab_in_first_line and sanitize_firstline_spaces at
          NONE (BP:180-205), so it sits beyond both RFC choices: see the
          schema gap G1 in docs/envoy-profile.md. *)
     consume_ws_lines := false;
       (* BF ProcessHeaderLines: a first header line starting with SP/HTAB
          has an empty/space key -> INVALID_HEADER_FORMAT, 400. *)
     unfold_obs_fold_fields := true;
       (* BF FindColonsAndParseIntoKeyValue joins a continuation line into
          the header line (disallow_header_continuation_lines=false);
          BP:470 then strips CR and LF from the value.  The joined value
          keeps the continuation's leading SP/HTAB (sanitize_obs_fold is
          false): schema gap G5. *)
     unfold_obs_fold_trailer := true;
       (* Same parser for trailers. *)
     te_with_cl := false;
       (* CI:904 Transfer-Encoding and Content-Length together -> 400,
          unless allow_chunked_length (default false) and chunked, which
          drops Content-Length.  Default config: reject. *)
     cl_duplicates := false;
       (* VP disallow_multiple_content_length=true (BP:184): two
          Content-Length lines -> MULTIPLE_CONTENT_LENGTH_KEYS, 400, even
          with equal values. *)
     te_in_http10 := false;
       (* HTTP/1.0 is rejected outright (426) unless accept_http_10
          (default false), CI:1166; so Transfer-Encoding in HTTP/1.0 never
          reaches a body decision in the default config. *)
     other_codings := false;
       (* CI:919 a Transfer-Encoding value other than "chunked" -> 501
          (validate_transfer_encoding is false at BP, so Balsa does not
          reject it, but the codec does). *)
     bare_cr_start := false;
     bare_cr_fields := false;
     bare_cr_trailer := false;
     bare_cr_chunk := false;
       (* BF never treats a lone CR as a line terminator (framing needs
          '\n'); VP disallow_lone_cr_in_chunk_extension=true (BP:187) ->
          a CR not followed by LF in a chunk line is INVALID_CHUNK_EXTENSION,
          400.  A lone CR inside a field value is not a terminator and is
          stripped (BP:470), which can merge the next line into the value:
          deviation D3, schema gap G6. *)
     nul_sp_fields := false;
     nul_sp_trailer := false;
       (* HP kInvalidHeaderCharList contains NUL; BF
          CheckHeaderLinesForInvalidChars with InvalidCharsLevel::kError
          (BP:... set_invalid_chars_level) -> INVALID_HEADER_CHARACTER, 400.
          NUL is rejected, not turned into SP. *)
     ctl_fields := false;
     ctl_trailer := false;
       (* HP kInvalidHeaderCharList = C0 controls except HTAB/LF/CR, plus
          DEL: a CTL other than HTAB in a value -> 400.  obs-text (>= 0x80)
          is not a CTL and is accepted. *)
     userinfo_ok := true;
       (* BF IsValidTargetUri accepts an absolute-form target with "://";
          userinfo before the authority is accepted and dropped when Envoy
          rewrites the target to origin-form. *)
     chunked_params := false;
       (* CI:919 compares the whole Transfer-Encoding value to "chunked"
          case-insensitively: "chunked;a=b" is not equal -> 501. *)
     ws_colon := false;
       (* HP kInvalidHeaderKeyCharList contains SP: a space before the colon
          is an invalid key byte -> INVALID_HEADER_NAME_CHARACTER, 400. *)
     comp_params := false
       (* No compression transfer coding is accepted (CI:919, 501). *) |}.

(** Chunk lines: Envoy tolerates a malformed chunk extension
    (require_semicolon_delimited_chunk_extension=false at VP), skipping the
    bytes after chunk-size up to the CR of CRLF, but it rejects a lone CR or
    lone LF inside the extension (disallow_lone_cr/lone_lf_in_chunk_extension
    true), so neither matches [chunk_ext] exactly: [ext_skip].  Trailers are
    parsed as field lines and a bad trailer is a 400, so not [trailer_skip].
    The chunk size is accumulated in a 64-bit size_t and overflow is a 400
    (BF READING_CHUNK_LENGTH, CHUNK_LENGTH_OVERFLOW); [size_limit] can only
    bound the value, so it is recorded as 2^64 - 1, see schema gap G2. *)
Definition envoy_cdev : ChunkDev := mkChunkDev true false (Some 18446744073709551615) false false.

(** Field lines: names must be tokens (HP valid-token set; a bad name byte
    is a 400, never ignored), values end at CRLF or LF, and OWS (SP and
    HTAB, in fact any byte <= ' ') is trimmed from both ends (BF
    CleanUpKeyValueWhitespace).  A lone CR inside a value is removed (D3):
    [strip_lone_cr]; an obs-fold continuation keeps its leading SP/HTAB
    (D4): [fold_keeps_ws].  Both are read by the [XF_xline] case of
    [Deviation.XFields] (gap G5). *)
Definition envoy_hdev : HeaderDev := mkHeaderDev false false false false true true.
