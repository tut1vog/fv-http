(** * Apache Tomcat 11.0.30: the H1 request profile (read from source, tested)

    This file is data, not a proof.  [tomcat_profile] records the RFC choice
    Tomcat's HTTP/1.1 connector makes at each decision point of the
    catalogue ([Catalogue.Point]), and [tomcat_cdev] / [tomcat_hdev] give its
    values in the chunk and field-line deviation vocabularies of
    [Deviation.v].  Each value was read from the Tomcat source (tag 11.0.30,
    commit c12a83c2) and then checked by sending generated and HTTP Garden
    payloads to an embedded Tomcat with the default connector and to
    [fvh_server tomcat] (the extracted [spec tomcat_profile]) and comparing
    the request streams: see [docs/tomcat-profile.md] and [diff/tomcat.py].

    Unlike [NgxReq.v] or [HapReq.v] there is no function model of Tomcat and
    no refinement theorem, so nothing here says the profile is complete.
    Deviations found by testing are listed in [docs/tomcat-profile.md] with a
    witness each; the ones the schema cannot express are listed there too.

    Paths are relative to java/org/apache/ in the Tomcat tree:
    IB = coyote/http11/Http11InputBuffer.java,
    HP = tomcat/util/http/parser/HttpHeaderParser.java,
    PR = coyote/http11/Http11Processor.java,
    CI = coyote/http11/filters/ChunkedInputFilter.java. *)

From FvHttp Require Import Spec Deviation.

Definition tomcat_profile : Profile :=
  {| bare_lf_start := true;
       (* IB:550, LF alone ends the request line *)
     bare_lf_fields := true;
       (* IB:162 builds the header parser with tolerantEol = true, HP:101,219 *)
     bare_lf_trailer := false;
       (* CI:140 builds the trailer parser with tolerantEol = false *)
     skip_leading_empty := true;
       (* IB:368 skips any run of CR and LF bytes (a lone CR too: deviation) *)
     lenient_request_line := true;
       (* IB:388,410 runs of SP/HTAB between the three parts; VT, FF and bare CR
          are rejected, so Tomcat sits between the two RFC choices *)
     consume_ws_lines := false;
       (* HP:155 a first field line starting with SP/HTAB has a non-token name: 400 *)
     unfold_obs_fold_fields := true;
     unfold_obs_fold_trailer := true;
       (* HP:258 replaces each obs-fold with one SP; same parser for trailers *)
     te_with_cl := true;
       (* PR:919 chunked wins, Content-Length removed, keepAlive = false *)
     cl_duplicates := false;
       (* PR:910 two Content-Length lines: 400; "3, 3" fails parseLong: 400 (PR:908) *)
     te_in_http10 := false;
       (* PR:899 Transfer-Encoding in HTTP/1.0: 400 *)
     other_codings := false;
       (* PR:250 a coding other than chunked: 501 *)
     bare_cr_start := false;
     bare_cr_fields := false;
     bare_cr_trailer := false;
     bare_cr_chunk := false;
       (* IB:446 (target), IB:553 (version), HP:222, CI:600-605: CR must precede LF *)
     nul_sp_fields := false;
     nul_sp_trailer := false;
     ctl_fields := false;
     ctl_trailer := false;
       (* HP:225 a CTL other than HTAB in a value: 400 *)
     userinfo_ok := true;
       (* PR:796-803 userinfo in an http(s) absolute-form is checked and skipped *)
     chunked_params := false;
       (* TokenList.parseTokenList: "chunked;a=b" is not a token list: 400 (PR:896) *)
     ws_colon := false;
       (* HP:155 SP before the colon is a non-token name byte: 400 *)
     comp_params := false
       (* no compression transfer coding is accepted at all (PR:250) *) |}.

(** Chunk lines: the extension is checked by ChunkExtension.parse, which is
    stricter than [chunk_ext] (no quoted-pair), so neither [ext_skip] nor
    [trailer_skip].  The size limit is 8 hex digits whose value fits in a
    Java int (CI:425,440); [size_limit] can only bound the value, not the
    number of digits, see the schema gaps in [docs/tomcat-profile.md]. *)
Definition tomcat_cdev : ChunkDev := mkChunkDev false false (Some 2147483647) false false.

(** Field lines: names must be tokens (a bad name is a 400, never ignored),
    values end at CRLF or LF only, and OWS (SP and HTAB) is trimmed. *)
Definition tomcat_hdev : HeaderDev := rfc_hdev.
