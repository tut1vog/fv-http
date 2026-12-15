(** * L0/L1: ABNF rules transcribed from the RFCs.

    Each definition cites the rule it transcribes.  ABNF quoted strings are
    case-insensitive (RFC 5234 §2.3); %s"..." strings are case-sensitive
    (RFC 7405).

    Known approximations (tracked in docs/traceability.md):
    - [request_target] has the four forms of RFC 9112 §3.2 over RFC 3986,
      but does not tie a form to a method (authority-form is for CONNECT,
      asterisk-form for OPTIONS).
    (The quoted-string alternative of [transfer_parameter] is in; list
    elements are split outside quoted strings, see [Spec.list_elems].) *)

From Stdlib Require Import List.
From FvHttp Require Import Bytes Abnf.
Import ListNotations.

(** ** RFC 5234 Appendix B.1 core rules *)
Definition ALPHA : rule := RAlt (RRange x41 x5a) (RRange x61 x7a).
Definition DIGIT : rule := RRange x30 x39.
(** HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F" — case-insensitive *)
Definition HEXDIG : rule := RAlt DIGIT (RAlt (RRange x41 x46) (RRange x61 x66)).
Definition SP_r : rule := RChar SP.
Definition HTAB_r : rule := RChar HTAB.
Definition DQUOTE : rule := RChar x22.
Definition VCHAR : rule := RRange x21 x7e.
Definition CRLF : rule := RSeq (RChar CR) (RChar LF).
Definition WSP : rule := RAlt SP_r HTAB_r.

(** ** RFC 9110 §5.5, §5.6 *)
(** OWS = *( SP / HTAB ) *)
Definition OWS : rule := RStar WSP.
(** RWS = 1*( SP / HTAB ) *)
Definition RWS : rule := RPlus WSP.
(** BWS = OWS *)
Definition BWS : rule := OWS.
(** tchar = "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~" / DIGIT / ALPHA *)
Definition tchar : rule :=
  RAlts [RChar x21; RRange x23 x27; RRange x2a x2b; RRange x2d x2e; RRange x5e x60;
         RChar x7c; RChar x7e; DIGIT; ALPHA].
(** token = 1*tchar *)
Definition token : rule := RPlus tchar.
(** obs-text = %x80-FF *)
Definition obs_text : rule := RRange x80 xff.
(** qdtext = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text *)
Definition qdtext : rule :=
  RAlts [HTAB_r; SP_r; RChar x21; RRange x23 x5b; RRange x5d x7e; obs_text].
(** quoted-pair = "\" ( HTAB / SP / VCHAR / obs-text ) *)
Definition quoted_pair : rule := RSeq (RChar x5c) (RAlts [HTAB_r; SP_r; VCHAR; obs_text]).
(** quoted-string = DQUOTE *( qdtext / quoted-pair ) DQUOTE *)
Definition quoted_string : rule := RSeq DQUOTE (RSeq (RStar (RAlt qdtext quoted_pair)) DQUOTE).
(** field-name = token *)
Definition field_name : rule := token.
(** field-vchar = VCHAR / obs-text *)
Definition field_vchar : rule := RAlt VCHAR obs_text.
(** field-content = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ],
    over a given class of visible octets. *)
Definition field_content_g (vc : rule) : rule :=
  RSeq vc (ROpt (RSeq (RPlus (RAlts [SP_r; HTAB_r; vc])) vc)).
Definition field_content : rule := field_content_g field_vchar.
(** field-value = *field-content *)
Definition field_value : rule := RStar field_content.
(** The part of a field line after the colon: OWS field-value OWS (RFC 9112 §5). *)
Definition field_line_rest_g (vc : rule) : rule := RSeq OWS (RSeq (RStar (field_content_g vc)) OWS).
Definition field_line_rest : rule := field_line_rest_g field_vchar.
(** CTL octets other than NUL, HTAB, LF and CR: RFC 9110 §5.5 lets a
    recipient retain them in a field value. *)
Definition ctl_other : rule := RAlts [RRange x01 x08; RChar x0b; RChar x0c; RRange x0e x1f; RChar x7f].
Definition field_vchar_ctl : rule := RAlt field_vchar ctl_other.
Definition field_line_rest_ctl : rule := field_line_rest_g field_vchar_ctl.

(** ** RFC 9112 §2.3, §3 *)
(** HTTP-name = %s"HTTP" *)
Definition HTTP_name : rule := RStr [x48; x54; x54; x50].
(** HTTP-version = HTTP-name "/" DIGIT "." DIGIT *)
Definition HTTP_version : rule :=
  RSeq HTTP_name (RSeq (RChar x2f) (RSeq DIGIT (RSeq (RChar x2e) DIGIT))).
(** method = token *)
Definition method_r : rule := token.

(** ** RFC 3986: the URI syntax request-target needs *)
(** [RRepN n a] = n( a ), exactly [n] repetitions. *)
Fixpoint RRepN (n : nat) (a : rule) : rule :=
  match n with 0 => REps | S n' => RSeq a (RRepN n' a) end.
(** [RRepMax n a] = *n( a ), at most [n] repetitions. *)
Fixpoint RRepMax (n : nat) (a : rule) : rule :=
  match n with 0 => REps | S n' => ROpt (RSeq a (RRepMax n' a)) end.

(** unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" *)
Definition unreserved : rule := RAlts [ALPHA; DIGIT; RChar x2d; RChar x2e; RChar x5f; RChar x7e].
(** pct-encoded = "%" HEXDIG HEXDIG *)
Definition pct_encoded : rule := RSeq (RChar x25) (RSeq HEXDIG HEXDIG).
(** sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "=" *)
Definition sub_delims : rule :=
  RAlts [RChar x21; RChar x24; RRange x26 x2c; RChar x3b; RChar x3d].
(** pchar = unreserved / pct-encoded / sub-delims / ":" / "@" *)
Definition pchar : rule := RAlts [unreserved; pct_encoded; sub_delims; RChar x3a; RChar x40].
(** segment = *pchar ; segment-nz = 1*pchar *)
Definition segment : rule := RStar pchar.
Definition segment_nz : rule := RPlus pchar.
(** query = *( pchar / "/" / "?" ) *)
Definition query : rule := RStar (RAlts [pchar; RChar x2f; RChar x3f]).
(** scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) *)
Definition scheme_r : rule :=
  RSeq ALPHA (RStar (RAlts [ALPHA; DIGIT; RChar x2b; RChar x2d; RChar x2e])).
(** userinfo = *( unreserved / pct-encoded / sub-delims / ":" ) *)
Definition userinfo : rule := RStar (RAlts [unreserved; pct_encoded; sub_delims; RChar x3a]).
(** dec-octet = DIGIT / %x31-39 DIGIT / "1" 2DIGIT / "2" %x30-34 DIGIT / "25" %x30-35 *)
Definition dec_octet : rule :=
  RAlts [DIGIT; RSeq (RRange x31 x39) DIGIT; RSeq (RChar x31) (RRepN 2 DIGIT);
         RSeq (RChar x32) (RSeq (RRange x30 x34) DIGIT);
         RSeq (RChar x32) (RSeq (RChar x35) (RRange x30 x35))].
(** IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet *)
Definition IPv4address : rule :=
  RSeq dec_octet (RRepN 3 (RSeq (RChar x2e) dec_octet)).
(** h16 = 1*4HEXDIG ; ls32 = ( h16 ":" h16 ) / IPv4address *)
Definition h16 : rule := RSeq HEXDIG (RRepMax 3 HEXDIG).
Definition h16c : rule := RSeq h16 (RChar x3a).
Definition ls32 : rule := RAlt (RSeq h16 (RSeq (RChar x3a) h16)) IPv4address.
Definition dcolon : rule := RStr [x3a; x3a].
(** [ *k( h16 ":" ) h16 ] *)
Definition h16_prefix (k : nat) : rule := ROpt (RSeq (RRepMax k h16c) h16).
(** IPv6address, the nine alternatives of RFC 3986 §3.2.2 *)
Definition IPv6address : rule :=
  RAlts [RSeq (RRepN 6 h16c) ls32;
         RSeq dcolon (RSeq (RRepN 5 h16c) ls32);
         RSeq (ROpt h16) (RSeq dcolon (RSeq (RRepN 4 h16c) ls32));
         RSeq (h16_prefix 1) (RSeq dcolon (RSeq (RRepN 3 h16c) ls32));
         RSeq (h16_prefix 2) (RSeq dcolon (RSeq (RRepN 2 h16c) ls32));
         RSeq (h16_prefix 3) (RSeq dcolon (RSeq h16c ls32));
         RSeq (h16_prefix 4) (RSeq dcolon ls32);
         RSeq (h16_prefix 5) (RSeq dcolon h16);
         RSeq (h16_prefix 6) dcolon].
(** IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" ) *)
Definition IPvFuture : rule :=
  RSeq (RAlt (RChar x76) (RChar x56))
       (RSeq (RPlus HEXDIG) (RSeq (RChar x2e) (RPlus (RAlts [unreserved; sub_delims; RChar x3a])))).
(** IP-literal = "[" ( IPv6address / IPvFuture ) "]" *)
Definition IP_literal : rule := RSeq (RChar x5b) (RSeq (RAlt IPv6address IPvFuture) (RChar x5d)).
(** reg-name = *( unreserved / pct-encoded / sub-delims ) *)
Definition reg_name : rule := RStar (RAlts [unreserved; pct_encoded; sub_delims]).
(** host = IP-literal / IPv4address / reg-name ; uri-host = host (RFC 9110 §4.1) *)
Definition uri_host : rule := RAlts [IP_literal; IPv4address; reg_name].
(** port = *DIGIT *)
Definition port : rule := RStar DIGIT.
(** authority = [ userinfo "@" ] host [ ":" port ] *)
Definition authority : rule :=
  RSeq (ROpt (RSeq userinfo (RChar x40))) (RSeq uri_host (ROpt (RSeq (RChar x3a) port))).
(** path-abempty = *( "/" segment ) *)
Definition path_abempty : rule := RStar (RSeq (RChar x2f) segment).
(** path-absolute = "/" [ segment-nz *( "/" segment ) ] *)
Definition path_absolute : rule := RSeq (RChar x2f) (ROpt (RSeq segment_nz path_abempty)).
(** path-rootless = segment-nz *( "/" segment ) *)
Definition path_rootless : rule := RSeq segment_nz path_abempty.
(** hier-part = "//" authority path-abempty / path-absolute / path-rootless / path-empty *)
Definition hier_part : rule :=
  RAlts [RSeq (RStr [x2f; x2f]) (RSeq authority path_abempty); path_absolute; path_rootless; REps].
(** absolute-URI = scheme ":" hier-part [ "?" query ] *)
Definition absolute_URI : rule :=
  RSeq scheme_r (RSeq (RChar x3a) (RSeq hier_part (ROpt (RSeq (RChar x3f) query)))).

(** ** RFC 9112 §3.2 request-target *)
(** absolute-path = 1*( "/" segment ) (RFC 9110 §4.1) *)
Definition absolute_path : rule := RPlus (RSeq (RChar x2f) segment).
(** origin-form = absolute-path [ "?" query ] *)
Definition origin_form : rule := RSeq absolute_path (ROpt (RSeq (RChar x3f) query)).
(** absolute-form = absolute-URI *)
Definition absolute_form : rule := absolute_URI.
(** authority-form = uri-host ":" port *)
Definition authority_form : rule := RSeq uri_host (RSeq (RChar x3a) port).
(** RFC 9110 §9.3.6: "There is no default port"; a server MUST reject a
    CONNECT request that targets an empty or invalid port number. *)
Definition connect_authority : rule := RSeq uri_host (RSeq (RChar x3a) (RPlus DIGIT)).
(** Host = uri-host [ ":" port ] (RFC 9110 §7.2) *)
Definition host_value : rule := RSeq uri_host (ROpt (RSeq (RChar x3a) port)).
(** A non-empty host: an http or https URI MUST NOT have an empty host
    identifier, and a recipient MUST reject one (RFC 9110 §4.2.1, §4.2.2). *)
Definition reg_char : rule := RAlts [unreserved; pct_encoded; sub_delims].
Definition host_ne : rule := RAlts [IP_literal; IPv4address; RPlus reg_char].
(** What follows "http:" or "https:" in an absolute-form target
    (RFC 9110 §4.2.1: http-URI = "http" "://" authority path-abempty
    [ "?" query ]), with a non-empty host; [ui] says whether userinfo is
    accepted (RFC 9110 §4.2.4: a recipient SHOULD treat it as an error). *)
Definition http_rest (ui : bool) : rule :=
  RSeq (RStr [x2f; x2f])
       (RSeq (if ui then ROpt (RSeq userinfo (RChar x40)) else REps)
             (RSeq host_ne (RSeq (ROpt (RSeq (RChar x3a) port))
                                 (RSeq path_abempty (ROpt (RSeq (RChar x3f) query)))))).
(** asterisk-form = "*" *)
Definition asterisk_form : rule := RChar x2a.
(** request-target = origin-form / absolute-form / authority-form / asterisk-form *)
Definition request_target : rule :=
  RAlts [origin_form; absolute_form; authority_form; asterisk_form].

(** Whitespace a lenient recipient may treat as a request-line separator
    (RFC 9112 §3): SP, HTAB, VT, FF, or bare CR. *)
Definition lenient_ws : rule := RAlts [SP_r; HTAB_r; RChar x0b; RChar x0c; RChar CR].

(** ** RFC 9112 §7.1 chunked transfer coding *)
(** chunk-size = 1*HEXDIG *)
Definition chunk_size : rule := RPlus HEXDIG.
(** chunk-ext-name = token ; chunk-ext-val = token / quoted-string *)
Definition chunk_ext_val : rule := RAlt token quoted_string.
(** chunk-ext = *( BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ] ) *)
Definition chunk_ext : rule :=
  RStar (RSeq BWS (RSeq (RChar x3b) (RSeq BWS (RSeq token
          (ROpt (RSeq BWS (RSeq (RChar x3d) (RSeq BWS chunk_ext_val)))))))).
(** last-chunk = 1*("0") [ chunk-ext ] CRLF — the "1*("0")" part *)
Definition zeros : rule := RPlus (RChar x30).

(** ** RFC 9112 §6.1, RFC 9110 §8.6 *)
(** transfer-parameter = token BWS "=" BWS ( token / quoted-string ) *)
Definition transfer_parameter : rule :=
  RSeq token (RSeq BWS (RSeq (RChar x3d) (RSeq BWS (RAlt token quoted_string)))).
(** transfer-coding = token *( OWS ";" OWS transfer-parameter ) *)
Definition transfer_coding : rule :=
  RSeq token (RStar (RSeq OWS (RSeq (RChar x3b) (RSeq OWS transfer_parameter)))).
(** Content-Length = 1*DIGIT *)
Definition content_length : rule := RPlus DIGIT.

(** Lowercase spellings used for case-insensitive comparisons. *)
Definition s_chunked : bytes := [x63; x68; x75; x6e; x6b; x65; x64].
Definition s_transfer_encoding : bytes :=
  [x74; x72; x61; x6e; x73; x66; x65; x72; x2d; x65; x6e; x63; x6f; x64; x69; x6e; x67].
Definition s_content_length : bytes :=
  [x63; x6f; x6e; x74; x65; x6e; x74; x2d; x6c; x65; x6e; x67; x74; x68].
Definition s_host : bytes := [x68; x6f; x73; x74].
Definition s_connection : bytes := [x63; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e].
Definition s_close : bytes := [x63; x6c; x6f; x73; x65].
Definition s_CONNECT : bytes := [x43; x4f; x4e; x4e; x45; x43; x54].
Definition s_OPTIONS : bytes := [x4f; x50; x54; x49; x4f; x4e; x53].
Definition s_http : bytes := [x68; x74; x74; x70].
Definition s_https : bytes := [x68; x74; x74; x70; x73].
Definition s_keep_alive : bytes := [x6b; x65; x65; x70; x2d; x61; x6c; x69; x76; x65].
Definition s_expect : bytes := [x65; x78; x70; x65; x63; x74].
Definition s_100_continue : bytes := [x31; x30; x30; x2d; x63; x6f; x6e; x74; x69; x6e; x75; x65].

Definition is_tchar (b : byte) : bool := matchb tchar [b].
Definition is_hexdig (b : byte) : bool := matchb HEXDIG [b].
Definition is_lenient_ws (b : byte) : bool := matchb lenient_ws [b].
