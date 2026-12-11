(** * L0/L1: ABNF rules transcribed from the RFCs.

    Each definition cites the rule it transcribes.  ABNF quoted strings are
    case-insensitive (RFC 5234 §2.3); %s"..." strings are case-sensitive
    (RFC 7405).

    Known approximations (tracked in docs/traceability.md):
    - [request_target] over-approximates RFC 9112 §3.2 (URI forms of
      RFC 3986) by 1*VCHAR.
    - [transfer_parameter] omits the quoted-string alternative, so list
      elements never contain a comma (see [list_elems]). *)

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
(** field-content = field-vchar [ 1*( SP / HTAB / field-vchar ) field-vchar ] *)
Definition field_content : rule :=
  RSeq field_vchar (ROpt (RSeq (RPlus (RAlts [SP_r; HTAB_r; field_vchar])) field_vchar)).
(** field-value = *field-content *)
Definition field_value : rule := RStar field_content.
(** The part of a field line after the colon: OWS field-value OWS (RFC 9112 §5). *)
Definition field_line_rest : rule := RSeq OWS (RSeq field_value OWS).

(** ** RFC 9112 §2.3, §3 *)
(** HTTP-name = %s"HTTP" *)
Definition HTTP_name : rule := RStr [x48; x54; x54; x50].
(** HTTP-version = HTTP-name "/" DIGIT "." DIGIT *)
Definition HTTP_version : rule :=
  RSeq HTTP_name (RSeq (RChar x2f) (RSeq DIGIT (RSeq (RChar x2e) DIGIT))).
(** method = token *)
Definition method_r : rule := token.
(** request-target: approximated by 1*VCHAR (see header). *)
Definition request_target : rule := RPlus VCHAR.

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
(** transfer-parameter = token BWS "=" BWS ( token / quoted-string ) — quoted-string omitted *)
Definition transfer_parameter : rule := RSeq token (RSeq BWS (RSeq (RChar x3d) (RSeq BWS token))).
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
Definition s_keep_alive : bytes := [x6b; x65; x65; x70; x2d; x61; x6c; x69; x76; x65].

Definition is_tchar (b : byte) : bool := matchb tchar [b].
Definition is_hexdig (b : byte) : bool := matchb HEXDIG [b].
Definition is_lenient_ws (b : byte) : bool := matchb lenient_ws [b].
