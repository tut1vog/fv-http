(** * llhttp 9.5.0 (the parser of Node.js 26.15.0): a byte-level model of
      the request direction.  The response direction (the HTTP client of
      Node.js) reuses the field machine and the chunked decoder below with
      [lx_resp] set; its status line and framing are in [LlhttpResp.v].

    llhttp is not written in C: it is a graph of states written in
    TypeScript with llparse ([src/llhttp/http.ts], [src/llhttp/url.ts]) and
    compiled to C.  Node.js 26.15.0 (deps/llhttp, LLHTTP_VERSION 9.5.0)
    builds the generated [llhttp.c] together with the hand-written
    [http.c] (the decisions after the header section) and [api.c].

    This file transcribes that graph, state by state, for the
    configuration Node.js uses by default: a parser of type
    [HTTP_REQUEST] ([src/node_http_parser.cc], [Parser::Init]) with no
    lenient flag set ([calculateLenientFlags] in lib/internal/http/common.js
    returns [kLenientNone] unless [--insecure-http-parser],
    [insecureHTTPParser] or [httpValidation] is given).  A test of a
    lenient flag in http.ts therefore always takes its strict branch here,
    and the lenient branches are not modelled.

    Node.js passes [on_headers_complete] the value its JavaScript callback
    returns; for a server that is 0, or [HPE_PAUSED] once the socket is
    destroyed ([parserOnIncoming] in lib/internal/http/server.js), so the
    [F_SKIPBODY] paths of http.ts are not reachable and are left out.

    Paths: T = src/llhttp/http.ts, U = src/llhttp/url.ts,
    K = src/llhttp/constants.ts, N = src/native/http.c, all at llhttp tag
    v9.5.0 (commit 51a7cb1f), which is what node v26.15.0 (commit
    d818f1a8) vendors.

    Each part of the request is a function of the whole input, as in
    [HapReqLine]/[HapHeaders]; [..More] means that llhttp would wait for
    more bytes.  Three simplifications, each without effect on what is
    accepted, where it ends and what it holds:
    - a multi-byte [match] of llparse that fails half-way leaves the bytes
      it matched consumed and continues at the [otherwise] node; where that
      node accepts the matched bytes anyway (a token, a method prefix) the
      model goes there without consuming them;
    - the per-field automata of Content-Length, Transfer-Encoding and
      Connection run inside llhttp's value states byte by byte; the model
      runs them on the finished value ([lindex]).  Every byte they reject
      is also rejected by the generic value state or by [lindex], so the
      only difference is that on an incomplete line llhttp may report the
      error a few bytes earlier;
    - the value handed to those automata is the trimmed one: each of them
      skips trailing SP/HTAB before CR itself (T:756, T:796, T:829-843).

    The decisions of the JavaScript layer (Host, Expect, Upgrade, PRI) are
    in [NodeReq.v]. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation HapReqLine HapHeaders.
Import ListNotations.

(** ** Byte classes (K) *)

Definition is_alpha (b : byte) : bool := rng 65 90 b || rng 97 122 b.
Definition is_digit (b : byte) : bool := rng 48 57 b.
Definition dval (b : byte) : nat := bnat b - 48.

(** [URL_CHAR] (K:374): visible ASCII but '#' and '?'. *)
Definition url_char (b : byte) : bool := rng 33 126 b && negb (byte_eqb b x23) && negb (byte_eqb b x3f).

(** [USERINFO_CHARS] (K:371): ALPHANUM, MARK, and '%' ';' ':' '&' '=' '+' '$' ','. *)
Definition userinfo_char (b : byte) : bool :=
  is_alpha b || is_digit b ||
  existsb (byte_eqb b) [x2d; x5f; x2e; x21; x7e; x2a; x27; x28; x29; x25; x3b; x3a; x26; x3d; x2b; x24; x2c].

(** [QDTEXT] (K:480) and [HTAB_SP_VCHAR_OBS_TEXT] (K:444, = [vb]). *)
Definition qd_char (b : byte) : bool :=
  hap_spht b || byte_eqb b x21 || rng 35 91 b || rng 93 126 b || rng 128 255 b.

(** [CONNECTION_TOKEN_CHARS] (K:462): a value byte other than ','. *)
Definition conn_char (b : byte) : bool := vb b && negb (byte_eqb b COMMA).

(** ** Methods (K:206-340) *)

Definition s2b := HapReqLine.s2b.
Import String.StringSyntax.
Local Open Scope string_scope.

Definition m_http1 : list bytes := map s2b
  ["DELETE"; "GET"; "HEAD"; "POST"; "PUT"; "CONNECT"; "OPTIONS"; "TRACE"; "PATCH"; "QUERY"; "LINK"; "UNLINK";
   "COPY"; "LOCK"; "MKCOL"; "MOVE"; "PROPFIND"; "PROPPATCH"; "SEARCH"; "UNLOCK"; "BIND"; "REBIND"; "UNBIND"; "ACL";
   "REPORT"; "MKACTIVITY"; "CHECKOUT"; "MERGE"; "M-SEARCH"; "NOTIFY"; "SUBSCRIBE"; "UNSUBSCRIBE";
   "MKCALENDAR"; "PURGE"; "SOURCE"].
(** [METHODS_HTTP] = HTTP1 + PRI; [METHODS_RTSP]; [METHODS_ICECAST]. *)
Definition m_http : list bytes := m_http1 ++ [s2b "PRI"].
Definition m_rtsp : list bytes := map s2b
  ["OPTIONS"; "DESCRIBE"; "ANNOUNCE"; "SETUP"; "PLAY"; "PAUSE"; "TEARDOWN"; "GET_PARAMETER"; "SET_PARAMETER";
   "REDIRECT"; "RECORD"; "GET"; "POST"; "FLUSH"].
Definition m_ice : list bytes := [s2b "SOURCE"].
(** [METHODS] (K:335): what [after_start_req] selects. *)
Definition m_all : list bytes := m_http ++ m_rtsp.

Definition mem (u : bytes) (l : list bytes) : bool := existsb (bytes_eqb u) l.

Fixpoint is_prefix (u v : bytes) : bool :=
  match u, v with
  | [], _ => true
  | a :: u', b :: v' => byte_eqb a b && is_prefix u' v'
  | _, [] => false
  end.

Definition meth_prefix (u : bytes) : bool := existsb (is_prefix u) m_all.

Definition s_CONNECT_m : bytes := s2b "CONNECT".
Definition s_PRI : bytes := s2b "PRI".
Definition s_HTTP : bytes := s2b "HTTP".
Definition s_RTSP : bytes := s2b "RTSP".
Definition s_ICE : bytes := s2b "ICE".
(** The rest of the HTTP/2 preface after "PRI * HTTP/2.0" (T:550). *)
Definition pri_tail : bytes := [CR; LF; CR; LF] ++ s2b "SM" ++ [CR; LF; CR; LF].

(** [checkVersion] (T:306): 0.9, 1.0, 1.1 and 2.0. *)
Definition version_ok (maj mn : nat) : bool :=
  ((maj =? 0) && (mn =? 9)) || ((maj =? 1) && ((mn =? 0) || (mn =? 1))) || ((maj =? 2) && (mn =? 0)).

(** ** The request line (T:276-554) and the URL (U) *)

Inductive ust := UStart | USchema | UDelim1 | UDelim2 | UServer (at_seen : bool) | UPath | UQuery | UFrag.

Inductive rst :=
| RStart                                  (* start: CR and LF skipped *)
| RMeth (m : bytes)                       (* after_start_req, method reversed *)
| RSps (m : bytes)                        (* req_spaces_before_url *)
| RUrl (m : bytes) (st : ust) (u : bytes) (* the URL machine, URL reversed *)
| R09 (m u : bytes)                       (* skip_lf_to_http09, after its CR *)
| RHttpStart (m u : bytes)                (* req_http_start *)
| RProto (m u p : bytes)                  (* req_after_http_start, protocol reversed *)
| RSlash (m u p : bytes)                  (* req_after_protocol *)
| RMajor (m u p : bytes)                  (* req_http_major *)
| RDot (m u p : bytes) (maj : nat)        (* req_http_dot *)
| RMinor (m u p : bytes) (maj : nat)      (* req_http_minor *)
| RComplete (m u p : bytes) (maj mn : nat)   (* req_http_complete *)
| RCompleteLF (m u p : bytes) (maj mn : nat) (* req_http_complete_crlf *)
| RPri (k : nat).                         (* req_pri_upgrade, k bytes of [pri_tail] matched *)

(** A version: protocol name, major, minor; [None] for an HTTP/0.9 line. *)
Definition lver := option (bytes * nat * nat).

Inductive rstep_res := RNx (st : rst) | RLine (m u : bytes) (v : lver) | RBad.

(** Where the URL may end (U:181-185): SP goes on to the version, CR to
    an HTTP/0.9 line, LF alone is [HPE_CR_EXPECTED] without
    [OPTIONAL_CR_BEFORE_LF]. *)
Definition url_end (m u : bytes) (c : byte) : rstep_res :=
  if byte_eqb c SP then RNx (RHttpStart m u)
  else if byte_eqb c CR then RNx (R09 m u)
  else RBad.

Definition is_end (c : byte) : bool := byte_eqb c SP || byte_eqb c CR || byte_eqb c LF.

(** [queryOrFragment] (U:111), reached from [path] without consuming. *)
Definition qof_step (m u : bytes) (c : byte) : rstep_res :=
  if byte_eqb c x3f then RNx (RUrl m UQuery (c :: u))
  else if byte_eqb c x23 then RNx (RUrl m UFrag (c :: u))
  else if is_end c then url_end m u c
  else RBad.

(** Every URL node rejects HTAB and FF first (U:217); [start], [schema]
    and [schema_delim] reject SP, CR and LF (U:163). *)
Definition ustep (m : bytes) (st : ust) (u : bytes) (c : byte) : rstep_res :=
  let go s := RNx (RUrl m s (c :: u)) in
  if byte_eqb c HTAB || byte_eqb c x0c then RBad else
  match st with
  | UStart => if byte_eqb c x2f || byte_eqb c x2a then go UPath
              else if is_alpha c then go USchema else RBad
  | USchema => if is_alpha c then go USchema else if byte_eqb c COLON then go UDelim1 else RBad
  | UDelim1 => if byte_eqb c x2f then go UDelim2 else RBad
  | UDelim2 => if byte_eqb c x2f then go (UServer false) else RBad
  | UServer a =>
      if byte_eqb c x2f then go UPath
      else if byte_eqb c x3f then go UQuery
      else if userinfo_char c || byte_eqb c x5b || byte_eqb c x5d then go (UServer false)
      else if byte_eqb c x40 then (if a then RBad else go (UServer true))
      else if is_end c then url_end m u c
      else RBad
  | UPath => if url_char c then go UPath else qof_step m u c
  | UQuery =>
      if url_char c || byte_eqb c x3f then go UQuery
      else if byte_eqb c x23 then go UFrag
      else if is_end c then url_end m u c
      else RBad
  | UFrag =>
      if url_char c || byte_eqb c x3f || byte_eqb c x23 then go UFrag
      else if is_end c then url_end m u c
      else RBad
  end.

(** [req_after_http_start] (T:493): "HTTP", "RTSP" or "ICE", each only
    with its own methods ([checkMethod], T:475). *)
Definition proto_step (m u p : bytes) (c : byte) : rstep_res :=
  let p' := rev (c :: p) in
  let meth := rev m in
  if bytes_eqb p' s_HTTP then (if mem meth m_http then RNx (RSlash m u (c :: p)) else RBad)
  else if bytes_eqb p' s_RTSP then (if mem meth m_rtsp then RNx (RSlash m u (c :: p)) else RBad)
  else if bytes_eqb p' s_ICE then (if mem meth m_ice then RNx (RSlash m u (c :: p)) else RBad)
  else if is_prefix p' s_HTTP || is_prefix p' s_RTSP || is_prefix p' s_ICE then RNx (RProto m u (c :: p))
  else RBad.

Definition rstep (st : rst) (c : byte) : rstep_res :=
  match st with
  | RStart =>
      if byte_eqb c CR || byte_eqb c LF then RNx RStart
      else if meth_prefix [c] then RNx (RMeth [c]) else RBad
  | RMeth m =>
      if byte_eqb c SP then (if mem (rev m) m_all then RNx (RSps m) else RBad)
      else if meth_prefix (rev (c :: m)) then RNx (RMeth (c :: m)) else RBad
  | RSps m =>
      if byte_eqb c SP then RNx (RSps m)
      else ustep m (if bytes_eqb (rev m) s_CONNECT_m then UServer false else UStart) [] c
  | RUrl m st u => ustep m st u c
  | R09 m u => if byte_eqb c LF then RLine m u None else RBad
  | RHttpStart m u => if byte_eqb c SP then RNx (RHttpStart m u) else proto_step m u [] c
  | RProto m u p => proto_step m u p c
  | RSlash m u p => if byte_eqb c x2f then RNx (RMajor m u p) else RBad
  | RMajor m u p => if is_digit c then RNx (RDot m u p (dval c)) else RBad
  | RDot m u p maj => if byte_eqb c x2e then RNx (RMinor m u p maj) else RBad
  | RMinor m u p maj =>
      if is_digit c && version_ok maj (dval c) then
        (if bytes_eqb (rev m) s_PRI then RNx (RPri 0) else RNx (RComplete m u p maj (dval c)))
      else RBad
  | RComplete m u p maj mn => if byte_eqb c CR then RNx (RCompleteLF m u p maj mn) else RBad
  | RCompleteLF m u p maj mn => if byte_eqb c LF then RLine m u (Some (rev p, maj, mn)) else RBad
  | RPri k =>
      (* a complete preface is [HPE_PAUSED_H2_UPGRADE], an error for Node *)
      if byte_eqb c (nth k pri_tail x00) && (S k <? length pri_tail) then RNx (RPri (S k)) else RBad
  end.

Inductive qres := QDone (m u : bytes) (v : lver) (rest : bytes) | QErr | QMore.

Fixpoint rrun (fuel : nat) (st : rst) (x : bytes) : qres :=
  match fuel with
  | 0 => QMore
  | S f =>
      match x with
      | [] => QMore
      | c :: x' =>
          match rstep st c with
          | RNx st' => rrun f st' x'
          | RLine m u v => QDone (rev m) (rev u) v x'
          | RBad => QErr
          end
      end
  end.

Definition ll_reqline (x : bytes) : qres := rrun (S (length x)) RStart x.

(** ** The flags the header section sets (T:58, N) *)

Record lx := mkLx {
  lx_cl : option N;      (* F_CONTENT_LENGTH with content_length *)
  lx_te : bool;          (* F_TRANSFER_ENCODING *)
  lx_chunked : bool;     (* F_CHUNKED *)
  lx_kal : bool;         (* F_CONNECTION_KEEP_ALIVE *)
  lx_clo : bool;         (* F_CONNECTION_CLOSE *)
  lx_cupg : bool;        (* F_CONNECTION_UPGRADE *)
  lx_upg : bool;         (* F_UPGRADE *)
  lx_resp : bool         (* [type] is HTTP_RESPONSE (fixed per parser) *)
}.

Definition lx0 : lx := mkLx None false false false false false false false.

Definition set_cl (s : lx) (n : N) : lx :=
  mkLx (Some n) (lx_te s) (lx_chunked s) (lx_kal s) (lx_clo s) (lx_cupg s) (lx_upg s) (lx_resp s).
Definition set_te (s : lx) (ch : bool) : lx :=
  mkLx (lx_cl s) true ch (lx_kal s) (lx_clo s) (lx_cupg s) (lx_upg s) (lx_resp s).
Definition set_conn (s : lx) (k c u : bool) : lx :=
  mkLx (lx_cl s) (lx_te s) (lx_chunked s) (lx_kal s || k) (lx_clo s || c) (lx_cupg s || u) (lx_upg s) (lx_resp s).
Definition set_upg (s : lx) : lx :=
  mkLx (lx_cl s) (lx_te s) (lx_chunked s) (lx_kal s) (lx_clo s) (lx_cupg s) true (lx_resp s).

(** *** Content-Length (T:783-799): digits with an unsigned 64-bit
    [mulAdd] (llhttp.c [c_mul_add_content_length_1]), nothing else. *)
Definition u64_max : N := 18446744073709551615.

Fixpoint cl_scan (acc : N) (u : bytes) : option N :=
  match u with
  | [] => Some acc
  | c :: u' =>
      if is_digit c then
        if (u64_max / 10 <? acc)%N then None
        else if (u64_max - acc * 10 <? N.of_nat (dval c))%N then None
        else cl_scan (acc * 10 + N.of_nat (dval c))%N u'
      else None
  end.

(** *** Transfer-Encoding (T:747-770).  [Some ch]: the value ended in
    state [header_value_te_chunked_last] ([ch = true]) or elsewhere;
    [None]: "chunked" followed by a comma, an error in a request (T:760,
    [forbidAfterChunkedInRequest]).  In a response ([resp]) the comma is
    only peeked and the scan goes on at [header_value_te_chunked]. *)
Definition s_chunked_l : bytes := s2b "chunked".

Inductive tst := TChunk | TLast | TToken | TOws.

Fixpoint te_run (resp : bool) (fuel : nat) (st : tst) (u : bytes) : option bool :=
  match fuel with
  | 0 => Some false
  | S f =>
      match st with
      | TChunk =>
          if bytes_eqb (lower (firstn 7 u)) s_chunked_l then te_run resp f TLast (skipn 7 u)
          else te_run resp f TToken u
      | TLast =>
          match u with
          | [] => Some true
          | c :: u' => if hap_spht c then te_run resp f TLast u'
                       else if byte_eqb c COMMA then (if resp then te_run resp f TChunk (c :: u') else None)
                       else te_run resp f TToken (c :: u')
          end
      | TToken =>
          match u with
          | [] => Some false
          | c :: u' => if byte_eqb c COMMA then te_run resp f TOws u'
                       else if conn_char c then te_run resp f TToken u'
                       else Some false
          end
      | TOws =>
          match u with
          | [] => te_run resp f TChunk []
          | c :: u' => if hap_spht c then te_run resp f TOws u' else te_run resp f TChunk (c :: u')
          end
      end
  end.

Definition te_scan (resp : bool) (u : bytes) : option bool := te_run resp (3 * length u + 4) TChunk u.

(** *** Connection and Proxy-Connection (T:805-850).  The flags set by
    one value: keep-alive, close, upgrade. *)
Definition s_close_l : bytes := s2b "close".
Definition s_upgrade_l : bytes := s2b "upgrade".
Definition s_keep_alive_l : bytes := s2b "keep-alive".

Inductive kst := KStart | KClose | KCloseWs | KWs (ka : bool) | KToken.

Definition kflag (k c u : bool) (acc : bool * bool * bool) : bool * bool * bool :=
  match acc with (k0, c0, u0) => (k0 || k, c0 || c, u0 || u) end.
Definition kws_flag (ka : bool) (acc : bool * bool * bool) : bool * bool * bool :=
  if ka then kflag true false false acc else kflag false false true acc.

Fixpoint conn_run (fuel : nat) (st : kst) (acc : bool * bool * bool) (u : bytes) : bool * bool * bool :=
  match fuel with
  | 0 => acc
  | S f =>
      match st with
      | KStart =>
          match u with
          | [] => acc
          | c :: u' =>
              if hap_spht c then conn_run f KStart acc u'
              else if bytes_eqb (lower (firstn 5 u)) s_close_l then conn_run f KClose acc (skipn 5 u)
              else if bytes_eqb (lower (firstn 7 u)) s_upgrade_l then conn_run f (KWs false) acc (skipn 7 u)
              else if bytes_eqb (lower (firstn 10 u)) s_keep_alive_l then conn_run f (KWs true) acc (skipn 10 u)
              else conn_run f KToken acc u
          end
      | KClose =>
          match u with
          | [] => kflag false true false acc
          | c :: u' => if byte_eqb c COMMA then conn_run f KStart (kflag false true false acc) u'
                       else if hap_spht c then conn_run f KCloseWs acc u'
                       else conn_run f KToken acc u
          end
      | KCloseWs =>
          (* "Preserve a recognized close directive after optional whitespace" (T:833) *)
          match u with
          | [] => kflag false true false acc
          | c :: u' => if byte_eqb c COMMA then conn_run f KStart (kflag false true false acc) u'
                       else if hap_spht c then conn_run f KCloseWs acc u'
                       else conn_run f KToken (kflag false true false acc) u
          end
      | KWs ka =>
          match u with
          | [] => kws_flag ka acc
          | c :: u' => if byte_eqb c COMMA then conn_run f KStart (kws_flag ka acc) u'
                       else if hap_spht c then conn_run f (KWs ka) acc u'
                       else conn_run f KToken acc u
          end
      | KToken =>
          match u with
          | [] => acc
          | c :: u' => if byte_eqb c COMMA then conn_run f KStart acc u'
                       else conn_run f KToken acc u'
          end
      end
  end.

Definition conn_scan (u : bytes) : bool * bool * bool := conn_run (3 * length u + 4) KStart (false, false, false) u.

(** *** The per-field step: what llhttp does with a finished field line
    (T:593-629 select the name, T:698-741 the value).  Names are compared
    case-insensitively ([transform.toLower]); the special names are
    exactly those of [SPECIAL_HEADERS] (K:502). *)
Definition s_content_length_l : bytes := s2b "content-length".
Definition s_transfer_encoding_l : bytes := s2b "transfer-encoding".
Definition s_connection_l : bytes := s2b "connection".
Definition s_proxy_connection_l : bytes := s2b "proxy-connection".
Definition s_upgrade_h : bytes := s2b "upgrade".

Definition lindex (s : lx) (f : field) : option lx :=
  let (n, v) := f in
  let ln := lower n in
  if bytes_eqb ln s_content_length_l then
    if lx_te s then None                               (* T:616 *)
    else if is_nil v then None                         (* T:694 *)
    else match lx_cl s with
         | Some _ => None                              (* T:783 "Duplicate Content-Length" *)
         | None => option_map (set_cl s) (cl_scan 0 v)
         end
  else if bytes_eqb ln s_transfer_encoding_l then
    if match lx_cl s with Some _ => true | None => false end then None   (* T:608 *)
    else if is_nil v then None                         (* T:696 *)
    else if lx_chunked s && negb (lx_resp s) then None (* T:733 forbidAfterChunkedInRequest *)
    else option_map (set_te s) (te_scan (lx_resp s) v)
  else if bytes_eqb ln s_connection_l || bytes_eqb ln s_proxy_connection_l then
    match conn_scan v with (k, c, u) => Some (set_conn s k c u) end
  else if bytes_eqb ln s_upgrade_h then
    Some (if is_nil v then s else set_upg s)           (* T:732 *)
  else Some s.

(** ** The field machine (T:569-921) *)

Inductive lst :=
| LFirst                      (* headers_start / header_field_start *)
| LName (n : bytes)           (* header_field, name reversed *)
| LL1Sp (n : bytes)           (* header_value_discard_ws *)
| LL1Lf (n : bytes)           (* header_value_discard_ws_almost_done *)
| LL1Lws (n : bytes)          (* header_value_discard_lws: an empty value, line ended *)
| LVal (n v : bytes)          (* header_value, value reversed *)
| LL2Lf (n v : bytes)         (* header_value_almost_done *)
| LL2Lws (n v : bytes)        (* header_value_lws: line ended *)
| LLastLf.                    (* headers_almost_done *)

Inductive lstep_res := LNx (st : lst) | LFin | LBad | LEmit (f : field) (k : lstep_res).

Definition lname_step (n : bytes) (c : byte) : lstep_res :=
  if hap_tok c then LNx (LName (c :: n))
  else if byte_eqb c COLON then (if is_nil n then LBad else LNx (LL1Sp n))
  else LBad.

(** header_field_start: CR ends the section; LF alone and ':' are errors
    without [OPTIONAL_CR_BEFORE_LF]; anything else starts a name.  The
    first line of a section beginning with SP is [HPE_UNEXPECTED_SPACE]
    (T:569); SP is not a token byte, so [lname_step] rejects it too. *)
Definition lfirst_step (c : byte) : lstep_res :=
  if byte_eqb c CR then LNx LLastLf
  else if byte_eqb c LF then LBad
  else lname_step [] c.

Definition lstep (st : lst) (c : byte) : lstep_res :=
  match st with
  | LFirst => lfirst_step c
  | LName n => lname_step n c
  | LL1Sp n =>
      if hap_spht c then LNx (LL1Sp n)
      else if byte_eqb c CR then LNx (LL1Lf n)
      else if vb c then LNx (LVal n [c])
      else LBad                                     (* LF alone: T:677 *)
  | LL1Lf n => if byte_eqb c LF then LNx (LL1Lws n) else LBad
  | LL1Lws n => if hap_spht c then LBad              (* obs-fold: T:705 *)
                else LEmit (rev n, []) (lfirst_step c)
  | LVal n v =>
      if vb c then LNx (LVal n (c :: v))
      else if byte_eqb c CR then LNx (LL2Lf n v)
      else LBad                                     (* LF alone T:871, CTL T:867 *)
  | LL2Lf n v => if byte_eqb c LF then LNx (LL2Lws n v) else LBad
  | LL2Lws n v => if hap_spht c then LBad            (* obs-fold: T:900 *)
                  else LEmit (rev n, rtrim (rev v)) (lfirst_step c)
  | LLastLf => if byte_eqb c LF then LFin else LBad
  end.

Inductive hres := HDone (s : lx) (fs : list field) (rest : bytes) | HErr | HMore.

Fixpoint lrun (fuel : nat) (st : lst) (s : lx) (acc : list field) (x : bytes) : hres :=
  match fuel with
  | 0 => HMore
  | S f =>
      match x with
      | [] => HMore
      | c :: x' =>
          let fix go (k : lstep_res) (s : lx) (acc : list field) : hres :=
            match k with
            | LNx st' => lrun f st' s acc x'
            | LFin => HDone s (rev acc) x'
            | LBad => HErr
            | LEmit fl k' =>
                match lindex s fl with
                | None => HErr
                | Some s' => go k' s' (fl :: acc)
                end
            end in
          go (lstep st c) s acc
      end
  end.

(** The header section and, with the flags of the header section, the
    trailer section (T:1100 sets [F_TRAILING] and goes back to
    [header_field_start]: trailers run through the same states, special
    names included). *)
Definition ll_headers (s : lx) (x : bytes) : hres := lrun (S (length x)) LFirst s [] x.

(** ** Chunked (T:961-1130) *)

Inductive cst :=
| CSizeDigit                       (* chunk_size_digit *)
| CSize (n : N)                    (* chunk_size *)
| CExts (n : N)                    (* chunk_extensions *)
| CExtName (n : N)                 (* chunk_extension_name *)
| CExtVal (n : N)                  (* chunk_extension_value *)
| CQuoted (n : N)                  (* chunk_extension_quoted_value *)
| CQPair (n : N)                   (* ..._quoted_pair *)
| CQDone (n : N)                   (* ..._quoted_value_done *)
| CAlmost (n : N).                 (* chunk_size_almost_done *)

Inductive cstep_res := CNx (st : cst) | CLine (n : N) | CBad.

Definition hexval (c : byte) : option N :=
  if is_digit c then Some (N.of_nat (dval c))
  else if rng 65 70 c then Some (N.of_nat (bnat c - 55))
  else if rng 97 102 c then Some (N.of_nat (bnat c - 87))
  else None.

(** [mulAdd] base 16, unsigned 64 bits (llhttp.c [c_mul_add_content_length]). *)
Definition hex_add (n : N) (d : N) : option N :=
  if (u64_max / 16 <? n)%N then None
  else if (u64_max - n * 16 <? d)%N then None
  else Some (n * 16 + d)%N.

(** [chunk_size_otherwise] (T:978): SP/HTAB only with
    [SPACES_AFTER_CHUNK_SIZE]; LF alone only with [OPTIONAL_CR_BEFORE_LF]. *)
Definition size_other (n : N) (c : byte) : cstep_res :=
  if byte_eqb c CR then CNx (CAlmost n)
  else if byte_eqb c x3b then CNx (CExts n)
  else CBad.

Definition cstep (st : cst) (c : byte) : cstep_res :=
  match st with
  | CSizeDigit => match hexval c with Some d => (match hex_add 0 d with Some n => CNx (CSize n) | None => CBad end) | None => CBad end
  | CSize n => match hexval c with
               | Some d => match hex_add n d with Some n' => CNx (CSize n') | None => CBad end
               | None => size_other n c
               end
  | CExts n =>
      (* SP and CR are errors (T:1012); anything else starts a name, which
         may therefore be empty *)
      if byte_eqb c SP || byte_eqb c CR then CBad
      else if hap_tok c then CNx (CExtName n)
      else if byte_eqb c x3d then CNx (CExtVal n)
      else if byte_eqb c x3b then CNx (CExts n)
      else CBad
  | CExtName n =>
      if hap_tok c then CNx (CExtName n)
      else if byte_eqb c x3d then CNx (CExtVal n)
      else if byte_eqb c x3b then CNx (CExts n)
      else if byte_eqb c CR then CNx (CAlmost n)
      else CBad
  | CExtVal n =>
      if byte_eqb c x22 then CNx (CQuoted n)
      else if hap_tok c then CNx (CExtVal n)
      else if byte_eqb c x3b then CNx (CExts n)
      else if byte_eqb c CR then CNx (CAlmost n)
      else CBad
  | CQuoted n =>
      if qd_char c then CNx (CQuoted n)
      else if byte_eqb c x22 then CNx (CQDone n)
      else if byte_eqb c x5c then CNx (CQPair n)
      else CBad
  | CQPair n => if vb c then CNx (CQuoted n) else CBad
  | CQDone n =>
      if byte_eqb c x3b then CNx (CExts n)
      else if byte_eqb c CR then CNx (CAlmost n)
      else CBad
  | CAlmost n => if byte_eqb c LF then CLine n else CBad
  end.

Inductive lnres := LnOk (n : N) (rest : bytes) | LnErr | LnMore.

Fixpoint csrun (fuel : nat) (st : cst) (x : bytes) : lnres :=
  match fuel with
  | 0 => LnMore
  | S f =>
      match x with
      | [] => LnMore
      | c :: x' =>
          match cstep st c with
          | CNx st' => csrun f st' x'
          | CLine n => LnOk n x'
          | CBad => LnErr
          end
      end
  end.

Definition chunk_line (x : bytes) : lnres := csrun (S (length x)) CSizeDigit x.

Inductive cres := CDone (s : lx) (body : bytes) (tr : list field) (rest : bytes) | CErr | CMore.

(** [chunk_data] consumes [content_length] bytes, then
    [chunk_data_almost_done] needs CR LF (T:1113); a zero size sets
    [F_TRAILING] and reads the trailer section (T:1099). *)
Fixpoint crun (fuel : nat) (s : lx) (x : bytes) : cres :=
  match fuel with
  | 0 => CMore
  | S f =>
      match chunk_line x with
      | LnErr => CErr
      | LnMore => CMore
      | LnOk n x1 =>
          if (n =? 0)%N then
            match ll_headers s x1 with
            | HDone s' tr r => CDone s' [] tr r
            | HErr => CErr
            | HMore => CMore
            end
          else
            let k := N.to_nat n in
            if length x1 <? k + 2 then
              (if is_prefix (skipn k x1) [CR; LF] then CMore else CErr)
            else if is_prefix [CR; LF] (skipn k x1) then
              match crun f s (skipn (k + 2) x1) with
              | CDone s' b tr r => CDone s' (firstn k x1 ++ b) tr r
              | o => o
              end
            else CErr
      end
  end.

Definition ll_chunked (s : lx) (x : bytes) : cres := crun (S (length x)) s x.

(** ** One message (T:1168-1166, N) *)

(** How the message ends: llhttp restarts ([MKeep]), goes to [closed]
    ([MClose]), or pauses with [HPE_PAUSED_UPGRADE] ([MUpgrade]). *)
Inductive mend := MKeep | MClose | MUpgrade.

Inductive lres :=
| LAccept (m u : bytes) (v : lver) (fs : list field) (s : lx) (body : bytes) (tr : list field) (rest : bytes) (e : mend)
| LErr
| LMore.

(** [llhttp_should_keep_alive] (N:153) for a request: "HTTP/1.1" means
    major > 0 and minor > 0; anything else needs keep-alive.  An HTTP/0.9
    line sets major 0, minor 9 (T:463). *)
Definition keep (s : lx) (v : lver) : bool :=
  let (maj, mn) := match v with Some (_, a, b) => (a, b) | None => (0, 9) end in
  if (0 <? maj) && (0 <? mn) then negb (lx_clo s) else lx_kal s.

Definition fin (s : lx) (v : lver) (upgrade : bool) : mend :=
  if upgrade then MUpgrade else if keep s v then MKeep else MClose.

Definition ll_req (x : bytes) : lres :=
  match ll_reqline x with
  | QErr => LErr
  | QMore => LMore
  | QDone m u v x1 =>
      match ll_headers lx0 x1 with
      | HErr => LErr
      | HMore => LMore
      | HDone s fs x2 =>
          let connect := bytes_eqb m s_CONNECT_m in
          (* [llhttp__before_headers_complete] (N:11) *)
          let upgrade := (lx_upg s && lx_cupg s) || connect in
          let cl := match lx_cl s with Some n => n | None => 0%N end in
          let has_body := lx_chunked s || (0 <? cl)%N in
          (* [llhttp__after_headers_complete] (N:36) *)
          if upgrade && (connect || negb has_body) then LAccept m u v fs s [] [] x2 MUpgrade
          else if lx_chunked s then
            match ll_chunked s x2 with
            | CDone s' b tr r => LAccept m u v fs s' b tr r (fin s' v upgrade)
            | CErr => LErr
            | CMore => LMore
            end
          else if lx_te s then LErr                  (* return 5 *)
          else if (cl =? 0)%N then LAccept m u v fs s [] [] x2 (fin s v false)
          else
            let k := N.to_nat cl in
            if length x2 <? k then LMore
            else LAccept m u v fs s (firstn k x2) [] (skipn k x2) (fin s v upgrade)
      end
  end.

(** ** A connection

    After [MKeep] llhttp starts over ([restart]); after [MClose] it is in
    [closed], where CR and LF are skipped and any other byte is
    [HPE_CLOSED_CONNECTION] without [DATA_AFTER_CLOSE] (T:1158); after
    [MUpgrade] the rest is not HTTP. *)
Inductive lstop := LSIdle | LSMore | LSErr | LSClosed | LSDataAfterClose | LSUpgrade (rest : bytes).

Definition lmsg := (bytes * bytes * lver * list field * bytes)%type.

Fixpoint only_crlf (x : bytes) : bool :=
  match x with [] => true | c :: x' => (byte_eqb c CR || byte_eqb c LF) && only_crlf x' end.

Fixpoint lstream (fuel : nat) (x : bytes) : list lmsg * lstop :=
  match fuel with
  | 0 => ([], LSMore)
  | S f =>
      if only_crlf x then ([], LSIdle) else
      match ll_req x with
      | LErr => ([], LSErr)
      | LMore => ([], LSMore)
      | LAccept m u v fs _ b _ r e =>
          let msg := (m, u, v, fs, b) in
          match e with
          | MKeep => let (ms, st) := lstream f r in (msg :: ms, st)
          | MClose => ([msg], if only_crlf r then LSClosed else LSDataAfterClose)
          | MUpgrade => ([msg], LSUpgrade r)
          end
      end
  end.

Definition ll_stream (x : bytes) : list lmsg * lstop := lstream (S (length x)) x.

(** ** Smoke tests *)

Definition crlf : bytes := [CR; LF].
Definition req_of (ls : list String.string) (body : bytes) : bytes :=
  flat_map (fun l => s2b l ++ crlf) ls ++ crlf ++ body.

Example ll_smoke_get :
  ll_req (req_of ["GET /a?b HTTP/1.1"; "Host: x"] (s2b "NEXT")) =
  LAccept (s2b "GET") (s2b "/a?b") (Some (s2b "HTTP", 1, 1)) [(s2b "Host", s2b "x")] lx0 [] [] (s2b "NEXT") MKeep.
Proof. vm_compute. reflexivity. Qed.

Example ll_smoke_cl :
  match ll_req (req_of ["POST / HTTP/1.1"; "Content-Length:  3 "] (s2b "abcX")) with
  | LAccept _ _ _ _ _ b _ r e => b = s2b "abc" /\ r = s2b "X" /\ e = MKeep
  | _ => False
  end.
Proof. vm_compute. auto. Qed.

Example ll_smoke_chunked :
  match ll_req (req_of ["POST / HTTP/1.1"; "Transfer-Encoding: gzip, Chunked"]
                  (s2b "3;a=b;c=""d""" ++ crlf ++ s2b "abc" ++ crlf ++ s2b "0" ++ crlf ++ s2b "T: 1" ++ crlf ++ crlf ++ s2b "X")) with
  | LAccept _ _ _ _ _ b tr r e => b = s2b "abc" /\ tr = [(s2b "T", s2b "1")] /\ r = s2b "X" /\ e = MKeep
  | _ => False
  end.
Proof. vm_compute. auto. Qed.

Example ll_smoke_clte :
  ll_req (req_of ["POST / HTTP/1.1"; "Content-Length: 3"; "Transfer-Encoding: chunked"] []) = LErr.
Proof. vm_compute. reflexivity. Qed.

Example ll_smoke_cl_dup :
  ll_req (req_of ["POST / HTTP/1.1"; "Content-Length: 3"; "Content-Length: 3"] []) = LErr.
Proof. vm_compute. reflexivity. Qed.

Example ll_smoke_te_not_last :
  ll_req (req_of ["POST / HTTP/1.1"; "Transfer-Encoding: chunked, gzip"] []) = LErr.
Proof. vm_compute. reflexivity. Qed.

Example ll_smoke_te_other :
  ll_req (req_of ["POST / HTTP/1.1"; "Transfer-Encoding: gzip"] []) = LErr.
Proof. vm_compute. reflexivity. Qed.

Example ll_smoke_fold :
  ll_req (req_of ["GET / HTTP/1.1"; "A: b"; " c"] []) = LErr.
Proof. vm_compute. reflexivity. Qed.

Example ll_smoke_bare_lf :
  ll_req (s2b "GET / HTTP/1.1" ++ [LF] ++ crlf) = LErr.
Proof. vm_compute. reflexivity. Qed.

Example ll_smoke_close10 :
  match ll_req (req_of ["GET / HTTP/1.0"] []) with LAccept _ _ _ _ _ _ _ _ e => e = MClose | _ => False end.
Proof. vm_compute. reflexivity. Qed.

Example ll_smoke_stream :
  fst (ll_stream (req_of ["GET /1 HTTP/1.1"] [] ++ req_of ["GET /2 HTTP/1.1"; "Connection: close"] [] ++ crlf))
  = [(s2b "GET", s2b "/1", Some (s2b "HTTP", 1, 1), [], []);
     (s2b "GET", s2b "/2", Some (s2b "HTTP", 1, 1), [(s2b "Connection", s2b "close")], [])].
Proof. vm_compute. reflexivity. Qed.
