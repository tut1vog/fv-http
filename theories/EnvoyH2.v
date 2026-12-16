(** * Envoy 1.40.2's HTTP/2 and HTTP/3 receivers: the request header section

    Envoy has no code-level model in this repository ([EnvoyReq] reads
    HTTP/1.1 through a profile).  Its HTTP/2 and HTTP/3 readers are
    composed from three pieces of code, each transcribed here:

    - HTTP/2: nghttp2 1.66.0 (the default codec; the runtime guard
      [envoy.reloadable_features.http2_use_oghttp2] is false in
      source/common/runtime/runtime_features.cc), with the options Envoy
      sets in source/common/http/http2/codec_impl.cc:
      [nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation]
      on.  The checks are [nghttp2_http_on_header], [http_request_on_header],
      [nghttp2_http_on_request_headers] (lib/nghttp2_http.c) and the byte
      tables of lib/nghttp2_helper.c.  On top, Envoy's
      [ServerConnectionImpl::onHeader]: a "host" field after [:authority]
      is discarded ([http2_discard_host_header], on by default), otherwise
      it becomes [:authority] (the header map files "host" under
      [:authority], source/common/http/header_map_impl.cc).
    - HTTP/3: QUICHE at 9e60ac2 ([QuicSpdyStream::OnInitialHeadersComplete]:
      no NUL/CR/LF in any value; [http2::adapter::HeaderValidator],
      quiche/http2/adapter/header_validator.cc, with Envoy's options:
      obs-text refused, path not validated beyond SP/HTAB), and
      [EnvoyQuicServerStream::validateHeader] /
      [EnvoyQuicStream::validateHeader] (source/common/quic/): a second
      Content-Length is refused even when equal (QUICHE says "skip",
      Envoy treats anything but "ok" as a refusal), a pseudo-header after
      a regular field is refused, an empty cookie is dropped.
    - Both: the connection manager ([ConnectionManagerImpl::ActiveStream::
      decodeHeaders], source/common/http/conn_manager_impl.cc) needs a
      Host ([:authority]), checks it with [HeaderUtility::authorityIsValid],
      the method with [isInvalidToken], and refuses a path that does not
      start with "/" (404) -- so OPTIONS "*" never reaches a back end.

    Defaults throughout: [headers_with_underscores_action] ALLOW (the
    other two are the parameter [ua]), no path normalization, no extended
    CONNECT, [proxy_100_continue] off (Expect is the writer's [ns]).

    Approximation, none of which touches a framing field: Envoy's header
    map coalesces a repeated "inline" header (cookie with "; ", the others
    with ","); here the fields stay in order, one per line.  Content-Length
    cannot repeat (nghttp2 and QUICHE refuse a second one), and
    Transfer-Encoding is refused.

    What the HTTP/1.1 side writes is [EnvoyPair.env_fwd] with Host the
    [:authority], the target the [:path], and the regular fields; see
    [HapEnvH2Pair]. *)

From Stdlib Require Import List Bool Arith.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Downgrade H2Msg.
From FvHttp Require NgxH2 H3Msg.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.
Definition rng (lo hi : nat) (b : byte) : bool := (lo <=? bnat b) && (bnat b <=? hi).

(** ** nghttp2's byte tables (lib/nghttp2_helper.c, lib/nghttp2_http.c) *)

(** [VALID_HD_NAME_CHARS]: a token byte, lower case only. *)
Definition ng_name_byte (b : byte) : bool :=
  rng 33 33 b || rng 35 39 b || rng 42 43 b || rng 45 46 b || rng 48 57 b
  || rng 94 122 b || rng 124 124 b || rng 126 126 b.

(** [nghttp2_check_header_name] *)
Definition ng_name_ok (n : bytes) : bool :=
  match n with
  | [] => false
  | b :: r => if byte_eqb b COLON then negb (Nat.eqb (length r) 0) && forallb ng_name_byte r
              else forallb ng_name_byte n
  end.

(** [VALID_HD_VALUE_CHARS]: HTAB, 0x20-0x7E, 0x80-0xFF. *)
Definition ng_value_byte (b : byte) : bool := byte_eqb b HTAB || rng 32 126 b || rng 128 255 b.
Definition ng_value_ok (v : bytes) : bool := forallb ng_value_byte v.

(** [VALID_METHOD_CHARS]: a token byte, either case. *)
Definition ng_method_byte (b : byte) : bool :=
  rng 33 33 b || rng 35 39 b || rng 42 43 b || rng 45 46 b || rng 48 57 b
  || rng 65 90 b || rng 94 122 b || rng 124 124 b || rng 126 126 b.
Definition ng_method_ok (v : bytes) : bool := negb (Nat.eqb (length v) 0) && forallb ng_method_byte v.

(** [VALID_PATH_CHARS]: 0x21-0x7E, 0x80-0xFF. *)
Definition ng_path_ok (v : bytes) : bool := forallb (fun b => rng 33 126 b || rng 128 255 b) v.

(** The [VALID_AUTHORITY_CHARS] of lib/nghttp2_http.c ('@' not allowed). *)
Definition ng_auth_byte (b : byte) : bool :=
  rng 33 33 b || rng 36 46 b || rng 48 59 b || rng 61 61 b || rng 65 91 b
  || rng 93 93 b || rng 95 95 b || rng 97 122 b || rng 126 126 b.
Definition ng_auth_ok (v : bytes) : bool := forallb ng_auth_byte v.

(** [check_scheme] *)
Definition ng_scheme_ok (v : bytes) : bool :=
  match v with
  | [] => false
  | b :: r => is_alpha b && forallb (fun c => is_alpha c || is_digit c || byte_eqb c x2b
                                            || byte_eqb c x2d || byte_eqb c x2e) r
  end.

(** [parse_uint]: one or more digits. *)
Definition digits (v : bytes) : bool := negb (Nat.eqb (length v) 0) && forallb is_digit v.

(** ** Envoy's checks (source/common/http/header_utility.cc) *)

(** [HeaderUtility::authorityIsValid]: nghttp2's table with '@'. *)
Definition env_auth_byte (b : byte) : bool := ng_auth_byte b || byte_eqb b x40.
Definition env_auth_ok (v : bytes) : bool := forallb env_auth_byte v.

(** [isInvalidToken] negated *)
Definition env_token_ok (v : bytes) : bool := negb (Nat.eqb (length v) 0) && forallb ng_method_byte v.

(** [headers_with_underscores_action] *)
Inductive uact := UAllow | UDrop | UReject.

Definition has_uscore (n : bytes) : bool := existsb (fun b => byte_eqb b x5f) n.

Definition is_pseudo_n (n : bytes) : bool := match n with b :: _ => byte_eqb b COLON | [] => false end.
Definition has_upper (n : bytes) : bool := existsb (fun b => rng 65 90 b) n.

Definition s_host : bytes := s2b "host".
Definition s_cookie : bytes := s2b "cookie".
Definition s_content_length : bytes := s2b "content-length".
Definition s_te : bytes := s2b "te".
Definition s_trailers : bytes := s2b "trailers".
Definition s_connect : bytes := s2b "CONNECT".
Definition s_options : bytes := s2b "OPTIONS".
Definition s_star : bytes := s2b "*".

Definition ng_forbidden (n : bytes) : bool :=
  existsb (bytes_eqb n) (map s2b ["connection"; "keep-alive"; "proxy-connection"; "transfer-encoding"; "upgrade"]).

(** ** The result: method, [:path], [:authority], regular fields, Content-Length *)
Inductive eres :=
| ERefused
| ETunnel
| EReq (m path auth : bytes) (fs : list field) (cl : option nat).

(** ** HTTP/2 *)

Record est := mkEst {
  e_meth : option bytes; e_schm : option bytes; e_auth : option bytes; e_path : option bytes;
  e_host : bool;          (** NGHTTP2_HTTP_FLAG_HOST *)
  e_dis : bool;           (** NGHTTP2_HTTP_FLAG_PSEUDO_HEADER_DISALLOWED *)
  e_cl : option nat;
  e_out : list field }.

Definition est0 := mkEst None None None None false false None [].

Definition with_dis (st : est) : est :=
  mkEst (e_meth st) (e_schm st) (e_auth st) (e_path st) (e_host st) true (e_cl st) (e_out st).

Definition ps_name (s : String.string) (n : bytes) : bool := bytes_eqb n (s2b s).

(** One field through [nghttp2_http_on_header] (server side) and Envoy's
    [onHeader] / [saveHeader]. *)
Definition h2_field (ua : uact) (f : field) (st : est) : option est :=
  let (n, v) := f in
  if negb (ng_name_ok n) then
    (* an invalid name: an error for a pseudo-header or an upper-case
       letter, otherwise the field is ignored *)
    if is_pseudo_n n || has_upper n then None else Some (with_dis st)
  else
  let vok :=
    if ps_name ":method" n then ng_method_ok v
    else if ps_name ":path" n then ng_path_ok v
    else if ps_name ":authority" n || bytes_eqb n s_host then ng_auth_ok v
    else if ps_name ":scheme" n then ng_scheme_ok v
    else ng_value_ok v in
  if negb vok then (if is_pseudo_n n then None else Some (with_dis st)) else
  if is_pseudo_n n && e_dis st then None else
  (* [check_pseudo_header]: not repeated, not empty *)
  let once (o : option bytes) := match o with Some _ => false | None => negb (Nat.eqb (length v) 0) end in
  if ps_name ":authority" n then
    (if once (e_auth st) then Some (mkEst (e_meth st) (e_schm st) (Some v) (e_path st) (e_host st) (e_dis st) (e_cl st) (e_out st)) else None)
  else if ps_name ":method" n then
    (if once (e_meth st) then Some (mkEst (Some v) (e_schm st) (e_auth st) (e_path st) (e_host st) (e_dis st) (e_cl st) (e_out st)) else None)
  else if ps_name ":path" n then
    (if once (e_path st) then Some (mkEst (e_meth st) (e_schm st) (e_auth st) (Some v) (e_host st) (e_dis st) (e_cl st) (e_out st)) else None)
  else if ps_name ":scheme" n then
    (if once (e_schm st) then Some (mkEst (e_meth st) (Some v) (e_auth st) (e_path st) (e_host st) (e_dis st) (e_cl st) (e_out st)) else None)
  else if is_pseudo_n n then None          (** :protocol (extended CONNECT off) and unknown ones *)
  else
  let st' := with_dis st in
  if bytes_eqb n s_host then
    if e_host st || Nat.eqb (length v) 0 then None
    else match e_auth st with
         | Some _ => Some (mkEst (e_meth st') (e_schm st') (e_auth st') (e_path st') true true (e_cl st') (e_out st'))
         | None => Some (mkEst (e_meth st') (e_schm st') (Some v) (e_path st') true true (e_cl st') (e_out st'))
         end
  else if ng_forbidden n then None
  else if bytes_eqb n s_te && negb (bytes_eqb (lower v) s_trailers) then None
  else
  let cl' := if bytes_eqb n s_content_length then
               match e_cl st with
               | Some _ => None
               | None => if digits v then Some (Some (decimal_value v)) else None
               end
             else Some (e_cl st) in
  match cl' with
  | None => None
  | Some cl =>
      if has_uscore n then
        match ua with
        | UReject => None
        | UDrop => Some (mkEst (e_meth st') (e_schm st') (e_auth st') (e_path st') (e_host st') true cl (e_out st'))
        | UAllow => Some (mkEst (e_meth st') (e_schm st') (e_auth st') (e_path st') (e_host st') true cl (e_out st' ++ [(n, v)]))
        end
      else Some (mkEst (e_meth st') (e_schm st') (e_auth st') (e_path st') (e_host st') true cl (e_out st' ++ [(n, v)]))
  end.

Fixpoint h2_fields (ua : uact) (fs : list field) (st : est) : option est :=
  match fs with
  | [] => Some st
  | f :: fs' => match h2_field ua f st with Some st' => h2_fields ua fs' st' | None => None end
  end.

Definition is_http_scheme (s : bytes) : bool := bytes_eqb (lower s) (s2b "http") || bytes_eqb (lower s) (s2b "https").

(** The connection manager's checks on what the codec produced. *)
Definition hcm (m path auth : bytes) (fs : list field) (cl : option nat) : eres :=
  if env_auth_ok auth && env_token_ok m then
    match path with
    | b :: _ => if byte_eqb b x2f then EReq m path auth fs cl else ERefused
    | [] => ERefused
    end
  else ERefused.

(** [body]: the HEADERS frame did not end the stream.  A Content-Length
    above 0 on a stream that ended there is refused
    ([nghttp2_http_on_remote_end_stream]); a longer or shorter DATA
    sequence is refused later ([nghttp2_http_on_data_chunk]), which the
    pair theorems take as a condition on the content. *)
Definition env_h2 (ua : uact) (body : bool) (fs : list field) : eres :=
  match h2_fields ua fs est0 with
  | None => ERefused
  | Some st =>
      match e_meth st with
      | None => ERefused
      | Some m =>
          if bytes_eqb m s_connect then
            (match e_schm st, e_path st, e_auth st with
             | None, None, Some _ => ETunnel
             | _, _, _ => ERefused
             end)
          else
            match e_schm st, e_path st, e_auth st with
            | Some s, Some p, Some a =>
                let path_ok :=
                  negb (is_http_scheme s)
                  || (match p with b :: _ => byte_eqb b x2f | [] => false end)
                  || (bytes_eqb m s_options && bytes_eqb p s_star) in
                if negb path_ok then ERefused
                else if negb body && match e_cl st with Some k => negb (Nat.eqb k 0) | None => false end then ERefused
                else hcm m p a (e_out st) (e_cl st)
            | _, _, _ => ERefused
            end
      end
  end.

(** ** HTTP/3 *)

(** QUICHE's value bytes with obs-text refused: HTAB, SP, VCHAR. *)
Definition q_value_ok (v : bytes) : bool := forallb (fun b => byte_eqb b HTAB || rng 32 126 b) v.
(** [kHttp2HeaderNameAllowedChars] *)
Definition q_name_ok (n : bytes) : bool := forallb ng_name_byte n.
(** [kValidAuthorityChars] *)
Definition q_auth_byte (b : byte) : bool :=
  is_alpha b || is_digit b || byte_eqb b x2d || byte_eqb b x2e || byte_eqb b x5f || byte_eqb b x7e
  || byte_eqb b x25 || byte_eqb b x21 || byte_eqb b x24 || byte_eqb b x26 || byte_eqb b x27
  || byte_eqb b x28 || byte_eqb b x29 || byte_eqb b x5b || byte_eqb b x5d || byte_eqb b x2a
  || byte_eqb b x2b || byte_eqb b x2c || byte_eqb b x3b || byte_eqb b x3d || byte_eqb b COLON.

Record qst := mkQst {
  q_meth : option bytes; q_schm : option bytes; q_auth : option bytes; q_path : option bytes;
  q_tauth : bool;          (** TAG_AUTHORITY, set by [:authority] or Host *)
  q_extra : bool;          (** TAG_UNKNOWN_EXTRA *)
  q_reg : bool;            (** a regular field was seen *)
  q_cl : option nat;
  q_out : list field }.

Definition qst0 := mkQst None None None None false false false None [].

Definition no_nul_crlf (v : bytes) : bool :=
  forallb (fun b => negb (byte_eqb b x00 || byte_eqb b CR || byte_eqb b LF)) v.

(** [ValidateAndSetAuthority]: the characters, and equal to an earlier
    authority unless none was recorded.  The value Envoy keeps: Host is
    filed under [:authority], appended with "," ([insertByKey]). *)
Definition q_set_auth (v : bytes) (st : qst) : option (option bytes) :=
  if negb (forallb q_auth_byte v) then None
  else match q_auth st with
       | Some a => if q_tauth st && negb (bytes_eqb a v) then None
                   else Some (Some (if Nat.eqb (length v) 0 then a else a ++ [COMMA] ++ v))
       | None => Some (Some v)
       end.

Definition h3_field (ua : uact) (f : field) (st : qst) : option qst :=
  let (n, v) := f in
  if Nat.eqb (length n) 0 then None else
  if negb (q_value_ok v) then None else
  if is_pseudo_n n then
    if q_reg st then None else
    let k := tl n in
    if bytes_eqb k (s2b "method") then
      (if negb (bytes_eqb v s_options || bytes_eqb v s_connect || forallb ng_method_byte v) then None
       else match q_meth st with
            | Some _ => Some (mkQst (q_meth st) (q_schm st) (q_auth st) (q_path st) (q_tauth st) true (q_reg st) (q_cl st) (q_out st))
            | None => Some (mkQst (Some v) (q_schm st) (q_auth st) (q_path st) (q_tauth st) (q_extra st) (q_reg st) (q_cl st) (q_out st))
            end)
    else if bytes_eqb k (s2b "authority") then
      (match q_set_auth v st with
       | None => None
       | Some a' =>
           let ex := q_tauth st && match q_auth st with Some _ => true | None => false end in
           Some (mkQst (q_meth st) (q_schm st) a' (q_path st) true (q_extra st || ex) (q_reg st) (q_cl st) (q_out st))
       end)
    else if bytes_eqb k (s2b "path") then
      (if Nat.eqb (length v) 0 || existsb is_ws v then None
       else match q_path st with
            | Some _ => None                    (** Envoy: a second [:path] *)
            | None => Some (mkQst (q_meth st) (q_schm st) (q_auth st) (Some v) (q_tauth st) (q_extra st) (q_reg st) (q_cl st) (q_out st))
            end)
    else if bytes_eqb k (s2b "scheme") then
      (match q_schm st with
       | Some _ => Some (mkQst (q_meth st) (q_schm st) (q_auth st) (q_path st) (q_tauth st) true (q_reg st) (q_cl st) (q_out st))
       | None => Some (mkQst (q_meth st) (Some v) (q_auth st) (q_path st) (q_tauth st) (q_extra st) (q_reg st) (q_cl st) (q_out st))
       end)
    else None                                   (** :protocol (no extended CONNECT), :status, unknown *)
  else
    if negb (q_name_ok n) then None else
    let st1 := mkQst (q_meth st) (q_schm st) (q_auth st) (q_path st) (q_tauth st) (q_extra st) true (q_cl st) (q_out st) in
    if bytes_eqb n s_host then
      match q_set_auth v st1 with
      | None => None
      | Some a' => Some (mkQst (q_meth st1) (q_schm st1) a' (q_path st1) true (q_extra st1) true (q_cl st1) (q_out st1))
      end
    else if bytes_eqb n s_content_length then
      match q_cl st with
      | Some _ => None
      | None => if digits v then Some (mkQst (q_meth st1) (q_schm st1) (q_auth st1) (q_path st1) (q_tauth st1) (q_extra st1) true
                                            (Some (decimal_value v)) (q_out st1 ++ [(n, v)]))
                else None
      end
    else if bytes_eqb n s_te && negb (bytes_eqb v s_trailers) then None
    else if ng_forbidden n then None
    else if has_uscore n && match ua with UReject => true | _ => false end then None
    else if (has_uscore n && match ua with UDrop => true | _ => false end)
            || (bytes_eqb n s_cookie && Nat.eqb (length v) 0) then Some st1
    else Some (mkQst (q_meth st1) (q_schm st1) (q_auth st1) (q_path st1) (q_tauth st1) (q_extra st1) true (q_cl st1) (q_out st1 ++ [(n, v)])).

Fixpoint h3_fields (ua : uact) (fs : list field) (st : qst) : option qst :=
  match fs with
  | [] => Some st
  | f :: fs' => match h3_field ua f st with Some st' => h3_fields ua fs' st' | None => None end
  end.

(** [fin]: the HEADERS frame ends the stream. *)
Definition env_h3 (ua : uact) (fin : bool) (fs : list field) : eres :=
  if negb (forallb (fun f => no_nul_crlf (snd f)) fs) then ERefused else
  match h3_fields ua fs qst0 with
  | None => ERefused
  | Some st =>
      match q_meth st with
      | None => ERefused
      | Some m =>
          if bytes_eqb m s_connect then
            (match q_schm st, q_path st, q_auth st with
             | None, None, Some _ => if q_extra st then ERefused else ETunnel
             | _, _, _ => ERefused
             end)
          else
            match q_schm st, q_path st, q_auth st with
            | Some _, Some p, Some a =>
                let path_ok := if bytes_eqb p s_star then bytes_eqb m s_options
                               else match p with b :: _ => byte_eqb b x2f | [] => false end in
                if negb path_ok || q_extra st || negb (q_tauth st) then ERefused
                else if fin && match q_cl st with Some k => negb (Nat.eqb k 0) | None => false end then ERefused
                else hcm m p a (q_out st) (q_cl st)
            | _, _, _ => ERefused
            end
      end
  end.

(** ** Witnesses *)

Definition req_fields (extra : list field) : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https");
   (pname PkAuthority, s2b "a"); (pname PkPath, s2b "/")] ++ extra.

(** Edge whitespace in a value: kept and passed on (nghttp2's RFC 9113
    whitespace check is turned off by Envoy; QUICHE has none); every RFC
    receiver refuses. *)
Definition w_edge_ws : list field := req_fields [(s2b "a", s2b " b ")].

Theorem env_dev_edge_ws :
  env_h2 UAllow false w_edge_ws = EReq (s2b "GET") (s2b "/") (s2b "a") [(s2b "a", s2b " b ")] None
  /\ env_h3 UAllow true w_edge_ws = EReq (s2b "GET") (s2b "/") (s2b "a") [(s2b "a", s2b " b ")] None
  /\ NgxH2.rfc_rejects w_edge_ws = true
  /\ H3Msg.h3_accept H3Msg.p_h3 w_edge_ws [] [] = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** A regular field whose name has a byte nghttp2 does not allow (but no
    upper case) is dropped, the request goes on (HTTP/2); QUICHE refuses
    (HTTP/3). *)
Definition w_bad_name : list field := req_fields [(s2b "a@b", s2b "1")].

Theorem env_drops_bad_name :
  env_h2 UAllow false w_bad_name = EReq (s2b "GET") (s2b "/") (s2b "a") [] None
  /\ env_h3 UAllow true w_bad_name = ERefused.
Proof. split; vm_compute; reflexivity. Qed.

(** A value with a CTL: dropped by nghttp2 (HTTP/2), refused by QUICHE (HTTP/3). *)
Definition w_ctl : list field := req_fields [(s2b "a", [x62; x01])].

Theorem env_ctl_value :
  env_h2 UAllow false w_ctl = EReq (s2b "GET") (s2b "/") (s2b "a") [] None
  /\ env_h3 UAllow true w_ctl = ERefused.
Proof. split; vm_compute; reflexivity. Qed.

(** With [:authority], a differing Host is discarded (HTTP/2); QUICHE
    refuses it (HTTP/3). *)
Definition w_host_differs : list field := req_fields [(s_host, s2b "b")].

Theorem env_host_differs :
  env_h2 UAllow false w_host_differs = EReq (s2b "GET") (s2b "/") (s2b "a") [] None
  /\ env_h3 UAllow true w_host_differs = ERefused.
Proof. split; vm_compute; reflexivity. Qed.

(** HTTP/3, the same Host as [:authority]: both are filed under
    [:authority] (appended with ","), so the Host Envoy writes upstream
    is "a,a" -- by RFC 3986 a valid reg-name, of another host than "a".
    Every RFC 9114 receiver reads the authority "a".  Read from source,
    not measured. *)
Theorem env3_host_coalesced :
  env_h3 UAllow true (req_fields [(s_host, s2b "a")]) = EReq (s2b "GET") (s2b "/") (s2b "a,a") [] None
  /\ H3Msg.h3_accept H3Msg.p_h3 (req_fields [(s_host, s2b "a")]) [] [] <> None.
Proof. split; vm_compute; [reflexivity|discriminate]. Qed.

(** Without [:authority], Host is the authority. *)
Definition w_host_only : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https"); (pname PkPath, s2b "/"); (s_host, s2b "a")].

Theorem env_host_as_authority :
  env_h2 UAllow false w_host_only = EReq (s2b "GET") (s2b "/") (s2b "a") [] None
  /\ env_h3 UAllow true w_host_only = EReq (s2b "GET") (s2b "/") (s2b "a") [] None.
Proof. split; vm_compute; reflexivity. Qed.

(** OPTIONS "*": the codecs accept it, the connection manager answers 404
    (a path that does not start with "/").  Every RFC receiver accepts. *)
Definition w_asterisk : list field :=
  [(pname PkMethod, s_options); (pname PkScheme, s2b "https");
   (pname PkAuthority, s2b "a"); (pname PkPath, s_star)].

Theorem env_lim_asterisk :
  env_h2 UAllow false w_asterisk = ERefused /\ env_h3 UAllow true w_asterisk = ERefused
  /\ NgxH2.rfc_accepts w_asterisk = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** A path byte above 0x7F: nghttp2 passes it (HTTP/2), QUICHE's value
    check refuses it with Envoy's default (HTTP/3). *)
Definition w_path_high : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https");
   (pname PkAuthority, s2b "a"); (pname PkPath, [x2f; Byte.x80])].

Theorem env_path_high :
  env_h2 UAllow false w_path_high = EReq (s2b "GET") [x2f; Byte.x80] (s2b "a") [] None
  /\ env_h3 UAllow true w_path_high = ERefused.
Proof. split; vm_compute; reflexivity. Qed.

(** Connection-specific fields and TE other than "trailers": refused. *)
Theorem env_refuses_conn_specific :
  forallb (fun n => match env_h2 UAllow false (req_fields [(s2b n, s2b "x")]) with ERefused => true | _ => false end
                    && match env_h3 UAllow true (req_fields [(s2b n, s2b "x")]) with ERefused => true | _ => false end)
          ["connection"; "proxy-connection"; "keep-alive"; "upgrade"; "transfer-encoding"; "te"] = true.
Proof. vm_compute; reflexivity. Qed.

(** Content-Length: one decimal; a second one is refused even when equal. *)
Theorem env_cl :
  env_h2 UAllow true (req_fields [(s_content_length, s2b "3")])
    = EReq (s2b "GET") (s2b "/") (s2b "a") [(s_content_length, s2b "3")] (Some 3)
  /\ env_h2 UAllow true (req_fields [(s_content_length, s2b "3"); (s_content_length, s2b "3")]) = ERefused
  /\ env_h3 UAllow false (req_fields [(s_content_length, s2b "3"); (s_content_length, s2b "3")]) = ERefused
  /\ env_h2 UAllow true (req_fields [(s_content_length, s2b "3,3")]) = ERefused
  /\ env_h2 UAllow false (req_fields [(s_content_length, s2b "3")]) = ERefused.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** CONNECT is a tunnel. *)
Theorem env_connect :
  env_h2 UAllow false [(pname PkMethod, s_connect); (pname PkAuthority, s2b "a:443")] = ETunnel
  /\ env_h3 UAllow false [(pname PkMethod, s_connect); (pname PkAuthority, s2b "a:443")] = ETunnel.
Proof. split; vm_compute; reflexivity. Qed.

(** Underscores: allowed by default, dropped or refused by configuration. *)
Definition w_uscore : list field := req_fields [(s2b "a_b", s2b "1")].

Theorem env_uscore :
  env_h2 UAllow false w_uscore = EReq (s2b "GET") (s2b "/") (s2b "a") [(s2b "a_b", s2b "1")] None
  /\ env_h2 UDrop false w_uscore = EReq (s2b "GET") (s2b "/") (s2b "a") [] None
  /\ env_h2 UReject false w_uscore = ERefused
  /\ env_h3 UDrop true w_uscore = EReq (s2b "GET") (s2b "/") (s2b "a") [] None.
Proof. repeat split; vm_compute; reflexivity. Qed.
