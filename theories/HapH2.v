(** * HAProxy 3.5.0's HTTP/2 and HTTP/3 receivers: the request header section

    Source: haproxy v3.5.0 (commit cf7df90c), the same tag as the HTTP/1.1
    models of [HapReq] and [HapFwd]:

    - HTTP/2: [h2_make_htx_request] and [h2_prepare_htx_reqline]
      (src/h2.c), called from [h2c_dec_hdrs] (src/mux_h2.c);
    - HTTP/3: [h3_req_headers_to_htx], [_h3_handle_phdr], [_h3_handle_hdr],
      [h3_set_authority], [h3_check_body_size] (src/h3.c);
    - shared: [http_header_has_forbidden_char], [http_path_has_forbidden_char],
      [http_authority_has_forbidden_char], [http_method_has_forbidden_char]
      (include/haproxy/http.h), [http_parse_cont_len_header] ([HapHeaders.cl_parse],
      [HapTrusted.cl_parse_t]), [http_cookie_merge] (src/http_htx.c),
      [http_scheme_based_normalize] (src/http_htx.c, HTTP/2 only), and on the
      way out [h1_get_uri] (include/haproxy/h1_htx.h).

    A request becomes an HTX message: a start line (method, URI, flags) and
    a list of header blocks.  The HTTP/1.1 side writes it with
    [h1_format_htx_reqline] (method, [h1_get_uri], "HTTP/1.1") and the
    header blocks in order; that writer is [Pair.hap_fwd_req], used by
    [HapEnvH2Pair].  So the reader here returns the method, the target the
    HTTP/1.1 side writes, the header blocks, and the Content-Length.

    ** The hardening profile

    HAProxy 3.5.0 has "http-hardening" profiles.  A listener without one
    uses "auto": the implicit "untrusted" profile for a non-local client,
    "trusted" (nothing) otherwise ([mux_h2.c] [h2_init], [h3.c] [h3_init]).
    [hhard] lists the rules the two readers consult; [hd_untrusted] and
    [hd_trusted] are the two implicit profiles (HTTP_HRD_UNTRUSTED_DEFAULT,
    HTTP_HRD_TRUSTED_DEFAULT in include/haproxy/http-t.h).  Every theorem
    of [HapEnvH2Pair] holds for every [hhard].

    ** What differs from RFC 9113 / 9114 (witnesses below)

    - Field values are trimmed of leading and trailing whitespace instead
      of being refused ([hap_dev_edge_ws]); the "cookie" crumbs are merged
      with "; " and are *not* trimmed ([hap_cookie_untrimmed]).
    - With [:authority], every Host field is dropped silently (HTTP/2;
      the RFC requires them to agree, [hap_h2_drops_host]); without it,
      a second Host is dropped silently ([hap_h2_second_host]).
    - The target written upstream: with [:authority] and an http(s)
      scheme, the path; [:path] "*" on a method other than OPTIONS becomes
      "/" ([hap_star_to_slash]); with no [:authority], [:path] verbatim,
      "*" included ([hap_get_star]); with another scheme, the absolute URI
      ([hap_other_scheme]).
    - A field whose name has '_' is deleted under "untrusted"
      ([hap_uscore_deleted]); the deletion happens before the
      "pseudo-header after a regular field" check, so a pseudo-header
      after only deleted fields is accepted ([hap_pseudo_after_deleted]).
    - HTTP/3: a method that merely *starts* with "CONNECT" is refused
      ([hap3_connect_prefix]); [:authority] or Host is required
      ([hap3_needs_authority]), the HTTP/2 reader does not require either
      ([hap_h2_no_authority]).

    Extended CONNECT (RFC 8441) and CONNECT are tunnels ([HTunnel]); the
    pair theorems leave them out, as the nginx ones do (nginx refuses
    CONNECT).  The ":protocol" pseudo-header is honoured on HTTP/2 only
    for CONNECT, as in the source. *)

From Stdlib Require Import List Bool Arith NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Downgrade H2Msg.
From FvHttp Require HapReqLine HapHeaders HapTrusted HapReq NgxH2 H3Msg.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.

(** ** Hardening rules *)
Record hhard := mkHard {
  hd_rej_lcase_meth : bool;    (** HTTP_HRD_REJ_LCASE_METHOD *)
  hd_rej_uscore : bool;        (** HTTP_HRD_REJ_USCORE_HDR_NAM *)
  hd_del_uscore : bool;        (** HTTP_HRD_DEL_USCORE_HDR_NAM *)
  hd_del_unreg : bool;         (** HTTP_HRD_DEL_UNREG_HDR *)
  hd_rej_ctl : bool;           (** HTTP_HRD_REJ_CTL_IN_HDR *)
  hd_rej_adv_meth : bool;      (** HTTP_HRD_REJ_ADV_METH *)
  hd_rej_unexp_pld : bool;     (** HTTP_HRD_REJ_UNEXP_REQ_PLD *)
  hd_rej_unexp_upg : bool;     (** HTTP_HRD_REJ_UNEXP_REQ_UPG *)
  hd_rej_dup_host : bool;      (** HTTP_HRD_REJ_DUP_HOST_HDR *)
  hd_strict_cl : bool;         (** HTTP_HRD_REJ_CL_LEAD_ZERO and HTTP_HRD_REJ_CL_DUP *)
}.

Definition hd_untrusted : hhard := mkHard true false true false true false false false false true.
Definition hd_trusted : hhard := mkHard false false false false false false false false false false.

(** ** Byte classes *)
Definition rng := HapReqLine.rng.
Definition is_ctl (b : byte) : bool := (bnat b <? 32) || Nat.eqb (bnat b) 127.
Definition is_upper_b (b : byte) : bool := rng 65 90 b.
Definition is_uscore (b : byte) : bool := byte_eqb b x5f.

(** [http_header_has_forbidden_char]: NUL, CR, LF always; under
    REJ_CTL_IN_HDR also every other CTL but HTAB, and DEL. *)
Definition hap_value_ok (hd : hhard) (v : bytes) : bool :=
  forallb (fun b => negb (byte_eqb b x00 || byte_eqb b CR || byte_eqb b LF)
                    && (negb (hd_rej_ctl hd) || negb (is_ctl b) || byte_eqb b HTAB)) v.

(** [http_path_has_forbidden_char] from the first byte in 0x00-0x23:
    a CTL below 0x20, SP, or '#'. *)
Definition hap_path_chars_ok (v : bytes) : bool :=
  forallb (fun b => negb ((bnat b <? 32) || byte_eqb b SP || byte_eqb b x23)) v.

(** [http_authority_has_forbidden_char]: 0x21-0x7E only, none of
    , # / % ? @ \ ; '[' only first, ']' only last or before ':', paired. *)
Fixpoint auth_scan (first : bool) (br : bool) (v : bytes) : bool :=
  match v with
  | [] => negb br
  | c :: r =>
      if negb (rng 33 126 c) || byte_eqb c x2c || byte_eqb c x23 || byte_eqb c x2f
         || byte_eqb c x25 || byte_eqb c x3f || byte_eqb c x40 || byte_eqb c x5c then false
      else if byte_eqb c x5b then (if first then auth_scan false (negb br) r else false)
      else if byte_eqb c x5d then
        (match r with
         | [] => auth_scan false (negb br) r
         | d :: _ => if byte_eqb d COLON then auth_scan false (negb br) r else false
         end)
      else auth_scan false br r
  end.

Definition hap_auth_ok (v : bytes) : bool := auth_scan true false v.

(** [http_method_has_forbidden_char] (with the empty check of the
    callers): a non-empty token, no lower case under REJ_LCASE_METHOD. *)
Definition hap_method_ok (hd : hhard) (m : bytes) : bool :=
  negb (Nat.eqb (length m) 0) &&
  forallb (fun b => HapReqLine.hap_tok b && (negb (hd_rej_lcase_meth hd) || negb (HapReqLine.hap_lower b))) m.

(** [http_validate_scheme] *)
Definition hap_scheme_ok (s : bytes) : bool :=
  match s with
  | [] => false
  | b :: r => H2Msg.is_alpha b && forallb (fun c => H2Msg.is_alpha c || H2Msg.is_digit c
                || byte_eqb c x2b || byte_eqb c x2d || byte_eqb c x2e) r
  end.

(** The name check of the two loops: no upper case, a token byte, and no
    '_' under REJ_USCORE_HDR_NAM. *)
Definition hap_name_bytes_ok (hd : hhard) (n : bytes) : bool :=
  forallb (fun c => negb (is_upper_b c) && HapReqLine.hap_tok c
                    && (negb (hd_rej_uscore hd) || negb (is_uscore c))) n.

(** The deletions, both checked by name only: '_' under
    DEL_USCORE_HDR_NAM, "x-"/"X-" under DEL_UNREG_HDR. *)
Definition hap_deleted (hd : hhard) (n : bytes) : bool :=
  (hd_del_uscore hd && existsb is_uscore n)
  || (hd_del_unreg hd && match n with
                         | c :: d :: _ :: _ => byte_eqb d x2d && (byte_eqb c x78 || byte_eqb c x58)
                         | _ => false
                         end).

Definition hap_cl (hd : hhard) (prev : option N) (v : bytes) : option (N * bytes * bool) :=
  if hd_strict_cl hd then HapHeaders.cl_parse prev v else HapTrusted.cl_parse_t prev v.

Definition s_host : bytes := s2b "host".
Definition s_cookie : bytes := s2b "cookie".
Definition s_content_length : bytes := s2b "content-length".
Definition s_te : bytes := s2b "te".
Definition s_trailers : bytes := s2b "trailers".
Definition s_star : bytes := s2b "*".
Definition s_slash : bytes := s2b "/".
Definition s_get : bytes := s2b "GET".
Definition s_options : bytes := s2b "OPTIONS".
Definition s_connect : bytes := s2b "CONNECT".
Definition s_http : bytes := s2b "http".
Definition s_https : bytes := s2b "https".
Definition s_sep : bytes := s2b "://".
Definition s_patch : bytes := s2b "PATCH".
Definition s_query : bytes := s2b "QUERY".

(** The fields HTTP/2 and HTTP/3 refuse by name. *)
Definition hap_forbidden_name (n : bytes) : bool :=
  existsb (bytes_eqb n) (map s2b ["connection"; "proxy-connection"; "keep-alive"; "upgrade"; "transfer-encoding"]).

(** [http_cookie_merge]: the crumbs, in order, joined by "; ". *)
Fixpoint join_cookies (cs : list bytes) : bytes :=
  match cs with
  | [] => []
  | [c] => c
  | c :: cs' => c ++ [x3b; SP] ++ join_cookies cs'
  end.

Definition cookie_fields (cs : list bytes) : list field :=
  match cs with [] => [] | _ => [(s_cookie, join_cookies cs)] end.

(** The methods [HTTP_HRD_REJ_ADV_METH] and [HTTP_HRD_REJ_UNEXP_REQ_PLD]
    look at, through [find_http_meth]. *)
Definition hap_adv_bad (ext : bool) (m : bytes) : bool :=
  match HapReq.find_meth m with
  | HapReq.MConnect => negb ext
  | HapReq.MTrace => true
  | HapReq.MOther => negb (bytes_eqb m s_patch || bytes_eqb m s_query)
  | _ => false
  end.

Definition hap_no_payload_meth (m : bytes) : bool :=
  match HapReq.find_meth m with
  | HapReq.MGet | HapReq.MHead | HapReq.MDelete | HapReq.MOptions | HapReq.MConnect | HapReq.MTrace => true
  | _ => false
  end.

(** What the HTTP/1.1 side writes as the target ([h1_get_uri]) for a
    start line whose URI is [uri]: for a "normalized" URI (http or https
    scheme with an authority) the path, or "*" for OPTIONS and "/"
    otherwise when there is none. *)
Definition is_http_scheme (s : bytes) : bool :=
  bytes_eqb (lower s) s_http || bytes_eqb (lower s) s_https.

(** ** The result *)
Inductive hres :=
| HRefused
| HTunnel                                 (** CONNECT, extended CONNECT *)
| HReq (m t : bytes) (fs : list field) (cl : option N).

(** ** HTTP/2: [h2_make_htx_request] *)

Record hps := mkHps {
  hp_meth : option bytes; hp_schm : option bytes; hp_auth : option bytes;
  hp_path : option bytes; hp_stat : bool; hp_prot : option bytes }.

Definition hps0 := mkHps None None None None false None.

(** [h2_str_to_phdr]: [None] for a regular name, [Some None] for an
    unknown pseudo-header, [Some (Some k)] for k in 1..6. *)
Inductive hph := HpMeth | HpSchm | HpAuth | HpPath | HpStat | HpProt.

Definition hph_of (n : bytes) : option (option hph) :=
  match n with
  | b :: _ =>
      if byte_eqb b COLON then
        Some (if bytes_eqb n (s2b ":path") then Some HpPath
              else if bytes_eqb n (s2b ":method") then Some HpMeth
              else if bytes_eqb n (s2b ":scheme") then Some HpSchm
              else if bytes_eqb n (s2b ":status") then Some HpStat
              else if bytes_eqb n (s2b ":authority") then Some HpAuth
              else if bytes_eqb n (s2b ":protocol") then Some HpProt
              else None)
      else None
  | [] => None
  end.

Definition hps_set (k : hph) (v : bytes) (p : hps) : option hps :=
  match k with
  | HpMeth => match hp_meth p with None => Some (mkHps (Some v) (hp_schm p) (hp_auth p) (hp_path p) (hp_stat p) (hp_prot p)) | Some _ => None end
  | HpSchm => match hp_schm p with None => Some (mkHps (hp_meth p) (Some v) (hp_auth p) (hp_path p) (hp_stat p) (hp_prot p)) | Some _ => None end
  | HpAuth => match hp_auth p with None => Some (mkHps (hp_meth p) (hp_schm p) (Some v) (hp_path p) (hp_stat p) (hp_prot p)) | Some _ => None end
  | HpPath => match hp_path p with None => Some (mkHps (hp_meth p) (hp_schm p) (hp_auth p) (Some v) (hp_stat p) (hp_prot p)) | Some _ => None end
  | HpStat => if hp_stat p then None else Some (mkHps (hp_meth p) (hp_schm p) (hp_auth p) (hp_path p) true (hp_prot p))
  | HpProt => match hp_prot p with None => Some (mkHps (hp_meth p) (hp_schm p) (hp_auth p) (hp_path p) (hp_stat p) (Some v)) | Some _ => None end
  end.

(** [h2_prepare_htx_reqline], then the scheme-based normalization and
    [h1_get_uri].  [body]: the HEADERS frame did not end the stream
    (H2_MSGF_BODY).  Extended CONNECT is on (H2_MSGF_EXT_CONN_OK, the
    default for a front connection).  [None]: refused; [Some None]: a
    tunnel; [Some (Some (m, t))]: method and the target written upstream. *)

(** [http_get_host_port] / [http_is_default_port] for a known scheme: the
    host without a trailing ":" + digits that are empty or the default
    port of [s]. *)
Definition strip_default_port (s a : bytes) : bytes :=
  let r := rev a in
  let (ds, rest) := span H2Msg.is_digit r in
  match rest with
  | c :: rest' =>
      if byte_eqb c COLON then
        let port := rev ds in
        if Nat.eqb (length port) 0
           || (bytes_eqb port (s2b "443") && bytes_eqb (lower s) s_https)
           || (bytes_eqb port (s2b "80") && bytes_eqb (lower s) s_http)
        then rev rest' else a
      else a
  | [] => a
  end.

Definition h2_reqline (hd : hhard) (body : bool) (p : hps) : option (option (bytes * bytes)) :=
  let m0 := hp_meth p in
  let is_conn := match m0 with Some m => bytes_eqb m s_connect | None => false end in
  (* the CONNECT branches *)
  let shape : option (bool * bytes) :=      (* (extended?, method of the start line) *)
    if is_conn then
      match hp_prot p with
      | Some _ =>
          match hp_schm p, hp_path p, hp_auth p with
          | Some _, Some _, Some _ => Some (true, s_get)
          | _, _, _ => None
          end
      | None =>
          match hp_schm p, hp_path p, hp_auth p with
          | None, None, Some _ => match m0 with Some m => Some (false, m) | None => None end
          | _, _, _ => None
          end
      end
    else
      match m0, hp_schm p, hp_path p, hp_prot p with
      | Some m, Some _, Some _, None => Some (false, m)
      | _, _, _, _ => None
      end in
  match shape with
  | None => None
  | Some (ext, msl) =>
      let scheme_ok := match hp_schm p with
                       | Some s => is_http_scheme s || hap_scheme_ok s
                       | None => true end in
      let path_ok := match hp_path p with
                     | Some [] => false
                     | Some ((b :: _) as v) => byte_eqb b x2f || bytes_eqb v s_star
                     | None => true end in
      let auth_ok := match hp_auth p with Some a => hap_auth_ok a | None => true end in
      (* the start-line URI *)
      let uri := match hp_schm p, hp_auth p with
                 | None, Some a => a
                 | Some s, Some a =>
                     s ++ s_sep ++ a ++ (match hp_path p with
                                         | Some v => if bytes_eqb v s_star then [] else v
                                         | None => [] end)
                 | _, _ => match hp_path p with Some v => v | None => [] end
                 end in
      let uri_ok := negb (Nat.eqb (length uri) 0)
                    && forallb (fun c => negb (HapReqLine.hap_lws c || is_ctl c)) uri in
      let pld := body && negb is_conn in
      if scheme_ok && path_ok && auth_ok && hap_method_ok hd msl && uri_ok
         && negb (hd_rej_adv_meth hd && hap_adv_bad ext msl)
         && negb (hd_rej_unexp_pld hd && pld && hap_no_payload_meth msl)
      then
        if is_conn then Some None
        else
          (* [http_scheme_based_normalize] and [h1_get_uri] *)
          match hp_schm p, hp_auth p with
          | Some s, Some a =>
              let pth := match hp_path p with
                         | Some v => if bytes_eqb v s_star then [] else v
                         | None => [] end in
              if is_http_scheme s then
                Some (Some (msl, match pth with
                                 | [] => if bytes_eqb msl s_options then s_star else s_slash
                                 | _ => pth end))
              else
                Some (Some (msl, s ++ s_sep ++ strip_default_port s a
                                   ++ (match pth with
                                       | [] => if bytes_eqb msl s_options then [] else s_slash
                                       | _ => pth end)))
          | _, _ => Some (Some (msl, uri))
          end
      else None
  end.

(** The per-field state. *)
Record h2st := mkH2St {
  st_ps : hps;
  st_none : bool;            (** H2_PHDR_FND_NONE: a regular field was added *)
  st_host : bool;            (** H2_PHDR_FND_HOST *)
  st_hcnt : nat;
  st_cl : option N;
  st_ck : list bytes;        (** cookie crumbs, in order *)
  st_out : list field;       (** header blocks, in order *)
}.

Definition h2st0 := mkH2St hps0 false false 0 None [] [].

(** [None]: refused.  A field: the name and value checks, the
    pseudo-header insertion, the deletions, the Host emission before the
    first regular field, then Host, Content-Length, the forbidden names,
    TE, Cookie, and the trimmed value. *)
Definition h2_field (hd : hhard) (f : field) (st : h2st) : option h2st :=
  let (n, v) := f in
  if Nat.eqb (length n) 0 then None else          (** refused by the HPACK decoder *)
  let ph := hph_of n in
  let name_body := match ph with Some _ => tl n | None => n end in
  if negb (hap_name_bytes_ok hd name_body) then None else
  let vok := match ph with
             | Some (Some HpPath) => hap_path_chars_ok v
             | _ => hap_value_ok hd v
             end in
  if negb vok then None else
  match ph with
  | Some None => None
  | Some (Some k) =>
      if st_none st then None
      else match hps_set k v (st_ps st) with
           | Some ps' => Some (mkH2St ps' (st_none st) (st_host st) (st_hcnt st) (st_cl st) (st_ck st) (st_out st))
           | None => None
           end
  | None =>
      if hap_deleted hd n then Some st else
      (* first regular field: the Host from :authority goes first *)
      let st1 :=
        if st_none st then st
        else match hp_auth (st_ps st) with
             | Some a => mkH2St (st_ps st) true true (st_hcnt st) (st_cl st) (st_ck st) (st_out st ++ [(s_host, a)])
             | None => mkH2St (st_ps st) true (st_host st) (st_hcnt st) (st_cl st) (st_ck st) (st_out st)
             end in
      let add (st' : h2st) (v' : bytes) :=
        Some (mkH2St (st_ps st') (st_none st') (st_host st') (st_hcnt st') (st_cl st') (st_ck st')
                     (st_out st' ++ [(n, trim v')])) in
      if bytes_eqb n s_host then
        let st2 := mkH2St (st_ps st1) (st_none st1) (st_host st1) (S (st_hcnt st1)) (st_cl st1) (st_ck st1) (st_out st1) in
        if st_host st2 then
          (if (1 <? st_hcnt st2) && hd_rej_dup_host hd then None else Some st2)
        else if hap_auth_ok v then
          add (mkH2St (st_ps st2) (st_none st2) true (st_hcnt st2) (st_cl st2) (st_ck st2) (st_out st2)) v
        else None
      else if bytes_eqb n s_content_length then
        match hap_cl hd (st_cl st1) v with
        | None => None
        | Some (cl, w, first) =>
            let st2 := mkH2St (st_ps st1) (st_none st1) (st_host st1) (st_hcnt st1) (Some cl) (st_ck st1) (st_out st1) in
            if first then add st2 w else Some st2
        end
      else if hap_forbidden_name n then None
      else if bytes_eqb n s_te && negb (bytes_eqb v s_trailers) then None
      else if bytes_eqb n s_cookie then
        Some (mkH2St (st_ps st1) (st_none st1) (st_host st1) (st_hcnt st1) (st_cl st1) (st_ck st1 ++ [v]) (st_out st1))
      else add st1 v
  end.

Fixpoint h2_fields (hd : hhard) (fs : list field) (st : h2st) : option h2st :=
  match fs with
  | [] => Some st
  | f :: fs' => match h2_field hd f st with Some st' => h2_fields hd fs' st' | None => None end
  end.

(** The whole section.  [body]: the stream is still open after the
    HEADERS frame.  A Content-Length above 0 on a stream that ended with
    the HEADERS frame is refused ([h2c_dec_hdrs]). *)
Definition hap_h2 (hd : hhard) (body : bool) (fs : list field) : hres :=
  match h2_fields hd fs h2st0 with
  | None => HRefused
  | Some st =>
      let ps := st_ps st in
      if hp_stat ps then HRefused else
      match h2_reqline hd body ps with
      | None => HRefused
      | Some None => HTunnel
      | Some (Some (m, t)) =>
          let host_tail :=
            match hp_auth ps with
            | Some a => if st_host st then [] else [(s_host, a)]
            | None => [] end in
          let out0 := st_out st ++ host_tail ++ cookie_fields (st_ck st) in
          (* scheme-based normalization rewrites the Host values from :authority *)
          let out := match hp_schm ps, hp_auth ps with
                     | Some s, Some a =>
                         map (fun f => if bytes_eqb (fst f) s_host then (s_host, strip_default_port s a) else f) out0
                     | _, _ => out0 end in
          match st_cl st with
          | Some n => if negb body && negb (N.eqb n 0) then HRefused else HReq m t out (Some n)
          | None => HReq m t out None
          end
      end
  end.

(** ** HTTP/3: [h3_req_headers_to_htx] *)

Record h3ps := mkH3Ps { h3_meth : option bytes; h3_path : option bytes; h3_schm : option bytes; h3_auth : option bytes }.

Fixpoint h3_pseudos (hd : hhard) (p : h3ps) (fs : list field) : option (h3ps * list field) :=
  match fs with
  | (n, v) :: fs' =>
      match n with
      | b :: _ =>
          if negb (byte_eqb b COLON) then Some (p, fs) else
          if negb (hap_value_ok hd v) then None
          else if bytes_eqb n (s2b ":method") then
            match h3_meth p with
            | Some _ => None
            | None => if hap_method_ok hd v then h3_pseudos hd (mkH3Ps (Some v) (h3_path p) (h3_schm p) (h3_auth p)) fs' else None
            end
          else if bytes_eqb n (s2b ":path") then
            match h3_path p with
            | Some _ => None
            | None => if hap_path_chars_ok v then h3_pseudos hd (mkH3Ps (h3_meth p) (Some v) (h3_schm p) (h3_auth p)) fs' else None
            end
          else if bytes_eqb n (s2b ":scheme") then
            match h3_schm p with
            | Some _ => None
            | None => if is_http_scheme v || hap_scheme_ok v then h3_pseudos hd (mkH3Ps (h3_meth p) (h3_path p) (Some v) (h3_auth p)) fs' else None
            end
          else if bytes_eqb n (s2b ":authority") then
            match h3_auth p with
            | Some _ => None
            | None => if Nat.eqb (length v) 0 then None else h3_pseudos hd (mkH3Ps (h3_meth p) (h3_path p) (h3_schm p) (Some v)) fs'
            end
          else None
      | [] => Some (p, fs)
      end
  | [] => Some (p, [])
  end.

(** The regular fields: the authority so far, the Host count, the
    Content-Length, the crumbs, the header blocks. *)
Record h3st := mkH3St { s3_auth : option bytes; s3_hcnt : nat; s3_cl : option N; s3_ck : list bytes; s3_out : list field }.

Definition h3_field (hd : hhard) (fin : bool) (f : field) (st : h3st) : option h3st :=
  let (n, v) := f in
  if Nat.eqb (length n) 0 then None else
  if match n with b :: _ => byte_eqb b COLON | [] => false end then None else
  if negb (hap_name_bytes_ok hd n) then None else
  if negb (hap_value_ok hd v) then None else
  if hap_deleted hd n then Some st else
  let add (st' : h3st) := Some (mkH3St (s3_auth st') (s3_hcnt st') (s3_cl st') (s3_ck st') (s3_out st' ++ [(n, trim v)])) in
  if bytes_eqb n s_host then
    let hc := S (s3_hcnt st) in
    if negb (hap_auth_ok v) then None else
    match s3_auth st with
    | Some a =>
        if negb (bytes_eqb a v) then None
        else if (1 <? hc) && hd_rej_dup_host hd then None
        else Some (mkH3St (s3_auth st) hc (s3_cl st) (s3_ck st) (s3_out st))
    | None =>
        if Nat.eqb (length v) 0 then None
        else add (mkH3St (Some v) hc (s3_cl st) (s3_ck st) (s3_out st))
    end
  else if bytes_eqb n s_cookie then
    Some (mkH3St (s3_auth st) (s3_hcnt st) (s3_cl st) (s3_ck st ++ [v]) (s3_out st))
  else if bytes_eqb n s_content_length then
    match hap_cl hd (s3_cl st) v with
    | None => None
    | Some (cl, w, first) =>
        if negb first then Some st
        else if fin && negb (N.eqb cl 0) then None     (** [h3_check_body_size] *)
        else Some (mkH3St (s3_auth st) (s3_hcnt st) (Some cl) (s3_ck st) (s3_out st ++ [(n, trim w)]))
    end
  else if hap_forbidden_name n then None
  else if bytes_eqb n s_te && negb (bytes_eqb v s_trailers) then None
  else add st.

Fixpoint h3_fields (hd : hhard) (fin : bool) (fs : list field) (st : h3st) : option h3st :=
  match fs with
  | [] => Some st
  | f :: fs' => match h3_field hd fin f st with Some st' => h3_fields hd fin fs' st' | None => None end
  end.

(** [istmatch(meth, "CONNECT")]: a prefix test. *)
Definition starts_with (p u : bytes) : bool := bytes_eqb (firstn (length p) u) p.

(** [fin]: the HEADERS frame is the last data of the stream. *)
Definition hap_h3 (hd : hhard) (fin : bool) (fs : list field) : hres :=
  match h3_pseudos hd (mkH3Ps None None None None) fs with
  | None => HRefused
  | Some (p, regular) =>
      match h3_meth p, h3_schm p, h3_path p with
      | Some m, Some s, Some pth =>
          if starts_with s_connect m then HRefused else
          let path_ok := match pth with
                         | [] => false
                         | b :: _ => byte_eqb b x2f || bytes_eqb pth s_star end in
          let auth_ok := match h3_auth p with Some a => hap_auth_ok a | None => true end in
          let uri := match h3_auth p with
                     | Some a => s ++ s_sep ++ a ++ (if bytes_eqb pth s_star then [] else pth)
                     | None => pth end in
          let uri_ok := forallb (fun c => negb (HapReqLine.hap_lws c || is_ctl c)) uri in
          if path_ok && auth_ok && uri_ok
             && negb (hd_rej_adv_meth hd && hap_adv_bad false m)
             && negb (hd_rej_unexp_pld hd && negb fin && hap_no_payload_meth m) then
            let st0 := mkH3St (h3_auth p) 0 None []
                         (match h3_auth p with Some a => [(s_host, a)] | None => [] end) in
            match h3_fields hd fin regular st0 with
            | None => HRefused
            | Some st =>
                match s3_auth st with
                | None => HRefused
                | Some _ =>
                    let t := match h3_auth p with
                             | Some _ =>
                                 let pth' := if bytes_eqb pth s_star then [] else pth in
                                 if is_http_scheme s then
                                   (match pth' with [] => if bytes_eqb m s_options then s_star else s_slash | _ => pth' end)
                                 else uri
                             | None => pth end in
                    HReq m t (s3_out st ++ cookie_fields (s3_ck st)) (s3_cl st)
                end
            end
          else HRefused
      | _, _, _ => HRefused
      end
  end.

(** ** Witnesses *)

Definition req_fields (extra : list field) : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https");
   (pname PkAuthority, s2b "a"); (pname PkPath, s2b "/")] ++ extra.

Definition rfc_rejects (fs : list field) : bool := NgxH2.rfc_rejects fs.
Definition rfc_accepts (fs : list field) : bool := NgxH2.rfc_accepts fs.

(** Leading whitespace in a value: every RFC 9113 receiver refuses
    (§8.2.1), HAProxy trims and accepts, under both profiles. *)
Definition w_edge_ws : list field := req_fields [(s2b "a", s2b " b ")].

Theorem hap_dev_edge_ws :
  hap_h2 hd_untrusted false w_edge_ws = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a"); (s2b "a", s2b "b")] None
  /\ hap_h2 hd_trusted false w_edge_ws = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a"); (s2b "a", s2b "b")] None
  /\ hap_h3 hd_untrusted true w_edge_ws = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a"); (s2b "a", s2b "b")] None
  /\ rfc_rejects w_edge_ws = true
  /\ H3Msg.h3_accept H3Msg.p_h3 w_edge_ws [] [] = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The crumbs of "cookie" are not trimmed: the merged value keeps the
    edge whitespace, and the HTTP/1.1 side writes it as it is. *)
Definition w_cookie : list field := req_fields [(s_cookie, s2b " a=1"); (s_cookie, s2b "b=2")].

Theorem hap_cookie_untrimmed :
  hap_h2 hd_untrusted false w_cookie = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a"); (s_cookie, s2b " a=1; b=2")] None
  /\ hap_h3 hd_untrusted true w_cookie = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a"); (s_cookie, s2b " a=1; b=2")] None.
Proof. split; vm_compute; reflexivity. Qed.

(** With [:authority], a Host that differs is dropped (HTTP/2); RFC 9113
    §8.3.1 lets a receiver refuse it, and HTTP/3 refuses. *)
Definition w_host_differs : list field := req_fields [(s_host, s2b "b")].

Theorem hap_h2_drops_host :
  hap_h2 hd_untrusted false w_host_differs = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a")] None
  /\ hap_h3 hd_untrusted true w_host_differs = HRefused.
Proof. split; vm_compute; reflexivity. Qed.

(** Without [:authority], a second Host is dropped silently (HTTP/2);
    every RFC receiver refuses two Host fields that differ only if it
    checks, and none of them reads the second one. *)
Definition w_two_hosts : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https"); (pname PkPath, s2b "/");
   (s_host, s2b "a"); (s_host, s2b "b")].

Theorem hap_h2_second_host :
  hap_h2 hd_untrusted false w_two_hosts = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a")] None
  /\ hap_h2 (mkHard true false true false true false false false true true) false w_two_hosts = HRefused.
Proof. split; vm_compute; reflexivity. Qed.

(** No [:authority] and no Host: HTTP/2 accepts, HTTP/3 refuses. *)
Definition w_no_auth : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https"); (pname PkPath, s2b "/")].

Theorem hap_h2_no_authority :
  hap_h2 hd_untrusted false w_no_auth = HReq (s2b "GET") (s2b "/") [] None.
Proof. vm_compute; reflexivity. Qed.

Theorem hap3_needs_authority : hap_h3 hd_untrusted true w_no_auth = HRefused.
Proof. vm_compute; reflexivity. Qed.

(** [:path] "*" with GET and an authority: HAProxy writes "/" upstream. *)
Definition w_star : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https");
   (pname PkAuthority, s2b "a"); (pname PkPath, s2b "*")].

Theorem hap_star_to_slash :
  hap_h2 hd_untrusted false w_star = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a")] None
  /\ hap_h3 hd_untrusted true w_star = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a")] None.
Proof. split; vm_compute; reflexivity. Qed.

(** Without an authority the "*" is written as is: "GET * HTTP/1.1". *)
Definition w_get_star : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https"); (pname PkPath, s2b "*");
   (s_host, s2b "a")].

Theorem hap_get_star :
  hap_h2 hd_untrusted false w_get_star = HReq (s2b "GET") (s2b "*") [(s_host, s2b "a")] None.
Proof. vm_compute; reflexivity. Qed.

(** Another scheme with an authority: the absolute URI is written. *)
Definition w_other_scheme : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "ftp");
   (pname PkAuthority, s2b "a"); (pname PkPath, s2b "/x")].

Theorem hap_other_scheme :
  hap_h2 hd_untrusted false w_other_scheme = HReq (s2b "GET") (s2b "ftp://a/x") [(s_host, s2b "a")] None
  /\ hap_h3 hd_untrusted true w_other_scheme = HReq (s2b "GET") (s2b "ftp://a/x") [(s_host, s2b "a")] None.
Proof. split; vm_compute; reflexivity. Qed.

(** The default port is taken out of the Host from [:authority] (HTTP/2). *)
Definition w_default_port : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https");
   (pname PkAuthority, s2b "a:443"); (pname PkPath, s2b "/")].

Theorem hap_h2_default_port :
  hap_h2 hd_untrusted false w_default_port = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a")] None
  /\ hap_h3 hd_untrusted true w_default_port = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a:443")] None.
Proof. split; vm_compute; reflexivity. Qed.

(** A name with '_': deleted under "untrusted", kept under "trusted". *)
Definition w_uscore : list field := req_fields [(s2b "a_b", s2b "1")].

Theorem hap_uscore_deleted :
  hap_h2 hd_untrusted false w_uscore = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a")] None
  /\ hap_h2 hd_trusted false w_uscore = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a"); (s2b "a_b", s2b "1")] None
  /\ hap_h3 hd_untrusted true w_uscore = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a")] None.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The deletion comes before the pseudo-header order check: a
    pseudo-header after only deleted fields is accepted under
    "untrusted".  RFC 9113 §8.3 makes the request malformed. *)
Definition w_pseudo_after : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https"); (pname PkAuthority, s2b "a");
   (s2b "a_b", s2b "1"); (pname PkPath, s2b "/")].

Theorem hap_pseudo_after_deleted :
  hap_h2 hd_untrusted false w_pseudo_after = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a")] None
  /\ hap_h2 hd_trusted false w_pseudo_after = HRefused
  /\ rfc_rejects w_pseudo_after = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** HTTP/3: "CONNECTX" is refused like CONNECT ([istmatch] is a prefix
    test); HTTP/2 passes it on. *)
Definition w_connectx : list field :=
  [(pname PkMethod, s2b "CONNECTX"); (pname PkScheme, s2b "https");
   (pname PkAuthority, s2b "a"); (pname PkPath, s2b "/")].

Theorem hap3_connect_prefix :
  hap_h3 hd_trusted true w_connectx = HRefused
  /\ hap_h2 hd_trusted false w_connectx = HReq (s2b "CONNECTX") (s2b "/") [(s_host, s2b "a")] None.
Proof. split; vm_compute; reflexivity. Qed.

(** Every field RFC 9113 §8.2.2 calls connection-specific is refused, as
    by every RFC receiver, and TE other than "trailers". *)
Theorem hap_refuses_conn_specific :
  forallb (fun n => match hap_h2 hd_trusted false (req_fields [(s2b n, s2b "x")]) with HRefused => true | _ => false end
                    && match hap_h3 hd_trusted true (req_fields [(s2b n, s2b "x")]) with HRefused => true | _ => false end
                    && rfc_rejects (req_fields [(s2b n, s2b "x")]))
          ["connection"; "proxy-connection"; "keep-alive"; "upgrade"; "transfer-encoding"; "te"] = true.
Proof. vm_compute; reflexivity. Qed.

(** A value with a CTL other than HTAB: refused under "untrusted",
    accepted and passed on under "trusted" (the HTTP/1.1 class of
    [ReqFwdDev] keeps CTL). *)
Definition w_ctl : list field := req_fields [(s2b "a", [x62; x01; x63])].

Theorem hap_ctl_profile :
  hap_h2 hd_untrusted false w_ctl = HRefused
  /\ hap_h2 hd_trusted false w_ctl = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a"); (s2b "a", [x62; x01; x63])] None.
Proof. split; vm_compute; reflexivity. Qed.

(** Content-Length: a list of equal values is one value under "trusted",
    refused under "untrusted"; a positive length on a stream that ended
    with the HEADERS frame is refused. *)
Definition w_cl_list : list field := req_fields [(s_content_length, s2b "3, 3")].

Theorem hap_cl_list :
  hap_h2 hd_trusted true w_cl_list = HReq (s2b "GET") (s2b "/") [(s_host, s2b "a"); (s_content_length, s2b "3")] (Some 3%N)
  /\ hap_h2 hd_untrusted true w_cl_list = HRefused
  /\ hap_h2 hd_trusted false (req_fields [(s_content_length, s2b "3")]) = HRefused
  /\ hap_h3 hd_trusted true (req_fields [(s_content_length, s2b "3")]) = HRefused.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** CONNECT is a tunnel over HTTP/2, refused over HTTP/3. *)
Definition w_connect : list field := [(pname PkMethod, s_connect); (pname PkAuthority, s2b "a:443")].

Theorem hap_connect :
  hap_h2 hd_trusted true w_connect = HTunnel /\ hap_h3 hd_trusted false w_connect = HRefused.
Proof. split; vm_compute; reflexivity. Qed.
