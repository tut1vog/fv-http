(** * nginx's HTTP/2 receiver, against the RFC 9113 model

    Source: nginx master, commit 8da8aff9182886683c47e312b8c90670508cf4a7,
    src/http/v2/ngx_http_v2.c.  nginx is a server here; it no longer
    implements server push (removed in 1.25.1), so the reserved states
    never occur on its streams.

    ** What nginx knows about a stream

    nginx keeps a node per stream it has seen, and drops it some time
    after the stream closes ([ngx_http_v2_get_node_by_id]).  So on
    receiving a frame it sees one of three things, not the seven states
    of RFC 9113 §5.1:

    - no node, or a node without a stream ([NvNone]): an idle stream, or
      a closed one already forgotten or never attached;
    - a stream whose request side has ended ([NvStream true],
      [stream->in_closed]): half-closed (remote);
    - a stream still receiving ([NvStream false]): open.

    [view] is the abstraction from the RFC state; it is a relation for
    "closed", which nginx may or may not still track. *)

From Stdlib Require Import List Bool Arith.
From Stdlib Require String.
From FvHttp Require NgxReq.
From FvHttp Require Import Bytes Spec Downgrade H2Wire H2Frame H2Msg H2State H2Errata.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Inductive nview := NvNone | NvStream (in_closed : bool).

Inductive view : sstate -> nview -> Prop :=
| ViewIdle : view StIdle NvNone
| ViewOpen : view StOpen (NvStream false)
| ViewHCRemote : view StHCRemote (NvStream true)
| ViewClosed : view StClosed NvNone.

(** ** DATA (ngx_http_v2_state_data)

    After the connection-level flow-control check, which is the same for
    every stream:

    - [node == NULL || node->stream == NULL]: "unknown http2 stream",
      [ngx_http_v2_state_skip_padded] -- the frame is dropped;
    - [stream->in_closed]: [ngx_http_v2_terminate_stream] with
      NGX_HTTP_V2_STREAM_CLOSED, i.e. RST_STREAM, a stream error;
    - otherwise the payload is read. *)
Definition ngx_data (v : nview) (f : frame) : step_result :=
  match v with
  | NvNone => StepTo StClosed                         (** dropped *)
  | NvStream true => StepStream STREAM_CLOSED
  | NvStream false => StepTo (if ends_stream f then StHCRemote else StOpen)
  end.

(** nginx's receive function on DATA, as a function of the RFC state. *)
Definition ngx_data_step (st : sstate) (f : frame) : step_result :=
  match st with
  | StOpen => ngx_data (NvStream false) f
  | StHCRemote => ngx_data (NvStream true) f
  | _ => ngx_data NvNone f
  end.

Theorem ngx_data_step_follows_view st v f :
  view st v -> ngx_data_step st f = ngx_data v f.
Proof. intros H. destruct H; reflexivity. Qed.

(** ** The idle-DATA reading

    On an idle stream nginx drops the frame.  That is neither §5.1's
    connection error nor §6.1's stream error. *)
Definition idle_data_frame : frame := mkFrame FT_DATA 0 1 [].

Theorem ngx_idle_data_is_dropped :
  ngx_data_step StIdle idle_data_frame = StepTo StClosed.
Proof. reflexivity. Qed.

Theorem ngx_violates_5_1 : ~ obeys_5_1_pre_open ngx_data_step.
Proof.
  intros H. specialize (H StIdle idle_data_frame eq_refl eq_refl). discriminate H.
Qed.

Theorem ngx_violates_6_1_alone :
  ~ obeys_6_1_under answers_9113 ngx_data_step.
Proof.
  intros H. specialize (H StIdle idle_data_frame ltac:(discriminate) ltac:(discriminate) eq_refl).
  destruct H as (e & _ & [E|E]); discriminate E.
Qed.

(** After the stream has opened, nginx follows the joint rule: a stream
    error on half-closed (remote), and on closed the frame is dropped,
    which §5.1's window for frames already in flight allows. *)
Theorem ngx_obeys_6_1_joint : obeys_6_1_joint ngx_data_step.
Proof. intros f _. split; [reflexivity|right; reflexivity]. Qed.

(** So the profile records a deviation at [H2IdleData]: neither RFC
    value describes nginx, and the vocabulary entry does. *)
Definition ngx_idle_choice : XChoice (XH2 H2IdleData) := @Dev (XH2 H2IdleData) IgnoreOnIdle.

Theorem ngx_idle_is_neither_reading :
  (forall step, obeys_5_1_pre_open step -> step = ngx_data_step -> False)
  /\ (forall step, obeys_6_1_literal step -> step = ngx_data_step -> False).
Proof.
  split; intros step H ->.
  - exact (ngx_violates_5_1 H).
  - specialize (H StIdle idle_data_frame ltac:(discriminate) ltac:(discriminate) eq_refl).
    discriminate H.
Qed.

(** * The header section (ngx_http_v2_state_process_header and
      ngx_http_v2_state_header_complete's request checks)

    Per field, in order:

    - [ngx_http_v2_validate_header]: a name byte (after a leading ':')
      in [a-z0-9-] passes; a byte <= 0x20, 0x7F, ':' or [A-Z] is an
      error (400); any other byte -- '_' with the default
      [underscores_in_headers off], '@', 0x80-0xFF -- marks the field
      invalid.  A value with NUL, LF or CR is an error.  Nothing else is
      checked in the value.
    - a pseudo-header after the first regular field is an error ("out of
      order"); so is a repeated or unknown one.  [:method]: one of the
      sixteen known methods, or [A-Z_-]+.  [:scheme]: a letter, then
      letters, digits, '+', '-', '.'.  [:path]: [ngx_http_parse_uri],
      which is "starts with '/', and no byte <= 0x20 or 0x7F".
      [:authority]: [ngx_http_validate_host] ([NgxReq.validate_host]).
    - a regular field marked invalid is dropped
      ([ignore_invalid_headers], on by default).

    A field with an empty name is a connection error: "client sent zero
    header name length" (PROTOCOL_ERROR) in HTTP/2, and in HTTP/3
    [ngx_http_v3_parse_field_l] returns an error on a zero name length.

    Each regular field that is kept goes through its HTTP/1 header handler
    ([ngx_http_headers_in], looked up by the lower-case name), and three of
    them refuse with 400:
    - [ngx_http_process_host]: a Host that fails [ngx_http_validate_host],
      or a second Host;
    - [ngx_http_process_unique_header_line]: a second field with one of
      the eleven names of [NgxReq.unique_names];
    - [ngx_http_process_proxy_connection]: any Proxy-Connection from
      HTTP/2 on.

    Then, once the section is complete: :method, :scheme and :path must
    be present; Connection, Keep-Alive, Transfer-Encoding and Upgrade are
    refused; TE must be one field equal to "trailers" ignoring case; one
    of :authority and Host must be present; and if both are, they must be
    equal byte for byte; a Content-Length must pass [ngx_atoof]; CONNECT
    and TRACE are refused with 405.

    These were measured on nginx 1.31.10 (validation/nginx-h2h3/): the
    Proxy-Connection refusal, the duplicate checks and the empty name were
    missing from the first transcription.

    Left out, each only makes nginx refuse more: the URI normalization of
    [ngx_http_process_request_uri] on :path ("/%zz", "/.." above the
    root), a Content-Length above 0 on a stream that has already ended
    (that is the body, not the section), buffer and table sizes. *)

Definition ngx_name_byte_ok (b : byte) : bool :=
  in_range 97 122 b || byte_eqb b x2d || in_range 48 57 b.

Definition ngx_name_byte_err (b : byte) : bool :=
  (bnat b <=? 32) || Nat.eqb (bnat b) 127 || byte_eqb b COLON || in_range 65 90 b.

(** [None]: error; [Some true]: invalid, to be dropped; [Some false]: ok. *)
Definition ngx_name (n : bytes) : option bool :=
  if Nat.eqb (length n) 0 then None else
  let body := match n with b :: r => if byte_eqb b COLON then r else n | [] => [] end in
  if existsb (fun b => negb (ngx_name_byte_ok b) && ngx_name_byte_err b) body then None
  else Some (existsb (fun b => negb (ngx_name_byte_ok b)) body).

Definition ngx_value_ok (v : bytes) : bool :=
  forallb (fun b => negb (byte_eqb b x00 || byte_eqb b LF || byte_eqb b CR)) v.

Definition ngx_known_methods : list bytes :=
  map (fun s => String.list_byte_of_string s)
    ["GET"; "POST"; "HEAD"; "OPTIONS"; "PROPFIND"; "PUT"; "MKCOL"; "DELETE";
     "COPY"; "MOVE"; "PROPPATCH"; "LOCK"; "UNLOCK"; "PATCH"; "TRACE"; "CONNECT"].

Definition ngx_method_ok (v : bytes) : bool :=
  negb (Nat.eqb (length v) 0)
  && (existsb (bytes_eqb v) ngx_known_methods
      || forallb (fun b => in_range 65 90 b || byte_eqb b x5f || byte_eqb b x2d) v).

Definition ngx_scheme_ok (v : bytes) : bool :=
  match v with
  | [] => false
  | b :: r => is_alpha b && forallb (fun c => is_alpha c || is_digit c || byte_eqb c x2b
                                             || byte_eqb c x2d || byte_eqb c x2e) r
  end.

Definition ngx_path_ok (v : bytes) : bool :=
  match v with
  | [] => false
  | b :: _ => byte_eqb b x2f && forallb (fun c => negb ((bnat c <=? 32) || Nat.eqb (bnat c) 127)) v
  end.

Definition ngx_pseudo_ok (k : pkind) (v : bytes) : bool :=
  match k with
  | PkMethod => ngx_method_ok v
  | PkScheme => ngx_scheme_ok v
  | PkPath => ngx_path_ok v
  | PkAuthority => NgxReq.validate_host v
  end.

Definition set_ps (k : pkind) (v : bytes) (ps : pseudos) : option pseudos :=
  match k with
  | PkMethod => match ps_method ps with None => Some (mkPseudos (Some v) (ps_scheme ps) (ps_authority ps) (ps_path ps)) | Some _ => None end
  | PkScheme => match ps_scheme ps with None => Some (mkPseudos (ps_method ps) (Some v) (ps_authority ps) (ps_path ps)) | Some _ => None end
  | PkAuthority => match ps_authority ps with None => Some (mkPseudos (ps_method ps) (ps_scheme ps) (Some v) (ps_path ps)) | Some _ => None end
  | PkPath => match ps_path ps with None => Some (mkPseudos (ps_method ps) (ps_scheme ps) (ps_authority ps) (Some v)) | Some _ => None end
  end.

(** The per-field loop.  [seen]: a regular field has been processed. *)
Fixpoint ngx_fields (seen : bool) (ps : pseudos) (fs : list field) : option (pseudos * list field) :=
  match fs with
  | [] => Some (ps, [])
  | (n, v) :: fs' =>
      match ngx_name n with
      | None => None
      | Some inv =>
          if negb (ngx_value_ok v) then None
          else if is_pseudo n then
            if seen then None
            else match pkind_of n with
                 | None => None
                 | Some k => if ngx_pseudo_ok k v then
                               match set_ps k v ps with
                               | Some ps' => ngx_fields false ps' fs'
                               | None => None
                               end
                             else None
                 end
          else
            match ngx_fields true ps fs' with
            | None => None
            | Some (ps', kept) => Some (ps', if inv then kept else (n, v) :: kept)
            end
      end
  end.

Definition s_connection : bytes := String.list_byte_of_string "connection".
Definition s_keep_alive : bytes := String.list_byte_of_string "keep-alive".
Definition s_transfer_encoding : bytes := String.list_byte_of_string "transfer-encoding".
Definition s_upgrade : bytes := String.list_byte_of_string "upgrade".

Definition named (n : bytes) (fs : list field) : list field :=
  filter (fun f => bytes_eqb (fst f) n) fs.

Definition ngx_section_ok (ps : pseudos) (kept : list field) : bool :=
  match ps_method ps, ps_scheme ps, ps_path ps with
  | Some _, Some _, Some _ =>
      Nat.eqb (length (named s_connection kept)) 0
      && Nat.eqb (length (named s_keep_alive kept)) 0
      && Nat.eqb (length (named s_transfer_encoding kept)) 0
      && Nat.eqb (length (named s_upgrade kept)) 0
      && match named te_name kept with
         | [] => true
         | [f] => bytes_eqb (lower (snd f)) trailers_value
         | _ => false
         end
      && match ps_authority ps, named host_name kept with
         | None, [] => false
         | _, _ :: _ :: _ => false
         | Some a, [h] => bytes_eqb (snd h) a
         | _, _ => true
         end
  | _, _, _ => false
  end.

(** The HTTP/1 header handlers that refuse, over the kept fields, and the
    checks of [ngx_http_v2_construct_request] / [ngx_http_v3_process_request_header]
    after the section. *)
Definition s_proxy_connection : bytes := String.list_byte_of_string "proxy-connection".
Definition s_content_length : bytes := String.list_byte_of_string "content-length".
Definition s_CONNECT_n : bytes := String.list_byte_of_string "CONNECT".
Definition s_TRACE_n : bytes := String.list_byte_of_string "TRACE".

Definition ngx_handlers_ok (kept : list field) : bool :=
  Nat.eqb (length (named s_proxy_connection kept)) 0
  && forallb (fun n => Nat.leb (length (named n kept)) 1) NgxReq.unique_names
  && forallb (fun f => NgxReq.validate_host (snd f)) (named host_name kept)
  && forallb (fun f => match NgxReq.atoof (snd f) with Some _ => true | None => false end)
             (named s_content_length kept).

Definition ngx_method_allowed (ps : pseudos) : bool :=
  match ps_method ps with
  | Some m => negb (bytes_eqb m s_CONNECT_n || bytes_eqb m s_TRACE_n)
  | None => false
  end.

(** nginx's reading of a request header section: the pseudo-headers and
    the regular fields it keeps, or a refusal. *)
Definition ngx_h2_section (fs : list field) : option (pseudos * list field) :=
  match ngx_fields false ps_empty fs with
  | Some (ps, kept) =>
      if ngx_section_ok ps kept && ngx_handlers_ok kept && ngx_method_allowed ps
      then Some (ps, kept) else None
  | None => None
  end.

(** ** The RFC side, over every profile

    [H2Msg.mprofile] has 24 values, all conforming for HTTP/2; a
    statement about all of them is a statement about every RFC 9113
    receiver at the message layer. *)
Definition all_levels : list ValidationLevel := [VMinimal; VFull].
Definition all_plevels : list PseudoLevel := [PlFieldValue; PlByteClass; PlSyntax].
Definition all_mp : list mprofile :=
  flat_map (fun a => flat_map (fun b => flat_map (fun c =>
    map (fun d => mkMProfile a b c d) [false; true]) all_plevels) all_levels) all_levels.

Theorem all_mp_complete p : In p all_mp.
Proof.
  destruct p as [a b c d]. unfold all_mp.
  destruct a, b, c, d; cbn; repeat (first [left; reflexivity | right]).
Qed.

Definition rfc_rejects (fs : list field) : bool :=
  forallb (fun p => match accept p fs [] [] with None => true | Some _ => false end) all_mp.

Theorem rfc_rejects_all fs : rfc_rejects fs = true -> forall p, accept p fs [] [] = None.
Proof.
  unfold rfc_rejects. intros H p. rewrite forallb_forall in H.
  specialize (H p (all_mp_complete p)). destruct (accept p fs [] []); [discriminate|reflexivity].
Qed.

Definition rfc_accepts (fs : list field) : bool :=
  existsb (fun p => match accept p fs [] [] with None => false | Some _ => true end) all_mp.

Theorem rfc_accepts_some fs : rfc_accepts fs = true -> exists p q, accept p fs [] [] = Some q.
Proof.
  unfold rfc_accepts. intros H. apply existsb_exists in H as [p [_ H]].
  exists p. destruct (accept p fs [] []) as [q|]; [exists q; reflexivity|discriminate].
Qed.

(** ** Witnesses *)
Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.
Definition req_fields (extra : list field) : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https");
   (pname PkAuthority, s2b "a"); (pname PkPath, s2b "/")] ++ extra.

Definition ngx_accepts (fs : list field) : bool :=
  match ngx_h2_section fs with Some _ => true | None => false end.

Definition ngx_kept (fs : list field) : option (list field) :=
  option_map snd (ngx_h2_section fs).

(** Deviation [DropInvalid]: a field whose name has a byte outside the
    field-name syntax that nginx does not refuse outright (0x80) is
    dropped, and the request goes on; every RFC receiver finds the
    request malformed. *)
Definition w_name_high : list field := req_fields [([x61; Byte.x80], s2b "b")].

Theorem ngx_dev_drop_high_name :
  ngx_kept w_name_high = Some [] /\ rfc_rejects w_name_high = true.
Proof. split; vm_compute; reflexivity. Qed.

(** The same mechanism changes the message where an RFC receiver at the
    MUST minimum accepts: "a@b" is a name that minimum lets through (it
    is not a token, so the full check refuses it), nginx drops it. *)
Definition w_name_at : list field := req_fields [(s2b "a@b", s2b "1")].

Theorem ngx_dev_drop_at_name :
  ngx_kept w_name_at = Some []
  /\ accept (mkMProfile VMinimal VMinimal PlByteClass false) w_name_at [] []
     = Some (mkH2Req (s2b "GET") (s2b "https") (Some (s2b "a")) (s2b "/") [(s2b "a@b", s2b "1")] [] []).
Proof. split; vm_compute; reflexivity. Qed.

(** Deviation [AcceptEdgeWs]: a value with leading whitespace.  RFC 9113
    §8.2.1 makes it malformed even at the minimum. *)
Definition w_edge_ws : list field := req_fields [(s2b "a", s2b " b")].

Theorem ngx_dev_edge_ws :
  ngx_kept w_edge_ws = Some [(s2b "a", s2b " b")] /\ rfc_rejects w_edge_ws = true.
Proof. split; vm_compute; reflexivity. Qed.

(** [H2ConnSpecificFields]: Proxy-Connection is one of the
    connection-specific fields RFC 9113 §8.2.2 lists.  The first
    transcription missed that the HTTP/1 handler
    [ngx_http_process_proxy_connection] refuses it from HTTP/2 on, and
    recorded a deviation; on nginx 1.31.10 the request gets a 400
    (validation/nginx-h2h3/results.md).  nginx refuses every field that
    §8.2.2 names, as every RFC receiver does. *)
Definition w_proxy_conn : list field := req_fields [(s2b "proxy-connection", s2b "x")].

Theorem ngx_refuses_proxy_connection :
  ngx_accepts w_proxy_conn = false /\ rfc_rejects w_proxy_conn = true.
Proof. split; vm_compute; reflexivity. Qed.

(** Limits found by the measurement: a second If-Match (one of the
    unique names), a Host that [ngx_http_validate_host] refuses when
    there is no :authority, and an empty field name. *)
Definition w_dup_unique : list field := req_fields [(s2b "if-match", s2b "1"); (s2b "if-match", s2b "2")].
Definition w_bad_host : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https"); (pname PkPath, s2b "/");
   (host_name, s2b "a/b")].
Definition w_empty_name : list field := req_fields [([], s2b "b")].

Theorem ngx_lim_dup_unique :
  ngx_accepts w_dup_unique = false /\ rfc_accepts w_dup_unique = true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem ngx_refuses_empty_name :
  ngx_accepts w_empty_name = false /\ rfc_rejects w_empty_name = true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem ngx_checks_bad_host : ngx_accepts w_bad_host = false.
Proof. vm_compute; reflexivity. Qed.

(** TRACE, refused with 405 after the section, as in HTTP/3. *)
Definition w_trace : list field :=
  [(pname PkMethod, s2b "TRACE"); (pname PkScheme, s2b "https");
   (pname PkAuthority, s2b "a"); (pname PkPath, s2b "/")].

Theorem ngx_lim_trace :
  ngx_accepts w_trace = false /\ rfc_accepts w_trace = true.
Proof. split; vm_compute; reflexivity. Qed.

(** ** Limits: nginx refuses, some RFC receiver accepts *)

(** A method that is a token but not [A-Z_-]+ and not a known one. *)
Definition w_method_lower : list field :=
  [(pname PkMethod, s2b "get"); (pname PkScheme, s2b "https");
   (pname PkAuthority, s2b "a"); (pname PkPath, s2b "/")].

Theorem ngx_lim_method :
  ngx_accepts w_method_lower = false /\ rfc_accepts w_method_lower = true.
Proof. split; vm_compute; reflexivity. Qed.

(** The asterisk-form path of OPTIONS. *)
Definition w_asterisk : list field :=
  [(pname PkMethod, s2b "OPTIONS"); (pname PkScheme, s2b "https");
   (pname PkAuthority, s2b "a"); (pname PkPath, s2b "*")].

Theorem ngx_lim_asterisk :
  ngx_accepts w_asterisk = false /\ rfc_accepts w_asterisk = true.
Proof. split; vm_compute; reflexivity. Qed.

(** No :authority and no Host. *)
Definition w_no_authority : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https"); (pname PkPath, s2b "/")].

Theorem ngx_lim_no_authority :
  ngx_accepts w_no_authority = false /\ rfc_accepts w_no_authority = true.
Proof. split; vm_compute; reflexivity. Qed.

(** Host and :authority that name one entity in two spellings: nginx
    compares bytes; RFC 9113 compares after normalization. *)
Definition w_host_spelling : list field := req_fields [(host_name, s2b "A:443")].

Theorem ngx_lim_host_spelling :
  ngx_accepts w_host_spelling = false
  /\ accept (mkMProfile VFull VFull PlSyntax true) w_host_spelling [] [] <> None.
Proof. split; vm_compute; [reflexivity|discriminate]. Qed.

(** ** Choices that are inside the RFC *)

(** nginx checks Host against :authority: [H2HostAuthorityCheck] is
    [true], with the byte comparison as a limit on top
    ([ngx_lim_host_spelling]). *)
Definition w_host_differs : list field := req_fields [(host_name, s2b "b")].

Theorem ngx_checks_host :
  ngx_accepts w_host_differs = false
  /\ accept (mkMProfile VFull VFull PlSyntax false) w_host_differs [] [] <> None.
Proof. split; vm_compute; [reflexivity|discriminate]. Qed.

(** A :path with a byte above 0x7F: nginx's path check is a byte class,
    as nghttp2's is ([PlByteClass]), not the URI syntax. *)
Definition w_path_high : list field :=
  [(pname PkMethod, s2b "GET"); (pname PkScheme, s2b "https");
   (pname PkAuthority, s2b "a"); (pname PkPath, [x2f; Byte.x80])].

Theorem ngx_path_is_byte_class :
  ngx_accepts w_path_high = true
  /\ accept (mkMProfile VFull VFull PlByteClass true) w_path_high [] [] <> None
  /\ accept (mkMProfile VFull VFull PlSyntax true) w_path_high [] [] = None.
Proof. repeat split; vm_compute; first [reflexivity | discriminate]. Qed.

(** ** nginx's HTTP/2 profile, as far as established

    [None]: not yet established for nginx.  Every [Some] is backed by a
    theorem above. *)
Definition ngx_h2_at (k : PointH2) : option (XChoice (XH2 k)) :=
  match k return option (XChoice (XH2 k)) with
  | H2FieldNameValidation => Some (@Dev (XH2 H2FieldNameValidation) DropInvalid)   (** [ngx_dev_drop_high_name] *)
  | H2FieldValueValidation => Some (@Dev (XH2 H2FieldValueValidation) AcceptEdgeWs) (** [ngx_dev_edge_ws] *)
  | H2PseudoValueValidation => Some (@Rfc (XH2 H2PseudoValueValidation) PlByteClass) (** [ngx_path_is_byte_class], plus limits *)
  | H2HostAuthorityCheck => Some (@Rfc (XH2 H2HostAuthorityCheck) true)            (** [ngx_checks_host] *)
  | H2ConnSpecificFields => Some (@Rfc (XH2 H2ConnSpecificFields) tt)             (** [ngx_refuses_proxy_connection] *)
  | H2IdleData => Some ngx_idle_choice                                              (** [ngx_violates_5_1] *)
  | _ => None
  end.

(** nginx's HTTP/2 limits, in the vocabulary of [Schema]'s limit layer
    would be: the method set (with TRACE and CONNECT refused), the
    asterisk-form path, a missing authority, the byte comparison of Host
    with :authority, and a second field with a unique name. *)
