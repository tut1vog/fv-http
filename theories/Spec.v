(** * The master spec: which outcomes RFC 9112 allows a server to reach
    on a given input octet stream (request direction, one request).

    Structure
    - [Profile]: the named freedom points of a receiver.  As a parameter of
      the relations below, a flag set to [true] *permits* the lenient
      behaviour; [strict] permits none and [lenient] permits all.
    - [Req p x r rest close]: under permissions [p], input [x] frames one
      request [r], leaves [rest] on the connection, and the server may then
      keep the connection open iff [close = false].
    - [Allowed x o]: the RFC-level nondeterministic relation.  An accept must
      be justified by some permitted leniency; a reject is allowed only if
      no extension of [x] is a strictly well-formed request; waiting for more
      input is allowed only while no strictly well-formed request is
      complete and, once the header section is in, only if the head is
      acceptable ([HeadValid]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Viable Grammar.
Import ListNotations.

(** ** Positions
    A decision point is indexed by the place in the message where the
    decision is taken: implementations commonly choose differently in the
    request line, the field section and the trailer section. *)
Inductive Pos := PStart | PFields | PTrailer.

(** ** Freedom points *)
Record Profile := mkProfile {
  bare_lf_start : bool;
  bare_lf_fields : bool;
  bare_lf_trailer : bool;
    (** RFC 9112 §2.2: a recipient MAY recognize a single LF as a line
        terminator (start-line and fields only) and ignore a preceding CR.
        One decision point per position; chunk lines always need CRLF. *)
  skip_leading_empty : bool;
    (** RFC 9112 §2.2: a server SHOULD ignore at least one empty line
        received before the request-line. *)
  lenient_request_line : bool;
    (** RFC 9112 §3: recipients MAY parse the request-line on
        whitespace-delimited word boundaries (SP, HTAB, VT, FF, bare CR). *)
  consume_ws_lines : bool;
    (** RFC 9112 §2.2: whitespace between the start-line and the first
        field: MUST reject, or consume each whitespace-preceded line. *)
  unfold_obs_fold_fields : bool;
  unfold_obs_fold_trailer : bool;
    (** RFC 9112 §5.2: obs-fold in a request: MUST reject with 400, or
        replace each obs-fold with one or more SP.  One decision point per
        position (nginx accepts obs-fold in trailers but not in headers). *)
  te_with_cl : bool;
    (** RFC 9112 §6.3: Transfer-Encoding and Content-Length together: a
        server MAY reject, or process by Transfer-Encoding alone; either
        way it MUST close the connection afterwards. *)
  cl_duplicates : bool;
    (** RFC 9110 §8.6: a Content-Length list of one repeated value: MAY
        reject, or replace with the single value. *)
  te_in_http10 : bool;
    (** RFC 9112 §6.1: Transfer-Encoding in an HTTP/1.0 message: treat the
        framing as faulty and close after processing (or reject). *)
  other_codings : bool;
    (** RFC 9112 §6.1: a transfer coding other than chunked: SHOULD 501 if
        not understood; otherwise the message is still framed by chunked. *)
  bare_cr_start : bool;
  bare_cr_fields : bool;
  bare_cr_trailer : bool;
  bare_cr_chunk : bool;
    (** RFC 9112 §2.2: a bare CR in a protocol element: MUST treat the
        element as invalid, or replace each bare CR with SP before
        processing it.  One decision point per kind of line. *)
  nul_sp_fields : bool;
  nul_sp_trailer : bool;
    (** RFC 9110 §5.5: NUL in a field value: MUST reject, or replace each
        NUL with SP.  (CR is covered by the bare-CR points; LF cannot occur
        inside a line.) *)
  ctl_fields : bool;
  ctl_trailer : bool;
    (** RFC 9110 §5.5: other CTL octets in a field value are invalid, but a
        recipient MAY retain them. *)
  userinfo_ok : bool;
    (** RFC 9110 §4.2.4: userinfo in an http or https target URI: a
        recipient SHOULD treat it as an error, or MAY accept it. *)
  chunked_params : bool;
    (** RFC 9112 §7: "The chunked coding does not define any parameters.
        Their presence SHOULD be treated as an error."  Accepting
        "chunked;a=b" as chunked is the other choice. *)
  ws_colon : bool;
    (** RFC 9112 §5.1: whitespace between a field name and the colon.  A
        server MUST reject such a request with 400, so a request parser
        never takes this choice ([lenient_req]); "A proxy MUST remove any
        such whitespace from a response message before forwarding", so a
        response parser may read [Name : v] as [Name: v]. *)
  comp_params : bool;
    (** RFC 9112 §7.2: "The presence of parameters with any of these
        compression codings [compress, x-compress, deflate, gzip, x-gzip]
        SHOULD be treated as an error."  Accepting "gzip;a=b" as gzip is
        the other choice. *)
}.

Definition strict : Profile :=
  mkProfile false false false false false false false false false false false false
            false false false false false false false false false false false false.
Definition lenient : Profile :=
  mkProfile true true true true true true true true true true true true
            true true true true true true true true true true true true.

(** The most lenient request parser: everything but whitespace before a
    field colon, which RFC 9112 §5.1 requires a server to reject. *)
Definition lenient_req : Profile :=
  mkProfile true true true true true true true true true true true true
            true true true true true true true true true true false true.

(** Whitespace before the colon is never accepted in a start-line
    position (there are no fields there). *)
Definition ws_colon_at (p : Profile) (pos : Pos) : bool :=
  match pos with PStart => false | _ => ws_colon p end.

(** The per-position views used by the relations below. *)
Definition bare_lf (p : Profile) (pos : Pos) : bool :=
  match pos with
  | PStart => bare_lf_start p
  | PFields => bare_lf_fields p
  | PTrailer => bare_lf_trailer p
  end.

Definition unfold_obs_fold (p : Profile) (pos : Pos) : bool :=
  match pos with
  | PStart => false
  | PFields => unfold_obs_fold_fields p
  | PTrailer => unfold_obs_fold_trailer p
  end.

Definition bare_cr (p : Profile) (pos : Pos) : bool :=
  match pos with
  | PStart => bare_cr_start p
  | PFields => bare_cr_fields p
  | PTrailer => bare_cr_trailer p
  end.

Definition nul_sp (p : Profile) (pos : Pos) : bool :=
  match pos with
  | PStart => false
  | PFields => nul_sp_fields p
  | PTrailer => nul_sp_trailer p
  end.

Definition ctl_ok (p : Profile) (pos : Pos) : bool :=
  match pos with
  | PStart => false
  | PFields => ctl_fields p
  | PTrailer => ctl_trailer p
  end.

Definition profile_le (p q : Profile) : Prop :=
  (bare_lf_start p = true -> bare_lf_start q = true) /\
  (bare_lf_fields p = true -> bare_lf_fields q = true) /\
  (bare_lf_trailer p = true -> bare_lf_trailer q = true) /\
  (skip_leading_empty p = true -> skip_leading_empty q = true) /\
  (lenient_request_line p = true -> lenient_request_line q = true) /\
  (consume_ws_lines p = true -> consume_ws_lines q = true) /\
  (unfold_obs_fold_fields p = true -> unfold_obs_fold_fields q = true) /\
  (unfold_obs_fold_trailer p = true -> unfold_obs_fold_trailer q = true) /\
  (te_with_cl p = true -> te_with_cl q = true) /\
  (cl_duplicates p = true -> cl_duplicates q = true) /\
  (te_in_http10 p = true -> te_in_http10 q = true) /\
  (other_codings p = true -> other_codings q = true) /\
  (bare_cr_start p = true -> bare_cr_start q = true) /\
  (bare_cr_fields p = true -> bare_cr_fields q = true) /\
  (bare_cr_trailer p = true -> bare_cr_trailer q = true) /\
  (bare_cr_chunk p = true -> bare_cr_chunk q = true) /\
  (nul_sp_fields p = true -> nul_sp_fields q = true) /\
  (nul_sp_trailer p = true -> nul_sp_trailer q = true) /\
  (ctl_fields p = true -> ctl_fields q = true) /\
  (ctl_trailer p = true -> ctl_trailer q = true) /\
  (userinfo_ok p = true -> userinfo_ok q = true) /\
  (chunked_params p = true -> chunked_params q = true) /\
  (ws_colon p = true -> ws_colon q = true) /\
  (comp_params p = true -> comp_params q = true).

(** ** Messages *)
Definition field := (bytes * bytes)%type.

Record request := mkRequest {
  req_method : bytes;
  req_target : bytes;
  req_version : nat * nat;
  req_fields : list field;      (** in order; names as received, values trimmed *)
  req_body : bytes;             (** content after transfer decoding *)
  req_trailers : list field;
}.

Inductive outcome :=
| OAccept (r : request) (rest : bytes) (close : bool)
| OReject (status : nat)        (** respond with [status], then close *)
| ONeedMore.

(** ** Lines (RFC 9112 §2.2) *)
Inductive line_result := LOk (content rest : bytes) | LBad | LMore.

Definition next_line (blf : bool) (x : bytes) : line_result :=
  match split_lf x with
  | None => LMore
  | Some (raw, x') =>
      match strip_cr raw with
      | Some c => LOk c x'
      | None => if blf then LOk raw x' else LBad
      end
  end.

(** A line with each bare CR replaced by SP when [bcr] permits it
    (RFC 9112 §2.2).  The CR before LF is removed by [next_line]; any CR
    left in the content is bare. *)
Definition line (blf bcr : bool) (x : bytes) : line_result :=
  match next_line blf x with
  | LOk c x' => LOk (if bcr then map (sub_byte CR SP) c else c) x'
  | r => r
  end.

Definition pline (p : Profile) (pos : Pos) (x : bytes) : line_result :=
  line (bare_lf p pos) (bare_cr p pos) x.

Lemma line_nocr blf x : line blf false x = next_line blf x.
Proof. unfold line. destruct (next_line blf x); reflexivity. Qed.

(** ** Field lines (RFC 9112 §5) *)
(** A pending field line [(name, rest)], where [rest] follows the colon; it
    is checked against [OWS field-value OWS] once complete, after NUL is
    replaced by SP where permitted; other CTL octets are accepted where
    permitted (RFC 9110 §5.5). *)
Definition fvalue (p : Profile) (pos : Pos) (r : bytes) : bytes :=
  if nul_sp p pos then map (sub_byte x00 SP) r else r.

Definition frule (p : Profile) (pos : Pos) : rule :=
  if ctl_ok p pos then field_line_rest_ctl else field_line_rest.

Definition flush (p : Profile) (pos : Pos) (cur : option (bytes * bytes)) : option (list field) :=
  match cur with
  | None => Some []
  | Some (n, r) =>
      let v := fvalue p pos r in
      if matchb (frule p pos) v then Some [(n, trim v)] else None
  end.

(** [Fields p pos cur first x fs x']: [x] starts with the rest of a field
    section at position [pos] (pending line [cur]) terminated by an empty
    line; [first] holds right after the start-line. *)
Inductive Fields (p : Profile) (pos : Pos) :
  option (bytes * bytes) -> bool -> bytes -> list field -> bytes -> Prop :=
| F_end cur first x x' o :
    pline p pos x = LOk [] x' ->
    flush p pos cur = Some o ->
    Fields p pos cur first x o x'
| F_field cur first x x1 n r o fs x' :
    pline p pos x = LOk (n ++ COLON :: r) x1 ->
    matches field_name n ->
    flush p pos cur = Some o ->
    Fields p pos (Some (n, r)) false x1 fs x' ->
    Fields p pos cur first x (o ++ fs) x'
| F_field_ws cur first x x1 n w r o fs x' :
    (* RFC 9112 §5.1: whitespace before the colon, removed ([ws_colon]) *)
    ws_colon_at p pos = true ->
    pline p pos x = LOk (n ++ w ++ COLON :: r) x1 ->
    matches field_name n -> w <> [] -> forallb is_sp_htab w = true ->
    flush p pos cur = Some o ->
    Fields p pos (Some (n, r)) false x1 fs x' ->
    Fields p pos cur first x (o ++ fs) x'
| F_ws_line x x1 b c fs x' :
    (* RFC 9112 §2.2: consume a whitespace-preceded line after the start-line *)
    consume_ws_lines p = true ->
    pline p pos x = LOk (b :: c) x1 ->
    is_sp_htab b = true ->
    Fields p pos None true x1 fs x' ->
    Fields p pos None true x fs x'
| F_obs_fold first x x1 n r b c k fs x' :
    (* RFC 9112 §5.2: obs-fold = OWS CRLF RWS, replaced by one or more SP
       ([S k] of them; the number is the recipient's choice). *)
    unfold_obs_fold p pos = true ->
    pline p pos x = LOk (b :: c) x1 ->
    is_sp_htab b = true ->
    Fields p pos (Some (n, rtrim r ++ repeat SP (S k) ++ ltrim (b :: c))) false x1 fs x' ->
    Fields p pos (Some (n, r)) first x fs x'.

(** ** Request line (RFC 9112 §3) *)
Definition reqline := (bytes * bytes * (nat * nat))%type.

Definition version_of (v : bytes) : nat * nat :=
  (bnat (nth 5 v x00) - 48, bnat (nth 7 v x00) - 48).

Inductive ReqLine (p : Profile) : bytes -> reqline -> Prop :=
| RL_strict m t v :
    matches method_r m -> matches request_target t -> matches HTTP_version v ->
    ReqLine p (m ++ SP :: t ++ SP :: v) (m, t, version_of v)
| RL_lenient w0 m w1 t w2 v w3 :
    lenient_request_line p = true ->
    matches (RStar lenient_ws) w0 -> matches (RPlus lenient_ws) w1 ->
    matches (RPlus lenient_ws) w2 -> matches (RStar lenient_ws) w3 ->
    matches method_r m -> matches request_target t -> matches HTTP_version v ->
    ReqLine p (w0 ++ m ++ w1 ++ t ++ w2 ++ v ++ w3) (m, t, version_of v).

(** ** Request target and method (RFC 9112 §3.2) *)

(** The part after the scheme of an http or https absolute-form target. *)
Definition http_scheme (t : bytes) : option bytes :=
  match split_first COLON t with
  | Some (sc, rest) =>
      if bytes_eqb (lower sc) s_http || bytes_eqb (lower sc) s_https then Some rest else None
  | None => None
  end.

(** authority-form only, and always, with CONNECT (§3.2.3); asterisk-form
    only with OPTIONS (§3.2.4); an http or https absolute-form target has
    a non-empty host (RFC 9110 §4.2.1, §4.2.2) and userinfo only if the
    profile accepts it (§4.2.4). *)
(** The port of an authority-form target: the digits after the last ":".
    RFC 9110 §9.3.6 requires rejecting an invalid port; a TCP port is 1 to
    65535 (port 0 cannot be connected to). *)
Definition is_digit_s (b : byte) : bool := (48 <=? bnat b) && (bnat b <=? 57).
Definition target_port (t : bytes) : nat := decimal_value (rev (fst (span is_digit_s (rev t)))).
Definition port_ok (t : bytes) : bool := (1 <=? target_port t) && (target_port t <=? 65535).

(** The host of an authority: what precedes the port.  A bracketed
    IP-literal contains ":" but never ends in a port digit run that starts
    after "]", so the split is at the last ":" outside brackets. *)
Definition host_of (a : bytes) : bytes :=
  let digits := fst (span is_digit_s (rev a)) in
  match skipn (length digits) (rev a) with
  | b :: r => if byte_eqb b x3a then rev r else a
  | [] => a
  end.

(** RFC 9110 §9.3.6: the CONNECT target names "the host name and port
    number of the tunnel destination".  An empty host names no
    destination, so it is invalid like an invalid port (validation V13);
    the grammar alone admits it, since uri-host may be an empty reg-name. *)
Definition target_ok (p : Profile) (m t : bytes) : bool :=
  if bytes_eqb m s_CONNECT then matchb connect_authority t && port_ok t && negb (is_nil (host_of t))
  else matchb origin_form t
       || (matchb absolute_form t &&
           match http_scheme t with
           | Some rest => matchb (http_rest (userinfo_ok p)) rest
           | None => true
           end)
       || (bytes_eqb m s_OPTIONS && matchb asterisk_form t).

(** ** Request head *)
Inductive Head (p : Profile) : bytes -> reqline -> list field -> bytes -> Prop :=
| H_skip_empty x x1 rl fs x' :
    skip_leading_empty p = true ->
    pline p PStart x = LOk [] x1 ->
    Head p x1 rl fs x' -> Head p x rl fs x'
| H_start x c x1 rl fs x' :
    pline p PStart x = LOk c x1 ->
    ReqLine p c rl ->
    Fields p PFields None true x1 fs x' ->
    Head p x rl fs x'.

(** ** Chunked transfer coding (RFC 9112 §7.1).  Chunk lines are not
    start-lines or fields, so they always need CRLF. *)
Inductive Chunked (p : Profile) : bytes -> bytes -> list field -> bytes -> Prop :=
| C_last x x1 zs ext tr x' :
    line false (bare_cr_chunk p) x = LOk (zs ++ ext) x1 ->
    matches zeros zs -> matches chunk_ext ext ->
    Fields p PTrailer None false x1 tr x' ->
    Chunked p x [] tr x'
| C_chunk x x1 hs ext d x2 data tr x' :
    line false (bare_cr_chunk p) x = LOk (hs ++ ext) x1 ->
    matches chunk_size hs -> matches chunk_ext ext ->
    0 < hex_value hs -> length d = hex_value hs ->
    x1 = d ++ CR :: LF :: x2 ->
    Chunked p x2 data tr x' ->
    Chunked p x (d ++ data) tr x'.

Definition is_nil_list {A} (l : list A) : bool := match l with [] => true | _ => false end.

(** ** Field lookup and lists (RFC 9110 §5.3, §5.6.1) *)
Definition field_values (name : bytes) (fs : list field) : list bytes :=
  map snd (filter (fun f => bytes_eqb (lower (fst f)) name) fs).

(** Elements of a comma-separated list: split on commas outside quoted
    strings, trim OWS, ignore empty elements (RFC 9110 §5.6.1.2). *)
Definition list_elems (vals : list bytes) : list bytes :=
  filter (fun u => negb (is_nil u)) (map trim (flat_map split_list vals)).

(** Content-Length is 1*DIGIT, not a list (RFC 9110 §8.6); the only list
    form a recipient may accept is a repetition of one value ("42, 42").
    RFC 9112 §6.3 item 5 accepts such a value when it "can be successfully
    parsed as a comma-separated list", and list parsing ignores empty
    elements (RFC 9110 §5.6.1.2), so "5," is the list of one value 5
    (validation V10).  [cl_pieces] are the comma-separated pieces as
    received; more than one piece (a comma, or several field lines) is a
    list form, which a recipient MAY reject ([cl_duplicates]).  [cl_elems]
    are the list's elements: the non-empty pieces. *)
Definition cl_pieces (vals : list bytes) : list bytes :=
  map trim (flat_map (split_on COMMA) vals).
Definition cl_elems (vals : list bytes) : list bytes :=
  filter (fun u => negb (is_nil u)) (cl_pieces vals).

Definition coding_name (el : bytes) : bytes := lower (fst (span is_tchar el)).

Definition conn_options (fs : list field) : list bytes :=
  map lower (list_elems (field_values s_connection fs)).

(** RFC 9112 §9.3: persistence for a non-proxy server. *)
Definition persistent (minor : nat) (fs : list field) : bool :=
  negb (existsb (bytes_eqb s_close) (conn_options fs)) &&
  ((1 <=? minor) || existsb (bytes_eqb s_keep_alive) (conn_options fs)).

(** RFC 9110 §5.5: CTL octets other than HTAB in a field value are invalid;
    a recipient "MAY retain such characters for the sake of robustness
    when they appear within a safe context (e.g., an application-specific
    quoted string that will not be processed by any downstream HTTP
    parser)".  Connection is processed by every HTTP/1.1 recipient (it
    decides persistence, RFC 9112 §9.3), so it is never a safe context:
    with [ctl_fields] a server would otherwise read "Connection: close\x01"
    as a persistent connection while a recipient that drops the octet
    closes (validation V11).  The other framing fields (Content-Length,
    Transfer-Encoding, Host) already exclude CTL through their grammars. *)
Definition no_ctl (b : byte) : bool :=
  byte_eqb b HTAB || ((32 <=? bnat b) && negb (bnat b =? 127)).

Definition conn_noctl (fs : list field) : bool :=
  forallb (forallb no_ctl) (field_values s_connection fs).

(** RFC 9112 §3.2: an HTTP/1.1 request needs exactly one Host field line;
    more than one is invalid in any version; and a server MUST answer 400
    to a request whose Host field value is invalid, where
    Host = uri-host [ ":" port ] (RFC 9110 §7.2).  The value is already
    trimmed of OWS by [flush]. *)
Definition host_ok (minor : nat) (fs : list field) : bool :=
  let vs := field_values s_host fs in
  let k := length vs in
  (k <=? 1) && ((minor =? 0) || (k =? 1)) && forallb (matchb host_value) vs.

(** ** Message body length (RFC 9112 §6.3, request cases).  The last
    argument says whether the server is forced to close afterwards. *)
(** Whether a transfer-coding element carries parameters. *)
Definition has_semi (u : bytes) : bool := existsb (fun b => byte_eqb b x3b) u.

(** The compression codings of RFC 9112 §7.2 (compress, x-compress,
    deflate, gzip, x-gzip), and whether a list of transfer-coding elements
    gives one of them parameters. *)
Definition comp_codings : list bytes :=
  [[x63;x6f;x6d;x70;x72;x65;x73;x73]; [x78;x2d;x63;x6f;x6d;x70;x72;x65;x73;x73];
   [x64;x65;x66;x6c;x61;x74;x65]; [x67;x7a;x69;x70]; [x78;x2d;x67;x7a;x69;x70]].
Definition comp_param (el : bytes) : bool :=
  has_semi el && existsb (bytes_eqb (coding_name el)) comp_codings.

Inductive Body (p : Profile) (minor : nat) (fs : list field) :
  bytes -> bytes -> list field -> bytes -> bool -> Prop :=
| B_chunked x body tr x' :
    field_values s_transfer_encoding fs <> [] ->
    list_elems (field_values s_transfer_encoding fs) <> [] ->
    Forall (matches transfer_coding) (list_elems (field_values s_transfer_encoding fs)) ->
    last (map coding_name (list_elems (field_values s_transfer_encoding fs))) [] = s_chunked ->
    (field_values s_content_length fs <> [] -> te_with_cl p = true) ->
    (minor = 0 -> te_in_http10 p = true) ->
    (map coding_name (list_elems (field_values s_transfer_encoding fs)) <> [s_chunked] ->
     other_codings p = true) ->
    (has_semi (last (list_elems (field_values s_transfer_encoding fs)) []) = true ->
     chunked_params p = true) ->
    (existsb comp_param (list_elems (field_values s_transfer_encoding fs)) = true ->
     comp_params p = true) ->
    Chunked p x body tr x' ->
    Body p minor fs x body tr x'
      (negb (is_nil_list (field_values s_content_length fs)) || (minor =? 0))
| B_length x n body x' :
    field_values s_transfer_encoding fs = [] ->
    cl_elems (field_values s_content_length fs) <> [] ->
    Forall (matches content_length) (cl_elems (field_values s_content_length fs)) ->
    Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length fs)) ->
    (1 < length (cl_pieces (field_values s_content_length fs)) -> cl_duplicates p = true) ->
    x = body ++ x' -> length body = n ->
    Body p minor fs x body [] x' false
| B_none x :
    field_values s_transfer_encoding fs = [] ->
    field_values s_content_length fs = [] ->
    Body p minor fs x [] [] x false.

(** The header-section half of [Body]: the framing fields are valid, and
    whether the connection must close afterwards; nothing is read. *)
Inductive Framing (p : Profile) (minor : nat) (fs : list field) : bool -> Prop :=
| FR_chunked :
    field_values s_transfer_encoding fs <> [] ->
    list_elems (field_values s_transfer_encoding fs) <> [] ->
    Forall (matches transfer_coding) (list_elems (field_values s_transfer_encoding fs)) ->
    last (map coding_name (list_elems (field_values s_transfer_encoding fs))) [] = s_chunked ->
    (field_values s_content_length fs <> [] -> te_with_cl p = true) ->
    (minor = 0 -> te_in_http10 p = true) ->
    (map coding_name (list_elems (field_values s_transfer_encoding fs)) <> [s_chunked] ->
     other_codings p = true) ->
    (has_semi (last (list_elems (field_values s_transfer_encoding fs)) []) = true ->
     chunked_params p = true) ->
    (existsb comp_param (list_elems (field_values s_transfer_encoding fs)) = true ->
     comp_params p = true) ->
    Framing p minor fs (negb (is_nil_list (field_values s_content_length fs)) || (minor =? 0))
| FR_length n :
    field_values s_transfer_encoding fs = [] ->
    cl_elems (field_values s_content_length fs) <> [] ->
    Forall (matches content_length) (cl_elems (field_values s_content_length fs)) ->
    Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length fs)) ->
    (1 < length (cl_pieces (field_values s_content_length fs)) -> cl_duplicates p = true) ->
    Framing p minor fs false
| FR_none :
    field_values s_transfer_encoding fs = [] ->
    field_values s_content_length fs = [] ->
    Framing p minor fs false.

Lemma Body_framing p minor fs x b tr x' f : Body p minor fs x b tr x' f -> Framing p minor fs f.
Proof.
  intros H; inversion H; subst.
  - apply FR_chunked; assumption.
  - eapply FR_length; eassumption.
  - apply FR_none; assumption.
Qed.

(** RFC 9110 §9.3.6: "A CONNECT request message does not have content."
    Whatever follows its header section belongs to the tunnel (or, if the
    server refuses the tunnel, to the next request), so Content-Length
    and Transfer-Encoding in a CONNECT request frame nothing.  They are
    still checked (RFC 9112 §6.1, §6.3 items 4 and 5 make no exception for
    CONNECT): an invalid one is rejected, and Transfer-Encoding with
    Content-Length still forces the connection closed, so a refused tunnel
    cannot leave recipients disagreeing about the next request. *)
Definition ReqBody (p : Profile) (m : bytes) (minor : nat) (fs : list field)
  (x body : bytes) (tr : list field) (x' : bytes) (forced : bool) : Prop :=
  if bytes_eqb m s_CONNECT then body = [] /\ tr = [] /\ x' = x /\ Framing p minor fs forced
  else Body p minor fs x body tr x' forced.

(** ** One request (RFC 9112 §2.1: HTTP-message, request direction) *)
Inductive Req (p : Profile) : bytes -> request -> bytes -> bool -> Prop :=
| R_intro x m t maj minor fs x1 body tr x' forced close :
    Head p x (m, t, (maj, minor)) fs x1 ->
    maj = 1 ->                         (* RFC 9112 §2.3: major version 1 *)
    target_ok p m t = true ->
    host_ok minor fs = true ->
    conn_noctl fs = true ->
    ReqBody p m minor fs x1 body tr x' forced ->
    (* RFC 9112 §9.3: a connection may always be closed; it may stay open
       only if persistence applies and nothing forces a close. *)
    (close = false -> forced = false /\ persistent minor fs = true) ->
    Req p x (mkRequest m t (maj, minor) fs body tr) x' close.

(** ** Effective authority (RFC 9112 §3.2.2, §3.3) *)

(** The authority part of an http or https absolute-form target: what
    follows "//", up to the first "/" or "?". *)
Fixpoint authority_prefix (t : bytes) : bytes :=
  match t with
  | [] => []
  | b :: t' => if byte_eqb b x2f || byte_eqb b x3f then [] else b :: authority_prefix t'
  end.

Definition target_authority (t : bytes) : option bytes :=
  match http_scheme t with
  | Some (s1 :: s2 :: rest) =>
      if byte_eqb s1 x2f && byte_eqb s2 x2f then Some (authority_prefix rest)
      else None
  | _ => None
  end.

(** "When an origin server receives a request with an absolute-form of
    request-target, the origin server MUST ignore the received Host header
    field (if any) and instead use the host information of the
    request-target."  So the authority used to reconstruct the target URI
    comes from the target when there is one there, and from Host
    otherwise. *)
Definition effective_authority (r : request) : option bytes :=
  match target_authority (req_target r) with
  | Some a => Some a
  | None =>
      match field_values s_host (req_fields r) with
      | [h] => Some h
      | _ => None
      end
  end.

(** ** Rejections that are allowed while a strict extension exists *)

(** RFC 9112 §6.3: "A server MAY reject a request that contains a message
    body but not a Content-Length by responding with 411 (Length
    Required)."  This is decided once the head is in: it has a
    Transfer-Encoding field line and no Content-Length. *)
Definition LengthRequired (x : bytes) : Prop :=
  exists rl fs x', Head lenient x rl fs x' /\
    field_values s_transfer_encoding fs <> [] /\
    field_values s_content_length fs = [].

(** RFC 9112 §3.2: "A recipient of an invalid request-line SHOULD respond
    with either a 400 (Bad Request) error or a 301 (Moved Permanently)
    redirect".  Invalid here means that no extension of the input starts
    with a line that is a strict request-line. *)
Definition BadRequestLine (x : bytes) : Prop :=
  ~ exists y c x1 rl, pline strict PStart (x ++ y) = LOk c x1 /\ ReqLine strict c rl.

(** RFC 9112 §3.3: "If the target URI's authority component is empty and
    its URI scheme requires a non-empty authority (as is the case for
    "http" and "https"), the server can reject the request"; RFC 9110
    §4.2.1: an "http" URI with an empty host identifier is invalid and a
    recipient "MUST reject it".  Both cases: the parsed request's
    effective authority has an empty host ([Host: ] or [Host: :80]). *)
Definition EmptyHost (x : bytes) : Prop :=
  exists r rest close, Req lenient_req x r rest close /\
    match effective_authority r with Some a => host_of a = [] | None => True end.

(** RFC 9110 §9.1: "An origin server that receives a request method that
    is unrecognized or not implemented SHOULD respond with the 501 (Not
    Implemented) status code", and "All general-purpose servers MUST
    support the methods GET and HEAD".  Decided once the request-line is
    in. *)
Definition s_GET_m : bytes := [x47; x45; x54].
Definition s_HEAD_m : bytes := [x48; x45; x41; x44].
Definition UnimplementedMethod (x : bytes) : Prop :=
  exists c x1 m t v, pline lenient_req PStart x = LOk c x1 /\ ReqLine lenient_req c (m, t, v) /\
    bytes_eqb m s_GET_m = false /\ bytes_eqb m s_HEAD_m = false.

(** Requests that RFC 9112 requires a server to answer with exactly 400.
    The request up to the failing check is strictly valid, so the failure
    named is the one the server answers.
    - §3.2: "A server MUST respond with a 400 (Bad Request) status code to
      any HTTP/1.1 request message that lacks a Host header field and to
      any request message that contains more than one Host header field
      line or a Host header field with an invalid field value."
    - §6.3: "If a Transfer-Encoding header field is present in a request
      and the chunked transfer coding is not the final encoding ... the
      server MUST respond with the 400 (Bad Request) status code".
    - §6.3: "If a message is received without Transfer-Encoding and with an
      invalid Content-Length header field, then the message framing is
      invalid and the recipient MUST treat it as an unrecoverable error,
      unless the field value can be successfully parsed as a
      comma-separated list, all values in the list are valid, and all
      values in the list are the same", and "If the unrecoverable error is
      in a request message, the server MUST respond with a 400". *)
Definition TeNotFinal (fs : list field) : Prop :=
  field_values s_transfer_encoding fs <> [] /\
  last (map coding_name (list_elems (field_values s_transfer_encoding fs))) [] <> s_chunked.

Definition InvalidCL (fs : list field) : Prop :=
  field_values s_transfer_encoding fs = [] /\
  field_values s_content_length fs <> [] /\
  ~ (exists n, cl_elems (field_values s_content_length fs) <> [] /\
       Forall (matches content_length) (cl_elems (field_values s_content_length fs)) /\
       Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length fs))).

Definition Must400 (x : bytes) : Prop :=
  exists m t minor fs x1, Head strict x (m, t, (1, minor)) fs x1 /\
    target_ok strict m t = true /\
    (host_ok minor fs = false \/ (host_ok minor fs = true /\ (TeNotFinal fs \/ InvalidCL fs))).

(** ** The statuses of a rejection

    RFC 9110 §15.5.1: 400 is the status for a request the server "cannot
    or will not process ... due to something that is perceived to be a
    client error (e.g., malformed request syntax, invalid request message
    framing ...)"; RFC 9112 names it for every framing error it treats.
    Besides 400 and the specific cases above, a rejection may carry:
    - 505 (RFC 9110 §15.6.6) when the request-line's major version is not
      one the server supports: the request-line is in and its major
      version is not 1;
    - 501 (RFC 9112 §6.1: "A server that receives a request message with
      a transfer coding it does not understand SHOULD respond with 501")
      when Transfer-Encoding ends in chunked but lists a coding sequence
      other than chunked alone (a server is not required to implement any
      other, nor chunked applied twice);
    - 417 (RFC 9110 §10.1.1: "A server that receives an Expect field value
      containing a member other than 100-continue MAY respond with a 417
      (Expectation Failed)");
    - 408 (RFC 9110 §15.5.9) while no complete request is in: a timeout is
      not a property of the bytes, so the relation allows it whenever the
      server is still waiting. *)
(** The start of a request: empty lines a profile may skip, then the
    request-line, without the header section that follows. *)
Inductive ReqStart (p : Profile) : bytes -> reqline -> bytes -> Prop :=
| RS_skip x x1 rl x' :
    skip_leading_empty p = true -> pline p PStart x = LOk [] x1 -> ReqStart p x1 rl x' ->
    ReqStart p x rl x'
| RS_line x c x1 rl :
    pline p PStart x = LOk c x1 -> ReqLine p c rl -> ReqStart p x rl x1.

(** The version is known once the request-line is in, so 505 needs no more
    than that. *)
Definition UnsupportedVersion (x : bytes) : Prop :=
  exists m t maj minor x1, ReqStart lenient_req x (m, t, (maj, minor)) x1 /\ maj <> 1.

Definition UnknownCoding (x : bytes) : Prop :=
  exists rl fs x1, Head lenient_req x rl fs x1 /\
    field_values s_transfer_encoding fs <> [] /\
    last (map coding_name (list_elems (field_values s_transfer_encoding fs))) [] = s_chunked /\
    map coding_name (list_elems (field_values s_transfer_encoding fs)) <> [s_chunked].

Definition ExpectOther (x : bytes) : Prop :=
  exists rl fs x1, Head lenient_req x rl fs x1 /\
    exists e, In e (list_elems (field_values s_expect fs)) /\ lower e <> s_100_continue.

(** ** When waiting is no longer allowed (validation V6)

    RFC 9112 §6.3 item 5: an invalid Content-Length is "an unrecoverable
    error"; §3.2, §5.1 and §6.3 require 400 for an invalid Host, whitespace
    before a colon, a Transfer-Encoding whose final coding is not chunked.
    A server that has received the whole header section can always tell
    whether the head is acceptable, so it may not wait forever on one that
    is not.  [HeadEnded x] says that [x] holds a complete header section:
    after any leading empty lines, a start-line and then field lines up to
    an empty line.  Lines are split at LF and a bare LF is accepted, the
    most generous reading, so a head ends here no later than for any
    profile.  [HeadValid x] says that the most lenient request profile
    accepts that head: request-line, fields, target, Host, Connection and
    the framing fields.  Content that can never complete is the subject
    of [BodyDead] below. *)
Inductive FieldsEnded : bytes -> Prop :=
| FE_end x x1 : next_line true x = LOk [] x1 -> FieldsEnded x
| FE_line x b c x1 : next_line true x = LOk (b :: c) x1 -> FieldsEnded x1 -> FieldsEnded x.

Inductive HeadEnded : bytes -> Prop :=
| HE_skip x x1 : next_line true x = LOk [] x1 -> HeadEnded x1 -> HeadEnded x
| HE_start x b c x1 : next_line true x = LOk (b :: c) x1 -> FieldsEnded x1 -> HeadEnded x.

Definition HeadValid (x : bytes) : Prop :=
  exists m t minor fs x1 f, Head lenient_req x (m, t, (1, minor)) fs x1 /\
    target_ok lenient_req m t = true /\ host_ok minor fs = true /\ conn_noctl fs = true /\
    Framing lenient_req minor fs f.

(** ** Semantic dead ends before the header section ends (V6, continued)

    Some checks need only part of the header section: the version and the
    request-target are known once the request-line is in, and a field
    line, once the next field line has begun, is final.  A second Host
    field line (RFC 9112 §3.2: more than one is invalid in any version),
    an invalid Host value, or a CTL in Connection make every completion
    invalid.  [FieldsSoFar p pos cur x fs]: the complete field lines at
    the front of [x], read as plain field lines (no obs-fold, no bare CR),
    flush [fs]; the last line read is still pending and is not in [fs]. *)
Inductive FieldsSoFar (p : Profile) (pos : Pos) : option (bytes * bytes) -> bytes -> list field -> Prop :=
| FS_stop cur x : FieldsSoFar p pos cur x []
| FS_field cur x x1 n r o fs :
    pline p pos x = LOk (n ++ COLON :: r) x1 -> matches field_name n -> ~ In CR r ->
    flush p pos cur = Some o ->
    FieldsSoFar p pos (Some (n, r)) x1 fs ->
    FieldsSoFar p pos cur x (o ++ fs).

Definition host_bad (fs : list field) : bool :=
  let vs := field_values s_host fs in
  (1 <? length vs) || negb (forallb (matchb host_value) vs).

(** The bytes so far are a strictly well-formed request-line followed by
    complete field lines, and already show a major version other than 1,
    a request-target no profile accepts, or bad Host or Connection
    fields. *)
Definition HeadEarlyBad (x : bytes) : Prop :=
  exists m t maj minor x1, ReqStart strict x (m, t, (maj, minor)) x1 /\
    (maj <> 1 \/ target_ok lenient_req m t = false \/
     exists fs, FieldsSoFar strict PFields None x1 fs /\ (host_bad fs = true \/ conn_noctl fs = false)).

(** ** Dead ends before the end of a line (validation V6, continued)

    Waiting is pointless once the bytes already received cannot be the
    start of any request.  The checks below need no more than the current
    partial line (or the bytes after a chunk's data): no completion of the
    line can pass that line's own check ([Viable.viable_spec] decides
    whether a prefix extends to a word of a rule).  Each is unrecoverable
    whatever follows.  A final CR may be the start of the CRLF that ends
    the line, so it is dropped ([strip1]), and a bare CR is read as SP
    ([norm]), as some profiles do and every rule below permits.
    - The request-line ([start_dead]): no extension is a request-line
      under the most lenient profile, [rl_rule]
      (e.g. a NUL, a TLS ClientHello, "GET /%zz", "GET / HTTP/1.1x").
    - A field line that does not start with whitespace ([name_dead]): the
      text up to the first colon is not the start of a field-name
      followed by optional whitespace and the colon (e.g. "a@b",
      "a b:").
    - A chunk-size line ([chunk_line_dead]): no extension is
      chunk-size chunk-ext (e.g. "zz", "1;=", "1 x").
    - After a chunk's data: CR LF (§7.1). *)
Definition strip1 (u : bytes) : bytes := match strip_cr u with Some y => y | None => u end.
Definition norm (u : bytes) : bytes := map (sub_byte CR SP) (strip1 u).

(** request-line = method SP request-target SP HTTP-version, with each
    separator widened to lenient whitespace (RFC 9112 §3). *)
Definition rl_rule : rule :=
  RSeq (RStar lenient_ws) (RSeq method_r (RSeq (RPlus lenient_ws) (RSeq request_target
    (RSeq (RPlus lenient_ws) (RSeq HTTP_version (RStar lenient_ws)))))).

Definition start_dead (u : bytes) : bool := negb (viable rl_rule (norm u)).

(** field-name, optional whitespace (some profiles accept it), colon. *)
Definition name_rule : rule := RSeq field_name (RSeq OWS (RChar COLON)).

Fixpoint upto_colon (u : bytes) : bytes :=
  match u with
  | [] => []
  | b :: u' => if byte_eqb b COLON then [COLON] else b :: upto_colon u'
  end.

Definition name_dead (u : bytes) : bool :=
  match u with
  | [] => false
  | b0 :: _ => negb (is_sp_htab b0) && negb (byte_eqb b0 CR) && negb (viable name_rule (upto_colon (norm u)))
  end.

Definition chunk_rule : rule := RSeq chunk_size chunk_ext.

Definition chunk_line_dead (u : bytes) : bool := negb (viable chunk_rule (norm u)).

(** Where the generous line reading ([next_line true], as in [HeadEnded])
    is inside a header section whose current partial line is dead. *)
Inductive FieldsDead : bytes -> Prop :=
| FD_here u : split_lf u = None -> name_dead u = true -> FieldsDead u
| FD_line x b c x1 : next_line true x = LOk (b :: c) x1 -> FieldsDead x1 -> FieldsDead x.

Inductive HeadDead : bytes -> Prop :=
| HD_here u : split_lf u = None -> start_dead u = true -> HeadDead u
| HD_skip x x1 : next_line true x = LOk [] x1 -> HeadDead x1 -> HeadDead x
| HD_fields x b c x1 : next_line true x = LOk (b :: c) x1 -> FieldsDead x1 -> HeadDead x.

(** Chunked content whose current chunk-size line is dead, or whose
    chunk data is followed by something other than CR. *)
Inductive ChunksDead : bytes -> Prop :=
| CD_line u : split_lf u = None -> chunk_line_dead u = true -> ChunksDead u
| CD_data x c x1 hs ext :
    next_line false x = LOk c x1 -> span is_hexdig c = (hs, ext) -> 0 < hex_value hs ->
    hex_value hs < length x1 -> nth (hex_value hs) x1 x00 <> CR -> ChunksDead x
| CD_chunk x c x1 hs ext d x2 :
    next_line false x = LOk c x1 -> span is_hexdig c = (hs, ext) -> 0 < hex_value hs ->
    length d = hex_value hs -> x1 = d ++ CR :: LF :: x2 -> ChunksDead x2 -> ChunksDead x.

Definition BodyDead (x : bytes) : Prop :=
  exists m t minor fs x1, Head lenient_req x (m, t, (1, minor)) fs x1 /\
    bytes_eqb m s_CONNECT = false /\ field_values s_transfer_encoding fs <> [] /\
    ChunksDead x1.

(** ** The RFC-level relation

    Rejections allowed whatever the input: a server's own limits on the
    request-target (414, RFC 9112 §3 "A server that receives a
    request-target longer than any URI it wishes to parse MUST respond
    with a 414"), on the header section (431, RFC 6585 §5, referenced from
    RFC 9110 §5.4 "A server that receives a request header field line,
    field value, or set of fields larger than it wishes to process MUST
    respond with an appropriate 4xx"), and on content (413, RFC 9110
    §15.5.14).  Those limits are the server's choice, so the relation
    cannot rule out any input for them. *)
Definition Allowed (x : bytes) (o : outcome) : Prop :=
  match o with
  | OAccept r rest close => Req lenient_req x r rest close
  | OReject status =>
      ((status = 400 \/ (status = 505 /\ UnsupportedVersion x) \/ (status = 501 /\ UnknownCoding x)) /\
       ~ (exists y r rest close, Req strict (x ++ y) r rest close) /\
       (Must400 x -> status = 400))
      \/ (status = 411 /\ LengthRequired x)
      \/ (status = 301 /\ BadRequestLine x)
      \/ (status = 400 /\ EmptyHost x)
      \/ (status = 501 /\ UnimplementedMethod x)
      \/ (status = 417 /\ ExpectOther x)
      \/ (status = 408 /\ ~ exists r rest close, Req strict x r rest close)
      \/ status = 413 \/ status = 414 \/ status = 431
  | ONeedMore =>
      (~ exists r rest close, Req strict x r rest close) /\ (HeadEnded x -> HeadValid x) /\
      ~ HeadDead x /\ ~ BodyDead x /\ ~ HeadEarlyBad x
  end.

(** The target's authority wins over Host (RFC 9112 §3.2.2). *)
Example effective_authority_absolute :
  effective_authority
    (mkRequest [x47; x45; x54]
       [x68; x74; x74; x70; x3a; x2f; x2f; x62; x2f]       (* http://b/ *)
       (1, 1) [([x48; x6f; x73; x74], [x61])] [] [])          (* Host: a *)
  = Some [x62].
Proof. reflexivity. Qed.

(** Without an http(s) authority in the target, Host gives it. *)
Lemma effective_authority_host r h :
  target_authority (req_target r) = None ->
  field_values s_host (req_fields r) = [h] ->
  effective_authority r = Some h.
Proof. intros E H. unfold effective_authority. rewrite E, H. reflexivity. Qed.

(** RFC 9112 §6.1: "If a Transfer-Encoding header field is present in a
    request message with HTTP/1.0 ... the recipient MUST treat the message
    as if the framing is faulty, even if a Content-Length is present, and
    close the connection after processing the message."  Validation V12
    asks whether "faulty framing" also forbids decoding the chunked body.
    Both readings agree on what decides smuggling: nothing that follows on
    the connection is read as a request.  [te_in_http10] is the
    decode-then-close reading; a profile without it rejects, the other
    reading.  Whichever a recipient takes, the connection closes. *)
Lemma framing_http10_forced p fs f :
  Framing p 0 fs f -> field_values s_transfer_encoding fs <> [] -> f = true.
Proof.
  intros H Hte. destruct H; [|contradiction..].
  rewrite Nat.eqb_refl, orb_true_r. reflexivity.
Qed.

Lemma body_http10_forced p fs x b tr x' f :
  Body p 0 fs x b tr x' f -> field_values s_transfer_encoding fs <> [] -> f = true.
Proof.
  intros H Hte. destruct H; [|contradiction..].
  rewrite Nat.eqb_refl, orb_true_r. reflexivity.
Qed.

Theorem te_http10_closes p x r rest close :
  Req p x r rest close -> snd (req_version r) = 0 ->
  field_values s_transfer_encoding (req_fields r) <> [] -> close = true.
Proof.
  intros H. inversion H as [x0 m t maj minor fs x1 body tr x' forced c Hh Hmaj Htg Hho Hco Hb Hc]; subst.
  cbn [req_version req_fields snd]. intros -> Hte.
  destruct close; [reflexivity|]. destruct (Hc eq_refl) as [Hf _].
  assert (Ht : forced = true).
  { unfold ReqBody in Hb. destruct (bytes_eqb m s_CONNECT).
    - destruct Hb as (_ & _ & _ & Hfr). exact (framing_http10_forced _ _ _ Hfr Hte).
    - exact (body_http10_forced _ _ _ _ _ _ _ Hb Hte). }
  congruence.
Qed.
