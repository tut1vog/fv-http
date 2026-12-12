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
      complete. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar.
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
}.

Definition strict : Profile :=
  mkProfile false false false false false false false false false false false false
            false false false false false false false false.
Definition lenient : Profile :=
  mkProfile true true true true true true true true true true true true
            true true true true true true true true.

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
  (ctl_trailer p = true -> ctl_trailer q = true).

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
Definition sub_byte (from to_ : byte) (b : byte) : byte := if byte_eqb b from then to_ else b.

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
    form a recipient may accept is a repetition of one value ("42, 42"), so
    every comma-separated piece must be a number: no empty elements. *)
Definition cl_elems (vals : list bytes) : list bytes :=
  map trim (flat_map (split_on COMMA) vals).

Definition coding_name (el : bytes) : bytes := lower (fst (span is_tchar el)).

Definition conn_options (fs : list field) : list bytes :=
  map lower (list_elems (field_values s_connection fs)).

(** RFC 9112 §9.3: persistence for a non-proxy server. *)
Definition persistent (minor : nat) (fs : list field) : bool :=
  negb (existsb (bytes_eqb s_close) (conn_options fs)) &&
  ((1 <=? minor) || existsb (bytes_eqb s_keep_alive) (conn_options fs)).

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
    Chunked p x body tr x' ->
    Body p minor fs x body tr x'
      (negb (is_nil_list (field_values s_content_length fs)) || (minor =? 0))
| B_length x n body x' :
    field_values s_transfer_encoding fs = [] ->
    cl_elems (field_values s_content_length fs) <> [] ->
    Forall (matches content_length) (cl_elems (field_values s_content_length fs)) ->
    Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length fs)) ->
    (1 < length (cl_elems (field_values s_content_length fs)) -> cl_duplicates p = true) ->
    x = body ++ x' -> length body = n ->
    Body p minor fs x body [] x' false
| B_none x :
    field_values s_transfer_encoding fs = [] ->
    field_values s_content_length fs = [] ->
    Body p minor fs x [] [] x false.

(** ** One request (RFC 9112 §2.1: HTTP-message, request direction) *)
Inductive Req (p : Profile) : bytes -> request -> bytes -> bool -> Prop :=
| R_intro x m t maj minor fs x1 body tr x' forced close :
    Head p x (m, t, (maj, minor)) fs x1 ->
    maj = 1 ->                         (* RFC 9112 §2.3: major version 1 *)
    host_ok minor fs = true ->
    Body p minor fs x1 body tr x' forced ->
    (* RFC 9112 §9.3: a connection may always be closed; it may stay open
       only if persistence applies and nothing forces a close. *)
    (close = false -> forced = false /\ persistent minor fs = true) ->
    Req p x (mkRequest m t (maj, minor) fs body tr) x' close.

(** ** The RFC-level relation *)
Definition Allowed (x : bytes) (o : outcome) : Prop :=
  match o with
  | OAccept r rest close => Req lenient x r rest close
  | OReject status =>
      400 <= status <= 599 /\
      ~ exists y r rest close, Req strict (x ++ y) r rest close
  | ONeedMore => ~ exists r rest close, Req strict x r rest close
  end.
