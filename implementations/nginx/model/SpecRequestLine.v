(** * ngx_http_parse_request_line: a model of the C code

    Independent of C, CompCert and VST.  Bytes are their unsigned values
    (a [Z] in [0,255]); pointers into the buffer are offsets.

    C contract (nginx-1.31.10, src/http/ngx_http_parse.c):
      ngx_int_t ngx_http_parse_request_line(ngx_http_request_t *r,
                                            ngx_buf_t *b);
    Parses the request line [METHOD URI HTTP/x.y] in [b->pos .. b->last),
    resuming from [r->state] and the fields of [*r] written by earlier
    calls.  It returns
      NGX_OK (0)       after the LF; [b->pos] is past it, [r->state = 0];
      NGX_AGAIN (-2)   the buffer ended; [b->pos = b->last], state saved;
      10, 11, 12       NGX_HTTP_PARSE_INVALID_METHOD / _REQUEST / _VERSION;
                       [b->pos] and [r->state] are NOT written;
      13               NGX_HTTP_PARSE_INVALID_09_METHOD: the line is complete
                       ([b->pos] and [r->state] written as for NGX_OK), but
                       it has no version and the method is not GET.

    [step] is one iteration of the loop on the byte at offset [k], [run]
    folds it over the buffer, [finish] is the code after the loop and after
    [done:], [parse] is a call.  [Verif_request_line.v] proves that the C
    code computes exactly [parse].

    This file: the model, the chunking results ([parse_concat],
    [feed_concat], [split_error_differs], [again_start]), where the stored
    pointers are ([parse_ptrs]) and examples.  The properties of an accepted
    line are in [SpecRequestLineProps.v]. *)

From Stdlib Require Import String Ascii ZArith List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Definition NGX_OK : Z := 0.
Definition NGX_AGAIN : Z := -2.
Definition INVALID_METHOD : Z := 10.
Definition INVALID_REQUEST : Z := 11.
Definition INVALID_VERSION : Z := 12.
Definition INVALID_09_METHOD : Z := 13.

(** [NGX_HTTP_GET] ... [NGX_HTTP_CONNECT], and [NGX_HTTP_UNKNOWN], the value
    [ngx_http_alloc_request] gives [r->method]. *)
Definition M_UNKNOWN : Z := 1.
Definition M_GET : Z := 2.
Definition M_HEAD : Z := 4.
Definition M_POST : Z := 8.
Definition M_PUT : Z := 16.
Definition M_DELETE : Z := 32.
Definition M_MKCOL : Z := 64.
Definition M_COPY : Z := 128.
Definition M_MOVE : Z := 256.
Definition M_OPTIONS : Z := 512.
Definition M_PROPFIND : Z := 1024.
Definition M_PROPPATCH : Z := 2048.
Definition M_LOCK : Z := 4096.
Definition M_UNLOCK : Z := 8192.
Definition M_PATCH : Z := 16384.
Definition M_TRACE : Z := 32768.
Definition M_CONNECT : Z := 65536.

Definition str (s : string) : list Z :=
  map (fun c => Z.of_N (N_of_ascii c)) (list_ascii_of_string s).

(** ** States and fields *)

Inductive sst :=
  | QStart | QMethod | QSpUri | QSchema | QSchemaSl | QSchemaSlSl | QSpHost | QHostStart
  | QHost | QHostEnd | QIpLit | QPortStart | QPort | QAfterSlash | QCheckUri | QUri
  | QHttp09 | QH | QHT | QHTT | QHTTP | QFirstMajor | QMajor | QFirstMinor | QMinor
  | QSpAfterDigit | QAlmost.

(** The C enum values of [state]. *)
Definition sst_code (q : sst) : Z :=
  match q with
  | QStart => 0 | QMethod => 1 | QSpUri => 2 | QSchema => 3 | QSchemaSl => 4
  | QSchemaSlSl => 5 | QSpHost => 6 | QHostStart => 7 | QHost => 8 | QHostEnd => 9
  | QIpLit => 10 | QPortStart => 11 | QPort => 12 | QAfterSlash => 13 | QCheckUri => 14
  | QUri => 15 | QHttp09 => 16 | QH => 17 | QHT => 18 | QHTT => 19 | QHTTP => 20
  | QFirstMajor => 21 | QMajor => 22 | QFirstMinor => 23 | QMinor => 24
  | QSpAfterDigit => 25 | QAlmost => 26
  end.

(** A pointer field of [*r]: not written and of unknown value ([PKeep]),
    NULL, or the address of the byte at an offset of the buffer. *)
Inductive pv := PKeep | PNull | PAt (z : Z).

(** Everything the function keeps between two bytes.  A flag is [true]
    when it is 1; [false] means that it has not been set. *)
Record st := St {
  s_q : sst;          (* the local [state] *)
  s_method : Z;       (* r->method *)
  s_major : Z;        (* r->http_major *)
  s_minor : Z;        (* r->http_minor *)
  s_rs : pv;          (* r->request_start *)
  s_me : pv;          (* r->method_end *)
  s_ss : pv;          (* r->schema_start *)
  s_se : pv;          (* r->schema_end *)
  s_hs : pv;          (* r->host_start *)
  s_he : pv;          (* r->host_end *)
  s_us : pv;          (* r->uri_start *)
  s_ue : pv;          (* r->uri_end *)
  s_ux : pv;          (* r->uri_ext *)
  s_as : pv;          (* r->args_start *)
  s_re : pv;          (* r->request_end *)
  s_hp : pv;          (* r->http_protocol.data *)
  s_cx : bool;        (* r->complex_uri *)
  s_qu : bool;        (* r->quoted_uri *)
  s_pl : bool;        (* r->plus_in_uri *)
  s_em : bool         (* r->empty_path_in_uri *)
}.

Definition set_q (s : st) (q : sst) : st :=
  St q (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_method (s : st) (x : Z) : st :=
  St (s_q s) x (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_major (s : st) (x : Z) : st :=
  St (s_q s) (s_method s) x (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_minor (s : st) (x : Z) : st :=
  St (s_q s) (s_method s) (s_major s) x (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_rs (s : st) (x : pv) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) x (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_me (s : st) (x : pv) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) x (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_ss (s : st) (x : pv) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) x (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_se (s : st) (x : pv) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) x (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_hs (s : st) (x : pv) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) x (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_he (s : st) (x : pv) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) x
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_us (s : st) (x : pv) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     x (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_ue (s : st) (x : pv) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) x (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_ux (s : st) (x : pv) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) x (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_as (s : st) (x : pv) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) x (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_re (s : st) (x : pv) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) x (s_hp s) (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_hp (s : st) (x : pv) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) x (s_cx s) (s_qu s) (s_pl s) (s_em s).
Definition set_cx (s : st) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) true (s_qu s) (s_pl s) (s_em s).
Definition set_qu (s : st) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) true (s_pl s) (s_em s).
Definition set_pl (s : st) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) true (s_em s).
Definition set_em (s : st) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (s_rs s) (s_me s) (s_ss s) (s_se s) (s_hs s) (s_he s)
     (s_us s) (s_ue s) (s_ux s) (s_as s) (s_re s) (s_hp s) (s_cx s) (s_qu s) (s_pl s) true.

(** ** Character classes *)

Definition is_upper (c : Z) : bool := (65 <=? c) && (c <=? 90).
Definition is_alpha (c : Z) : bool := is_upper c || ((97 <=? c) && (c <=? 122)).
Definition is_digit (c : Z) : bool := (48 <=? c) && (c <=? 57).
(** [(ch < 'A' || ch > 'Z') && ch != '_' && ch != '-'] is its negation. *)
Definition is_mchar (c : Z) : bool := is_upper c || (c =? 95) || (c =? 45).
(** [ch < 0x20 || ch == 0x7f] *)
Definition is_ctl (c : Z) : bool := (c <? 32) || (c =? 127).

(** The static [usual] table (the non-Windows one), and the test
    [usual[ch >> 5] & (1U << (ch & 0x1f))]. *)
Definition usual_tbl : list Z :=
  [0; 2147432406; 4294967295; 2147483647; 4294967295; 4294967295; 4294967295; 4294967295].
Definition is_usual (c : Z) : bool := Z.testbit (nth (Z.to_nat (c / 32)) usual_tbl 0) (c mod 32).

(** What the table says: every byte is usual except the control
    characters, space, [#], [%], [+], [.], [/], [?] and DEL. *)
Definition unusual (c : Z) : bool :=
  (c <? 32) || (c =? 32) || (c =? 35) || (c =? 37) || (c =? 43) || (c =? 46) || (c =? 47)
  || (c =? 63) || (c =? 127).

Lemma usual_spec c : 0 <= c <= 255 -> is_usual c = negb (unusual c).
Proof.
  intro H.
  assert (E : forallb (fun c => Bool.eqb (is_usual c) (negb (unusual c)))
                      (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in E.
  apply Bool.eqb_prop, E. replace c with (Z.of_nat (Z.to_nat c)) by lia.
  apply in_map, in_seq. lia.
Qed.

(** ** The method *)

Fixpoint leqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (x =? y) && leqb a' b'
  | _, _ => false
  end.

Lemma leqb_eq a b : leqb a b = true <-> a = b.
Proof.
  revert b. induction a as [|x a IH]; destruct b as [|y b]; simpl; split; intro H;
    try discriminate; auto.
  - apply andb_true_iff in H. destruct H as [H1 H2]. apply Z.eqb_eq in H1. apply IH in H2.
    congruence.
  - injection H as -> ->. rewrite Z.eqb_refl. apply IH. reflexivity.
Qed.

Local Open Scope string_scope.
Definition methods : list (list Z * Z) :=
  [ (str "GET", M_GET); (str "PUT", M_PUT); (str "POST", M_POST); (str "COPY", M_COPY);
    (str "MOVE", M_MOVE); (str "LOCK", M_LOCK); (str "HEAD", M_HEAD); (str "MKCOL", M_MKCOL);
    (str "PATCH", M_PATCH); (str "TRACE", M_TRACE); (str "DELETE", M_DELETE);
    (str "UNLOCK", M_UNLOCK); (str "OPTIONS", M_OPTIONS); (str "CONNECT", M_CONNECT);
    (str "PROPFIND", M_PROPFIND); (str "PROPPATCH", M_PROPPATCH) ].
Local Close Scope string_scope.

Fixpoint lookup (l : list Z) (tbl : list (list Z * Z)) : option Z :=
  match tbl with
  | [] => None
  | (n, v) :: t => if leqb l n then Some v else lookup l t
  end.

(** The value stored in [r->method] for the method bytes [l]; [None]: the
    field is not written. *)
Definition method_of (l : list Z) : option Z := lookup l methods.

(** The bytes [request_start .. p) of the buffer [bs]. *)
Definition mbytes (bs : list Z) (rs : pv) (k : Z) : list Z :=
  match rs with
  | PAt a => firstn (Z.to_nat (k - a)) (skipn (Z.to_nat a) bs)
  | _ => []
  end.

(** ** One byte *)

(** Result of one iteration on the byte at offset [k]: go on, [goto done],
    or [return rc] (10, 11 or 12); each with the fields as they are then.
    After [RErr] the component [s_q] has no meaning: [r->state] is not
    written. *)
Inductive res := RCont (s : st) | RDone (s : st) | RErr (rc : Z) (s : st).

(** [r->schema_end + d].  The C code computes it only when [r->schema_end]
    points into the buffer ([safe] below); otherwise the model's value has
    no meaning. *)
Definition padd (p : pv) (d : Z) : pv :=
  match p with PAt e => PAt (e + d) | x => x end.

(** After [r->host_end = p] (already in [s]): the inner switch of
    [sw_host_end] and [sw_port]. *)
Definition after_host (k : Z) (s : st) (c : Z) : res :=
  if c =? 47 then RCont (set_q (set_us s (PAt k)) QAfterSlash)
  else if c =? 63 then RCont (set_q (set_em (set_as (set_us s (PAt k)) (PAt (k + 1)))) QUri)
  else if c =? 32
  then RCont (set_q (set_ue (set_us s (padd (s_se s) 1)) (padd (s_se s) 2)) QHttp09)
  else RErr INVALID_REQUEST s.

(** The code of [case sw_host_end]. *)
Definition host_end (k : Z) (s : st) (c : Z) : res :=
  if c =? 58 then RCont (set_q s QPortStart)
  else
    let s1 := set_he s (PAt k) in
    if s_method s =? M_CONNECT then RErr INVALID_REQUEST s1 else after_host k s1 c.

(** The code of [case sw_host], which falls through to [sw_host_end]. *)
Definition host (k : Z) (s : st) (c : Z) : res :=
  if is_alpha c || is_digit c || (c =? 46) || (c =? 45) then RCont (set_q s QHost)
  else host_end k s c.

(** The code of [case sw_host_start], which falls through to [sw_host]. *)
Definition host_start (k : Z) (s : st) (c : Z) : res :=
  let s1 := set_hs s (PAt k) in
  if c =? 91 then RCont (set_q s1 QIpLit) else host k s1 c.

(** The code of [case sw_port]. *)
Definition port (k : Z) (s : st) (c : Z) : res :=
  if is_digit c then RCont s
  else
    let s1 := set_he s (PAt k) in
    if s_method s =? M_CONNECT
    then (if c =? 32 then RCont (set_q s1 QHttp09) else RErr INVALID_REQUEST s1)
    else after_host k s1 c.

(** The code of [case sw_port_start] ([state = sw_port], then a digit, or
    for CONNECT [return 11]), which falls through to [sw_port].  There the
    byte is not a digit and the method is not CONNECT, so [port] goes on
    with [after_host] ([port_start_port]). *)
Definition port_start (k : Z) (s : st) (c : Z) : res :=
  let s1 := set_q s QPort in
  if is_digit c then RCont s1
  else if s_method s =? M_CONNECT then RErr INVALID_REQUEST s1
  else after_host k (set_he s1 (PAt k)) c.

Lemma port_start_port k s c :
  is_digit c = false -> s_method s <> M_CONNECT -> port_start k s c = port k (set_q s QPort) c.
Proof.
  intros D M. unfold port_start, port. rewrite D. cbn [s_method set_q].
  apply Z.eqb_neq in M. rewrite M. reflexivity.
Qed.

(** [case ' ':], [case CR:] and [case LF:] of the three URI states. *)
Definition uri_end (k : Z) (s : st) (c : Z) (other : res) : res :=
  if c =? 32 then RCont (set_q (set_ue s (PAt k)) QHttp09)
  else if c =? 13 then RCont (set_q (set_minor (set_ue s (PAt k)) 9) QAlmost)
  else if c =? 10 then RDone (set_minor (set_ue s (PAt k)) 9)
  else other.

Definition step (bs : list Z) (k : Z) (s : st) (c : Z) : res :=
  match s_q s with
  | QStart =>
      let s1 := set_rs s (PAt k) in
      if (c =? 13) || (c =? 10) then RCont s1
      else if negb (is_mchar c) then RErr INVALID_METHOD s1
      else RCont (set_q s1 QMethod)
  | QMethod =>
      if c =? 32 then
        let s1 := set_me s (PAt (k - 1)) in
        match method_of (mbytes bs (s_rs s) k) with
        | Some x => RCont (set_q (set_method s1 x) (if x =? M_CONNECT then QSpHost else QSpUri))
        | None => RCont (set_q s1 QSpUri)
        end
      else if negb (is_mchar c) then RErr INVALID_METHOD s
      else RCont s
  | QSpUri =>
      if c =? 47 then RCont (set_q (set_us s (PAt k)) QAfterSlash)
      else if is_alpha c then RCont (set_q (set_ss s (PAt k)) QSchema)
      else if c =? 32 then RCont s
      else RErr INVALID_REQUEST s
  | QSchema =>
      if is_alpha c then RCont s
      else if is_digit c || (c =? 43) || (c =? 45) || (c =? 46) then RCont s
      else if c =? 58 then RCont (set_q (set_se s (PAt k)) QSchemaSl)
      else RErr INVALID_REQUEST s
  | QSchemaSl => if c =? 47 then RCont (set_q s QSchemaSlSl) else RErr INVALID_REQUEST s
  | QSchemaSlSl => if c =? 47 then RCont (set_q s QHostStart) else RErr INVALID_REQUEST s
  | QSpHost => if c =? 32 then RCont s else host_start k s c
  | QHostStart => host_start k s c
  | QHost => host k s c
  | QHostEnd => host_end k s c
  | QIpLit =>
      if is_digit c || is_alpha c then RCont s
      else if c =? 58 then RCont s
      else if c =? 93 then RCont (set_q s QHostEnd)
      else if (c =? 45) || (c =? 46) || (c =? 95) || (c =? 126) then RCont s
      else if (c =? 33) || (c =? 36) || (c =? 38) || (c =? 39) || (c =? 40) || (c =? 41)
              || (c =? 42) || (c =? 43) || (c =? 44) || (c =? 59) || (c =? 61) then RCont s
      else RErr INVALID_REQUEST s
  | QPortStart => port_start k s c
  | QPort => port k s c
  | QAfterSlash =>
      if is_usual c then RCont (set_q s QCheckUri)
      else uri_end k s c
        (if (c =? 46) || (c =? 47) || (c =? 35) then RCont (set_q (set_cx s) QUri)
         else if c =? 37 then RCont (set_q (set_qu s) QUri)
         else if c =? 63 then RCont (set_q (set_as s (PAt (k + 1))) QUri)
         else if c =? 43 then RCont (set_pl s)
         else if is_ctl c then RErr INVALID_REQUEST s
         else RCont (set_q s QCheckUri))
  | QCheckUri =>
      if is_usual c then RCont s
      else if c =? 47 then RCont (set_q (set_ux s PNull) QAfterSlash)
      else if c =? 46 then RCont (set_ux s (PAt (k + 1)))
      else uri_end k s c
        (if c =? 37 then RCont (set_q (set_qu s) QUri)
         else if c =? 63 then RCont (set_q (set_as s (PAt (k + 1))) QUri)
         else if c =? 35 then RCont (set_q (set_cx s) QUri)
         else if c =? 43 then RCont (set_pl s)
         else if is_ctl c then RErr INVALID_REQUEST s
         else RCont s)
  | QUri =>
      if is_usual c then RCont s
      else uri_end k s c
        (if c =? 35 then RCont (set_cx s)
         else if is_ctl c then RErr INVALID_REQUEST s
         else RCont s)
  | QHttp09 =>
      if c =? 32 then RCont s
      else if c =? 13 then RCont (set_q (set_minor s 9) QAlmost)
      else if c =? 10 then RDone (set_minor s 9)
      else if c =? 72 then RCont (set_q (set_hp s (PAt k)) QH)
      else RErr INVALID_REQUEST s
  | QH => if c =? 84 then RCont (set_q s QHT) else RErr INVALID_REQUEST s
  | QHT => if c =? 84 then RCont (set_q s QHTT) else RErr INVALID_REQUEST s
  | QHTT => if c =? 80 then RCont (set_q s QHTTP) else RErr INVALID_REQUEST s
  | QHTTP =>
      if c =? 47
      then RCont (set_q (if s_method s =? M_CONNECT
                         then set_ue (set_us s (PAt k)) (PAt (k + 1)) else s) QFirstMajor)
      else RErr INVALID_REQUEST s
  | QFirstMajor =>
      if (c <? 49) || (57 <? c) then RErr INVALID_REQUEST s
      else
        let s1 := set_major s (c - 48) in
        if 1 <? c - 48 then RErr INVALID_VERSION s1 else RCont (set_q s1 QMajor)
  | QMajor =>
      if c =? 46 then RCont (set_q s QFirstMinor)
      else if negb (is_digit c) then RErr INVALID_REQUEST s
      else
        (* stored in a 16-bit field *)
        let s1 := set_major s ((s_major s * 10 + (c - 48)) mod 65536) in
        if 1 <? s_major s1 then RErr INVALID_VERSION s1 else RCont s1
  | QFirstMinor =>
      if negb (is_digit c) then RErr INVALID_REQUEST s
      else RCont (set_q (set_minor s (c - 48)) QMinor)
  | QMinor =>
      if c =? 13 then RCont (set_q s QAlmost)
      else if c =? 10 then RDone s
      else if c =? 32 then RCont (set_q s QSpAfterDigit)
      else if negb (is_digit c) then RErr INVALID_REQUEST s
      else if 99 <? s_minor s then RErr INVALID_REQUEST s
      else RCont (set_minor s (s_minor s * 10 + (c - 48)))
  | QSpAfterDigit =>
      if c =? 32 then RCont s
      else if c =? 13 then RCont (set_q s QAlmost)
      else if c =? 10 then RDone s
      else RErr INVALID_REQUEST s
  | QAlmost =>
      let s1 := set_re s (PAt (k - 1)) in
      if c =? 10 then RDone s1 else RErr INVALID_REQUEST s1
  end.

(** ** The loop and the call *)

(** How the loop ends.  [OAgain k s]: the buffer ended at offset [k];
    [ODone k s]: [goto done] at the LF at [k]; [OErr rc s]: [return rc]. *)
Inductive out := OAgain (k : Z) (s : st) | ODone (k : Z) (s : st) | OErr (rc : Z) (s : st).

Fixpoint run (bs : list Z) (k : Z) (l : list Z) (s : st) : out :=
  match l with
  | [] => OAgain k s
  | c :: l' =>
      match step bs k s c with
      | RCont s' => run bs (k + 1) l' s'
      | RDone s' => ODone k s'
      | RErr rc s' => OErr rc s'
      end
  end.

(** What a call leaves behind.  For [r_pos], [r_state] and [r_version],
    [None] means the field is not written.  [r_st] holds the other fields;
    its [s_q] is the state a later call on the same line resumes from
    (after NGX_AGAIN). *)
Record result := Result {
  r_rc : Z;
  r_pos : option Z;        (* b->pos, as an offset *)
  r_state : option Z;      (* r->state *)
  r_st : st;
  r_version : option Z     (* r->http_version *)
}.

(** The code after the loop, and the code after [done:]. *)
Definition finish (o : out) : result :=
  match o with
  | OAgain k s => Result NGX_AGAIN (Some k) (Some (sst_code (s_q s))) s None
  | ODone k s =>
      let s1 := set_q (match s_re s with PNull => set_re s (PAt k) | _ => s end) QStart in
      let v := s_major s * 1000 + s_minor s in
      Result (if (v =? 9) && negb (s_method s =? M_GET) then INVALID_09_METHOD else NGX_OK)
             (Some (k + 1)) (Some 0) s1 (Some v)
  | OErr rc s => Result rc None None s None
  end.

(** The call on buffer [bs] with [b->pos] at offset [pos] and saved fields [s0]. *)
Definition parse (bs : list Z) (pos : Z) (s0 : st) : result :=
  finish (run bs pos (skipn (Z.to_nat pos) bs) s0).

(** What the caller sees in [b->pos] and [r->state] after the call. *)
Definition pos_after (pos : Z) (r : result) : Z :=
  match r_pos r with Some k => k | None => pos end.
Definition state_after (q0 : sst) (r : result) : Z :=
  match r_state r with Some z => z | None => sst_code q0 end.

(** ** What the C code needs from its caller *)

Definition hostish (q : sst) : bool :=
  match q with
  | QSchemaSl | QSchemaSlSl | QSpHost | QHostStart | QHost | QHostEnd | QIpLit | QPortStart
  | QPort => true
  | _ => false
  end.

Definition M64 : Z := 18446744073709551616.

(** [safe n k s]: with [b->pos] at offset [k] of [n] bytes, the fields the
    function reads are usable:
    - [r->http_major] and [r->http_minor] are 16-bit, [r->method] 64-bit;
    - in [sw_method], [r->request_start] points into the buffer before
      [b->pos] (the function reads the method bytes from there);
    - in the states between the scheme and the URI, the method is CONNECT
      or [r->schema_end] points into the buffer before [b->pos] (the
      function forms [r->schema_end + 2]);
    - in [sw_almost_done] one byte has been consumed ([p - 1]);
    - [r->request_end] is NULL or points into the buffer (it is compared
      with NULL).
    nginx keeps all of this from call to call ([step_safe]), also when it
    moves the request line to a larger buffer
    (ngx_http_alloc_large_header_buffer copies [request_start .. pos) and
    relocates the pointers). *)
Definition safe (n k : Z) (s : st) : Prop :=
  0 <= s_major s <= 65535 /\ 0 <= s_minor s <= 65535 /\ 0 <= s_method s < M64 /\
  (s_q s = QMethod -> exists a, s_rs s = PAt a /\ 0 <= a < k) /\
  (hostish (s_q s) = true -> s_method s = M_CONNECT \/ exists e, s_se s = PAt e /\ 0 <= e < k) /\
  (s_q s = QAlmost -> 1 <= k) /\
  match s_re s with PKeep => False | PNull => True | PAt e => 0 <= e <= n end.

Ltac zb :=
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
  | H : (_ && _) = false |- _ => apply andb_false_iff in H
  | H : (_ || _) = true |- _ => apply orb_true_iff in H
  | H : (_ || _) = false |- _ => apply orb_false_iff in H; destruct H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : negb _ = false |- _ => apply negb_false_iff in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  end.

Ltac st_simpl :=
  cbn [s_q s_method s_major s_minor s_rs s_me s_ss s_se s_hs s_he s_us s_ue s_ux s_as s_re s_hp
       s_cx s_qu s_pl s_em
       set_q set_method set_major set_minor set_rs set_me set_ss set_se set_hs set_he set_us
       set_ue set_ux set_as set_re set_hp set_cx set_qu set_pl set_em sst_code hostish] in *.

(** Split on every [if] of a [step] result in hypothesis [S]. *)
Ltac step_cases S :=
  repeat match type of S with
  | context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E
  | context [match ?o with Some _ => _ | None => _ end] => let E := fresh "E" in destruct o eqn:E
  end.

Lemma method_of_range l x : method_of l = Some x -> 0 <= x < M64.
Proof.
  unfold method_of, methods. cbn [lookup].
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  intro E; try discriminate; injection E as <-; unfold M64; cbv; split; congruence.
Qed.

Local Ltac unfold_step :=
  unfold step, port_start, port, uri_end, host_start, host, host_end, after_host.

Lemma step_safe bs n k s c s' :
  0 <= c <= 255 -> 0 <= k < n -> safe n k s -> step bs k s c = RCont s' -> safe n (k + 1) s'.
Proof.
  intros Hc Hk (Hmj & Hmn & Hmt & Hrs & Hse & Hal & Hre) S.
  unfold safe. revert S. unfold_step.
  destruct (s_q s) eqn:Q; intro S; step_cases S; try discriminate S; injection S as <-;
    st_simpl; zb; unfold is_digit in *; zb;
    try (apply method_of_range in E0);
    try specialize (Hrs eq_refl); try specialize (Hse eq_refl); try specialize (Hal eq_refl);
    repeat match goal with |- _ /\ _ => split end;
    try (intro; discriminate); try lia; try exact Hre; try (intros _; lia);
    try (destruct (s_re s); try contradiction; lia);
    try (intros _; destruct Hrs as (a & Ha & Ha'); exists a; split; [exact Ha | lia]);
    try (intros _; eexists; split; [reflexivity | lia]);
    try (intros _; destruct Hse as [Hc'|(e & He & He')];
         [left; exact Hc' | right; exists e; split; [exact He | lia]]);
    try (intros _; right; eexists; split; [reflexivity | lia]);
    try (intros _; left; lia).
  all: try (rewrite Q in *; st_simpl; try discriminate).
  all: try (pose proof (Z.mod_pos_bound (s_major s * 10 + (c - 48)) 65536 ltac:(lia)); lia).
Qed.

(** ** Chunking *)

Lemma run_app bs k l1 l2 s :
  run bs k (l1 ++ l2) s =
  match run bs k l1 s with OAgain k' s' => run bs k' l2 s' | o => o end.
Proof.
  revert k s. induction l1 as [|c l1 IH]; intros k s; simpl; [reflexivity|].
  destruct (step bs k s c); auto.
Qed.

Lemma run_pos bs k l s :
  match run bs k l s with
  | OAgain k' _ => k' = k + Z.of_nat (length l)
  | ODone k' _ => k <= k' < k + Z.of_nat (length l)
  | OErr _ _ => True
  end.
Proof.
  revert k s. induction l as [|c l IH]; intros k s; simpl; [lia|].
  destruct (step bs k s c) eqn:S; auto; [|lia].
  specialize (IH (k + 1) s0). destruct (run bs (k + 1) l s0); auto; lia.
Qed.

Lemma skipn_app_exact (l1 l2 : list Z) : skipn (length l1) (l1 ++ l2) = l2.
Proof. induction l1; simpl; auto. Qed.

Lemma skipn_app_le (n : nat) (l1 l2 : list Z) :
  (n <= length l1)%nat -> skipn n (l1 ++ l2) = skipn n l1 ++ l2.
Proof.
  revert l1. induction n as [|n IH]; intros l1 H; simpl; [reflexivity|].
  destruct l1 as [|a l1]; simpl in *; [lia|]. apply IH. lia.
Qed.

(** In [sw_method] the function looks back at the bytes from
    [r->request_start]; [mok k s] says that they are in the buffer before
    offset [k].  It follows from [safe]. *)
Definition mok (k : Z) (s : st) : Prop :=
  s_q s = QMethod -> match s_rs s with PAt a => 0 <= a <= k | _ => True end.

Lemma safe_mok n k s : safe n k s -> mok k s.
Proof.
  intros (_ & _ & _ & H & _) Q. destruct (H Q) as (a & -> & ?). lia.
Qed.

Lemma step_mok bs k s c s' : 0 <= k -> mok k s -> step bs k s c = RCont s' -> mok (k + 1) s'.
Proof.
  intros Hk M S. unfold mok. revert S. unfold_step.
  destruct (s_q s) eqn:Q; intro S; step_cases S; try discriminate S; injection S as <-;
    st_simpl; try (intro; discriminate); try (intros _; lia);
    try (rewrite Q; intro; discriminate).
  intros _. specialize (M Q). destruct (s_rs s); auto. lia.
Qed.

Lemma firstn_skipn_app (a b : nat) (l1 l2 : list Z) :
  (a + b <= length l1)%nat -> firstn b (skipn a (l1 ++ l2)) = firstn b (skipn a l1).
Proof.
  intro H. rewrite skipn_app_le by lia. rewrite firstn_app.
  replace (b - length (skipn a l1))%nat with 0%nat by (rewrite length_skipn; lia).
  simpl. apply app_nil_r.
Qed.

(** A byte in front of the end of [l1] is handled the same whatever
    follows [l1] in the buffer. *)
Lemma step_app l1 l2 k s c :
  0 <= k <= Z.of_nat (length l1) -> mok k s -> step (l1 ++ l2) k s c = step l1 k s c.
Proof.
  intros Hk M. unfold step. destruct (s_q s) eqn:Q; try reflexivity.
  specialize (M Q). unfold mbytes. destruct (s_rs s) as [| |a]; try reflexivity.
  rewrite firstn_skipn_app by lia. reflexivity.
Qed.

Lemma run_app_buf l1 l2 l k s :
  0 <= k -> k + Z.of_nat (length l) <= Z.of_nat (length l1) -> mok k s ->
  run (l1 ++ l2) k l s = run l1 k l s.
Proof.
  revert k s. induction l as [|c l IH]; intros k s Hk Hl M; simpl; [reflexivity|].
  simpl length in Hl. rewrite Nat2Z.inj_succ in Hl.
  rewrite step_app by (auto; lia).
  destruct (step l1 k s c) eqn:S; auto.
  apply IH; try lia. eapply step_mok; eauto.
Qed.

Lemma run_mok bs l k s k' s' :
  0 <= k -> mok k s -> run bs k l s = OAgain k' s' -> mok k' s'.
Proof.
  revert k s. induction l as [|c l IH]; intros k s Hk M; simpl.
  - intro E. injection E as <- <-. exact M.
  - destruct (step bs k s c) eqn:S; try discriminate.
    apply IH; [lia|]. eapply step_mok; eauto.
Qed.

(** The first call sees [l1], returns NGX_AGAIN and saves [s1]; the second
    call sees the same buffer with [l2] appended and starts where the first
    stopped.  Its result is the result of one call on [l1 ++ l2].  A first
    call that does not return NGX_AGAIN has the result of one call on
    [l1 ++ l2] already: the bytes after the line are not read. *)
Theorem parse_concat l1 l2 pos s0 :
  0 <= pos <= Z.of_nat (length l1) -> mok pos s0 ->
  parse (l1 ++ l2) pos s0 =
  match run l1 pos (skipn (Z.to_nat pos) l1) s0 with
  | OAgain k1 s1 => parse (l1 ++ l2) (Z.of_nat (length l1)) s1
  | o => finish o
  end.
Proof.
  intros H M. unfold parse.
  rewrite skipn_app_le by lia. rewrite run_app.
  rewrite run_app_buf by (auto; try lia; rewrite length_skipn; lia).
  destruct (run l1 pos (skipn (Z.to_nat pos) l1) s0) as [k1 s1| |] eqn:E; auto.
  pose proof (run_pos l1 pos (skipn (Z.to_nat pos) l1) s0) as P. rewrite E in P.
  rewrite length_skipn in P.
  rewrite Nat2Z.id, skipn_app_exact. f_equal. f_equal. lia.
Qed.

(** After the first call ([NGX_AGAIN]) the caller sees [b->pos] at the end
    of [l1] and the saved state in [r->state]. *)
Lemma parse_again l1 pos s0 k1 s1 :
  0 <= pos <= Z.of_nat (length l1) ->
  run l1 pos (skipn (Z.to_nat pos) l1) s0 = OAgain k1 s1 ->
  parse l1 pos s0 = Result NGX_AGAIN (Some (Z.of_nat (length l1))) (Some (sst_code (s_q s1))) s1 None.
Proof.
  intros H E. unfold parse. rewrite E. simpl.
  pose proof (run_pos l1 pos (skipn (Z.to_nat pos) l1) s0) as P. rewrite E in P.
  rewrite length_skipn in P. f_equal. f_equal. lia.
Qed.

(** No transition leads back to [sw_start]. *)
Lemma step_not_start bs k s c s' :
  s_q s <> QStart -> step bs k s c = RCont s' -> s_q s' <> QStart.
Proof.
  intro N. unfold_step.
  destruct (s_q s) eqn:Q; try contradiction; intro S; step_cases S; try discriminate S;
    injection S as <-; st_simpl; try rewrite Q; discriminate.
Qed.

(** In [sw_start] only CR and LF keep the state. *)
Lemma step_start_stays bs k s c s' :
  s_q s = QStart -> step bs k s c = RCont s' -> s_q s' = QStart -> c = 13 \/ c = 10.
Proof.
  intros Q. unfold step. rewrite Q. intro S. step_cases S; try discriminate S; injection S as <-.
  - intros _. apply orb_true_iff in E. destruct E as [E|E]; apply Z.eqb_eq in E; auto.
  - st_simpl. discriminate.
Qed.

(** [r->state == 0] after NGX_AGAIN means that the call started in
    [sw_start] and consumed nothing but CR and LF.  The caller relies on
    this: when the buffer is full and [r->state == 0] it throws the buffer
    away ("the client fills up the buffer with \r\n",
    ngx_http_alloc_large_header_buffer). *)
Theorem again_start bs k l s k' s' :
  run bs k l s = OAgain k' s' -> s_q s' = QStart ->
  s_q s = QStart /\ Forall (fun c => c = 13 \/ c = 10) l.
Proof.
  revert k s. induction l as [|c l IH]; intros k s; simpl.
  - intros E Q. injection E as <- <-. auto.
  - destruct (step bs k s c) as [s1| |] eqn:S; try discriminate.
    intros E Q. destruct (IH _ _ E Q) as [Q1 F].
    assert (Q0 : s_q s = QStart).
    { destruct (s_q s) eqn:Q0; auto; exfalso;
        eapply (step_not_start bs k s c s1); eauto; rewrite Q0; discriminate. }
    split; [exact Q0|]. constructor; auto.
    eapply step_start_stays; eauto.
Qed.

Corollary again_start_parse bs pos s0 :
  r_rc (parse bs pos s0) = NGX_AGAIN -> r_state (parse bs pos s0) = Some 0 ->
  s_q s0 = QStart /\ Forall (fun c => c = 13 \/ c = 10) (skipn (Z.to_nat pos) bs).
Proof.
  unfold parse.
  destruct (run bs pos (skipn (Z.to_nat pos) bs) s0) as [k s|k s|rc s] eqn:E; simpl; intros R Q.
  - assert (Qs : s_q s = QStart) by (destruct (s_q s); simpl in Q; congruence).
    eapply again_start; eauto.
  - exfalso. revert R. destruct (_ && _); discriminate.
  - discriminate Q.
Qed.

(** Where resumption differs: on 10, 11 and 12 the function writes neither
    [b->pos] nor [r->state].  After one call on the whole input they are
    what the caller passed; after a split they are what the NGX_AGAIN call
    stored: the end of [l1] and the saved state.  The caller
    (ngx_http_process_request_line) finalizes the request with 400 or 505 in
    this case and does not parse again. *)
Theorem split_error_differs l1 l2 pos s0 k1 s1 :
  0 <= pos <= Z.of_nat (length l1) -> mok pos s0 ->
  run l1 pos (skipn (Z.to_nat pos) l1) s0 = OAgain k1 s1 ->
  r_pos (parse (l1 ++ l2) pos s0) = None ->
  let whole := parse (l1 ++ l2) pos s0 in
  let second := parse (l1 ++ l2) (Z.of_nat (length l1)) s1 in
  second = whole /\
  pos_after pos whole = pos /\ state_after (s_q s0) whole = sst_code (s_q s0) /\
  pos_after (Z.of_nat (length l1)) second = Z.of_nat (length l1) /\
  state_after (s_q s1) second = sst_code (s_q s1).
Proof.
  intros H M E R whole second.
  assert (W : second = whole).
  { subst second whole. rewrite (parse_concat l1 l2 pos s0) by auto. rewrite E. reflexivity. }
  assert (N : r_pos whole = None /\ r_state whole = None).
  { split; [exact R|]. revert R. subst whole. unfold parse.
    destruct (run (l1 ++ l2) pos (skipn (Z.to_nat pos) (l1 ++ l2)) s0); simpl; intro R;
      [discriminate R | discriminate R | reflexivity]. }
  destruct N as [N1 N2]. split; [exact W|].
  unfold pos_after, state_after. rewrite W, N1, N2. auto.
Qed.

(** ** Any number of pieces *)

(** nginx reads the request into one buffer.  After each read it calls the
    parser on all the bytes read so far, with [b->pos] and the fields where
    the previous call left them, and stops at the first result that is not
    NGX_AGAIN.  [feed seen pos s chunks] is the result of the last call. *)
Fixpoint feed (seen : list Z) (pos : Z) (s : st) (chunks : list (list Z)) : result :=
  match chunks with
  | [] => parse seen pos s
  | c :: cs =>
      let r := parse (seen ++ c) pos s in
      if r_rc r =? NGX_AGAIN
      then feed (seen ++ c) (Z.of_nat (length (seen ++ c))) (r_st r) cs
      else r
  end.

(** The loop returns only 10, 11 or 12. *)
Lemma step_err_rc bs k s c rc s' : step bs k s c = RErr rc s' -> rc = 10 \/ rc = 11 \/ rc = 12.
Proof.
  unfold_step.
  destruct (s_q s); intro S; step_cases S; try discriminate S; injection S as <- _;
    unfold INVALID_METHOD, INVALID_REQUEST, INVALID_VERSION; auto.
Qed.

Lemma run_err_rc bs l k s rc s' : run bs k l s = OErr rc s' -> rc = 10 \/ rc = 11 \/ rc = 12.
Proof.
  revert k s. induction l as [|c l IH]; intros k s; simpl; [discriminate|].
  destruct (step bs k s c) eqn:S; try discriminate.
  - apply IH.
  - intro E. injection E as <- _. eapply step_err_rc; eauto.
Qed.

Lemma rc_again bs l k s :
  r_rc (finish (run bs k l s)) = NGX_AGAIN -> exists k' s', run bs k l s = OAgain k' s'.
Proof.
  destruct (run bs k l s) as [k' s'|k' s'|rc s'] eqn:E; simpl; intro R.
  - eauto.
  - exfalso. revert R. destruct (_ && _); discriminate.
  - exfalso. apply run_err_rc in E. unfold NGX_AGAIN in R. lia.
Qed.

(** Splitting the input into pieces in any way gives the result of one call
    on the whole input. *)
Theorem feed_concat chunks seen pos s :
  0 <= pos <= Z.of_nat (length seen) -> mok pos s ->
  feed seen pos s chunks = parse (seen ++ concat chunks) pos s.
Proof.
  revert seen pos s. induction chunks as [|c cs IH]; intros seen pos s H M.
  - simpl. rewrite app_nil_r. reflexivity.
  - cbn [feed concat]. cbv zeta. rewrite app_assoc.
    rewrite (parse_concat (seen ++ c) (concat cs) pos s) by (auto; rewrite length_app; lia).
    destruct (Z.eqb_spec (r_rc (parse (seen ++ c) pos s)) NGX_AGAIN) as [R|R].
    + unfold parse in R. destruct (rc_again _ _ _ _ R) as (k1 & s1 & E).
      unfold parse at 1. rewrite E. cbn [finish r_st].
      pose proof (run_pos (seen ++ c) pos (skipn (Z.to_nat pos) (seen ++ c)) s) as P.
      rewrite E, length_skipn in P.
      apply IH; [lia|].
      replace (Z.of_nat (length (seen ++ c))) with k1 by (rewrite length_app in *; lia).
      eapply run_mok; [| exact M | exact E]. lia.
    + unfold parse in *.
      destruct (run (seen ++ c) pos (skipn (Z.to_nat pos) (seen ++ c)) s) as [k1 s1|k1 s1|rc s1];
        [exfalso; apply R; reflexivity | reflexivity | reflexivity].
Qed.

(** ** Positions and pointers *)

(** [b->pos] after the call is in [[pos, last]]: at [last] on NGX_AGAIN,
    one past the LF on NGX_OK and on 13, unchanged on 10, 11 and 12. *)
Theorem parse_pos bs pos s0 :
  0 <= pos <= Z.of_nat (length bs) ->
  let r := parse bs pos s0 in
  pos <= pos_after pos r <= Z.of_nat (length bs) /\
  (r_rc r = NGX_AGAIN -> r_pos r = Some (Z.of_nat (length bs))) /\
  (r_rc r = NGX_OK \/ r_rc r = INVALID_09_METHOD -> pos < pos_after pos r /\ r_state r = Some 0) /\
  (r_rc r = 10 \/ r_rc r = 11 \/ r_rc r = 12 -> r_pos r = None /\ r_state r = None).
Proof.
  intros H r. subst r. unfold parse, pos_after.
  pose proof (run_pos bs pos (skipn (Z.to_nat pos) bs) s0) as P.
  rewrite length_skipn in P.
  destruct (run _ _ _ _) as [k s|k s|rc s] eqn:E; simpl.
  - split; [lia|]. split; [intros _; f_equal; lia|]. split.
    + unfold NGX_AGAIN, NGX_OK, INVALID_09_METHOD. intros [R|R]; discriminate R.
    + unfold NGX_AGAIN. intros [R|[R|R]]; discriminate R.
  - split; [lia|]. split.
    { destruct (_ && _); discriminate. }
    split; [intros _; split; [lia|reflexivity]|].
    destruct (_ && _); unfold INVALID_09_METHOD, NGX_OK; intros [R|[R|R]]; discriminate R.
  - apply run_err_rc in E. unfold NGX_AGAIN, NGX_OK, INVALID_09_METHOD.
    split; [lia|]. split; [intro; lia|]. split; [intros [R|R]; lia | auto].
Qed.

(** A pointer field after a run on [n] bytes: unchanged, NULL, or an
    address in [buf .. buf + n] (one past the last byte included). *)
Definition pin (n : Z) (p0 p : pv) : Prop :=
  p = p0 \/ p = PNull \/ exists z, p = PAt z /\ 0 <= z <= n.

Definition ptrs_ok (n : Z) (s0 s : st) : Prop :=
  pin n (s_rs s0) (s_rs s) /\ pin n (s_me s0) (s_me s) /\ pin n (s_ss s0) (s_ss s) /\
  pin n (s_se s0) (s_se s) /\ pin n (s_hs s0) (s_hs s) /\ pin n (s_he s0) (s_he s) /\
  pin n (s_us s0) (s_us s) /\ pin n (s_ue s0) (s_ue s) /\ pin n (s_ux s0) (s_ux s) /\
  pin n (s_as s0) (s_as s) /\ pin n (s_re s0) (s_re s) /\ pin n (s_hp s0) (s_hp s).

Lemma pin_refl n p : pin n p p.
Proof. left. reflexivity. Qed.

Lemma ptrs_ok_refl n s : ptrs_ok n s s.
Proof. unfold ptrs_ok. repeat split; apply pin_refl. Qed.

Lemma pin_at n p0 z : 0 <= z <= n -> pin n p0 (PAt z).
Proof. intro. right. right. eauto. Qed.

Lemma step_ptrs bs n k s0 s c :
  0 <= k < n -> safe n k s -> ptrs_ok n s0 s ->
  match step bs k s c with RCont s' | RDone s' | RErr _ s' => ptrs_ok n s0 s' end.
Proof.
  intros Hk (Hmj & Hmn & Hmt & Hrs & Hse & Hal & Hre)
         (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12).
  unfold ptrs_ok. unfold_step.
  destruct (s_q s) eqn:Q;
    try specialize (Hrs eq_refl); try specialize (Hse eq_refl); try specialize (Hal eq_refl);
    repeat match goal with
    | |- context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E
    | |- context [match ?o with Some _ => _ | None => _ end] => destruct o
    end;
    st_simpl; zb;
    repeat match goal with |- _ /\ _ => split end;
    try assumption; try (apply pin_at; lia); try (right; left; reflexivity).
  all: try (destruct Hrs as (a & Ha & Ha'); apply pin_at; lia).
  all: try (destruct Hse as [Hc'|(e & He & He')]; [congruence|];
            rewrite He; cbn [padd]; apply pin_at; lia).
Qed.

Lemma run_ptrs bs n l k s0 s :
  Forall (fun c => 0 <= c <= 255) l ->
  0 <= k -> k + Z.of_nat (length l) <= n -> safe n k s -> ptrs_ok n s0 s ->
  match run bs k l s with OAgain _ s' | ODone _ s' | OErr _ s' => ptrs_ok n s0 s' end.
Proof.
  revert k s. induction l as [|c l IH]; intros k s Hl K N SF P; simpl; [exact P|].
  simpl length in N. rewrite Nat2Z.inj_succ in N. inversion Hl as [|? ? Hc Hl']; subst.
  pose proof (step_ptrs bs n k s0 s c ltac:(lia) SF P) as SP.
  destruct (step bs k s c) eqn:S; auto.
  apply IH; auto; try lia. eapply step_safe; eauto. lia.
Qed.

Definition bytes_ok (l : list Z) : Prop := Forall (fun c => 0 <= c <= 255) l.

Lemma bytes_ok_skipn n l : bytes_ok l -> bytes_ok (skipn n l).
Proof.
  unfold bytes_ok. intro H. rewrite Forall_forall in *. intros x Hx.
  apply H. rewrite <- (firstn_skipn n l). apply in_or_app. right. exact Hx.
Qed.

(** Memory safety of the stored pointers: under [safe], every pointer
    field after the call is the one before the call, NULL, or an address in
    [buf .. buf + n]. *)
Theorem parse_ptrs bs pos s0 :
  bytes_ok bs -> 0 <= pos <= Z.of_nat (length bs) -> safe (Z.of_nat (length bs)) pos s0 ->
  ptrs_ok (Z.of_nat (length bs)) s0 (r_st (parse bs pos s0)).
Proof.
  intros Hb H SF. unfold parse.
  pose proof (run_ptrs bs (Z.of_nat (length bs)) (skipn (Z.to_nat pos) bs) pos s0 s0
                (bytes_ok_skipn _ _ Hb) ltac:(lia)) as P.
  rewrite length_skipn in P. specialize (P ltac:(lia) SF (ptrs_ok_refl _ _)).
  pose proof (run_pos bs pos (skipn (Z.to_nat pos) bs) s0) as RP. rewrite length_skipn in RP.
  destruct (run _ _ _ _) as [k s|k s|rc s]; simpl; auto.
  destruct P as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12).
  unfold ptrs_ok. destruct (s_re s) eqn:E; st_simpl; rewrite ?E; repeat split; auto.
  apply pin_at. lia.
Qed.

(** [safe] is kept from call to call. *)
Lemma run_safe bs n l k s k' s' :
  bytes_ok l -> 0 <= k -> k + Z.of_nat (length l) <= n -> safe n k s ->
  run bs k l s = OAgain k' s' -> safe n k' s'.
Proof.
  revert k s. induction l as [|c l IH]; intros k s Hl K N SF; simpl.
  - intro E. injection E as <- <-. exact SF.
  - simpl length in N. rewrite Nat2Z.inj_succ in N. inversion Hl as [|? ? Hc Hl']; subst.
    destruct (step bs k s c) eqn:S; try discriminate.
    apply IH; auto; try lia. eapply step_safe; eauto. lia.
Qed.

Theorem parse_safe bs pos s0 :
  bytes_ok bs -> 0 <= pos <= Z.of_nat (length bs) -> safe (Z.of_nat (length bs)) pos s0 ->
  r_rc (parse bs pos s0) = NGX_AGAIN ->
  safe (Z.of_nat (length bs)) (Z.of_nat (length bs)) (r_st (parse bs pos s0)).
Proof.
  intros Hb H SF R. unfold parse in *. destruct (rc_again _ _ _ _ R) as (k' & s' & E).
  rewrite E. simpl.
  pose proof (run_pos bs pos (skipn (Z.to_nat pos) bs) s0) as RP. rewrite E, length_skipn in RP.
  replace (Z.of_nat (length bs)) with k' at 2 by lia.
  eapply run_safe; [apply bytes_ok_skipn; exact Hb | | | exact SF | exact E].
  - lia.
  - rewrite length_skipn. lia.
Qed.

(** [safe] holds for a new request ([ngx_pcalloc], then
    [r->method = NGX_HTTP_UNKNOWN]). *)
Definition fresh : st :=
  St QStart M_UNKNOWN 0 0 PNull PNull PNull PNull PNull PNull PNull PNull PNull PNull PNull PNull
     false false false false.

Lemma safe_fresh n k : safe n k fresh.
Proof.
  unfold safe, fresh, M64, M_UNKNOWN. st_simpl.
  repeat split; try lia; intro; discriminate.
Qed.

(** ** Sanity checks *)

Definition CRLF : string := String (ascii_of_nat 13) (String (ascii_of_nat 10) EmptyString).
Definition LFs : string := String (ascii_of_nat 10) EmptyString.
Local Open Scope string_scope.

Definition ex (s : string) : result := parse (str s) 0 fresh.

(** ["GET /index.html HTTP/1.1"]: the method is at 0..2, the URI at 4..14,
    its extension at 11, ["HTTP/1.1"] at 16, the CR at 24. *)
Example ex_get : ex ("GET /index.html HTTP/1.1" ++ CRLF ++ "Host: x") =
  Result NGX_OK (Some 26) (Some 0)
    (St QStart M_GET 1 1 (PAt 0) (PAt 2) PNull PNull PNull PNull (PAt 4) (PAt 15) (PAt 11) PNull
        (PAt 24) (PAt 16) false false false false)
    (Some 1001).
Proof. vm_compute. reflexivity. Qed.

(** Arguments, a [+] in the path, HTTP/1.0, bare LF. *)
Example ex_args : ex ("POST /a+b/c.d?x=1 HTTP/1.0" ++ LFs) =
  Result NGX_OK (Some 27) (Some 0)
    (St QStart M_POST 1 0 (PAt 0) (PAt 3) PNull PNull PNull PNull (PAt 5) (PAt 17) (PAt 12) (PAt 14)
        (PAt 26) (PAt 18) false false true false)
    (Some 1000).
Proof. vm_compute. reflexivity. Qed.

(** Absolute form: scheme at 4..7, host and port at 11..19. *)
Example ex_absolute : ex ("GET http://host:80/p HTTP/1.1" ++ CRLF) =
  Result NGX_OK (Some 31) (Some 0)
    (St QStart M_GET 1 1 (PAt 0) (PAt 2) (PAt 4) (PAt 8) (PAt 11) (PAt 18) (PAt 18) (PAt 20) PNull
        PNull (PAt 29) (PAt 21) false false false false)
    (Some 1001).
Proof. vm_compute. reflexivity. Qed.

(** Absolute form without a path: the URI is the first [/] of [://]. *)
Example ex_absolute_nopath : ex ("GET http://host HTTP/1.1" ++ CRLF) =
  Result NGX_OK (Some 26) (Some 0)
    (St QStart M_GET 1 1 (PAt 0) (PAt 2) (PAt 4) (PAt 8) (PAt 11) (PAt 15) (PAt 9) (PAt 10) PNull
        PNull (PAt 24) (PAt 16) false false false false)
    (Some 1001).
Proof. vm_compute. reflexivity. Qed.

(** Absolute form with arguments and no path: [empty_path_in_uri]. *)
Example ex_absolute_args : ex ("GET http://host?a HTTP/1.1" ++ CRLF) =
  Result NGX_OK (Some 28) (Some 0)
    (St QStart M_GET 1 1 (PAt 0) (PAt 2) (PAt 4) (PAt 8) (PAt 11) (PAt 15) (PAt 15) (PAt 17) PNull
        (PAt 16) (PAt 26) (PAt 18) false false false true)
    (Some 1001).
Proof. vm_compute. reflexivity. Qed.

(** CONNECT: host and port at 8..15; the URI is the [/] of ["HTTP/"]. *)
Example ex_connect : ex ("CONNECT host:443 HTTP/1.1" ++ CRLF) =
  Result NGX_OK (Some 27) (Some 0)
    (St QStart M_CONNECT 1 1 (PAt 0) (PAt 6) PNull PNull (PAt 8) (PAt 16) (PAt 21) (PAt 22) PNull
        PNull (PAt 25) (PAt 17) false false false false)
    (Some 1001).
Proof. vm_compute. reflexivity. Qed.

(** HTTP/0.9: no version; only GET. *)
Example ex_09 : ex ("GET /" ++ CRLF) =
  Result NGX_OK (Some 7) (Some 0)
    (St QStart M_GET 0 9 (PAt 0) (PAt 2) PNull PNull PNull PNull (PAt 4) (PAt 5) PNull PNull
        (PAt 5) PNull false false false false)
    (Some 9).
Proof. vm_compute. reflexivity. Qed.
Example ex_09_post : r_rc (ex ("POST /" ++ LFs)) = INVALID_09_METHOD.
Proof. vm_compute. reflexivity. Qed.

(** The flags. *)
Example ex_flags :
  map (fun s => let r := r_st (ex (s ++ CRLF)) in (s_cx r, s_qu r, s_pl r, s_em r))
      ["GET /a/b HTTP/1.1"; "GET /a/./b HTTP/1.1"; "GET /a/../b HTTP/1.1"; "GET /a//b HTTP/1.1";
       "GET /a%2fb HTTP/1.1"; "GET /a#b HTTP/1.1"; "GET /a?b#c HTTP/1.1"; "GET /.a HTTP/1.1";
       "GET /a?/../%2e HTTP/1.1"; "GET /+ HTTP/1.1"] =
  [(false, false, false, false); (true, false, false, false); (true, false, false, false);
   (true, false, false, false); (false, true, false, false); (true, false, false, false);
   (true, false, false, false); (true, false, false, false); (false, false, false, false);
   (false, false, true, false)].
Proof. vm_compute. reflexivity. Qed.

(** CVE-2013-4547: a space in the URI.  After the space only spaces, CR, LF
    or ["HTTP/"] may follow. *)
Example ex_cve_2013_4547 : r_rc (ex ("GET /a /../b.php HTTP/1.1" ++ CRLF)) = INVALID_REQUEST.
Proof. vm_compute. reflexivity. Qed.
Example ex_nul : r_rc (ex ("GET /a" ++ String (ascii_of_nat 0) "b HTTP/1.1" ++ CRLF)) = INVALID_REQUEST.
Proof. vm_compute. reflexivity. Qed.

(** Errors. *)
Example ex_errors :
  map (fun s => r_rc (ex (s ++ CRLF)))
      ["get / HTTP/1.1"; "GET / HTTP/2.0"; "GET / HTTP/0.9"; "GET / HTTP/1.1000"; "GET  HTTP/1.1";
       "GET / HTTP/1.1 x"; "GET /  HTTP/1.1"; "GET / HTTP/10.0"; "GET / HTTP/01.1"] =
  [10; 12; 11; 11; 11; 11; 0; 12; 11].
Proof. vm_compute. reflexivity. Qed.

(** Resumption: the buffer ends inside the method, then inside the URI. *)
Example ex_again : ex "GE" =
  Result NGX_AGAIN (Some 2) (Some 1)
    (St QMethod M_UNKNOWN 0 0 (PAt 0) PNull PNull PNull PNull PNull PNull PNull PNull PNull PNull
        PNull false false false false)
    None.
Proof. vm_compute. reflexivity. Qed.

Example ex_feed :
  feed [] 0 fresh (map (fun c => [c]) (str ("GET /index.html HTTP/1.1" ++ CRLF))) =
  ex ("GET /index.html HTTP/1.1" ++ CRLF).
Proof. vm_compute. reflexivity. Qed.

(** An error after NGX_AGAIN: [b->pos] and [r->state] stay as the first
    call left them (offset 5, [sw_after_slash_in_uri]). *)
Example ex_error_after_again :
  let r1 := ex "GET /" in
  let r2 := parse (str ("GET /" ++ String (ascii_of_nat 1) "")) 5 (r_st r1) in
  (r_rc r1, r_pos r1, r_state r1) = (NGX_AGAIN, Some 5, Some 13) /\
  (r_rc r2, r_pos r2, r_state r2) = (INVALID_REQUEST, None, None).
Proof. split; vm_compute; reflexivity. Qed.
