(** * VST proof of ngx_http_alloc_large_header_buffer (nginx-1.31.10), part 1:
    the contract and the specifications it assumes.

    The C code is [c/ngx_http_alloc_large_header_buffer.c]: the original
    function without its five logging statements, over an LP64 shim.

    Callees, assumed (vault ideals):
    - [ngx_create_temp_buf] ([ngx_create_temp_buf_spec_o],
      nginx/ngx_create_temp_buf-ideal-outcome: nginx/ngx_create_temp_buf-ideal
      with the allocation record);
    - [ngx_alloc_chain_link] ([ngx_alloc_chain_link_spec_o]: no ideal in the
      vault; written here from what this caller needs);
    - [memcpy], through the macro [ngx_memcpy] ([memcpy_spec],
      nginx/ngx_memcpy-ideal).
    The macro [ngx_http_get_module_srv_conf(r, ngx_http_core_module)] is
    expanded in the C ([(r)->srv_conf[ngx_http_core_module.ctx_index]]); what
    this proof assumes of it is [cfg_ok]: that array element is the core
    module's server configuration.

    The allocation record [ghost_var gsh1 l g] lists the outcomes of the
    allocator's calls (true: a block, false: NULL).  The caller holds the
    half share [gsh1] and cannot change it; only the allocators append.  So
    "NGX_ERROR only when an allocation failed" is a property of the code. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Notation treq := (Tstruct _ngx_http_request_s noattr).
Notation tbuf := (Tstruct _ngx_buf_s noattr).
Notation tchain := (Tstruct _ngx_chain_s noattr).
Notation thc := (Tstruct _ngx_http_connection_s noattr).
Notation tcscf := (Tstruct _ngx_http_core_srv_conf_s noattr).
Notation tconn := (Tstruct _ngx_connection_s noattr).
Notation tmodule := (Tstruct _ngx_module_s noattr).
Notation tpool := (Tstruct _ngx_pool_s noattr).

Definition vl (z : Z) : val := Vlong (Int64.repr z).
Definition vz (z : Z) : val := Vint (Int.repr z).
#[export] Instance Inhabitant_option_Z : Inhabitant (option Z) := None.

(** An [ngx_buf_t] as [ngx_create_temp_buf] makes it: [file_pos],
    [file_last], [tag], [file] and [shadow] zero, [temporary] 1, the other
    ten flags and [num] zero (the notation of the callee ideal). *)
Notation buf_v p l s e :=
  (p, (l, (vl 0, (vl 0, (s, (e, (nullval, (nullval, (nullval,
   (vz 1, (vz 0, (vz 0, (vz 0, (vz 0, (vz 0, (vz 0, (vz 0, (vz 0, (vz 0, (vz 0,
    vz 0)))))))))))))))))))).

(** ** Callees *)

Definition ngx_create_temp_buf_spec_o :=
 DECLARE _ngx_create_temp_buf
  WITH pool : val, n : Z, g : own.gname, l : list bool
  PRE [ tptr tpool, tulong ]
    PROP (0 <= n <= Int64.max_unsigned)
    PARAMS (pool; vl n)
    SEP (ghost_var gsh1 l g)
  POST [ tptr tbuf ]
    EX b : val, EX st : val,
    PROP ()
    RETURN (b)
    SEP (if eq_dec b nullval then emp
         else data_at Tsh tbuf (buf_v st st st (offset_val n st)) b *
              data_at Tsh (tarray tuchar n) (Zrepeat Vundef n) st;
         ghost_var gsh1 (l ++ [if eq_dec b nullval then false else true]) g).

(** [ngx_alloc_chain_link(pool)] (src/core/ngx_buf.c:47-65): a link from
    the pool's free list [pool->chain] or a new one from [ngx_palloc]; NULL
    only when that allocation fails.  The link is writable and its fields
    are not known.  Appends its outcome to the record. *)
Definition ngx_alloc_chain_link_spec_o :=
 DECLARE _ngx_alloc_chain_link
  WITH pool : val, g : own.gname, l : list bool
  PRE [ tptr tpool ]
    PROP ()
    PARAMS (pool)
    SEP (ghost_var gsh1 l g)
  POST [ tptr tchain ]
    EX cl : val,
    PROP (is_pointer_or_null cl)
    RETURN (cl)
    SEP (if eq_dec cl nullval then emp else data_at_ Tsh tchain cl;
         ghost_var gsh1 (l ++ [if eq_dec cl nullval then false else true]) g).

Definition memcpy_spec :=
 DECLARE _memcpy
  WITH shd : share, d : val, m : Z, cd : list val, shs : share, s : val, sv : list val, n : Z
  PRE [ tptr tvoid, tptr tvoid, tulong ]
    PROP (writable_share shd; readable_share shs; 0 <= n <= m; Zlength cd = m; Zlength sv = n)
    PARAMS (d; s; vl n)
    SEP (data_at shd (tarray tuchar m) cd d; data_at shs (tarray tuchar n) sv s)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (d)
    SEP (data_at shd (tarray tuchar m) (sv ++ sublist n m cd) d;
         data_at shs (tarray tuchar n) sv s).

(** ** Representation *)

(** The fields of an [ngx_buf_t] after [end]: [tag], [file], [shadow], the
    eleven flags and [num]. *)
Definition brest : Type :=
  (val * (val * (val * (val * (val * (val * (val * (val * (val * (val * (val *
   (val * (val * (val * val))))))))))))))%type.

(** The fields of an [ngx_buf_t] other than [start] and [end]. *)
Record bufo := Bo { o_pos : val; o_last : val; o_fp : val; o_fl : val; o_R : brest }.

Definition bufat (o : bufo) (s e : val) : reptype tbuf :=
  (o_pos o, (o_last o, (o_fp o, (o_fl o, (s, (e, o_R o)))))).

Definition setpl (o : bufo) (p l : val) : bufo := Bo p l (o_fp o) (o_fl o) (o_R o).

(** What [ngx_create_temp_buf] returns, as a [bufo]. *)
Definition R0 : brest :=
  (nullval, (nullval, (nullval, (vz 1, (vz 0, (vz 0, (vz 0, (vz 0, (vz 0, (vz 0, (vz 0,
   (vz 0, (vz 0, (vz 0, vz 0)))))))))))))).

Lemma buf_v_bufat p l s e : buf_v p l s e = bufat (Bo p l (vl 0) (vl 0) R0) s e.
Proof. reflexivity. Qed.

(** The configuration the function reads: [r->connection] and its [pool],
    [r->srv_conf] (an array of [Zlength c_confs] pointers), the module's
    [ctx_index], and [large_client_header_buffers] of the core server
    configuration [c_cscf]. *)
Record cfg := Cf {
  c_conn : val; c_pool : val; c_srv : val; c_confs : list val; c_idx : Z;
  c_cscf : val; c_num : Z; c_size : Z
}.

Definition cfg_at (sh : share) (gv : globals) (c : cfg) : mpred :=
  (field_at sh tconn (DOT _pool) (c_pool c) (c_conn c) *
   data_at sh (tarray (tptr tvoid) (Zlength (c_confs c))) (c_confs c) (c_srv c) *
   data_at sh tmodule (vl (c_idx c)) (gv _ngx_http_core_module) *
   field_at sh tcscf (DOT _large_client_header_buffers) (vl (c_num c), vl (c_size c)) (c_cscf c))%logic.

(** The assumption about [ngx_http_get_module_srv_conf(r, ngx_http_core_module)]:
    [r->srv_conf[ngx_http_core_module.ctx_index]] is the core server
    configuration; [num] is an [ngx_int_t] and [size] a [size_t] that, as
    the size of an object, is at most PTRDIFF_MAX; [r->connection->pool] is
    a pool. *)
Definition cfg_ok (c : cfg) : Prop :=
  0 <= c_idx c < Zlength (c_confs c) /\ Znth (c_idx c) (c_confs c) = c_cscf c /\
  Int64.min_signed <= c_num c <= Int64.max_signed /\ 0 <= c_size c <= Int64.max_signed /\
  isptr (c_pool c).

(** The head of [hc->free]: NULL, or a link [fr_cl] = {buf = [fr_b], next =
    [fr_next]} whose buffer spans [fr_len] bytes from [fr_s]. *)
Record fre := Fr {
  fr_cl : val; fr_b : val; fr_next : val; fr_o : bufo; fr_s : val; fr_len : Z;
  fr_bytes : list val
}.

Definition free_buf (x : fre) (o : bufo) : mpred :=
  data_at Tsh tbuf (bufat o (fr_s x) (offset_val (fr_len x) (fr_s x))) (fr_b x).

Definition free_at (x : fre) : mpred :=
  if eq_dec (fr_cl x) nullval then emp
  else (data_at Tsh tchain (fr_b x, fr_next x) (fr_cl x) * free_buf x (fr_o x) *
        data_at Tsh (tarray tuchar (fr_len x)) (fr_bytes x) (fr_s x))%logic.

Definition fre_ok (x : fre) : Prop :=
  fr_cl x <> nullval ->
  0 <= fr_len x <= Int64.max_signed /\ Zlength (fr_bytes x) = fr_len x /\
  is_pointer_or_null (fr_next x).

(** The sixteen pointer fields the parsers write, numbered in the order of
    the struct:
      0 http_protocol.data, 1 header_name_start, 2 header_name_end,
      3 header_start, 4 header_end, 5 uri_start, 6 uri_end, 7 uri_ext,
      8 args_start, 9 request_start, 10 request_end, 11 method_end,
      12 schema_start, 13 schema_end, 14 host_start, 15 host_end.
    [req_rep c hplen hcp hin st F r]: the fields of [*r] the function
    uses, each a [field_at] (UL07: the final [ngx_http_request_t] has
    more fields; before UL07 the unit's had only these and the contract
    held all of it), with [r->header_in = hin], [r->state = st] and field
    [i] = [F i]. *)
Definition req_ptrs (r : val) (F : Z -> val) : mpred :=
  (field_at Tsh treq [StructField _data; StructField _http_protocol] (F 0) r *
  field_at Tsh treq [StructField _header_name_start] (F 1) r *
  field_at Tsh treq [StructField _header_name_end] (F 2) r *
  field_at Tsh treq [StructField _header_start] (F 3) r *
  field_at Tsh treq [StructField _header_end] (F 4) r *
  field_at Tsh treq [StructField _uri_start] (F 5) r *
  field_at Tsh treq [StructField _uri_end] (F 6) r *
  field_at Tsh treq [StructField _uri_ext] (F 7) r *
  field_at Tsh treq [StructField _args_start] (F 8) r *
  field_at Tsh treq [StructField _request_start] (F 9) r *
  field_at Tsh treq [StructField _request_end] (F 10) r *
  field_at Tsh treq [StructField _method_end] (F 11) r *
  field_at Tsh treq [StructField _schema_start] (F 12) r *
  field_at Tsh treq [StructField _schema_end] (F 13) r *
  field_at Tsh treq [StructField _host_start] (F 14) r *
  field_at Tsh treq [StructField _host_end] (F 15) r)%logic.

Definition req_rep (c : cfg) (hplen hcp hin : val) (st : Z) (F : Z -> val) (r : val) : mpred :=
  (field_at Tsh treq [StructField _connection] (c_conn c) r *
   field_at Tsh treq [StructField _srv_conf] (c_srv c) r *
   field_at Tsh treq [StructField _header_in] hin r *
   field_at Tsh treq [StructField _len; StructField _http_protocol] hplen r *
   field_at Tsh treq [StructField _http_connection] hcp r *
   field_at Tsh treq [StructField _state] (Vlong (Int64.repr st)) r *
   req_ptrs r F)%logic.

(** Field [i] before the call: any value, [Znth i ov].  The function reads
    a field only on the paths named in the contract. *)
Definition orig (ov : list val) (i : Z) : val := Znth i ov.

(** A field in the header buffer: NULL, or the address [hs + z]. *)
Definition pval (hs : val) (o : option Z) : val :=
  match o with None => nullval | Some z => offset_val z hs end.

(** The pointer fields of the parser that was run: the request-line
    parser's ([rl <> 0]) are 0 and 5-15, the header-line parser's 1-4. *)
Definition mine (rl i : Z) : bool :=
  if rl =? 0 then andb (1 <=? i) (i <=? 4) else orb (i =? 0) (andb (5 <=? i) (i <=? 15)).

(** Every field of the parser that was run is as [f] says: NULL, or
    [hs + z] (pre-parser-state).  Nothing is said of the other parser's
    fields. *)
Definition fields_at (rl : Z) (hs : val) (f : list (option Z)) (ov : list val) : Prop :=
  forall i, mine rl i = true -> Znth i ov = pval hs (Znth i f).

(** A field relocated to the new buffer [nb]: [hs + z] (= old + (z - O))
    becomes [nb + (z - O)]; NULL stays NULL. *)
Definition reloc (O : Z) (nb : val) (o : option Z) : val :=
  match o with None => nullval | Some z => offset_val (z - O) nb end.

(** The field [old] is read from: header_name_start (1) or request_start (9). *)
Definition old_ix (rl : Z) : Z := if rl =? 0 then 1 else 9.

(** The fields after the copy (post-relocate).  Every pointer field of the
    parser that was run is relocated, the others keep their value:
    request line ([rl <> 0]): fields 0 and 5-15; header line ([rl = 0]):
    fields 1-4. *)
Definition reloc_fields (rl O : Z) (nb hs : val) (f : list (option Z)) (ov : list val)
    (i : Z) : val :=
  if mine rl i then reloc O nb (Znth i f) else Znth i ov.

(** The addresses [f] names are in [hs, hs + P] (only the entries of the
    parser that was run describe a field). *)
Definition fields_ok (P : Z) (f : list (option Z)) : Prop :=
  Zlength f = 16 /\
  Forall (fun o => match o with Some z => 0 <= z <= P | None => True end) f.

(** The nesting of the request-line parser's fields: schema_end (13) is set
    only when schema_start (12) is, and host_end (15) only when host_start
    (14) is.  The code tests schema_end inside [if (r->schema_start)] and
    host_end inside [if (r->host_start)], so it relocates them only in such
    states; the parser leaves no other ([SpecRequestLineNest.parse_nest]). *)
Definition nest_ok (f : list (option Z)) : Prop :=
  (Znth 13 f <> None -> Znth 12 f <> None) /\
  (Znth 15 f <> None -> Znth 14 f <> None).

(** ** What the function leaves *)

Local Open Scope logic.

(** [final ... ret la]: the state after the call that returned [ret], when
    the allocators appended [la] to the record.  The header bytes, the
    configuration and the record are stated in the contract itself. *)
Definition final (r : val) (rl st P O : Z) (c : cfg) (hplen hcp hb : val) (ho : bufo)
    (hs hend : val) (hbytes : list val) (f : list (option Z)) (ov : list val) (busy : val)
    (nbusy : Z) (fr : fre) (ret : Z) (la : list bool) : mpred :=
  let REQ (hin : val) (F : Z -> val) := req_rep c hplen hcp hin st F r in
  let HB (o : bufo) := data_at Tsh tbuf (bufat o hs hend) hb in
  let HC (b : val) (n : Z) (fl : val) := data_at Tsh thc (b, (vl n, fl)) hcp in
  let ORIG := (REQ hb (orig ov) * HB ho * HC busy nbusy (fr_cl fr) * free_at fr)%logic in
  let L := P - O in
  if andb (negb (rl =? 0)) (st =? 0) then
    (* post-crlf *)
    !!(ret = 0 /\ la = []) &&
    (REQ hb (orig ov) * HB (setpl ho hs hs) * HC busy nbusy (fr_cl fr) * free_at fr)
  else if andb (negb (st =? 0)) (c_size c <=? L) then
    (* post-too-long *)
    !!(ret = -5 /\ la = []) && ORIG
  else if negb (eq_dec (fr_cl fr) nullval) then
    (* the buffer is taken from hc->free *)
    !!(la = []) &&
    (HB ho * HC (fr_cl fr) (nbusy + 1) (fr_next fr) *
     data_at Tsh tchain (fr_b fr, busy) (fr_cl fr) *
     (if st =? 0 then
        (* post-state-zero *)
        !!(ret = 0) &&
        (REQ (fr_b fr) (orig ov) * free_buf fr (fr_o fr) *
         data_at Tsh (tarray tuchar (fr_len fr)) (fr_bytes fr) (fr_s fr))
      else if fr_len fr <? L then
        (* post-memory: too large to copy *)
        !!(ret = -1) &&
        (REQ hb (orig ov) * free_buf fr (fr_o fr) *
         data_at Tsh (tarray tuchar (fr_len fr)) (fr_bytes fr) (fr_s fr))
      else
        (* post-copy, post-relocate *)
        !!(ret = 0) &&
        (REQ (fr_b fr) (reloc_fields rl O (fr_s fr) hs f ov) *
         free_buf fr (setpl (fr_o fr) (offset_val L (fr_s fr)) (offset_val L (fr_s fr))) *
         data_at Tsh (tarray tuchar (fr_len fr))
           (sublist O P hbytes ++ sublist L (fr_len fr) (fr_bytes fr)) (fr_s fr))))%logic
  else if c_num c <=? nbusy then
    (* post-limit *)
    !!(ret = -5 /\ la = []) && ORIG
  else
    match la with
    | [false] => !!(ret = -1) && ORIG
    | [true; false] =>
        !!(ret = -1) &&
        (ORIG * EX b : val, EX s : val,
           data_at Tsh tbuf (buf_v s s s (offset_val (c_size c) s)) b *
           data_at Tsh (tarray tuchar (c_size c)) (Zrepeat Vundef (c_size c)) s)
    | [true; true] =>
        !!(ret = 0) &&
        EX cl : val, EX b : val, EX s : val,
        (HB ho * HC cl (nbusy + 1) nullval * data_at Tsh tchain (b, busy) cl *
         (if st =? 0 then
            REQ b (orig ov) *
            data_at Tsh tbuf (buf_v s s s (offset_val (c_size c) s)) b *
            data_at Tsh (tarray tuchar (c_size c)) (Zrepeat Vundef (c_size c)) s
          else
            REQ b (reloc_fields rl O s hs f ov) *
            data_at Tsh tbuf (buf_v (offset_val L s) (offset_val L s) s
                                    (offset_val (c_size c) s)) b *
            data_at Tsh (tarray tuchar (c_size c))
              (sublist O P hbytes ++ Zrepeat Vundef (c_size c - L)) s))
    | _ => FF
    end.

Local Close Scope logic.

(** ** The contract *)

(** [ngx_http_alloc_large_header_buffer(r, request_line)].
    - [rl] = request_line, [st] = r->state (both [ngx_uint_t]);
    - [r->header_in = hb] spans [P > 0] readable bytes [hbytes] from [hs]
      ([b->start]) to [b->pos = hs + P]; its [last], [file_pos],
      [file_last], [end] and the rest are anything ([ho], [hend]);
    - the sixteen pointer fields are any values ([Znth i ov]), and so is
      r->http_protocol.len ([Znth 16 ov]), except for what the function
      reads of them:
      - when [st <> 0], the start of the line, request_start ([rl <> 0])
        or header_name_start ([rl = 0]), is [hs + O] with [0 <= O <= P]
        (the function computes [pos - old]);
      - when the function can relocate, every field of the parser [rl]
        names is NULL or in [hs, hs + P] ([fields_at], [fields_ok]:
        pre-parser-state), and for a request line the fields are nested
        ([nest_ok]).  It can when [st <> 0], [P - O < size] (the line is
        not too long) and the buffer it takes holds the line: the head of
        hc->free spans at least [P - O] bytes, or hc->free is empty and
        [nbusy < num] (a new buffer is allowed; the allocators may still
        fail);
      - when [rl = 0] and [st = 0] the function loads header_name_start
        and does not use it: the field is initialised (it holds NULL or a
        pointer, to anywhere);
    - [r->http_connection = hcp] holds [busy], [nbusy], and [hc->free]
      ([fr]);
    - the configuration is as [cfg_ok] says (the srv_conf macro).
    Objects are at most PTRDIFF_MAX bytes (LP64), and [hc->nbusy + 1] does
    not overflow ([nbusy] counts the links of [hc->busy]).
    The result is [final]: see the property names in its comments. *)
Definition alloc_large_spec :=
 DECLARE _ngx_http_alloc_large_header_buffer
  WITH shb : share, shc : share, gv : globals, r : val, rl : Z, st : Z,
       c : cfg, hcp : val, hb : val, ho : bufo, hs : val, hend : val,
       P : Z, O : Z, hbytes : list val, f : list (option Z), ov : list val,
       busy : val, nbusy : Z, fr : fre, g : own.gname, l : list bool
  PRE [ tptr treq, tulong ]
    PROP (readable_share shb; readable_share shc;
          0 <= rl <= Int64.max_unsigned; 0 <= st <= Int64.max_unsigned;
          0 < P <= Int64.max_signed; Zlength hbytes = P; o_pos ho = offset_val P hs;
          0 <= O <= P; st <> 0 -> Znth (old_ix rl) ov = offset_val O hs;
          rl = 0 -> st = 0 -> Znth 1 ov <> Vundef;
          st <> 0 -> P - O < c_size c ->
          (fr_cl fr <> nullval -> P - O <= fr_len fr) ->
          (fr_cl fr = nullval -> nbusy < c_num c) ->
            fields_ok P f /\ fields_at rl hs f ov /\ (rl <> 0 -> nest_ok f);
          cfg_ok c; is_pointer_or_null busy; Int64.min_signed <= nbusy < Int64.max_signed;
          fre_ok fr)
    PARAMS (r; vl rl)
    GLOBALS (gv)
    SEP (req_rep c (Znth 16 ov) hcp hb st (orig ov) r;
         data_at Tsh tbuf (bufat ho hs hend) hb;
         data_at shb (tarray tuchar P) hbytes hs;
         data_at Tsh thc (busy, (vl nbusy, fr_cl fr)) hcp;
         free_at fr;
         cfg_at shc gv c;
         ghost_var gsh1 l g)
  POST [ tlong ]
    EX ret : Z, EX la : list bool,
    PROP ()
    RETURN (vl ret)
    SEP (final r rl st P O c (Znth 16 ov) hcp hb ho hs hend hbytes f ov busy nbusy fr ret la;
         data_at shb (tarray tuchar P) hbytes hs;
         cfg_at shc gv c;
         ghost_var gsh1 (l ++ la) g).

Definition Gprog : funspecs :=
  [ngx_create_temp_buf_spec_o; ngx_alloc_chain_link_spec_o; memcpy_spec; alloc_large_spec].
