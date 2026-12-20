(** * Request body filters (nginx-1.31.10): representations and callee specs

    The C code is the restructured copy in c/ngx_http_request_body_filters.c
    (its header lists every difference from the original).

    Callees, assumed:
    - [ngx_http_parse_chunked]: its proved ideal (nginx/ngx_http_parse_chunked-ideal,
      Verif_chunked.ngx_http_parse_chunked_spec), stated over this file's
      [ngx_buf_t], whose first two fields are [pos] and [last] as in the
      callee's shim; the other fields are kept ([parse_chunked_spec]);
    - [ngx_pcalloc] of an [ngx_http_request_body_t] or an
      [ngx_http_chunked_t]: NULL or a zeroed object ([pcalloc_spec]);
    - [memset] through [ngx_memzero(b, sizeof(ngx_buf_t))] ([memset_spec]);
    - [memmove] through [ngx_memmove] inside one byte array ([memmove_spec]);
    - [ngx_chain_get_free_buf], [ngx_chain_update_chains] ([get_free_buf_spec],
      [update_chains_spec]);
    - the next filter, called through [ngx_http_top_request_body_filter]: the
      type ideal nginx/ngx_http_request_body_filter_pt-ideal ([filter_pt_spec]).

    State the shim does not model (the pool, the links on [rb->free] and
    [rb->busy], [rb->bufs], the temporary file, ...) is an abstract
    predicate [ST free busy] of the values of [rb->free] and [rb->busy];
    the links of a chain passed to the next filter are [PASSED out] after
    the call, until [ngx_chain_update_chains] takes them back into [ST].
    Every definition is parametric in [ST] and [PASSED].

    The record [ghost_var gsh1 h g] lists, in order, the outcomes of the
    allocators ([EAlloc]), the calls of the next filter ([ECall]: the
    buffers passed, the bytes of the input buffers at the time of the call,
    the result) and the calls of [ngx_chain_update_chains] ([EUpd]).  The
    filters hold the half [gsh1] and cannot change it; only the callees
    append. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import SpecChunked VerifLib RbModel ngx_http_request_body_filters.
Local Open Scope logic.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Notation treq := (Tstruct _ngx_http_request_s noattr).
Notation thin := (Tstruct _ngx_http_headers_in_s noattr).
Notation trb := (Tstruct _ngx_http_request_body_s noattr).
Notation tbuf := (Tstruct _ngx_buf_s noattr).
Notation tchain := (Tstruct _ngx_chain_s noattr).
Notation tctx := (Tstruct _ngx_http_chunked_s noattr).
Notation tpool := (Tstruct _ngx_pool_s noattr).
Notation tmod := (Tstruct _ngx_module_s noattr).
Notation tscf := (Tstruct _ngx_http_core_srv_conf_s noattr).
Notation tlcf := (Tstruct _ngx_http_core_loc_conf_s noattr).
Notation tfilter := (Tfunction (tptr treq :: tptr tchain :: nil) tlong cc_default).

Definition vi (z : Z) : val := Vint (Int.repr z).

Definition NGX_HTTP_BAD_REQUEST : Z := 400.
Definition NGX_HTTP_REQUEST_ENTITY_TOO_LARGE : Z := 413.
Definition NGX_HTTP_INTERNAL_SERVER_ERROR : Z := 500.

(** ** Buffers and chains *)

(** All the fields of [ngx_buf_t] in the shared shim (UL08), in its
    order.  The functions use [pos], [last], [start], [end], [tag],
    [temporary], [flush] and [last_buf]; the other thirteen (before UL08
    this unit's [ngx_buf_t] did not have them) are carried along. *)
Record cbuf : Type := mkbuf {
  b_pos : val; b_last : val; b_fp : val; b_fl : val; b_start : val; b_end : val;
  b_tag : val; b_file : val; b_shadow : val; b_temp : val; b_mem : val; b_mmap : val;
  b_rec : val; b_infile : val; b_flush : val; b_sync : val; b_lb : val; b_lic : val;
  b_ls : val; b_tf : val; b_num : val }.

Definition buf_val (b : cbuf) : reptype tbuf :=
  (b_pos b, (b_last b, (b_fp b, (b_fl b, (b_start b, (b_end b, (b_tag b, (b_file b,
  (b_shadow b, (b_temp b, (b_mem b, (b_mmap b, (b_rec b, (b_infile b, (b_flush b,
  (b_sync b, (b_lb b, (b_lic b, (b_ls b, (b_tf b, b_num b)))))))))))))))))))).

Definition set_pos (b : cbuf) (p : val) : cbuf :=
  mkbuf p (b_last b) (b_fp b) (b_fl b) (b_start b) (b_end b) (b_tag b) (b_file b)
    (b_shadow b) (b_temp b) (b_mem b) (b_mmap b) (b_rec b) (b_infile b) (b_flush b)
    (b_sync b) (b_lb b) (b_lic b) (b_ls b) (b_tf b) (b_num b).

(** [ngx_memzero(b, sizeof(ngx_buf_t))]: all pointers NULL, flags 0. *)
Definition zbuf : cbuf := mkbuf nullval nullval (vl 0) (vl 0) nullval nullval nullval nullval nullval (vi 0) (vi 0) (vi 0) (vi 0) (vi 0) (vi 0) (vi 0) (vi 0) (vi 0) (vi 0) (vi 0) (vi 0).

(** The end-of-body marker the filters make: [zbuf] with [last_buf = 1]. *)
Definition lastbuf : cbuf := mkbuf nullval nullval (vl 0) (vl 0) nullval nullval nullval nullval nullval (vi 0) (vi 0) (vi 0) (vi 0) (vi 0) (vi 0) (vi 0) (vi 1) (vi 0) (vi 0) (vi 0) (vi 0).

Definition is_lb (b : cbuf) : bool :=
  match b_lb b with Vint i => negb (Int.eq i Int.zero) | _ => false end.

Definition count_lb (bs : list cbuf) : Z := Zlength (filter is_lb bs).

(** A buffer the next filter accepts (type ideal, pre-chain): a memory
    buffer with [start <= pos <= last <= end] in one block, or a special
    buffer without memory (all pointers NULL). *)
Definition buf_ok (b : cbuf) : Prop :=
  (b_start b = nullval /\ b_pos b = nullval /\ b_last b = nullval /\ b_end b = nullval) \/
  exists base st ps ls en, isptr base /\ 0 <= st <= ps /\ ps <= ls <= en /\
    b_start b = offset_val st base /\ b_pos b = offset_val ps base /\
    b_last b = offset_val ls base /\ b_end b = offset_val en base.

(** A link of a chain the filter builds: its address, [cl->buf], the buffer. *)
Record olink : Type := mkol { o_link : val; o_bufp : val; o_buf : cbuf }.

Definition onext (l : list olink) : val :=
  match l with [] => nullval | x :: _ => o_link x end.

(** A NULL-terminated chain whose links and buffers are owned. *)
Fixpoint ochain (l : list olink) (p : val) : mpred :=
  match l with
  | [] => !! (p = nullval) && emp
  | x :: l' => !! (p = o_link x) &&
      (data_at Tsh tchain (o_bufp x, onext l') (o_link x) *
       data_at Tsh tbuf (buf_val (o_buf x)) (o_bufp x) * ochain l' (onext l'))
  end.

(** A chain being built: the cell at [pa] (first [&out], then the [next]
    field of the last link) holds the first link, ...; [ll] is the cell to
    be filled next. *)
Fixpoint oseg (l : list olink) (pa ll : val) : mpred :=
  match l with
  | [] => !! (pa = ll) && emp
  | x :: l' =>
      data_at Tsh (tptr tchain) (o_link x) pa *
      field_at Tsh tchain (DOT _buf) (o_bufp x) (o_link x) *
      data_at Tsh tbuf (buf_val (o_buf x)) (o_bufp x) *
      oseg l' (field_address tchain (DOT _next) (o_link x)) ll
  end.

(** Byte arrays: [(base, contents)]. *)
Fixpoint mems (sh : share) (m : list (val * list byte)) : mpred :=
  match m with
  | [] => emp
  | (p, s) :: m' => data_at sh (tarray tuchar (Zlength s)) (map Vubyte s) p * mems sh m'
  end.

(** ** The request *)

(** The fields of [ngx_http_request_t] in the shim; the flags are
    [unsigned]. *)
Record rq : Type := mkrq {
  q_srv : val; q_loc : val; q_pool : val; q_cln : Z; q_chk : Z; q_rb : val;
  q_nb : Z; q_lc : Z }.

(** [*r] field by field (UL08: the shared [ngx_http_request_t] has more
    fields; before UL08 the unit's had only these and the contracts held
    all of it as one [data_at]). *)
Notation rq_at x r :=
  (  @field_at CompSpecs Tsh treq (DOT _srv_conf) (q_srv x) r *
  @field_at CompSpecs Tsh treq (DOT _loc_conf) (q_loc x) r *
  @field_at CompSpecs Tsh treq (DOT _pool) (q_pool x) r *
  @field_at CompSpecs Tsh treq (DOT _headers_in DOT _content_length_n) (vl (q_cln x)) r *
  @field_at CompSpecs Tsh treq (DOT _headers_in DOT _chunked) (vi (q_chk x)) r *
  @field_at CompSpecs Tsh treq (DOT _request_body) (q_rb x) r *
  @field_at CompSpecs Tsh treq (DOT _request_body_no_buffering) (vi (q_nb x)) r *
  @field_at CompSpecs Tsh treq (DOT _lingering_close) (vi (q_lc x)) r).

Definition rq_ok (x : rq) : Prop :=
  Int64.min_signed <= q_cln x <= Int64.max_signed /\
  0 <= q_chk x <= Int.max_unsigned /\ 0 <= q_nb x <= Int.max_unsigned /\
  0 <= q_lc x <= Int.max_unsigned /\ is_pointer_or_null (q_rb x) /\
  is_pointer_or_null (q_pool x).

Definition set_cln (x : rq) (c : Z) : rq :=
  mkrq (q_srv x) (q_loc x) (q_pool x) c (q_chk x) (q_rb x) (q_nb x) (q_lc x).
Definition set_rb (x : rq) (p : val) : rq :=
  mkrq (q_srv x) (q_loc x) (q_pool x) (q_cln x) (q_chk x) p (q_nb x) (q_lc x).
Definition set_lc (x : rq) (l : Z) : rq :=
  mkrq (q_srv x) (q_loc x) (q_pool x) (q_cln x) (q_chk x) (q_rb x) (q_nb x) l.

(** [ngx_http_request_body_t] in the shim. *)
Record rbs : Type := mkrb { rb_rest : Z; rb_recv : Z; rb_free : val; rb_busy : val; rb_ch : val }.

Definition rb_val (x : rbs) : reptype trb :=
  (vl (rb_rest x), (vl (rb_recv x), (rb_free x, (rb_busy x, rb_ch x)))).

Definition set_free (x : rbs) (f : val) : rbs := mkrb (rb_rest x) (rb_recv x) f (rb_busy x) (rb_ch x).

(** [*ctx]: [state], [size], [length]. *)
Definition ctx_val (st sz : Z) (len : val) : reptype tctx := (vl st, (vl sz, len)).

(** The configuration: [ngx_http_core_module.ctx_index], the server and
    location configuration arrays of the request, and in them the core
    module's [large_client_header_buffers] and [client_max_body_size]. *)
Record cfg : Type := mkcfg {
  c_idx : Z; c_srv : list val; c_loc : list val; c_cscf : val; c_clcf : val;
  c_num : val; c_lchb : Z; c_cmbs : Z }.

Definition CFG (gv : globals) (x : rq) (c : cfg) : mpred :=
  data_at Ers tmod (vl (c_idx c)) (gv _ngx_http_core_module) *
  data_at Ers (tarray (tptr tvoid) (Zlength (c_srv c))) (c_srv c) (q_srv x) *
  data_at Ers (tarray (tptr tvoid) (Zlength (c_loc c))) (c_loc c) (q_loc x) *
  field_at Ers tscf (DOT _large_client_header_buffers) (c_num c, vl (c_lchb c)) (c_cscf c) *
  data_at Ers tlcf (vl (c_cmbs c)) (c_clcf c).

(** The configuration is what nginx sets up: [ctx_index] selects the core
    module's configurations; [large_client_header_buffers] has a positive
    size that is an [off_t] (ngx_conf_set_bufs_slot, ngx_parse_size);
    [client_max_body_size] is a non-negative [off_t]
    (ngx_conf_set_off_slot). *)
Definition cfg_ok (c : cfg) : Prop :=
  0 <= c_idx c < Zlength (c_srv c) /\ c_idx c < Zlength (c_loc c) /\
  Znth (c_idx c) (c_srv c) = c_cscf c /\ Znth (c_idx c) (c_loc c) = c_clcf c /\
  0 < c_lchb c <= MAXOFF /\ 0 <= c_cmbs c <= MAXOFF.

(** ** The record of callee outcomes *)

Inductive ev : Type :=
  | EAlloc (ok : bool)
  | ECall (bs : list cbuf) (m : list (val * list byte)) (rc : Z)
  | EUpd.

Definition alloc_ev (p : val) : ev := EAlloc (if eq_dec p nullval then false else true).

(** The number of end-of-body markers passed on so far. *)
Fixpoint lbs (h : list ev) : Z :=
  match h with
  | [] => 0
  | ECall bs _ _ :: h' => count_lb bs + lbs h'
  | _ :: h' => lbs h'
  end.

(** ** Callee specs *)

(** ngx_http_parse_chunked: the proved contract, over this shim's
    [ngx_buf_t] (the callee reads and writes only [pos] and [last]). *)
Definition res_of (s : list byte) (pos kt : Z) (q0 : cst) (sz0 : Z) : result :=
  chunked (negb (kt =? 0)) (bytes s) pos q0 sz0.

Definition opt_l (o : option Z) (v0 : val) : val :=
  match o with Some z => vl z | None => v0 end.

Definition parse_chunked_spec :=
 DECLARE _ngx_http_parse_chunked
  WITH shb : share, shc : share, shs : share,
       r : val, b : val, ctx : val, buf : val, s : list byte, pos : Z, kt : Z,
       q0 : cst, sz0 : Z, len0 : val, cb : cbuf
  PRE [ tptr treq, tptr tbuf, tptr tctx, tulong ]
    PROP (writable_share shb; writable_share shc; readable_share shs;
          0 <= pos <= Zlength s; 0 < Zlength s;
          0 <= kt <= Int64.max_unsigned; 0 <= sz0 <= MAXOFF;
          b_pos cb = offset_val pos buf; b_last cb = offset_val (Zlength s) buf)
    PARAMS (r; b; ctx; Vlong (Int64.repr kt))
    SEP (data_at shc tctx (vl (cst_code q0), (vl sz0, len0)) ctx;
         data_at shb tbuf (buf_val cb) b;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf)
  POST [ tlong ]
    PROP ()
    RETURN (vl (r_rc (res_of s pos kt q0 sz0)))
    SEP (data_at shc tctx (opt_l (r_state (res_of s pos kt q0 sz0)) (vl (cst_code q0)),
                           (vl (r_size (res_of s pos kt q0 sz0)),
                            opt_l (r_length (res_of s pos kt q0 sz0)) len0)) ctx;
         data_at shb tbuf (buf_val (set_pos cb
                           (match r_pos (res_of s pos kt q0 sz0) with
                            | Some k => offset_val k buf | None => offset_val pos buf end))) b;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf).

(** ngx_pcalloc(pool, sizeof(T)) for T the request body or the chunked
    parser state: NULL, or a zeroed T. *)
Definition pc_t (isrb : bool) : type := if isrb then trb else tctx.

Definition pc_zero (isrb : bool) (p : val) : mpred :=
  if isrb then data_at Tsh trb (rb_val (mkrb 0 0 nullval nullval nullval)) p
  else data_at Tsh tctx (ctx_val 0 0 (vl 0)) p.

Definition pcalloc_spec :=
 DECLARE _ngx_pcalloc
  WITH pool : val, isrb : bool, h : list ev, g : gname
  PRE [ tptr tpool, tulong ]
    PROP ()
    PARAMS (pool; vl (sizeof (pc_t isrb)))
    SEP (ghost_var gsh1 h g)
  POST [ tptr tvoid ]
    EX p : val,
    PROP (is_pointer_or_null p)
    RETURN (p)
    SEP (ghost_var gsh1 (h ++ [alloc_ev p]) g;
         if eq_dec p nullval then emp else pc_zero isrb p).

(** memset(b, 0, sizeof(ngx_buf_t)). *)
Definition memset_spec :=
 DECLARE _memset
  WITH p : val
  PRE [ tptr tvoid, tint, tulong ]
    PROP ()
    PARAMS (p; Vint Int.zero; vl (sizeof tbuf))
    SEP (data_at_ Tsh tbuf p)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (p)
    SEP (data_at Tsh tbuf (buf_val zbuf) p).

(** memmove(d + k, d + j, n) inside one byte array. *)
Definition memmove_spec :=
 DECLARE _memmove
  WITH sh : share, d : val, k : Z, j : Z, n : Z, total : Z, contents : list val
  PRE [ tptr tvoid, tptr tvoid, tulong ]
    PROP (writable_share sh; 0 <= k; 0 <= j; 0 <= n; k + n <= total; j + n <= total;
          Zlength contents = total)
    PARAMS (offset_val k d; offset_val j d; vl n)
    SEP (data_at sh (tarray tuchar total) contents d)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (offset_val k d)
    SEP (data_at sh (tarray tuchar total)
           (sublist 0 k contents ++ sublist j (j + n) contents ++ sublist (k + n) total contents) d).

Section Abstract.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

(** ngx_chain_get_free_buf(pool, &rb->free): a link with [next = NULL]
    and a buffer, taken from [*free] or allocated; NULL when the
    allocation fails. *)
Definition get_free_buf_spec :=
 DECLARE _ngx_chain_get_free_buf
  WITH pool : val, fp : val, f : val, bz : val, h : list ev, g : gname
  PRE [ tptr tpool, tptr (tptr tchain) ]
    PROP ()
    PARAMS (pool; fp)
    SEP (data_at Tsh (tptr tchain) f fp; ST f bz; ghost_var gsh1 h g)
  POST [ tptr tchain ]
    EX tl : val, EX bp : val, EX f' : val,
    PROP (is_pointer_or_null tl)
    RETURN (tl)
    SEP (data_at Tsh (tptr tchain) f' fp; ST f' bz; ghost_var gsh1 (h ++ [alloc_ev tl]) g;
         if eq_dec tl nullval then emp
         else data_at Tsh tchain (bp, nullval) tl * data_at_ Tsh tbuf bp).

(** ngx_chain_update_chains(pool, &free, &busy, &out, tag): takes the links
    of [out] back ([*out = NULL]). *)
Definition update_chains_spec :=
 DECLARE _ngx_chain_update_chains
  WITH pool : val, fp : val, bp : val, op : val, tag : val,
       f : val, bz : val, o : val, h : list ev, g : gname
  PRE [ tptr tpool, tptr (tptr tchain), tptr (tptr tchain), tptr (tptr tchain), tptr tvoid ]
    PROP ()
    PARAMS (pool; fp; bp; op; tag)
    SEP (data_at Tsh (tptr tchain) f fp; data_at Tsh (tptr tchain) bz bp;
         data_at Tsh (tptr tchain) o op; ST f bz; PASSED o; ghost_var gsh1 h g)
  POST [ tvoid ]
    EX f' : val, EX bz' : val,
    PROP ()
    RETURN ()
    SEP (data_at Tsh (tptr tchain) f' fp; data_at Tsh (tptr tchain) bz' bp;
         data_at Tsh (tptr tchain) nullval op; ST f' bz'; ghost_var gsh1 (h ++ [EUpd]) g).

(** The next request body filter (nginx/ngx_http_request_body_filter_pt-ideal):
    - pre-chain: the chain is well formed ([ochain], [buf_ok]) and, over the
      request, at most one buffer has [last_buf] ([lbs]);
    - post-result: [NGX_OK] or an HTTP status [>= NGX_HTTP_SPECIAL_RESPONSE];
    - post-no-write: it may write the byte arrays of the buffers passed
      ([mems]: their contents after the call are any), the request's other
      state ([ST]) and [rb->free]; the other fields of [r] and [*rb] here,
      and the chunked parser state, are not its memory.
    The call is recorded with the buffers and the bytes as passed. *)
Definition filter_pt_spec : funspec :=
  WITH r : val, out : val, rv : rq, rbv : rbs, ol : list olink,
       m : list (val * list byte), shm : share, h : list ev, g : gname
  PRE [ tptr treq, tptr tchain ]
    PROP (readable_share shm; Forall (fun x => buf_ok (o_buf x)) ol;
          lbs h + count_lb (map o_buf ol) <= 1)
    PARAMS (r; out)
    SEP (ghost_var gsh1 h g; rq_at rv r;
         data_at Tsh trb (rb_val rbv) (q_rb rv); ST (rb_free rbv) (rb_busy rbv);
         ochain ol out; mems shm m)
  POST [ tlong ]
    EX rc : Z, EX f' : val, EX m' : list (list byte),
    PROP (rc = NGX_OK \/ 300 <= rc <= Int64.max_signed;
          map (@Zlength byte) m' = map (fun x => Zlength (snd x)) m)
    RETURN (vl rc)
    SEP (ghost_var gsh1 (h ++ [ECall (map o_buf ol) m rc]) g; rq_at rv r;
         data_at Tsh trb (rb_val (set_free rbv f')) (q_rb rv); ST f' (rb_busy rbv);
         PASSED out; mems shm (combine (map fst m) m')).

End Abstract.

Lemma set_pos_set_pos (b : cbuf) p q : set_pos (set_pos b p) q = set_pos b q.
Proof. reflexivity. Qed.
