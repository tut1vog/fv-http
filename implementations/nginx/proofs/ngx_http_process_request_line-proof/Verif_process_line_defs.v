(** * ngx_http_process_request_line (nginx-1.31.10): the callee contracts
    and the contract

    The C is [c/ngx_http_process_request_line.c] (the original body over an
    LP64 shim, differences in its header).  As in the proof of
    ngx_http_read_request_header, the callees' effects are recorded in a
    list of events [rec tr], an abstract predicate of the Section: only a
    callee's postcondition extends it, so the proof cannot write it.  A
    callee that may free the request (finalize, close, process_request,
    process_request_headers, and the failing paths of process_request_uri,
    set_virtual_server and read_request_header) takes all of the request's
    memory and gives none back; its event records the state it was handed.

    The callee contracts are the ideals named in each comment, restated over
    this unit's layout of [*r], [*c], [*rev], [*c->log] and the header
    buffer (one representation predicate [REQ] for all of them), framed onto
    it where the ideal speaks of a part.  The configuration and the callees'
    statics they read are one abstract predicate [CONF sc gv] of
    [r->srv_conf] and the globals. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import Strings.String Strings.Ascii.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require SpecRequestLineProps.
From NginxFV Require Import ngx_http_process_request_line.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Notation dat := (@data_at CompSpecs).
Notation fat := (@field_at CompSpecs).

Definition vl (z : Z) : val := Vlong (Int64.repr z).
Definition vi (z : Z) : val := Vint (Int.repr z).

Definition NGX_ERROR : Z := -1.
Definition NGX_DECLINED : Z := -5.

Definition t_req  := Tstruct _ngx_http_request_s noattr.
Definition t_conn := Tstruct _ngx_connection_s noattr.
Definition t_ev   := Tstruct _ngx_event_s noattr.
Definition t_log  := Tstruct _ngx_log_s noattr.
Definition t_buf  := Tstruct _ngx_buf_s noattr.
Definition t_list := Tstruct _ngx_list_s noattr.
Definition t_str  := Tstruct _ngx_str_s noattr.
Definition t_pool := Tstruct _ngx_pool_s noattr.

(** ** The state *)

(** What does not change: [r], [c], [rev], [c->log], [r->pool], [c->recv],
    the log level, [rev->timedout], [r->srv_conf]. *)
Record fx := FX {
  f_r : val; f_c : val; f_rev : val; f_lg : val; f_pool : val; f_fp : val;
  f_lvl : Z; f_etmo : Z; f_sc : val }.

(** [c->log->log_level] replaced: ngx_http_set_virtual_server sets it from
    the error log of the server it selects (ngx_set_connection_log,
    src/http/ngx_http_request.c:2551). *)
Definition with_lvl (F : fx) (lv : Z) : fx :=
  FX (f_r F) (f_c F) (f_rev F) (f_lg F) (f_pool F) (f_fp F) lv (f_etmo F) (f_sc F).

(** What ngx_http_read_request_header may change (as in its contract):
    [c->error], [rev->ready], [rev->timer_set], [c->log->action], [pos] and
    [last] as offsets from [start], the bytes of [[start, end)]. *)
Record rq := RQ {
  q_err : Z; q_rdy : Z; q_ts : Z; q_act : val;
  q_pos : Z; q_last : Z; q_cts : list val }.

Definition set_ts (t : Z) (q : rq) :=
  RQ (q_err q) (q_rdy q) t (q_act q) (q_pos q) (q_last q) (q_cts q).

(** The fields of [*r] that ngx_http_parse_request_line writes, in the
    order of the struct. *)
Record pf := PF {
  p_method : val; p_ver : val; p_hp : val; p_cx : val; p_qu : val; p_pl : val; p_em : val;
  p_state : val; p_us : val; p_ue : val; p_ux : val; p_as : val; p_rs : val; p_re : val;
  p_me : val; p_ss : val; p_se : val; p_hs : val; p_he : val; p_minor : val; p_major : val }.

(** The other fields of [*r] that are read or written here. *)
Record lf := LF {
  l_list : reptype t_list; l_srv : val * val; l_line : val * val; l_mname : val * val;
  l_hplen : val; l_schema : val * val; l_len : val; l_port : val }.

(** The whole state: [r->header_in = hb], its memory [[st, st + cap)],
    [c->timedout], [rev->handler]. *)
Record xs := XS {
  x_q : rq; x_hb : val; x_st : val; x_cap : Z; x_ctmo : Z; x_hdl : val;
  x_L : lf; x_P : pf }.

Definition with_q (S : xs) (q : rq) : xs :=
  XS q (x_hb S) (x_st S) (x_cap S) (x_ctmo S) (x_hdl S) (x_L S) (x_P S).
Definition with_L (S : xs) (L : lf) : xs :=
  XS (x_q S) (x_hb S) (x_st S) (x_cap S) (x_ctmo S) (x_hdl S) L (x_P S).
Definition with_P (S : xs) (P : pf) : xs :=
  XS (x_q S) (x_hb S) (x_st S) (x_cap S) (x_ctmo S) (x_hdl S) (x_L S) P.

Definition ev_at (F : fx) (S : xs) : mpred :=
  dat Tsh t_ev (f_c F, (vi (q_rdy (x_q S)), (vi (f_etmo F), (vi (q_ts (x_q S)), x_hdl S))))
    (f_rev F).
(** [*c] and [*r->header_in] field by field: the shared shim (UL) has more
    fields than this unit uses ([c->pool]; [ngx_buf_t] has 21), and the
    contracts own only these. *)
Definition conn_at (F : fx) (S : xs) : mpred :=
  (fat Tsh t_conn (DOT _data) (f_r F) (f_c F) *
  fat Tsh t_conn (DOT _read) (f_rev F) (f_c F) *
  fat Tsh t_conn (DOT _recv) (f_fp F) (f_c F) *
  fat Tsh t_conn (DOT _log) (f_lg F) (f_c F) *
  fat Tsh t_conn (DOT _timedout) (vi (x_ctmo S)) (f_c F) *
  fat Tsh t_conn (DOT _error) (vi (q_err (x_q S))) (f_c F))%logic.
Definition log_at (F : fx) (act : val) : mpred :=
  dat Tsh t_log (vl (f_lvl F), act) (f_lg F).
Definition buf_at (S : xs) : mpred :=
  (fat Tsh t_buf (DOT _pos) (offset_val (q_pos (x_q S)) (x_st S)) (x_hb S) *
  fat Tsh t_buf (DOT _last) (offset_val (q_last (x_q S)) (x_st S)) (x_hb S) *
  fat Tsh t_buf (DOT _start) (x_st S) (x_hb S) *
  fat Tsh t_buf (DOT _end) (offset_val (x_cap S) (x_st S)) (x_hb S))%logic.
Definition cts_at (S : xs) : mpred :=
  dat Tsh (tarray tuchar (x_cap S)) (q_cts (x_q S)) (x_st S).

(** ** CL2-04: what ngx_http_alloc_large_header_buffer reads and writes
    besides the above ("CL08 的证明义务" in docs/impl-closure.md)

    - the other 17 fields of [*r->header_in] ([brest_at]: [file_pos],
      [file_last], then the fields after [end], in the order of the struct);
    - [aux_at]: [c->pool]; [r->http_connection = hcp] and [*hcp]
      ([busy], [nbusy], [free]); the four pointer fields of the header
      parser ([header_name_start] to [header_end]); the links of
      [hc->busy] ([links]: the buffers they point to are not owned here,
      the head's is [r->header_in] once a buffer was taken); the whole of
      [hc->free] ([free_list]); and the blocks the request was left with
      when a buffer was replaced ([old_blocks]).  Its invariant bounds
      [nbusy + |free|]: taking a free buffer keeps the sum, and a new
      buffer is allocated only below [large_client_header_buffers.num]
      (CL2-05, [LinkAlloc]). *)
Definition t_hc := Tstruct _ngx_http_connection_s noattr.
Definition t_chain := Tstruct _ngx_chain_s noattr.

Definition brest_fields (R : list val) (hb : val) : mpred :=
  (fat Tsh t_buf (DOT _file_pos) (Znth 0 R) hb *
   fat Tsh t_buf (DOT _file_last) (Znth 1 R) hb *
   fat Tsh t_buf (DOT _tag) (Znth 2 R) hb *
   fat Tsh t_buf (DOT _file) (Znth 3 R) hb *
   fat Tsh t_buf (DOT _shadow) (Znth 4 R) hb *
   fat Tsh t_buf (DOT _temporary) (Znth 5 R) hb *
   fat Tsh t_buf (DOT _memory) (Znth 6 R) hb *
   fat Tsh t_buf (DOT _mmap) (Znth 7 R) hb *
   fat Tsh t_buf (DOT _recycled) (Znth 8 R) hb *
   fat Tsh t_buf (DOT _in_file) (Znth 9 R) hb *
   fat Tsh t_buf (DOT _flush) (Znth 10 R) hb *
   fat Tsh t_buf (DOT _sync) (Znth 11 R) hb *
   fat Tsh t_buf (DOT _last_buf) (Znth 12 R) hb *
   fat Tsh t_buf (DOT _last_in_chain) (Znth 13 R) hb *
   fat Tsh t_buf (DOT _last_shadow) (Znth 14 R) hb *
   fat Tsh t_buf (DOT _temp_file) (Znth 15 R) hb *
   fat Tsh t_buf (DOT _num) (Znth 16 R) hb)%logic.

Definition brest_at (hb : val) : mpred :=
  EX R : list val, !!(Zlength R = 17) && brest_fields R hb.

(** A whole [ngx_buf_t]: [pos], [last], [start], [end] and the 17 others. *)
Definition bufv (p l : val) (R : list val) (s e : val) : reptype t_buf :=
  (p, (l, (Znth 0 R, (Znth 1 R, (s, (e, (Znth 2 R, (Znth 3 R, (Znth 4 R, (Znth 5 R, (Znth 6 R, (Znth 7 R, (Znth 8 R, (Znth 9 R, (Znth 10 R, (Znth 11 R, (Znth 12 R, (Znth 13 R, (Znth 14 R, (Znth 15 R, Znth 16 R)))))))))))))))))))).

(** A link of [hc->free]: [cl] = {buf = [b], next = [next]}, its buffer and
    the [len] bytes from [s]. *)
Record fe := FE {
  e_cl : val; e_b : val; e_next : val; e_pos : val; e_last : val; e_R : list val;
  e_s : val; e_len : Z; e_bytes : list val }.

Definition fe_at (x : fe) : mpred :=
  (dat Tsh t_chain (e_b x, e_next x) (e_cl x) *
   dat Tsh t_buf (bufv (e_pos x) (e_last x) (e_R x) (e_s x) (offset_val (e_len x) (e_s x))) (e_b x) *
   dat Tsh (tarray tuchar (e_len x)) (e_bytes x) (e_s x))%logic.

Definition fe_ok (x : fe) : Prop :=
  e_cl x <> nullval /\ is_pointer_or_null (e_next x) /\ 0 <= e_len x <= Int64.max_signed /\
  Zlength (e_bytes x) = e_len x /\ Zlength (e_R x) = 17.

Fixpoint free_list (l : list fe) (p : val) : mpred :=
  match l with
  | [] => !!(p = nullval) && emp
  | x :: t => !!(e_cl x = p /\ fe_ok x) && (fe_at x * free_list t (e_next x))%logic
  end.

Definition fhead (l : list fe) : val :=
  match l with [] => nullval | x :: _ => e_cl x end.

Fixpoint links (bl : list val) (p : val) : mpred :=
  match bl with
  | [] => !!(p = nullval) && emp
  | b :: t => EX nx : val, (dat Tsh t_chain (b, nx) p * links t nx)%logic
  end.

Definition old_blocks (J : list (val * Z)) : mpred :=
  fold_right_sepcon (map (fun pn => memory_block Tsh (snd pn) (fst pn)) J).

Definition aux_at (F : fx) : mpred :=
  EX cp : val, EX hcp : val, EX hn : list val, EX busy : val, EX nbusy : Z,
  EX bl : list val, EX fl : list fe, EX J : list (val * Z),
  !!(isptr cp /\ Zlength hn = 4 /\ is_pointer_or_null busy /\ 0 <= nbusy /\
     nbusy + Zlength fl < Int64.max_signed) &&
  (fat Tsh t_conn (DOT _pool) cp (f_c F) *
   fat Tsh t_req (DOT _http_connection) hcp (f_r F) *
   fat Tsh t_req (DOT _header_name_start) (Znth 0 hn) (f_r F) *
   fat Tsh t_req (DOT _header_name_end) (Znth 1 hn) (f_r F) *
   fat Tsh t_req (DOT _header_start) (Znth 2 hn) (f_r F) *
   fat Tsh t_req (DOT _header_end) (Znth 3 hn) (f_r F) *
   dat Tsh t_hc (busy, (vl nbusy, fhead fl)) hcp *
   links bl busy * free_list fl (fhead fl) * old_blocks J)%logic.

(** [*r] field by field, then [*c], [*rev], [*c->log], [*r->header_in] and
    its memory, [r->srv_conf], and (CL2-04) the rest of [*r->header_in] and
    [aux_at]. *)
Definition REQL (F : fx) (S : xs) : list mpred :=
  let r := f_r F in let L := x_L S in let P := x_P S in
  [ fat Tsh t_req (DOT _connection) (f_c F) r;
    fat Tsh t_req (DOT _pool) (f_pool F) r;
    fat Tsh t_req (DOT _header_in) (x_hb S) r;
    fat Tsh t_req (DOT _headers_in DOT _headers) (l_list L) r;
    fat Tsh t_req (DOT _headers_in DOT _server) (l_srv L) r;
    fat Tsh t_req (DOT _method) (p_method P) r;
    fat Tsh t_req (DOT _http_version) (p_ver P) r;
    fat Tsh t_req (DOT _request_line) (l_line L) r;
    fat Tsh t_req (DOT _method_name) (l_mname L) r;
    fat Tsh t_req (DOT _http_protocol) (l_hplen L, p_hp P) r;
    fat Tsh t_req (DOT _schema) (l_schema L) r;
    fat Tsh t_req (DOT _request_length) (l_len L) r;
    fat Tsh t_req (DOT _port) (l_port L) r;
    fat Tsh t_req (DOT _complex_uri) (p_cx P) r;
    fat Tsh t_req (DOT _quoted_uri) (p_qu P) r;
    fat Tsh t_req (DOT _plus_in_uri) (p_pl P) r;
    fat Tsh t_req (DOT _empty_path_in_uri) (p_em P) r;
    fat Tsh t_req (DOT _state) (p_state P) r;
    fat Tsh t_req (DOT _uri_start) (p_us P) r;
    fat Tsh t_req (DOT _uri_end) (p_ue P) r;
    fat Tsh t_req (DOT _uri_ext) (p_ux P) r;
    fat Tsh t_req (DOT _args_start) (p_as P) r;
    fat Tsh t_req (DOT _request_start) (p_rs P) r;
    fat Tsh t_req (DOT _request_end) (p_re P) r;
    fat Tsh t_req (DOT _method_end) (p_me P) r;
    fat Tsh t_req (DOT _schema_start) (p_ss P) r;
    fat Tsh t_req (DOT _schema_end) (p_se P) r;
    fat Tsh t_req (DOT _host_start) (p_hs P) r;
    fat Tsh t_req (DOT _host_end) (p_he P) r;
    fat Tsh t_req (DOT _http_minor) (p_minor P) r;
    fat Tsh t_req (DOT _http_major) (p_major P) r;
    conn_at F S; ev_at F S; log_at F (q_act (x_q S)); buf_at S; cts_at S;
    fat Tsh t_req (DOT _srv_conf) (f_sc F) r; brest_at (x_hb S); aux_at F ].

Definition REQ (F : fx) (S : xs) : mpred := fold_right_sepcon (REQL F S).

(** ** The events *)

Inductive ev : Type :=
  | EvRecv (buf : val) (size n : Z) (out : list val) (rdy ts : Z)
      (* c->recv(c, buf, size) = n (inside ngx_http_read_request_header) *)
  | EvAddTimer (t : Z)                    (* ngx_add_timer(rev, t) *)
  | EvHandleRead (flags rc : Z)           (* ngx_handle_read_event(rev, flags) = rc *)
  | EvLog (lvl : Z) (err : Z) (fmt : val) (* ngx_log_error_core(lvl, c->log, err, fmt) *)
  | EvFinalize (rc : Z) (S : xs)          (* ngx_http_finalize_request(r, rc), handed S *)
  | EvClose (rc : Z) (S : xs)             (* ngx_http_close_request(r, rc), handed S *)
  | EvUri (S : xs) (rc : Z)               (* ngx_http_process_request_uri(r) = rc, handed S *)
  | EvVS (host : val * val) (rc : Z)      (* ngx_http_set_virtual_server(r, &h) = rc, *h = host *)
  | EvProcess (S : xs)                    (* ngx_http_process_request(r), handed S *)
  | EvHeaders (S : xs)                    (* ngx_http_process_request_headers(rev), handed S *)
  | EvPosted.                             (* ngx_http_run_posted_requests(c) *)

Definition flag (z : Z) := z = 0 \/ z = 1.

(** [ngx_log_error(NGX_LOG_INFO, c->log, ...)]: the macro calls
    ngx_log_error_core when the level admits it. *)
Definition logif (lvl : Z) (e : ev) : list ev := if 7 <=? lvl then [e] else [].

(** ** Strings *)

Definition mk_str (s : string) : list byte :=
  map Byte.repr (map Z.of_nat (map Ascii.nat_of_ascii (list_ascii_of_string s))).

Definition msg1 := mk_str "client sent invalid method in HTTP/0.9 request".
Definition msg2 := mk_str "client sent invalid version".
Definition msg3 := mk_str "client sent invalid request".
Definition msg4 := mk_str "client sent invalid method".
Definition msg5 := mk_str "client timed out".
Definition msg6 := mk_str "client sent invalid host in request line".
Definition msg7 := mk_str "reading client request headers".
Definition msg8 := mk_str "client sent too long URI".

(** [ngx_http_client_errors[rc - NGX_HTTP_CLIENT_ERROR]]. *)
Definition client_msg (gv : globals) (rc : Z) : val :=
  if rc =? 10 then gv ___stringlit_4 else if rc =? 11 then gv ___stringlit_3
  else if rc =? 12 then gv ___stringlit_2 else gv ___stringlit_1.

(** nginx's [static uint32_t usual[]] (ngx_http_parse.c), the table that
    ngx_http_parse_request_line reads: a global of the program, so the
    caller's contracts hold it in [GLOB] and pass it to the parser
    ([parse_spec]).  The ident is the one clightgen gives [usual] in the
    parser's Clight ([LinkReqLine.usual_ident]). *)
Definition _usual : ident := Eval compute in compcert.export.Ctypesdefs.ident_of_string "usual"%string.
Definition usual_at (gv : globals) : mpred :=
  dat Ews (tarray tuint 8) (map (fun z => Vint (Int.repr z)) usual_tbl) (gv _usual).

Definition GLOB (gv : globals) : list mpred :=
  [ usual_at gv;
    dat Ews (tarray (tptr tschar) 4)
        [gv ___stringlit_4; gv ___stringlit_3; gv ___stringlit_2; gv ___stringlit_1]
        (gv _ngx_http_client_errors);
    cstring Ers msg1 (gv ___stringlit_1); cstring Ers msg2 (gv ___stringlit_2);
    cstring Ers msg3 (gv ___stringlit_3); cstring Ers msg4 (gv ___stringlit_4);
    cstring Ers msg5 (gv ___stringlit_5); cstring Ers msg6 (gv ___stringlit_6);
    cstring Ers msg7 (gv ___stringlit_7); cstring Ers msg8 (gv ___stringlit_8) ].

(** ** ngx_http_read_request_header ([nginx/ngx_http_read_request_header-ideal],
    rev 2, its contract restated over [REQ]) *)

Section Read.
Variables (t : Z) (rd_msg rd_act : val) (F : fx).

Definition rbuf (S : xs) := offset_val (q_last (x_q S)) (x_st S).
Definition rsize (S : xs) := x_cap S - q_last (x_q S).

Definition after_recv (q : rq) (out : list val) (rdy ts : Z) : rq :=
  RQ (q_err q) rdy ts (q_act q) (q_pos q) (q_last q)
     (sublist 0 (q_last q) (q_cts q) ++ out).

Definition again_start (S : xs) (pre : list ev) (q1 : rq) : Prop :=
  let q := x_q S in
  (q_rdy q = 0 /\ pre = [] /\ q1 = q) \/
  (q_rdy q = 1 /\ exists out rdy ts,
     pre = [EvRecv (rbuf S) (rsize S) NGX_AGAIN out rdy ts] /\
     q1 = after_recv q out rdy ts).

Definition post_pending (S : xs) (res : Z) (tr' : list ev) (q' : rq) :=
  let q := x_q S in
  q_pos q < q_last q -> res = q_last q - q_pos q /\ tr' = [] /\ q' = q.

Definition post_read (S : xs) (res : Z) (tr' : list ev) (q' : rq) :=
  let q := x_q S in
  q_pos q = q_last q -> q_rdy q = 1 ->
  exists n out rdy ts rest,
    tr' = EvRecv (rbuf S) (rsize S) n out rdy ts :: rest /\
    (0 < n ->
       res = n /\ rest = [] /\ q_last q + n <= x_cap S /\
       q' = RQ (q_err q) rdy ts (q_act q) (q_pos q) (q_last q + n)
               (sublist 0 (q_last q) (q_cts q) ++ out) /\
       sublist 0 (q_last q) (q_cts q') = sublist 0 (q_last q) (q_cts q) /\
       exists bs : list byte,
         sublist (q_last q) (q_last q + n) (q_cts q') = map Vubyte bs).

Definition post_again (S : xs) (res : Z) (tr' : list ev) (q' : rq) :=
  let q := x_q S in
  q_pos q = q_last q ->
  forall pre q1 rest, again_start S pre q1 -> tr' = pre ++ rest ->
  exists rc,
    rest = (if q_ts q1 =? 0 then [EvAddTimer t] else []) ++
           [EvHandleRead 0 rc] ++
           (if rc =? NGX_OK then [] else [EvClose 500 (with_q S (set_ts 1 q1))]) /\
    res = (if rc =? NGX_OK then NGX_AGAIN else NGX_ERROR) /\
    (rc = NGX_OK -> q' = set_ts 1 q1).

Definition post_closed (S : xs) (res : Z) (tr' : list ev) :=
  let q := x_q S in
  q_pos q = q_last q -> q_rdy q = 1 ->
  forall n out rdy ts rest,
    tr' = EvRecv (rbuf S) (rsize S) n out rdy ts :: rest ->
    n = 0 \/ n = NGX_ERROR ->
    res = NGX_ERROR /\
    rest = (if andb (n =? 0) (7 <=? f_lvl F) then [EvLog 7 0 rd_msg] else []) ++
           [EvFinalize 400
              (with_q S (RQ 1 rdy ts rd_act (q_pos q) (q_last q)
                            (sublist 0 (q_last q) (q_cts q) ++ out)))].

Definition post_result (res : Z) (q' : rq) :=
  res = NGX_AGAIN \/ res = NGX_ERROR \/ (0 < res /\ res = q_last q' - q_pos q').

Definition pre_buffer (S : xs) :=
  let q := x_q S in
  0 <= q_pos q <= q_last q /\ q_last q <= x_cap S /\ x_cap S <= Int64.max_signed /\
  Zlength (q_cts q) = x_cap S.

(** The effect of one call: the five properties of the contract, and two
    amendments (both are facts of its proof, from the ideal of recv, that
    its contract does not export): on a result other than NGX_ERROR,
    [c->error], [rev->ready] and [rev->timer_set] are flags; recv returned
    NGX_AGAIN, NGX_ERROR or a count. *)
Definition RD (S : xs) (res : Z) (tr' : list ev) (S' : xs) : Prop :=
  exists q', S' = with_q S q' /\
  post_pending S res tr' q' /\ post_read S res tr' q' /\ post_again S res tr' q' /\
  post_closed S res tr' /\ post_result res q' /\
  (res <> NGX_ERROR -> flag (q_err q') /\ flag (q_rdy q') /\ flag (q_ts q')) /\
  (q_pos (x_q S) = q_last (x_q S) -> q_rdy (x_q S) = 1 ->
     forall n out rdy ts rest, tr' = EvRecv (rbuf S) (rsize S) n out rdy ts :: rest ->
     n = NGX_AGAIN \/ n = NGX_ERROR \/ 0 <= n).

End Read.

(** ** ngx_http_parse_request_line
    ([nginx/ngx_http_parse_request_line-ideal-model-1.31.10], its contract
    restated over [REQ]) *)

Definition opt_l (o : option Z) (v0 : val) : val :=
  match o with Some z => vl z | None => v0 end.
Definition pval (p : pv) (v0 b : val) : val :=
  match p with PKeep => v0 | PNull => nullval | PAt z => offset_val z b end.
Definition fval (f : bool) (v0 : val) : val := if f then vi 1 else v0.

(** The parser's fields from the model state [m]; [o] holds the values of
    the fields it has not written. *)
Definition pf_rep (o : pf) (b : val) (stv verv : val) (m : st) : pf :=
  PF (vl (s_method m)) verv (pval (s_hp m) (p_hp o) b)
     (fval (s_cx m) (p_cx o)) (fval (s_qu m) (p_qu o)) (fval (s_pl m) (p_pl o))
     (fval (s_em m) (p_em o)) stv
     (pval (s_us m) (p_us o) b) (pval (s_ue m) (p_ue o) b) (pval (s_ux m) (p_ux o) b)
     (pval (s_as m) (p_as o) b) (pval (s_rs m) (p_rs o) b) (pval (s_re m) (p_re o) b)
     (pval (s_me m) (p_me o) b) (pval (s_ss m) (p_ss o) b) (pval (s_se m) (p_se o) b)
     (pval (s_hs m) (p_hs o) b) (pval (s_he m) (p_he o) b)
     (vi (s_minor m)) (vi (s_major m)).

Definition res_of (s : list byte) (pos : Z) (m0 : st) : result := parse (bytes s) pos m0.

Definition parse_pre (S : xs) (s : list byte) (m0 : st) (o : pf) : Prop :=
  let q := x_q S in
  0 <= q_pos q <= Zlength s /\ Zlength s = q_last q /\ Zlength s <= x_cap S /\ 0 < x_cap S /\
  safe (Zlength s) (q_pos q) m0 /\
  sublist 0 (Zlength s) (q_cts q) = map Vubyte s /\
  x_P S = pf_rep o (x_st S) (vl (sst_code (s_q m0))) (p_ver o) m0.

(** After the call: [b->pos] and the fields as the model gives them; the
    bytes after [last] are no longer known (the contract gives them back as
    a [memory_block]). *)
Definition parse_upd (S : xs) (s : list byte) (m0 : st) (o : pf) : xs :=
  let q := x_q S in let R := res_of s (q_pos q) m0 in
  XS (RQ (q_err q) (q_rdy q) (q_ts q) (q_act q) (pos_after (q_pos q) R) (q_last q)
         (sublist 0 (q_last q) (q_cts q) ++ Zrepeat Vundef (x_cap S - q_last q)))
     (x_hb S) (x_st S) (x_cap S) (x_ctmo S) (x_hdl S) (x_L S)
     (pf_rep o (x_st S) (opt_l (r_state R) (vl (sst_code (s_q m0))))
             (opt_l (r_version R) (p_ver o)) (r_st R)).

(** ** ngx_http_alloc_large_header_buffer(r, 1)
    ([nginx/ngx_http_alloc_large_header_buffer-ideal], for a request line) *)

Definition pins (b : val) (pos : Z) (v : val) : Prop :=
  v = nullval \/ exists k, 0 <= k <= pos /\ v = offset_val k b.

Definition ptr_fields (P : pf) : list val :=
  [p_rs P; p_re P; p_me P; p_us P; p_ue P; p_ss P; p_se P; p_hs P; p_he P; p_ux P; p_as P; p_hp P].

(** A pointer that pointed to [old + k] points to [new + k]; NULL stays
    NULL. *)
Definition reloc (b b' : val) (a : Z) (v v' : val) : Prop :=
  (v = nullval /\ v' = nullval) \/ exists k, v = offset_val k b /\ v' = offset_val (k - a) b'.

Definition relocP (b b' : val) (a : Z) (P P' : pf) : Prop :=
  Forall2 (reloc b b' a) (ptr_fields P) (ptr_fields P') /\
  p_method P' = p_method P /\ p_ver P' = p_ver P /\ p_cx P' = p_cx P /\ p_qu P' = p_qu P /\
  p_pl P' = p_pl P /\ p_em P' = p_em P /\ p_state P' = p_state P /\
  p_minor P' = p_minor P /\ p_major P' = p_major P.

(** pre-parser-state and pre-technical, for a request line
    ([request_line] = 1) and this unit's layout: [b->pos] is past at least
    one byte of a buffer of at most PTRDIFF_MAX bytes; [r->state] is an
    integer; every pointer field of the parser is NULL or in
    [[start, pos]]; [request_start] is set once [r->state != 0];
    [schema_end] is set only with [schema_start], [host_end] only with
    [host_start] (the ideal's [nest_ok]).  The ideal asks for the fields
    only where the line can be moved; here they hold at every call.  Its
    pre-conf is in [CONF]; the connection's busy and free buffers and
    their counts are in [REQ] ([aux_at], CL2-04). *)
Definition alloc_pre (S : xs) : Prop :=
  let P := x_P S in let q := x_q S in
  0 < q_pos q <= x_cap S /\ x_cap S <= Int64.max_signed /\ Zlength (q_cts q) = x_cap S /\
  (exists st, p_state P = vl st) /\
  Forall (pins (x_st S) (q_pos q)) (ptr_fields P) /\
  (p_state P <> vl 0 -> p_rs P <> nullval) /\
  (p_se P <> nullval -> p_ss P <> nullval) /\ (p_he P <> nullval -> p_hs P <> nullval).

(** post-crlf (NGX_OK, the buffer emptied); post-too-long and post-limit
    (NGX_DECLINED) and post-memory (NGX_ERROR), [*r] and the buffer as they
    were; post-copy and post-relocate (NGX_OK): [[request_start, pos)]
    copied to the start of another buffer, of at most PTRDIFF_MAX bytes
    (the ideal's pre-conf and pre-technical bound
    large_client_header_buffers.size and a free buffer's length), [pos] and
    [last] right after the copy, every pointer field moved with it. *)
Definition AL (S : xs) (rv : Z) (S' : xs) : Prop :=
  let P := x_P S in let q := x_q S in
  (p_state P = vl 0 ->
     rv = NGX_OK /\ S' = with_q S (RQ (q_err q) (q_rdy q) (q_ts q) (q_act q) 0 0 (q_cts q))) /\
  (p_state P <> vl 0 ->
     (rv = NGX_DECLINED /\ S' = S) \/ (rv = NGX_ERROR /\ S' = S) \/
     (rv = NGX_OK /\ exists a hb' st' cap' cts' P',
        p_rs P = offset_val a (x_st S) /\
        0 <= q_pos q - a <= cap' /\ cap' <= Int64.max_signed /\ Zlength cts' = cap' /\
        sublist 0 (q_pos q - a) cts' = sublist a (q_pos q) (q_cts q) /\
        relocP (x_st S) st' a P P' /\
        S' = XS (RQ (q_err q) (q_rdy q) (q_ts q) (q_act q) (q_pos q - a) (q_pos q - a) cts')
                hb' st' cap' (x_ctmo S) (x_hdl S) (x_L S) P')).

(** ** ngx_http_validate_host(&host, &port, r->pool, 0)
    ([nginx/ngx_http_validate_host-ideal-model]); [q] is the pointer
    ngx_pnalloc returned (the contract's functions). *)

Definition does_alloc (alloc : Z) (up : bool) : bool := negb (alloc =? 0) || up.

Definition vh_ret (m : option (Z * Z * bool)) (alloc : Z) (q : val) : Z :=
  match m with
  | None => NGX_DECLINED
  | Some (_, _, up) =>
      if does_alloc alloc up then (if eq_dec q nullval then NGX_ERROR else NGX_OK)
      else NGX_OK
  end.

Definition vh_host (m : option (Z * Z * bool)) (n : Z) (d : val) (alloc : Z) (q : val)
  : val * val :=
  match m with
  | None => (vl n, d)
  | Some (h, _, up) =>
      if does_alloc alloc up then
        (if eq_dec q nullval then (vl n, nullval) else (vl h, q))
      else (vl h, d)
  end.

Definition vh_buf (m : option (Z * Z * bool)) (s : list byte) (alloc : Z) (q : val)
  : mpred :=
  match m with
  | Some (h, _, up) =>
      if does_alloc alloc up then
        (if eq_dec q nullval then emp
         else data_at Tsh (tarray tuchar h) (lowered h s) q)
      else emp
  | None => emp
  end.

Definition vh_port (m : option (Z * Z * bool)) (alloc : Z) (q : val) (pv : val) : val :=
  match m with
  | Some (_, p, up) =>
      if does_alloc alloc up then
        (if eq_dec q nullval then pv else vi p)
      else vi p
  | None => pv
  end.

(** ** ngx_list_init ([nginx/ngx_list_init-ideal]) *)

Definition list_ok_val (lst pool e : val) (n sz : Z) : reptype t_list :=
  (field_address t_list (DOT _part) lst, ((e, (vl 0, nullval)), (vl sz, (vl n, pool)))).

(** ** The loop's state in the model

    [line_inv S s p0 x m o]: [r->header_in] holds the bytes [s] read so
    far in [[start, last)], [pos] is where the parser stands, the parser's
    fields are [pf_rep] of the model state [m] (with [o] for the fields it
    has not written), and [m] is reached from the byte at [p0] with the
    request start [x] ([Reach]). *)
Definition line_inv (S : xs) (s : list byte) (p0 : Z) (x : pv) (m : st) (o : pf) : Prop :=
  let q := x_q S in
  pre_buffer S /\ 0 < x_cap S /\
  Zlength s = q_last q /\ sublist 0 (Zlength s) (q_cts q) = map Vubyte s /\
  Reach (bytes s) p0 x (q_pos q) m /\
  x_P S = pf_rep o (x_st S) (vl (sst_code (s_q m))) (p_ver o) m /\
  p_cx o = vi 0 /\ p_qu o = vi 0 /\ p_pl o = vi 0 /\ p_em o = vi 0 /\
  flag (q_err q) /\ flag (q_rdy q) /\ flag (q_ts q) /\
  exists sl sd, l_srv (x_L S) = (vl sl, sd).

(** ** What ngx_http_alloc_large_header_buffer leaves to the model

    [al_st m]: the model state after the call returned NGX_OK, with [m] the
    state the parser returned NGX_AGAIN in: unchanged when the buffer was
    emptied ([r->state] = 0, post-crlf), moved by [request_start]
    otherwise (post-copy, post-relocate; [SpecProcessLineMove.shift]).
    [al_ok S m]: [request_start] in [*r] is the model's [s_rs m] whenever
    the line is moved (from [line_inv]: [reach_ptrs], [run_rs_set]). *)
Definition al_st (m : st) : st :=
  match s_q m with
  | QStart => m
  | _ => match s_rs m with PAt a => shift a m | _ => m end
  end.

Definition al_ok (S : xs) (m : st) : Prop :=
  isptr (x_st S) /\
  (s_q m = QStart \/
   exists a, s_rs m = PAt a /\ p_rs (x_P S) = offset_val a (x_st S) /\ 0 <= a <= q_pos (x_q S)).

(** ** The semantics of the function

    One relation per part of the loop body; [Run S m E fin]: from the
    state [S] at the top of the loop (with [rc = NGX_AGAIN]), whose parser
    fields stand for the model state [m] ([line_inv]), the callees record
    [E] until the loop is left, with [*r] then described by [fin] (Some
    state, or [None] when a callee took it).  The parser is called with
    the model state [m] the loop carries, and the state the next round
    starts from is named: [r_st] of the parse after NGX_AGAIN, [al_st]
    after the buffer was emptied or the line moved.  On NGX_AGAIN from the
    read, the request left for the next call still stands for [m]. *)

Section Sem.
Variables (t : Z) (rd_msg rd_act : val) (F : fx) (gv : globals).

Definition off (p : pv) : Z := match p with PAt z => z | _ => 0 end.

(** The offset of the pointer [v] from [b] (both in one block). *)
Definition off_of (b v : val) : Z :=
  match b, v with
  | Vptr _ i, Vptr _ j => Ptrofs.unsigned j - Ptrofs.unsigned i
  | _, _ => 0
  end.

(** post-request-line, post-protocol: the fields set after NGX_OK, with
    [m] the parser's state. *)
Definition line_set (S : xs) (m : st) : xs :=
  let b := x_st S in let L := x_L S in let a := off (s_rs m) in
  with_L S (LF (l_list L) (l_srv L)
               (vl (off (s_re m) - a), offset_val a b)
               (vl (off (s_me m) - a + 1), offset_val a b)
               (match s_hp m with PAt h => vl (off (s_re m) - h) | _ => l_hplen L end)
               (l_schema L) (vl (q_pos (x_q S) - a)) (l_port L)).

Definition schema_set (S : xs) (m : st) : xs :=
  let b := x_st S in let L := x_L S in
  match s_se m with
  | PAt e => with_L S (LF (l_list L) (l_srv L) (l_line L) (l_mname L) (l_hplen L)
                          (vl (e - off (s_ss m)), offset_val (off (s_ss m)) b)
                          (l_len L) (l_port L))
  | _ => S
  end.

Definition srv_set (S : xs) (h : val * val) (port : val) : xs :=
  let L := x_L S in
  with_L S (LF (l_list L) h (l_line L) (l_mname L) (l_hplen L) (l_schema L) (l_len L) port).

Definition list_set (S : xs) (v : reptype t_list) : xs :=
  let L := x_L S in
  with_L S (LF v (l_srv L) (l_line L) (l_mname L) (l_hplen L) (l_schema L) (l_len L) (l_port L)).

Definition with_uri (S : xs) (qu pl ux ars : val) : xs :=
  let P := x_P S in
  with_P S (PF (p_method P) (p_ver P) (p_hp P) (p_cx P) qu pl (p_em P) (p_state P)
               (p_us P) (p_ue P) ux ars (p_rs P) (p_re P) (p_me P) (p_ss P)
               (p_se P) (p_hs P) (p_he P) (p_minor P) (p_major P)).

Definition act_set (S : xs) (act hdl : val) : xs :=
  let q := x_q S in
  XS (RQ (q_err q) (q_rdy q) (q_ts q) act (q_pos q) (q_last q) (q_cts q))
     (x_hb S) (x_st S) (x_cap S) (x_ctmo S) hdl (x_L S) (x_P S).

Definition hlen (S : xs) : val := fst (l_srv (x_L S)).

(** post-next: the version test and what follows. *)
Inductive Next (S : xs) (ver : Z) : list ev -> option xs -> Prop :=
  | next_09 :
      ver < 1000 -> hlen S <> vl 0 ->
      Next S ver [EvProcess S] None
  | next_09_vs rcv :
      ver < 1000 -> hlen S = vl 0 -> rcv <> NGX_ERROR ->
      Next S ver [EvVS (l_srv (x_L S)) rcv; EvProcess S] None
  | next_09_vs_error :
      ver < 1000 -> hlen S = vl 0 ->
      Next S ver [EvVS (l_srv (x_L S)) NGX_ERROR] None
  | next_list_error v :
      1000 <= ver ->
      Next S ver [EvClose 500 (list_set S v)] None
  | next_headers e :
      1000 <= ver -> isptr e ->
      Next S ver [EvHeaders (act_set (list_set S (list_ok_val
                    (field_address t_req (DOT _headers_in DOT _headers) (f_r F))
                    (f_pool F) e 20 56)) (gv ___stringlit_7) (gv _ngx_http_process_request_headers))]
           None.

(** post-absolute-host: with [m] the parser's state and [S] the state after
    the scheme. *)
Inductive Host (S : xs) (m : st) (ver : Z) : list ev -> option xs -> Prop :=
  | host_none E fin :
      s_he m = PNull -> Next S ver E fin -> Host S m ver E fin
  | host_declined hs he sh q :
      s_hs m = PAt hs -> s_he m = PAt he -> sublist hs he (q_cts (x_q S)) = map Vubyte sh ->
      vh_ret (host_model (bytes sh)) 0 q = NGX_DECLINED ->
      Host S m ver (logif (f_lvl F) (EvLog 7 0 (gv ___stringlit_6)) ++ [EvFinalize 400 S]) None
  | host_error hs he sh q :
      s_hs m = PAt hs -> s_he m = PAt he -> sublist hs he (q_cts (x_q S)) = map Vubyte sh ->
      vh_ret (host_model (bytes sh)) 0 q = NGX_ERROR ->
      Host S m ver [EvClose 500 S] None
  | host_vs_error hs he sh q :
      s_hs m = PAt hs -> s_he m = PAt he -> sublist hs he (q_cts (x_q S)) = map Vubyte sh ->
      vh_ret (host_model (bytes sh)) 0 q = NGX_OK ->
      Host S m ver [EvVS (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q)
                         NGX_ERROR] None
  | host_ok hs he sh q rcv E fin :
      s_hs m = PAt hs -> s_he m = PAt he -> sublist hs he (q_cts (x_q S)) = map Vubyte sh ->
      vh_ret (host_model (bytes sh)) 0 q = NGX_OK -> rcv <> NGX_ERROR ->
      Next (srv_set S (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q)
                      (vh_port (host_model (bytes sh)) 0 q Vundef)) ver E fin ->
      Host S m ver (EvVS (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st S)) 0 q)
                         rcv :: E) fin.

(** After NGX_OK, with [m] the parser's state: the line fields, then
    ngx_http_process_request_uri (which may change quoted_uri,
    plus_in_uri, uri_ext and args_start: ngx_http_parse_complex_uri
    writes them; on an error it took the request), the scheme, the host. *)
Inductive Ok (S : xs) (m : st) (ver : Z) : list ev -> option xs -> Prop :=
  | ok_uri_error rc :
      rc <> NGX_OK -> Ok S m ver [EvUri (line_set S m) rc] None
  | ok_uri qu pl ux ars E fin :
      Host (schema_set (with_uri (line_set S m) qu pl ux ars) m) m ver E fin ->
      Ok S m ver (EvUri (line_set S m) NGX_OK :: E) fin.

(** post-too-long: [r->request_line] = [[request_start, end)]. *)
Definition too_long (S : xs) : xs :=
  let L := x_L S in let P := x_P S in
  with_L S (LF (l_list L) (l_srv L)
               (vl (x_cap S - off_of (x_st S) (p_rs P)), p_rs P)
               (l_mname L) (l_hplen L) (l_schema L) (l_len L) (l_port L)).

Definition code_of (rc : Z) : Z := if rc =? 12 then 505 else 400.

(** The loop, from its top with [rc = NGX_AGAIN]. *)
Inductive Run : xs -> st -> list ev -> option xs -> Prop :=
  | run_stop S m res E S' :
      RD t rd_msg rd_act F S res E S' -> res = NGX_AGAIN \/ res = NGX_ERROR ->
      (res = NGX_AGAIN -> exists s p0 x o, line_inv S' s p0 x m o) ->
      Run S m E (if res =? NGX_AGAIN then Some S' else None)
  | run_ok S m n E1 S1 s o E2 fin :
      RD t rd_msg rd_act F S n E1 S1 -> 0 < n -> parse_pre S1 s m o ->
      r_rc (res_of s (q_pos (x_q S1)) m) = NGX_OK ->
      Ok (parse_upd S1 s m o) (r_st (res_of s (q_pos (x_q S1)) m))
         (match r_version (res_of s (q_pos (x_q S1)) m) with Some v => v | None => 0 end) E2 fin ->
      Run S m (E1 ++ E2) fin
  | run_err S m n E1 S1 s o rc :
      RD t rd_msg rd_act F S n E1 S1 -> 0 < n -> parse_pre S1 s m o ->
      rc = r_rc (res_of s (q_pos (x_q S1)) m) -> rc <> NGX_OK -> rc <> NGX_AGAIN ->
      Run S m (E1 ++ logif (f_lvl F) (EvLog 7 0 (client_msg gv rc)) ++
             [EvFinalize (code_of rc) (parse_upd S1 s m o)]) None
  | run_more S m n E1 S1 s o E2 fin :
      RD t rd_msg rd_act F S n E1 S1 -> 0 < n -> parse_pre S1 s m o ->
      r_rc (res_of s (q_pos (x_q S1)) m) = NGX_AGAIN ->
      q_pos (x_q (parse_upd S1 s m o)) <> x_cap S1 ->
      Run (parse_upd S1 s m o) (r_st (res_of s (q_pos (x_q S1)) m)) E2 fin ->
      Run S m (E1 ++ E2) fin
  | run_alloc_error S m n E1 S1 s o S3 :
      RD t rd_msg rd_act F S n E1 S1 -> 0 < n -> parse_pre S1 s m o ->
      r_rc (res_of s (q_pos (x_q S1)) m) = NGX_AGAIN ->
      q_pos (x_q (parse_upd S1 s m o)) = x_cap S1 ->
      AL (parse_upd S1 s m o) NGX_ERROR S3 ->
      Run S m (E1 ++ [EvClose 500 S3]) None
  | run_too_long S m n E1 S1 s o :
      RD t rd_msg rd_act F S n E1 S1 -> 0 < n -> parse_pre S1 s m o ->
      r_rc (res_of s (q_pos (x_q S1)) m) = NGX_AGAIN ->
      q_pos (x_q (parse_upd S1 s m o)) = x_cap S1 ->
      AL (parse_upd S1 s m o) NGX_DECLINED (parse_upd S1 s m o) ->
      Run S m (E1 ++ logif (f_lvl F) (EvLog 7 0 (gv ___stringlit_8)) ++
             [EvFinalize 414 (too_long (parse_upd S1 s m o))]) None
  | run_alloc_ok S m n E1 S1 s o S3 E2 fin :
      RD t rd_msg rd_act F S n E1 S1 -> 0 < n -> parse_pre S1 s m o ->
      r_rc (res_of s (q_pos (x_q S1)) m) = NGX_AGAIN ->
      q_pos (x_q (parse_upd S1 s m o)) = x_cap S1 ->
      AL (parse_upd S1 s m o) NGX_OK S3 ->
      al_ok (parse_upd S1 s m o) (r_st (res_of s (q_pos (x_q S1)) m)) ->
      Run S3 (al_st (r_st (res_of s (q_pos (x_q S1)) m))) E2 fin -> Run S m (E1 ++ E2) fin.

End Sem.

(** [Next] does not depend on the log level. *)
Lemma Next_lvl F gv lv S ver E fin :
  Next (with_lvl F lv) gv S ver E fin -> Next F gv S ver E fin.
Proof.
  intro H. inversion H; subst.
  - apply next_09; assumption.
  - apply next_09_vs; assumption.
  - apply next_09_vs_error; assumption.
  - apply next_list_error; assumption.
  - apply (next_headers F gv S ver e); assumption.
Qed.

(** ** From the contract of ngx_http_process_request_uri
    ([nginx/ngx_http_process_request_uri-ideal-exten-dots]) *)

Definition optp (o : option Z) (b : val) : val :=
  match o with Some z => offset_val z b | None => nullval end.

Definition args_pre (bs : list Z) (ast : option Z) : Prop :=
  match ast with
  | None => True
  | Some a => 1 <= a <= Zlength bs /\ Znth (a - 1) bs = 63
  end.

Definition pv_opt (p : pv) : option Z :=
  match p with PAt z => Some z | _ => None end.

Definition normal_pre (bs : list Z) (ast ext : option Z) : Prop :=
  exists pe, 0 < pe <= Zlength bs /\
    SpecRequestLineProps.normal_path (sublist 0 pe bs) /\
    ext = pv_opt (SpecRequestLineProps.ext_scan 0 (sublist 0 pe bs)) /\
    ((ast = None /\ pe = Zlength bs) \/
     (ast = Some (pe + 1) /\ Znth pe bs = 63 /\
      Forall (fun c => c <> 35) (sublist (pe + 1) (Zlength bs) bs))).

Definition uflags (cx qu epi : bool) : bool := cx || qu || epi.
Definition b2z (b : bool) : Z := if b then 1 else 0.

(** ** The contract *)

(** What ngx_http_process_request_headers is given in [r->header_in]
    (its ideal's pre-event): the buffer is as ngx_http_read_request_header
    needs it, [[start, last)] holds the bytes [s] read so far, and [pos] is
    right after the LF that ended the request line. *)
Definition hdr_buf (S : xs) (s : list byte) : Prop :=
  let q := x_q S in
  pre_buffer S /\ Zlength s = q_last q /\ sublist 0 (Zlength s) (q_cts q) = map Vubyte s /\
  1 <= q_pos q /\ Znth (q_pos q - 1) s = Byte.repr 10 /\
  flag (q_err q) /\ flag (q_rdy q) /\ flag (q_ts q).

(** What it is given in [r->request_length] (its ideal's
    pre-request-length, for a fresh header parser): not negative, and the
    rest of the buffer can be counted into it. *)
Definition len_ok (S : xs) : Prop :=
  exists rl, l_len (x_L S) = vl rl /\ 0 <= rl /\
             rl + (x_cap S - q_pos (x_q S)) <= Int64.max_signed.

Definition with_ctmo (S : xs) (z : Z) : xs :=
  XS (x_q S) (x_hb S) (x_st S) (x_cap S) z (x_hdl S) (x_L S) (x_P S).

Definition fin_at (F : fx) (fin : option xs) : mpred :=
  match fin with Some S1 => REQ F S1 | None => emp end.

(** The request the function leaves to a later call of this handler meets
    its precondition again. *)
Definition fin_ok (fin : option xs) : Prop :=
  match fin with
  | Some S1 => exists s p0 x m o, line_inv S1 s p0 x m o
  | None => True
  end.

(** Blocks the request owns besides [*r] (from the pool). *)
Definition junk (X : list (val * Z)) : mpred :=
  fold_right_sepcon (map (fun pn => memory_block Tsh (snd pn) (fst pn)) X).

Lemma func_ptr'_dup f v : func_ptr' f v |-- func_ptr' f v * func_ptr' f v.
Proof.
  unfold func_ptr'. rewrite corable_andp_sepcon1 by apply corable_func_ptr.
  rewrite emp_sepcon. apply andp_right; [apply andp_left1; auto | auto].
Qed.

Section Specs.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (t : Z) (rd_msg rd_act : val).

(** The ideal of [ngx_recv_pt] (from the proof of
    ngx_http_read_request_header), over this layout, as that proof states
    it: the handler owns [c->read], [c->recv], [c->log], [c->error],
    [rev->ready], [rev->timer_set], the log and the buffer it fills. *)
Definition rcv_conn (sh : share) (c rev fp lg : val) (err : Z) : mpred :=
  (fat sh t_conn (DOT _read) rev c * fat sh t_conn (DOT _recv) fp c *
   fat sh t_conn (DOT _log) lg c * fat sh t_conn (DOT _error) (vi err) c)%logic.
Definition rcv_ev (sh : share) (rev : val) (rdy ts : Z) : mpred :=
  (fat sh t_ev (DOT _ready) (vi rdy) rev * fat sh t_ev (DOT _timer_set) (vi ts) rev)%logic.

Definition recv_spec : funspec :=
  WITH sh : share, c : val, rev : val, fp : val, lg : val, err : Z,
       rdy : Z, ts : Z, lvl : Z, act : val, buf : val, size : Z,
       cts : list val, tr : list ev
  PRE [ tptr t_conn, tptr tuchar, tulong ]
    PROP (writable_share sh; Zlength cts = size; 0 <= size <= Int64.max_signed)
    PARAMS (c; buf; vl size)
    SEP (rec tr; rcv_conn sh c rev fp lg err; rcv_ev sh rev rdy ts;
         dat sh t_log (vl lvl, act) lg; dat sh (tarray tuchar size) cts buf)
  POST [ tlong ]
    EX n : Z, EX out : list val, EX rdy' : Z, EX ts' : Z,
    PROP (n = NGX_AGAIN \/ n = NGX_ERROR \/ n = 0 \/ 1 <= n <= size;
          Zlength out = size;
          0 < n -> exists bs : list byte, sublist 0 n out = map Vubyte bs;
          flag rdy'; flag ts')
    RETURN (vl n)
    SEP (rec (tr ++ [EvRecv buf size n out rdy' ts']);
         rcv_conn sh c rev fp lg err; rcv_ev sh rev rdy' ts';
         dat sh t_log (vl lvl, act) lg; dat sh (tarray tuchar size) out buf).

Definition read_spec :=
 DECLARE _ngx_http_read_request_header
  WITH F : fx, Sx : xs, tr : list ev, gv : globals
  PRE [ tptr t_req ]
    PROP (pre_buffer Sx; flag (q_err (x_q Sx)); flag (q_rdy (x_q Sx)); flag (q_ts (x_q Sx));
          0 <= f_lvl F <= Int64.max_unsigned)
    PARAMS (f_r F)
    GLOBALS (gv)
    SEP (rec tr; REQ F Sx; func_ptr' recv_spec (f_fp F); CONF (f_sc F) gv)
  POST [ tlong ]
    EX res : Z, EX tr' : list ev, EX Sx' : xs,
    PROP (RD t rd_msg rd_act F Sx res tr' Sx')
    RETURN (vl res)
    SEP (rec (tr ++ tr'); if res =? NGX_ERROR then emp else REQ F Sx';
         func_ptr' recv_spec (f_fp F); CONF (f_sc F) gv).

Definition parse_spec :=
 DECLARE _ngx_http_parse_request_line
  WITH F : fx, Sx : xs, s : list byte, m0 : st, o : pf, tr : list ev, gv : globals
  PRE [ tptr t_req, tptr t_buf ]
    PROP (parse_pre Sx s m0 o)
    PARAMS (f_r F; x_hb Sx)
    GLOBALS (gv)
    SEP (rec tr; REQ F Sx; usual_at gv; CONF (f_sc F) gv)
  POST [ tlong ]
    PROP ()
    RETURN (vl (r_rc (res_of s (q_pos (x_q Sx)) m0)))
    SEP (rec tr; REQ F (parse_upd Sx s m0 o); usual_at gv; CONF (f_sc F) gv).

(** [nginx/ngx_http_alloc_large_header_buffer-ideal], revision 2, for
    [request_line] = 1, restated over [REQ]: [alloc_pre] is its
    pre-parser-state and pre-technical, [AL] the cases of its post. *)
Definition alloc_spec :=
 DECLARE _ngx_http_alloc_large_header_buffer
  WITH F : fx, Sx : xs, tr : list ev, gv : globals
  PRE [ tptr t_req, tulong ]
    PROP (alloc_pre Sx)
    PARAMS (f_r F; vl 1)
    GLOBALS (gv)
    SEP (rec tr; REQ F Sx; CONF (f_sc F) gv)
  POST [ tlong ]
    EX rv : Z, EX Sx' : xs,
    PROP (AL Sx rv Sx')
    RETURN (vl rv)
    SEP (rec tr; REQ F Sx'; CONF (f_sc F) gv).

Definition uri_spec :=
 DECLARE _ngx_http_process_request_uri
  WITH F : fx, Sx : xs, u : Z, s : list byte, x : byte, cx : bool, qu : bool, epi : bool,
       ast : option Z, ext : option Z, tr : list ev, gv : globals
  PRE [ tptr t_req ]
    PROP (0 < Zlength s < Int64.max_signed; 0 <= u; u + Zlength s + 1 <= x_cap Sx;
          p_us (x_P Sx) = offset_val u (x_st Sx);
          p_ue (x_P Sx) = offset_val (u + Zlength s) (x_st Sx);
          sublist u (u + Zlength s + 1) (q_cts (x_q Sx)) = map Vubyte (s ++ [x]);
          p_cx (x_P Sx) = vi (b2z cx); p_qu (x_P Sx) = vi (b2z qu); p_em (x_P Sx) = vi (b2z epi);
          p_ux (x_P Sx) = optp ext (offset_val u (x_st Sx));
          p_as (x_P Sx) = optp ast (offset_val u (x_st Sx));
          args_pre (bytes s) ast;
          Znth 0 (bytes s) = (if epi then 63 else 47);
          uflags cx qu epi = false -> normal_pre (bytes s) ast ext;
          isptr (f_pool F))
    PARAMS (f_r F)
    SEP (rec tr; REQ F Sx; CONF (f_sc F) gv)
  POST [ tlong ]
    EX rc : Z, EX qu' : val, EX pl' : val, EX ux' : val, EX ars' : val,
    PROP (rc = NGX_OK \/ rc = NGX_ERROR)
    RETURN (vl rc)
    SEP (rec (tr ++ [EvUri Sx rc]); CONF (f_sc F) gv;
         if rc =? NGX_OK then REQ F (with_uri Sx qu' pl' ux' ars') else emp).

Definition vh_spec :=
 DECLARE _ngx_http_validate_host
  WITH F : fx, Sx : xs, h : val, pp : val, hs : Z, he : Z, sh : list byte, pv0 : val
  PRE [ tptr t_str, tptr tushort, tptr t_pool, tulong ]
    PROP (0 <= hs <= he; he <= x_cap Sx; Zlength sh = he - hs;
          sublist hs he (q_cts (x_q Sx)) = map Vubyte sh; Zlength sh < Int64.max_unsigned)
    PARAMS (h; pp; f_pool F; vl 0)
    SEP (REQ F Sx; dat Tsh t_str (vl (he - hs), offset_val hs (x_st Sx)) h;
         dat Tsh tushort pv0 pp)
  POST [ tlong ]
    EX q : val,
    PROP ()
    RETURN (vl (vh_ret (host_model (bytes sh)) 0 q))
    SEP (REQ F Sx;
         dat Tsh t_str (vh_host (host_model (bytes sh)) (he - hs) (offset_val hs (x_st Sx)) 0 q) h;
         vh_buf (host_model (bytes sh)) sh 0 q;
         dat Tsh tushort (vh_port (host_model (bytes sh)) 0 q pv0) pp).

(** ngx_http_set_virtual_server (no ideal before; minimal, from what this
    function needs, src/http/ngx_http_request.c:1197 and 1208): reads
    [*h] (a local, or [r->headers_in.server] when [inr]), selects the
    server; NGX_ERROR after it closed the request.  Otherwise the request
    is as it was but for [c->log->log_level], which it may set from the
    selected server's error log (line 2551). *)
Definition vs_spec :=
 DECLARE _ngx_http_set_virtual_server
  WITH F : fx, Sx : xs, h : val, hv : val * val, inr : bool, X : list (val * Z), tr : list ev,
       gv : globals
  PRE [ tptr t_req, tptr t_str ]
    PROP (inr = true -> h = field_address t_req (DOT _headers_in DOT _server) (f_r F) /\
                        hv = l_srv (x_L Sx))
    PARAMS (f_r F; h)
    SEP (rec tr; REQ F Sx; junk X; CONF (f_sc F) gv; if inr then emp else dat Tsh t_str hv h)
  POST [ tlong ]
    EX rc : Z, EX lv : Z,
    PROP (Int64.min_signed <= rc <= Int64.max_signed)
    RETURN (vl rc)
    SEP (rec (tr ++ [EvVS hv rc]); CONF (f_sc F) gv; if inr then emp else dat Tsh t_str hv h;
         if rc =? NGX_ERROR then emp else REQ (with_lvl F lv) Sx * junk X).

(** [nginx/ngx_list_init-ideal], as written. *)
Definition list_init_spec :=
 DECLARE _ngx_list_init
  WITH lst : val, pool : val, n : Z, sz : Z, v0 : reptype t_list
  PRE [ tptr t_list, tptr t_pool, tulong, tulong ]
    PROP (0 < n; 0 < sz; n * sz <= Int64.max_unsigned)
    PARAMS (lst; pool; vl n; vl sz)
    SEP (dat Tsh t_list v0 lst)
  POST [ tlong ]
    EX rc : Z, EX e : val, EX v : reptype t_list,
    PROP (rc = 0 /\ isptr e /\ v = list_ok_val lst pool e n sz \/ rc = -1)
    RETURN (vl rc)
    SEP (dat Tsh t_list v lst; if rc =? 0 then memory_block Tsh (n * sz) e else emp).

(** ngx_http_process_request (no ideal before; minimal, from line 1214):
    takes the request. *)
Definition process_spec :=
 DECLARE _ngx_http_process_request
  WITH F : fx, Sx : xs, X : list (val * Z), tr : list ev, gv : globals
  PRE [ tptr t_req ]
    PROP ()
    PARAMS (f_r F)
    SEP (rec tr; REQ F Sx; junk X; CONF (f_sc F) gv)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (rec (tr ++ [EvProcess Sx]); CONF (f_sc F) gv).

(** [nginx/ngx_http_process_request_headers-ideal], pre-event and
    pre-request-length, as this function establishes them: rev->data = c
    and c->data = r (in [REQ]); the header list initialised, its block [e]
    among the blocks [X] the request owns; the parser state 0;
    [r->header_in] as [hdr_buf] says; [r->request_length] as [len_ok]
    says; c->recv.  It takes the request. *)
Definition headers_spec :=
 DECLARE _ngx_http_process_request_headers
  WITH F : fx, Sx : xs, e : val, s : list byte, X : list (val * Z), tr : list ev,
       gv : globals
  PRE [ tptr t_ev ]
    PROP (l_list (x_L Sx) = list_ok_val (field_address t_req (DOT _headers_in DOT _headers) (f_r F))
                                       (f_pool F) e 20 56;
          In (e, 1120) X;
          p_state (x_P Sx) = vl 0;
          hdr_buf Sx s;
          len_ok Sx)
    PARAMS (f_rev F)
    SEP (rec tr; REQ F Sx; junk X; func_ptr' recv_spec (f_fp F); CONF (f_sc F) gv)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (rec (tr ++ [EvHeaders Sx]); CONF (f_sc F) gv).

(** ngx_http_finalize_request and ngx_http_close_request (new ideals
    [-ideal-process-line]): they may free the request, so they take all of
    its memory and the blocks [X] the request owns (from its pool).  With
    [X] empty these are the ideals [-read-header] (over that unit's part of
    [REQ]); with [X] the one block of r->uri.data, [-process-uri]. *)
Definition finalize_spec :=
 DECLARE _ngx_http_finalize_request
  WITH F : fx, Sx : xs, X : list (val * Z), rc : Z, tr : list ev
  PRE [ tptr t_req, tlong ]
    PROP (Int64.min_signed <= rc <= Int64.max_signed)
    PARAMS (f_r F; vl rc)
    SEP (rec tr; REQ F Sx; junk X)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (rec (tr ++ [EvFinalize rc Sx])).

Definition close_spec :=
 DECLARE _ngx_http_close_request
  WITH F : fx, Sx : xs, X : list (val * Z), rc : Z, tr : list ev
  PRE [ tptr t_req, tlong ]
    PROP (Int64.min_signed <= rc <= Int64.max_signed)
    PARAMS (f_r F; vl rc)
    SEP (rec tr; REQ F Sx; junk X)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (rec (tr ++ [EvClose rc Sx])).

(** ngx_log_error_core ([nginx/ngx_log_error_core-ideal-read-header]). *)
Definition log_spec :=
 DECLARE _ngx_log_error_core
  WITH shf : share, lvl : Z, lg : val, lv : Z, act : val, err : Z, fmt : val,
       s : list byte, tr : list ev
  PRE [ tulong, tptr t_log, tint, tptr tschar ]
    PROP (readable_share shf; 0 <= lvl <= Int64.max_unsigned;
          Int.min_signed <= err <= Int.max_signed)
    PARAMS (vl lvl; lg; vi err; fmt)
    SEP (rec tr; dat Tsh t_log (vl lv, act) lg; cstring shf s fmt)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (rec (tr ++ [EvLog lvl err fmt]); dat Tsh t_log (vl lv, act) lg; cstring shf s fmt).

(** ngx_http_run_posted_requests (no ideal before; minimal, line 1275). *)
Definition posted_spec :=
 DECLARE _ngx_http_run_posted_requests
  WITH c : val, tr : list ev
  PRE [ tptr t_conn ]
    PROP ()
    PARAMS (c)
    SEP (rec tr)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (rec (tr ++ [EvPosted])).

(** What the function does: on rev->timedout (post-timeout) the log line
    and close with 408, nothing else; otherwise [Run], then
    ngx_http_run_posted_requests. *)
Definition Main (F : fx) (gv : globals) (S0 : xs) (m : st) (E : list ev) (fin : option xs) : Prop :=
  if f_etmo F =? 0 then
    exists E', Run t rd_msg rd_act F gv S0 m E' fin /\ E = E' ++ [EvPosted]
  else
    E = logif (f_lvl F) (EvLog 7 110 (gv ___stringlit_5)) ++ [EvClose 408 (with_ctmo S0 1)] /\
    fin = None.

Definition process_line_spec :=
 DECLARE _ngx_http_process_request_line
  WITH F : fx, S0 : xs, s : list byte, p0 : Z, x : pv, m : st, o : pf, gv : globals,
       tr : list ev
  PRE [ tptr t_ev ]
    PROP (line_inv S0 s p0 x m o; 0 <= f_lvl F <= Int64.max_unsigned;
          0 <= f_etmo F <= Int.max_unsigned; isptr (f_pool F))
    PARAMS (f_rev F)
    GLOBALS (gv)
    SEP (rec tr; REQ F S0; func_ptr' recv_spec (f_fp F); CONF (f_sc F) gv;
         fold_right_sepcon (GLOB gv))
  POST [ tvoid ]
    EX E : list ev, EX fin : option xs,
    PROP (Main F gv S0 m E fin; fin_ok fin)
    RETURN ()
    SEP (rec (tr ++ E); fin_at F fin; func_ptr' recv_spec (f_fp F); CONF (f_sc F) gv;
         fold_right_sepcon (GLOB gv)).

Definition Gprog : funspecs :=
  [read_spec; parse_spec; alloc_spec; uri_spec; vh_spec; vs_spec; list_init_spec;
   process_spec; headers_spec; finalize_spec; close_spec; log_spec; posted_spec;
   process_line_spec].

End Specs.
