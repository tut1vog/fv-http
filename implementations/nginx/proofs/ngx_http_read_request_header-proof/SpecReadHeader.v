(** * ngx_http_read_request_header (nginx-1.31.10): the contract and the
    ideals of its callees

    The C is [c/ngx_http_read_request_header.c] (the original body over an
    LP64 shim).  The callees' effects are recorded in a list of events,
    [rec tr], an abstract predicate of the Section: only a callee's
    postcondition can extend it, so the proof of the caller cannot write it,
    and the caller's postcondition states its result against what the callees
    recorded.  A callee that may free the request ([ngx_http_finalize_request],
    [ngx_http_close_request]) takes all of the request's memory and gives none
    back; its event records the state it was handed. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import Strings.String Strings.Ascii.
From NginxFV Require Import ngx_http_read_request_header.
From NginxFV Require LogFmt.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Notation dat := (@data_at CompSpecs).

Definition NGX_OK : Z := 0.
Definition NGX_ERROR : Z := -1.
Definition NGX_AGAIN : Z := -2.
Definition NGX_LOG_INFO : Z := 7.

Definition t_req  := Tstruct _ngx_http_request_s noattr.
Definition t_conn := Tstruct _ngx_connection_s noattr.
Definition t_ev   := Tstruct _ngx_event_s noattr.
Definition t_log  := Tstruct _ngx_log_s noattr.
Definition t_buf  := Tstruct _ngx_buf_s noattr.
Definition t_mod  := Tstruct _ngx_module_s noattr.
Definition t_cscf := Tstruct _ngx_http_core_srv_conf_s noattr.

(** What does not change: the request [r], its connection [c], the read
    event [rev], the log [lg], the header buffer [hb], the start [st] and size
    [cap] of its memory, the recv handler [fp], [r->srv_conf] and the log
    level. *)
Record fx := FX {
  f_r : val; f_c : val; f_rev : val; f_lg : val; f_hb : val;
  f_st : val; f_cap : Z; f_fp : val; f_sc : val; f_lvl : Z }.

(** What may change: [c->error], [rev->ready], [rev->timer_set],
    [c->log->action], [pos] and [last] as offsets from [start], and the bytes
    of [[start, end)]. *)
Record rq := RQ {
  q_err : Z; q_rdy : Z; q_ts : Z; q_act : val;
  q_pos : Z; q_last : Z; q_cts : list val }.

Definition set_ts (t : Z) (q : rq) :=
  RQ (q_err q) (q_rdy q) t (q_act q) (q_pos q) (q_last q) (q_cts q).

(** The events the callees record. *)
Inductive ev : Type :=
  | EvRecv (c buf : val) (size n : Z) (out : list val) (rdy ts : Z)
      (* c->recv(c, buf, size) returned n, left out in [buf, buf + size) and
         rev->ready = rdy, rev->timer_set = ts *)
  | EvAddTimer (rev : val) (t : Z)              (* ngx_add_timer(rev, t) *)
  | EvHandleRead (rev : val) (flags rc : Z)     (* ngx_handle_read_event(rev, flags) = rc *)
  | EvLog (lvl : Z) (lg : val) (err : Z) (fmt : val)   (* ngx_log_error_core *)
  | EvFinalize (F : fx) (rc : Z) (q : rq)       (* ngx_http_finalize_request(r, rc), handed q *)
  | EvClose (F : fx) (rc : Z) (q : rq).         (* ngx_http_close_request(r, rc), handed q *)

Definition flag (z : Z) := z = 0 \/ z = 1.

(** Each structure field by field: the shared shim (UL) has more fields
    than this function uses, and the contract owns only these. *)
Definition ev_at sh rev rdy ts :=
  (field_at sh t_ev (DOT _ready) (Vint (Int.repr rdy)) rev *
   field_at sh t_ev (DOT _timer_set) (Vint (Int.repr ts)) rev)%logic.
Definition log_at sh lg lvl act :=
  dat sh t_log (Vlong (Int64.repr lvl), act) lg.
Definition conn_at sh c rev fp lg err :=
  (field_at sh t_conn (DOT _read) rev c *
   field_at sh t_conn (DOT _recv) fp c *
   field_at sh t_conn (DOT _log) lg c *
   field_at sh t_conn (DOT _error) (Vint (Int.repr err)) c)%logic.

Definition cscf_at sh t cscf :=
  field_at sh t_cscf (DOT _client_header_timeout) (Vlong (Int64.repr t)) cscf.

Definition req_at (sh : share) (F : fx) (q : rq) : mpred :=
  (field_at sh t_req (DOT _connection) (f_c F) (f_r F) *
  field_at sh t_req (DOT _srv_conf) (f_sc F) (f_r F) *
  field_at sh t_req (DOT _header_in) (f_hb F) (f_r F) *
  conn_at sh (f_c F) (f_rev F) (f_fp F) (f_lg F) (q_err q) *
  ev_at sh (f_rev F) (q_rdy q) (q_ts q) *
  log_at sh (f_lg F) (f_lvl F) (q_act q) *
  field_at sh t_buf (DOT _pos) (offset_val (q_pos q) (f_st F)) (f_hb F) *
  field_at sh t_buf (DOT _last) (offset_val (q_last q) (f_st F)) (f_hb F) *
  field_at sh t_buf (DOT _start) (f_st F) (f_hb F) *
  field_at sh t_buf (DOT _end) (offset_val (f_cap F) (f_st F)) (f_hb F) *
  dat sh (tarray tuchar (f_cap F)) (q_cts q) (f_st F))%logic.

(** The format string of the one log call. *)
Definition msg_closed : list byte :=
  map Byte.repr (map Z.of_nat (map Ascii.nat_of_ascii
    (list_ascii_of_string "client prematurely closed connection"))).

Section Specs.
Variable rec : list ev -> mpred.

(** The ideal of [ngx_recv_pt], every [c->recv] handler (from what
    ngx_http_read_request_header needs, src/http/ngx_http_request.c:1617):
    it may read the connection and its log and change [rev->ready] and
    [rev->timer_set]; it writes only [[buf, buf + size)]; it returns
    NGX_AGAIN, NGX_ERROR, 0 or a count n in [1, size], the first n bytes of
    the buffer then being defined bytes; and it records the call. *)
Definition recv_spec : funspec :=
  WITH sh : share, c : val, rev : val, fp : val, lg : val, err : Z,
       rdy : Z, ts : Z, lvl : Z, act : val, buf : val, size : Z,
       cts : list val, tr : list ev
  PRE [ tptr t_conn, tptr tuchar, tulong ]
    PROP (writable_share sh; Zlength cts = size; 0 <= size <= Int64.max_signed)
    PARAMS (c; buf; Vlong (Int64.repr size))
    SEP (rec tr; conn_at sh c rev fp lg err; ev_at sh rev rdy ts;
         log_at sh lg lvl act; dat sh (tarray tuchar size) cts buf)
  POST [ tlong ]
    EX n : Z, EX out : list val, EX rdy' : Z, EX ts' : Z,
    PROP (n = NGX_AGAIN \/ n = NGX_ERROR \/ n = 0 \/ 1 <= n <= size;
          Zlength out = size;
          0 < n -> exists bs : list byte, sublist 0 n out = map Vubyte bs;
          flag rdy'; flag ts')
    RETURN (Vlong (Int64.repr n))
    SEP (rec (tr ++ [EvRecv c buf size n out rdy' ts']);
         conn_at sh c rev fp lg err; ev_at sh rev rdy' ts';
         log_at sh lg lvl act; dat sh (tarray tuchar size) out buf).

(** [ngx_add_timer] (ngx_event_add_timer): rev->timer_set = 1 on return. *)
Definition add_timer_spec :=
 DECLARE _ngx_event_add_timer
  WITH sh : share, rev : val, rdy : Z, ts : Z, t : Z, tr : list ev
  PRE [ tptr t_ev, tulong ]
    PROP (writable_share sh; 0 <= t <= Int64.max_unsigned)
    PARAMS (rev; Vlong (Int64.repr t))
    SEP (rec tr; ev_at sh rev rdy ts)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (rec (tr ++ [EvAddTimer rev t]); ev_at sh rev rdy 1).

(** [ngx_handle_read_event]: any result, rev->ready and rev->timer_set kept. *)
Definition handle_read_spec :=
 DECLARE _ngx_handle_read_event
  WITH sh : share, rev : val, rdy : Z, ts : Z, flags : Z, tr : list ev
  PRE [ tptr t_ev, tulong ]
    PROP (writable_share sh; 0 <= flags <= Int64.max_unsigned)
    PARAMS (rev; Vlong (Int64.repr flags))
    SEP (rec tr; ev_at sh rev rdy ts)
  POST [ tlong ]
    EX rc : Z,
    PROP (Int64.min_signed <= rc <= Int64.max_signed)
    RETURN (Vlong (Int64.repr rc))
    SEP (rec (tr ++ [EvHandleRead rev flags rc]); ev_at sh rev rdy ts).

(** [ngx_http_finalize_request] and [ngx_http_close_request]: they may free
    the request, so they keep all of its memory. *)
Definition finalize_spec :=
 DECLARE _ngx_http_finalize_request
  WITH sh : share, F : fx, q : rq, rc : Z, tr : list ev
  PRE [ tptr t_req, tlong ]
    PROP (writable_share sh; Int64.min_signed <= rc <= Int64.max_signed)
    PARAMS (f_r F; Vlong (Int64.repr rc))
    SEP (rec tr; req_at sh F q)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (rec (tr ++ [EvFinalize F rc q])).

Definition close_spec :=
 DECLARE _ngx_http_close_request
  WITH sh : share, F : fx, q : rq, rc : Z, tr : list ev
  PRE [ tptr t_req, tlong ]
    PROP (writable_share sh; Int64.min_signed <= rc <= Int64.max_signed)
    PARAMS (f_r F; Vlong (Int64.repr rc))
    SEP (rec tr; req_at sh F q)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (rec (tr ++ [EvClose F rc q])).

(** [ngx_log_error_core] ([nginx/ngx_log_error_core-ideal-read-header]):
    reads the log and the format string [s] up to its NUL; [s] has no
    conversion and the call passes no variadic argument ([ngx_vslprintf],
    src/core/ngx_string.c:165-481); the level is 0..8 ([err_levels[level]],
    src/core/ngx_log.c:73-83, :120). *)
Definition log_spec :=
 DECLARE _ngx_log_error_core
  WITH shl : share, shf : share, lvl : Z, lg : val, lv : Z, act : val,
       err : Z, fmt : val, s : list byte, tr : list ev
  PRE [ tulong, tptr t_log, tint, tptr tschar ]
    PROP (readable_share shl; readable_share shf;
          0 <= lvl <= 8; Int.min_signed <= err <= Int.max_signed;
          LogFmt.fmt_convs s = Some [])
    PARAMS (Vlong (Int64.repr lvl); lg; Vint (Int.repr err); fmt)
    SEP (rec tr; log_at shl lg lv act; cstring shf s fmt)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (rec (tr ++ [EvLog lvl lg err fmt]); log_at shl lg lv act; cstring shf s fmt).

Lemma msg_closed_convs : LogFmt.fmt_convs msg_closed = Some [].
Proof. vm_compute. reflexivity. Qed.

(** ** The contract *)

Definition rbuf (F : fx) (q : rq) := offset_val (q_last q) (f_st F).
Definition rsize (F : fx) (q : rq) := f_cap F - q_last q.

(** The state once recv returned [out], [rdy], [ts]. *)
Definition after_recv (q : rq) (out : list val) (rdy ts : Z) : rq :=
  RQ (q_err q) rdy ts (q_act q) (q_pos q) (q_last q)
     (sublist 0 (q_last q) (q_cts q) ++ out).

(** How NGX_AGAIN is reached: rev not ready and recv not called, or recv
    called and NGX_AGAIN returned; [pre] is what was recorded, [q1] the
    state then. *)
Definition again_start (F : fx) (q : rq) (pre : list ev) (q1 : rq) : Prop :=
  (q_rdy q = 0 /\ pre = [] /\ q1 = q) \/
  (q_rdy q = 1 /\ exists out rdy ts,
     pre = [EvRecv (f_c F) (rbuf F q) (rsize F q) NGX_AGAIN out rdy ts] /\
     q1 = after_recv q out rdy ts).

(** post-pending: bytes are waiting: their number, nothing called, nothing
    changed. *)
Definition post_pending (F : fx) (q : rq) (res : Z) (tr' : list ev) (q' : rq) :=
  q_pos q < q_last q -> res = q_last q - q_pos q /\ tr' = [] /\ q' = q.

(** post-read: no bytes and rev ready: recv is called once on
    [[last, end)]; if it returns n > 0, the n bytes it wrote follow last, last
    moves past them, n is returned and nothing else is called; the bytes
    before last are unchanged. *)
Definition post_read (F : fx) (q : rq) (res : Z) (tr' : list ev) (q' : rq) :=
  q_pos q = q_last q -> q_rdy q = 1 ->
  exists n out rdy ts rest,
    tr' = EvRecv (f_c F) (rbuf F q) (rsize F q) n out rdy ts :: rest /\
    (0 < n ->
       res = n /\ rest = [] /\ q_last q + n <= f_cap F /\
       q' = RQ (q_err q) rdy ts (q_act q) (q_pos q) (q_last q + n)
               (sublist 0 (q_last q) (q_cts q) ++ out) /\
       sublist 0 (q_last q) (q_cts q') = sublist 0 (q_last q) (q_cts q) /\
       exists bs : list byte,
         sublist (q_last q) (q_last q + n) (q_cts q') = map Vubyte bs).

(** post-again: no bytes, and rev not ready or recv returned NGX_AGAIN: the
    timer is added with client_header_timeout [t] if rev->timer_set is 0,
    the read event is handled; on NGX_OK NGX_AGAIN is returned with
    pos, last and the bytes before last unchanged and rev->timer_set = 1;
    otherwise the request is closed with 500 and NGX_ERROR returned. *)
Definition post_again (F : fx) (t : Z) (q : rq) (res : Z) (tr' : list ev) (q' : rq) :=
  q_pos q = q_last q ->
  forall pre q1 rest, again_start F q pre q1 -> tr' = pre ++ rest ->
  exists rc,
    rest = (if q_ts q1 =? 0 then [EvAddTimer (f_rev F) t] else []) ++
           [EvHandleRead (f_rev F) 0 rc] ++
           (if rc =? NGX_OK then [] else [EvClose F 500 (set_ts 1 q1)]) /\
    res = (if rc =? NGX_OK then NGX_AGAIN else NGX_ERROR) /\
    (rc = NGX_OK -> q' = set_ts 1 q1).

(** post-closed: recv returned 0 or NGX_ERROR: on 0 the message is logged
    at NGX_LOG_INFO when the log level admits it; c->error = 1,
    c->log->action is set, the request is finalized with 400 (pos, last and
    the bytes before last unchanged) and NGX_ERROR is returned. *)
Definition post_closed (F : fx) (gv : globals) (q : rq) (res : Z) (tr' : list ev) :=
  q_pos q = q_last q -> q_rdy q = 1 ->
  forall n out rdy ts rest,
    tr' = EvRecv (f_c F) (rbuf F q) (rsize F q) n out rdy ts :: rest ->
    n = 0 \/ n = NGX_ERROR ->
    res = NGX_ERROR /\
    rest = (if andb (n =? 0) (NGX_LOG_INFO <=? f_lvl F)
            then [EvLog NGX_LOG_INFO (f_lg F) 0 (gv _ngx_rrh_fmt_closed)] else []) ++
           [EvFinalize F 400
              (RQ 1 rdy ts (gv _ngx_rrh_action) (q_pos q) (q_last q)
                  (sublist 0 (q_last q) (q_cts q) ++ out))].

(** post-result: NGX_AGAIN, NGX_ERROR, or the positive number of bytes in
    [[pos, last)]. *)
Definition post_result (res : Z) (q' : rq) :=
  res = NGX_AGAIN \/ res = NGX_ERROR \/ (0 < res /\ res = q_last q' - q_pos q').

(** The precondition about the buffer: pre-buffer. *)
Definition pre_buffer (F : fx) (q : rq) :=
  0 <= q_pos q <= q_last q /\ q_last q <= f_cap F /\ f_cap F <= Int64.max_signed /\
  Zlength (q_cts q) = f_cap F.

Definition ngx_http_read_request_header_spec :=
 DECLARE _ngx_http_read_request_header
  WITH sh : share, shs : share, F : fx, q : rq, ci : Z, confs : list val,
       cscf : val, t : Z, gv : globals, tr : list ev
  PRE [ tptr t_req ]
    PROP (writable_share sh; readable_share shs;
          pre_buffer F q;
          flag (q_err q); flag (q_rdy q); flag (q_ts q);
          0 <= f_lvl F <= Int64.max_unsigned;
          0 <= ci < Zlength confs; Znth ci confs = cscf;
          0 <= t <= Int64.max_unsigned)
    PARAMS (f_r F)
    GLOBALS (gv)
    SEP (rec tr; req_at sh F q; func_ptr' recv_spec (f_fp F);
         dat shs t_mod (Vlong (Int64.repr ci)) (gv _ngx_http_core_module);
         dat shs (tarray (tptr tvoid) (Zlength confs)) confs (f_sc F);
         cscf_at shs t cscf;
         cstring shs msg_closed (gv _ngx_rrh_fmt_closed))
  POST [ tlong ]
    EX res : Z, EX tr' : list ev, EX q' : rq,
    PROP (post_pending F q res tr' q';
          post_read F q res tr' q';
          post_again F t q res tr' q';
          post_closed F gv q res tr';
          post_result res q')
    RETURN (Vlong (Int64.repr res))
    SEP (rec (tr ++ tr'); if res =? NGX_ERROR then emp else req_at sh F q';
         dat shs t_mod (Vlong (Int64.repr ci)) (gv _ngx_http_core_module);
         dat shs (tarray (tptr tvoid) (Zlength confs)) confs (f_sc F);
         cscf_at shs t cscf;
         cstring shs msg_closed (gv _ngx_rrh_fmt_closed)).

Definition Gprog : funspecs :=
  [add_timer_spec; handle_read_spec; finalize_spec; close_spec; log_spec;
   ngx_http_read_request_header_spec].

End Specs.
