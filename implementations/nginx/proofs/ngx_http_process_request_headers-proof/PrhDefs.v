(** * ngx_http_process_request_headers (nginx-1.31.10): callee contracts and the contract

    The verified C is [c/ngx_http_process_request_headers.c]; the model of
    what it does is [PrhModel.v].  Here: how the state of the model lies
    in memory, the contracts of the callees, and the function's contract. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require VST.veric.slice.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel.
From NginxFV Require Verif_header ngx_http_parse_header_line.
From NginxFV Require LogFmt LogScan.
Local Open Scope logic.

Notation gsh1 := VST.veric.slice.gsh1.
Notation vl z := (Vlong (Int64.repr z)).
Notation vi z := (Vint (Int.repr z)).
Notation vb := PH.vb.

(** The global name of ngx_http_process_proxy_connection, whose table
    entry has offset 0 (ngx_http_request.c, ngx_http_headers_in[]). *)
Definition _ngx_http_process_proxy_connection : ident :=
  ltac:(Clightdefs.ClightNotations.ident_of_string "ngx_http_process_proxy_connection"%string).

(** ** Memory *)

(** What the request owns besides [*r], its header buffers and the
    headers stored, in each state [k] the callees leave it in ([RR]), the
    known-header table's memory ([RT]), what the handlers of the table
    read besides the request ([RL]: their units' string literals), and
    the configured servers' memory besides their srv_conf arrays and core
    server configurations ([RS]: the addr_conf, the virtual names, the
    loc_conf arrays, the ssl server configurations and the error logs that
    ngx_http_set_virtual_server reads), read only; and the write
    capability on the call record that the log calls take and give back
    ([RW g], abstract: this function cannot use it to change the record;
    the logger's adapter, nginx/ngx_log_error-proof-process-headers, is
    proved for [RW g = EX l, ghost_var gsh2 l g], the other half of the
    record).  CL2-06: [RR] is indexed by the request [G] and its header
    buffer [r->header_in] too (the request's memory that this function never touches, such
    as [r->http_connection], [*hc] and the fields of the header buffer
    besides the four of [buf_rep], is in it for the callees that use it:
    [LinkAlloc] instantiates it); [RX G] is what
    ngx_http_read_request_header and ngx_http_alloc_large_header_buffer
    read besides the request, the connection and the server configuration
    held here (the read event's [ready] and [timer_set], the log, their
    format string, every configured server's [client_header_timeout] and
    [large_client_header_buffers]: [LinkReadHeaderB.RXc]), in
    [frame_rep]; [RF v] is what the connection's [recv] handler [v] is
    ([LinkReadHeaderB]: a function meeting the ideal of [ngx_recv_pt]), in
    [conn_rep].  All are parameters of the contracts (the result holds for
    any). *)
Record rp := RP { RR : gl -> val -> Z -> mpred; RT : mpred; RL : mpred; RS : mpred; RW : gname -> mpred;
                  RX : gl -> mpred; RF : val -> mpred }.

(** The header buffer: the four fields of [*b] the function uses
    ([clight/_shared/ngx_http_shim.h]: [ngx_buf_t] has 21 fields; before UL
    the unit's [ngx_buf_t] had only these four and [buf_rep] held all of
    it) and its bytes. *)
Definition buf_rep (B : bf) : mpred :=
  field_at Tsh tbuf (DOT _pos) (offset_val (b_pos B) (b_base B)) (b_ptr B) *
  field_at Tsh tbuf (DOT _last) (offset_val (b_last B) (b_base B)) (b_ptr B) *
  field_at Tsh tbuf (DOT _start) (b_base B) (b_ptr B) *
  field_at Tsh tbuf (DOT _end) (offset_val (b_cap B) (b_base B)) (b_ptr B) *
  data_at Tsh (tarray tuchar (b_cap B)) (map Vubyte (b_bs B) ++ b_tl B) (b_base B).

Definition el_val (E : el) : reptype telt :=
  (vl (e_hash E), ((vl (e_klen E), e_kp E), ((vl (e_vlen E), e_vp E), (e_lk E, e_next E)))).

Definition el_rep (E : el) : mpred :=
  data_at Tsh telt (el_val E) (e_p E) *
  data_at Tsh (tarray tuchar (e_klen E)) (map Vubyte (e_lkb E)) (e_lk E).

(** [*r], field by field. *)
Definition req_fields (G : gl) (S : rs) : mpred :=
  let m := s_m S in let p := s_pf S in let r := g_r G in
  pfx_fields Tsh nullval (p_inv p) (vl (pst_code (st m))) (vl (hsh m)) (vl (idx m))
    (map vb (lc m)) (p_hns p) (p_hne p) (p_hvs p) (p_hve p) r *
  field_at Tsh treq (DOT _main_conf) (g_mc G) r *
  field_at Tsh treq (DOT _srv_conf) (c_sc (s_cf S)) r *
  field_at Tsh treq (DOT _pool) (g_pool G) r *
  field_at Tsh treq (DOT _header_in) (b_ptr (s_buf S)) r *
  field_at Tsh treq (DOT _headers_in DOT _headers) (s_lv S) r *
  field_at Tsh treq (DOT _headers_in DOT _count) (vl (s_cnt S)) r *
  field_at Tsh treq (DOT _request_length) (vl (s_rl S)) r *
  field_at Tsh treq (DOT _http_state) (s_hst S) r *
  field_at Tsh treq (DOT _lingering_close) (s_ling S) r.

(** The fields of [*r] the handlers read and write ([hs]): the 31 header
    pointers of [r->headers_in] at their offsets, [server],
    [connection_type], the flags, [r->connection], [r->http_version],
    [r->port], and the pool copies they made. *)
Definition hslot (r : val) (i : Z) : val :=
  offset_val (slot_off i) (field_address treq (DOT _headers_in) r).

Definition hin_rep (G : gl) (H : hs) : mpred :=
  let r := g_r G in
  iter_sepcon (fun i => data_at Tsh (tptr telt) (Znth i (h_sl H)) (hslot r i)) (upto 31) *
  field_at Tsh treq (DOT _headers_in DOT _server) (vl (h_sn H), h_sd H) r *
  field_at Tsh treq (DOT _headers_in DOT _connection_type) (h_ct H) r *
  field_at Tsh treq (DOT _headers_in DOT _msie) (Vint (Znth 0 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _msie6) (Vint (Znth 1 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _opera) (Vint (Znth 2 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _gecko) (Vint (Znth 3 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _chrome) (Vint (Znth 4 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _safari) (Vint (Znth 5 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _konqueror) (Vint (Znth 6 (h_fl H))) r *
  field_at Tsh treq (DOT _connection) (g_c G) r *
  field_at Tsh treq (DOT _http_version) (vl (h_hv H)) r *
  field_at Tsh treq (DOT _port) (h_port H) r *
  iter_sepcon (fun '(p, bs) => data_at Tsh (tarray tuchar (Zlength bs)) bs p) (h_px H).

(** The bytes of the earlier header buffers (hc->busy), which the headers
    stored from them point into. *)
Definition ob_rep (Bs : list bf) : mpred :=
  iter_sepcon (fun B => data_at Tsh (tarray tuchar (b_cap B)) (map Vubyte (b_bs B) ++ b_tl B)
                          (b_base B)) Bs.

(** The request: [*r], its header buffers, the headers stored and the
    rest of what it owns ([RR P k]: pool, lists, whatever the callees keep
    there). *)
Definition req_mem (P : rp) (G : gl) (S : rs) (k : Z) : mpred :=
  req_fields G S * buf_rep (s_buf S) * iter_sepcon el_rep (s_els S) *
  hin_rep G (s_h S) * ob_rep (s_ob S) * RR P G (b_ptr (s_buf S)) k.

Definition cscf_val (C : cf) : val * (val * val) := (vl (c_mx C), (vl (c_ig C), vl (c_au C))).

(** One server's configuration: its srv_conf array and the three fields of
    its core server configuration the function reads (UL: the final
    [ngx_http_core_srv_conf_t] has five; before UL the unit's had only these
    three). *)
Definition srv1 (G : gl) (C : cf) : mpred :=
  data_at (g_sh G) (tarray (tptr tvoid) (Zlength (c_confs C))) (c_confs C) (c_sc C) *
  field_at (g_sh G) tcscf (DOT _max_headers) (vl (c_mx C)) (c_cscf C) *
  field_at (g_sh G) tcscf (DOT _ignore_invalid_headers) (vl (c_ig C)) (c_cscf C) *
  field_at (g_sh G) tcscf (DOT _underscores_in_headers) (vl (c_au C)) (c_cscf C).

Definition cf_eq_dec (a b : cf) : {a = b} + {a <> b}.
Proof.
  decide equality; first [apply Z.eq_dec | apply Val.eq | apply (list_eq_dec Val.eq)].
Defined.

(** [Cs] without the first [C]. *)
Fixpoint rem_cf (C : cf) (Cs : list cf) : list cf :=
  match Cs with
  | [] => []
  | D :: Ds => if cf_eq_dec D C then Ds else D :: rem_cf C Ds
  end.

(** The configured servers' configurations ([g_cfs]), with the one
    [r->srv_conf] points to ([C], read through [r->srv_conf]) apart from
    the others.  For a configured [C] it is the configuration of every
    server ([PrhCfg.srv_rep_all]), whichever is current. *)
Definition srv_oth (G : gl) (C : cf) : mpred := iter_sepcon (srv1 G) (rem_cf C (g_cfs G)).

Definition srv_rep (G : gl) (C : cf) : mpred := srv1 G C * srv_oth G C.

(** [r->srv_conf] points to the srv_conf array of a configured server,
    whose core server configuration is at the core module's index. *)
Definition cf_ok (G : gl) (C : cf) : Prop :=
  0 <= g_ci G < Zlength (c_confs C) /\ Znth (g_ci G) (c_confs C) = c_cscf C /\
  0 <= c_au C <= Int64.max_unsigned /\ 0 <= c_mx C <= Int64.max_unsigned /\
  Int64.min_signed <= c_ig C <= Int64.max_signed /\ isptr (c_sc C) /\ isptr (c_cscf C) /\
  In C (g_cfs G).

(** The connection: all of [*c] (the callees that finalize or close the
    request take all of it), with [data], [log] and [timedout] as [G] says
    (UL: the final [ngx_connection_t] has seven fields; before UL the unit's
    had only these three).  CL2-07: [c->read] is the read event, [c->pool]
    is a pointer (CL2-08: the allocator's precondition), [c->error] is 0
    or 1 and the [recv] handler is as [RF] says
    (ngx_http_read_request_header's precondition, pre-connection); every
    callee that gives the connection back as [conn_rep] keeps this. *)
Definition conn_val (G : gl) (rd rv pl er : val) : reptype tconn :=
  (g_r G, (rd, (rv, (g_lg G, (pl, (g_ct G, er)))))).

(** The [recv] field of a connection value: finalizing or closing the
    request hands its [RF] back with the connection. *)
Definition cv_recv (cv : reptype tconn) : val := fst (snd (snd cv)).

Definition conn_ok (G : gl) (rd pl er : val) : Prop := rd = g_rev G /\ isptr pl /\ (er = vi 0 \/ er = vi 1).

Definition conn_rep (P : rp) (G : gl) : mpred :=
  EX rd : val, EX rv : val, EX pl : val, EX er : val,
  !! conn_ok G rd pl er && (data_at Tsh tconn (conn_val G rd rv pl er) (g_c G) * RF P rv).

Lemma conn_fold P G rd rv pl er :
  conn_ok G rd pl er ->
  data_at Tsh tconn (conn_val G rd rv pl er) (g_c G) * RF P rv |-- conn_rep P G.
Proof. intros H. unfold conn_rep. Exists rd rv pl er. entailer!. Qed.

(** The read event: the two fields of [*rev] the function reads (UL: the
    final [ngx_event_t] has five; before UL the unit's had only these two
    and the contracts held all of it). *)
Definition ev_rep (G : gl) (tmo : val) : mpred :=
  field_at (g_sh G) tev (DOT _data) (g_c G) (g_rev G) *
  field_at (g_sh G) tev (DOT _timedout) tmo (g_rev G).

Lemma ev_fold G tmo :
  field_at (g_sh G) tev (DOT _data) (g_c G) (g_rev G) *
  field_at (g_sh G) tev (DOT _timedout) tmo (g_rev G) |-- ev_rep G tmo.
Proof. unfold ev_rep. auto. Qed.

(** ** Callee contracts *)

(** [ngx_http_header_handler_pt] (nginx/ngx_http_header_handler_pt-ideal
    revision 3: the function pointer type, one contract every handler of
    [ngx_http_headers_in] meets).  It is called on the element [E] just
    stored, the last of [r->headers_in.headers], with the [offset] of its
    table entry: a header pointer field of [r->headers_in] ([is_slot]),
    or 0 for ngx_http_process_proxy_connection, which ignores it
    (pre-offset).  The fields of [*r] it may read and write are in
    [req_mem]; the header pointer fields head lists of stored elements
    and the keys and values of the elements lie in the header buffers
    ([hinv_els]: pre-lists); [E]'s key and value are followed by a NUL
    (pre-nul); [r], [r->connection], its log and [r->pool] are pointers
    (pre-request).  The configured servers' memory, [srv_rep G (s_cf S)]
    (every server's srv_conf array and core server configuration, the
    current one apart) and [RS P] (the rest of what
    ngx_http_set_virtual_server reads), is read only and comes back on
    every path (pre-conf, post-conf).  NGX_OK: [h_step] (post-ok), with
    [r->srv_conf] at a configured server; any other result: the handler
    has finalized or closed the request, the connection's memory is back,
    changed, and the caller must not touch the request (post-error). *)
Definition nul_after (B : bf) (p : val) (n : Z) : Prop :=
  exists a, 0 <= a /\ 0 <= n /\ a + n < b_last B /\ p = offset_val a (b_base B) /\
            Znth (a + n) (b_bs B) = Byte.zero.

Definition handler_spec (P : rp) (G : gl) (f : val) : funspec :=
  WITH S : rs, els0 : list el, E : el, off : Z, k : Z, l : list ev, g : gname
  PRE [ tptr treq, tptr telt, tulong ]
    PROP (s_els S = els0 ++ [E]; cf_ok G (s_cf S);
          is_slot off \/ off = 0 /\ f = g_gv G _ngx_http_process_proxy_connection;
          hinv_els S els0; b_last (s_buf S) <= Int64.max_signed;
          nul_after (s_buf S) (e_kp E) (e_klen E); nul_after (s_buf S) (e_vp E) (e_vlen E);
          isptr (g_r G); isptr (g_c G); isptr (g_lg G); isptr (g_pool G))
    PARAMS (g_r G; e_p E; vl off) GLOBALS (g_gv G)
    SEP (req_mem P G S k; srv_rep G (s_cf S); conn_rep P G; RS P; RL P; ghost_var gsh1 l g)
  POST [ tlong ]
    EX rc : Z, EX S' : rs, EX k' : Z,
    PROP (Int64.min_signed <= rc <= Int64.max_signed;
          rc = 0 -> h_step off S els0 E S' /\ cf_ok G (s_cf S'))
    RETURN (vl rc)
    SEP (RS P; RL P; ghost_var gsh1 l g;
         if rc =? 0
         then req_mem P G S' k' * srv_rep G (s_cf S') * conn_rep P G
         else (EX cv : reptype tconn, data_at Tsh tconn cv (g_c G)) *
              (EX C : cf, srv_rep G C)).

(** The known-header table: [cmcf->headers_in_hash] (its memory: [g_TR])
    and the [ngx_http_header_t] its values point to. *)
Definition hh_rep (P : rp) (G : gl) : mpred :=
  iter_sepcon (fun '(p, nm, off, f) =>
      data_at (g_sh G) thh (nm, (vl off, f)) p * func_ptr' (handler_spec P G f) f)
    (g_hh G).

(** ** The log formats

    The six formats of the log calls (ngx_http_request.c:1421, 1451,
    1464, 1495, 1505, 1587 (1.31.10)), string literals in nginx, const
    char arrays of this unit in the copy (c/ngx_http_process_request_headers.c,
    note 5): static memory the function always has, read by the log
    calls ([ngx_vslprintf], src/core/ngx_string.c:165-481). *)
Definition fstr (l : list Z) : list byte := map Byte.repr l.

Definition fmt_timed_out := fstr [99;108;105;101;110;116;32;116;105;109;101;100;32;111;117;116].
Definition fmt_too_large := fstr [99;108;105;101;110;116;32;115;101;110;116;32;116;111;111;32;
  108;97;114;103;101;32;114;101;113;117;101;115;116].
Definition fmt_too_long := fstr [99;108;105;101;110;116;32;115;101;110;116;32;116;111;111;32;
  108;111;110;103;32;104;101;97;100;101;114;32;108;105;110;101;58;32;34;37;42;115;46;46;46;34].
Definition fmt_invalid := fstr [99;108;105;101;110;116;32;115;101;110;116;32;105;110;118;97;
  108;105;100;32;104;101;97;100;101;114;32;108;105;110;101;58;32;34;37;42;115;34].
Definition fmt_too_many := fstr [99;108;105;101;110;116;32;115;101;110;116;32;116;111;111;32;
  109;97;110;121;32;104;101;97;100;101;114;32;108;105;110;101;115].
Definition fmt_invalid_x := fstr [99;108;105;101;110;116;32;115;101;110;116;32;105;110;118;97;
  108;105;100;32;104;101;97;100;101;114;32;108;105;110;101;58;32;34;37;42;115;92;120;37;48;
  50;120;100;46;46;46;34].

Definition FMTS : list (ident * list byte) :=
  [(_ngx_fmt_timed_out, fmt_timed_out); (_ngx_fmt_too_large, fmt_too_large);
   (_ngx_fmt_too_long, fmt_too_long); (_ngx_fmt_invalid, fmt_invalid);
   (_ngx_fmt_too_many, fmt_too_many); (_ngx_fmt_invalid_x, fmt_invalid_x)].

(** The formats, read only (pre-literal). *)
Definition fmts_rep (gv : globals) : mpred :=
  iter_sepcon (fun '(i, s) => cstring Ers s (gv i)) FMTS.

Definition frame_rep (P : rp) (G : gl) : mpred :=
  data_at (g_sh G) tmod (vl (g_ci G)) (g_gv G _ngx_http_core_module) *
  data_at (g_sh G) (tarray (tptr tvoid) (Zlength (g_mconfs G))) (g_mconfs G) (g_mc G) *
  RT P * RL P * RS P * hh_rep P G *
  PH.dat (g_sh G) (tarray tuchar 256) (map vb lowcase_table)
    (g_gv G ngx_http_parse_header_line._lowcase) *
  PH.dat Ers (tarray tschar 5) (map Vbyte PH.http_lit)
    (g_gv G ngx_http_parse_header_line.___stringlit_1) *
  fmts_rep (g_gv G) * RX P G *
  valid_pointer nullval.

(** What does not change: the table's names are lowercase header names
    (bytes [lowc c = c <> 0]: the names of [ngx_http_headers_in],
    ngx_http_request.c:81-207), it is the table ngx_hash_init builds
    ([well_formed], nginx/ngx_hash_t-ideal-table), its values are the
    [ngx_http_header_t] of [g_hh]. *)
Definition g_ok (G : gl) : Prop :=
  readable_share (g_sh G) /\ g_tbl G <> [] /\ well_formed val (g_tbl G) /\
  (forall n v, In (n, v) (entries val (g_tbl G)) ->
     Forall (fun c => lowc c = c /\ c <> 0) n /\
     exists off f, hh_info (g_hh G) v = Some (off, f) /\ isptr v) /\
  Forall (fun '(p, _, off, f) => isptr p /\
            (is_slot off \/ off = 0 /\ f = g_gv G _ngx_http_process_proxy_connection)) (g_hh G) /\
  0 <= g_ci G <= Int64.max_unsigned /\
  0 <= g_ci G < Zlength (g_mconfs G) /\ Znth (g_ci G) (g_mconfs G) = g_cmcf G /\
  field_compatible tcmcf [] (g_cmcf G) /\ isptr (g_r G) /\ isptr (g_c G) /\
  isptr (g_lg G) /\ isptr (g_mc G) /\ isptr (g_pool G).

(** A header pointer field of [*r]: NULL, or an address in
    [b->start .. b->pos] of the header buffer ([fields_ok], [fields_at] of
    nginx/ngx_http_alloc_large_header_buffer-ideal, pre-parser-state). *)
Definition fld_in (B : bf) (v : val) : Prop :=
  v = nullval \/ exists z, 0 <= z <= b_pos B /\ v = offset_val z (b_base B).

Definition fields_in (S : rs) : Prop :=
  let B := s_buf S in let p := s_pf S in
  fld_in B (p_hns p) /\ fld_in B (p_hne p) /\ fld_in B (p_hvs p) /\ fld_in B (p_hve p).

(** ** The state between calls *)

(** The state between calls: the buffer, the parser's state for the
    bytes before [pos] ([good]; the hash over unbounded integers, the C
    field is it modulo 2^64), the pointer fields of [*r] for the offsets
    of the model, [header_name_start] NULL or in the buffer when the
    parser is between lines (or nothing of this buffer was read). *)
Definition sinv (S : rs) : Prop :=
  let B := s_buf S in let m := s_m S in
  isptr (b_base B) /\ isptr (b_ptr B) /\
  0 <= b_pos B <= b_last B /\ b_last B <= b_cap B /\ 0 < b_cap B <= Int64.max_signed /\
  Zlength (b_tl B) = b_cap B - b_last B /\
  good (negb (c_au (s_cf S) =? 0)) (bytes (b_bs B)) 0 (b_pos B) m /\
  st m <> SIgnore /\ 0 <= idx m < 32 /\ Forall (fun z => 0 <= z <= 255) (lc m) /\
  pf_rel (b_base B) m (s_pf S) /\
  (st m = SStart -> p_hns (s_pf S) = nullval \/
     (exists a, 0 <= a <= b_pos B /\ p_hns (s_pf S) = offset_val a (b_base B)) \/
     b_pos B = 0) /\
  0 <= s_cnt S <= Int64.max_unsigned /\
  Forall (fun E => 0 <= e_klen E <= Int64.max_unsigned) (s_els S) /\
  rlok S.

(** The header pointers of [*r] that the parser's state does not need
    are stale.  [stale_ok]: they are NULL or in [b->start .. b->pos] (the
    lines parsed in this buffer left them), or no line of this buffer is
    finished, its first line starts at [b->start] and the buffer is at
    least large_client_header_buffers.size long (they point into the buffer
    left by ngx_http_alloc_large_header_buffer, or before the start of
    this one; the line then reaches the size before the buffer is full,
    and the callee declines before it reads them). *)
Definition first_line (S : rs) : Prop :=
  match st (s_m S) with SStart => b_pos (s_buf S) = 0 | _ => line_start (s_m S) = 0 end.

Definition stale_ok (G : gl) (S : rs) : Prop :=
  fields_in S \/
  (first_line S /\ g_ls G (c_cscf (s_cf S)) <= b_cap (s_buf S)).

(** [free_ok] (open): [hc->free] holds no buffer shorter than the
    large_client_header_buffers.size of any server configuration.  It
    holds when the servers the connection can reach have one size; nginx
    does not check it otherwise.  A shorter buffer, taken between two
    lines, would be full before its first line reaches the size, with the
    header pointers still in the buffer before it. *)
Definition free_ok (G : gl) : Prop :=
  forall len, In len (g_fr G) -> forall v, g_ls G v <= len.

(** [ngx_http_alloc_large_header_buffer(r, 0)]
    (nginx/ngx_http_alloc_large_header_buffer-ideal revision 2, in the
    terms of this unit).  Called with the buffer full.
    Precondition (pre-parser-state): inside a line, header_name_start is
    the line's start in the buffer ([pf_rel], [good]); between lines it is
    initialised; and when the line is shorter than
    large_client_header_buffers.size, so that the function may move it,
    the four header pointers are NULL or in [b->start .. b->pos]
    ([fields_in]).  The ideal asks for the last only when moreover the
    buffer it takes can hold the line; this caller gives it whenever the
    line is shorter than the size.
    NGX_ERROR and NGX_DECLINED: [*r] and the buffer unchanged.  NGX_OK:
    [alloc_ok], in a buffer as [alloc_cap] says; the old buffer goes to
    what the request owns ([hc->busy]).
    CL2-08 (CL08b): the callee reads [c->pool] ([conn_rep]), the module
    index and [large_client_header_buffers] ([frame_rep], with [RX]), and
    [r->http_connection], [*hc], the free and busy chains, the other
    fields of the header buffer and the request line's pointer fields
    ([RR]); it takes the write capability [RW P g] with the record. *)
Definition ngx_http_alloc_large_header_buffer_spec (P : rp) :=
 DECLARE _ngx_http_alloc_large_header_buffer
  WITH G : gl, S : rs, k : Z, l : list ev, g : gname
  PRE [ tptr treq, tulong ]
    PROP (full S; pf_rel (b_base (s_buf S)) (s_m S) (s_pf S);
          good (negb (c_au (s_cf S) =? 0)) (bytes (b_bs (s_buf S))) 0 (b_pos (s_buf S)) (s_m S);
          st (s_m S) = SStart -> p_hns (s_pf S) <> Vundef;
          st (s_m S) <> SStart ->
            b_pos (s_buf S) - line_start (s_m S) < g_ls G (c_cscf (s_cf S)) -> fields_in S;
          sinv S; cf_ok G (s_cf S); free_ok G; g_ok G)
    PARAMS (g_r G; vl 0) GLOBALS (g_gv G)
    SEP (req_mem P G S k; srv_rep G (s_cf S); conn_rep P G; frame_rep P G; ghost_var gsh1 l g; RW P g)
  POST [ tlong ]
    EX rv : Z, EX S' : rs, EX k' : Z,
    PROP ((rv = NGX_ERROR \/ rv = NGX_DECLINED) /\ S' = S \/ rv = NGX_OK /\ alloc_ok S S';
          rv = NGX_OK -> alloc_cap G S S';
          rv = NGX_OK -> s_h S' = s_h S /\ s_ob S' = s_ob S ++ [s_buf S])
    RETURN (vl rv)
    SEP (req_mem P G S' k'; srv_rep G (s_cf S); conn_rep P G; frame_rep P G;
         |==> (ghost_var gsh1 (l ++ [EvAlloc rv (b_ptr (s_buf S'))]) g * RW P g)).

(** [ngx_http_read_request_header(r)] (nginx/ngx_http_read_request_header-ideal
    revision 2, its post-pending, post-read, post-again, post-closed,
    post-result as this caller sees them: [read_ok]; the record keeps the
    bytes appended).  NGX_ERROR: the request has been finalized or closed.
    CL2-07 (CL07b): the callee reads the module index, the format string,
    the read event's flags, the log and [client_header_timeout] ([frame_rep],
    with [RX]) and the connection's [read], [recv] and [error]
    ([conn_rep]); it takes the write capability [RW P g] with the record
    and gives both back updated ([|==>]: the record's two halves change
    together; the logger's calls do the same). *)
Definition ngx_http_read_request_header_spec (P : rp) :=
 DECLARE _ngx_http_read_request_header
  WITH G : gl, S : rs, k : Z, l : list ev, g : gname
  PRE [ tptr treq ]
    PROP (0 <= b_pos (s_buf S) <= b_last (s_buf S); b_last (s_buf S) <= b_cap (s_buf S);
          b_cap (s_buf S) <= Int64.max_signed;
          Zlength (b_tl (s_buf S)) = b_cap (s_buf S) - b_last (s_buf S); cf_ok G (s_cf S); g_ok G)
    PARAMS (g_r G) GLOBALS (g_gv G)
    SEP (req_mem P G S k; srv_rep G (s_cf S); conn_rep P G; frame_rep P G;
         ghost_var gsh1 l g; RW P g)
  POST [ tlong ]
    EX n : Z, EX nb : list byte, EX S' : rs, EX k' : Z,
    PROP (read_ok S n nb S'; s_h S' = s_h S; s_ob S' = s_ob S)
    RETURN (vl n)
    SEP (|==> (ghost_var gsh1 (l ++ [EvRead n nb]) g * RW P g); srv_rep G (s_cf S); frame_rep P G;
         if n =? NGX_ERROR then EX cv : reptype tconn, data_at Tsh tconn cv (g_c G)
         else req_mem P G S' k' * conn_rep P G).

(** [ngx_list_push(&r->headers_in.headers)] (nginx/ngx_list_push-ideal, on
    headers_in instead of headers_out; the record keeps the result): only
    the list changes. *)
Definition ngx_list_push_spec (P : rp) :=
 DECLARE _ngx_list_push
  WITH G : gl, S : rs, k : Z, l : list ev, g : gname
  PRE [ tptr tlist ]
    PROP ()
    PARAMS (field_address treq (DOT _headers_in DOT _headers) (g_r G))
    SEP (req_mem P G S k; ghost_var gsh1 l g)
  POST [ tptr tvoid ]
    EX p : val, EX lv : reptype tlist, EX k' : Z,
    PROP (is_pointer_or_null p)
    RETURN (p)
    SEP (req_mem P G (set_lv lv S) k'; ghost_var gsh1 (l ++ [EvPush p]) g;
         if eq_dec p nullval then emp else data_at_ Tsh telt p).

(** [ngx_pnalloc] (nginx/ngx_pnalloc-ideal; the record keeps the result). *)
Definition ngx_pnalloc_spec :=
 DECLARE _ngx_pnalloc
  WITH pool : val, n : Z, l : list ev, g : gname
  PRE [ tptr tpool, tulong ]
    PROP (0 <= n <= Int64.max_unsigned)
    PARAMS (pool; vl n)
    SEP (ghost_var gsh1 l g)
  POST [ tptr tvoid ]
    EX q : val,
    PROP ()
    RETURN (q)
    SEP (ghost_var gsh1 (l ++ [EvPnalloc q]) g;
         if eq_dec q nullval then emp else data_at_ Tsh (tarray tuchar n) q).

(** [memcpy] through [ngx_memcpy] (nginx/ngx_memcpy-ideal, as written; it
    returns [d], C11 7.24.2.1). *)
Definition memcpy_spec :=
 DECLARE _memcpy
  WITH shd : share, shs : share, d : val, s : val, m : Z, n : Z, cd : list val, sv : list val
  PRE [ tptr tvoid, tptr tvoid, tulong ]
    PROP (writable_share shd; readable_share shs; 0 <= n <= m; Zlength cd = m; Zlength sv = n)
    PARAMS (d; s; vl n)
    SEP (data_at shd (tarray tuchar m) cd d; data_at shs (tarray tuchar n) sv s)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (d)
    SEP (data_at shd (tarray tuchar m) (sv ++ sublist n m cd) d;
         data_at shs (tarray tuchar n) sv s).

(** [ngx_strlow] (nginx/ngx_strlow-ideal, the separate-buffer case
    [inplace = false], with its [strlow_pre] / [strlow_post] unfolded). *)
Definition ngx_strlow_spec :=
 DECLARE _ngx_strlow
  WITH shd : share, shs : share, dst : val, src : val, s : list byte, n : Z
  PRE [ tptr tuchar, tptr tuchar, tulong ]
    PROP (writable_share shd; readable_share shs; 0 <= n <= Zlength s)
    PARAMS (dst; src; vl n)
    SEP (data_at_ shd (tarray tuchar n) dst;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) src)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at shd (tarray tuchar n) (lowered n s) dst;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) src).

(** [ngx_hash_find] (nginx/ngx_hash_find-ideal: [find_val] of the table,
    its memory unchanged; here the table's memory is [g_TR] and its model
    [g_tbl], the [to_table] of the ideal's buckets). *)
Definition ngx_hash_find_spec (P : rp) :=
 DECLARE _ngx_hash_find
  WITH G : gl, key : Z, shn : share, nm : val, s : list byte
  PRE [ tptr thash, tulong, tptr tuchar, tulong ]
    PROP (readable_share shn; 0 <= key <= Int64.max_unsigned)
    PARAMS (field_address tcmcf (DOT _headers_in_hash) (g_cmcf G); vl key; nm; vl (Zlength s))
    SEP (RT P; data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (find_val G key s)
    SEP (RT P; data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm).

(** ngx_http_finalize_request and ngx_http_close_request (open, written
    from this caller): they take the request and append their call; the
    connection's memory stays (cycle->connections), changed.  Both end in
    ngx_http_free_request, which destroys the request's pool: with the
    request they take the pool memory handed to the caller that is not
    part of [req_mem] yet, the elements [ps] that ngx_list_push returned
    and the caller has not stored (here: the element pushed when
    ngx_pnalloc then fails).  With [ps = []] these are the contracts the
    callers without such memory use. *)
Definition pend_rep (ps : list val) : mpred := iter_sepcon (fun p => data_at_ Tsh telt p) ps.

Definition ngx_http_finalize_request_spec (P : rp) :=
 DECLARE _ngx_http_finalize_request
  WITH G : gl, S : rs, k : Z, cv : reptype tconn, rc : Z, l : list ev, g : gname, ps : list val
  PRE [ tptr treq, tlong ]
    PROP (Int64.min_signed <= rc <= Int64.max_signed)
    PARAMS (g_r G; vl rc)
    SEP (req_mem P G S k; pend_rep ps; data_at Tsh tconn cv (g_c G); RF P (cv_recv cv);
         ghost_var gsh1 l g)
  POST [ tvoid ]
    EX cv' : reptype tconn,
    PROP () RETURN ()
    SEP (data_at Tsh tconn cv' (g_c G); ghost_var gsh1 (l ++ [EvFinalize rc]) g).

Definition ngx_http_close_request_spec (P : rp) :=
 DECLARE _ngx_http_close_request
  WITH G : gl, S : rs, k : Z, cv : reptype tconn, rc : Z, l : list ev, g : gname, ps : list val
  PRE [ tptr treq, tlong ]
    PROP (Int64.min_signed <= rc <= Int64.max_signed)
    PARAMS (g_r G; vl rc)
    SEP (req_mem P G S k; pend_rep ps; data_at Tsh tconn cv (g_c G); RF P (cv_recv cv);
         ghost_var gsh1 l g)
  POST [ tvoid ]
    EX cv' : reptype tconn,
    PROP () RETURN ()
    SEP (data_at Tsh tconn cv' (g_c G); ghost_var gsh1 (l ++ [EvClose rc]) g).

(** ngx_http_process_request_header (open): NGX_OK, the request lives on
    (changed); otherwise it has been finalized. *)
Definition ngx_http_process_request_header_spec (P : rp) :=
 DECLARE _ngx_http_process_request_header
  WITH G : gl, S : rs, k : Z, l : list ev, g : gname
  PRE [ tptr treq ]
    PROP ()
    PARAMS (g_r G)
    SEP (req_mem P G S k; conn_rep P G; ghost_var gsh1 l g)
  POST [ tlong ]
    EX rc : Z,
    PROP (Int64.min_signed <= rc <= Int64.max_signed)
    RETURN (vl rc)
    SEP (ghost_var gsh1 (l ++ [EvProcHeader (s_rl S) rc]) g;
         if rc =? 0 then EX S' : rs, EX k' : Z, req_mem P G S' k' * conn_rep P G
         else EX cv : reptype tconn, data_at Tsh tconn cv (g_c G)).

(** ngx_http_process_request (open): takes the request. *)
Definition ngx_http_process_request_spec (P : rp) :=
 DECLARE _ngx_http_process_request
  WITH G : gl, S : rs, k : Z, l : list ev, g : gname
  PRE [ tptr treq ]
    PROP ()
    PARAMS (g_r G)
    SEP (req_mem P G S k; conn_rep P G; ghost_var gsh1 l g)
  POST [ tvoid ]
    EX cv : reptype tconn,
    PROP () RETURN ()
    SEP (data_at Tsh tconn cv (g_c G); ghost_var gsh1 (l ++ [EvProcRequest]) g).

(** ngx_http_run_posted_requests (open).  With the request alive (the
    loop ended on NGX_AGAIN from ngx_http_read_request_header) it returns
    at once: nothing posts a request while the header is read, so
    r->main->posted_requests is NULL.  Otherwise only the connection. *)
Definition ngx_http_run_posted_requests_spec (P : rp) :=
 DECLARE _ngx_http_run_posted_requests
  WITH G : gl, alive : option (rs * Z), cv : reptype tconn, l : list ev, g : gname
  PRE [ tptr tconn ]
    PROP ()
    PARAMS (g_c G)
    SEP (match alive with Some (Sx, kx) => req_mem P G Sx kx | None => emp end;
         data_at Tsh tconn cv (g_c G); ghost_var gsh1 l g)
  POST [ tvoid ]
    EX cv' : reptype tconn,
    PROP (alive <> None -> cv' = cv) RETURN ()
    SEP (match alive with Some (Sx, kx) => req_mem P G Sx kx | None => emp end;
         data_at Tsh tconn cv' (g_c G); ghost_var gsh1 (l ++ [EvRunPosted]) g).

(** ngx_log_error over ngx_log_error_core (the fixed-arity forms of
    the copy; each takes and gives back the write capability [RW P g]).  "%*s" prints [len] bytes from [s]: they must be readable;
    the record keeps them.  [s] points into an array [cts] at offset [a]. *)
Definition ngx_log_error0_spec (P : rp) :=
 DECLARE _ngx_log_error0
  WITH level : Z, lg : val, err : Z, fmt : val, shf : share, sf : list byte, l : list ev, g : gname
  PRE [ tulong, tptr tlog, tint, tptr tschar ]
    PROP (0 <= level <= 8; Int.min_signed <= err <= Int.max_signed;
          readable_share shf; LogFmt.fmt_convs sf = Some [])
    PARAMS (vl level; lg; vi err; fmt)
    SEP (cstring shf sf fmt; ghost_var gsh1 l g; RW P g)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (cstring shf sf fmt; ghost_var gsh1 (l ++ [EvLog level fmt LA0]) g; RW P g).

(** The formats with one "%*s" (a [size_t] length and a [u_char *],
    ngx_string.c:252-253, :310-326): the two of the call sites. *)
Definition ngx_log_error_s_spec (P : rp) :=
 DECLARE _ngx_log_error_s
  WITH level : Z, lg : val, err : Z, fmt : val, shf : share, sf : list byte,
       sh : share, base : val, n : Z, cts : list val,
       a : Z, len : Z, s : list byte, l : list ev, g : gname
  PRE [ tulong, tptr tlog, tint, tptr tschar, tulong, tptr tuchar ]
    PROP (0 <= level <= 8; Int.min_signed <= err <= Int.max_signed;
          readable_share shf; LogScan.fmt_args sf = Some [LogScan.FSN];
          readable_share sh; Zlength cts = n; 0 <= a; 0 <= len; a + len <= n; len < Int64.max_unsigned;
          sublist a (a + len) cts = map Vubyte s)
    PARAMS (vl level; lg; vi err; fmt; vl len; offset_val a base)
    SEP (cstring shf sf fmt; data_at sh (tarray tuchar n) cts base; ghost_var gsh1 l g; RW P g)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (cstring shf sf fmt; data_at sh (tarray tuchar n) cts base;
         ghost_var gsh1 (l ++ [EvLog level fmt (LAS s)]) g; RW P g).

(** The format with "%*s" and "%02xd" (an [int], ngx_string.c:252-253,
    :310-326, :389-394): the one of the call site. *)
Definition ngx_log_error_sx_spec (P : rp) :=
 DECLARE _ngx_log_error_sx
  WITH level : Z, lg : val, err : Z, fmt : val, shf : share, sf : list byte,
       sh : share, base : val, n : Z, cts : list val,
       a : Z, len : Z, s : list byte, x : Z, l : list ev, g : gname
  PRE [ tulong, tptr tlog, tint, tptr tschar, tulong, tptr tuchar, tint ]
    PROP (0 <= level <= 8; Int.min_signed <= err <= Int.max_signed;
          readable_share shf; LogScan.fmt_args sf = Some [LogScan.FSN; LogScan.FUD];
          readable_share sh; Zlength cts = n; 0 <= a; 0 <= len; a + len <= n; len < Int64.max_unsigned;
          sublist a (a + len) cts = map Vubyte s; Int.min_signed <= x <= Int.max_signed)
    PARAMS (vl level; lg; vi err; fmt; vl len; offset_val a base; vi x)
    SEP (cstring shf sf fmt; data_at sh (tarray tuchar n) cts base; ghost_var gsh1 l g; RW P g)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (cstring shf sf fmt; data_at sh (tarray tuchar n) cts base;
         ghost_var gsh1 (l ++ [EvLog level fmt (LASX s x)]) g; RW P g).

(** ** The function's contract *)

(** The request left alive (the handler waits for more bytes) is in a
    state the next call's precondition holds in: [sinv], [cf_ok],
    [stale_ok], [hinv]. *)
Definition prh_post (P : rp) (G : gl) (S0 : rs) (l : list ev) (g : gname) (tmo : Z) : mpred :=
  if tmo =? 0 then
    EX its : list itr, EX fin : result,
    !! (chain G S0 true its fin /\ (forall a Sx, fin <> RNext a Sx)) &&
    (ev_rep G (vi tmo) * frame_rep P G *
     ghost_var gsh1 (l ++ evs_of its ++ [EvRunPosted]) g * RW P g *
     match fin with
     | RAlive Sx => !! (sinv Sx /\ cf_ok G (s_cf Sx) /\ stale_ok G Sx) && !! hinv Sx &&
                    (EX k : Z, req_mem P G Sx k * srv_rep G (s_cf Sx) * conn_rep P G)
     | _ => (EX cv : reptype tconn, data_at Tsh tconn cv (g_c G)) * (EX C : cf, srv_rep G C)
     end)
  else
    EX cv : reptype tconn,
    ev_rep G (vi tmo) * frame_rep P G *
    ghost_var gsh1 (l ++ [EvLog LOG_INFO (g_gv G _ngx_fmt_timed_out) LA0; EvClose 408]) g * RW P g *
    data_at Tsh tconn cv (g_c G) * (EX C : cf, srv_rep G C).

Definition ngx_http_process_request_headers_spec (P : rp) :=
 DECLARE _ngx_http_process_request_headers
  WITH G : gl, S0 : rs, k : Z, l : list ev, g : gname, tmo : Z, gv : globals
  PRE [ tptr tev ]
    PROP (g_gv G = gv; g_ok G; sinv S0; cf_ok G (s_cf S0); tmo = 0 \/ tmo = 1;
          stale_ok G S0; free_ok G; hinv S0)
    PARAMS (g_rev G) GLOBALS (gv)
    SEP (ev_rep G (vi tmo); conn_rep P G;
         req_mem P G S0 k; srv_rep G (s_cf S0); frame_rep P G; ghost_var gsh1 l g; RW P g)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (prh_post P G S0 l g tmo).

Definition Gprog (P : rp) : funspecs :=
  [ngx_http_alloc_large_header_buffer_spec P; ngx_http_read_request_header_spec P;
   PH.ngx_http_parse_header_line_spec; ngx_list_push_spec P; ngx_pnalloc_spec; memcpy_spec;
   ngx_strlow_spec; ngx_hash_find_spec P; ngx_http_finalize_request_spec P;
   ngx_http_close_request_spec P; ngx_http_process_request_header_spec P;
   ngx_http_process_request_spec P; ngx_http_run_posted_requests_spec P;
   ngx_log_error0_spec P; ngx_log_error_s_spec P; ngx_log_error_sx_spec P].
