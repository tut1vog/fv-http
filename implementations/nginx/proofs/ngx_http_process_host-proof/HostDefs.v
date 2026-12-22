(** * The unit of ngx_http_process_host (c/ngx_http_process_host.c): memory,
      the callee contracts and the contract (IV45)

    The memory predicates of a header element and of the log strings are
    those of the other handlers (proofs/ngx_http_process_unique_header_line-proof/HdrDefs.v),
    over the same request structs. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require VST.veric.slice.
From NginxFV Require Import SpecHost SpecProcessHost LogFmt ngx_http_process_host.
Local Open Scope Z.
Local Open Scope logic.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Notation gsh1 := VST.veric.slice.gsh1.
Notation vl z := (Vlong (Int64.repr z)).
Notation vi z := (Vint (Int.repr z)).
Notation telt := (Tstruct _ngx_table_elt_s noattr).
Notation treq := (Tstruct _ngx_http_request_s noattr).
Notation tconn := (Tstruct _ngx_connection_s noattr).
Notation tstr := (Tstruct _ngx_str_s noattr).

Definition bytes (s : list byte) : list Z := map Byte.unsigned s.
Definition lowered (n : Z) (s : list byte) : list val :=
  map (fun c => Vint (Int.repr (tolower (Byte.unsigned c)))) (sublist 0 n s).

(** ** Strings *)

(** An [ngx_str_t] at [v_p] of the bytes [v_b] at [v_d]. *)
Record vs := VS { v_sh : share; v_p : val; v_d : val; v_b : list byte }.
Definition vrep (V : vs) : mpred :=
  data_at (v_sh V) tstr (vl (Zlength (v_b V)), v_d V) (v_p V) *
  data_at (v_sh V) (tarray tuchar (Zlength (v_b V))) (map Vubyte (v_b V)) (v_d V).
Definition key_vs (sh : share) (p kd : val) (kb : list byte) : vs := VS sh (field_address telt (DOT _key) p) kd kb.
Definition val_vs (sh : share) (p vd : val) (vb : list byte) : vs := VS sh (field_address telt (DOT _value) p) vd vb.

Definition lit (gv : globals) (i : ident) (s : list byte) : mpred :=
  data_at Ers (tarray tschar (Zlength (s ++ [Byte.zero]))) (map Vbyte (s ++ [Byte.zero])) (gv i).
Definition str (l : list Z) : list byte := map Byte.repr l.

(** ["client sent duplicate host header: \"%V: %V\", previous value: \"%V: %V\""],
    ["client sent invalid host header"]. *)
Definition s_dup_fmt := str [99; 108; 105; 101; 110; 116; 32; 115; 101; 110; 116; 32; 100; 117; 112; 108; 105; 99;
  97; 116; 101; 32; 104; 111; 115; 116; 32; 104; 101; 97; 100; 101; 114; 58; 32; 34; 37; 86; 58; 32; 37; 86; 34; 44;
  32; 112; 114; 101; 118; 105; 111; 117; 115; 32; 118; 97; 108; 117; 101; 58; 32; 34; 37; 86; 58; 32; 37; 86; 34].
Definition s_bad_fmt := str [99; 108; 105; 101; 110; 116; 32; 115; 101; 110; 116; 32; 105; 110; 118; 97; 108; 105;
  100; 32; 104; 111; 115; 116; 32; 104; 101; 97; 100; 101; 114].

Lemma lit_cstring gv i s : ~ In Byte.zero s -> lit gv i s = cstring Ers s (gv i).
Proof.
  intro N. unfold lit, cstring. rewrite Zlength_app, Zlength_cons, Zlength_nil. apply pred_ext; entailer!.
Qed.
Lemma s_dup_fmt_nz : ~ In Byte.zero s_dup_fmt.
Proof. unfold s_dup_fmt, str; simpl. intuition discriminate. Qed.
Lemma s_bad_fmt_nz : ~ In Byte.zero s_bad_fmt.
Proof. unfold s_bad_fmt, str; simpl. intuition discriminate. Qed.

(** ** The request, as this function holds it *)

(** The call: the request, the element and its key and value, the
    connection and its log, the pool; the line stored before, if any
    ([a_q] and the [a_q..] fields); [headers_in.server] (its length
    [a_sl]) and [port]. *)
Record hargs := HA {
  a_r : val; a_h : val; a_shc : share; a_c : val; a_lg : val; a_pool : val;
  a_shk : share; a_hkd : val; a_hkb : list byte; a_shv : share; a_hvd : val; a_hvb : list byte;
  a_q : val; a_shq : share; a_qh : val; a_qkd : val; a_qkb : list byte; a_shqv : share; a_qvd : val; a_qvb : list byte;
  a_sl : Z; a_sd : val; a_pv : val }.

(** The request with [headers_in.host] = [hf], [h->next] = [nv],
    [headers_in.server] = [sv], [port] = [pv]. *)
Definition host_mem (y : hargs) (hf nv : val) (sv : val * val) (pv : val) : mpred :=
  field_at Tsh treq (DOT _headers_in DOT _host) hf (a_r y) *
  field_at Tsh telt (DOT _next) nv (a_h y) *
  field_at (a_shc y) treq (DOT _connection) (a_c y) (a_r y) *
  field_at (a_shc y) tconn (DOT _log) (a_lg y) (a_c y) *
  field_at (a_shc y) treq (DOT _pool) (a_pool y) (a_r y) *
  vrep (key_vs (a_shk y) (a_h y) (a_hkd y) (a_hkb y)) *
  vrep (val_vs (a_shv y) (a_h y) (a_hvd y) (a_hvb y)) *
  field_at Tsh treq (DOT _headers_in DOT _server) sv (a_r y) *
  field_at Tsh treq (DOT _port) pv (a_r y) *
  (if eq_dec (a_q y) nullval then emp
   else field_at (a_shq y) telt (DOT _hash) (a_qh y) (a_q y) *
        vrep (key_vs (a_shq y) (a_q y) (a_qkd y) (a_qkb y)) *
        vrep (val_vs (a_shqv y) (a_q y) (a_qvd y) (a_qvb y))).

Definition hargs_ok (y : hargs) : Prop :=
  field_compatible treq [] (a_r y) /\ field_compatible telt [] (a_h y) /\
  readable_share (a_shc y) /\ readable_share (a_shk y) /\ readable_share (a_shv y) /\
  readable_share (a_shq y) /\ readable_share (a_shqv y) /\
  is_pointer_or_null (a_lg y) /\ is_pointer_or_null (a_pool y) /\
  (a_q y = nullval \/ field_compatible telt [] (a_q y)) /\
  Zlength (a_hvb y) < Int64.max_unsigned /\ 0 <= a_sl y <= Int64.max_unsigned.

(** ** ngx_http_validate_host: the contract proved in the unit
    ngx_http_validate_host-proof (Verif_host.ngx_http_validate_host_spec),
    the same functions of [host_model]; e2e/HostLink.v compares the two. *)
Definition port_at (sh : share) (portp : val) (v : val) : mpred :=
  if eq_dec portp nullval then emp else data_at sh tushort v portp.
Definition does_alloc (alloc : Z) (up : bool) : bool := negb (alloc =? 0) || up.
Definition vh_ret (m : option (Z * Z * bool)) (alloc : Z) (q : val) : Z :=
  match m with
  | None => NGX_DECLINED
  | Some (_, _, up) => if does_alloc alloc up then (if eq_dec q nullval then NGX_ERR else NGX_OK) else NGX_OK
  end.
Definition vh_host (m : option (Z * Z * bool)) (n : Z) (d : val) (alloc : Z) (q : val) : val * val :=
  match m with
  | None => (Vlong (Int64.repr n), d)
  | Some (h, _, up) =>
      if does_alloc alloc up then
        (if eq_dec q nullval then (Vlong (Int64.repr n), nullval) else (Vlong (Int64.repr h), q))
      else (Vlong (Int64.repr h), d)
  end.
Definition vh_buf (m : option (Z * Z * bool)) (s : list byte) (alloc : Z) (q : val) : mpred :=
  match m with
  | Some (h, _, up) =>
      if does_alloc alloc up then
        (if eq_dec q nullval then emp else data_at Tsh (tarray tuchar h) (lowered h s) q)
      else emp
  | None => emp
  end.
Definition vh_port (m : option (Z * Z * bool)) (alloc : Z) (q : val) (pv : val) : val :=
  match m with
  | Some (_, p, up) =>
      if does_alloc alloc up then (if eq_dec q nullval then pv else Vint (Int.repr p)) else Vint (Int.repr p)
  | None => pv
  end.

Definition ngx_http_validate_host_spec :=
 DECLARE _ngx_http_validate_host
  WITH shh : share, shs : share, shp : share, host : val, d : val, s : list byte,
       portp : val, pv : val, pool : val, alloc : Z
  PRE [ tptr tstr, tptr tushort, tptr (Tstruct _ngx_pool_s noattr), tulong ]
    PROP (writable_share shh; readable_share shs; writable_share shp;
          Zlength s < Int64.max_unsigned; 0 <= alloc <= Int64.max_unsigned)
    PARAMS (host; portp; pool; Vlong (Int64.repr alloc))
    SEP (data_at shh tstr (Vlong (Int64.repr (Zlength s)), d) host;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) d;
         port_at shp portp pv)
  POST [ tlong ]
    EX q : val,
    PROP ()
    RETURN (Vlong (Int64.repr (vh_ret (host_model (bytes s)) alloc q)))
    SEP (data_at shh tstr (vh_host (host_model (bytes s)) (Zlength s) d alloc q) host;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) d;
         vh_buf (host_model (bytes s)) s alloc q;
         port_at shp portp (vh_port (host_model (bytes s)) alloc q pv)).

(** ** The callees that stay assumed *)

(** [ngx_http_finalize_request], [ngx_http_close_request]: they take the
    request over ([host_mem], a pool block [vh_buf], and [Rq x], the rest
    of what the caller hands over), record the code, and give back the
    connection's memory. *)
Definition ngx_http_finalize_request_spec {X : Type} (Rq : X -> mpred) :=
 DECLARE _ngx_http_finalize_request
  WITH y : hargs, rc : Z, hf : val, nv : val, sv : val * val, pv : val, x : X, l : list Z, g : gname
  PRE [ tptr treq, tlong ]
    PROP (Int64.min_signed <= rc <= Int64.max_signed)
    PARAMS (a_r y; vl rc)
    SEP (host_mem y hf nv sv pv; Rq x; ghost_var gsh1 l g)
  POST [ tvoid ]
    EX cv : reptype tconn,
    PROP () RETURN ()
    SEP (data_at Tsh tconn cv (a_c y); ghost_var gsh1 (l ++ [rc]) g).

Definition ngx_http_close_request_spec {X : Type} (Rq : X -> mpred) :=
 DECLARE _ngx_http_close_request
  WITH y : hargs, rc : Z, hf : val, nv : val, sv : val * val, pv : val, x : X, l : list Z, g : gname
  PRE [ tptr treq, tlong ]
    PROP (Int64.min_signed <= rc <= Int64.max_signed)
    PARAMS (a_r y; vl rc)
    SEP (host_mem y hf nv sv pv; Rq x; ghost_var gsh1 l g)
  POST [ tvoid ]
    EX cv : reptype tconn,
    PROP () RETURN ()
    SEP (data_at Tsh tconn cv (a_c y); ghost_var gsh1 (l ++ [rc]) g).

(** [ngx_http_set_virtual_server(r, &host)]: selects the server
    configuration for the name in [*host].  NGX_OK: what this function
    holds of the request is unchanged, the rest ([Rq x']: srv_conf,
    loc_conf, the log's level) may have changed.  NGX_ERROR: it has ended
    the request itself, with some code.  Which configuration is selected,
    and whether one is, is the environment's: not specified. *)
Definition ngx_http_set_virtual_server_spec {X : Type} (Rq : X -> mpred) :=
 DECLARE _ngx_http_set_virtual_server
  WITH y : hargs, hp : val, m : option (Z * Z * bool), q : val,
       hf : val, nv : val, sv : val * val, pv : val, x : X, l : list Z, g : gname
  PRE [ tptr treq, tptr tstr ]
    PROP ()
    PARAMS (a_r y; hp)
    SEP (data_at Tsh tstr (vh_host m (Zlength (a_hvb y)) (a_hvd y) 0 q) hp; vh_buf m (a_hvb y) 0 q;
         host_mem y hf nv sv pv; Rq x; ghost_var gsh1 l g)
  POST [ tlong ]
    EX rv : bool, EX x' : X, EX code : Z,
    PROP () RETURN (vl (if rv then 0 else -1))
    SEP (data_at Tsh tstr (vh_host m (Zlength (a_hvb y)) (a_hvd y) 0 q) hp;
         if rv then vh_buf m (a_hvb y) 0 q * host_mem y hf nv sv pv * Rq x' * ghost_var gsh1 l g
         else (EX cv : reptype tconn, data_at Tsh tconn cv (a_c y)) * ghost_var gsh1 (l ++ [code]) g).

Definition ngx_log_error0_spec :=
 DECLARE _ngx_log_error0
  WITH level : Z, lg : val, err : Z, fmt : val, shf : share, s : list byte
  PRE [ tulong, tptr (Tstruct _ngx_log_s noattr), tint, tptr tschar ]
    PROP (0 <= level <= 8; Int.min_signed <= err <= Int.max_signed;
          readable_share shf; fmt_convs s = Some [])
    PARAMS (vl level; lg; vi err; fmt)
    SEP (cstring shf s fmt)
  POST [ tvoid ]
    PROP () RETURN () SEP (cstring shf s fmt).

Definition ngx_log_error_vvvv_spec :=
 DECLARE _ngx_log_error_vvvv
  WITH level : Z, lg : val, err : Z, fmt : val, shf : share, s : list byte,
       V1 : vs, V2 : vs, V3 : vs, V4 : vs
  PRE [ tulong, tptr (Tstruct _ngx_log_s noattr), tint, tptr tschar,
        tptr tstr, tptr tstr, tptr tstr, tptr tstr ]
    PROP (0 <= level <= 8; Int.min_signed <= err <= Int.max_signed;
          readable_share shf; fmt_convs s = Some [CV; CV; CV; CV];
          readable_share (v_sh V1); readable_share (v_sh V2); readable_share (v_sh V3);
          readable_share (v_sh V4))
    PARAMS (vl level; lg; vi err; fmt; v_p V1; v_p V2; v_p V3; v_p V4)
    SEP (cstring shf s fmt; vrep V1; vrep V2; vrep V3; vrep V4)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (cstring shf s fmt; vrep V1; vrep V2; vrep V3; vrep V4).

(** ** The contract *)

Definition isnull (v : val) : bool := if eq_dec v nullval then true else false.

(** How the call ends, from the arguments, the pointer [q] that
    [ngx_pnalloc] gave (if it was asked) and the answer [rv] of
    [ngx_http_set_virtual_server] (if it was called). *)
Definition outcome (y : hargs) (q : val) (rv : bool) : hout :=
  process_host (negb (isnull (a_q y))) (bytes (a_hvb y)) (negb (a_sl y =? 0)) (negb (isnull q)) rv.

(** The memory at each end: accepted, the field [host] is [h] and
    [h->next] NULL, and [server] and [port] are the checked name's or
    untouched; refused, the connection's memory and the recorded code. *)
Definition host_post {X : Type} (Rq : X -> mpred) (y : hargs) (q : val) (x x' : X) (code : Z) (l : list Z) (g : gname)
    (o : hout) : mpred :=
  let m := host_model (bytes (a_hvb y)) in
  let n := Zlength (a_hvb y) in
  match o with
  | HoSet => host_mem y (a_h y) nullval (vh_host m n (a_hvd y) 0 q) (vh_port m 0 q Vundef) *
             vh_buf m (a_hvb y) 0 q * Rq x' * ghost_var gsh1 l g
  | HoKeep => host_mem y (a_h y) nullval (vl (a_sl y), a_sd y) (a_pv y) *
              vh_buf m (a_hvb y) 0 q * Rq x * ghost_var gsh1 l g
  | HoDup | HoBad => (EX cv : reptype tconn, data_at Tsh tconn cv (a_c y)) * ghost_var gsh1 (l ++ [400]) g
  | HoMem => (EX cv : reptype tconn, data_at Tsh tconn cv (a_c y)) * ghost_var gsh1 (l ++ [500]) g
  | HoVs => (EX cv : reptype tconn, data_at Tsh tconn cv (a_c y)) * ghost_var gsh1 (l ++ [code]) g
  end.

Definition ngx_http_process_host_spec {X : Type} (Rq : X -> mpred) :=
 DECLARE _ngx_http_process_host
  WITH y : hargs, off : Z, nv : val, x : X, l : list Z, g : gname, gv : globals
  PRE [ tptr treq, tptr telt, tulong ]
    PROP (hargs_ok y)
    PARAMS (a_r y; a_h y; vl off) GLOBALS (gv)
    SEP (host_mem y (a_q y) nv (vl (a_sl y), a_sd y) (a_pv y); Rq x; ghost_var gsh1 l g;
         lit gv ___stringlit_1 s_dup_fmt; lit gv ___stringlit_2 s_bad_fmt)
  POST [ tlong ]
    EX q : val, EX rv : bool, EX x' : X, EX code : Z,
    PROP () RETURN (vl (ho_ret (outcome y q rv)))
    SEP (host_post Rq y q x x' code l g (outcome y q rv);
         lit gv ___stringlit_1 s_dup_fmt; lit gv ___stringlit_2 s_bad_fmt).

Definition Gprog {X : Type} (Rq : X -> mpred) : funspecs :=
  [ngx_http_validate_host_spec; ngx_http_set_virtual_server_spec Rq; ngx_http_finalize_request_spec Rq;
   ngx_http_close_request_spec Rq; ngx_log_error0_spec; ngx_log_error_vvvv_spec; ngx_http_process_host_spec Rq].
