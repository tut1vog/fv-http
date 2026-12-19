(** * The unit of the request header handlers (c/ngx_http_header_handlers.c):
      memory, the callee contracts and the contracts of the handlers *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require VST.veric.slice.
From NginxFV Require Import LibcGeneral SpecStrn HdrModel LogFmt ngx_http_header_handlers.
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

(** ** The header lists of [r->headers_in]

    A [ngx_table_elt_t *] field of [r->headers_in] (the [slot] at [offset],
    pre-offset) holds the first of the elements [ps] that have its header
    name, each element's [next] the following one, the last's NULL
    (ngx_http_request.h: "ngx_table_elt_t *next" links the lines of one
    name).  [cells c ps]: the field [c] and the [next] fields of [ps]. *)
Definition nx (p : val) : val := field_address telt (DOT _next) p.

Definition slot (r : val) (off : Z) : val :=
  offset_val off (field_address treq (DOT _headers_in) r).

Fixpoint cells (c : val) (ps : list val) : mpred :=
  match ps with
  | [] => data_at Tsh (tptr telt) nullval c
  | p :: ps' => data_at Tsh (tptr telt) p c * cells (nx p) ps'
  end.

(** The [hash] field of each element of the list ([es]: its address and
    the field's value).  The handlers do not touch it; holding it gives the
    element's first byte, which CompCert needs to compare the element's
    address with NULL ([while ( *ph)]). *)
Definition hashes (es : list (val * val)) : mpred :=
  fold_right sepcon emp (map (fun e => field_at Tsh telt (DOT _hash) (snd e) (fst e)) es).

(** A part of the list: from the field [c], the cells of [ps], and where it ends. *)
Fixpoint seg (c : val) (ps : list val) : mpred :=
  match ps with
  | [] => emp
  | p :: ps' => data_at Tsh (tptr telt) p c * seg (nx p) ps'
  end.

Fixpoint endc (c : val) (ps : list val) : val :=
  match ps with [] => c | p :: ps' => endc (nx p) ps' end.

(** ** Strings *)

(** An [ngx_str_t] at [v_p] of the bytes [v_b] at [v_d] (what a "%V"
    argument of the log reads: [len] bytes from [data]). *)
Record vs := VS { v_sh : share; v_p : val; v_d : val; v_b : list byte }.

Definition vrep (V : vs) : mpred :=
  data_at (v_sh V) tstr (vl (Zlength (v_b V)), v_d V) (v_p V) *
  data_at (v_sh V) (tarray tuchar (Zlength (v_b V))) (map Vubyte (v_b V)) (v_d V).

(** The key and the value of an element [p], as two [vs] at its fields. *)
Definition key_vs (sh : share) (p kd : val) (kb : list byte) : vs :=
  VS sh (field_address telt (DOT _key) p) kd kb.
Definition val_vs (sh : share) (p vd : val) (vb : list byte) : vs :=
  VS sh (field_address telt (DOT _value) p) vd vb.

(** The literals of the unit (clightgen's [___stringlit_k]), read-only. *)
Definition lit (gv : globals) (i : ident) (s : list byte) : mpred :=
  data_at Ers (tarray tschar (Zlength (s ++ [Byte.zero]))) (map Vbyte (s ++ [Byte.zero])) (gv i).

(** The log formats of the unit: ["client sent duplicate header line:
    \"%V: %V\", previous value: \"%V: %V\""] ([___stringlit_1],
    ngx_http_request.c:1855-1857) and ["client sent \"Proxy-Connection\"
    header"] ([___stringlit_4], :1943). *)
Definition s_dup_fmt := str [99; 108; 105; 101; 110; 116; 32; 115; 101; 110; 116; 32; 100; 117;
  112; 108; 105; 99; 97; 116; 101; 32; 104; 101; 97; 100; 101; 114; 32; 108; 105; 110; 101; 58;
  32; 34; 37; 86; 58; 32; 37; 86; 34; 44; 32; 112; 114; 101; 118; 105; 111; 117; 115; 32; 118;
  97; 108; 117; 101; 58; 32; 34; 37; 86; 58; 32; 37; 86; 34].
Definition s_px_fmt := str [99; 108; 105; 101; 110; 116; 32; 115; 101; 110; 116; 32; 34; 80;
  114; 111; 120; 121; 45; 67; 111; 110; 110; 101; 99; 116; 105; 111; 110; 34; 32; 104; 101; 97;
  100; 101; 114].

Lemma lit_cstring gv i s : ~ In Byte.zero s -> lit gv i s = cstring Ers s (gv i).
Proof.
  intro N. unfold lit, cstring. rewrite Zlength_app, Zlength_cons, Zlength_nil.
  apply pred_ext; entailer!.
Qed.

Lemma s_dup_fmt_nz : ~ In Byte.zero s_dup_fmt.
Proof. unfold s_dup_fmt, str; simpl. intuition discriminate. Qed.
Lemma s_px_fmt_nz : ~ In Byte.zero s_px_fmt.
Proof. unfold s_px_fmt, str; simpl. intuition discriminate. Qed.
Lemma s_dup_fmt_convs : fmt_convs s_dup_fmt = Some [CV; CV; CV; CV].
Proof. reflexivity. Qed.
Lemma s_px_fmt_convs : fmt_convs s_px_fmt = Some [].
Proof. reflexivity. Qed.

(** ** Callee contracts *)

(** [ngx_strstrn], [ngx_strcasestrn]: their contracts ([SpecStrn.strstrn_fs]),
    proved in [Verif_strstrn] and [Verif_strcasestrn]. *)
Definition ngx_strstrn_spec := DECLARE _ngx_strstrn (strstrn_fs false).
Definition ngx_strcasestrn_spec := DECLARE _ngx_strcasestrn (strstrn_fs true).

(** What a handler holds of the request when it finalizes it: for
    [ngx_http_process_unique_header_line], the field at [offset] ([q]),
    [h->next], [r->connection] and its log, the key and value of [h]
    (shares [shk], [shv]) and of [*q] ([shq], [shqv]); for
    [ngx_http_process_proxy_connection], [r->http_version],
    [r->connection] and its log.  [Rq x] ([Rq] a parameter of the
    contracts here, [x] chosen at each call): the rest of what the caller
    hands over with the request (the rest of the request and of the
    connection), which the handlers do not touch and
    ngx_http_finalize_request takes. *)
Inductive fm :=
| FmUnique (r h : val) (off : Z) (q : val) (shc : share) (c lg : val) (shk shv : share)
    (hkd : val) (hkb : list byte) (hvd : val) (hvb : list byte)
    (shq shqv : share) (qh qkd : val) (qkb : list byte) (qvd : val) (qvb : list byte)
| FmProxy (r : val) (hv : Z) (shc : share) (c lg : val).

Definition fm_conn (x : fm) : val :=
  match x with FmUnique _ _ _ _ _ c _ _ _ _ _ _ _ _ _ _ _ _ _ _ => c | FmProxy _ _ _ c _ => c end.

Definition unique_mem (r h : val) (off : Z) (q : val) (shc : share) (c lg : val) (shk shv : share)
    (hkd : val) (hkb : list byte) (hvd : val) (hvb : list byte)
    (shq shqv : share) (qh qkd : val) (qkb : list byte) (qvd : val) (qvb : list byte) : mpred :=
  data_at Tsh (tptr telt) q (slot r off) * data_at_ Tsh (tptr telt) (nx h) *
  field_at shc treq (DOT _connection) c r * field_at shc tconn (DOT _log) lg c *
  vrep (key_vs shk h hkd hkb) * vrep (val_vs shv h hvd hvb) *
  (if eq_dec q nullval then emp
   else field_at shq telt (DOT _hash) qh q * vrep (key_vs shq q qkd qkb) *
        vrep (val_vs shqv q qvd qvb)).

Definition proxy_mem (r : val) (hv : Z) (shc : share) (c lg : val) : mpred :=
  field_at shc treq (DOT _http_version) (vl hv) r *
  field_at shc treq (DOT _connection) c r * field_at shc tconn (DOT _log) lg c.

Definition fm_rep (x : fm) : mpred :=
  match x with
  | FmUnique r h off q shc c lg shk shv hkd hkb hvd hvb shq shqv qh qkd qkb qvd qvb =>
      unique_mem r h off q shc c lg shk shv hkd hkb hvd hvb shq shqv qh qkd qkb qvd qvb
  | FmProxy r hv shc c lg => proxy_mem r hv shc c lg
  end.

(** [ngx_http_finalize_request] (open; nginx/ngx_http_finalize_request-ideal-header-handler):
    it takes over the request (what the handler holds of it, [fm_rep x],
    and the rest the caller handed over, [Rq rx]), records the status code
    [rc] in the record [l], and gives back the connection's memory,
    changed (the connection stays in cycle->connections). *)
Definition ngx_http_finalize_request_spec {X : Type} (Rq : X -> mpred) :=
 DECLARE _ngx_http_finalize_request
  WITH r : val, rc : Z, x : fm, rx : X, l : list Z, g : gname
  PRE [ tptr treq, tlong ]
    PROP (Int64.min_signed <= rc <= Int64.max_signed)
    PARAMS (r; vl rc)
    SEP (fm_rep x; Rq rx; ghost_var gsh1 l g)
  POST [ tvoid ]
    EX cv : reptype tconn,
    PROP () RETURN ()
    SEP (data_at Tsh tconn cv (fm_conn x); ghost_var gsh1 (l ++ [rc]) g).

(** [ngx_log_error] over [ngx_log_error_core] (open;
    nginx/ngx_log_error_core-ideal-header-handler, revision 3): the
    fixed-arity forms of the copy, with no argument or with four "%V"
    arguments.  The format [fmt] is a readable C string [s] whose
    conversions ([LogFmt.fmt_convs]) are none, or four "%V"; it and the
    arguments are read; it changes nothing the caller owns. *)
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

(** ** The contracts of the handlers *)

(** [ngx_http_process_header_line] (nginx/ngx_http_process_header_line-ideal):
    [h] is appended to the list at [offset]: the cells of the list of the
    elements [map fst es] become those of [map fst es ++ [h]]
    (post-appended, [h->next] NULL), NGX_OK (post-ok).
    No access outside the field at [offset] and the [next] fields of the
    list and [h] (post-defined). *)
Definition ngx_http_process_header_line_spec :=
 DECLARE _ngx_http_process_header_line
  WITH r : val, h : val, off : Z, es : list (val * val)
  PRE [ tptr treq, tptr telt, tulong ]
    PROP (field_compatible treq [] r; field_compatible telt [] h;
          Forall (fun e => field_compatible telt [] (fst e)) es; 0 <= off <= Int64.max_unsigned)
    PARAMS (r; h; vl off)
    SEP (cells (slot r off) (map fst es); hashes es; data_at_ Tsh (tptr telt) (nx h))
  POST [ tlong ]
    PROP () RETURN (vl 0)
    SEP (cells (slot r off) (map fst es ++ [h]); hashes es).

(** [ngx_http_process_unique_header_line]
    (nginx/ngx_http_process_unique_header_line-ideal).  [q] is the field at
    [offset].  NULL: it becomes [h], [h->next] NULL, NGX_OK (post-first).
    Otherwise the duplicate is logged with both lines' keys and values,
    the request (all of it: [Rq x], the field, the elements, the
    connection) is finalized with 400, the connection's memory comes back
    and NGX_ERROR is returned (post-duplicate).  The log format, a
    literal of the unit, is read only (pre-literal). *)
Definition ngx_http_process_unique_header_line_spec {X : Type} (Rq : X -> mpred) :=
 DECLARE _ngx_http_process_unique_header_line
  WITH r : val, h : val, off : Z, q : val, shc : share, c : val, lg : val,
       shh : share * share, hkd : val, hkb : list byte, hvd : val, hvb : list byte,
       shqq : share * share, qh : val, qkd : val, qkb : list byte, qvd : val, qvb : list byte,
       x : X, l : list Z, g : gname, gv : globals
  PRE [ tptr treq, tptr telt, tulong ]
    PROP (field_compatible treq [] r; field_compatible telt [] h; 0 <= off <= Int64.max_unsigned;
          readable_share shc; is_pointer_or_null lg; readable_share (fst shh); readable_share (snd shh);
          readable_share (fst shqq); readable_share (snd shqq);
          q = nullval \/ field_compatible telt [] q)
    PARAMS (r; h; vl off) GLOBALS (gv)
    SEP (data_at Tsh (tptr telt) q (slot r off); data_at_ Tsh (tptr telt) (nx h);
         field_at shc treq (DOT _connection) c r; field_at shc tconn (DOT _log) lg c;
         vrep (key_vs (fst shh) h hkd hkb); vrep (val_vs (snd shh) h hvd hvb);
         if eq_dec q nullval then emp
         else field_at (fst shqq) telt (DOT _hash) qh q *
              vrep (key_vs (fst shqq) q qkd qkb) * vrep (val_vs (snd shqq) q qvd qvb);
         Rq x; ghost_var gsh1 l g; lit gv ___stringlit_1 s_dup_fmt)
  POST [ tlong ]
    PROP () RETURN (vl (if eq_dec q nullval then 0 else -1))
    SEP (lit gv ___stringlit_1 s_dup_fmt;
         if eq_dec q nullval then
           data_at Tsh (tptr telt) h (slot r off) * data_at Tsh (tptr telt) nullval (nx h) *
           field_at shc treq (DOT _connection) c r * field_at shc tconn (DOT _log) lg c *
           vrep (key_vs (fst shh) h hkd hkb) * vrep (val_vs (snd shh) h hvd hvb) * Rq x * ghost_var gsh1 l g
         else (EX cv : reptype tconn, data_at Tsh tconn cv c) * ghost_var gsh1 (l ++ [400]) g).

(** [ngx_http_process_connection] (nginx/ngx_http_process_connection-ideal-current-line):
    post-appended as [ngx_http_process_header_line]; the connection type
    becomes [conn_type] of this line's value (post-current-line); NGX_OK.
    The value [vb] is the array from [h->value.data] up to and including a
    NUL (pre-request: the caller writes it at [value.len]). *)
Definition ngx_http_process_connection_spec :=
 DECLARE _ngx_http_process_connection
  WITH r : val, h : val, off : Z, es : list (val * val), shv : share, vd : val, vb : list byte,
       ct : val, gv : globals
  PRE [ tptr treq, tptr telt, tulong ]
    PROP (field_compatible telt [] h; Forall (fun e => field_compatible telt [] (fst e)) es;
          0 <= off <= Int64.max_unsigned; readable_share shv; In Byte.zero vb)
    PARAMS (r; h; vl off) GLOBALS (gv)
    SEP (cells (slot r off) (map fst es); hashes es; data_at_ Tsh (tptr telt) (nx h);
         field_at shv telt (DOT _value DOT _data) vd h;
         data_at shv (tarray tuchar (Zlength vb)) (map Vubyte vb) vd;
         field_at Tsh treq (DOT _headers_in DOT _connection_type) ct r;
         lit gv ___stringlit_2 s_close; lit gv ___stringlit_3 s_keep_alive)
  POST [ tlong ]
    PROP () RETURN (vl 0)
    SEP (cells (slot r off) (map fst es ++ [h]); hashes es;
         field_at shv telt (DOT _value DOT _data) vd h;
         data_at shv (tarray tuchar (Zlength vb)) (map Vubyte vb) vd;
         field_at Tsh treq (DOT _headers_in DOT _connection_type) (conn_type vb ct) r;
         lit gv ___stringlit_2 s_close; lit gv ___stringlit_3 s_keep_alive).

(** [ngx_http_process_proxy_connection] (nginx/ngx_http_process_proxy_connection-ideal):
    for HTTP/2.0 and later the request (all of it) is finalized with 400,
    the connection's memory comes back and NGX_ERROR is returned (post-h2);
    otherwise NGX_OK and nothing changes (post-h1).  The log format, a
    literal of the unit, is read only (pre-literal). *)
Definition ngx_http_process_proxy_connection_spec {X : Type} (Rq : X -> mpred) :=
 DECLARE _ngx_http_process_proxy_connection
  WITH r : val, h : val, off : Z, hv : Z, shc : share, c : val, lg : val,
       x : X, l : list Z, g : gname, gv : globals
  PRE [ tptr treq, tptr telt, tulong ]
    PROP (readable_share shc; is_pointer_or_null lg; 0 <= hv <= Int64.max_unsigned;
          0 <= off <= Int64.max_unsigned)
    PARAMS (r; h; vl off) GLOBALS (gv)
    SEP (field_at shc treq (DOT _http_version) (vl hv) r;
         field_at shc treq (DOT _connection) c r; field_at shc tconn (DOT _log) lg c;
         Rq x; ghost_var gsh1 l g; lit gv ___stringlit_4 s_px_fmt)
  POST [ tlong ]
    PROP () RETURN (vl (if 2000 <=? hv then -1 else 0))
    SEP (lit gv ___stringlit_4 s_px_fmt;
         if 2000 <=? hv
         then (EX cv : reptype tconn, data_at Tsh tconn cv c) * ghost_var gsh1 (l ++ [400]) g
         else field_at shc treq (DOT _http_version) (vl hv) r *
              field_at shc treq (DOT _connection) c r * field_at shc tconn (DOT _log) lg c *
              Rq x * ghost_var gsh1 l g).

(** The browser flags of [r->headers_in]. *)
Definition flags_rep (r : val) (F : fl) : mpred :=
  field_at Tsh treq (DOT _headers_in DOT _msie) (Vint (f_msie F)) r *
  field_at Tsh treq (DOT _headers_in DOT _msie6) (Vint (f_msie6 F)) r *
  field_at Tsh treq (DOT _headers_in DOT _opera) (Vint (f_opera F)) r *
  field_at Tsh treq (DOT _headers_in DOT _gecko) (Vint (f_gecko F)) r *
  field_at Tsh treq (DOT _headers_in DOT _chrome) (Vint (f_chrome F)) r *
  field_at Tsh treq (DOT _headers_in DOT _safari) (Vint (f_safari F)) r *
  field_at Tsh treq (DOT _headers_in DOT _konqueror) (Vint (f_konqueror F)) r.

Definition ua_lits (gv : globals) : mpred :=
  lit gv ___stringlit_5 s_msie * lit gv ___stringlit_6 s_sv1 * lit gv ___stringlit_7 s_opera *
  lit gv ___stringlit_8 s_gecko * lit gv ___stringlit_9 s_chrome *
  lit gv ___stringlit_11 s_safari * lit gv ___stringlit_10 s_macosx *
  lit gv ___stringlit_12 s_konqueror.

(** [ngx_http_process_user_agent] (nginx/ngx_http_process_user_agent-ideal-trimmed):
    post-appended; the flags become [ua_flags] of the value (post-flags);
    NGX_OK.  The value is [len] bytes and the NUL at [len]
    (pre-request), and does not end in a space (pre-trimmed:
    ngx_http_parse_header_line ends [header_end] before trailing spaces,
    states sw_value / sw_space_after_value).  No read past the NUL
    (post-defined). *)
Definition ngx_http_process_user_agent_spec :=
 DECLARE _ngx_http_process_user_agent
  WITH r : val, h : val, off : Z, es : list (val * val), shv : share, vd : val, vn : Z,
       vb : list byte, F : fl, gv : globals
  PRE [ tptr treq, tptr telt, tulong ]
    PROP (field_compatible telt [] h; Forall (fun e => field_compatible telt [] (fst e)) es;
          0 <= off <= Int64.max_unsigned; readable_share shv;
          0 <= vn; Zlength vb = (vn + 1)%Z; Znth vn vb = Byte.zero;
          0 < vn -> Znth (vn - 1) vb <> Byte.repr 32)
    PARAMS (r; h; vl off) GLOBALS (gv)
    SEP (cells (slot r off) (map fst es); hashes es; data_at_ Tsh (tptr telt) (nx h);
         field_at shv telt (DOT _value) (vl vn, vd) h;
         data_at shv (tarray tuchar (vn + 1)) (map Vubyte vb) vd;
         flags_rep r F; ua_lits gv)
  POST [ tlong ]
    PROP () RETURN (vl 0)
    SEP (cells (slot r off) (map fst es ++ [h]); hashes es;
         field_at shv telt (DOT _value) (vl vn, vd) h;
         data_at shv (tarray tuchar (vn + 1)) (map Vubyte vb) vd;
         flags_rep r (ua_flags vb vn F); ua_lits gv).

Definition Gprog {X : Type} (Rq : X -> mpred) : funspecs :=
  [ngx_strstrn_spec; ngx_strcasestrn_spec; ngx_http_finalize_request_spec Rq;
   ngx_log_error0_spec; ngx_log_error_vvvv_spec;
   ngx_http_process_header_line_spec; ngx_http_process_unique_header_line_spec Rq;
   ngx_http_process_connection_spec; ngx_http_process_proxy_connection_spec Rq;
   ngx_http_process_user_agent_spec].
