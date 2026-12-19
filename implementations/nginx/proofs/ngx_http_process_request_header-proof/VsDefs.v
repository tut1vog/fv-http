(** * Virtual server selection: layouts, callee contracts and the contract of
    ngx_http_find_virtual_server (nginx-1.31.10)

    Abstract parts (Section variables):
    - [RQ q h]: what a callee touches of the request [q] (or, for [q] NULL,
      of the TLS handshake context of [ngx_http_ssl_servername]) and is not
      in this unit's view of it, with [h] the history of the callee calls
      on it ([ev]).  [ngx_http_regex_exec] changes the captures and the
      variables of the request; [ngx_http_close_request] and
      [ngx_http_finalize_request] take the whole request.
    - [REG gv re rx]: what a callee reads of the regular expression of a
      server name that is not in this unit's view of it: of the
      [ngx_http_regex_t] at [re] the fields other than [regex] and [name]
      (ncaptures, variables, nvariables, and the variables array), the
      compiled expression [rx] ([ngx_regex_t]) and its facts, in the program
      whose globals are [gv].  ([nginx/ngx_http_regex_exec-ideal-vserver]
      instantiates it from [nginx/ngx_http_regex_exec-ideal-model-max-groups].)

    Callees whose contracts are assumed, restated over this unit's layout:
    - [ngx_hash_key] ([nginx/ngx_hash_key-ideal]): as written (the bytes
      as [str_at]: [data] may be NULL when [len] is 0);
    - [ngx_hash_find_combined]: [VsHash0.ngx_hash_find_combined_spec0]
      (proved in [Verif_combined]);
    - [ngx_http_regex_exec] ([nginx/ngx_http_regex_exec-ideal-vserver]): it
      returns NGX_OK (0), NGX_DECLINED (-5) or NGX_ERROR (-1), keeps the
      string and the [ngx_http_regex_t] ([rxi_rep], with [REG]), and its
      effect on the request is in [RQ];
    - [ngx_regex_exec] ([nginx/ngx_regex_exec-ideal-vserver], captures
      NULL, size 0): returns some [int]; its static match data are in
      [RQ];
    - [ngx_log_error_core4] / [ngx_log_error_core_ivv]: read the log and
      the [%V] strings, record [EvLog level];
    - [strncmp]: compares up to [n] bytes or the first NUL. *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib StrAt ngx_http_vserver VsHash VsHash0.

Notation tstr := (Tstruct _ngx_str_s noattr).
Notation tlog := (Tstruct _ngx_log_s noattr).
Notation tconn := (Tstruct _ngx_connection_s noattr).
Notation tmod := (Tstruct _ngx_module_s noattr).
Notation tctx := (Tstruct _ngx_http_conf_ctx_s noattr).
Notation tre := (Tstruct _ngx_http_regex_s noattr).
Notation tcscf := (Tstruct _ngx_http_core_srv_conf_s noattr).
Notation tclcf := (Tstruct _ngx_http_core_loc_conf_s noattr).
Notation tsscf := (Tstruct _ngx_http_ssl_srv_conf_s noattr).
Notation tsn := (Tstruct _ngx_http_server_name_s noattr).
Notation tvn := (Tstruct _ngx_http_virtual_names_s noattr).
Notation tac := (Tstruct _ngx_http_addr_conf_s noattr).
Notation thc := (Tstruct _ngx_http_connection_s noattr).
Notation treq := (Tstruct _ngx_http_request_s noattr).

Definition NGX_OK := 0.
Definition NGX_ERROR := -1.
Definition NGX_DECLINED := -5.

(** The callee calls, in order. *)
Inductive ev :=
| EvRx (re : val) (s : list byte) (rc : Z)     (* ngx_http_regex_exec(r, re, s) *)
| EvRxC (rx : val) (s : list byte) (rc : Z)    (* ngx_regex_exec(rx, s, NULL, 0) *)
| EvLog (level : Z)                            (* ngx_log_error_core *)
| EvClose (rc : Z)                             (* ngx_http_close_request(r, rc) *)
| EvFinalize (rc : Z).                         (* ngx_http_finalize_request(r, rc) *)

(** A log ([ngx_log_t]). *)
Record logr := LogR { l_lvl : Z; l_file : val; l_writer : val; l_wdata : val; l_next : val }.
Definition logv (l : logr) : reptype tlog :=
  (vl (l_lvl l), (l_file l, (l_writer l, (l_wdata l, l_next l)))).
Definition log_ok (l : logr) : Prop := 0 <= l_lvl l <= Int64.max_unsigned.

(** [ngx_log_error(level, log, ...)] calls the core when [log_level >= level]. *)
Definition logev (lvl level : Z) : list ev := if level <=? lvl then [EvLog level] else [].

(** A regular expression of a server name: the [ngx_http_regex_t] at [x_re]
    ({regex = x_rx, name = x_name at x_nd}). *)
Record rxi := RXI { x_re : val; x_rx : val; x_name : list byte; x_nd : val }.

(** A server name with a regular expression: [ngx_http_server_name_t]
    {regex, server, name}; [name] is not read. *)
Record sni := SNI { n_rx : rxi; n_srv : val; n_name : reptype tstr }.
#[export] Instance Inhabitant_rxi : Inhabitant rxi := RXI nullval nullval [] nullval.
#[export] Instance Inhabitant_sni : Inhabitant sni := SNI default nullval (nullval, nullval).
Definition sn_val (n : sni) : reptype tsn := (x_re (n_rx n), (n_srv n, n_name n)).

(** [ngx_http_virtual_names_t]: the combined hash and the regex names. *)
Record vnames := VN { v_C : comb; v_rp : val; v_sns : list sni }.

Section Defs.
Variable RQ : val -> list ev -> mpred.
Variable REG : globals -> val -> val -> mpred.

Definition rxi_repg (gv : globals) (sh : share) (x : rxi) : mpred :=
  (data_at sh tre (x_rx x, (vl (Zlength (x_name x)), x_nd x)) (x_re x) *
   data_at sh (tarray tuchar (Zlength (x_name x))) (map Vubyte (x_name x)) (x_nd x) *
   REG gv (x_re x) (x_rx x))%logic.

Definition vn_repg (gv : globals) (sh : share) (o : option vnames) (vn : val) : mpred :=
  match o with
  | None => !! (vn = nullval) && emp
  | Some V =>
      (comb_rep sh (v_C V) (field_address tvn (DOT _names) vn) *
       field_at sh tvn (DOT _nregex) (vl (Zlength (v_sns V))) vn *
       field_at sh tvn (DOT _regex) (v_rp V) vn *
       (if Zlength (v_sns V) =? 0 then emp
        else data_at sh (tarray tsn (Zlength (v_sns V))) (map sn_val (v_sns V)) (v_rp V)) *
       iter_sepcon (rxi_repg gv sh) (map n_rx (v_sns V)))%logic
  end.

Definition vn_ok (o : option vnames) : Prop :=
  match o with
  | None => True
  | Some V => comb_ok (v_C V) /\ Zlength (v_sns V) <= Int64.max_unsigned /\
              Forall (fun n => is_pointer_or_null (n_srv n) /\ is_pointer_or_null (x_rx (n_rx n))) (v_sns V)
  end.

(** The connection, for [r] NULL: [c->data] is the [ngx_http_connection_t]
    whose [ssl_servername_regex] may be set, [c->log] is read. *)
Record crec := CR { cr_hc : val; cr_lg : val; cr_log : logr }.

Definition crep (sh : share) (C : crec) (c orx : val) : mpred :=
  (data_at sh tconn (cr_hc C, cr_lg C) c * data_at sh tlog (logv (cr_log C)) (cr_lg C) *
   field_at sh thc (DOT _ssl_servername_regex) orx (cr_hc C))%logic.

(** The result of the lookup. *)
Inductive fres := FOk (p : val) | FOkRx (p re : val) | FDecl | FErr.

Definition fcode (f : fres) : Z :=
  match f with FOk _ | FOkRx _ _ => NGX_OK | FDecl => NGX_DECLINED | FErr => NGX_ERROR end.
Definition fsrv (f : fres) (old : val) : val :=
  match f with FOk p | FOkRx p _ => p | _ => old end.
Definition frx (f : fres) (old : val) : val :=
  match f with FOkRx _ re => re | _ => old end.

(** The regular expressions that did not match, in order. *)
Definition decl_evs (isnull : bool) (sns : list sni) (s : list byte) : list ev :=
  map (fun n => if isnull then EvRxC (x_rx (n_rx n)) s (-1)
                else EvRx (x_re (n_rx n)) s NGX_DECLINED) sns.

(** The call on the first expression that did not decline. *)
Definition terminal (isnull : bool) (lvl : Z) (n : sni) (s : list byte) (tl : list ev)
    (f : fres) : Prop :=
  if isnull then
    exists rc, Int.min_signed <= rc <= Int.max_signed /\
      ((0 <= rc /\ tl = [EvRxC (x_rx (n_rx n)) s rc] /\ f = FOkRx (n_srv n) (x_re (n_rx n))) \/
       (rc < 0 /\ rc <> -1 /\ tl = EvRxC (x_rx (n_rx n)) s rc :: logev lvl 2 /\ f = FErr))
  else
    (tl = [EvRx (x_re (n_rx n)) s NGX_OK] /\ f = FOk (n_srv n)) \/
    (tl = [EvRx (x_re (n_rx n)) s NGX_ERROR] /\ f = FErr).

(** The scan of the regular expressions in configuration order. *)
Definition scan (isnull : bool) (lvl : Z) (sns : list sni) (s : list byte) (evs : list ev)
    (f : fres) : Prop :=
  exists i tl, 0 <= i <= Zlength sns /\ evs = decl_evs isnull (sublist 0 i sns) s ++ tl /\
    ((i = Zlength sns /\ tl = [] /\ f = FDecl) \/
     (i < Zlength sns /\ terminal isnull lvl (Znth i sns) s tl f)).

(** post-order of ngx_http_find_virtual_server: the combined hash first
    (exact, then the head, then the tail wildcards), then the regular
    expressions. *)
Definition fvs_ok (o : option vnames) (s : list byte) (isnull : bool) (lvl : Z)
    (evs : list ev) (f : fres) : Prop :=
  match o with
  | None => evs = [] /\ f = FDecl
  | Some V =>
      let x := comb_m (v_C V) (key_of s) s in
      if Val.eq x nullval then
        (if orb (Zlength s =? 0) (Zlength (v_sns V) =? 0) then evs = [] /\ f = FDecl
         else scan isnull lvl (v_sns V) s evs f)
      else evs = [] /\ f = FOk x
  end.

(** ** Callee contracts *)

Definition ngx_hash_key_spec :=
 DECLARE _ngx_hash_key
  WITH sh : share, p : val, s : list byte
  PRE [ tptr tuchar, tulong ]
    PROP (readable_share sh)
    PARAMS (p; Vlong (Int64.repr (Zlength s)))
    SEP (str_at sh s p)
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (hash (bytes s))))
    SEP (str_at sh s p).

Definition ngx_http_regex_exec_spec :=
 DECLARE _ngx_http_regex_exec
  WITH gv : globals, r : val, h : list ev, shx : share, x : rxi, shs : share, s : val,
       d : val, b : list byte
  PRE [ tptr treq, tptr tre, tptr tstr ]
    PROP (readable_share shx; readable_share shs; Zlength b <= Int.max_signed)
    PARAMS (r; x_re x; s) GLOBALS (gv)
    SEP (RQ r h; rxi_repg gv shx x; data_at shs tstr (vl (Zlength b), d) s;
         data_at shs (tarray tuchar (Zlength b)) (map Vubyte b) d)
  POST [ tlong ]
    EX rc : Z,
    PROP (rc = NGX_OK \/ rc = NGX_DECLINED \/ rc = NGX_ERROR)
    RETURN (vl rc)
    SEP (RQ r (h ++ [EvRx (x_re x) b rc]); rxi_repg gv shx x; data_at shs tstr (vl (Zlength b), d) s;
         data_at shs (tarray tuchar (Zlength b)) (map Vubyte b) d).

Definition ngx_regex_exec_spec :=
 DECLARE _ngx_regex_exec
  WITH q : val, h : list ev, gv : globals, re : val, rx : val, shs : share, s : val, d : val,
       b : list byte
  PRE [ tptr (Tstruct _ngx_regex_s noattr), tptr tstr, tptr tint, tulong ]
    PROP (readable_share shs; Zlength b < Int64.max_unsigned)
    PARAMS (rx; s; nullval; vl 0)
    SEP (RQ q h; REG gv re rx; data_at shs tstr (vl (Zlength b), d) s;
         data_at shs (tarray tuchar (Zlength b)) (map Vubyte b) d)
  POST [ tlong ]
    EX rc : Z,
    PROP (Int.min_signed <= rc <= Int.max_signed)
    RETURN (vl rc)
    SEP (RQ q (h ++ [EvRxC rx b rc]); REG gv re rx; data_at shs tstr (vl (Zlength b), d) s;
         data_at shs (tarray tuchar (Zlength b)) (map Vubyte b) d).

Definition ngx_log_error_core_ivv_spec :=
 DECLARE _ngx_log_error_core_ivv
  WITH q : val, h : list ev, level : Z, shl : share, lg : val, L : logr, fmt : val, a1 : Z,
       sh2 : share, b2 : list byte, d2 : val, p2 : val,
       sh3 : share, b3 : list byte, d3 : val, p3 : val
  PRE [ tulong, tptr tlog, tint, tptr tschar, tlong, tptr tstr, tptr tstr ]
    PROP (readable_share shl; readable_share sh2; readable_share sh3; 0 <= level <= 8)
    PARAMS (vl level; lg; Vint (Int.repr 0); fmt; vl a1; p2; p3)
    SEP (RQ q h; data_at shl tlog (logv L) lg;
         data_at sh2 tstr (vl (Zlength b2), d2) p2;
         data_at sh2 (tarray tuchar (Zlength b2)) (map Vubyte b2) d2;
         data_at sh3 tstr (vl (Zlength b3), d3) p3;
         data_at sh3 (tarray tuchar (Zlength b3)) (map Vubyte b3) d3)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (RQ q (h ++ [EvLog level]); data_at shl tlog (logv L) lg;
         data_at sh2 tstr (vl (Zlength b2), d2) p2;
         data_at sh2 (tarray tuchar (Zlength b2)) (map Vubyte b2) d2;
         data_at sh3 tstr (vl (Zlength b3), d3) p3;
         data_at sh3 (tarray tuchar (Zlength b3)) (map Vubyte b3) d3).

Definition ngx_log_error_core4_spec :=
 DECLARE _ngx_log_error_core4
  WITH q : val, h : list ev, level : Z, shl : share, lg : val, L : logr, fmt : val
  PRE [ tulong, tptr tlog, tint, tptr tschar ]
    PROP (readable_share shl; 0 <= level <= 8)
    PARAMS (vl level; lg; Vint (Int.repr 0); fmt)
    SEP (RQ q h; data_at shl tlog (logv L) lg)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (RQ q (h ++ [EvLog level]); data_at shl tlog (logv L) lg).

(** ** ngx_http_find_virtual_server: the contract (-ideal)

    pre-names: [vn_rep]/[vn_ok].  pre-host: the bytes as [str_at] ([host->data]
    may be NULL when [host->len] is 0).  With [r] NULL the connection is [crep];
    otherwise the caller's view of [*r] is passed through (only its address
    is compared with NULL).  post-order, post-sni-regex, post-error: [fvs_ok]
    and the stores to [*cscfp] and [hc->ssl_servername_regex]. *)
Definition ngx_http_find_virtual_server_spec :=
 DECLARE _ngx_http_find_virtual_server
  WITH gv : globals, sh : share, shh : share, shc : share, c : val, vn : val, VNo : option vnames,
       host : val, hd : val, s : list byte, r : val, cscfp : val, old : val, h : list ev,
       C : crec, orx : val, shr : share, rv : reptype treq
  PRE [ tptr tconn, tptr tvn, tptr tstr, tptr treq, tptr (tptr tcscf) ]
    PROP (readable_share sh; readable_share shh; writable_share shc; readable_share shr;
          vn_ok VNo;
          Zlength s <= Int.max_signed; log_ok (cr_log C))
    PARAMS (c; vn; host; r; cscfp) GLOBALS (gv)
    SEP (RQ r h; vn_repg gv sh VNo vn;
         data_at shh tstr (vl (Zlength s), hd) host;
         str_at shh s hd;
         data_at shc (tptr tcscf) old cscfp;
         if Val.eq r nullval then crep shc C c orx else data_at shr treq rv r)
  POST [ tlong ]
    EX f : fres, EX evs : list ev,
    PROP (fvs_ok VNo s (if Val.eq r nullval then true else false) (l_lvl (cr_log C)) evs f)
    RETURN (vl (fcode f))
    SEP (RQ r (h ++ evs); vn_repg gv sh VNo vn;
         data_at shh tstr (vl (Zlength s), hd) host;
         str_at shh s hd;
         data_at shc (tptr tcscf) (fsrv f old) cscfp;
         if Val.eq r nullval then crep shc C c (frx f orx) else data_at shr treq rv r).

End Defs.

(** The names over a [REG] that depends on the compiled expression alone
    (the form of the callers' contracts, [-ideal-process-line],
    [-ideal-process-header]): [vn_repg] with [REG gv re rx := R rx]. *)
Definition rxi_rep (R : val -> mpred) (sh : share) (x : rxi) : mpred :=
  rxi_repg (fun _ _ rx => R rx) (fun _ => Vundef) sh x.
Definition vn_rep (R : val -> mpred) (sh : share) (o : option vnames) (vn : val) : mpred :=
  vn_repg (fun _ _ rx => R rx) (fun _ => Vundef) sh o vn.

Lemma vn_rep_g R gv sh o vn : vn_rep R sh o vn = vn_repg (fun _ _ rx => R rx) gv sh o vn.
Proof. reflexivity. Qed.
Lemma rxi_rep_g R gv sh x : rxi_rep R sh x = rxi_repg (fun _ _ rx => R rx) gv sh x.
Proof. reflexivity. Qed.
