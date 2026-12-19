(** * ngx_http_set_virtual_server (nginx-1.31.10): layouts, callee contracts
    and the general contract (-ideal)

    Callees whose contracts are assumed, restated over this unit's layout:
    - [ngx_http_find_virtual_server]: [VsDefs.ngx_http_find_virtual_server_spec]
      (proved in [Verif_find_vs]);
    - [strncmp] ([libc/strncmp-ideal-general]), as rendered in the vault's
      nginx results ([sncmp], [strncmp_general]);
    - [ngx_http_regex_exec] ([nginx/ngx_http_regex_exec-ideal-vserver]):
      [VsDefs.ngx_http_regex_exec_spec];
    - [ngx_log_error_core4]: [VsDefs.ngx_log_error_core4_spec];
    - [ngx_http_close_request], [ngx_http_finalize_request]: the new
      caller-specific ideals [-ideal-set-vserver] below: they take the
      request (the caller's view [reqb] of the request, its connection, the
      connection's log, the [ngx_http_connection_t] and the SNI string) and
      record the call; the caller keeps nothing of it. *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib StrAt ngx_http_vserver VsHash VsHash0 VsDefs.

(** ** strncmp ([libc/strncmp-ideal-general]) *)

Definition tch (sg : signedness) : type := Tint I8 sg noattr.
Definition cval (sg : signedness) (b : byte) : val :=
  match sg with Signed => Vbyte b | Unsigned => Vubyte b end.
Definition ub (b : byte) : Z := Byte.unsigned b.

(** [strncmp]: the sign at the first index below [n] with [l[k] <> r[k]] or
    [l[k] = 0], as unsigned char, and [Eq] when there is none. *)
Fixpoint sncmp (n : nat) (l r : list byte) : Datatypes.comparison :=
  match n with
  | O => Eq
  | S n' =>
      match l, r with
      | a :: l', b :: r' =>
          if Z.eq_dec (ub a) (ub b)
          then (if Byte.eq_dec a Byte.zero then Eq else sncmp n' l' r')
          else Z.compare (ub a) (ub b)
      | _, _ => Eq
      end
  end.

Definition strncmp_spec :=
 DECLARE _strncmp
  WITH sh1 : share, sg1 : signedness, p1 : val, l1 : list byte,
       sh2 : share, sg2 : signedness, p2 : val, l2 : list byte, n : Z
  PRE [ tptr tschar, tptr tschar, tulong ]
    PROP (readable_share sh1; readable_share sh2; 0 <= n <= Int64.max_unsigned;
          n <= Zlength l1 \/ In Byte.zero l1; n <= Zlength l2 \/ In Byte.zero l2)
    PARAMS (p1; p2; Vlong (Int64.repr n))
    SEP (data_at sh1 (tarray (tch sg1) (Zlength l1)) (map (cval sg1) l1) p1;
         data_at sh2 (tarray (tch sg2) (Zlength l2)) (map (cval sg2) l2) p2)
  POST [ tint ]
    EX r : int,
    PROP (Z.compare (Int.signed r) 0 = sncmp (Z.to_nat n) l1 l2)
    RETURN (Vint r)
    SEP (data_at sh1 (tarray (tch sg1) (Zlength l1)) (map (cval sg1) l1) p1;
         data_at sh2 (tarray (tch sg2) (Zlength l2)) (map (cval sg2) l2) p2).

(** ** The configuration *)

(** A server: its [ngx_http_core_srv_conf_t] at [sv_a] ({ctx}), the
    [ngx_http_conf_ctx_t] at [sv_ctx] ({srv_conf, loc_conf}), the two arrays,
    its [ngx_http_ssl_srv_conf_t] ({verify}) at [srv_conf[ssl]] and its
    [ngx_http_core_loc_conf_t] ({error_log}) at [loc_conf[core]]. *)
Record srec := SR { sv_a : val; sv_ctx : val; sv_sc : val; sv_lc : val;
                    sv_scl : list val; sv_lcl : list val; sv_verify : Z; sv_log : val }.
#[export] Instance Inhabitant_srec : Inhabitant srec := SR nullval nullval nullval nullval [] [] 0 nullval.

Definition srv_rep (sh : share) (si ci : Z) (Sv : srec) : mpred :=
  (data_at sh tcscf (sv_ctx Sv) (sv_a Sv) *
   data_at sh tctx (sv_sc Sv, sv_lc Sv) (sv_ctx Sv) *
   data_at sh (tarray (tptr tvoid) (Zlength (sv_scl Sv))) (sv_scl Sv) (sv_sc Sv) *
   data_at sh (tarray (tptr tvoid) (Zlength (sv_lcl Sv))) (sv_lcl Sv) (sv_lc Sv) *
   data_at sh tsscf (vl (sv_verify Sv)) (Znth si (sv_scl Sv)) *
   data_at sh tclcf (sv_log Sv) (Znth ci (sv_lcl Sv)))%logic.

(** The error logs ([ngx_log_t]) the servers' [error_log] point to; several
    servers may share one. *)
#[export] Instance Inhabitant_logr : Inhabitant logr := LogR 0 nullval nullval nullval nullval.
Definition log_rep (sh : share) (x : val * logr) : mpred := data_at sh tlog (logv (snd x)) (fst x).

(** pre-logs: the pointer fields of an error log are pointers or NULL. *)
Definition logr_ok (E : logr) : Prop :=
  log_ok E /\ is_pointer_or_null (l_file E) /\ is_pointer_or_null (l_writer E) /\
  is_pointer_or_null (l_wdata E) /\ is_pointer_or_null (l_next E).

(** pre-servers: each server's indices are in its arrays, its [verify] is an
    [ngx_uint_t] and its [error_log] is one of the logs. *)
Definition srv_ok (si ci : Z) (lgs : list (val * logr)) (Sv : srec) : Prop :=
  0 <= si < Zlength (sv_scl Sv) /\ 0 <= ci < Zlength (sv_lcl Sv) /\
  0 <= sv_verify Sv <= Int64.max_unsigned /\ In (sv_log Sv) (map fst lgs).

(** pre-names: every server the lookup can return, and the default server,
    is one of [srvs]. *)
Definition cands_ok (o : option vnames) (ds : val) (srvs : list srec) : Prop :=
  In ds (map sv_a srvs) /\
  match o with
  | None => True
  | Some V => Forall (fun p => p = nullval \/ In p (map sv_a srvs)) (comb_vals (v_C V)) /\
              Forall (fun p => In p (map sv_a srvs)) (map n_srv (v_sns V))
  end.

(** pre-sni-regex: [hc->ssl_servername_regex] is NULL or the expression of
    one of the regex names (as [ngx_http_ssl_servername] sets it through
    [ngx_http_find_virtual_server(c, ..., NULL, ...)]). *)
Definition orx_ok (o : option vnames) (orx : val) : Prop :=
  orx = nullval \/
  exists V i, o = Some V /\ 0 <= i < Zlength (v_sns V) /\ orx = x_re (n_rx (Znth i (v_sns V))).

(** ** The request *)

(** The caller's view of the request: [r] ({connection, srv_conf, loc_conf,
    http_connection}), the connection ({data, log}), the connection's log,
    the [ngx_http_connection_t] ({addr_conf, ssl_servername,
    ssl_servername_regex}) and the SNI string. *)
Record rview := RV { rv_c : val; rv_sc : val; rv_lc : val; rv_hc : val;
                     rv_cd : val; rv_clog : val; rv_L : logr;
                     rv_ac : val; rv_snp : val; rv_orx : val; rv_sni : option (list byte * val) }.

Definition sni_rep (sh : share) (p : val) (o : option (list byte * val)) : mpred :=
  match o with
  | None => !! (p = nullval) && emp
  | Some (b, d) => (data_at sh tstr (vl (Zlength b), d) p *
                    data_at sh (tarray tuchar (Zlength b)) (map Vubyte b) d)%logic
  end.

Definition reqb (shw shq : share) (r : val) (V : rview) : mpred :=
  (data_at shw treq (rv_c V, (rv_sc V, (rv_lc V, rv_hc V))) r *
   data_at shw tconn (rv_cd V, rv_clog V) (rv_c V) *
   data_at shw tlog (logv (rv_L V)) (rv_clog V) *
   data_at shq thc (rv_ac V, (rv_snp V, rv_orx V)) (rv_hc V) *
   sni_rep shq (rv_snp V) (rv_sni V))%logic.

(** pre-host for the SNI: a validated host has no NUL. *)
Definition sni_ok (o : option (list byte * val)) : Prop :=
  match o with None => True | Some (b, _) => Zlength b <= Int.max_signed /\ ~ In Byte.zero b end.

(** pre-host, when [host->data] is NULL: the SNI name is not empty, so
    that [ngx_strncmp(hc->ssl_servername->data, host->data, host->len)] is
    not reached with a NULL argument (the lengths differ). *)
Definition sni_ne (o : option (list byte * val)) : Prop :=
  match o with None => True | Some (b, _) => b <> [] end.

(** [ngx_set_connection_log(c, l)]: file, next, writer and wdata from [l];
    the level from [l] unless [c->log] has NGX_LOG_DEBUG_CONNECTION
    (0x80000000) set. *)
Definition setlog (L E : logr) : logr :=
  LogR (if Int64.eq (Int64.and (Int64.repr (l_lvl L)) (Int64.repr 2147483648)) Int64.zero
        then l_lvl E else l_lvl L)
       (l_file E) (l_writer E) (l_wdata E) (l_next E).

(** The server's configuration installed in the request. *)
Definition install (V : rview) (Sv : srec) (E : logr) : rview :=
  RV (rv_c V) (sv_sc Sv) (sv_lc Sv) (rv_hc V) (rv_cd V) (rv_clog V) (setlog (rv_L V) E)
     (rv_ac V) (rv_snp V) (rv_orx V) (rv_sni V).

(** ** The outcome *)

Inductive sres :=
| RSame                   (* SNI equal to the host: the handshake's server *)
| RNone                   (* no SNI and no match: unchanged *)
| RSet (Sv : srec) (E : logr)  (* the server [Sv] installed, its error log [E] *)
| RClose                  (* ngx_http_close_request(r, 500) *)
| RFin.                   (* ngx_http_finalize_request(r, 421) *)

Definition scode (x : sres) : Z :=
  match x with RClose | RFin => NGX_ERROR | _ => NGX_OK end.

(** After the lookup ([ngx_http_find_virtual_server(r->connection,
    hc->addr_conf->virtual_names, host, r, &cscf)]). *)
Definition after_find (sni : bool) (o : option vnames) (s : list byte) (lvl : Z) (ds : val)
    (srvs : list srec) (lgs : list (val * logr)) (evs : list ev) (x : sres) : Prop :=
  exists evs1 f, fvs_ok o s false lvl evs1 f /\
  ((f = FErr /\ evs = evs1 ++ [EvClose 500] /\ x = RClose) \/
   (f <> FErr /\
    if sni then
      exists Sv, In Sv srvs /\ sv_a Sv = (match f with FDecl => ds | _ => fsrv f Vundef end) /\
      (if sv_verify Sv =? 0 then exists E, In (sv_log Sv, E) lgs /\ evs = evs1 /\ x = RSet Sv E
       else evs = evs1 ++ logev lvl 7 ++ [EvFinalize 421] /\ x = RFin)
    else
      (f = FDecl /\ evs = evs1 /\ x = RNone) \/
      (exists Sv E, f <> FDecl /\ In Sv srvs /\ sv_a Sv = fsrv f Vundef /\ In (sv_log Sv, E) lgs /\
                   evs = evs1 /\ x = RSet Sv E))).

(** post-sni-same, post-select, post-sni-verify, post-log, post-error. *)
Definition svs_ok (o : option vnames) (s : list byte) (V : rview) (ds : val) (srvs : list srec)
    (lgs : list (val * logr)) (evs : list ev) (x : sres) : Prop :=
  match rv_sni V with
  | Some (b, _) =>
      if list_eq_dec Byte.eq_dec b s then
        (if Val.eq (rv_orx V) nullval then evs = [] /\ x = RSame
         else exists rc, (rc = NGX_OK \/ rc = NGX_DECLINED \/ rc = NGX_ERROR) /\
              ((rc = NGX_OK /\ evs = [EvRx (rv_orx V) b rc] /\ x = RSame) \/
               (rc <> NGX_OK /\ evs = [EvRx (rv_orx V) b rc; EvClose 500] /\ x = RClose)))
      else after_find true o s (l_lvl (rv_L V)) ds srvs lgs evs x
  | None => after_find false o s (l_lvl (rv_L V)) ds srvs lgs evs x
  end.

Definition post_req (shw shq : share) (r : val) (V : rview) (x : sres) : mpred :=
  match x with
  | RClose | RFin => emp
  | RSame | RNone => reqb shw shq r V
  | RSet Sv E => reqb shw shq r (install V Sv E)
  end.

Section SetDefs.
Variable RQ : val -> list ev -> mpred.
Variable REG : globals -> val -> val -> mpred.

Definition ngx_http_close_request_spec :=
 DECLARE _ngx_http_close_request
  WITH r : val, h : list ev, rc : Z, shw : share, shq : share, V : rview
  PRE [ tptr treq, tlong ]
    PROP (writable_share shw; readable_share shq)
    PARAMS (r; vl rc)
    SEP (RQ r h; reqb shw shq r V)
  POST [ tvoid ]
    PROP () RETURN () SEP (RQ r (h ++ [EvClose rc])).

Definition ngx_http_finalize_request_spec :=
 DECLARE _ngx_http_finalize_request
  WITH r : val, h : list ev, rc : Z, shw : share, shq : share, V : rview
  PRE [ tptr treq, tlong ]
    PROP (writable_share shw; readable_share shq)
    PARAMS (r; vl rc)
    SEP (RQ r h; reqb shw shq r V)
  POST [ tvoid ]
    PROP () RETURN () SEP (RQ r (h ++ [EvFinalize rc])).

(** ** ngx_http_set_virtual_server: the contract (-ideal) *)
Definition ngx_http_set_virtual_server_spec :=
 DECLARE _ngx_http_set_virtual_server
  WITH gv : globals, sh : share, shw : share, shq : share, shh : share,
       r : val, V : rview, ds : val, vn : val, VNo : option vnames,
       srvs : list srec, lgs : list (val * logr), si : Z, ci : Z,
       host : val, hd : val, s : list byte, h : list ev
  PRE [ tptr treq, tptr tstr ]
    PROP (readable_share sh; writable_share shw; readable_share shq; readable_share shh;
          vn_ok VNo; cands_ok VNo ds srvs; orx_ok VNo (rv_orx V);
          Forall (srv_ok si ci lgs) srvs; Forall (fun x => logr_ok (snd x)) lgs;
          Zlength s <= Int.max_signed; ~ In Byte.zero s; hd = nullval -> sni_ne (rv_sni V);
          sni_ok (rv_sni V); log_ok (rv_L V))
    PARAMS (r; host) GLOBALS (gv)
    SEP (RQ r h; reqb shw shq r V;
         data_at sh tac (ds, vn) (rv_ac V); vn_repg REG gv sh VNo vn;
         iter_sepcon (srv_rep sh si ci) srvs; iter_sepcon (log_rep sh) lgs;
         data_at sh tmod (vl si) (gv _ngx_http_ssl_module);
         data_at sh tmod (vl ci) (gv _ngx_http_core_module);
         data_at shh tstr (vl (Zlength s), hd) host;
         str_at shh s hd)
  POST [ tlong ]
    EX x : sres, EX evs : list ev,
    PROP (svs_ok VNo s V ds srvs lgs evs x)
    RETURN (vl (scode x))
    SEP (RQ r (h ++ evs); post_req shw shq r V x;
         data_at sh tac (ds, vn) (rv_ac V); vn_repg REG gv sh VNo vn;
         iter_sepcon (srv_rep sh si ci) srvs; iter_sepcon (log_rep sh) lgs;
         data_at sh tmod (vl si) (gv _ngx_http_ssl_module);
         data_at sh tmod (vl ci) (gv _ngx_http_core_module);
         data_at shh tstr (vl (Zlength s), hd) host;
         str_at shh s hd).

End SetDefs.
