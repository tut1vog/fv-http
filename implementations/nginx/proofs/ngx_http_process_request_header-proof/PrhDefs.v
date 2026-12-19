(** * ngx_http_process_request_header (nginx-1.31.10): callee contracts and
    the contract

    Callees:
    - [ngx_http_set_virtual_server]: [ngx_http_set_virtual_server_site_spec]
      below, the ideal of this call site
      ([nginx/ngx_http_set_virtual_server-ideal-process-header]), derived from
      the general, proved contract in [Verif_prh_site];
    - [ngx_http_finalize_request]: [VsSetDefs.ngx_http_finalize_request_spec]
      ([nginx/ngx_http_finalize_request-ideal-set-vserver]): it takes the
      request as ngx_http_set_virtual_server's copy views it and records the
      call;
    - [ngx_atoof], [ngx_atotm], [ngx_strncasecmp]: as before (their
      [-ideal-process-header] ideals);
    - [ngx_log_error0], [ngx_log_error_v] (the fixed-arity stand-ins of the
      variadic ngx_log_error_core): [nginx/ngx_log_error_core-ideal-any-level]
      (no argument; one ngx_str_t), generic in what the logger owns ([LG]). *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib VsDefs VsSetDefs PrhVsConf.
From NginxFV Require Import SpecPrhHeader LogFmt.
From NginxFV Require Import ngx_http_process_request_header PrhVsLayout.

Notation vl z := (Vlong (Int64.repr z)).
Notation vi z := (Vint (Int.repr z)).

Notation headers_in_val p_host p_cl p_te p_ka srv_len p_srv cl_n ka_n conn_type chunked :=
  (p_host, (p_cl, (p_te, (p_ka, ((vl srv_len, p_srv),
    (vl cl_n, (vl ka_n, (vi conn_type, vi chunked)))))))) (only parsing).

(** ** The header lines *)

Definition opt_header_rep (sh : share) (p : val) (oh : option (list byte)) : mpred :=
  match oh with
  | None => !!(p = nullval) && emp
  | Some bs =>
      EX (h : val) (k : val * val) (vdata : val) (lck : val) (nxt : val),
        !!(isptr p /\ Zlength bs <= Int64.max_unsigned) &&
        data_at sh ttable (h, (k, ((vl (Zlength bs), vdata), (lck, nxt)))) p *
        data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) vdata
  end.

Definition opt_host_rep (p : val) (has_host : bool) : mpred :=
  if has_host then !!(isptr p) && valid_pointer p
  else !!(p = nullval) && emp.

(** The log formats of the unit: the string literals of
    [c/ngx_http_process_request_header.c] (clightgen's [___stringlit_k])
    that the code passes to ngx_log_error, read only (src/http/ngx_http_request.c,
    1.31.10):
    - [s_no_host] ([___stringlit_1], :2037): ["client sent HTTP/1.1 request without \"Host\" header"];
    - [s_bad_cl] ([___stringlit_2], :2049): ["client sent invalid \"Content-Length\" header"];
    - [s_te_10] ([___stringlit_3], :2058-2059): ["client sent HTTP/1.0 request with \"Transfer-Encoding\" header"];
    - [s_te_unknown] ([___stringlit_5], :2081): ["client sent unknown \"Transfer-Encoding\": \"%V\""];
    - [s_cl_te] ([___stringlit_6], :2070-2072): ["client sent \"Content-Length\" and \"Transfer-Encoding\" headers at the same time"];
    - [s_connect] ([___stringlit_7], :2101): ["client sent CONNECT method"];
    - [s_connect_body] ([___stringlit_8], :2108): ["client sent CONNECT request with body"];
    - [s_trace] ([___stringlit_9], :2116): ["client sent TRACE method"]. *)
Definition lit (gv : globals) (i : ident) (s : list byte) : mpred :=
  data_at Ers (tarray tschar (Zlength (s ++ [Byte.zero]))) (map Vbyte (s ++ [Byte.zero])) (gv i).

Definition s_no_host := map Byte.repr [99; 108; 105; 101; 110; 116; 32; 115; 101; 110; 116; 32; 72;
  84; 84; 80; 47; 49; 46; 49; 32; 114; 101; 113; 117; 101; 115; 116; 32; 119; 105; 116; 104; 111;
  117; 116; 32; 34; 72; 111; 115; 116; 34; 32; 104; 101; 97; 100; 101; 114].
Definition s_bad_cl := map Byte.repr [99; 108; 105; 101; 110; 116; 32; 115; 101; 110; 116; 32; 105;
  110; 118; 97; 108; 105; 100; 32; 34; 67; 111; 110; 116; 101; 110; 116; 45; 76; 101; 110; 103;
  116; 104; 34; 32; 104; 101; 97; 100; 101; 114].
Definition s_te_10 := map Byte.repr [99; 108; 105; 101; 110; 116; 32; 115; 101; 110; 116; 32; 72;
  84; 84; 80; 47; 49; 46; 48; 32; 114; 101; 113; 117; 101; 115; 116; 32; 119; 105; 116; 104; 32;
  34; 84; 114; 97; 110; 115; 102; 101; 114; 45; 69; 110; 99; 111; 100; 105; 110; 103; 34; 32; 104;
  101; 97; 100; 101; 114].
Definition s_te_unknown := map Byte.repr [99; 108; 105; 101; 110; 116; 32; 115; 101; 110; 116; 32;
  117; 110; 107; 110; 111; 119; 110; 32; 34; 84; 114; 97; 110; 115; 102; 101; 114; 45; 69; 110; 99;
  111; 100; 105; 110; 103; 34; 58; 32; 34; 37; 86; 34].
Definition s_cl_te := map Byte.repr [99; 108; 105; 101; 110; 116; 32; 115; 101; 110; 116; 32; 34;
  67; 111; 110; 116; 101; 110; 116; 45; 76; 101; 110; 103; 116; 104; 34; 32; 97; 110; 100; 32; 34;
  84; 114; 97; 110; 115; 102; 101; 114; 45; 69; 110; 99; 111; 100; 105; 110; 103; 34; 32; 104; 101;
  97; 100; 101; 114; 115; 32; 97; 116; 32; 116; 104; 101; 32; 115; 97; 109; 101; 32; 116; 105; 109;
  101].
Definition s_connect := map Byte.repr [99; 108; 105; 101; 110; 116; 32; 115; 101; 110; 116; 32; 67;
  79; 78; 78; 69; 67; 84; 32; 109; 101; 116; 104; 111; 100].
Definition s_connect_body := map Byte.repr [99; 108; 105; 101; 110; 116; 32; 115; 101; 110; 116;
  32; 67; 79; 78; 78; 69; 67; 84; 32; 114; 101; 113; 117; 101; 115; 116; 32; 119; 105; 116; 104;
  32; 98; 111; 100; 121].
Definition s_trace := map Byte.repr [99; 108; 105; 101; 110; 116; 32; 115; 101; 110; 116; 32; 84;
  82; 65; 67; 69; 32; 109; 101; 116; 104; 111; 100].

Lemma lit_cstring gv i s : ~ In Byte.zero s -> lit gv i s = cstring Ers s (gv i).
Proof.
  intro N. unfold lit, cstring. rewrite Zlength_app, Zlength_cons, Zlength_nil.
  apply pred_ext; entailer!.
Qed.

Lemma s_no_host_nz : ~ In Byte.zero s_no_host.
Proof. unfold s_no_host; simpl. intuition discriminate. Qed.
Lemma s_bad_cl_nz : ~ In Byte.zero s_bad_cl.
Proof. unfold s_bad_cl; simpl. intuition discriminate. Qed.
Lemma s_te_10_nz : ~ In Byte.zero s_te_10.
Proof. unfold s_te_10; simpl. intuition discriminate. Qed.
Lemma s_te_unknown_nz : ~ In Byte.zero s_te_unknown.
Proof. unfold s_te_unknown; simpl. intuition discriminate. Qed.
Lemma s_cl_te_nz : ~ In Byte.zero s_cl_te.
Proof. unfold s_cl_te; simpl. intuition discriminate. Qed.
Lemma s_connect_nz : ~ In Byte.zero s_connect.
Proof. unfold s_connect; simpl. intuition discriminate. Qed.
Lemma s_connect_body_nz : ~ In Byte.zero s_connect_body.
Proof. unfold s_connect_body; simpl. intuition discriminate. Qed.
Lemma s_trace_nz : ~ In Byte.zero s_trace.
Proof. unfold s_trace; simpl. intuition discriminate. Qed.
Lemma s_no_host_convs : fmt_convs s_no_host = Some [].
Proof. reflexivity. Qed.
Lemma s_bad_cl_convs : fmt_convs s_bad_cl = Some [].
Proof. reflexivity. Qed.
Lemma s_te_10_convs : fmt_convs s_te_10 = Some [].
Proof. reflexivity. Qed.
Lemma s_te_unknown_convs : fmt_convs s_te_unknown = Some [CV].
Proof. reflexivity. Qed.
Lemma s_cl_te_convs : fmt_convs s_cl_te = Some [].
Proof. reflexivity. Qed.
Lemma s_connect_convs : fmt_convs s_connect = Some [].
Proof. reflexivity. Qed.
Lemma s_connect_body_convs : fmt_convs s_connect_body = Some [].
Proof. reflexivity. Qed.
Lemma s_trace_convs : fmt_convs s_trace = Some [].
Proof. reflexivity. Qed.

Definition log_strings_ok (gv : globals) : Prop :=
  isptr (gv ___stringlit_1) /\ isptr (gv ___stringlit_2) /\
  isptr (gv ___stringlit_3) /\ isptr (gv ___stringlit_5) /\
  isptr (gv ___stringlit_6) /\ isptr (gv ___stringlit_7) /\
  isptr (gv ___stringlit_8) /\ isptr (gv ___stringlit_9).

Definition prh_in_valid (x : prh_in) : Prop :=
  0 <= in_server_len x <= Int64.max_unsigned /\
  0 <= in_http_version x <= Int64.max_unsigned /\
  Int64.min_signed <= in_content_length_n x <= Int64.max_signed /\
  0 <= in_chunked x <= Int.max_unsigned /\
  0 <= in_connection_type x <= Int.max_unsigned /\
  Int64.min_signed <= in_keep_alive_n x <= Int64.max_signed /\
  0 <= in_method x <= Int64.max_unsigned.

(** ** The outcome of ngx_http_set_virtual_server in the model *)

(** The view of the request after the call. *)
Definition final_view (V : rview) (xs : sres) : rview :=
  match xs with RSet Sv E => install V Sv E | _ => V end.

(** The model's input with the call's outcome and the allow_connect of the
    server whose srv_conf the request holds after it: [acs] maps a server's
    srv_conf array to its core srv conf's allow_connect. *)
Definition with_vs (x : prh_in) (ok : bool) (ac : Z) : prh_in :=
  mkPrhIn (in_server_len x) ok (in_has_host x) (in_http_version x) (in_content_length x)
    (in_content_length_n x) (in_transfer_encoding x) (in_chunked x) (in_connection_type x)
    (in_keep_alive x) (in_keep_alive_n x) (in_method x) ac.

Definition prh_x (x : prh_in) (V : rview) (xs : sres) (acs : val -> Z) : prh_in :=
  with_vs x (Z.eqb (scode xs) VsDefs.NGX_OK) (acs (rv_sc (final_view V xs))).

(** The call's own record [evs] in place of the model's marker, and each
    finalization. *)
Definition prh_events (evs : list ev) (l : list prh_event) : list ev :=
  flat_map (fun e => match e with
                     | EvSetVirtualServer _ => evs
                     | SpecPrhHeader.EvFinalize s => [VsDefs.EvFinalize s]
                     end) l.

(** The call (made only when server.len is 0, with that empty string). *)
Definition vs_site (x : prh_in) (VNo : option vnames) (V : rview) (ds : val) (srvs : list srec)
    (lgs : list (val * logr)) (evs : list ev) (xs : sres) : Prop :=
  if in_server_len x =? 0 then svs_ok VNo [] V ds srvs lgs evs xs
  else xs = RSame /\ evs = [].

(** pre-core-conf: each server's srv_conf[ngx_http_core_module.ctx_index] is
    its own core srv conf, whose allow_connect is [acs] of its srv_conf. *)
Definition core_ok (ci : Z) (acs : val -> Z) (Sv : srec) : Prop :=
  0 <= ci < Zlength (sv_scl Sv) /\ Znth ci (sv_scl Sv) = sv_a Sv /\
  0 <= acs (sv_sc Sv) <= Int.max_unsigned.

Definition ac_rep (sh : share) (acs : val -> Z) (Sv : srec) : mpred :=
  field_at sh tcscf (DOT _allow_connect) (vi (acs (sv_sc Sv))) (sv_a Sv).

Section PrhDefs.
Variable RQ : val -> list ev -> mpred.
Variable REG : val -> mpred.
Variable LG : val -> mpred.

(** ** Callee contracts *)

(** [nginx/ngx_http_set_virtual_server-ideal-process-header]: the call
    [ngx_http_set_virtual_server(r, &r->headers_in.server)] with
    [r->headers_in.server.len == 0]. *)
Definition ngx_http_set_virtual_server_site_spec :=
 DECLARE _ngx_http_set_virtual_server
  WITH gv : globals, sh : share, shw : share, shq : share,
       r : val, V : rview, ds : val, vn : val, VNo : option vnames,
       srvs : list srec, lgs : list (val * logr), si : Z, ci : Z,
       hl : val * (val * (val * val)), hd : val, hr : val * (val * (val * val)), h : list ev
  PRE [ tptr treq, tptr tstr ]
    PROP (readable_share sh; writable_share shw; readable_share shq;
          vn_ok VNo; cands_ok VNo ds srvs; orx_ok VNo (rv_orx V);
          Forall (srv_ok si ci lgs) srvs; Forall (fun x => logr_ok (snd x)) lgs;
          sni_ok (rv_sni V); log_ok (rv_L V);
          is_pointer_or_null hd; hd = nullval -> sni_ne (rv_sni V))
    PARAMS (r; field_address treq (DOT _headers_in DOT _server) r) GLOBALS (gv)
    SEP (RQ r h; reqb shw shq r V;
         field_at shw treq (DOT _headers_in) (fst hl, (fst (snd hl), (fst (snd (snd hl)),
           (snd (snd (snd hl)), ((vl 0, hd), hr))))) r;
         vconf REG gv sh (rv_ac V) ds vn VNo srvs lgs si ci)
  POST [ tlong ]
    EX x : sres, EX evs : list ev,
    PROP (svs_ok VNo [] V ds srvs lgs evs x)
    RETURN (vl (scode x))
    SEP (RQ r (h ++ evs); post_req shw shq r V x;
         field_at shw treq (DOT _headers_in) (fst hl, (fst (snd hl), (fst (snd (snd hl)),
           (snd (snd (snd hl)), ((vl 0, hd), hr))))) r;
         vconf REG gv sh (rv_ac V) ds vn VNo srvs lgs si ci).

Definition ngx_atoof_spec : ident * funspec :=
  DECLARE _ngx_atoof
  WITH sh : share, p : val, bs : list byte
  PRE [ tptr tuchar, tulong ]
    PROP (readable_share sh; Zlength bs <= Int64.max_unsigned)
    PARAMS (p; vl (Zlength bs))
    SEP (data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) p)
  POST [ tlong ]
    PROP ()
    RETURN (vl (spec_atoof bs))
    SEP (data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) p).

Definition ngx_atotm_spec : ident * funspec :=
  DECLARE _ngx_atotm
  WITH sh : share, p : val, bs : list byte
  PRE [ tptr tuchar, tulong ]
    PROP (readable_share sh; Zlength bs <= Int64.max_unsigned)
    PARAMS (p; vl (Zlength bs))
    SEP (data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) p)
  POST [ tlong ]
    PROP ()
    RETURN (vl (spec_atotm bs))
    SEP (data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) p).

Definition ngx_strncasecmp_spec : ident * funspec :=
  DECLARE _ngx_strncasecmp
  WITH sh1 : share, sh2 : share, s1 : val, s2 : val, bs1 : list byte
  PRE [ tptr tuchar, tptr tuchar, tulong ]
    PROP (readable_share sh1; readable_share sh2; Zlength bs1 = 7)
    PARAMS (s1; s2; vl 7)
    SEP (data_at sh1 (tarray tuchar 7) (map Vubyte bs1) s1;
         data_at sh2 (tarray tschar 8) (map Vbyte (chunked_bytes ++ [Byte.zero])) s2)
  POST [ tlong ]
    EX res : Z,
    PROP (Int64.min_signed <= res <= Int64.max_signed;
          res = 0 <-> bytes_ci_eq bs1 chunked_bytes = true)
    RETURN (vl res)
    SEP (data_at sh1 (tarray tuchar 7) (map Vubyte bs1) s1;
         data_at sh2 (tarray tschar 8) (map Vbyte (chunked_bytes ++ [Byte.zero])) s2).

(** [ngx_log_error0], [ngx_log_error_v]: nginx/ngx_log_error_core-ideal-any-level
    (pre-core0; pre-core1s, one ngx_str_t; post-unchanged) with [log_res := LG].
    The format [fmt] is a readable C string [s] whose conversions
    ([LogFmt.fmt_convs]) are none, or one "%V"; it is read only. *)
Definition ngx_log_error0_spec : ident * funspec :=
  DECLARE _ngx_log_error0
  WITH lvl : Z, log : val, err : Z, fmt : val, shf : share, s : list byte
  PRE [ tulong, tptr tlog, tint, tptr tschar ]
    PROP (0 <= lvl <= 8; Int.min_signed <= err <= Int.max_signed; readable_share shf;
          fmt_convs s = Some [])
    PARAMS (Vlong (Int64.repr lvl); log; Vint (Int.repr err); fmt)
    SEP (LG log; cstring shf s fmt)
  POST [ tvoid ]
    PROP () RETURN () SEP (LG log; cstring shf s fmt).

Definition ngx_log_error_v_spec : ident * funspec :=
  DECLARE _ngx_log_error_v
  WITH lvl : Z, log : val, err : Z, fmt : val, shf : share, s : list byte,
       sh : share, b : list byte, d : val, arg : val
  PRE [ tulong, tptr tlog, tint, tptr tschar, tptr tstr ]
    PROP (0 <= lvl <= 8; Int.min_signed <= err <= Int.max_signed; readable_share shf;
          fmt_convs s = Some [CV]; readable_share sh)
    PARAMS (Vlong (Int64.repr lvl); log; Vint (Int.repr err); fmt; arg)
    SEP (LG log; cstring shf s fmt; data_at sh tstr (vl (Zlength b), d) arg;
         data_at sh (tarray tuchar (Zlength b)) (map Vubyte b) d)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (LG log; cstring shf s fmt; data_at sh tstr (vl (Zlength b), d) arg;
         data_at sh (tarray tuchar (Zlength b)) (map Vubyte b) d).

(** ** The contract of ngx_http_process_request_header *)

Definition ngx_http_process_request_header_spec : ident * funspec :=
  DECLARE _ngx_http_process_request_header
  WITH gv : globals, sh : share, shw : share, shq : share, sh_ro : share,
       r : val, V : rview, ds : val, vn : val, VNo : option vnames,
       srvs : list srec, lgs : list (val * logr), si : Z, ci : Z, acs : val -> Z,
       p_host : val, p_cl : val, p_te : val, p_ka : val, p_srv : val,
       x : prh_in, h : list ev
  PRE [ tptr treq ]
    PROP (readable_share sh; writable_share shw; readable_share shq; readable_share sh_ro;
          prh_in_valid x;
          vn_ok VNo; cands_ok VNo ds srvs; orx_ok VNo (rv_orx V);
          Forall (srv_ok si ci lgs) srvs; Forall (fun x => logr_ok (snd x)) lgs;
          sni_ok (rv_sni V); log_ok (rv_L V);
          Forall (core_ok ci acs) srvs; In (rv_sc V) (map sv_sc srvs);
          in_server_len x = 0 ->
            is_pointer_or_null p_srv /\ (p_srv = nullval -> sni_ne (rv_sni V));
          log_strings_ok gv)
    PARAMS (r) GLOBALS (gv)
    SEP (RQ r h; LG (rv_clog V); reqb shw shq r V;
         field_at shw treq (DOT _headers_in)
           (headers_in_val p_host p_cl p_te p_ka (in_server_len x) p_srv
              (in_content_length_n x) (in_keep_alive_n x)
              (in_connection_type x) (in_chunked x)) r;
         field_at shw treq (DOT _method) (vl (in_method x)) r;
         field_at shw treq (DOT _http_version) (vl (in_http_version x)) r;
         vconf REG gv sh (rv_ac V) ds vn VNo srvs lgs si ci;
         iter_sepcon (ac_rep sh acs) srvs;
         opt_host_rep p_host (in_has_host x); opt_header_rep sh_ro p_cl (in_content_length x);
         opt_header_rep sh_ro p_te (in_transfer_encoding x);
         opt_header_rep sh_ro p_ka (in_keep_alive x);
         data_at sh_ro (tarray tschar 8)
           (map Vbyte (chunked_bytes ++ [Byte.zero])) (gv ___stringlit_4);
         lit gv ___stringlit_1 s_no_host; lit gv ___stringlit_2 s_bad_cl;
         lit gv ___stringlit_3 s_te_10; lit gv ___stringlit_5 s_te_unknown;
         lit gv ___stringlit_6 s_cl_te; lit gv ___stringlit_7 s_connect;
         lit gv ___stringlit_8 s_connect_body; lit gv ___stringlit_9 s_trace)
  POST [ tlong ]
    EX xs : sres, EX evs : list ev,
    PROP (vs_site x VNo V ds srvs lgs evs xs)
    RETURN (vl (out_ret (spec_process_request_header (prh_x x V xs acs))))
    SEP (RQ r (h ++ prh_events evs (out_events (spec_process_request_header (prh_x x V xs acs))));
         LG (rv_clog V);
         if Z.eqb (out_ret (spec_process_request_header (prh_x x V xs acs))) SpecPrhHeader.NGX_OK
         then reqb shw shq r (final_view V xs) else emp;
         field_at shw treq (DOT _headers_in)
           (headers_in_val p_host p_cl p_te p_ka (in_server_len x) p_srv
              (out_content_length_n (spec_process_request_header (prh_x x V xs acs)))
              (out_keep_alive_n (spec_process_request_header (prh_x x V xs acs)))
              (in_connection_type x)
              (out_chunked (spec_process_request_header (prh_x x V xs acs)))) r;
         field_at shw treq (DOT _method) (vl (in_method x)) r;
         field_at shw treq (DOT _http_version) (vl (in_http_version x)) r;
         vconf REG gv sh (rv_ac V) ds vn VNo srvs lgs si ci;
         iter_sepcon (ac_rep sh acs) srvs;
         opt_host_rep p_host (in_has_host x); opt_header_rep sh_ro p_cl (in_content_length x);
         opt_header_rep sh_ro p_te (in_transfer_encoding x);
         opt_header_rep sh_ro p_ka (in_keep_alive x);
         data_at sh_ro (tarray tschar 8)
           (map Vbyte (chunked_bytes ++ [Byte.zero])) (gv ___stringlit_4);
         lit gv ___stringlit_1 s_no_host; lit gv ___stringlit_2 s_bad_cl;
         lit gv ___stringlit_3 s_te_10; lit gv ___stringlit_5 s_te_unknown;
         lit gv ___stringlit_6 s_cl_te; lit gv ___stringlit_7 s_connect;
         lit gv ___stringlit_8 s_connect_body; lit gv ___stringlit_9 s_trace).

Definition Gprog : funspecs := [
  ngx_http_set_virtual_server_site_spec;
  VsSetDefs.ngx_http_finalize_request_spec RQ;
  ngx_atoof_spec;
  ngx_atotm_spec;
  ngx_strncasecmp_spec;
  ngx_log_error0_spec;
  ngx_log_error_v_spec;
  ngx_http_process_request_header_spec
].

End PrhDefs.
