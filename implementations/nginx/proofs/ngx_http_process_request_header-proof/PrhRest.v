(** * ngx_http_process_request_header: the statements after the call to
    ngx_http_set_virtual_server, their pre and post *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib VsDefs VsSetDefs PrhVsConf.
From NginxFV Require VsHash.
From NginxFV Require Import SpecPrhHeader.
From NginxFV Require Import ngx_http_process_request_header PrhVsLayout PrhDefs PrhLemmas.

(** From [if (r->headers_in.host == NULL && ...)] to the end. *)
Definition prh_rest : statement :=
  ltac:(let b := eval cbv delta [f_ngx_http_process_request_header fn_body] beta iota zeta
          in (fn_body f_ngx_http_process_request_header) in
        match b with Ssequence _ ?R => exact R end).

(** The finalizations of the model. *)
Definition fin_evs (l : list prh_event) : list ev :=
  flat_map (fun e => match e with
                     | EvSetVirtualServer _ => []
                     | SpecPrhHeader.EvFinalize s => [VsDefs.EvFinalize s]
                     end) l.

Lemma field_compatible_root t gfs p :
  field_compatible t gfs p -> field_compatible t [] p.
Proof. intros [A [B [C [D E]]]]. repeat split; auto. Qed.

Section Rest.
Variable RQ : val -> list ev -> mpred.
Variable REG : val -> mpred.
Variable LG : val -> mpred.

(** The state the statements run in: the request (its four first fields
    and its connection in this layout, the rest of [reqb] as
    [reqb_rest]), headers_in field by field, the core module's ctx_index,
    the srv_conf array the request holds and the allow_connect of its core
    srv conf. *)
Definition rest_sep (gv : globals) (shw shq sh sh_ro : share) (r : val) (V : rview)
    (p_host p_cl p_te p_ka p_srv : val) (x : prh_in) (ci : Z) (arr : list val)
    (cl ka ch : Z) (hq : list ev) (FR : mpred) : list mpred :=
  [RQ r hq; LG (rv_clog V);
   field_at shw treq (DOT _connection) (rv_c V) r;
   field_at shw treq (DOT _srv_conf) (rv_sc V) r;
   field_at shw treq (DOT _loc_conf) (rv_lc V) r;
   field_at shw treq (DOT _http_connection) (rv_hc V) r;
   data_at shw tconn (rv_cd V, rv_clog V) (rv_c V); reqb_rest shw shq V;
   field_at shw treq (DOT _headers_in DOT _host) p_host r;
   field_at shw treq (DOT _headers_in DOT _content_length) p_cl r;
   field_at shw treq (DOT _headers_in DOT _transfer_encoding) p_te r;
   field_at shw treq (DOT _headers_in DOT _keep_alive) p_ka r;
   field_at shw treq (DOT _headers_in DOT _server) (vl (in_server_len x), p_srv) r;
   field_at shw treq (DOT _headers_in DOT _content_length_n) (vl cl) r;
   field_at shw treq (DOT _headers_in DOT _keep_alive_n) (vl ka) r;
   field_at shw treq (DOT _headers_in DOT _connection_type) (vi (in_connection_type x)) r;
   field_at shw treq (DOT _headers_in DOT _chunked) (vi ch) r;
   field_at shw treq (DOT _method) (vl (in_method x)) r;
   field_at shw treq (DOT _http_version) (vl (in_http_version x)) r;
   data_at sh tmod (vl ci) (gv _ngx_http_core_module);
   data_at sh (tarray (tptr tvoid) (Zlength arr)) arr (rv_sc V);
   field_at sh tcscf (DOT _allow_connect) (vi (in_allow_connect x)) (Znth ci arr);
   opt_host_rep p_host (in_has_host x); opt_header_rep sh_ro p_cl (in_content_length x);
   opt_header_rep sh_ro p_te (in_transfer_encoding x);
   opt_header_rep sh_ro p_ka (in_keep_alive x);
   data_at sh_ro (tarray tschar 8) (map Vbyte (chunked_bytes ++ [Byte.zero])) (gv ___stringlit_4);
         lit gv ___stringlit_1 s_no_host; lit gv ___stringlit_2 s_bad_cl;
         lit gv ___stringlit_3 s_te_10; lit gv ___stringlit_5 s_te_unknown;
         lit gv ___stringlit_6 s_cl_te; lit gv ___stringlit_7 s_connect;
         lit gv ___stringlit_8 s_connect_body; lit gv ___stringlit_9 s_trace;
   FR].

(** After the statements: on NGX_OK the request is held, otherwise it was
    finalized. *)
Definition rest_post (gv : globals) (shw shq sh sh_ro : share) (r : val) (V : rview)
    (p_host p_cl p_te p_ka p_srv : val) (x : prh_in) (ci : Z) (arr : list val)
    (h1 : list ev) (FR : mpred) : environ -> mpred :=
  PROP ()
  RETURN (vl (out_ret (spec_process_request_header x)))
  SEP (RQ r (h1 ++ fin_evs (out_events (spec_process_request_header x))); LG (rv_clog V);
       if Z.eqb (out_ret (spec_process_request_header x)) SpecPrhHeader.NGX_OK then reqb shw shq r V else emp;
       field_at shw treq (DOT _headers_in DOT _host) p_host r;
       field_at shw treq (DOT _headers_in DOT _content_length) p_cl r;
       field_at shw treq (DOT _headers_in DOT _transfer_encoding) p_te r;
       field_at shw treq (DOT _headers_in DOT _keep_alive) p_ka r;
       field_at shw treq (DOT _headers_in DOT _server) (vl (in_server_len x), p_srv) r;
       field_at shw treq (DOT _headers_in DOT _content_length_n) (vl (out_content_length_n (spec_process_request_header x))) r;
       field_at shw treq (DOT _headers_in DOT _keep_alive_n) (vl (out_keep_alive_n (spec_process_request_header x))) r;
       field_at shw treq (DOT _headers_in DOT _connection_type) (vi (in_connection_type x)) r;
       field_at shw treq (DOT _headers_in DOT _chunked) (vi (out_chunked (spec_process_request_header x))) r;
       field_at shw treq (DOT _method) (vl (in_method x)) r;
       field_at shw treq (DOT _http_version) (vl (in_http_version x)) r;
       data_at sh tmod (vl ci) (gv _ngx_http_core_module);
       data_at sh (tarray (tptr tvoid) (Zlength arr)) arr (rv_sc V);
       field_at sh tcscf (DOT _allow_connect) (vi (in_allow_connect x)) (Znth ci arr);
       opt_host_rep p_host (in_has_host x); opt_header_rep sh_ro p_cl (in_content_length x);
       opt_header_rep sh_ro p_te (in_transfer_encoding x);
       opt_header_rep sh_ro p_ka (in_keep_alive x);
       data_at sh_ro (tarray tschar 8) (map Vbyte (chunked_bytes ++ [Byte.zero])) (gv ___stringlit_4);
         lit gv ___stringlit_1 s_no_host; lit gv ___stringlit_2 s_bad_cl;
         lit gv ___stringlit_3 s_te_10; lit gv ___stringlit_5 s_te_unknown;
         lit gv ___stringlit_6 s_cl_te; lit gv ___stringlit_7 s_connect;
         lit gv ___stringlit_8 s_connect_body; lit gv ___stringlit_9 s_trace;
       FR).

End Rest.

(** The request in [reqb] form again, before ngx_http_finalize_request. *)
Lemma fold_reqb shw shq r V :
  @field_compatible VsHash.CompSpecs treq [] r ->
  field_compatible treq [] r ->
  (field_at shw treq (DOT _connection) (rv_c V) r *
   field_at shw treq (DOT _srv_conf) (rv_sc V) r *
   field_at shw treq (DOT _loc_conf) (rv_lc V) r *
   field_at shw treq (DOT _http_connection) (rv_hc V) r *
   data_at shw tconn (rv_cd V, rv_clog V) (rv_c V) * reqb_rest shw shq V)%logic
  |-- reqb shw shq r V.
Proof. intros. rewrite (reqb_unfold shw shq r V) by auto. apply derives_refl. Qed.

(** The pieces of [prh_rest]: the host check (A), Content-Length (B),
    Transfer-Encoding (C), and from the Keep-Alive check on (RC). *)
Definition prh_rc : statement :=
  ltac:(let b := eval cbv delta [prh_rest] in prh_rest in
        match b with Ssequence _ (Ssequence _ (Ssequence _ ?R)) => exact R end).

Lemma prh_rest_eq :
  exists A B C : statement, prh_rest = Ssequence A (Ssequence B (Ssequence C prh_rc)).
Proof. do 3 eexists. reflexivity. Qed.

(** The model's values after Content-Length and Transfer-Encoding. *)
Definition cl_n1 (x : prh_in) : Z :=
  match in_content_length x with Some bs => spec_atoof bs | None => in_content_length_n x end.
Definition cl_err (x : prh_in) : bool :=
  match in_content_length x with Some _ => cl_n1 x =? SpecPrhHeader.NGX_ERROR | None => false end.
Definition chunked1 (x : prh_in) : Z :=
  match in_transfer_encoding x with Some _ => 1 | None => in_chunked x end.
Definition te_ok (x : prh_in) : Prop :=
  match in_transfer_encoding x with
  | Some te_bs => (in_http_version x <? NGX_HTTP_VERSION_11) = false /\
                  is_chunked te_bs = true /\ in_content_length x = None
  | None => True
  end.
Definition ka_n1 (x : prh_in) : Z :=
  if in_connection_type x =? NGX_HTTP_CONNECTION_KEEP_ALIVE then
    match in_keep_alive x with Some ka_bs => spec_atotm ka_bs | None => in_keep_alive_n x end
  else in_keep_alive_n x.

Lemma fin_evs_vs (b : bool) (v : bool) (l : list prh_event) :
  fin_evs ((if b then [EvSetVirtualServer v] else []) ++ l) = fin_evs l.
Proof. destruct b; reflexivity. Qed.

Lemma fin_evs_vs0 (b : bool) (v : bool) :
  fin_evs (if b then [EvSetVirtualServer v] else []) = [].
Proof. destruct b; reflexivity. Qed.

Lemma reqb_rest_clog shw shq V : reqb_rest shw shq V |-- !! isptr (rv_clog V).
Proof.
  unfold reqb_rest. sep_apply (@data_at_local_facts VsHash.CompSpecs).
  Intros. apply prop_right. destruct H; auto.
Qed.
#[export] Hint Resolve reqb_rest_clog : saturate_local.

(** From the CONNECT check on, and from the TRACE check on. *)
Definition prh_conn : statement :=
  ltac:(let b := eval cbv delta [prh_rc] in prh_rc in
        match b with Ssequence _ (Ssequence _ ?R) => exact R end).
Definition prh_trace : statement :=
  ltac:(let b := eval cbv delta [prh_conn] in prh_conn in
        match b with Ssequence _ ?R => exact R end).

(** From the Content-Length check on, and from the Transfer-Encoding check on. *)
Definition prh_cl : statement :=
  ltac:(let b := eval cbv delta [prh_rest] in prh_rest in
        match b with Ssequence _ ?R => exact R end).
Definition prh_te : statement :=
  ltac:(let b := eval cbv delta [prh_cl] in prh_cl in
        match b with Ssequence _ ?R => exact R end).

(** Within the Transfer-Encoding check: the branch on "chunked". *)
Definition prh_te_chk : statement :=
  ltac:(let b := eval cbv delta [prh_te] in prh_te in
        match b with
        | Ssequence (Ssequence _ (Sifthenelse _ ?TH _)) _ =>
            match TH with Ssequence _ (Ssequence _ ?C) => exact C end
        end).
Lemma prh_te_chk_shape : exists a b, prh_te_chk = Sifthenelse (Etempvar _t'5 tint) a b.
Proof. do 2 eexists. reflexivity. Qed.

Lemma opt_header_rep_Some_eq sh p bs :
  opt_header_rep sh p (Some bs) =
  (EX (h : val) (k : val * val) (vdata : val) (lck : val) (nxt : val),
     !!(isptr p /\ Zlength bs <= Int64.max_unsigned) &&
     data_at sh ttable (h, (k, ((vl (Zlength bs), vdata), (lck, nxt)))) p *
     data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) vdata)%logic.
Proof. reflexivity. Qed.
