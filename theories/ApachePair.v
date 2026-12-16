(** * Apache httpd 2.4.72 in a pair: what mod_proxy_http writes upstream

    [ApacheReq.v] has httpd as a receiver.  This file has httpd as a
    reverse proxy (mod_proxy_http, [ProxyPass / http://backend/]): what it
    writes on an upstream HTTP/1.1 connection, and the pair theorems with
    httpd in front of and behind the other implementations.  httpd has no
    code-level model: its reading is the profile model of [ApacheReq.v]
    and its writer below is read from source.

    Sources (tag 2.4.72): MH = modules/proxy/mod_proxy_http.c,
    PU = modules/proxy/proxy_util.c.

    The writer [ap_fwd]:

    - request line: method, the target mod_proxy_http built
      ([proxy_http_canon]: the path re-encoded by [ap_proxy_canonenc_ex],
      or as received with [nocanon]), "HTTP/1.1"
      ([ap_proxy_create_hdrbrgd], PU);
    - fields: Host first (the backend's authority, or the client's Host
      with [ProxyPreserveHost]), then the client's fields without the
      framing fields (the old Content-Length and Transfer-Encoding are
      kept aside), without Connection and the fields it lists
      ([ap_proxy_clear_connection]), Keep-Alive, Upgrade, Trailer, TE and,
      unless 100-continue is forwarded, Expect ([ns] is what else is
      removed, e.g. Proxy-Authorization after authentication); then what
      is added ([ex]: X-Forwarded-For/Host/Server, [RequestHeader]
      lines);
    - framing ([ap_proxy_http_prefetch], MH): a body that fits in the
      16 KiB prefetch, or any spooled body, gets "Content-Length: n" with
      the bytes read; a streamed Content-Length body keeps the client's
      value; a large chunked body is sent chunked ("Transfer-Encoding:
      chunked", one chunk per brigade); a request without content gets no
      framing field.  Only "chunked" exactly is forwarded: any other
      Transfer-Encoding is 500 (MH 01093);
    - last, "Connection: Keep-Alive" (or "close"), or "Connection:
      Upgrade" and "Upgrade: <proto>" when the worker allows the upgrade
      ([terminate_headers], MH).

    The client's duplicate fields arrive merged by apr_table_compress;
    the model keeps them as a list, which changes no framing field.

    Results:

    - [ap_fwd_is_qser]: when the checkable side condition [ap_fwd_ok]
      holds, what httpd writes is a [qser] write with a visible target
      ([NgxTomcat.qw_ok_vis]) of the same method, target and content
      (httpd writes the Content-Length it parsed, as a decimal: "003"
      leaves as "3", tested).
    - httpd in front: [pair_ap_rfc], [pair_ap_ngx], [pair_ap_hap],
      [pair_ap_tomcat], [pair_ap_env], [pair_ap_ap].
    - httpd behind: [pair_ngx_ap], [pair_hap_ap], [pair_pg_ap],
      [pair_env_ap].
    - upgrades ([ProxyPass ... upgrade=websocket]): httpd tunnels only
      after the backend's 101 (MH, [ap_proxy_tunnel_create] after the
      response), so [pair_ap_ws_rfc], [pair_ap_ws_ap]; nginx's WebSocket
      configuration with httpd behind: [pair_ngx_ws_ap].
    - what goes wrong without mod_proxy's own check: a decoded CR LF in
      the target (CVE-2023-25690, mod_rewrite [P] before 2.4.56) splits
      the forwarded request ([ap_crlf_target_smuggles]); 2.4.72 refuses a
      path or query with a CTL or SP (MH 10415, 10408,
      [ap_canon_refuses]). *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Prefix Stream H1Ser FwdSer ReqFwd Pair Ambiguity ReqFwdDev ApacheReq.
From FvHttp Require XReqLine Schema ApacheProfile Expect Tunnel NgxTomcat PingoraFwd ConnState
  NgxReq EnvoyReq EnvoyPair.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The writer *)

Definition ap_hidden : list bytes :=
  [s_host; s_content_length; s_transfer_encoding; s_connection; s_keep_alive;
   s2b "upgrade"; s2b "trailer"; s2b "te"; s2b "expect"].

(** How the content goes out. *)
Inductive ap_frame :=
| ApNone                              (** no content, no framing field *)
| ApLen (clv : bytes)                 (** "Content-Length: clv" *)
| ApChunk (part : bytes -> list bytes). (** chunked, one chunk per brigade *)

Definition ap_fields0 (hostv : bytes) (ns : list bytes) (ex fs : list field) : list field :=
  host_hdr hostv :: drop_names (ap_hidden ++ ns) fs ++ ex.

Definition ap_frame_fields (fr : ap_frame) : list field :=
  match fr with
  | ApNone => []
  | ApLen v => [(s2b "Content-Length", v)]
  | ApChunk _ => [(s2b "Transfer-Encoding", s_chunked)]
  end.

(** [up]: the upgrade the worker allows ([upgrade=websocket]); [keep]:
    whether the backend connection is reusable. *)
Definition ap_conn (up : option bytes) (keep : bool) : list field :=
  match up with
  | Some u => [(s2b "Connection", s2b "Upgrade"); (s2b "Upgrade", u)]
  | None => [(s2b "Connection", if keep then s2b "Keep-Alive" else s2b "close")]
  end.

Definition ap_fields (hostv : bytes) (ns : list bytes) (ex : list field) (fr : ap_frame)
  (up : option bytes) (keep : bool) (fs : list field) : list field :=
  ap_fields0 hostv ns ex fs ++ ap_frame_fields fr ++ ap_conn up keep.

Definition ap_fwd (hostv : bytes) (ns : list bytes) (ex : list field) (fr : ap_frame)
  (up : option bytes) (keep : bool) (m u : bytes) (fs : list field) (body : bytes) : qwrite :=
  mkQw hex m u (ap_fields hostv ns ex fr up keep fs)
       (match fr with ApChunk part => QChunk (part body) [] | _ => QLen end) body.

(** The checkable side condition: the request line and the written fields
    are well formed (values may keep CTL octets; the target is visible
    ASCII, a strict [request-target] or a path, as [proxy_http_canon]
    makes it), one Host, the added fields are not framing fields, and the
    framing describes the content. *)
Definition ap_frame_ok (fr : ap_frame) (body : bytes) : bool :=
  match fr with
  | ApNone => is_nil body
  | ApLen v => matchb content_length v && (decimal_value v =? length body)
  | ApChunk _ => true
  end.

Definition ap_fwd_ok (hostv : bytes) (ns : list bytes) (ex : list field) (fr : ap_frame)
  (up : option bytes) (keep : bool) (m u : bytes) (fs : list field) (body : bytes) : bool :=
  let fw := ap_fields hostv ns ex fr up keep fs in
  matchb method_r m && ((matchb request_target u && target_ok strict m u) || slash_safe u) &&
  forallb XReqLine.vis_byte u && negb (bytes_eqb m s_CONNECT) &&
  forallb field_ok_ctl fw && host_ok 1 fw && NgxTomcat.set_ok ex && ap_frame_ok fr body.

Definition ap_part_ok (fr : ap_frame) (body : bytes) : Prop :=
  match fr with ApChunk part => concat (part body) = body | _ => True end.

(** ** Field lookup through the writer *)

Lemma fv_app nm a b : field_values nm (a ++ b) = field_values nm a ++ field_values nm b.
Proof. unfold field_values. rewrite filter_app, map_app. reflexivity. Qed.

Lemma fv0_frame hostv ns ex fs nm :
  NgxTomcat.set_ok ex = true -> lower nm = nm -> bytes_eqb (s2b "host") nm = false ->
  existsb (bytes_eqb nm) NgxTomcat.framing_names = true ->
  existsb (bytes_eqb nm) ap_hidden = true ->
  field_values nm (ap_fields0 hostv ns ex fs) = [].
Proof.
  intros Hs Hl Hh Hf Hhid. unfold ap_fields0.
  rewrite (fv_cons_other nm (host_hdr hostv)) by exact Hh.
  rewrite fv_app, PingoraFwd.fv_drop by exact Hl. rewrite existsb_app, Hhid. cbn [orb app].
  pose proof (NgxTomcat.fv_set ex [] nm Hs Hf) as E. rewrite app_nil_r in E. exact E.
Qed.

Lemma fv0_te hostv ns ex fs : NgxTomcat.set_ok ex = true ->
  field_values s_transfer_encoding (ap_fields0 hostv ns ex fs) = [].
Proof. intros Hs. apply fv0_frame; (exact Hs || reflexivity). Qed.

Lemma fv0_cl hostv ns ex fs : NgxTomcat.set_ok ex = true ->
  field_values s_content_length (ap_fields0 hostv ns ex fs) = [].
Proof. intros Hs. apply fv0_frame; (exact Hs || reflexivity). Qed.

Lemma fv_conn_te up keep : field_values s_transfer_encoding (ap_conn up keep) = [].
Proof. destruct up; [|destruct keep]; reflexivity. Qed.

Lemma fv_conn_cl up keep : field_values s_content_length (ap_conn up keep) = [].
Proof. destruct up; [|destruct keep]; reflexivity. Qed.

Lemma fv_te_all hostv ns ex fr up keep fs : NgxTomcat.set_ok ex = true ->
  field_values s_transfer_encoding (ap_fields hostv ns ex fr up keep fs) =
  field_values s_transfer_encoding (ap_frame_fields fr).
Proof.
  intros Hs. unfold ap_fields. rewrite !fv_app, fv0_te, fv_conn_te by exact Hs.
  rewrite app_nil_r. reflexivity.
Qed.

Lemma fv_cl_all hostv ns ex fr up keep fs : NgxTomcat.set_ok ex = true ->
  field_values s_content_length (ap_fields hostv ns ex fr up keep fs) =
  field_values s_content_length (ap_frame_fields fr).
Proof.
  intros Hs. unfold ap_fields. rewrite !fv_app, fv0_cl, fv_conn_cl by exact Hs.
  rewrite app_nil_r. reflexivity.
Qed.

(** ** The writer is a [qser] *)

Theorem ap_fwd_is_qser hostv ns ex fr up keep m u fs body :
  ap_fwd_ok hostv ns ex fr up keep m u fs body = true -> ap_part_ok fr body ->
  let w := ap_fwd hostv ns ex fr up keep m u fs body in
  NgxTomcat.qw_ok_vis w /\ qw_m w = m /\ qw_t w = u /\ qw_body w = body.
Proof.
  intros Hok Hpart w. unfold ap_fwd_ok in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[[[Hm Hu] Hvis] Hcn] Hfw] Hho] Hset] Hfr].
  split; [|split; [reflexivity|split; reflexivity]].
  split; [|exact Hvis].
  unfold w, ap_fwd. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  split; [exact hex_hx_ok|]. split.
  - unfold qser_ok_dev. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body]. rewrite Hm, Hu, Hfw, Hho, Hcn. reflexivity.
  - cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
    destruct fr as [|v|part]; cbn [ap_frame_ok ap_part_ok qfr_ok] in *;
      rewrite ?(fv_te_all _ _ _ _ _ _ _ Hset), ?(fv_cl_all _ _ _ _ _ _ _ Hset).
    + split; [reflexivity|]. unfold cl_ok. rewrite (fv_cl_all _ _ _ _ _ _ _ Hset). exact Hfr.
    + split; [reflexivity|]. unfold cl_ok. rewrite (fv_cl_all _ _ _ _ _ _ _ Hset). exact Hfr.
    + split; [reflexivity|]. split; [reflexivity|]. split; [exact Hpart|reflexivity].
Qed.

(** ** httpd in front *)

Definition ap_front (w : qwrite) : Prop :=
  exists hostv ns ex fr up keep m u fs body,
    w = ap_fwd hostv ns ex fr up keep m u fs body /\
    ap_fwd_ok hostv ns ex fr up keep m u fs body = true /\ ap_part_ok fr body.

Lemma ap_front_ok w : ap_front w -> NgxTomcat.qw_ok_vis w.
Proof.
  intros (hostv & ns & ex & fr & up & keep & m & u & fs & body & -> & Hok & Hp).
  exact (proj1 (ap_fwd_is_qser hostv ns ex fr up keep m u fs body Hok Hp)).
Qed.

Theorem pair_ap_rfc q fuel ws :
  Forall ap_front ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on NgxTomcat.qw_ok_vis); [apply EnvoyPair.faithful_vis_spec|].
  eapply Forall_impl; [|exact H]. exact ap_front_ok.
Qed.

Theorem pair_ap_ngx lim fuel ws :
  Forall ap_front ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on qw_ok_dev); [apply faithful_dev_ngx|].
  eapply Forall_impl; [|exact H]. intros w Hw. exact (EnvoyPair.vis_dev _ (ap_front_ok _ Hw)).
Qed.

Theorem pair_ap_hap fuel ws :
  Forall ap_front ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on qw_ok_dev); [apply faithful_dev_hap|].
  eapply Forall_impl; [|exact H]. intros w Hw. exact (EnvoyPair.vis_dev _ (ap_front_ok _ Hw)).
Qed.

Theorem pair_ap_tomcat be fuel ws :
  NgxTomcat.tomcat_be be -> Forall ap_front ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis).
  - apply (NgxTomcat.tc_faithful_vis _ _ NgxTomcat.only_rx_default). exact Hb.
  - eapply Forall_impl; [|exact H]. exact ap_front_ok.
Qed.

Theorem pair_ap_env be fuel ws :
  EnvoyReq.envoy_be be -> Forall ap_front ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply EnvoyReq.envoy_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact ap_front_ok.
Qed.

Theorem pair_ap_ap be fuel ws :
  apache_be be -> Forall ap_front ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply apache_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact ap_front_ok.
Qed.

(** ** httpd behind *)

Theorem pair_ngx_ap be fuel ws :
  apache_be be -> Forall NgxTomcat.ngx_front_vis ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply apache_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact NgxTomcat.ngx_front_vis_ok.
Qed.

Theorem pair_hap_ap be fuel ws :
  apache_be be -> Forall (fun w => hap_front_dev w /\ forallb XReqLine.vis_byte (qw_t w) = true) ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply apache_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. intros w [Hw Hv]. split; [exact (hap_front_dev_ok w Hw)|exact Hv].
Qed.

Theorem pair_pg_ap be fuel ws :
  apache_be be -> Forall PingoraFwd.pg_front ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply apache_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. intros w Hw.
  exact (EnvoyReq.qw_ok_ctl_vis w (qw_ok_ctl_wider w (PingoraFwd.pg_front_ok w Hw))).
Qed.

Theorem pair_env_ap be fuel ws :
  apache_be be -> Forall EnvoyPair.env_front ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply apache_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact EnvoyPair.env_front_ok.
Qed.

(** ** Upgrades *)

(** httpd behind nginx's WebSocket configuration: after a 101, httpd's
    connection is handed to the upgraded protocol from the boundary
    ([Tunnel.be_ustream]). *)
Theorem pair_ngx_ws_ap be status fuel ws z :
  apache_be be -> Forall NgxTomcat.ngx_front_set ws ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) = Some tun ->
       tun = z \/ tun = []).
Proof.
  intros Hb H. apply (NgxTomcat.tunnel_agree_close NgxTomcat.qw_ok_vis); [apply apache_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. intros w Hw. exact (EnvoyReq.qw_ok_ctl_vis w (NgxTomcat.ngx_front_set_ok w Hw)).
Qed.

(** httpd in front with [upgrade=websocket]: the upgrade request goes out
    whole ("Connection: Upgrade", "Upgrade: websocket"), and httpd starts
    the tunnel only after the backend's 101 ([ap_proxy_tunnel_create] is
    called on [HTTP_SWITCHING_PROTOCOLS] only, MH); on any other answer
    the client's next bytes are read as its next request. *)
Theorem pair_ap_ws_rfc q status fuel ws z :
  Forall ap_front ws ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (Tunnel.be_ustream (be_spec q) status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (Tunnel.be_ustream (be_spec q) status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) = Some tun ->
       tun = z \/ tun = []).
Proof.
  intros H. apply (NgxTomcat.tunnel_agree_close NgxTomcat.qw_ok_vis);
    [apply EnvoyPair.faithful_close_of, EnvoyPair.faithful_vis_spec|].
  eapply Forall_impl; [|exact H]. exact ap_front_ok.
Qed.

Theorem pair_ap_ws_ap be status fuel ws z :
  apache_be be -> Forall ap_front ws ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) = Some tun ->
       tun = z \/ tun = []).
Proof.
  intros Hb H. apply (NgxTomcat.tunnel_agree_close NgxTomcat.qw_ok_vis); [apply apache_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact ap_front_ok.
Qed.

(** ** Without mod_proxy's own check: a CR LF in the target *)

(** mod_rewrite [P] substitutes the decoded path into the URL it proxies
    to; before 2.4.56 nothing stopped a decoded "%0d%0a" there
    (CVE-2023-25690).  The written request then holds a second request.
    [ap_fwd_ok] is false on it: the target is not visible ASCII. *)
Definition crlf_target : bytes :=
  s2b "/x HTTP/1.1" ++ [CR; LF] ++ s2b "Host: b" ++ [CR; LF; CR; LF] ++ s2b "GET /admin".

Definition ap_w_crlf : qwrite :=
  ap_fwd (s2b "b") [] [] ApNone None true (s2b "GET") crlf_target [] [].

Theorem ap_crlf_target_smuggles :
  be_stream (be_spec strict) 3 (qw_bytes ap_w_crlf) =
    [(s2b "GET", s2b "/x", []); (s2b "GET", s2b "/admin", [])] /\
  ap_fwd_ok (s2b "b") [] [] ApNone None true (s2b "GET") crlf_target [] [] = false.
Proof. split; vm_compute; reflexivity. Qed.

(** What 2.4.72 checks before forwarding ([proxy_http_canon], MH 10415 and
    10408): the path and the query are VCHAR or obs-text, no CTL and no
    SP.  It refuses the target above with 403. *)
Definition ap_canon_ok (u : bytes) : bool :=
  forallb (fun b => negb (bnat b <=? 32) && negb (bnat b =? 127)) u.

Theorem ap_canon_refuses : ap_canon_ok crlf_target = false.
Proof. vm_compute. reflexivity. Qed.

(** Every visible target passes the check. *)
Lemma ap_canon_vis u : forallb XReqLine.vis_byte u = true -> ap_canon_ok u = true.
Proof.
  intros H. unfold ap_canon_ok. apply forallb_forall. intros b Hb.
  pose proof (proj1 (forallb_forall _ _) H b Hb) as Hv. unfold XReqLine.vis_byte in Hv.
  apply andb_true_iff in Hv as [H1 H2]. apply Nat.leb_le in H1. apply Nat.leb_le in H2.
  rewrite (proj2 (Nat.leb_gt (bnat b) 32) ltac:(lia)), (proj2 (Nat.eqb_neq (bnat b) 127) ltac:(lia)).
  reflexivity.
Qed.
