(** * Go 1.27.5 net/http in a pair: what httputil.ReverseProxy writes,
      and request smuggling

    [GoReq.v] has Go's server as a receiver.  This file has Go as a front
    end: httputil.ReverseProxy, which hands the request it read to an
    http.Transport.  Caddy's reverse_proxy and Traefik use the same
    Transport and the same request writer, so what is said here about
    the bytes on the upstream connection holds for them as far as their
    own handlers leave the framing alone (they do: neither sets
    Content-Length or Transfer-Encoding in the header map).

    Sources (tag go1.27.5, under src/net/http/):
    RP = httputil/reverseproxy.go, RQ = request.go, TR = transfer.go,
    HD = header.go.

    The writer [go_fwd]:

    - request line (RQ:686): method, [URL.RequestURI()] (re-escaped path,
      raw query), "HTTP/1.1"; a target with a CTL is refused (RQ:669);
    - "Host: " and [req.Host] (RQ:692): the client's Host unless the
      Director changes it, emptied if it is not made of [validHostByte]
      bytes (RQ:634);
    - the framing field (TR:286 writeHeader), computed from the request's
      [ContentLength] and [TransferEncoding], never from the header map:
      "Transfer-Encoding: chunked" if the client's request was chunked;
      "Content-Length: n" if it had n > 0 bytes of content;
      "Content-Length: 0" for an empty POST, PUT or PATCH (TR:273);
      nothing otherwise;
    - the other fields (HD:190 writeSubset): the header map minus Host,
      User-Agent, Content-Length, Transfer-Encoding and Trailer
      (RQ:100), minus names that are not tokens (HD:198); before that
      ReverseProxy removed the hop-by-hop fields and the names Connection
      lists (RP:469), added X-Forwarded-For, "Te: trailers" if the client
      asked, and "Connection: Upgrade" and Upgrade for an upgrade (RP:476).
      [ns] is what else is removed and [ex] what else is added, by
      ReverseProxy or the Director;
    - the content (TR:346 writeBody): as received for Content-Length; for
      chunked, one chunk per buffer read (lowercase hex), "0\r\n", and an
      empty trailer section (the request's trailers are not passed on:
      RP:434 clones [Trailer] with no values).

    Approximations, none of which moves a framing field or changes a
    framing value: Go writes the other fields sorted by canonical name
    with canonical case (HD:195); here they keep the client's order and
    case, after the added ones.  User-Agent is one of the other fields.

    Results:

    - [go_fwd_is_qser]: when [go_fwd_ok] holds, what Go writes is a
      [qser] write ([NgxTomcat.qw_ok_vis]) of the same method, of the
      target it routes to, and of the content it read.
    - Go in front: [pair_go_rfc], [pair_go_ngx], [pair_go_hap],
      [pair_go_tomcat], [pair_go_env], [pair_go_go].
    - Go behind: [pair_ngx_go], [pair_hap_go], [pair_pg_go],
      [pair_env_go].
    - Upgrades: ReverseProxy starts copying bytes both ways only after the
      upstream answered 101 (RP:580 handleUpgradeResponse):
      [pair_go_ws_rfc], [pair_go_ws_go]; Go behind nginx's WebSocket
      configuration: [pair_ngx_ws_go].
    - A Director that writes a framing field into the header map with a
      non-canonical key: [go_raw_te_smuggles]. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Prefix Stream H1Ser FwdSer ReqFwd Pair ReqFwdDev GoReq.
From FvHttp Require XReqLine GoProfile Expect Tunnel NgxTomcat PingoraFwd NgxReq EnvoyReq EnvoyPair.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The writer *)

(** RP:469 removeHopByHopHeaders (Connection, Proxy-Connection,
    Keep-Alive, Proxy-Authenticate, Proxy-Authorization, Te, Trailer,
    Transfer-Encoding, Upgrade), SV:1083 (Host is not in the map) and
    RQ:100 (Content-Length is never written from the map). *)
Definition go_hidden : list bytes :=
  [s_host; s_connection; s2b "proxy-connection"; s_keep_alive; s2b "proxy-authenticate";
   s2b "proxy-authorization"; s2b "te"; s2b "trailer"; s_transfer_encoding; s2b "upgrade";
   s_content_length].

(** TR:273: the methods that get "Content-Length: 0" when empty. *)
Definition go_post (m : bytes) : bool :=
  bytes_eqb m (s2b "POST") || bytes_eqb m (s2b "PUT") || bytes_eqb m (s2b "PATCH").

Definition go_frame (chunked : bool) (m body : bytes) : list field :=
  if chunked then [te_hdr]
  else match body with
       | [] => if go_post m then [cl_hdr 0] else []
       | _ :: _ => [cl_hdr (length body)]
       end.

Definition go_rest (ns : list bytes) (ex : list field) (fs : list field) : list field :=
  ex ++ drop_names (go_hidden ++ ns) fs.

Definition go_fields (hostv : bytes) (ns : list bytes) (ex : list field)
  (chunked : bool) (m : bytes) (fs : list field) (body : bytes) : list field :=
  host_hdr hostv :: go_frame chunked m body ++ go_rest ns ex fs.

Definition go_fwd (hostv : bytes) (ns : list bytes) (ex : list field) (part : bytes -> list bytes)
  (m u : bytes) (fs : list field) (chunked : bool) (body : bytes) : qwrite :=
  mkQw hex m u (go_fields hostv ns ex chunked m fs body)
       (if chunked then QChunk (part body) [] else QLen) body.

(** The checkable side condition: the request line and the written fields
    are well formed (field values may keep obs-text and HTAB; the target
    may be any visible ASCII starting with "/"), the Host value is a
    valid Host, and the added fields are not framing fields
    ([NgxTomcat.set_ok]; what Header.Set and Header.Add produce, since they
    canonicalize the name).  ReverseProxy refuses CONNECT itself (RP:521). *)
Definition go_fwd_ok (hostv : bytes) (ns : list bytes) (ex : list field) (m u : bytes) (fs : list field) : bool :=
  matchb method_r m && ((matchb request_target u && target_ok strict m u) || slash_safe u) &&
  forallb XReqLine.vis_byte u && negb (bytes_eqb m s_CONNECT) &&
  field_ok_ctl (host_hdr hostv) && matchb host_value hostv &&
  forallb field_ok_ctl (go_rest ns ex fs) && NgxTomcat.set_ok ex.

(** ** Field lookup through the writer *)

Lemma go_rest_frame ns ex fs nm : NgxTomcat.set_ok ex = true ->
  existsb (bytes_eqb nm) NgxTomcat.framing_names = true ->
  existsb (bytes_eqb nm) go_hidden = true ->
  field_values nm (go_rest ns ex fs) = [].
Proof.
  intros Hs Hf Hh. unfold go_rest. rewrite (NgxTomcat.fv_set ex _ nm Hs Hf).
  apply drop_names_values. rewrite existsb_app, Hh. reflexivity.
Qed.

Lemma go_fv hostv ns ex chunked m fs body nm :
  field_values nm (go_fields hostv ns ex chunked m fs body) =
  field_values nm [host_hdr hostv] ++ field_values nm (go_frame chunked m body) ++
  field_values nm (go_rest ns ex fs).
Proof.
  unfold go_fields. change (host_hdr hostv :: go_frame chunked m body ++ go_rest ns ex fs)
    with ([host_hdr hostv] ++ go_frame chunked m body ++ go_rest ns ex fs).
  rewrite !EnvoyPair.fv_app. reflexivity.
Qed.

Lemma te_hdr_ok : field_ok te_hdr = true. Proof. reflexivity. Qed.

Lemma go_frame_ok chunked m body : forallb field_ok_ctl (go_frame chunked m body) = true.
Proof.
  unfold go_frame. destruct chunked; [reflexivity|].
  destruct body as [|b body]; [destruct (go_post m); [|reflexivity]|];
    cbn [forallb]; rewrite field_ok_ctl_wider by apply cl_hdr_ok; reflexivity.
Qed.

(** ** The writer is a [qser] *)

Theorem go_fwd_is_qser hostv ns ex part m u fs chunked body :
  go_fwd_ok hostv ns ex m u fs = true ->
  (chunked = true -> concat (part body) = body) ->
  let w := go_fwd hostv ns ex part m u fs chunked body in
  NgxTomcat.qw_ok_vis w /\ qw_m w = m /\ qw_t w = u /\ qw_body w = body.
Proof.
  intros Hok Hpart w. unfold go_fwd_ok in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[[[Hm Hu] Hvis] Hcn] Hhf] Hhv] Hrest] Hset].
  split; [|split; [reflexivity|split; reflexivity]].
  split; [|exact Hvis].
  assert (Hh0 : field_values s_host (go_rest ns ex fs) = []) by (apply go_rest_frame; [exact Hset|reflexivity|reflexivity]).
  assert (Hc0 : field_values s_content_length (go_rest ns ex fs) = []) by (apply go_rest_frame; [exact Hset|reflexivity|reflexivity]).
  assert (Ht0 : field_values s_transfer_encoding (go_rest ns ex fs) = []) by (apply go_rest_frame; [exact Hset|reflexivity|reflexivity]).
  assert (Hhost : forall c m' b, field_values s_host (go_frame c m' b) = []).
  { intros c m' b. unfold go_frame. destruct c; [reflexivity|].
    destruct b; [destruct (go_post m')|]; reflexivity. }
  split; [exact hex_hx_ok|]. unfold w, go_fwd. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  split.
  - unfold qser_ok_dev. rewrite Hm, Hu, Hcn. cbn [andb negb].
    unfold go_fields. cbn [forallb]. rewrite Hhf, forallb_app, go_frame_ok, Hrest. cbn [andb].
    rewrite (host_ok_cons hostv _ Hhv); [reflexivity|].
    rewrite EnvoyPair.fv_app, Hhost, Hh0. reflexivity.
  - destruct chunked.
    + cbn [qfr_ok]. rewrite !go_fv, Ht0, Hc0. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (Hpart eq_refl)|reflexivity].
    + cbn [qfr_ok]. rewrite !go_fv, Ht0. split.
      * unfold go_frame. destruct body; [destruct (go_post m)|]; reflexivity.
      * unfold cl_ok. rewrite go_fv, Hc0. unfold go_frame.
        destruct body as [|b body]; [destruct (go_post m)|].
        -- reflexivity.
        -- reflexivity.
        -- change (field_values s_content_length [host_hdr hostv]) with (@nil bytes).
           rewrite (fv_cons_same s_content_length (cl_hdr (length (b :: body))) [] eq_refl).
           change (field_values s_content_length []) with (@nil bytes).
           cbn [app]. rewrite cl_hdr_snd.
           destruct (dec_ok (length (b :: body))) as [Hd Hv].
           apply matchb_spec in Hd. rewrite Hd, Hv, Nat.eqb_refl. reflexivity.
Qed.

(** ** Go in front *)

(** What Go writes upstream for a request its server read ([GoReq]):
    chunked exactly when it read chunked content. *)
Definition go_front (w : qwrite) : Prop :=
  exists x r x' c hostv ns ex part u,
    GoReq x r x' c /\
    w = go_fwd hostv ns ex part (req_method r) u (req_fields r)
          (te_go (snd (req_version r)) (req_fields r)) (req_body r) /\
    go_fwd_ok hostv ns ex (req_method r) u (req_fields r) = true /\
    (te_go (snd (req_version r)) (req_fields r) = true -> concat (part (req_body r)) = req_body r).

Lemma go_front_ok w : go_front w -> NgxTomcat.qw_ok_vis w.
Proof.
  intros (x & r & x' & c & hostv & ns & ex & part & u & _ & -> & Hok & Hp).
  exact (proj1 (go_fwd_is_qser hostv ns ex part _ u _ _ _ Hok Hp)).
Qed.

Lemma vis_dev w : NgxTomcat.qw_ok_vis w -> qw_ok_dev w.
Proof. intros [H _]. exact H. Qed.

Theorem pair_go_rfc q fuel ws :
  Forall go_front ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on NgxTomcat.qw_ok_vis); [apply EnvoyPair.faithful_vis_spec|].
  eapply Forall_impl; [|exact H]. exact go_front_ok.
Qed.

Theorem pair_go_ngx lim fuel ws :
  Forall go_front ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on qw_ok_dev); [apply faithful_dev_ngx|].
  eapply Forall_impl; [|exact H]. intros w Hw. exact (vis_dev _ (go_front_ok _ Hw)).
Qed.

Theorem pair_go_hap fuel ws :
  Forall go_front ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on qw_ok_dev); [apply faithful_dev_hap|].
  eapply Forall_impl; [|exact H]. intros w Hw. exact (vis_dev _ (go_front_ok _ Hw)).
Qed.

Theorem pair_go_tomcat be fuel ws :
  NgxTomcat.tomcat_be be -> Forall go_front ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis).
  - apply (NgxTomcat.tc_faithful_vis _ _ NgxTomcat.only_rx_default). exact Hb.
  - eapply Forall_impl; [|exact H]. exact go_front_ok.
Qed.

Theorem pair_go_env be fuel ws :
  EnvoyReq.envoy_be be -> Forall go_front ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply EnvoyReq.envoy_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact go_front_ok.
Qed.

Theorem pair_go_go be fuel ws :
  go_be be -> Forall go_front ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply go_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact go_front_ok.
Qed.

(** ** Go behind *)

Theorem pair_ngx_go be fuel ws :
  go_be be -> Forall NgxTomcat.ngx_front_vis ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply go_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact NgxTomcat.ngx_front_vis_ok.
Qed.

Theorem pair_hap_go be fuel ws :
  go_be be -> Forall (fun w => hap_front_dev w /\ forallb XReqLine.vis_byte (qw_t w) = true) ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply go_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. intros w [Hw Hv]. split; [exact (hap_front_dev_ok w Hw)|exact Hv].
Qed.

Theorem pair_pg_go be fuel ws :
  go_be be -> Forall PingoraFwd.pg_front ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply go_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. intros w Hw.
  exact (EnvoyReq.qw_ok_ctl_vis w (qw_ok_ctl_wider w (PingoraFwd.pg_front_ok w Hw))).
Qed.

Theorem pair_env_go be fuel ws :
  go_be be -> Forall EnvoyPair.env_front ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply go_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact EnvoyPair.env_front_ok.
Qed.

(** ** Upgrades *)

(** ReverseProxy forwards an upgrade request like any other and starts the
    two-way copy only once the upstream answered 101 (RP:576-582,
    handleUpgradeResponse); on any other answer the client's later bytes
    stay on the client connection, where Go's own server reads them as the
    next request.  So Go tunnels as [Tunnel.ftun_rfc] does. *)
Theorem pair_go_ws_rfc q status fuel ws z :
  Forall go_front ws ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (Tunnel.be_ustream (be_spec q) status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (Tunnel.be_ustream (be_spec q) status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) = Some tun ->
       tun = z \/ tun = []).
Proof.
  intros H. apply (NgxTomcat.tunnel_agree_close NgxTomcat.qw_ok_vis);
    [apply EnvoyPair.faithful_close_of, EnvoyPair.faithful_vis_spec|].
  eapply Forall_impl; [|exact H]. exact go_front_ok.
Qed.

(** Go behind Go: Go's server hands the connection to a handler that
    hijacks it after writing 101; a handler that does not hijack leaves
    the server reading the next request at the boundary. *)
Theorem pair_go_ws_go be status fuel ws z :
  go_be be -> Forall go_front ws ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) = Some tun ->
       tun = z \/ tun = []).
Proof.
  intros Hb H. apply (NgxTomcat.tunnel_agree_close NgxTomcat.qw_ok_vis); [apply go_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact go_front_ok.
Qed.

Theorem pair_ngx_ws_go be status fuel ws z :
  go_be be -> Forall NgxTomcat.ngx_front_set ws ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) = Some tun ->
       tun = z \/ tun = []).
Proof.
  intros Hb H. apply (NgxTomcat.tunnel_agree_close NgxTomcat.qw_ok_vis); [apply go_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. intros w Hw. exact (EnvoyReq.qw_ok_ctl_vis w (NgxTomcat.ngx_front_set_ok w Hw)).
Qed.

(** ** A Director that smuggles *)

(** [Header.Set] and [Header.Add] canonicalize the name, and RQ:100 keeps
    "Content-Length" and "Transfer-Encoding" out of the written map.  A
    Director that assigns the map directly with a lowercase key,
    [req.Header["transfer-encoding"] = []string{"chunked"}], gets past
    both: Go writes its own "Content-Length: 32" and the raw
    "transfer-encoding: chunked".  The client's content is
    "0\r\n\r\nGET /admin ...": a back end that reads Transfer-Encoding over
    Content-Length (an RFC receiver with [te_with_cl], or Go itself, G5)
    takes it as an empty chunked body followed by a second request.
    [go_fwd_ok] is false: [set_ok] refuses a framing name in [ex]. *)
Definition go_raw_te : qwrite :=
  go_fwd (s2b "b") [] [(s2b "transfer-encoding", s_chunked)] (fun b => [b])
    (s2b "POST") (s2b "/p") [] false (s2b "0" ++ crlf ++ crlf ++ NgxTomcat.cl0_body).

Theorem go_raw_te_smuggles :
  be_stream (be_spec lenient) 3 (qw_bytes go_raw_te) =
    [(s2b "POST", s2b "/p", []); (s2b "GET", s2b "/admin", [])] /\
  go_fwd_ok (s2b "b") [] [(s2b "transfer-encoding", s_chunked)] (s2b "POST") (s2b "/p") [] = false.
Proof. split; vm_compute; reflexivity. Qed.
