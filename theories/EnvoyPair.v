(** * Envoy 1.40.2 in a pair: what it writes upstream, and request smuggling

    [EnvoyReq.v] has Envoy as a receiver.  This file has Envoy as a front
    end (what it writes on an upstream HTTP/1.1 connection), the pair
    theorems with Envoy in front of and behind the other implementations,
    routing by Host along a connection, and the Expect / early-answer
    timing.  Envoy has no code-level model: its reading is the profile
    model of [EnvoyReq.v] and its writer below is read from source.

    Sources (tag v1.40.2): CI = source/common/http/http1/codec_impl.cc,
    CU = source/common/http/conn_manager_utility.cc,
    CM = source/common/http/conn_manager_impl.cc,
    CP = source/common/http/http1/conn_pool.cc,
    UR = source/common/router/upstream_request.cc,
    HU = source/common/http/header_utility.cc.

    The writer [env_fwd]:

    - request line: method, the [:path] Envoy routes on (an absolute-form
      target is already rewritten to its path), "HTTP/1.1"
      ([RequestEncoderImpl::encodeHeaders], CI:445);
    - fields: [:authority] is written as Host, the other fields as they
      are in the header map ([encodeHeadersBase], CI:143).  Before that,
      [mutateRequestHeaders] (CU:120) removed Connection, Upgrade and TE
      (unless the request is an upgrade), Keep-Alive, Proxy-Connection
      and Transfer-Encoding; [ns] is what else is removed (Expect when
      Envoy answers 100-continue itself, CM:1634; [request_headers_to_remove]);
      [ex] is what is added (x-forwarded-proto, x-request-id,
      x-envoy-expected-rq-timeout-ms, [request_headers_to_add]);
    - framing (CI:173-231): a Content-Length in the header map is kept and
      the content follows as is; otherwise, if the request has content to
      come, "transfer-encoding: chunked" is added and each data buffer is
      one chunk ([absl::Hex], lowercase), ended by "0\r\n\r\n"; a
      headers-only request gets "content-length: 0" unless its method has
      no body.  Upgrade requests are never chunk-encoded.

    Approximations, none of which moves a framing field or changes the
    value list of one: Host goes first, the added fields next, the kept
    ones after, the framing field last; TE is removed entirely (Envoy
    keeps "trailers" in it); trailers are not forwarded (the default,
    [enable_trailers] off).

    Results:

    - [env_fwd_is_qser]: when Envoy read the request ([EnvoyReq.EnvReq])
      and the checkable side condition [env_fwd_ok] holds, what it writes
      is a [qser] write of the same method, of the target it routes on,
      and of the content it read; the target may be any visible ASCII.
    - Envoy in front: [pair_env_rfc] (any RFC receiver), [pair_env_ngx],
      [pair_env_hap], [pair_env_tomcat] (the Tomcat class of [NgxTomcat]),
      [pair_env_env] (the Envoy class).
    - Envoy behind: [pair_ngx_env], [pair_hap_env], [pair_pg_env].
    - WebSocket configuration ([upgrade_configs]): Envoy holds the
      payload of an upgrade until the upstream answers 101 (UR:426-445)
      and closes the upstream connection on any other final answer
      (CP:59, "response before request complete"): [pair_env_ws_rfc],
      [pair_env_ws_env].
    - Expect and early answers: Envoy answers 100-continue itself and
      drops Expect ([env_drops_expect]); when the upstream answers before
      the request is written, Envoy closes the upstream connection
      (CP:59): [pair_env_abort]; as a back end, Envoy resets a stream it
      answered early, which closes the connection
      ([EnvoyReq.envoy_be_close]).
    - Routing: Envoy routes each request on its own Host
      ([env_reads_hosts]: an Envoy back end sees, request by request, the
      Host the front end wrote).  As a front end it pools upstream
      connections per upstream host, not per Host value, so requests of
      different Hosts share a connection: a back end that routes a whole
      connection by its first request misroutes ([env_pool_first_routing]).
    - Configurations that smuggle: [env_set_cl_smuggles]
      ([request_headers_to_add] with Content-Length), and
      [env_generic_upgrade_smuggles] (runtime flag
      [http_pause_generic_upgrade_request_body] off). *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Prefix Stream H1Ser FwdSer ReqFwd Pair Ambiguity ReqFwdDev EnvoyReq.
From FvHttp Require XReqLine Schema EnvoyProfile Expect Tunnel NgxTomcat PingoraFwd ConnState Kettle NgxReq.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The writer *)

Definition env_hidden (upg : bool) : list bytes :=
  if upg then [s_host; s_keep_alive; s2b "proxy-connection"; s_transfer_encoding]
  else [s_host; s_connection; s2b "upgrade"; s2b "te"; s_keep_alive; s2b "proxy-connection";
        s_transfer_encoding].

Definition env_fields0 (hostv : bytes) (upg : bool) (ns : list bytes) (ex : list field)
  (fs : list field) : list field :=
  host_hdr hostv :: ex ++ drop_names (env_hidden upg ++ ns) fs.

Definition env_cl0 : field := (s2b "content-length", s2b "0").
Definition env_te : field := (s2b "transfer-encoding", s_chunked).

(** Chunk-encode: no Content-Length is left, the request is not an
    upgrade, and content is to come (the request was chunked, or has
    content). *)
Definition env_chunk_out (upg te_in : bool) (f0 : list field) (body : bytes) : bool :=
  negb upg && is_nil_list (field_values s_content_length f0) && (te_in || negb (is_nil body)).

Definition env_fields (hostv : bytes) (upg : bool) (ns : list bytes) (ex : list field)
  (bodiless te_in : bool) (fs : list field) (body : bytes) : list field :=
  let f0 := env_fields0 hostv upg ns ex fs in
  if env_chunk_out upg te_in f0 body then f0 ++ [env_te]
  else if is_nil_list (field_values s_content_length f0) && negb bodiless && negb upg
  then f0 ++ [env_cl0] else f0.

Definition env_fwd (hostv : bytes) (upg : bool) (ns : list bytes) (ex : list field)
  (bodiless te_in : bool) (part : bytes -> list bytes) (m u : bytes) (fs : list field) (body : bytes)
  : qwrite :=
  mkQw hex m u (env_fields hostv upg ns ex bodiless te_in fs body)
       (if env_chunk_out upg te_in (env_fields0 hostv upg ns ex fs) body then QChunk (part body) [] else QLen)
       body.

(** The checkable side condition: the request line and the written fields
    are well formed (field values may keep CTL octets; the target may be
    any visible ASCII starting with "/"), the added fields are not
    framing fields ([NgxTomcat.set_ok]), and a Content-Length that is
    passed on is one decimal. *)
Definition env_fwd_ok (hostv : bytes) (upg : bool) (ns : list bytes) (ex : list field)
  (m u : bytes) (fs : list field) : bool :=
  let f0 := env_fields0 hostv upg ns ex fs in
  matchb method_r m && ((matchb request_target u && target_ok strict m u) || slash_safe u) &&
  forallb XReqLine.vis_byte u && negb (bytes_eqb m s_CONNECT) &&
  forallb field_ok_ctl f0 && host_ok 1 f0 && NgxTomcat.set_ok ex &&
  match field_values s_content_length f0 with
  | [] => true
  | [v] => matchb content_length v
  | _ => false
  end.

(** ** Field lookup through the writer *)

Lemma fv0_frame hostv upg ns ex fs nm :
  NgxTomcat.set_ok ex = true -> lower nm = nm -> bytes_eqb (s2b "host") nm = false ->
  existsb (bytes_eqb nm) NgxTomcat.framing_names = true ->
  field_values nm (env_fields0 hostv upg ns ex fs) =
  if existsb (bytes_eqb nm) (env_hidden upg ++ ns) then [] else field_values nm fs.
Proof.
  intros Hs Hl Hh Hf. unfold env_fields0.
  rewrite (fv_cons_other nm (host_hdr hostv)) by exact Hh.
  rewrite (NgxTomcat.fv_set ex _ nm Hs Hf). apply PingoraFwd.fv_drop. exact Hl.
Qed.

Lemma fv0_te hostv upg ns ex fs : NgxTomcat.set_ok ex = true ->
  field_values s_transfer_encoding (env_fields0 hostv upg ns ex fs) = [].
Proof.
  intros Hs. rewrite fv0_frame by (exact Hs || reflexivity).
  rewrite existsb_app. destruct upg; reflexivity.
Qed.

Lemma fv0_cl hostv upg ns ex fs : NgxTomcat.set_ok ex = true ->
  field_values s_content_length (env_fields0 hostv upg ns ex fs) =
  if existsb (bytes_eqb s_content_length) (env_hidden upg ++ ns) then [] else field_values s_content_length fs.
Proof. intros Hs. apply fv0_frame; (exact Hs || reflexivity). Qed.

Lemma fv_app nm a b : field_values nm (a ++ b) = field_values nm a ++ field_values nm b.
Proof. unfold field_values. rewrite filter_app, map_app. reflexivity. Qed.

(** ** What [EnvReq] says about the content *)

Lemma ebody_cl minor fs x b x' f v :
  field_values s_content_length fs = [v] -> matches content_length v ->
  EBody minor fs x b x' f -> length b = decimal_value v.
Proof.
  intros Hcl Hc HB.
  inversion HB as [? ? ? _ _ _ _ Hw _ _ _ _ _ | ? n ? ? _ _ _ Hn _ _ Hl | ? _ Hcl0]; subst.
  - rewrite Hcl in Hw. discriminate (Hw ltac:(discriminate)).
  - rewrite Hcl, (cl_elems_single v Hc) in Hn. inversion Hn as [|? ? Hv _]; subst. symmetry. exact Hv.
  - congruence.
Qed.

Lemma ebody_none minor fs x b x' f :
  field_values s_transfer_encoding fs = [] -> field_values s_content_length fs = [] ->
  EBody minor fs x b x' f -> b = [].
Proof.
  intros Hte Hcl HB. inversion HB as [? ? ? Hte' _ _ _ _ _ _ _ _ _ | ? n ? ? _ Hne _ _ _ _ _ | ]; subst.
  - congruence.
  - rewrite Hcl in Hne. exfalso. apply Hne. reflexivity.
  - reflexivity.
Qed.

Lemma env_req_ebody x r x' c : EnvReq x r x' c -> bytes_eqb (req_method r) s_CONNECT = false ->
  exists minor x1 f, EBody minor (req_fields r) x1 (req_body r) x' f.
Proof.
  intros H Hc. inversion H as [? m t maj minor fs x1 body ? forced ? _ _ _ _ Hb _]; subst.
  cbn in Hc |- *. unfold EReqBody in Hb. rewrite Hc in Hb. eauto.
Qed.

Definition te_in (fs : list field) : bool := negb (is_nil_list (field_values s_transfer_encoding fs)).

(** ** The writer is a [qser] *)

Theorem env_fwd_is_qser x r x' c hostv upg ns ex bodiless part u :
  EnvReq x r x' c ->
  env_fwd_ok hostv upg ns ex (req_method r) u (req_fields r) = true ->
  (upg = true -> req_body r = []) ->
  (env_chunk_out upg (te_in (req_fields r)) (env_fields0 hostv upg ns ex (req_fields r)) (req_body r) = true ->
   concat (part (req_body r)) = req_body r) ->
  let w := env_fwd hostv upg ns ex bodiless (te_in (req_fields r)) part (req_method r) u (req_fields r) (req_body r) in
  NgxTomcat.qw_ok_vis w /\ qw_m w = req_method r /\ qw_t w = u /\ qw_body w = req_body r.
Proof.
  intros Hr Hok Hup Hpart w.
  set (m := req_method r) in *. set (fs := req_fields r) in *. set (body := req_body r) in *.
  unfold env_fwd_ok in Hok. set (f0 := env_fields0 hostv upg ns ex fs) in *.
  rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[[[Hm Hu] Hvis] Hcn] Hf0] Hho] Hset] Hcl].
  apply negb_true_iff in Hcn.
  assert (Hte0 : field_values s_transfer_encoding f0 = []) by (apply fv0_te; exact Hset).
  assert (Hset' := Hset). unfold NgxTomcat.set_ok in Hset'. apply andb_true_iff in Hset' as [Hexok _].
  split; [|split; [reflexivity|split; reflexivity]].
  split; [|exact Hvis].
  unfold w, env_fwd. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  split; [exact hex_hx_ok|].
  unfold env_fields. fold f0.
  assert (Hext : forall e, field_ok_ctl e = true -> bytes_eqb (lower (fst e)) s_host = false ->
            qser_ok_dev m u (f0 ++ [e]) = true).
  { intros e He Hh. unfold qser_ok_dev. rewrite Hm, Hu, forallb_app, Hf0. cbn [forallb]. rewrite He.
    assert (Eh : field_values s_host (f0 ++ [e]) = field_values s_host f0).
    { rewrite fv_app. unfold field_values at 2. cbn [filter]. rewrite Hh. cbn [map]. apply app_nil_r. }
    unfold host_ok in *. rewrite Eh, Hho, Hcn. reflexivity. }
  assert (Hplain : qser_ok_dev m u f0 = true).
  { unfold qser_ok_dev. rewrite Hm, Hu, Hf0, Hho, Hcn. reflexivity. }
  destruct (env_chunk_out upg (te_in fs) f0 body) eqn:Ech.
  - pose proof Ech as Ech'. split; [apply Hext; reflexivity|]. cbn [qfr_ok qw_fs qw_fr qw_body qw_m qw_t qw_hx].
    unfold env_chunk_out in Ech. rewrite !andb_true_iff in Ech. destruct Ech as [[_ Hcl0] _].
    apply is_nil_list_true in Hcl0.
    rewrite !fv_app, Hte0, Hcl0. split; [reflexivity|]. split; [reflexivity|].
    split; [apply Hpart; reflexivity|reflexivity].
  - destruct (field_values s_content_length f0) as [|v [|v' vs]] eqn:Ecl; [| |discriminate Hcl].
    + (* no Content-Length is passed on: there is no content *)
      assert (Hb : body = []).
      { destruct upg; [exact (Hup eq_refl)|].
        unfold env_chunk_out in Ech. rewrite Ecl in Ech. cbn [negb is_nil_list andb] in Ech.
        apply orb_false_iff in Ech as [_ Hb]. destruct body; [reflexivity|discriminate Hb]. }
      cbn [is_nil_list andb].
      destruct (negb bodiless && negb upg).
      * split; [apply Hext; reflexivity|]. cbn [qfr_ok qw_fs qw_fr qw_body qw_m qw_t qw_hx].
        rewrite !fv_app, Hte0, ?Ecl, Hb. split; [reflexivity|]. unfold cl_ok. rewrite fv_app, ?Ecl. reflexivity.
      * split; [exact Hplain|]. cbn [qfr_ok qw_fs qw_fr qw_body qw_m qw_t qw_hx]. rewrite Hte0. split; [reflexivity|].
        unfold cl_ok. rewrite ?Ecl, Hb. reflexivity.
    + (* one Content-Length, the client's, passed on *)
      cbn [is_nil_list andb]. split; [exact Hplain|]. cbn [qfr_ok qw_fs qw_fr qw_body qw_m qw_t qw_hx]. rewrite Hte0. split; [reflexivity|].
      apply matchb_spec in Hcl as Hc.
      assert (Hfs : field_values s_content_length fs = [v]).
      { pose proof (fv0_cl hostv upg ns ex fs Hset) as E. fold f0 in E. rewrite Ecl in E.
        destruct (existsb _ _); [discriminate E|symmetry; exact E]. }
      destruct (env_req_ebody x r x' c Hr Hcn) as (minor & x1 & f & HB).
      pose proof (ebody_cl minor fs x1 body x' f v Hfs Hc HB) as Hl.
      unfold cl_ok. rewrite ?Ecl, ?Hcl, Hl, Nat.eqb_refl. reflexivity.
Qed.

(** ** Envoy in front *)

Definition env_front (w : qwrite) : Prop :=
  exists x r x' c hostv upg ns ex bodiless part u,
    EnvReq x r x' c /\
    w = env_fwd hostv upg ns ex bodiless (te_in (req_fields r)) part (req_method r) u (req_fields r) (req_body r) /\
    env_fwd_ok hostv upg ns ex (req_method r) u (req_fields r) = true /\
    (upg = true -> req_body r = []) /\
    (env_chunk_out upg (te_in (req_fields r)) (env_fields0 hostv upg ns ex (req_fields r)) (req_body r) = true ->
     concat (part (req_body r)) = req_body r).

Lemma env_front_ok w : env_front w -> NgxTomcat.qw_ok_vis w.
Proof.
  intros (x & r & x' & c & hostv & upg & ns & ex & bodiless & part & u & Hr & -> & Hok & Hup & Hp).
  exact (proj1 (env_fwd_is_qser x r x' c hostv upg ns ex bodiless part u Hr Hok Hup Hp)).
Qed.

Lemma vis_dev w : NgxTomcat.qw_ok_vis w -> qw_ok_dev w.
Proof. intros [H _]. exact H. Qed.

(** Every RFC profile is faithful on writes with visible targets: an RFC
    reading is a [XReq] reading with no deviation, and
    [NgxTomcat.xreq_write_vis] fixes it. *)
Lemma faithful_vis_spec q : faithful_on NgxTomcat.qw_ok_vis (be_spec q).
Proof.
  split; [unfold be_spec; rewrite spec_nil; reflexivity|].
  intros w y Hw. unfold be_spec.
  destruct (spec q (qw_bytes w ++ y)) as [r rest c| |] eqn:E; try exact I.
  apply spec_accept in E. apply (proj2 (XReqLine.xreq_rfc_iff _ _ _ _ _)) in E.
  assert (Hrx : NgxTomcat.only_rx XReqLine.rfc_rldev) by (intros d []).
  destruct (NgxTomcat.xreq_write_vis _ _ _ _ _ _ _ Hrx Hw E) as (-> & -> & -> & ->). auto.
Qed.

Theorem pair_env_rfc q fuel ws :
  Forall env_front ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on NgxTomcat.qw_ok_vis); [apply faithful_vis_spec|].
  eapply Forall_impl; [|exact H]. exact env_front_ok.
Qed.

Theorem pair_env_ngx lim fuel ws :
  Forall env_front ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on qw_ok_dev); [apply faithful_dev_ngx|].
  eapply Forall_impl; [|exact H]. intros w Hw. exact (vis_dev _ (env_front_ok _ Hw)).
Qed.

Theorem pair_env_hap fuel ws :
  Forall env_front ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on qw_ok_dev); [apply faithful_dev_hap|].
  eapply Forall_impl; [|exact H]. intros w Hw. exact (vis_dev _ (env_front_ok _ Hw)).
Qed.

Theorem pair_env_tomcat be fuel ws :
  NgxTomcat.tomcat_be be -> Forall env_front ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis).
  - apply (NgxTomcat.tc_faithful_vis _ _ NgxTomcat.only_rx_default). exact Hb.
  - eapply Forall_impl; [|exact H]. exact env_front_ok.
Qed.

Theorem pair_env_env be fuel ws :
  envoy_be be -> Forall env_front ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply envoy_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact env_front_ok.
Qed.

(** ** Envoy behind *)

(** nginx in front, with [proxy_set_header] lines that leave the framing
    headers alone, and targets of any visible ASCII. *)
Theorem pair_ngx_env be fuel ws :
  envoy_be be -> Forall NgxTomcat.ngx_front_vis ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply envoy_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact NgxTomcat.ngx_front_vis_ok.
Qed.

(** HAProxy in front, forwarding visible targets. *)
Theorem pair_hap_env be fuel ws :
  envoy_be be -> Forall (fun w => hap_front_dev w /\ forallb XReqLine.vis_byte (qw_t w) = true) ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply envoy_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. intros w [Hw Hv]. split; [exact (hap_front_dev_ok w Hw)|exact Hv].
Qed.

(** Pingora in front. *)
Theorem pair_pg_env be fuel ws :
  envoy_be be -> Forall PingoraFwd.pg_front ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close NgxTomcat.qw_ok_vis); [apply envoy_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. intros w Hw.
  exact (qw_ok_ctl_vis w (qw_ok_ctl_wider w (PingoraFwd.pg_front_ok w Hw))).
Qed.

(** nginx in front with the WebSocket configuration, Envoy behind.  Envoy's
    codec hands the bytes after an upgrade request to the upgrade stream,
    so its tunnel starts at the boundary ([Tunnel.be_ustream]). *)
Theorem pair_ngx_ws_env be status fuel ws z :
  envoy_be be -> Forall NgxTomcat.ngx_front_set ws ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) = Some tun ->
       tun = z \/ tun = []).
Proof.
  intros Hb H. apply (NgxTomcat.tunnel_agree_close NgxTomcat.qw_ok_vis); [apply envoy_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. intros w Hw. exact (qw_ok_ctl_vis w (NgxTomcat.ngx_front_set_ok w Hw)).
Qed.

(** ** The WebSocket configuration, Envoy in front *)

(** A WebSocket upgrade's payload waits for the upstream's 101 (UR:426),
    and so does a generic upgrade's with the default runtime flag
    [http_pause_generic_upgrade_request_body]: Envoy tunnels after a 101
    only.  The back end reads a prefix of the forwarded requests and its
    tunnel is the client's bytes (or nothing). *)
Lemma faithful_close_of P be : faithful_on P be -> Expect.faithful_close_on P be.
Proof.
  intros [Hn Hf]. split; [exact Hn|]. intros w y Hw. specialize (Hf w y Hw).
  destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|]; [|exact I].
  destruct Hf as (-> & -> & -> & ->). auto.
Qed.

Theorem pair_env_ws_rfc q status fuel ws z :
  Forall env_front ws ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (Tunnel.be_ustream (be_spec q) status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (Tunnel.be_ustream (be_spec q) status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) = Some tun ->
       tun = z \/ tun = []).
Proof.
  intros H. apply (NgxTomcat.tunnel_agree_close NgxTomcat.qw_ok_vis);
    [apply faithful_close_of, faithful_vis_spec|].
  eapply Forall_impl; [|exact H]. exact env_front_ok.
Qed.

Theorem pair_env_ws_env be status fuel ws z :
  envoy_be be -> Forall env_front ws ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) = Some tun ->
       tun = z \/ tun = []).
Proof.
  intros Hb H. apply (NgxTomcat.tunnel_agree_close NgxTomcat.qw_ok_vis); [apply envoy_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact env_front_ok.
Qed.

(** ** Expect and early answers *)

(** With [proxy_100_continue] off (the default) Envoy answers
    100-continue itself and removes Expect (CM:1634): put "expect" in
    [ns], and the forwarded request carries only the Expect values Envoy
    was configured to add. *)
Lemma env_drops_expect hostv upg ns ex bodiless te part m u fs body :
  existsb (bytes_eqb (s2b "expect")) ns = true ->
  field_values (s2b "expect") (qw_fs (env_fwd hostv upg ns ex bodiless te part m u fs body)) =
    field_values (s2b "expect") ex.
Proof.
  intros H. unfold env_fwd. cbn [qw_fs]. unfold env_fields. cbv zeta.
  assert (E0 : field_values (s2b "expect") (env_fields0 hostv upg ns ex fs) = field_values (s2b "expect") ex).
  { unfold env_fields0. rewrite fv_cons_other by reflexivity.
    rewrite fv_app, PingoraFwd.fv_drop by reflexivity. rewrite existsb_app, H, orb_true_r. apply app_nil_r. }
  destruct (env_chunk_out upg te (env_fields0 hostv upg ns ex fs) body);
    [|destruct (is_nil_list (field_values s_content_length (env_fields0 hostv upg ns ex fs)) && negb bodiless && negb upg)];
    rewrite ?fv_app, E0; try reflexivity; apply app_nil_r.
Qed.

(** An RFC receiver reads nothing from a strict prefix of a write it reads
    exactly. *)
Lemma spec_prefix_none_on (P : qwrite -> Prop) q w a s :
  faithful_on P (be_spec q) -> P w -> qw_bytes w = a ++ s -> s <> [] -> be_spec q a = None.
Proof.
  intros [_ Hf] Hw Ha Hs. unfold be_spec.
  destruct (spec q a) as [r rest c| |] eqn:E; try reflexivity.
  exfalso. apply (spec_prefix_accept q a s) in E.
  specialize (Hf w [] Hw).
  unfold be_spec in Hf. rewrite app_nil_r, Ha, E in Hf.
  destruct Hf as (_ & _ & _ & Hr). apply (f_equal (@length _)) in Hr.
  rewrite length_app in Hr. destruct s; [congruence|cbn in Hr; lia].
Qed.

Theorem abort_then_close_on (P : qwrite -> Prop) q fuel : forall ws w a s,
  faithful_on P (be_spec q) -> Forall P ws -> P w -> qw_bytes w = a ++ s -> s <> [] ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws ++ a) = map qw_view (firstn k ws).
Proof.
  induction fuel as [|fuel IH]; intros ws w a s HF Hws Hw Ha Hs.
  - exists 0. split; [lia|reflexivity].
  - destruct ws as [|w1 ws].
    + exists 0. split; [lia|]. cbn [qstream flat_map app be_stream].
      rewrite (spec_prefix_none_on P q w a s HF Hw Ha Hs). reflexivity.
    + inversion Hws as [|? ? Hw1 Hws']; subst.
      pose proof HF as [_ Hf].
      cbn [qstream flat_map]. rewrite <- app_assoc. cbn [be_stream].
      pose proof (Hf w1 (flat_map qw_bytes ws ++ a) Hw1) as Hstep.
      destruct (be_spec q (qw_bytes w1 ++ flat_map qw_bytes ws ++ a)) as [[[[m t] b] r]|] eqn:E.
      * destruct Hstep as (-> & -> & -> & ->).
        destruct (IH ws w a s HF Hws' Hw Ha Hs) as (k & Hk & Hrec).
        exists (S k). split; [cbn; lia|]. cbn [firstn map]. unfold qw_view.
        unfold qstream in Hrec. rewrite Hrec. reflexivity.
      * exists 0. split; [lia|reflexivity].
Qed.

(** Envoy sees the upstream's final answer before it has written the
    whole request, stops writing it, and closes the upstream connection
    (CP:59, "response before request complete").  The back end reads a
    prefix of the complete requests.  Because Envoy removes Expect and
    answers 100-continue itself, the abort-and-reuse shape
    ([Expect.abort_then_reuse_desyncs]) has no input through Envoy. *)
Theorem pair_env_abort q fuel ws w a s :
  Forall env_front ws -> env_front w -> qw_bytes w = a ++ s -> s <> [] ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws ++ a) = map qw_view (firstn k ws).
Proof.
  intros Hws Hw Ha Hs.
  apply (abort_then_close_on NgxTomcat.qw_ok_vis q fuel ws w a s (faithful_vis_spec q));
    [|exact (env_front_ok _ Hw)|exact Ha|exact Hs].
  eapply Forall_impl; [|exact Hws]. exact env_front_ok.
Qed.

(** ** Routing *)

(** Envoy behind: it reads requests one after another off a connection
    and routes each on its own Host ([:authority]). *)
Inductive EnvReads : bytes -> list request -> Prop :=
| ERs_nil x : EnvReads x []
| ERs_cons x r x' c rs : EnvReq x r x' c -> (c = true -> rs = []) -> EnvReads x' rs -> EnvReads x (r :: rs).

Lemma env_req_nil r x' c : ~ EnvReq [] r x' c.
Proof.
  intros H. inversion H; subst.
  match goal with Hh : EHead _ _ _ _ |- _ => destruct Hh as (x0 & c0 & x2 & Hl & Hp & _) end.
  assert (Hne : forall c y, pline env_p PStart [] <> LOk c y)
    by (intros c1 y; unfold pline, line; destruct (bare_lf _ _), (bare_cr _ _); cbn; discriminate).
  inversion Hl; subst;
    match goal with Hx : pline _ _ [] = LOk _ _ |- _ => exact (Hne _ _ Hx) end.
Qed.

Definition w_host (w : qwrite) : bytes := hd [] (field_values s_host (qw_fs w)).

Theorem env_reads_hosts : forall ws rs,
  Forall NgxTomcat.qw_ok_vis ws -> EnvReads (qstream ws) rs ->
  length rs <= length ws /\ ConnState.route_each rs = map w_host (firstn (length rs) ws).
Proof.
  intros ws rs Hws H. remember (qstream ws) as x eqn:Ex. revert ws Hws Ex.
  induction H as [x|x r x' c rs Hr _ _ IH]; intros ws Hws Ex.
  - split; [cbn; lia|reflexivity].
  - destruct ws as [|w ws]; [subst; destruct (env_req_nil _ _ _ Hr)|].
    inversion Hws as [|? ? Hw Hws']; subst.
    unfold qstream in Hr. cbn [flat_map] in Hr.
    destruct (env_write w _ r x' c Hw Hr) as (_ & _ & Hf & _ & ->).
    destruct (IH ws Hws' eq_refl) as [Hl Hroute].
    split; [cbn; lia|]. cbn [length firstn map ConnState.route_each].
    unfold ConnState.route_each in Hroute. rewrite Hroute.
    unfold ConnState.host_of, w_host. rewrite Hf. reflexivity.
Qed.

(** Envoy in front: the upstream connection pool is per upstream host
    (and protocol), not per Host value (CP, [ConnPoolImplBase]), so two
    requests with Hosts "a" and "b" routed to one cluster share a
    connection.  A back end that routes a whole connection by its first
    request sends the second one to "a". *)
Definition env_w (hostv t : bytes) : qwrite :=
  env_fwd hostv false [] [] true false (fun b => [b]) (s2b "GET") t [host_hdr hostv] [].

Theorem env_pool_first_routing :
  env_fwd_ok (s2b "a") false [] [] (s2b "GET") (s2b "/a") [host_hdr (s2b "a")] = true /\
  env_fwd_ok (s2b "b") false [] [] (s2b "GET") (s2b "/b") [host_hdr (s2b "b")] = true /\
  ConnState.route_each (fst (stream strict (qstream [env_w (s2b "a") (s2b "/a"); env_w (s2b "b") (s2b "/b")]))) =
    [s2b "a"; s2b "b"] /\
  ConnState.route_first (fst (stream strict (qstream [env_w (s2b "a") (s2b "/a"); env_w (s2b "b") (s2b "/b")]))) =
    [s2b "a"; s2b "a"].
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** Configurations that smuggle *)

(** [request_headers_to_add] may set Content-Length
    ([HeaderUtility::isModifiableHeader] refuses only pseudo-headers and
    Host).  With "content-length: 0" (overwriting the client's) on a
    POST whose content is a complete request, the encoder keeps the
    configured Content-Length and writes the content after it; the back
    end reads the content as a second request.  [env_fwd_ok] is false:
    [set_ok] refuses framing names in [ex]. *)
Definition env_set_cl : qwrite :=
  env_fwd (s2b "b") false [s_content_length] [(s2b "content-length", s2b "0")] false false (fun b => [b])
    (s2b "POST") (s2b "/p")
    [host_hdr (s2b "b"); (s2b "Content-Length", s2b "32")] NgxTomcat.cl0_body.

Theorem env_set_cl_smuggles :
  be_stream (be_spec strict) 3 (qw_bytes env_set_cl) =
    [(s2b "POST", s2b "/p", []); (s2b "GET", s2b "/admin", [])] /\
  be_stream (be_spec env_p) 3 (qw_bytes env_set_cl) =
    [(s2b "POST", s2b "/p", []); (s2b "GET", s2b "/admin", [])] /\
  env_fwd_ok (s2b "b") false [s_content_length] [(s2b "content-length", s2b "0")] (s2b "POST") (s2b "/p")
    [host_hdr (s2b "b"); (s2b "Content-Length", s2b "32")] = false.
Proof. split; [|split]; vm_compute; reflexivity. Qed.

(** With the runtime flag [http_pause_generic_upgrade_request_body] off
    (a [RUNTIME_GUARD], so on by default:
    source/common/runtime/runtime_features.cc:111), Envoy writes the
    payload of a non-WebSocket
    upgrade right after the request, before any answer
    ([Tunnel.ftun_on_request]).  A back end that refuses the upgrade
    (426) reads the payload as a request Envoy never forwarded. *)
Definition env_upg_fs : list field :=
  [host_hdr (s2b "a"); (s2b "Connection", s2b "Upgrade"); (s2b "Upgrade", s2b "foo")].

Definition env_upg : qwrite :=
  env_fwd (s2b "a") true [] [] true false (fun b => [b]) (s2b "GET") (s2b "/u") env_upg_fs [].

Theorem env_generic_upgrade_smuggles :
  env_fwd_ok (s2b "a") true [] [] (s2b "GET") (s2b "/u") env_upg_fs = true /\
  fst (Tunnel.be_ustream (be_spec strict) Tunnel.refuse 3
         (Tunnel.fwd_conn Tunnel.ftun_on_request Tunnel.refuse [env_upg] Kettle.w_prefix)) =
    [(s2b "GET", s2b "/u", []); (s2b "GET", s2b "/evil", [])] /\
  Tunnel.fwd_reqs Tunnel.ftun_on_request Tunnel.refuse [env_upg] = [env_upg].
Proof. split; [|split]; vm_compute; reflexivity. Qed.
