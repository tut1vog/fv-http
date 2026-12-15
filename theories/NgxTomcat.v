(** * nginx and Apache Tomcat as a pair: request smuggling

    Tomcat is written in Java and has no code-level model here: there is
    no Java-to-Rocq channel like VST for nginx and HAProxy.  What exists
    is the profile of [TomcatProfile.v] (read from the 11.0.30 source and
    checked on about 2300 payloads, [docs/tomcat-profile.md]) and the
    request-line deviation vocabulary of [XReqLine.v].  This file proves
    the pair theorems against that profile-level model.  The conclusions
    hold for Tomcat to the extent the profile describes it.

    The Tomcat model.  Tomcat's own reading of one request is
    [XReqLine.XReq tomcat_rldev tomcat_profile]: the RFC choices of
    [tomcat_profile] (bare LF, lenient request line, obs-fold unfolded,
    TE with CL read as chunked and closed, ...) plus its two request-line
    deviations, D1 (a bare CR before the request line is skipped,
    [SkipBareCr]) and D2 (HTTP/0.9, [Http09]).  A Tomcat back end is any
    function [tomcat_be] that only ever takes what that relation allows,
    and after a request either goes on at the boundary or closes.  The
    class is wide on purpose:

    - every limit of [Schema.tomcat_limits] (505, 417, Host syntax,
      Catalina's URI checks, chunk-size digits, header sizes, ...) only
      rejects, so it fits;
    - D3 (HTTP/1.0 absolute-form overrides Host) only accepts more
      HTTP/1.0 requests, which nginx never writes (it writes HTTP/1.1);
    - D4 and gap G5 (the body is read lazily: the application may answer
      before reading it, Tomcat then swallows up to [maxSwallowSize] or
      closes the connection) are the "goes on at the boundary or closes"
      choice; [tomcat_be_eclose] puts [Expect.be_eclose] in the class;
    - [maxKeepAliveRequests], [Connection: close], an error: a close.

    Results, nginx in front ([Pair.ngx_fwd], with [proxy_set_header]
    lines on top, [ngx_fwd_set]):

    - [xreq_write]: on a forwarded request D1 and D2 cannot fire: Tomcat's
      deviated reading of nginx's bytes is the RFC reading of its profile.
    - [tomcat_faithful]: every Tomcat back end reads a forwarded request
      exactly, and stops at its end (or closes).
    - [pair_ngx_tomcat]: default and keep-alive configurations, any extra
      headers that are not framing headers.
    - [pair_ngx_ws_tomcat]: WebSocket configuration; nginx tunnels only
      after a 101 (and closes the upstream connection on a 101 it does not
      tunnel), Tomcat switches exactly on the 101 it sends.
    - [pair_ngx_tomcat_abort]: nginx stops sending a request body after
      an early answer and does not reuse the connection.
    - [ngx_set_cl_smuggles]: where it fails: [proxy_set_header
      Content-Length] with a value that is not the body length.
    - [tc_d1_witness], [tc_d2_witness]: the two deviations do move the
      start or end of a request on input nginx never writes.
    - [xreq_write_vis], [pair_ngx_tomcat_vis], [pair_ngx_tomcat_relaxed]:
      targets beyond RFC 3986 (visible ASCII), default Tomcat and Tomcat
      with [relaxedPathChars] / [relaxedQueryChars] ([TargetExtraBytes]).

    Tomcat in front ([pair_tomcat_ngx], [tomcat_app_cl_mismatch]): Tomcat
    is not a proxy; a web application on it that forwards requests writes
    them through an HTTP client, and only the framing it writes counts. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  H1Ser FwdSer ReqFwd Pair Ambiguity ReqFwdDev Downgrade.
From FvHttp Require XReqLine Schema TomcatProfile Expect Tunnel NgxReqLine HapReqLine
  LlhttpReq CurlRespFull.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The Tomcat reader *)

Definition tomcat_rldev : XReqLine.RLDev :=
  XReqLine.mkRLDev Schema.tomcat_lead_dev Schema.tomcat_reqline_dev.

(** Tomcat's request-line deviations are [Http09] alone. *)
Definition only09 (dv : XReqLine.RLDev) : Prop :=
  forall d, In d (XReqLine.rl_devs dv) -> d = Http09.

Lemma tomcat_only09 : only09 tomcat_rldev.
Proof. intros d [<-|[]]. reflexivity. Qed.

Definition TcReq (x : bytes) (r : request) (x' : bytes) (c : bool) : Prop :=
  XReqLine.XReq tomcat_rldev TomcatProfile.tomcat_profile x r x' c.

(** ** On a forwarded request the deviations do not fire *)

Lemma nosep_target : alpha_ok nosep request_target = true.
Proof. vm_compute. reflexivity. Qed.

Lemma nosep_nocrlf : forall b, nosep b = true -> HapReqLine.nocrlf b = true.
Proof. byte_fact. Qed.

Lemma nosep_sp : nosep SP = false. Proof. reflexivity. Qed.

(** A first byte that is not CR or LF: nothing before the request line is
    skipped, by the RFC or by D1. *)
Lemma lead_none dv p x x0 : XReqLine.XLead dv p x x0 ->
  forall b x', x = b :: x' -> nosep b = true -> x0 = x.
Proof.
  intros H. destruct H as [x|x x1 x2 _ E _|x1 x2 _ _]; intros b x' Ex Hb.
  - reflexivity.
  - subst x. destruct (CurlRespFull.pline_nil _ _ _ _ E) as (raw & Es & Hr).
    apply split_lf_spec in Es as [Es _].
    destruct Hr as [->| ->]; cbn in Es; injection Es as -> _; discriminate Hb.
  - injection Ex as <- _. discriminate Hb.
Qed.

Lemma xrl_only09 dv p c rl : only09 dv -> XReqLine.XReqLine dv p c rl -> ReqLine p c rl.
Proof.
  intros H09 [c0 rl0 Hr|m t v ver Hm Ht Hv]; [exact Hr|].
  destruct Ht as [Ht|[Hin _]]; [|discriminate (H09 _ Hin)].
  destruct Hv as [[Hv ->]|[Hin _]]; [|discriminate (H09 _ Hin)].
  apply RL_strict; assumption.
Qed.

Lemma xtarget_ok_only09 dv p m t : only09 dv -> XReqLine.xtarget_ok dv p m t -> target_ok p m t = true.
Proof.
  intros H09 [H|[[Hin _]|[Hin _]]]; [exact H|discriminate (H09 _ Hin)|discriminate (H09 _ Hin)].
Qed.

Lemma Forall_nosep_nocrlf u : Forall (fun b => nosep b = true) u -> HapReqLine.all HapReqLine.nocrlf u.
Proof. intros H. unfold HapReqLine.all. eapply Forall_impl; [|exact H]. exact nosep_nocrlf. Qed.

Lemma Forall_nosep_sp u : Forall (fun b => nosep b = true) u -> Forall (fun b => byte_eqb b SP = false) u.
Proof.
  intros H. eapply Forall_impl; [|exact H]. intros b Hb.
  unfold nosep in Hb. apply negb_true_iff in Hb. rewrite !orb_false_iff in Hb. tauto.
Qed.

Lemma http11_nosep : Forall (fun b => nosep b = true) s_HTTP11.
Proof. repeat constructor. Qed.

(** The proof looks only at the request line of the write: the method
    and the target in the strict grammar.  [NgxH2Pair] uses that form for
    writes whose field values are not trimmed. *)
Theorem xreq_write_mt dv p w y r y' c :
  only09 dv -> matches method_r (qw_m w) /\ matches request_target (qw_t w) ->
  XReqLine.XReq dv p (qw_bytes w ++ y) r y' c ->
  Req p (qw_bytes w ++ y) r y' c.
Proof.
  intros H09 [Hm Ht] HX.
  destruct w as [hx m t fs fr body]. unfold qw_bytes in *. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (method_nosep m Hm) as [Hne Hmn].
  pose proof (alpha_ok_sound _ _ _ nosep_target Ht) as Htn.
  assert (Hline : HapReqLine.all HapReqLine.nocrlf (m ++ SP :: t ++ SP :: s_HTTP11)).
  { unfold HapReqLine.all. apply Forall_app. split; [exact (Forall_nosep_nocrlf _ Hmn)|].
    constructor; [reflexivity|]. apply Forall_app. split; [exact (Forall_nosep_nocrlf _ Htn)|].
    constructor; [reflexivity|exact (Forall_nosep_nocrlf _ http11_nosep)]. }
  rewrite qser_wline in HX |- *. set (R := qrest hx fs fr body y) in *.
  assert (Ew : wline m t R = (m ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF :: R).
  { unfold wline. rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity. }
  destruct m as [|b m0]; [congruence|].
  assert (Hb : nosep b = true) by (inversion Hmn; assumption).
  inversion HX as [x0 m' t' maj minor fs' x1 body' tr x'' forced cl Hh Hmaj Ht' Hho Hco Hb' Hc
                  |x0 x00 m' t' x1 Hin HL E Hm' Ht' Htok]; subst.
  - destruct Hh as (x0 & c0 & x1' & HL & E & Hr & Hf).
    rewrite (lead_none _ _ _ _ HL b _ eq_refl Hb) in E.
    eapply R_intro; [eapply H_start; [exact E|exact (xrl_only09 _ _ _ _ H09 Hr)|exact Hf]
                    |reflexivity|exact (xtarget_ok_only09 _ _ _ _ H09 Ht')|exact Hho|exact Hco|exact Hb'|exact Hc].
  - exfalso.
    rewrite (lead_none _ _ _ _ HL b _ eq_refl Hb) in E.
    unfold pline in E. rewrite Ew in E.
    destruct (LlhttpReq.line_any _ _ _ _ Hline _ _ E) as [Ec _].
    destruct (method_nosep m' Hm') as [_ Hmn'].
    destruct (first_sep (fun c => byte_eqb c SP) m' (b :: m0) SP SP t' (t ++ SP :: s_HTTP11)
                (Forall_nosep_sp _ Hmn') (Forall_nosep_sp _ Hmn) eq_refl eq_refl Ec) as (_ & _ & ->).
    destruct Ht' as [Ht'|[Hin' _]]; [|discriminate (H09 _ Hin')].
    pose proof (alpha_ok_sound _ _ _ nosep_target Ht') as Hn.
    apply Forall_app in Hn as [_ Hn]. inversion Hn. discriminate.
Qed.

Theorem xreq_write dv p w y r y' c :
  only09 dv -> qw_ok_ctl w -> XReqLine.XReq dv p (qw_bytes w ++ y) r y' c ->
  Req p (qw_bytes w ++ y) r y' c.
Proof.
  intros H09 (Hx & Hok & Hfr). apply (xreq_write_mt dv p w y r y' c H09).
  unfold qser_ok_ctl in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[Hm Ht] _] _] _] _]. split; apply matchb_spec; assumption.
Qed.

(** The converse direction holds on every input: an RFC reading is a
    deviated reading. *)
Lemma head_xhead dv p x rl fs x' : Head p x rl fs x' -> XReqLine.XHead dv p x rl fs x'.
Proof.
  induction 1 as [x x1 rl fs x' Hs E _ (x0 & c & x2 & HL & E' & Hr & Hf)|x c x1 rl fs x' E Hr Hf].
  - exists x0, c, x2. split; [|split; [exact E'|split; assumption]].
    eapply XReqLine.XL_empty; eassumption.
  - exists x, c, x1. split; [apply XReqLine.XL_none|split; [exact E|split; [apply XReqLine.XRL_rfc; exact Hr|exact Hf]]].
Qed.

Lemma req_xreq dv p x r x' c : Req p x r x' c -> XReqLine.XReq dv p x r x' c.
Proof.
  intros [x0 m t maj minor fs x1 body tr x0' forced cl Hh Hm Ht Hho Hco Hb Hc].
  eapply XReqLine.XR_intro; try eassumption.
  - apply head_xhead. exact Hh.
  - left. exact Ht.
Qed.

(** ** The class of Tomcat back ends *)

Definition tomcat_be (be : backend) : Prop :=
  be [] = None /\
  forall x m t b r, be x = Some (m, t, b, r) ->
    exists rq r0 c, TcReq x rq r0 c /\
      req_method rq = m /\ req_target rq = t /\ req_body rq = b /\ (r = r0 \/ r = []).

(** The profile's executable reader is one; so is the early answer that
    closes ([Expect.be_eclose]): D4, G5 and [maxSwallowSize]. *)
Lemma tomcat_be_spec : tomcat_be (be_spec TomcatProfile.tomcat_profile).
Proof.
  split; [unfold be_spec; rewrite spec_nil; reflexivity|].
  intros x m t b r. unfold be_spec.
  destruct (spec _ x) as [rq rest c| |] eqn:E; try discriminate.
  intros H. injection H as <- <- <- <-. apply spec_accept in E.
  exists rq, rest, c. split; [apply req_xreq; exact E|auto].
Qed.

Lemma tomcat_be_eclose early : tomcat_be (Expect.be_eclose early TomcatProfile.tomcat_profile).
Proof.
  destruct tomcat_be_spec as [Hn Hs]. split.
  - unfold Expect.be_eclose. rewrite Hn. reflexivity.
  - intros x m t b r. unfold Expect.be_eclose.
    destruct (be_spec _ x) as [[[[m0 t0] b0] r0]|] eqn:E; [|discriminate].
    destruct (Hs _ _ _ _ _ E) as (rq & r1 & c & Hq & Hm & Ht & Hb & Hr).
    destruct (early m0 t0); intros H; injection H as <- <- <- <-;
      exists rq, r1, c; repeat split; auto; destruct Hr; auto.
Qed.

(** Every Tomcat back end reads a forwarded request exactly. *)
Theorem tomcat_faithful be : tomcat_be be -> Expect.faithful_close_on qw_ok_ctl be.
Proof.
  intros [Hn Hb]. split; [exact Hn|]. intros w y Hw.
  destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|] eqn:E; [|exact I].
  destruct (Hb _ _ _ _ _ E) as (rq & r0 & c & Hq & <- & <- & <- & Hr).
  apply (xreq_write _ _ _ _ _ _ _ tomcat_only09 Hw) in Hq.
  destruct w as [hx m t fs fr body]. destruct Hw as (Hx & Hok & Hfr).
  unfold qw_bytes in Hq. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (req_unique _ _ _ _ _ _ _ _ _ Hq (qser_roundtrip_ctl hx m t fs fr body y Hx Hok Hfr))
    as ((Hm & Ht & _ & _ & Hbd & _) & ->).
  cbn in Hm, Ht, Hbd. auto.
Qed.

(** ** nginx's writer with [proxy_set_header] lines

    [proxy_set_header] adds fields in front of the client's.  The value
    of [Host] is already the [hostv] parameter of [Pair.ngx_fwd]
    ([proxy_set_header Host $host] picks it).  Any other header is
    allowed if it is a valid field (CTL octets retained) and is not one of
    the two framing headers: an empty [Connection ""] is not sent at all
    (the keep-alive configuration), [Connection: close], [Connection:
    upgrade] with [Upgrade: $http_upgrade] (the WebSocket configuration),
    [X-Forwarded-For] and the like are all in. *)

Definition framing_names : list bytes := [s_host; s_content_length; s_transfer_encoding].

Definition set_ok (ex : list field) : bool :=
  forallb field_ok_ctl ex &&
  forallb (fun f => negb (existsb (bytes_eqb (lower (fst f))) framing_names)) ex.

Definition ngx_fwd_set (ex : list field) hostv buffering part m t fs chunked body : qwrite :=
  let w := ngx_fwd hostv buffering part m t fs chunked body in
  mkQw (qw_hx w) (qw_m w) (qw_t w) (ex ++ qw_fs w) (qw_fr w) (qw_body w).

Definition ngx_front_set (w : qwrite) : Prop :=
  exists ex hostv buffering part m t fs chunked body,
    w = ngx_fwd_set ex hostv buffering part m t fs chunked body /\
    set_ok ex = true /\
    ngx_front_ctl (ngx_fwd hostv buffering part m t fs chunked body).

Lemma fv_set ex fs nm : set_ok ex = true -> existsb (bytes_eqb nm) framing_names = true ->
  field_values nm (ex ++ fs) = field_values nm fs.
Proof.
  intros Hs Hnm. apply andb_true_iff in Hs as [_ Hs].
  induction ex as [|f ex IH]; [reflexivity|]. cbn [forallb] in Hs.
  apply andb_true_iff in Hs as [Hf Hs]. cbn [app].
  rewrite fv_cons_other; [exact (IH Hs)|].
  destruct (bytes_eqb (lower (fst f)) nm) eqn:E; [|reflexivity].
  apply bytes_eqb_eq in E. rewrite E, Hnm in Hf. discriminate.
Qed.

Lemma ngx_front_set_ok w : ngx_front_set w -> qw_ok_ctl w.
Proof.
  intros (ex & hostv & buffering & part & m & t & fs & chunked & body & -> & Hs & Hc).
  destruct (ngx_front_ctl_ok _ Hc) as (Hx & Hq & Hfr).
  unfold ngx_fwd_set. set (w := ngx_fwd hostv buffering part m t fs chunked body) in *.
  split; [exact Hx|]. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body]. split.
  - revert Hq. unfold qser_ok_ctl. rewrite !andb_true_iff. intros [[[[[H1 H2] H3] H4] H5] H6].
    repeat split; try assumption.
    + rewrite forallb_app. apply andb_true_iff. split; [|exact H4].
      apply andb_true_iff in Hs as [Hs _]. exact Hs.
    + unfold host_ok in *. rewrite (fv_set ex _ s_host Hs eq_refl). exact H5.
  - destruct (qw_fr w) as [|cs tr]; cbn [qfr_ok] in *.
    + rewrite (fv_set ex _ s_transfer_encoding Hs eq_refl).
      unfold cl_ok in *. rewrite (fv_set ex _ s_content_length Hs eq_refl). exact Hfr.
    + rewrite (fv_set ex _ s_transfer_encoding Hs eq_refl), (fv_set ex _ s_content_length Hs eq_refl).
      exact Hfr.
Qed.

Lemma ngx_front_ctl_set w : ngx_front_ctl w -> ngx_front_set w.
Proof.
  intros Hc. pose proof Hc as (hostv & buffering & part & m & t & fs & chunked & body & -> & _).
  exists [], hostv, buffering, part, m, t, fs, chunked, body. split; [|split; [reflexivity|exact Hc]].
  unfold ngx_fwd_set. destruct (ngx_fwd _ _ _ _ _ _ _ _). reflexivity.
Qed.

(** ** nginx in front of Tomcat *)

(** Default and keep-alive configurations, and any [proxy_set_header]
    lines that leave the framing headers to nginx: whatever nginx forwards
    on one upstream connection, every Tomcat back end hands the
    application a prefix of it, position by position the same method,
    target and content. *)
Theorem pair_ngx_tomcat be fuel ws :
  tomcat_be be -> Forall ngx_front_set ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close qw_ok_ctl); [apply tomcat_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact ngx_front_set_ok.
Qed.

(** The three configurations named in the documentation, as [set_ok]
    instances.  [uv] is the client's [Upgrade] value nginx passes on. *)
Definition conn_f (v : bytes) : field := (s2b "Connection", v).
Definition upg_f (v : bytes) : field := (s2b "Upgrade", v).

Lemma set_ok_default : set_ok [] = true.
Proof. reflexivity. Qed.

Lemma set_ok_close : set_ok [conn_f (s2b "close")] = true.
Proof. vm_compute. reflexivity. Qed.

Lemma set_ok_ws uv : field_ok_ctl (upg_f uv) = true ->
  set_ok [conn_f (s2b "upgrade"); upg_f uv] = true.
Proof.
  intros H. unfold set_ok. cbn [forallb]. rewrite H.
  replace (field_ok_ctl (conn_f (s2b "upgrade"))) with true by (vm_compute; reflexivity).
  vm_compute. reflexivity.
Qed.

(** ** The WebSocket configuration: tunnels *)

(** [Tunnel.tunnel_agree] for back ends that may close after a request. *)
Theorem tunnel_agree_close (P : qwrite -> Prop) be status fuel : forall ws z,
  Expect.faithful_close_on P be -> Forall P ws ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) = Some tun ->
       tun = z \/ tun = []).
Proof.
  induction fuel as [|fuel IH]; intros ws z [Hnil Hf] Hok.
  - exists 0. split; [lia|]. split; [reflexivity|]. intros tun H. discriminate H.
  - destruct ws as [|w ws].
    + exists 0. split; [lia|]. cbn [Tunnel.fwd_conn Tunnel.be_ustream]. rewrite Hnil.
      split; [reflexivity|]. intros tun H. discriminate H.
    + inversion Hok as [|? ? Hw Hws]; subst.
      cbn [Tunnel.fwd_conn Tunnel.fwd_reqs Tunnel.be_ustream].
      change (Tunnel.ftun_rfc w (status (qw_view w))) with (status (qw_m w, qw_t w, qw_body w) =? 101).
      destruct (status (qw_m w, qw_t w, qw_body w) =? 101) eqn:Es.
      * pose proof (Hf w z Hw) as Hstep.
        destruct (be (qw_bytes w ++ z)) as [[[[m t] b] r]|]; cbv beta iota.
        -- destruct Hstep as (-> & -> & -> & Hr). rewrite Es.
           exists 1. cbn [length firstn map fst snd qw_view]. split; [lia|]. split; [reflexivity|].
           intros tun H. injection H as <-. exact Hr.
        -- exists 0. split; [lia|]. split; [reflexivity|]. intros tun H. discriminate H.
      * pose proof (Hf w (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z) Hw) as Hstep.
        destruct (be (qw_bytes w ++ Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) as [[[[m t] b] r]|];
          cbv beta iota.
        -- destruct Hstep as (-> & -> & -> & [->| ->]); rewrite Es.
           ++ destruct (IH ws z (conj Hnil Hf) Hws) as (k & Hk & Hv & Ht).
              destruct (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) as [vs tun].
              exists (S k). cbn [length firstn map fst snd] in *.
              split; [lia|]. split; [rewrite Hv; reflexivity|exact Ht].
           ++ exists 1. cbn [length firstn map fst snd qw_view]. split; [lia|].
              destruct fuel; cbn [Tunnel.be_ustream]; [split; [reflexivity|intros tun H; discriminate H]|].
              rewrite Hnil. split; [reflexivity|intros tun H; discriminate H].
        -- exists 0. split; [lia|]. split; [reflexivity|]. intros tun H. discriminate H.
Qed.

(** nginx with [proxy_set_header Upgrade $http_upgrade] and [Connection
    "upgrade"] (or the [map $http_upgrade] form).  [status] is the status
    the Tomcat application answers each request with: 101 only where a
    WebSocket endpoint (or any [HttpServletRequest.upgrade]) takes it.
    nginx tunnels after a 101 when the client asked to upgrade, and on a
    101 it does not tunnel it sets [u->keepalive = 0] and closes the
    upstream connection (ngx_http_proxy_module.c, the
    [NGX_HTTP_SWITCHING_PROTOCOLS] branch of the status line handler): in
    both cases nothing after that request is HTTP on this connection, so
    [z] is the client's tunnel bytes or nothing.  Tomcat hands the bytes
    it has already read past the request to the upgrade handler
    ([AbstractProtocol] calls [wrapper.unRead(processor.getLeftoverInput())]),
    so its tunnel starts exactly at the boundary: the model's
    [be_ustream].  The back end reads a prefix of the forwarded requests,
    and its tunnel is the bytes nginx tunnels (or empty, if it closed). *)
Theorem pair_ngx_ws_tomcat be status fuel ws z :
  tomcat_be be -> Forall ngx_front_set ws ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) = Some tun ->
       tun = z \/ tun = []).
Proof.
  intros Hb H. apply (tunnel_agree_close qw_ok_ctl); [apply tomcat_faithful; exact Hb|].
  eapply Forall_impl; [|exact H]. exact ngx_front_set_ok.
Qed.

(** ** An early answer: nginx stops sending and closes *)

(** With [proxy_request_buffering off] nginx may see Tomcat's final
    response before it has written the whole body, and stop writing it.
    It reuses an upstream connection only if [u->request_body_sent]
    (ngx_http_upstream_keepalive_module.c, [ngx_http_upstream_free_keepalive_peer]),
    so a request cut short is the last on its connection.  Tomcat then
    reads a prefix of the complete requests.  nginx removes [Expect] from
    the forwarded request and answers [100-continue] itself, so the
    Expect-based abort-and-reuse shape ([Expect.abort_then_reuse_desyncs])
    has no input through nginx. *)
Theorem pair_ngx_tomcat_abort fuel ws w a s :
  Forall ngx_front_set ws -> ngx_front_set w -> qw_bytes w = a ++ s -> s <> [] ->
  exists k, k <= length ws /\
    be_stream (be_spec TomcatProfile.tomcat_profile) fuel (qstream ws ++ a) = map qw_view (firstn k ws).
Proof.
  intros Hws Hw Ha Hs. apply (Expect.abort_then_close _ fuel ws w a s); [|exact (ngx_front_set_ok _ Hw)|exact Ha|exact Hs].
  eapply Forall_impl; [|exact Hws]. exact ngx_front_set_ok.
Qed.

Lemma ngx_set_drops_expect : existsb (bytes_eqb (s2b "expect")) ngx_req_hidden = true.
Proof. reflexivity. Qed.

(** ** Where it fails: a framing header set by configuration *)

(** [proxy_set_header Content-Length 0] (a value that is not the body
    length) replaces [$proxy_internal_body_length], and nginx still
    passes the body on ([proxy_pass_request_body on]).  The forwarded
    POST carries a complete request as its body; Tomcat reads it as a
    second request nginx never forwarded.  [set_ok] excludes exactly
    this: [Content-Length] is a framing name. *)
Definition cl0_body : bytes := NgxReq.req_of ["GET /admin HTTP/1.1"; "Host: b"] [].

Definition cl0_write : qwrite :=
  mkQw hex (s2b "POST") (s2b "/p")
       [host_hdr (s2b "b"); (s2b "Content-Length", s2b "0")] QLen cl0_body.

Theorem ngx_set_cl_smuggles :
  be_stream (be_spec TomcatProfile.tomcat_profile) 3 (qw_bytes cl0_write) =
    [(s2b "POST", s2b "/p", []); (s2b "GET", s2b "/admin", [])] /\
  set_ok [(s2b "Content-Length", s2b "0")] = false.
Proof. split; vm_compute; reflexivity. Qed.

(** And the back end is in the class: the witness is about Tomcat's
    reading, not about an arbitrary function. *)
Corollary ngx_set_cl_tomcat :
  tomcat_be (be_spec TomcatProfile.tomcat_profile) /\
  length (be_stream (be_spec TomcatProfile.tomcat_profile) 3 (qstream [cl0_write])) = 2.
Proof. split; [exact tomcat_be_spec|vm_compute; reflexivity]. Qed.

(** ** Tomcat's two deviations do move boundaries, off nginx's output *)

(** D1: "\r\r\nGET / HTTP/1.1\r\n\r\n".  Tomcat skips the bare CR and
    reads a request; no RFC profile reads a head there. *)
Theorem tc_d1_witness :
  XReqLine.XHead tomcat_rldev TomcatProfile.tomcat_profile NgxReqLine.w_lead
    (NgxReqLine.get_bytes, [x2f], (1, 1)) [] []
  /\ forall p rl fs x', ~ Head p NgxReqLine.w_lead rl fs x'.
Proof.
  split; [|exact (proj2 NgxReqLine.ngx_leading_crlf_needed)].
  exists ([x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31] ++ [CR; LF; CR; LF]),
         [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31], [CR; LF].
  split; [|split; [vm_compute; reflexivity|split]].
  - apply XReqLine.XL_cr; [left; reflexivity|].
    eapply XReqLine.XL_empty; [reflexivity|vm_compute; reflexivity|apply XReqLine.XL_none].
  - apply XReqLine.XRL_rfc.
    change [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31] with
      (NgxReqLine.get_bytes ++ SP :: [x2f] ++ SP :: [x48; x54; x54; x50; x2f; x31; x2e; x31]).
    apply RL_strict; apply matchb_spec; vm_compute; reflexivity.
  - eapply F_end; vm_compute; reflexivity.
Qed.

(** D2: "GET /\r\n" is a whole HTTP/0.9 request for Tomcat, which then
    closes; no RFC profile reads it. *)
Theorem tc_d2_witness :
  TcReq XReqLine.w_09 (mkRequest NgxReqLine.get_bytes [x2f] (0, 9) [] [] []) [] true
  /\ forall p r x' c, ~ Req p XReqLine.w_09 r x' c.
Proof.
  split; [|exact (proj2 XReqLine.xreq_http09)].
  apply (XReqLine.XR_09 _ _ XReqLine.w_09 XReqLine.w_09 NgxReqLine.get_bytes [x2f] []).
  - left; reflexivity.
  - apply XReqLine.XL_none.
  - vm_compute. reflexivity.
  - apply matchb_spec; vm_compute; reflexivity.
  - left. apply matchb_spec; vm_compute; reflexivity.
  - left. vm_compute. reflexivity.
Qed.

(** Neither has an input through nginx: [xreq_write] specialised. *)
Corollary tomcat_reads_ngx_as_rfc w y r y' c :
  ngx_front_set w -> TcReq (qw_bytes w ++ y) r y' c ->
  Req TomcatProfile.tomcat_profile (qw_bytes w ++ y) r y' c.
Proof. intros Hw. apply xreq_write; [exact tomcat_only09|exact (ngx_front_set_ok _ Hw)]. Qed.

(** ** Tomcat in front of nginx *)

(** Tomcat is not a proxy.  A web application on it that forwards
    requests (a servlet gateway) writes them with an HTTP client, and
    nginx reads them.  If what is written is framed as the content it
    carries ([qw_ok_ctl]: Content-Length equal to the content's length, or
    chunked alone), nginx reads a prefix of what the application wrote. *)
Theorem pair_tomcat_ngx lim fuel ws :
  Forall qw_ok_ctl ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on qw_ok_dev); [apply faithful_dev_ngx|].
  eapply Forall_impl; [|exact H]. exact qw_ok_ctl_dev.
Qed.

(** And the condition is needed: an application that writes a
    [Content-Length] that is not the length of what it sends (it copies
    the client's header and then changes the content, say) gives nginx
    a second request. *)
Theorem tomcat_app_cl_mismatch :
  be_stream (be_ngx NgxReq.lim0) 3 (qw_bytes cl0_write) =
    [(s2b "POST", s2b "/p", []); (s2b "GET", s2b "/admin", [])].
Proof. vm_compute. reflexivity. Qed.

(** ** The relaxed configuration: targets beyond RFC 3986

    [relaxedPathChars] and [relaxedQueryChars] let Tomcat accept some of
    the visible bytes RFC 3986 excludes (double quote, angle brackets,
    square brackets, backslash, caret, backquote, braces, bar) in the
    target.  The profile has no decision point for
    target bytes (gap G4); the request-line vocabulary has
    [TargetExtraBytes] (any visible ASCII byte), which contains every
    relaxed setting.  [tomcat_relaxed_rldev] adds it to Tomcat's entries.

    nginx forwards targets outside [request-target] too
    ([ReqFwdDev.slash_safe]).  An RFC reading does not accept them, so
    [req_unique] cannot be applied to the forwarded request itself.  The
    proof reads the request line of a forwarded request directly: with
    a target of visible bytes the request line splits in one way only,
    whatever [lenient_request_line] and the two deviations allow, and
    the target is opaque: replacing it by "/" gives an RFC reading of a
    strict write (the twin), with the same field section, content and
    remainder.  [req_unique] applies to the twin. *)

Definition tomcat_relaxed_rldev : XReqLine.RLDev :=
  XReqLine.mkRLDev Schema.tomcat_lead_dev [Http09; TargetExtraBytes].

Definition only_rx (dv : XReqLine.RLDev) : Prop :=
  forall d, In d (XReqLine.rl_devs dv) -> d = Http09 \/ d = TargetExtraBytes.

Lemma only_rx_default : only_rx tomcat_rldev.
Proof. intros d [<-|[]]. left. reflexivity. Qed.

Lemma only_rx_relaxed : only_rx tomcat_relaxed_rldev.
Proof. intros d [<-|[<-|[]]]; [left|right]; reflexivity. Qed.

(** A forwarded write whose target is visible ASCII: every strict target,
    and every [slash_safe] target without CTL, SP-like or obs-text bytes. *)
Definition qw_ok_vis (w : qwrite) : Prop :=
  qw_ok_dev w /\ forallb XReqLine.vis_byte (qw_t w) = true.

Definition nonws (b : byte) : bool := negb (is_lenient_ws b).

Lemma nonws_method : alpha_ok nonws method_r = true. Proof. vm_compute. reflexivity. Qed.
Lemma nonws_target : alpha_ok nonws request_target = true. Proof. vm_compute. reflexivity. Qed.
Lemma vis_target : alpha_ok XReqLine.vis_byte request_target = true. Proof. vm_compute. reflexivity. Qed.
Lemma lws_class : charclass lenient_ws = true. Proof. reflexivity. Qed.
Lemma vis_nonws : forall b, XReqLine.vis_byte b = true -> nonws b = true. Proof. byte_fact. Qed.
Lemma vis_nocrlf : forall b, XReqLine.vis_byte b = true -> HapReqLine.nocrlf b = true. Proof. byte_fact. Qed.
Lemma sp_lws : is_lenient_ws SP = true. Proof. reflexivity. Qed.

Lemma Forall_nonws u : Forall (fun b => nonws b = true) u -> Forall (fun b => is_lenient_ws b = false) u.
Proof. intros H. eapply Forall_impl; [|exact H]. intros b Hb. unfold nonws in Hb. apply negb_true_iff in Hb. exact Hb. Qed.

Lemma vis_Forall t : forallb XReqLine.vis_byte t = true -> Forall (fun b => XReqLine.vis_byte b = true) t.
Proof. intros H. apply Forall_forall. apply (proj1 (forallb_forall _ _) H). Qed.

Lemma http11_nonws : Forall (fun b => is_lenient_ws b = false) s_HTTP11.
Proof. repeat constructor. Qed.

Lemma method_nonws m : matches method_r m -> Forall (fun b => is_lenient_ws b = false) m.
Proof. intros H. apply Forall_nonws. exact (alpha_ok_sound _ _ _ nonws_method H). Qed.

Lemma vis_nonws_all t : forallb XReqLine.vis_byte t = true -> Forall (fun b => is_lenient_ws b = false) t.
Proof. intros H. apply Forall_nonws. eapply Forall_impl; [|exact (vis_Forall t H)]. exact vis_nonws. Qed.

Lemma xtarget_nonws dv t : only_rx dv -> XReqLine.xtarget dv t -> Forall (fun b => is_lenient_ws b = false) t.
Proof.
  intros _ [H|(_ & _ & H)].
  - apply Forall_nonws. exact (alpha_ok_sound _ _ _ nonws_target H).
  - exact (vis_nonws_all t H).
Qed.

Lemma ws_run_nil w c u v :
  Forall (fun b => is_lenient_ws b = true) w -> is_lenient_ws c = false ->
  w ++ u = c :: v -> w = [].
Proof. intros Hw Hc E. exact (sep_run_nil _ w c u v Hw Hc E). Qed.

(** The request line of a forwarded request splits one way. *)
Lemma xrl_write dv p m t m' t' ver :
  only_rx dv -> matches method_r m -> t <> [] -> forallb XReqLine.vis_byte t = true ->
  XReqLine.XReqLine dv p (m ++ SP :: t ++ SP :: s_HTTP11) (m', t', ver) ->
  m' = m /\ t' = t /\ ver = (1, 1).
Proof.
  intros Hrx Hm Ht Hv HX.
  pose proof (method_nonws m Hm) as Hmn. pose proof (vis_nonws_all t Hv) as Htn.
  remember (m ++ SP :: t ++ SP :: s_HTTP11) as c eqn:Ec. remember (m', t', ver) as rl eqn:Erl.
  destruct HX as [c0 rl0 Hr|m1 t1 v ver0 Hm1 Ht1 Hv1].
  - destruct Hr as [m1 t1 v Hm1 Ht1 Hv1|w0 m1 w1 t1 w2 v w3 _ Hw0 Hw1 Hw2 Hw3 Hm1 Ht1 Hv1].
    + injection Erl as <- <- <-.
      pose proof (method_nonws m1 Hm1) as Hm1n.
      pose proof (Forall_nonws _ (alpha_ok_sound _ _ _ nonws_target Ht1)) as Ht1n.
      destruct (first_sep is_lenient_ws m1 m SP SP _ _ Hm1n Hmn sp_lws sp_lws Ec) as (-> & _ & E1).
      destruct (first_sep is_lenient_ws t1 t SP SP _ _ Ht1n Htn sp_lws sp_lws E1) as (-> & _ & ->).
      auto.
    + injection Erl as <- <- <-.
      pose proof (method_nonws m1 Hm1) as Hm1n.
      pose proof (Forall_nonws _ (alpha_ok_sound _ _ _ nonws_target Ht1)) as Ht1n.
      pose proof (Forall_nonws _ (alpha_ok_sound _ _ _ nonws_target Ht1)) as _.
      apply (star_charclass _ _ lws_class) in Hw0, Hw3.
      apply (plus_charclass _ _ lws_class) in Hw1 as [Hw1ne Hw1], Hw2 as [Hw2ne Hw2].
      destruct m as [|b m0]; [exfalso; exact (method_nonempty [] Hm eq_refl)|].
      assert (Hw0e : w0 = []).
      { apply (ws_run_nil w0 b (m1 ++ w1 ++ t1 ++ w2 ++ v ++ w3) (m0 ++ SP :: t ++ SP :: s_HTTP11) Hw0 (Forall_inv Hmn)).
        rewrite Ec. reflexivity. }
      subst w0. cbn [app] in Ec.
      destruct w1 as [|c1 w1']; [congruence|]. inversion Hw1 as [|? ? Hc1 Hw1']; subst.
      destruct (first_sep is_lenient_ws m1 (b :: m0) c1 SP _ _ Hm1n Hmn Hc1 sp_lws Ec) as (-> & _ & E1).
      destruct t as [|d t0]; [congruence|].
      assert (Hw1e : w1' = []) by exact (ws_run_nil w1' d _ _ Hw1' (Forall_inv Htn) E1).
      subst w1'. cbn [app] in E1.
      destruct w2 as [|c2 w2']; [congruence|]. inversion Hw2 as [|? ? Hc2 Hw2']; subst.
      destruct (first_sep is_lenient_ws t1 (d :: t0) c2 SP _ _ Ht1n Htn Hc2 sp_lws E1) as (-> & _ & E2).
      assert (Hw2e : w2' = []) by exact (ws_run_nil w2' _ _ _ Hw2' (Forall_inv http11_nonws) E2).
      subst w2'. cbn [app] in E2.
      assert (Hw3e : w3 = []).
      { pose proof http11_nonws as Hh. rewrite <- E2 in Hh. apply Forall_app in Hh as [_ Hh].
        destruct w3 as [|e w3]; [reflexivity|]. inversion Hh as [|? ? He1 _]; inversion Hw3 as [|? ? He2 _]. unfold is_lenient_ws in He1. congruence. }
      subst w3. rewrite app_nil_r in E2. subst v. auto.
  - injection Erl as <- <- <-.
    pose proof (method_nonws m1 Hm1) as Hm1n. pose proof (xtarget_nonws dv t1 Hrx Ht1) as Ht1n.
    destruct (first_sep is_lenient_ws m1 m SP SP _ _ Hm1n Hmn sp_lws sp_lws Ec) as (-> & _ & E1).
    destruct (first_sep is_lenient_ws t1 t SP SP _ _ Ht1n Htn sp_lws sp_lws E1) as (-> & _ & ->).
    destruct Hv1 as [[_ ->]|[Hin _]]; [auto|]. destruct (Hrx _ Hin); discriminate.
Qed.

Lemma qser_ok_dev_twin m t fs : qser_ok_dev m t fs = true -> qser_ok_ctl m [x2f] fs = true.
Proof.
  intros H. destruct (qser_ok_dev_cases m t fs H) as [Hc|(_ & Hc & _)]; [|exact Hc].
  unfold qser_ok_dev in H. unfold qser_ok_ctl.
  apply andb_true_iff in H as [H Hcn]. apply andb_true_iff in H as [H Hho].
  apply andb_true_iff in H as [H Hfs]. apply andb_true_iff in H as [Hm _].
  apply negb_true_iff in Hcn.
  rewrite Hm, slash_request_target, (slash_target_ok m Hcn), Hfs, Hho, Hcn. reflexivity.
Qed.

Lemma qser_ok_dev_nonempty m t fs : qser_ok_dev m t fs = true -> t <> [].
Proof.
  intros H ->. unfold qser_ok_dev in H. rewrite !andb_true_iff, orb_true_iff, !andb_true_iff in H.
  destruct H as [[[[_ [[_ Ht]|Hs]] _] _] Hcn]; [|discriminate Hs].
  apply negb_true_iff in Hcn. unfold target_ok in Ht. rewrite Hcn in Ht.
  assert (E1 : matchb origin_form [] = false) by (vm_compute; reflexivity).
  assert (E2 : matchb absolute_form [] = false) by (vm_compute; reflexivity).
  assert (E3 : matchb asterisk_form [] = false) by (vm_compute; reflexivity).
  rewrite E1, E2, E3, andb_false_r in Ht. discriminate Ht.
Qed.

Lemma pline_crlf p c y : HapReqLine.all HapReqLine.nocrlf c -> pline p PStart (c ++ CR :: LF :: y) = LOk c y.
Proof.
  intros Hc. unfold pline, line, next_line.
  change (c ++ CR :: LF :: y) with (c ++ [CR; LF] ++ y).
  rewrite (HapReqLine.no_crlf_split c [CR; LF] y Hc (or_introl eq_refl)). cbn.
  rewrite HapReqLine.strip_cr_app'.
  cbn [bare_cr]. destruct (bare_cr_start p); [rewrite HapReqLine.map_sub_nocr; [reflexivity|exact Hc]|reflexivity].
Qed.

(** The opacity theorem: a Tomcat whose request-line deviations are among
    [Http09] and [TargetExtraBytes] reads a forwarded request with a
    visible target exactly. *)
Theorem xreq_write_vis dv p w y r y' c :
  only_rx dv -> qw_ok_vis w -> XReqLine.XReq dv p (qw_bytes w ++ y) r y' c ->
  req_method r = qw_m w /\ req_target r = qw_t w /\ req_body r = qw_body w /\ y' = y.
Proof.
  intros Hrx ((Hx & Hok & Hfr) & Hvis) HX.
  destruct w as [hx m t fs fr body]. unfold qw_bytes in *. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  pose proof (qser_ok_dev_twin m t fs Hok) as Htw.
  pose proof (qser_ok_dev_nonempty m t fs Hok) as Hne.
  assert (Hm : matches method_r m).
  { unfold qser_ok_dev in Hok. rewrite !andb_true_iff in Hok. apply matchb_spec. tauto. }
  assert (Hcn : bytes_eqb m s_CONNECT = false).
  { unfold qser_ok_dev in Hok. rewrite !andb_true_iff in Hok. apply negb_true_iff. tauto. }
  destruct (method_nosep m Hm) as [Hmne Hmn].
  pose proof (vis_Forall t Hvis) as Htv.
  assert (Hline : HapReqLine.all HapReqLine.nocrlf (m ++ SP :: t ++ SP :: s_HTTP11)).
  { unfold HapReqLine.all. apply Forall_app. split; [exact (Forall_nosep_nocrlf _ Hmn)|].
    constructor; [reflexivity|]. apply Forall_app. split; [eapply Forall_impl; [|exact Htv]; exact vis_nocrlf|].
    constructor; [reflexivity|exact (Forall_nosep_nocrlf _ http11_nosep)]. }
  rewrite qser_wline in HX. set (R := qrest hx fs fr body y) in *.
  assert (Ew : forall u, wline m u R = (m ++ SP :: u ++ SP :: s_HTTP11) ++ CR :: LF :: R).
  { intros u. unfold wline. rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity. }
  destruct m as [|b m0]; [congruence|].
  assert (Hb : nosep b = true) by (inversion Hmn; assumption).
  inversion HX as [x0 m' t' maj minor fs' x1 body' tr x'' forced cl Hh Hmaj Ht' Hho Hco Hb' Hc
                  |x0 x00 m' t' x1 Hin HL E Hm' Ht' Htok]; subst.
  - destruct Hh as (x0 & c0 & x1' & HL & E & Hr & Hf).
    rewrite (lead_none _ _ _ _ HL b _ eq_refl Hb) in E.
    unfold pline in E. rewrite Ew in E.
    destruct (LlhttpReq.line_any _ _ _ _ Hline _ _ E) as [-> ->].
    destruct (xrl_write dv p (b :: m0) t m' t' (1, minor) Hrx Hm Hne Hvis Hr) as (-> & -> & Hv).
    injection Hv as ->.
    assert (Htwin : Req p (wline (b :: m0) [x2f] R) (mkRequest (b :: m0) [x2f] (1, 1) fs' body' tr) y' c).
    { eapply R_intro.
      - eapply H_start.
        + rewrite Ew. apply pline_crlf. unfold HapReqLine.all. apply Forall_app.
          split; [exact (Forall_nosep_nocrlf _ Hmn)|]. repeat constructor.
        + change (b :: m0, [x2f], (1, 1)) with (b :: m0, [x2f], version_of s_HTTP11).
          apply RL_strict; [exact Hm|apply matchb_spec; reflexivity|apply matchb_spec; reflexivity].
        + exact Hf.
      - reflexivity.
      - exact (Mono.target_ok_mono strict p (profile_le_strict p) _ _ (slash_target_ok _ Hcn)).
      - exact Hho.
      - exact Hco.
      - exact Hb'.
      - exact Hc. }
    pose proof (qser_roundtrip_ctl hx (b :: m0) [x2f] fs fr body y Hx Htw Hfr) as Hrt.
    rewrite qser_wline in Hrt. fold R in Hrt.
    destruct (req_unique _ _ _ _ _ _ _ _ _ Htwin Hrt) as ((_ & _ & _ & _ & Hbd & _) & ->).
    cbn in Hbd |- *. auto.
  - exfalso.
    rewrite (lead_none _ _ _ _ HL b _ eq_refl Hb) in E.
    unfold pline in E. rewrite Ew in E.
    destruct (LlhttpReq.line_any _ _ _ _ Hline _ _ E) as [Ec _].
    destruct (first_sep is_lenient_ws m' (b :: m0) SP SP t' (t ++ SP :: s_HTTP11)
                (method_nonws m' Hm') (method_nonws _ Hm) sp_lws sp_lws Ec) as (_ & _ & ->).
    pose proof (xtarget_nonws dv _ Hrx Ht') as Hn.
    apply Forall_app in Hn as [_ Hn]. inversion Hn. discriminate.
Qed.

(** ** Tomcat back ends for a given request-line vocabulary *)

Definition tc_be_dv (dv : XReqLine.RLDev) (be : backend) : Prop :=
  be [] = None /\
  forall x m t b r, be x = Some (m, t, b, r) ->
    exists rq r0 c, XReqLine.XReq dv TomcatProfile.tomcat_profile x rq r0 c /\
      req_method rq = m /\ req_target rq = t /\ req_body rq = b /\ (r = r0 \/ r = []).

Lemma tomcat_be_dv be : tomcat_be be <-> tc_be_dv tomcat_rldev be.
Proof. split; intros H; exact H. Qed.

Theorem tc_faithful_vis dv be : only_rx dv -> tc_be_dv dv be -> Expect.faithful_close_on qw_ok_vis be.
Proof.
  intros Hrx [Hn Hb]. split; [exact Hn|]. intros w y Hw.
  destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|] eqn:E; [|exact I].
  destruct (Hb _ _ _ _ _ E) as (rq & r0 & c & Hq & <- & <- & <- & Hr).
  destruct (xreq_write_vis _ _ _ _ _ _ _ Hrx Hw Hq) as (-> & -> & -> & ->).
  auto.
Qed.

(** ** nginx's writer, with targets beyond RFC 3986 *)

Definition ngx_front_vis (w : qwrite) : Prop :=
  exists ex hostv buffering part m t fs chunked body,
    w = ngx_fwd_set ex hostv buffering part m t fs chunked body /\
    set_ok ex = true /\ ngx_fwd_ok_dev hostv m t fs = true /\
    forallb XReqLine.vis_byte t = true /\
    (chunked && negb buffering = true -> concat (part body) = body).

Lemma ngx_front_vis_ok w : ngx_front_vis w -> qw_ok_vis w.
Proof.
  intros (ex & hostv & buffering & part & m & t & fs & chunked & body & -> & Hs & Hok & Hv & Hp).
  destruct (ngx_fwd_dev_is_qser hostv buffering part m t fs chunked body Hok Hp)
    as ((Hx & Hq & Hfr) & _ & Ht & _).
  unfold ngx_fwd_set. set (w := ngx_fwd hostv buffering part m t fs chunked body) in *.
  split; [|cbn [qw_t]; rewrite Ht; exact Hv].
  split; [exact Hx|]. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body]. split.
  - revert Hq. unfold qser_ok_dev. rewrite !andb_true_iff. intros [[[[H1 H2] H4] H5] H6].
    repeat split; try assumption.
    + rewrite forallb_app. apply andb_true_iff. split; [|exact H4].
      apply andb_true_iff in Hs as [Hs _]. exact Hs.
    + unfold host_ok in *. rewrite (fv_set ex _ s_host Hs eq_refl). exact H5.
  - destruct (qw_fr w) as [|cs tr]; cbn [qfr_ok] in *.
    + rewrite (fv_set ex _ s_transfer_encoding Hs eq_refl).
      unfold cl_ok in *. rewrite (fv_set ex _ s_content_length Hs eq_refl). exact Hfr.
    + rewrite (fv_set ex _ s_transfer_encoding Hs eq_refl), (fv_set ex _ s_content_length Hs eq_refl).
      exact Hfr.
Qed.

(** The class contains every write of [ngx_front_set]. *)
Lemma ngx_front_set_vis w : ngx_front_set w -> ngx_front_vis w.
Proof.
  intros (ex & hostv & buffering & part & m & t & fs & chunked & body & -> & Hs & Hc).
  destruct Hc as (hostv' & buffering' & part' & m' & t' & fs' & chunked' & body' & E & Hok & Ht & Hp).
  pose proof (f_equal qw_m E) as Em. pose proof (f_equal qw_t E) as Et.
  pose proof (f_equal qw_hx E) as Ex. pose proof (f_equal qw_fs E) as Ef.
  pose proof (f_equal qw_fr E) as Er. pose proof (f_equal qw_body E) as Eb.
  exists ex, hostv', buffering', part', m', t', fs', chunked', body'.
  split; [|split; [exact Hs|split; [exact Hok|split; [|exact Hp]]]].
  - unfold ngx_fwd_set. rewrite E. reflexivity.
  - apply andb_true_iff in Ht as [Ht _]. apply matchb_spec in Ht.
    apply forallb_forall. intros b Hin.
    exact (proj1 (Forall_forall _ _) (alpha_ok_sound _ _ _ vis_target Ht) b Hin).
Qed.

(** ** nginx in front of Tomcat, relaxed or not *)

(** Default Tomcat, nginx forwarding a target with bytes outside RFC 3986:
    Tomcat rejects it or reads it exactly. *)
Theorem pair_ngx_tomcat_vis be fuel ws :
  tomcat_be be -> Forall ngx_front_vis ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close qw_ok_vis);
    [apply (tc_faithful_vis _ _ only_rx_default); exact Hb|].
  eapply Forall_impl; [|exact H]. exact ngx_front_vis_ok.
Qed.

(** Tomcat with [relaxedPathChars] / [relaxedQueryChars]. *)
Theorem pair_ngx_tomcat_relaxed be fuel ws :
  tc_be_dv tomcat_relaxed_rldev be -> Forall ngx_front_vis ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hb H. apply (Expect.be_stream_prefix_close qw_ok_vis);
    [apply (tc_faithful_vis _ _ only_rx_relaxed); exact Hb|].
  eapply Forall_impl; [|exact H]. exact ngx_front_vis_ok.
Qed.

Theorem pair_ngx_ws_tomcat_relaxed be status fuel ws z :
  tc_be_dv tomcat_relaxed_rldev be -> Forall ngx_front_vis ws ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) = Some tun ->
       tun = z \/ tun = []).
Proof.
  intros Hb H. apply (tunnel_agree_close qw_ok_vis); [apply (tc_faithful_vis _ _ only_rx_relaxed); exact Hb|].
  eapply Forall_impl; [|exact H]. exact ngx_front_vis_ok.
Qed.

(** The relaxed reader does accept a target the RFC reading does not:
    "GET /{ HTTP/1.1" with an empty field section, as a request line. *)
Definition w_brace_line : bytes := s2b "GET /{ HTTP/1.1".

Theorem tc_relaxed_brace :
  XReqLine.XReqLine tomcat_relaxed_rldev TomcatProfile.tomcat_profile w_brace_line
    (s2b "GET", s2b "/{", (1, 1)) /\
  XReqLine.xtarget_ok tomcat_relaxed_rldev TomcatProfile.tomcat_profile (s2b "GET") (s2b "/{") /\
  matchb request_target (s2b "/{") = false.
Proof.
  split; [|split; [right; right; split; [right; left; reflexivity|split; vm_compute; reflexivity]
                  |vm_compute; reflexivity]].
  change w_brace_line with (s2b "GET" ++ SP :: s2b "/{" ++ SP :: s_HTTP11).
  change (1, 1) with (version_of s_HTTP11).
  apply XReqLine.XRL_dev.
  - apply matchb_spec. vm_compute. reflexivity.
  - right. split; [right; left; reflexivity|split; [discriminate|vm_compute; reflexivity]].
  - left. split; [apply matchb_spec; vm_compute; reflexivity|reflexivity].
Qed.
