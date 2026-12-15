(** * HTTP/2 and HTTP/3 clients in front of nginx: the pair theorems

    [Pair], [ReqFwdDev], [NgxNgx], [NgxNode], [NgxTomcat], [EnvoyPair] and
    [PingoraFwd] prove that nginx in front of a back end cannot smuggle,
    for clients speaking HTTP/1.1.  [DowngradeAgree] and [DowngradeChunked]
    prove that a translator from HTTP/2 or HTTP/3 to HTTP/1.1 cannot
    smuggle, for back ends given as RFC profiles.  Neither says anything
    about an HTTP/2 or HTTP/3 client, nginx, and a back-end
    implementation.  This file joins them.

    nginx does not have a separate HTTP/2-to-HTTP/1.1 translator.  The
    HTTP/2 and HTTP/3 modules turn a request stream into the same
    [ngx_http_request_t] the HTTP/1.1 parser fills in -- method, the
    unparsed URI, the list of header fields, the body as buffers -- and
    [ngx_http_proxy_create_request] writes the upstream request from that,
    whatever the client spoke.  So nginx's downgrade is [Pair.ngx_fwd]
    applied to what [NgxH2.ngx_h2_section] (or [NgxH3.ngx3_section])
    accepted:

    - the method is [:method], the target is [:path] as received
      ([r->unparsed_uri]), the fields are the regular fields nginx kept;
    - the content is the concatenation of the DATA frames.  Source
      (src/http/v2/ngx_http_v2.c, release-1.31.10):
      [ngx_http_v2_filter_request_body] refuses a DATA frame that takes the
      received length past a declared Content-Length *before* the bytes
      are passed on, and at the end of the stream refuses a body shorter
      than declared; without Content-Length on a stream still open after
      the header block, [r->headers_in.chunked] is set
      ([ngx_http_v2_construct_request]), and the proxy module re-chunks
      ([proxy_request_buffering off]) or writes the buffered length.
      HTTP/3 does the same (src/http/v3/ngx_http_v3_request.c).  So a
      request that completes is exactly [ngx_fwd] with the DATA
      concatenation as body; one that does not is a prefix of that write,
      after which nginx finalizes the request and closes the upstream
      connection.

    What is new compared with an HTTP/1.1 client is one axis: nginx's
    HTTP/1.1 parser strips the whitespace around a field value, the
    HTTP/2 and HTTP/3 modules do not ([NgxH2.ngx_dev_edge_ws], measured:
    the upstream receives "a:  b").  [ReqFwdDev]'s writes keep values
    trimmed ([field_ok_ctl]), so this file widens the class once more
    ([qw_ok_ws]: each value is OWS, a trimmed value, OWS) and proves the
    round trip for it ([qser_roundtrip_ws]).

    Results, request direction:

    - [ngx_h2_front_ws], [ngx_h3_front_ws]: every write nginx makes for a
      request it accepted over HTTP/2 or HTTP/3 is in the widened class;
      for one whose values carry no edge whitespace, in the HTTP/1.1 class
      [ReqFwdDev.ngx_front_dev] ([ngx_h2_front_dev]), and with a target in
      [request-target] and no CTL in the values, in [Pair.ngx_front]
      ([ngx_h2_front_strict]).
    - Pair theorems, full class: [pair_h2_ngx_ngx], [pair_h2_ngx_hap],
      [pair_h2_ngx_rfc], [pair_h2_ngx_tomcat] (and the [h3] forms).
    - Pair theorems through the HTTP/1.1 classes: Envoy, Node.js, Pingora
      ([pair_h2_ngx_env], [pair_h2_ngx_node], [pair_h2_ngx_pg]).
    - Requests cut short: [pair_h2_ngx_abort].
    - The generic translators of [DowngradeAgree] / [DowngradeChunked]
      write members of the widened class too ([ser_sp_is_ws],
      [ser_ch_is_ws]), so an RFC-conforming HTTP/2 front end with a
      checked translator is a front end for every back-end implementation
      above ([trans_pair_h2]).

    Scope: the default configuration of [Pair.ngx_fwd]; the request-target
    is [:path] verbatim ([proxy_pass] without a URI part). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  H1Ser FwdSer Deviation NgxChunked NgxHeaders NgxReqLine NgxReq HapReqLine HapHeaders
  HapChunked HapReq ReqFwd Pair Ambiguity ReqFwdDev.
From FvHttp Require H2Msg NgxH2 NgxH3 NgxTomcat TomcatProfile Expect EnvoyReq EnvoyPair NgxNode PingoraFwd NgxNgx NodeReq
  H2Trans DowngradeAgree DowngradeChunked Downgrade RPair RPairImpl RespWriters RPairs
  DowngradeUnchecked NgxUri.
Import ListNotations.

(** ** Trimming *)

Definition trimf (f : field) : field := (fst f, trim (snd f)).

Lemma Forall_ltrim (P : byte -> Prop) u : Forall P u -> Forall P (ltrim u).
Proof.
  induction u as [|b u IH]; intros H; [constructor|]. cbn [ltrim].
  inversion H; subst. destruct (is_sp_htab b); [apply IH; assumption|exact H].
Qed.

Lemma Forall_trim (P : byte -> Prop) u : Forall P u -> Forall P (trim u).
Proof.
  intros H. unfold trim, rtrim. apply Forall_rev, Forall_ltrim, Forall_rev, Forall_ltrim, H.
Qed.

Lemma ltrim_idem u : ltrim (ltrim u) = ltrim u.
Proof.
  induction u as [|b u IH]; [reflexivity|]. cbn [ltrim].
  destruct (is_sp_htab b) eqn:E; [exact IH|]. cbn [ltrim]. rewrite E. reflexivity.
Qed.

Lemma ltrim_snoc x b : is_sp_htab b = false -> ltrim (x ++ [b]) = ltrim x ++ [b].
Proof.
  intros Hb. induction x as [|c x IH]; cbn [app ltrim].
  - rewrite Hb. reflexivity.
  - destruct (is_sp_htab c); [exact IH|reflexivity].
Qed.

Lemma rtrim_cons b w : is_sp_htab b = false -> rtrim (b :: w) = b :: rtrim w.
Proof.
  intros Hb. unfold rtrim. cbn [rev]. rewrite (ltrim_snoc _ _ Hb), rev_app_distr. reflexivity.
Qed.

Lemma rtrim_idem u : rtrim (rtrim u) = rtrim u.
Proof. unfold rtrim. rewrite rev_involutive, ltrim_idem. reflexivity. Qed.

Lemma ltrim_head u : ltrim u = [] \/ exists b w, ltrim u = b :: w /\ is_sp_htab b = false.
Proof.
  induction u as [|b u IH]; [left; reflexivity|]. cbn [ltrim].
  destruct (is_sp_htab b) eqn:E; [exact IH|right; eauto].
Qed.

Lemma trim_idem u : trim (trim u) = trim u.
Proof.
  unfold trim. destruct (ltrim_head u) as [E | (b & w & E & Hb)]; rewrite E; [reflexivity|].
  rewrite (rtrim_cons b w Hb). cbn [ltrim]. rewrite Hb.
  rewrite <- (rtrim_cons b w Hb). apply rtrim_idem.
Qed.

Lemma trim_fixed_field_ok f : field_ok f = true -> trimf f = f.
Proof.
  destruct f as [n v]. unfold field_ok, trimf. cbn [fst snd]. rewrite !andb_true_iff.
  intros [_ Ht]. apply bytes_eqb_eq in Ht. rewrite Ht. reflexivity.
Qed.

Lemma field_values_trim nm fs : field_values nm (map trimf fs) = map trim (field_values nm fs).
Proof.
  unfold field_values. induction fs as [|[n v] fs IH]; [reflexivity|].
  cbn [map filter fst snd trimf]. destruct (bytes_eqb (lower n) nm); cbn [map snd]; rewrite IH; reflexivity.
Qed.

Lemma drop_names_trim ns fs : drop_names ns (map trimf fs) = map trimf (drop_names ns fs).
Proof.
  unfold drop_names. induction fs as [|[n v] fs IH]; [reflexivity|].
  cbn [map filter fst trimf]. destruct (negb _); cbn [map]; rewrite IH; reflexivity.
Qed.

(** ** Writes whose field values carry whitespace at the edges *)

Definition flr_ok (f : field) : bool := matchb field_line_rest_ctl (snd f).

(** The values are read trimmed: the rest of [ReqFwdDev.qser_ok_dev]
    holds of the trimmed fields, and each value as written is still a
    [field-line] rest (OWS, value, OWS). *)
Definition qser_ok_ws (m t : bytes) (fs : list field) : bool :=
  qser_ok_dev m t (map trimf fs) && forallb flr_ok fs.

Definition qw_ok_ws (w : qwrite) : Prop :=
  hx_ok (qw_hx w) /\ qser_ok_ws (qw_m w) (qw_t w) (qw_fs w) = true /\
  qfr_ok (map trimf (qw_fs w)) (qw_fr w) (qw_body w).

Lemma field_ok_ctl_trim f : field_ok_ctl f = true -> trimf f = f.
Proof.
  destruct f as [n v]. unfold field_ok_ctl, trimf. cbn [fst snd]. rewrite !andb_true_iff.
  intros [[_ Ht] _]. apply bytes_eqb_eq in Ht. rewrite Ht. reflexivity.
Qed.

Lemma field_ok_ctl_flr f : field_ok_ctl f = true -> flr_ok f = true.
Proof.
  destruct f as [n v]. unfold field_ok_ctl, flr_ok. cbn [fst snd]. rewrite !andb_true_iff. tauto.
Qed.

Lemma map_trimf_ctl fs : forallb field_ok_ctl fs = true -> map trimf fs = fs.
Proof.
  induction fs as [|f fs IH]; [reflexivity|]. cbn [forallb map]. rewrite andb_true_iff.
  intros [Hf Hfs]. rewrite (field_ok_ctl_trim f Hf), (IH Hfs). reflexivity.
Qed.

Lemma forallb_flr_ctl fs : forallb field_ok_ctl fs = true -> forallb flr_ok fs = true.
Proof.
  induction fs as [|f fs IH]; [reflexivity|]. cbn [forallb]. rewrite !andb_true_iff.
  intros [Hf Hfs]. split; [apply field_ok_ctl_flr; exact Hf|exact (IH Hfs)].
Qed.

Lemma qser_ok_dev_fields m t fs : qser_ok_dev m t fs = true -> forallb field_ok_ctl fs = true.
Proof. unfold qser_ok_dev. rewrite !andb_true_iff. tauto. Qed.

(** The class of [ReqFwdDev] is inside. *)
Lemma qw_ok_dev_ws w : qw_ok_dev w -> qw_ok_ws w.
Proof.
  intros (Hx & Hq & Hfr). pose proof (qser_ok_dev_fields _ _ _ Hq) as Hfs.
  split; [exact Hx|]. unfold qser_ok_ws. rewrite (map_trimf_ctl _ Hfs), Hq, (forallb_flr_ctl _ Hfs).
  split; [reflexivity|exact Hfr].
Qed.

(** ** The round trip *)

Lemma flush_ws n v : matchb field_line_rest_ctl v = true ->
  flush strict_ctl PFields (Some (n, v)) = Some [(n, trim v)].
Proof.
  intros Hv. unfold flush, fvalue, frule. cbn [nul_sp ctl_ok strict_ctl nul_sp_fields ctl_fields].
  rewrite Hv. reflexivity.
Qed.

Lemma ser_fields_ok_ws fs : forall cur o first z,
  flush strict_ctl PFields cur = Some o -> forallb field_ok_ctl (map trimf fs) = true ->
  forallb flr_ok fs = true ->
  Fields strict_ctl PFields cur first (flat_map ser_field fs ++ CRLF_b ++ z) (o ++ map trimf fs) z.
Proof.
  induction fs as [|[n v] fs IH]; intros cur o first z Hf Hok Hfl.
  - simpl. rewrite app_nil_r. eapply F_end; [|exact Hf].
    rewrite pline_strict_ctl. exact (pline_strict PFields [] z (Forall_nil _)).
  - cbn [map forallb] in Hok, Hfl. apply andb_true_iff in Hok as [Hn Hfs].
    apply andb_true_iff in Hfl as [Hv Hfl].
    unfold field_ok_ctl, trimf in Hn. cbn [fst snd] in Hn. rewrite !andb_true_iff in Hn.
    destruct Hn as [[[Hname _] _] _]. unfold flr_ok in Hv. cbn [snd] in Hv.
    apply matchb_spec in Hname. pose proof Hv as Hv'. apply matchb_spec in Hv'.
    cbn [flat_map]. unfold CRLF_b at 1. change ([CR; LF] ++ z) with (CR :: LF :: z).
    replace ((ser_field (n, v) ++ flat_map ser_field fs) ++ CR :: LF :: z)
      with ((n ++ COLON :: v) ++ CR :: LF :: (flat_map ser_field fs ++ CR :: LF :: z))
      by (unfold ser_field, CRLF_b; cbn [fst snd]; rewrite <- !app_assoc; cbn [app];
          rewrite <- !app_assoc; reflexivity).
    change (map trimf ((n, v) :: fs)) with ((n, trim v) :: map trimf fs).
    change (o ++ (n, trim v) :: map trimf fs) with (o ++ ([(n, trim v)] ++ map trimf fs)).
    eapply F_field.
    + rewrite pline_strict_ctl.
      apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_name Hname)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_flr_ctl Hv')].
    + exact Hname.
    + exact Hf.
    + exact (IH _ _ false z (flush_ws n v Hv) Hfs Hfl).
Qed.

Theorem qser_roundtrip_ws hx m t fs fr body y :
  hx_ok hx -> qser_ok_ctl m t (map trimf fs) = true -> forallb flr_ok fs = true ->
  qfr_ok (map trimf fs) fr body ->
  Req strict_ctl (qser hx m t fs fr body ++ y)
      (mkRequest m t (1, 1) (map trimf fs) body (qtr fr)) y (negb (persistent 1 (map trimf fs))).
Proof.
  intros Hx Hok Hfl Hfr. unfold qser_ok_ctl in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[Hm Ht] Htg] Hfs] Hho] Hcn].
  apply matchb_spec in Hm, Ht.
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  pose proof (Body_mono strict strict_ctl (profile_le_strict strict_ctl) _ _ _ _ _ _ _
                (qser_body hx (map trimf fs) fr body y Hx Hfr)) as Hb.
  rewrite qser_split. eapply R_intro.
  - eapply H_start.
    + rewrite pline_strict_ctl.
      apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|].
      constructor; [reflexivity|]. apply Forall_app.
      split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
    + exact (RL_strict strict_ctl m t s_HTTP11 Hm Ht Hv).
    + exact (ser_fields_ok_ws fs None [] true (qpayload hx fr body ++ y) eq_refl Hfs Hfl).
  - reflexivity.
  - exact (target_ok_mono strict strict_ctl (profile_le_strict strict_ctl) m t Htg).
  - exact Hho.
  - exact (conn_noctl_ctl _ Hfs).
  - unfold ReqBody. apply negb_true_iff in Hcn. rewrite Hcn. exact Hb.
  - intros Hc. split; [reflexivity|]. destruct (persistent 1 (map trimf fs)); [reflexivity|discriminate Hc].
Qed.

(** ** Back ends faithful on the widened class *)

Theorem ngx_ws_write lim hx m t fs fr body y m' t' v' fs' b' r' c' :
  hx_ok hx -> qser_ok_ws m t fs = true -> qfr_ok (map trimf fs) fr body ->
  ngx_req lim (qser hx m t fs fr body ++ y) = NAccept m' t' v' fs' b' r' c' ->
  m' = m /\ t' = t /\ b' = body /\ r' = y.
Proof.
  intros Hx Hok Hfr Hn. unfold qser_ok_ws in Hok. apply andb_true_iff in Hok as [Hok Hfl].
  destruct (qser_ok_dev_cases m t _ Hok) as [Hc | (Hs & Hc0 & Hm & Hcn)].
  - destruct (ngx_req_agree lim strict_ctl _ _ _ _ _ _ _ _ _ _ _ strict_ctl_ngx Hn
                (qser_roundtrip_ws hx m t fs fr body y Hx Hc Hfl Hfr)) as (Hm & Ht & Hb & Hr).
    cbn in Hm, Ht, Hb. auto.
  - destruct (method_nosep m Hm) as [Hm0 Hmn]. destruct (slash_nosep t Hs) as [Ht0 Htn].
    destruct (slash_safe_inv t Hs) as (u & -> & _).
    rewrite qser_wline in Hn. set (R := qrest hx fs fr body y) in *.
    destruct (ngx_rl_of_accept _ _ _ _ _ _ _ _ _ Hn) as (rl & x1 & Erl).
    pose proof Erl as Erl'. apply ngx_reqline_refines in Erl'.
    destruct (ngx_rl_write m (x2f :: u) R rl x1 Hm0 Hmn Ht0 Htn Erl') as (-> & -> & Hmc).
    rewrite (ngx_req_twin lim m u R (1, 1) Hcn Erl (ngx_rl_twin m R Hmc Hm0 Hcn)) in Hn.
    destruct (ngx_req lim (wline m [x2f] R)) as [m0 t0 v0 fs0 b0 r0 c0| |] eqn:E0; try discriminate.
    cbn [ngx_retarget] in Hn. injection Hn as <- <- <- <- <- <- <-.
    unfold R in E0. rewrite <- qser_wline in E0.
    destruct (ngx_req_agree lim strict_ctl _ _ _ _ _ _ _ _ _ _ _ strict_ctl_ngx E0
                (qser_roundtrip_ws hx m [x2f] fs fr body y Hx Hc0 Hfl Hfr)) as (Hm' & _ & Hb & Hr).
    cbn in Hm', Hb. auto.
Qed.

Theorem hap_ws_write hx m t fs fr body y m' u' v' fs' b' tr' r' c' :
  hx_ok hx -> qser_ok_ws m t fs = true -> qfr_ok (map trimf fs) fr body ->
  hap_req (qser hx m t fs fr body ++ y) = HapReq.RAccept m' u' v' fs' b' tr' r' c' ->
  m' = m /\ u' = t /\ b' = body /\ r' = y.
Proof.
  intros Hx Hok Hfr Hh. unfold qser_ok_ws in Hok. apply andb_true_iff in Hok as [Hok Hfl].
  destruct (qser_ok_dev_cases m t _ Hok) as [Hc | (Hs & Hc0 & Hm & Hcn)].
  - destruct (hap_req_agree strict_ctl _ _ _ _ _ _ _ _ _ _ _ _ Hh
                (qser_roundtrip_ws hx m t fs fr body y Hx Hc Hfl Hfr)) as (Hm & Ht & Hb & Hr).
    cbn in Hm, Ht, Hb. auto.
  - destruct (method_nosep m Hm) as [Hm0 Hmn]. destruct (slash_nosep t Hs) as [Ht0 Htn].
    destruct (slash_safe_inv t Hs) as (u & -> & _).
    rewrite qser_wline in Hh. set (R := qrest hx fs fr body y) in *.
    destruct (hap_rl_of_accept _ _ _ _ _ _ _ _ _ Hh) as (rl & x1 & Erl).
    pose proof Erl as Erl'. apply hap_reqline_refines in Erl'.
    destruct (hap_rl_write m (x2f :: u) R rl x1 Hm0 Hmn Ht0 Htn Erl') as (-> & -> & Hmo & _).
    rewrite (hap_req_twin m u R s_HTTP11 Hcn Erl (hap_rl_twin m R Hmo)) in Hh.
    destruct (hap_req (wline m [x2f] R)) as [m0 u0 v0 fs0 b0 tr0 r0 c0| |] eqn:E0; try discriminate.
    cbn [hap_retarget] in Hh. injection Hh as <- <- <- <- <- <- <- <-.
    unfold R in E0. rewrite <- qser_wline in E0.
    destruct (hap_req_agree strict_ctl _ _ _ _ _ _ _ _ _ _ _ _ E0
                (qser_roundtrip_ws hx m [x2f] fs fr body y Hx Hc0 Hfl Hfr)) as (Hm' & _ & Hb & Hr).
    cbn in Hm', Hb. auto.
Qed.

Lemma faithful_ws_ngx lim : faithful_on qw_ok_ws (be_ngx lim).
Proof.
  split; [reflexivity|].
  intros [hx m t fs fr body] y (Hx & Hok & Hfr). unfold be_ngx, qw_bytes.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (ngx_req lim (qser hx m t fs fr body ++ y)) eqn:E; [|exact I|exact I].
  destruct (ngx_ws_write lim hx m t fs fr body y _ _ _ _ _ _ _ Hx Hok Hfr E)
    as (-> & -> & -> & ->). auto.
Qed.

Lemma faithful_ws_hap : faithful_on qw_ok_ws be_hap.
Proof.
  split; [reflexivity|].
  intros [hx m t fs fr body] y (Hx & Hok & Hfr). unfold be_hap, qw_bytes.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (hap_req (qser hx m t fs fr body ++ y)) eqn:E; [|exact I|exact I].
  destruct (hap_ws_write hx m t fs fr body y _ _ _ _ _ _ _ _ Hx Hok Hfr E)
    as (-> & -> & -> & ->). auto.
Qed.

(** RFC receivers (and so Tomcat, below) take the writes whose target is
    in [request-target]. *)
Definition qw_ok_ws_rt (w : qwrite) : Prop :=
  qw_ok_ws w /\ matchb request_target (qw_t w) && target_ok strict (qw_m w) (qw_t w) = true.

Lemma qw_ok_ws_rt_ctl w : qw_ok_ws_rt w ->
  qser_ok_ctl (qw_m w) (qw_t w) (map trimf (qw_fs w)) = true /\ forallb flr_ok (qw_fs w) = true.
Proof.
  intros ((_ & Hq & _) & Ht). unfold qser_ok_ws in Hq. apply andb_true_iff in Hq as [Hq Hfl].
  split; [|exact Hfl]. apply andb_true_iff in Ht as [Ht Htg].
  revert Hq. unfold qser_ok_dev, qser_ok_ctl. rewrite !andb_true_iff, orb_true_iff, !andb_true_iff.
  intros [[[[Hm _] Hfs] Hho] Hcn]. repeat split; assumption.
Qed.

Lemma roundtrip_ws_rt w y : qw_ok_ws_rt w ->
  Req strict_ctl (qw_bytes w ++ y)
      (mkRequest (qw_m w) (qw_t w) (1, 1) (map trimf (qw_fs w)) (qw_body w) (qtr (qw_fr w))) y
      (negb (persistent 1 (map trimf (qw_fs w)))).
Proof.
  intros Hw. destruct (qw_ok_ws_rt_ctl w Hw) as [Hc Hfl]. destruct Hw as ((Hx & _ & Hfr) & _).
  exact (qser_roundtrip_ws _ _ _ _ _ _ y Hx Hc Hfl Hfr).
Qed.

Lemma faithful_ws_spec q : faithful_on qw_ok_ws_rt (be_spec q).
Proof.
  split; [unfold be_spec; rewrite spec_nil; reflexivity|].
  intros w y Hw. unfold be_spec.
  destruct (spec q (qw_bytes w ++ y)) as [r rest c| |] eqn:E; try exact I.
  apply spec_accept in E.
  destruct (req_unique _ _ _ _ _ _ _ _ _ E (roundtrip_ws_rt w y Hw))
    as ((Hm & Ht & _ & _ & Hb & _) & ->).
  cbn in Hm, Ht, Hb. auto.
Qed.

(** Tomcat: its request-line deviations do not fire on a write
    ([NgxTomcat.xreq_write_mt]), and then the RFC reading is unique. *)
Theorem tomcat_faithful_ws be : NgxTomcat.tomcat_be be -> Expect.faithful_close_on qw_ok_ws_rt be.
Proof.
  intros [Hn Hb]. split; [exact Hn|]. intros w y Hw.
  destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|] eqn:E; [|exact I].
  destruct (Hb _ _ _ _ _ E) as (rq & r0 & c & Hq & <- & <- & <- & Hr).
  assert (Hmt : matches method_r (qw_m w) /\ matches request_target (qw_t w)).
  { destruct (qw_ok_ws_rt_ctl w Hw) as [Hc _]. unfold qser_ok_ctl in Hc. rewrite !andb_true_iff in Hc.
    destruct Hc as [[[[[Hm Ht] _] _] _] _]. split; apply matchb_spec; assumption. }
  apply (NgxTomcat.xreq_write_mt _ _ _ _ _ _ _ NgxTomcat.tomcat_only09 Hmt) in Hq.
  destruct (req_unique _ _ _ _ _ _ _ _ _ Hq (roundtrip_ws_rt w y Hw))
    as ((Hm & Ht & _ & _ & Hbd & _) & ->).
  cbn in Hm, Ht, Hbd. auto.
Qed.

(** ** What nginx's HTTP/2 and HTTP/3 modules keep *)

Definition kept_ok (f : field) : Prop :=
  NgxH2.ngx_name (fst f) = Some false /\ NgxH2.ngx_value_ok (snd f) = true /\
  H2Msg.is_pseudo (fst f) = false.

Definition ps_ok (ps : H2Msg.pseudos) : Prop :=
  (forall m, H2Msg.ps_method ps = Some m -> NgxH2.ngx_method_ok m = true) /\
  (forall t, H2Msg.ps_path ps = Some t -> NgxH2.ngx_path_ok t = true).

Lemma set_ps_ok k v ps ps' :
  NgxH2.ngx_pseudo_ok k v = true -> NgxH2.set_ps k v ps = Some ps' -> ps_ok ps -> ps_ok ps'.
Proof.
  intros Hk Hs [Hm Ht]. destruct ps as [m0 s0 a0 p0].
  destruct k; cbn [NgxH2.set_ps NgxH2.ngx_pseudo_ok H2Msg.ps_method H2Msg.ps_scheme
                   H2Msg.ps_authority H2Msg.ps_path] in *.
  - destruct m0; [discriminate|]. injection Hs as <-.
    split; cbn; intros x E; [injection E as <-; exact Hk|exact (Ht x E)].
  - destruct s0; [discriminate|]. injection Hs as <-. split; cbn; assumption.
  - destruct a0; [discriminate|]. injection Hs as <-. split; cbn; assumption.
  - destruct p0; [discriminate|]. injection Hs as <-.
    split; cbn; intros x E; [exact (Hm x E)|injection E as <-; exact Hk].
Qed.

Lemma ngx_fields_inv fs : forall seen ps ps' kept, ps_ok ps ->
  NgxH2.ngx_fields seen ps fs = Some (ps', kept) -> ps_ok ps' /\ Forall kept_ok kept.
Proof.
  induction fs as [|[n v] fs IH]; intros seen ps ps' kept Hps E; cbn [NgxH2.ngx_fields] in E.
  - injection E as <- <-. auto.
  - destruct (NgxH2.ngx_name n) as [inv|] eqn:En; [|discriminate].
    destruct (negb (NgxH2.ngx_value_ok v)) eqn:Ev; [discriminate|].
    apply negb_false_iff in Ev.
    destruct (H2Msg.is_pseudo n) eqn:Ep.
    + destruct seen; [discriminate|].
      destruct (H2Msg.pkind_of n) as [k|]; [|discriminate].
      destruct (NgxH2.ngx_pseudo_ok k v) eqn:Ek; [|discriminate].
      destruct (NgxH2.set_ps k v ps) as [ps1|] eqn:Es; [|discriminate].
      exact (IH _ _ _ _ (set_ps_ok _ _ _ _ Ek Es Hps) E).
    + destruct (NgxH2.ngx_fields true ps fs) as [[ps1 kept1]|] eqn:E1; [|discriminate].
      destruct (IH _ _ _ _ Hps E1) as [Hps1 Hk1].
      injection E as <- <-. split; [exact Hps1|].
      destruct inv; [exact Hk1|]. constructor; [|exact Hk1]. repeat split; assumption.
Qed.

Lemma ngx3_fields_inv fs : forall seen ps ps' kept, ps_ok ps ->
  NgxH3.ngx3_fields seen ps fs = Some (ps', kept) -> ps_ok ps' /\ Forall kept_ok kept.
Proof.
  induction fs as [|[n v] fs IH]; intros seen ps ps' kept Hps E; cbn [NgxH3.ngx3_fields] in E.
  - injection E as <- <-. auto.
  - destruct (NgxH2.ngx_name n) as [inv|] eqn:En; [|discriminate].
    destruct (negb (NgxH2.ngx_value_ok v)) eqn:Ev; [discriminate|].
    apply negb_false_iff in Ev.
    destruct inv; [exact (IH _ _ _ _ Hps E)|].
    destruct (H2Msg.is_pseudo n) eqn:Ep.
    + destruct seen; [discriminate|].
      destruct (H2Msg.pkind_of n) as [k|]; [|discriminate].
      destruct (NgxH2.ngx_pseudo_ok k v) eqn:Ek; [|discriminate].
      destruct (NgxH2.set_ps k v ps) as [ps1|] eqn:Es; [|discriminate].
      exact (IH _ _ _ _ (set_ps_ok _ _ _ _ Ek Es Hps) E).
    + destruct (NgxH3.ngx3_fields true ps fs) as [[ps1 kept1]|] eqn:E1; [|discriminate].
      destruct (IH _ _ _ _ Hps E1) as [Hps1 Hk1].
      injection E as <- <-. split; [exact Hps1|]. constructor; [|exact Hk1]. repeat split; assumption.
Qed.

Lemma ps_empty_ok : ps_ok H2Msg.ps_empty.
Proof. split; intros x E; discriminate. Qed.

(** A section reader is nginx-shaped when what it accepts satisfies the
    invariants above and the method is not CONNECT. *)
Definition sec_ok (sec : list field -> option (H2Msg.pseudos * list field)) : Prop :=
  forall hs ps kept, sec hs = Some (ps, kept) ->
    ps_ok ps /\ Forall kept_ok kept /\ NgxH2.ngx_method_allowed ps = true.

Lemma sec_ok_h2 : sec_ok NgxH2.ngx_h2_section.
Proof.
  intros hs ps kept. unfold NgxH2.ngx_h2_section.
  destruct (NgxH2.ngx_fields false H2Msg.ps_empty hs) as [[ps0 kept0]|] eqn:E; [|discriminate].
  destruct (_ && _ && NgxH2.ngx_method_allowed ps0) eqn:Ec; [|discriminate].
  intros H. injection H as <- <-. rewrite !andb_true_iff in Ec.
  destruct (ngx_fields_inv _ _ _ _ _ ps_empty_ok E). tauto.
Qed.

Lemma sec_ok_h3 : sec_ok NgxH3.ngx3_section.
Proof.
  intros hs ps kept. unfold NgxH3.ngx3_section.
  destruct (NgxH3.ngx3_fields false H2Msg.ps_empty hs) as [[ps0 kept0]|] eqn:E; [|discriminate].
  destruct (_ && _ && NgxH2.ngx_method_allowed ps0) eqn:Ec; [|discriminate].
  intros H. injection H as <- <-. rewrite !andb_true_iff in Ec.
  destruct (ngx3_fields_inv _ _ _ _ _ ps_empty_ok E). tauto.
Qed.

(** ** From nginx's checks to the grammar of the write *)

Lemma tchar_of_upper : forall b, (H2Msg.in_range 65 90 b || byte_eqb b x5f || byte_eqb b x2d) = true ->
  matchb tchar [b] = true.
Proof. intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma tchar_of_name : forall b, NgxH2.ngx_name_byte_ok b = true -> matchb tchar [b] = true.
Proof. intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma known_method_token m : existsb (bytes_eqb m) NgxH2.ngx_known_methods = true -> matchb method_r m = true.
Proof.
  intros H. apply existsb_exists in H as (k & Hk & Ek). apply bytes_eqb_eq in Ek. subst k.
  repeat (destruct Hk as [<-|Hk]; [vm_compute; reflexivity|]). destruct Hk.
Qed.

Lemma ngx_method_token m : NgxH2.ngx_method_ok m = true -> matchb method_r m = true.
Proof.
  unfold NgxH2.ngx_method_ok. rewrite andb_true_iff, orb_true_iff. intros [Hne [Hk|Hu]].
  - exact (known_method_token m Hk).
  - apply matchb_spec. apply plus_of.
    + intros ->. discriminate.
    + apply Forall_forall. intros b Hb. apply tchar_of_upper.
      exact (proj1 (forallb_forall _ _) Hu b Hb).
Qed.

Lemma path_nosep : forall b, negb ((Byte.to_nat b <=? 32) || Nat.eqb (Byte.to_nat b) 127) = true -> nosep b = true.
Proof. intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma ngx_path_slash t : NgxH2.ngx_path_ok t = true -> slash_safe t = true.
Proof.
  destruct t as [|b u]; [discriminate|]. unfold NgxH2.ngx_path_ok. rewrite andb_true_iff.
  intros [Hb Hall]. cbn [slash_safe]. rewrite Hb. cbn [andb].
  apply forallb_forall. intros c Hc. apply path_nosep.
  exact (proj1 (forallb_forall _ _) Hall c (or_intror Hc)).
Qed.

Lemma ngx_allowed_connect ps m : H2Msg.ps_method ps = Some m -> NgxH2.ngx_method_allowed ps = true ->
  bytes_eqb m s_CONNECT = false.
Proof.
  intros Em. unfold NgxH2.ngx_method_allowed. rewrite Em. rewrite negb_true_iff, orb_false_iff.
  intros [H _]. exact H.
Qed.

Lemma ngx_name_token n : NgxH2.ngx_name n = Some false -> H2Msg.is_pseudo n = false -> matchb field_name n = true.
Proof.
  unfold NgxH2.ngx_name. destruct (Nat.eqb (length n) 0) eqn:El; [discriminate|].
  destruct n as [|b n']; [discriminate|]. intros H Hp. cbn [H2Msg.is_pseudo] in Hp. cbv zeta in H.
  rewrite Hp in H.
  destruct (existsb (fun b0 => negb (NgxH2.ngx_name_byte_ok b0) && NgxH2.ngx_name_byte_err b0) (b :: n'));
    [discriminate|]. injection H as H.
  apply matchb_spec. apply plus_of; [discriminate|].
  apply Forall_forall. intros c Hc. apply tchar_of_name.
  destruct (NgxH2.ngx_name_byte_ok c) eqn:Ec; [reflexivity|].
  exfalso. assert (Hx : existsb (fun b0 => negb (NgxH2.ngx_name_byte_ok b0)) (b :: n') = true)
    by (apply existsb_exists; exists c; rewrite Ec; auto).
  cbn [existsb] in Hx. rewrite Hx in H. discriminate H.
Qed.

Lemma vbyte_of_value v : NgxH2.ngx_value_ok v = true -> Forall vbyte v.
Proof.
  unfold NgxH2.ngx_value_ok. intros H. apply Forall_forall. intros b Hb.
  pose proof (proj1 (forallb_forall _ _) H b Hb) as Hb'. cbn beta in Hb'.
  rewrite negb_true_iff, !orb_false_iff in Hb'. destruct Hb' as [[H0 HL] HC].
  unfold vbyte. repeat split; intros ->; [discriminate H0|discriminate HC|discriminate HL].
Qed.

(** A kept field, trimmed, is a [ReqFwdDev] field, unless it is named
    Connection -- which nginx refuses over HTTP/2 and HTTP/3, and which
    the proxy module drops in any case. *)
Lemma kept_field_ok f : kept_ok f -> bytes_eqb (lower (fst f)) s_connection = false ->
  field_ok_ctl (trimf f) = true /\ flr_ok f = true.
Proof.
  destruct f as [n v]. intros (Hn & Hv & Hp) Hc. cbn [fst snd] in *.
  pose proof (vbyte_of_value v Hv) as Hvb.
  unfold field_ok_ctl, flr_ok, trimf. cbn [fst snd].
  rewrite (ngx_name_token n Hn Hp), Hc, trim_idem.
  rewrite (proj2 (matchb_spec _ _) (flr_ctl_all _ (Forall_trim _ _ Hvb))).
  rewrite (proj2 (matchb_spec _ _) (flr_ctl_all _ Hvb)).
  rewrite (proj2 (bytes_eqb_eq (trim v) (trim v)) eq_refl). split; reflexivity.
Qed.

Lemma hidden_connection : existsb (bytes_eqb s_connection) ngx_req_hidden = true.
Proof. reflexivity. Qed.

Lemma drop_kept_ok kept : Forall kept_ok kept ->
  forallb field_ok_ctl (drop_names ngx_req_hidden (map trimf kept)) = true /\
  forallb flr_ok (drop_names ngx_req_hidden kept) = true.
Proof.
  rewrite drop_names_trim. unfold drop_names. induction 1 as [|f kept Hf Hk [IH1 IH2]]; [auto|].
  cbn [filter]. destruct (negb (existsb (bytes_eqb (lower (fst f))) ngx_req_hidden)) eqn:E; [|auto].
  assert (Hc : bytes_eqb (lower (fst f)) s_connection = false).
  { destruct (bytes_eqb (lower (fst f)) s_connection) eqn:Ec; [|reflexivity].
    apply bytes_eqb_eq in Ec. rewrite Ec in E. discriminate E. }
  destruct (kept_field_ok f Hf Hc) as [H1 H2].
  cbn [map forallb]. rewrite H1, H2, IH1, IH2. auto.
Qed.

Lemma field_ok_flr f : field_ok f = true -> flr_ok f = true.
Proof.
  destruct f as [n v]. unfold field_ok, flr_ok. cbn [fst snd]. rewrite !andb_true_iff.
  intros [[_ Hv] _]. apply matchb_spec, flr_ctl_sub, matchb_spec, Hv.
Qed.

(** ** nginx's writes for an HTTP/2 or HTTP/3 request

    [sec] is the header-section reader ([NgxH2.ngx_h2_section] or
    [NgxH3.ngx3_section]) applied to the decoded field block [hs]; [body]
    is the concatenation of the stream's DATA frames.  [chunked] is
    whether [r->headers_in.chunked] is set (no Content-Length and the
    stream still open after the header block); every value is allowed
    here, so nothing depends on that reading. *)
Definition ngx_v2_fwd (sec : list field -> option (H2Msg.pseudos * list field)) (hostv : bytes)
  (buffering : bool) (part : bytes -> list bytes) (hs : list field) (chunked : bool) (body : bytes)
  : option qwrite :=
  match sec hs with
  | Some (ps, kept) =>
      match H2Msg.ps_method ps, H2Msg.ps_path ps with
      | Some m, Some t => Some (ngx_fwd hostv buffering part m t kept chunked body)
      | _, _ => None
      end
  | None => None
  end.

(** The configuration conditions are those of [Pair.ngx_front]: the
    upstream's host name is a valid Host value, and [part] cuts the
    content into pieces. *)
Definition ngx_v2_front (sec : list field -> option (H2Msg.pseudos * list field)) (w : qwrite) : Prop :=
  exists hostv buffering part hs chunked body,
    ngx_v2_fwd sec hostv buffering part hs chunked body = Some w /\
    field_ok (host_hdr hostv) && matchb host_value hostv = true /\
    (chunked && negb buffering = true -> concat (part body) = body).

Definition ngx_h2_front : qwrite -> Prop := ngx_v2_front NgxH2.ngx_h2_section.
Definition ngx_h3_front : qwrite -> Prop := ngx_v2_front NgxH3.ngx3_section.

Definition qw_trim (w : qwrite) : qwrite :=
  mkQw (qw_hx w) (qw_m w) (qw_t w) (map trimf (qw_fs w)) (qw_fr w) (qw_body w).

Lemma ngx_fwd_trim hostv buffering part m t kept chunked body :
  field_ok (host_hdr hostv) = true ->
  ngx_fwd hostv buffering part m t (map trimf kept) chunked body =
  qw_trim (ngx_fwd hostv buffering part m t kept chunked body).
Proof.
  intros Hh. unfold ngx_fwd, qw_trim. rewrite drop_names_trim.
  destruct (chunked && negb buffering); cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body map];
    rewrite (trim_fixed_field_ok _ Hh); [|rewrite (trim_fixed_field_ok _ (cl_hdr_ok _))]; reflexivity.
Qed.

Lemma qw_ok_ws_of_trim w : qw_ok_dev (qw_trim w) -> forallb flr_ok (qw_fs w) = true -> qw_ok_ws w.
Proof.
  destruct w as [hx m t fs fr body]. unfold qw_trim, qw_ok_ws.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body]. intros (Hx & Hq & Hfr) Hfl.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in Hx, Hq, Hfr.
  split; [exact Hx|]. split; [|exact Hfr]. unfold qser_ok_ws. rewrite Hq, Hfl. reflexivity.
Qed.

Lemma ngx_fwd_flr hostv buffering part m t kept chunked body :
  field_ok (host_hdr hostv) = true -> forallb flr_ok (drop_names ngx_req_hidden kept) = true ->
  forallb flr_ok (qw_fs (ngx_fwd hostv buffering part m t kept chunked body)) = true.
Proof.
  intros Hh Hd. unfold ngx_fwd. destruct (chunked && negb buffering); cbn [qw_fs forallb];
    rewrite (field_ok_flr _ Hh), Hd; [reflexivity|].
  rewrite (field_ok_flr _ (cl_hdr_ok _)). reflexivity.
Qed.

(** What the section reader established, in one place. *)
Lemma ngx_v2_front_inv sec w : sec_ok sec -> ngx_v2_front sec w ->
  exists hostv buffering part m t kept chunked body,
    w = ngx_fwd hostv buffering part m t kept chunked body /\
    ngx_fwd_ok_dev hostv m t (map trimf kept) = true /\
    forallb flr_ok (drop_names ngx_req_hidden kept) = true /\
    field_ok (host_hdr hostv) = true /\
    (chunked && negb buffering = true -> concat (part body) = body).
Proof.
  intros Hsec (hostv & buffering & part & hs & chunked & body & E & Hh & Hp).
  unfold ngx_v2_fwd in E. destruct (sec hs) as [[ps kept]|] eqn:Es; [|discriminate].
  destruct (H2Msg.ps_method ps) as [m|] eqn:Em; [|discriminate].
  destruct (H2Msg.ps_path ps) as [t|] eqn:Et; [|discriminate].
  injection E as <-.
  destruct (Hsec _ _ _ Es) as ([Hpm Hpt] & Hk & Ha).
  apply andb_true_iff in Hh as [Hh Hhv].
  destruct (drop_kept_ok kept Hk) as [Hd1 Hd2].
  exists hostv, buffering, part, m, t, kept, chunked, body.
  split; [reflexivity|]. split; [|split; [exact Hd2|split; [exact Hh|exact Hp]]].
  unfold ngx_fwd_ok_dev.
  rewrite (ngx_method_token m (Hpm m Em)), (ngx_path_slash t (Hpt t Et)), orb_true_r,
    (ngx_allowed_connect ps m Em Ha), Hh, Hhv, Hd1. reflexivity.
Qed.

(** Every write nginx makes for a request it accepted over HTTP/2 or
    HTTP/3 is in the widened class. *)
Theorem ngx_v2_front_ws sec w : sec_ok sec -> ngx_v2_front sec w -> qw_ok_ws w.
Proof.
  intros Hsec Hw.
  destruct (ngx_v2_front_inv sec w Hsec Hw)
    as (hostv & buffering & part & m & t & kept & chunked & body & -> & Hok & Hd & Hh & Hp).
  apply qw_ok_ws_of_trim; [|exact (ngx_fwd_flr _ _ _ _ _ _ _ _ Hh Hd)].
  rewrite <- (ngx_fwd_trim _ _ _ _ _ _ _ _ Hh).
  exact (proj1 (ngx_fwd_dev_is_qser hostv buffering part m t (map trimf kept) chunked body Hok Hp)).
Qed.

Corollary ngx_h2_front_ws w : ngx_h2_front w -> qw_ok_ws w.
Proof. apply ngx_v2_front_ws, sec_ok_h2. Qed.

Corollary ngx_h3_front_ws w : ngx_h3_front w -> qw_ok_ws w.
Proof. apply ngx_v2_front_ws, sec_ok_h3. Qed.

(** ** Into the HTTP/1.1 classes

    A write whose field values carry no edge whitespace ([qw_trim w = w])
    is a write of nginx's HTTP/1.1 class [ReqFwdDev.ngx_front_dev]; with a
    target in [request-target] it is in [NgxNode.ngx_front_ctl] and
    [ReqFwdDev.ngx_front_ctl]; with a visible-ASCII target, in
    [NgxTomcat.ngx_front_vis]; with no CTL in the values either, in
    [Pair.ngx_front].  Every pair theorem proved for those classes is then
    a theorem for HTTP/2 and HTTP/3 clients. *)
Lemma ngx_v2_front_trimmed sec w : sec_ok sec -> ngx_v2_front sec w -> qw_trim w = w ->
  exists hostv buffering part m t fs chunked body,
    w = ngx_fwd hostv buffering part m t fs chunked body /\
    ngx_fwd_ok_dev hostv m t fs = true /\
    (chunked && negb buffering = true -> concat (part body) = body).
Proof.
  intros Hsec Hw Htr.
  destruct (ngx_v2_front_inv sec w Hsec Hw)
    as (hostv & buffering & part & m & t & kept & chunked & body & -> & Hok & Hd & Hh & Hp).
  exists hostv, buffering, part, m, t, (map trimf kept), chunked, body.
  rewrite (ngx_fwd_trim _ _ _ _ _ _ _ _ Hh), Htr. auto.
Qed.

Lemma ngx_v2_front_dev sec w : sec_ok sec -> ngx_v2_front sec w -> qw_trim w = w -> ngx_front_dev w.
Proof. intros Hsec Hw Htr. exact (ngx_v2_front_trimmed sec w Hsec Hw Htr). Qed.

Definition rt_target (w : qwrite) : bool :=
  matchb request_target (qw_t w) && target_ok strict (qw_m w) (qw_t w).

Lemma ngx_v2_front_ctl sec w : sec_ok sec -> ngx_v2_front sec w -> qw_trim w = w ->
  rt_target w = true -> NgxNode.ngx_front_ctl w.
Proof.
  intros Hsec Hw Htr Ht.
  destruct (ngx_v2_front_trimmed sec w Hsec Hw Htr)
    as (hostv & buffering & part & m & t & fs & chunked & body & -> & Hok & Hp).
  unfold rt_target in Ht. rewrite andb_true_iff in Ht. destruct Ht as [Ht Htg].
  destruct (ngx_fwd_dev_is_qser hostv buffering part m t fs chunked body Hok Hp) as (_ & Em & Et & _).
  rewrite Em, Et in *.
  exists hostv, buffering, part, m, t, fs, chunked, body. auto.
Qed.

Lemma ngx_v2_front_vis sec w : sec_ok sec -> ngx_v2_front sec w -> qw_trim w = w ->
  forallb XReqLine.vis_byte (qw_t w) = true -> NgxTomcat.ngx_front_vis w.
Proof.
  intros Hsec Hw Htr Hv.
  destruct (ngx_v2_front_trimmed sec w Hsec Hw Htr)
    as (hostv & buffering & part & m & t & fs & chunked & body & -> & Hok & Hp).
  destruct (ngx_fwd_dev_is_qser hostv buffering part m t fs chunked body Hok Hp) as (_ & _ & Et & _).
  rewrite Et in Hv.
  exists [], hostv, buffering, part, m, t, fs, chunked, body.
  split; [|split; [reflexivity|auto]].
  unfold NgxTomcat.ngx_fwd_set. destruct (ngx_fwd _ _ _ _ _ _ _ _). reflexivity.
Qed.

Lemma ngx_v2_front_strict sec w : sec_ok sec -> ngx_v2_front sec w ->
  forallb field_ok (qw_fs w) = true -> rt_target w = true -> Pair.ngx_front w.
Proof.
  intros Hsec Hw Hfs Ht.
  assert (Htr : qw_trim w = w).
  { destruct w as [hx m t fs fr body]. unfold qw_trim. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
    f_equal. apply map_trimf_ctl. apply forallb_ctl_wider. exact Hfs. }
  destruct (ngx_v2_front_trimmed sec w Hsec Hw Htr)
    as (hostv & buffering & part & m & t & fs & chunked & body & -> & Hok & Hp).
  destruct (ngx_fwd_dev_is_qser hostv buffering part m t fs chunked body Hok Hp) as (_ & Em & Et & _).
  unfold rt_target in Ht. rewrite Em, Et, andb_true_iff in Ht. destruct Ht as [Ht Htg].
  exists hostv, buffering, part, m, t, fs, chunked, body. split; [reflexivity|split; [|exact Hp]].
  assert (Hd : forallb field_ok (drop_names ngx_req_hidden fs) = true).
  { revert Hfs. unfold ngx_fwd. destruct (chunked && negb buffering); cbn [qw_fs forallb];
      rewrite !andb_true_iff; tauto. }
  revert Hok. unfold ngx_fwd_ok_dev, Pair.ngx_fwd_ok. rewrite !andb_true_iff, orb_true_iff, !andb_true_iff.
  intros [[[[[Hm _] Hcn] Hh] Hhv] _]. repeat split; assumption.
Qed.

(** ** The pair theorems, HTTP/2 or HTTP/3 client side

    Each says: whatever nginx forwards on one upstream connection for the
    requests it accepted over HTTP/2 (or HTTP/3) -- streams of one client
    connection or of many, in any order nginx multiplexes them onto that
    upstream connection -- the back end takes a prefix of those requests,
    position by position the same method, target and content.  No input
    the client sends can make the back end see a request nginx did not
    forward. *)

Theorem pair_v2_ngx_ngx sec lim fuel ws : sec_ok sec ->
  Forall (ngx_v2_front sec) ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hsec H. apply (be_stream_prefix_on qw_ok_ws); [apply faithful_ws_ngx|].
  eapply Forall_impl; [|exact H]. intros w. exact (ngx_v2_front_ws sec w Hsec).
Qed.

Theorem pair_v2_ngx_hap sec fuel ws : sec_ok sec ->
  Forall (ngx_v2_front sec) ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hsec H. apply (be_stream_prefix_on qw_ok_ws); [apply faithful_ws_hap|].
  eapply Forall_impl; [|exact H]. intros w. exact (ngx_v2_front_ws sec w Hsec).
Qed.

(** Behind any RFC 9112 receiver (any profile), for targets in
    [request-target] -- the condition of [ReqFwdDev.pair_dev_ngx_rfc]. *)
Theorem pair_v2_ngx_rfc sec q fuel ws : sec_ok sec ->
  Forall (fun w => ngx_v2_front sec w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hsec H. apply (be_stream_prefix_on qw_ok_ws_rt); [apply faithful_ws_spec|].
  eapply Forall_impl; [|exact H]. intros w [Hw Ht]. exact (conj (ngx_v2_front_ws sec w Hsec Hw) Ht).
Qed.

(** Every Tomcat back end ([NgxTomcat.tomcat_be]: the profile model with
    D1/D2, its limits, closing after an early answer). *)
Theorem pair_v2_ngx_tomcat sec be fuel ws : sec_ok sec -> NgxTomcat.tomcat_be be ->
  Forall (fun w => ngx_v2_front sec w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hsec Hb H. apply (Expect.be_stream_prefix_close qw_ok_ws_rt); [apply tomcat_faithful_ws; exact Hb|].
  eapply Forall_impl; [|exact H]. intros w [Hw Ht]. exact (conj (ngx_v2_front_ws sec w Hsec Hw) Ht).
Qed.

(** Envoy behind ([EnvoyReq.envoy_be]), for values without edge
    whitespace and targets of visible ASCII: [EnvoyPair.pair_ngx_env]. *)
Theorem pair_v2_ngx_env sec be fuel ws : sec_ok sec -> EnvoyReq.envoy_be be ->
  Forall (fun w => ngx_v2_front sec w /\ qw_trim w = w /\ forallb XReqLine.vis_byte (qw_t w) = true) ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hsec Hb H. apply (EnvoyPair.pair_ngx_env be fuel ws Hb).
  eapply Forall_impl; [|exact H]. intros w (Hw & Htr & Hv). exact (ngx_v2_front_vis sec w Hsec Hw Htr Hv).
Qed.

(** Node.js behind, every split of the forwarded bytes into reads, with
    or without an [upgrade] listener: [NgxNode.pair_ngx_node_reads]. *)
Theorem pair_v2_ngx_node sec upg ws reads z : sec_ok sec ->
  Forall (fun w => ngx_v2_front sec w /\ qw_trim w = w /\ rt_target w = true) ws ->
  concat reads ++ z = qstream ws ->
  exists k, k <= length ws /\
    map NgxNode.lview (NodeReq.node_msgs upg reads) = map qw_view (firstn k ws).
Proof.
  intros Hsec H. apply NgxNode.pair_ngx_node_reads.
  eapply Forall_impl; [|exact H]. intros w (Hw & Htr & Ht). exact (ngx_v2_front_ctl sec w Hsec Hw Htr Ht).
Qed.

(** Pingora behind, for writes in the strict grammar: [PingoraFwd.pair_ngx_pg]. *)
Theorem pair_v2_ngx_pg sec fuel ws : sec_ok sec ->
  Forall (fun w => ngx_v2_front sec w /\ forallb field_ok (qw_fs w) = true /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream PingoraFwd.be_pg fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros Hsec H. apply PingoraFwd.pair_ngx_pg.
  eapply Forall_impl; [|exact H]. intros w (Hw & Hf & Ht). exact (ngx_v2_front_strict sec w Hsec Hw Hf Ht).
Qed.

(** ** A request cut short

    With [proxy_request_buffering off] nginx starts writing before the
    stream has ended.  If the stream then fails (a reset, a body shorter
    or longer than its Content-Length -- refused before the excess bytes
    are passed on), nginx finalizes the request and closes the upstream
    connection: what the back end got is the complete writes, then a
    strict prefix [a] of one more write.  The back end reads a prefix of
    the complete ones, and nothing from [a].  (With buffering on, the
    default, nothing is written before the stream has ended.) *)
Theorem pair_v2_ngx_abort_ngx sec lim early fuel ws w a s reads : sec_ok sec ->
  Forall (ngx_v2_front sec) ws -> ngx_v2_front sec w -> qw_bytes w = a ++ s -> s <> [] ->
  concat reads = qstream ws ++ a ->
  exists k, k <= length ws /\
    fst (NgxNgx.ngx_rd lim early (fun _ => false) fuel [] reads) = map qw_view (firstn k ws).
Proof.
  intros Hsec Hws Hw Ha Hs Hc.
  assert (Hf : faithful_on qw_ok_ws (be_ngx lim)) by apply faithful_ws_ngx.
  assert (Ht : NgxNgx.tail_ok qw_ok_ws a)
    by (right; exists w, s; split; [exact (ngx_v2_front_ws sec w Hsec Hw)|auto]).
  assert (Hws' : Forall qw_ok_ws ws)
    by (eapply Forall_impl; [|exact Hws]; intros w'; exact (ngx_v2_front_ws sec w' Hsec)).
  destruct (NgxNgx.ngx_rd_prefix qw_ok_ws lim early (fun _ => false) fuel [] a Hf Ht ws [] reads Hws'
              ltac:(rewrite NgxNgx.conn_nosw; exact Hc)) as (k & Hk & Hv & _).
  rewrite NgxNgx.reqs_nosw in Hk, Hv. exists k. auto.
Qed.

Theorem pair_v2_ngx_abort_rfc sec q fuel ws w a s : sec_ok sec ->
  Forall (fun w => ngx_v2_front sec w /\ rt_target w = true) ws ->
  ngx_v2_front sec w -> rt_target w = true -> qw_bytes w = a ++ s -> s <> [] ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws ++ a) = map qw_view (firstn k ws).
Proof.
  intros Hsec Hws Hw Ht Ha Hs.
  apply (EnvoyPair.abort_then_close_on qw_ok_ws_rt q fuel ws w a s (faithful_ws_spec q)).
  - eapply Forall_impl; [|exact Hws]. intros w' [Hw' Ht']. exact (conj (ngx_v2_front_ws sec w' Hsec Hw') Ht').
  - exact (conj (ngx_v2_front_ws sec w Hsec Hw) Ht).
  - exact Ha.
  - exact Hs.
Qed.

(** ** The HTTP/2 and HTTP/3 forms *)

Corollary pair_h2_ngx_ngx lim fuel ws : Forall ngx_h2_front ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_ngx_ngx, sec_ok_h2. Qed.

Corollary pair_h3_ngx_ngx lim fuel ws : Forall ngx_h3_front ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_ngx_ngx, sec_ok_h3. Qed.

Corollary pair_h2_ngx_hap fuel ws : Forall ngx_h2_front ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_ngx_hap, sec_ok_h2. Qed.

Corollary pair_h3_ngx_hap fuel ws : Forall ngx_h3_front ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_ngx_hap, sec_ok_h3. Qed.

Corollary pair_h2_ngx_rfc q fuel ws : Forall (fun w => ngx_h2_front w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_ngx_rfc, sec_ok_h2. Qed.

Corollary pair_h3_ngx_rfc q fuel ws : Forall (fun w => ngx_h3_front w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_ngx_rfc, sec_ok_h3. Qed.

Corollary pair_h2_ngx_tomcat be fuel ws : NgxTomcat.tomcat_be be ->
  Forall (fun w => ngx_h2_front w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_ngx_tomcat, sec_ok_h2. Qed.

Corollary pair_h3_ngx_tomcat be fuel ws : NgxTomcat.tomcat_be be ->
  Forall (fun w => ngx_h3_front w /\ rt_target w = true) ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof. apply pair_v2_ngx_tomcat, sec_ok_h3. Qed.

(** ** The generic translators, in front of the implementations

    [DowngradeAgree.ser_sp] and [DowngradeChunked.ser_ch] write field
    lines as "name: value" ([DowngradeAgree.lf]), i.e. [ser_field] of the
    value with one SP in front: a write of the widened class.  So the
    checked translators of [DowngradeAgree] (Content-Length from the DATA
    frames) and [DowngradeChunked] (chunked, trailers not passed as a
    trailer section) are front ends for every back end faithful on that
    class -- nginx, HAProxy, every RFC profile, every Tomcat back end --
    not only for RFC profiles. *)

Definition spf (f : field) : field := (fst f, SP :: snd f).

Lemma lf_spf f : DowngradeAgree.lf f = ser_field (spf f).
Proof. destruct f as [n v]. reflexivity. Qed.

Lemma flat_map_lf fs : flat_map DowngradeAgree.lf fs = flat_map ser_field (map spf fs).
Proof. induction fs as [|f fs IH]; [reflexivity|]. cbn [flat_map map]. rewrite lf_spf, IH. reflexivity. Qed.

Lemma trimf_spf f : field_ok f = true -> trimf (spf f) = f.
Proof.
  destruct f as [n v]. unfold field_ok. cbn [fst snd]. rewrite !andb_true_iff. intros [_ Ht].
  apply bytes_eqb_eq in Ht. unfold trimf, spf, trim. cbn [fst snd].
  change (ltrim (SP :: v)) with (ltrim v). fold (trim v). rewrite Ht. reflexivity.
Qed.

Lemma map_trimf_spf fs : forallb field_ok fs = true -> map trimf (map spf fs) = fs.
Proof.
  induction fs as [|f fs IH]; [reflexivity|]. cbn [forallb map]. rewrite andb_true_iff.
  intros [Hf Hfs]. rewrite (trimf_spf f Hf), (IH Hfs). reflexivity.
Qed.

Lemma forallb_flr_spf fs : forallb field_ok fs = true -> forallb flr_ok (map spf fs) = true.
Proof.
  induction fs as [|f fs IH]; [reflexivity|]. cbn [forallb map]. rewrite !andb_true_iff.
  intros [Hf Hfs]. split; [|exact (IH Hfs)].
  destruct f as [n v]. unfold field_ok in Hf. cbn [fst snd] in Hf. rewrite !andb_true_iff in Hf.
  destruct Hf as [[_ Hv] _]. unfold flr_ok, spf. cbn [snd].
  apply matchb_spec, flr_ctl_sub, DowngradeAgree.flr_sp, matchb_spec, Hv.
Qed.

Definition rview (r : request) : bytes * bytes * bytes := (req_method r, req_target r, req_body r).

(** Content-Length framing ([BfClFromData]). *)
Definition qw_of_sp (r : request) : qwrite :=
  mkQw hex (req_method r) (req_target r) (map spf (req_fields r)) QLen (req_body r).

Lemma qw_of_sp_bytes r : qw_bytes (qw_of_sp r) = DowngradeAgree.ser_sp r.
Proof.
  unfold qw_bytes, qw_of_sp, qser, DowngradeAgree.ser_sp. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body qpayload].
  rewrite flat_map_lf. reflexivity.
Qed.

Lemma qw_of_sp_ok r : ser_ok r = true -> bytes_eqb (req_method r) s_CONNECT = false ->
  qw_ok_ws_rt (qw_of_sp r).
Proof.
  destruct r as [m t [maj minor] fs body tr]. unfold ser_ok.
  cbn [req_method req_target req_version req_fields req_body req_trailers fst snd].
  intros H Hcn. rewrite !andb_true_iff in H.
  destruct H as [[[[[[[[[[Hm Ht] Htg] _] _] Hfs] Hho] Hte] _] Hcl] _].
  unfold qw_ok_ws_rt, qw_ok_ws, rt_target, qw_of_sp.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body req_method req_target req_fields req_body].
  rewrite (map_trimf_spf fs Hfs).
  split; [split; [apply hex_hx_ok|split]|].
  - unfold qser_ok_ws. rewrite ?(map_trimf_spf fs Hfs), (forallb_flr_spf fs Hfs), andb_true_r.
    unfold qser_ok_dev. rewrite Hm, Ht, Htg, (forallb_ctl_wider fs Hfs), Hho, Hcn. reflexivity.
  - cbn [qfr_ok]. split; [apply is_nil_list_true in Hte; exact Hte|exact Hcl].
  - rewrite Ht, Htg. reflexivity.
Qed.

(** Chunked ([BfChunked]), when no trailer section is written. *)
Definition qw_of_ch (r : request) : qwrite :=
  mkQw hex (req_method r) (req_target r) (map spf (req_fields r)) (QChunk [req_body r] []) (req_body r).

Lemma qw_of_ch_bytes r : req_trailers r = [] -> qw_bytes (qw_of_ch r) = DowngradeChunked.ser_ch r.
Proof.
  intros Htr. unfold qw_bytes, qw_of_ch, qser, DowngradeChunked.ser_ch. rewrite Htr.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body qpayload].
  rewrite flat_map_lf. do 6 f_equal.
  unfold chunk_enc, H2Trans.chunked_body. cbn [flat_map].
  destruct (req_body r) as [|b body] eqn:Eb; [reflexivity|].
  cbn [chunk1 length Nat.eqb]. try rewrite DowngradeChunked.h2hex_is_hex.
  unfold CRLF_b, H2Trans.CRLF. rewrite !app_nil_r, <- !app_assoc. reflexivity.
Qed.

Lemma qw_of_ch_ok r : DowngradeChunked.ch_ok r = true -> qw_ok_ws_rt (qw_of_ch r).
Proof.
  destruct r as [m t [maj minor] fs body tr]. unfold DowngradeChunked.ch_ok.
  cbn [req_method req_target req_version req_fields req_body req_trailers fst snd].
  intros H. rewrite !andb_true_iff in H.
  destruct H as [[[[[[[[[[Hm Ht] Htg] _] _] Hfs] Hho] Hte] Hcl] _] Hcn].
  unfold qw_ok_ws_rt, qw_ok_ws, rt_target, qw_of_ch.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body req_method req_target req_fields req_body].
  rewrite (map_trimf_spf fs Hfs).
  split; [split; [apply hex_hx_ok|split]|].
  - unfold qser_ok_ws. rewrite ?(map_trimf_spf fs Hfs), (forallb_flr_spf fs Hfs), andb_true_r.
    unfold qser_ok_dev. rewrite Hm, Ht, Htg, (forallb_ctl_wider fs Hfs), Hho, Hcn. reflexivity.
  - cbn [qfr_ok]. split; [exact (DowngradeChunked.te_is_chunked_values fs Hte)|].
    split; [apply is_nil_list_true in Hcl; exact Hcl|].
    split; [apply app_nil_r|reflexivity].
  - rewrite Ht, Htg. reflexivity.
Qed.

(** The back ends, on the class the translators write. *)
Lemma close_ws_ngx lim : Expect.faithful_close_on qw_ok_ws_rt (be_ngx lim).
Proof.
  apply Expect.faithful_close_wider. apply (faithful_on_mono _ qw_ok_ws); [intros w [H _]; exact H|].
  apply faithful_ws_ngx.
Qed.

Lemma close_ws_hap : Expect.faithful_close_on qw_ok_ws_rt be_hap.
Proof.
  apply Expect.faithful_close_wider. apply (faithful_on_mono _ qw_ok_ws); [intros w [H _]; exact H|].
  apply faithful_ws_hap.
Qed.

Lemma close_ws_spec q : Expect.faithful_close_on qw_ok_ws_rt (be_spec q).
Proof. apply Expect.faithful_close_wider, faithful_ws_spec. Qed.

(** One connection of translated requests, whatever the framing of each. *)
Theorem trans_pair_on be fuel ws : Expect.faithful_close_on qw_ok_ws_rt be -> Forall qw_ok_ws_rt ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof. intros Hb H. exact (Expect.be_stream_prefix_close qw_ok_ws_rt be fuel ws Hb H). Qed.

(** [BfClFromData]: the streams an HTTP/2 or HTTP/3 front end forwards
    ([DowngradeAgree.forwarded], any acceptor -- [H2Msg.accept] at any
    message profile, [H3Msg.h3_accept]), translated by
    [H2Trans.serialize], put on one back-end connection: the back end
    takes a prefix of them, with the same method, target and content.
    CONNECT is [H2Connect]'s. *)
Theorem trans_pair_h2 (acc : DowngradeAgree.acceptor) t be fuel w :
  H2Trans.tp_body t = Downgrade.BfClFromData -> Expect.faithful_close_on qw_ok_ws_rt be ->
  Forall (fun q => bytes_eqb (H2Msg.q_method q) s_CONNECT = false) (DowngradeAgree.forwarded acc t w) ->
  let qs := DowngradeAgree.forwarded acc t w in
  exists k, k <= length qs /\
    be_stream be fuel (flat_map (H2Trans.serialize t) qs) =
    map rview (firstn k (map (DowngradeAgree.h1_req t) qs)).
Proof.
  intros Hbf Hb Hcn qs.
  assert (E : flat_map (H2Trans.serialize t) qs = qstream (map qw_of_sp (map (DowngradeAgree.h1_req t) qs))).
  { clearbody qs. clear Hcn. unfold qstream. induction qs as [|q qs IH]; [reflexivity|].
    cbn [flat_map map]. rewrite IH, qw_of_sp_bytes, (DowngradeAgree.serialize_from_data _ _ Hbf). reflexivity. }
  assert (Hok : Forall qw_ok_ws_rt (map qw_of_sp (map (DowngradeAgree.h1_req t) qs))).
  { pose proof (DowngradeAgree.forwarded_ok acc t w) as Hf. fold qs in Hf.
    apply Forall_map, Forall_map. apply Forall_forall. intros q Hq.
    pose proof (proj1 (Forall_forall _ _) Hf q Hq) as H1. pose proof (proj1 (Forall_forall _ _) Hcn q Hq) as H2.
    unfold DowngradeAgree.fwd_ok, DowngradeAgree.h1_ok in H1. apply andb_true_iff in H1 as [H1 _].
    exact (qw_of_sp_ok _ H1 H2). }
  rewrite E. destruct (trans_pair_on be fuel _ Hb Hok) as (k & Hk & Ek).
  exists k. rewrite !length_map in Hk. split; [exact Hk|]. rewrite Ek, !firstn_map, !map_map. reflexivity.
Qed.

(** [BfChunked], trailers not written as a trailer section
    ([tp_trailers] is not [TrChunked]). *)
Theorem trans_pair_h2_chunked (acc : DowngradeAgree.acceptor) t be fuel w :
  H2Trans.tp_body t = Downgrade.BfChunked -> H2Trans.tp_trailers t <> Downgrade.TrChunked ->
  Expect.faithful_close_on qw_ok_ws_rt be ->
  let qs := DowngradeChunked.forwarded_ch acc t w in
  exists k, k <= length qs /\
    be_stream be fuel (flat_map (H2Trans.serialize t) qs) =
    map rview (firstn k (map (DowngradeChunked.ch_req t) qs)).
Proof.
  intros Hbf Htr Hb qs.
  assert (Ht0 : forall q, req_trailers (DowngradeChunked.ch_req t q) = []).
  { intros q. unfold DowngradeChunked.ch_req, DowngradeChunked.ch_trailers. cbn [req_trailers].
    destruct (H2Trans.tp_trailers t); [reflexivity|congruence|reflexivity]. }
  assert (E : flat_map (H2Trans.serialize t) qs = qstream (map qw_of_ch (map (DowngradeChunked.ch_req t) qs))).
  { clearbody qs. unfold qstream. induction qs as [|q qs IH]; [reflexivity|].
    cbn [flat_map map]. rewrite IH, (qw_of_ch_bytes _ (Ht0 q)), (DowngradeChunked.serialize_chunked _ _ Hbf).
    reflexivity. }
  assert (Hok : Forall qw_ok_ws_rt (map qw_of_ch (map (DowngradeChunked.ch_req t) qs))).
  { pose proof (DowngradeChunked.forwarded_ch_ok acc t w) as Hf. fold qs in Hf.
    apply Forall_map, Forall_map. eapply Forall_impl; [|exact Hf]. intros q H1.
    unfold DowngradeChunked.fwd_ok_ch, DowngradeChunked.h1_ok_ch in H1. apply andb_true_iff in H1 as [H1 _].
    exact (qw_of_ch_ok _ H1). }
  rewrite E. destruct (trans_pair_on be fuel _ Hb Hok) as (k & Hk & Ek).
  exists k. rewrite !length_map in Hk. split; [exact Hk|]. rewrite Ek, !firstn_map, !map_map. reflexivity.
Qed.

(** ** The response direction

    The upstream hop is HTTP/1.1 whatever the client spoke, so the
    response-direction pair theorems ([RPairs]) apply as they are once the
    request direction is known: nginx's response reader takes, for the
    i-th request it forwarded, the back end's answer to that request and
    nothing else.  nginx then sends that answer on the stream the request
    came from; the client side cannot mix answers up, since HTTP/2 and
    HTTP/3 frame each response on its own stream, and
    [DowngradeAgree.up_translate_accepted] says the client reads the
    status and content unchanged. *)

Import RPair RPairImpl RespWriters RPairs.

Theorem rpair_v2_ngx_ngx sec lim lim' fuel eof ws serve : sec_ok sec ->
  Forall (ngx_v2_front sec) ws -> answers NgxW.ngx_writes eof serve ->
  reads_answers (rd_ngx lim') eof ws (be_stream (be_ngx lim) fuel (qstream ws)) serve.
Proof.
  intros Hsec Hws Hs. apply (rpair_gen NgxW.ngx_writes); [apply rfaithful_ngx|exact NgxW.ngx_writes_ok| |exact Hs].
  destruct (pair_v2_ngx_ngx sec lim fuel ws Hsec Hws) as (k & Hk & E). exists k. auto.
Qed.

Theorem rpair_v2_ngx_hap sec lim fuel eof ws serve : sec_ok sec ->
  Forall (ngx_v2_front sec) ws -> answers HapW.hap_writes eof serve ->
  reads_answers (rd_ngx lim) eof ws (be_stream be_hap fuel (qstream ws)) serve.
Proof.
  intros Hsec Hws Hs. apply (rpair_gen HapW.hap_writes); [apply rfaithful_ngx|exact HapW.hap_writes_ok| |exact Hs].
  destruct (pair_v2_ngx_hap sec fuel ws Hsec Hws) as (k & Hk & E). exists k. auto.
Qed.

Theorem rpair_v2_ngx_tomcat sec be lim fuel eof ws serve : sec_ok sec -> NgxTomcat.tomcat_be be ->
  Forall (fun w => ngx_v2_front sec w /\ rt_target w = true) ws -> answers tc_writes eof serve ->
  reads_answers (rd_ngx lim) eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hsec Hb Hws Hs. apply (rpair_gen tc_writes); [apply rfaithful_ngx|exact tc_writes_rw| |exact Hs].
  destruct (pair_v2_ngx_tomcat sec be fuel ws Hsec Hb Hws) as (k & Hk & E). exists k. auto.
Qed.

Theorem rpair_v2_ngx_node sec lim fuel eof ws serve : sec_ok sec ->
  Forall (fun w => ngx_v2_front sec w /\ forallb field_ok (qw_fs w) = true /\ rt_target w = true) ws ->
  answers node_writes eof serve ->
  reads_answers (rd_ngx lim) eof ws (be_stream PingoraFwd.be_node fuel (qstream ws)) serve.
Proof.
  intros Hsec Hws Hs. apply rpair_ngx_node; [|exact Hs].
  eapply Forall_impl; [|exact Hws]. intros w (Hw & Hf & Ht). exact (ngx_v2_front_strict sec w Hsec Hw Hf Ht).
Qed.

