(** * Forwarded requests written "name: value"

    [ReqFwd.qser] writes each field line as "name:value".  nginx's
    [ngx_http_proxy_create_request] writes "name: value" (one SP after the
    colon; [bridge/theories/BridgeProxyRequest.v] proves the C code writes
    exactly [qw_bytes_sp] of [Pair.ngx_fwd]).  This file shows that the
    back ends read the SP as OWS: on [qw_bytes_sp] the nginx and HAProxy
    implementation models, and every [spec] profile, take the same method,
    target and content as on [qw_bytes], and stop at the same byte.  The
    pair theorems for nginx in front then hold for the bytes nginx really
    writes: [pair_ngx_ngx_sp], [pair_ngx_hap_sp], [pair_ngx_rfc_sp].

    The field-line step is [DowngradeAgree.ser_fields_sp_ok] (strict
    reading of "name: value" lines, value trimmed back). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Deviation H1Ser FwdSer NgxChunked NgxHeaders NgxReqLine NgxReq
  HapReqLine HapHeaders HapChunked HapReq ReqFwd ReqFwdDev Pair.
From FvHttp Require H2Trans DowngradeAgree.
Import ListNotations.

(** ** The writer *)

Definition ser_field_sp (f : field) : bytes := fst f ++ COLON :: SP :: snd f ++ CRLF_b.

Definition qser_sp (hx : nat -> bytes) (m t : bytes) (fs : list field) (fr : qfr)
    (body : bytes) : bytes :=
  m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field_sp fs ++ CRLF_b ++
  qpayload hx fr body.

Definition qw_bytes_sp (w : qwrite) : bytes :=
  qser_sp (qw_hx w) (qw_m w) (qw_t w) (qw_fs w) (qw_fr w) (qw_body w).

Definition qstream_sp (ws : list qwrite) : bytes := flat_map qw_bytes_sp ws.

(** The same bytes as [qw_bytes] of a write with one SP in front of every
    field value. *)
Definition sp_values (fs : list field) : list field := map (fun f => (fst f, SP :: snd f)) fs.

Definition sp_w (w : qwrite) : qwrite :=
  mkQw (qw_hx w) (qw_m w) (qw_t w) (sp_values (qw_fs w)) (qw_fr w) (qw_body w).

Lemma qw_bytes_sp_values hx m t fs fr body :
  qw_bytes_sp (mkQw hx m t fs fr body) = qw_bytes (mkQw hx m t (sp_values fs) fr body).
Proof.
  assert (H : flat_map ser_field_sp fs = flat_map ser_field (sp_values fs)).
  { unfold sp_values. induction fs as [|f fs IH]; [reflexivity|]. cbn [flat_map map]. rewrite IH. reflexivity. }
  unfold qw_bytes_sp, qw_bytes, qser_sp, qser. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  rewrite H. reflexivity.
Qed.

Lemma qw_bytes_sp_w w : qw_bytes (sp_w w) = qw_bytes_sp w.
Proof. destruct w as [hx m t fs fr body]. unfold sp_w. cbn. symmetry. apply qw_bytes_sp_values. Qed.

Lemma qstream_sp_map ws : qstream (map sp_w ws) = qstream_sp ws.
Proof.
  induction ws as [|w ws IH]; [reflexivity|].
  unfold qstream, qstream_sp in *. cbn [map flat_map]. rewrite qw_bytes_sp_w, IH. reflexivity.
Qed.

(** ** Round trip *)

Lemma ser_field_sp_lf f : ser_field_sp f = DowngradeAgree.lf f.
Proof. destruct f as [n v]. reflexivity. Qed.

Theorem qser_sp_roundtrip hx m t fs fr body y :
  hx_ok hx -> qser_ok m t fs = true -> qfr_ok fs fr body ->
  Req strict (qser_sp hx m t fs fr body ++ y)
      (mkRequest m t (1, 1) fs body (qtr fr)) y (negb (persistent 1 fs)).
Proof.
  intros Hx Hok Hfr. unfold qser_ok in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[Hm Ht] Htg] Hfs] Hho] Hcn].
  apply matchb_spec in Hm, Ht.
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  assert (Hb : Body strict 1 fs (qpayload hx fr body ++ y) body (qtr fr) y false).
  { destruct fr as [|cs tr]; cbn [qpayload qtr] in *.
    - destruct Hfr as [Hte Hcl]. unfold cl_ok in Hcl.
      destruct (field_values s_content_length fs) as [|v [|v' vs]] eqn:Ecl; try discriminate.
      + apply is_nil_true in Hcl. subst body. cbn [app]. apply B_none; assumption.
      + apply andb_true_iff in Hcl as [Hc Hn]. apply matchb_spec in Hc. apply Nat.eqb_eq in Hn.
        eapply B_length; auto; rewrite Ecl; rewrite ?(cl_elems_single v Hc), ?(cl_pieces_single v Hc).
        * discriminate.
        * constructor; [exact Hc|constructor].
        * constructor; [exact Hn|constructor].
        * simpl. lia.
    - destruct Hfr as (Hte & Hcl & Hcs & Htr). subst body.
      replace false with (negb (is_nil_list (field_values s_content_length fs)) || (1 =? 0))
        by (rewrite Hcl; reflexivity).
      apply B_chunked; rewrite ?Hte, ?te_chunked_elems.
      + discriminate.
      + discriminate.
      + constructor; [apply matchb_spec; reflexivity|constructor].
      + reflexivity.
      + intros HH; exfalso; apply HH; exact Hcl.
      + discriminate.
      + intros HH; exfalso; apply HH; reflexivity.
      + cbn. discriminate.
      + cbn. discriminate.
      + apply chunk_roundtrip; assumption. }
  assert (Hlf : flat_map ser_field_sp fs = flat_map DowngradeAgree.lf fs).
  { apply flat_map_ext. exact ser_field_sp_lf. }
  assert (E : qser_sp hx m t fs fr body ++ y =
              (m ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF ::
              (flat_map DowngradeAgree.lf fs ++ CRLF_b ++ qpayload hx fr body ++ y)).
  { unfold qser_sp. rewrite Hlf. repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. eapply R_intro.
  - eapply H_start.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|].
      constructor; [reflexivity|]. apply Forall_app.
      split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
    + exact (RL_strict strict m t s_HTTP11 Hm Ht Hv).
    + exact (DowngradeAgree.ser_fields_sp_ok fs None [] true (qpayload hx fr body ++ y) eq_refl Hfs).
  - reflexivity.
  - exact Htg.
  - exact Hho.
  - exact (conn_noctl_fields fs Hfs).
  - unfold ReqBody. apply negb_true_iff in Hcn. rewrite Hcn. exact Hb.
  - intros Hc. split; [reflexivity|]. destruct (persistent 1 fs); [reflexivity|discriminate Hc].
Qed.

(** ** Each back end reads the SP as OWS *)

Theorem qser_sp_backend_ngx lim hx m t fs fr body y m' t' v' fs' b' r' c' :
  hx_ok hx -> qser_ok m t fs = true -> qfr_ok fs fr body ->
  ngx_req lim (qser_sp hx m t fs fr body ++ y) = NAccept m' t' v' fs' b' r' c' ->
  m' = m /\ t' = t /\ b' = body /\ r' = y.
Proof.
  intros Hx Hok Hfr Hn.
  destruct (ngx_req_agree lim strict _ _ _ _ _ _ _ _ _ _ _ strict_ngx_agree Hn
              (qser_sp_roundtrip hx m t fs fr body y Hx Hok Hfr)) as (Hm & Ht & Hb & Hr).
  cbn in Hm, Ht, Hb. auto.
Qed.

Theorem qser_sp_backend_hap hx m t fs fr body y m' u' v' fs' b' tr' r' c' :
  hx_ok hx -> qser_ok m t fs = true -> qfr_ok fs fr body ->
  hap_req (qser_sp hx m t fs fr body ++ y) = RAccept m' u' v' fs' b' tr' r' c' ->
  m' = m /\ u' = t /\ b' = body /\ r' = y.
Proof.
  intros Hx Hok Hfr Hh.
  destruct (hap_req_agree strict _ _ _ _ _ _ _ _ _ _ _ _ Hh
              (qser_sp_roundtrip hx m t fs fr body y Hx Hok Hfr)) as (Hm & Ht & Hb & Hr).
  cbn in Hm, Ht, Hb. auto.
Qed.

Corollary qser_sp_all_profiles q hx m t fs fr body y :
  hx_ok hx -> qser_ok m t fs = true -> qfr_ok fs fr body ->
  exists r' c', spec q (qser_sp hx m t fs fr body ++ y) = OAccept r' y c' /\
    req_method r' = m /\ req_target r' = t /\ req_body r' = body.
Proof.
  intros Hx Hok Hfr.
  destruct (spec_complete q _ _ _ _
              (Req_mono strict q (profile_le_strict q) _ _ _ _
                 (qser_sp_roundtrip hx m t fs fr body y Hx Hok Hfr)))
    as (r' & c' & E & (Hm & Ht & _ & _ & Hbb & _)).
  exists r', c'. cbn in Hm, Ht, Hbb. auto.
Qed.

(** ** Faithfulness on the SP form *)

(** The writes [sp_w w] for a well-formed [w]: their [qw_bytes] are the
    "name: value" bytes of [w]. *)
Definition qw_ok_sp (w' : qwrite) : Prop := exists w, w' = sp_w w /\ qw_ok w.

Lemma faithful_sp_ngx lim : faithful_on qw_ok_sp (be_ngx lim).
Proof.
  split; [reflexivity|].
  intros w' y (w & -> & Hx & Hok & Hfr). rewrite qw_bytes_sp_w.
  destruct w as [hx m t fs fr body]. unfold be_ngx, qw_bytes_sp. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (ngx_req lim (qser_sp hx m t fs fr body ++ y)) eqn:E; [|exact I|exact I].
  destruct (qser_sp_backend_ngx lim hx m t fs fr body y _ _ _ _ _ _ _ Hx Hok Hfr E)
    as (-> & -> & -> & ->). auto.
Qed.

Lemma faithful_sp_hap : faithful_on qw_ok_sp be_hap.
Proof.
  split; [reflexivity|].
  intros w' y (w & -> & Hx & Hok & Hfr). rewrite qw_bytes_sp_w.
  destruct w as [hx m t fs fr body]. unfold be_hap, qw_bytes_sp. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (hap_req (qser_sp hx m t fs fr body ++ y)) eqn:E; [|exact I|exact I].
  destruct (qser_sp_backend_hap hx m t fs fr body y _ _ _ _ _ _ _ _ Hx Hok Hfr E)
    as (-> & -> & -> & ->). auto.
Qed.

Lemma faithful_sp_spec q : faithful_on qw_ok_sp (be_spec q).
Proof.
  split; [unfold be_spec; rewrite spec_nil; reflexivity|].
  intros w' y (w & -> & Hx & Hok & Hfr). rewrite qw_bytes_sp_w.
  destruct w as [hx m t fs fr body]. unfold be_spec, qw_bytes_sp. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (qser_sp_all_profiles q hx m t fs fr body y Hx Hok Hfr) as (r' & c' & E & Hm & Ht & Hb).
  rewrite E. auto.
Qed.

(** ** The pair theorem on the SP form *)

Theorem be_stream_prefix_sp be fuel ws :
  faithful_on qw_ok_sp be -> Forall qw_ok ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream_sp ws) = map qw_view (firstn k ws).
Proof.
  intros Hf Hws.
  assert (Hm : Forall qw_ok_sp (map sp_w ws)).
  { apply Forall_map. eapply Forall_impl; [|exact Hws]. intros w Hw. exists w. auto. }
  destruct (be_stream_prefix_on qw_ok_sp be fuel (map sp_w ws) Hf Hm) as (k & Hk & E).
  exists k. rewrite length_map in Hk. split; [exact Hk|].
  rewrite <- qstream_sp_map, E, firstn_map, map_map. reflexivity.
Qed.

(** nginx in front, as it really writes field lines ("name: value"). *)
Theorem pair_ngx_ngx_sp lim fuel ws :
  Forall ngx_front ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream_sp ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply be_stream_prefix_sp; [apply faithful_sp_ngx|].
  eapply Forall_impl; [|exact H]. exact ngx_front_ok.
Qed.

Theorem pair_ngx_hap_sp fuel ws :
  Forall ngx_front ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream_sp ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply be_stream_prefix_sp; [apply faithful_sp_hap|].
  eapply Forall_impl; [|exact H]. exact ngx_front_ok.
Qed.

Theorem pair_ngx_rfc_sp q fuel ws :
  Forall ngx_front ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream_sp ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply be_stream_prefix_sp; [apply faithful_sp_spec|].
  eapply Forall_impl; [|exact H]. exact ngx_front_ok.
Qed.
