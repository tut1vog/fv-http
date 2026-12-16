(** * [ngx_http_proxy_create_request]: what the C code writes is [Pair.ngx_fwd].

    - [Pair.ngx_fwd] (fv-http): the request nginx 1.31.10 writes to the
      upstream, read from the source by hand; it is the front-end writer
      in every [pair_ngx_*] theorem;
    - [SpecProxyRequest.request] (fv-nginx, pinned in [bridge/nginx/]):
      the VST proof [Verif_pcr_main.body_pcr] shows the compiled C code
      writes exactly these bytes into the buffer it allocates, then links
      the client's body buffers after it.

    The configuration is the default one the fv-http model is about:
    [proxy_pass] with no URI part and nothing else configured, so the
    header script is [default_entries] and the hash hides
    [default_hidden]; [proxy_request_buffering on], so
    [$proxy_internal_chunked] is empty and [$proxy_internal_body_length]
    is the length of the content nginx read in full.

    [create_request_bridge]: on every request, the bytes the C code writes
    (the header block, then the content) are the bytes of
    [Pair.ngx_fwd hostv true part m t fs ch body] with each field line
    written "name: value" ([qw_bytes_sp]).  fv-http's [qser] writes
    "name:value"; [qw_bytes_sp_values] says the two are the same
    [qser] up to one SP at the start of each field value, which every
    field-line reader removes as OWS ([DowngradeAgree.flush_strict_field_sp]
    for the RFC reader).  [create_request_bridge_qw] states the bridge in
    that form. *)

From Stdlib Require Import List Bool Arith Lia ZArith NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer ReqFwd Pair.
From FvHttp Require NgxFwd.
From FvNgxBridge Require ReqLineStep.
From NginxFV Require SpecProxyRequest.
Import ListNotations.

Module C := NginxFV.SpecProxyRequest.
Notation bz := ReqLineStep.bz.
Notation zs := ReqLineStep.zs.

(** ** The wire form nginx uses: "name: value" *)

Definition ser_field_sp (f : field) : bytes := fst f ++ COLON :: SP :: snd f ++ CRLF_b.

Definition qser_sp (hx : nat -> bytes) (m t : bytes) (fs : list field) (fr : qfr)
    (body : bytes) : bytes :=
  m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field_sp fs ++ CRLF_b ++
  qpayload hx fr body.

Definition qw_bytes_sp (w : qwrite) : bytes :=
  qser_sp (qw_hx w) (qw_m w) (qw_t w) (qw_fs w) (qw_fr w) (qw_body w).

(** The same message with one SP in front of every field value. *)
Definition sp_values (fs : list field) : list field := map (fun f => (fst f, SP :: snd f)) fs.

Lemma qw_bytes_sp_values hx m t fs fr body :
  qw_bytes_sp (mkQw hx m t fs fr body) = qw_bytes (mkQw hx m t (sp_values fs) fr body).
Proof.
  assert (H : flat_map ser_field_sp fs = flat_map ser_field (sp_values fs)).
  { unfold sp_values. induction fs as [|f fs IH]; [reflexivity|]. cbn [flat_map map]. rewrite IH. reflexivity. }
  unfold qw_bytes_sp, qw_bytes, qser_sp, qser. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  rewrite H. reflexivity.
Qed.

(** ** Bytes and numbers *)

Lemma zl_eqb_zs a b : C.zl_eqb (zs a) (zs b) = bytes_eqb a b.
Proof.
  apply eq_true_iff_eq. rewrite C.zl_eqb_eq, bytes_eqb_eq.
  split; [apply ReqLineStep.zs_inj | intros ->; reflexivity].
Qed.

Lemma existsb_zs x ns :
  existsb (C.zl_eqb (zs x)) (map zs ns) = existsb (bytes_eqb x) ns.
Proof. induction ns as [|n ns IH]; simpl; [reflexivity|]. rewrite zl_eqb_zs, IH. reflexivity. Qed.

Lemma digit_byte k : (k < 10)%nat ->
  bz (match Byte.of_nat (48 + k) with Some b => b | None => x30 end) = (48 + Z.of_nat k)%Z.
Proof.
  intros H. do 10 (destruct k as [|k]; [reflexivity|]). lia.
Qed.

Lemma dec_aux_digits f : forall g n acc,
  (1 <= f)%nat -> (Z.of_nat n < 10 ^ Z.of_nat f)%Z -> (n < g)%nat ->
  C.dec_aux f (Z.of_nat n) acc = zs (digits g n) ++ acc.
Proof.
  induction f as [|f IH]; intros g n acc Hf Hn Hg; [lia|].
  destruct g as [|g]; [lia|].
  cbn [C.dec_aux digits].
  assert (Hm : (Z.of_nat n mod 10 = Z.of_nat (n mod 10))%Z) by (rewrite Nat2Z.inj_mod; reflexivity).
  assert (Hd : (Z.of_nat n / 10 = Z.of_nat (n / 10))%Z) by (rewrite Nat2Z.inj_div; reflexivity).
  assert (Hk : (n mod 10 < 10)%nat) by (apply Nat.mod_upper_bound; lia).
  rewrite Hm, <- (digit_byte (n mod 10) Hk).
  destruct (n <? 10)%nat eqn:E.
  - apply Nat.ltb_lt in E. replace (Z.of_nat n <? 10)%Z with true by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
  - apply Nat.ltb_ge in E. replace (Z.of_nat n <? 10)%Z with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite Hd, (IH g (n / 10)).
    + unfold zs. rewrite map_app, <- app_assoc. reflexivity.
    + destruct f; [|lia]. exfalso. cbn in Hn. lia.
    + rewrite <- Hd. apply Z.div_lt_upper_bound; [lia|].
      rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hn by lia. lia.
    + assert (n / 10 < n)%nat by (apply Nat.div_lt; lia). lia.
Qed.

Lemma dec_corr n : (Z.of_nat n < 10 ^ 64)%Z -> C.dec (Z.of_nat n) = zs (dec n).
Proof.
  intros H. unfold C.dec, dec. rewrite (dec_aux_digits 64 (S n) n []); [apply app_nil_r|lia| |lia].
  exact H.
Qed.

Lemma dec_nonnil n : dec n = [] -> False.
Proof.
  unfold dec. cbn [digits]. destruct (n <? 10)%nat; [discriminate|].
  intro E. apply app_eq_nil in E as [_ E]. discriminate.
Qed.

(** ** The default configuration *)

Lemma default_hidden_zs : C.default_hidden = map zs ngx_req_hidden.
Proof. vm_compute. reflexivity. Qed.

(** A client header line as [ngx_http_process_request_headers] stores it. *)
Definition c_hdr (f : field) : C.hdr := C.Hdr (zs (fst f)) (zs (snd f)) (zs (lower (fst f))).

Lemma hdr_lines_drop fs :
  flat_map (C.hdr_line C.default_hidden) (map c_hdr fs) =
  zs (flat_map ser_field_sp (drop_names ngx_req_hidden fs)).
Proof.
  unfold drop_names. induction fs as [|[n v] fs IH]; [reflexivity|].
  cbn [map flat_map filter fst]. rewrite IH.
  unfold C.hdr_line at 1, C.is_hidden. cbn [c_hdr C.hlow C.hkey C.hval fst snd].
  rewrite default_hidden_zs, existsb_zs.
  destruct (existsb (bytes_eqb (lower n)) ngx_req_hidden); cbn [negb flat_map]; [reflexivity|].
  rewrite ReqLineStep.zs_app. unfold ser_field_sp, C.line, C.colon_sp, C.crlf. cbn [fst snd].
  unfold zs. rewrite !map_app. cbn [map]. rewrite !map_app. reflexivity.
Qed.

(** ** The bridge *)

Theorem create_request_bridge (icl ite : Z) (hostv : bytes) (part : bytes -> list bytes)
    (m t : bytes) (fs : list field) (ch : bool) (body : bytes) :
  icl <> ite -> hostv <> [] -> (Z.of_nat (length body) < 10 ^ 64)%Z ->
  C.request (C.proxy_vf icl ite (Z.of_nat (length body)) false) C.default_hidden
    (zs m) (zs t) (zs hostv) (C.default_entries icl ite) (map c_hdr fs) ++ zs body =
  zs (qw_bytes_sp (ngx_fwd hostv true part m t fs ch body)).
Proof.
  intros Hie Hh Hb.
  unfold ngx_fwd. rewrite andb_false_r.
  unfold qw_bytes_sp, qser_sp. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body qpayload].
  unfold C.request. rewrite hdr_lines_drop.
  cbn [flat_map C.default_entries].
  unfold C.ent_line at 1 2, C.vval, C.proxy_vf. cbn [C.eidx C.ekey].
  rewrite !Z.eqb_refl.
  replace (ite =? icl)%Z with false by (symmetry; apply Z.eqb_neq; congruence).
  replace (Z.of_nat (length body) <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite (dec_corr _ Hb).
  destruct (dec (length body)) as [|d ds] eqn:Ed.
  { exfalso. exact (dec_nonnil _ Ed). }
  unfold C.host_line. destruct hostv as [|h hv]; [congruence|].
  assert (Hcl : cl_hdr (length body) = (fst (cl_hdr 0), d :: ds))
    by (unfold cl_hdr, NgxFwd.cl_field; cbn [fst]; rewrite Nat2N.id, Ed; reflexivity).
  rewrite Hcl.
  unfold zs, ser_field_sp, host_hdr. cbn [flat_map fst snd].
  repeat (first [rewrite map_app | rewrite map_cons]).
  unfold C.line, C.colon_sp, C.crlf, C.s_http11, C.s_host, C.s_Content_Length.
  repeat (rewrite <- !app_assoc; cbn [app]). reflexivity.
Qed.

(** The same statement in fv-http's own form: [qw_bytes] of [ngx_fwd]'s
    request with an SP in front of each field value. *)
Theorem create_request_bridge_qw icl ite hostv part m t fs ch body :
  icl <> ite -> hostv <> [] -> (Z.of_nat (length body) < 10 ^ 64)%Z ->
  let w := ngx_fwd hostv true part m t fs ch body in
  C.request (C.proxy_vf icl ite (Z.of_nat (length body)) false) C.default_hidden
    (zs m) (zs t) (zs hostv) (C.default_entries icl ite) (map c_hdr fs) ++ zs body =
  zs (qw_bytes (mkQw (qw_hx w) (qw_m w) (qw_t w) (sp_values (qw_fs w)) (qw_fr w) (qw_body w))).
Proof.
  intros Hie Hh Hb w. rewrite (create_request_bridge icl ite hostv part m t fs ch body Hie Hh Hb).
  rewrite <- qw_bytes_sp_values. change (ngx_fwd hostv true part m t fs ch body) with w.
  clearbody w. destruct w; reflexivity.
Qed.
