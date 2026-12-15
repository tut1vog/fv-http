(** * CONNECT: the forwarded request and the tunnel after a 2xx

    [Tunnel.v] treats Upgrade/101.  CONNECT is the other way into a
    tunnel (RFC 9110 §9.3.6): "Any 2xx (Successful) response indicates
    that the sender (and all inbound proxies) will switch to tunnel mode
    immediately after the response header section"; any other status
    leaves the connection in HTTP.  "A CONNECT request message does not
    have content" ([Spec.ReqBody]): whatever follows the header section
    is either tunnel data or the next request, and only the response
    decides which.

    - [cser]: the faithful CONNECT writer, an authority-form request with
      no Content-Length or Transfer-Encoding and nothing after the head.
      [cser_roundtrip]: [strict] reads it and stops right after the head;
      [faithful_connect_spec], [faithful_connect_ngx],
      [faithful_connect_hap]: every profile and both implementation
      models are faithful on these writes together with [qser]'s.
    - [switches]: the RFC rule for both tunnels, 101 to any request
      (§15.2.2) or 2xx to CONNECT (§9.3.6).  [switch_agree]: the
      [Tunnel.tunnel_agree] statement for this rule: a front end that
      switches exactly when the back end's status says so keeps the back
      end on a prefix of the forwarded requests, and the back end's
      tunnel is exactly the front end's tunnel bytes.
    - [connect_optimistic_smuggle]: a front end that treats the CONNECT
      as a tunnel as soon as it forwarded it; the back end refuses (407)
      and reads the client's "tunnel" bytes as [GET /evil].
    - [connect_cl_smuggle]: a front end that frames a CONNECT's content
      by Content-Length (against §9.3.6) and forwards it; an RFC back end
      that refuses the tunnel reads that "content" as the next request. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete
  Prefix Main Stream Ambiguity NgxReq H1Ser FwdSer ReqFwd Pair Kettle ReqFwdDev Tunnel HapReq.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The writer *)

(** A forwarded CONNECT: method CONNECT, an authority-form target the
    strict profile accepts, valid field lines with one valid Host, no
    framing fields, and no content. *)
Definition cser_ok (t : bytes) (fs : list field) : bool :=
  matchb request_target t && target_ok strict s_CONNECT t &&
  forallb field_ok fs && host_ok 1 fs &&
  is_nil_list (field_values s_transfer_encoding fs) &&
  is_nil_list (field_values s_content_length fs).

Definition cser (t : bytes) (fs : list field) : bytes :=
  s_CONNECT ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field fs ++ CRLF_b.

(** The same bytes as [qser] with Content-Length framing and no content,
    so a CONNECT write is a [qwrite] too. *)
Lemma cser_qser hx t fs : cser t fs = qser hx s_CONNECT t fs QLen [].
Proof. unfold cser, qser, qpayload. rewrite app_nil_r. reflexivity. Qed.

Theorem cser_roundtrip t fs y :
  cser_ok t fs = true ->
  Req strict (cser t fs ++ y)
      (mkRequest s_CONNECT t (1, 1) fs [] []) y (negb (persistent 1 fs)).
Proof.
  intros Hok. unfold cser_ok in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[Ht Htg] Hfs] Hho] Hte] Hcl].
  apply matchb_spec in Ht. apply is_nil_list_true in Hte, Hcl.
  assert (Hm : matches method_r s_CONNECT) by (apply matchb_spec; reflexivity).
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  assert (E : cser t fs ++ y =
              (s_CONNECT ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF ::
              (flat_map ser_field fs ++ CRLF_b ++ y)).
  { unfold cser. repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. eapply R_intro.
  - eapply H_start.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|].
      constructor; [reflexivity|]. apply Forall_app.
      split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
    + exact (RL_strict strict s_CONNECT t s_HTTP11 Hm Ht Hv).
    + exact (ser_fields_ok fs None [] true (y) eq_refl Hfs).
  - reflexivity.
  - exact Htg.
  - exact Hho.
  - exact (conn_noctl_fields fs Hfs).
  - unfold ReqBody. cbn [bytes_eqb]. replace (bytes_eqb s_CONNECT s_CONNECT) with true by reflexivity.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    apply FR_none; assumption.
  - intros Hc. split; [reflexivity|]. destruct (persistent 1 fs); [reflexivity|discriminate Hc].
Qed.

(** ** The class of writes: [qser]'s, and CONNECTs *)

Definition qw_connect (w : qwrite) : Prop :=
  qw_m w = s_CONNECT /\ qw_fr w = QLen /\ qw_body w = [] /\ cser_ok (qw_t w) (qw_fs w) = true.

Definition qw_ok_tun (w : qwrite) : Prop := qw_ok w \/ qw_connect w.

Lemma qw_connect_bytes w : qw_connect w -> qw_bytes w = cser (qw_t w) (qw_fs w).
Proof.
  intros (Hm & Hf & Hb & _). unfold qw_bytes. rewrite Hm, Hf, Hb. symmetry. apply cser_qser.
Qed.

Lemma qw_connect_req w y : qw_connect w ->
  Req strict (qw_bytes w ++ y) (mkRequest (qw_m w) (qw_t w) (1, 1) (qw_fs w) (qw_body w) []) y
      (negb (persistent 1 (qw_fs w))).
Proof.
  intros Hw. rewrite (qw_connect_bytes w Hw).
  destruct Hw as (-> & _ & -> & Hok). exact (cser_roundtrip _ _ y Hok).
Qed.

Lemma faithful_connect_spec q : faithful_on qw_ok_tun (be_spec q).
Proof.
  destruct (faithful_spec q) as [Hn Hf]. split; [exact Hn|].
  intros w y [Hw|Hw]; [exact (Hf w y Hw)|].
  pose proof (Req_mono strict q (profile_le_strict q) _ _ _ _ (qw_connect_req w y Hw)) as HR.
  destruct (spec_complete q _ _ _ _ HR) as (r' & c' & E & (Hm & Ht & _ & _ & Hbb & _)).
  unfold be_spec. rewrite E. cbn in Hm, Ht, Hbb. auto.
Qed.

Lemma faithful_connect_ngx lim : faithful_on qw_ok_tun (be_ngx lim).
Proof.
  destruct (faithful_ngx lim) as [Hn Hf]. split; [exact Hn|].
  intros w y [Hw|Hw]; [exact (Hf w y Hw)|].
  unfold be_ngx. destruct (ngx_req lim (qw_bytes w ++ y)) eqn:E; try exact I.
  destruct (ngx_req_agree lim strict _ _ _ _ _ _ _ _ _ _ _ strict_ngx_agree E (qw_connect_req w y Hw))
    as (Hm & Ht & Hb & Hr).
  cbn in Hm, Ht, Hb. auto.
Qed.

Lemma faithful_connect_hap : faithful_on qw_ok_tun be_hap.
Proof.
  destruct faithful_hap as [Hn Hf]. split; [exact Hn|].
  intros w y [Hw|Hw]; [exact (Hf w y Hw)|].
  unfold be_hap. destruct (hap_req (qw_bytes w ++ y)) eqn:E; try exact I.
  destruct (hap_req_agree strict _ _ _ _ _ _ _ _ _ _ _ _ E (qw_connect_req w y Hw))
    as (Hm & Ht & Hb & Hr).
  cbn in Hm, Ht, Hb. auto.
Qed.

(** ** When the connection switches *)

(** RFC 9110 §15.2.2 (101) and §9.3.6 (2xx to CONNECT). *)
Definition switches (v : view) (st : nat) : bool :=
  (st =? 101) ||
  (bytes_eqb (fst (fst v)) s_CONNECT && (200 <=? st) && (st <? 300)).

(** The back end reads requests until its answer switches. *)
Fixpoint be_sstream (be : backend) (status : view -> nat) (fuel : nat) (x : bytes)
  : list view * option bytes :=
  match fuel with
  | 0 => ([], None)
  | S fuel' =>
      match be x with
      | Some (m, t, b, r) =>
          if switches (m, t, b) (status (m, t, b)) then ([(m, t, b)], Some r)
          else let (vs, tun) := be_sstream be status fuel' r in ((m, t, b) :: vs, tun)
      | None => ([], None)
      end
  end.

Definition ftun_switch (w : qwrite) (st : nat) : bool := switches (qw_view w) st.

Theorem switch_agree (P : qwrite -> Prop) be status fuel : forall ws z,
  faithful_on P be -> Forall P ws ->
  exists k, k <= length (fwd_reqs ftun_switch status ws) /\
    fst (be_sstream be status fuel (fwd_conn ftun_switch status ws z)) =
      map qw_view (firstn k (fwd_reqs ftun_switch status ws)) /\
    (forall tun, snd (be_sstream be status fuel (fwd_conn ftun_switch status ws z)) = Some tun ->
       tun = z).
Proof.
  induction fuel as [|fuel IH]; intros ws z [Hnil Hf] Hok.
  - exists 0. split; [lia|]. split; [reflexivity|]. intros tun H. discriminate H.
  - destruct ws as [|w ws].
    + exists 0. split; [lia|]. cbn [fwd_conn be_sstream]. rewrite Hnil.
      split; [reflexivity|]. intros tun H. discriminate H.
    + inversion Hok as [|? ? Hw Hws]; subst.
      cbn [fwd_conn fwd_reqs be_sstream].
      change (ftun_switch w (status (qw_view w)))
        with (switches (qw_m w, qw_t w, qw_body w) (status (qw_m w, qw_t w, qw_body w))).
      destruct (switches (qw_m w, qw_t w, qw_body w) (status (qw_m w, qw_t w, qw_body w))) eqn:Es.
      * pose proof (Hf w z Hw) as Hstep.
        destruct (be (qw_bytes w ++ z)) as [[[[m t] b] r]|]; cbv beta iota.
        -- destruct Hstep as (-> & -> & -> & ->). rewrite Es.
           exists 1. cbn [length firstn map fst snd qw_view]. split; [lia|]. split; [reflexivity|].
           intros tun H. injection H as H. auto.
        -- exists 0. split; [lia|]. split; [reflexivity|]. intros tun H. discriminate H.
      * pose proof (Hf w (fwd_conn ftun_switch status ws z) Hw) as Hstep.
        destruct (be (qw_bytes w ++ fwd_conn ftun_switch status ws z)) as [[[[m t] b] r]|];
          cbv beta iota.
        -- destruct Hstep as (-> & -> & -> & ->). rewrite Es.
           destruct (IH ws z (conj Hnil Hf) Hws) as (k & Hk & Hv & Ht).
           destruct (be_sstream be status fuel (fwd_conn ftun_switch status ws z)) as [vs tun].
           exists (S k). cbn [length firstn map fst snd] in *.
           split; [lia|]. split; [rewrite Hv; reflexivity|exact Ht].
        -- exists 0. split; [lia|]. split; [reflexivity|]. intros tun H. discriminate H.
Qed.

(** For the pairs the repository already has: nginx, HAProxy and every
    RFC profile as back end, with CONNECT writes allowed. *)
Corollary switch_agree_spec q status fuel ws z :
  Forall qw_ok_tun ws ->
  exists k, k <= length (fwd_reqs ftun_switch status ws) /\
    fst (be_sstream (be_spec q) status fuel (fwd_conn ftun_switch status ws z)) =
      map qw_view (firstn k (fwd_reqs ftun_switch status ws)) /\
    (forall tun, snd (be_sstream (be_spec q) status fuel (fwd_conn ftun_switch status ws z)) = Some tun ->
       tun = z).
Proof. apply switch_agree, faithful_connect_spec. Qed.

Corollary switch_agree_ngx lim status fuel ws z :
  Forall qw_ok_tun ws ->
  exists k, k <= length (fwd_reqs ftun_switch status ws) /\
    fst (be_sstream (be_ngx lim) status fuel (fwd_conn ftun_switch status ws z)) =
      map qw_view (firstn k (fwd_reqs ftun_switch status ws)) /\
    (forall tun, snd (be_sstream (be_ngx lim) status fuel (fwd_conn ftun_switch status ws z)) = Some tun ->
       tun = z).
Proof. apply switch_agree, faithful_connect_ngx. Qed.

Corollary switch_agree_hap status fuel ws z :
  Forall qw_ok_tun ws ->
  exists k, k <= length (fwd_reqs ftun_switch status ws) /\
    fst (be_sstream be_hap status fuel (fwd_conn ftun_switch status ws z)) =
      map qw_view (firstn k (fwd_reqs ftun_switch status ws)) /\
    (forall tun, snd (be_sstream be_hap status fuel (fwd_conn ftun_switch status ws z)) = Some tun ->
       tun = z).
Proof. apply switch_agree, faithful_connect_hap. Qed.

(** ** The smuggles *)

(** [CONNECT a:443 HTTP/1.1], [Host:a:443], as the writer puts it. *)
Definition w_connect : bytes := cser (s2b "a:443") [(s2b "Host", s2b "a:443")].

Lemma w_connect_ok : cser_ok (s2b "a:443") [(s2b "Host", s2b "a:443")] = true.
Proof. vm_compute. reflexivity. Qed.

(** The back end refuses the tunnel (407 Proxy Authentication Required). *)
Definition refuse_connect (v : view) : nat := 407.

(** A front end that switches on the request alone: it forwards the
    CONNECT and then the client's bytes as tunnel data without waiting
    for the answer.  The back end refused the tunnel and reads those
    bytes as a request the front end never forwarded. *)
Definition ftun_connect_optimistic (w : qwrite) (st : nat) : bool := bytes_eqb (qw_m w) s_CONNECT.

Theorem connect_optimistic_smuggle :
  fst (be_sstream (be_spec strict) refuse_connect 3 (w_connect ++ w_prefix)) =
    [(s2b "CONNECT", s2b "a:443", []); (s2b "GET", s2b "/evil", [])] /\
  map req_target (fst (stream strict w_connect)) = [s2b "a:443"].
Proof. split; vm_compute; reflexivity. Qed.

(** With a 200 the same bytes are a tunnel for the back end too. *)
Theorem connect_accepted :
  be_sstream (be_spec strict) (fun _ => 200) 3 (w_connect ++ w_prefix) =
    ([(s2b "CONNECT", s2b "a:443", [])], Some w_prefix).
Proof. vm_compute. reflexivity. Qed.

(** A 2xx to anything but CONNECT does not switch (the request is read
    as an ordinary one and the next bytes as the next request). *)
Theorem get_200_no_switch :
  fst (be_sstream (be_spec strict) (fun _ => 200) 3 (w_prefix ++ w_prefix)) =
    [(s2b "GET", s2b "/evil", []); (s2b "GET", s2b "/evil", [])].
Proof. vm_compute. reflexivity. Qed.

(** A CONNECT with Content-Length: the front end, framing it as content
    (outside RFC 9110 §9.3.6), forwards one request whose "content" is
    [GET /evil].  For every RFC profile a CONNECT has no content, so a
    back end that refuses the tunnel reads [GET /evil] as the next
    request. *)
Definition w_connect_cl : bytes :=
  req_of ["CONNECT a:443 HTTP/1.1"; "Host: a:443"; "Content-Length: 31"] [] ++ w_prefix.

Theorem connect_cl_smuggle :
  length w_prefix = 31 /\
  fst (be_sstream (be_spec strict) refuse_connect 3 w_connect_cl) =
    [(s2b "CONNECT", s2b "a:443", []); (s2b "GET", s2b "/evil", [])].
Proof. split; vm_compute; reflexivity. Qed.
