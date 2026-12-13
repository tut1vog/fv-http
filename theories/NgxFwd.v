(** * nginx 1.31.10 as a reverse proxy: what it sends to the client

    [NgxResp] models how nginx reads the upstream response.  This file
    models what it then writes to the client, with the default proxy
    configuration (proxy_pass_trailers off, chunked_transfer_encoding on,
    no gzip, no cache), and checks it against the RFC.

    - Status line ([ngx_http_header_filter]): always "HTTP/1.1 ", then the
      upstream's status text copied verbatim from the first code digit to
      the end of the line ([u->headers_in.status_line]), or for the
      HTTP/0.9 fallback nginx's own "200 OK".  The model takes that text as
      [st_bytes code ++ SP :: rs].
    - Fields ([ngx_http_upstream_process_headers]): the upstream fields
      minus those the proxy hides by default (Date, Server, X-Pad,
      the X-Accel- family) and those the upstream module handles itself
      (Content-Length, Transfer-Encoding, Connection, Keep-Alive, Upgrade
      outside a 101): [ngx_kept].  nginx writes its own Server and Date, the
      framing field, and Connection.  Value rewrites (Location, Refresh,
      Set-Cookie, Content-Type charset) do not change framing and are not
      modelled.  Field order is abstracted to Server, Date, framing,
      Connection, then the kept fields.
    - Framing ([ngx_frame]): with no body (HEAD, 204, 304), the upstream's
      Content-Length is written if there was one and no Transfer-Encoding
      ([content_length_n] is kept; the header filter clears it only for a
      204 it generates itself, not for a proxied one, whose status line is
      set).  Otherwise a known length is written as Content-Length, and an
      unknown one (upstream chunked, or close-delimited, or the HTTP/0.9
      fallback) is re-encoded as chunked for an HTTP/1.1 client
      ([ngx_http_chunked_header_filter]) or delimited by close for an
      HTTP/1.0 client.  Chunk boundaries follow the upstream's buffers:
      the model takes them as any [part] with [concat (part b) = b].

    Results:
    - [ngx_fwd_no_split]: for every upstream response nginx accepts with a
      final status, every RFC client profile reads the forwarded bytes as
      one response with the same status and content, ending where nginx
      stopped.  Hypotheses: the copied reason text and the fields nginx
      keeps are in the strict grammar (else a strict client rejects, which
      is not a framing disagreement), and a close-delimited response is the
      last thing on the client connection.
    - [ngx_fwd_never_chunks_http10]: no chunked coding to an HTTP/1.0 client.
    - Deviations, each with a witness:
      [ngx_fwd_dev_conn_opt]: a field named in the upstream's Connection
      header is forwarded, while the Connection header itself is dropped
      (RFC 9110 §7.6.1: the proxy MUST remove such fields);
      [ngx_fwd_dev_204_cl]: a 204 is forwarded with the upstream's
      Content-Length (RFC 9110 §8.6: a server MUST NOT send one);
      [ngx_fwd_dev_1xx_split]: an upstream 100 carrying a Content-Length
      ([NgxResp.ngx_resp_dev_1xx]) is forwarded with its body, and every RFC
      client reads that body as a separate response: response splitting,
      triggered by a non-conforming upstream. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Response H1Ser RSer FwdSer.
From FvHttp Require NgxResp NgxReq.
Import ListNotations.
Import String.StringSyntax.

Local Open Scope string_scope.

Definition s2b (s : String.string) : bytes := NgxResp.s2b s.

(** ** Fields *)

Definition ngx_hidden : list bytes :=
  map s2b ["content-length"; "transfer-encoding"; "connection"; "keep-alive"; "upgrade";
           "date"; "server"; "x-pad"; "x-accel-expires"; "x-accel-redirect";
           "x-accel-limit-rate"; "x-accel-buffering"; "x-accel-charset"].

Definition ngx_kept (fs : list field) : list field :=
  filter (fun f => negb (existsb (bytes_eqb (lower (fst f))) ngx_hidden)) fs.

Lemma kept_hidden nm fs : In nm ngx_hidden -> field_values nm (ngx_kept fs) = [].
Proof.
  intros Hin. unfold field_values, ngx_kept. induction fs as [|[n v] fs IH]; [reflexivity|].
  cbn [filter fst]. destruct (existsb (bytes_eqb (lower n)) ngx_hidden) eqn:E; cbn [negb filter fst]; [exact IH|].
  destruct (bytes_eqb (lower n) nm) eqn:En; [|exact IH].
  apply bytes_eqb_eq in En. rewrite En in E.
  assert (existsb (bytes_eqb nm) ngx_hidden = true)
    by (apply existsb_exists; exists nm; split; [exact Hin|apply bytes_eqb_eq; reflexivity]).
  congruence.
Qed.

Lemma kept_forallb fs : forallb field_ok fs = true -> forallb field_ok (ngx_kept fs) = true.
Proof.
  intros H. apply forallb_forall. intros f Hf. unfold ngx_kept in Hf. apply filter_In in Hf as [Hf _].
  exact (proj1 (forallb_forall _ _) H f Hf).
Qed.

(** ** The output *)

Record ngx_out := mkNgxOut {
  no_server : bytes;     (** "nginx", or with server_tokens the version *)
  no_date : bytes;       (** the current time, in IMF-fixdate *)
  no_ka : bool;          (** the client connection stays open (r->keepalive) *)
  no_chunked : bool      (** chunked_transfer_encoding, on by default *)
}.

Definition hdr_only (m : bytes) (code : nat) : bool :=
  (code =? 204) || (code =? 304) || bytes_eqb m NgxResp.s_HEAD_n.

Definition ngx_state (fs : list field) : NgxResp.uix :=
  match NgxResp.uhandle_all NgxResp.uix0 fs with Some s => s | None => NgxResp.uix0 end.

(** [content_length_n] after [ngx_http_proxy_process_header]: cleared if
    the upstream response was chunked. *)
Definition ngx_cl (fs : list field) : option N :=
  let s := ngx_state fs in if NgxResp.u_te s then None else NgxResp.u_cl s.

Definition cl_field (k : N) : field := (s2b "Content-Length", dec (N.to_nat k)).
Definition te_field : field := (s2b "Transfer-Encoding", s2b "chunked").

Definition ngx_frame (o : ngx_out) (minor : nat) (m : bytes) (code : nat) (fs : list field)
    (b : bytes) (part : bytes -> list bytes) : list field * ofr :=
  if hdr_only m code then
    (match ngx_cl fs with Some k => [cl_field k] | None => [] end, OBodiless)
  else match ngx_cl fs with
       | Some k => ([cl_field k], OLen)
       | None => if (1 <=? minor) && no_chunked o then ([te_field], OChunk (part b) [])
                 else ([], OClose)
       end.

Definition is_close (fr : ofr) : bool := match fr with OClose => true | _ => false end.

Definition ngx_fields (o : ngx_out) (minor : nat) (m : bytes) (code : nat) (fs : list field)
    (b : bytes) (part : bytes -> list bytes) : list field :=
  let fr := ngx_frame o minor m code fs b part in
  [(s2b "Server", no_server o); (s2b "Date", no_date o)] ++ fst fr ++
  [(s2b "Connection", if no_ka o && negb (is_close (snd fr)) then s2b "keep-alive" else s2b "close")] ++
  ngx_kept fs.

Definition ngx_emit (o : ngx_out) (minor : nat) (m : bytes) (code : nat) (rs : bytes) (fs : list field)
    (b : bytes) (part : bytes -> list bytes) : bytes :=
  oser hex s_HTTP11 code rs (ngx_fields o minor m code fs b part) (snd (ngx_frame o minor m code fs b part)) b.

(** ** Facts about the output fields *)

Lemma fv_fields nm o minor m code fs b part :
  In nm ngx_hidden -> nm <> s2b "server" -> nm <> s2b "date" -> nm <> s2b "connection" ->
  field_values nm (ngx_fields o minor m code fs b part) = field_values nm (fst (ngx_frame o minor m code fs b part)).
Proof.
  intros Hin H1 H2 H3. unfold ngx_fields. rewrite !field_values_app, (kept_hidden nm fs Hin), app_nil_r.
  unfold field_values at 1 3. cbn [filter fst].
  destruct (bytes_eqb (lower (s2b "Server")) nm) eqn:E1;
    [apply bytes_eqb_eq in E1; exfalso; apply H1; rewrite <- E1; reflexivity|].
  destruct (bytes_eqb (lower (s2b "Date")) nm) eqn:E2;
    [apply bytes_eqb_eq in E2; exfalso; apply H2; rewrite <- E2; reflexivity|].
  destruct (bytes_eqb (lower (s2b "Connection")) nm) eqn:E3;
    [apply bytes_eqb_eq in E3; exfalso; apply H3; rewrite <- E3; reflexivity|].
  cbn [map app]. rewrite app_nil_r. reflexivity.
Qed.

Lemma te_hidden : In s_transfer_encoding ngx_hidden. Proof. simpl. right. left. reflexivity. Qed.
Lemma cl_hidden : In s_content_length ngx_hidden. Proof. simpl. left. reflexivity. Qed.

Lemma fv_te o minor m code fs b part :
  field_values s_transfer_encoding (ngx_fields o minor m code fs b part) =
  field_values s_transfer_encoding (fst (ngx_frame o minor m code fs b part)).
Proof. apply fv_fields; [exact te_hidden|discriminate|discriminate|discriminate]. Qed.

Lemma fv_cl o minor m code fs b part :
  field_values s_content_length (ngx_fields o minor m code fs b part) =
  field_values s_content_length (fst (ngx_frame o minor m code fs b part)).
Proof. apply fv_fields; [exact cl_hidden|discriminate|discriminate|discriminate]. Qed.

(** Visible octets make a strict field value. *)
Lemma vis_star u : Forall (fun b => matchb field_vchar [b] = true) u -> matches (RStar field_content) u.
Proof.
  induction 1 as [|b u Hb _ IH]; [constructor|].
  change (b :: u) with ([b] ++ u). constructor; [|exact IH].
  unfold field_content, field_content_g. change [b] with ([b] ++ []).
  constructor; [apply matchb_spec; exact Hb|apply MAltR; constructor].
Qed.

Lemma ws_field_vchar : alpha_ok not_sp_htab field_vchar = true. Proof. vm_compute. reflexivity. Qed.

Lemma vis_field_ok n u : matchb field_name n = true -> Forall (fun b => matchb field_vchar [b] = true) u ->
  field_ok (n, u) = true.
Proof.
  intros Hn Hu. unfold field_ok. cbn [fst snd]. rewrite Hn.
  assert (Hr : matches field_line_rest u).
  { unfold field_line_rest, field_line_rest_g.
    replace u with ([] ++ (u ++ [])) by (rewrite app_nil_r; reflexivity).
    constructor; [constructor|]. constructor; [exact (vis_star u Hu)|constructor]. }
  apply matchb_spec in Hr. rewrite Hr.
  assert (Hw : Forall (fun b => not_sp_htab b = true) u).
  { eapply Forall_impl; [|exact Hu]. intros b Hb. apply matchb_spec in Hb.
    pose proof (alpha_ok_sound _ _ _ ws_field_vchar Hb) as F. inversion F; assumption. }
  unfold trim, rtrim. rewrite (ltrim_nows u Hw), (ltrim_nows (rev u)) by (apply Forall_rev; exact Hw).
  rewrite rev_involutive. apply bytes_eqb_eq. reflexivity.
Qed.

Lemma digit_vchar b : matchb DIGIT [b] = true -> matchb field_vchar [b] = true.
Proof.
  intros H. apply matchb_spec in H. apply matchb_spec. inversion H; subst.
  apply MAltL. apply MRange. cbn in *. lia.
Qed.

Lemma cl_field_ok k : field_ok (cl_field k) = true.
Proof.
  destruct (dec_ok (N.to_nat k)) as [Hm _]. destruct (plus_charclass DIGIT _ eq_refl Hm) as [_ F].
  apply vis_field_ok; [reflexivity|]. eapply Forall_impl; [|exact F]. exact digit_vchar.
Qed.

Lemma te_field_ok : field_ok te_field = true. Proof. vm_compute. reflexivity. Qed.
Lemma ka_field_ok : field_ok (s2b "Connection", s2b "keep-alive") = true. Proof. vm_compute. reflexivity. Qed.
Lemma close_field_ok : field_ok (s2b "Connection", s2b "close") = true. Proof. vm_compute. reflexivity. Qed.

Lemma fields_ok o minor m code fs b part :
  field_ok (s2b "Server", no_server o) = true -> field_ok (s2b "Date", no_date o) = true ->
  forallb field_ok (ngx_kept fs) = true ->
  forallb field_ok (ngx_fields o minor m code fs b part) = true.
Proof.
  intros Hs Hd Hk. unfold ngx_fields. cbv zeta. rewrite !forallb_app.
  assert (Hf : forallb field_ok (fst (ngx_frame o minor m code fs b part)) = true).
  { unfold ngx_frame. destruct (hdr_only m code); [destruct (ngx_cl fs)|destruct (ngx_cl fs); [|destruct (_ && _)]];
      cbn [fst forallb]; rewrite ?cl_field_ok, ?te_field_ok; reflexivity. }
  assert (Hc : forallb field_ok [(s2b "Connection",
     if no_ka o && negb (is_close (snd (ngx_frame o minor m code fs b part))) then s2b "keep-alive" else s2b "close")] = true).
  { destruct (_ && _); cbn [forallb]; rewrite ?ka_field_ok, ?close_field_ok; reflexivity. }
  assert (Hsd : forallb field_ok [(s2b "Server", no_server o); (s2b "Date", no_date o)] = true).
  { cbn [forallb]. rewrite Hs, Hd. reflexivity. }
  apply andb_true_iff; split; [exact Hsd|]. apply andb_true_iff; split; [exact Hf|].
  apply andb_true_iff; split; [exact Hc|exact Hk].
Qed.

(** ** What nginx read *)

Lemma ngx_accept_inv f lim eof m x ver code fs b r c :
  NgxResp.ngx_resp_go f lim eof m x = NgxResp.NRAccept ver code fs b r c ->
  exists s, NgxResp.uhandle_all NgxResp.uix0 fs = Some s /\
    (hdr_only m code = false -> NgxResp.u_te s = false ->
     forall k, NgxResp.u_cl s = Some k -> length b = N.to_nat k).
Proof.
  revert x. induction f as [|f IH]; intros x H; [discriminate|]. cbn [NgxResp.ngx_resp_go] in H.
  destruct (NgxResp.srun NgxResp.SStart x) as [maj mi code0 x1| |].
  2-3: destruct eof; [|discriminate]; injection H as _ _ <- _ _ _;
       exists NgxResp.uix0; split; [reflexivity|intros _ _ k Hk; discriminate Hk].
  destruct ((code0 =? 103) && negb (1001 <=? maj * 1000 + mi)); [discriminate|].
  destruct (NgxResp.urun (NgxResp.UH NgxHeaders.HStart) x1) as [fs0 x2| |]; try discriminate.
  destruct (code0 =? 103); [exact (IH _ H)|].
  destruct (NgxResp.uhandle_all NgxResp.uix0 fs0) as [s|] eqn:Eu; [|discriminate].
  destruct (code0 =? 101); [discriminate|].
  unfold hdr_only. destruct ((code0 =? 204) || (code0 =? 304) || bytes_eqb m NgxResp.s_HEAD_n) eqn:Eh.
  { injection H as _ <- <- _ _ _. exists s. split; [exact Eu|]. rewrite Eh. discriminate. }
  destruct (NgxResp.u_te s) eqn:Ete.
  { destruct (NgxChunked.ngx_chunked lim x2); try discriminate. injection H as _ <- <- _ _ _.
    exists s. split; [exact Eu|]. intros _ E. rewrite Ete in E. discriminate E. }
  destruct (NgxResp.u_cl s) as [k|] eqn:Ecl.
  - destruct (N.to_nat k <=? length x2) eqn:Le; [|destruct eof; discriminate].
    injection H as _ <- <- <- _ _. exists s. split; [exact Eu|].
    intros _ _ k' Ek. rewrite Ecl in Ek. injection Ek as <-. apply Nat.leb_le in Le. apply firstn_length_le. exact Le.
  - destruct eof; [|discriminate]. injection H as _ <- <- _ _ _. exists s. split; [exact Eu|].
    intros _ _ k' Ek. rewrite Ecl in Ek. discriminate Ek.
Qed.

Lemma hdr_only_no_body m code : 200 <= code -> no_body m code = hdr_only m code.
Proof.
  intros H. unfold no_body, hdr_only. change NgxResp.s_HEAD_n with s_HEAD.
  replace (code <? 200) with false by (symmetry; apply Nat.ltb_ge; exact H).
  rewrite andb_false_r, orb_false_r.
  destruct (bytes_eqb m s_HEAD), (code =? 204), (code =? 304); reflexivity.
Qed.

(** ** No response splitting *)

Theorem ngx_fwd_no_split rq o lim eof m x ver code fs b r c minor rs part eof' y :
  NgxResp.ngx_resp lim eof m x = NgxResp.NRAccept ver code fs b r c ->
  bytes_eqb m s_CONNECT = false -> 200 <= code < 1000 ->
  (forall d, concat (part d) = d) ->
  matchb reason_phrase rs = true -> bytes_eqb (trim_lws (SP :: rs)) rs = true ->
  field_ok (s2b "Server", no_server o) = true -> field_ok (s2b "Date", no_date o) = true ->
  forallb field_ok (ngx_kept fs) = true ->
  (snd (ngx_frame o minor m code fs b part) = OClose -> eof' = true /\ y = []) ->
  exists r' c', spec_resp rq eof' m (ngx_emit o minor m code rs fs b part ++ y) = RAccept r' y c' /\
    rsp_status r' = code /\ rsp_reason r' = rs /\ rsp_body r' = (if hdr_only m code then [] else b).
Proof.
  intros Hn Hm [Hlo Hhi] Hpart Hr Htr Hs Hd Hk Hclose.
  destruct (ngx_accept_inv _ _ _ _ _ _ _ _ _ _ _ Hn) as (s & Eu & Hlen).
  assert (Htn : tunnel m code = false).
  { unfold tunnel. rewrite Hm. replace (code =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
  assert (Hok : ofr_ok m code 1 (ngx_fields o minor m code fs b part) (snd (ngx_frame o minor m code fs b part)) b eof' y).
  { unfold ofr_ok. split; [exact Htn|]. rewrite (hdr_only_no_body m code Hlo), fv_te, fv_cl.
    revert Hclose. unfold ngx_frame, ngx_cl, ngx_state. rewrite Eu.
    destruct (hdr_only m code) eqn:Eh; [destruct (NgxResp.u_te s); [|destruct (NgxResp.u_cl s)]; cbn [snd]; auto|].
    destruct (NgxResp.u_te s) eqn:Ete.
    - destruct ((1 <=? minor) && no_chunked o); cbn [fst snd].
      + intros _. repeat split; auto; reflexivity.
      + intros Hc. destruct (Hc eq_refl) as [-> ->]. repeat split; auto.
    - destruct (NgxResp.u_cl s) as [k|] eqn:Ecl.
      + intros _. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
        exists (dec (N.to_nat k)). split; [reflexivity|]. destruct (dec_ok (N.to_nat k)) as [Hw Hv].
        split; [exact Hw|]. rewrite Hv. symmetry. exact (Hlen eq_refl eq_refl k eq_refl).
      + destruct ((1 <=? minor) && no_chunked o); cbn [fst snd].
        * intros _. repeat split; auto; reflexivity.
        * intros Hc. destruct (Hc eq_refl) as [-> ->]. repeat split; auto. }
  destruct (oser_all_profiles rq hex m s_HTTP11 1 code rs (ngx_fields o minor m code fs b part)
              (snd (ngx_frame o minor m code fs b part)) b eof' y hex_hx_ok (or_introl (conj eq_refl eq_refl))
              Hhi Hr Htr (fields_ok o minor m code fs b part Hs Hd Hk) Hok) as (r' & c' & E & Hst & Hrs & Hb).
  exists r', c'. split; [exact E|]. split; [exact Hst|]. split; [exact Hrs|]. rewrite Hb.
  unfold ngx_frame. destruct (hdr_only m code); [reflexivity|].
  destruct (ngx_cl fs); [reflexivity|]. destruct (_ && _); reflexivity.
Qed.

Theorem ngx_fwd_never_chunks_http10 o m code fs b part :
  field_values s_transfer_encoding (ngx_fields o 0 m code fs b part) = [].
Proof.
  rewrite fv_te. unfold ngx_frame. destruct (hdr_only m code); [destruct (ngx_cl fs); reflexivity|].
  destruct (ngx_cl fs); reflexivity.
Qed.

(** ** Deviations *)

Definition o0 : ngx_out := mkNgxOut (s2b "nginx") (s2b "Sun, 13 Dec 2026 08:00:00 GMT") true true.
Definition part1 (d : bytes) : list bytes := [d].
Definition get : bytes := s2b "GET".
Definition lim0 : nat := NgxResp.lim0.
Definition resp_of (ls : list String.string) : bytes := NgxResp.resp_of ls "".

Definition w_conn : bytes := resp_of ["HTTP/1.1 200 OK"; "Connection: X-Secret"; "X-Secret: 1"; "Content-Length: 0"].

Example ngx_fwd_dev_conn_opt :
  match NgxResp.ngx_resp lim0 false get w_conn with
  | NgxResp.NRAccept _ code fs b _ _ =>
      existsb (bytes_eqb (s2b "x-secret")) (conn_options fs) = true /\
      field_values (s2b "x-secret") (ngx_fields o0 1 get code fs b part1) = [s2b "1"] /\
      field_values s_connection (ngx_fields o0 1 get code fs b part1) = [s2b "keep-alive"]
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

Definition w_204 : bytes := resp_of ["HTTP/1.1 204 No Content"; "Content-Length: 5"].

Example ngx_fwd_dev_204_cl :
  match NgxResp.ngx_resp lim0 false get w_204 with
  | NgxResp.NRAccept _ code fs b _ _ =>
      code = 204 /\ field_values s_content_length (ngx_fields o0 1 get code fs b part1) = [s2b "5"]
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

(** The 1xx split.  [inner] is a complete response of its own. *)
Definition inner : bytes := resp_of ["HTTP/1.1 200 OK"; "Content-Length:0"].
Definition w_100 : bytes := resp_of ["HTTP/1.1 100 Continue"; "Content-Length: 37"] ++ inner.
Definition s_Continue : bytes := s2b "Continue".

Lemma w_100_read :
  NgxResp.ngx_resp lim0 false get w_100 =
  NgxResp.NRAccept (1, 1) 100 [(s2b "Content-Length", s2b "37")] inner [] false.
Proof. vm_compute. reflexivity. Qed.

Definition w_100_fs : list field := [(s2b "Content-Length", s2b "37")].

Lemma w_100_emit :
  ngx_emit o0 1 get 100 s_Continue w_100_fs inner part1 =
  oser hex s_HTTP11 100 s_Continue (ngx_fields o0 1 get 100 w_100_fs inner part1) OBodiless inner ++ inner.
Proof. vm_compute. reflexivity. Qed.

Lemma inner_rser : inner = rser (mkResponse (1, 1) 200 (s2b "OK") [(s2b "Content-Length", s2b "0")] [] []).
Proof. vm_compute. reflexivity. Qed.

Theorem ngx_fwd_dev_1xx_split rq eof r1 rest c1 :
  Resp rq eof get (ngx_emit o0 1 get 100 s_Continue w_100_fs inner part1) r1 rest c1 ->
  rsp_status r1 = 100 /\ rest = inner /\
  exists r2 c2, Resp rstrict eof get rest r2 [] c2 /\ rsp_status r2 = 200.
Proof.
  intros H.
  assert (Hc : ofr_ok get 100 1 (ngx_fields o0 1 get 100 w_100_fs inner part1) OBodiless inner eof inner)
    by (split; vm_compute; reflexivity).
  destruct (oser_roundtrip hex get s_HTTP11 1 100 s_Continue (ngx_fields o0 1 get 100 w_100_fs inner part1)
              OBodiless inner eof inner hex_hx_ok (or_introl (conj eq_refl eq_refl)) ltac:(lia)
              eq_refl eq_refl ltac:(vm_compute; reflexivity) Hc) as [c0 H0].
  rewrite <- w_100_emit in H0.
  destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ H0 H) as [(_ & Hs & _) Hr].
  cbn [rsp_status] in Hs. split; [auto|]. split; [auto|]. subst rest.
  pose proof (rser_roundtrip get (mkResponse (1, 1) 200 (s2b "OK") [(s2b "Content-Length", s2b "0")] [] [])
                eof [] eq_refl) as H2.
  rewrite app_nil_r, <- inner_rser in H2. eexists _, _. split; [exact H2|reflexivity].
Qed.
