(** * Pingora 0.9.1 as a front end: what it writes to the upstream

    [PingoraReq.pg_req] is what Pingora reads from a client.  This file
    is what pingora-proxy then writes on the upstream HTTP/1.1
    connection, with the default [HttpUpstreamRequestPolicy] (strip
    hop-by-hop fields, strip Connection-nominated fields, WebSocket-only
    upgrades) and no application filter.  Sources (tag 0.9.1):
    P1 = pingora-proxy/src/proxy_h1.rs ([proxy_1to1]),
    PC = pingora-proxy/src/proxy_common.rs,
    C  = pingora-core/src/protocols/http/v1/client.rs,
    B  = pingora-core/src/protocols/http/v1/body.rs,
    H  = pingora-http/src/lib.rs.

    - request line ([http_req_header_to_wire], C): the method, the raw
      path (the target Pingora read, so the escaped one after deviation
      R3, without the fragment after R2), and "HTTP/1.1"
      ([req.set_version(Version::HTTP_11)], P1);
    - fields ([sanitize_h1_upstream_request], PC): the ten names of
      [strip_standard_hop_by_hop_headers] and the names nominated by the
      Connection field are removed; Connection and Upgrade are rewritten
      to "Upgrade" / "websocket" for a WebSocket upgrade request and
      removed otherwise ([H1UpgradePolicy::WebSocketOnly]);
    - Host ([set_h1_host_from_authority], PC): replaced by the authority
      of an absolute-form target, kept otherwise;
    - framing: Content-Length was already removed on read when
      Transfer-Encoding came with it (server.rs, deviation R5's
      neighbour); the remaining Content-Length lines are passed on as they
      are; [finalize_h1_upstream_request_framing] (PC) adds
      "Transfer-Encoding: chunked" when the downstream body is not empty
      and no Content-Length is left; [init_body_writer_comm] (C) then
      frames by chunked if Transfer-Encoding says so, else by the
      reconciled Content-Length; the chunked writer ([do_write_chunked_body],
      B) writes the size with [{:X}] (uppercase hex), one chunk per
      buffer it is given, skips empty buffers (P1 does not hand it one),
      and ends with [LAST_CHUNK] = "0\r\n\r\n" (no trailers).

    Approximations, none of which moves a framing field or changes the
    value list of any name: [http::HeaderMap] writes the values of one
    name together, in the order they came, and the inserted fields where
    the map puts them; here the kept fields stay in their order and the
    inserted ones go first (Host) or last (Upgrade, Transfer-Encoding).
    The Connection-nominated names are a parameter [ns] (lowercase, as
    [HeaderName] is); the policy's refusal to nominate Host is not
    modelled, the side condition [host_ok] covers it.

    Results:
    - [pg_fwd_is_qser]: when the front end accepted the request
      ([pg_req]) and the checkable side condition [pg_fwd_ok] holds, what
      Pingora writes is a [ReqFwd.qser] write of the same method, target
      and content;
    - [pair_pg_ngx], [pair_pg_hap], [pair_pg_rfc], [pair_pg_pg],
      [pair_pg_node]: Pingora in front of nginx, HAProxy, any RFC
      receiver, itself, Node.js;
    - [faithful_pg], [faithful_node]: Pingora and Node.js as back ends,
      from [pg_req_agree] and [node_req_agree]; so [pair_ngx_pg],
      [pair_hap_pg], [pair_ngx_node], [pair_hap_node] too;
    - where the side condition fails: [pg_cl_list_uncovered] (a
      Content-Length list "1, 1" that Pingora accepts and passes on as it
      is), [pg_conn_cl_rechunked] (Content-Length nominated by Connection:
      Pingora drops it and sends the body chunked, which is consistent). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Deviation H1Ser FwdSer ReqFwd HapReqLine HapHeaders HapReq PingoraChunked PingoraReq.
From FvHttp Require Llhttp LlhttpReq Pair NgxReq.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Abbreviation drop_names := Pair.drop_names.
Local Abbreviation te_hdr := Pair.te_hdr.
Local Abbreviation host_hdr := Pair.host_hdr.

(** ** Uppercase chunk sizes *)

Definition hexdU (k : nat) : byte :=
  match Byte.of_nat (if k <? 10 then 48 + k else 55 + k) with Some b => b | None => x30 end.

Lemma hexdU_ok k : k < 16 -> matchb HEXDIG [hexdU k] = true /\ hex_digit_value (hexdU k) = k.
Proof. intros H. do 16 (destruct k as [|k]; [split; vm_compute; reflexivity|]). lia. Qed.

Fixpoint hexsU (fuel n : nat) : bytes :=
  match fuel with
  | 0 => []
  | S f => if n <? 16 then [hexdU n] else hexsU f (n / 16) ++ [hexdU (n mod 16)]
  end.

Definition hexU (n : nat) : bytes := hexsU (S n) n.

Lemma hexsU_ok fuel : forall n, n < fuel ->
  hexsU fuel n <> [] /\ Forall (fun b => matchb HEXDIG [b] = true) (hexsU fuel n) /\ hex_value (hexsU fuel n) = n.
Proof.
  induction fuel as [|fuel IH]; intros n Hn; [lia|]. cbn [hexsU].
  destruct (n <? 16) eqn:L.
  - apply Nat.ltb_lt in L. destruct (hexdU_ok n L) as [Hd Hv].
    split; [discriminate|]. split; [constructor; [exact Hd|constructor]|].
    unfold hex_value. cbn [fold_left]. rewrite Hv. reflexivity.
  - apply Nat.ltb_ge in L.
    destruct (hexdU_ok (n mod 16) (Nat.mod_upper_bound n 16 ltac:(lia))) as [Hd Hv].
    destruct (IH (n / 16)) as (_ & F & Hval); [assert (n / 16 < n) by (apply Nat.div_lt; lia); lia|].
    split; [intros E; apply app_eq_nil in E as [_ E]; discriminate E|].
    split; [apply Forall_app; split; [exact F|constructor; [exact Hd|constructor]]|].
    rewrite hex_value_snoc, Hval, Hv. pose proof (Nat.div_mod_eq n 16). lia.
Qed.

Lemma hexU_hx_ok : hx_ok hexU.
Proof.
  intros n _. destruct (hexsU_ok (S n) n ltac:(lia)) as (Hne & F & Hv).
  split; [apply plus_of; assumption|exact Hv].
Qed.

Example hexU_examples : hexU 10 = s2b "A" /\ hexU 255 = s2b "FF" /\ hexU 4096 = s2b "1000".
Proof. vm_compute. repeat split. Qed.

(** ** The writer *)

(** [strip_standard_hop_by_hop_headers] (PC): keep-alive,
    proxy-connection, proxy-authenticate, proxy-authorization, te,
    trailer, transfer-encoding, connection, upgrade, http2-settings. *)
Definition pg_req_hidden : list bytes :=
  [s_keep_alive; s2b "proxy-connection"; s2b "proxy-authenticate"; s2b "proxy-authorization";
   s2b "te"; s2b "trailer"; s_transfer_encoding; s_connection; s2b "upgrade"; s2b "http2-settings"].

(** The downstream request had Transfer-Encoding (so [pg_req] read it
    chunked and dropped Content-Length). *)
Definition pg_te (fs : list field) : bool := negb (is_nil_list (field_values s_transfer_encoding fs)).

(** [set_h1_host_from_authority]: an absolute-form target's authority
    becomes the Host. *)
Definition pg_host (u : bytes) (fs : list field) : list field :=
  match target_authority u with
  | Some a => host_hdr a :: drop_names [s_host] fs
  | None => fs
  end.

Definition pg_upg_fields (upg : bool) : list field :=
  if upg then [(s2b "Connection", s2b "Upgrade"); (s2b "Upgrade", s2b "websocket")] else [].

(** The fields after [sanitize_h1_upstream_request] and the Host step,
    before framing is finalized.  [ns]: the Connection-nominated names;
    [upg]: the request is a WebSocket upgrade. *)
Definition pg_fields0 (ns : list bytes) (upg : bool) (u : bytes) (fs : list field) : list field :=
  pg_host u (drop_names (pg_req_hidden ++ ns ++ (if pg_te fs then [s_content_length] else [])) fs)
  ++ pg_upg_fields upg.

(** [finalize_h1_upstream_request_framing]: the body is not empty and no
    Content-Length is left. *)
Definition pg_chunk_out (ns : list bytes) (upg : bool) (u : bytes) (fs : list field) (body : bytes) : bool :=
  (pg_te fs || negb (is_nil body)) && is_nil_list (field_values s_content_length (pg_fields0 ns upg u fs)).

Definition pg_fields (ns : list bytes) (upg : bool) (u : bytes) (fs : list field) (body : bytes) : list field :=
  pg_fields0 ns upg u fs ++ (if pg_chunk_out ns upg u fs body then [te_hdr] else []).

Definition pg_fwd (ns : list bytes) (upg : bool) (part : bytes -> list bytes)
  (m u : bytes) (fs : list field) (body : bytes) : qwrite :=
  mkQw hexU m u (pg_fields ns upg u fs body)
       (if pg_chunk_out ns upg u fs body then QChunk (part body) [] else QLen) body.

(** The checkable side condition: the request line and the fields that
    are written can be written by a strict sender, and a Content-Length
    that is passed on is a single decimal. *)
Definition pg_fwd_ok (ns : list bytes) (upg : bool) (m u : bytes) (fs : list field) : bool :=
  matchb method_r m && matchb request_target u && target_ok strict m u &&
  negb (bytes_eqb m s_CONNECT) &&
  forallb field_ok (pg_fields0 ns upg u fs) && host_ok 1 (pg_fields0 ns upg u fs) &&
  match field_values s_content_length (pg_fields0 ns upg u fs) with
  | [] => true
  | [v] => matchb content_length v
  | _ => false
  end.

(** ** Field lookup through the writer *)

Lemma lower_idem u : lower (lower u) = lower u.
Proof.
  unfold lower. rewrite map_map. apply map_ext. intros b. destruct b; reflexivity.
Qed.

Lemma fv_drop nm ns fs : lower nm = nm ->
  field_values nm (drop_names ns fs) = if existsb (bytes_eqb nm) ns then [] else field_values nm fs.
Proof.
  intros Hl. unfold field_values, Pair.drop_names.
  destruct (existsb (bytes_eqb nm) ns) eqn:E.
  - induction fs as [|[n v] fs IH]; [reflexivity|]. cbn [filter fst].
    destruct (existsb (bytes_eqb (lower n)) ns) eqn:En; cbn [negb]; [exact IH|].
    cbn [filter fst]. destruct (bytes_eqb (lower n) nm) eqn:Eq; [|exact IH].
    apply bytes_eqb_eq in Eq. rewrite Eq in En. congruence.
  - induction fs as [|[n v] fs IH]; [reflexivity|]. cbn [filter fst].
    destruct (bytes_eqb (lower n) nm) eqn:Eq.
    + apply bytes_eqb_eq in Eq. subst nm. rewrite E. cbn [negb filter fst map].
      rewrite (proj2 (bytes_eqb_eq (lower n) (lower n)) eq_refl). cbn [map]. f_equal. exact IH.
    + destruct (existsb (bytes_eqb (lower n)) ns); cbn [negb filter fst]; [exact IH|].
      rewrite Eq. exact IH.
Qed.

Lemma fv_app nm a b : field_values nm (a ++ b) = field_values nm a ++ field_values nm b.
Proof. unfold field_values. rewrite filter_app, map_app. reflexivity. Qed.

Lemma fv_host_other nm u fs : bytes_eqb (s2b "host") nm = false -> lower nm = nm ->
  field_values nm (pg_host u fs) = field_values nm fs.
Proof.
  intros Hn Hl. unfold pg_host. destruct (target_authority u) as [a|]; [|reflexivity].
  rewrite (Pair.fv_cons_other nm (host_hdr a) _ Hn). rewrite fv_drop by exact Hl.
  cbn [existsb]. replace (bytes_eqb nm s_host) with false; [reflexivity|].
  destruct (bytes_eqb nm s_host) eqn:E; [|reflexivity].
  apply bytes_eqb_eq in E. subst nm. discriminate Hn.
Qed.

Lemma lower_te : lower s_transfer_encoding = s_transfer_encoding. Proof. reflexivity. Qed.
Lemma lower_cl : lower s_content_length = s_content_length. Proof. reflexivity. Qed.

Lemma fv_upg_te upg : field_values s_transfer_encoding (pg_upg_fields upg) = [].
Proof. destruct upg; reflexivity. Qed.
Lemma fv_upg_cl upg : field_values s_content_length (pg_upg_fields upg) = [].
Proof. destruct upg; reflexivity. Qed.
Lemma fv_upg_host upg : field_values s_host (pg_upg_fields upg) = [].
Proof. destruct upg; reflexivity. Qed.
Lemma upg_ok upg : forallb field_ok (pg_upg_fields upg) = true.
Proof. destruct upg; reflexivity. Qed.

Lemma fv0_te ns upg u fs : field_values s_transfer_encoding (pg_fields0 ns upg u fs) = [].
Proof.
  unfold pg_fields0. rewrite fv_app, fv_upg_te, app_nil_r.
  rewrite fv_host_other by reflexivity. rewrite fv_drop by reflexivity. reflexivity.
Qed.

Lemma fv0_cl ns upg u fs : field_values s_content_length (pg_fields0 ns upg u fs) =
  if existsb (bytes_eqb s_content_length) (pg_req_hidden ++ ns ++ (if pg_te fs then [s_content_length] else []))
  then [] else field_values s_content_length fs.
Proof.
  unfold pg_fields0. rewrite fv_app, fv_upg_cl, app_nil_r.
  rewrite fv_host_other by reflexivity. rewrite fv_drop by reflexivity. reflexivity.
Qed.

Lemma fv0_cl_te ns upg u fs : pg_te fs = true -> field_values s_content_length (pg_fields0 ns upg u fs) = [].
Proof.
  intros H. rewrite fv0_cl, H. rewrite !existsb_app. cbn [existsb].
  rewrite (proj2 (bytes_eqb_eq s_content_length s_content_length) eq_refl).
  rewrite !orb_true_r. reflexivity.
Qed.

Lemma fv0_cl_sub ns upg u fs v : field_values s_content_length (pg_fields0 ns upg u fs) = [v] ->
  field_values s_content_length fs = [v].
Proof.
  rewrite fv0_cl. destruct (existsb _ _); [discriminate|auto].
Qed.

(** ** What [pg_req] says about the content *)

Lemma pg_req_body_cl env x m u v fs b r c e :
  pg_req env x = PAccept m u v fs b r c e -> pg_te fs = false ->
  match cl_parse (field_values s_content_length fs) with
  | CLNone => b = []
  | CLOk n => length b = N.to_nat n
  | CLBad => False
  end.
Proof.
  unfold pg_req, pg_te. intros H Hte.
  destruct (pg_head 4 (pe_esc env) x) as [[[[[m0 u0] v0] fs0] e0] x1| |]; try discriminate.
  destruct (negb (authority_ok m0 u0 fs0)); [discriminate|].
  destruct (negb (is_nil_list (field_values s_transfer_encoding fs0))) eqn:Ete.
  - destruct (bytes_eqb v0 http10); [discriminate|]. destruct (negb (te_chunked _)); [discriminate|].
    destruct (_ && _); [discriminate|]. destruct (pg_chunked x1); try discriminate.
    injection H as <- <- <- <- <- <- <- <-. congruence.
  - destruct (cl_parse (field_values s_content_length fs0)) as [| |n] eqn:Ecl; [| discriminate |].
    + destruct (_ && _); [discriminate|]. injection H as <- <- <- <- <- <- <- <-.
      rewrite Ecl. reflexivity.
    + destruct (_ && _); [discriminate|].
      destruct (length x1 <? N.to_nat n) eqn:L; [discriminate|]. injection H as <- <- <- <- <- <- <- <-.
      rewrite Ecl. apply Nat.ltb_ge in L. rewrite firstn_length_le by exact L. reflexivity.
Qed.

(** ** The writer is a [qser] *)

Theorem pg_fwd_is_qser env x v r c e ns upg part m u fs body :
  pg_req env x = PAccept m u v fs body r c e ->
  pg_fwd_ok ns upg m u fs = true ->
  (pg_chunk_out ns upg u fs body = true -> concat (part body) = body) ->
  qw_ok (pg_fwd ns upg part m u fs body) /\
  qw_m (pg_fwd ns upg part m u fs body) = m /\
  qw_t (pg_fwd ns upg part m u fs body) = u /\
  qw_body (pg_fwd ns upg part m u fs body) = body.
Proof.
  intros Hacc Hok Hpart. unfold pg_fwd_ok in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[[Hm Hu] Htg] Hcn] Hfs] Hho] Hcl].
  split; [|auto]. unfold qw_ok, pg_fwd. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  split; [exact hexU_hx_ok|].
  set (f0 := pg_fields0 ns upg u fs) in *.
  assert (Hq : qser_ok m u (pg_fields ns upg u fs body) = true).
  { unfold qser_ok, pg_fields. fold f0. rewrite Hm, Hu, Htg, Hcn, forallb_app, Hfs.
    unfold host_ok in *. rewrite fv_app.
    destruct (pg_chunk_out ns upg u fs body).
    - change (field_values s_host [te_hdr]) with (@nil bytes). rewrite app_nil_r.
      change (forallb field_ok [te_hdr]) with true. rewrite Hho. reflexivity.
    - cbn [field_values filter map forallb]. rewrite app_nil_r, Hho. reflexivity. }
  split; [exact Hq|].
  unfold pg_fields. fold f0.
  destruct (pg_chunk_out ns upg u fs body) eqn:Ech; cbn [qfr_ok].
  - split; [|split; [|split]].
    + rewrite fv_app. unfold f0. rewrite fv0_te. reflexivity.
    + rewrite fv_app. unfold pg_chunk_out in Ech. apply andb_true_iff in Ech as [_ Ecl].
      fold f0 in Ecl. apply is_nil_list_true in Ecl. rewrite Ecl. reflexivity.
    + exact (Hpart eq_refl).
    + reflexivity.
  - rewrite app_nil_r. split; [unfold f0; apply fv0_te|].
    unfold cl_ok.
    unfold pg_chunk_out in Ech. fold f0 in Ech.
    destruct (field_values s_content_length f0) as [|w [|w' ws]] eqn:Ef; [| |discriminate Hcl].
    + rewrite andb_true_r in Ech. apply orb_false_iff in Ech as [_ Hb].
      destruct body; [reflexivity|discriminate Hb].
    + (* a single Content-Length, passed on as it came *)
      assert (Hte : pg_te fs = false).
      { destruct (pg_te fs) eqn:T; [|reflexivity]. unfold f0 in Ef. rewrite (fv0_cl_te _ _ _ _ T) in Ef. discriminate. }
      pose proof (fv0_cl_sub _ _ _ _ _ Ef) as Efs.
      pose proof (pg_req_body_cl _ _ _ _ _ _ _ _ _ _ Hacc Hte) as Hb. rewrite Efs in Hb.
      pose proof Hcl as Hc. apply matchb_spec in Hc.
      destruct (cl_parse [w]) as [| |n] eqn:Ep; [apply cl_parse_none in Ep; discriminate Ep| contradiction |].
      destruct (cl_parse_ok _ _ Ep) as [_ Hf]. rewrite (cl_elems_single w Hc) in Hf.
      inversion Hf as [|? ? Hw _]; subst. rewrite Hcl, Hw, Hb, Nat.eqb_refl. reflexivity.
Qed.

(** ** Pingora in front *)

Definition pg_front (w : qwrite) : Prop :=
  exists env x v r c e ns upg part m u fs body,
    pg_req env x = PAccept m u v fs body r c e /\
    w = pg_fwd ns upg part m u fs body /\
    pg_fwd_ok ns upg m u fs = true /\
    (pg_chunk_out ns upg u fs body = true -> concat (part body) = body).

Lemma pg_front_ok w : pg_front w -> qw_ok w.
Proof.
  intros (env & x & v & r & c & e & ns & upg & part & m & u & fs & body & Hacc & -> & Hok & Hp).
  exact (proj1 (pg_fwd_is_qser env x v r c e ns upg part m u fs body Hacc Hok Hp)).
Qed.

Theorem pair_pg_ngx lim fuel ws :
  Forall pg_front ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply be_stream_prefix; [apply faithful_ngx|]. eapply Forall_impl; [|exact H]. exact pg_front_ok.
Qed.

Theorem pair_pg_hap fuel ws :
  Forall pg_front ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply be_stream_prefix; [apply faithful_hap|]. eapply Forall_impl; [|exact H]. exact pg_front_ok.
Qed.

Theorem pair_pg_rfc q fuel ws :
  Forall pg_front ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply be_stream_prefix; [apply faithful_spec|]. eapply Forall_impl; [|exact H]. exact pg_front_ok.
Qed.

(** ** Pingora behind: [faithful]

    A strict request line goes through httparse at the first try, and
    httparse's field errors are never the [Token]/[Version] errors that
    trigger the escape: so on a [qser] write Pingora does not escape, and
    [pg_req_agree] gives the target too. *)

Definition be_pg : backend := fun x =>
  match pg_req pg_default x with
  | PAccept m u _ _ b r _ _ => Some (m, u, b, r)
  | _ => None
  end.

Definition noesc {A} (o : hres A) : Prop :=
  match o with HFail ETok | HFail EVer => False | _ => True end.

Lemma hp_name_noesc : forall x acc, noesc (hp_name acc x).
Proof.
  induction x as [|b x IH]; intros acc; cbn [hp_name noesc]; [exact I|].
  destruct (byte_eqb b COLON); [exact I|]. destruct (hap_tok b); [apply IH|exact I].
Qed.

Lemma hp_vrun_noesc : forall x acc, noesc (hp_vrun acc x).
Proof.
  induction x as [|b x IH]; intros acc; cbn [hp_vrun noesc]; [exact I|].
  destruct (vb b); [apply IH|]. destruct (byte_eqb b CR).
  - destruct x as [|c y]; [exact I|]. destruct (byte_eqb c LF); exact I.
  - destruct (byte_eqb b LF); exact I.
Qed.

Lemma hp_value_noesc : forall x, noesc (hp_value x).
Proof.
  induction x as [|b x IH]; cbn [hp_value noesc]; [exact I|].
  destruct (is_sp_htab b); [exact IH|apply hp_vrun_noesc].
Qed.

Lemma hp_hdrs_noesc : forall f cnt acc x, noesc (hp_hdrs f cnt acc x).
Proof.
  induction f as [|f IH]; intros cnt acc x; cbn [hp_hdrs]; [exact I|].
  destruct x as [|b x']; [exact I|].
  destruct (byte_eqb b CR).
  { destruct x' as [|c y]; [exact I|]. destruct (byte_eqb c LF); exact I. }
  destruct (byte_eqb b LF); [exact I|]. destruct (negb (hap_tok b)); [exact I|].
  pose proof (hp_name_noesc x' [b]) as Hn.
  destruct (hp_name [b] x') as [n y| |er]; [|exact I|exact Hn].
  pose proof (hp_value_noesc y) as Hv.
  destruct (hp_value y) as [v z| |er]; [|exact I|exact Hv].
  destruct (max_headers <=? cnt); [exact I|apply IH].
Qed.

Definition tgt_b (b : byte) : bool := hp_uri b && negb (byte_eqb b SP) && (bnat b <? 128).
Lemma target_tgt : alpha_ok tgt_b request_target = true. Proof. vm_compute. reflexivity. Qed.
Lemma method_tok : alpha_ok hap_tok method_r = true. Proof. vm_compute. reflexivity. Qed.

Lemma tok_not_sp b : hap_tok b = true -> byte_eqb b SP = false.
Proof. destruct b; cbn; congruence. Qed.
Lemma tok_not_crlf b : hap_tok b = true -> byte_eqb b CR = false /\ byte_eqb b LF = false.
Proof. destruct b; cbn; intros H; try discriminate; split; reflexivity. Qed.

Lemma hp_tok_run_app : forall w acc z, Forall (fun b => hap_tok b = true) w ->
  hp_tok_run acc (w ++ SP :: z) = HOk (rev acc ++ w) z.
Proof.
  induction w as [|b w IH]; intros acc z H.
  - cbn. rewrite app_nil_r. reflexivity.
  - inversion H as [|? ? Hb Hw]; subst. cbn [app hp_tok_run].
    rewrite (tok_not_sp b Hb), Hb. rewrite IH by exact Hw. cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma utf8_ascii : forall f u, length u <= f -> Forall (fun b => bnat b <? 128 = true) u -> utf8_ok_f f u = true.
Proof.
  induction f as [|f IH]; intros u Hl H.
  - destruct u; [reflexivity|cbn in Hl; lia].
  - destruct u as [|b u]; [reflexivity|]. inversion H as [|? ? Hb Hu]; subst.
    cbn [utf8_ok_f]. rewrite Hb. apply IH; [cbn in Hl; lia|exact Hu].
Qed.

Lemma hp_uri_run_app : forall t acc z, Forall (fun b => tgt_b b = true) t ->
  hp_uri_run acc (t ++ SP :: z) =
  (if is_nil (rev t ++ acc) then HFail ETok
   else if utf8_ok (rev (rev t ++ acc)) then HOk (rev (rev t ++ acc)) z else HFail ETok).
Proof.
  induction t as [|b t IH]; intros acc z H.
  - cbn [app hp_uri_run rev]. rewrite (proj2 (byte_eqb_eq SP SP) eq_refl).
    replace (hp_uri SP) with false by reflexivity. reflexivity.
  - inversion H as [|? ? Hb Ht]; subst. unfold tgt_b in Hb. rewrite !andb_true_iff in Hb.
    destruct Hb as [[Hu Hs] _]. cbn [app hp_uri_run]. rewrite Hu. rewrite IH by exact Ht.
    cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma hp_version_11 z : hp_version (s_HTTP11 ++ z) = HOk http11 z.
Proof. reflexivity. Qed.

Lemma tgt_ascii t : Forall (fun b => tgt_b b = true) t -> Forall (fun b => bnat b <? 128 = true) t.
Proof.
  apply Forall_impl. intros a Ha. unfold tgt_b in Ha. rewrite !andb_true_iff in Ha. tauto.
Qed.

Lemma hp_req_qser hx m t fs fr body y :
  qser_ok m t fs = true ->
  hp_req (qser hx m t fs fr body ++ y) =
  hbind (hp_headers (flat_map ser_field fs ++ CRLF_b ++ qpayload hx fr body ++ y))
        (fun fs' x5 => HOk (m, t, http11, fs') x5).
Proof.
  intros Hok. unfold qser_ok in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[Hm Ht] _] _] _] _]. apply matchb_spec in Hm, Ht.
  pose proof (alpha_ok_sound _ _ _ method_tok Hm) as Fm.
  pose proof (alpha_ok_sound _ _ _ target_tgt Ht) as Ft.
  assert (Htne : t <> []) by (intros ->; apply nullable_complete in Ht; discriminate Ht).
  assert (Hmne : m <> []).
  { intros ->. apply nullable_complete in Hm. vm_compute in Hm. discriminate Hm. }
  assert (E : qser hx m t fs fr body ++ y = m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++
                (flat_map ser_field fs ++ CRLF_b ++ qpayload hx fr body ++ y)).
  { unfold qser. repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. clear E.
  destruct m as [|b m']; [congruence|]. inversion Fm as [|? ? Hb Hm']; subst.
  cbn [app]. unfold hp_req.
  destruct (tok_not_crlf b Hb) as [Hcr Hlf].
  cbn [hp_skip]. rewrite Hcr, Hlf. cbn [hbind].
  unfold hp_method. rewrite Hb.
  rewrite (hp_tok_run_app m' [b]) by exact Hm'. cbn [hbind rev app].
  rewrite hp_uri_run_app by exact Ft. rewrite app_nil_r, rev_involutive.
  replace (is_nil (rev t)) with false by (destruct t as [|c t']; [congruence|]; cbn [rev]; destruct (rev t'); reflexivity).
  replace (utf8_ok t) with true by (symmetry; unfold utf8_ok; apply utf8_ascii; [lia|exact (tgt_ascii _ Ft)]).
  cbn [hbind]. rewrite hp_version_11. cbn [hbind CRLF_b app hp_nl].
  replace (byte_eqb CR CR) with true by reflexivity. replace (byte_eqb LF LF) with true by reflexivity.
  cbn [hbind]. reflexivity.
Qed.

Lemma pg_head_noesc f esc x :
  noesc (hp_req x) ->
  match pg_head f esc x with HOk (_, _, _, _, escd) _ => escd = false | _ => True end.
Proof.
  intros H. destruct f; cbn [pg_head];
  destruct (hp_req x) as [[[[m u] v] fs] y| |[| |]]; cbn in H |- *; tauto.
Qed.

Lemma hbind_noesc {A B} (o : hres A) (k : A -> bytes -> hres B) :
  noesc o -> (forall a y, noesc (k a y)) -> noesc (hbind o k).
Proof. intros H Hk. destruct o; cbn; auto. Qed.

Lemma pg_req_qser_noesc env hx m t fs fr body y :
  qser_ok m t fs = true ->
  match pg_req env (qser hx m t fs fr body ++ y) with
  | PAccept _ _ _ _ _ _ _ e => e = false
  | _ => True
  end.
Proof.
  intros Hok. unfold pg_req.
  pose proof (pg_head_noesc 4 (pe_esc env) (qser hx m t fs fr body ++ y)) as Hp.
  rewrite (hp_req_qser hx m t fs fr body y Hok) in Hp.
  specialize (Hp (hbind_noesc _ (fun fs' x5 => HOk (m, t, http11, fs') x5) (hp_hdrs_noesc _ _ _ _) (fun _ _ => I))).
  destruct (pg_head 4 (pe_esc env) _) as [[[[[m0 u0] v0] fs0] e0] x1| |]; [|exact I|exact I].
  subst e0. cbv zeta.
  destruct (negb (authority_ok m0 u0 fs0)); [exact I|].
  destruct (negb (is_nil_list _)).
  - destruct (bytes_eqb v0 http10); [exact I|]. destruct (negb (te_chunked _)); [exact I|].
    destruct (_ && _); [exact I|]. destruct (pg_chunked x1); try exact I. reflexivity.
  - destruct (cl_parse _); try exact I.
    + destruct (_ && _); [exact I|reflexivity].
    + destruct (_ && _); [exact I|]. destruct (_ <? _); [exact I|reflexivity].
Qed.

Lemma faithful_pg : faithful be_pg.
Proof.
  split; [vm_compute; reflexivity|].
  intros w y (Hx & Hq & Hfr). unfold be_pg, qw_bytes.
  pose proof (pg_req_qser_noesc pg_default (qw_hx w) (qw_m w) (qw_t w) (qw_fs w) (qw_fr w) (qw_body w) y Hq) as He.
  destruct (pg_req pg_default _) as [m u v fs b r c e| |] eqn:E; [|exact I|exact I].
  pose proof (qser_roundtrip (qw_hx w) (qw_m w) (qw_t w) (qw_fs w) (qw_fr w) (qw_body w) y Hx Hq Hfr) as HR.
  destruct (pg_req_agree pg_default strict _ _ _ _ _ _ _ _ _ _ _ _ esc_default_ok eq_refl E HR)
    as (Hm & _ & Hb & Hr & Ht). cbn in Hm, Hb, Ht. specialize (Ht He).
  subst. auto.
Qed.

Theorem pair_pg_pg fuel ws :
  Forall pg_front ws ->
  exists k, k <= length ws /\ be_stream be_pg fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply be_stream_prefix; [apply faithful_pg|]. eapply Forall_impl; [|exact H]. exact pg_front_ok.
Qed.

Theorem pair_ngx_pg fuel ws :
  Forall Pair.ngx_front ws ->
  exists k, k <= length ws /\ be_stream be_pg fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply be_stream_prefix; [apply faithful_pg|]. eapply Forall_impl; [|exact H]. exact Pair.ngx_front_ok.
Qed.

Theorem pair_hap_pg fuel ws :
  Forall Pair.hap_front ws ->
  exists k, k <= length ws /\ be_stream be_pg fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply be_stream_prefix; [apply faithful_pg|]. eapply Forall_impl; [|exact H]. exact Pair.hap_front_ok.
Qed.

(** ** Node.js behind

    llhttp stops parsing HTTP when a request asks for an upgrade that the
    server takes ([MUpgrade]): what follows belongs to the [upgrade]
    handler, not to the next request (deviation D18 is about that early
    exit).  The back end then takes no further request from the
    connection, which [be_node] says by [None]. *)
Definition be_node : backend := fun x =>
  match Llhttp.ll_req x with
  | Llhttp.LAccept m u _ _ _ b _ r e =>
      match e with
      | Llhttp.MUpgrade => if bytes_eqb m s_CONNECT then Some (m, u, b, r) else None
      | _ => Some (m, u, b, r)
      end
  | _ => None
  end.

Lemma faithful_node : faithful be_node.
Proof.
  split; [vm_compute; reflexivity|].
  intros w y (Hx & Hq & Hfr). unfold be_node, qw_bytes.
  destruct (Llhttp.ll_req _) as [m u v fs s b tr r e| |] eqn:E; [|exact I|exact I].
  pose proof (qser_roundtrip (qw_hx w) (qw_m w) (qw_t w) (qw_fs w) (qw_fr w) (qw_body w) y Hx Hq Hfr) as HR.
  destruct (LlhttpReq.node_req_agree strict _ _ _ _ _ _ _ _ _ _ _ _ _ E HR)
    as (Hm & Ht & _ & _ & Hb). cbn in Hm, Ht.
  assert (G : e <> Llhttp.MUpgrade \/ m = s_CONNECT -> m = qw_m w /\ u = qw_t w /\ b = qw_body w /\ r = y).
  { intros Hc. destruct (Hb Hc) as (Hb1 & _ & Hr). cbn in Hb1. subst. auto. }
  destruct e.
  - apply G. left. discriminate.
  - apply G. left. discriminate.
  - destruct (bytes_eqb m s_CONNECT) eqn:Ec; [|exact I].
    apply G. right. apply bytes_eqb_eq. exact Ec.
Qed.

Theorem pair_pg_node fuel ws :
  Forall pg_front ws ->
  exists k, k <= length ws /\ be_stream be_node fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply be_stream_prefix; [apply faithful_node|]. eapply Forall_impl; [|exact H]. exact pg_front_ok.
Qed.

Theorem pair_ngx_node fuel ws :
  Forall Pair.ngx_front ws ->
  exists k, k <= length ws /\ be_stream be_node fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply be_stream_prefix; [apply faithful_node|]. eapply Forall_impl; [|exact H]. exact Pair.ngx_front_ok.
Qed.

Theorem pair_hap_node fuel ws :
  Forall Pair.hap_front ws ->
  exists k, k <= length ws /\ be_stream be_node fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply be_stream_prefix; [apply faithful_node|]. eapply Forall_impl; [|exact H]. exact Pair.hap_front_ok.
Qed.

(** ** End to end, computed *)

Definition one_chunk (d : bytes) : list bytes := [d].

Definition w_get : bytes := req_of ["GET /a HTTP/1.1"; "Host: a"; "Connection: keep-alive, x-a"; "X-A: 1"; "X-B: 2"] [].
Definition w_post : bytes := req_of ["POST /a HTTP/1.1"; "Host: a"; "Content-Length: 3"] (s2b "abc").
Definition w_chunk : bytes :=
  req_of ["POST /a HTTP/1.1"; "Host: a"; "Transfer-Encoding: chunked"; "TE: trailers"]
    (s2b "3" ++ crlf ++ s2b "abc" ++ crlf ++ s2b "0" ++ crlf ++ crlf).

Definition pg_out (ns : list bytes) (x : bytes) : option bytes :=
  match pg_req pg_default x with
  | PAccept m u _ fs b _ _ _ =>
      if pg_fwd_ok ns false m u fs then Some (qw_bytes (pg_fwd ns false one_chunk m u fs b)) else None
  | _ => None
  end.

(** What Pingora writes: hop-by-hop and nominated fields gone, the
    chunked body re-chunked with uppercase sizes and no trailers. *)
Example pg_out_examples :
  pg_out [s2b "x-a"] w_get = Some (req_of ["GET /a HTTP/1.1"; "Host:a"; "X-B:2"] []) /\
  pg_out [] w_post = Some (req_of ["POST /a HTTP/1.1"; "Host:a"; "Content-Length:3"] (s2b "abc")) /\
  pg_out [] w_chunk = Some (req_of ["POST /a HTTP/1.1"; "Host:a"; "Transfer-Encoding:chunked"]
                              (s2b "3" ++ crlf ++ s2b "abc" ++ crlf ++ s2b "0" ++ crlf ++ crlf)).
Proof. vm_compute. repeat split. Qed.

Example e2e_pg_to_ngx_hap :
  match pg_out [] w_chunk with
  | Some y => be_ngx NgxReq.lim0 y = Some (s2b "POST", s2b "/a", s2b "abc", []) /\
              be_hap y = Some (s2b "POST", s2b "/a", s2b "abc", [])
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

(** ** Where the side condition fails *)

(** A Content-Length list: Pingora reconciles "1, 1" to 1 on read and
    passes the line on unchanged.  A strict sender cannot write it, so the
    pair theorems stop here; the receivers modelled here either read the
    same length or reject. *)
Definition w_cl_list : bytes := req_of ["POST /a HTTP/1.1"; "Host: a"; "Content-Length: 1, 1"] (s2b "x").

Theorem pg_cl_list_uncovered :
  match pg_req pg_default w_cl_list with
  | PAccept m u _ fs b _ _ _ =>
      b = s2b "x" /\ pg_fwd_ok [] false m u fs = false /\
      be_ngx NgxReq.lim0 (qw_bytes (pg_fwd [] false one_chunk m u fs b)) = None /\
      be_hap (qw_bytes (pg_fwd [] false one_chunk m u fs b)) = None
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.

(** Content-Length nominated by Connection: Pingora removes it as a
    hop-by-hop field and, the body being non-empty and unframed, adds
    "Transfer-Encoding: chunked".  The side condition holds, so the pair
    theorems apply: the framing changes, consistently. *)
Definition w_conn_cl : bytes :=
  req_of ["POST /a HTTP/1.1"; "Host: a"; "Connection: content-length"; "Content-Length: 3"] (s2b "abc").

Theorem pg_conn_cl_rechunked :
  match pg_req pg_default w_conn_cl with
  | PAccept m u _ fs b _ _ _ =>
      pg_fwd_ok [s_content_length] false m u fs = true /\
      pg_chunk_out [s_content_length] false u fs b = true /\
      be_hap (qw_bytes (pg_fwd [s_content_length] false one_chunk m u fs b)) =
        Some (s2b "POST", s2b "/a", s2b "abc", [])
  | _ => False
  end.
Proof. vm_compute. repeat split. Qed.
