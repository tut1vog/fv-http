(** * CONNECT and extended CONNECT at an HTTP/2 or HTTP/3 front end,
      and their downgrade to HTTP/1.1

    RFC 9113 §8.5 (CONNECT), RFC 8441 (extended CONNECT, WebSocket over
    HTTP/2) and RFC 9220 (the same over HTTP/3).  [H2Msg.accept] models
    the ordinary request shape of §8.3.1 and [H2Resp.project_connect] the
    CONNECT shape of §8.5, but no function chose between them: a field
    list with [:method = CONNECT] *and* [:path] went through [accept] as
    an ordinary request, and [DowngradeUnchecked.ex_connect_path_smuggles]
    shows what a back end then does with it.  This file is the front
    end's request classifier and the downgrade of each kind.

    - [classify]: an HTTP/2 (or, with [H3Msg.h3_accept], HTTP/3) request
      is one of an ordinary request ([KReq]), a CONNECT ([KConnect]: an
      [:authority], no [:scheme], no [:path]; its DATA is tunnel data),
      or an extended CONNECT ([KExt]: [:protocol], [:scheme], [:path],
      [:authority], only if the server sent
      SETTINGS_ENABLE_CONNECT_PROTOCOL = 1).  A [:protocol] without the
      setting is an undefined pseudo-header (RFC 9113 §8.3: malformed;
      RFC 8441 §3: "a non-supporting peer would detect a malformed
      request").
    - [classify_req_not_connect], [classify_req_is_accept]: an ordinary
      request is exactly what [H2Msg.accept] accepted, and never has
      method CONNECT.  [connect_path_rejected]: the §8.5 witness is gone.
      [classify_no_resplit]: with that, [DowngradeUnchecked]'s condition
      on the method is discharged: the unchecked translator does not
      re-split an ordinary request whenever the back end parses request
      lines strictly or the front end checks pseudo-headers by class.
    - [connect_reads_one]: a CONNECT downgraded to
      [CONNECT authority HTTP/1.1] is read by every back-end profile as
      exactly that CONNECT, and the bytes after it -- the tunnel -- are
      exactly the bytes the front end sends after it.
    - [ext_h1]: an extended CONNECT downgraded to the RFC 6455 handshake
      ([GET path], [Upgrade: <protocol>], [Connection: upgrade]).
      [ext_h1_ok]: when the rendering is clean, the write is a
      [ReqFwd.qser] write, so [Tunnel.tunnel_agree] applies to every
      faithful back end: [ext_tunnel_agree].  RFC 8441 §4's "MUST NOT
      create a tunnel to the host indicated by the :authority" holds by
      construction: the method is GET, never CONNECT ([ext_h1_not_connect]).
    - [ext_status]: what the front end answers the HTTP/2 client.  It
      reports a tunnel (2xx) exactly when the back end switched (101)
      ([ext_status_tunnel_iff]).  Passing a 2xx through is not enough:
      [ext_passthrough_200_smuggles] is a back end that serves the
      upgrade request with a plain 200 and reads the "tunnel" bytes as a
      request.
    - [ecp_*]: SETTINGS_ENABLE_CONNECT_PROTOCOL (RFC 8441 §3, RFC 9220
      §3): values 0 or 1, never 0 after 1, so once a client may use
      extended CONNECT it stays allowed ([ecp_enabled_stays]).
    - [ext_verdict]: RFC 9220 §3, an unsupported [:protocol] gets 501.

    The TCP side of a CONNECT tunnel and the WebSocket framing inside an
    extended CONNECT tunnel are not modelled: they are bytes. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Stream H1Ser Client FwdSer ReqFwd ReqFwdDev.
From FvHttp Require Import Downgrade H2Msg H2Trans H2Resp DowngradeAgree DowngradeChunked DowngradeUnchecked.
From FvHttp Require H3Msg Tunnel Kettle.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Local Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.
Arguments s2b s%_string_scope.

(** ** The [:protocol] pseudo-header (RFC 8441 §4) *)

Definition protocol_name : bytes := s2b ":protocol".

(** Take [:protocol] out of the pseudo-header prefix.  [None]: repeated
    (RFC 9113 §8.3: a repeated pseudo-header is malformed).  The scan
    stops at the first regular field, so a [:protocol] after one stays in
    the list and [H2Msg.project] rejects it (pseudo-header after a
    regular field). *)
Fixpoint take_protocol (seen : option bytes) (fs : list field) : option (option bytes * list field) :=
  match fs with
  | [] => Some (seen, [])
  | (n, v) :: fs' =>
      if bytes_eqb n protocol_name then
        match seen with Some _ => None | None => take_protocol (Some v) fs' end
      else if is_pseudo n then
        match take_protocol seen fs' with None => None | Some (s, r) => Some (s, (n, v) :: r) end
      else Some (seen, fs)
  end.

Lemma take_protocol_some v : forall fs s r, take_protocol (Some v) fs = Some (s, r) -> s = Some v.
Proof.
  induction fs as [|[n w] fs IH]; intros s r H; cbn [take_protocol] in H.
  - injection H as <- _. reflexivity.
  - destruct (bytes_eqb n protocol_name); [discriminate|].
    destruct (is_pseudo n).
    + destruct (take_protocol (Some v) fs) as [[s' r']|] eqn:E; [|discriminate].
      injection H as <- _. exact (IH _ _ eq_refl).
    + injection H as <- _. reflexivity.
Qed.

Lemma take_protocol_none fs r : take_protocol None fs = Some (None, r) -> r = fs.
Proof.
  revert r. induction fs as [|[n w] fs IH]; intros r H; cbn [take_protocol] in H.
  - injection H as <-. reflexivity.
  - destruct (bytes_eqb n protocol_name).
    + apply take_protocol_some in H. discriminate.
    + destruct (is_pseudo n).
      * destruct (take_protocol None fs) as [[s' r']|] eqn:E; [|discriminate].
        injection H as -> <-. rewrite (IH r' eq_refl). reflexivity.
      * injection H as <-. reflexivity.
Qed.

(** ** The classifier *)

Record h2ext := mkExt {
  x_protocol : bytes;   (** the [:protocol] value *)
  x_req : h2req;        (** method CONNECT, [:scheme], [:authority], [:path], fields; [q_body] is tunnel data *)
}.

Inductive h2kind :=
| KReq (q : h2req)
| KConnect (c : h2connect) (tun : bytes)
| KExt (e : h2ext).

Definition is_some {A} (o : option A) : bool := match o with Some _ => true | None => false end.

(** [ecp]: whether this endpoint sent SETTINGS_ENABLE_CONNECT_PROTOCOL = 1.
    [acc]: [H2Msg.accept p] or [H3Msg.h3_accept p]. *)
Definition classify (acc : acceptor) (p : mprofile) (ecp : bool)
  (fs : list field) (data : list bytes) (tr : list field) : option h2kind :=
  match take_protocol None fs with
  | None => None
  | Some (Some pr, rest) =>
      if ecp then
        match acc rest data tr with
        | Some q =>
            if bytes_eqb (q_method q) connect_method && is_some (q_authority q)
               && negb (is_nil pr) && is_nil_list tr
            then Some (KExt (mkExt pr q)) else None
        | None => None
        end
      else None
  | Some (None, _) =>
      if is_connect fs then
        match project_connect fs with
        | Some c =>
            if field_checks p (k_fields c) && pseudo_value_ok (mp_pseudo p) PkAuthority (k_authority c)
               && is_nil_list tr
            then Some (KConnect c (concat data)) else None
        | None => None
        end
      else
        match acc fs data tr with
        | Some q => if bytes_eqb (q_method q) connect_method then None else Some (KReq q)
        | None => None
        end
  end.

Definition classify_h2 (p : mprofile) := classify (accept p) p.
Definition classify_h3 (p : mprofile) := classify (H3Msg.h3_accept p) p.

Theorem classify_req_not_connect acc p ecp fs data tr q :
  classify acc p ecp fs data tr = Some (KReq q) -> bytes_eqb (q_method q) s_CONNECT = false.
Proof.
  unfold classify. destruct (take_protocol None fs) as [[[pr|] rest]|]; [|..|discriminate].
  - destruct ecp; [|discriminate]. destruct (acc rest data tr) as [q'|]; [|discriminate].
    destruct (_ && _ && _ && _); discriminate.
  - destruct (is_connect fs).
    + destruct (project_connect fs); [|discriminate]. destruct (_ && _ && _); discriminate.
    + destruct (acc fs data tr) as [q'|]; [|discriminate].
      destruct (bytes_eqb (q_method q') connect_method) eqn:E; [discriminate|].
      intros H. injection H as <-. exact E.
Qed.

Theorem classify_req_is_accept acc p ecp fs data tr q :
  classify acc p ecp fs data tr = Some (KReq q) -> acc fs data tr = Some q.
Proof.
  unfold classify. destruct (take_protocol None fs) as [[[pr|] rest]|]; [|..|discriminate].
  - destruct ecp; [|discriminate]. destruct (acc rest data tr) as [q'|]; [|discriminate].
    destruct (_ && _ && _ && _); discriminate.
  - destruct (is_connect fs).
    + destruct (project_connect fs); [|discriminate]. destruct (_ && _ && _); discriminate.
    + destruct (acc fs data tr) as [q'|]; [|discriminate].
      destruct (bytes_eqb (q_method q') connect_method); [discriminate|].
      intros H. injection H as <-. reflexivity.
Qed.

(** The §8.5 witness of [DowngradeUnchecked] is rejected, at every
    message profile, with or without the setting. *)
Theorem connect_path_rejected p ecp :
  classify_h2 p ecp fl_connect_path [smuggled] [] = None.
Proof. destruct p as [n v l h], ecp; destruct n, v, l, h; vm_compute; reflexivity. Qed.

(** And the same at an HTTP/3 front end. *)
Theorem connect_path_rejected_h3 p ecp :
  classify_h3 p ecp fl_connect_path [smuggled] [] = None.
Proof. destruct p as [n v l h], ecp; destruct n, v, l, h; vm_compute; reflexivity. Qed.

(** The unchecked translator applied to the ordinary requests the
    classifier lets through: the method condition of
    [DowngradeUnchecked.unchecked_no_resplit] is discharged. *)
Theorem classify_no_resplit p ecp t b fs data tr q y r rest c :
  tp_body t = BfClFromData -> classify_h2 p ecp fs data tr = Some (KReq q) ->
  (lenient_request_line b = false \/ mp_pseudo p <> PlFieldValue) ->
  spec b (serialize t q ++ y) = OAccept r rest c ->
  rest = y /\ req_body r = q_body q /\ req_method r = q_method q.
Proof.
  intros Hb Hk Hc E.
  exact (unchecked_no_resplit p t b fs data tr q y r rest c Hb (classify_req_is_accept _ _ _ _ _ _ _ Hk) Hc
           (classify_req_not_connect _ _ _ _ _ _ _ Hk) E).
Qed.

(** The [:method] whitespace witness is still there: it needs no CONNECT
    on the HTTP/2 side. *)
Example method_ws_still_classified :
  match classify_h2 p_loose false fl_method_ws [smuggled] [] with
  | Some (KReq _) => true
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** ** CONNECT downgraded *)

Definition connect_h1 (c : h2connect) : request :=
  mkRequest s_CONNECT (k_authority c) (1, 1)
    ((s_host, k_authority c) :: drop_name s_host (drop_name s_cl (k_fields c))) [] [].

(** Every back-end profile reads the CONNECT and nothing more: the tunnel
    starts exactly at the first byte the front end sends after the head. *)
Theorem connect_reads_one b c tun :
  ser_ok (connect_h1 c) = true ->
  exists r, spec b (ser_sp (connect_h1 c) ++ tun)
            = OAccept r tun (negb (persistent 1 (req_fields (connect_h1 c))))
            /\ req_sim (connect_h1 c) r /\ req_method r = s_CONNECT.
Proof.
  intros Hok. destruct (ser_sp_read b (connect_h1 c) tun Hok) as (r & E & Hs).
  exists r. split; [exact E|]. split; [exact Hs|].
  destruct Hs as (Hm & _). rewrite <- Hm. reflexivity.
Qed.

Example ex_connect_h1 :
  match classify_h2 p_strict false
          [(pname PkMethod, connect_method); (pname PkAuthority, s2b "a:443")] [] [] with
  | Some (KConnect c _) => Some (ser_ok (connect_h1 c), ser_sp (connect_h1 c))
  | _ => None
  end = Some (true, s2b "CONNECT a:443 HTTP/1.1" ++ CRLF_b ++ s2b "host: a:443" ++ CRLF_b ++ CRLF_b).
Proof. vm_compute. reflexivity. Qed.

(** ** Extended CONNECT downgraded: the RFC 6455 handshake *)

Definition s_GET : bytes := s2b "GET".
Definition s_upgrade : bytes := s2b "upgrade".
Definition s_wskey : bytes := s2b "sec-websocket-key".

(** The fields of the handshake: Host from [:authority], Connection and
    Upgrade (RFC 6455 §4.1 requires them; RFC 8441 §5 forbids them on
    the HTTP/2 side, so the translator adds them), a Sec-WebSocket-Key
    the translator generates ([key]: RFC 8441 §5 says the HTTP/2 side has
    none), then the client's own fields without Host, Content-Length and
    a client-sent Sec-WebSocket-Key. *)
Definition ext_fields (key : bytes) (e : h2ext) : list field :=
  let q := x_req e in
  (s_host, match q_authority q with Some a => a | None => [] end)
  :: (s_conn, s_upgrade) :: (s_upgrade, x_protocol e)
  :: (if is_nil key then [] else [(s_wskey, key)])
  ++ drop_name s_wskey (drop_name s_host (drop_name s_cl (q_fields q))).

Definition ext_h1 (key : bytes) (e : h2ext) : qwrite :=
  mkQw H2Trans.hex s_GET (q_path (x_req e)) (ext_fields key e) QLen [].

Definition ext_ok (key : bytes) (e : h2ext) : bool :=
  qser_ok s_GET (q_path (x_req e)) (ext_fields key e)
  && is_nil_list (field_values s_transfer_encoding (ext_fields key e))
  && cl_ok (ext_fields key e) [].

Theorem ext_h1_ok key e : ext_ok key e = true -> qw_ok (ext_h1 key e).
Proof.
  unfold ext_ok, qw_ok, ext_h1. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  intros H. rewrite !andb_true_iff in H. destruct H as [[Hq Ht] Hc].
  split; [exact h2hex_ok|]. split; [exact Hq|]. cbn [qfr_ok].
  split; [exact (is_nil_list_true _ Ht)|exact Hc].
Qed.

(** RFC 8441 §4: "the server MUST NOT create a tunnel to the host
    indicated by the :authority": the back end sees a GET, so whatever
    it reads, it reads no CONNECT. *)
Theorem ext_h1_not_connect key e : qw_m (ext_h1 key e) <> s_CONNECT.
Proof. cbn. discriminate. Qed.

(** Every faithful back end -- [spec] at any profile, nginx, HAProxy --
    agrees with a front end that turns the extended CONNECTs of its
    clients into handshakes, forwards them with the ordinary requests on
    one back-end connection, and switches to tunnelling exactly when the
    back end answers 101: the back end reads a prefix of the forwarded
    requests, and its tunnel, if it switches, is exactly the bytes the
    front end sent as tunnel.  [Tunnel.tunnel_agree] at [qw_ok]. *)
Theorem ext_tunnel_agree be status fuel ws z :
  faithful be -> Forall qw_ok ws ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z)) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (Tunnel.be_ustream be status fuel (Tunnel.fwd_conn Tunnel.ftun_rfc status ws z))
                 = Some tun -> tun = z).
Proof. intros Hf Hws. exact (Tunnel.tunnel_agree qw_ok be status fuel ws z Hf Hws). Qed.

(** What the front end answers the HTTP/2 or HTTP/3 client.  RFC 8441
    §5: a 2xx to the extended CONNECT opens the tunnel; the back end's
    tunnel opens with a 101.  A 101 becomes 200; any other 2xx is not a
    switch and must not reach the client as one, so it becomes 502. *)
Definition is_2xx (st : nat) : bool := (200 <=? st) && (st <? 300).

Definition ext_status (st : nat) : nat :=
  if st =? 101 then 200 else if is_2xx st then 502 else st.

Theorem ext_status_tunnel_iff st : is_2xx (ext_status st) = (st =? 101).
Proof.
  unfold ext_status. destruct (st =? 101) eqn:E; [reflexivity|].
  destruct (is_2xx st) eqn:E2; [reflexivity|exact E2].
Qed.

(** Passing the status through is not enough.  A back end that ignores
    the Upgrade and serves the handshake with a plain 200 has not
    switched; a front end that reports the 2xx as an open tunnel relays
    the client's WebSocket bytes -- here [GET /evil] -- and the back end
    reads them as a request. *)
Theorem ext_passthrough_200_smuggles :
  fst (Tunnel.be_ustream (be_spec strict) (fun _ => 200) 3 (Tunnel.w_ws ++ Kettle.w_prefix)) =
    [(s2b "GET", s2b "/ws", []); (s2b "GET", s2b "/evil", [])].
Proof. vm_compute. reflexivity. Qed.

(** A computed handshake: the RFC 8441 §5.1 example request, downgraded. *)
Definition fl_ext_ws : list field :=
  [(pname PkMethod, connect_method); (protocol_name, s2b "websocket");
   (pname PkScheme, s2b "https"); (pname PkPath, s2b "/chat");
   (pname PkAuthority, s2b "server.example.com");
   (s2b "sec-websocket-version", s2b "13")].

Definition key0 : bytes := s2b "dGhlIHNhbXBsZSBub25jZQ==".

Example ex_ext_ws :
  match classify_h2 p_strict true fl_ext_ws [] [] with
  | Some (KExt e) => Some (ext_ok key0 e, map (fun r => (req_method r, req_target r))
                                                (fst (stream strict (qw_bytes (ext_h1 key0 e)))))
  | _ => None
  end = Some (true, [(s_GET, s2b "/chat")]).
Proof. vm_compute. reflexivity. Qed.

(** Without the setting the same request is malformed. *)
Example ex_ext_needs_setting : classify_h2 p_strict false fl_ext_ws [] [] = None.
Proof. vm_compute. reflexivity. Qed.

(** A [:protocol] on a method other than CONNECT is not an extended
    CONNECT; the classifier refuses it. *)
Example ex_protocol_on_get :
  classify_h2 p_loose true
    [(pname PkMethod, s_GET); (protocol_name, s2b "websocket");
     (pname PkScheme, s2b "https"); (pname PkPath, s2b "/chat");
     (pname PkAuthority, s2b "a")] [] [] = None.
Proof. vm_compute. reflexivity. Qed.

(** An extended CONNECT is never an ordinary request and never a plain
    CONNECT: the classifier's three kinds do not overlap. *)
Theorem classify_ext_shape acc p fs data tr e :
  classify acc p true fs data tr = Some (KExt e) ->
  bytes_eqb (q_method (x_req e)) connect_method = true /\ is_some (q_authority (x_req e)) = true
  /\ x_protocol e <> [].
Proof.
  unfold classify. destruct (take_protocol None fs) as [[[pr|] rest]|]; [|..|discriminate].
  - destruct (acc rest data tr) as [q|]; [|discriminate].
    destruct (bytes_eqb (q_method q) connect_method && is_some (q_authority q)
              && negb (is_nil pr) && is_nil_list tr) eqn:E; [|discriminate].
    intros H. injection H as <-. cbn [x_req x_protocol]. rewrite !andb_true_iff in E.
    destruct E as [[[A B] C] _]. split; [exact A|]. split; [exact B|].
    destruct pr; [discriminate|discriminate].
  - destruct (is_connect fs).
    + destruct (project_connect fs); [|discriminate]. destruct (_ && _ && _); discriminate.
    + destruct (acc fs data tr) as [q|]; [|discriminate].
      destruct (bytes_eqb (q_method q) connect_method); discriminate.
Qed.

(** ** SETTINGS_ENABLE_CONNECT_PROTOCOL (RFC 8441 §3; RFC 9220 §3, 0x08) *)

(** "The value of the parameter MUST be 0 or 1." *)
Definition ecp_value_ok (v : nat) : bool := v <=? 1.

(** The values one endpoint sends, in order; "A sender MUST NOT send a
    SETTINGS_ENABLE_CONNECT_PROTOCOL parameter with the value of 0 after
    previously sending a value of 1." *)
Fixpoint ecp_seq_ok (sent1 : bool) (vs : list nat) : bool :=
  match vs with
  | [] => true
  | v :: vs' => ecp_value_ok v && negb (sent1 && (v =? 0)) && ecp_seq_ok (sent1 || (v =? 1)) vs'
  end.

(** What the receiving client knows: extended CONNECT may be used once a
    1 has arrived ("Upon receipt of SETTINGS_ENABLE_CONNECT_PROTOCOL with
    a value of 1, a client MAY use the Extended CONNECT"). *)
Fixpoint ecp_enabled (cur : bool) (vs : list nat) : bool :=
  match vs with [] => cur | v :: vs' => ecp_enabled (if v =? 1 then true else if v =? 0 then false else cur) vs' end.

Lemma ecp_enabled_exists vs : forall s, ecp_seq_ok s vs = true ->
  ecp_enabled s vs = s || existsb (fun v => v =? 1) vs.
Proof.
  induction vs as [|v vs IH]; intros s H; [cbn; rewrite orb_false_r; reflexivity|].
  cbn [ecp_seq_ok ecp_enabled existsb] in *. rewrite !andb_true_iff in H. destruct H as [[Hv Hn] Hr].
  unfold ecp_value_ok in Hv. apply Nat.leb_le in Hv.
  destruct v as [|[|v]]; [|cbn [Nat.eqb]|lia].
  - cbn [Nat.eqb] in *. destruct s; [discriminate|]. rewrite (IH false Hr). reflexivity.
  - cbn [Nat.eqb] in *. rewrite orb_true_r in Hr. rewrite (IH true Hr). rewrite !orb_true_r. reflexivity.
Qed.

Lemma ecp_seq_prefix vs : forall vs' s, ecp_seq_ok s (vs ++ vs') = true -> ecp_seq_ok s vs = true.
Proof.
  induction vs as [|v vs IH]; intros vs' s H; [reflexivity|].
  cbn [app ecp_seq_ok] in *. rewrite !andb_true_iff in *. destruct H as [[A B] C].
  split; [split; assumption|exact (IH _ _ C)].
Qed.

(** From a sender that keeps the rule, the permission is never taken
    back: a stream opened under it never finds the server no longer
    accepting [:protocol]. *)
Theorem ecp_enabled_stays vs vs' :
  ecp_seq_ok false (vs ++ vs') = true -> ecp_enabled false vs = true -> ecp_enabled false (vs ++ vs') = true.
Proof.
  intros H He. rewrite (ecp_enabled_exists _ _ H).
  rewrite (ecp_enabled_exists _ _ (ecp_seq_prefix _ _ _ H)) in He. cbn [orb] in *.
  rewrite existsb_app, He. reflexivity.
Qed.

(** The rule is needed: a sender that withdraws the setting turns a
    permitted extended CONNECT into a malformed one. *)
Example ecp_withdrawn : ecp_seq_ok false [1; 0] = false /\ ecp_enabled false [1; 0] = false.
Proof. split; reflexivity. Qed.

(** ** RFC 9220 §3: an unsupported [:protocol] *)

Inductive ext_verdict := ExtTunnel | ExtRespond (status : nat).

(** "If a server advertises support for Extended CONNECT but receives an
    Extended CONNECT request with a ":protocol" value that is unknown or
    is not supported, the server SHOULD respond to the request with a 501
    (Not Implemented) status code." *)
Definition ext_decide (supported : list bytes) (e : h2ext) : ext_verdict :=
  if existsb (bytes_eqb (x_protocol e)) supported then ExtTunnel else ExtRespond 501.

(** A 501 opens no tunnel: [ext_status 501] is not 2xx, so the front end
    keeps parsing what follows as requests, as the back end does. *)
Theorem ext_501_no_tunnel : is_2xx (ext_status 501) = false.
Proof. reflexivity. Qed.

(** ** HTTP/3 (RFC 9220)

    "The semantics of the pseudo-header fields and setting are identical
    to those in HTTP/2."  [classify_h3] is [classify] with the HTTP/3
    message layer; everything above is stated for any acceptor.  The
    §8.5 witness and the extended CONNECT handshake at an HTTP/3 front
    end: *)
Example ex_ext_ws_h3 :
  match classify_h3 p_strict true fl_ext_ws [] [] with
  | Some (KExt e) => ext_ok key0 e
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.
