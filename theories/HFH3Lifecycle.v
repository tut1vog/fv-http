(** RFC 9114 §§4.1, 4.1.1, 4.1.2, 4.4 and §8. Typed directions
    share a QUIC stream identifier. The transport supplies validated IDs,
    FIN/RESET observations and the reason for each abort. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec HFH3Fields HFH3Message HFH3Frames.
Import ListNotations.

Inductive error :=
| NoError | FrameUnexpected | MessageError | RequestIncomplete
| RequestRejected | RequestCancelled | ConnectError | Other (code : nat).
Inductive fault := StreamError (e : error) | ConnectionError (e : error).

Definition mapped_error (known_in_context : bool) e :=
  if known_in_context then e else NoError.

(** Escalation is possible, not compulsory. A connection error cannot be
    reduced to a stream error. *)
Inductive report (may_escalate : Prop) : fault -> fault -> Prop :=
| report_as f : report may_escalate f f
| escalate e : may_escalate ->
    report may_escalate (StreamError e) (ConnectionError e).

Theorem connection_stays e f why :
  report why (ConnectionError e) f -> f = ConnectionError e.
Proof. intros R. inversion R. reflexivity. Qed.

Theorem escalation_choice e :
  report True (StreamError e) (StreamError e) /\
  report True (StreamError e) (ConnectionError e).
Proof. split; constructor. exact I. Qed.

(** A complaint is classified at detection. A valid prefix or a blocked
    QPACK decode is not sufficient evidence of a malformed message. *)
Inductive detected ext hop other d events : fault -> Prop :=
| sequence_fault :
    scan d events = None ->
    detected ext hop other d events (ConnectionError FrameUnexpected)
| message_fault :
    malformed ext hop other d events ->
    detected ext hop other d events (StreamError MessageError).

Theorem one_cause ext hop other d ev x y :
  detected ext hop other d ev x -> detected ext hop other d ev y -> x = y.
Proof.
  intros X Y. destruct X; inversion Y; subst; try reflexivity;
    exfalso; eapply error_scopes_disjoint; eassumption.
Qed.

Definition handling ext hop other d events why result :=
  forall cause, detected ext hop other d events cause -> report why cause result.

Theorem after_trailer_error ext hop other d a is_ h bs tr b suffix why result :
  scan d a = Some (Ended is_ h bs tr) ->
  handling ext hop other d (a ++ Data b :: suffix) why result ->
  result = ConnectionError FrameUnexpected.
Proof.
  intros S H. apply (connection_stays _ _ why). apply H.
  constructor. exact (proj2 (after_trailer _ _ _ _ _ _ _ [] _ S)).
Qed.

Theorem wrong_length_error ext hop other h bs n why result :
  field_values method_name h <> [s_CONNECT] ->
  declared (field_values s_content_length h) n -> length (concat bs) <> n ->
  handling ext hop other Request (Headers h :: map Data bs) why result ->
  result = StreamError MessageError \/ (why /\ result = ConnectionError MessageError).
Proof.
  intros K D N H.
  specialize (H _ (message_fault _ _ _ _ _ (wrong_length _ _ _ _ _ _ K D N))).
  inversion H; subst; auto.
Qed.

(** Complete malformed messages cannot be passed on. Partial processing
    before detection is governed separately. *)
Inductive role := ProcessingProxy | Tunnel | Client | Server.
Record rejected_use who d (forwarded accepted_response error_reply : Prop) : Prop := {
  no_forward : who = ProcessingProxy -> ~ forwarded;
  no_accept : who = Client -> d <> Request -> ~ accepted_response;
  optional_error : error_reply -> who = Server /\ d = Request
}.

Theorem server_options :
  rejected_use Server Request False False True /\
  rejected_use Server Request False False False.
Proof. split; constructor; intuition discriminate. Qed.

(** Decoded QPACK references must all be available at consumption. *)
Definition ready (processed : nat -> Prop) (references : list nat) :=
  Forall processed references.
Theorem blocked processed refs n :
  In n refs -> ~ processed n -> ~ ready processed refs.
Proof. unfold ready. rewrite Forall_forall. auto. Qed.

(** QUIC v1 stream-ID class is supplied by RFC 9000 §2.1. The integer
    range and the distinction between push and other unidirectional
    streams are checked by the transport/stream-type layer. *)
Definition exchange ext hop other qid rid q r m :=
  qid mod 4 = 0 /\ rid = qid /\
  (exists h bs tr,
    (match tr with
     | None => scan Request q = Some (Content [] h bs)
     | Some t => scan Request q = Some (Ended [] h bs t)
     end) /\ request_message ext hop other m h bs tr) /\
  accepted ext hop other (Reply m) r.
Definition pushed ext hop other id m r :=
  id mod 4 = 3 /\ accepted ext hop other (Push m) r.

Theorem exchange_request ext hop other qid rid q r m :
  exchange ext hop other qid rid q r m ->
  accepted ext hop other Request q /\ rid = qid.
Proof.
  intros [_ [E [(h & bs & [tr|] & S & M) _]]]; split; try exact E;
    exists [],h,bs.
  - right. exists tr. split; [exact S|]. split; [reflexivity|eauto].
  - left. split; [exact S|]. split; [reflexivity|eauto].
Qed.

Theorem exchange_method ext hop other qid rid q r m n :
  exchange ext hop other qid rid q r m ->
  exchange ext hop other qid rid q r n -> m = n.
Proof.
  intros [_ [_ [(h & bs & [t|] & S & [_ H] & _) _]]]
         [_ [_ [(k & cs & [u|] & T & [_ K] & _) _]]];
    try solve [cbn in *; congruence];
    rewrite S in T; inversion T; subst; eapply method_unique; eassumption.
Qed.

Definition advised (action exception : Prop) := action \/ exception.

(** A causal dependence is not inferred from the wall-clock order of
    receipt and closing. Completed normal sends must finish with FIN. *)
Definition finished m (client_fin depends_on_reply server_fin : Prop) :=
  client_fin /\ (m <> s_CONNECT -> ~ depends_on_reply) /\ server_fin.
Definition incremental (can_progress started why : Prop) :=
  can_progress -> advised started why.
Definition incomplete (insufficient : Prop) (abort : option error) why :=
  insufficient -> advised (abort = Some RequestIncomplete) why.

Theorem ordinary_fin m client_fin dependent server_fin :
  finished m client_fin dependent server_fin -> m <> s_CONNECT ->
  client_fin /\ ~ dependent /\ server_fin.
Proof. unfold finished. intuition. Qed.

(** Two causal facts matter even when the response was completed first.
    [independent] means the response depends only on the received prefix.
    [needs_more] concerns the remaining use of the request by the server. *)
Definition early (independent needs_more stop_read complete close_send : Prop)
    (code : error) why :=
  (complete -> independent /\ close_send) /\
  (stop_read -> ~ needs_more /\ advised (code = NoError) why).
Definition keep_sending (response_seen stop_read send_rest fin : Prop) why :=
  response_seen -> ~ stop_read -> advised (send_rest /\ fin) why.
Definition discard (request_aborted complete discarded_for_abort : Prop) :=
  request_aborted -> complete -> ~ discarded_for_abort.

Example early_stop_allowed :
  early True False True True True NoError False.
Proof. unfold early, advised. intuition. Qed.

Theorem keep_complete c : discard True True c -> ~ c.
Proof. intros H. exact (H I I). Qed.

(** Record of a cancellation at an open request stream. An application
    has processed data once a potentially acting higher layer has seen it.
    Distinct SHOULD clauses take distinct justifications. *)
Record cancellation := Cancel {
  sending_open : Prop; reading_open : Prop;
  reset_sending : Prop; abort_reading : Prop;
  sent_code : error
}.
Definition terminate_open c why :=
  advised ((sending_open c -> reset_sending c) /\
           (reading_open c -> abort_reading c)) why.

Definition server_code (processed partly_processed : Prop) code why_reject why_cancel :=
  (partly_processed -> processed) /\
  (processed -> code <> RequestRejected) /\
  (~ processed -> advised (code = RequestRejected) why_reject) /\
  (partly_processed -> advised (code = RequestCancelled) why_cancel).
Definition client_code (peer_rejected : Prop) code why :=
  (code = RequestRejected -> peer_rejected) /\
  advised (code = RequestCancelled) why.

Definition server_preference (processed possible responded : Prop) why :=
  processed -> possible -> advised responded why.

Theorem never_reject_after_processing proc part code x y :
  server_code proc part code x y -> proc -> code <> RequestRejected.
Proof. intros [_ [N _]]. exact N. Qed.

Theorem echo_only peer code why :
  client_code peer code why -> code = RequestRejected -> peer.
Proof. intros [P _]. exact P. Qed.

Example peer_rejection :
  server_code False False RequestRejected False False /\
  client_code True RequestRejected True.
Proof. unfold server_code, client_code, advised. intuition. Qed.

Definition after_cancel (complete partial use_response : Prop) why :=
  partial -> ~ complete -> advised (~ use_response) why.
Definition automatic_retry (method_idempotent semantic_idempotence
    known_unapplied retried : Prop) why :=
  retried -> advised (method_idempotent \/ semantic_idempotence \/ known_unapplied) why.

Theorem complete_choice :
  after_cancel True False True False /\ after_cancel True False False False.
Proof. unfold after_cancel. intuition. Qed.

Theorem application_not_seen code p part x y :
  server_code p part code x y -> code = RequestRejected -> ~ p.
Proof. intros [_ [N _]] R P. exact (N P R). Qed.

Theorem rejected_retry part x y :
  server_code False part RequestRejected x y ->
  automatic_retry False False True True False.
Proof. unfold automatic_retry, advised. intuition. Qed.

(** Dispatch at a complete message boundary. The normal path does not
    require acceptance: applications can decline a valid message. *)
Record dispatch ext hop other d ev who why result forwarded used answered : Prop := {
  fault_report : handling ext hop other d ev why result;
  bad_use : malformed ext hop other d ev -> rejected_use who d forwarded used answered
}.

Theorem proxy_wrong_length ext hop other h bs n why result f u a :
  field_values method_name h <> [s_CONNECT] ->
  dispatch ext hop other Request (Headers h :: map Data bs)
    ProcessingProxy why result f u a ->
  declared (field_values s_content_length h) n -> length (concat bs) <> n ->
  ~ f.
Proof.
  intros K [_ D] L N.
  destruct (D (wrong_length _ _ _ _ _ _ K L N)) as [F _ _]. apply F. reflexivity.
Qed.

Theorem no_extra_reply ext hop other m h bs tr code why result f u a :
  dispatch ext hop other (Reply m) (Headers h :: map Data bs ++ [Headers tr])
    Client why result f u a ->
  informational h = false -> switches (Reply m) h = false -> In (status_name,code) tr -> ~ u.
Proof.
  intros [_ D] S N I.
  destruct (D (second_response _ _ _ _ _ _ _ _ S N I)) as [_ U _].
  apply U; discriminate || reflexivity.
Qed.

(** §4.4, after a successful CONNECT. Every recognized frame must be
    DATA, apart from extensions with explicit permission. Unknown frames
    remain ignorable. *)
Inductive tunnel_event :=
| TunnelData (payload : bytes)
| TunnelExtension (permitted : bool)
| TunnelUnknown
| TunnelKnownOther.

Fixpoint tunnel_data (events : list tunnel_event) : option bytes :=
  match events with
  | [] => Some []
  | TunnelData b :: rest => option_map (app b) (tunnel_data rest)
  | TunnelExtension true :: rest | TunnelUnknown :: rest => tunnel_data rest
  | _ => None
  end.

Definition tunnel_frame_rule events result :=
  tunnel_data events = None -> result = ConnectionError FrameUnexpected.
Definition relay_tunnel outbound inbound (tcp_sent tcp_received : list bytes) :=
  tunnel_data outbound = Some (concat tcp_sent) /\
  tunnel_data inbound = Some (concat tcp_received).

Theorem invalid_tunnel_prefix prefix suffix :
  tunnel_data (prefix ++ TunnelKnownOther :: suffix) = None.
Proof.
  induction prefix as [|[b|[|]| |] xs IH]; simpl; try reflexivity; rewrite IH; reflexivity.
Qed.

Theorem explicit_extension a :
  tunnel_data (TunnelExtension true :: a) = tunnel_data a /\
  tunnel_data (TunnelExtension false :: a) = None.
Proof. split; reflexivity. Qed.

Theorem tunnel_bytes parts :
  tunnel_data (map TunnelData parts) = Some (concat parts).
Proof. induction parts; simpl; [reflexivity|rewrite IHparts; reflexivity]. Qed.

Theorem independent_segmentation a b x y :
  concat a = concat x -> concat b = concat y ->
  relay_tunnel (map TunnelData a) (map TunnelData b) x y.
Proof. unfold relay_tunnel. rewrite !tunnel_bytes. intros -> ->. auto. Qed.

Record tunnel_close := Closing {
  request_fin : Prop; tcp_fin_sent : Prop;
  tcp_fin_seen : Prop; response_fin : Prop;
  expect_more_data : Prop;
  tcp_error : Prop; stream_error : Prop; quic_error : Prop;
  client_reset : Prop; client_aborts_reading : Prop;
  tcp_closed : Prop; cancel_other : Prop;
  can_rst : Prop; sent_rst : Prop; signalled : fault
}.

Definition failed t :=
  stream_error t \/ quic_error t \/ client_reset t \/ client_aborts_reading t.
Record teardown t why_half why_other why_rst : Prop := {
  fin_up : request_fin t -> tcp_fin_sent t;
  fin_down : tcp_fin_seen t -> response_fin t;
  no_early_fin : expect_more_data t -> advised (~ request_fin t) why_half;
  tcp_problem : tcp_error t -> signalled t = StreamError ConnectError;
  disconnect : failed t -> tcp_closed t;
  paired_abort : client_reset t \/ client_aborts_reading t ->
    advised (cancel_other t) why_other;
  reset_tcp : failed t -> can_rst t -> advised (sent_rst t) why_rst
}.
Definition restrict_connect (allowed_port safe_target : Prop) why :=
  advised (allowed_port \/ safe_target) why.

Theorem reset_closes t x y z :
  teardown t x y z -> client_reset t -> tcp_closed t.
Proof. intros T C. apply (disconnect _ _ _ _ T). unfold failed. auto. Qed.

Theorem half_close t y z :
  teardown t False y z -> request_fin t -> tcp_fin_sent t /\ ~ expect_more_data t.
Proof.
  intros T F. split; [exact (fin_up _ _ _ _ T F)|].
  intro E. destruct (no_early_fin _ _ _ _ T E); contradiction.
Qed.

(** The tunnel rule is the projection of the very same event suffix,
    not a check on an independently chosen list of frames. *)
Definition as_tunnel f :=
  match f with
  | Data b => TunnelData b
  | Unknown => TunnelUnknown
  | Extension _ allowed => TunnelExtension allowed
  | Headers _ | Promise | InvalidPlacement => TunnelKnownOther
  end.

Fixpoint tunnel_parts events :=
  match events with
  | [] => Some []
  | Data b :: rest => option_map (cons b) (tunnel_parts rest)
  | Extension _ true :: rest | Unknown :: rest => tunnel_parts rest
  | _ => None
  end.

Lemma projected_bytes events :
  tunnel_data (map as_tunnel events) = option_map (@concat byte) (tunnel_parts events).
Proof.
  induction events as [|[h|b| | |http [|]|] rest IH]; try reflexivity;
    cbn [map as_tunnel tunnel_data tunnel_parts]; rewrite IH; try reflexivity.
  destruct (tunnel_parts rest); reflexivity.
Qed.

Lemma consume_tunnel d infos h bs tail :
  switches d h = true ->
  consume d (Content infos h bs) tail =
    option_map (fun parts => Content infos h (bs ++ parts)) (tunnel_parts tail).
Proof.
  intros S. revert bs. induction tail as [|f tail IH]; intros bs.
  - cbn. now rewrite app_nil_r.
  - destruct f as [v|b| | |http allowed|]; cbn [consume step switched tunnel_parts].
    + now rewrite S.
    + rewrite IH. destruct (tunnel_parts tail); [|reflexivity].
      cbn. now rewrite <-app_assoc.
    + destruct d; try reflexivity. cbn [switched]. now rewrite S.
    + apply IH.
    + rewrite S. destruct allowed; [apply IH|reflexivity].
    + reflexivity.
Qed.

Theorem switched_scan d prefix infos h bs tail :
  scan d prefix = Some (Content infos h bs) -> switches d h = true ->
  scan d (prefix ++ tail) =
    option_map (fun parts => Content infos h (bs ++ parts)) (tunnel_parts tail).
Proof.
  unfold scan. intros P S. rewrite resume, P. now apply consume_tunnel.
Qed.
Theorem tunnel_failure d prefix infos h bs tail :
  scan d prefix = Some (Content infos h bs) -> switches d h = true ->
  (scan d (prefix ++ tail) = None <-> tunnel_data (map as_tunnel tail) = None).
Proof.
  intros P S. rewrite (switched_scan _ _ _ _ _ _ P S), projected_bytes.
  destruct (tunnel_parts tail); cbn; intuition discriminate.
Qed.
Theorem tunnel_handling ext hop other d prefix infos h bs tail why result :
  scan d prefix = Some (Content infos h bs) -> switches d h = true ->
  (handling ext hop other d (prefix ++ tail) why result ->
   tunnel_frame_rule (map as_tunnel tail) result).
Proof.
  intros P S H E. apply (connection_stays _ _ why). apply H. apply sequence_fault.
  now apply (tunnel_failure _ _ _ _ _ _ P S).
Qed.

Theorem exchange_tunnel ext hop other qid rid q prefix infos h bs tail :
  scan (Reply s_CONNECT) prefix = Some (Content infos h bs) ->
  switches (Reply s_CONNECT) h = true ->
  exchange ext hop other qid rid q (prefix ++ tail) s_CONNECT ->
  exists payload, tunnel_data (map as_tunnel tail) = Some payload.
Proof.
  intros P S [_ [_ [_ (i&v&pieces&[[E _]|(tr&E&_)])]]];
    destruct (tunnel_data (map as_tunnel tail)) as [payload|] eqn:A;
    try (exists payload; reflexivity);
    apply (tunnel_failure _ _ _ _ _ _ P S) in A; congruence.
Qed.

(** Once the client has validated the successful response head, the
    request direction on that same stream is also in tunnel mode.
    [q] contains the CONNECT handshake. Its later DATA is explicitly
    outside request_message, which forbids HTTP content for CONNECT. *)
Definition handshake ext hop other qid rid q prefix :=
  exchange ext hop other qid rid q prefix s_CONNECT /\
  exists infos h st,
    scan (Reply s_CONNECT) prefix = Some (Content infos h []) /\
    response_control h st /\ 200 <= st < 300.

Definition connected_exchange ext hop other qid rid q prefix outbound inbound sent received :=
  handshake ext hop other qid rid q prefix /\
  relay_tunnel (map as_tunnel outbound) (map as_tunnel inbound) sent received.

Theorem connected_reply ext hop other qid rid q prefix outbound inbound sent received :
  connected_exchange ext hop other qid rid q prefix outbound inbound sent received ->
  exchange ext hop other qid rid q (prefix ++ inbound) s_CONNECT.
Proof.
  intros [[[C [R [Q A]]] (i&h&st&S&H&K)] [_ B]].
  split; [exact C|]. split; [exact R|]. split; [exact Q|].
  rewrite projected_bytes in B.
  destruct (tunnel_parts inbound) as [parts|] eqn:P; [|discriminate].
  exists i,h,parts. left. split.
  - rewrite (switched_scan _ _ _ _ _ _ S (switch_valid _ _ H K)), P. reflexivity.
  - destruct A as (i'&h'&bs&[[E [I (n&V&L&_)]]|(t&E&_)]);
      rewrite S in E; inversion E; subst.
    split; [exact I|]. exists n. split; [exact V|]. split; [exact L|].
    split; [exact Logic.I|]. split; [intros _; reflexivity|]. left.
    destruct V as [_ F]. rewrite (status_unique _ _ _ F H). repeat split; auto; lia.
Qed.

Definition after_connect ext hop other qid rid q prefix outbound inbound why result :=
  handshake ext hop other qid rid q prefix /\
  (forall i h, scan (Reply s_CONNECT) prefix = Some (Content i h []) ->
   consume (Reply s_CONNECT) (Content i h []) outbound = None ->
   result = ConnectionError FrameUnexpected) /\
  handling ext hop other (Reply s_CONNECT) (prefix ++ inbound) why result.

Theorem both_directions ext hop other qid rid q prefix outbound inbound why result :
  after_connect ext hop other qid rid q prefix outbound inbound why result ->
  tunnel_frame_rule (map as_tunnel outbound) result /\
  tunnel_frame_rule (map as_tunnel inbound) result.
Proof.
  intros [[_ (i&h&st&S&H&K)] [O I]]. split.
  - intros D. apply (O _ _ S).
    rewrite (consume_tunnel _ _ _ _ _ (switch_valid _ _ H K)).
    rewrite projected_bytes in D. destruct (tunnel_parts outbound); [discriminate|reflexivity].
  - eapply tunnel_handling; [exact S|exact (switch_valid _ _ H K)|exact I].
Qed.
