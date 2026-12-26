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
  declared (field_values s_content_length h) n -> length (concat bs) <> n ->
  handling ext hop other Request (Headers h :: map Data bs) why result ->
  result = StreamError MessageError \/ (why /\ result = ConnectionError MessageError).
Proof.
  intros D N H.
  specialize (H _ (message_fault _ _ _ _ _ (wrong_length _ _ _ _ _ _ D N))).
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
  dispatch ext hop other Request (Headers h :: map Data bs)
    ProcessingProxy why result f u a ->
  declared (field_values s_content_length h) n -> length (concat bs) <> n ->
  ~ f.
Proof.
  intros [_ D] L N.
  destruct (D (wrong_length _ _ _ _ _ _ L N)) as [F _ _]. apply F. reflexivity.
Qed.

Theorem no_extra_reply ext hop other m h bs tr code why result f u a :
  dispatch ext hop other (Reply m) (Headers h :: map Data bs ++ [Headers tr])
    Client why result f u a ->
  informational h = false -> In (status_name,code) tr -> ~ u.
Proof.
  intros [_ D] S I.
  destruct (D (second_response _ _ _ _ _ _ _ _ S I)) as [_ U _].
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
