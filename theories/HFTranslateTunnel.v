(** RFC 9110 §9.3.6, RFC 9113 §8.5, RFC 9114 §4.4.
    This layer composes already attributed handshakes on two legs.
    Normal forwarding rules still apply to the HTTP field sections. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFConn HFServerRead HFInterleave
  HFLengthPolicy HFH1Detail HFSwitch HFSwitchPath HFDirectTunnel HFIngressSwitch
  HFH2Control HFH2State HFH2Frames HFH2Message HFH2Tunnel
  HFH3Control HFH3Transport HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle.
Import ListNotations.

Inductive channel := Text | Two (id : nat) | Three (id : nat).

(** [connected] is evidence outside HTTP: for direct service an
    established TCP leg, for forwarding an accepted upstream tunnel. *)
Inductive ready (connected : bytes -> Prop) (a : bytes) : channel -> Prop :=
| OneReady l z decode opened stays refuses by_head :
    req_method (request_of z) = s_CONNECT -> req_target (request_of z) = a ->
    200 <= rsp_status (response_of z) < 300 ->
    HFIngressSwitch.complete l z decode [] opened stays refuses by_head ->
    connected a -> ready connected a Text
| TwoReady id q st r :
    proper HFH2Control.Client id -> HFH2Tunnel.established connected q st r a ->
    ready connected a (Two id)
| ThreeReady id ext hop other q r h :
    identifiers AtClient Bidi id ->
    handshake ext hop other id id q r ->
    scan Request q = Some (Content [] h []) ->
    field_values authority_name h = [a] ->
    connected a -> ready connected a (Three id).

Theorem destination_ok connected a ch :
  ready connected a ch -> HFDirectTunnel.destination a /\ connected a.
Proof.
  intros H. destruct H as [l z dec op stay ref criteria M T S [R _] C|id q st r I R
    |id ext hop other q r h I [[_ [_ [(fs&bs&tr&X&[[_ K] [_ [L _]]]) _]]] _] G A C].
  - split; [|exact C]. apply (target_check strict).
    destruct (HFIngressSwitch.frame _ _ _ _ R) as [_ F]. specialize (F []).
    rewrite <- M, <- T. clear M T. destruct F. assumption.
  - destruct (tunnel_target _ _ _ _ _ R) as [_ [_ [D N]]].
    destruct R as [_ [_ [P [C _]]]]. unfold HFDirectTunnel.destination. auto.
  - destruct (L eq_refl) as [-> ->]. rewrite G in X. injection X as <-.
    destruct (connect_target _ _ K) as [_ [_ (v&E&P)]].
    rewrite A in E. injection E as <-. unfold connect_endpoint in P.
    unfold HFDirectTunnel.destination. tauto.
Qed.

(** A DATA payload before the upstream decision is not an HTTP body.
    [Held] models a buffering choice. No queued byte is given to the
    application before acceptance. An H1 client has no such stream
    projection, so its request must first be delimited separately. *)
Inductive phase := Held | Refused | Active.
Inductive pending : channel -> phase -> list bytes -> bytes -> Prop :=
| WaitFor ch xs : pending ch Held xs []
| Decline ch xs : pending ch Refused xs []
| Deliver ch xs : pending ch Active xs (concat xs).

Theorem no_early_delivery ch phase xs b :
  pending ch phase xs b -> phase <> Active -> b = [].
Proof. destruct 1; congruence. Qed.

Inductive traffic :=
| Octets (pieces : list bytes)
| Payloads (stream : nat) (parts : list part)
| QuicFrames (stream : nat) (events : list HFH3Frames.event).

(** Management frames have already been handled on H2. H3 may still
    include unknown and negotiated extension frames. HTTP/2 FIN belongs
    to the last segment only. QUIC and TCP supply separate FIN events. *)
Inductive carries : channel -> traffic -> bytes -> Prop :=
| Plain xs : carries Text (Octets xs) (concat xs)
| Binary i xs :
    (Forall (fun p => fst p = false) xs \/ closed xs) ->
    carries (Two i) (Payloads i xs) (text xs)
| Quic i xs b :
    tunnel_data (map as_tunnel xs) = Some b ->
    carries (Three i) (QuicFrames i xs) b.

Theorem not_http i pre post b :
  ~ carries (Three i) (QuicFrames i (pre ++ Promise :: post)) b.
Proof.
  intros H. inversion H; subst.
  match goal with T : tunnel_data _ = _ |- _ =>
    rewrite map_app in T; cbn [map as_tunnel] in T;
    rewrite invalid_tunnel_prefix in T; discriminate
  end.
Qed.

Record paths := Paths {
  from_client : traffic; to_server : traffic;
  from_server : traffic; to_client : traffic
}.
Definition routed (remote : bytes -> Prop) a d u :=
  ready (fun target => ready remote target u) a d.

Record relay remote a d u p t : Prop := Relay {
  path_open : routed remote a d u;
  history : TRun tfresh t;
  inbound : carries d (from_client p) (t_din t);
  outbound : carries u (to_server p) (t_uout t);
  reply_in : carries u (from_server p) (t_uin t);
  reply_out : carries d (to_client p) (t_dout t)
}.

Theorem same_target remote a d u :
  routed remote a d u -> remote a /\ 1 <= target_port a <= 65535.
Proof.
  intros R. destruct (destination_ok _ _ _ R) as [D U].
  split; [exact (proj2 (destination_ok _ _ _ U))|now apply bounded].
Qed.

Theorem transparent remote a d u p t :
  relay remote a d u p t ->
  Begins (t_uout t) (t_din t) /\ Begins (t_dout t) (t_uin t).
Proof. intros [_ R _ _ _ _]. now apply tunnel_blind. Qed.

Theorem after_detection remote a d u p t t' :
  relay remote a d u p t -> TStep t t' ->
  t_shut t = false -> t_shut t' = true -> t_dend t' <> EOpen ->
  rest_up t' = [] \/ t_ufail t' = true.
Proof.
  intros _ S O C E. destruct (tunnel_flushed _ _ S O C) as [[_ [D _]]|[D _]]; auto; contradiction.
Qed.

(** The content comparison is inapplicable to both framed versions.
    [incoming] is only the length-field check after a successful
    syntax interpretation. It does not oblige the application to open
    a connection, or to forward an incorrect length. *)
Definition incoming fs :=
  field_values s_content_length fs = [] \/
    exists n, declared (field_values s_content_length fs) n.

Theorem tunnel_request c ext hop other fs fin :
  incoming fs -> HFH2Fields.valid c (HFH2Fields.Request s_CONNECT) fs ->
  initial_request ext hop other s_CONNECT fs ->
  HFH2Message.request c s_CONNECT fs [Head fin fs] /\
  request_message ext hop other s_CONNECT fs [] None.
Proof.
  intros L V H. split; [now apply connect_head|].
  split; [exact H|]. split; [exact I|]. split; [auto|exact L].
Qed.

Theorem nonzero_not_body fs n :
  declared (field_values s_content_length fs) n ->
  incoming fs /\ request_size s_CONNECT fs [].
Proof.
  intros D. split; right; exists n; exact D.
Qed.

Theorem sent_request fs omit :
  ua_length False False [] fs omit False ->
  field_values s_content_length fs = [].
Proof. now apply no_surprise. Qed.

Theorem sent_response fs st hyp origin known excuse :
  200 <= st < 300 ->
  HFLengthPolicy.response_length s_CONNECT st fs [] hyp origin known excuse ->
  field_values s_content_length fs = [].
Proof. intros S R. eapply no_2xx_connect; eauto. Qed.
