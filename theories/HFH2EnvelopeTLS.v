(** RFC 9113 §9 and Appendix A. Interface between HTTP/2 and a TLS
    implementation. Certificate validation, key exchange support, time
    and DNS are facts supplied by the trusted platform. *)
From Stdlib Require Import List ZArith Bool Lia.
From FvHttp Require Import Bytes HFH2Control HFH2ControlSettings.
Import ListNotations.
Local Open Scope Z_scope.

Definition additional (same_host_port same_config replacement justified : Prop) :=
  (same_host_port -> replacement \/ ~same_config \/ justified) /\
  (same_config -> replacement \/ justified).

Example different_configuration : additional True False False False.
Proof. unfold additional. tauto. Qed.

Example fresh_replacement : additional True True True False.
Proof. unfold additional. tauto. Qed.

Definition origin_reuse (secure : bool) (authoritative same_ip certificate_ok : Prop)
    (reuse : bool) :=
  reuse = true ->
    authoritative /\ (if secure then certificate_ok else same_ip).

Theorem cross_origin_optional secure : origin_reuse secure True True True true /\
  origin_reuse secure True True True false.
Proof. destruct secure; unfold origin_reuse; tauto. Qed.

Theorem same_certificate_checks auth ip cert :
  origin_reuse true auth ip cert true -> cert.
Proof. intros H. exact (proj2 (H eq_refl)). Qed.

Definition proxy_reuse (proxy_connection request_connection : nat) :=
  proxy_connection = request_connection.

Inductive version := Older | TLS12 | TLS13 | Later.

Record handshake := Handshake {
  protocol : version;
  offers : list bytes;
  selected : bytes;
  supports_sni : Prop;
  domain_target : Prop;
  sent_sni : Prop;
  alternate_host_signal : Prop;
  bcp_guidance : Prop;
  deviation : Prop
}.

Definition basic h :=
  protocol h <> Older /\ negotiated (TLS (offers h) (selected h)) /\
  supports_sni h /\ (domain_target h -> sent_sni h \/ alternate_host_signal h) /\
  (bcp_guidance h \/ deviation h).

Theorem sni_or_alternative h :
  basic h -> domain_target h -> ~ alternate_host_signal h -> sent_sni h.
Proof. unfold basic. tauto. Qed.

Theorem version_floor h : basic h -> protocol h <> Older.
Proof. intros [H _]. exact H. Qed.

(** Inclusive ranges of assigned TLS CipherSuite registry numbers,
    derived by exact name matching against RFC 9113 Appendix A. *)
Definition appendix_a : list (Z * Z) :=
  [(0,27);(30,70);(103,109);(132,157);(160,161);(164,169);(172,197);(255,255);
   (49153,49194);(49197,49198);(49201,49233);(49236,49237);(49240,49243);
   (49246,49247);(49250,49259);(49262,49275);(49278,49279);(49282,49285);
   (49288,49289);(49292,49295);(49298,49309);(49312,49313);(49316,49317);
   (49320,49321)].

Definition prohibited n :=
  existsb (fun span => (fst span <=? n) && (n <=? snd span)) appendix_a.

Definition suite_choice n (justified : Prop) := prohibited n = false \/ justified.
Inductive reaction := Proceed | InadequateSecurity | ProtocolError.
Definition suite_reaction n action :=
  action = Proceed \/ (prohibited n = true /\ action = InadequateSecurity).

Theorem no_suite_error n action :
  prohibited n = false -> suite_reaction n action -> action = Proceed.
Proof. intros N [H|[H _]]; congruence. Qed.

Theorem forbidden_optional n : prohibited n = true ->
  suite_reaction n Proceed /\ suite_reaction n InadequateSecurity.
Proof. unfold suite_reaction. auto. Qed.

Definition required_suite : Z := 49199.
Example interoperable : prohibited required_suite = false.
Proof. reflexivity. Qed.

Record capabilities := Capabilities {
  compression_disabled : Prop;
  renegotiation_disabled : Prop;
  uses_dhe : Prop;
  dhe : Z -> Prop;
  ecdhe : Z -> Prop;
  accepts_dhe : Z -> Prop;
  with_p256 : Z -> Prop
}.

Definition tls12 who cap :=
  compression_disabled cap /\ renegotiation_disabled cap /\
  (uses_dhe cap -> exists n, 2048 <= n /\ dhe cap n) /\ (exists n, 224 <= n /\ ecdhe cap n) /\
  (who = Client -> forall n, 2048 <= n <= 4096 -> accepts_dhe cap n) /\
  with_p256 cap required_suite.

Theorem baseline who cap : tls12 who cap -> with_p256 cap required_suite.
Proof. intros (_ & _ & _ & _ & _ & H). exact H. Qed.
Theorem client_sizes cap n :
  tls12 Client cap -> 2048 <= n <= 4096 -> accepts_dhe cap n.
Proof. intros (_ & _ & _ & _ & H & _). exact (H eq_refl n). Qed.

(** This action concerns the particular cause only. Termination for a
    TLS error is optional where deployment constraints prevent handshake
    failure. A forbidden renegotiation has its own mandatory error. *)
Definition immediate_failure (unmet : Prop) action :=
  action = Proceed \/ (unmet /\ action = InadequateSecurity).
Definition small_exchange (finite : bool) n :=
  n < (if finite then 2048 else 224).

Definition renegotiate (credential_privacy before_preface : Prop) :=
  credential_privacy /\ before_preface.
Definition on_renegotiation privacy before action :=
  (renegotiate privacy before /\ action = Proceed) \/
  (~renegotiate privacy before /\ action = ProtocolError).
Definition ask_certificate (immediate ask justified : Prop) :=
  immediate -> ask \/ justified.

Theorem only_before privacy : ~ renegotiate privacy False.
Proof. unfold renegotiate. tauto. Qed.
Theorem after_preface privacy action :
  on_renegotiation privacy False action -> action = ProtocolError.
Proof. unfold on_renegotiation, renegotiate. tauto. Qed.
Example confidential_handshake :
  renegotiate True True /\ on_renegotiation True True Proceed.
Proof. unfold on_renegotiation, renegotiate. tauto. Qed.

Inductive post_handshake := CertificateRequest | NewSessionTicket | KeyUpdate
  | OtherIndependent.
Definition post_send msg := msg <> CertificateRequest.
Definition post_receive msg :=
  match msg with CertificateRequest => ProtocolError | _ => Proceed end.

Theorem no_post_auth :
  ~ post_send CertificateRequest /\ post_receive CertificateRequest = ProtocolError.
Proof. split; [intros N; contradiction|reflexivity]. Qed.

Definition early_request (follows_8470 : Prop) settings :=
  follows_8470 /\ settings = defaults.
Theorem early_defaults follows settings :
  early_request follows settings -> settings = defaults.
Proof. intros [_ H]. exact H. Qed.

Theorem below_floor finite n :
  small_exchange finite n ->
  immediate_failure (small_exchange finite n) Proceed /\
  immediate_failure (small_exchange finite n) InadequateSecurity.
Proof. unfold immediate_failure. auto. Qed.

Theorem deployment_failure :
  immediate_failure True Proceed /\ immediate_failure True InadequateSecurity.
Proof. unfold immediate_failure. auto. Qed.
