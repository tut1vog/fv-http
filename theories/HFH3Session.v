(** RFC 9114 §§3 and 5. Routing authority refers to the URI origin,
    even when the UDP endpoint was selected by an alternative service.
    Names, trust and endpoint resolution are supplied by HFAuthority. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFResource HFOrigin HFAuthority HFH3ControlWire HFH3Control.
From FvHttp Require HFGoaway.
Import ListNotations.

Definition alpn_h3 : bytes := [x68;x33].
Definition negotiated (offered : list bytes) selected :=
  In selected offered /\ selected = alpn_h3.
Definition quic_version (version : nat) (defined_by_extension : Prop) :=
  version = 1 \/ defined_by_extension.
Definition indicate (supported domain sni alternative : Prop) :=
  supported /\ (domain -> sni \/ alternative).

Theorem domain_name_signal support sent :
  indicate support True sent False -> sent.
Proof. intros [_ D]. specialize (D I). tauto. Qed.
Example alternative_signal : indicate True True False True.
Proof. unfold indicate. intuition. Qed.
Example additional_protocol other :
  negotiated [other;alpn_h3] alpn_h3.
Proof. split; [right;left|]; reflexivity. Qed.

(** UDP port numbers are a transport constraint, not a requirement
    that the origin and a selected alternative use the same port. *)
Definition endpoint_allowed (udp_port : nat -> Prop) port := udp_port port.

Section Origins.
Context {Addr Cert : Type} (W : world Addr Cert).
Definition direct (c : channel Addr Cert) o :=
  o_scheme o = Https /\ Located W c o.
Definition alternate (c : channel Addr Cert) o :=
  w_alternative W o (ch_addr c) (ch_port c).
Definition discovery c o := direct c o \/ alternate c o.
Definition origin_check c o (received verified trusted : Prop) :=
  (o_scheme o = Https -> received -> verified) /\
  (o_scheme o = Https -> trusted -> Acceptable W c o).
Definition willing o (scheme_accepted : Prop) :=
  o_scheme o <> Https -> scheme_accepted.
Definition request_on c o (scheme_accepted : Prop) :=
  discovery c o /\ willing o scheme_accepted /\
  (o_scheme o = Https -> Acceptable W c o).

Theorem direct_https c o :
  Located W c o -> o_scheme o = Https -> Acceptable W c o ->
  request_on c o False.
Proof. unfold request_on, discovery, direct, willing. intuition. Qed.
Theorem no_plain_direct c o accepted :
  o_scheme o = Http -> request_on c o accepted -> alternate c o /\ accepted.
Proof.
  intros S [[ [H _] | A ] [V _]]; [congruence|].
  split; [exact A|apply V; congruence].
Qed.
Theorem cannot_trust c o received verified trusted :
  origin_check c o received verified trusted ->
  o_scheme o = Https -> ~ Acceptable W c o -> ~ trusted.
Proof. intros [_ C] H N T. exact (N (C H T)). Qed.

(** Certificate retention and rechecking are distinct from the verdict.
    Reuse is optional even after successful validation. *)
Definition reuse c o (retained checked reused : Prop) :=
  reused -> retained /\ checked /\ Acceptable W c o.
Definition failed_reuse c o (try_new affects_previous revalidate why_new why_review : Prop) :=
  ~ Acceptable W c o ->
  (try_new \/ why_new) /\ (affects_previous -> revalidate \/ why_review).

Theorem must_not_reuse c o kept checked reused :
  ~ Acceptable W c o -> reuse c o kept checked reused -> ~ reused.
Proof. intros N R U. exact (N (proj2 (proj2 (R U)))). Qed.
Theorem can_coalesce c o o' :
  Acceptable W c o -> Acceptable W c o' ->
  reuse c o True True True /\ reuse c o' True True True.
Proof. unfold reuse. intuition. Qed.
Theorem failed_recheck c o try_new review :
  ~ Acceptable W c o ->
  failed_reuse c o try_new True review False False -> try_new /\ review.
Proof. intros N F. specialize (F N). tauto. Qed.
End Origins.

Definition other_scheme (is_https requests willing_to_serve : Prop) :=
  requests -> ~ is_https -> willing_to_serve.
Definition tcp_fallback (connectivity_failure attempted_tcp why : Prop) :=
  connectivity_failure -> attempted_tcp \/ why.
Definition parallel_connections (same_endpoint same_config opens_another
    why_endpoint why_config : Prop) :=
  same_endpoint -> opens_another ->
    (~ same_config \/ why_endpoint) /\ (same_config -> why_config).
Theorem distinct_configuration :
  parallel_connections True False True False False.
Proof. unfold parallel_connections. tauto. Qed.
Theorem same_configuration e c :
  parallel_connections True True True e c -> e /\ c.
Proof. unfold parallel_connections. tauto. Qed.

(** Once established, each endpoint must issue its own SETTINGS. *)
Definition established (client_control server_control : list nat) client_first server_first
    at_client_start at_server_start client_exception server_exception :=
  sender_start client_control client_first at_client_start client_exception /\
  sender_start server_control server_first at_server_start server_exception.
Theorem settings_each a b x y i j u v :
  established a b x y i j u v ->
  exists p q, x = FSettings p /\ y = FSettings q.
Proof.
  intros [[_ [_ [p [A _]]]] [_ [_ [q [B _]]]]].
  exists p,q. auto.
Qed.

(** An absent effective timeout means that idle closure is disabled.
    The transport computes the effective timeout and elapsed idle time. *)
Definition expired (timeout : option nat) elapsed :=
  match timeout with None => False | Some t => t < elapsed end.
Definition next_connection timeout elapsed (near fresh why : Prop) :=
  (expired timeout elapsed -> fresh) /\ (near -> fresh \/ why).
Inductive participant := User | Gateway | OriginServer.
Definition keep_alive who (outstanding maintained why : Prop) :=
  match who with
  | User => (outstanding -> maintained \/ why) /\ (~ outstanding -> ~ maintained \/ why)
  | Gateway => outstanding -> maintained \/ why
  | OriginServer => ~ maintained \/ why
  end.
Theorem expired_fresh t elapsed fresh near why :
  t < elapsed -> next_connection (Some t) elapsed near fresh why -> fresh.
Proof. intros L [H _]. exact (H L). Qed.
Example gateway_options :
  keep_alive Gateway False False False /\ keep_alive Gateway False True False.
Proof. cbn [keep_alive]. tauto. Qed.

(** Receiver knowledge during shutdown. A GOAWAY never indicates
    that every earlier stream was processed. *)
Inductive knowledge := MaybeProcessed | NotProcessed.
Definition status_of (cut : option nat) id :=
  match cut with
  | None => MaybeProcessed
  | Some n => if id <? n then MaybeProcessed else NotProcessed
  end.
Inductive progress := Unsent | PartlySent | FullySent.
Definition after_loss cut id progress_ result :=
  progress_ <> Unsent -> result = status_of cut id.
Theorem no_goaway_uncertain id :
  after_loss None id PartlySent MaybeProcessed /\
  after_loss None id FullySent MaybeProcessed.
Proof. split; intro; reflexivity. Qed.
Theorem cannot_assume_unsent id p :
  p <> Unsent -> ~ after_loss None id p NotProcessed.
Proof. intros N P. specialize (P N). discriminate. Qed.
Theorem not_processed_above cut id :
  cut <= id -> status_of (Some cut) id = NotProcessed.
Proof. intros L. apply Nat.ltb_ge in L. unfold status_of. rewrite L. reflexivity. Qed.
Theorem earlier_uncertain cut id :
  id < cut -> status_of (Some cut) id = MaybeProcessed.
Proof. intros L. apply Nat.ltb_lt in L. unfold status_of. rewrite L. reflexivity. Qed.

Definition individual_rejection cut id (processed rejected : Prop) :=
  id < cut -> rejected -> ~ processed.
Definition advance_notice (known all_ids_used goaway_sent why : Prop) :=
  known -> ~ all_ids_used -> goaway_sent \/ why.
Definition chosen_close (first_goaway why : Prop) := first_goaway \/ why.
Definition client_goaway previous new (fulfilled : nat -> Prop) :=
  HFGoaway.send HFGoaway.Server previous new fulfilled.
Theorem client_lower previous new :
  new <= previous -> client_goaway (Some previous) new (fun _ => False).
Proof.
  intros L. split; [reflexivity|]. split; [apply Nat.leb_le; exact L|].
  intros i F. contradiction.
Qed.

Inductive finish := Linger | CloseNow (code : nat).
Definition graceful (finished_all : Prop) final (why : Prop) :=
  finished_all /\
  match final with Linger => True | CloseNow code => code = 256 \/ why end.
Definition immediate (goaway : option nat) (application_close open_left : Prop) :=
  application_close /\ ~ open_left.
Theorem graceful_options :
  graceful True Linger False /\ graceful True (CloseNow 256) False.
Proof. unfold graceful. intuition. Qed.
Theorem immediate_options id :
  immediate None True False /\ immediate (Some id) True False.
Proof. unfold immediate. tauto. Qed.

(** Receipt constrains this connection only. *)
Example new_after_goaway cut :
  ~ HFGoaway.may_initiate (Some cut) /\ HFGoaway.may_initiate None.
Proof. unfold HFGoaway.may_initiate. split; [discriminate|reflexivity]. Qed.
