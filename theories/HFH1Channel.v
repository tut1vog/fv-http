(** RFC 9112 §§9.6–9.8. Observable transport interface. The TLS
    provider reports the handshake result and verifies peer alerts.
    No TLS control records are passed to the HTTP reader. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Spec HFOctets Response RRole HFContext HFResource HFOrigin
  HFAuthority HFServerRead HFClientRead HFH1Detail HFIngressDecision
  HFH1CoverageLifecycle.
Import ListNotations.

(** TCP write-half closure is a receive boundary only. It changes
    neither the request body rule nor the peer's response interest. *)
Record socket := Socket { received : bytes; read_open : bool; write_open : bool; waiting : list request }.
Definition peer_fin s := Socket (received s) false (write_open s) (waiting s).
Definition next_reply s q tail :=
  write_open s = true /\ waiting s = q :: tail.
Theorem obligation_unchanged s q tail :
  next_reply (peer_fin s) q tail <-> next_reply s q tail.
Proof. reflexivity. Qed.
Definition request_at s q rest close :=
  FramedRequest lenient_req (received s) q rest close.
Definition sendable s (reply : bytes) :=
  write_open s = true /\ reply <> [].

Theorem half_close s q rest close response :
  (request_at (peer_fin s) q rest close <-> request_at s q rest close) /\
  (sendable (peer_fin s) response <-> sendable s response).
Proof. split; reflexivity. Qed.

Theorem fin_never_completes lim lv s q r c :
  decision lim lv EFin (received (peer_fin s)) (SRead q r c) <->
  decision lim lv EOpen (received s) (SRead q r c).
Proof. split; inversion 1; subst; apply Read; assumption. Qed.

(** The port belongs to the selected next hop. Direct HTTPS access
    also needs the origin and certificate checks below. Each event list
    is a projection for one connection and one endpoint. *)
Inductive event :=
| Dial (port : nat)
| ClientHello
| HandshakeDone
| Write (p : payload)
| Deliver (p : payload)
| PeerAlert
| TransportLost.

Record stream := Stream { sent : bytes; incoming : bytes; peer_end : ending }.
Definition initial := Stream [] [] EOpen.
Inductive step : stream -> event -> stream -> Prop :=
| transmit x y e data :
    step (Stream x y e) (Write (AppData data)) (Stream (x ++ data) y e)
| receive x y data :
    step (Stream x y EOpen) (Deliver (AppData data)) (Stream x (y ++ data) EOpen)
| valid_alert x y :
    step (Stream x y EOpen) PeerAlert (Stream x y EFin)
| no_alert x y :
    step (Stream x y EOpen) TransportLost (Stream x y ELost).

Inductive run : stream -> list event -> stream -> Prop :=
| idle s : run s [] s
| advance s e u rest t : step s e u -> run u rest t -> run s (e::rest) t.

Definition initiated port (authorized : Prop) events t :=
  exists tail, events = Dial port :: ClientHello :: HandshakeDone :: tail /\
    run initial tail t /\ (sent t <> [] -> authorized).

Section Direct.
Context {Addr Cert : Type}.
Variable W : world Addr Cert.
Definition https lv a cert c o events t :=
  o_scheme o = Https /\ Located W c o /\
  initiated (ch_port c) (MaySend lv W a cert c o) events t.

Theorem first_request lv a cert c o events t :
  https lv a cert c o events t -> sent t <> [] ->
  MaySend lv W a cert c o /\ exists rest,
    events = Dial (o_port o) :: ClientHello :: HandshakeDone :: rest /\
    run initial rest t.
Proof.
  intros [_ [[_ P] [rest [-> [R A]]]]] N. rewrite P. split; [exact (A N)|]. exists rest. auto.
Qed.
End Direct.

Theorem no_control s es t : run s es t ->
  forall d, ~ In (Write (OtherData d)) es /\ ~ In (Deliver (OtherData d)) es.
Proof.
  induction 1; [cbn; auto|]. intros d. specialize (IHrun d).
  inversion H; subst; cbn; intuition discriminate.
Qed.

Theorem ended s es t : run s es t -> peer_end s <> EOpen ->
  peer_end t = peer_end s /\ incoming t = incoming s /\
  forall p, ~ In (Deliver p) es.
Proof.
  induction 1; [cbn; auto|]. intros N. inversion H; subst; try contradiction.
  destruct (IHrun N) as [E [Y D]]. split; [exact E|].
  split; [exact Y|]. intro p. specialize (D p). cbn. intuition discriminate.
Qed.

Theorem after_alert s es t :
  run s (PeerAlert :: es) t ->
  peer_end t = EFin /\ incoming t = incoming s /\ forall p, ~ In (Deliver p) es.
Proof.
  inversion 1; subst. match goal with E : step _ _ _ |- _ => inversion E; subst end.
  match goal with R : run _ _ _ |- _ =>
    exact (ended _ _ _ R ltac:(discriminate)) end.
Qed.

Theorem after_loss s es t ro m r v :
  run s (TransportLost :: es) t ->
  ByClose rlenient m (incoming s) r ->
  ClientSays ro (peer_end t) m (incoming t) v ->
  v = CIncomplete \/ v = CRefuse.
Proof.
  inversion 1; subst. match goal with E : step _ _ _ |- _ => inversion E; subst end.
  match goal with R : run _ _ _ |- _ =>
    destruct (ended _ _ _ R ltac:(discriminate)) as [E [B _]] end.
  rewrite E,B. apply byclose_lost.
Qed.

Example persistent_stream port x y :
  initiated port True
    [Dial port; ClientHello; HandshakeDone;
     Write (AppData x); Write (AppData y); PeerAlert]
    (Stream (x ++ y) [] EFin).
Proof.
  exists [Write (AppData x); Write (AppData y); PeerAlert].
  split; [reflexivity|]. split; [|auto].
  econstructor; [apply transmit|]. econstructor; [apply transmit|].
  econstructor; [apply valid_alert|constructor].
Qed.

Example no_late_bytes s t p :
  ~ run s [PeerAlert; Deliver p] t.
Proof.
  intros R. destruct (after_alert _ _ _ R) as [_ [_ N]]. apply (N p). now left.
Qed.
