(** RFC 9113 §§6.6, 8.4, 8.7. Promise, delivery and retry constraints
    on a single hop. Method registries, endpoint authority and cache
    eligibility are independent inputs to the stream model. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Grammar Spec HFUri HFH2Fields HFH2Frames HFH2Message.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Record facts := Facts {
  safe : bytes -> Prop;
  cacheable_method : bytes -> Prop;
  cacheable_request : list field -> Prop;
  authoritative : bytes -> Prop
}.

(** A promise has no request DATA or trailer section. On the receive
    side safe means known to be safe. The method is read from the block
    itself. Generic invalid Content-Length is a separate field issue. *)
Definition promised c f fs :=
  (exists m, valid c (Request m) fs /\ safe f m /\ cacheable_method f m) /\
  cacheable_request f fs /\ check_length fs [] /\
  exists a, field_values (B ":authority") fs = [a] /\ authoritative f a.

Inductive state := Idle | Open | HalfLocal | HalfRemote | ReservedLocal | ReservedRemote | Closed.
Inductive role := Server | Client.
Definition legal_id (id : nat) (s : state) := id <> 0 /\ Nat.Even id /\ s = Idle.
Definition send_promise c f sender (enabled : Prop) parent parent_state id prior fs :=
  sender = Server /\ enabled /\ Nat.Odd parent /\
  (parent_state = Open \/ parent_state = HalfRemote) /\
  legal_id id prior /\ promised c f fs /\ Forall generic fs.

Definition receive_slot receiver (disabled_ack in_flight_reset : Prop)
    parent_state id prior :=
  receiver = Client /\ ~ disabled_ack /\
  (parent_state = Open \/ parent_state = HalfLocal \/ in_flight_reset) /\
  legal_id id prior.

Inductive ruling := ConnectionProtocol | PromisedStreamProtocol | Reserve.
Inductive receive (c : policy) (f : facts) (slot : Prop) fs : ruling -> Prop :=
| InvalidSlot : ~slot -> receive c f slot fs ConnectionProtocol
| InvalidPromise : slot -> ~promised c f fs -> receive c f slot fs PromisedStreamProtocol
| Reserved : slot -> promised c f fs -> receive c f slot fs Reserve.

Definition reservation who :=
  match who with Server => ReservedLocal | Client => ReservedRemote end.

Definition announce_before (early justified : Prop) := early \/ justified.
Definition avoid_duplicate (accepted still_open issue justified : Prop) :=
  accepted -> still_open -> issue -> justified.

Theorem client_cannot_push c f e parent s i old fs :
  ~ send_promise c f Client e parent s i old fs.
Proof. intros [H _]. discriminate. Qed.

Theorem server_receives_push c f ack race s i old fs :
  receive c f (receive_slot Server ack race s i old) fs ConnectionProtocol.
Proof. apply InvalidSlot. intros [H _]. discriminate. Qed.

Theorem disabled_after_ack c f race s i old fs :
  receive c f (receive_slot Client True race s i old) fs ConnectionProtocol.
Proof. apply InvalidSlot. intros [_ [H _]]. auto. Qed.

Theorem illegal_id c f r ack race s i old fs :
  ~ legal_id i old ->
  receive c f (receive_slot r ack race s i old) fs ConnectionProtocol.
Proof. intros N. apply InvalidSlot. intros [_ [_ [_ H]]]. contradiction. Qed.

Theorem refusal c f fs result :
  receive c f True fs result -> ~ promised c f fs -> result = PromisedStreamProtocol.
Proof. intros R N. inversion R; subst; tauto. Qed.

Theorem known_safe c f fs m : promised c f fs ->
  field_values (B ":method") fs = [m] -> safe f m /\ cacheable_method f m.
Proof.
  intros [[u [V H]] _] E. pose proof (method_required _ _ _ V) as U.
  rewrite E in U. injection U as ->. exact H.
Qed.

Theorem promised_zero c f fs n : promised c f fs ->
  HFGiven.Announces fs n -> n = 0.
Proof. intros [_ [_ [C _]]] A. exact (C n A). Qed.

Theorem promise_auth c f fs a :
  promised c f fs -> field_values (B ":authority") fs = [a] -> authoritative f a.
Proof.
  intros [_ [_ [_ [u [A H]]]]] E. rewrite E in A. injection A as ->. exact H.
Qed.

(** The response uses the promised ID, not the parent ID. *)
Definition delivery c f promised_id parent fs m st head events
    (origin_ok configured_proxy : Prop) :=
  Nat.Odd parent /\ Nat.Even promised_id /\ promised c f fs /\
  field_values (B ":method") fs = [m] /\
  response c m st head (project promised_id events) /\
  (origin_ok \/ configured_proxy).

Theorem separate_stream c f i parent fs m st h es ok px :
  delivery c f i parent fs m st h es ok px -> parent <> i.
Proof.
  intros [[a A] [[b D] _]]. lia.
Qed.

Definition push_use (cacheable stored application : Prop) :=
  stored -> cacheable.
Theorem no_storage app : ~ push_use False True app.
Proof. unfold push_use. tauto. Qed.
Theorem optional_delivery : push_use False False True /\ push_use False False False.
Proof. unfold push_use. tauto. Qed.

(** RFC 9113 §8.7. No claim of non-processing follows below GOAWAY's
    inclusive boundary. Application dispatch is sufficient to lose the
    right to report a stream as unprocessed. *)
Inductive signal := RefusedStream (id : nat) | Goaway (last : nat).
Definition guarantees s id :=
  match s with RefusedStream i => i = id | Goaway last => last < id end.

Definition truthful (processed dispatched : nat -> Prop) s :=
  forall i, guarantees s i -> ~processed i /\ ~dispatched i.

Theorem cannot_refuse p d i : truthful p d (RefusedStream i) -> ~ d i.
Proof. intros T. exact (proj2 (T i eq_refl)). Qed.

Theorem last_includes p d n i : truthful p d (Goaway n) -> d i -> i <= n.
Proof.
  intros T H. destruct (le_gt_dec i n); [assumption|].
  exfalso. exact (proj2 (T i g) H).
Qed.

Theorem retry_sound p d s i :
  truthful p d s -> guarantees s i -> ~ p i.
Proof. intros T G. exact (proj1 (T i G)). Qed.

Inductive retry_choice := Retry | Stop.
Inductive unprocessed_retry (method : bytes) (s : signal) i : retry_choice -> Prop :=
| Again : guarantees s i -> unprocessed_retry method s i Retry
| Decline : unprocessed_retry method s i Stop.

Example retry_post : unprocessed_retry (B "POST") (Goaway 3) 5 Retry /\
    unprocessed_retry (B "POST") (Goaway 3) 5 Stop.
Proof. split; constructor. cbn [guarantees]. lia. Qed.

Example boundary_unknown n : ~ guarantees (Goaway n) n.
Proof. cbn [guarantees]. lia. Qed.
