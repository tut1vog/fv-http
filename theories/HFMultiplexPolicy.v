(** Common policy for HTTP/2 and HTTP/3. No stream ordering is inferred
    from a clock reading. Positions below index local observations. *)
From Stdlib Require Import List Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Cache HFUri HFH2Push HFH2ControlSettings
  HFH2Control HFH2Fields HFH3Fields.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Inductive protocol := H2 | H3.
Definition implicit_version p := match p with H2 => (2,0) | H3 => (3,0) end.
Definition explicit (n : bytes) := n = B ":version" \/ n = B ":reason".
Theorem h2_implicit k fs n v :
  valid base k fs -> explicit n -> ~ In (n,v) fs.
Proof.
  intros H E I. assert (P : HFH2Fields.pseudo (fst (n,v)) = true)
    by (destruct E as [->| ->]; reflexivity).
  pose proof (only_authorized _ _ _ _ (order _ _ _ H) I P) as A.
  destruct A as [A|[_ [_ [_ A]]]]; [|contradiction].
  destruct k; destruct E as [->| ->]; cbn in A; intuition discriminate.
Qed.
Theorem h3_implicit hop k fs n v :
  HFH3Fields.layout unextended hop k fs -> explicit n -> ~ In (n,v) fs.
Proof.
  intros H E I. destruct (each_line _ _ _ _ _ H I) as [[_ [_ [_ [A|[_ A]]]]]|[A _]].
  - destruct k; destruct E as [->| ->]; cbn in A; intuition discriminate.
  - contradiction.
  - destruct E as [->| ->]; discriminate.
Qed.

(** Performance advice does not forbid an early close. *)
Inductive plan := Keep | End.
Definition client_advice (more peer_closed : Prop) choice :=
  choice = End -> ~ more \/ peer_closed.
Definition server_advice (idle necessary : Prop) choice :=
  choice = End -> idle /\ necessary.
Theorem keep_preferred more closed idle necessary :
  client_advice more closed Keep /\ server_advice idle necessary Keep.
Proof. split; intros E; discriminate. Qed.
Theorem idle_close : server_advice True True End.
Proof. firstorder. Qed.
Theorem reuse_expected : ~ client_advice True False End.
Proof. intros H. specialize (H eq_refl). tauto. Qed.

(** A push is identifiable before response completion. An H2 stream
    may have no observed close yet. H3 validation is a point event. *)
Record arrival := Arrival { received : nat; ended : option nat }.
Definition live a t :=
  received a <= t /\ match ended a with Some z => t < z | None => True end.
Definition validation p a t :=
  match p with H2 => live a t | H3 => t = received a end.
Definition push_store p a t c m st q fs (usable stored validated : Prop) :=
  (stored -> usable /\ may_store c m st q fs = true) /\
  (validated <-> usable /\ validation p a t).
Theorem unavailable p a t c m st q fs stored validated :
  push_store p a t c m st q fs False stored validated -> ~stored /\ ~validated.
Proof. unfold push_store. tauto. Qed.
Theorem no_cache_entry p a t c m st q fs usable stored validated :
  may_store c m st q fs = false ->
  push_store p a t c m st q fs usable stored validated -> ~stored.
Proof. intros N [S _] H. destruct (S H). congruence. Qed.
Theorem h2_open a t c m st q fs stored validated :
  push_store H2 a t c m st q fs True stored validated ->
  (validated <-> live a t).
Proof. cbn [push_store validation]. unfold push_store. cbn [validation]. tauto. Qed.
Theorem h2_end a t z :
  ended a = Some z -> z <= t -> ~validation H2 a t.
Proof. unfold validation,live. intros E L [_ A]. rewrite E in A. lia. Qed.
Theorem h3_arrival a t c m st q fs stored validated :
  push_store H3 a t c m st q fs True stored validated ->
  (validated <-> received a = t).
Proof. intros [_ H]. cbn [validation] in H. split; [intro V; symmetry; exact (proj2 (proj1 H V))|intro E; apply H; auto]. Qed.
Example timing_difference : validation H2 (Arrival 2 (Some 5)) 3 /\
    ~validation H3 (Arrival 2 (Some 5)) 3.
Proof. unfold validation,live. cbn. lia. Qed.

(** Suppressing and initiating pushes are independent decisions.
    Every outgoing promise has to pass the downstream checks. *)
Record promise := Promise { parent : nat; phase : state; promised_id : nat;
                             prior : state; fields : list field }.
Definition permitted c f v r :=
  send_promise c f HFH2Push.Server (push_allowed Server v) (parent r) (phase r)
    (promised_id r) (prior r) (fields r).
Definition relay c f v (upstream downstream : list promise) := Forall (permitted c f v) downstream.
Theorem suppress c f v upstream : relay c f v upstream [].
Proof. constructor. Qed.
Theorem initiate c f v r : permitted c f v r -> relay c f v [] [r].
Proof. intros P. constructor; auto. Qed.
Theorem disabled c f s t upstream downstream :
  set_one Client s (2%Z,0%Z) = Applied t ->
  relay c f (peer t) upstream downstream -> downstream = [].
Proof.
  intros Z D. destruct downstream; [reflexivity|].
  inversion D as [|r rs [_ [A _]] _]; subst. exfalso. exact (disabled_push _ _ _ Z A).
Qed.
