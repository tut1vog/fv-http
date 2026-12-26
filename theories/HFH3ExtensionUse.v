(** RFC 9114 §§7-11. Indices on events are positions on the local
    endpoint's processing timeline, not QUIC packet numbers. *)
From Stdlib Require Import List Arith NArith Lia.
From FvHttp Require Import Bytes HFH3ControlWire HFH3ControlSettings
  HFH3Control HFH3Session HFH3SessionPolicy HFH3Shutdown HFH3FrameUse.
From FvHttp Require HFH3Lifecycle HFH3AuditControl.
Import ListNotations.

Definition before_data version extension tls offers selected alpn (uses : list nat) :=
  HFH3AuditControl.handshake version extension tls offers selected /\
  Forall (lt alpn) uses.
Theorem protocol_first v e tls offers selected a uses pos :
  before_data v e tls offers selected a uses -> In pos uses ->
  In selected offers /\ selected = alpn_h3 /\ a < pos.
Proof.
  intros [[_ [[I E] _]] U] J. rewrite Forall_forall in U. auto.
Qed.

Definition agreement (signals : nat -> nat -> nat -> Prop) conn ext at_time :=
  exists pos, pos < at_time /\ signals conn ext pos.
Definition active signals conn ext at_time changes :=
  use_extension changes (agreement signals conn ext at_time).
Theorem local_only signals c x t :
  (forall pos, ~signals c x pos) -> ~active signals c x t True.
Proof. intros N A. destruct (A I) as [p [_ S]]. exact (N p S). Qed.
Definition settings_signal (observed : nat -> side -> nat -> nat -> option bool)
    conn ext pos :=
  negotiated_by_settings (observed conn AtClient ext pos) (observed conn AtServer ext pos).
Theorem two_directions observed c x t :
  active (settings_signal observed) c x t True ->
  exists pos, pos < t /\ observed c AtClient x pos = Some true /\
                        observed c AtServer x pos = Some true.
Proof. intros A. exact (A I). Qed.
Definition required_position (required known : nat -> Prop) ty satisfied error why :=
  (satisfied <-> known ty /\ required ty) /\
  (~known ty -> HFH3Lifecycle.advised error why).
Theorem unknown_required required known ty ok err :
  required_position required known ty ok err False -> ~known ty -> ~ok /\ err.
Proof. unfold required_position,HFH3Lifecycle.advised. tauto. Qed.

Definition relay_limit (received sent : option nat) :=
  sent = received \/ sent = None.
Example relay_optional n :
  relay_limit (Some n) (Some n) /\ relay_limit (Some n) None.
Proof. unfold relay_limit. auto. Qed.

(** A weighted finite distribution can be represented by repeated tickets.
    The probability under a uniform draw is the ratio hits / total. *)
Definition grease_hits tickets :=
  length (filter (fun x => negb (x =? wire_code Normal)) tickets).
Theorem nonzero tickets :
  normal_choices tickets False -> 0 < grease_hits tickets <= length tickets.
Proof.
  intros [_ [_ [[n [I [k E]]]|F]]]; [|contradiction]. subst n.
  unfold grease_hits. split.
  - assert (J : In (reserved_type k)
      (filter (fun x => negb (x =? wire_code Normal)) tickets)).
    { apply filter_In. split; [exact I|]. apply Bool.negb_true_iff, Nat.eqb_neq.
      unfold reserved_type,wire_code. lia. }
    destruct (filter _ tickets); [contradiction|cbn; lia].
  - clear I. generalize (fun x => negb (x =? wire_code Normal)). intros f. induction tickets as [|x xs IH]; cbn; [lia|]. destruct (f x); cbn; lia.
Qed.

Inductive outcome := Status (http : nat) | StreamFailure (id code : nat)
  | Shutdown (packets : list (nat * signal)).
Definition report e id out :=
  out = StreamFailure id (message_wire e) \/
  exists events notice, out = Shutdown events /\ closing (message_wire e) notice events [].
Theorem separate e id n : ~report e id (Status n).
Proof. intros [H|(p & q & H & _)]; discriminate. Qed.
Definition failure_close reason notice events live :=
  closing (wire_code reason) notice events live.
Definition payload_handling r notice events live :=
  malformed_payload r -> failure_close Layout notice events live.
Theorem bad_payload r notice events live :
  malformed_payload r -> payload_handling r notice events live ->
  live = [] /\ exists p, In (p,ConnectionClose 262) events.
Proof. intros M H. exact (closed_all _ _ _ _ (H M)). Qed.
Definition early_handling {A : Type} (valid : parameters -> A -> Prop)
    ext base old fresh pairs accepted notice events live :=
  resumption_error valid ext base old fresh pairs accepted ->
  failure_close Settings notice events live.
Theorem incompatible_close {A : Type} (valid : parameters -> A -> Prop)
    ext base old fresh pairs notice events live :
  early_handling valid ext base old fresh pairs True notice events live ->
  ~ resumption_check valid ext base old fresh pairs ->
  live = [] /\ exists p, In (p,ConnectionClose 265) events.
Proof. intros H N. exact (closed_all _ _ _ _ (H (conj I N))). Qed.
Inductive retry_protocol := HTTP11 | Different.
Definition fallback code (another : option retry_protocol) why :=
  code = wire_code Fallback -> HFH3Lifecycle.advised (another = Some HTTP11) why.
Theorem prefer_h1 next : fallback 272 next False -> next = Some HTTP11.
Proof. intros R. destruct (R eq_refl); tauto. Qed.

Definition specifies kind e policy :=
  registration kind e policy /\
  (kind = FrameType -> frame_layout e /\ semantics e /\ conditional_fields e).
Theorem provisional_layout e policy :
  specifies FrameType e policy -> frame_layout e /\ semantics e /\ conditional_fields e.
Proof. intros [_ R]. auto. Qed.
Inductive organization := IETF | HTTPWorkingGroup | OtherBody.
Definition initial_code kind (n : N) :=
  match kind with
  | FrameType => In n [0;1;2;3;4;5;6;7;8;9;13]%N
  | Setting => In n [0;2;3;4;5;6]%N
  | ErrorCode => (256 <= n <= 272)%N
  | StreamTypeId => In n [0;1]%N end.
Definition founding kind e owner liaison :=
  initial_code kind (point e) -> permanent e /\ controller e /\ contact e /\
    owner = IETF /\ liaison = HTTPWorkingGroup.
Theorem original_frame e owner liaison :
  point e = 13%N -> founding FrameType e owner liaison ->
  permanent e /\ owner = IETF /\ liaison = HTTPWorkingGroup.
Proof.
  intros E H. assert (I : initial_code FrameType (point e)) by (rewrite E; cbn; tauto).
  specialize (H I). tauto.
Qed.
