(** RFC 9114 Appendix A. This is design and translation guidance.
    It does not require forwarding a local transport error as an HTTP
    error. In particular, a logical counterpart is not permission to
    put the same numeric value on the downstream connection. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes HFH3ControlWire HFH3ControlSettings HFH3SessionPolicy.
From FvHttp Require HFQpackTable HFQpackBridge HFH3Lifecycle.
Import ListNotations.

(** Per-direction complete traces of the same octets, with receipt
    order represented as a relation. FIN, reset and partial delivery
    are handled by the stream model. *)
Definition stream_data := (nat * byte)%type.
Definition on_stream id (trace : list stream_data) :=
  map snd (filter (fun x => fst x =? id) trace).
Definition quic_order tx rx := forall id, on_stream id tx = on_stream id rx.
Definition tcp_order (tx rx : list stream_data) := tx = rx.
Theorem ordered_quic tx rx : tcp_order tx rx -> quic_order tx rx.
Proof. intros -> id. reflexivity. Qed.
Theorem across_streams a b x y :
  a <> b -> quic_order [(a,x);(b,y)] [(b,y);(a,x)] /\
            ~ tcp_order [(a,x);(b,y)] [(b,y);(a,x)].
Proof.
  intros N. split.
  - intro id. unfold on_stream. cbn.
    destruct (a =? id) eqn:A, (b =? id) eqn:B; try reflexivity.
    apply Nat.eqb_eq in A,B. congruence.
  - unfold tcp_order. congruence.
Qed.
Theorem same_stream id x y :
  quic_order [(id,x);(id,y)] [(id,y);(id,x)] -> x = y.
Proof.
  intro H. specialize (H id). unfold on_stream in H. cbn in H.
  rewrite Nat.eqb_refl in H. injection H as E _. exact E.
Qed.
Definition transport_services (confidential integral authenticated : Prop) tx rx :=
  confidential /\ integral /\ authenticated /\ quic_order tx rx.

Definition h2_charge frame_type payload_len :=
  if frame_type =? 0 then payload_len else 0.
Definition h3_charge (framed : bytes) := length framed.
Theorem charge_includes_header x f tail :
  envelope x = Some (f,tail) ->
  h3_charge x >= 2 + length (payload f) + length tail.
Proof.
  intro H. destruct (envelope_exact _ _ _ H) as (mid & body & A & B & E & _).
  destruct (integer_consumed _ _ _ A) as (a & _ & _ & _ & L).
  destruct (integer_consumed _ _ _ B) as (b & _ & _ & _ & M).
  rewrite E,length_app in M. unfold h3_charge.
  assert (P : forall c, 0 < width c) by (intro c; unfold width; repeat destruct (_ <? _); lia).
  specialize (P a) as X. specialize (P b) as Y. lia.
Qed.
Example non_data_charge :
  h2_charge 1 2 = 0 /\ envelope [x01;x02;x00;x00] = Some (Raw 1 [x00;x00],[]) /\
  h3_charge [x01;x02;x00;x00] = 4.
Proof. repeat split; reflexivity. Qed.

(** Local final transmission and transport retirement are different.
    This comparison is for normal completion in both directions. *)
Definition h2_finished (end_received end_committed : Prop) :=
  end_received /\ end_committed.
Definition quic_finished (end_received end_committed acknowledged : Prop) :=
  h2_finished end_received end_committed /\ acknowledged.
Example awaiting_ack : h2_finished True True /\ ~ quic_finished True True False.
Proof. unfold quic_finished, h2_finished. tauto. Qed.

Inductive adaptation :=
| PayloadOnly | Recompress | NoCorePriority | QuicReset | InitialOnly
| UsePushID | QuicPing | NewCutoff | QuicCredit | Reassemble
| QpackCapacity | UseMaxPushID | QuicConcurrency | NoFrameLimitSetting | SectionLimit.
Definition frame_change h2 :=
  match h2 with
  | 0 => Some PayloadOnly | 1 => Some Recompress | 2 => Some NoCorePriority
  | 3 => Some QuicReset | 4 => Some InitialOnly | 5 => Some UsePushID
  | 6 => Some QuicPing | 7 => Some NewCutoff | 8 => Some QuicCredit
  | 9 => Some Reassemble | _ => None
  end.
Definition settings_change h2 :=
  match h2 with
  | 1 => Some QpackCapacity | 2 => Some UseMaxPushID
  | 3 => Some QuicConcurrency | 4 => Some QuicCredit
  | 5 => Some NoFrameLimitSetting | 6 => Some SectionLimit | _ => None
  end.
Example reset_collision :
  frame_change 3 = Some QuicReset /\ decode (Raw 3 [x01]) = Some (FCancel 1).
Proof. split; reflexivity. Qed.
Example priority_absent :
  frame_change 2 = Some NoCorePriority /\ decode (Raw 2 []) = Some (FProhibited 2).
Proof. split; reflexivity. Qed.
Theorem no_copied_settings id :
  In id [2;3;4;5] -> prohibited_setting id.
Proof. intro H. right. exact H. Qed.
Definition extension_port (registered depends_on_flags flags_in_payload
    embeds_id uses_target_encoding assumes_total_order : Prop) :=
  registered /\ (depends_on_flags -> flags_in_payload) /\
  (embeds_id -> uses_target_encoding) /\ ~ assumes_total_order.
Definition numeric_fit (width : nat) (code : N) := (code < 2 ^ N.of_nat width)%N.
Example larger_spaces :
  numeric_fit 62 256 /\ ~ numeric_fit 8 256 /\
  numeric_fit 62 65536 /\ ~ numeric_fit 16 65536 /\
  numeric_fit 62 4294967296 /\ ~ numeric_fit 32 4294967296.
Proof. vm_compute. intuition discriminate. Qed.

(** §A.4. Logical counterparts of HTTP/2 wire codes 0..13.
    A context supplies a more specific protocol error if one applies.
    The distinction between a refusal and a generic transport abort is
    evidence from processing, not a guess based on an arbitrary reset. *)
Inductive counterpart :=
| Application (reason : application_error)
| Compression (reason : HFQpackTable.fault)
| TransportOnly | NoEquivalent | Unregistered.
Definition wire_image kind :=
  match kind with
  | Application e => Some (wire_code e)
  | Compression e => Some (HFQpackBridge.error_code e)
  | _ => None
  end.
Definition logical (specific : option application_error) compression
    (not_processed : bool) (code : nat) :=
  match code with
  | 0 => Application Normal
  | 1 => Application (match specific with Some e => e | None => General end)
  | 2 => Application Internal
  | 3 | 5 | 12 => TransportOnly
  | 4 => NoEquivalent
  | 6 => Application Layout
  | 7 => if not_processed then Application Rejected else TransportOnly
  | 8 => Application Cancelled
  | 9 => Compression compression
  | 10 => Application TcpFault
  | 11 => Application Excessive
  | 13 => Application Fallback
  | _ => Unregistered
  end.
Definition protocol_detail e :=
  In e [General;StreamType;Critical;UnexpectedFrame;Layout;
        Identifier;Settings;Missing;Malformed;Incomplete].
Definition valid_detail specific :=
  match specific with None => True | Some e => protocol_detail e end.
Definition counterpart_of details compression not_processed code h3 :=
  valid_detail details /\
  wire_image (logical details compression not_processed code) = Some h3.
Lemma lower_wire kind h :
  wire_image kind = Some h -> 256 <= h.
Proof.
  destruct kind as [e|e| | |]; try discriminate; destruct e; cbn; intros H;
  injection H as <-; lia.
Qed.
Theorem disjoint details compression flag n h :
  counterpart_of details compression flag n h -> n < 14 -> 256 <= h /\ n <> h.
Proof.
  intros [_ H] L. apply lower_wire in H. lia.
Qed.
Theorem transport_not_mapped details compression flag n h :
  In n [3;4;5;12] -> ~ counterpart_of details compression flag n h.
Proof. intros [E|[E|[E|[E|[]]]]] [_ H]; subst; discriminate. Qed.
Theorem refusal_needs_evidence details compression flag :
  counterpart_of details compression flag 7 267 -> flag = true.
Proof. destruct flag; [reflexivity|intros [_ H]; discriminate]. Qed.

(** §A.4.1. A gateway may send a suitable HTTP response instead of
    translating a fault. An application-code mapping also needs
    independent evidence that it makes sense on the receiving hop. *)
Inductive extent := Stream | Connection.
Definition promote src dst := src = dst \/ (src = Stream /\ dst = Connection).
Inductive downstream :=
| Status (st : nat) | Mapped (scope : extent) (wire : nat) | LocalHandling.
Definition indication (appropriate : nat -> Prop) (applicable : Prop) (relation : nat -> Prop) src out :=
  match out with
  | Status st => appropriate st
  | Mapped dst wire => applicable /\ promote src dst /\ relation wire
  | LocalHandling => True
  end.
Definition forward details compression flag n :=
  counterpart_of details compression flag n.
Definition reverse details compression flag h3 h2 :=
  counterpart_of details compression flag h2 h3.
Example refusal_options :
  let f := forward None HFQpackTable.DecompressionFailed true 7 in
  let answer := indication (fun s => s = 502) True f Stream in
  answer (Status 502) /\ answer (Mapped Stream 267) /\
  answer (Mapped Connection 267) /\ answer LocalHandling.
Proof. cbn. unfold forward, counterpart_of, valid_detail, promote. intuition. Qed.
Example cancellation_reverse :
  indication (fun _ => False) True
    (reverse None HFQpackTable.DecompressionFailed false 268)
    Stream (Mapped Stream 8).
Proof. repeat split; try left; reflexivity. Qed.

(** §10.11. Compare only observable features, without postulating
    uniqueness of a client's fingerprint. *)
Record observation := Observe {
  settings : settings_list; timing : list nat; behavior : list bool
}.
Definition distinguish a b :=
  settings a <> settings b \/ timing a <> timing b \/ behavior a <> behavior b.
Definition correlated (connection_of : nat -> nat) a b :=
  connection_of a = connection_of b.
Theorem same_trace a : ~ distinguish a a.
Proof. unfold distinguish. tauto. Qed.
Example reuse_observable : correlated (fun _ => 0) 1 2.
Proof. reflexivity. Qed.

(** A refused request is a promise by the intermediary on its own hop.
    A refusal from one upstream attempt does not establish what was done
    locally or on another attempt. *)
Definition proxy_refusal (processed partly : Prop) details compression flag :=
  counterpart_of details compression flag 7
    (message_wire HFH3Lifecycle.RequestRejected) /\
  HFH3Lifecycle.server_code processed partly HFH3Lifecycle.RequestRejected False False.
Theorem refusal_two_hops p part detail compression flag :
  proxy_refusal p part detail compression flag -> flag = true /\ ~ p /\ ~ part.
Proof.
  intros [M S]. split; [exact (refusal_needs_evidence detail compression flag M)|].
  assert (N : ~ p).
  { intro P. exact (HFH3Lifecycle.never_reject_after_processing _ _ _ _ _ S P eq_refl). }
  split; [exact N|]. intros P. exact (N (proj1 S P)).
Qed.
Theorem no_demotion a b relation dst n :
  indication a b relation Connection (Mapped dst n) -> dst = Connection.
Proof. intros [_ [[E|[F _]] _]]; congruence. Qed.
Example detailed_errors :
  counterpart_of (Some UnexpectedFrame) HFQpackTable.DecompressionFailed false 1
    (message_wire HFH3Lifecycle.FrameUnexpected) /\
  counterpart_of (Some Malformed) HFQpackTable.DecompressionFailed false 1
    (message_wire HFH3Lifecycle.MessageError) /\
  counterpart_of (Some Critical) HFQpackTable.DecompressionFailed false 1
    (wire_code Critical).
Proof. unfold counterpart_of, valid_detail, protocol_detail. simpl. intuition. Qed.
