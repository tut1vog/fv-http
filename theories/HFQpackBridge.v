(** Bridge QPACK state to negotiated HTTP/3 settings and ordered field
    events. A blocked prefix is retained with its original decoded RIC.
    No compressed block is interpreted again using a newer wrap period. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFQpackTable HFQpackSection HFQpackState
  HFQpackWire HFQpackDecode HFH3ControlWire HFH3ControlSettings HFHpackWire.
From FvHttp Require HFH3Frames HFH3Lifecycle.
Import ListNotations.

Definition setting (view : parameters) i :=
  match view i with Some n => n | None => 0 end.
Definition from_peer view := fresh (setting view 1) (setting view 7).
Definition from_local view := init_decoder (setting view 1) (setting view 7).

Theorem no_settings :
  from_peer default_value = fresh 0 0 /\ from_local default_value = init_decoder 0 0.
Proof. split; reflexivity. Qed.

Definition error_code e :=
  match e with
  | DecompressionFailed => 512
  | EncoderStreamError => 513
  | DecoderStreamError => 514
  end.

Definition receive_block p d id bytes_ s d' :=
  parse_section p (resident_table d) id bytes_ = Some s /\
  decoder_step d (Begin s) d'.
Definition deliver_fields d s fs f d' event :=
  decoder_step d (Deliver s fs f) d' /\
  event = HFH3Frames.Headers fs.

Theorem receipt_stream p d id x s d' :
  receive_block p d id x s d' -> stream s = id.
Proof.
  intros [P _]. unfold parse_section in P.
  destruct (number p 8 x) as [[n [|b xs]]|]; try discriminate.
  destruct (reconstruct _ _ _); [|discriminate].
  destruct (number p 7 (b :: xs)) as [[delta rest]|]; [|discriminate].
  destruct (section_base _ _ _); [|discriminate].
  destruct (read_lines p _ _); [|discriminate].
  injection P as <-. reflexivity.
Qed.

Theorem references_processed d s fs f d' event :
  deliver_fields d s fs f d' event ->
  HFH3Lifecycle.ready (fun i => i < actual d) (refs s).
Proof.
  intros [S _]. inversion S; subst. match goal with
  | H : decode_section _ _ _ = Decoded _ |- _ =>
    destruct (decode_valid _ _ _ _ H) as [L [U _]]
  end.
  unfold HFH3Lifecycle.ready. rewrite Forall_forall. intros i I0.
  unfold actual. unfold needed in L. apply Nat.le_trans with (p:=inserted (resident_table d)) in L; [|exact U].
  rewrite minimum_spec in L. exact (L _ I0).
Qed.

Theorem dynamic_ack d s fs f d' event i :
  deliver_fields d s fs f d' event -> In i (refs s) ->
  f = Some (Ack (stream s)).
Proof.
  intros [S _] I0. apply (report_nonzero _ _ _ _ _ S).
  inversion S; subst. match goal with
  | H : decode_section _ _ _ = Decoded _ |- _ =>
    destruct (decode_valid _ _ _ _ H) as [L _]
  end.
  unfold needed in L. rewrite minimum_spec in L. specialize (L i I0). lia.
Qed.

Definition encoded_instruction p wire rest e e' :=
  exists cmd, read_instruction p wire = Some (cmd,rest) /\ update e cmd e'.
Definition received_instruction p wire rest d d' :=
  exists cmd, read_instruction p wire = Some (cmd,rest) /\ decoder_step d (Instruction cmd) d'.
Definition received_feedback p wire rest e e' :=
  exists f, read_feedback p wire = Some (f,rest) /\ respond e f = Some e'.

Theorem same_instruction p wire rest e e' d d' :
  encoded_instruction p wire rest e e' ->
  received_instruction p wire rest d d' ->
  dynamic e = resident_table d ->
  dynamic e' = resident_table d'.
Proof.
  intros [cmd [X [_ [t [A [_ ->]]]]]] [cmd' [Y S]] E.
  rewrite X in Y. injection Y as <-. rewrite E in A.
  inversion S; subst. cbn [resident_table dynamic]. congruence.
Qed.

Theorem feedback_consumed p wire rest e e' :
  received_feedback p wire rest e e' -> decoder_input p e wire = Some (e',rest).
Proof.
  intros [f [R A]]. unfold decoder_input. rewrite R,A. reflexivity.
Qed.

Definition supporting_range p :=
  integer_range p /\
  match byte_limit p with None => True | Some n => 10 <= n end.

Theorem mark_survives l out :
  never_index l = true -> protect l (QPACK out) ->
  (exists r v, out = Named true r v) \/ (exists f, out = Literal true f).
Proof.
  intros H P. specialize (P H). destruct out as [r|[|] r v|[|] f];
    try discriminate; eauto.
Qed.
