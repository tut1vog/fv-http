(** RFC 9113 §§3.1, 6.4, 6.8, 7, 11. The same error vocabulary
    is used on streams and connections. The scope in a particular
    situation is determined by the applicable frame or stream rule. *)
From Stdlib Require Import List Bool ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH2Control HFH2StateErrors HFH2EnvelopeSignals.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope Z_scope.

Definition number (k : known) :=
  match k with
  | NoError => 0 | Protocol => 1 | Internal => 2 | FlowControl => 3
  | Timeout => 4 | StreamClosed => 5 | FrameSize => 6 | RefusedStream => 7
  | Cancel => 8 | Compression => 9 | Connect => 10 | EnhanceCalm => 11
  | InadequateSecurity => 12 | RequireH1 => 13
  end.
Theorem roundtrip k : registry (number k) = Some k.
Proof. destruct k; reflexivity. Qed.
Theorem error_distinct a b : number a = number b -> a = b.
Proof. intros H. pose proof (roundtrip a). pose proof (roundtrip b). congruence. Qed.
Theorem width k : 0 <= number k < 2 ^ 32.
Proof. destruct k; cbv; intuition congruence. Qed.

Definition control_error (e : HFH2Control.error) :=
  match e with
  | HFH2Control.Protocol => Protocol
  | HFH2Control.FrameSize => FrameSize
  | HFH2Control.FlowControl => FlowControl
  | HFH2Control.SettingsTimeout => Timeout
  | HFH2Control.Compression => Compression
  end.
Definition fault_number (c : code) :=
  match c with
  | ProtocolError => number Protocol
  | HFH2StateErrors.StreamClosed => number StreamClosed
  | Refused => number RefusedStream
  | FlowError => number FlowControl
  | FrameSizeError => number FrameSize
  | InternalError => number Internal
  | HFH2StateErrors.NoError => number NoError
  | OtherCode n => Z.of_nat n
  end.
Definition wire_reason (pl : bytes) :=
  match pl with [a;b;c;d] => Some (u32 a b c d) | _ => None end.
Definition ReasonRead (n : Z) (supported : known -> bool) (result : option known) :=
  match registry n with
  | None => result = None \/ result = Some Internal
  | Some k => if supported k then result = Some k
              else result = None \/ result = Some Internal
  end.
Theorem unsupported_read n k supported result :
  registry n = Some k -> supported k = false ->
  ReasonRead n supported result -> result = None \/ result = Some Internal.
Proof. unfold ReasonRead. intros -> ->. auto. Qed.
Example reset_refused : wire_reason [x00;x00;x00;x07] = Some (fault_number Refused).
Proof. reflexivity. Qed.
Example compression_failure :
  number (control_error HFH2Control.Compression) = 9.
Proof. reflexivity. Qed.

(** Meanings, distinct from the choice of report made under §5.4. *)
Inductive observation :=
| Normal | UnspecifiedProtocolViolation | UnexpectedInternalFailure
| PeerFlowViolation | MissingTimelySettingsAck | FrameAfterHalfClose
| BadFrameSize | BeforeApplicationProcessing | StreamUnneeded
| LostFieldContext | TunnelResetOrAbnormalClose | PossibleExcessLoad
| TransportRequirementsUnmet | NeedHttp11.
Definition indicates k :=
  match k with
  | NoError => Normal | Protocol => UnspecifiedProtocolViolation
  | Internal => UnexpectedInternalFailure | FlowControl => PeerFlowViolation
  | Timeout => MissingTimelySettingsAck | StreamClosed => FrameAfterHalfClose
  | FrameSize => BadFrameSize | RefusedStream => BeforeApplicationProcessing
  | Cancel => StreamUnneeded | Compression => LostFieldContext
  | Connect => TunnelResetOrAbnormalClose | EnhanceCalm => PossibleExcessLoad
  | InadequateSecurity => TransportRequirementsUnmet | RequireH1 => NeedHttp11
  end.
Lemma refused_only k : indicates k = BeforeApplicationProcessing -> number k = 7.
Proof. destruct k; discriminate || reflexivity || auto. Qed.
Lemma cancel_not_refusal : indicates Cancel <> BeforeApplicationProcessing.
Proof. discriminate. Qed.

Inductive namespace := FieldRegistry | UpgradeRegistry | AlpnRegistry.
Inductive registration := Obsoleted | Current.
Definition entry (db : namespace) (name : bytes) :=
  match db with
  | FieldRegistry => if bytes_eqb (lower name) (B "http2-settings") then Some Obsoleted else None
  | UpgradeRegistry => if bytes_eqb name (B "h2c") then Some Obsoleted else None
  | AlpnRegistry => if bytes_eqb name (B "h2") then Some Current else None
  end.
Example removed_upgrade :
  entry FieldRegistry (B "HTTP2-Settings") = Some Obsoleted /\
  entry UpgradeRegistry (B "h2c") = Some Obsoleted /\
  entry AlpnRegistry [x68;x32] = Some Current.
Proof. repeat split; reflexivity. Qed.
Lemma not_offered offers result :
  negotiated (TLS offers result) -> ~ In (B "h2c") offers.
Proof. intros [_ [N _]]. exact N. Qed.
