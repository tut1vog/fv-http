(** RFC 9114 §§8–11. Core application error codes and extensibility.
    Engineering contracts are separated from registration obligations. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes HFH3ControlWire HFH3ControlSettings HFH3Control.
From FvHttp Require HFH3Lifecycle HFH3Fields.
Import ListNotations.

Inductive application_error :=
| Normal | General | Internal | StreamType | Critical | UnexpectedFrame
| Layout | Excessive | Identifier | Settings | Missing | Rejected
| Cancelled | Incomplete | Malformed | TcpFault | Fallback.

Definition wire_code e :=
  match e with
  | Normal => 256 | General => 257 | Internal => 258 | StreamType => 259
  | Critical => 260 | UnexpectedFrame => 261 | Layout => 262 | Excessive => 263
  | Identifier => 264 | Settings => 265 | Missing => 266 | Rejected => 267
  | Cancelled => 268 | Incomplete => 269 | Malformed => 270
  | TcpFault => 271 | Fallback => 272
  end.
Definition control_reason c :=
  match c with
  | StreamCreation => StreamType | ClosedCritical => Critical
  | Unexpected => UnexpectedFrame | BadFrame => Layout | BadID => Identifier
  | BadSettings => Settings | MissingSettings => Missing
  | GeneralProtocol => General
  end.
Definition message_wire e :=
  match e with
  | HFH3Lifecycle.NoError => wire_code Normal
  | HFH3Lifecycle.FrameUnexpected => wire_code UnexpectedFrame
  | HFH3Lifecycle.MessageError => wire_code Malformed
  | HFH3Lifecycle.RequestIncomplete => wire_code Incomplete
  | HFH3Lifecycle.RequestRejected => wire_code Rejected
  | HFH3Lifecycle.RequestCancelled => wire_code Cancelled
  | HFH3Lifecycle.ConnectError => wire_code TcpFault
  | HFH3Lifecycle.Other n => n
  end.
Theorem consistent_frame_error :
  wire_code (control_reason Unexpected) = message_wire HFH3Lifecycle.FrameUnexpected.
Proof. reflexivity. Qed.

(** A finite, nonempty list denotes the possible outcomes of a
    positive-support choice, not a required probability distribution. *)
Definition normal_choices choices (why : Prop) :=
  choices <> [] /\
  Forall (fun n => n = wire_code Normal \/ reserved_code n) choices /\
  ((exists n, In n choices /\ reserved_code n) \/ why).

Example with_grease : normal_choices [256;33] False.
Proof.
  split; [discriminate|]. split.
  - constructor; [left; reflexivity|]. constructor; [right; exists 0; reflexivity|constructor].
  - left. exists 33. split; [right;left;reflexivity|exists 0; reflexivity].
Qed.

Inductive extensible := FrameType | Setting | ErrorCode | StreamTypeId.
Inductive ignored_effect :=
| NoStateChange | AbortRead | Discard | TreatAsNormal | MissingFirstSettings.
Definition ignore_unknown_value kind (first : bool) action :=
  match kind with
  | FrameType => if first then action = MissingFirstSettings else action = NoStateChange
  | Setting => action = NoStateChange
  | ErrorCode => action = TreatAsNormal
  | StreamTypeId => action = AbortRead \/ action = Discard
  end.
Definition use_extension (changes_semantics negotiated : Prop) :=
  changes_semantics -> negotiated.
Definition negotiated_by_settings (local peer : option bool) :=
  local = Some true /\ peer = Some true.
Theorem default_off local :
  ~ negotiated_by_settings local None /\ ~ negotiated_by_settings None local.
Proof. unfold negotiated_by_settings. intuition discriminate. Qed.
Theorem no_unilateral_change local :
  ~ use_extension True (negotiated_by_settings local None).
Proof. intros H. exact (proj1 (default_off local) (H I)). Qed.
Theorem unknown_not_settings :
  ignore_unknown_value FrameType true MissingFirstSettings /\
  ~ ignore_unknown_value FrameType true NoStateChange.
Proof. cbn [ignore_unknown_value]. intuition discriminate. Qed.

Section Tenants.
Context {Tenant Resource : Type}.
Definition push_authority (has_authority pushed : Tenant -> Resource -> Prop) :=
  forall t r, pushed t r -> has_authority t r.
Theorem no_cross_tenant has_authority pushed t r :
  push_authority has_authority pushed -> ~ has_authority t r -> ~ pushed t r.
Proof. intros A N P. exact (N (A _ _ P)). Qed.
End Tenants.

Inductive usage := ConcurrentPush | UnsupportedElements | FieldCompression.
Definition monitor (tracked limited : usage -> Prop) (why : usage -> Prop) :=
  forall f, (tracked f /\ limited f) \/ why f.
Definition push_budget (allows_push finite why : Prop) :=
  allows_push -> finite \/ why.
Inductive load_action := ContinueProcessing | EndConnection (code : application_error).
Definition on_suspicion action :=
  action = ContinueProcessing \/ action = EndConnection Excessive.
Theorem load_options :
  on_suspicion ContinueProcessing /\ on_suspicion (EndConnection Excessive).
Proof. unfold on_suspicion. auto. Qed.

Definition field_override limit fs why := HFH3Fields.peer_advice limit fs why.
Theorem advisory_only n fs :
  HFH3Fields.section_size fs > n -> field_override (Some n) fs True.
Proof. intros _ _. exact I. Qed.

(** Sources label bytes of content, not a compression algorithm. *)
Section Compression.
Context {Source ContextId : Type}.
Definition compression (secure compressed : Prop)
    (contributes reliable secret untrusted : Source -> Prop)
    (uses : Source -> ContextId -> Prop) :=
  compressed ->
  (forall s, contributes s -> reliable s) /\
  (secure ->
     forall s t ctx, contributes s -> contributes t -> secret s -> untrusted t ->
       uses s ctx -> ~ uses t ctx).
Theorem unreliable_blocks secure contributes reliable secret untrusted uses s :
  contributes s -> ~ reliable s ->
  ~ compression secure True contributes reliable secret untrusted uses.
Proof. intros C N H. exact (N (proj1 (H I) s C)). Qed.
Theorem separate_sources contributes reliable secret untrusted uses s t ctx :
  compression True True contributes reliable secret untrusted uses ->
  contributes s -> contributes t -> secret s -> untrusted t -> uses s ctx -> ~ uses t ctx.
Proof. intros H. exact (proj2 (H I) I s t ctx). Qed.
End Compression.

(** HTTP/3 padding choices; EID 7702 corrects the HTTP/2 comparison.
    No distinct HTTP/3 PADDING frame is introduced. *)
Inductive padding := QuicPadding | ReservedFrame (n : nat) | ReservedStream (n : nat).
Definition padding_code p :=
  match p with
  | QuicPadding => None
  | ReservedFrame n | ReservedStream n => Some (reserved_type n)
  end.
Theorem padding_ignored n pl :
  decode (Raw (reserved_type n) pl) = Some (FUnknown (reserved_type n) pl).
Proof. apply reserved_frame. Qed.

Definition client_address (relevant retrieved accepts_change : Prop) :=
  relevant -> retrieved \/ accepts_change.

(** IANA registrations, RFC 9114 §11.2. The status of an individual
    request is separate from the obligations of an expert reviewer. *)
Inductive authorization := StandardsAction | IESGApproval | SpecificationRequired.
Inductive initiator := ClientOnly | ServerOnly | Both.
Record entry := Entry {
  point : N; public_spec : Prop; last_updated : Prop;
  contact : Prop; controller : Prop; permanent : Prop;
  label : option bytes; description : Prop;
  frame_layout : Prop; conditional_fields : Prop;
  semantics : Prop; default_documented : Prop;
  sender : option initiator
}.
Definition procedure code policy :=
  ((code < 64)%N -> policy = StandardsAction \/ policy = IESGApproval) /\
  ((64 <= code)%N -> policy = SpecificationRequired).
Definition reserved_point code :=
  exists n : N, code = (31 * n + 33)%N.
Definition listed (assigned in_list : N -> Prop) :=
  forall n, reserved_point n -> ~ assigned n /\ ~ in_list n.
Definition mandatory_registration kind e :=
  match kind with
  | FrameType => label e <> None /\ frame_layout e /\ semantics e /\ conditional_fields e
  | Setting => default_documented e
  | ErrorCode => label e <> None /\ description e
  | StreamTypeId => label e <> None /\ sender e <> None /\ frame_layout e /\ semantics e
  end.
Definition registration kind e policy :=
  (point e < 2 ^ 62)%N /\ ~ reserved_point (point e) /\
  last_updated e /\ contact e /\ controller e /\
  (permanent e -> public_spec e /\ procedure (point e) policy /\ mandatory_registration kind e).
Definition avoid_overlap (unrelated effort why : Prop) :=
  unrelated -> effort \/ why.
Definition default_restrictive (restrictive why : Prop) := restrictive \/ why.
Inductive review := FurtherReview | RejectForConflict.
Definition collision kind (used_by_h2 unrelated : Prop) decision :=
  decision = RejectForConflict ->
  used_by_h2 /\
  match kind with FrameType | Setting => unrelated | ErrorCode => True | StreamTypeId => False end.
Theorem conflict_optional :
  collision FrameType True True FurtherReview /\
  collision FrameType True True RejectForConflict /\
  collision Setting True True RejectForConflict /\
  collision ErrorCode True False RejectForConflict.
Proof. unfold collision. intuition. Qed.
Theorem reserved_unavailable assigned in_list n :
  listed assigned in_list ->
  ~ assigned (31*n+33)%N /\ ~ in_list (31*n+33)%N.
Proof. intros H. apply H. exists n. reflexivity. Qed.
Theorem registration_fields kind e policy :
  registration kind e policy -> permanent e -> mandatory_registration kind e.
Proof. intros [_ [_ [_ [_ [_ P]]]]] T. exact (proj2 (proj2 (P T))). Qed.

(** §10.5.2. A CONNECT proxy can reserve capacity for recently closed
    TCP connections. The reserve and policy are local, not a wire limit. *)
Definition connect_grant (budget live reserve new_requests : nat) :=
  live + reserve + new_requests <= budget.
Example delay_or_grant :
  connect_grant 1 0 1 0 /\ ~ connect_grant 1 0 1 1 /\ connect_grant 1 0 0 1.
Proof. unfold connect_grant. lia. Qed.
