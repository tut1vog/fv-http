(** * Cancellation, rejection and error codes in HTTP/3 (H3-S5)

    Stage H3-S5 of [docs/h3-requirements.md]: RFC 9114 §4.1.1, §7.2.3, §8
    and §8.1.

    Two decision points live here, and they are the kind this
    development has met before -- they decide whether, not what:

    - §8's "An endpoint MAY choose to treat a stream error as a
      connection error": escalating changes how much of the connection
      dies and nothing about the message that was read, and
      [escalation_is_lossy] shows the choice is not recoverable from the
      wire, which is why it belongs in a profile.
    - §4.1.1's "If a stream is cancelled after receiving a complete
      response, the client MAY ignore the cancellation and use the
      response": [use_after_cancel_is_a_choice], and the response it
      keeps is the one it had.

    §8's error-code rule is the other half: "use of an error code in an
    unexpected context or receipt of an unknown error code MUST be
    treated as equivalent to H3_NO_ERROR".  So an error code can never
    make a receiver reject something it would otherwise have taken --
    [unknown_code_is_no_error] with [normalize_cannot_reject]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes H3Frame H3Stream2.
Import ListNotations.

(** ** The error-code space (RFC 9114 §8.1)
    The codes are 0x0100 through 0x0110.  The base is written as a power
    so that no large numeral appears in the source: [nat] is unary here. *)
Definition err_base : nat := Nat.pow 2 8.

Definition err_offset (e : h3err) : nat :=
  match e with
  | H3_NO_ERROR => 0
  | H3_GENERAL_PROTOCOL_ERROR => 1
  | H3_INTERNAL_ERROR => 2
  | H3_STREAM_CREATION_ERROR => 3
  | H3_CLOSED_CRITICAL_STREAM => 4
  | H3_FRAME_UNEXPECTED => 5
  | H3_FRAME_ERROR => 6
  | H3_EXCESSIVE_LOAD => 7
  | H3_ID_ERROR => 8
  | H3_SETTINGS_ERROR => 9
  | H3_MISSING_SETTINGS => 10
  | H3_REQUEST_REJECTED => 11
  | H3_REQUEST_CANCELLED => 12
  | H3_REQUEST_INCOMPLETE => 13
  | H3_MESSAGE_ERROR => 14
  | H3_CONNECT_ERROR => 15
  | H3_VERSION_FALLBACK => 16
  end.

Definition err_code (e : h3err) : nat := err_base + err_offset e.

Definition err_of_offset (n : nat) : option h3err :=
  match n with
  | 0 => Some H3_NO_ERROR
  | 1 => Some H3_GENERAL_PROTOCOL_ERROR
  | 2 => Some H3_INTERNAL_ERROR
  | 3 => Some H3_STREAM_CREATION_ERROR
  | 4 => Some H3_CLOSED_CRITICAL_STREAM
  | 5 => Some H3_FRAME_UNEXPECTED
  | 6 => Some H3_FRAME_ERROR
  | 7 => Some H3_EXCESSIVE_LOAD
  | 8 => Some H3_ID_ERROR
  | 9 => Some H3_SETTINGS_ERROR
  | 10 => Some H3_MISSING_SETTINGS
  | 11 => Some H3_REQUEST_REJECTED
  | 12 => Some H3_REQUEST_CANCELLED
  | 13 => Some H3_REQUEST_INCOMPLETE
  | 14 => Some H3_MESSAGE_ERROR
  | 15 => Some H3_CONNECT_ERROR
  | 16 => Some H3_VERSION_FALLBACK
  | _ => None
  end.

Definition err_of_code (n : nat) : option h3err :=
  if Nat.ltb n err_base then None else err_of_offset (n - err_base).

(** §8: "Because new error codes can be defined without negotiation, use
    of an error code in an unexpected context or receipt of an unknown
    error code MUST be treated as equivalent to H3_NO_ERROR."  §8.1 adds
    the greasing codes, which are unknown by construction. *)
Definition normalize (n : nat) : h3err :=
  match err_of_code n with
  | Some e => e
  | None => H3_NO_ERROR
  end.

Theorem err_code_roundtrip e : err_of_code (err_code e) = Some e.
Proof.
  unfold err_of_code, err_code.
  destruct (Nat.ltb (err_base + err_offset e) err_base) eqn:L.
  - apply Nat.ltb_lt in L. lia.
  - rewrite Nat.add_comm, Nat.add_sub. destruct e; reflexivity.
Qed.

Theorem normalize_known e : normalize (err_code e) = e.
Proof. unfold normalize. rewrite err_code_roundtrip. reflexivity. Qed.

Theorem unknown_code_is_no_error n :
  err_of_code n = None -> normalize n = H3_NO_ERROR.
Proof. intros H. unfold normalize. rewrite H. reflexivity. Qed.

(** A code below the HTTP/3 space -- a QUIC transport code, say -- is
    unknown here, so it too reads as H3_NO_ERROR. *)
Theorem code_below_the_space_is_no_error n :
  Nat.ltb n err_base = true -> normalize n = H3_NO_ERROR.
Proof.
  intros L. apply unknown_code_is_no_error.
  unfold err_of_code. rewrite L. reflexivity.
Qed.

(** The point of the rule: normalizing can never turn acceptance into
    rejection, because the only thing an unrecognized code can become is
    the code that means "nothing went wrong". *)
Theorem normalize_cannot_reject n :
  normalize n = H3_NO_ERROR \/ exists e, err_of_code n = Some e /\ normalize n = e.
Proof.
  unfold normalize. destruct (err_of_code n) as [e|] eqn:E.
  - right. exists e. split; reflexivity.
  - left. reflexivity.
Qed.

(** ** Cancelling a request (RFC 9114 §4.1.1) *)

(** How far the recipient of a request got.  §4.1.1 hangs two MUST NOTs
    on this. *)
Inductive processed := PrNone | PrPartial | PrFull.

(** §4.1.1: "Servers MUST NOT use the H3_REQUEST_REJECTED error code for
    requests that were partially or fully processed." *)
Definition server_abort_ok (pr : processed) (e : h3err) : bool :=
  if Nat.eqb (err_offset e) (err_offset H3_REQUEST_REJECTED) then
    match pr with PrNone => true | _ => false end
  else true.

Theorem rejected_needs_no_processing e :
  server_abort_ok PrPartial e = true -> server_abort_ok PrFull e = true ->
  Nat.eqb (err_offset e) (err_offset H3_REQUEST_REJECTED) = false.
Proof.
  unfold server_abort_ok.
  destruct (Nat.eqb (err_offset e) (err_offset H3_REQUEST_REJECTED));
    [discriminate|intros _ _; reflexivity].
Qed.

Theorem processed_request_cannot_be_rejected pr :
  pr <> PrNone -> server_abort_ok pr H3_REQUEST_REJECTED = false.
Proof.
  intros N. unfold server_abort_ok. cbn [err_offset Nat.eqb].
  destruct pr; [exfalso; apply N; reflexivity|reflexivity|reflexivity].
Qed.

Theorem unprocessed_request_may_be_rejected :
  server_abort_ok PrNone H3_REQUEST_REJECTED = true.
Proof. reflexivity. Qed.

(** §4.1.1: "When a server abandons a response after partial processing,
    it SHOULD abort its response stream with the error code
    H3_REQUEST_CANCELLED" -- which the rule above permits at every state. *)
Theorem cancelled_is_always_permitted pr :
  server_abort_ok pr H3_REQUEST_CANCELLED = true.
Proof. destruct pr; reflexivity. Qed.

(** §4.1.1: "Clients MUST NOT use the H3_REQUEST_REJECTED error code,
    except when a server has requested closure of the request stream with
    this error code." *)
Definition client_abort_ok (server_asked : bool) (e : h3err) : bool :=
  if Nat.eqb (err_offset e) (err_offset H3_REQUEST_REJECTED) then server_asked
  else true.

Theorem client_rejected_needs_the_server_to_ask :
  client_abort_ok false H3_REQUEST_REJECTED = false
  /\ client_abort_ok true H3_REQUEST_REJECTED = true.
Proof. split; reflexivity. Qed.

Theorem client_cancelled_always_ok b :
  client_abort_ok b H3_REQUEST_CANCELLED = true.
Proof. destruct b; reflexivity. Qed.

(** §4.1.1: "Upon receipt of this error code, a server MAY abruptly
    terminate the response using the error code H3_REQUEST_REJECTED if no
    processing was performed." *)
Theorem server_may_reject_after_client_cancel :
  server_abort_ok PrNone H3_REQUEST_REJECTED = true.
Proof. reflexivity. Qed.

(** ** What the client keeps (RFC 9114 §4.1.1)

    "If a stream is cancelled after receiving a complete response, the
    client MAY ignore the cancellation and use the response.  However, if
    a stream is cancelled after receiving a partial response, the
    response SHOULD NOT be used."  The first is a decision point, the
    second is not. *)
Inductive received := RvNone | RvPartial | RvComplete.

Record cprofile := mkCProfile {
  cp_use_complete : bool;   (** §4.1.1's MAY *)
  cp_escalate : bool;       (** §8's MAY *)
}.

Definition p_keep : cprofile := mkCProfile true false.
Definition p_drop : cprofile := mkCProfile false false.

Definition keeps_response (p : cprofile) (rv : received) : bool :=
  match rv with
  | RvComplete => cp_use_complete p
  | _ => false
  end.

Theorem use_after_cancel_is_a_choice :
  keeps_response p_keep RvComplete = true
  /\ keeps_response p_drop RvComplete = false.
Proof. split; reflexivity. Qed.

Theorem partial_response_never_kept p :
  keeps_response p RvPartial = false /\ keeps_response p RvNone = false.
Proof. split; reflexivity. Qed.

(** The choice is about keeping or dropping a response already read, not
    about reading a different one: both readings saw the same bytes. *)
Theorem keeping_is_not_reparsing p1 p2 rv :
  keeps_response p1 rv = true -> keeps_response p2 rv = true -> rv = RvComplete.
Proof.
  destruct rv; cbn [keeps_response]; try discriminate.
  intros _ _. reflexivity.
Qed.

(** ** Escalating a stream error (RFC 9114 §8)

    "An endpoint MAY choose to treat a stream error as a connection
    error."  Whether it does changes the scope of the failure, never the
    message. *)
Inductive scope := ScStream | ScConnection.

Definition error_scope (p : cprofile) (base : scope) : scope :=
  match base with
  | ScConnection => ScConnection
  | ScStream => if cp_escalate p then ScConnection else ScStream
  end.

Theorem escalation_only_widens p base :
  base = ScConnection -> error_scope p base = ScConnection.
Proof. intros ->. reflexivity. Qed.

Theorem connection_errors_cannot_be_narrowed p :
  error_scope p ScConnection = ScConnection.
Proof. reflexivity. Qed.

Theorem escalation_is_a_choice :
  error_scope (mkCProfile true true) ScStream = ScConnection
  /\ error_scope (mkCProfile true false) ScStream = ScStream.
Proof. split; reflexivity. Qed.

(** Escalation loses information: an endpoint that escalates makes a
    stream error and a connection error indistinguishable by their
    scope, so an observer cannot tell which the implementation meant.
    That is why the choice has to be recorded in a profile -- it is not
    recoverable from the wire. *)
Theorem escalation_is_lossy :
  error_scope (mkCProfile true true) ScStream
  = error_scope (mkCProfile true true) ScConnection.
Proof. reflexivity. Qed.

(** Without escalation the two are distinguishable, which is what makes
    the previous statement a real loss rather than a definitional one. *)
Theorem without_escalation_the_scope_is_informative :
  error_scope (mkCProfile true false) ScStream
  <> error_scope (mkCProfile true false) ScConnection.
Proof. discriminate. Qed.

(** The scope an endpoint chooses cannot change the frames that were read
    off the stream: [H3Frame.h3_scan] takes no profile at all, so the
    independence is by construction and needs no theorem.  What does
    need stating is the two facts above -- escalation is a real choice,
    and it is not recoverable from the wire. *)

(** ** CANCEL_PUSH (RFC 9114 §7.2.3) *)

(** The connection's push-ID state: the greatest push ID the peer is
    allowed to use (from MAX_PUSH_ID, §7.2.7) and the IDs a PUSH_PROMISE
    has mentioned. *)
Record pstate := mkPState {
  pz_max : option nat;        (** None: no MAX_PUSH_ID has been sent yet *)
  pz_promised : list nat;
}.

Definition pz0 : pstate := mkPState None [].

Definition push_id_allowed (st : pstate) (pid : nat) : bool :=
  match pz_max st with
  | None => false              (** nothing is allowed before MAX_PUSH_ID *)
  | Some m => Nat.leb pid m
  end.

(** §7.2.3: a CANCEL_PUSH for a push ID above what the connection allows
    is H3_ID_ERROR, and at a server a CANCEL_PUSH for an ID no
    PUSH_PROMISE has mentioned is H3_ID_ERROR too. *)
Definition cancel_push_verdict (r : h3role) (sk : skind) (st : pstate)
                               (pid : nat) : option h3err :=
  match sk with
  | SkControl =>
      if negb (push_id_allowed st pid) then Some H3_ID_ERROR
      else match r with
           | H3Server =>
               if mem_nat pid (pz_promised st) then None else Some H3_ID_ERROR
           | H3Client => None
           end
  | _ => Some H3_FRAME_UNEXPECTED
  end.

Theorem cancel_push_off_control_is_frame_unexpected r st pid :
  cancel_push_verdict r SkRequest st pid = Some H3_FRAME_UNEXPECTED
  /\ cancel_push_verdict r SkPush st pid = Some H3_FRAME_UNEXPECTED.
Proof. split; reflexivity. Qed.

Theorem cancel_push_above_the_limit_is_id_error r st pid :
  push_id_allowed st pid = false ->
  cancel_push_verdict r SkControl st pid = Some H3_ID_ERROR.
Proof.
  intros A. unfold cancel_push_verdict. rewrite A. reflexivity.
Qed.

Theorem cancel_push_before_max_push_id_is_id_error r pid :
  cancel_push_verdict r SkControl pz0 pid = Some H3_ID_ERROR.
Proof. apply cancel_push_above_the_limit_is_id_error. reflexivity. Qed.

Theorem server_needs_a_promise_first st pid :
  push_id_allowed st pid = true -> mem_nat pid (pz_promised st) = false ->
  cancel_push_verdict H3Server SkControl st pid = Some H3_ID_ERROR.
Proof.
  intros A M. unfold cancel_push_verdict. rewrite A. cbn [negb].
  rewrite M. reflexivity.
Qed.

(** A client may cancel a push it has only been promised, without having
    seen a push stream: §7.2.3 puts the "already promised" requirement on
    servers alone, because a client's CANCEL_PUSH is how it declines. *)
Theorem client_may_cancel_any_allowed_push st pid :
  push_id_allowed st pid = true ->
  cancel_push_verdict H3Client SkControl st pid = None.
Proof. intros A. unfold cancel_push_verdict. rewrite A. reflexivity. Qed.

Theorem server_accepts_cancel_for_a_promised_push st pid :
  push_id_allowed st pid = true -> mem_nat pid (pz_promised st) = true ->
  cancel_push_verdict H3Server SkControl st pid = None.
Proof.
  intros A M. unfold cancel_push_verdict. rewrite A. cbn [negb].
  rewrite M. reflexivity.
Qed.

(** Either endpoint may cancel: §4.1.1's "the request MAY be cancelled by
    either endpoint", and §7.2.3 lets both send CANCEL_PUSH. *)
Theorem either_endpoint_may_cancel st pid :
  push_id_allowed st pid = true -> mem_nat pid (pz_promised st) = true ->
  cancel_push_verdict H3Client SkControl st pid = None
  /\ cancel_push_verdict H3Server SkControl st pid = None.
Proof.
  intros A M. split.
  - apply client_may_cancel_any_allowed_push. exact A.
  - apply server_accepts_cancel_for_a_promised_push; assumption.
Qed.

(** ** Worked codes and cancellations *)

Example no_error_code : err_code H3_NO_ERROR = Nat.pow 2 8.
Proof. vm_compute. reflexivity. Qed.

Example message_error_code : err_code H3_MESSAGE_ERROR = Nat.pow 2 8 + 14.
Proof. vm_compute. reflexivity. Qed.

Example version_fallback_is_the_last : err_of_code (Nat.pow 2 8 + 17) = None.
Proof. vm_compute. reflexivity. Qed.

Example unknown_code_reads_as_no_error :
  normalize (Nat.pow 2 8 + 17) = H3_NO_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** A greasing error code, 0x1f * 1 + 0x21 = 0x40: below the HTTP/3
    space, so H3_NO_ERROR. *)
Example grease_error_code_reads_as_no_error : normalize 64 = H3_NO_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example quic_code_reads_as_no_error : normalize 0 = H3_NO_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example request_rejected_after_partial_work :
  server_abort_ok PrPartial H3_REQUEST_REJECTED = false.
Proof. vm_compute. reflexivity. Qed.

Example request_cancelled_after_partial_work :
  server_abort_ok PrPartial H3_REQUEST_CANCELLED = true.
Proof. vm_compute. reflexivity. Qed.

Example client_may_not_reject_unprompted :
  client_abort_ok false H3_REQUEST_REJECTED = false.
Proof. vm_compute. reflexivity. Qed.

Example cancel_push_on_request_stream :
  cancel_push_verdict H3Server SkRequest (mkPState (Some 8) [0]) 0
  = Some H3_FRAME_UNEXPECTED.
Proof. vm_compute. reflexivity. Qed.

Example cancel_push_too_large :
  cancel_push_verdict H3Server SkControl (mkPState (Some 8) [0]) 9
  = Some H3_ID_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example cancel_push_unpromised_at_server :
  cancel_push_verdict H3Server SkControl (mkPState (Some 8) [0]) 3
  = Some H3_ID_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example cancel_push_unpromised_at_client :
  cancel_push_verdict H3Client SkControl (mkPState (Some 8) [0]) 3 = None.
Proof. vm_compute. reflexivity. Qed.

Example cancel_push_promised_at_server :
  cancel_push_verdict H3Server SkControl (mkPState (Some 8) [3; 0]) 3 = None.
Proof. vm_compute. reflexivity. Qed.
