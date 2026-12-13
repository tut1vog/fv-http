(** * An RFC 9113 defect, and its correction: DATA on an idle stream

    RFC 9113 gives two MUSTs for a DATA frame that arrives on a stream in
    the "idle" state, and they cannot both be met:

    - §5.1, "idle": "Receiving any frame other than HEADERS or PRIORITY
      on a stream in this state MUST be treated as a connection error
      (Section 5.4.1) of type PROTOCOL_ERROR";
    - §6.1, DATA: "If a DATA frame is received whose stream is not in the
      'open' or 'half-closed (local)' state, the recipient MUST respond
      with a stream error (Section 5.4.2) of type STREAM_CLOSED".

    Idle is neither open nor half-closed (local), so both apply.  The
    same holds, word for word, for "reserved (local)" and "reserved
    (remote)", whose §5.1 paragraphs also make a DATA frame a connection
    error of type PROTOCOL_ERROR.  [H2State.idle_data_follows_5_1] already
    chose §5.1; this file says why that choice is a *correction* rather
    than an approximation, proves that no recipient can satisfy the
    literal text, and states the corrected rule the model satisfies.

    ** How the defect arose

    The working group's archive records it.  In draft-ietf-httpbis-http2
    of late 2013, §6.1 said the opposite of what it says now: DATA on a
    stream that is not open or half-closed (local) was a *connection*
    error of type PROTOCOL_ERROR.  On 29 November 2013 Alan Shreve
    reported that this contradicted §5.1's half-closed (remote) and
    closed paragraphs, which call for a *stream* error of type
    STREAM_CLOSED [1].  The editor, Martin Thomson, agreed that §6.1 was
    the part that was wrong and changed it "to match the rest of the
    document" [2] -- giving it the STREAM_CLOSED stream error it has
    today.  Within the hour Jeff Pinner replied that "the reason it's not
    stream closed in section 6.1 is the stream may be in the idle state
    when you receive the DATA frame" [3], and the editor answered that he
    was "OK with STREAM_CLOSED there too", that treating it as a
    connection error "is probably best", and that an implementation may
    upgrade any stream error to a connection error [4].  The text was not
    changed again, so the fix for half-closed (remote) and closed moved
    the conflict to idle and the reserved states, and RFC 7540 and then
    RFC 9113 published it.  The RFC 9113 errata list has no entry for it.

    [1] https://lists.w3.org/Archives/Public/ietf-http-wg/2013OctDec/1479.html
    [2] https://lists.w3.org/Archives/Public/ietf-http-wg/2013OctDec/1482.html
    [3] https://lists.w3.org/Archives/Public/ietf-http-wg/2013OctDec/1483.html
    [4] https://lists.w3.org/Archives/Public/ietf-http-wg/2013OctDec/1484.html

    ** The correction

    The intent of the 2013 change was to align §6.1 with §5.1's states
    in which a stream has finished receiving: half-closed (remote) and
    closed.  Read that way, §6.1 is about those states, and §5.1 governs
    the states a stream occupies before it opens.  The corrected rule:

    - idle, reserved (local), reserved (remote): connection error
      PROTOCOL_ERROR (§5.1);
    - half-closed (remote): stream error STREAM_CLOSED (§5.1 and §6.1
      agree);
    - closed: STREAM_CLOSED, or discarded within §5.1's window for frames
      already in flight ([H2State.sp_closed_strict]).

    §5.4.1's "an endpoint MAY choose to treat a stream error as a
    connection error" does not rescue the literal text: escalation keeps
    the error code, so it turns §6.1's answer into a connection error of
    type STREAM_CLOSED, which is still not §5.1's PROTOCOL_ERROR.  The two
    sections disagree on the code as well as on the scope. *)

From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes H2Wire H2Frame H2State.
Import ListNotations.

(** The states before a stream opens, where §5.1 makes DATA a connection
    error, and which §6.1's "not open or half-closed (local)" also
    covers. *)
Definition pre_open (st : sstate) : bool :=
  match st with
  | StIdle | StResLocal | StResRemote => true
  | _ => false
  end.

(** What each section demands of a receive function, stated as a
    property of an arbitrary one, so that the contradiction is about the
    RFC and not about this model. *)
Definition obeys_5_1_pre_open (step : sstate -> frame -> step_result) : Prop :=
  forall st f, pre_open st = true -> f_type f = FT_DATA ->
  step st f = StepConn PROTOCOL_ERROR.

Definition obeys_6_1_literal (step : sstate -> frame -> step_result) : Prop :=
  forall st f, st <> StOpen -> st <> StHCLocal -> f_type f = FT_DATA ->
  step st f = StepStream STREAM_CLOSED.

(** No receive function satisfies both.  One DATA frame on one idle
    stream is enough. *)
Theorem literal_6_1_contradicts_5_1 :
  ~ exists step, obeys_5_1_pre_open step /\ obeys_6_1_literal step.
Proof.
  intros [step [H5 H6]].
  pose (f := mkFrame FT_DATA 0 1 []).
  assert (A := H5 StIdle f eq_refl eq_refl).
  assert (B : step StIdle f = StepStream STREAM_CLOSED)
    by (apply H6; [discriminate|discriminate|reflexivity]).
  rewrite A in B. discriminate B.
Qed.

(** §5.4.1's escalation keeps the code, so it cannot reconcile the two:
    an escalated §6.1 answer is a connection error of type STREAM_CLOSED. *)
Theorem escalation_does_not_reconcile_them sid c :
  apply_escalation p_strict sid STREAM_CLOSED c = CStepConn STREAM_CLOSED
  /\ STREAM_CLOSED <> PROTOCOL_ERROR.
Proof. split; [reflexivity|discriminate]. Qed.

(** ** The corrected rule, and the model's conformance to it *)

Definition obeys_6_1_corrected (step : sstate -> frame -> step_result) : Prop :=
  forall f, f_type f = FT_DATA ->
  step StHCRemote f = StepStream STREAM_CLOSED
  /\ (step StClosed f = StepConn STREAM_CLOSED \/ step StClosed f = StepTo StClosed).

Theorem recv_step_obeys_5_1_pre_open p r :
  obeys_5_1_pre_open (recv_step p r).
Proof.
  intros st f Hpre Ht. unfold recv_step. rewrite Ht.
  destruct st; try discriminate Hpre; reflexivity.
Qed.

Theorem recv_step_obeys_6_1_corrected p r :
  obeys_6_1_corrected (recv_step p r).
Proof.
  intros f Ht. unfold recv_step. rewrite Ht. cbn. split; [reflexivity|].
  destruct (sp_closed_strict p); [left|right]; reflexivity.
Qed.

(** So the correction is consistent: unlike the literal text, it and §5.1
    are satisfied together, by the model's receive function under every
    profile. *)
Theorem the_correction_is_consistent :
  exists step, obeys_5_1_pre_open step /\ obeys_6_1_corrected step.
Proof.
  exists (recv_step p_strict RServer). split;
    [apply recv_step_obeys_5_1_pre_open|apply recv_step_obeys_6_1_corrected].
Qed.

(** Under the strict profile the corrected rule is §6.1's STREAM_CLOSED in
    every state after the stream finishes receiving; the only difference
    from the literal text is the pre-open states. *)
Theorem strict_closed_uses_stream_closed r f :
  f_type f = FT_DATA -> recv_step p_strict r StClosed f = StepConn STREAM_CLOSED.
Proof. intros Ht. unfold recv_step. rewrite Ht. reflexivity. Qed.

Example idle_data : recv_step p_lenient RServer StIdle (mkFrame FT_DATA 0 1 [])
  = StepConn PROTOCOL_ERROR.
Proof. reflexivity. Qed.

Example reserved_data : recv_step p_lenient RClient StResRemote (mkFrame FT_DATA 0 2 [])
  = StepConn PROTOCOL_ERROR.
Proof. reflexivity. Qed.

Example half_closed_remote_data :
  recv_step p_lenient RServer StHCRemote (mkFrame FT_DATA 0 1 [])
  = StepStream STREAM_CLOSED.
Proof. reflexivity. Qed.
