(** * DATA on an idle stream: two MUSTs that agree only through §5.4

    RFC 9113 gives two MUSTs for a DATA frame that arrives on a stream in
    the "idle" state:

    - §5.1, "idle": "Receiving any frame other than HEADERS or PRIORITY
      on a stream in this state MUST be treated as a connection error
      (Section 5.4.1) of type PROTOCOL_ERROR";
    - §6.1, DATA: "If a DATA frame is received whose stream is not in the
      'open' or 'half-closed (local)' state, the recipient MUST respond
      with a stream error (Section 5.4.2) of type STREAM_CLOSED".

    Idle is neither open nor half-closed (local), so both apply.  The
    same holds, word for word, for "reserved (local)" and "reserved
    (remote)".  Taken by themselves the two sentences cannot both be met
    ([literal_6_1_contradicts_5_1]).  But §5.4 of RFC 9113 relaxes every
    error answer in two ways:

    - scope, §5.4.1: "an endpoint MAY choose to treat a stream error as a
      connection error";
    - code, §5.4: "an endpoint MAY use any applicable error code when it
      detects an error condition; a generic error code (such as
      PROTOCOL_ERROR or INTERNAL_ERROR) can always be used in place of
      more specific error codes".

    With both, a connection error of type PROTOCOL_ERROR is an answer
    §6.1 permits, and it is the one §5.1 demands.  So in RFC 9113 the
    clauses are not contradictory; they have to be read together, and
    read together they have exactly one answer on an idle stream
    ([the_joint_answer]).  What a reader who implements §6.1 on its own
    does, a stream error of type STREAM_CLOSED, violates §5.1.

    RFC 7540 is different.  Its §5.4 has the scope relaxation and not the
    code one (checked against draft-ietf-httpbis-http2-17, the draft
    approved as RFC 7540: its §5.4 has no sentence about generic codes;
    the final RFC text was not reachable from here).  Escalation keeps the
    code, so the best §6.1 answer it allows is a connection error of type
    STREAM_CLOSED, still not PROTOCOL_ERROR; under RFC 7540 no receiver
    meets both ([rfc7540_cannot_meet_both]).  RFC 9113's added sentence
    is what resolves it ([rfc9113_section_5_4_reconciles_them]), whether
    or not it was written for this case.

    [H2State.idle_data_follows_5_1] already chose §5.1, which is the
    joint answer.  This file proves the three facts above and states the
    joint rule the model satisfies.

    ** How the conflict arose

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
    the conflict to idle and the reserved states.  RFC 7540 published it
    with escalation as the only relaxation; RFC 9113 published the same
    two sentences next to a §5.4 that reconciles them.

    [1] https://lists.w3.org/Archives/Public/ietf-http-wg/2013OctDec/1479.html
    [2] https://lists.w3.org/Archives/Public/ietf-http-wg/2013OctDec/1482.html
    [3] https://lists.w3.org/Archives/Public/ietf-http-wg/2013OctDec/1483.html
    [4] https://lists.w3.org/Archives/Public/ietf-http-wg/2013OctDec/1484.html

    ** The joint rule

    - idle, reserved (local), reserved (remote): connection error
      PROTOCOL_ERROR (§5.1, and §6.1 through §5.4);
    - half-closed (remote): stream error STREAM_CLOSED (§5.1 and §6.1
      agree);
    - closed: STREAM_CLOSED, or discarded within §5.1's window for frames
      already in flight ([H2State.sp_closed_strict]). *)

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

(** §5.4.1's escalation keeps the code, so by itself it cannot reconcile
    the two: an escalated §6.1 answer is a connection error of type
    STREAM_CLOSED.  This is all RFC 7540 offers. *)
Theorem escalation_does_not_reconcile_them sid c :
  apply_escalation p_strict sid STREAM_CLOSED c = CStepConn STREAM_CLOSED
  /\ STREAM_CLOSED <> PROTOCOL_ERROR.
Proof. split; [reflexivity|discriminate]. Qed.

(** ** What §5.4 lets a receiver answer

    [answers_7540 c r]: [r] is an answer RFC 7540 permits where a clause
    asks for a stream error of code [c] -- that stream error, or the same
    code as a connection error.  [answers_9113 c r] adds §5.4's generic
    codes, in either scope. *)
Definition generic (e : errcode) : bool :=
  match e with PROTOCOL_ERROR | INTERNAL_ERROR => true | _ => false end.

Definition answers_7540 (c : errcode) (r : step_result) : Prop :=
  r = StepStream c \/ r = StepConn c.

Definition answers_9113 (c : errcode) (r : step_result) : Prop :=
  exists e, (e = c \/ generic e = true) /\ (r = StepStream e \/ r = StepConn e).

Theorem answers_9113_extends_7540 c r : answers_7540 c r -> answers_9113 c r.
Proof. intros H. exists c. split; [left; reflexivity|exact H]. Qed.

Definition obeys_6_1_under (ans : errcode -> step_result -> Prop)
  (step : sstate -> frame -> step_result) : Prop :=
  forall st f, st <> StOpen -> st <> StHCLocal -> f_type f = FT_DATA ->
  ans STREAM_CLOSED (step st f).

Theorem rfc7540_cannot_meet_both :
  ~ exists step, obeys_5_1_pre_open step /\ obeys_6_1_under answers_7540 step.
Proof.
  intros [step [H5 H6]].
  pose (f := mkFrame FT_DATA 0 1 []).
  assert (A := H5 StIdle f eq_refl eq_refl).
  assert (B := H6 StIdle f ltac:(discriminate) ltac:(discriminate) eq_refl).
  rewrite A in B. destruct B as [B|B]; discriminate B.
Qed.

(** On an idle stream the two clauses, read together, leave one answer. *)
Theorem the_joint_answer r :
  (r = StepConn PROTOCOL_ERROR /\ answers_9113 STREAM_CLOSED r)
  <-> r = StepConn PROTOCOL_ERROR.
Proof.
  split; [intros [H _]; exact H|].
  intros ->. split; [reflexivity|].
  exists PROTOCOL_ERROR. split; [right; reflexivity|right; reflexivity].
Qed.

(** And §6.1's own answer is not in it. *)
Theorem the_6_1_answer_violates_5_1 :
  answers_9113 STREAM_CLOSED (StepStream STREAM_CLOSED)
  /\ StepStream STREAM_CLOSED <> StepConn PROTOCOL_ERROR.
Proof.
  split; [exists STREAM_CLOSED; split; [left|left]; reflexivity|discriminate].
Qed.

(** ** The joint rule, and the model's conformance to it *)

Definition obeys_6_1_joint (step : sstate -> frame -> step_result) : Prop :=
  forall f, f_type f = FT_DATA ->
  step StHCRemote f = StepStream STREAM_CLOSED
  /\ (step StClosed f = StepConn STREAM_CLOSED \/ step StClosed f = StepTo StClosed).

Theorem recv_step_obeys_5_1_pre_open p r :
  obeys_5_1_pre_open (recv_step p r).
Proof.
  intros st f Hpre Ht. unfold recv_step. rewrite Ht.
  destruct st; try discriminate Hpre; reflexivity.
Qed.

Theorem recv_step_obeys_6_1_joint p r :
  obeys_6_1_joint (recv_step p r).
Proof.
  intros f Ht. unfold recv_step. rewrite Ht. cbn. split; [reflexivity|].
  destruct (sp_closed_strict p); [left|right]; reflexivity.
Qed.

(** The joint rule and §5.1 are satisfied together, by the model's
    receive function under every profile. *)
Theorem the_joint_reading_is_consistent :
  exists step, obeys_5_1_pre_open step /\ obeys_6_1_joint step.
Proof.
  exists (recv_step p_strict RServer). split;
    [apply recv_step_obeys_5_1_pre_open|apply recv_step_obeys_6_1_joint].
Qed.

(** RFC 9113's §5.4 is enough: the same receive function meets §5.1 and
    every §6.1 obligation, once §6.1's answer may be a generic code in
    connection scope. *)
Theorem rfc9113_section_5_4_reconciles_them :
  exists step, obeys_5_1_pre_open step /\ obeys_6_1_under answers_9113 step.
Proof.
  exists (recv_step p_strict RServer). split; [apply recv_step_obeys_5_1_pre_open|].
  intros st f Ho Hl Ht. unfold recv_step. rewrite Ht.
  destruct st; try contradiction; cbn.
  - exists PROTOCOL_ERROR. split; [right; reflexivity|right; reflexivity].
  - exists PROTOCOL_ERROR. split; [right; reflexivity|right; reflexivity].
  - exists PROTOCOL_ERROR. split; [right; reflexivity|right; reflexivity].
  - exists STREAM_CLOSED. split; [left; reflexivity|left; reflexivity].
  - exists STREAM_CLOSED. split; [left; reflexivity|right; reflexivity].
Qed.

(** Under the strict profile the joint rule is §6.1's STREAM_CLOSED in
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
