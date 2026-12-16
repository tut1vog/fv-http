(** * Responding before the request is complete
      (RFC 9113 §8.1.1, RFC 9114 §4.1.2)

    RFC 9113 §8.1.1: "For malformed requests, a server MAY send an HTTP
    response prior to closing or resetting the stream", and "A server MAY
    generate a final response before receiving an entire request when the
    response does not depend on the remainder of the request being
    correct."  RFC 9114 §4.1.2 has the first sentence for HTTP/3.

    The receive-side model keeps the two directions of a stream apart, so
    neither MAY was visible in it.  Here they are joined: a server's view
    of one stream is a run of received and sent frames over
    [H2State.recv_step] and [H2State.send_step], and the client's view of
    the response is [H2Resp.rrun_of], which HTTP/3 shares.  Three facts
    make the MAYs precise:

    - the stream state machine lets a server finish its response while
      the request is still open, and then still accepts the rest of the
      request ([early_final_response_is_allowed]);
    - a response followed by a reset is a legal send sequence
      ([response_then_reset_is_allowed]), and a client keeps a final
      response it received before the reset, whatever the reset's code
      ([an_error_response_survives_the_reset]);
    - "does not depend on the remainder": if the server's answer is a
      function of the request received so far that no continuation
      changes, answering early gives the answer answering late would
      ([early_answer_is_the_late_answer]).  The condition is the server's,
      not something a peer can check, so it is a hypothesis here. *)

From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes H2Wire H2Frame H2State H2Resp.
Import ListNotations.

(** ** One stream, both directions, from the server's side *)
Inductive sev := ERecv (f : frame) | ESend (f : frame).

Definition sev_step (p : sprofile) (st : sstate) (e : sev) : step_result :=
  match e with
  | ERecv f => recv_step p RServer st f
  | ESend f => send_step RServer st f
  end.

Fixpoint srun (p : sprofile) (st : sstate) (evs : list sev) : step_result :=
  match evs with
  | [] => StepTo st
  | e :: es =>
      match sev_step p st e with
      | StepTo st' => srun p st' es
      | r => r
      end
  end.

Definition hdr (fl : nat) : frame := mkFrame FT_HEADERS fl 1 [].
Definition dat (fl : nat) : frame := mkFrame FT_DATA fl 1 [].
Definition rst : frame := mkFrame FT_RST_STREAM 0 1 [].

(** The request's header section, the whole response, then the rest of
    the request. *)
Definition early : list sev := [ERecv (hdr 0); ESend (hdr FL_END_STREAM); ERecv (dat 0); ERecv (dat FL_END_STREAM)].
Definition late : list sev := [ERecv (hdr 0); ERecv (dat 0); ERecv (dat FL_END_STREAM); ESend (hdr FL_END_STREAM)].

Theorem early_final_response_is_allowed p :
  srun p StIdle early = StepTo StClosed.
Proof. reflexivity. Qed.

(** Answering early and answering late leave the stream in the same
    state: the state machine does not distinguish them. *)
Theorem early_and_late_end_alike p :
  srun p StIdle early = srun p StIdle late.
Proof. reflexivity. Qed.

(** A malformed request: answer, then reset the stream. *)
Definition answer_then_reset : list sev := [ERecv (hdr 0); ESend (hdr FL_END_STREAM); ESend rst].

Theorem response_then_reset_is_allowed p :
  srun p StIdle answer_then_reset = StepTo StClosed.
Proof. reflexivity. Qed.

(** ** The client keeps the error response

    A complete final response (here a 400 with END_STREAM) followed by a
    reset of any code: the client still has it, and nothing is lost.
    [H3Msg] reads responses with the same [rrun_of], so this is the
    HTTP/3 statement too. *)
Theorem an_error_response_survives_the_reset e :
  rrun_of [EvHeaders true 400; EvRst e] = rrun_of [EvHeaders true 400]
  /\ rr_stage (rrun_of [EvHeaders true 400]) = RDone
  /\ rr_lost (rrun_of [EvHeaders true 400]) = false.
Proof. repeat split. Qed.

(** The same reset while the 400's content is still arriving truncates
    it: only a complete response is protected. *)
Theorem an_unfinished_response_is_lost_to_the_reset e :
  rr_complete (rrun_of [EvHeaders false 400; EvData false [x61]; EvRst e]) = false.
Proof. reflexivity. Qed.

(** Whereas a reset before the response loses it: the MAY is about
    sending the response first. *)
Theorem a_reset_first_loses_the_response e :
  rr_lost (rrun_of [EvRst e]) = true.
Proof. reflexivity. Qed.

(** ** "does not depend on the remainder of the request" *)
Section Condition.
  Variable Resp : Type.
  (** The server's answer as a function of the request content received
      so far. *)
  Variable answer : list bytes -> Resp.

  Definition independent_of_rest (pre : list bytes) : Prop :=
    forall rest, answer (pre ++ rest) = answer pre.

  Theorem early_answer_is_the_late_answer pre rest :
    independent_of_rest pre -> answer pre = answer (pre ++ rest).
  Proof. intros H. symmetry. apply H. Qed.

  (** And without the condition, answering early can be wrong. *)
  Theorem dependence_makes_early_answers_differ pre rest :
    answer (pre ++ rest) <> answer pre -> ~ independent_of_rest pre.
  Proof. intros D H. apply D, H. Qed.
End Condition.
