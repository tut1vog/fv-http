(** * RFC 9113 §5.1, the "closed" state: the second MAY

    "Endpoints MAY use other signals to detect that a peer has received
    the frames that caused the stream to enter the 'closed' state and
    treat receipt of any frame other than PRIORITY as a connection error
    of type PROTOCOL_ERROR." (requirement 33 of [docs/h2-requirements.md])

    RFC 9113 does not say which signals; the model takes the outcome of
    such a signal as an input, [seen] ("this endpoint has evidence that
    the peer processed the frames that closed the stream"), and the
    choice to act on it as a profile bit, [sig_strict].  What can be
    proved about the clause is what it changes:

    - [recv_sig_off]: without the signal, or without the choice, the
      receiver is [H2State.recv_step] exactly;
    - [recv_sig_priority]: PRIORITY is never an error (the clause's
      exception), and frames of unknown type stay ignored (§5.5);
    - [recv_sig_only_rejects]: the clause only ever turns an accepted
      frame into a connection error; whenever the receiver goes on, it
      goes to the state [recv_step] goes to.  Like [sp_closed_strict], it
      decides whether, not what, so two conforming receivers never
      disagree about a stream's state, and nothing about framing or
      message boundaries depends on it;
    - [ex_sig_rst]: what it does change: after the signal, even a late
      RST_STREAM or WINDOW_UPDATE ends the connection.

    Requirement 34 ("SHOULD NOT use timers for this purpose") stays out
    of scope: it constrains how the signal is obtained, which is the
    input here. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec H2Wire H2Frame H2Msg Hpack H2State.
Import ListNotations.

Definition recv_step_sig (p : sprofile) (sig_strict seen : bool) (r : role) (st : sstate) (f : frame)
  : step_result :=
  match st with
  | StClosed =>
      if sig_strict && seen && known_type (f_type f) && negb (Nat.eqb (f_type f) FT_PRIORITY)
      then StepConn PROTOCOL_ERROR
      else recv_step p r st f
  | _ => recv_step p r st f
  end.

Theorem recv_sig_off p sig_strict seen r st f :
  sig_strict = false \/ seen = false -> recv_step_sig p sig_strict seen r st f = recv_step p r st f.
Proof.
  intros H. unfold recv_step_sig. destruct st; try reflexivity.
  destruct H as [-> | ->]; [reflexivity|rewrite andb_false_r; reflexivity].
Qed.

Theorem recv_sig_priority p sig_strict seen r st f :
  (Nat.eqb (f_type f) FT_PRIORITY = true \/ known_type (f_type f) = false) ->
  recv_step_sig p sig_strict seen r st f = recv_step p r st f.
Proof.
  intros H. unfold recv_step_sig. destruct st; try reflexivity.
  destruct H as [H|H]; rewrite H; [rewrite andb_false_r|rewrite andb_false_r, andb_false_l]; reflexivity.
Qed.

Theorem recv_sig_only_rejects p sig_strict seen r st f st' :
  recv_step_sig p sig_strict seen r st f = StepTo st' -> recv_step p r st f = StepTo st'.
Proof.
  unfold recv_step_sig. destruct st; try exact (fun H => H).
  destruct (_ && _ && _ && _); [discriminate|exact (fun H => H)].
Qed.

(** Two receivers that make different choices about the signal agree on
    the state whenever both go on. *)
Theorem recv_sig_state_agree p1 p2 s1 s2 seen1 seen2 r st f st1 st2 :
  sp_refused p1 = sp_refused p2 ->
  recv_step_sig p1 s1 seen1 r st f = StepTo st1 ->
  recv_step_sig p2 s2 seen2 r st f = StepTo st2 -> st1 = st2.
Proof.
  intros Hr H1 H2. apply recv_sig_only_rejects in H1, H2.
  exact (closed_strict_only_rejects p1 p2 r st f st1 st2 Hr H1 H2).
Qed.

Definition f_rst : frame := mkFrame FT_RST_STREAM 0 1 [x00; x00; x00; x05].

Example ex_sig_rst :
  recv_step p_lenient RServer StClosed f_rst = StepTo StClosed /\
  recv_step_sig p_lenient true true RServer StClosed f_rst = StepConn PROTOCOL_ERROR.
Proof. split; reflexivity. Qed.

(** ** How the stream was closed (§5.1 "closed" against §6.1)

    §6.1: "If a DATA frame is received whose stream is not in the 'open'
    or 'half-closed (local)' state, the recipient MUST respond with a
    stream error of type STREAM_CLOSED."  §5.1's exception is narrower
    than "closed": "An endpoint that sends a RST_STREAM frame on a
    stream that is in the 'open' or 'half-closed (local)' state could
    receive any type of frame ... An endpoint MUST minimally process and
    then discard any frames it receives in this state."  That is, frames
    the peer sent before it learned of *this endpoint's* RST_STREAM.
    When the stream closed some other way -- the peer reset it, or both
    sides ended it -- the peer knows, and a DATA frame on it is §6.1's
    error.

    [H2State.sstate] has one "closed" state, so which way it closed is
    an input here, [own_rst], in the style of [recv_step_sig]: whether
    this endpoint's own RST_STREAM is what closed the stream.  Before the
    revision the lenient profile discarded DATA on every closed stream
    (finding X8 of the independent-case check; h2spec `5.1/8`, `5.1/11`).
    The strict profile's connection error already answers §6.1 (a
    connection error is the stronger response), so this changes only
    the lenient reading. *)
Definition recv_step_closed_by (p : sprofile) (own_rst : bool) (r : role)
  (st : sstate) (f : frame) : step_result :=
  match st with
  | StClosed =>
      if negb own_rst && Nat.eqb (f_type f) FT_DATA && negb (sp_closed_strict p)
      then StepStream STREAM_CLOSED
      else recv_step p r st f
  | _ => recv_step p r st f
  end.

(** After this endpoint's own RST_STREAM the window of §5.1 applies and
    nothing changes. *)
Theorem closed_by_own_rst_is_recv_step p r st f :
  recv_step_closed_by p true r st f = recv_step p r st f.
Proof. unfold recv_step_closed_by. destruct st; reflexivity. Qed.

(** §6.1 on a stream the peer knows is closed: DATA is always an error,
    of type STREAM_CLOSED, whatever the profile. *)
Theorem data_on_peer_closed_stream_is_an_error p r f :
  Nat.eqb (f_type f) FT_DATA = true ->
  recv_step_closed_by p false r StClosed f = StepStream STREAM_CLOSED
  \/ recv_step_closed_by p false r StClosed f = StepConn STREAM_CLOSED.
Proof.
  intros H. unfold recv_step_closed_by. rewrite H. cbn [negb andb].
  destruct (sp_closed_strict p) eqn:S; cbn [negb]; [right|left; reflexivity].
  apply Nat.eqb_eq in H.
  unfold recv_step. rewrite H. cbn. rewrite S. reflexivity.
Qed.

(** Like the other closed-state rules, it decides whether, not what. *)
Theorem closed_by_only_rejects p own r st f st' :
  recv_step_closed_by p own r st f = StepTo st' -> recv_step p r st f = StepTo st'.
Proof.
  unfold recv_step_closed_by. destruct st; try exact (fun H => H).
  destruct (_ && _ && _); [discriminate|exact (fun H => H)].
Qed.

Definition f_data_closed : frame := mkFrame FT_DATA 0 1 [].

Example ex_closed_data :
  recv_step_closed_by p_lenient true RServer StClosed f_data_closed = StepTo StClosed /\
  recv_step_closed_by p_lenient false RServer StClosed f_data_closed = StepStream STREAM_CLOSED.
Proof. split; reflexivity. Qed.
