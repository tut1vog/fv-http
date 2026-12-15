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
