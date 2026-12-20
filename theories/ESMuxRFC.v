(** * ES182 (protocol side): the abstract stream lifecycle against RFC 9113 Section 5.1

    The stream lifecycle of [ESMux] is abstract: no frames, no HPACK, no
    flow control.  This file says what it abstracts, from the client's
    side of the RFC 9113 Section 5.1 state machine in [H2State]:
    [rfc_view] maps open to "open", half-closed and partial to
    "half-closed (local)", done and reset to "closed".

    [rfc_create]: starting a stream is sending a HEADERS frame without
    END_STREAM on an idle stream with an odd identifier, the identifiers
    [ESMux] allocates.  [rfc_sim]: every legal abstract transition is an
    RFC transition on the view, by the frame [frame_of] names: the
    request's END_STREAM is a DATA frame the client sends; an interim
    response is a received HEADERS frame without END_STREAM; a final
    response is a received HEADERS frame with END_STREAM; a reset is a
    received RST_STREAM.  These hold for every receiver profile.

    This is a correspondence of states, not an instance: [ESMux] is not
    derived from frames, a response is one event (no DATA frames, no
    trailers), there are no server-initiated streams, no PUSH_PROMISE,
    no GOAWAY, no flow-control windows.  Frame semantics and message
    reassembly are ES-VI-D. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import H2Wire H2Frame H2State ESMux.
Import ListNotations.

Definition rfc_view (x : sst) : H2State.sstate :=
  match x with SOpen => StOpen | SHalf | SPart => StHCLocal | SDone | SRst => StClosed end.

Definition frame_of (a : act) (sid : nat) : frame :=
  match a with
  | AEnd => f_ FT_DATA FL_END_STREAM sid
  | AResp false => f_ FT_HEADERS FL_END_HEADERS sid
  | AResp true => f_ FT_HEADERS (FL_END_HEADERS + FL_END_STREAM) sid
  | ARst => f_ FT_RST_STREAM 0 sid
  end.

(** The client sends the end of its request; it receives the rest. *)
Definition rfc_step (p : sprofile) (a : act) (st : H2State.sstate) (sid : nat) : step_result :=
  match a with
  | AEnd => send_step RClient st (frame_of a sid)
  | _ => recv_step p RClient st (frame_of a sid)
  end.

Theorem rfc_create n :
  send_step RClient StIdle (f_ FT_HEADERS FL_END_HEADERS (2 * n + 1)) = StepTo (rfc_view SOpen).
Proof.
  cbn -[Nat.even Nat.mul]. replace (Nat.even (2 * n + 1)) with false; [reflexivity|].
  rewrite Nat.even_add, Nat.even_mul. reflexivity.
Qed.

Theorem rfc_sim p a x y sid : lstep a x = Some y -> rfc_step p a (rfc_view x) sid = StepTo (rfc_view y).
Proof. destruct a as [|[|]|], x; cbn; intros H; try discriminate; injection H as <-; reflexivity. Qed.

(** Terminal abstract states are RFC "closed". *)
Theorem rfc_terminal x : terminal x = true <-> rfc_view x = StClosed.
Proof. destruct x; cbn; split; congruence. Qed.
