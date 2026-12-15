(** * HTTP/3 aborts: what the HTTP/3 layer asks QUIC to do

    Three SHOULDs of RFC 9114 name an action that QUIC carries out
    (requirements 39, 153, 154 of [docs/h3-requirements.md]):

    - §4.1.1: "Implementations SHOULD cancel requests by abruptly
      terminating any directions of a stream that are still open."
    - §7.2.3: on CANCEL_PUSH, "the server SHOULD abort sending the
      resource, but the mechanism to do so depends on the state of the
      corresponding push stream.  If the push stream is open, the server
      SHOULD abruptly terminate that stream."

    QUIC stays in the trusted base ([docs/h2-h3-design.md] §1): the model
    does not say what RESET_STREAM and STOP_SENDING do.  It says which of
    them the HTTP/3 layer must request, which is all these clauses ask of
    HTTP/3.  The requests are outputs, [qaction]; RFC 9000 §3.5 is what
    makes them abrupt terminations of a sending and a receiving direction.

    - [cancel_actions]: exactly the open directions, each with
      H3_REQUEST_CANCELLED (§8.1); [cancel_covers_open],
      [cancel_only_open], [cancel_code].
    - [cancel_push]: the push's state decides the mechanism; a push not
      yet opened is not opened ([cancel_push_not_opened]), an open push
      stream is reset ([cancel_push_open]), a finished one needs nothing;
      afterwards the server sends no more of the resource
      ([cancel_push_final]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes H3Frame.
Import ListNotations.

Inductive qaction :=
| ResetStream (sid : nat) (e : h3err)   (** abort our sending direction *)
| StopSending (sid : nat) (e : h3err).  (** abort the peer's sending direction *)

Record sdirs := mkDirs {
  d_send : bool;    (** our sending direction is still open *)
  d_recv : bool;    (** the peer's sending direction is still open *)
}.

(** §4.1.1 *)
Definition cancel_actions (sid : nat) (d : sdirs) : list qaction :=
  (if d_send d then [ResetStream sid H3_REQUEST_CANCELLED] else [])
  ++ (if d_recv d then [StopSending sid H3_REQUEST_CANCELLED] else []).

Theorem cancel_covers_open sid d :
  (d_send d = true -> In (ResetStream sid H3_REQUEST_CANCELLED) (cancel_actions sid d)) /\
  (d_recv d = true -> In (StopSending sid H3_REQUEST_CANCELLED) (cancel_actions sid d)).
Proof.
  unfold cancel_actions. split; intros H; rewrite H; apply in_or_app; [left|right]; left; reflexivity.
Qed.

Theorem cancel_only_open sid d a :
  In a (cancel_actions sid d) ->
  (exists e, a = ResetStream sid e /\ d_send d = true) \/ (exists e, a = StopSending sid e /\ d_recv d = true).
Proof.
  unfold cancel_actions. intros H. apply in_app_or in H as [H|H].
  - left. destruct (d_send d); [|destruct H]. destruct H as [<-|[]]. eauto.
  - right. destruct (d_recv d); [|destruct H]. destruct H as [<-|[]]. eauto.
Qed.

Theorem cancel_code sid d a :
  In a (cancel_actions sid d) ->
  match a with ResetStream _ e | StopSending _ e => e = H3_REQUEST_CANCELLED end.
Proof.
  unfold cancel_actions. intros H. apply in_app_or in H as [H|H];
    [destruct (d_send d)|destruct (d_recv d)]; try destruct H as [<-|[]]; try destruct H; reflexivity.
Qed.

(** A fully closed stream needs nothing. *)
Theorem cancel_closed sid : cancel_actions sid (mkDirs false false) = [].
Proof. reflexivity. Qed.

(** ** CANCEL_PUSH at the server (§7.2.3) *)

Inductive pstate :=
| PNotOpened        (** promised, push stream not opened yet *)
| POpen (sid : nat) (** push stream open, response being sent *)
| PDone             (** response fully sent *)
| PCancelled.       (** the server gave up on the push *)

(** What the server does on CANCEL_PUSH: the requests to QUIC, and the
    push's new state. *)
Definition cancel_push (ps : pstate) : list qaction * pstate :=
  match ps with
  | PNotOpened => ([], PCancelled)
  | POpen sid => ([ResetStream sid H3_REQUEST_CANCELLED], PCancelled)
  | PDone => ([], PDone)
  | PCancelled => ([], PCancelled)
  end.

(** Whether the server may still open the push stream or send on it. *)
Definition may_send (ps : pstate) : bool :=
  match ps with PNotOpened | POpen _ => true | _ => false end.

Theorem cancel_push_not_opened : cancel_push PNotOpened = ([], PCancelled).
Proof. reflexivity. Qed.

Theorem cancel_push_open sid :
  fst (cancel_push (POpen sid)) = [ResetStream sid H3_REQUEST_CANCELLED].
Proof. reflexivity. Qed.

(** "Abort sending the resource": after CANCEL_PUSH nothing more of it is
    sent, whatever state the push was in. *)
Theorem cancel_push_final ps : may_send (snd (cancel_push ps)) = false.
Proof. destruct ps; reflexivity. Qed.

(** The only request is a reset of the push stream itself. *)
Theorem cancel_push_actions ps a :
  In a (fst (cancel_push ps)) -> exists sid, ps = POpen sid /\ a = ResetStream sid H3_REQUEST_CANCELLED.
Proof.
  destruct ps as [|sid| |]; cbn; intros H; try contradiction.
  destruct H as [<-|[]]. eauto.
Qed.
