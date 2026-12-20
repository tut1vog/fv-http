(** * HTTP/2 stream states (H2-S2)

    Stage H2-S2 of [docs/h2-requirements.md]: RFC 9113 §5.1's seven
    states and their transitions, the stream-identifier rules of §5.1.1,
    the concurrency limit of §5.1.2, and the parts of §6.4 (RST_STREAM)
    and §6.8 (GOAWAY) that are about state rather than about frame
    layout -- that part is [theories/H2Frame.v], stage H2-S1.

    Three things in §5.1 are worth naming before the definitions, because
    they decide the shape:

    - **END_STREAM is a separate event from the frame that carries it**
      ("a HEADERS frame with the END_STREAM flag set can cause two state
      transitions"), so [recv_step] applies the frame's own transition
      and then the flag's;
    - **the rules apply only to frames this document defines**:
      "Receipt of frames for which the semantics are unknown cannot be
      treated as an error" (§5.1, §5.5).  So the state machine is silent
      on unknown types, which is [unknown_type_state_neutral] and lines
      up with [H2Frame.accepted_known];
    - **the "closed" state carries an RFC-internal choice**: an endpoint
      either minimally processes and discards what it receives, or MAY
      treat it as a connection error of type STREAM_CLOSED.  That is a
      decision point, so it goes in a profile ([sp_closed_strict]) and
      gets the same treatment every other decision point in this
      development gets: [closed_strict_only_rejects] shows it cannot
      make two conforming receivers disagree about state, only about
      whether to continue.  Lifting it into [Downgrade.PointH2] waits,
      as the other catalogue extensions do, for one pass over
      [theories/Catalogue.v]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec H2Wire H2Frame H2Msg Hpack.
Import ListNotations.

(** ** States and events (§5.1) *)

Inductive sstate :=
| StIdle
| StResLocal                    (** reserved (local) *)
| StResRemote                   (** reserved (remote) *)
| StOpen
| StHCLocal                     (** half-closed (local) *)
| StHCRemote                    (** half-closed (remote) *)
| StClosed.

Inductive role := RClient | RServer.

(** The outcome of one event on one stream. *)
Inductive step_result :=
| StepTo (st : sstate)
| StepStream (e : errcode)      (** stream error; the connection lives *)
| StepConn (e : errcode)
| StepForbidden.                (** our own MUST NOT, on a send *)

Record sprofile := mkSProfile {
  sp_closed_strict : bool;      (** §5.1 "closed": the MAY *)
  sp_refused : bool;            (** §5.1.2: REFUSED_STREAM or PROTOCOL_ERROR *)
  sp_escalate : bool;           (** §5.4.1: "an endpoint MAY choose to treat
                                    a stream error as a connection error" *)
}.

Definition p_lenient := mkSProfile false true false.
Definition p_strict := mkSProfile true false true.

(** ** Receiving

    [FL_END_STREAM] is handled after the frame's own transition, as §5.1
    requires.  PRIORITY is permitted in every state ("Note that PRIORITY
    can be sent and received in any stream state"). *)

Definition ends_stream (f : frame) : bool :=
  (Nat.eqb (f_type f) FT_DATA || Nat.eqb (f_type f) FT_HEADERS)
  && has_flag (f_flags f) FL_END_STREAM.

(** The END_STREAM event, applied to the state the frame itself left. *)
Definition recv_end_stream (st : sstate) : sstate :=
  match st with
  | StOpen => StHCRemote
  | StHCLocal => StClosed
  | s => s
  end.

(** Is a stream identifier one the peer may have initiated?  §5.1.1:
    clients use odd identifiers, servers even ones. *)
Definition peer_initiated (r : role) (sid : nat) : bool :=
  match r with
  | RServer => Nat.odd sid        (** a server's peer is a client *)
  | RClient => Nat.even sid
  end.

(** One received frame, on a stream in state [st].  [r] is our own role,
    needed for §5.1's "if this stream is initiated by the server ...
    receiving a HEADERS frame MUST also be treated as a connection
    error". *)
Definition recv_step (p : sprofile) (r : role) (st : sstate) (f : frame)
  : step_result :=
  let t := f_type f in
  if negb (known_type t) then StepTo st          (** §5.1, §5.5 *)
  else if Nat.eqb t FT_PRIORITY then StepTo st
  else if Nat.eqb t FT_CONTINUATION then
    (** §5.1: "CONTINUATION frames do not cause state transitions; they
        are effectively part of the HEADERS or PUSH_PROMISE that they
        follow."  The transition, END_STREAM included, happened on the
        HEADERS; whether a CONTINUATION may follow at all is framing
        ([H2Wire.continuation], [H2Wire.glue]).  On an idle stream there
        is no HEADERS it could belong to. *)
    match st with StIdle => StepConn PROTOCOL_ERROR | _ => StepTo st end
  else
    match st with
    | StIdle =>
        if Nat.eqb t FT_HEADERS then
          if peer_initiated r (f_sid f)
          then StepTo (if ends_stream f then recv_end_stream StOpen
                       else StOpen)
          else StepConn PROTOCOL_ERROR
        else StepConn PROTOCOL_ERROR
    | StResLocal =>
        if Nat.eqb t FT_RST_STREAM then StepTo StClosed
        else if Nat.eqb t FT_WINDOW_UPDATE then StepTo StResLocal
        else StepConn PROTOCOL_ERROR
    | StResRemote =>
        if Nat.eqb t FT_HEADERS then StepTo StHCLocal
        else if Nat.eqb t FT_RST_STREAM then StepTo StClosed
        else StepConn PROTOCOL_ERROR
    | StOpen =>
        if Nat.eqb t FT_RST_STREAM then StepTo StClosed
        else if ends_stream f then StepTo StHCRemote
        else StepTo StOpen
    | StHCLocal =>
        if Nat.eqb t FT_RST_STREAM then StepTo StClosed
        else if ends_stream f then StepTo StClosed
        else StepTo StHCLocal
    | StHCRemote =>
        if Nat.eqb t FT_RST_STREAM then StepTo StClosed
        else if Nat.eqb t FT_WINDOW_UPDATE then StepTo StHCRemote
        else StepStream STREAM_CLOSED
    | StClosed =>
        if Nat.eqb t FT_RST_STREAM then StepTo StClosed
        else if Nat.eqb t FT_WINDOW_UPDATE then StepTo StClosed
        else if sp_closed_strict p then StepConn STREAM_CLOSED
        else StepTo StClosed
    end.

(** ** Sending

    The MUST NOTs of §5.1: in "reserved (local)" only HEADERS,
    RST_STREAM or PRIORITY; in "reserved (remote)" only RST_STREAM,
    WINDOW_UPDATE or PRIORITY; in "half-closed (local)" only
    WINDOW_UPDATE, PRIORITY or RST_STREAM; on a closed stream only
    PRIORITY. *)

Definition send_end_stream (st : sstate) : sstate :=
  match st with
  | StOpen => StHCLocal
  | StHCRemote => StClosed
  | s => s
  end.

(** [send_step_core] is the table above for every frame type.  Before
    ES221 it was [send_step] itself, and it treated a CONTINUATION as an
    ordinary frame on the stream: after a HEADERS frame with END_STREAM
    and without END_HEADERS the stream is half-closed (local) or closed,
    and the core table forbids the CONTINUATION frames that RFC 9113
    §6.10 requires to finish the field block ([send_core_cont_gap]).
    [send_step] now handles CONTINUATION the way [recv_step] does
    (§5.1: "CONTINUATION frames do not cause state transitions"), and
    agrees with the core table on every other frame
    ([send_step_noncont]). *)
Definition send_step_core (r : role) (st : sstate) (f : frame) : step_result :=
  let t := f_type f in
  if Nat.eqb t FT_PRIORITY then StepTo st
  else
    match st with
    | StIdle =>
        if Nat.eqb t FT_HEADERS then
          if negb (peer_initiated r (f_sid f))
          then StepTo (if ends_stream f then send_end_stream StOpen
                       else StOpen)
          else StepForbidden
        else StepForbidden
    | StResLocal =>
        if Nat.eqb t FT_HEADERS then StepTo StHCRemote
        else if Nat.eqb t FT_RST_STREAM then StepTo StClosed
        else StepForbidden
    | StResRemote =>
        if Nat.eqb t FT_RST_STREAM then StepTo StClosed
        else if Nat.eqb t FT_WINDOW_UPDATE then StepTo StResRemote
        else StepForbidden
    | StOpen =>
        if Nat.eqb t FT_RST_STREAM then StepTo StClosed
        else if ends_stream f then StepTo StHCLocal
        else StepTo StOpen
    | StHCLocal =>
        if Nat.eqb t FT_RST_STREAM then StepTo StClosed
        else if Nat.eqb t FT_WINDOW_UPDATE then StepTo StHCLocal
        else StepForbidden
    | StHCRemote =>
        if Nat.eqb t FT_RST_STREAM then StepTo StClosed
        else if ends_stream f then StepTo StClosed
        else StepTo StHCRemote
    | StClosed => StepForbidden
    end.

(** ES221: a CONTINUATION continues the field block of the HEADERS (or
    PUSH_PROMISE) it follows and moves no stream; whether one may be
    sent at all is the framing rule of [H2Frame.cont_step].  On an idle
    stream there is no HEADERS it could belong to. *)
Definition send_step (r : role) (st : sstate) (f : frame) : step_result :=
  if Nat.eqb (f_type f) FT_CONTINUATION then
    match st with StIdle => StepForbidden | _ => StepTo st end
  else send_step_core r st f.

Theorem send_step_noncont r st f :
  Nat.eqb (f_type f) FT_CONTINUATION = false -> send_step r st f = send_step_core r st f.
Proof. intros H. unfold send_step. rewrite H. reflexivity. Qed.

Theorem send_step_cont r st f :
  Nat.eqb (f_type f) FT_CONTINUATION = true -> st <> StIdle -> send_step r st f = StepTo st.
Proof. intros H N. unfold send_step. rewrite H. destruct st; [contradiction|reflexivity..]. Qed.

(** The gap the correction removes: after HEADERS with END_STREAM and
    without END_HEADERS, the core table forbids the CONTINUATION. *)
Theorem send_core_cont_gap r st f :
  Nat.eqb (f_type f) FT_CONTINUATION = true -> (st = StHCLocal \/ st = StClosed) ->
  send_step_core r st f = StepForbidden /\ send_step r st f = StepTo st.
Proof.
  intros H [-> | ->]; unfold send_step, send_step_core; rewrite H;
    apply Nat.eqb_eq in H; rewrite H; split; reflexivity.
Qed.

(** ** The connection

    States are kept per stream.  A stream not in the list is idle, which
    is what §5.1's "All streams start in the idle state" says, and it
    keeps the representation finite. *)

Record conn := mkConn {
  c_streams : list (nat * sstate);
  c_last_peer : nat;            (** §5.1.1: highest peer-initiated so far *)
  c_open : nat;                 (** §5.1.2: streams counted against the limit *)
  c_goaway : bool;              (** §6.8: a GOAWAY has been received *)
}.

Definition conn0 := mkConn [] 0 0 false.

Fixpoint lookup_state (l : list (nat * sstate)) (sid : nat) : sstate :=
  match l with
  | [] => StIdle
  | (s, st) :: l' => if Nat.eqb s sid then st else lookup_state l' sid
  end.

Fixpoint set_state (l : list (nat * sstate)) (sid : nat) (st : sstate)
  : list (nat * sstate) :=
  match l with
  | [] => [(sid, st)]
  | (s, st0) :: l' =>
      if Nat.eqb s sid then (sid, st) :: l'
      else (s, st0) :: set_state l' sid st
  end.

Lemma lookup_set l sid st : lookup_state (set_state l sid st) sid = st.
Proof.
  induction l as [|[s st0] l' IH]; cbn.
  - rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb s sid) eqn:E; cbn.
    + rewrite Nat.eqb_refl. reflexivity.
    + rewrite E. exact IH.
Qed.

Lemma lookup_set_other l sid sid' st :
  Nat.eqb sid sid' = false ->
  lookup_state (set_state l sid st) sid' = lookup_state l sid'.
Proof.
  intros H. induction l as [|[s st0] l' IH]; cbn.
  - rewrite H. reflexivity.
  - destruct (Nat.eqb s sid) eqn:E; cbn.
    + apply Nat.eqb_eq in E. subst s. rewrite H. reflexivity.
    + destruct (Nat.eqb s sid'); [reflexivity|exact IH].
Qed.

(** What a received frame does to the connection.  [limit] is the peer's
    SETTINGS_MAX_CONCURRENT_STREAMS as we advertised it (§5.1.2). *)
Inductive conn_step_result :=
| CStepOk (c : conn)
| CStepStream (sid : nat) (e : errcode) (c : conn)
| CStepConn (e : errcode).

(** A HEADERS frame that opens a new stream: §5.1.1's parity and
    monotonicity, §5.1.2's limit, §6.8's "receivers of a GOAWAY frame
    MUST NOT open additional streams". *)
Definition open_check (p : sprofile) (r : role) (limit : nat) (c : conn)
  (sid : nat) : option errcode :=
  if negb (peer_initiated r sid) then Some PROTOCOL_ERROR
  else if Nat.leb sid (c_last_peer c) then Some PROTOCOL_ERROR
  else if c_goaway c then Some REFUSED_STREAM
  else if Nat.leb limit (c_open c) then
    Some (if sp_refused p then REFUSED_STREAM else PROTOCOL_ERROR)
  else None.

(** §5.4.1: "In particular, an endpoint MAY choose to treat a stream
    error as a connection error."  One profile field, applied where a
    stream error would be reported. *)
Definition apply_escalation (p : sprofile) (sid : nat) (e : errcode)
  (c : conn) : conn_step_result :=
  if sp_escalate p then CStepConn e else CStepStream sid e c.

Definition conn_recv (p : sprofile) (r : role) (limit : nat) (c : conn)
  (f : frame) : conn_step_result :=
  let sid := f_sid f in
  let st := lookup_state (c_streams c) sid in
  if Nat.eqb sid 0 then
    (** Stream 0 is the connection, not a stream (§5.1.1): SETTINGS,
        PING, GOAWAY and connection-level WINDOW_UPDATE live there, and
        their content belongs to [H2Settings], [H2Flow] and the GOAWAY
        bookkeeping below; DATA, HEADERS, PRIORITY, RST_STREAM,
        PUSH_PROMISE and CONTINUATION on stream 0 are connection errors
        of type PROTOCOL_ERROR (§6.1, §6.2, §6.3, §6.4, §6.6, §6.10). *)
    if negb (known_type (f_type f)) then CStepOk c
    else if Nat.eqb (f_type f) FT_GOAWAY then
      CStepOk (mkConn (c_streams c) (c_last_peer c) (c_open c) true)
    else if Nat.eqb (f_type f) FT_SETTINGS || Nat.eqb (f_type f) FT_PING
            || Nat.eqb (f_type f) FT_WINDOW_UPDATE then CStepOk c
    else CStepConn PROTOCOL_ERROR
  else if Nat.eqb (f_type f) FT_GOAWAY then
    CStepOk (mkConn (c_streams c) (c_last_peer c) (c_open c) true)
  else if negb (known_type (f_type f)) then CStepOk c
  else if Nat.eqb (f_type f) FT_HEADERS
          && match st with StIdle => true | _ => false end then
    match open_check p r limit c sid with
    | Some PROTOCOL_ERROR => CStepConn PROTOCOL_ERROR
    | Some e => apply_escalation p sid e c
    | None =>
        match recv_step p r StIdle f with
        | StepTo st' =>
            CStepOk (mkConn (set_state (c_streams c) sid st') sid
                            (S (c_open c)) (c_goaway c))
        | StepStream e => apply_escalation p sid e c
        | StepConn e => CStepConn e
        | StepForbidden => CStepConn INTERNAL_ERROR
        end
    end
  else
    match recv_step p r st f with
    | StepTo st' =>
        CStepOk (mkConn (set_state (c_streams c) sid st')
                        (c_last_peer c) (c_open c) (c_goaway c))
    | StepStream e => apply_escalation p sid e c
    | StepConn e => CStepConn e
    | StepForbidden => CStepConn INTERNAL_ERROR
    end.

Fixpoint conn_run (p : sprofile) (r : role) (limit : nat) (c : conn)
  (fs : list frame) : conn * list (nat * errcode) * option errcode :=
  match fs with
  | [] => (c, [], None)
  | f :: fs' =>
      match conn_recv p r limit c f with
      | CStepConn e => (c, [], Some e)
      | CStepStream s e c' =>
          let '(c'', se, err) := conn_run p r limit c' fs' in
          (c'', (s, e) :: se, err)
      | CStepOk c' => conn_run p r limit c' fs'
      end
  end.

(** ** What the stage owes *)

(** §5.1: "The 'closed' state is the terminal state."  No received frame
    takes a closed stream anywhere else. *)
Theorem closed_is_terminal p r f st :
  recv_step p r StClosed f = StepTo st -> st = StClosed.
Proof.
  unfold recv_step. cbn.
  destruct (negb (known_type (f_type f))); [intros H; injection H as <-; reflexivity|].
  destruct (Nat.eqb (f_type f) FT_PRIORITY);
    [intros H; injection H as <-; reflexivity|].
  destruct (Nat.eqb (f_type f) FT_CONTINUATION);
    [intros H; injection H as <-; reflexivity|].
  destruct (Nat.eqb (f_type f) FT_RST_STREAM);
    [intros H; injection H as <-; reflexivity|].
  destruct (Nat.eqb (f_type f) FT_WINDOW_UPDATE);
    [intros H; injection H as <-; reflexivity|].
  destruct (sp_closed_strict p); [discriminate|].
  intros H. injection H as <-. reflexivity.
Qed.

Theorem closed_is_terminal_send r f st :
  send_step r StClosed f = StepTo st -> st = StClosed.
Proof.
  unfold send_step, send_step_core.
  destruct (Nat.eqb (f_type f) FT_CONTINUATION); [intros H; injection H as <-; reflexivity|].
  destruct (Nat.eqb (f_type f) FT_PRIORITY);
    [intros H; injection H as <-; reflexivity|discriminate].
Qed.

(** §5.1: "Note that PRIORITY can be sent and received in any stream
    state."  So the deprecated frame is never an error, in either
    direction, and never changes a state. *)
Theorem priority_always_allowed p r st f :
  Nat.eqb (f_type f) FT_PRIORITY = true ->
  recv_step p r st f = StepTo st /\ send_step r st f = StepTo st.
Proof.
  intros H. unfold recv_step, send_step, send_step_core.
  assert (K : known_type (f_type f) = true).
  { apply Nat.eqb_eq in H. unfold known_type. rewrite H. reflexivity. }
  assert (C : Nat.eqb (f_type f) FT_CONTINUATION = false).
  { apply Nat.eqb_eq in H. rewrite H. reflexivity. }
  rewrite K, H, C. cbn. split; reflexivity.
Qed.

(** §5.1, §5.5: "Receipt of frames for which the semantics are unknown
    cannot be treated as an error."  The state machine is silent on
    them: no error, no transition. *)
Theorem unknown_type_state_neutral p r st f :
  known_type (f_type f) = false -> recv_step p r st f = StepTo st.
Proof. intros H. unfold recv_step. rewrite H. reflexivity. Qed.

(** The closed-state MAY only rejects: two receivers that differ in it
    and both keep the connection reach the same state.  The same shape
    as [H2Wire.strip_pad_irrelevant] and [H2Msg.accept_profile_free],
    so this new decision point adds no ambiguity either. *)
Theorem closed_strict_only_rejects p1 p2 r st f st1 st2 :
  sp_refused p1 = sp_refused p2 ->
  recv_step p1 r st f = StepTo st1 ->
  recv_step p2 r st f = StepTo st2 ->
  st1 = st2.
Proof.
  intros _ H1 H2. unfold recv_step in H1, H2.
  destruct (negb (known_type (f_type f))).
  { injection H1 as <-. injection H2 as <-. reflexivity. }
  destruct (Nat.eqb (f_type f) FT_PRIORITY).
  { injection H1 as <-. injection H2 as <-. reflexivity. }
  destruct (Nat.eqb (f_type f) FT_CONTINUATION).
  { destruct st; congruence. }
  destruct st; try (rewrite H1 in H2; injection H2 as <-; reflexivity).
  (** only the closed state reads the profile *)
  destruct (Nat.eqb (f_type f) FT_RST_STREAM).
  { injection H1 as <-. injection H2 as <-. reflexivity. }
  destruct (Nat.eqb (f_type f) FT_WINDOW_UPDATE).
  { injection H1 as <-. injection H2 as <-. reflexivity. }
  destruct (sp_closed_strict p1); [discriminate|].
  destruct (sp_closed_strict p2); [discriminate|].
  injection H1 as <-. injection H2 as <-. reflexivity.
Qed.

(** §5.1 "half-closed (remote)" and §6.1: DATA on such a stream is a
    stream error of type STREAM_CLOSED, not a connection error -- the
    connection survives, which is why the two are distinguished at
    all. *)
Theorem hc_remote_data_is_stream_error p r f :
  Nat.eqb (f_type f) FT_DATA = true ->
  recv_step p r StHCRemote f = StepStream STREAM_CLOSED.
Proof.
  intros H. unfold recv_step.
  assert (K : known_type (f_type f) = true).
  { apply Nat.eqb_eq in H. unfold known_type. rewrite H. reflexivity. }
  rewrite K. cbn.
  apply Nat.eqb_eq in H. rewrite H. cbn. reflexivity.
Qed.

(** §5.1.1: a stream identifier of the wrong parity, or one that does not
    exceed every identifier the peer has used, is a connection error of
    type PROTOCOL_ERROR. *)
Theorem sid_parity_rejected p r limit c sid :
  peer_initiated r sid = false -> open_check p r limit c sid = Some PROTOCOL_ERROR.
Proof. intros H. unfold open_check. rewrite H. reflexivity. Qed.

Theorem sid_monotone_rejected p r limit c sid :
  peer_initiated r sid = true -> sid <= c_last_peer c ->
  open_check p r limit c sid = Some PROTOCOL_ERROR.
Proof.
  intros H Hle. unfold open_check. rewrite H. cbn.
  destruct (Nat.leb sid (c_last_peer c)) eqn:E; [reflexivity|].
  apply Nat.leb_gt in E. lia.
Qed.

(** §6.8: "Receivers of a GOAWAY frame MUST NOT open additional streams
    on the connection."  A HEADERS frame that would open one is refused
    rather than opening it. *)
Theorem goaway_blocks_new_streams p r limit c sid :
  peer_initiated r sid = true -> c_last_peer c < sid -> c_goaway c = true ->
  open_check p r limit c sid = Some REFUSED_STREAM.
Proof.
  intros Hp Hlt Hg. unfold open_check. rewrite Hp. cbn.
  destruct (Nat.leb sid (c_last_peer c)) eqn:E.
  - apply Nat.leb_le in E. lia.
  - rewrite Hg. reflexivity.
Qed.

(** A stream that opens is counted against the concurrency limit, and the
    peer's highest identifier moves to it: the two pieces of connection
    state §5.1.1 and §5.1.2 need. *)
Theorem open_records_stream p r limit c f c' :
  Nat.eqb (f_type f) FT_HEADERS = true ->
  lookup_state (c_streams c) (f_sid f) = StIdle ->
  open_check p r limit c (f_sid f) = None ->
  conn_recv p r limit c f = CStepOk c' ->
  c_last_peer c' = f_sid f /\ c_open c' = S (c_open c).
Proof.
  intros Ht Hst Hok H. unfold conn_recv in H.
  destruct (Nat.eqb (f_sid f) 0).
  { apply Nat.eqb_eq in Ht. rewrite Ht in H. cbn in H. discriminate. }
  assert (G : Nat.eqb (f_type f) FT_GOAWAY = false).
  { apply Nat.eqb_eq in Ht. rewrite Ht. reflexivity. }
  rewrite G in H.
  assert (K : negb (known_type (f_type f)) = false).
  { apply Nat.eqb_eq in Ht. unfold known_type. rewrite Ht. reflexivity. }
  rewrite K in H. rewrite Ht, Hst in H. cbn in H. rewrite Hok in H.
  destruct (recv_step p r StIdle f) as [st'|e|e|] eqn:R;
    [ | unfold apply_escalation in H; destruct (sp_escalate p); discriminate
      | discriminate | discriminate ].
  injection H as <-. cbn. split; reflexivity.
Qed.

(** ** An inconsistency between §5.1 and §6.1

    Idle is neither "open" nor "half-closed (local)", so for a DATA frame
    on an idle stream both of these apply, and they ask for different
    things:

    - §5.1, "idle": "Receiving any frame other than HEADERS or PRIORITY
      on a stream in this state MUST be treated as a connection error
      ... of type PROTOCOL_ERROR";
    - §6.1: "If a DATA frame is received whose stream is not in the
      'open' or 'half-closed (local)' state, the recipient MUST respond
      with a stream error ... of type STREAM_CLOSED".

    One says connection error, the other says stream error, and both are
    MUSTs.  Taken by themselves they cannot both be met.  RFC 9113 §5.4
    reconciles them: a stream error may be treated as a connection error,
    and a generic code such as PROTOCOL_ERROR may replace a more specific
    one, so §5.1's answer is also an answer §6.1 permits.  This model
    gives that answer.  [theories/H2Errata.v] proves that the two
    sentences alone conflict, that RFC 7540 (whose §5.4 lacks the
    generic-code sentence) leaves the conflict in place, that RFC 9113's
    §5.4 removes it with exactly one answer on an idle stream, and traces
    how the conflict entered the draft in 2013; [docs/h2-requirements.md]
    lists the §6.1 row under "clauses that must be read together". *)
Theorem idle_data_follows_5_1 p r f :
  Nat.eqb (f_type f) FT_DATA = true ->
  recv_step p r StIdle f = StepConn PROTOCOL_ERROR.
Proof.
  intros H. unfold recv_step.
  assert (K : known_type (f_type f) = true).
  { apply Nat.eqb_eq in H. unfold known_type. rewrite H. reflexivity. }
  rewrite K. cbn.
  apply Nat.eqb_eq in H. rewrite H. cbn. reflexivity.
Qed.

(** ** Computed examples *)

Definition f_ (t flags sid : nat) : frame := mkFrame t flags sid [].

Definition no_limit := 100.

(** §8.8's exchange, from the server's side: HEADERS with END_STREAM
    opens the stream and immediately half-closes it; the server's own
    response with END_STREAM closes it. *)
Example ex_request_lifecycle :
  let s1 := recv_step p_lenient RServer StIdle
              (f_ FT_HEADERS (FL_END_HEADERS + FL_END_STREAM) 1) in
  match s1 with
  | StepTo st =>
      match send_step RServer st
              (f_ FT_HEADERS (FL_END_HEADERS + FL_END_STREAM) 1) with
      | StepTo st' => (st, st')
      | _ => (StIdle, StIdle)
      end
  | _ => (StIdle, StIdle)
  end = (StHCRemote, StClosed).
Proof. vm_compute. reflexivity. Qed.

(** §5.1: a client's HEADERS on an even identifier is server-initiated,
    so a server must take it as a connection error even though HEADERS is
    the one frame idle accepts. *)
Example ex_even_sid_rejected :
  recv_step p_lenient RServer StIdle (f_ FT_HEADERS FL_END_HEADERS 2)
  = StepConn PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** The asymmetry between the two reserved states: WINDOW_UPDATE may be
    received in "reserved (local)" and may not in "reserved (remote)".
    Easy to get wrong, so it is computed. *)
Example ex_reserved_asymmetry :
  (recv_step p_lenient RClient StResLocal (f_ FT_WINDOW_UPDATE 0 2),
   recv_step p_lenient RClient StResRemote (f_ FT_WINDOW_UPDATE 0 2))
  = (StepTo StResLocal, StepConn PROTOCOL_ERROR).
Proof. vm_compute. reflexivity. Qed.

(** §5.1 "half-closed (remote)": DATA is a stream error, WINDOW_UPDATE is
    not.  The connection survives the first. *)
Example ex_hc_remote :
  (recv_step p_lenient RServer StHCRemote (f_ FT_DATA 0 1),
   recv_step p_lenient RServer StHCRemote (f_ FT_WINDOW_UPDATE 0 1))
  = (StepStream STREAM_CLOSED, StepTo StHCRemote).
Proof. vm_compute. reflexivity. Qed.

(** The closed-state MAY, both ways: the lenient receiver discards, the
    strict one takes the connection down.  Neither reaches a different
    state, which is [closed_strict_only_rejects]. *)
Example ex_closed_may :
  (recv_step p_lenient RServer StClosed (f_ FT_DATA 0 1),
   recv_step (mkSProfile true true false) RServer StClosed (f_ FT_DATA 0 1))
  = (StepTo StClosed, StepConn STREAM_CLOSED).
Proof. vm_compute. reflexivity. Qed.

(** §5.1.1: identifiers must increase.  Re-using an identifier the peer
    has already used is a connection error, not a new stream. *)
Example ex_sid_reuse :
  match conn_run p_lenient RServer no_limit conn0
          [f_ FT_HEADERS (FL_END_HEADERS + FL_END_STREAM) 3;
           f_ FT_HEADERS (FL_END_HEADERS + FL_END_STREAM) 1] with
  | (_, _, err) => err
  end = Some PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** Two requests in increasing order are both opened, and the connection
    remembers the higher identifier. *)
Example ex_two_requests :
  match conn_run p_lenient RServer no_limit conn0
          [f_ FT_HEADERS (FL_END_HEADERS + FL_END_STREAM) 1;
           f_ FT_HEADERS (FL_END_HEADERS + FL_END_STREAM) 3] with
  | (c, se, err) => (c_last_peer c, c_open c, se, err)
  end = (3, 2, [], None).
Proof. vm_compute. reflexivity. Qed.

(** §5.1.2: over the advertised limit, the choice of code is the
    profile's -- REFUSED_STREAM or PROTOCOL_ERROR, both permitted. *)
Example ex_over_limit :
  match conn_run p_lenient RServer 1 conn0
          [f_ FT_HEADERS FL_END_HEADERS 1; f_ FT_HEADERS FL_END_HEADERS 3] with
  | (_, se, err) => (se, err)
  end = ([(3, REFUSED_STREAM)], None).
Proof. vm_compute. reflexivity. Qed.

(** §6.8: after a GOAWAY, a new stream is refused; an established one
    goes on. *)
Example ex_goaway_then_new_stream :
  match conn_run p_lenient RServer no_limit conn0
          [f_ FT_HEADERS FL_END_HEADERS 1;
           f_ FT_GOAWAY 0 0;
           f_ FT_DATA FL_END_STREAM 1;
           f_ FT_HEADERS FL_END_HEADERS 3] with
  | (_, se, err) => (se, err)
  end = ([(3, REFUSED_STREAM)], None).
Proof. vm_compute. reflexivity. Qed.

(** §5.1: a CONTINUATION never moves a stream.  HEADERS with END_STREAM
    but without END_HEADERS, then the CONTINUATION that ends the block:
    the stream is half-closed (remote) after the HEADERS and stays so,
    with no STREAM_CLOSED error.  (Before, the CONTINUATION was read as a
    frame on a half-closed stream and reset it.) *)
Theorem continuation_no_transition p r st f :
  Nat.eqb (f_type f) FT_CONTINUATION = true -> st <> StIdle ->
  recv_step p r st f = StepTo st.
Proof.
  intros H N. unfold recv_step.
  assert (K : known_type (f_type f) = true).
  { apply Nat.eqb_eq in H. unfold known_type. rewrite H. reflexivity. }
  assert (P : Nat.eqb (f_type f) FT_PRIORITY = false).
  { apply Nat.eqb_eq in H. rewrite H. reflexivity. }
  rewrite K, P, H. cbn. destruct st; [contradiction|reflexivity..].
Qed.

Example ex_headers_es_then_continuation :
  match conn_run p_strict RServer no_limit conn0
          [f_ FT_HEADERS FL_END_STREAM 1; f_ FT_CONTINUATION FL_END_HEADERS 1] with
  | (c, se, err) => (lookup_state (c_streams c) 1, se, err)
  end = (StHCRemote, [], None).
Proof. vm_compute. reflexivity. Qed.

(** Stream 0 is the connection: SETTINGS, PING, connection-level
    WINDOW_UPDATE and GOAWAY there are not frames on an idle stream; a
    stream-only frame there is a connection error. *)
Theorem stream0_connection_frames p r limit c f :
  f_sid f = 0 ->
  (Nat.eqb (f_type f) FT_SETTINGS = true \/ Nat.eqb (f_type f) FT_PING = true
   \/ Nat.eqb (f_type f) FT_WINDOW_UPDATE = true) ->
  conn_recv p r limit c f = CStepOk c.
Proof.
  intros Z T. unfold conn_recv. rewrite Z. cbn [Nat.eqb].
  destruct T as [T|[T|T]]; apply Nat.eqb_eq in T; rewrite T; reflexivity.
Qed.

Example ex_stream0 :
  match conn_run p_strict RServer no_limit conn0
          [f_ FT_SETTINGS 0 0; f_ FT_WINDOW_UPDATE 0 0; f_ FT_PING 0 0;
           f_ FT_HEADERS FL_END_HEADERS 1] with
  | (c, se, err) => (lookup_state (c_streams c) 1, se, err)
  end = (StOpen, [], None)
  /\ match conn_run p_strict RServer no_limit conn0 [f_ FT_DATA 0 0] with
     | (_, _, err) => err
     end = Some PROTOCOL_ERROR.
Proof. split; vm_compute; reflexivity. Qed.

(** §5.4.1's escalation MAY: the same connection, with the profile that
    treats a stream error as a connection error, stops instead. *)
Example ex_escalation :
  match conn_run (mkSProfile false true true) RServer 1 conn0
          [f_ FT_HEADERS FL_END_HEADERS 1; f_ FT_HEADERS FL_END_HEADERS 3] with
  | (_, se, err) => (se, err)
  end = ([], Some REFUSED_STREAM).
Proof. vm_compute. reflexivity. Qed.

(** §6.4: a RST_STREAM naming an idle stream is a connection error, and
    after a RST_STREAM the stream is closed and still accepts the frames
    that were already in flight (§5.4.2). *)
Example ex_rst_on_idle :
  match conn_run p_lenient RServer no_limit conn0 [f_ FT_RST_STREAM 0 1] with
  | (_, _, err) => err
  end = Some PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example ex_frames_after_rst :
  match conn_run p_lenient RServer no_limit conn0
          [f_ FT_HEADERS FL_END_HEADERS 1;
           f_ FT_RST_STREAM 0 1;
           f_ FT_DATA 0 1] with
  | (c, se, err) => (lookup_state (c_streams c) 1, se, err)
  end = (StClosed, [], None).
Proof. vm_compute. reflexivity. Qed.

(** ** Rejection and connection state (§8.1.1, §10.5.1)

    Two clauses of RFC 9113 are about what a receiver still owes the
    connection when it refuses a message.  They sit here rather than in
    [theories/H2Msg.v] because neither is about message validity: they
    say how an already-made rejection is reported, and what must happen
    to the shared state anyway. *)

(** §8.1.1: "Malformed requests or responses that are detected MUST be
    treated as a stream error of type PROTOCOL_ERROR."  [H2Msg.accept]
    decides malformedness; this is the error grade it carries. *)
Definition msg_verdict (p : H2Msg.mprofile) (sid : nat)
  (fs : list field) (data : list bytes) (tr : list field) : verdict :=
  match H2Msg.accept p fs data tr with
  | None => VStreamErr sid PROTOCOL_ERROR
  | Some _ => VAccept
  end.

Theorem malformed_is_stream_error p sid fs data tr :
  H2Msg.accept p fs data tr = None ->
  msg_verdict p sid fs data tr = VStreamErr sid PROTOCOL_ERROR.
Proof. unfold msg_verdict. intros H. rewrite H. reflexivity. Qed.

(** A malformed message never takes the connection down: whatever the
    profile, [msg_verdict] grades at the stream.  So §8.1.1 and §5.4.1's
    escalation MAY are the only two ways a bad message can end a
    connection, and the second one is [sp_escalate]. *)
Theorem malformed_never_connection_error p sid fs data tr e :
  msg_verdict p sid fs data tr <> VConnErr e.
Proof.
  unfold msg_verdict. destruct (H2Msg.accept p fs data tr); discriminate.
Qed.

(** §10.5.1: a receiver that refuses a field block because of its size
    "MUST process the field block to ensure a consistent connection
    state".  The obligation is real because HPACK is stateful: skipping
    the block would leave the two endpoints with different dynamic
    tables and every later block would decode to different fields.

    [process_block] is the shape the clause asks for -- decode first,
    judge second -- and [size_limit_keeps_state] is the clause: the
    limit changes the verdict and nothing else. *)
Definition list_size (fs : list field) : nat :=
  fold_right (fun f acc => Hpack.entry_size f + acc) 0 fs.

Definition process_block (hp : Hpack.hprofile) (lim sz : nat)
  (t : list (bytes * bytes)) (x : bytes)
  : option errcode * nat * list (bytes * bytes) :=
  match Hpack.hdecode_block hp sz t x with
  | None => (Some COMPRESSION_ERROR, sz, t)
  | Some (fs, sz', t') =>
      (if Nat.leb (list_size fs) lim then None else Some ENHANCE_YOUR_CALM,
       sz', t')
  end.

Theorem size_limit_keeps_state hp lim1 lim2 sz t x :
  snd (process_block hp lim1 sz t x) = snd (process_block hp lim2 sz t x)
  /\ snd (fst (process_block hp lim1 sz t x))
     = snd (fst (process_block hp lim2 sz t x)).
Proof.
  unfold process_block.
  destruct (Hpack.hdecode_block hp sz t x) as [[[fs sz'] t']|];
    cbn; split; reflexivity.
Qed.

(** And the converse half: the only thing the limit can change is the
    verdict, and only in the rejecting direction. *)
Theorem size_limit_only_rejects hp lim1 lim2 sz t x :
  lim1 <= lim2 ->
  fst (fst (process_block hp lim2 sz t x)) = None ->
  fst (fst (process_block hp lim1 sz t x)) = None
  \/ fst (fst (process_block hp lim1 sz t x)) = Some ENHANCE_YOUR_CALM.
Proof.
  unfold process_block. intros Hle.
  destruct (Hpack.hdecode_block hp sz t x) as [[[fs sz'] t']|]; cbn.
  - destruct (Nat.leb (list_size fs) lim1); [left|right]; reflexivity.
  - discriminate.
Qed.
