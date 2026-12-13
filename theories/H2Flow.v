(** * HTTP/2 flow control (H2-S3)

    Stage H2-S3 of [docs/h2-requirements.md]: RFC 9113 §5.2 and §6.9's
    windows, §6.9 WINDOW_UPDATE, §6.9.2's initial-window change and
    §6.9.3's window reduction.

    Three things decide the shape of this file.

    - **Windows are signed.**  §6.9.2 says an endpoint "MUST track the
      negative flow-control window", and §6.9.3 says a receiver "MUST
      be prepared to receive data that exceeds this window size".  A
      [nat] window would have to clamp at zero and lose exactly the
      case the RFC spends two sections on, so windows here are [Z].
      This also makes 2^31-1 a literal that [vm_compute] can handle --
      in unary [nat] it is not.
    - **Flow control is reject-only, and this file proves it.**  The
      windows decide whether a receiver goes on, never what it has
      read: [flow_profile_free] and [flow_delivers_everything] say the
      frame sequence handed to [H2State] and [H2Msg] does not depend on
      any window at all.  That is what keeps the smuggling results of
      `docs/h2-h3-design.md` §13 standing as the semantics fills in.
    - **The maximum is reached but never built.**  [max_window] is the
      RFC's 2^31-1; the checks are stated against it, and the examples
      use small windows, because what they are testing is the
      arithmetic of debiting and crediting, not the bound. *)

From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes H2Wire H2Frame H2State.
Import ListNotations.

(** ** Windows (§6.9.1) *)

(** "A sender MUST NOT allow a flow-control window to exceed 2^31-1
    octets" (§6.9.1); the same bound caps SETTINGS_INITIAL_WINDOW_SIZE
    (§6.5.2). *)
Definition max_window : Z := 2147483647.

(** §6.5.2: "Values above the maximum flow-control window size of
    2^31-1 MUST be treated as a connection error of type
    FLOW_CONTROL_ERROR."  The frame layer reads a 32-bit value; this is
    the range check on it. *)
Definition settings_window_verdict (v : nat) : verdict :=
  if Z.leb (Z.of_nat v) max_window then VAccept
  else VConnErr FLOW_CONTROL_ERROR.

(** §5.2.1: "A receiver MAY choose to set any window size that it
    desires for each stream and for the entire connection."  So the
    initial window is a profile field, not a constant -- the RFC's
    default of 65,535 is one choice among all of them. *)
Record fprofile := mkFProfile {
  fp_init : Z;          (** §5.2.1: the receiver's own initial window *)
  fp_strict : bool;     (** §6.9 MAY: refuse a frame it cannot accept *)
  fp_strict_conn : bool;(** §6.9: that refusal at connection level *)
  fp_shrink_rst : bool  (** §6.9.3 MAY: RST_STREAM on a shrunk stream *)
}.

(** The RFC's default initial window, with the two §6.9/§6.9.3 MAYs
    taken the tolerant way, and the same profile taken the strict way. *)
Definition fp_default := mkFProfile 65535 false false false.
Definition fp_tight := mkFProfile 65535 true false true.

Record wins := mkWins {
  w_conn : Z;
  w_streams : list (nat * Z)
}.

Definition wins0 (p : fprofile) : wins := mkWins (fp_init p) [].

Fixpoint wget (l : list (nat * Z)) (sid : nat) (d : Z) : Z :=
  match l with
  | [] => d
  | (k, v) :: l' => if Nat.eqb k sid then v else wget l' sid d
  end.

Fixpoint wset (l : list (nat * Z)) (sid : nat) (v : Z) : list (nat * Z) :=
  match l with
  | [] => [(sid, v)]
  | (k, v') :: l' =>
      if Nat.eqb k sid then (sid, v) :: l' else (k, v') :: wset l' sid v
  end.

Lemma wget_set l sid v d : wget (wset l sid v) sid d = v.
Proof.
  induction l as [|[k v'] l' IH]; cbn.
  - rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb k sid) eqn:E; cbn.
    + apply Nat.eqb_eq in E. subst. rewrite Nat.eqb_refl. reflexivity.
    + rewrite E. exact IH.
Qed.

(** ** Which frames are flow controlled (§6.9) *)

(** "Flow control ... applies only to frames that are identified as
    being subject to flow control.  Of the frame types defined in this
    document, this includes only DATA frames." *)
Definition flow_controlled (t : nat) : bool := Nat.eqb t FT_DATA.

(** ** Receiving (§6.9, §6.9.3)

    The two obligations of §6.9 pull in opposite directions and both
    have to hold at once:

    - "A receiver that receives a flow-controlled frame MUST always
      account for its contribution against the connection flow-control
      window, unless the receiver treats this as a connection error";
    - "A receiver MAY respond with a stream error or connection error
      of type FLOW_CONTROL_ERROR if it is unable to accept a frame".

    So the debit happens first and unconditionally, and the verdict is
    read off the result.  A negative window is not by itself an error:
    §6.9.3 requires a receiver to "be prepared to receive data that
    exceeds this window size". *)

Definition recv_flow (p : fprofile) (ws : wins) (sid len : nat)
  : verdict * wins :=
  let c := Z.sub (w_conn ws) (Z.of_nat len) in
  let s := Z.sub (wget (w_streams ws) sid (fp_init p)) (Z.of_nat len) in
  let ws' := mkWins c (wset (w_streams ws) sid s) in
  if andb (Z.leb 0 c) (Z.leb 0 s) then (VAccept, ws')
  else if fp_strict p then
    (if fp_strict_conn p
     then (VConnErr FLOW_CONTROL_ERROR, ws')
     else (VStreamErr sid FLOW_CONTROL_ERROR, ws'))
  else (VAccept, ws').

(** A whole frame, flow controlled or not.  §6.9: "Frames that are
    exempt from flow control MUST be accepted and processed, unless the
    receiver is unable to assign resources to handling the frame" --
    being out of window is not such an inability, so an exempt frame
    passes whatever the windows say. *)
Definition flow_step (p : fprofile) (ws : wins) (f : frame)
  : verdict * wins :=
  if flow_controlled (f_type f)
  then recv_flow p ws (f_sid f) (length (f_payload f))
  else (VAccept, ws).

(** ** WINDOW_UPDATE (§6.9, §6.9.1)

    This is the other direction: the window being credited is the one
    this endpoint sends into.  "If a sender receives a WINDOW_UPDATE
    that causes a flow-control window to exceed this maximum, it MUST
    terminate either the stream or the connection, as appropriate"
    (§6.9.1) -- stream identifier zero being the connection window, the
    "as appropriate" is decided by the frame, not by a choice.  An
    increment of zero is already a stream error at the frame layer
    ([H2Frame.frame_check]), so it does not reappear here. *)

Definition credit (p : fprofile) (ws : wins) (sid inc : nat)
  : verdict * wins :=
  if Nat.eqb sid 0 then
    let c := Z.add (w_conn ws) (Z.of_nat inc) in
    if Z.leb c max_window
    then (VAccept, mkWins c (w_streams ws))
    else (VConnErr FLOW_CONTROL_ERROR, ws)
  else
    let s := Z.add (wget (w_streams ws) sid (fp_init p)) (Z.of_nat inc) in
    if Z.leb s max_window
    then (VAccept, mkWins (w_conn ws) (wset (w_streams ws) sid s))
    else (VStreamErr sid FLOW_CONTROL_ERROR, ws).

(** ** A change of SETTINGS_INITIAL_WINDOW_SIZE (§6.9.2)

    "When the value of SETTINGS_INITIAL_WINDOW_SIZE changes, a receiver
    MUST adjust the size of all stream flow-control windows that it
    maintains by the difference between the new value and the old
    value."  The difference, not the value: a window already drawn down
    stays drawn down, and the adjustment can make it negative.  "An
    endpoint MUST treat a change ... that causes any flow-control
    window to exceed the maximum size as a connection error of type
    FLOW_CONTROL_ERROR." *)

Definition shift (d : Z) (l : list (nat * Z)) : list (nat * Z) :=
  map (fun kv => (fst kv, Z.add (snd kv) d)) l.

Fixpoint any_over (l : list (nat * Z)) : bool :=
  match l with
  | [] => false
  | (_, v) :: l' => if Z.ltb max_window v then true else any_over l'
  end.

Definition set_initial (old new : Z) (ws : wins) : verdict * wins :=
  let l := shift (Z.sub new old) (w_streams ws) in
  if any_over l
  then (VConnErr FLOW_CONTROL_ERROR, ws)
  else (VAccept, mkWins (w_conn ws) l).

(** §6.9.3's two MAYs.  After a reduction a receiver "MAY continue to
    process streams that exceed flow-control limits" or "MAY instead
    send a RST_STREAM with an error code of FLOW_CONTROL_ERROR for the
    affected streams".  [fp_shrink_rst] is that choice; [shrunk] names
    the affected streams. *)
Fixpoint shrunk (l : list (nat * Z)) : list nat :=
  match l with
  | [] => []
  | (k, v) :: l' => if Z.ltb v 0 then k :: shrunk l' else shrunk l'
  end.

Definition shrink_reaction (p : fprofile) (ws : wins)
  : list (nat * errcode) :=
  if fp_shrink_rst p
  then map (fun sid => (sid, FLOW_CONTROL_ERROR)) (shrunk (w_streams ws))
  else [].

(** ** Running a connection's worth of frames *)

Fixpoint flow_run (p : fprofile) (ws : wins) (fs : list frame)
  : list frame * list (nat * errcode) * option errcode :=
  match fs with
  | [] => ([], [], None)
  | f :: fs' =>
      let (v, ws') :=
        if Nat.eqb (f_type f) FT_WINDOW_UPDATE
        then credit p ws (f_sid f) (be32 (f_payload f))
        else flow_step p ws f in
      match v with
      | VConnErr e => ([f], [], Some e)
      | VStreamErr sid e =>
          match flow_run p ws' fs' with
          | (out, se, err) => (f :: out, (sid, e) :: se, err)
          end
      | _ =>
          match flow_run p ws' fs' with
          | (out, se, err) => (f :: out, se, err)
          end
      end
  end.

(** ** Flow control cannot move a message boundary

    This is the result the smuggling line needs.  Whatever the windows
    say, every frame that arrives is handed on: the window state can add
    a FLOW_CONTROL_ERROR, and (at the connection level) stop the
    connection, but it never drops, reorders or truncates a frame, so it
    cannot change where one message ends and the next begins.

    [flow_delivers_everything] is the statement for a connection that
    does not hit a connection error, and [flow_profile_free] is the two
    receivers version: any two profiles, with any two window states,
    read the same frames out of the same bytes. *)

Lemma flow_run_conn_free p ws fs out se :
  flow_run p ws fs = (out, se, None) -> out = fs.
Proof.
  revert ws out se. induction fs as [|f fs' IH]; cbn; intros ws out se H.
  - inversion H. reflexivity.
  - destruct (if Nat.eqb (f_type f) FT_WINDOW_UPDATE
              then credit p ws (f_sid f) (be32 (f_payload f))
              else flow_step p ws f) as [v ws'] eqn:E.
    destruct v as [| |sid e|e];
      try (destruct (flow_run p ws' fs') as [[out' se'] err'] eqn:R;
           inversion H; subst; f_equal;
           eapply IH; rewrite R; reflexivity).
Qed.

Theorem flow_delivers_everything p ws fs out se :
  flow_run p ws fs = (out, se, None) -> out = fs.
Proof. apply flow_run_conn_free. Qed.

Theorem flow_profile_free p1 p2 ws1 ws2 fs out1 out2 se1 se2 :
  flow_run p1 ws1 fs = (out1, se1, None) ->
  flow_run p2 ws2 fs = (out2, se2, None) ->
  out1 = out2.
Proof.
  intros H1 H2.
  rewrite (flow_run_conn_free p1 ws1 fs out1 se1 H1).
  rewrite (flow_run_conn_free p2 ws2 fs out2 se2 H2).
  reflexivity.
Qed.

(** ** §6.9: an exempt frame is never a flow-control error

    "Frames that are exempt from flow control MUST be accepted and
    processed."  Being out of window is not a reason to refuse one, and
    it does not touch the windows either. *)
Theorem exempt_never_flow_error p ws f :
  flow_controlled (f_type f) = false ->
  flow_step p ws f = (VAccept, ws).
Proof. unfold flow_step. intros H. rewrite H. reflexivity. Qed.

(** ** §6.9: the contribution is always accounted for

    "A receiver that receives a flow-controlled frame MUST always
    account for its contribution against the connection flow-control
    window, unless the receiver treats this as a connection error."
    The debit happens before the verdict is read, so it happens on
    every path that is not a connection error. *)
Theorem data_always_accounted p ws sid len v ws' :
  recv_flow p ws sid len = (v, ws') ->
  (forall e, v <> VConnErr e) ->
  w_conn ws' = Z.sub (w_conn ws) (Z.of_nat len).
Proof.
  unfold recv_flow. cbn.
  destruct (andb (Z.leb 0 (Z.sub (w_conn ws) (Z.of_nat len)))
                 (Z.leb 0 (Z.sub (wget (w_streams ws) sid (fp_init p))
                                 (Z.of_nat len)))).
  - intros H _. injection H as _ <-. reflexivity.
  - destruct (fp_strict p).
    + destruct (fp_strict_conn p).
      * intros H Hn. injection H as <- <-. exfalso. apply (Hn FLOW_CONTROL_ERROR).
        reflexivity.
      * intros H _. injection H as _ <-. reflexivity.
    + intros H _. injection H as _ <-. reflexivity.
Qed.

(** And the stream window too, which is what makes the §6.9.3 case
    work: the debit can take it below zero and the model keeps the
    negative value rather than clamping. *)
Theorem stream_window_accounted p ws sid len v ws' :
  recv_flow p ws sid len = (v, ws') ->
  (forall e, v <> VConnErr e) ->
  wget (w_streams ws') sid (fp_init p)
  = Z.sub (wget (w_streams ws) sid (fp_init p)) (Z.of_nat len).
Proof.
  unfold recv_flow. cbn.
  destruct (andb (Z.leb 0 (Z.sub (w_conn ws) (Z.of_nat len)))
                 (Z.leb 0 (Z.sub (wget (w_streams ws) sid (fp_init p))
                                 (Z.of_nat len)))).
  - intros H _. injection H as _ <-. cbn. apply wget_set.
  - destruct (fp_strict p).
    + destruct (fp_strict_conn p).
      * intros H Hn. exfalso. injection H as <- _. apply (Hn FLOW_CONTROL_ERROR).
        reflexivity.
      * intros H _. injection H as _ <-. cbn. apply wget_set.
    + intros H _. injection H as _ <-. cbn. apply wget_set.
Qed.

(** ** §6.9.3: a receiver must be prepared for data beyond the window

    "The receiver MUST be prepared to receive data that exceeds this
    window size, since the sender might send data that exceeds the
    lower limit prior to processing the SETTINGS frame."  With the
    tolerant profile the frame is accepted, and the window goes
    negative rather than being clamped -- which is also §6.9.2's "MUST
    track the negative flow-control window" seen from the other side. *)
Theorem over_window_is_not_forced_error ws sid len :
  fst (recv_flow fp_default ws sid len) = VAccept.
Proof.
  unfold recv_flow, fp_default. cbn.
  destruct (andb _ _); reflexivity.
Qed.

(** ** §6.9: WINDOW_UPDATE after the stream closes is not an error

    "WINDOW_UPDATE can be sent by a peer that has sent a frame with the
    END_STREAM flag set ... A receiver MUST NOT treat this as an
    error."  This is a claim about [H2State], not about the windows:
    the state machine has to let it through in both states the sentence
    names, whatever the §5.1 "closed" MAY says -- so that MAY is bounded
    by this MUST NOT. *)
Theorem window_update_after_close_ok p r sid pl :
  let f := mkFrame FT_WINDOW_UPDATE 0 sid pl in
  recv_step p r StHCRemote f = StepTo StHCRemote
  /\ recv_step p r StClosed f = StepTo StClosed.
Proof. cbn. split; reflexivity. Qed.

(** ** Examples

    Small windows: what these check is the arithmetic, not the 2^31-1
    bound. *)

Definition fp_small := mkFProfile 10 false false false.
Definition fp_small_tight := mkFProfile 10 true false true.

Definition dat (sid n : nat) : frame :=
  mkFrame FT_DATA 0 sid (repeat x00 n).
Definition wu (sid inc : nat) : frame :=
  mkFrame FT_WINDOW_UPDATE 0 sid
    (match Byte.of_nat inc with
     | Some b => [x00; x00; x00; b]
     | None => []
     end).

(** Six octets on stream 1 leave four in both windows. *)
Example ex_debit :
  let (v, ws) := flow_step fp_small (wins0 fp_small) (dat 1 6) in
  (v, w_conn ws, wget (w_streams ws) 1 0) = (VAccept, 4%Z, 4%Z).
Proof. vm_compute. reflexivity. Qed.

(** Twelve octets overrun both windows.  The tolerant profile accepts
    and tracks the negative window (§6.9.3); the strict one raises a
    stream error and still accounts for the octets (§6.9). *)
Example ex_overrun_tolerated :
  let (v, ws) := flow_step fp_small (wins0 fp_small) (dat 1 12) in
  (v, w_conn ws) = (VAccept, (-2)%Z).
Proof. vm_compute. reflexivity. Qed.

Example ex_overrun_refused :
  let (v, ws) := flow_step fp_small_tight (wins0 fp_small_tight) (dat 1 12) in
  (v, w_conn ws) = (VStreamErr 1 FLOW_CONTROL_ERROR, (-2)%Z).
Proof. vm_compute. reflexivity. Qed.

(** An exempt frame passes with both windows exhausted. *)
Example ex_exempt_passes :
  flow_step fp_small_tight (mkWins 0%Z [(1, 0%Z)])
    (mkFrame FT_PING 0 0 (repeat x00 8))
  = (VAccept, mkWins 0%Z [(1, 0%Z)]).
Proof. vm_compute. reflexivity. Qed.

(** WINDOW_UPDATE credits the stream, and stream identifier zero
    credits the connection. *)
Example ex_credit :
  let (v, ws) := credit fp_small (mkWins 4%Z [(1, 4%Z)]) 1 5 in
  (v, w_conn ws, wget (w_streams ws) 1 0) = (VAccept, 4%Z, 9%Z).
Proof. vm_compute. reflexivity. Qed.

Example ex_credit_conn :
  let (v, ws) := credit fp_small (mkWins 4%Z [(1, 4%Z)]) 0 5 in
  (v, w_conn ws, wget (w_streams ws) 1 0) = (VAccept, 9%Z, 4%Z).
Proof. vm_compute. reflexivity. Qed.

(** §6.9.1: a credit that takes a window past 2^31-1 ends the stream,
    and past the connection window ends the connection. *)
Example ex_credit_overflow_stream :
  fst (credit fp_small (mkWins 0%Z [(1, max_window)]) 1 1)
  = VStreamErr 1 FLOW_CONTROL_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example ex_credit_overflow_conn :
  fst (credit fp_small (mkWins max_window []) 0 1) = VConnErr FLOW_CONTROL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** §6.9.2: raising SETTINGS_INITIAL_WINDOW_SIZE from 10 to 15 adds 5
    to a stream that has already spent 6 of its 10. *)
Example ex_initial_raise :
  let (v, ws) := set_initial 10%Z 15%Z (mkWins 4%Z [(1, 4%Z)]) in
  (v, wget (w_streams ws) 1 0) = (VAccept, 9%Z).
Proof. vm_compute. reflexivity. Qed.

(** Lowering it to 2 takes the same stream to -4: negative, tracked,
    and not an error by itself. *)
Example ex_initial_lower :
  let (v, ws) := set_initial 10%Z 2%Z (mkWins 4%Z [(1, 4%Z)]) in
  (v, wget (w_streams ws) 1 0, shrunk (w_streams ws)) = (VAccept, (-4)%Z, [1]).
Proof. vm_compute. reflexivity. Qed.

(** §6.9.3's choice, on that same connection. *)
Example ex_shrink_tolerant :
  let (_, ws) := set_initial 10%Z 2%Z (mkWins 4%Z [(1, 4%Z)]) in
  shrink_reaction fp_small ws = [].
Proof. vm_compute. reflexivity. Qed.

Example ex_shrink_rst :
  let (_, ws) := set_initial 10%Z 2%Z (mkWins 4%Z [(1, 4%Z)]) in
  shrink_reaction fp_small_tight ws = [(1, FLOW_CONTROL_ERROR)].
Proof. vm_compute. reflexivity. Qed.

(** §6.9.2: a raise that takes a stream past the maximum is a
    connection error, and leaves the windows alone. *)
Example ex_initial_overflow :
  set_initial 0%Z 2%Z (mkWins 0%Z [(1, max_window)])
  = (VConnErr FLOW_CONTROL_ERROR, mkWins 0%Z [(1, max_window)]).
Proof. vm_compute. reflexivity. Qed.

(** §6.5.2's range check on the setting itself. *)
Example ex_settings_window_ok : settings_window_verdict 65535 = VAccept.
Proof. vm_compute. reflexivity. Qed.

(** A whole connection: six octets, a credit, six more.  With a window
    of ten the second six would overrun, and the credit is what keeps
    the connection clean -- and the frames handed upward are all four,
    as [flow_delivers_everything] says they must be. *)
Example ex_connection :
  flow_run fp_small_tight (wins0 fp_small_tight)
    [dat 1 6; wu 1 6; wu 0 6; dat 1 6]
  = ([dat 1 6; wu 1 6; wu 0 6; dat 1 6], [], None).
Proof. vm_compute. reflexivity. Qed.

(** The same connection without the credits: the strict profile reports
    a stream error on the second DATA frame and still passes every
    frame on. *)
Example ex_connection_overrun :
  flow_run fp_small_tight (wins0 fp_small_tight) [dat 1 6; dat 1 6]
  = ([dat 1 6; dat 1 6], [(1, FLOW_CONTROL_ERROR)], None).
Proof. vm_compute. reflexivity. Qed.
