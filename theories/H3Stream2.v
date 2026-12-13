(** * The HTTP/3 stream layer (H3-S2)

    Stage H3-S2 of [docs/h3-requirements.md]: RFC 9114 §6 -- which kinds
    of stream each endpoint may open (§6.1), what a recipient does with a
    unidirectional stream whose type it does not know (§6.2), the control
    stream's uniqueness, its first frame and its critical status (§6.2.1),
    push streams and their push IDs (§6.2.2), and the one receiver-side
    rule §5.2 puts on GOAWAY identifiers.

    The file is named [H3Stream2] because [H2Stream] already exists and
    this development keeps one flat theory namespace.

    The result worth keeping is [crun_profile_free]: the one decision
    point this layer has -- whether a recipient aborts reading an unknown
    unidirectional stream or just discards its data (§6.2) -- cannot turn
    an accepted connection into a rejected one, because §6.2 also says
    the recipient "MUST NOT consider unknown stream types to be a
    connection error of any kind".  So nothing here can move a message
    boundary either. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes H3Frame.
Import ListNotations.

(** ** Stream identifiers (RFC 9000 §2.1)
    The two low bits say who opened the stream and whether it is
    bidirectional. *)
Definition client_bidi (sid : nat) : bool := Nat.eqb (sid mod 4) 0.
Definition server_bidi (sid : nat) : bool := Nat.eqb (sid mod 4) 1.
Definition client_uni (sid : nat) : bool := Nat.eqb (sid mod 4) 2.
Definition server_uni (sid : nat) : bool := Nat.eqb (sid mod 4) 3.

(** ** Unidirectional stream types (RFC 9114 §6.2, §11.2.4) *)
Definition ST_CONTROL := 0.
Definition ST_PUSH := 1.
Definition ST_QPACK_ENCODER := 2.
Definition ST_QPACK_DECODER := 3.

Definition st_known (ty : nat) : bool := Nat.leb ty 3.

(** ** The one decision point (RFC 9114 §6.2)

    "Recipients of unknown stream types MUST either abort reading of the
    stream or discard incoming data without further processing."  Both
    readings are conforming, so the choice is a profile field; §6.2 then
    forbids either reading from being a connection error. *)
Inductive unk_reaction := URAbort | URDiscard.

Record sprofile := mkSProfile {
  sp_unknown : unk_reaction;
  (** The code used when reading is aborted (§6.2: H3_STREAM_CREATION_ERROR
      or a reserved code).  It is a stream-level reset, so it does not
      appear in any connection verdict below. *)
  sp_abort_code : h3err;
}.

Definition p_abort : sprofile := mkSProfile URAbort H3_STREAM_CREATION_ERROR.
Definition p_discard : sprofile := mkSProfile URDiscard H3_NO_ERROR.

(** ** Connection state as this layer sees it *)
Record cstate := mkCState {
  cs_role : h3role;              (** our own role; the peer has the other *)
  cs_control : bool;             (** the peer's control stream has been seen *)
  cs_push_ids : list nat;        (** push IDs already claimed by a push stream *)
  cs_goaway : option nat;        (** the smallest GOAWAY identifier received *)
}.

Definition c0 (r : h3role) : cstate := mkCState r false [] None.

Definition set_control (c : cstate) : cstate :=
  mkCState (cs_role c) true (cs_push_ids c) (cs_goaway c).

Definition add_push (pid : nat) (c : cstate) : cstate :=
  mkCState (cs_role c) (cs_control c) (pid :: cs_push_ids c) (cs_goaway c).

Definition set_goaway (id : nat) (c : cstate) : cstate :=
  mkCState (cs_role c) (cs_control c) (cs_push_ids c) (Some id).

(** ** Events

    One event per thing RFC 9114 §6 lets a peer do.  [EvUniHeaderless] is
    the case §6.2 says "a receiver MUST tolerate": the stream was closed
    or reset before its type arrived. *)
Inductive sevent :=
| EvBidi (sid : nat)
| EvUni (sid : nat) (ty : nat)
| EvUniHeaderless (sid : nat)
| EvControlFirstFrame (ty : nat)
| EvControlClosed
| EvPushHeader (pid : nat)
| EvGoaway (id : nat).

Inductive sres := SvOk (c : cstate) | SvErr (e : h3err).

Fixpoint mem_nat (n : nat) (l : list nat) : bool :=
  match l with
  | [] => false
  | m :: l' => Nat.eqb n m || mem_nat n l'
  end.

Definition step (p : sprofile) (c : cstate) (ev : sevent) : sres :=
  match ev with
  (** §6.1: "Clients MUST treat receipt of a server-initiated
      bidirectional stream as a connection error of type
      H3_STREAM_CREATION_ERROR unless such an extension has been
      negotiated." *)
  | EvBidi sid =>
      match cs_role c with
      | H3Client =>
          if server_bidi sid then SvErr H3_STREAM_CREATION_ERROR else SvOk c
      | H3Server => SvOk c
      end
  | EvUni _ ty =>
      if Nat.eqb ty ST_CONTROL then
        (** §6.2.1: only one control stream per peer. *)
        if cs_control c then SvErr H3_STREAM_CREATION_ERROR
        else SvOk (set_control c)
      else if Nat.eqb ty ST_PUSH then
        (** §6.2.2: "Only servers can push; if a server receives a
            client-initiated push stream, this MUST be treated as a
            connection error of type H3_STREAM_CREATION_ERROR." *)
        match cs_role c with
        | H3Server => SvErr H3_STREAM_CREATION_ERROR
        | H3Client => SvOk c
        end
      else if st_known ty then SvOk c      (** the two QPACK streams *)
      else
        (** §6.2: an unknown type is never a connection error, whichever
            of the two permitted reactions the recipient takes. *)
        SvOk c
  (** §6.2: "A receiver MUST tolerate unidirectional streams being closed
      or reset prior to the reception of the unidirectional stream
      header." *)
  | EvUniHeaderless _ => SvOk c
  (** §6.2.1: "If the first frame of the control stream is any other
      frame type, this MUST be treated as a connection error of type
      H3_MISSING_SETTINGS." *)
  | EvControlFirstFrame ty =>
      if Nat.eqb ty FT_SETTINGS then SvOk c else SvErr H3_MISSING_SETTINGS
  (** §6.2.1: "If either control stream is closed at any point, this MUST
      be treated as a connection error of type
      H3_CLOSED_CRITICAL_STREAM." *)
  | EvControlClosed => SvErr H3_CLOSED_CRITICAL_STREAM
  (** §6.2.2: "Each push ID MUST only be used once in a push stream
      header", and a repeat is H3_ID_ERROR. *)
  | EvPushHeader pid =>
      if mem_nat pid (cs_push_ids c) then SvErr H3_ID_ERROR
      else SvOk (add_push pid c)
  (** §5.2: "Receiving a GOAWAY containing a larger identifier than
      previously received MUST be treated as a connection error of type
      H3_ID_ERROR." *)
  | EvGoaway id =>
      match cs_goaway c with
      | None => SvOk (set_goaway id c)
      | Some prev =>
          if Nat.ltb prev id then SvErr H3_ID_ERROR
          else SvOk (set_goaway id c)
      end
  end.

Fixpoint crun (p : sprofile) (c : cstate) (evs : list sevent) : sres :=
  match evs with
  | [] => SvOk c
  | ev :: evs' =>
      match step p c ev with
      | SvOk c' => crun p c' evs'
      | SvErr e => SvErr e
      end
  end.

(** ** The decision point changes nothing

    [step] never looks at [p], so neither does [crun]: the one freedom
    RFC 9114 §6.2 leaves a recipient -- abort reading an unknown
    unidirectional stream, or discard its data -- cannot change any
    connection verdict.  That is §6.2's own "MUST NOT consider unknown
    stream types to be a connection error of any kind", and it is why no
    clause in this stage can move a message boundary. *)
Theorem step_profile_free p1 p2 c ev : step p1 c ev = step p2 c ev.
Proof. destruct ev; reflexivity. Qed.

Theorem crun_profile_free p1 p2 c evs : crun p1 c evs = crun p2 c evs.
Proof.
  revert c. induction evs as [|ev evs IH]; intros c; [reflexivity|].
  cbn [crun]. rewrite (step_profile_free p1 p2 c ev).
  destruct (step p2 c ev); [apply IH|reflexivity].
Qed.

Theorem unknown_stream_never_connection_error p c sid ty :
  st_known ty = false -> step p c (EvUni sid ty) = SvOk c.
Proof.
  unfold step, st_known, ST_CONTROL, ST_PUSH. intros H.
  destruct (Nat.eqb ty 0) eqn:E0;
    [apply Nat.eqb_eq in E0; subst ty; discriminate|].
  destruct (Nat.eqb ty 1) eqn:E1;
    [apply Nat.eqb_eq in E1; subst ty; discriminate|].
  rewrite H. reflexivity.
Qed.

(** A reserved stream type (0x1f * N + 0x21) is one of those unknown
    types, so the same holds for it. *)
Example reserved_stream_type_ok p c sid :
  step p c (EvUni sid 33) = SvOk c.
Proof. apply unknown_stream_never_connection_error. reflexivity. Qed.

(** ** Tolerating a stream that never showed its type (§6.2) *)
Theorem headerless_uni_tolerated p c sid :
  step p c (EvUniHeaderless sid) = SvOk c.
Proof. reflexivity. Qed.

(** ** Bidirectional streams (§6.1) *)
Theorem client_rejects_server_bidi p c sid :
  cs_role c = H3Client -> server_bidi sid = true ->
  step p c (EvBidi sid) = SvErr H3_STREAM_CREATION_ERROR.
Proof.
  intros R S. unfold step. rewrite R, S. reflexivity.
Qed.

Theorem server_accepts_any_bidi p c sid :
  cs_role c = H3Server -> step p c (EvBidi sid) = SvOk c.
Proof. intros R. unfold step. rewrite R. reflexivity. Qed.

(** A client's own request streams are client-initiated, so a client
    never rejects one of those on this rule. *)
Theorem client_bidi_is_not_server_bidi sid :
  client_bidi sid = true -> server_bidi sid = false.
Proof.
  unfold client_bidi, server_bidi. intros H.
  apply Nat.eqb_eq in H. rewrite H. reflexivity.
Qed.

(** ** The control stream (§6.2.1) *)
Theorem first_control_stream_recorded p c sid :
  cs_control c = false -> step p c (EvUni sid ST_CONTROL) = SvOk (set_control c).
Proof. intros H. unfold step. cbn [Nat.eqb]. rewrite H. reflexivity. Qed.

Theorem second_control_stream_is_creation_error p c sid :
  cs_control c = true ->
  step p c (EvUni sid ST_CONTROL) = SvErr H3_STREAM_CREATION_ERROR.
Proof. intros H. unfold step. cbn [Nat.eqb]. rewrite H. reflexivity. Qed.

Theorem settings_must_be_the_first_control_frame p c ty :
  Nat.eqb ty FT_SETTINGS = false ->
  step p c (EvControlFirstFrame ty) = SvErr H3_MISSING_SETTINGS.
Proof. intros H. unfold step. rewrite H. reflexivity. Qed.

Theorem settings_first_accepted p c :
  step p c (EvControlFirstFrame FT_SETTINGS) = SvOk c.
Proof. reflexivity. Qed.

Theorem control_close_is_critical p c :
  step p c EvControlClosed = SvErr H3_CLOSED_CRITICAL_STREAM.
Proof. reflexivity. Qed.

(** A closed control stream is fatal whatever else has happened, so no
    sequence of events can reach an accepting state through it. *)
Theorem control_close_is_fatal p c evs :
  crun p c (EvControlClosed :: evs) = SvErr H3_CLOSED_CRITICAL_STREAM.
Proof. reflexivity. Qed.

(** ** Push streams (§6.2.2) *)
Theorem server_rejects_client_push_stream p c sid :
  cs_role c = H3Server ->
  step p c (EvUni sid ST_PUSH) = SvErr H3_STREAM_CREATION_ERROR.
Proof. intros R. unfold step. cbn [Nat.eqb]. rewrite R. reflexivity. Qed.

Theorem client_accepts_push_stream p c sid :
  cs_role c = H3Client -> step p c (EvUni sid ST_PUSH) = SvOk c.
Proof. intros R. unfold step. cbn [Nat.eqb]. rewrite R. reflexivity. Qed.

Theorem duplicate_push_id_is_id_error p c pid :
  mem_nat pid (cs_push_ids c) = true ->
  step p c (EvPushHeader pid) = SvErr H3_ID_ERROR.
Proof. intros H. unfold step. rewrite H. reflexivity. Qed.

Theorem fresh_push_id_recorded p c pid :
  mem_nat pid (cs_push_ids c) = false ->
  step p c (EvPushHeader pid) = SvOk (add_push pid c).
Proof. intros H. unfold step. rewrite H. reflexivity. Qed.

(** Recording it is what makes the second use an error: the same push ID
    twice in a row is always H3_ID_ERROR, from any state. *)
Theorem push_id_used_twice p c pid evs :
  mem_nat pid (cs_push_ids c) = false ->
  crun p c (EvPushHeader pid :: EvPushHeader pid :: evs) = SvErr H3_ID_ERROR.
Proof.
  intros H. cbn [crun]. rewrite (fresh_push_id_recorded p c pid H).
  rewrite (duplicate_push_id_is_id_error p (add_push pid c) pid);
    [reflexivity|].
  unfold add_push, mem_nat. cbn [cs_push_ids].
  rewrite Nat.eqb_refl. reflexivity.
Qed.

(** ** GOAWAY identifiers (§5.2) *)
Theorem goaway_must_not_grow p c id prev :
  cs_goaway c = Some prev -> Nat.ltb prev id = true ->
  step p c (EvGoaway id) = SvErr H3_ID_ERROR.
Proof. intros G L. unfold step. rewrite G, L. reflexivity. Qed.

Theorem goaway_may_shrink p c id prev :
  cs_goaway c = Some prev -> Nat.ltb prev id = false ->
  step p c (EvGoaway id) = SvOk (set_goaway id c).
Proof. intros G L. unfold step. rewrite G, L. reflexivity. Qed.

Theorem first_goaway_always_recorded p c id :
  cs_goaway c = None -> step p c (EvGoaway id) = SvOk (set_goaway id c).
Proof. intros G. unfold step. rewrite G. reflexivity. Qed.

(** Repeating the same identifier is allowed: §5.2 forbids only a larger
    one, and an endpoint may send several GOAWAY frames. *)
Theorem goaway_repeat_ok p c id prev :
  cs_goaway c = Some prev -> prev = id ->
  step p c (EvGoaway id) = SvOk (set_goaway id c).
Proof.
  intros G E. apply (goaway_may_shrink p c id prev G).
  subst prev. apply Nat.ltb_irrefl.
Qed.

(** ** This layer raises only connection errors

    Every verdict above is one of §8.1's connection errors; the one
    stream-level reaction RFC 9114 §6.2 allows (aborting an unknown
    stream) is in the profile and never reaches a verdict. *)
Theorem stream_layer_errors p c ev e :
  step p c ev = SvErr e ->
  e = H3_STREAM_CREATION_ERROR \/ e = H3_MISSING_SETTINGS
  \/ e = H3_CLOSED_CRITICAL_STREAM \/ e = H3_ID_ERROR.
Proof.
  destruct ev; cbn [step].
  - destruct (cs_role c); [|intros H; discriminate].
    destruct (server_bidi sid); intros H; [injection H as <-; auto|discriminate].
  - destruct (Nat.eqb ty ST_CONTROL).
    { destruct (cs_control c); intros H; [injection H as <-; auto|discriminate]. }
    destruct (Nat.eqb ty ST_PUSH).
    { destruct (cs_role c); intros H; [discriminate|injection H as <-; auto]. }
    destruct (st_known ty); intros H; discriminate.
  - intros H; discriminate.
  - destruct (Nat.eqb ty FT_SETTINGS); intros H;
      [discriminate|injection H as <-; auto].
  - intros H; injection H as <-; auto.
  - destruct (mem_nat pid (cs_push_ids c)); intros H;
      [injection H as <-; auto|discriminate].
  - destruct (cs_goaway c) as [prev|]; [|intros H; discriminate].
    destruct (Nat.ltb prev id); intros H; [injection H as <-; auto|discriminate].
Qed.

(** ** Worked connections *)

(** A server's view of a well-behaved client: a control stream with
    SETTINGS first, the QPACK encoder and decoder streams, a request
    stream, and a greasing stream type. *)
Example server_accepts_a_conforming_client :
  crun p_abort (c0 H3Server)
    [EvUni 2 ST_CONTROL; EvControlFirstFrame FT_SETTINGS;
     EvUni 6 ST_QPACK_ENCODER; EvUni 10 ST_QPACK_DECODER;
     EvBidi 0; EvUni 14 33]
  = SvOk (set_control (c0 H3Server)).
Proof. vm_compute. reflexivity. Qed.

(** The discarding profile reaches the same state. *)
Example discard_profile_agrees :
  crun p_discard (c0 H3Server)
    [EvUni 2 ST_CONTROL; EvControlFirstFrame FT_SETTINGS;
     EvUni 6 ST_QPACK_ENCODER; EvUni 10 ST_QPACK_DECODER;
     EvBidi 0; EvUni 14 33]
  = crun p_abort (c0 H3Server)
    [EvUni 2 ST_CONTROL; EvControlFirstFrame FT_SETTINGS;
     EvUni 6 ST_QPACK_ENCODER; EvUni 10 ST_QPACK_DECODER;
     EvBidi 0; EvUni 14 33].
Proof. apply crun_profile_free. Qed.

Example two_control_streams_rejected :
  crun p_abort (c0 H3Client) [EvUni 3 ST_CONTROL; EvUni 7 ST_CONTROL]
  = SvErr H3_STREAM_CREATION_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example control_first_frame_data_is_missing_settings :
  crun p_abort (c0 H3Client)
    [EvUni 3 ST_CONTROL; EvControlFirstFrame FT_DATA]
  = SvErr H3_MISSING_SETTINGS.
Proof. vm_compute. reflexivity. Qed.

Example server_bidi_rejected_by_client :
  crun p_abort (c0 H3Client) [EvBidi 1] = SvErr H3_STREAM_CREATION_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example client_bidi_ok_at_server :
  crun p_abort (c0 H3Server) [EvBidi 0; EvBidi 4; EvBidi 8]
  = SvOk (c0 H3Server).
Proof. vm_compute. reflexivity. Qed.

Example push_stream_at_server_rejected :
  crun p_abort (c0 H3Server) [EvUni 2 ST_PUSH]
  = SvErr H3_STREAM_CREATION_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example push_stream_at_client_ok :
  crun p_abort (c0 H3Client) [EvUni 3 ST_PUSH] = SvOk (c0 H3Client).
Proof. vm_compute. reflexivity. Qed.

Example push_ids_must_be_distinct :
  crun p_abort (c0 H3Client)
    [EvPushHeader 0; EvPushHeader 1; EvPushHeader 0] = SvErr H3_ID_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example distinct_push_ids_ok :
  crun p_abort (c0 H3Client) [EvPushHeader 0; EvPushHeader 1]
  = SvOk (add_push 1 (add_push 0 (c0 H3Client))).
Proof. vm_compute. reflexivity. Qed.

Example goaway_growing_rejected :
  crun p_abort (c0 H3Client) [EvGoaway 8; EvGoaway 12] = SvErr H3_ID_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example goaway_shrinking_ok :
  crun p_abort (c0 H3Client) [EvGoaway 12; EvGoaway 8; EvGoaway 8]
  = SvOk (set_goaway 8 (set_goaway 8 (set_goaway 12 (c0 H3Client)))).
Proof. vm_compute. reflexivity. Qed.

Example headerless_stream_is_not_an_error :
  crun p_abort (c0 H3Server) [EvUniHeaderless 6; EvUniHeaderless 10]
  = SvOk (c0 H3Server).
Proof. vm_compute. reflexivity. Qed.

Example closing_the_control_stream_is_fatal :
  crun p_abort (c0 H3Server)
    [EvUni 2 ST_CONTROL; EvControlFirstFrame FT_SETTINGS; EvControlClosed]
  = SvErr H3_CLOSED_CRITICAL_STREAM.
Proof. vm_compute. reflexivity. Qed.

(** ** Reading the type first (§6.2, §6.2.2)

    "As certain stream types can affect connection state, a recipient
    SHOULD NOT discard data from incoming unidirectional streams prior to
    reading the stream type."  [step] reads the type before it decides;
    a recipient that does not is one that turns every [EvUni] into
    [EvUniHeaderless].  That recipient loses connection state: it misses
    the peer's control stream, and so a second control stream that the
    RFC makes a connection error. *)
Definition discard_early (ev : sevent) : sevent :=
  match ev with EvUni sid _ => EvUniHeaderless sid | e => e end.

Definition two_control : list sevent := [EvUni 2 ST_CONTROL; EvUni 6 ST_CONTROL].

Theorem discarding_before_the_type_loses_state p :
  crun p (c0 H3Server) [EvUni 2 ST_CONTROL] = SvOk (set_control (c0 H3Server))
  /\ crun p (c0 H3Server) (map discard_early [EvUni 2 ST_CONTROL]) = SvOk (c0 H3Server)
  /\ set_control (c0 H3Server) <> c0 H3Server.
Proof. split; [reflexivity|split; [reflexivity|discriminate]]. Qed.

Theorem discarding_before_the_type_misses_an_error p :
  crun p (c0 H3Server) two_control = SvErr H3_STREAM_CREATION_ERROR
  /\ crun p (c0 H3Server) (map discard_early two_control) = SvOk (c0 H3Server).
Proof. split; reflexivity. Qed.

(** "A client SHOULD NOT abort reading on a push stream prior to reading
    the push stream header, as this could lead to disagreement between
    client and server on which push IDs have already been consumed."  A
    client that aborts drops the [EvPushHeader]; the server has consumed
    the push ID all the same.  If the server then reuses it -- a MUST
    violation the client is required to detect -- the aborting client
    cannot. *)
Definition reused_push : list sevent :=
  [EvUni 3 ST_PUSH; EvPushHeader 0; EvUni 7 ST_PUSH; EvPushHeader 0].

Definition reused_push_aborted : list sevent :=
  [EvUni 3 ST_PUSH; EvUni 7 ST_PUSH; EvPushHeader 0].

Theorem aborting_before_the_push_header_misses_reuse p :
  crun p (c0 H3Client) reused_push = SvErr H3_ID_ERROR
  /\ crun p (c0 H3Client) reused_push_aborted = SvOk (add_push 0 (c0 H3Client)).
Proof. split; reflexivity. Qed.
