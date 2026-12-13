(** * The HTTP/2 sender (H2-S7a)

    Stage H2-S7 of [docs/h2-requirements.md], first half: the clauses
    of RFC 9113 that bind a sender rather than a recipient.  Every
    earlier stage models what a receiver does with what arrives; the
    rows marked 生成侧 in the baseline were waiting for this file.

    Most of those rows are MUST NOTs, so the shape is a predicate
    rather than a function: [send_check] says whether a frame may be
    sent in a given state, and the emitter is anything that respects
    it.  What makes the predicate worth writing is the pair of results
    at the end:

    - [send_check_accepted]: a frame this endpoint is allowed to send
      is a frame the receiving side of this development accepts.  So a
      conforming sender cannot provoke a rejection -- the rejections
      proved in stages S1 to S6 are reachable only by a peer that
      breaks one of these clauses.
    - [send_check_run_clean]: the same for a whole sequence, through
      [H2Frame.scan].  Together they are the sender-side half of the
      framing agreement the smuggling query is stated over: two
      conforming endpoints never disagree about where a message ends,
      because neither ever emits a frame the other refuses. *)

From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes H2Wire H2Frame H2State H2Flow H2Settings.
Import ListNotations.

(** ** Flags (§4.1)

    "Unused flags MUST be ignored on receipt and MUST be left unset
    (0x00) when sending", and the reserved bit of the stream identifier
    field "MUST remain unset (0x00) when sending".  The receiving half
    is already there -- [H2Frame.frame_check] looks at no flag it is
    not told to -- so this is the other half: the mask of flags each
    type defines. *)

Definition FL_PRIORITY_FLAG := 32.

Definition flag_mask (t : nat) : nat :=
  if Nat.eqb t FT_DATA then FL_END_STREAM + FL_PADDED
  else if Nat.eqb t FT_HEADERS then
    FL_END_STREAM + FL_END_HEADERS + FL_PADDED + FL_PRIORITY_FLAG
  else if Nat.eqb t FT_SETTINGS then FL_ACK
  else if Nat.eqb t FT_PING then FL_ACK
  else if Nat.eqb t FT_PUSH_PROMISE then FL_END_HEADERS + FL_PADDED
  else if Nat.eqb t FT_CONTINUATION then FL_END_HEADERS
  else 0.                      (** PRIORITY, RST_STREAM, GOAWAY, WINDOW_UPDATE *)

(** A flag byte is allowed when it sets no bit outside the mask.  With
    the masks above this is a plain subset test on the eight bits. *)
Definition bit_subset (flags mask : nat) : bool :=
  forallb (fun i => negb (Nat.odd (flags / 2 ^ i))
                    || Nat.odd (mask / 2 ^ i))
          [0; 1; 2; 3; 4; 5; 6; 7].

Definition flags_ok (t flags : nat) : bool :=
  Nat.ltb flags 256 && bit_subset flags (flag_mask t).

(** ** The sender's state

    Only what the sender's own clauses need: the peer's settings, what
    we have opened and reset, what the peer has reset, the windows the
    peer has advertised, and the last stream identifier we named in a
    GOAWAY. *)

Record sendstate := mkSendState {
  ss_role : role;
  ss_max_frame : nat;            (** the peer's SETTINGS_MAX_FRAME_SIZE *)
  ss_peer_push : bool;           (** the peer's SETTINGS_ENABLE_PUSH *)
  ss_limit : option nat;         (** the peer's MAX_CONCURRENT_STREAMS *)
  ss_open : nat;                 (** streams we have open *)
  ss_goaway : option nat;        (** the last identifier we sent in a GOAWAY *)
  ss_got_reset : list nat;       (** streams the peer has reset *)
  ss_sent_reset : list nat;      (** streams we have reset *)
  ss_win_conn : Z;
  ss_win : list (nat * Z);
  ss_last_pushed : nat
}.

Definition ss0 (r : role) : sendstate :=
  mkSendState r (Nat.pow 2 14) true None 0 None [] [] 65535 [] 0.

Definition mem_nat (sid : nat) (l : list nat) : bool :=
  existsb (Nat.eqb sid) l.

(** ** Padding (§6.1, §6.2, §6.6)

    "Padding octets MUST be set to zero when sending", in all three
    frames that may be padded.  A padded payload is a length octet, the
    data, then the padding, so the rule is about the tail. *)
Definition padding_zero (f : frame) : bool :=
  if has_flag (f_flags f) FL_PADDED then
    match f_payload f with
    | [] => false
    | n :: rest =>
        Nat.leb (bnat n) (length rest)
        && forallb (fun b => byte_eqb b x00)
             (skipn (length rest - bnat n) rest)
    end
  else true.

(** Padding that is all zero is padding a receiver accepts: this is the
    sender's side of [H2Frame.padded_ok]. *)
Lemma padding_zero_padded_ok f :
  padding_zero f = true -> padded_ok f = true.
Proof.
  unfold padding_zero, padded_ok.
  destruct (has_flag (f_flags f) FL_PADDED); [|reflexivity].
  destruct (f_payload f) as [|n rest]; [discriminate|].
  intros H. apply andb_prop in H as [H _]. exact H.
Qed.

(** ** Flow control, from the sending side (§5.2.1, §6.9.1)

    "A sender MUST respect flow-control limits imposed by a receiver",
    "the sender MUST NOT send a flow-controlled frame with a length
    that exceeds the space available in either of the flow-control
    windows advertised by the receiver", and the exception: "Frames
    with zero length with the END_STREAM flag set (that is, an empty
    DATA frame) MAY be sent if there is no available space in either
    flow-control window." *)
Definition window_room (st : sendstate) (sid len : nat) : bool :=
  Z.leb (Z.of_nat len) (ss_win_conn st)
  && Z.leb (Z.of_nat len) (wget (ss_win st) sid 65535).

Definition flow_ok (st : sendstate) (f : frame) : bool :=
  if Nat.eqb (f_type f) FT_DATA then
    if Nat.eqb (length (f_payload f)) 0
    then true                   (** §6.9.1's empty-DATA exception *)
    else window_room st (f_sid f) (length (f_payload f))
  else true.

(** ** Server push, from the sending side (§6.5.2, §6.6, §8.4.1)

    "PUSH_PROMISE frames MUST NOT be sent by the client"; "PUSH_PROMISE
    MUST NOT be sent if the SETTINGS_ENABLE_PUSH setting of the peer
    endpoint is set to 0"; "a sender MUST NOT send a PUSH_PROMISE on a
    stream unless that stream is either 'open' or 'half-closed
    (remote)'"; and the promised identifier must be a valid choice for
    the sender's next stream. *)
Definition push_send_ok (st : sendstate) (assoc : sstate) (promised : nat)
  : bool :=
  match ss_role st with
  | RClient => false
  | RServer =>
      ss_peer_push st
      && (match assoc with StOpen | StHCRemote => true | _ => false end)
      && Nat.eqb (Nat.modulo promised 2) 0
      && negb (Nat.eqb promised 0)
      && Nat.ltb (ss_last_pushed st) promised
  end.

(** ** The check, type by type

    The cascade is the cascade of [H2Frame.frame_check], so that the
    agreement theorem below can be read off branch by branch: each
    clause of the sender's side sits next to the rejection it rules
    out. *)

Definition goaway_ok (st : sendstate) (f : frame) : bool :=
  Nat.leb 8 (length (f_payload f))
  && (match ss_goaway st with
      | None => true
      | Some prev => Nat.leb (be32 (firstn 4 (skipn 4 (f_payload f)))) prev
      end).

Definition settings_send_ok (st : sendstate) (f : frame) : bool :=
  (if has_flag (f_flags f) FL_ACK
   then Nat.eqb (length (f_payload f)) 0
   else Nat.eqb (Nat.modulo (length (f_payload f)) 6) 0)
  && (match ss_role st with
      | RServer =>
          (** §6.5.2: "A server MUST NOT explicitly set this value to 1." *)
          (match parse_settings (f_payload f) with
           | None => false
           | Some l =>
               forallb (fun kv => negb (Z.eqb (fst kv) SET_ENABLE_PUSH
                                        && Z.eqb (snd kv) 1)) l
           end)
      | RClient => true
      end).

Definition conc_ok (st : sendstate) (stm : sstate) : bool :=
  match stm with
  | StIdle => match ss_limit st with
              | None => true
              | Some n => Nat.ltb (ss_open st) n
              end
  | _ => true
  end.

Definition rst_send_ok (st : sendstate) (stm : sstate) (f : frame) : bool :=
  (** §6.4: not in "idle"; §5.4.2: not in answer to a RST_STREAM. *)
  negb (match stm with StIdle => true | _ => false end)
  && negb (mem_nat (f_sid f) (ss_got_reset st)).

Definition type_send_ok (st : sendstate) (stm : sstate) (f : frame)
  (promised : nat) : bool :=
  let len := length (f_payload f) in
  let sid := f_sid f in
  if Nat.eqb (f_type f) FT_DATA then
    negb (Nat.eqb sid 0) && padding_zero f && flow_ok st f
  else if Nat.eqb (f_type f) FT_HEADERS then
    negb (Nat.eqb sid 0) && padding_zero f && conc_ok st stm
  else if Nat.eqb (f_type f) FT_PRIORITY then
    negb (Nat.eqb sid 0) && Nat.eqb len 5
  else if Nat.eqb (f_type f) FT_RST_STREAM then
    negb (Nat.eqb sid 0) && Nat.eqb len 4 && rst_send_ok st stm f
  else if Nat.eqb (f_type f) FT_SETTINGS then
    Nat.eqb sid 0 && settings_send_ok st f
  else if Nat.eqb (f_type f) FT_PUSH_PROMISE then
    negb (Nat.eqb sid 0) && Nat.leb 4 len && padding_zero f
    && push_send_ok st stm promised
  else if Nat.eqb (f_type f) FT_PING then
    Nat.eqb sid 0 && Nat.eqb len 8
  else if Nat.eqb (f_type f) FT_GOAWAY then
    Nat.eqb sid 0 && goaway_ok st f
  else if Nat.eqb (f_type f) FT_WINDOW_UPDATE then
    Nat.eqb len 4 && negb (Nat.eqb (be32 (f_payload f)) 0)
  else
    (** CONTINUATION *)
    negb (Nat.eqb sid 0).

(** §6.4: "After receiving a RST_STREAM on a stream, the receiver MUST
    NOT send additional frames for that stream, except PRIORITY." *)
Definition after_reset_ok (st : sendstate) (f : frame) : bool :=
  negb (mem_nat (f_sid f) (ss_got_reset st))
  || Nat.eqb (f_type f) FT_PRIORITY.

Definition send_check (st : sendstate) (stm : sstate) (f : frame)
  (promised : nat) : bool :=
  known_type (f_type f)
  && flags_ok (f_type f) (f_flags f)                   (** §4.1 *)
  && Nat.leb (length (f_payload f)) (ss_max_frame st)  (** §4.1, §4.2 *)
  && after_reset_ok st f                               (** §6.4 *)
  && type_send_ok st stm f promised.

(** ** A conforming sender is never refused

    Every rejection [H2Frame.frame_check] can produce is ruled out by
    one of the clauses above, so a frame that passes [send_check] is
    accepted at the peer's own maximum frame size.  The rejections
    proved in stages S1 to S6 are therefore reachable only through a
    peer that breaks one of these sender clauses. *)

Ltac bs :=
  repeat match goal with
         | H : _ && _ = true |- _ => apply andb_true_iff in H; destruct H
         end.

Theorem send_check_accepted st stm f promised :
  send_check st stm f promised = true ->
  frame_check (ss_max_frame st) f = VAccept.
Proof.
  unfold send_check, type_send_ok, frame_check. intros H. bs.
  match goal with H : Nat.leb (length (f_payload f)) _ = true |- _ =>
    rename H into Hsz end.
  apply Nat.leb_le in Hsz.
  rewrite (proj2 (Nat.ltb_ge _ _) Hsz).
  match goal with H : known_type (f_type f) = true |- _ => rewrite H end.
  cbn [negb].
  destruct (Nat.eqb (f_type f) FT_DATA) eqn:Ed.
  { bs. match goal with H : negb (Nat.eqb (f_sid f) 0) = true |- _ =>
      apply negb_true_iff in H; rewrite H end.
    match goal with H : padding_zero f = true |- _ =>
      rewrite (padding_zero_padded_ok f H) end. reflexivity. }
  destruct (Nat.eqb (f_type f) FT_HEADERS) eqn:Eh.
  { bs. match goal with H : negb (Nat.eqb (f_sid f) 0) = true |- _ =>
      apply negb_true_iff in H; rewrite H end.
    match goal with H : padding_zero f = true |- _ =>
      rewrite (padding_zero_padded_ok f H) end. reflexivity. }
  destruct (Nat.eqb (f_type f) FT_PRIORITY) eqn:Ep.
  { bs. match goal with H : negb (Nat.eqb (f_sid f) 0) = true |- _ =>
      apply negb_true_iff in H; rewrite H end.
    match goal with H : Nat.eqb (length (f_payload f)) 5 = true |- _ =>
      rewrite H end. reflexivity. }
  destruct (Nat.eqb (f_type f) FT_RST_STREAM) eqn:Er.
  { bs. match goal with H : negb (Nat.eqb (f_sid f) 0) = true |- _ =>
      apply negb_true_iff in H; rewrite H end.
    match goal with H : Nat.eqb (length (f_payload f)) 4 = true |- _ =>
      rewrite H end. reflexivity. }
  destruct (Nat.eqb (f_type f) FT_SETTINGS) eqn:Es.
  { bs. match goal with H : Nat.eqb (f_sid f) 0 = true |- _ => rewrite H end.
    cbn [negb]. unfold settings_send_ok in *. bs.
    match goal with H : (if has_flag (f_flags f) FL_ACK then _ else _) = true
      |- _ => rename H into Hack end.
    destruct (has_flag (f_flags f) FL_ACK); rewrite Hack; reflexivity. }
  destruct (Nat.eqb (f_type f) FT_PUSH_PROMISE) eqn:Epp.
  { bs. match goal with H : negb (Nat.eqb (f_sid f) 0) = true |- _ =>
      apply negb_true_iff in H; rewrite H end.
    match goal with H : Nat.leb 4 (length (f_payload f)) = true |- _ =>
      apply Nat.leb_le in H;
      rewrite (proj2 (Nat.ltb_ge _ _) H) end.
    match goal with H : padding_zero f = true |- _ =>
      rewrite (padding_zero_padded_ok f H) end. reflexivity. }
  destruct (Nat.eqb (f_type f) FT_PING) eqn:Epi.
  { bs. match goal with H : Nat.eqb (f_sid f) 0 = true |- _ => rewrite H end.
    cbn [negb].
    match goal with H : Nat.eqb (length (f_payload f)) 8 = true |- _ =>
      rewrite H end. reflexivity. }
  destruct (Nat.eqb (f_type f) FT_GOAWAY) eqn:Eg.
  { bs. match goal with H : Nat.eqb (f_sid f) 0 = true |- _ => rewrite H end.
    cbn [negb]. unfold goaway_ok in *. bs.
    match goal with H : Nat.leb 8 (length (f_payload f)) = true |- _ =>
      apply Nat.leb_le in H; rewrite (proj2 (Nat.ltb_ge _ _) H) end.
    reflexivity. }
  destruct (Nat.eqb (f_type f) FT_WINDOW_UPDATE) eqn:Ew.
  { bs. match goal with H : Nat.eqb (length (f_payload f)) 4 = true |- _ =>
      rewrite H end. cbn [negb].
    match goal with H : negb (Nat.eqb (be32 (f_payload f)) 0) = true |- _ =>
      apply negb_true_iff in H; rewrite H end. reflexivity. }
  { bs. match goal with H : negb (Nat.eqb (f_sid f) 0) = true |- _ =>
      apply negb_true_iff in H; rewrite H end. reflexivity. }
Qed.

(** ** A whole sequence

    [H2Frame.scan] also enforces §4.3's field-block continuity, which
    is not a property of one frame.  So the sender-side run carries the
    same [cont_state] and uses the same [cont_step]: a sender that
    keeps a field block contiguous and respects [send_check] on every
    frame produces a sequence the receiver accepts whole, with no
    stream errors and no connection error. *)

Fixpoint send_run_ok (st : sendstate) (stm : sstate) (cs : cont_state)
  (fs : list frame) : bool :=
  match fs with
  | [] => true
  | f :: fs' =>
      match cont_step cs f with
      | None => false
      | Some cs' => send_check st stm f 2 && send_run_ok st stm cs' fs'
      end
  end.

Theorem send_check_run_clean st stm cs fs :
  send_run_ok st stm cs fs = true ->
  scan (ss_max_frame st) cs fs = (fs, [], None).
Proof.
  revert cs. induction fs as [|f fs' IH]; cbn; intros cs H; [reflexivity|].
  destruct (cont_step cs f) as [cs'|] eqn:E; [|discriminate].
  apply andb_true_iff in H as [H1 H2].
  rewrite (send_check_accepted st stm f 2 H1).
  rewrite (IH cs' H2). reflexivity.
Qed.

(** ** The connection preface (§3.2, §3.3, §3.4)

    "Once TLS negotiation is complete, both the client and the server
    MUST send a connection preface"; the client's "MUST be followed by
    a SETTINGS frame, which MAY be empty"; the server's "consists of a
    potentially empty SETTINGS frame that MUST be the first frame the
    server sends".  So the sender's preface is the magic octets (client
    only) followed by a SETTINGS frame, and the receiving side of this
    is [H2Frame.conn_start]. *)

Definition emit_preface (r : role) (settings : bytes) : bytes :=
  match r with
  | RClient => preface ++ fr FT_SETTINGS 0 0 settings
  | RServer => fr FT_SETTINGS 0 0 settings
  end.

Theorem client_preface_accepted :
  conn_start 16384 (emit_preface RClient [])
  = KOk [mkFrame FT_SETTINGS 0 0 []] [].
Proof. vm_compute. reflexivity. Qed.

(** And with settings in it, which is the usual case. *)
Theorem client_preface_with_settings_accepted :
  conn_start 16384 (emit_preface RClient (sent 2 0))
  = KOk [mkFrame FT_SETTINGS 0 0 (sent 2 0)] [].
Proof. vm_compute. reflexivity. Qed.

(** §3.4: the magic octets are not optional for a client.  A server's
    preface read as a client's is not even long enough to judge, which
    is [KIncomplete] -- the point being that a sender cannot leave them
    out and have the peer carry on. *)
Theorem server_preface_is_not_a_client_preface :
  conn_start 16384 (emit_preface RServer []) = KIncomplete.
Proof. vm_compute. reflexivity. Qed.

(** ** Examples *)

Definition st_cl := ss0 RClient.
Definition st_sv := ss0 RServer.

Definition dframe (sid n : nat) : frame :=
  mkFrame FT_DATA 0 sid (repeat x00 n).

(** A DATA frame inside the window. *)
Example ex_send_data : send_check st_cl StOpen (dframe 1 6) 2 = true.
Proof. vm_compute. reflexivity. Qed.

(** §5.2.1: beyond the window it may not be sent. *)
Example ex_send_data_over_window :
  send_check (mkSendState RClient 16384 true None 1 None [] [] 4 [(1, 4%Z)] 0)
    StOpen (dframe 1 6) 2 = false.
Proof. vm_compute. reflexivity. Qed.

(** §6.9.1: an empty DATA frame with END_STREAM may be sent with no
    window left. *)
Example ex_send_empty_data :
  send_check (mkSendState RClient 16384 true None 1 None [] [] 0 [(1, 0%Z)] 0)
    StOpen (mkFrame FT_DATA FL_END_STREAM 1 []) 2 = true.
Proof. vm_compute. reflexivity. Qed.

(** §4.1: a flag the type does not define may not be set. *)
Example ex_send_undefined_flag :
  send_check st_cl StOpen (mkFrame FT_DATA 2 1 [x00]) 2 = false.
Proof. vm_compute. reflexivity. Qed.

Example ex_send_defined_flag :
  send_check st_cl StOpen (mkFrame FT_DATA FL_END_STREAM 1 [x00]) 2 = true.
Proof. vm_compute. reflexivity. Qed.

(** §6.1: padding must be zero. *)
Example ex_send_padding_nonzero :
  send_check st_cl StOpen (mkFrame FT_DATA FL_PADDED 1 [x01; x61; x01]) 2
  = false.
Proof. vm_compute. reflexivity. Qed.

Example ex_send_padding_zero :
  send_check st_cl StOpen (mkFrame FT_DATA FL_PADDED 1 [x01; x61; x00]) 2
  = true.
Proof. vm_compute. reflexivity. Qed.

(** §6.4: no RST_STREAM on an idle stream, and none in answer to one. *)
Example ex_send_rst_idle :
  send_check st_cl StIdle (mkFrame FT_RST_STREAM 0 1 [x00; x00; x00; x00]) 2
  = false.
Proof. vm_compute. reflexivity. Qed.

Example ex_send_rst_after_rst :
  send_check (mkSendState RClient 16384 true None 1 None [1] [] 65535 [] 0)
    StOpen (mkFrame FT_RST_STREAM 0 1 [x00; x00; x00; x00]) 2 = false.
Proof. vm_compute. reflexivity. Qed.

(** §6.4: after the peer resets a stream, only PRIORITY may follow. *)
Example ex_send_after_reset :
  (send_check (mkSendState RClient 16384 true None 1 None [1] [] 65535 [] 0)
     StOpen (dframe 1 1) 2,
   send_check (mkSendState RClient 16384 true None 1 None [1] [] 65535 [] 0)
     StOpen (mkFrame FT_PRIORITY 0 1 (repeat x00 5)) 2)
  = (false, true).
Proof. vm_compute. reflexivity. Qed.

(** §5.1.2: the peer's concurrency limit. *)
Example ex_send_over_limit :
  send_check (mkSendState RClient 16384 true (Some 1) 1 None [] [] 65535 [] 0)
    StIdle (mkFrame FT_HEADERS FL_END_HEADERS 3 [x82]) 2 = false.
Proof. vm_compute. reflexivity. Qed.

(** §8.4.1: a client may not push. *)
Example ex_client_cannot_push :
  send_check st_cl StOpen
    (mkFrame FT_PUSH_PROMISE FL_END_HEADERS 1 [x00; x00; x00; x02]) 2 = false.
Proof. vm_compute. reflexivity. Qed.

(** §6.6: a server may, on an open stream, with push enabled. *)
Example ex_server_can_push :
  send_check st_sv StOpen
    (mkFrame FT_PUSH_PROMISE FL_END_HEADERS 1 [x00; x00; x00; x02]) 2 = true.
Proof. vm_compute. reflexivity. Qed.

(** §6.6: not when the peer has switched push off. *)
Example ex_server_push_disabled :
  send_check (mkSendState RServer 16384 false None 1 None [] [] 65535 [] 0)
    StOpen (mkFrame FT_PUSH_PROMISE FL_END_HEADERS 1 [x00; x00; x00; x02]) 2
  = false.
Proof. vm_compute. reflexivity. Qed.

(** §6.5.2: a server may not advertise SETTINGS_ENABLE_PUSH = 1. *)
Example ex_server_enable_push_one :
  send_check st_sv StIdle (mkFrame FT_SETTINGS 0 0 (sent 2 1)) 2 = false.
Proof. vm_compute. reflexivity. Qed.

Example ex_server_enable_push_zero :
  send_check st_sv StIdle (mkFrame FT_SETTINGS 0 0 (sent 2 0)) 2 = true.
Proof. vm_compute. reflexivity. Qed.

(** §6.8: the last stream identifier in a GOAWAY may not increase. *)
Example ex_goaway_increase :
  send_check (mkSendState RClient 16384 true None 1 (Some 3) [] [] 65535 [] 0)
    StIdle (mkFrame FT_GOAWAY 0 0
              [x00; x00; x00; x00; x00; x00; x00; x05]) 2 = false.
Proof. vm_compute. reflexivity. Qed.

Example ex_goaway_same :
  send_check (mkSendState RClient 16384 true None 1 (Some 3) [] [] 65535 [] 0)
    StIdle (mkFrame FT_GOAWAY 0 0
              [x00; x00; x00; x00; x00; x00; x00; x03]) 2 = true.
Proof. vm_compute. reflexivity. Qed.

(** A sequence: HEADERS, CONTINUATION, DATA.  [send_check_run_clean]
    says the receiver takes all three, and here it is computed. *)
Example ex_send_sequence :
  let fs := [mkFrame FT_HEADERS 0 1 [x82];
             mkFrame FT_CONTINUATION FL_END_HEADERS 1 [x84];
             mkFrame FT_DATA FL_END_STREAM 1 [x61]] in
  (send_run_ok st_cl StOpen CNone fs, scan 16384 CNone fs)
  = (true, (fs, [], None)).
Proof. vm_compute. reflexivity. Qed.

(** §4.3: a field block the sender breaks apart is refused by its own
    check, before it ever reaches the peer. *)
Example ex_send_broken_block :
  send_run_ok st_cl StOpen CNone
    [mkFrame FT_HEADERS 0 1 [x82];
     mkFrame FT_DATA 0 1 [x61];
     mkFrame FT_CONTINUATION FL_END_HEADERS 1 [x84]] = false.
Proof. vm_compute. reflexivity. Qed.
