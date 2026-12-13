(** * HTTP/2 server push (H2-S6)

    Stage H2-S6 of [docs/h2-requirements.md]: RFC 9113 §6.6's
    PUSH_PROMISE, the SETTINGS_ENABLE_PUSH rules of §6.5.2 that go with
    it, and §8.4's requirements on a promised request.  This is the
    receiving side, as everywhere else in this development: what a
    server may push is stage H2-S7.

    Two readings of §6.6 are worth settling before the definitions,
    because both look like contradictions and neither is one.

    - §6.6 says a sender may use PUSH_PROMISE only on a stream in
      "open" or "half-closed (**remote**)", and two sentences later
      that a receiver must refuse one on a stream that is neither
      "open" nor "half-closed (**local**)".  Those are the same stream
      from the two ends: the sender's remote half is the receiver's
      local half.  So the model has one condition, written from the
      receiver's side ([assoc_ok]).
    - §6.6 says a receiver "MUST treat the receipt of a PUSH_PROMISE on
      a stream that is neither open nor half-closed (local) as a
      connection error", and the next sentence says an endpoint that
      has sent RST_STREAM on the associated stream "MUST handle
      PUSH_PROMISE frames that might have been created before the
      RST_STREAM frame is received and processed" -- and §5.1 spells
      that out: "Receiving a PUSH_PROMISE frame also causes the
      promised stream to become 'reserved (remote)', even when the
      PUSH_PROMISE frame is received on a closed stream."  The specific
      rule wins, so a closed associated stream is the one state outside
      the pair that is not an error.  This is the same shape as §6.9's
      WINDOW_UPDATE exception to §5.1's "closed" MAY, handled in
      [theories/H2Flow.v]. *)

From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Downgrade H2Wire H2Frame H2State H2Msg H2Resp.
Import ListNotations.

(** ** SETTINGS_ENABLE_PUSH, from the receiving side (§6.5.2)

    "A server MUST NOT explicitly set this value to 1", and "a client
    MUST treat receipt of a SETTINGS frame with SETTINGS_ENABLE_PUSH
    set to 1 as a connection error of type PROTOCOL_ERROR."  So the
    check is role-dependent, which is why it is here and not in
    [theories/H2Settings.v]: that file holds the role-blind core of
    §6.5, and this is the client's extra restriction on it. *)

Definition enable_push_verdict (r : role) (v : Z) : verdict :=
  if Z.eqb v 1 then
    match r with
    | RClient => VConnErr PROTOCOL_ERROR   (** §6.5.2: a server said 1 *)
    | RServer => VAccept
    end
  else if Z.eqb v 0 then VAccept
  else VConnErr PROTOCOL_ERROR.            (** §6.5.2, the 0-or-1 rule *)

Theorem client_refuses_enable_push :
  enable_push_verdict RClient 1 = VConnErr PROTOCOL_ERROR.
Proof. reflexivity. Qed.

Theorem server_accepts_enable_push :
  enable_push_verdict RServer 1 = VAccept.
Proof. reflexivity. Qed.

(** ** The push profile

    §6.6's one MAY: "A receiver is not obligated to verify padding but
    MAY treat non-zero padding as a connection error of type
    PROTOCOL_ERROR."  Everything else in this file is a MUST. *)
Record pprofile := mkPProfile {
  pp_enabled : bool;          (** our own SETTINGS_ENABLE_PUSH *)
  pp_acked : bool;            (** and whether the peer has acknowledged it *)
  pp_check_padding : bool     (** §6.6's MAY *)
}.

Definition pp_default := mkPProfile true false false.
Definition pp_off_acked := mkPProfile false true false.

(** ** Where a PUSH_PROMISE may arrive (§6.6, §5.1) *)

(** The associated stream, from the receiver's side.  [StClosed] is the
    §5.1 exception discussed at the top of this file. *)
Definition assoc_ok (st : sstate) : bool :=
  match st with
  | StOpen | StHCLocal | StClosed => true
  | _ => false
  end.

(** §6.6: "The promised stream identifier MUST be a valid choice for
    the next stream sent by the sender", and a promise of an illegal
    identifier is a connection error.  The pusher is always the server,
    so a promised identifier is even, non-zero, and larger than every
    identifier the server has used before. *)
Definition promised_ok (last_pushed sid : nat) : bool :=
  Nat.eqb (Nat.modulo sid 2) 0 && negb (Nat.eqb sid 0)
  && Nat.ltb last_pushed sid.

Definition padding_ok (p : pprofile) (pad : bytes) : bool :=
  if pp_check_padding p then forallb (fun b => byte_eqb b x00) pad else true.

(** The verdict on one PUSH_PROMISE, in the order the RFC's conditions
    have to be read: who may receive one at all, then whether push was
    switched off, then the associated stream, then the promised
    identifier, then the optional padding check. *)
Definition push_verdict (p : pprofile) (r : role) (st : sstate)
  (last_pushed sid promised : nat) (pad : bytes) : verdict :=
  match r with
  | RServer => VConnErr PROTOCOL_ERROR
      (** §8.4.1: "PUSH_PROMISE frames MUST NOT be sent by the client";
          §8.4: "servers MUST treat the receipt of a PUSH_PROMISE frame
          as a connection error of type PROTOCOL_ERROR." *)
  | RClient =>
      if andb (negb (pp_enabled p)) (pp_acked p) then VConnErr PROTOCOL_ERROR
        (** §6.5.2, §6.6: push off and acknowledged *)
      else if negb (assoc_ok st) then VConnErr PROTOCOL_ERROR
      else if negb (promised_ok last_pushed promised) then VConnErr PROTOCOL_ERROR
      else if negb (padding_ok p pad) then VConnErr PROTOCOL_ERROR
      else VAccept
  end.

Theorem server_refuses_push p st l s q pad :
  push_verdict p RServer st l s q pad = VConnErr PROTOCOL_ERROR.
Proof. reflexivity. Qed.

Theorem push_off_acked_refused st l s q pad :
  push_verdict pp_off_acked RClient st l s q pad = VConnErr PROTOCOL_ERROR.
Proof. reflexivity. Qed.

(** Off but not yet acknowledged is not an error: the peer may have
    sent the promise before it saw the setting.  §6.6 makes the
    acknowledgement the condition, not the setting. *)
Theorem push_off_unacked_tolerated l q :
  promised_ok l q = true ->
  push_verdict (mkPProfile false false false) RClient StOpen l 1 q []
  = VAccept.
Proof.
  unfold push_verdict, promised_ok. cbn. intros H.
  rewrite H. reflexivity.
Qed.

(** §6.6 with §5.1: a promise on a stream this endpoint has already
    reset is handled, not refused. *)
Theorem push_after_rst_still_handled l q :
  promised_ok l q = true ->
  push_verdict pp_default RClient StClosed l 1 q [] = VAccept.
Proof.
  unfold push_verdict, pp_default. cbn. intros H. rewrite H. reflexivity.
Qed.

(** And an idle or reserved associated stream is refused, which is the
    general rule of §6.6 with the exception taken out. *)
Theorem push_on_idle_is_connection_error l s q pad :
  push_verdict pp_default RClient StIdle l s q pad
  = VConnErr PROTOCOL_ERROR.
Proof. reflexivity. Qed.

(** §6.6: an odd promised identifier is in the client's own space, so
    it is never a valid choice for the server's next stream. *)
Theorem odd_promised_refused l q :
  Nat.modulo q 2 = 1 -> promised_ok l q = false.
Proof. unfold promised_ok. intros H. rewrite H. reflexivity. Qed.

(** Reusing or going backwards in the promised identifier is refused
    too: [promised_ok] asks for a strict increase, which is §5.1.1's
    rule for new streams seen from the promise side. *)
Theorem promised_must_increase l q :
  Nat.leb q l = true -> promised_ok l q = false.
Proof.
  unfold promised_ok. intros H. apply Nat.leb_le in H.
  rewrite (proj2 (Nat.ltb_ge l q) H). apply andb_false_r.
Qed.

(** ** The promised request (§8.4, §8.4.1)

    "Promised requests MUST be safe and cacheable", "promised requests
    cannot include any content or a trailer section", and a client that
    receives one that is not safe, not cacheable, or that indicates
    content "MUST reset the promised stream with a stream error of type
    PROTOCOL_ERROR". *)

Definition get_method : bytes := [x47; x45; x54].            (** GET *)
Definition head_method : bytes := [x48; x45; x41; x44].      (** HEAD *)

(** Safe and cacheable, per RFC 9110 §9.2.1 and §9.2.3.  GET and HEAD
    are both; everything else this document can name is not, and §8.4
    warns that a method a client does not recognize lands here too:
    "this could result in the promised stream being reset if the client
    does not recognize a newly defined method as being safe." *)
Definition safe_cacheable (m : bytes) : bool :=
  bytes_eqb m get_method || bytes_eqb m head_method.

Definition no_content_promised (fs : list field) (tr : list field) : bool :=
  match filter (fun f => bytes_eqb (fst f) cl_name) fs with
  | [] => match tr with [] => true | _ => false end
  | [f] => match decimal (snd f) with
           | Some 0 => match tr with [] => true | _ => false end
           | _ => false
           end
  | _ => false
  end.

(** §8.4.1: "The header fields in PUSH_PROMISE and any subsequent
    CONTINUATION frames MUST be a valid and complete set of request
    header fields" -- which is [H2Msg.accept] on an empty body, since a
    promised request has none. *)
Definition promised_verdict (p : mprofile) (promised : nat)
  (fs : list field) : verdict :=
  match H2Msg.accept p fs [] [] with
  | None => VStreamErr promised PROTOCOL_ERROR
  | Some q =>
      if safe_cacheable (q_method q) && no_content_promised fs []
      then VAccept
      else VStreamErr promised PROTOCOL_ERROR
  end.

Theorem promised_invalid_is_stream_error p promised fs :
  H2Msg.accept p fs [] [] = None ->
  promised_verdict p promised fs = VStreamErr promised PROTOCOL_ERROR.
Proof. unfold promised_verdict. intros H. rewrite H. reflexivity. Qed.

(** An unsafe method is refused on the promised stream, not on the
    connection: §8.4's reset is a stream error, so a pushed POST costs
    one stream and not the connection. *)
Theorem unsafe_method_is_stream_error p promised fs q :
  H2Msg.accept p fs [] [] = Some q ->
  safe_cacheable (q_method q) = false ->
  promised_verdict p promised fs = VStreamErr promised PROTOCOL_ERROR.
Proof.
  unfold promised_verdict. intros H1 H2. rewrite H1, H2. reflexivity.
Qed.

(** And the promise never takes the connection down, whatever the
    request says.  Together with [push_verdict]'s connection errors
    this is the whole picture: the frame's placement is a connection
    matter, the promised request's contents are a stream matter. *)
Theorem promised_request_never_connection_error p promised fs e :
  promised_verdict p promised fs <> VConnErr e.
Proof.
  unfold promised_verdict. destruct (H2Msg.accept p fs [] []); [|discriminate].
  destruct (safe_cacheable _ && no_content_promised fs []); discriminate.
Qed.

(** ** The promised stream becomes reserved (§5.1, §6.6) *)

Definition accept_push (c : conn) (promised : nat) : conn :=
  mkConn (set_state (c_streams c) promised StResRemote) (c_last_peer c)
         (c_open c) (c_goaway c).

Theorem accept_push_reserves c promised :
  lookup_state (c_streams (accept_push c promised)) promised = StResRemote.
Proof. cbn. apply lookup_set. Qed.

(** It touches nothing else -- in particular not the associated stream,
    which is why a promise on a closed stream is harmless. *)
Theorem accept_push_leaves_others c promised sid :
  Nat.eqb promised sid = false ->
  lookup_state (c_streams (accept_push c promised)) sid
  = lookup_state (c_streams c) sid.
Proof.
  cbn. intros H. apply lookup_set_other. exact H.
Qed.

(** ** Examples *)

Definition pget (auth path : bytes) : list field :=
  [(pname PkMethod, get_method);
   (pname PkScheme, [x68; x74; x74; x70]);
   (pname PkAuthority, auth);
   (pname PkPath, path)].

Definition ppost (auth path : bytes) : list field :=
  [(pname PkMethod, [x50; x4f; x53; x54]);
   (pname PkScheme, [x68; x74; x74; x70]);
   (pname PkAuthority, auth);
   (pname PkPath, path)].

Definition mp_strict := mkMProfile VFull VFull PlSyntax true.

(** A well-formed promise on an open stream, promising stream 2. *)
Example ex_push_ok :
  push_verdict pp_default RClient StOpen 0 1 2 [] = VAccept.
Proof. vm_compute. reflexivity. Qed.

(** The same promise on stream 2 again: the identifier must increase. *)
Example ex_push_reuse :
  push_verdict pp_default RClient StOpen 2 1 2 []
  = VConnErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** An odd promised identifier is the client's space. *)
Example ex_push_odd :
  push_verdict pp_default RClient StOpen 0 1 3 []
  = VConnErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** Stream 0 is never a stream. *)
Example ex_push_zero :
  push_verdict pp_default RClient StOpen 0 1 0 []
  = VConnErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** A server that receives one. *)
Example ex_push_to_server :
  push_verdict pp_default RServer StOpen 0 1 2 []
  = VConnErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** Push switched off and acknowledged. *)
Example ex_push_disabled :
  push_verdict pp_off_acked RClient StOpen 0 1 2 []
  = VConnErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** Switched off but not yet acknowledged: the promise is in flight,
    and §6.6 makes the acknowledgement the condition. *)
Example ex_push_disabled_unacked :
  push_verdict (mkPProfile false false false) RClient StOpen 0 1 2 []
  = VAccept.
Proof. vm_compute. reflexivity. Qed.

(** §6.6's padding MAY, both ways. *)
Example ex_push_padding_ignored :
  push_verdict pp_default RClient StOpen 0 1 2 [x01] = VAccept.
Proof. vm_compute. reflexivity. Qed.

Example ex_push_padding_checked :
  push_verdict (mkPProfile true false true) RClient StOpen 0 1 2 [x01]
  = VConnErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** §5.1: a promise on a stream the client has reset is still handled. *)
Example ex_push_on_closed :
  push_verdict pp_default RClient StClosed 0 1 2 [] = VAccept.
Proof. vm_compute. reflexivity. Qed.

(** §8.4: a promised GET is accepted, a promised POST costs the
    promised stream and not the connection. *)
Example ex_promised_get :
  promised_verdict mp_strict 2 (pget [x61] [x2f]) = VAccept.
Proof. vm_compute. reflexivity. Qed.

Example ex_promised_post :
  promised_verdict mp_strict 2 (ppost [x61] [x2f])
  = VStreamErr 2 PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** A promised request that claims content. *)
Example ex_promised_with_content :
  promised_verdict mp_strict 2 (pget [x61] [x2f] ++ [(cl_name, [x33])])
  = VStreamErr 2 PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** A content-length of zero is not content. *)
Example ex_promised_zero_length :
  promised_verdict mp_strict 2 (pget [x61] [x2f] ++ [(cl_name, [x30])])
  = VAccept.
Proof. vm_compute. reflexivity. Qed.

(** The promised stream is reserved (remote) and nothing else moves. *)
Example ex_reserve :
  let c := accept_push conn0 2 in
  (lookup_state (c_streams c) 2, lookup_state (c_streams c) 1)
  = (StResRemote, StIdle).
Proof. vm_compute. reflexivity. Qed.

(** §6.5.2 from the client's side. *)
Example ex_enable_push_one :
  (enable_push_verdict RClient 1, enable_push_verdict RClient 0)
  = (VConnErr PROTOCOL_ERROR, VAccept).
Proof. vm_compute. reflexivity. Qed.
