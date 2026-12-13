(** * HTTP/2 frame layer, all ten frame types (H2-S1)

    Stage H2-S1 of [docs/h2-requirements.md].  [theories/H2Wire.v] decodes
    the frame sequence and assembles one stream's message, but it only
    knows DATA, HEADERS and CONTINUATION and it does not distinguish
    error kinds: everything that is not an accept is [AConnErr].  This
    file keeps that decoder -- frame boundaries are fixed by the length
    prefixes, which is the content of [H2Wire.frames_limit_irrelevant]
    and does not change here -- and adds what S1 owes:

    - the error codes of RFC 9113 §7, with unknown codes carrying no
      special behaviour ([err_unknown_no_special], §7);
    - a per-type structural check for all ten frame types of §6: stream
      identifier, length limits, padding length ([frame_check]);
    - the classification of §4.2: a frame-size error is a connection
      error exactly for a frame carrying a field block, for SETTINGS, and
      for a frame on stream 0, and a stream error otherwise
      ([size_verdict]);
    - the contiguity rule of §4.3 for *every* frame type, so that an
      extension frame in the middle of a field block is a connection
      error (§5.5) just as a known one is ([scan_contiguous]);
    - the client connection preface of §3.4, including the rule that
      SETTINGS is the first frame ([conn_start]).

    The claim the stage has to make good on is that none of this moves a
    boundary: the frames a stream's message is assembled from are the
    same whatever else travels on the connection.  That is
    [accepted_known] with [scan_mono] for the limit, and
    [ex_noise_is_transparent] computes it on a connection carrying
    SETTINGS, PING, PRIORITY, WINDOW_UPDATE and an unknown frame type
    around the request. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes H2Wire.
Import ListNotations.

(** ** Error codes (RFC 9113 §7) *)

Inductive errcode :=
| NO_ERROR | PROTOCOL_ERROR | INTERNAL_ERROR | FLOW_CONTROL_ERROR
| SETTINGS_TIMEOUT | STREAM_CLOSED | FRAME_SIZE_ERROR | REFUSED_STREAM
| CANCEL | COMPRESSION_ERROR | CONNECT_ERROR | ENHANCE_YOUR_CALM
| INADEQUATE_SECURITY | HTTP_1_1_REQUIRED
| Unregistered (n : nat).

Definition err_nat (e : errcode) : nat :=
  match e with
  | NO_ERROR => 0 | PROTOCOL_ERROR => 1 | INTERNAL_ERROR => 2
  | FLOW_CONTROL_ERROR => 3 | SETTINGS_TIMEOUT => 4 | STREAM_CLOSED => 5
  | FRAME_SIZE_ERROR => 6 | REFUSED_STREAM => 7 | CANCEL => 8
  | COMPRESSION_ERROR => 9 | CONNECT_ERROR => 10 | ENHANCE_YOUR_CALM => 11
  | INADEQUATE_SECURITY => 12 | HTTP_1_1_REQUIRED => 13
  | Unregistered n => n
  end.

Definition err_of_nat (n : nat) : errcode :=
  match n with
  | 0 => NO_ERROR | 1 => PROTOCOL_ERROR | 2 => INTERNAL_ERROR
  | 3 => FLOW_CONTROL_ERROR | 4 => SETTINGS_TIMEOUT | 5 => STREAM_CLOSED
  | 6 => FRAME_SIZE_ERROR | 7 => REFUSED_STREAM | 8 => CANCEL
  | 9 => COMPRESSION_ERROR | 10 => CONNECT_ERROR | 11 => ENHANCE_YOUR_CALM
  | 12 => INADEQUATE_SECURITY | 13 => HTTP_1_1_REQUIRED
  | _ => Unregistered n
  end.

(** RFC 9113 §7: "Unknown or unsupported error codes MUST NOT trigger any
    special behavior."  In this model that is a typing statement: an
    unregistered code is carried, not interpreted, and it is never equal
    to a registered one. *)
Theorem err_unknown_no_special n :
  14 <= n -> err_of_nat n = Unregistered n.
Proof.
  intros H. destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]]];
    try (exfalso; lia); reflexivity.
Qed.

Definition registered (e : errcode) : bool :=
  match e with Unregistered _ => false | _ => true end.

(** The fourteen codes of §7 round-trip through their wire values. *)
Theorem err_roundtrip e : registered e = true -> err_of_nat (err_nat e) = e.
Proof. destruct e; intros H; [.. | discriminate H]; reflexivity. Qed.

(** ** Frame types (RFC 9113 §6)

    [H2Wire] names the three it needs; the other seven are added here
    with the same numbering. *)

Definition FT_PRIORITY := 2.
Definition FT_RST_STREAM := 3.
Definition FT_SETTINGS := 4.
Definition FT_PUSH_PROMISE := 5.
Definition FT_PING := 6.
Definition FT_GOAWAY := 7.
Definition FT_WINDOW_UPDATE := 8.

Definition FL_ACK := 1.

(** RFC 9113 §4.1: "Implementations MUST ignore and discard frames of
    unknown types."  The registered range of this document is 0x00 to
    0x09. *)
Definition known_type (t : nat) : bool := Nat.leb t 9.

(** The three frames that carry a field block (§4.3). *)
Definition field_block_frame (t : nat) : bool :=
  Nat.eqb t FT_HEADERS || Nat.eqb t FT_PUSH_PROMISE
  || Nat.eqb t FT_CONTINUATION.

(** ** Verdicts

    One frame's outcome.  A stream error names its stream, since the
    connection survives it. *)

Inductive verdict :=
| VAccept
| VIgnore
| VStreamErr (sid : nat) (e : errcode)
| VConnErr (e : errcode).

(** RFC 9113 §4.2: "A frame size error in a frame that could alter the
    state of the entire connection MUST be treated as a connection
    error; this includes any frame carrying a field block (that is,
    HEADERS, PUSH_PROMISE, or CONTINUATION), SETTINGS, and any frame with
    a stream identifier of 0x00." *)
Definition size_verdict (f : frame) : verdict :=
  if field_block_frame (f_type f) || Nat.eqb (f_type f) FT_SETTINGS
     || Nat.eqb (f_sid f) 0
  then VConnErr FRAME_SIZE_ERROR
  else VStreamErr (f_sid f) FRAME_SIZE_ERROR.

(** §6.1, §6.2, §6.6: the padding length must be smaller than the frame
    payload, which includes the Pad Length octet itself. *)
Definition padded_ok (f : frame) : bool :=
  if has_flag (f_flags f) FL_PADDED then
    match f_payload f with
    | [] => false
    | n :: rest => Nat.leb (bnat n) (length rest)
    end
  else true.

Definition be32 (x : bytes) : nat :=
  match x with
  | [a; b; c; d] => be31 a b c d
  | _ => 0
  end.

(** The structural check of one frame against §6, with [max] standing for
    the peer's SETTINGS_MAX_FRAME_SIZE.

    The size check of §4.2 comes first, before the type is even looked
    at: a frame too large to be framed cannot be ignored as an unknown
    type.  The two MUSTs (§4.2's size error and §4.1's "ignore unknown
    types") only ever apply together here, and this order is the
    modelling choice; it is recorded rather than hidden. *)
Definition frame_check (max : nat) (f : frame) : verdict :=
  let len := length (f_payload f) in
  let sid := f_sid f in
  if Nat.ltb max len then size_verdict f
  else if negb (known_type (f_type f)) then VIgnore
  else if Nat.eqb (f_type f) FT_DATA then
    if Nat.eqb sid 0 then VConnErr PROTOCOL_ERROR
    else if padded_ok f then VAccept else VConnErr PROTOCOL_ERROR
  else if Nat.eqb (f_type f) FT_HEADERS then
    if Nat.eqb sid 0 then VConnErr PROTOCOL_ERROR
    else if padded_ok f then VAccept else VConnErr PROTOCOL_ERROR
  else if Nat.eqb (f_type f) FT_PRIORITY then
    if Nat.eqb sid 0 then VConnErr PROTOCOL_ERROR
    else if Nat.eqb len 5 then VAccept
    else VStreamErr sid FRAME_SIZE_ERROR
  else if Nat.eqb (f_type f) FT_RST_STREAM then
    if Nat.eqb sid 0 then VConnErr PROTOCOL_ERROR
    else if Nat.eqb len 4 then VAccept else VConnErr FRAME_SIZE_ERROR
  else if Nat.eqb (f_type f) FT_SETTINGS then
    if negb (Nat.eqb sid 0) then VConnErr PROTOCOL_ERROR
    else if has_flag (f_flags f) FL_ACK then
      if Nat.eqb len 0 then VAccept else VConnErr FRAME_SIZE_ERROR
    else if Nat.eqb (len mod 6) 0 then VAccept
    else VConnErr FRAME_SIZE_ERROR
  else if Nat.eqb (f_type f) FT_PUSH_PROMISE then
    if Nat.eqb sid 0 then VConnErr PROTOCOL_ERROR
    else if Nat.ltb len 4 then VConnErr FRAME_SIZE_ERROR
    else if padded_ok f then VAccept else VConnErr PROTOCOL_ERROR
  else if Nat.eqb (f_type f) FT_PING then
    if negb (Nat.eqb sid 0) then VConnErr PROTOCOL_ERROR
    else if Nat.eqb len 8 then VAccept else VConnErr FRAME_SIZE_ERROR
  else if Nat.eqb (f_type f) FT_GOAWAY then
    if negb (Nat.eqb sid 0) then VConnErr PROTOCOL_ERROR
    else if Nat.ltb len 8 then VConnErr FRAME_SIZE_ERROR else VAccept
  else if Nat.eqb (f_type f) FT_WINDOW_UPDATE then
    if negb (Nat.eqb len 4) then VConnErr FRAME_SIZE_ERROR
    else if Nat.eqb (be32 (f_payload f)) 0 then
      (** §6.9: a zero increment is a stream error, or a connection error
          on the connection flow-control window. *)
      if Nat.eqb sid 0 then VConnErr PROTOCOL_ERROR
      else VStreamErr sid PROTOCOL_ERROR
    else VAccept
  else
    (** CONTINUATION; its placement is checked by [cont_step]. *)
    if Nat.eqb sid 0 then VConnErr PROTOCOL_ERROR else VAccept.

(** ** Contiguity of field blocks (§4.3, §5.5, §6.10)

    "Field blocks MUST be transmitted as a contiguous sequence of frames,
    with no interleaved frames of any other type or from any other
    stream."  The rule applies to every frame type, extensions included
    (§5.5: "extension frames that appear in the middle of a field block
    are not permitted; these MUST be treated as a connection error"), so
    it is checked before a frame is ignored for being unknown. *)

Inductive cont_state := CNone | CExpect (sid : nat).

Definition opens_block (f : frame) : bool :=
  (Nat.eqb (f_type f) FT_HEADERS || Nat.eqb (f_type f) FT_PUSH_PROMISE)
  && negb (has_flag (f_flags f) FL_END_HEADERS).

Definition cont_step (st : cont_state) (f : frame) : option cont_state :=
  match st with
  | CNone =>
      if Nat.eqb (f_type f) FT_CONTINUATION then None
      else if opens_block f then Some (CExpect (f_sid f))
      else Some CNone
  | CExpect s =>
      if Nat.eqb (f_type f) FT_CONTINUATION && Nat.eqb (f_sid f) s then
        if has_flag (f_flags f) FL_END_HEADERS then Some CNone
        else Some (CExpect s)
      else None
  end.

(** ** Scanning a frame sequence

    Connection errors stop the connection; stream errors are collected
    and their frame is dropped; ignored frames are dropped silently. *)

Fixpoint scan (max : nat) (st : cont_state) (fs : list frame)
  : list frame * list (nat * errcode) * option errcode :=
  match fs with
  | [] => ([], [], None)
  | f :: fs' =>
      match cont_step st f with
      | None => ([], [], Some PROTOCOL_ERROR)
      | Some st' =>
          match frame_check max f with
          | VConnErr e => ([], [], Some e)
          | VIgnore => scan max st' fs'
          | VStreamErr s e =>
              let '(a, se, err) := scan max st' fs' in
              (a, (s, e) :: se, err)
          | VAccept =>
              let '(a, se, err) := scan max st' fs' in
              (f :: a, se, err)
          end
      end
  end.

(** ** The connection preface (§3.4) *)

(** "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n" *)
Definition preface : bytes :=
  [x50; x52; x49; x20; x2a; x20; x48; x54; x54; x50; x2f; x32; x2e; x30;
   x0d; x0a; x0d; x0a; x53; x4d; x0d; x0a; x0d; x0a].

Inductive conn_result :=
| KOk (accepted : list frame) (stream_errs : list (nat * errcode))
| KErr (e : errcode)
| KIncomplete.

(** A client-to-server connection, from the first octet.  §3.4: the magic
    octets, then a SETTINGS frame, which may be empty; an invalid preface
    is a connection error of type PROTOCOL_ERROR (§3.4). *)
Definition conn_start (max : nat) (x : bytes) : conn_result :=
  match take (length preface) x with
  | None => KIncomplete
  | Some (p, rest) =>
      if negb (bytes_eqb p preface) then KErr PROTOCOL_ERROR
      else match frames (fun n => Nat.leb n max) rest with
           | WIncomplete => KIncomplete
           | WErrSize => KErr FRAME_SIZE_ERROR
           | WOk fs =>
               match fs with
               | [] => KIncomplete
               | f0 :: _ =>
                   if negb (Nat.eqb (f_type f0) FT_SETTINGS)
                   then KErr PROTOCOL_ERROR
                   else match scan max CNone fs with
                        | (a, se, None) => KOk a se
                        | (_, _, Some e) => KErr e
                        end
               end
           end
  end.

(** ** What the stage owes: none of this moves a boundary *)

(** Unknown frame types never reach the layers above: whatever a sender
    puts on the connection, the frames handed on are frames this
    document defines. *)
Theorem accepted_known max st fs a se err :
  scan max st fs = (a, se, err) ->
  forall f, In f a -> known_type (f_type f) = true.
Proof.
  revert st a se err. induction fs as [|g fs' IH]; intros st a se err H.
  - cbn in H. injection H as <- _ _. intros f []; contradiction.
  - cbn in H. destruct (cont_step st g) as [st'|]; [|injection H as <- _ _;
      intros f []; contradiction].
    destruct (frame_check max g) as [| |s e|e] eqn:V.
    + destruct (scan max st' fs') as [[a' se'] err'] eqn:R.
      injection H as <- <- <-. intros f [->|Hin].
      * unfold frame_check in V.
        destruct (Nat.ltb max (length (f_payload f))).
        -- unfold size_verdict in V.
           destruct (field_block_frame (f_type f) || Nat.eqb (f_type f) FT_SETTINGS
                     || Nat.eqb (f_sid f) 0); discriminate.
        -- destruct (known_type (f_type f)) eqn:K;
           [reflexivity | cbn in V; discriminate].
      * exact (IH st' a' se' err' R f Hin).
    + exact (IH st' a se err H).
    + destruct (scan max st' fs') as [[a' se'] err'] eqn:R.
      injection H as <- <- <-. exact (IH st' a' se' err' R).
    + injection H as <- _ _. intros f []; contradiction.
Qed.

(** The contiguity invariant, as a property of the accepted list: between
    a frame that opens a field block and the CONTINUATION that ends it,
    no other frame is accepted. *)
Fixpoint contiguous (st : cont_state) (fs : list frame) : bool :=
  match fs with
  | [] => true
  | f :: fs' =>
      match cont_step st f with
      | None => false
      | Some st' => contiguous st' fs'
      end
  end.

(** A scan that reports no connection error has seen a contiguous
    sequence. *)
Theorem scan_contiguous max st fs a se :
  scan max st fs = (a, se, None) -> contiguous st fs = true.
Proof.
  revert st a se. induction fs as [|g fs' IH]; intros st a se H.
  - reflexivity.
  - cbn in H |- *. destruct (cont_step st g) as [st'|] eqn:C; [|discriminate].
    destruct (frame_check max g) as [| |s e|e] eqn:V.
    + destruct (scan max st' fs') as [[a' se'] err'] eqn:R.
      injection H as <- <- ->. exact (IH st' a' se' R).
    + exact (IH st' a se H).
    + destruct (scan max st' fs') as [[a' se'] err'] eqn:R.
      injection H as <- <- ->. exact (IH st' a' se' R).
    + discriminate.
Qed.

(** The frame-size limit is monotone: a connection that a receiver with
    the smaller limit took without a single error is taken identically by
    one with a larger limit.  So the limit cannot be used to make two
    conforming receivers disagree about the frames; it can only make one
    of them fail -- the same shape as [H2Wire.frames_limit_irrelevant]
    one level up. *)
Lemma frame_check_mono max1 max2 f :
  max1 <= max2 -> frame_check max1 f = VAccept -> frame_check max2 f = VAccept.
Proof.
  intros Hm H. unfold frame_check in H |- *.
  destruct (Nat.ltb max1 (length (f_payload f))) eqn:L1.
  - unfold size_verdict in H.
    destruct (field_block_frame (f_type f) || Nat.eqb (f_type f) FT_SETTINGS
              || Nat.eqb (f_sid f) 0); discriminate.
  - apply Nat.ltb_ge in L1.
    assert (L2 : Nat.ltb max2 (length (f_payload f)) = false)
      by (apply Nat.ltb_ge; lia).
    rewrite L2. exact H.
Qed.

Lemma frame_check_mono_ignore max1 max2 f :
  max1 <= max2 -> frame_check max1 f = VIgnore -> frame_check max2 f = VIgnore.
Proof.
  intros Hm H. unfold frame_check in H |- *.
  destruct (Nat.ltb max1 (length (f_payload f))) eqn:L1.
  - unfold size_verdict in H.
    destruct (field_block_frame (f_type f) || Nat.eqb (f_type f) FT_SETTINGS
              || Nat.eqb (f_sid f) 0); discriminate.
  - apply Nat.ltb_ge in L1.
    assert (L2 : Nat.ltb max2 (length (f_payload f)) = false)
      by (apply Nat.ltb_ge; lia).
    rewrite L2. exact H.
Qed.

Theorem scan_mono max1 max2 st fs a :
  max1 <= max2 ->
  scan max1 st fs = (a, [], None) ->
  scan max2 st fs = (a, [], None).
Proof.
  revert st a. induction fs as [|g fs' IH]; intros st a Hm H.
  - cbn in H |- *. exact H.
  - cbn in H |- *. destruct (cont_step st g) as [st'|]; [|discriminate].
    destruct (frame_check max1 g) as [| |s e|e] eqn:V.
    + rewrite (frame_check_mono max1 max2 g Hm V).
      destruct (scan max1 st' fs') as [[a' se'] err'] eqn:R.
      injection H as <- -> ->.
      rewrite (IH st' a' Hm R). reflexivity.
    + rewrite (frame_check_mono_ignore max1 max2 g Hm V).
      exact (IH st' a Hm H).
    + destruct (scan max1 st' fs') as [[a' se'] err'] eqn:R.
      injection H as _ E _. discriminate E.
    + discriminate.
Qed.

(** ** The field block as the frame layer sees it (§4.3)

    "A receiver MUST terminate the connection with a connection error of
    type COMPRESSION_ERROR if it does not decompress a field block", and
    "a decoding error in a field block MUST be treated as a connection
    error of type COMPRESSION_ERROR".  The decoder is a parameter here,
    as in [Locality.pipeline]: the clause is about what a failure costs,
    not about how HPACK works, and [theories/Hpack.v] supplies a decoder
    that fits. *)
Section FieldBlock.

  Variable decode : bytes -> option (list (bytes * bytes)).

  Definition block_verdict (b : bytes) : verdict :=
    match decode b with
    | None => VConnErr COMPRESSION_ERROR
    | Some _ => VAccept
    end.

  Theorem decode_failure_is_connection_error b :
    decode b = None -> block_verdict b = VConnErr COMPRESSION_ERROR.
  Proof. intros H. unfold block_verdict. rewrite H. reflexivity. Qed.

  (** And a decoding failure is never a stream error: it takes the
      connection down, because the HPACK state is shared. *)
  Theorem block_verdict_never_stream b s e :
    block_verdict b <> VStreamErr s e.
  Proof. unfold block_verdict. destruct (decode b); discriminate. Qed.

End FieldBlock.

(** ** Computed examples

    Frames are written as bytes and decoded by [H2Wire.frames], so these
    exercise the frame header too, not just [frame_check]. *)

Definition hdr (len t flags sid : nat) : bytes :=
  match Byte.of_nat (len / 65536), Byte.of_nat ((len / 256) mod 256),
        Byte.of_nat (len mod 256), Byte.of_nat t, Byte.of_nat flags,
        Byte.of_nat (sid mod 256) with
  | Some a, Some b, Some c, Some ty, Some fl, Some s =>
      [a; b; c; ty; fl; x00; x00; x00; s]
  | _, _, _, _, _, _ => []
  end.

Definition fr (t flags sid : nat) (payload : bytes) : bytes :=
  hdr (length payload) t flags sid ++ payload.

Definition no_max := 16384.

(** A minimal request: the preface, an empty SETTINGS, HEADERS with
    END_HEADERS and END_STREAM, one payload byte standing for the
    HPACK-encoded field section. *)
Definition c_min : bytes :=
  preface
  ++ fr FT_SETTINGS 0 0 []
  ++ fr FT_HEADERS 5 1 [x41].

Example ex_min_ok :
  match conn_start no_max c_min with
  | KOk a se => (Nat.eqb (length a) 2, se)
  | _ => (false, [])
  end = (true, []).
Proof. vm_compute. reflexivity. Qed.

(** The same request with noise around it: PING, PRIORITY,
    WINDOW_UPDATE, and a frame of an unregistered type 0x0b.  The frames
    that reach the layers above are the same two, in the same order: the
    noise is dropped, nothing is re-framed. *)
Definition c_noise : bytes :=
  preface
  ++ fr FT_SETTINGS 0 0 []
  ++ fr 11 0 1 [x99; x99]                      (** unregistered type *)
  ++ fr FT_PING 0 0 [x00; x00; x00; x00; x00; x00; x00; x00]
  ++ fr FT_HEADERS 5 1 [x41]
  ++ fr FT_PRIORITY 0 1 [x00; x00; x00; x00; x10]
  ++ fr FT_WINDOW_UPDATE 0 1 [x00; x00; x00; x40].

(** The frames that carry message content: everything the layers above
    [H2Frame] look at. *)
Definition msg_frames (fs : list frame) : list frame :=
  filter (fun f => field_block_frame (f_type f) || Nat.eqb (f_type f) FT_DATA)
         fs.

Definition frame_eqb (f g : frame) : bool :=
  Nat.eqb (f_type f) (f_type g) && Nat.eqb (f_flags f) (f_flags g)
  && Nat.eqb (f_sid f) (f_sid g) && bytes_eqb (f_payload f) (f_payload g).

Fixpoint frames_eqb (fs gs : list frame) : bool :=
  match fs, gs with
  | [], [] => true
  | f :: fs', g :: gs' => frame_eqb f g && frames_eqb fs' gs'
  | _, _ => false
  end.

Example ex_noise_is_transparent :
  match conn_start no_max c_min, conn_start no_max c_noise with
  | KOk a1 _, KOk a2 _ => frames_eqb (msg_frames a1) (msg_frames a2)
  | _, _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** §6.3: a PRIORITY frame of the wrong length is a *stream* error, not a
    connection error -- the connection goes on and the other frames are
    still delivered. *)
Example ex_priority_stream_error :
  match conn_start no_max
          (preface ++ fr FT_SETTINGS 0 0 []
           ++ fr FT_PRIORITY 0 1 [x00; x00; x00; x00]
           ++ fr FT_HEADERS 5 1 [x41]) with
  | KOk a se => (Nat.eqb (length a) 2, se)
  | _ => (false, [])
  end = (true, [(1, FRAME_SIZE_ERROR)]).
Proof. vm_compute. reflexivity. Qed.

(** §6.4: the same mistake in RST_STREAM is a connection error, because
    §4.2 puts a frame-size error in a frame that can alter connection
    state on the connection. *)
Example ex_rst_conn_error :
  conn_start no_max
    (preface ++ fr FT_SETTINGS 0 0 []
     ++ fr FT_RST_STREAM 0 1 [x00; x00; x00])
  = KErr FRAME_SIZE_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** §6.1: DATA on stream 0 is a connection error. *)
Example ex_data_stream_zero :
  conn_start no_max
    (preface ++ fr FT_SETTINGS 0 0 [] ++ fr FT_DATA 0 0 [x41])
  = KErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** §6.10: a CONTINUATION with nothing to continue is a connection
    error. *)
Example ex_stray_continuation :
  conn_start no_max
    (preface ++ fr FT_SETTINGS 0 0 [] ++ fr FT_CONTINUATION 4 1 [x41])
  = KErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** §5.5: an extension frame inside a field block is a connection error,
    even though the same frame is ignored outside one.  This is the one
    place where "ignore unknown types" does not apply, and the pair of
    examples is the difference. *)
Example ex_extension_inside_block :
  conn_start no_max
    (preface ++ fr FT_SETTINGS 0 0 []
     ++ fr FT_HEADERS 0 1 [x41]            (** no END_HEADERS *)
     ++ fr 11 0 1 [x99]
     ++ fr FT_CONTINUATION 4 1 [x42])
  = KErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example ex_extension_outside_block :
  match conn_start no_max
          (preface ++ fr FT_SETTINGS 0 0 []
           ++ fr 11 0 1 [x99]
           ++ fr FT_HEADERS 0 1 [x41]
           ++ fr FT_CONTINUATION 4 1 [x42]) with
  | KOk a se => (Nat.eqb (length a) 3, se)
  | _ => (false, [])
  end = (true, []).
Proof. vm_compute. reflexivity. Qed.

(** §3.4: the preface is required, and SETTINGS has to be the first
    frame after it. *)
(** An HTTP/1.1 request sent to an HTTP/2 endpoint: 25 octets, so the
    preface can be read and found wrong. *)
Definition h1_request : bytes :=
  [x47; x45; x54; x20; x2f; x20; x48; x54; x54; x50; x2f; x31; x2e; x31;
   x0d; x0a; x48; x6f; x73; x74; x3a; x20; x61; x0d; x0a].

Example ex_no_preface : conn_start no_max h1_request = KErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** Fewer octets than the preface is not an error: a receiver reading a
    stream has not seen enough to judge.  This is the frame-layer
    counterpart of [Stream.SWait] in the HTTP/1.1 model. *)
Example ex_short_is_incomplete :
  conn_start no_max (fr FT_SETTINGS 0 0 []) = KIncomplete.
Proof. vm_compute. reflexivity. Qed.

Example ex_settings_not_first :
  conn_start no_max (preface ++ fr FT_HEADERS 5 1 [x41])
  = KErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** §6.9: a WINDOW_UPDATE with a zero increment is a stream error on a
    stream and a connection error on the connection window. *)
Example ex_window_zero_stream :
  match conn_start no_max
          (preface ++ fr FT_SETTINGS 0 0 []
           ++ fr FT_WINDOW_UPDATE 0 1 [x00; x00; x00; x00]) with
  | KOk a se => (Nat.eqb (length a) 1, se)
  | _ => (false, [])
  end = (true, [(1, PROTOCOL_ERROR)]).
Proof. vm_compute. reflexivity. Qed.

Example ex_window_zero_conn :
  conn_start no_max
    (preface ++ fr FT_SETTINGS 0 0 []
     ++ fr FT_WINDOW_UPDATE 0 0 [x00; x00; x00; x00])
  = KErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.
