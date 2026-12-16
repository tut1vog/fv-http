(** * The HTTP/2 wire layer: frames, field blocks and one stream's message.

    Step 2 of [docs/h2-h3-design.md] §11.  The claim this file makes good
    on is §2's: in HTTP/2 the message boundaries are fixed by the length
    prefixes, so the wire-layer decision points
    ([Downgrade.H2MaxFrameSize], [Downgrade.H2PadVerify]) can only turn
    an accepted input into a rejected one -- they can never move a
    boundary.  That is [frames_limit_irrelevant], [strip_pad_irrelevant]
    and [assemble_profile_free] below, and it is what makes the whole
    downgrade risk live in the translation layer rather than here.

    Scope: the request direction, one connection, no HPACK (a field
    block is kept as the bytes it was assembled from; see
    [docs/h2-h3-design.md] §5 for why the no-smuggling query does not
    need HPACK's semantics), no server push, no CONNECT. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes.
Import ListNotations.

(** ** Frames (RFC 9113 §4.1)
    A frame header is 9 bytes: a 24-bit length, an 8-bit type, 8 bits of
    flags, a reserved bit and a 31-bit stream identifier. *)

Definition be24 (a b c : byte) : nat :=
  bnat a * 65536 + bnat b * 256 + bnat c.

(** The reserved bit is ignored on receipt (RFC 9113 §4.1). *)
Definition be31 (a b c d : byte) : nat :=
  (bnat a mod 128) * 16777216 + bnat b * 65536 + bnat c * 256 + bnat d.

Record frame := mkFrame {
  f_type : nat;
  f_flags : nat;
  f_sid : nat;
  f_payload : bytes;
}.

Definition FT_DATA := 0.
Definition FT_HEADERS := 1.
Definition FT_CONTINUATION := 9.

Definition FL_END_STREAM := 1.
Definition FL_END_HEADERS := 4.
Definition FL_PADDED := 8.
Definition FL_PRIORITY := 32.

(** Flags are a bitmask; [has_flag] tests one bit without needing a
    bitwise library: the flag values used here are powers of two. *)
Definition has_flag (flags f : nat) : bool := Nat.odd (flags / f).

Fixpoint take (n : nat) (x : bytes) : option (bytes * bytes) :=
  match n, x with
  | 0, _ => Some ([], x)
  | S n', b :: x' =>
      match take n' x' with
      | Some (u, r) => Some (b :: u, r)
      | None => None
      end
  | S _, [] => None
  end.

Lemma take_length n x u r : take n x = Some (u, r) -> length u = n /\ x = u ++ r.
Proof.
  revert x u r. induction n as [|n IH]; intros x u r H.
  - simpl in H. injection H as E1 E2. subst. split; reflexivity.
  - destruct x as [|b x']; [discriminate|]. simpl in H.
    destruct (take n x') as [[u' r']|] eqn:E; [|discriminate].
    injection H as E1 E2. subst u r. destruct (IH x' u' r' E) as [Hl Hx].
    split; [simpl; f_equal; exact Hl | simpl; f_equal; exact Hx].
Qed.

Lemma take_shorter n x u r : take n x = Some (u, r) -> length r <= length x.
Proof.
  intros H. destruct (take_length n x u r H) as [_ ->].
  rewrite length_app. lia.
Qed.

(** ** Decoding a byte stream into frames
    [ok] is the receiver's frame-size limit: [ok len = true] iff a frame
    payload of that length is accepted (RFC 9113 §4.2, the
    [SETTINGS_MAX_FRAME_SIZE] decision point).  It is the only parameter
    of this layer. *)
Inductive wire_result :=
| WOk (fs : list frame)
| WErrSize                 (** FRAME_SIZE_ERROR, a connection error *)
| WIncomplete.             (** fewer bytes than the current frame needs *)

Fixpoint frames_fuel (ok : nat -> bool) (fuel : nat) (x : bytes) : wire_result :=
  match fuel with
  | 0 => WIncomplete
  | S fuel' =>
      match x with
      | [] => WOk []
      | a :: b :: c :: ty :: fl :: s1 :: s2 :: s3 :: s4 :: rest =>
          let len := be24 a b c in
          if negb (ok len) then WErrSize
          else
            match take len rest with
            | None => WIncomplete
            | Some (pl, rest') =>
                match frames_fuel ok fuel' rest' with
                | WOk fs =>
                    WOk (mkFrame (bnat ty) (bnat fl) (be31 s1 s2 s3 s4) pl :: fs)
                | r => r
                end
            end
      | _ => WIncomplete
      end
  end.

Definition frames (ok : nat -> bool) (x : bytes) : wire_result :=
  frames_fuel ok (S (length x)) x.

(** The frame limit cannot move a boundary: two receivers with different
    limits that both accept the same bytes decode the same frames.  This
    is the HTTP/2 counterpart of [Ambiguity.req_unique], and unlike that
    proof it is immediate -- which is exactly the point. *)
Lemma frames_fuel_limit_irrelevant ok1 ok2 fuel :
  forall x fs1 fs2,
    frames_fuel ok1 fuel x = WOk fs1 ->
    frames_fuel ok2 fuel x = WOk fs2 ->
    fs1 = fs2.
Proof.
  induction fuel as [|fuel IH]; intros x fs1 fs2 H1 H2; [discriminate|].
  cbn [frames_fuel] in H1, H2.
  destruct x as [|a [|b [|c [|ty [|fl [|s1 [|s2 [|s3 [|s4 rest]]]]]]]]];
    try discriminate.
  - injection H1 as <-. injection H2 as <-. reflexivity.
  - destruct (ok1 (be24 a b c)) eqn:O1; [|discriminate].
    destruct (ok2 (be24 a b c)) eqn:O2; [|discriminate].
    cbn [negb] in H1, H2.
    destruct (take (be24 a b c) rest) as [[pl rest']|] eqn:T; [|discriminate].
    destruct (frames_fuel ok1 fuel rest') as [g1| |] eqn:E1; try discriminate.
    destruct (frames_fuel ok2 fuel rest') as [g2| |] eqn:E2; try discriminate.
    injection H1 as <-. injection H2 as <-.
    f_equal. apply (IH rest' g1 g2 E1 E2).
Qed.

Theorem frames_limit_irrelevant ok1 ok2 x fs1 fs2 :
  frames ok1 x = WOk fs1 -> frames ok2 x = WOk fs2 -> fs1 = fs2.
Proof. apply frames_fuel_limit_irrelevant. Qed.

(** In particular the frames of an accepted input are those of a
    receiver with no limit at all. *)
Definition no_limit : nat -> bool := fun _ => true.

Lemma frames_fuel_no_limit ok fuel :
  forall x fs, frames_fuel ok fuel x = WOk fs -> frames_fuel no_limit fuel x = WOk fs.
Proof.
  induction fuel as [|fuel IH]; intros x fs H; [discriminate|].
  cbn [frames_fuel] in H |- *.
  destruct x as [|a [|b [|c [|ty [|fl [|s1 [|s2 [|s3 [|s4 rest]]]]]]]]];
    try discriminate; [exact H|].
  destruct (ok (be24 a b c)) eqn:O; cbn [negb] in H; [|discriminate].
  assert (Hn : no_limit (be24 a b c) = true) by reflexivity.
  rewrite Hn. cbn [negb].
  destruct (take (be24 a b c) rest) as [[pl rest']|] eqn:T; [|discriminate].
  destruct (frames_fuel ok fuel rest') as [g| |] eqn:E1; try discriminate.
  rewrite (IH rest' g E1). exact H.
Qed.

Corollary frames_no_limit ok x fs :
  frames ok x = WOk fs -> frames no_limit x = WOk fs.
Proof. apply frames_fuel_no_limit. Qed.

(** ** Padding (RFC 9113 §6.1, §6.2)
    With the PADDED flag the payload starts with a Pad Length byte.
    Padding octets MUST be zero when sent; a receiver "is not obligated
    to verify padding but MAY treat non-zero padding as a connection
    error" -- the [H2PadVerify] decision point, [verify] here. *)
Definition all_zero (u : bytes) : bool := forallb (fun b => Nat.eqb (bnat b) 0) u.

Definition strip_pad (verify : bool) (padded : bool) (pl : bytes)
  : option bytes :=
  if padded then
    match pl with
    | [] => None                      (** PADDED with an empty payload *)
    | n :: rest =>
        if length rest <? bnat n then None
        else
          match take (length rest - bnat n) rest with
          | None => None
          | Some (content, pad) =>
              if verify && negb (all_zero pad) then None else Some content
          end
    end
  else Some pl.

(** Pad verification can only reject: two receivers that both accept a
    payload see the same content. *)
Theorem strip_pad_irrelevant v1 v2 padded pl u1 u2 :
  strip_pad v1 padded pl = Some u1 ->
  strip_pad v2 padded pl = Some u2 ->
  u1 = u2.
Proof.
  unfold strip_pad. destruct padded.
  - destruct pl as [|n rest]; [discriminate|].
    destruct (length rest <? bnat n); [discriminate|].
    destruct (take (length rest - bnat n) rest) as [[content pad]|];
      [|discriminate].
    destruct (v1 && negb (all_zero pad)); [discriminate|].
    destruct (v2 && negb (all_zero pad)); [discriminate|].
    intros H1 H2. injection H1 as <-. injection H2 as <-. reflexivity.
  - intros H1 H2. injection H1 as <-. injection H2 as <-. reflexivity.
Qed.

(** ** Field blocks (RFC 9113 §8.1)
    A field block is a HEADERS frame followed by zero or more
    CONTINUATION frames of the same stream, up to END_HEADERS.  "Other
    frames (from any stream) MUST NOT occur between the HEADERS frame
    and any CONTINUATION frames that might follow", so anything else
    there is a connection error. *)

Record block := mkBlock {
  b_sid : nat;
  b_raw : bytes;            (** the field block, HPACK-encoded *)
  b_end_stream : bool;
}.

Inductive unit_ :=            (** one step of the connection *)
| UBlock (b : block)
| UData (sid : nat) (payload : bytes) (end_stream : bool)
| UOther (sid : nat) (ty : nat).   (** SETTINGS, WINDOW_UPDATE, ... *)

Inductive glue_result :=
| GOk (us : list unit_)
| GConnErr                    (** PROTOCOL_ERROR on the connection *)
| GTrunc.                     (** the field block is not finished yet *)

(** Collect CONTINUATION frames of [sid] until END_HEADERS. *)
Fixpoint continuation (sid : nat) (acc : bytes) (fs : list frame)
  : option (bytes * list frame) :=
  match fs with
  | [] => None
  | f :: fs' =>
      if negb (Nat.eqb (f_type f) FT_CONTINUATION)
         || negb (Nat.eqb (f_sid f) sid)
      then None
      else
        let acc' := acc ++ f_payload f in
        if has_flag (f_flags f) FL_END_HEADERS then Some (acc', fs')
        else continuation sid acc' fs'
  end.

Lemma continuation_shorter sid acc fs raw rest :
  continuation sid acc fs = Some (raw, rest) -> length rest < length fs.
Proof.
  revert acc raw rest. induction fs as [|f fs IH]; intros acc raw rest H;
    [discriminate|].
  cbn [continuation] in H.
  destruct (negb (Nat.eqb (f_type f) FT_CONTINUATION)
            || negb (Nat.eqb (f_sid f) sid)); [discriminate|].
  destruct (has_flag (f_flags f) FL_END_HEADERS).
  - injection H as _ <-. simpl. lia.
  - specialize (IH (acc ++ f_payload f) raw rest H). simpl. lia.
Qed.

(** §6.2: a HEADERS frame with the PRIORITY flag carries "Exclusive",
    "Stream Dependency" (4 octets together) and "Weight" (1 octet)
    before the field block fragment, inside the padding.  They are not
    part of the field block, so they are removed after the padding and
    before HPACK sees the fragment.  A frame too short to hold them is a
    frame size error, a connection error for a frame that carries a
    field block (§4.2). *)
Definition strip_prio (prio : bool) (pl : bytes) : option bytes :=
  if prio then
    match take 5 pl with
    | Some (_, rest) => Some rest
    | None => None
    end
  else Some pl.

Definition strip_headers (verify : bool) (flags : nat) (pl : bytes) : option bytes :=
  match strip_pad verify (has_flag flags FL_PADDED) pl with
  | None => None
  | Some r => strip_prio (has_flag flags FL_PRIORITY) r
  end.

Lemma strip_headers_irrelevant v1 v2 flags pl r1 r2 :
  strip_headers v1 flags pl = Some r1 -> strip_headers v2 flags pl = Some r2 -> r1 = r2.
Proof.
  unfold strip_headers.
  destruct (strip_pad v1 _ pl) as [a1|] eqn:P1; [|discriminate].
  destruct (strip_pad v2 _ pl) as [a2|] eqn:P2; [|discriminate].
  assert (a1 = a2) as <- by (eapply strip_pad_irrelevant; eassumption).
  congruence.
Qed.

(** [fuel] bounds the number of units; [length fs] is always enough,
    since every unit consumes at least one frame. *)
Fixpoint glue_fuel (verify : bool) (fuel : nat) (fs : list frame)
  : glue_result :=
  match fuel with
  | 0 => GTrunc
  | S fuel' =>
  match fs with
  | [] => GOk []
  | f :: fs' =>
      if Nat.eqb (f_type f) FT_HEADERS then
        match strip_headers verify (f_flags f) (f_payload f) with
        | None => GConnErr
        | Some raw0 =>
            let es := has_flag (f_flags f) FL_END_STREAM in
            if has_flag (f_flags f) FL_END_HEADERS then
              match glue_fuel verify fuel' fs' with
              | GOk us => GOk (UBlock (mkBlock (f_sid f) raw0 es) :: us)
              | r => r
              end
            else
              match continuation (f_sid f) raw0 fs' with
              | None => GTrunc
              | Some (raw, rest) =>
                  match glue_fuel verify fuel' rest with
                  | GOk us => GOk (UBlock (mkBlock (f_sid f) raw es) :: us)
                  | r => r
                  end
              end
        end
      else if Nat.eqb (f_type f) FT_CONTINUATION then
        (* a CONTINUATION outside a field block *)
        GConnErr
      else if Nat.eqb (f_type f) FT_DATA then
        let padded := has_flag (f_flags f) FL_PADDED in
        match strip_pad verify padded (f_payload f) with
        | None => GConnErr
        | Some d =>
            match glue_fuel verify fuel' fs' with
            | GOk us =>
                GOk (UData (f_sid f) d (has_flag (f_flags f) FL_END_STREAM) :: us)
            | r => r
            end
        end
      else
        match glue_fuel verify fuel' fs' with
        | GOk us => GOk (UOther (f_sid f) (f_type f) :: us)
        | r => r
        end
  end
  end.

Definition glue (verify : bool) (fs : list frame) : glue_result :=
  glue_fuel verify (S (length fs)) fs.

(** Pad verification is again the only parameter, and again it can only
    reject. *)
Lemma glue_fuel_verify_irrelevant v1 v2 fuel :
  forall fs us1 us2,
    glue_fuel v1 fuel fs = GOk us1 ->
    glue_fuel v2 fuel fs = GOk us2 ->
    us1 = us2.
Proof.
  induction fuel as [|fuel IH]; intros fs us1 us2 H1 H2; [discriminate|].
  cbn [glue_fuel] in H1, H2.
  destruct fs as [|f fs].
  - injection H1 as <-. injection H2 as <-. reflexivity.
  - destruct (Nat.eqb (f_type f) FT_HEADERS).
    + destruct (strip_headers v1 (f_flags f) (f_payload f))
        as [raw1|] eqn:P1; [|discriminate].
      destruct (strip_headers v2 (f_flags f) (f_payload f))
        as [raw2|] eqn:P2; [|discriminate].
      assert (raw1 = raw2) as <- by (eapply strip_headers_irrelevant; eassumption).
      destruct (has_flag (f_flags f) FL_END_HEADERS).
      * destruct (glue_fuel v1 fuel fs) as [g1| |] eqn:E1; try discriminate.
        destruct (glue_fuel v2 fuel fs) as [g2| |] eqn:E2; try discriminate.
        injection H1 as <-. injection H2 as <-. f_equal.
        apply (IH fs g1 g2 E1 E2).
      * destruct (continuation (f_sid f) raw1 fs) as [[raw rest]|] eqn:C;
          [|discriminate].
        destruct (glue_fuel v1 fuel rest) as [g1| |] eqn:E1; try discriminate.
        destruct (glue_fuel v2 fuel rest) as [g2| |] eqn:E2; try discriminate.
        injection H1 as <-. injection H2 as <-. f_equal.
        apply (IH rest g1 g2 E1 E2).
    + destruct (Nat.eqb (f_type f) FT_CONTINUATION); [discriminate|].
      destruct (Nat.eqb (f_type f) FT_DATA).
      * destruct (strip_pad v1 (has_flag (f_flags f) FL_PADDED) (f_payload f))
          as [d1|] eqn:P1; [|discriminate].
        destruct (strip_pad v2 (has_flag (f_flags f) FL_PADDED) (f_payload f))
          as [d2|] eqn:P2; [|discriminate].
        assert (d1 = d2) as <- by (eapply strip_pad_irrelevant; eassumption).
        destruct (glue_fuel v1 fuel fs) as [g1| |] eqn:E1; try discriminate.
        destruct (glue_fuel v2 fuel fs) as [g2| |] eqn:E2; try discriminate.
        injection H1 as <-. injection H2 as <-. f_equal.
        apply (IH fs g1 g2 E1 E2).
      * destruct (glue_fuel v1 fuel fs) as [g1| |] eqn:E1; try discriminate.
        destruct (glue_fuel v2 fuel fs) as [g2| |] eqn:E2; try discriminate.
        injection H1 as <-. injection H2 as <-. f_equal.
        apply (IH fs g1 g2 E1 E2).
Qed.

Theorem glue_verify_irrelevant v1 v2 fs us1 us2 :
  glue v1 fs = GOk us1 -> glue v2 fs = GOk us2 -> us1 = us2.
Proof. apply glue_fuel_verify_irrelevant. Qed.

(** ** One stream's message (RFC 9113 §8.1)
    A message is one field block (the header section), zero or more DATA
    payloads, and optionally a second field block carrying trailers,
    which must be the one that ends the stream. *)

Record h2msg := mkH2Msg {
  m_header : bytes;             (** HPACK-encoded header section *)
  m_data : list bytes;          (** DATA payloads, in order *)
  m_trailer : option bytes;     (** HPACK-encoded trailer section *)
}.

Inductive asm_result :=
| AOk (m : h2msg)
| AMalformed                    (** stream error of type PROTOCOL_ERROR *)
| AConnErr                      (** DATA before any HEADERS *)
| AOpen.                        (** END_STREAM not seen yet *)

Definition unit_sid_is (sid : nat) (u : unit_) : bool :=
  match u with
  | UBlock b => Nat.eqb (b_sid b) sid
  | UData s _ _ => Nat.eqb s sid
  | UOther _ _ => false
  end.

(** Frames of other streams are interleaved freely (RFC 9113 §5.1), and
    connection-level frames carry no message content, so a stream's
    message is read off its own units. *)
Definition of_stream (sid : nat) (us : list unit_) : list unit_ :=
  filter (unit_sid_is sid) us.

Fixpoint asm_tail (hdr : bytes) (acc : list bytes) (us : list unit_)
  : asm_result :=
  match us with
  | [] => AOpen
  | UData _ d es :: us' =>
      if es then
        match us' with
        | [] => AOk (mkH2Msg hdr (acc ++ [d]) None)
        | _ => AMalformed            (** anything after END_STREAM *)
        end
      else asm_tail hdr (acc ++ [d]) us'
  | UBlock b :: us' =>
      (* RFC 9113 §8.1: a HEADERS frame without END_STREAM after the one
         that opens the request is malformed; with END_STREAM it is the
         trailer section. *)
      if b_end_stream b then
        match us' with
        | [] => AOk (mkH2Msg hdr acc (Some (b_raw b)))
        | _ => AMalformed
        end
      else AMalformed
  | UOther _ _ :: us' => asm_tail hdr acc us'
  end.

Definition assemble (sid : nat) (us : list unit_) : asm_result :=
  match of_stream sid us with
  | [] => AOpen
  | UBlock b :: rest =>
      if b_end_stream b then
        match rest with
        | [] => AOk (mkH2Msg (b_raw b) [] None)
        | _ => AMalformed
        end
      else asm_tail (b_raw b) [] rest
  | _ => AConnErr
  end.

(** ** The wire layer leaves no freedom about message content
    Two receivers that differ in both wire-layer decision points -- the
    frame-size limit and padding verification -- and that both accept the
    same bytes, read exactly the same message off a stream.  So in HTTP/2
    there is no counterpart of the HTTP/1.1 question "where does this
    message end": the answer is fixed by the length prefixes, and the
    decision points can only reject.  [docs/h2-h3-design.md] §2, §3. *)
Theorem assemble_profile_free ok1 ok2 v1 v2 x sid fs1 fs2 us1 us2 m1 m2 :
  frames ok1 x = WOk fs1 -> glue v1 fs1 = GOk us1 -> assemble sid us1 = AOk m1 ->
  frames ok2 x = WOk fs2 -> glue v2 fs2 = GOk us2 -> assemble sid us2 = AOk m2 ->
  m1 = m2.
Proof.
  intros F1 G1 A1 F2 G2 A2.
  assert (fs1 = fs2) as <- by (eapply frames_limit_irrelevant; eassumption).
  assert (us1 = us2) as <- by (eapply glue_verify_irrelevant; eassumption).
  rewrite A1 in A2. injection A2 as <-. reflexivity.
Qed.

(** The same statement for the whole connection rather than one stream:
    the decoded unit sequence is a function of the bytes alone. *)
Theorem units_profile_free ok1 ok2 v1 v2 x fs1 fs2 us1 us2 :
  frames ok1 x = WOk fs1 -> glue v1 fs1 = GOk us1 ->
  frames ok2 x = WOk fs2 -> glue v2 fs2 = GOk us2 ->
  us1 = us2.
Proof.
  intros F1 G1 F2 G2.
  assert (fs1 = fs2) as <- by (eapply frames_limit_irrelevant; eassumption).
  eapply glue_verify_irrelevant; eassumption.
Qed.

(** ** Two executable examples
    The model is a function, so the claims above can be checked on
    concrete bytes.  These also show the shape of the encoding used by
    the differential harness later. *)

(** HEADERS, stream 1, END_HEADERS|END_STREAM, one payload byte. *)
Definition demo_get : bytes :=
  [x00; x00; x01; x01; x05; x00; x00; x00; x01; x41].

Definition front (ok : nat -> bool) (verify : bool) (sid : nat) (x : bytes)
  : asm_result :=
  match frames ok x with
  | WOk fs =>
      match glue verify fs with
      | GOk us => assemble sid us
      | GConnErr => AConnErr
      | GTrunc => AOpen
      end
  | _ => AConnErr
  end.

Example demo_get_ok : front no_limit false 1 demo_get = AOk (mkH2Msg [x41] [] None).
Proof. vm_compute. reflexivity. Qed.

(** Padding verification rejects, it does not re-frame: HEADERS without
    END_STREAM, then a PADDED DATA frame whose padding byte is not zero. *)
Definition demo_padded : bytes :=
  [x00; x00; x01; x01; x04; x00; x00; x00; x01; x41] ++
  [x00; x00; x03; x00; x09; x00; x00; x00; x01; x01; x42; xff].

Example demo_padded_lenient :
  front no_limit false 1 demo_padded = AOk (mkH2Msg [x41] [[x42]] None).
Proof. vm_compute. reflexivity. Qed.

Example demo_padded_strict : front no_limit true 1 demo_padded = AConnErr.
Proof. vm_compute. reflexivity. Qed.

(** §6.2: HEADERS with END_STREAM|END_HEADERS|PRIORITY (0x25), payload
    = 5 priority octets then the one-byte field block.  The field block
    is the last byte alone; the priority octets never reach HPACK.  The
    same frame with fewer than 5 octets is a connection error. *)
Definition demo_prio : bytes :=
  [x00; x00; x06; x01; x25; x00; x00; x00; x01;
   x80; x00; x00; x03; x0f; x41].

Example demo_prio_stripped :
  front no_limit false 1 demo_prio = AOk (mkH2Msg [x41] [] None).
Proof. vm_compute. reflexivity. Qed.

Example demo_prio_short :
  front no_limit false 1 [x00; x00; x02; x01; x25; x00; x00; x00; x01; x80; x41] = AConnErr.
Proof. vm_compute. reflexivity. Qed.

(** Padding and priority together: Pad Length, the priority octets, the
    fragment, then the padding (§6.2 figure). *)
Example demo_prio_padded :
  front no_limit true 1
    [x00; x00; x09; x01; x2d; x00; x00; x00; x01;
     x02; x80; x00; x00; x03; x0f; x41; x00; x00]
  = AOk (mkH2Msg [x41] [] None).
Proof. vm_compute. reflexivity. Qed.
