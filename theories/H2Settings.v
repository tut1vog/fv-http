(** * HTTP/2 SETTINGS and PING (H2-S4)

    Stage H2-S4 of [docs/h2-requirements.md]: RFC 9113 §6.5's settings
    and their application order, §6.5.3's acknowledgement, §6.7's PING,
    and the two "minimal processing" obligations (§5.1's closed stream,
    §6.8 after a GOAWAY) that could not be stated before stages S1-S3
    gave them a compression state and a flow-control window to act on.

    Setting values are 32-bit, so they live in [Z] here for the same
    reason the windows in [theories/H2Flow.v] do: in this development's
    unary [nat], 16,777,215 is not a number [vm_compute] can build, and
    §6.5.2's range checks are stated against exactly that.

    One overlap in the RFC is worth naming.  §6.5 gives two rules for a
    SETTINGS frame whose payload does not divide into six-octet
    entries: the frame-layout rule ("a length other than a multiple of
    6 octets MUST be treated as a connection error of type
    FRAME_SIZE_ERROR", which is [H2Frame.frame_check]) and the general
    one ("a badly formed or incomplete SETTINGS frame MUST be treated
    as a connection error of type PROTOCOL_ERROR").  Both are MUSTs and
    they name different codes.  The model follows the specific rule, and
    [settings_never_stream_error] is the part that does not depend on
    the reading: however a SETTINGS frame fails, it fails the whole
    connection, so the two readings accept exactly the same frames and
    differ only in the code reported.  That is unlike the §5.1/§6.1
    conflict found in stage H2-S2, which changes whether one stream or
    the whole connection dies. *)

From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes H2Wire H2Frame H2Flow Hpack.
Import ListNotations.

(** ** The settings (§6.5.2) *)

Definition SET_HEADER_TABLE_SIZE : Z := 1.
Definition SET_ENABLE_PUSH : Z := 2.
Definition SET_MAX_CONCURRENT_STREAMS : Z := 3.
Definition SET_INITIAL_WINDOW_SIZE : Z := 4.
Definition SET_MAX_FRAME_SIZE : Z := 5.
Definition SET_MAX_HEADER_LIST_SIZE : Z := 6.

(** §6.5.2's bounds on SETTINGS_MAX_FRAME_SIZE: "The value advertised by
    an endpoint MUST be between this initial value and the maximum
    allowed frame size (2^24-1 or 16,777,215 octets), inclusive." *)
Definition min_frame_size : Z := 16384.
Definition max_frame_size : Z := 16777215.

Record settings := mkSettings {
  s_table : Z;
  s_push : bool;
  s_conc : option Z;          (** none advertised = unlimited *)
  s_window : Z;
  s_frame : Z;
  s_list : option Z           (** advisory, §6.5.2 *)
}.

(** The initial values of §6.5.2. *)
Definition s_default : settings :=
  mkSettings 4096 true None 65535 16384 None.

(** ** Reading a payload (§6.5)

    Six octets per entry: a 16-bit identifier and a 32-bit value.  A
    payload that does not divide evenly is "incomplete" in the sense of
    §6.5; the frame layer has already refused it on length, and this is
    the second line of defence. *)

Definition bz (b : byte) : Z := Z.of_nat (Byte.to_nat b).

Definition be16z (a b : byte) : Z := (256 * bz a + bz b)%Z.

Definition be32z (a b c d : byte) : Z :=
  (16777216 * bz a + 65536 * bz b + 256 * bz c + bz d)%Z.

Fixpoint parse_settings (x : bytes) : option (list (Z * Z)) :=
  match x with
  | [] => Some []
  | a :: b :: c :: d :: e :: f :: x' =>
      match parse_settings x' with
      | None => None
      | Some l => Some ((be16z a b, be32z c d e f) :: l)
      end
  | _ => None
  end.

(** ** Applying one setting (§6.5.2) *)

Inductive sverdict :=
| SOk (s : settings)
| SErr (e : errcode).

Definition apply_one (s : settings) (kv : Z * Z) : sverdict :=
  let (k, v) := kv in
  if Z.eqb k SET_HEADER_TABLE_SIZE then
    SOk (mkSettings v (s_push s) (s_conc s) (s_window s) (s_frame s) (s_list s))
  else if Z.eqb k SET_ENABLE_PUSH then
    (** "Any value other than 0 or 1 MUST be treated as a connection
        error of type PROTOCOL_ERROR." *)
    if Z.eqb v 0 then
      SOk (mkSettings (s_table s) false (s_conc s) (s_window s) (s_frame s)
             (s_list s))
    else if Z.eqb v 1 then
      SOk (mkSettings (s_table s) true (s_conc s) (s_window s) (s_frame s)
             (s_list s))
    else SErr PROTOCOL_ERROR
  else if Z.eqb k SET_MAX_CONCURRENT_STREAMS then
    (** "A value of 0 for SETTINGS_MAX_CONCURRENT_STREAMS SHOULD NOT be
        treated as special by endpoints": it is stored like any other
        value, and what it then forbids follows from §5.1.2 alone. *)
    SOk (mkSettings (s_table s) (s_push s) (Some v) (s_window s) (s_frame s)
           (s_list s))
  else if Z.eqb k SET_INITIAL_WINDOW_SIZE then
    (** §6.5.2: "Values above the maximum flow-control window size of
        2^31-1 MUST be treated as a connection error of type
        FLOW_CONTROL_ERROR." *)
    if Z.leb v max_window
    then SOk (mkSettings (s_table s) (s_push s) (s_conc s) v (s_frame s)
                (s_list s))
    else SErr FLOW_CONTROL_ERROR
  else if Z.eqb k SET_MAX_FRAME_SIZE then
    if andb (Z.leb min_frame_size v) (Z.leb v max_frame_size)
    then SOk (mkSettings (s_table s) (s_push s) (s_conc s) (s_window s) v
                (s_list s))
    else SErr PROTOCOL_ERROR
  else if Z.eqb k SET_MAX_HEADER_LIST_SIZE then
    SOk (mkSettings (s_table s) (s_push s) (s_conc s) (s_window s) (s_frame s)
           (Some v))
  else
    (** "An endpoint that receives a SETTINGS frame with any unknown or
        unsupported identifier MUST ignore that setting." *)
    SOk s.

(** §6.5.3: "The values in the SETTINGS frame MUST be processed in the
    order they appear, with no other frame processing between values."
    A fold is that order, and the first error ends the connection, so
    nothing after it is applied. *)
Fixpoint apply_all (s : settings) (l : list (Z * Z)) : sverdict :=
  match l with
  | [] => SOk s
  | kv :: l' =>
      match apply_one s kv with
      | SErr e => SErr e
      | SOk s' => apply_all s' l'
      end
  end.

(** The whole frame.  §6.5.3: "the recipient of a SETTINGS frame in
    which the ACK flag is not set MUST apply the updated settings as
    soon as possible upon receipt", and "once all values have been
    processed, the recipient MUST immediately emit a SETTINGS frame with
    the ACK flag set".  An ACK applies nothing and is answered by
    nothing -- which is also what stops the acknowledgements from
    looping. *)
Definition ack_frame : frame := mkFrame FT_SETTINGS FL_ACK 0 [].

Definition recv_settings (s : settings) (f : frame)
  : sverdict * option frame :=
  if has_flag (f_flags f) FL_ACK then (SOk s, None)
  else
    match parse_settings (f_payload f) with
    | None => (SErr PROTOCOL_ERROR, None)
    | Some l =>
        match apply_all s l with
        | SErr e => (SErr e, None)
        | SOk s' => (SOk s', Some ack_frame)
        end
    end.

(** ** PING (§6.7)

    "Receivers of a PING frame that does not include an ACK flag MUST
    send a PING frame with the ACK flag set in response, with an
    identical frame payload"; "An endpoint MUST set this flag in PING
    responses"; "An endpoint MUST NOT respond to PING frames containing
    this flag." *)
Definition ping_reaction (f : frame) : option frame :=
  if has_flag (f_flags f) FL_ACK then None
  else Some (mkFrame FT_PING FL_ACK 0 (f_payload f)).

Theorem ping_answered_with_identical_payload f :
  has_flag (f_flags f) FL_ACK = false ->
  ping_reaction f = Some (mkFrame FT_PING FL_ACK 0 (f_payload f)).
Proof. unfold ping_reaction. intros H. rewrite H. reflexivity. Qed.

Theorem ping_ack_not_answered f :
  has_flag (f_flags f) FL_ACK = true -> ping_reaction f = None.
Proof. unfold ping_reaction. intros H. rewrite H. reflexivity. Qed.

(** And the two together: a PING exchange terminates, because the
    answer to a PING is never itself answered. *)
Theorem ping_does_not_loop f g :
  ping_reaction f = Some g -> ping_reaction g = None.
Proof.
  unfold ping_reaction. destruct (has_flag (f_flags f) FL_ACK); [discriminate|].
  intros H. injection H as <-. cbn. reflexivity.
Qed.

(** ** What the settings cannot do

    Every way a SETTINGS frame can fail is a connection error.  This is
    the statement that does not depend on which of §6.5's two rules for
    a malformed payload one follows, and it is what the smuggling query
    needs: a disagreement about a setting cannot leave one endpoint
    reading a stream the other has abandoned. *)

Lemma apply_one_err s kv e :
  apply_one s kv = SErr e ->
  e = PROTOCOL_ERROR \/ e = FLOW_CONTROL_ERROR.
Proof.
  unfold apply_one. destruct kv as [k v].
  destruct (Z.eqb k SET_HEADER_TABLE_SIZE); [discriminate|].
  destruct (Z.eqb k SET_ENABLE_PUSH).
  { destruct (Z.eqb v 0); [discriminate|].
    destruct (Z.eqb v 1); [discriminate|].
    intros H. injection H as <-. left. reflexivity. }
  destruct (Z.eqb k SET_MAX_CONCURRENT_STREAMS); [discriminate|].
  destruct (Z.eqb k SET_INITIAL_WINDOW_SIZE).
  { destruct (Z.leb v max_window); [discriminate|].
    intros H. injection H as <-. right. reflexivity. }
  destruct (Z.eqb k SET_MAX_FRAME_SIZE).
  { destruct (andb (Z.leb min_frame_size v) (Z.leb v max_frame_size));
      [discriminate|].
    intros H. injection H as <-. left. reflexivity. }
  destruct (Z.eqb k SET_MAX_HEADER_LIST_SIZE); discriminate.
Qed.

Theorem settings_never_stream_error s f e :
  fst (recv_settings s f) = SErr e ->
  e = PROTOCOL_ERROR \/ e = FLOW_CONTROL_ERROR.
Proof.
  unfold recv_settings. destruct (has_flag (f_flags f) FL_ACK); [discriminate|].
  destruct (parse_settings (f_payload f)) as [l|].
  - revert s. induction l as [|kv l' IH]; cbn; intros s H; [discriminate|].
    destruct (apply_one s kv) as [s'|e'] eqn:E.
    + apply (IH s'). exact H.
    + cbn in H. injection H as HE.
      destruct (apply_one_err s kv e' E) as [He|He];
        rewrite <- HE, He; [left|right]; reflexivity.
  - cbn. intros H. injection H as <-. left. reflexivity.
Qed.

(** ** Order and ignoring (§6.5.2, §6.5.3) *)

(** "The values in the SETTINGS frame MUST be processed in the order
    they appear": splitting a payload in two and applying the halves in
    turn is the same as applying the whole. *)
Theorem apply_all_in_order s l1 l2 :
  apply_all s (l1 ++ l2)
  = match apply_all s l1 with
    | SOk s' => apply_all s' l2
    | SErr e => SErr e
    end.
Proof.
  revert s. induction l1 as [|kv l1' IH]; cbn; intros s; [reflexivity|].
  destruct (apply_one s kv) as [s'|e]; [apply IH|reflexivity].
Qed.

(** "An endpoint that receives a SETTINGS frame with any unknown or
    unsupported identifier MUST ignore that setting", and "Unsupported
    settings MUST be ignored": an unknown identifier leaves the settings
    untouched, so it cannot be a disagreement between two endpoints
    either. *)
Theorem unknown_setting_ignored s k v :
  Z.ltb SET_MAX_HEADER_LIST_SIZE k = true ->
  apply_one s (k, v) = SOk s.
Proof.
  unfold apply_one, SET_HEADER_TABLE_SIZE, SET_ENABLE_PUSH,
    SET_MAX_CONCURRENT_STREAMS, SET_INITIAL_WINDOW_SIZE, SET_MAX_FRAME_SIZE,
    SET_MAX_HEADER_LIST_SIZE.
  intros H. apply Z.ltb_lt in H.
  repeat (rewrite (proj2 (Z.eqb_neq _ _)); [|lia]).
  reflexivity.
Qed.

(** §6.5.2: "A value of 0 for SETTINGS_MAX_CONCURRENT_STREAMS SHOULD
    NOT be treated as special by endpoints."  Zero is stored exactly as
    any other value is, so nothing downstream can single it out. *)
Theorem zero_concurrency_not_special s v :
  apply_one s (SET_MAX_CONCURRENT_STREAMS, v)
  = SOk (mkSettings (s_table s) (s_push s) (Some v) (s_window s) (s_frame s)
           (s_list s)).
Proof. reflexivity. Qed.

(** ** §4.3.1: a field block after an acknowledged table-size reduction

    "An endpoint MUST treat a field block that follows an
    acknowledgment of the reduction to the maximum dynamic table size
    as a connection error of type COMPRESSION_ERROR if it does not
    start with a conformant Dynamic Table Size Update."  A Dynamic
    Table Size Update is the 001 pattern of RFC 7541 §6.3, so the test
    is on the first octet. *)
Definition dts_first (x : bytes) : bool :=
  match x with
  | [] => false
  | b :: _ => andb (Nat.leb 32 (Byte.to_nat b)) (Nat.leb (Byte.to_nat b) 63)
  end.

Definition block_after_shrink (shrunk_acked : bool) (x : bytes) : verdict :=
  if shrunk_acked
  then (if dts_first x then VAccept else VConnErr COMPRESSION_ERROR)
  else VAccept.

Theorem shrink_ack_requires_dts x :
  dts_first x = false ->
  block_after_shrink true x = VConnErr COMPRESSION_ERROR.
Proof. unfold block_after_shrink. intros H. rewrite H. reflexivity. Qed.

(** Without the reduction the rule is silent: this is a check the peer
    turns on, not a change to what a field block may look like. *)
Theorem no_shrink_no_extra_check x : block_after_shrink false x = VAccept.
Proof. reflexivity. Qed.

(** ** Minimal processing (§5.1 "closed", §6.8 after a GOAWAY)

    "An endpoint MUST minimally process and then discard any frames it
    receives in this state ... HEADERS, PUSH_PROMISE, and CONTINUATION
    frames MUST be minimally processed to ensure that the state
    maintained for field section compression is consistent ...
    similarly, DATA frames MUST be counted toward the connection
    flow-control window."

    Discarding is not the same as ignoring, and this is the difference:
    the frame delivers nothing upward, and both shared states move
    anyway. *)

Record dstate := mkDState {
  d_tbl : list (bytes * bytes);
  d_sz : nat;
  d_win : wins
}.

Definition minimal_process (hp : hprofile) (fp : fprofile)
  (d : dstate) (f : frame) : dstate :=
  if Nat.eqb (f_type f) FT_DATA then
    let (_, w') := recv_flow fp (d_win d) (f_sid f) (length (f_payload f)) in
    mkDState (d_tbl d) (d_sz d) w'
  else if field_block_frame (f_type f) then
    match hdecode_block hp (d_sz d) (d_tbl d) (f_payload f) with
    | None => d
    | Some (_, sz', t') => mkDState t' sz' (d_win d)
    end
  else d.

Theorem discarded_data_still_accounted hp fp d f :
  Nat.eqb (f_type f) FT_DATA = true ->
  fp_strict fp = false ->
  w_conn (d_win (minimal_process hp fp d f))
  = Z.sub (w_conn (d_win d)) (Z.of_nat (length (f_payload f))).
Proof.
  unfold minimal_process. intros H _. rewrite H.
  unfold recv_flow. cbn.
  destruct (andb _ _); cbn; [reflexivity|].
  destruct (fp_strict fp); cbn;
    [destruct (fp_strict_conn fp); cbn; reflexivity|reflexivity].
Qed.

Theorem discarded_block_updates_table hp fp d f fs sz' t' :
  Nat.eqb (f_type f) FT_DATA = false ->
  field_block_frame (f_type f) = true ->
  hdecode_block hp (d_sz d) (d_tbl d) (f_payload f) = Some (fs, sz', t') ->
  d_tbl (minimal_process hp fp d f) = t'
  /\ d_sz (minimal_process hp fp d f) = sz'.
Proof.
  unfold minimal_process. intros H1 H2 H3. rewrite H1, H2, H3.
  cbn. split; reflexivity.
Qed.

(** And nothing else moves: a frame that is neither flow controlled nor
    part of a field block leaves both states alone, which is why
    "minimal" is the right word. *)
Theorem minimal_process_is_minimal hp fp d f :
  Nat.eqb (f_type f) FT_DATA = false ->
  field_block_frame (f_type f) = false ->
  minimal_process hp fp d f = d.
Proof.
  unfold minimal_process. intros H1 H2. rewrite H1, H2. reflexivity.
Qed.

(** ** Examples *)

(** One six-octet entry.  The two high octets of the value are zero,
    which is all these examples need and keeps the numerals small: in
    unary [nat], 16,777,216 is not a literal worth building. *)
Definition sent (k v : nat) : bytes :=
  match Byte.of_nat (k / 256), Byte.of_nat (k mod 256),
        Byte.of_nat (v / 256), Byte.of_nat (v mod 256) with
  | Some a, Some b, Some c, Some d => [a; b; x00; x00; c; d]
  | _, _, _, _ => []
  end.

(** ENABLE_PUSH = 0 turns push off and is acknowledged. *)
Example ex_push_off :
  match recv_settings s_default (mkFrame FT_SETTINGS 0 0 (sent 2 0)) with
  | (SOk s, ack) => (s_push s, ack)
  | _ => (true, None)
  end = (false, Some ack_frame).
Proof. vm_compute. reflexivity. Qed.

(** ENABLE_PUSH = 2 ends the connection (§6.5.2). *)
Example ex_push_bad :
  fst (recv_settings s_default (mkFrame FT_SETTINGS 0 0 (sent 2 2)))
  = SErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** An unknown identifier is ignored, and the frame is still
    acknowledged. *)
Example ex_unknown_ignored :
  recv_settings s_default (mkFrame FT_SETTINGS 0 0 (sent 99 7))
  = (SOk s_default, Some ack_frame).
Proof. vm_compute. reflexivity. Qed.

(** An ACK applies nothing and is answered by nothing. *)
Example ex_ack_quiet :
  recv_settings s_default (mkFrame FT_SETTINGS FL_ACK 0 [])
  = (SOk s_default, None).
Proof. vm_compute. reflexivity. Qed.

(** A payload that does not divide into six-octet entries. *)
Example ex_incomplete :
  fst (recv_settings s_default (mkFrame FT_SETTINGS 0 0 [x00; x02; x00]))
  = SErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** Two settings in one frame, applied in order. *)
Example ex_two_settings :
  match recv_settings s_default
          (mkFrame FT_SETTINGS 0 0 (sent 4 1024 ++ sent 2 0)) with
  | (SOk s, _) => (s_window s, s_push s)
  | _ => (0%Z, true)
  end = (1024%Z, false).
Proof. vm_compute. reflexivity. Qed.

(** The later value of a repeated setting wins (§6.5: "the last value
    that is seen by a receiver"). *)
Example ex_last_wins :
  match recv_settings s_default (mkFrame FT_SETTINGS 0 0
          (sent 4 1024 ++ sent 4 2048)) with
  | (SOk s, _) => s_window s
  | _ => 0%Z
  end = 2048%Z.
Proof. vm_compute. reflexivity. Qed.

(** MAX_FRAME_SIZE below §6.5.2's floor ends the connection, and the
    floor itself is accepted. *)
Example ex_frame_size_too_small :
  fst (recv_settings s_default (mkFrame FT_SETTINGS 0 0 (sent 5 1024)))
  = SErr PROTOCOL_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example ex_frame_size_floor :
  (** 0x4000 = 16,384, written in octets so the numeral stays out of
      unary [nat]. *)
  match recv_settings s_default
          (mkFrame FT_SETTINGS 0 0 [x00; x05; x00; x00; x40; x00]) with
  | (SOk s, _) => s_frame s
  | _ => 0%Z
  end = 16384%Z.
Proof. vm_compute. reflexivity. Qed.

(** MAX_CONCURRENT_STREAMS = 0 is stored, not special-cased. *)
Example ex_zero_concurrency :
  match recv_settings s_default (mkFrame FT_SETTINGS 0 0 (sent 3 0)) with
  | (SOk s, _) => s_conc s
  | _ => None
  end = Some 0%Z.
Proof. vm_compute. reflexivity. Qed.

(** PING: the answer carries the same payload, and is not answered. *)
Example ex_ping :
  ping_reaction (mkFrame FT_PING 0 0 [x01; x02; x03; x04; x05; x06; x07; x08])
  = Some (mkFrame FT_PING FL_ACK 0
            [x01; x02; x03; x04; x05; x06; x07; x08]).
Proof. vm_compute. reflexivity. Qed.

Example ex_ping_ack :
  ping_reaction (mkFrame FT_PING FL_ACK 0 (repeat x00 8)) = None.
Proof. vm_compute. reflexivity. Qed.

(** §4.3.1: after the peer acknowledges a table-size reduction, the
    next field block must open with a Dynamic Table Size Update. *)
Example ex_dts_required :
  block_after_shrink true [x82] = VConnErr COMPRESSION_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example ex_dts_present : block_after_shrink true [x20; x82] = VAccept.
Proof. vm_compute. reflexivity. Qed.

(** §6.8: a DATA frame arriving after a GOAWAY is discarded and still
    counted against the connection window. *)
Example ex_discard_counts :
  w_conn (d_win (minimal_process p_std fp_small
                   (mkDState [] 4096 (wins0 fp_small))
                   (dat 1 6)))
  = 4%Z.
Proof. vm_compute. reflexivity. Qed.
