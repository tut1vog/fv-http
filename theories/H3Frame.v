(** * The HTTP/3 frame layer, complete (H3-S1)

    [H3Wire] models just enough of RFC 9114 §7 to scan one request
    stream, which is what the smuggling argument of
    [docs/h2-h3-design.md] needed.  This file is the H3-S1 stage of
    [docs/h3-requirements.md]: every frame type of §7.2, the payload
    shape rules of §7.1 with the self-consistency requirement of §10.8,
    the placement rules that say which type may appear on which kind of
    stream, the HTTP/2-only types reserved by §7.2.8, and the one
    identifier check §7.2.6 puts on GOAWAY.

    The shape of the result is the same as everywhere else in this
    development: the checks only ever reject.  [h3_run_only_rejects] and
    [h3_run_frames_decision_free] say that no check at this layer can
    change which frames were read off the stream, so none of them can
    move a message boundary. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes H2Wire H3Wire.
Import ListNotations.

(** ** Error codes (RFC 9114 §8.1)
    Only the codes this layer can raise are used below; the rest are
    here so that later stages do not have to restate the enumeration. *)
Inductive h3err :=
| H3_NO_ERROR
| H3_GENERAL_PROTOCOL_ERROR
| H3_INTERNAL_ERROR
| H3_STREAM_CREATION_ERROR
| H3_CLOSED_CRITICAL_STREAM
| H3_FRAME_UNEXPECTED
| H3_FRAME_ERROR
| H3_EXCESSIVE_LOAD
| H3_ID_ERROR
| H3_SETTINGS_ERROR
| H3_MISSING_SETTINGS
| H3_REQUEST_REJECTED
| H3_REQUEST_CANCELLED
| H3_REQUEST_INCOMPLETE
| H3_MESSAGE_ERROR
| H3_CONNECT_ERROR
| H3_VERSION_FALLBACK.

Definition err_eqb (a b : h3err) : bool :=
  match a, b with
  | H3_NO_ERROR, H3_NO_ERROR => true
  | H3_GENERAL_PROTOCOL_ERROR, H3_GENERAL_PROTOCOL_ERROR => true
  | H3_INTERNAL_ERROR, H3_INTERNAL_ERROR => true
  | H3_STREAM_CREATION_ERROR, H3_STREAM_CREATION_ERROR => true
  | H3_CLOSED_CRITICAL_STREAM, H3_CLOSED_CRITICAL_STREAM => true
  | H3_FRAME_UNEXPECTED, H3_FRAME_UNEXPECTED => true
  | H3_FRAME_ERROR, H3_FRAME_ERROR => true
  | H3_EXCESSIVE_LOAD, H3_EXCESSIVE_LOAD => true
  | H3_ID_ERROR, H3_ID_ERROR => true
  | H3_SETTINGS_ERROR, H3_SETTINGS_ERROR => true
  | H3_MISSING_SETTINGS, H3_MISSING_SETTINGS => true
  | H3_REQUEST_REJECTED, H3_REQUEST_REJECTED => true
  | H3_REQUEST_CANCELLED, H3_REQUEST_CANCELLED => true
  | H3_REQUEST_INCOMPLETE, H3_REQUEST_INCOMPLETE => true
  | H3_MESSAGE_ERROR, H3_MESSAGE_ERROR => true
  | H3_CONNECT_ERROR, H3_CONNECT_ERROR => true
  | H3_VERSION_FALLBACK, H3_VERSION_FALLBACK => true
  | _, _ => false
  end.

(** ** Frame types (RFC 9114 §7.2, §11.2.1) *)
Definition FT_DATA := 0.
Definition FT_HEADERS := 1.
Definition FT_CANCEL_PUSH := 3.
Definition FT_SETTINGS := 4.
Definition FT_PUSH_PROMISE := 5.
Definition FT_GOAWAY := 7.
Definition FT_MAX_PUSH_ID := 13.

(** RFC 9114 §7.2.8: the frame types used by HTTP/2 that have no HTTP/3
    equivalent are reserved, "MUST NOT be sent, and their receipt MUST be
    treated as a connection error of type H3_FRAME_UNEXPECTED" --
    0x02 PRIORITY, 0x06 PING, 0x08 WINDOW_UPDATE, 0x09 CONTINUATION. *)
Definition h2_reserved (ty : nat) : bool :=
  Nat.eqb ty 2 || Nat.eqb ty 6 || Nat.eqb ty 8 || Nat.eqb ty 9.

Definition h3_known_type (ty : nat) : bool :=
  Nat.eqb ty FT_DATA || Nat.eqb ty FT_HEADERS || Nat.eqb ty FT_CANCEL_PUSH
  || Nat.eqb ty FT_SETTINGS || Nat.eqb ty FT_PUSH_PROMISE
  || Nat.eqb ty FT_GOAWAY || Nat.eqb ty FT_MAX_PUSH_ID.

(** ** Payload shapes (RFC 9114 §7.1 with §10.8)

    "Each frame's payload MUST contain exactly the fields identified in
    its description", and a payload with extra bytes after those fields,
    or one that ends inside them, is H3_FRAME_ERROR.  §10.8 states the
    same thing from the attacker's side: the frame length and the lengths
    of the fields inside it must be self-consistent.  For the frames whose
    payload is one variable-length integer that is exactly the rule
    "[varint] consumes the whole payload". *)
Definition one_varint (pl : bytes) : bool :=
  match varint pl with
  | Some (_, []) => true
  | _ => false
  end.

(** SETTINGS carries identifier/value pairs that must tile the payload
    exactly (§7.2.4).  Each pair takes at least two bytes, so [S (length
    pl)] is more fuel than the recursion can use. *)
Fixpoint settings_fuel (fuel : nat) (pl : bytes) : bool :=
  match fuel with
  | 0 => false
  | S fuel' =>
      match pl with
      | [] => true
      | _ =>
          match varint pl with
          | None => false
          | Some (_, r1) =>
              match varint r1 with
              | None => false
              | Some (_, r2) => settings_fuel fuel' r2
              end
          end
      end
  end.

Definition settings_payload (pl : bytes) : bool :=
  settings_fuel (S (length pl)) pl.

(** PUSH_PROMISE is a push ID followed by a field block, so the only
    shape requirement is that the push ID is there (§7.2.5). *)
Definition has_varint (pl : bytes) : bool :=
  match varint pl with
  | Some _ => true
  | None => false
  end.

Definition payload_ok (ty : nat) (pl : bytes) : bool :=
  if Nat.eqb ty FT_DATA then true
  else if Nat.eqb ty FT_HEADERS then true
  else if Nat.eqb ty FT_CANCEL_PUSH then one_varint pl
  else if Nat.eqb ty FT_SETTINGS then settings_payload pl
  else if Nat.eqb ty FT_PUSH_PROMISE then has_varint pl
  else if Nat.eqb ty FT_GOAWAY then one_varint pl
  else if Nat.eqb ty FT_MAX_PUSH_ID then one_varint pl
  else true.                    (** an unknown type has no declared fields *)

(** ** Where a frame may appear (RFC 9114 §6.2, §7.2) *)
Inductive skind := SkControl | SkRequest | SkPush.

Definition placement_ok (ty : nat) (sk : skind) : bool :=
  if Nat.eqb ty FT_DATA then match sk with SkControl => false | _ => true end
  else if Nat.eqb ty FT_HEADERS then match sk with SkControl => false | _ => true end
  else if Nat.eqb ty FT_CANCEL_PUSH then match sk with SkControl => true | _ => false end
  else if Nat.eqb ty FT_SETTINGS then match sk with SkControl => true | _ => false end
  else if Nat.eqb ty FT_PUSH_PROMISE then match sk with SkRequest => true | _ => false end
  else if Nat.eqb ty FT_GOAWAY then match sk with SkControl => true | _ => false end
  else if Nat.eqb ty FT_MAX_PUSH_ID then match sk with SkControl => true | _ => false end
  else true.                    (** unknown types may appear anywhere (§9) *)

(** ** The one identifier check at this layer (RFC 9114 §7.2.6)

    A GOAWAY sent by a server carries a client-initiated bidirectional
    stream ID, so a client "MUST treat receipt of a GOAWAY frame
    containing a stream ID of any other type as a connection error of
    type H3_ID_ERROR".  Client-initiated bidirectional streams are the
    ones whose ID is 0 mod 4 (RFC 9000 §2.1).  A GOAWAY a client sends
    carries a push ID, which has no such structure. *)
Inductive h3role := H3Client | H3Server.

Definition goaway_id_ok (r : h3role) (pl : bytes) : bool :=
  match r with
  | H3Server => true
  | H3Client =>
      match varint pl with
      | Some (id, []) => Nat.eqb (id mod 4) 0
      | _ => false
      end
  end.

(** ** One frame's verdict
    [None] is "accepted"; the checks are in the order RFC 9114 states
    them, and each one only rejects. *)
Definition frame_verdict (r : h3role) (sk : skind) (f : h3frame) : option h3err :=
  let ty := h3_type f in
  let pl := h3_payload f in
  if h2_reserved ty then Some H3_FRAME_UNEXPECTED
  else if negb (placement_ok ty sk) then Some H3_FRAME_UNEXPECTED
  else if negb (payload_ok ty pl) then Some H3_FRAME_ERROR
  else if Nat.eqb ty FT_GOAWAY && negb (goaway_id_ok r pl) then Some H3_ID_ERROR
  else None.

Fixpoint h3_first_err (r : h3role) (sk : skind) (fs : list h3frame) : option h3err :=
  match fs with
  | [] => None
  | f :: fs' =>
      match frame_verdict r sk f with
      | Some e => Some e
      | None => h3_first_err r sk fs'
      end
  end.

(** ** Scanning a stream

    Same traversal as [H3Wire.h3_frames_fuel], but with the receiver's
    type-rejection decision taken out: at this layer rejection is
    [frame_verdict]'s job, so the scan is a pure parse.  [SMore] is "the
    stream has not delivered a whole frame yet"; §7.1 says that if the
    stream then ends cleanly it is H3_FRAME_ERROR. *)
Inductive h3scan :=
| SOk (fs : list h3frame)
| SErr (e : h3err)
| SMore.

Fixpoint h3_scan_fuel (fuel : nat) (x : bytes) : h3scan :=
  match fuel with
  | 0 => SMore
  | S fuel' =>
      match x with
      | [] => SOk []
      | _ =>
          match varint x with
          | None => SMore
          | Some (ty, x1) =>
              match varint x1 with
              | None => SMore
              | Some (len, x2) =>
                  match take len x2 with
                  | None => SMore
                  | Some (pl, rest) =>
                      match h3_scan_fuel fuel' rest with
                      | SOk fs => SOk (mkH3Frame ty pl :: fs)
                      | r => r
                      end
                  end
              end
          end
      end
  end.

Definition h3_scan (ended : bool) (x : bytes) : h3scan :=
  match h3_scan_fuel (S (length x)) x with
  | SMore => if ended then SErr H3_FRAME_ERROR else SMore
  | r => r
  end.

Definition h3_run (r : h3role) (sk : skind) (ended : bool) (x : bytes) : h3scan :=
  match h3_scan ended x with
  | SOk fs =>
      match h3_first_err r sk fs with
      | Some e => SErr e
      | None => SOk fs
      end
  | other => other
  end.

(** ** The checks only reject

    Neither the role, nor the kind of stream, nor any of the §7 checks
    can change which frames were read off the wire: whenever [h3_run]
    accepts, it accepts exactly what [h3_scan] produced.  This is the H3
    counterpart of [H2Wire.scan_mono] and of
    [H3Wire.h3_front_profile_free], and it is why none of the clauses in
    this stage can move a message boundary. *)
Theorem h3_run_only_rejects r sk ended x fs :
  h3_run r sk ended x = SOk fs -> h3_scan ended x = SOk fs.
Proof.
  unfold h3_run. destruct (h3_scan ended x) as [fs'| |] eqn:S; try discriminate.
  destruct (h3_first_err r sk fs') eqn:E; [discriminate|].
  intros H. exact H.
Qed.

Theorem h3_run_frames_decision_free (r1 r2 : h3role) sk1 sk2 ended x fs1 fs2 :
  h3_run r1 sk1 ended x = SOk fs1 ->
  h3_run r2 sk2 ended x = SOk fs2 ->
  fs1 = fs2.
Proof.
  intros H1 H2.
  apply h3_run_only_rejects in H1. apply h3_run_only_rejects in H2.
  rewrite H1 in H2. injection H2 as <-. reflexivity.
Qed.

(** A frame the scan did not produce cannot be the one that was rejected:
    an error from [h3_run] is either the scan's own (truncation) or the
    verdict of a frame in the list the scan produced. *)
Theorem h3_run_err_is_scan_or_verdict r sk ended x e :
  h3_run r sk ended x = SErr e ->
  h3_scan ended x = SErr e \/
  exists fs, h3_scan ended x = SOk fs /\ h3_first_err r sk fs = Some e.
Proof.
  unfold h3_run. destruct (h3_scan ended x) as [fs| |] eqn:S.
  - destruct (h3_first_err r sk fs) eqn:E; intros H; [|discriminate].
    injection H as <-. right. exists fs. split; [reflexivity|exact E].
  - intros H. left. exact H.
  - discriminate.
Qed.

(** ** Truncation (RFC 9114 §7.1)

    "When a stream terminates cleanly, if the last frame on the stream
    was truncated, this MUST be treated as a connection error of type
    H3_FRAME_ERROR."  The same bytes on a stream that has not ended are
    not an error -- they are simply not a frame yet. *)
Theorem truncated_clean_close_is_frame_error x :
  h3_scan_fuel (S (length x)) x = SMore -> h3_scan true x = SErr H3_FRAME_ERROR.
Proof. unfold h3_scan. intros H. rewrite H. reflexivity. Qed.

Theorem truncated_open_stream_is_not_an_error x :
  h3_scan_fuel (S (length x)) x = SMore -> h3_scan false x = SMore.
Proof. unfold h3_scan. intros H. rewrite H. reflexivity. Qed.

Theorem truncation_is_the_only_end_dependence x :
  h3_scan_fuel (S (length x)) x <> SMore -> h3_scan true x = h3_scan false x.
Proof.
  unfold h3_scan. destruct (h3_scan_fuel (S (length x)) x); try reflexivity.
  intros H. exfalso. apply H. reflexivity.
Qed.

(** ** The two entry points agree on truncation (T01)

    [H3Wire.h3_frames] is the same traversal as [h3_scan_fuel] with the
    receiver's type rejection interleaved.  So whenever the former
    produces frames, the latter produces the same ones; whenever the
    former says "truncated", so does the latter; and with no type
    rejected they coincide.  With [H3Wire.h3_front] now mapping a
    truncated, cleanly ended stream to [NTrunc], the §7.1 MUST that
    [truncated_clean_close_is_frame_error] states for this layer is
    inherited by the composed reader ([h3_front_truncation_agrees]):
    the third external review found that it used to report such a
    stream as still open. *)
Lemma h3_scan_fuel_no_err fuel x e : h3_scan_fuel fuel x <> SErr e.
Proof.
  revert x. induction fuel as [|fuel IH]; intros x; cbn [h3_scan_fuel]; [discriminate|].
  destruct x as [|b x']; [discriminate|].
  destruct (varint (b :: x')) as [[ty x1]|]; [|discriminate].
  destruct (varint x1) as [[len x2]|]; [|discriminate].
  destruct (take len x2) as [[pl rest]|]; [|discriminate].
  specialize (IH rest).
  destruct (h3_scan_fuel fuel rest) eqn:E; [discriminate| |discriminate].
  intros Hc. injection Hc as ->. apply IH. reflexivity.
Qed.

Lemma h3_frames_fuel_scan reject fuel x :
  match h3_frames_fuel reject fuel x with
  | HOk fs => h3_scan_fuel fuel x = SOk fs
  | HTrunc => h3_scan_fuel fuel x = SMore
  | HFrameErr => True
  end.
Proof.
  revert x. induction fuel as [|fuel IH]; intros x; cbn [h3_frames_fuel h3_scan_fuel];
    [reflexivity|].
  destruct x as [|b x']; [reflexivity|].
  destruct (varint (b :: x')) as [[ty x1]|]; [|reflexivity].
  destruct (reject ty); [exact I|].
  destruct (varint x1) as [[len x2]|]; [|reflexivity].
  destruct (take len x2) as [[pl rest]|]; [|reflexivity].
  specialize (IH rest).
  revert IH.
  destruct (h3_frames_fuel reject fuel rest) as [fs| |]; intros IH;
    [rewrite IH; reflexivity|exact I|rewrite IH; reflexivity].
Qed.

Lemma h3_frames_fuel_accept_all fuel x :
  h3_frames_fuel (fun _ => false) fuel x
  = match h3_scan_fuel fuel x with
    | SOk fs => HOk fs
    | SErr _ => HFrameErr
    | SMore => HTrunc
    end.
Proof.
  revert x. induction fuel as [|fuel IH]; intros x; cbn [h3_frames_fuel h3_scan_fuel];
    [reflexivity|].
  destruct x as [|b x']; [reflexivity|].
  destruct (varint (b :: x')) as [[ty x1]|]; [|reflexivity].
  destruct (varint x1) as [[len x2]|]; [|reflexivity].
  destruct (take len x2) as [[pl rest]|]; [|reflexivity].
  rewrite IH. destruct (h3_scan_fuel fuel rest); reflexivity.
Qed.

Theorem h3_frames_ok_is_scan reject x fs :
  h3_frames reject x = HOk fs -> h3_scan_fuel (S (length x)) x = SOk fs.
Proof.
  unfold h3_frames. intros H.
  pose proof (h3_frames_fuel_scan reject (S (length x)) x) as P. rewrite H in P. exact P.
Qed.

Theorem h3_frames_trunc_is_scan reject x :
  h3_frames reject x = HTrunc -> h3_scan_fuel (S (length x)) x = SMore.
Proof.
  unfold h3_frames. intros H.
  pose proof (h3_frames_fuel_scan reject (S (length x)) x) as P. rewrite H in P. exact P.
Qed.

(** The composed entry point reports a truncated, cleanly ended stream
    as an error: H3_FRAME_ERROR, unless a frame type the receiver
    rejects came first, in which case the earlier error stands. *)
Theorem h3_front_truncation_agrees reject x :
  h3_scan true x = SErr H3_FRAME_ERROR ->
  h3_front reject true x = NTrunc \/ h3_front reject true x = NErr.
Proof.
  unfold h3_scan. intros H.
  assert (M : h3_scan_fuel (S (length x)) x = SMore).
  { destruct (h3_scan_fuel (S (length x)) x) as [fs|e|] eqn:E; [discriminate| |reflexivity].
    exfalso. exact (h3_scan_fuel_no_err _ _ _ E). }
  unfold h3_front.
  destruct (h3_frames reject x) as [fs| |] eqn:F.
  - apply h3_frames_ok_is_scan in F. rewrite F in M. discriminate.
  - right. reflexivity.
  - destruct (h3_assemble false (h3_done reject x)); first [left; reflexivity|right; reflexivity].
Qed.

Theorem h3_front_trunc_is_frame_error reject ended x :
  h3_front reject ended x = NTrunc ->
  ended = true /\ h3_scan true x = SErr H3_FRAME_ERROR.
Proof.
  intros H. apply h3_front_trunc_iff in H as (-> & F & _). split; [reflexivity|].
  apply truncated_clean_close_is_frame_error. exact (h3_frames_trunc_is_scan _ _ F).
Qed.

(** With no frame type rejected, the two agree on truncation, except
    where the frames already complete are an invalid sequence: that error
    came first and stands (H3_FRAME_UNEXPECTED, [H3Wire.h3_front]). *)
Theorem h3_front_trunc_iff_scan x :
  h3_front (fun _ => false) true x = NTrunc
  <-> h3_scan true x = SErr H3_FRAME_ERROR
      /\ h3_assemble false (h3_done (fun _ => false) x) <> NErr.
Proof.
  split.
  - intros H. split; [exact (proj2 (h3_front_trunc_is_frame_error _ _ _ H))|].
    apply h3_front_trunc_iff in H as (_ & _ & N). exact N.
  - intros [H N]. destruct (h3_front_truncation_agrees (fun _ => false) x H) as [E|E]; [exact E|].
    exfalso. unfold h3_front in E.
    destruct (h3_frames (fun _ => false) x) as [fs| |] eqn:F.
    + unfold h3_scan in H. rewrite (h3_frames_ok_is_scan _ _ _ F) in H. discriminate H.
    + unfold h3_frames in F. rewrite h3_frames_fuel_accept_all in F.
      destruct (h3_scan_fuel (S (length x)) x) as [fs|e|] eqn:S; try discriminate F.
      exact (h3_scan_fuel_no_err _ _ _ S).
    + destruct (h3_assemble false (h3_done (fun _ => false) x)); try discriminate E.
      exact (N eq_refl).
Qed.

(** ** Payload shape: exactly the declared fields

    For every frame type whose payload is a single variable-length
    integer, [payload_ok] holding is the same statement as "the integer
    ends where the payload ends" -- extra bytes after it, or a payload
    that stops inside it, are both excluded.  That is §7.1's "exactly the
    fields identified in its description" together with §10.8's
    self-consistency requirement. *)
Lemma one_varint_exact pl :
  one_varint pl = true -> exists v, varint pl = Some (v, []).
Proof.
  unfold one_varint. destruct (varint pl) as [[v r]|] eqn:V; [|discriminate].
  destruct r as [|b r']; [intros _; exists v; reflexivity|discriminate].
Qed.

Theorem single_field_payload_exact ty pl :
  Nat.eqb ty FT_CANCEL_PUSH = true \/ Nat.eqb ty FT_GOAWAY = true
  \/ Nat.eqb ty FT_MAX_PUSH_ID = true ->
  payload_ok ty pl = true -> exists v, varint pl = Some (v, []).
Proof.
  unfold payload_ok, FT_DATA, FT_HEADERS, FT_CANCEL_PUSH, FT_SETTINGS,
         FT_PUSH_PROMISE, FT_GOAWAY, FT_MAX_PUSH_ID.
  intros [H|[H|H]]; rewrite H.
  - destruct (Nat.eqb ty 0) eqn:E0; [apply Nat.eqb_eq in E0, H; lia|].
    destruct (Nat.eqb ty 1) eqn:E1; [apply Nat.eqb_eq in E1, H; lia|].
    apply one_varint_exact.
  - destruct (Nat.eqb ty 0) eqn:E0; [apply Nat.eqb_eq in E0, H; lia|].
    destruct (Nat.eqb ty 1) eqn:E1; [apply Nat.eqb_eq in E1, H; lia|].
    destruct (Nat.eqb ty 3) eqn:E3; [apply Nat.eqb_eq in E3, H; lia|].
    destruct (Nat.eqb ty 4) eqn:E4; [apply Nat.eqb_eq in E4, H; lia|].
    destruct (Nat.eqb ty 5) eqn:E5; [apply Nat.eqb_eq in E5, H; lia|].
    apply one_varint_exact.
  - destruct (Nat.eqb ty 0) eqn:E0; [apply Nat.eqb_eq in E0, H; lia|].
    destruct (Nat.eqb ty 1) eqn:E1; [apply Nat.eqb_eq in E1, H; lia|].
    destruct (Nat.eqb ty 3) eqn:E3; [apply Nat.eqb_eq in E3, H; lia|].
    destruct (Nat.eqb ty 4) eqn:E4; [apply Nat.eqb_eq in E4, H; lia|].
    destruct (Nat.eqb ty 5) eqn:E5; [apply Nat.eqb_eq in E5, H; lia|].
    destruct (Nat.eqb ty 7) eqn:E7; [apply Nat.eqb_eq in E7, H; lia|].
    apply one_varint_exact.
Qed.

(** ** The reserved HTTP/2 types (RFC 9114 §7.2.8) *)
Theorem h2_reserved_is_frame_unexpected r sk f :
  h2_reserved (h3_type f) = true ->
  frame_verdict r sk f = Some H3_FRAME_UNEXPECTED.
Proof. unfold frame_verdict. intros H. rewrite H. reflexivity. Qed.

(** An unknown type that is not one of those four is accepted anywhere,
    whatever its payload: RFC 9114 §9 requires implementations to ignore
    unknown protocol elements, and ignoring them is what keeps the frame
    list -- and so the message boundary -- the same for every receiver. *)
Theorem unknown_type_accepted r sk f :
  h3_known_type (h3_type f) = false ->
  h2_reserved (h3_type f) = false ->
  frame_verdict r sk f = None.
Proof.
  unfold frame_verdict, payload_ok, placement_ok, h3_known_type,
         FT_DATA, FT_HEADERS, FT_CANCEL_PUSH, FT_SETTINGS,
         FT_PUSH_PROMISE, FT_GOAWAY, FT_MAX_PUSH_ID.
  intros K H. rewrite H.
  destruct (Nat.eqb (h3_type f) 0) eqn:E0; [discriminate|].
  destruct (Nat.eqb (h3_type f) 1) eqn:E1; [discriminate|].
  destruct (Nat.eqb (h3_type f) 3) eqn:E3; [discriminate|].
  destruct (Nat.eqb (h3_type f) 4) eqn:E4; [discriminate|].
  destruct (Nat.eqb (h3_type f) 5) eqn:E5; [discriminate|].
  destruct (Nat.eqb (h3_type f) 7) eqn:E7; [discriminate|].
  destruct (Nat.eqb (h3_type f) 13) eqn:ED; [discriminate|].
  reflexivity.
Qed.

(** ** Placement (RFC 9114 §7.2.1, §7.2.2, §7.2.6) *)
Theorem data_on_control_is_frame_unexpected r pl :
  frame_verdict r SkControl (mkH3Frame FT_DATA pl) = Some H3_FRAME_UNEXPECTED.
Proof. reflexivity. Qed.

Theorem headers_on_control_is_frame_unexpected r pl :
  frame_verdict r SkControl (mkH3Frame FT_HEADERS pl) = Some H3_FRAME_UNEXPECTED.
Proof. reflexivity. Qed.

Theorem goaway_off_control_is_frame_unexpected r pl :
  frame_verdict r SkRequest (mkH3Frame FT_GOAWAY pl) = Some H3_FRAME_UNEXPECTED
  /\ frame_verdict r SkPush (mkH3Frame FT_GOAWAY pl) = Some H3_FRAME_UNEXPECTED.
Proof. split; reflexivity. Qed.

Theorem push_promise_on_push_stream_is_frame_unexpected r pl :
  frame_verdict r SkPush (mkH3Frame FT_PUSH_PROMISE pl)
  = Some H3_FRAME_UNEXPECTED.
Proof. reflexivity. Qed.

(** DATA and HEADERS are the only types that carry a message, and they
    are allowed on exactly the two kinds of stream that carry one. *)
Theorem message_types_only_on_message_streams ty sk :
  Nat.eqb ty FT_DATA = true \/ Nat.eqb ty FT_HEADERS = true ->
  placement_ok ty sk = true -> sk = SkRequest \/ sk = SkPush.
Proof.
  intros [H|H]; apply Nat.eqb_eq in H; subst ty;
    destruct sk; cbn; intros P; try discriminate P; auto.
Qed.

(** ** GOAWAY's identifier (RFC 9114 §7.2.6) *)
Theorem client_rejects_wrong_goaway_id pl id :
  varint pl = Some (id, []) -> Nat.eqb (id mod 4) 0 = false ->
  frame_verdict H3Client SkControl (mkH3Frame FT_GOAWAY pl) = Some H3_ID_ERROR.
Proof.
  intros V M. unfold frame_verdict. cbn [h3_type h3_payload].
  unfold h2_reserved, placement_ok, payload_ok, FT_GOAWAY,
         FT_DATA, FT_HEADERS, FT_CANCEL_PUSH, FT_SETTINGS, FT_PUSH_PROMISE,
         FT_MAX_PUSH_ID.
  cbn [Nat.eqb negb orb andb].
  unfold one_varint. rewrite V. cbn [negb].
  unfold goaway_id_ok. rewrite V, M. reflexivity.
Qed.

(** The same frame is fine for a server, because a GOAWAY a client sends
    carries a push ID and not a stream ID. *)
Theorem server_accepts_any_goaway_id pl id :
  varint pl = Some (id, []) ->
  frame_verdict H3Server SkControl (mkH3Frame FT_GOAWAY pl) = None.
Proof.
  intros V. unfold frame_verdict. cbn [h3_type h3_payload].
  unfold h2_reserved, placement_ok, payload_ok, FT_GOAWAY,
         FT_DATA, FT_HEADERS, FT_CANCEL_PUSH, FT_SETTINGS, FT_PUSH_PROMISE,
         FT_MAX_PUSH_ID.
  cbn [Nat.eqb negb orb andb].
  unfold one_varint. rewrite V. cbn [negb].
  unfold goaway_id_ok. cbn [negb andb]. reflexivity.
Qed.

(** ** This layer never raises a stream error

    Every clause in §7.1, §7.2.8 and §10.8 is a connection error, so the
    frame layer has no verdict that merely kills one stream.  Stated as:
    the only codes [frame_verdict] can produce are the three connection
    errors above. *)
Theorem frame_layer_errors_are_connection_errors r sk f e :
  frame_verdict r sk f = Some e ->
  e = H3_FRAME_UNEXPECTED \/ e = H3_FRAME_ERROR \/ e = H3_ID_ERROR.
Proof.
  unfold frame_verdict.
  destruct (h2_reserved (h3_type f)); [intros H; injection H as <-; auto|].
  destruct (negb (placement_ok (h3_type f) sk)); [intros H; injection H as <-; auto|].
  destruct (negb (payload_ok (h3_type f) (h3_payload f)));
    [intros H; injection H as <-; auto|].
  destruct (Nat.eqb (h3_type f) FT_GOAWAY && negb (goaway_id_ok r (h3_payload f)));
    [intros H; injection H as <-; auto|discriminate].
Qed.

(** ** Agreement with the existing wire layer

    [H3Wire.h3_frames_fuel] takes the receiver's type-rejection as a
    parameter; with nothing rejected it is this file's parse.  So H3-S1
    generalizes [H3Wire] rather than replacing it, and the smuggling
    results that stand on [H3Wire] still stand. *)
Lemma scan_fuel_agrees fuel :
  forall x fs, h3_scan_fuel fuel x = SOk fs ->
               h3_frames_fuel (fun _ => false) fuel x = HOk fs.
Proof.
  induction fuel as [|fuel IH]; intros x fs H; [discriminate|].
  cbn [h3_scan_fuel] in H. cbn [h3_frames_fuel].
  destruct x as [|b x']; [injection H as <-; reflexivity|].
  destruct (varint (b :: x')) as [[ty x1]|] eqn:V1; [|discriminate].
  destruct (varint x1) as [[len x2]|] eqn:V2; [|discriminate].
  destruct (take len x2) as [[pl rest]|] eqn:TK; [|discriminate].
  destruct (h3_scan_fuel fuel rest) as [fs'| |] eqn:SC; try discriminate.
  injection H as <-. cbn [negb]. rewrite (IH rest fs' SC). reflexivity.
Qed.

Theorem scan_agrees_with_h3wire x fs :
  h3_scan_fuel (S (length x)) x = SOk fs ->
  h3_frames (fun _ => false) x = HOk fs.
Proof. unfold h3_frames. apply scan_fuel_agrees. Qed.

(** ** Worked frames *)

(** A GOAWAY whose payload is the one-byte varint 4: a client-initiated
    bidirectional stream ID, so a client accepts it. *)
Example goaway_id_4_ok :
  frame_verdict H3Client SkControl (mkH3Frame FT_GOAWAY [x04]) = None.
Proof. vm_compute. reflexivity. Qed.

(** The same frame with ID 5, a client-initiated unidirectional stream:
    H3_ID_ERROR. *)
Example goaway_id_5_rejected :
  frame_verdict H3Client SkControl (mkH3Frame FT_GOAWAY [x05]) = Some H3_ID_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** One byte too many after the ID is H3_FRAME_ERROR, not H3_ID_ERROR:
    the shape check comes first (§7.1 before §7.2.6). *)
Example goaway_trailing_byte_is_frame_error :
  frame_verdict H3Client SkControl (mkH3Frame FT_GOAWAY [x04; x00])
  = Some H3_FRAME_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** A payload that ends inside the ID: the two-byte form promises two
    bytes and only one is there. *)
Example goaway_truncated_id_is_frame_error :
  frame_verdict H3Client SkControl (mkH3Frame FT_GOAWAY [x40])
  = Some H3_FRAME_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example empty_goaway_is_frame_error :
  frame_verdict H3Server SkControl (mkH3Frame FT_GOAWAY [])
  = Some H3_FRAME_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** SETTINGS: two complete pairs, then the same bytes with the last value
    missing. *)
Example settings_two_pairs_ok :
  payload_ok FT_SETTINGS [x01; x40; x00; x06; x04] = true.
Proof. vm_compute. reflexivity. Qed.

Example settings_dangling_identifier_rejected :
  payload_ok FT_SETTINGS [x01; x40; x00; x06] = false.
Proof. vm_compute. reflexivity. Qed.

Example settings_empty_ok : payload_ok FT_SETTINGS [] = true.
Proof. vm_compute. reflexivity. Qed.

(** PRIORITY (0x02), which HTTP/2 has and HTTP/3 does not. *)
Example h2_priority_rejected :
  frame_verdict H3Server SkRequest (mkH3Frame 2 [x00; x00; x00; x00; x00])
  = Some H3_FRAME_UNEXPECTED.
Proof. vm_compute. reflexivity. Qed.

Example h2_ping_rejected :
  frame_verdict H3Client SkControl (mkH3Frame 6 []) = Some H3_FRAME_UNEXPECTED.
Proof. vm_compute. reflexivity. Qed.

(** A greasing type (0x21 = 0x1f * 1 + 0x02) is accepted with any
    payload on any stream. *)
Example grease_type_accepted :
  frame_verdict H3Server SkRequest (mkH3Frame 33 [x61; x62]) = None.
Proof. vm_compute. reflexivity. Qed.

Example grease_type_accepted_on_control :
  frame_verdict H3Client SkControl (mkH3Frame 33 [x61; x62]) = None.
Proof. vm_compute. reflexivity. Qed.

(** DATA and HEADERS on a request stream. *)
Example data_on_request_ok :
  frame_verdict H3Server SkRequest (mkH3Frame FT_DATA [x61]) = None.
Proof. vm_compute. reflexivity. Qed.

Example headers_on_request_ok :
  frame_verdict H3Server SkRequest (mkH3Frame FT_HEADERS [x82]) = None.
Proof. vm_compute. reflexivity. Qed.

Example settings_on_request_rejected :
  frame_verdict H3Server SkRequest (mkH3Frame FT_SETTINGS [])
  = Some H3_FRAME_UNEXPECTED.
Proof. vm_compute. reflexivity. Qed.

Example cancel_push_off_control_rejected :
  frame_verdict H3Server SkRequest (mkH3Frame FT_CANCEL_PUSH [x00])
  = Some H3_FRAME_UNEXPECTED.
Proof. vm_compute. reflexivity. Qed.

Example max_push_id_on_control_ok :
  frame_verdict H3Server SkControl (mkH3Frame FT_MAX_PUSH_ID [x0a]) = None.
Proof. vm_compute. reflexivity. Qed.

(** A whole request stream: HEADERS(1 byte) then DATA(2 bytes). *)
Example scan_headers_then_data :
  h3_scan true [x01; x01; x82; x00; x02; x61; x62]
  = SOk [mkH3Frame 1 [x82]; mkH3Frame 0 [x61; x62]].
Proof. vm_compute. reflexivity. Qed.

Example run_headers_then_data_accepted :
  h3_run H3Server SkRequest true [x01; x01; x82; x00; x02; x61; x62]
  = SOk [mkH3Frame 1 [x82]; mkH3Frame 0 [x61; x62]].
Proof. vm_compute. reflexivity. Qed.

(** The same stream read as a control stream: the first frame is already
    H3_FRAME_UNEXPECTED, and the frames read off the wire are the same. *)
Example run_headers_then_data_on_control_rejected :
  h3_run H3Server SkControl true [x01; x01; x82; x00; x02; x61; x62]
  = SErr H3_FRAME_UNEXPECTED.
Proof. vm_compute. reflexivity. Qed.

(** A stream that ends one byte into the DATA payload: an error only if
    the stream ended cleanly. *)
Example scan_truncated_payload_clean :
  h3_scan true [x01; x01; x82; x00; x02; x61] = SErr H3_FRAME_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example scan_truncated_payload_open :
  h3_scan false [x01; x01; x82; x00; x02; x61] = SMore.
Proof. vm_compute. reflexivity. Qed.

(** Truncation inside the length field, not the payload. *)
Example scan_truncated_length_clean :
  h3_scan true [x01; x40] = SErr H3_FRAME_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example scan_empty_stream_ok : h3_scan true [] = SOk [].
Proof. vm_compute. reflexivity. Qed.
