(** * The HTTP/3 wire layer, and the two cross-version asymmetries.

    Step 5 of [docs/h2-h3-design.md] §11.  Input is the bytes of one
    client-initiated bidirectional QUIC stream, plus how it ended; QUIC
    itself is trusted ([docs/h2-h3-design.md] §1).  Frames are a
    variable-length integer type and a variable-length integer length
    (RFC 9114 §7.1), so the boundary argument of [H2Wire] applies again
    and is even shorter here.

    Two things HTTP/3 contributes that HTTP/2 does not:

    - [h3_at_most_one_request]: a client "MUST send only a single request
      on a given stream" (§4.1), so the front end of an HTTP/3 hop cannot
      produce a *sequence* of requests at all.  Smuggling on the H3 side
      is ruled out by the shape of the protocol, not by a proof about
      boundaries.
    - [h3_conformance_stronger] and [h3_rejects_sp_path]: RFC 9114 leaves
      less freedom than RFC 9113 at the two validation points
      ([docs/h2-h3-design.md] §6.1, §6.4), so the routing witness that is
      RFC-internal for HTTP/2 is not available in HTTP/3 -- while
      implementations share one validator between the versions. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Downgrade H2Wire H2Msg.
Import ListNotations.

(** ** Variable-length integers (RFC 9000 §16)
    The two most significant bits of the first byte give the length. *)

Definition vi_len (b : byte) : nat :=
  match bnat b / 64 with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | _ => 8
  end.

Fixpoint be (u : bytes) : nat :=
  match u with
  | [] => 0
  | b :: u' => bnat b * (256 ^ length u') + be u'
  end.

Definition varint (x : bytes) : option (nat * bytes) :=
  match x with
  | [] => None
  | b :: _ =>
      match take (vi_len b) x with
      | None => None
      | Some (u, rest) =>
          match u with
          | [] => None
          | b0 :: u' => Some (be ((match Byte.of_nat (bnat b0 mod 64) with
                                   | Some c => c
                                   | None => b0
                                   end) :: u'), rest)
          end
      end
  end.

Record h3frame := mkH3Frame {
  h3_type : nat;
  h3_payload : bytes;
}.

Definition H3_DATA := 0.
Definition H3_HEADERS := 1.

Inductive h3_result :=
| HOk (fs : list h3frame)
| HFrameErr                  (** H3_FRAME_ERROR or H3_FRAME_UNEXPECTED *)
| HTrunc.                    (** the stream is not finished yet *)

(** [reject] is the receiver's view of which frame types must not appear
    on a request stream -- the [Downgrade.H3KnownFrameTypes] decision
    point: a type it recognizes as control-only is an error, a type it
    does not recognize at all MUST be ignored (RFC 9114 §4.1, §9). *)
Fixpoint h3_frames_fuel (reject : nat -> bool) (fuel : nat) (x : bytes)
  : h3_result :=
  match fuel with
  | 0 => HTrunc
  | S fuel' =>
      match x with
      | [] => HOk []
      | _ =>
          match varint x with
          | None => HTrunc
          | Some (ty, x1) =>
              if reject ty then HFrameErr
              else
                match varint x1 with
                | None => HTrunc
                | Some (len, x2) =>
                    match take len x2 with
                    | None => HTrunc    (** truncated last frame *)
                    | Some (pl, rest) =>
                        match h3_frames_fuel reject fuel' rest with
                        | HOk fs => HOk (mkH3Frame ty pl :: fs)
                        | r => r
                        end
                    end
                end
          end
      end
  end.

Definition h3_frames (reject : nat -> bool) (x : bytes) : h3_result :=
  h3_frames_fuel reject (S (length x)) x.

Lemma h3_frames_fuel_reject_irrelevant r1 r2 fuel :
  forall x fs1 fs2,
    h3_frames_fuel r1 fuel x = HOk fs1 ->
    h3_frames_fuel r2 fuel x = HOk fs2 ->
    fs1 = fs2.
Proof.
  induction fuel as [|fuel IH]; intros x fs1 fs2 H1 H2; [discriminate|].
  cbn [h3_frames_fuel] in H1, H2.
  destruct x as [|b x']; [injection H1 as <-; injection H2 as <-; reflexivity|].
  destruct (varint (b :: x')) as [[ty x1]|] eqn:V1; [|discriminate].
  destruct (r1 ty) eqn:R1; [discriminate|].
  destruct (r2 ty) eqn:R2; [discriminate|].
  destruct (varint x1) as [[len x2]|] eqn:V2; [|discriminate].
  destruct (take len x2) as [[pl rest]|] eqn:T; [|discriminate].
  destruct (h3_frames_fuel r1 fuel rest) as [g1| |] eqn:E1; try discriminate.
  destruct (h3_frames_fuel r2 fuel rest) as [g2| |] eqn:E2; try discriminate.
  injection H1 as <-. injection H2 as <-. f_equal. apply (IH rest g1 g2 E1 E2).
Qed.

(** As in HTTP/2: the only wire-layer decision point cannot move a
    boundary, it can only turn acceptance into a connection error. *)
Theorem h3_frames_reject_irrelevant r1 r2 x fs1 fs2 :
  h3_frames r1 x = HOk fs1 -> h3_frames r2 x = HOk fs2 -> fs1 = fs2.
Proof. apply h3_frames_fuel_reject_irrelevant. Qed.

(** ** One stream, one message (RFC 9114 §4.1)
    Frames of unknown type are ignored wherever they appear (§9: "frame
    types that are unknown ... MUST be ignored"), after the trailer
    section too; a DATA frame before any HEADERS, or a DATA or HEADERS
    frame after the trailing HEADERS, is invalid.  (An earlier version
    also rejected an unknown frame after the trailer section.) *)

Record h3msg := mkH3Msg {
  n_header : bytes;
  n_data : list bytes;
  n_trailer : option bytes;
}.

(** The four ways a stream's frames can end up.  [NTrunc] and
    [NIncomplete] were added after T01 of the third external review: the
    frame layer ([H3Frame.h3_scan]) already said that a stream which ends
    cleanly inside a frame is H3_FRAME_ERROR (§7.1), and this entry point
    used to report such a stream as still open.  A stream that ends with
    no HEADERS frame at all is not a frame-sequence error either: §4.1
    names H3_REQUEST_INCOMPLETE for it. *)
Inductive h3asm :=
| NOk (m : h3msg)
| NErr                       (** H3_FRAME_UNEXPECTED: wrong frame sequence *)
| NTrunc                     (** H3_FRAME_ERROR: ended inside a frame (§7.1) *)
| NIncomplete                (** H3_REQUEST_INCOMPLETE: ended before any HEADERS (§4.1) *)
| NOpen.                     (** the stream has not ended yet *)

Definition is_msg_frame (f : h3frame) : bool :=
  Nat.eqb (h3_type f) H3_DATA || Nat.eqb (h3_type f) H3_HEADERS.

Fixpoint h3_tail (hdr : bytes) (acc : list bytes) (fs : list h3frame)
  : option h3msg * bool :=
  match fs with
  | [] => (Some (mkH3Msg hdr acc None), true)
  | f :: fs' =>
      if Nat.eqb (h3_type f) H3_DATA then h3_tail hdr (acc ++ [h3_payload f]) fs'
      else if Nat.eqb (h3_type f) H3_HEADERS then
        if existsb is_msg_frame fs'
        then (None, false)   (** DATA or HEADERS after the trailer section *)
        else (Some (mkH3Msg hdr acc (Some (h3_payload f))), true)
      else h3_tail hdr acc fs'   (** unknown type: ignored *)
  end.

(** [ended] is true when the stream was closed cleanly. *)
Fixpoint h3_assemble (ended : bool) (fs : list h3frame) : h3asm :=
  match fs with
  | [] => if ended then NIncomplete else NOpen   (** no HEADERS at all *)
  | f :: fs' =>
      if Nat.eqb (h3_type f) H3_HEADERS then
        match h3_tail (h3_payload f) [] fs' with
        | (Some m, _) => if ended then NOk m else NOpen
        | (None, _) => NErr
        end
      else if Nat.eqb (h3_type f) H3_DATA then NErr   (** DATA before HEADERS *)
      else h3_assemble ended fs'                      (** unknown: ignored *)
  end.

Definition h3_front (reject : nat -> bool) (ended : bool) (x : bytes) : h3asm :=
  match h3_frames reject x with
  | HOk fs => h3_assemble ended fs
  | HFrameErr => NErr
  | HTrunc => if ended then NTrunc else NOpen   (** §7.1 *)
  end.

(** ** Progress and the place of the end of the stream (T01)

    Once the stream has ended, nothing is left to wait for: the entry
    point decides.  And [ended] matters in exactly two places -- a
    truncated last frame and a message that is still being assembled --
    so a stream that is still open is never reported as an error that
    an ended one would not also be. *)
Lemma h3_assemble_ended_decides fs : h3_assemble true fs <> NOpen.
Proof.
  induction fs as [|f fs IH]; cbn [h3_assemble]; [discriminate|].
  destruct (Nat.eqb (h3_type f) H3_HEADERS).
  - destruct (h3_tail (h3_payload f) [] fs) as [[m|] b]; discriminate.
  - destruct (Nat.eqb (h3_type f) H3_DATA); [discriminate|exact IH].
Qed.

Lemma h3_assemble_not_trunc ended fs : h3_assemble ended fs <> NTrunc.
Proof.
  induction fs as [|f fs IH]; cbn [h3_assemble]; [destruct ended; discriminate|].
  destruct (Nat.eqb (h3_type f) H3_HEADERS).
  - destruct (h3_tail (h3_payload f) [] fs) as [[m|] b]; [destruct ended|]; discriminate.
  - destruct (Nat.eqb (h3_type f) H3_DATA); [discriminate|exact IH].
Qed.

Theorem h3_front_ended_decides reject x : h3_front reject true x <> NOpen.
Proof.
  unfold h3_front. destruct (h3_frames reject x);
    [apply h3_assemble_ended_decides|cbn; discriminate|cbn; discriminate].
Qed.

Theorem h3_front_open_not_ended reject ended x :
  h3_front reject ended x = NOpen -> ended = false.
Proof.
  destruct ended; [intros H; exfalso; exact (h3_front_ended_decides reject x H)|reflexivity].
Qed.

Theorem h3_front_trunc_iff reject ended x :
  h3_front reject ended x = NTrunc <-> ended = true /\ h3_frames reject x = HTrunc.
Proof.
  unfold h3_front. split.
  - destruct (h3_frames reject x) as [fs| |].
    + intros H. exfalso. exact (h3_assemble_not_trunc ended fs H).
    + discriminate.
    + destruct ended; [intros _; split; reflexivity|discriminate].
  - intros [-> ->]. reflexivity.
Qed.

(** The same bytes on a stream that has not ended are not an error. *)
Theorem h3_front_trunc_open reject x :
  h3_frames reject x = HTrunc -> h3_front reject false x = NOpen.
Proof. unfold h3_front. intros ->. reflexivity. Qed.

(** Same conclusion as in HTTP/2, reached the same way: the wire-layer
    decision point decides whether, not what. *)
Theorem h3_front_profile_free r1 r2 ended x m1 m2 :
  h3_front r1 ended x = NOk m1 -> h3_front r2 ended x = NOk m2 -> m1 = m2.
Proof.
  unfold h3_front.
  destruct (h3_frames r1 x) as [fs1| |] eqn:F1; [|discriminate|destruct ended; discriminate].
  destruct (h3_frames r2 x) as [fs2| |] eqn:F2; [|discriminate|destruct ended; discriminate].
  assert (fs1 = fs2) as <- by (eapply h3_frames_reject_irrelevant; eassumption).
  intros H1 H2. rewrite H1 in H2. injection H2 as <-. reflexivity.
Qed.

(** ** One stream carries one request
    RFC 9114 §4.1: "A client MUST send only a single request on a given
    stream."  So on the HTTP/3 side of a hop there is no request
    sequence to disagree about -- the question [Stream.stream_comparable]
    answers for HTTP/1.1 does not arise.  This is the structural reason
    why H3 contributes no new framing risk ([docs/h2-h3-design.md] §4). *)
Definition h3_requests (reject : nat -> bool) (ended : bool) (x : bytes)
  : list h3msg :=
  match h3_front reject ended x with
  | NOk m => [m]
  | _ => []
  end.

Theorem h3_at_most_one_request reject ended x :
  length (h3_requests reject ended x) <= 1.
Proof. unfold h3_requests. destruct (h3_front reject ended x); simpl; lia. Qed.

(** [h3_at_most_one_request] holds by the shape of [h3_requests] alone.
    The obligation behind it -- that a stream carrying more than one
    message is *rejected*, not silently cut to one -- is a separate
    statement about the assembler: a frame sequence with three or more
    HEADERS frames (header section, trailer section, and anything more)
    is H3_FRAME_UNEXPECTED.  A second request with no DATA in between
    reads as a trailer section; that one is rejected by the message
    layer, since a request header section carries pseudo-header fields
    and a trailer section may not ([H2Msg.accept]). *)
Definition n_headers (fs : list h3frame) : nat :=
  length (filter (fun f => Nat.eqb (h3_type f) H3_HEADERS) fs).

Lemma msg_frame_of_headers fs :
  1 <= n_headers fs -> existsb is_msg_frame fs = true.
Proof.
  induction fs as [|f fs IH]; unfold n_headers in *; cbn [filter length existsb]; [lia|].
  unfold is_msg_frame at 1.
  destruct (Nat.eqb (h3_type f) H3_HEADERS); cbn [length]; intros N.
  - rewrite orb_true_r. reflexivity.
  - rewrite (IH N), orb_true_r. reflexivity.
Qed.

Lemma h3_tail_two_headers hdr acc fs :
  2 <= n_headers fs -> fst (h3_tail hdr acc fs) = None.
Proof.
  revert acc. induction fs as [|f fs IH]; intros acc; cbn [n_headers filter length]; [lia|].
  cbn [h3_tail]. unfold n_headers in IH.
  destruct (Nat.eqb (h3_type f) H3_DATA) eqn:D.
  - assert (Nat.eqb (h3_type f) H3_HEADERS = false) as Hh
      by (apply Nat.eqb_eq in D; rewrite D; reflexivity).
    rewrite Hh. apply IH.
  - destruct (Nat.eqb (h3_type f) H3_HEADERS) eqn:Hh; cbn [length].
    + intros N. rewrite msg_frame_of_headers by (unfold n_headers; lia). reflexivity.
    + apply IH.
Qed.

Theorem h3_three_headers_rejected ended fs :
  3 <= n_headers fs -> h3_assemble ended fs = NErr.
Proof.
  induction fs as [|f fs IH]; cbn [n_headers filter length]; [lia|].
  cbn [h3_assemble]. unfold n_headers in IH.
  destruct (Nat.eqb (h3_type f) H3_HEADERS) eqn:Hh; cbn [length].
  - intros N.
    assert (T : fst (h3_tail (h3_payload f) [] fs) = None)
      by (apply h3_tail_two_headers; unfold n_headers; lia).
    destruct (h3_tail (h3_payload f) [] fs) as [[m|] b]; [discriminate T|reflexivity].
  - destruct (Nat.eqb (h3_type f) H3_DATA); [reflexivity|]. apply IH.
Qed.

Theorem h3_second_message_rejected reject ended x fs :
  h3_frames reject x = HOk fs -> 3 <= n_headers fs -> h3_front reject ended x = NErr.
Proof.
  intros F N. unfold h3_front. rewrite F. apply h3_three_headers_rejected. exact N.
Qed.

(** ** Where every HEADERS frame of an accepted stream goes

    The payloads of the HEADERS frames, in order.  An assembled message
    accounts for every one of them: the first is its header section and
    the second, if any, its trailer section -- nothing is dropped.  With
    it, a second request on a stream that has ended has exactly two
    fates ([h3_second_headers_fate_ended]): a frame error
    (H3_FRAME_UNEXPECTED, when a third HEADERS or DATA follows it) or the
    trailer section, which the message layer then judges
    ([H3Msg.h3_second_request_is_error]).  On a stream that has not ended
    there is a third, waiting ([h3_second_headers_fate]). *)
Definition headers_payloads (fs : list h3frame) : list bytes :=
  map h3_payload (filter (fun f => Nat.eqb (h3_type f) H3_HEADERS) fs).

Lemma no_msg_no_headers fs : existsb is_msg_frame fs = false -> headers_payloads fs = [].
Proof.
  induction fs as [|f fs IH]; [reflexivity|].
  cbn [existsb]. intros H. apply orb_false_iff in H as [Hf H].
  unfold headers_payloads in *. cbn [filter].
  unfold is_msg_frame in Hf. apply orb_false_iff in Hf as [_ Hh].
  rewrite Hh. exact (IH H).
Qed.

Lemma h3_tail_headers hdr acc fs m b :
  h3_tail hdr acc fs = (Some m, b) ->
  n_header m = hdr
  /\ headers_payloads fs = match n_trailer m with Some t => [t] | None => [] end.
Proof.
  revert acc. induction fs as [|f fs IH]; intros acc H.
  - cbn in H. injection H as <- _. split; reflexivity.
  - cbn [h3_tail] in H. unfold headers_payloads. cbn [filter].
    destruct (Nat.eqb (h3_type f) H3_DATA) eqn:D.
    + assert (Nat.eqb (h3_type f) H3_HEADERS = false) as Hh
        by (apply Nat.eqb_eq in D; rewrite D; reflexivity).
      rewrite Hh. exact (IH _ H).
    + destruct (Nat.eqb (h3_type f) H3_HEADERS) eqn:Hh.
      * destruct (existsb is_msg_frame fs) eqn:E; [discriminate|].
        injection H as <- _. cbn [map n_header n_trailer]. split; [reflexivity|].
        pose proof (no_msg_no_headers fs E) as N. unfold headers_payloads in N.
        rewrite N. reflexivity.
      * exact (IH _ H).
Qed.

Theorem h3_assemble_headers ended fs m :
  h3_assemble ended fs = NOk m ->
  headers_payloads fs = n_header m :: match n_trailer m with Some t => [t] | None => [] end.
Proof.
  induction fs as [|f fs IH]; cbn [h3_assemble].
  - destruct ended; discriminate.
  - unfold headers_payloads. cbn [filter].
    destruct (Nat.eqb (h3_type f) H3_HEADERS) eqn:Hh.
    + destruct (h3_tail (h3_payload f) [] fs) as [[m'|] b] eqn:T; [|discriminate].
      destruct ended; [|discriminate]. intros E. injection E as <-.
      destruct (h3_tail_headers _ _ _ _ _ T) as [Hd Hp].
      cbn [map]. rewrite Hd. unfold headers_payloads in Hp. rewrite Hp. reflexivity.
    + destruct (Nat.eqb (h3_type f) H3_DATA); [discriminate|]. exact IH.
Qed.

Lemma h3_assemble_incomplete_no_headers ended fs :
  h3_assemble ended fs = NIncomplete -> headers_payloads fs = [].
Proof.
  induction fs as [|f fs IH]; cbn [h3_assemble]; [reflexivity|].
  unfold headers_payloads in *. cbn [filter].
  destruct (Nat.eqb (h3_type f) H3_HEADERS).
  - destruct (h3_tail (h3_payload f) [] fs) as [[m|] b]; [destruct ended|]; discriminate.
  - destruct (Nat.eqb (h3_type f) H3_DATA); [discriminate|exact IH].
Qed.

(** Three outcomes in general: the third, [NOpen], is a stream that has
    not ended yet.  The "exactly two fates" above are those of a stream
    that has ended ([h3_second_headers_fate_ended]). *)
Theorem h3_second_headers_fate reject ended x fs h :
  h3_frames reject x = HOk fs ->
  nth_error (headers_payloads fs) 1 = Some h ->
  h3_front reject ended x = NErr
  \/ h3_front reject ended x = NOpen
  \/ exists m, h3_front reject ended x = NOk m /\ n_trailer m = Some h.
Proof.
  intros F N. unfold h3_front. rewrite F.
  destruct (h3_assemble ended fs) as [m| | | |] eqn:A;
    [| left; reflexivity
     | exfalso; exact (h3_assemble_not_trunc _ _ A)
     | |right; left; reflexivity].
  - right; right. exists m. split; [reflexivity|].
    rewrite (h3_assemble_headers _ _ _ A) in N.
    destruct (n_trailer m) as [t|]; cbn in N; [injection N as ->; reflexivity|discriminate].
  - rewrite (h3_assemble_incomplete_no_headers _ _ A) in N. discriminate.
Qed.

Theorem h3_second_headers_fate_ended reject x fs h :
  h3_frames reject x = HOk fs ->
  nth_error (headers_payloads fs) 1 = Some h ->
  h3_front reject true x = NErr
  \/ exists m, h3_front reject true x = NOk m /\ n_trailer m = Some h.
Proof.
  intros F N.
  destruct (h3_second_headers_fate reject true x fs h F N) as [E|[E|E]].
  - left. exact E.
  - exfalso. exact (h3_front_ended_decides reject x E).
  - right. exact E.
Qed.

(** A frame of unknown type after the trailer section is ignored. *)
Theorem h3_unknown_after_trailer_ignored hdr acc t u :
  h3_type t = H3_HEADERS -> is_msg_frame u = false ->
  h3_tail hdr acc [t; u] = (Some (mkH3Msg hdr acc (Some (h3_payload t))), true).
Proof.
  intros T U. cbn [h3_tail existsb]. rewrite T, U. reflexivity.
Qed.

(** ** The two cross-version asymmetries
    RFC 9114 §4.2 with §10.3 asks for the full field check, and §4.1.2
    lists invalid pseudo-header values among the malformed cases, so the
    message-layer profiles that conform to RFC 9114 are a strict subset
    of those that conform to RFC 9113 ([docs/h2-h3-design.md] §6.1).
    Implementations nevertheless share one validator between the
    versions (nginx's v3 validator is its v2 validator), which is why
    the schema gives both versions the same choice type and separates
    conformance into a predicate. *)

Definition mp_h2_conforming (p : mprofile) : bool := true.

Definition mp_h3_conforming (p : mprofile) : bool :=
  match mp_name p, mp_value p, mp_pseudo p with
  | VFull, VFull, PlSyntax => true
  | _, _, _ => false
  end.

Theorem h3_conformance_stronger p :
  mp_h3_conforming p = true -> mp_h2_conforming p = true.
Proof. intros _. reflexivity. Qed.

Theorem h3_conformance_strictly_stronger :
  exists p, mp_h2_conforming p = true /\ mp_h3_conforming p = false.
Proof. exists p_loose. split; reflexivity. Qed.

(** The routing witness of [docs/h2-h3-design.md] §6.2 -- a [:path] that
    contains SP, accepted by the weakest RFC 9113 reading -- is not
    available in HTTP/3: every RFC 9114-conforming profile rejects it. *)
Definition q_sp_path : h2req :=
  mkH2Req [x47; x45; x54] [x68; x74; x74; x70] (Some [x61])
          [x2f; x61; SP; x2f; x62] [] [] [].

Lemma project_sp_path : project fl_sp_path [] [] = Some q_sp_path.
Proof. vm_compute. reflexivity. Qed.

Lemma pseudo_checks_sp_path_syntax : pseudo_checks PlSyntax q_sp_path = false.
Proof. vm_compute. reflexivity. Qed.

Theorem h3_rejects_sp_path p :
  mp_h3_conforming p = true -> accept p fl_sp_path [] [] = None.
Proof.
  intros H. unfold mp_h3_conforming in H.
  destruct (mp_name p), (mp_value p), (mp_pseudo p) eqn:Hps; try discriminate.
  unfold accept. rewrite project_sp_path. unfold guards.
  rewrite Hps, pseudo_checks_sp_path_syntax.
  rewrite andb_false_r. cbn [andb]. reflexivity.
Qed.

(** By contrast it is accepted under the weakest reading, which is the
    one Go implements -- so the asymmetry is not vacuous. *)
Theorem h2_accepts_sp_path : accept p_loose fl_sp_path [] [] = Some q_sp_path.
Proof. vm_compute. reflexivity. Qed.
