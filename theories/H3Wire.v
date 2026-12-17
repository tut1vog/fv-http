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

(** ** The frames already complete, and frames on a longer stream

    [h3_frames] says how the stream's bytes split into frames, but on a
    truncated last frame it does not say which frames came before it.
    [h3_scan3] keeps them: the complete frames, and how the scan stopped.
    The receiver acts on each frame as it is completed (RFC 9114 §4.1:
    "Receipt of an invalid sequence of frames MUST be treated as a
    connection error"), so what the complete frames show must not be
    forgotten when a partial frame follows.  The sixth step of the
    review work ([Observe]) found that [h3_front] forgot it: a stream
    with a DATA frame before HEADERS was H3_FRAME_UNEXPECTED, and the
    same stream with half of one more frame was "still open". *)
Inductive scan_end := ScDone | ScErr | ScTrunc.

Fixpoint h3_scan3 (reject : nat -> bool) (fuel : nat) (x : bytes)
  : list h3frame * scan_end :=
  match fuel with
  | 0 => ([], ScTrunc)
  | S fuel' =>
      match x with
      | [] => ([], ScDone)
      | _ =>
          match varint x with
          | None => ([], ScTrunc)
          | Some (ty, x1) =>
              if reject ty then ([], ScErr)
              else
                match varint x1 with
                | None => ([], ScTrunc)
                | Some (len, x2) =>
                    match take len x2 with
                    | None => ([], ScTrunc)
                    | Some (pl, rest) =>
                        let (fs, e) := h3_scan3 reject fuel' rest in
                        (mkH3Frame ty pl :: fs, e)
                    end
                end
          end
      end
  end.

Definition h3_done (reject : nat -> bool) (x : bytes) : list h3frame :=
  fst (h3_scan3 reject (S (length x)) x).

Lemma h3_scan3_frames reject fuel x :
  h3_frames_fuel reject fuel x
  = match h3_scan3 reject fuel x with
    | (fs, ScDone) => HOk fs
    | (_, ScErr) => HFrameErr
    | (_, ScTrunc) => HTrunc
    end.
Proof.
  revert x. induction fuel as [|fuel IH]; intros x; [reflexivity|].
  cbn [h3_frames_fuel h3_scan3]. destruct x as [|b x']; [reflexivity|].
  destruct (varint (b :: x')) as [[ty x1]|]; [|reflexivity].
  destruct (reject ty); [reflexivity|].
  destruct (varint x1) as [[len x2]|]; [|reflexivity].
  destruct (take len x2) as [[pl rest]|]; [|reflexivity].
  rewrite IH. destruct (h3_scan3 reject fuel rest) as [fs [| |]]; reflexivity.
Qed.

Lemma take_len n x u r : take n x = Some (u, r) -> length x = n + length r.
Proof.
  revert x u. induction n as [|n IH]; intros x u.
  - cbn. intros E. injection E as <- <-. reflexivity.
  - destruct x as [|b x]; [discriminate|]. cbn.
    destruct (take n x) as [[u' r']|] eqn:T; [|discriminate].
    intros E. injection E as <- <-. rewrite (IH x u' T). reflexivity.
Qed.

Lemma take_app_some n x z u r : take n x = Some (u, r) -> take n (x ++ z) = Some (u, r ++ z).
Proof.
  revert x u. induction n as [|n IH]; intros x u.
  - cbn. intros E. injection E as <- <-. reflexivity.
  - destruct x as [|b x]; [discriminate|]. cbn.
    destruct (take n x) as [[u' r']|] eqn:T; [|discriminate].
    intros E. injection E as <- <-. rewrite (IH x u' T). reflexivity.
Qed.

Lemma vi_len_pos b : 1 <= vi_len b.
Proof. unfold vi_len. destruct (bnat b / 64) as [|[|[|]]]; lia. Qed.

Lemma varint_len x n r : varint x = Some (n, r) -> length r < length x.
Proof.
  unfold varint. destruct x as [|b x']; [discriminate|].
  destruct (take (vi_len b) (b :: x')) as [[u rest]|] eqn:T; [|discriminate].
  destruct u as [|b0 u']; [discriminate|]. intros E. injection E as _ <-.
  apply take_len in T. pose proof (vi_len_pos b). lia.
Qed.

Lemma varint_app x z n r : varint x = Some (n, r) -> varint (x ++ z) = Some (n, r ++ z).
Proof.
  unfold varint. destruct x as [|b x']; [discriminate|]. cbn [app].
  destruct (take (vi_len b) (b :: x')) as [[u rest]|] eqn:T; [|discriminate].
  pose proof (take_app_some _ _ z _ _ T) as T'. cbn [app] in T'. rewrite T'.
  destruct u as [|b0 u']; [discriminate|]. intros E. injection E as <- <-. reflexivity.
Qed.

(** Enough fuel is enough: every frame takes at least two bytes. *)
Lemma h3_scan3_fuel reject f1 f2 x :
  length x < f1 -> length x < f2 -> h3_scan3 reject f1 x = h3_scan3 reject f2 x.
Proof.
  revert f2 x. induction f1 as [|f1 IH]; intros f2 x L1 L2; [lia|].
  destruct f2 as [|f2]; [lia|]. cbn [h3_scan3].
  destruct x as [|b x']; [reflexivity|].
  destruct (varint (b :: x')) as [[ty x1]|] eqn:V1; [|reflexivity].
  destruct (reject ty); [reflexivity|].
  destruct (varint x1) as [[len x2]|] eqn:V2; [|reflexivity].
  destruct (take len x2) as [[pl rest]|] eqn:T; [|reflexivity].
  apply varint_len in V1. apply varint_len in V2. apply take_len in T.
  rewrite (IH f2 rest) by lia. reflexivity.
Qed.

(** On a longer stream the complete frames of a prefix stay complete
    frames, in front; an error stays the same error. *)
Lemma h3_scan3_app reject n : forall x z g,
  length x < n -> length (x ++ z) < g ->
  exists fs' e', h3_scan3 reject g (x ++ z) = (fst (h3_scan3 reject n x) ++ fs', e')
    /\ (snd (h3_scan3 reject n x) = ScErr -> fs' = [] /\ e' = ScErr)
    /\ (snd (h3_scan3 reject n x) = ScDone -> h3_scan3 reject g z = (fs', e')).
Proof.
  induction n as [|n IH]; intros x z g Lx Lg; [lia|].
  destruct g as [|g]; [lia|].
  destruct x as [|b x'].
  - cbn [app]. assert (E0 : h3_scan3 reject (S n) [] = ([], ScDone)) by reflexivity.
    rewrite E0. cbn [fst snd app].
    exists (fst (h3_scan3 reject (S g) z)), (snd (h3_scan3 reject (S g) z)).
    split; [apply surjective_pairing|]. split; [discriminate|intros _; apply surjective_pairing].
  - cbn [h3_scan3 app].
    destruct (varint (b :: x')) as [[ty x1]|] eqn:V1.
    2:{ cbn [fst snd].
        match goal with |- exists _ _, ?L = _ /\ _ => exists (fst L), (snd L) end.
        split; [cbn [app]; apply surjective_pairing|split; discriminate]. }
    pose proof (varint_app _ z _ _ V1) as V1'. cbn [app] in V1'. rewrite V1'.
    destruct (reject ty).
    { exists [], ScErr. cbn [fst snd]. split; [reflexivity|]. split; [intros _; split; reflexivity|discriminate]. }
    destruct (varint x1) as [[len x2]|] eqn:V2.
    2:{ cbn [fst snd].
        match goal with |- exists _ _, ?L = _ /\ _ => exists (fst L), (snd L) end.
        split; [cbn [app]; apply surjective_pairing|split; discriminate]. }
    rewrite (varint_app _ z _ _ V2).
    destruct (take len x2) as [[pl rest]|] eqn:T.
    2:{ cbn [fst snd].
        match goal with |- exists _ _, ?L = _ /\ _ => exists (fst L), (snd L) end.
        split; [cbn [app]; apply surjective_pairing|split; discriminate]. }
    rewrite (take_app_some _ _ z _ _ T).
    pose proof (varint_len _ _ _ V1) as L1. pose proof (varint_len _ _ _ V2) as L2.
    pose proof (take_len _ _ _ _ T) as L3.
    rewrite length_app in Lg. cbn [length] in Lx, Lg, L1.
    destruct (IH rest z g ltac:(lia) ltac:(rewrite length_app; lia)) as (fs' & e' & E & Er & Ed).
    rewrite E. destruct (h3_scan3 reject n rest) as [fs0 e0]. cbn [fst snd] in *.
    exists fs', e'. split; [reflexivity|]. split; [exact Er|].
    intros D. transitivity (h3_scan3 reject g z); [|apply Ed; exact D].
    rewrite <- (h3_scan3_fuel reject (S g) g z) by lia. reflexivity.
Qed.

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
  | HTrunc =>
      (** §7.1; but a frame sequence the complete frames already show to
          be invalid stays H3_FRAME_UNEXPECTED (§4.1) *)
      match h3_assemble false (h3_done reject x) with
      | NErr => NErr
      | _ => if ended then NTrunc else NOpen
      end
  end.

Lemma h3_tail_none_app hdr acc fs fs' :
  fst (h3_tail hdr acc fs) = None -> fst (h3_tail hdr acc (fs ++ fs')) = None.
Proof.
  revert acc. induction fs as [|f fs IH]; intros acc; [discriminate|].
  cbn [h3_tail app].
  destruct (Nat.eqb (h3_type f) H3_DATA); [apply IH|].
  destruct (Nat.eqb (h3_type f) H3_HEADERS); [|apply IH].
  destruct (existsb is_msg_frame fs) eqn:E; [|discriminate].
  rewrite existsb_app, E. reflexivity.
Qed.

(** A frame sequence found invalid stays invalid on a longer stream,
    ended or not. *)
Lemma h3_assemble_err_app ended ended' fs fs' :
  h3_assemble ended fs = NErr -> h3_assemble ended' (fs ++ fs') = NErr.
Proof.
  induction fs as [|f fs IH]; cbn [h3_assemble app]; [destruct ended; discriminate|].
  destruct (Nat.eqb (h3_type f) H3_HEADERS).
  - destruct (h3_tail (h3_payload f) [] fs) as [[m|] b] eqn:Tl; [destruct ended; discriminate|].
    intros _. pose proof (h3_tail_none_app (h3_payload f) [] fs fs') as N.
    rewrite Tl in N. specialize (N eq_refl).
    destruct (h3_tail (h3_payload f) [] (fs ++ fs')) as [[m|] b']; [discriminate N|reflexivity].
  - destruct (Nat.eqb (h3_type f) H3_DATA); [reflexivity|exact IH].
Qed.

Lemma h3_frames_scan3 reject x :
  h3_frames reject x
  = match h3_scan3 reject (S (length x)) x with
    | (fs, ScDone) => HOk fs
    | (_, ScErr) => HFrameErr
    | (_, ScTrunc) => HTrunc
    end.
Proof. apply h3_scan3_frames. Qed.

(** Final stability of the frame layer (review step 6, [Observe]): an
    error on a stream that has not ended is still that error however the
    stream goes on and whether or not it then ends. *)
Theorem h3_front_err_app reject ended x z ended' :
  h3_front reject ended x = NErr -> h3_front reject ended' (x ++ z) = NErr.
Proof.
  unfold h3_front, h3_done. rewrite !h3_frames_scan3.
  destruct (h3_scan3_app reject (S (length x)) x z (S (length (x ++ z))) ltac:(lia) ltac:(lia))
    as (fs' & e' & E & Er & _).
  rewrite E. destruct (h3_scan3 reject (S (length x)) x) as [fs e]. cbn [fst snd] in *.
  intros H.
  assert (A : e = ScErr \/ h3_assemble false fs = NErr).
  { destruct e; [right| left; reflexivity|right].
    - destruct ended; [|exact H].
      (* an ended stream whose frames are all complete: [h3_assemble true] *)
      revert H. clear. induction fs as [|f fs IH]; cbn [h3_assemble]; [discriminate|].
      destruct (Nat.eqb (h3_type f) H3_HEADERS).
      + destruct (h3_tail (h3_payload f) [] fs) as [[m|] b]; [discriminate|reflexivity].
      + destruct (Nat.eqb (h3_type f) H3_DATA); [reflexivity|exact IH].
    - destruct (h3_assemble false fs); try reflexivity; destruct ended; discriminate. }
  destruct A as [Ee|A].
  - destruct (Er Ee) as [-> ->]. reflexivity.
  - destruct e'; cbn [fst].
    + exact (h3_assemble_err_app false ended' fs fs' A).
    + reflexivity.
    + rewrite (h3_assemble_err_app false false fs fs' A). reflexivity.
Qed.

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
    [apply h3_assemble_ended_decides|cbn; discriminate|].
  destruct (h3_assemble false (h3_done reject x)); discriminate.
Qed.

Theorem h3_front_open_not_ended reject ended x :
  h3_front reject ended x = NOpen -> ended = false.
Proof.
  destruct ended; [intros H; exfalso; exact (h3_front_ended_decides reject x H)|reflexivity].
Qed.

Theorem h3_front_trunc_iff reject ended x :
  h3_front reject ended x = NTrunc
  <-> ended = true /\ h3_frames reject x = HTrunc /\ h3_assemble false (h3_done reject x) <> NErr.
Proof.
  unfold h3_front. split.
  - destruct (h3_frames reject x) as [fs| |].
    + intros H. exfalso. exact (h3_assemble_not_trunc ended fs H).
    + discriminate.
    + destruct (h3_assemble false (h3_done reject x)) eqn:A; try discriminate;
        destruct ended; try discriminate; intros _; split; try reflexivity; split; congruence.
  - intros (-> & -> & N). destruct (h3_assemble false (h3_done reject x)); try reflexivity.
    exfalso. exact (N eq_refl).
Qed.

(** The same bytes on a stream that has not ended are not an error,
    unless the frames already complete are an invalid sequence. *)
Theorem h3_front_trunc_open reject x :
  h3_frames reject x = HTrunc -> h3_assemble false (h3_done reject x) <> NErr ->
  h3_front reject false x = NOpen.
Proof.
  unfold h3_front. intros -> N. destruct (h3_assemble false (h3_done reject x)); try reflexivity.
  exfalso. exact (N eq_refl).
Qed.

(** The case the review found: DATA before HEADERS, then the first byte
    of another frame.  Before the change this stream was "open". *)
Example h3_front_remembers_sequence_error :
  h3_front (fun _ => false) false [Byte.x00; Byte.x00; Byte.x00] = NErr.
Proof. reflexivity. Qed.

(** Same conclusion as in HTTP/2, reached the same way: the wire-layer
    decision point decides whether, not what. *)
Theorem h3_front_profile_free r1 r2 ended x m1 m2 :
  h3_front r1 ended x = NOk m1 -> h3_front r2 ended x = NOk m2 -> m1 = m2.
Proof.
  unfold h3_front.
  destruct (h3_frames r1 x) as [fs1| |] eqn:F1; [|discriminate|destruct (h3_assemble false (h3_done _ x)); try discriminate; destruct ended; discriminate].
  destruct (h3_frames r2 x) as [fs2| |] eqn:F2; [|discriminate|destruct (h3_assemble false (h3_done _ x)); try discriminate; destruct ended; discriminate].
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
