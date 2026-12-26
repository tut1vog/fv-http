(** RFC 9113 §§4, 6. Frame extraction and type-dependent checks.
    The core protocol masks unused flags on receipt; negotiated
    extensions need their own flag and payload decoders. *)
From Stdlib Require Import List Bool ZArith Lia.
From FvHttp Require Import Bytes HFH2Frames HFH2Control HFH2ControlSettings
  HFH2Push HFH2State HFH2StateErrors.
Import ListNotations.
Local Open Scope Z_scope.

Definition mask ty : Z :=
  match ty with
  | 0 => 9
  | 1 => 45
  | 4 => 1
  | 5 => 12
  | 6 => 1
  | 9 => 4
  | _ => 0
  end.

Record header := Header {
  size : Z; kind : Z; bits : Z; sid : Z
}.

Definition receive_header a b c ty flags i j k l :=
  Header (u24 a b c) (u8 ty) (Z.land (u8 flags) (mask (u8 ty))) (stream_id i j k l).

Definition send_header limit a b c ty flags i (j k l : byte) :=
  u24 a b c <= limit /\
  Z.land (u8 flags) (mask (u8 ty)) = u8 flags /\ u8 i < 128.

Theorem no_unannounced_large a b c ty flags i j k l :
  send_header (max_frame defaults) a b c ty flags i j k l -> u24 a b c <= 16384.
Proof. intros [H _]. exact H. Qed.

Theorem sender_bits n a b c ty flags i j k l :
  send_header n a b c ty flags i j k l ->
  bits (receive_header a b c ty flags i j k l) = u8 flags /\ u8 i < 128.
Proof. intros [_ H]. exact H. Qed.

Example ignore_reserved :
  receive_header x00 x00 x00 x01 xff x80 x00 x00 x01 =
  receive_header x00 x00 x00 x01 x2d x00 x00 x00 x01.
Proof. reflexivity. Qed.

Definition flag h n := Z.testbit (bits h) n.
Definition ack h := flag h 0.
Definition padded h := flag h 3.
Definition has_priority h := flag h 5.
Definition done_headers h := flag h 2.

Definition minimum h :=
  match kind h with
  | 0 => if padded h then 1 else 0
  | 1 => (if padded h then 1 else 0) + (if has_priority h then 5 else 0)
  | 5 => 4 + (if padded h then 1 else 0)
  | 7 => 8
  | _ => 0
  end.

Definition width h :=
  match kind h with
  | 2 => size h =? 5
  | 3 | 8 => size h =? 4
  | 4 => if ack h then size h =? 0 else size h mod 6 =? 0
  | 6 => size h =? 8
  | _ => minimum h <=? size h
  end.

Definition stream_ok h :=
  match kind h with
  | 0 | 1 | 2 | 3 | 5 | 9 => negb (sid h =? 0)
  | 4 | 6 | 7 => sid h =? 0
  | _ => true
  end.

Definition size_scope h :=
  if sid h =? 0 then Connection else
  match kind h with
  | 1 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => Connection
  | _ => Stream
  end.

Definition check limit h : option fault :=
  if negb (stream_ok h) then Some (Connection,ProtocolError)
  else if (limit <? size h) || negb (width h) then Some (size_scope h,FrameSizeError)
  else None.

Definition capable limit := 16384 <= limit <= max_payload.

Theorem can_receive limit h :
  capable limit -> size h <= 16384 -> width h = true -> stream_ok h = true ->
  check limit h = None.
Proof.
  intros [L U] S W I. assert (F : (limit <? size h) = false) by (apply Z.ltb_ge; lia).
  unfold check. rewrite I,W,F. reflexivity.
Qed.

Theorem too_large limit h :
  stream_ok h = true -> limit < size h ->
  check limit h = Some (size_scope h,FrameSizeError).
Proof.
  intros S L. apply Z.ltb_lt in L. unfold check. rewrite S,L. reflexivity.
Qed.

Theorem block_size_scope h :
  kind h = 1 \/ kind h = 5 \/ kind h = 9 \/ kind h = 4 \/ sid h = 0 ->
  size_scope h = Connection.
Proof.
  unfold size_scope. intros [E|[E|[E|[E|E]]]]; rewrite E;
    destruct (sid h =? 0); reflexivity.
Qed.

Theorem priority_size limit size flags i :
  i <> 0 -> size <> 5 ->
  check limit (Header size 2 flags i) = Some (Stream,FrameSizeError).
Proof.
  intros N H. apply Z.eqb_neq in N,H.
  unfold check, width, stream_ok, size_scope. cbn [kind sid HFH2Envelope.size].
  rewrite N,H,orb_true_r. reflexivity.
Qed.

Theorem priority_zero limit n flags :
  check limit (Header n 2 flags 0) = Some (Connection,ProtocolError).
Proof. reflexivity. Qed.

Theorem promise_zero limit n flags :
  check limit (Header n 5 flags 0) = Some (Connection,ProtocolError).
Proof. reflexivity. Qed.

Inductive extraction :=
| Incomplete
| Error (f : fault)
| Packet (h : header) (pl rest : bytes).

Definition extract limit (w : bytes) :=
  match w with
  | a::b::c::ty::fl::i::j::k::l::xs =>
    let h := receive_header a b c ty fl i j k l in
    match check limit h with
    | Some f => Error f
    | None => let n := Z.to_nat (size h) in
      if Nat.ltb (length xs) n then Incomplete else Packet h (firstn n xs) (skipn n xs)
    end
  | _ => Incomplete
  end.

Theorem extracted limit w h pl tail :
  extract limit w = Packet h pl tail ->
  check limit h = None /\ length pl = Z.to_nat (size h) /\
  exists prefix, length prefix = 9%nat /\ w = prefix ++ pl ++ tail.
Proof.
  destruct w as [|a [|b [|c [|ty [|fl [|i [|j [|k [|l xs]]]]]]]]]; try discriminate.
  cbn [extract]. set (g := receive_header _ _ _ _ _ _ _ _ _).
  destruct (check limit g) eqn:E; [discriminate|].
  destruct (Nat.ltb _ _) eqn:T; [discriminate|]. apply Nat.ltb_ge in T.
  intros H. injection H as <- <- <-. split; [exact E|].
  split; [rewrite length_firstn; apply Nat.min_l; exact T|].
  exists [a;b;c;ty;fl;i;j;k;l]. split; [reflexivity|]. rewrite firstn_skipn. reflexivity.
Qed.

(** Map the decoded envelope into the connection-wide block machine.
    The other control types keep their payload via [Packet] for their
    dedicated handlers. Unknown types cause no stream transition. *)
Definition strip_priority h pl : option bytes :=
  if has_priority h then
    match pl with _::_::_::_::_::xs => Some xs | _ => None end
  else Some pl.

Definition to_block verify h pl : (fault + frame)%type :=
  let i := Z.to_nat (sid h) in
  match kind h with
  | 0 => inr (HFH2Frames.Data i (flag h 0) (padded h) pl)
  | 1 =>
    match unpad verify (padded h) pl with
    | None => inl (Connection,ProtocolError)
    | Some p =>
      match strip_priority h p with
      | None => inl (Connection,FrameSizeError)
      | Some x => inr (First i (HFH2Frames.Headers (flag h 0)) (done_headers h) x)
      end
    end
  | 5 =>
    match unpad verify (padded h) pl with
    | None => inl (Connection,ProtocolError)
    | Some (a::b::c::d::xs) =>
      inr (First i (Promise (Z.to_nat (stream_id a b c d))) (done_headers h) xs)
    | Some _ => inl (Connection,FrameSizeError)
    end
  | 9 => inr (More i (done_headers h) pl)
  | _ => inr (Other i)
  end.

Definition padding_sent h pl :=
  match kind h with
  | 0 | 1 | 5 => exists d, pad_sender (padded h) pl d
  | _ => True
  end.

Definition promise_id parent prior id sent :=
  proper HFH2Control.Client parent /\ (prior = Open \/ prior = HalfRemote) /\
  next_id HFH2Control.Server sent id.

Theorem header_bad_pad h verify p rest :
  kind h = 1 \/ kind h = 5 -> padded h = true ->
  (length rest < bnat p)%nat ->
  to_block verify h (p::rest) = inl (Connection,ProtocolError).
Proof.
  intros [K|K] P L; unfold to_block; rewrite K,P,(bad_pad _ _ _ L); reflexivity.
Qed.

Theorem unsupported h verify pl :
  9 < kind h -> to_block verify h pl = inr (Other (Z.to_nat (sid h))).
Proof.
  unfold to_block.
  destruct (kind h) as [|p|p]; [lia| |reflexivity].
  destruct p as [[[p|p|]|[p|p|]|]|[[p|p|]|[p|p|]|]|]; try reflexivity; try lia.
  all: destruct p; try reflexivity; lia.
Qed.

Example padded_header :
  to_block true (Header 3 1 13 1) [x01;x61;x00] =
  inr (First 1 (HFH2Frames.Headers true) true [x61]).
Proof. reflexivity. Qed.

Example reserved_promise :
  to_block false (Header 5 5 4 1) [x80;x00;x00;x02;x61] =
  inr (First 1 (Promise 2) true [x61]).
Proof. reflexivity. Qed.

Definition promised_sender parent prior seen (h : header) pl :=
  exists a b c d xs, unpad true (padded h) pl = Some (a::b::c::d::xs) /\
    u8 a < 128 /\ promise_id parent prior (Z.to_nat (stream_id a b c d)) seen.

Definition priority_fields a b c d w :=
  (Z.testbit (u8 a) 7, stream_id a b c d, 1 + u8 w).

(** Join wire framing to the connection-wide HPACK context, then project
    the decoded stream. Other control payloads still have to pass their
    specific handlers. No opaque control frame may split a field block. *)
Inductive envelope verify limit : bytes -> list frame -> Prop :=
| End : envelope verify limit [] []
| Next w h pl rest f fs :
    extract limit w = Packet h pl rest ->
    to_block verify h pl = inr f ->
    envelope verify limit rest fs -> envelope verify limit w (f::fs).

Definition decoded_wire {T : Type} decode verify limit (t : T) w xs u :=
  exists fs, envelope verify limit w fs /\
    HFH2Frames.run decode verify t None fs xs u None.

Theorem complete_first {T : Type} decode verify limit (t u : T) w xs :
  decoded_wire decode verify limit t w xs u -> w <> [] ->
  exists h pl rest, extract limit w = Packet h pl rest /\
    check limit h = None /\ length pl = Z.to_nat (size h).
Proof.
  intros [fs [E R]] N. inversion E; subst; [contradiction|].
  match goal with
  | P : extract _ _ = Packet ?h ?pl ?r |- _ =>
      exists h,pl,r; destruct (extracted _ _ _ _ _ P) as [V [L _]]; auto
  end.
Qed.

Example split_wire (decode : unit -> bytes -> option (unit * list Spec.field)) fields :
  decode tt [x61;x62] = Some (tt,fields) ->
  decoded_wire decode true 16384 tt
    [x00;x00;x01;x01;x01;x00;x00;x00;x01;x61;
     x00;x00;x01;x09;x04;x00;x00;x00;x01;x62]
    [(1%nat,Fields (HFH2Frames.Headers true) fields)] tt.
Proof.
  intros D. exists [First 1 (HFH2Frames.Headers true) false [x61];More 1 true [x62]].
  split.
  - eapply Next; [reflexivity|reflexivity|].
    eapply Next; [reflexivity|reflexivity|constructor].
  - apply fragmented. exact D.
Qed.
