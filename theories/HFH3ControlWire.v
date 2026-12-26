(** HTTP/3 frame envelope and payload, RFC 9114 §7. The stream layer
    supplies ordered plaintext octets and distinguishes FIN from RESET.
    QUIC variable integers need not have a minimal-length representation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes.
Import ListNotations.

Definition width b :=
  if bnat b <? 64 then 1 else if bnat b <? 128 then 2 else
  if bnat b <? 192 then 4 else 8.

Definition accumulate (n : nat) (v : byte) := 256 * n + bnat v.
Definition take_integer (input : bytes) :=
  match input with
  | [] => None
  | b :: rest =>
      let k := width b - 1 in
      if k <=? length rest then
        Some (fold_left accumulate (firstn k rest) (bnat b mod 64), skipn k rest)
      else None
  end.

Theorem integer_consumed input i rest :
  take_integer input = Some (i,rest) ->
  exists b more, input = b :: more /\ rest = skipn (width b - 1) more /\
    length input = width b + length rest.
Proof.
  destruct input as [|b more]; [discriminate|].
  unfold take_integer. destruct (width b - 1 <=? length more) eqn:T; [|discriminate].
  intros E. injection E as _ <-. exists b,more. split; [reflexivity|].
  split; [reflexivity|]. rewrite length_skipn. apply Nat.leb_le in T.
  assert (0 < width b) by (unfold width; repeat destruct (_ <? _); lia).
  cbn [length]. lia.
Qed.

Theorem integer_shrinks input i rest :
  take_integer input = Some (i,rest) -> length rest < length input.
Proof. intros H. destruct (integer_consumed _ _ _ H) as [b [l [E [F L]]]].
  subst. rewrite length_skipn. cbn [length]. lia.
Qed.

Record raw := Raw { tag : nat; payload : bytes }.
Definition envelope (input : bytes) :=
  match take_integer input with
  | Some (ty,mid) =>
      match take_integer mid with
      | Some (size,body) =>
          if size <=? length body
          then Some (Raw ty (firstn size body), skipn size body)
          else None
      | _ => None
      end
  | _ => None
  end.

Theorem envelope_exact input f rest :
  envelope input = Some (f,rest) ->
  exists mid body, take_integer input = Some (tag f,mid) /\
    take_integer mid = Some (length (payload f),body) /\
    body = payload f ++ rest /\ length rest < length input.
Proof.
  unfold envelope. destruct (take_integer input) as [[t mid]|] eqn:A; [|discriminate].
  destruct (take_integer mid) as [[n body]|] eqn:B0; [|discriminate].
  destruct (n <=? length body) eqn:L; [|discriminate].
  intros H. injection H as <- <-. exists mid,body.
  cbn [tag payload]. rewrite length_firstn. apply Nat.leb_le in L.
  rewrite Nat.min_l by lia. split; [reflexivity|]. split; [exact B0|].
  split; [symmetry; apply firstn_skipn|].
  pose proof (integer_shrinks _ _ _ A). pose proof (integer_shrinks _ _ _ B0).
  rewrite length_skipn. lia.
Qed.

Definition settings_list := list (nat * nat).
Fixpoint read_pairs fuel (pl : bytes) : option settings_list :=
  match pl with
  | [] => Some []
  | _ =>
    match fuel with
    | O => None
    | S k =>
      match take_integer pl with
      | Some (i,mid) =>
        match take_integer mid with
        | Some (v,tail) => option_map (cons (i,v)) (read_pairs k tail)
        | _ => None
        end
      | _ => None
      end
    end
  end.

Inductive tiled : bytes -> settings_list -> Prop :=
| tile_empty : tiled [] []
| tile_pair pl i mid v tail pairs :
    take_integer pl = Some (i,mid) -> take_integer mid = Some (v,tail) ->
    tiled tail pairs -> tiled pl ((i,v) :: pairs).

Theorem read_pairs_sound k pl pairs :
  read_pairs k pl = Some pairs -> tiled pl pairs.
Proof.
  revert pl pairs. induction k as [|k IH]; intros [|b rest] pairs;
    cbn [read_pairs]; try discriminate; try (intros E; injection E as <-; constructor; fail).
  destruct (take_integer (b :: rest)) as [[i mid]|] eqn:A; [|discriminate].
  destruct (take_integer mid) as [[v tail]|] eqn:B0; [|discriminate].
  destruct (read_pairs k tail) as [xs|] eqn:T; [|discriminate].
  intros E. injection E as <-. econstructor; [exact A|exact B0|apply IH; exact T].
Qed.

Theorem read_pairs_complete pl pairs :
  tiled pl pairs -> forall k, length pl <= k -> read_pairs k pl = Some pairs.
Proof.
  induction 1 as [|pl i mid v tail pairs A B0 T IH]; intros k L.
  - destruct k; reflexivity.
  - pose proof (integer_shrinks _ _ _ A).
    pose proof (integer_shrinks _ _ _ B0).
    destruct k as [|k]; [lia|].
    destruct pl as [|b rest]; [discriminate|].
    cbn [read_pairs]. rewrite A,B0,IH by lia. reflexivity.
Qed.

Definition settings_payload pl := read_pairs (length pl) pl.
Theorem exact_pairs pl pairs :
  settings_payload pl = Some pairs <-> tiled pl pairs.
Proof.
  unfold settings_payload. split; [apply read_pairs_sound|].
  intros H. apply read_pairs_complete; [exact H|lia].
Qed.

Inductive frame :=
| FData (data : bytes)
| FHeaders (block : bytes)
| FCancel (id : nat)
| FSettings (pairs : settings_list)
| FPromise (id : nat) (block : bytes)
| FGoaway (id : nat)
| FMaxPush (id : nat)
| FProhibited (ty : nat)
| FUnknown (ty : nat) (pl : bytes).

Definition singleton (mk : nat -> frame) pl :=
  match take_integer pl with
  | Some (i,[]) => Some (mk i)
  | _ => None
  end.
Definition decode f :=
  let pl := payload f in
  match tag f with
  | 0 => Some (FData pl)
  | 1 => Some (FHeaders pl)
  | 2 | 6 | 8 | 9 => Some (FProhibited (tag f))
  | 3 => singleton FCancel pl
  | 4 => option_map FSettings (settings_payload pl)
  | 5 => match take_integer pl with
         | Some (id,block) => Some (FPromise id block)
         | _ => None
         end
  | 7 => singleton FGoaway pl
  | 13 => singleton FMaxPush pl
  | ty => Some (FUnknown ty pl)
  end.

Theorem singleton_exact mk pl f :
  singleton mk pl = Some f -> exists i, take_integer pl = Some (i,[]) /\ f = mk i.
Proof.
  unfold singleton. destruct (take_integer pl) as [[i [|b l]]|]; try discriminate.
  intros E. injection E as <-. exists i. auto.
Qed.

Definition reserved_type (n : nat) := 31 * n + 33.
Theorem reserved_frame n pl :
  decode (Raw (reserved_type n) pl) = Some (FUnknown (reserved_type n) pl).
Proof.
  replace (reserved_type n) with (33 + 31 * n) by (unfold reserved_type; lia).
  reflexivity.
Qed.

(** Parse exactly one frame. Callers retain the complete suffix on More.
    A stream reset is not a clean end inside a frame. *)
Inductive ending := Open | Fin | Reset.
Inductive read :=
| More (pending : bytes)
| Done
| Aborted
| FrameError
| Next (f : frame) (remaining : bytes).
Definition read_one e input :=
  match envelope input with
  | Some (r,rest) =>
    match decode r with Some f => Next f rest | None => FrameError end
  | None =>
    match e with
    | Open => More input
    | Reset => Aborted
    | Fin => match input with [] => Done | _ => FrameError end
    end
  end.

Theorem truncated input :
  input <> [] -> envelope input = None ->
  read_one Fin input = FrameError /\ read_one Reset input = Aborted /\
  read_one Open input = More input.
Proof.
  intros N E. unfold read_one. rewrite E. destruct input; [contradiction|auto].
Qed.

Theorem exact_next e input f tail :
  read_one e input = Next f tail ->
  exists r, envelope input = Some (r,tail) /\ decode r = Some f /\
    length tail < length input.
Proof.
  unfold read_one. destruct (envelope input) as [[r rest]|] eqn:E.
  - destruct (decode r) eqn:D; [|discriminate].
    intros H. injection H as <- <-. exists r. split; [reflexivity|].
    split; [exact D|]. destruct (envelope_exact _ _ _ E) as (m & b & _ & _ & _ & L). exact L.
  - destruct e; destruct input; discriminate.
Qed.
