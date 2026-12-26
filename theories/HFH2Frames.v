(** RFC 9113 §§4.3, 6.1, 6.2, 6.6, 6.10, 8.1.
    One direction of a connection, before projecting individual streams.
    Frame envelopes, stream lifecycle, priority and promised-ID checks are
    separate. The DATA payload includes padding. Field block fragments
    exclude their padding, priority fields and promised stream ID. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec.
Import ListNotations.

Definition unpad (verify padded : bool) (pl : bytes) : option bytes :=
  if padded then
    match pl with
    | [] => None
    | p :: rest =>
      let n := length rest - bnat p in
      if (bnat p <=? length rest) &&
         (negb verify || forallb (fun c => bnat c =? 0) (skipn n rest))
      then Some (firstn n rest) else None
    end
  else Some pl.

Definition pad_sender (padded : bool) pl data := unpad true padded pl = Some data.

Theorem padding_exact v p rest d :
  unpad v true (p :: rest) = Some d ->
  S (bnat p + length d) = length (p :: rest).
Proof.
  cbn [unpad]. destruct (_ && _) eqn:E; [|discriminate].
  apply andb_true_iff in E as [E _]. apply Nat.leb_le in E.
  intros H. injection H as <-. rewrite length_firstn. cbn [length]. lia.
Qed.

Theorem bad_pad v p rest : length rest < bnat p -> unpad v true (p :: rest) = None.
Proof. intros L. apply Nat.leb_gt in L. cbn [unpad]. rewrite L. reflexivity. Qed.

Theorem sender_padding_ok v padded pl d :
  pad_sender padded pl d -> unpad v padded pl = Some d.
Proof.
  destruct v; [auto|]. unfold pad_sender. destruct padded; [|auto].
  destruct pl as [|p r]; [discriminate|]. cbn [unpad].
  destruct (bnat p <=? length r); cbn; [|discriminate].
  destruct (forallb _ _) eqn:E; [auto|discriminate].
Qed.

Example nonzero_padding :
  unpad false true [x01;x61;x62] = Some [x61] /\
  unpad true true [x01;x61;x62] = None.
Proof. split; reflexivity. Qed.

Inductive opener := Headers (end_stream : bool) | Promise (promised : nat).
Inductive frame :=
| First (i : nat) (what : opener) (last : bool) (fragment : bytes)
| More (i : nat) (last : bool) (fragment : bytes)
| Data (i : nat) (end_stream padded : bool) (payload : bytes)
| Other (i : nat).

Inductive unit_event :=
| Fields (what : opener) (fs : list field)
| Payload (end_stream : bool) (content : bytes) (flow_charge : nat)
| Management.

Inductive fault := ProtocolError | CompressionError.
Record pending := Pending { owner : nat; opened : opener; fragments : bytes }.

Section Decoder.
Context {table : Type}.
Variable decode : table -> bytes -> option (table * list field).
Variable verify_padding : bool.

Inductive outcome :=
| Advanced (ctx : table) (waiting : option pending) (item : option (nat * unit_event))
| ConnectionError (why : fault).

Definition block t i op last frag :=
  if (last : bool) then
    match decode t frag with
    | None => ConnectionError CompressionError
    | Some (t',fs) => Advanced t' None (Some (i,Fields op fs))
    end
  else Advanced t (Some (Pending i op frag)) None.

Definition step t (w : option pending) f :=
  match w, f with
  | Some q, More (S n) last frag =>
      if owner q =? S n
      then block t (S n) (opened q) last (fragments q ++ frag)
      else ConnectionError ProtocolError
  | Some _, _ => ConnectionError ProtocolError
  | None, First (S n) op last frag => block t (S n) op last frag
  | None, Data (S n) fin padded pl =>
      match unpad verify_padding padded pl with
      | Some d => Advanced t None (Some (S n,Payload fin d (length pl)))
      | None => ConnectionError ProtocolError
      end
  | None, Other i => Advanced t None (Some (i,Management))
  | _, _ => ConnectionError ProtocolError
  end.

(** The output of [run] contains the still-open block at any finite
    prefix. A message cannot be completed until its last fragment. *)
Inductive run : table -> option pending -> list frame ->
                list (nat * unit_event) -> table -> option pending -> Prop :=
| Empty t w : run t w [] [] t w
| Consume t w f t' w' x fs xs u v :
    step t w f = Advanced t' w' x ->
    run t' w' fs xs u v ->
    run t w (f::fs) (match x with None => xs | Some e => e :: xs end) u v.

Theorem contiguous t q f t' w' x :
  step t (Some q) f = Advanced t' w' x ->
  exists last frag, f = More (owner q) last frag /\ owner q <> 0.
Proof.
  destruct f as [i o l d|[|i] l d|i e p d|i]; try discriminate.
  cbn [step]. destruct (owner q =? S i) eqn:E; [|discriminate].
  apply Nat.eqb_eq in E. intros _. exists l,d. rewrite E. split; congruence.
Qed.

Theorem interleaving t q f :
  (forall l b, f <> More (owner q) l b) ->
  step t (Some q) f = ConnectionError ProtocolError.
Proof.
  intros N. destruct f as [i o l d|[|i] l d|i e p d|i]; try reflexivity.
  cbn [step]. destruct (owner q =? S i) eqn:E; [|reflexivity].
  apply Nat.eqb_eq in E. exfalso. apply (N l d). rewrite E. reflexivity.
Qed.

Theorem orphan t i last d : step t None (More i last d) = ConnectionError ProtocolError.
Proof. reflexivity. Qed.

Theorem zero_continuation t w l d : step t w (More 0 l d) = ConnectionError ProtocolError.
Proof. destruct w; reflexivity. Qed.

Theorem zero_headers t e l d :
  step t None (First 0 (Headers e) l d) = ConnectionError ProtocolError.
Proof. reflexivity. Qed.

Theorem zero_data t e p d : step t None (Data 0 e p d) = ConnectionError ProtocolError.
Proof. reflexivity. Qed.

Theorem pad_error t n e p d :
  unpad verify_padding p d = None ->
  step t None (Data (S n) e p d) = ConnectionError ProtocolError.
Proof. intros E. cbn [step]. rewrite E. reflexivity. Qed.

Theorem charged t n e p d c :
  unpad verify_padding p d = Some c ->
  step t None (Data (S n) e p d) = Advanced t None (Some (S n,Payload e c (length d))).
Proof. intros E. cbn [step]. rewrite E. reflexivity. Qed.

Theorem end_stream_waits t n b :
  step t None (First (S n) (Headers true) false b) =
    Advanced t (Some (Pending (S n) (Headers true) b)) None.
Proof. reflexivity. Qed.

Theorem final_fragment t n op a b :
  step t (Some (Pending (S n) op a)) (More (S n) true b) =
    match decode t (a ++ b) with
    | None => ConnectionError CompressionError
    | Some (u,fs) => Advanced u None (Some (S n,Fields op fs))
    end.
Proof. cbn [step owner]. rewrite Nat.eqb_refl. reflexivity. Qed.

Theorem decompression_required t i op b :
  decode t b = None -> block t i op true b = ConnectionError CompressionError.
Proof. intros E. cbn [block]. rewrite E. reflexivity. Qed.

Theorem fragmented t n op a b u fs :
  decode t (a ++ b) = Some (u,fs) ->
  run t None [First (S n) op false a; More (S n) true b]
    [(S n,Fields op fs)] u None.
Proof.
  intros H. eapply Consume with (x:=None); [reflexivity|].
  eapply Consume with (x:=Some (S n,Fields op fs)).
  - rewrite final_fragment, H. reflexivity.
  - constructor.
Qed.
End Decoder.

(** Projection follows decoding, so ignoring a stream here never skips
    a table update. Promises do not delimit the associated message. *)
Inductive event := Head (fin : bool) (fs : list field)
                 | Chunk (fin : bool) (d : bytes).

Definition for_stream i (entry : nat * unit_event) : list event :=
  if i =? fst entry then
    match snd entry with
    | Fields (Headers e) fs => [Head e fs]
    | Payload e d _ => [Chunk e d]
    | _ => []
    end
  else [].

Definition project i := flat_map (for_stream i).

Theorem skip_other_stream i j e xs :
  i <> j -> project i ((j,e)::xs) = project i xs.
Proof.
  intros N. apply Nat.eqb_neq in N. unfold project. cbn [flat_map]. unfold for_stream at 1. cbn [fst].
  rewrite N. reflexivity.
Qed.

Theorem project_data i e d charge xs :
  project i ((i,Payload e d charge)::xs) = Chunk e d :: project i xs.
Proof. unfold project. cbn [flat_map]. unfold for_stream at 1. cbn [fst]. rewrite Nat.eqb_refl. reflexivity. Qed.
