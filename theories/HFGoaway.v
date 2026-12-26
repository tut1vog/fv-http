(** RFC 9114 §§5.2, 7.2.6 and EID 7780. One direction at a time.
    Inputs are already decoded QUIC variable-length integers (0..2^62-1).
    The two error constructors are terminal connection errors. *)
From Stdlib Require Import List Arith Bool Lia.
Import ListNotations.

Inductive receiver := Client | Server.
Inductive result := Cut (limit : nat) | H3_FRAME_UNEXPECTED | H3_ID_ERROR.
Definition kind_ok who id :=
  match who with Client => Nat.eqb (id mod 4) 0 | Server => true end.
Definition decreasing (last : option nat) id :=
  match last with None => true | Some n => id <=? n end.

Definition receive who (control : bool) last id :=
  if control then
    if kind_ok who id && decreasing last id then Cut id else H3_ID_ERROR
  else H3_FRAME_UNEXPECTED.

Definition may_initiate (peer_limit : option nat) := peer_limit = None.
Definition refused (limit id : nat) := limit <= id.

(** processed includes all requests (resp. pushes) on which the sender
    has acted. The sender must keep refusing IDs above or at the cut. *)
Definition send peer last id (processed : nat -> Prop) :=
  kind_ok peer id = true /\ decreasing last id = true /\
  forall i, processed i -> i < id.

Definition cancellation limit id (explicit justified : Prop) :=
  refused limit id -> explicit \/ justified.

Theorem off_control who last id :
  receive who false last id = H3_FRAME_UNEXPECTED.
Proof. reflexivity. Qed.

Theorem wrong_stream last id :
  id mod 4 <> 0 -> receive Client true last id = H3_ID_ERROR.
Proof.
  intros H. apply Nat.eqb_neq in H.
  unfold receive, kind_ok. rewrite H. reflexivity.
Qed.

Theorem increased who previous id :
  previous < id -> receive who true (Some previous) id = H3_ID_ERROR.
Proof.
  intros H. apply Nat.leb_gt in H.
  unfold receive, decreasing. rewrite H, andb_false_r. reflexivity.
Qed.

Theorem sender_accepted peer last id done :
  send peer last id done -> receive peer true last id = Cut id.
Proof. intros [K [D _]]. unfold receive. rewrite K, D. reflexivity. Qed.

Theorem no_new_requests_or_promises id : ~ may_initiate (Some id).
Proof. discriminate. Qed.

Theorem zero_allowed peer : send peer None 0 (fun _ => False).
Proof. destruct peer; repeat split; contradiction. Qed.

Theorem none_processed peer last done :
  send peer last 0 done -> forall id, ~ done id.
Proof. intros [_ [_ H]] id P. specialize (H id P). lia. Qed.

(** Allowed control-stream histories, newest identifier first. *)
Inductive history (peer : receiver) : list nat -> Prop :=
| Initial : history peer []
| Next id earlier :
    history peer earlier ->
    receive peer true (hd_error earlier) id = Cut id ->
    history peer (id :: earlier).

Theorem all_previous peer id earlier :
  history peer (id :: earlier) -> Forall (fun old => id <= old) earlier.
Proof.
  revert id. induction earlier as [|x xs IH]; intros id H; [constructor|].
  inversion H as [|? ? T R]; subst.
  unfold receive in R. cbn [hd_error decreasing] in R.
  destruct (kind_ok peer id && (id <=? x)) eqn:E; [|discriminate].
  apply andb_true_iff in E as [_ D]. apply Nat.leb_le in D.
  constructor; [exact D|]. specialize (IH _ T).
  rewrite Forall_forall in *. intros y M. specialize (IH y M). lia.
Qed.

Theorem refusal_persists peer id earlier old i :
  history peer (id :: earlier) -> In old earlier -> refused old i -> refused id i.
Proof.
  intros H M. pose proof (all_previous _ _ _ H) as F.
  rewrite Forall_forall in F. specialize (F _ M). unfold refused. lia.
Qed.

Example repeated_then_lower : history Client [4;8;8].
Proof. repeat constructor. Qed.

Example push_not_stream : receive Server true None 5 = Cut 5.
Proof. reflexivity. Qed.
