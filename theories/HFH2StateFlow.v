(** RFC 9113 §§5.2 and 6.9. One hop, one direction. Windows measure the
    full DATA payload, including padding but excluding the frame header. *)
From Stdlib Require Import List ZArith Lia.
From FvHttp Require Import Bytes HFH2Frames HFH2Push HFH2Control
  HFH2ControlSettings HFH2State HFH2StateErrors.
Import ListNotations.
Local Open Scope Z_scope.

Record windows := Windows { total : Z; credit : nat -> Z }.
Definition initial := Windows 65535 (fun _ => 65535).
Definition put w i v :=
  Windows (total w) (fun j => if Nat.eqb j i then v else credit w j).

Definition debit w i n :=
  let next := put w i (credit w i - n) in
  Windows (total w - n) (credit next).

Definition may_send w i (pl : bytes) fin :=
  allowed_data (total w) (credit w i) (Z.of_nat (length pl)) fin.

Definition sent w i pl fin next :=
  may_send w i pl fin /\ next = debit w i (Z.of_nat (length pl)).

Theorem sender_observes w i pl fin next :
  sent w i pl fin next -> pl <> [] ->
  Z.of_nat (length pl) <= total w /\ Z.of_nat (length pl) <= credit w i.
Proof.
  intros [[ [Z _] | [_ H]] _] N; [destruct pl; [contradiction|discriminate]|exact H].
Qed.

Theorem both_charged w i pl fin next :
  sent w i pl fin next ->
  total next = total w - Z.of_nat (length pl) /\
  credit next i = credit w i - Z.of_nat (length pl).
Proof.
  intros [_ ->]. cbn [debit put total credit]. rewrite Nat.eqb_refl. auto.
Qed.

Theorem separate_stream w i j n :
  i <> j -> credit (debit w i n) j = credit w j.
Proof.
  intros N. cbn [debit put credit].
  rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym N)). reflexivity.
Qed.

Theorem may_finish_empty w i : sent w i [] true (debit w i 0).
Proof. split; [left; auto|reflexivity]. Qed.

Inductive change := MoreCredit (next : windows) | Reject (f : fault).
Definition apply_update w (i : nat) inc :=
  let s := if Nat.eqb i 0 then Connection else Stream in
  let prior := if Nat.eqb i 0 then total w else credit w i in
  if inc =? 0 then Reject (s,ProtocolError)
  else if max_window <? prior + inc then Reject (s,FlowError)
  else if Nat.eqb i 0 then MoreCredit (Windows (total w + inc) (credit w))
  else MoreCredit (put w i (credit w i + inc)).

Definition update w i pl :=
  match pl with
  | [a;b;c;d] => apply_update w i (stream_id a b c d)
  | _ => Reject (Connection,FrameSizeError) end.

Theorem increment_zero w n :
  apply_update w 0%nat 0 = Reject (Connection,ProtocolError) /\
  apply_update w (S n) 0 = Reject (Stream,ProtocolError).
Proof. split; reflexivity. Qed.

Theorem update_length w i pl :
  length pl <> 4%nat -> update w i pl = Reject (Connection,FrameSizeError).
Proof.
  destruct pl as [|a [|b [|c [|d [|e xs]]]]]; try reflexivity. intros N. contradiction.
Qed.

Theorem connection_overflow w inc :
  0 < inc -> max_window < total w + inc ->
  apply_update w 0%nat inc = Reject (Connection,FlowError).
Proof.
  intros P H. apply Z.ltb_lt in H. assert ((inc =? 0) = false) by (apply Z.eqb_neq; lia).
  unfold apply_update. cbn [Nat.eqb]. rewrite H0,H. reflexivity.
Qed.

Theorem stream_overflow w n inc :
  0 < inc -> max_window < credit w (S n) + inc ->
  apply_update w (S n) inc = Reject (Stream,FlowError).
Proof.
  intros P H. apply Z.ltb_lt in H. assert ((inc =? 0) = false) by (apply Z.eqb_neq; lia).
  unfold apply_update. cbn [Nat.eqb]. rewrite H0,H. reflexivity.
Qed.

Theorem arbitrary_credit w n inc :
  0 < inc <= max_window -> credit w (S n) + inc <= max_window ->
  apply_update w (S n) inc = MoreCredit (put w (S n) (credit w (S n) + inc)).
Proof.
  intros P H. apply Z.ltb_ge in H. assert ((inc =? 0) = false) by (apply Z.eqb_neq; lia).
  unfold apply_update. cbn [Nat.eqb]. rewrite H0,H. reflexivity.
Qed.

Example reserved_ignored :
  update initial 0%nat [x80;x00;x00;x01] = MoreCredit (Windows 65536 (credit initial)).
Proof. reflexivity. Qed.

Definition read_now (available : nat -> Prop) (processed : nat -> Prop) :=
  forall t, available t -> processed t.

(** Accounting on receipt continues even for stream errors and ignored
    frames. A connection error is the sole exception. *)
Definition receipt w pl (connection_error : Prop) after :=
  connection_error \/ total after = total w - Z.of_nat (length (pl : bytes)).

Theorem errored_data_charged w pl after :
  receipt w pl False after -> total after = total w - Z.of_nat (length pl).
Proof. unfold receipt. tauto. Qed.

Definition nondata (resources : Prop) decision :=
  decision = None \/ (~resources /\
    (decision = Some (Stream,FlowError) \/ decision = Some (Connection,FlowError))).

Theorem process_nondata d : nondata True d -> d = None.
Proof. unfold nondata. tauto. Qed.

Inductive reduced := ContinueReceiving | ResetFlow.
Definition in_flight (prepared : Prop) action :=
  prepared /\ (action = ContinueReceiving \/ action = ResetFlow).

Theorem after_reduction :
  in_flight True ContinueReceiving /\ in_flight True ResetFlow.
Proof. unfold in_flight. tauto. Qed.

(** On a live stream before reset, a recipient can ignore an update
    after sending END_STREAM; the peer can always send an update after
    ending its own direction. *)
Theorem half_closed_update who :
  advance who HalfLocal Local Update = Some HalfLocal /\
  advance who HalfRemote Remote Update = Some HalfRemote.
Proof. split; reflexivity. Qed.
