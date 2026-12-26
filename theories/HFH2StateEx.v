(** Reachable lifecycle witnesses. *)
From Stdlib Require Import List ZArith Lia.
From FvHttp Require Import Bytes HFH2Push HFH2Control HFH2ControlSettings
  HFH2State HFH2StateErrors HFH2StateFlow.
Import ListNotations.

Definition req := write blank 3 HalfLocal.
Definition done := write req 3 Closed.
Definition reserved := write req 2 ReservedRemote.
Definition pushed := write reserved 2 HalfLocal.
Definition zero := Values 4096 1 (Some 0%Z) 65535 16384 None.

Lemma first : transition Client defaults blank Local 3 (Headers true) req.
Proof.
  split; [|intros intermediate ht _; exact I].
  apply (Take _ _ _ _ _ _ HalfLocal); [reflexivity| |].
  - split; [unfold in_range; lia|]. intros _.
    split; [split; [unfold in_range; lia|reflexivity]|]. intros j I. contradiction.
  - intros _. exact I.
Qed.

Lemma complete : transition Client defaults req Remote 3 (Headers true) done.
Proof.
  split; [|intros intermediate ht _; exact I].
  apply (Take _ _ _ _ _ _ Closed); [reflexivity| |].
  - split; [unfold in_range; lia|discriminate].
  - intros _. exact I.
Qed.

Example closed_exchange :
  history Client blank done /\ view done 1 = Closed /\ view done 2 = Idle /\
  view done 3 = Closed /\ seen done = [3].
Proof.
  split.
  - eapply Go; [eapply Go; [constructor|exact first]|exact complete].
  - repeat split; reflexivity.
Qed.

Lemma zero_reservation : transition Client zero req Remote 2 Reserve reserved.
Proof.
  split; [|exact I].
  apply (Take _ _ _ _ _ _ ReservedRemote); [reflexivity| |exact (proj2 (reserve_exempt _ _ _))].
  split; [unfold in_range; lia|]. intros _.
  split; [split; [unfold in_range; lia|reflexivity]|].
  change (forall j, In j [3] -> owner j = Server -> j < 2).
  intros j [<-|I] O; [discriminate|contradiction].
Qed.

Example reserved_not_counted :
  count_for Server reserved = 0 /\ count_for Client reserved = 1.
Proof. split; reflexivity. Qed.

Example cannot_activate :
  unexpected Client zero reserved 2 (Headers false) (Stream,ProtocolError) /\
  unexpected Client zero reserved 2 (Headers false) (Stream,Refused).
Proof.
  apply (over_limit_choice _ _ _ _ _ HalfLocal); [reflexivity| |].
  - split; [unfold in_range; lia|discriminate].
  - intros S. specialize (S (conj eq_refl eq_refl)).
    exact (zero_exhausted zero _ eq_refl S).
Qed.

Lemma activated : transition Client defaults reserved Remote 2 (Headers false) pushed.
Proof.
  split; [|intros intermediate ht _; exact I].
  apply (Take _ _ _ _ _ _ HalfLocal); [reflexivity| |].
  - split; [unfold in_range; lia|discriminate].
  - intros _. exact I.
Qed.

Example interleaved :
  history Client blank pushed /\ count_for Client pushed = 1 /\ count_for Server pushed = 1.
Proof.
  split.
  - eapply Go; [eapply Go; [eapply Go; [constructor|exact first]|exact zero_reservation]|exact activated].
  - split; reflexivity.
Qed.

Example late_data :
  unexpected Client defaults req 3 (Data false) (Stream,StreamClosed) -> False.
Proof.
  intros H. eapply (no_step_on_error _ _ _ _ _ _ H (write req 3 HalfLocal)).
  split; [|exact I].
  apply (Take _ _ _ _ _ _ HalfLocal); [reflexivity| |].
  - split; [unfold in_range; lia|discriminate].
  - intros _. exact I.
Qed.


Theorem exhausted who i seen_ids :
  owner i = who -> In i seen_ids -> Z.of_nat i = 2147483647%Z ->
  ~ exists n, next_id who seen_ids n.
Proof.
  intros O I E [n [[[L U] W] N]]. specialize (N _ I O). lia.
Qed.

Example early_receive_ends :
  advance Server Open Local (Headers true) = Some HalfLocal /\
  advance Server HalfLocal Remote (Data true) = Some Closed.
Proof. split; reflexivity. Qed.
