(** RFC 9114 §§4.1.1, 8.1. Check actual transport codes, even if the
    caller used Other for a known code. A history belongs to a single
    request on one connection. The transport supplies valid direction,
    stream ownership, and causal order within each direction. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import HFH3Lifecycle HFH3Shutdown HFH3SessionPolicy.
Import ListNotations.

Definition decode_message n :=
  if n =? 267 then RequestRejected else
  if n =? 268 then RequestCancelled else
  if n =? 256 then NoError else
  if n =? 261 then FrameUnexpected else
  if n =? 269 then RequestIncomplete else
  if n =? 270 then MessageError else
  if n =? 271 then ConnectError else Other n.

Lemma encode_decode_message n : message_wire (decode_message n) = n.
Proof.
  unfold decode_message.
  repeat match goal with
  | |- context [if ?a =? ?b then _ else _] =>
    destruct (a =? b) eqn:E; [apply Nat.eqb_eq in E; subst; reflexivity|clear E]
  end. reflexivity.
Qed.

Definition code_of a :=
  match a with ResetSending n | StopReading n => n end.
Definition server_signal history part a why_r why_c :=
  server_code (processed history) part (decode_message (code_of a)) why_r why_c.
Definition client_signal peer a why :=
  client_code peer (decode_message (code_of a)) why.
Theorem rejected_unseen hist part a x y :
  server_signal hist part a x y -> code_of a = 267 -> ~ processed hist.
Proof.
  unfold server_signal. intros S E. rewrite E in S.
  exact (application_not_seen _ _ _ _ _ S eq_refl).
Qed.
Theorem cannot_disguise_rejection hist part x y :
  processed hist ->
  ~ server_signal hist part (ResetSending (message_wire (Other 267))) x y.
Proof. intros P H. exact (rejected_unseen _ _ _ _ _ H eq_refl P). Qed.
Theorem echo_requires_peer peer a why :
  client_signal peer a why -> code_of a = 267 -> peer.
Proof. unfold client_signal. intros S E. rewrite E in S. exact (echo_only _ _ _ S eq_refl). Qed.

(** Receiving STOP affects local sending, RESET affects local reading.
    Other local actions and delivered FIN are separate events. Evidence
    survives a late cancellation. Use of a complete result remains optional. *)
Record view := View {
  writing : bool; reading : bool; rejected : bool; complete : bool
}.
Definition hear v a :=
  let r := rejected v || (code_of a =? 267) in
  match a with
  | ResetSending _ => View (writing v) false r (complete v)
  | StopReading _ => View false (reading v) r (complete v)
  end.
Definition observe v events := fold_left hear events v.
Theorem repeat_signal v a : hear (hear v a) a = hear v a.
Proof.
  destruct a as [n|n]; cbn [hear code_of writing reading rejected complete];
    destruct (n =? 267); now rewrite ?orb_true_r, ?orb_false_r.
Qed.
Theorem reorder v n m :
  hear (hear v (StopReading n)) (ResetSending m) =
  hear (hear v (ResetSending m)) (StopReading n).
Proof.
  cbn [hear code_of writing reading rejected complete].
  destruct (n =? 267), (m =? 267); now rewrite ?orb_true_r, ?orb_false_r.
Qed.
Theorem rejection_evidence v events :
  rejected (observe v events) = true <->
  rejected v = true \/ exists a, In a events /\ code_of a = 267.
Proof.
  unfold observe. revert v. induction events as [|a events IH]; intros v; cbn [fold_left In].
  - firstorder.
  - rewrite IH. assert (H : rejected (hear v a) = true <->
      rejected v = true \/ code_of a = 267).
    { destruct a; cbn [hear rejected]; rewrite orb_true_iff,Nat.eqb_eq; tauto. }
    rewrite H. firstorder congruence.
Qed.
Theorem trusted_rejection hist part x y v events :
  rejected v = false -> Forall (fun a => server_signal hist part a x y) events ->
  rejected (observe v events) = true -> ~ processed hist.
Proof.
  intros N F E. apply rejection_evidence in E as [E|[a [I C]]]; [congruence|].
  rewrite Forall_forall in F. exact (rejected_unseen _ _ _ _ _ (F a I) C).
Qed.
Theorem no_completion_by_signal v events :
  complete (observe v events) = complete v.
Proof.
  unfold observe. revert v. induction events as [|a events IH]; intro v; [reflexivity|].
  cbn [fold_left]. rewrite IH. destruct a; reflexivity.
Qed.
