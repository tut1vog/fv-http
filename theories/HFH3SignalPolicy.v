(** RFC 9114 §§4.1.1, 5.2 with QUIC RFC 9000 §3.5.
    The response RESET and request STOP can use distinct codes. Apply
    server recommendations to the response and the rejection prohibition
    to both directions. The peer's STOP is the request to close writing. *)
From Stdlib Require Import List Bool ZArith Lia.
From FvHttp Require Import HFH3Lifecycle HFH3Shutdown HFH3CancelWire HFH3StopDelivery.
Import ListNotations.

Definition origin_action hist part a wr wc :=
  match a with
  | ResetSending _ => server_signal hist part a wr wc
  | StopReading code => (part -> processed hist) /\ (processed hist -> code <> 267)
  end.
Theorem reject_only_before_work hist part a wr wc :
  origin_action hist part a wr wc -> code_of a = 267 -> ~ processed hist.
Proof.
  destruct a as [n|n].
  - exact (rejected_unseen hist part _ wr wc).
  - intros [_ H] E P. exact (H P E).
Qed.
Example different_codes :
  origin_action [Buffered] False (ResetSending 267) False False /\
  origin_action [Buffered] False (StopReading 268) False False.
Proof.
  split; [exact (proj2 (server_reject true true False (or_introl eq_refl)))|].
  split; [tauto|intros _; discriminate].
Qed.

(** Tie sender policy to both producers, including a delayed reset.
    [pending_stop] is retained on the same connection and stream. *)
Record pending_stop := Pending { producer_of : producer; requested : nat }.
Definition client_reply stop why a :=
  client_signal (requested stop = 267) a why.
Definition allowed_output stop (permit : transport_action -> Prop) why app quic :=
  Forall (fun a => (code_of a = requested stop \/ why) /\ permit a) (app ++ quic).
(** Input context is supplied by validated role, stream and extension
    dispatch. A client echo is never server rejection evidence. *)
Definition interpret (from_server recognized : bool) a :=
  let n := code_of a in
  let ok := recognized && (from_server || negb (n =? 267)) in
  let c := if ok then n else 256 in
  match a with ResetSending _ => ResetSending c | StopReading _ => StopReading c end.
Definition received v from_server recognized a :=
  hear v (interpret from_server recognized a).
Theorem unknown_closes v a from_server :
  rejected (received v from_server false a) = rejected v /\
  match a with
  | ResetSending _ => reading (received v from_server false a) = false
  | StopReading _ => writing (received v from_server false a) = false
  end.
Proof. destruct a; destruct v as [w r [] c]; split; reflexivity. Qed.
Theorem no_client_evidence v a recognized :
  rejected (received v false recognized a) = rejected v.
Proof.
  destruct a as [n|n]; unfold received,interpret; cbn [code_of];
  destruct (n =? 267) eqn:E; destruct recognized;
  cbn [hear code_of rejected andb orb negb]; rewrite ?E,?orb_false_r; reflexivity.
Qed.

Definition delivered from_server recognized stop phase n v v' phase' app quic why :=
  (exists raw, on_stop (producer_of stop) phase (requested stop) n v raw phase' app quic why) /\
  v' = received v from_server recognized (StopReading (requested stop)).
Theorem delivery_no_client_evidence known stop phase n v v' phase' app quic why :
  delivered false known stop phase n v v' phase' app quic why ->
  rejected v' = rejected v.
Proof. intros [_ ->]. apply no_client_evidence. Qed.
Definition immediate from_server known stop phase n v v' phase' app quic why permit :=
  delivered from_server known stop phase n v v' phase' app quic why /\
  allowed_output stop permit why app quic.
Definition later_loss stop phase' app quic n loss_why copy_why permit :=
  deferred_loss phase' app quic (producer_of stop) n loss_why /\
  allowed_output stop permit copy_why app quic.
Theorem client_echo stop why copy app quic :
  allowed_output stop (client_reply stop why) copy app quic ->
  In (ResetSending 267) (app ++ quic) -> requested stop = 267.
Proof.
  unfold allowed_output. rewrite Forall_forall. intros A I.
  exact (echo_requires_peer _ _ _ (proj2 (A _ I)) eq_refl).
Qed.
Theorem lost_client_echo stop phase' app quic n loss copy why :
  later_loss stop phase' app quic n loss copy (client_reply stop why) ->
  In (ResetSending 267) (app ++ quic) -> requested stop = 267.
Proof. intros [_ A]. exact (client_echo _ _ _ _ _ A). Qed.
Theorem lost_server_rejection stop phase' app quic n loss copy hist part wr wc :
  later_loss stop phase' app quic n loss copy (fun a => origin_action hist part a wr wc) ->
  In (ResetSending 267) (app ++ quic) -> ~ processed hist.
Proof.
  intros [_ A] I. unfold allowed_output in A. rewrite Forall_forall in A.
  exact (reject_only_before_work _ _ _ _ _ (proj2 (A _ I)) eq_refl).
Qed.
Theorem reset_once stop phase' app quic n copy permit :
  later_loss stop phase' app quic n False copy permit ->
  app ++ quic = [ResetSending n].
Proof.
  intros [[S [->|F]] _]; [|contradiction].
  inversion S; subst. match goal with H : outputs _ _ = _ |- _ =>
    destruct (producer_of stop); inversion H; reflexivity end.
Qed.

(** A QUIC response to STOP need not be a voluntary client cancellation.
    Check the rejection exception on the same request even in this case.
    The transport copy preference is already in allowed_output. *)
Definition reactive stop a := code_of a = 267 -> requested stop = 267.
Example requested_echo : reactive (Pending Adapter 267) (ResetSending 267).
Proof. intro; reflexivity. Qed.

Definition deferred_stop from_server known stop v v' :=
  delivered from_server known stop DataSent (requested stop)
    v v' DataSent [] [] False.
Definition resumed from_server known stop v v' phase app quic n loss copy permit :=
  deferred_stop from_server known stop v v' /\ later_loss stop phase app quic n loss copy permit.
Theorem resumed_echo stop v v' phase app quic n loss copy :
  resumed true true stop v v' phase app quic n loss copy (reactive stop) ->
  In (ResetSending 267) (app ++ quic) -> requested stop = 267.
Proof.
  intros [_ [_ A]] I. unfold allowed_output in A. rewrite Forall_forall in A.
  exact (proj2 (A _ I) eq_refl).
Qed.
