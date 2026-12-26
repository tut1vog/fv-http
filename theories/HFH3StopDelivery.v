(** RFC 9114 §4.1.1 with external QUIC RFC 9000 §§3.1 and 3.5.
    HFH3CancelWire.hear is the HTTP view AFTER transport handling,
    never authorization to omit the RESET_STREAM of an open sender.
    At the API boundary each reset has exactly one producer. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import HFH3Shutdown HFH3CancelWire.
Import ListNotations.

Inductive send_phase := Ready | Sending | DataSent | Acknowledged | ResetSent | ResetAck.
Inductive producer := Transport | Adapter.
Definition open_send phase :=
  match phase with Ready | Sending => true | _ => false end.
Definition outputs producer_ n :=
  match producer_ with
  | Transport => ([], [ResetSending n])
  | Adapter => ([ResetSending n], [])
  end.
Inductive stop_effect (owner : producer) (n : nat) :
    send_phase -> send_phase -> list transport_action -> list transport_action -> Prop :=
| stop_reset phase app quic :
    (open_send phase = true \/ phase = DataSent) ->
    outputs owner n = (app,quic) ->
    stop_effect owner n phase ResetSent app quic
| defer_fin : stop_effect owner n DataSent DataSent [] []
| retired phase : (phase = Acknowledged \/ phase = ResetSent \/ phase = ResetAck) ->
    stop_effect owner n phase phase [] [].

Definition on_stop owner phase incoming chosen before after phase' app quic why :=
  writing before = open_send phase /\
  (phase' = ResetSent -> phase <> ResetSent -> chosen = incoming \/ why) /\
  stop_effect owner chosen phase phase' app quic /\
  after = hear before (StopReading incoming).

Theorem open_reset owner phase i n v v' phase' app quic why :
  on_stop owner phase i n v v' phase' app quic why ->
  writing v = true ->
  phase' = ResetSent /\ outputs owner n = (app,quic) /\
  writing v' = false /\ reading v' = reading v.
Proof.
  intros [W [_ [S ->]]] E. rewrite E in W. inversion S; subst.
  - auto.
  - discriminate.
  - destruct phase'; cbn in *; intuition discriminate.
Qed.
Theorem adapter_must_emit phase i n v v' phase' app quic why :
  on_stop Adapter phase i n v v' phase' app quic why ->
  writing v = true -> app = [ResetSending n] /\ quic = [].
Proof.
  intros S E. destruct (open_reset _ _ _ _ _ _ _ _ _ _ S E) as [_ [O _]].
  cbn in O. inversion O. auto.
Qed.
Theorem no_double_reset owner n phase app quic :
  stop_effect owner n ResetSent phase app quic ->
  phase = ResetSent /\ app = [] /\ quic = [].
Proof. intros S. inversion S; subst; auto. intuition discriminate. Qed.

Definition deferred_loss phase' app quic owner n why :=
  stop_effect owner n DataSent phase' app quic /\ (phase' = ResetSent \/ why).
Definition server_stop owner phase incoming chosen before after phase' app quic why
    history part wr wc :=
  on_stop owner phase incoming chosen before after phase' app quic why /\
  (phase' = ResetSent -> phase <> ResetSent ->
    server_signal history part (ResetSending chosen) wr wc).
Theorem processed_no_rejection owner phase i v v' phase' app quic why history part wr wc :
  writing v = true -> processed history ->
  ~ server_stop owner phase i 267 v v' phase' app quic why history part wr wc.
Proof.
  intros W P [S C]. destruct (open_reset _ _ _ _ _ _ _ _ _ _ S W) as [E _].
  assert (N : phase <> ResetSent) by (intros ->; rewrite (proj1 S) in W; discriminate).
  exact (rejected_unseen _ _ _ _ _ (C E N) eq_refl P).
Qed.
