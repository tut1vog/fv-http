(** RFC 9113 §§5-6, 8.7. Local admission, reset reports, and the
    evidence available when a connection fails. *)
From Stdlib Require Import List ZArith Lia.
From FvHttp Require Import Bytes HFH2Push HFH2Control HFH2ControlSettings
  HFH2State HFH2StateErrors HFH2Envelope HFH2EnvelopeSignals HFH2DetailCodes.
Import ListNotations.

Theorem data_sender who s fin :
  (exists t, advance who s Local (Data fin) = Some t) <->
  s = Open \/ s = HalfRemote.
Proof.
  destruct s; cbn [advance]; split; try (intros [t H]; discriminate);
    try (intros; intuition discriminate); eauto.
Qed.
Theorem headers_sender who s fin :
  (exists t, advance who s Local (Headers fin) = Some t) <->
  (s = Idle /\ who = Client) \/ s = ReservedLocal \/ s = Open \/ s = HalfRemote.
Proof.
  destruct who,s; cbn [advance initiator]; split; try (intros [t H]; discriminate);
    try (intros; intuition discriminate); eauto.
Qed.
Theorem resetting who s d t :
  advance who s d Reset = Some t -> t = Closed.
Proof. destruct s; cbn [advance]; congruence. Qed.

Definition reset_frame i c h pl :=
  in_range i /\ h = Header 4 3 0 (Z.of_nat i) /\ wire_reason pl = Some (fault_number c).
Theorem reset_valid i c h pl :
  reset_frame i c h pl ->
  reset_wire i pl = None /\ sid h = Z.of_nat i /\ kind h = 3%Z /\
  length pl = 4 /\ wire_reason pl = Some (fault_number c).
Proof.
  intros [[L _] [-> H]]. destruct i; [lia|].
  destruct pl as [|a [|b [|d [|e [|f tail]]]]]; try discriminate. auto.
Qed.

(** The trigger is checked separately, since an RST_STREAM is never
    answered by an RST_STREAM. Escalation is a separate reporting path. *)
Definition stream_reply triggered earlier late deviation i c h pl :=
  reset_permitted triggered earlier late deviation /\ reset_frame i c h pl.
Theorem no_echo earlier late deviation i c h pl :
  ~ stream_reply Reset earlier late deviation i c h pl.
Proof. intros [H _]. exact (no_loop _ _ _ H). Qed.

Definition decline_push promised_id c h pl :=
  (c = OtherCode 8 \/ c = Refused) /\ reset_frame promised_id c h pl /\
  advance Client ReservedRemote Local Reset = Some Closed.
Theorem cancel_push id : in_range id ->
  decline_push id (OtherCode 8) (Header 4 3 0 (Z.of_nat id))
    [Byte.x00;Byte.x00;Byte.x00;Byte.x08].
Proof. intros I. split; [auto|]. split; [split; [exact I|]|]; auto. Qed.
Theorem refuse_push id : in_range id ->
  decline_push id Refused (Header 4 3 0 (Z.of_nat id))
    [Byte.x00;Byte.x00;Byte.x00;Byte.x07].
Proof. intros I. split; [auto|]. split; [split; [exact I|]|]; auto. Qed.

Definition concurrency_advice v :=
  match concurrent v with None => True | Some n => (100 <= n)%Z end.
Theorem zero_reserves v b i fin :
  concurrent v = Some 0%Z -> view b i = ReservedLocal ->
  space v b i ReservedLocal /\ ~ activation Server v b Local i (Headers fin).
Proof.
  intros Z R. split; [apply reserve_exempt|]. intros A.
  specialize (A HalfRemote). rewrite R in A.
  apply (zero_exhausted v (count_for (owner i) b) Z).
  apply (A eq_refl). rewrite R. split; reflexivity.
Qed.

Definition exhausted who b := forall i, ~ next_id who (seen b) i.
Inductive replacement (p d : nat -> Prop) : endpoint -> book -> option notice -> Prop :=
| new_connection b : exhausted Client b -> replacement p d Client b None
| invite b prev g : exhausted Server b -> announce p d prev g ->
    replacement p d Server b (Some g).

Theorem fresh_client p d b : exhausted Client b ->
  replacement p d Client b None /\ next_id Client (seen blank) 1.
Proof.
  intros H. split; [now constructor|]. split; [split; [unfold in_range; lia|reflexivity]|].
  intros j J. contradiction.
Qed.
Theorem invite_stops p d b g :
  replacement p d Server b (Some g) ->
  ~ open_allowed (Some g) /\ forall i, (last g < Z.of_nat i)%Z -> ~p i /\ ~d i.
Proof.
  intros H. inversion H; subst. split; [apply stop_new|].
  intros i L. eapply untouched; eauto.
Qed.

(** A transport failure itself supplies no non-processing guarantee.
    A separately received truthful signal can supply one. *)
Definition reconnect (s : state) (m : bytes) i (evidence : option signal) action :=
  active_state s = true /\
  match evidence with
  | None => action = Stop
  | Some sig => unprocessed_retry m sig i action end.
Theorem interrupted_stream s m i : ~ reconnect s m i None Retry.
Proof. intros [_ H]. discriminate. Qed.
Theorem boundary s m i n :
  reconnect s m i (Some (Goaway n)) Retry -> n < i.
Proof. intros [_ H]. inversion H; assumption. Qed.
Theorem above_boundary s m i n :
  active_state s = true -> n < i ->
  reconnect s m i (Some (Goaway n)) Retry /\ reconnect s m i (Some (Goaway n)) Stop.
Proof. intros H L. split; split; auto; constructor; exact L. Qed.

Definition probe pl := ping_request pl /\ ping_reply false pl = Some (Header 8 6 1 0,pl).
Theorem probe_idle pl : length pl = 8 -> probe pl.
Proof. intros H. split; [exact H|apply ping_echo]. Qed.
