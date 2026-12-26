(** RFC 9113 §§3.4, 6.5.3. Per-endpoint SETTINGS synchronization.
    A transition is atomic relative to processing another frame.
    Output is the list of obligatory writes at that transition, with
    [prefix who] before the first SETTINGS frame. *)
From Stdlib Require Import List ZArith Bool Lia.
From FvHttp Require Import Bytes HFH2Control HFH2ControlSettings.
Import ListNotations.

Record session := Session {
  started : bool;
  received : bool;
  advertised : values;
  confirmed : values;
  awaiting : list values;
  effective : settings;
  deferred : nat
}.

Definition fresh := Session false false defaults defaults [] initial 0.
Inductive event :=
| Advertise (ps : list parameter)
| Incoming (p : packet)
| SendOther
| ReceiveOther.

Definition publish s v :=
  Session true (received s) v (confirmed s) (awaiting s ++ [v]) (effective s) 0.

Definition adopt s t :=
  Session (started s) true (advertised s) (confirmed s) (awaiting s) t
    (if started s then 0 else S (deferred s)).

Definition confirm s v rest :=
  Session (started s) (received s) (advertised s) v rest (effective s) (deferred s).

Inductive progress (who : endpoint) (s : session) :
    event -> list packet -> session -> Prop :=
| Outgoing ps t :
    apply_all who (State (advertised s) []) ps = Applied t ->
    progress who s (Advertise ps)
      (Settings ps :: repeat Ack (deferred s)) (publish s (peer t))
| Adopt ps t :
    apply_all (other who) (effective s) ps = Applied t ->
    progress who s (Incoming (Settings ps))
      (if started s then [Ack] else []) (adopt s t)
| Confirm v vs :
    received s = true -> awaiting s = v :: vs ->
    progress who s (Incoming Ack) [] (confirm s v vs)
| Write : started s = true -> progress who s SendOther [] s
| Process : received s = true -> progress who s ReceiveOther [] s.

Inductive path who : session -> list (event * list packet) -> session -> Prop :=
| Done s : path who s [] s
| Next s e out t rest u :
    progress who s e out t -> path who t rest u ->
    path who s ((e,out)::rest) u.

Theorem first_sent who s e out t :
  started s = false -> progress who s e out t -> started t = true ->
  exists ps, e = Advertise ps /\ out = Settings ps :: repeat Ack (deferred s).
Proof.
  intros N H. inversion H; subst; cbn [adopt started confirm]; intros E;
    try congruence. eauto.
Qed.

Theorem first_received who s e out t :
  received s = false -> progress who s e out t -> received t = true ->
  exists ps, e = Incoming (Settings ps).
Proof.
  intros N H. inversion H; subst; cbn [received publish confirm]; intros E;
    try congruence. eauto.
Qed.

Theorem settings_now who s ps out t :
  progress who s (Incoming (Settings ps)) out t ->
  apply_all (other who) (effective s) ps = Applied (effective t) /\
  (started s = true -> out = [Ack]) /\
  (started s = false -> out = [] /\ deferred t = S (deferred s)).
Proof.
  intros H. inversion H; subst. cbn [adopt effective deferred].
  destruct (started s); intuition congruence.
Qed.

Theorem ack_fifo who s out t :
  progress who s (Incoming Ack) out t ->
  awaiting s = confirmed t :: awaiting t /\ effective t = effective s /\ out = [].
Proof. intros H. inversion H; subst. cbn [confirm confirmed awaiting effective]. auto. Qed.

Theorem advance who s a b tail out t :
  awaiting s = a :: b :: tail -> progress who s (Incoming Ack) out t ->
  confirmed t = a /\ awaiting t = b :: tail.
Proof.
  intros E H. destruct (ack_fifo _ _ _ _ H) as [F _].
  rewrite E in F. injection F. auto.
Qed.

Theorem new_obligation who s ps out t :
  progress who s (Advertise ps) out t ->
  awaiting t = awaiting s ++ [advertised t] /\ confirmed t = confirmed s.
Proof. intros H. inversion H; subst. split; reflexivity. Qed.

Theorem deferred_before_start who s ps out t :
  started s = true -> deferred s = 0 ->
  progress who s (Incoming (Settings ps)) out t -> deferred t = 0.
Proof.
  intros S D H. inversion H; subst. cbn [adopt deferred]. rewrite S. reflexivity.
Qed.

Theorem invariant who s trace t :
  (started s = true -> deferred s = 0) -> path who s trace t ->
  started t = true -> deferred t = 0.
Proof.
  intros I R. induction R as [s|s e out t tail u H R IH]; [exact I|].
  apply IH. inversion H; subst; cbn [publish started deferred adopt confirm]; auto.
  intros E. rewrite E. reflexivity.
Qed.

Theorem no_ack_loop who s out t :
  progress who s (Incoming Ack) out t -> out = [].
Proof. intros H. exact (proj2 (proj2 (ack_fifo _ _ _ _ H))). Qed.

Definition setting_fault who s ps e :=
  apply_all (other who) (effective s) ps = ConnectionFailure e.

Theorem fault_stops who s ps e :
  setting_fault who s ps e ->
  forall out t, ~ progress who s (Incoming (Settings ps)) out t.
Proof.
  unfold setting_fault. intros E out t H.
  destruct (settings_now _ _ _ _ _ H). congruence.
Qed.

Inductive timer := KeepWaiting | Terminate (why : error).
Definition timeout s (overdue : Prop) decision :=
  decision = KeepWaiting \/
  (awaiting s <> [] /\ overdue /\ decision = Terminate SettingsTimeout).

Theorem timeout_optional s : awaiting s <> [] ->
  timeout s True KeepWaiting /\ timeout s True (Terminate SettingsTimeout).
Proof. unfold timeout. intuition. Qed.

Theorem wait_for_peer s : ~ timeout s False (Terminate SettingsTimeout).
Proof. unfold timeout. intuition discriminate. Qed.

Definition opening who s w ps rest :=
  started s = false /\ read_preface who false w = Read ps rest.

(** Initial SETTINGS may cross in flight. If the peer SETTINGS arrives
    first, the first outgoing frame remains the local preface SETTINGS.
    The deferred ACK follows immediately in the same transition. *)
Example preface_cross who :
  path who fresh
    [(Incoming (Settings []),[]);(Advertise [],[Settings [];Ack]);(Incoming Ack,[])]
    (Session true true defaults defaults [] initial 0).
Proof.
  eapply Next; [apply (Adopt who fresh [] initial); reflexivity|].
  eapply Next; [apply (Outgoing _ (adopt fresh initial) [] initial); reflexivity|].
  eapply Next; [apply (Confirm _ _ defaults []); reflexivity|constructor].
Qed.

Example no_wait :
  path Client fresh [(Advertise [],[Settings []]); (SendOther,[])]
    (publish fresh defaults).
Proof.
  eapply Next; [apply (Outgoing Client fresh [] initial); reflexivity|].
  eapply Next; [apply Write; reflexivity|constructor].
Qed.

(** After learning of disabled push, the server is bound immediately.
    The client can rely on the change once the corresponding ACK has
    arrived, subject to any later re-enablement by that client. *)
Definition reject_promise s :=
  push (confirmed s) = 0%Z /\ push (advertised s) = 0%Z /\
  Forall (fun v => push v = 0%Z) (awaiting s).

Theorem acknowledged_disable s t out v :
  awaiting s = [v] -> push v = 0%Z -> push (advertised s) = 0%Z ->
  progress Client s (Incoming Ack) out t -> reject_promise t.
Proof.
  intros E P A H. inversion H; subst.
  unfold reject_promise. cbn [confirm confirmed advertised awaiting].
  match goal with
  | F : awaiting s = _ :: _ |- _ => rewrite E in F; injection F; intros; subst
  end. repeat split; auto.
Qed.

(** The compression layer supplies the actual leading size update, not
    just the header table limit advertised by SETTINGS. *)
Definition after_shrink (previous_size acknowledged : Z) (first_update : option Z) :=
  if Z.ltb acknowledged previous_size then
    match first_update with
    | Some n => if Z.leb 0 n && Z.leb n acknowledged then None else Some Compression
    | None => Some Compression
    end
  else None.

Theorem shrink_needs_update old new :
  (new < old)%Z -> after_shrink old new None = Some Compression.
Proof. intros H. apply Z.ltb_lt in H. unfold after_shrink. rewrite H. reflexivity. Qed.

(** Local policy must supply a receive limit valid for the SETTINGS in
    force. After a peer preface the input is a SETTINGS frame identified
    by the frame dispatcher. At EOF [need] is a terminal protocol error. *)
Definition incoming_packet who s limit eof w :=
  if received s then read_settings eof limit w
  else match read_preface_at limit (other who) eof w with
    | Read ps tail => Read (Settings ps) tail
    | Wait => Wait
    | Failed e => Failed e
    end.

Definition consume who s limit eof w rest out t :=
  exists p, incoming_packet who s limit eof w = Read p rest /\
    progress who s (Incoming p) out t.

Theorem wire_effect who s limit eof w rest out t ps :
  incoming_packet who s limit eof w = Read (Settings ps) rest ->
  consume who s limit eof w rest out t ->
  apply_all (other who) (effective s) ps = Applied (effective t) /\
  (started s = true -> out = [Ack]).
Proof.
  intros R [p [H P]]. rewrite R in H. injection H as <-.
  destruct (settings_now _ _ _ _ _ P) as [A [B _]]. auto.
Qed.

Theorem wire_reject who s limit eof w e :
  incoming_packet who s limit eof w = Failed e ->
  forall rest out t, ~ consume who s limit eof w rest out t.
Proof. intros E rest out t [p [R _]]. congruence. Qed.

Example client_preface_then_data rest :
  consume Server (publish fresh defaults) 16384%Z false
    (magic ++ empty_settings ++ rest) rest [Ack]
    (adopt (publish fresh defaults) initial).
Proof.
  exists (Settings []). split; [reflexivity|].
  apply (Adopt Server (publish fresh defaults) [] initial). reflexivity.
Qed.

Example disable_from_wire :
  let before := publish fresh defaults in
  let raw := magic ++ [x00;x00;x06;x04;x00;x00;x00;x00;x00;x00;x02;x00;x00;x00;x00] in
  let after := adopt before (State (Values 4096 0 None 65535 16384 None)%Z []) in
  consume Server before 16384%Z false raw [] [Ack] after /\
  ~ push_allowed Server (peer (effective after)).
Proof.
  cbv zeta. split.
  - exists (Settings [(2,0)%Z]). split; [reflexivity|].
    apply (Adopt Server (publish fresh defaults) [(2,0)%Z]
       (State (Values 4096 0 None 65535 16384 None)%Z [])). reflexivity.
  - intros [_ E]. discriminate.
Qed.
