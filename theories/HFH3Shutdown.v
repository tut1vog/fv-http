(** RFC 9114 §§4.1.1 and 5. Cancellation on a stream and a transport
    close operate at different scopes. *)
From Stdlib Require Import List Arith ZArith Lia.
From FvHttp Require Import Bytes HFH3ControlWire HFH3Control HFH3Session
  HFH3SessionPolicy HFH3Lifecycle HFH3Transport.
From FvHttp Require HFGoaway.
Import ListNotations.

Inductive progress_event := Buffered | Passed (may_act : bool) | Acted.
Definition processed (history : list progress_event) :=
  In (Passed true) history \/ In Acted history.
Theorem cannot_reject a b part e x y :
  server_code (processed (a ++ Passed true :: b)) part e x y ->
  e <> RequestRejected.
Proof.
  intros S. apply (never_reject_after_processing _ _ _ _ _ S).
  left. apply in_or_app. right. now left.
Qed.
Definition prefer_response history possible (appropriate : nat -> Prop) outcome why :=
  server_preference (processed history) possible
    (exists st, outcome = Some st /\ 200 <= st < 600 /\ appropriate st) why.
Theorem deliver_if_possible hist ok answer :
  processed hist -> prefer_response hist True ok answer False ->
  exists st, answer = Some st /\ 200 <= st < 600 /\ ok st.
Proof. intros H P. destruct (P H I); tauto. Qed.

Inductive transport_action :=
| ResetSending (code : nat)
| StopReading (code : nat).
Definition cancel_actions write read e :=
  (if write : bool then [ResetSending (message_wire e)] else []) ++
  (if read : bool then [StopReading (message_wire e)] else []).
Definition cancelled write read e actions :=
  Cancel (write = true) (read = true)
    (In (ResetSending (message_wire e)) actions)
    (In (StopReading (message_wire e)) actions) e.
Theorem both_directions w r e :
  terminate_open (cancelled w r e (cancel_actions w r e)) False.
Proof. destruct w,r; left; cbn; intuition discriminate. Qed.
Definition discontinue who (unwanted unable : Prop) write read e actions :=
  (write = true \/ read = true) /\
  (match who with AtClient => unwanted | AtServer => unable end) /\
  actions = cancel_actions write read e.
Theorem user_cancel w r unable :
  w = true \/ r = true ->
  discontinue AtClient True unable w r RequestCancelled (cancel_actions w r RequestCancelled) /\
  client_code False RequestCancelled False.
Proof. unfold discontinue,client_code,advised. intuition discriminate. Qed.
Theorem server_reject w r unwanted :
  w = true \/ r = true ->
  discontinue AtServer unwanted True w r RequestRejected (cancel_actions w r RequestRejected) /\
  server_code (processed [Buffered]) False RequestRejected False False.
Proof. unfold discontinue,server_code,processed,advised. cbn. intuition discriminate. Qed.
Example echo_cancel :
  discontinue AtServer True True true false RequestRejected [ResetSending 267] /\
  server_code (processed []) False RequestRejected False False.
Proof. unfold discontinue,server_code,processed,advised. cbn. intuition discriminate. Qed.

Definition retry cut id (done_again : Prop) :=
  automatic_retry False False (status_of (Some cut) id = NotProcessed) done_again False.
Theorem retry_boundary cut id :
  retry cut id True <-> cut <= id.
Proof.
  unfold retry,automatic_retry,advised. destruct (le_lt_dec cut id) as [L|L].
  - rewrite (not_processed_above _ _ L). tauto.
  - rewrite (earlier_uncertain _ _ L). split; [intro H; specialize (H I); intuition discriminate|lia].
Qed.

(** Events are projected onto already outstanding and newly arriving
    requests or pushes. The advertised cut remains in effect. *)
Definition explicit (actions : list transport_action) :=
  exists w r e, (w = true \/ r = true) /\ actions = cancel_actions w r e.
Definition cleanup cut (arrivals : list (nat * list transport_action)) :=
  Forall (fun pair => HFGoaway.cancellation cut (fst pair) (explicit (snd pair)) False) arrivals.
Theorem continued cut earlier later id actions :
  cleanup cut (earlier ++ (id,actions)::later) -> cut <= id -> actions <> [].
Proof.
  intros C L. unfold cleanup in C. rewrite Forall_forall in C.
  specialize (C (id,actions) ltac:(apply in_or_app; right; now left)).
  destruct (C L) as [(w & r & e & H & A)|F]; [|contradiction].
  change (actions = cancel_actions w r e) in A.
  rewrite A. destruct w,r; intuition discriminate.
Qed.
Definition cleanup_one (id : nat) :=
  (id, [ResetSending (message_wire RequestCancelled);StopReading (message_wire RequestCancelled)]).
Theorem may_cancel cut id :
  cut <= id -> cleanup cut [cleanup_one id].
Proof. intros _. constructor; [intros _; left; exists true,true,RequestCancelled; auto|constructor]. Qed.

Definition maximum who :=
  Z.to_nat (2^62 - match who with AtServer => 4 | AtClient => 1 end)%Z.
Definition two_notices who elapsed travel cut processed_ids :=
  let peer := match who with AtServer => HFGoaway.Client | AtClient => HFGoaway.Server end in
  HFGoaway.send peer None (maximum who) processed_ids /\
  travel <= elapsed /\ HFGoaway.send peer (Some (maximum who)) cut processed_ids.
Theorem shrink who elapsed travel cut done :
  two_notices who elapsed travel cut done ->
  travel <= elapsed /\ cut <= maximum who /\ forall n, done n -> n < cut.
Proof. intros [_ [T [_ [D H]]]]. split; [exact T|]. split; [now apply Nat.leb_le|exact H]. Qed.

(** Packet numbers here are local emission positions. Equal positions
    denote a coalesced notice and application close, in that order. *)
Inductive signal := Notice (id : nat) | ConnectionClose (code : nat).
Inductive closing (code : nat) : option nat -> list (nat * signal) -> list nat -> Prop :=
| now p : closing code None [(p,ConnectionClose code)] []
| warn id p q : p <= q ->
    closing code (Some id) [(p,Notice id);(q,ConnectionClose code)] [].
Theorem closed_all code notice events live :
  closing code notice events live ->
  live = [] /\ exists p, In (p,ConnectionClose code) events.
Proof. inversion 1; subst; split; [reflexivity| |reflexivity|]; eexists; cbn; eauto. Qed.
Example same_packet code id p :
  closing code (Some id) [(p,Notice id);(p,ConnectionClose code)] [].
Proof. constructor. reflexivity. Qed.

Theorem server_partial history w r unwanted :
  processed history -> w = true \/ r = true ->
  discontinue AtServer unwanted True w r RequestCancelled (cancel_actions w r RequestCancelled) /\
  server_code (processed history) True RequestCancelled False False.
Proof. unfold discontinue,server_code,advised. intuition discriminate. Qed.
