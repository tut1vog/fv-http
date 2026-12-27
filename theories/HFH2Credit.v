(** RFC 9113 §6.9. Independent ledgers for the two connections of a
    relay. Incoming WINDOW_UPDATE is consumed on its own hop only. *)
From Stdlib Require Import List ZArith Lia.
From FvHttp Require Import Bytes HFH2Control HFH2ControlSettings HFH2State
  HFH2StateErrors HFH2StateFlow HFH2Envelope HFH2EnvelopeSignals HFH2Recovery.
Import ListNotations.
Local Open Scope Z_scope.

Definition receive_update (pair : windows * windows) i pl :=
  match update (fst pair) i pl with
  | MoreCredit w => Some ((w,snd pair), @nil (header * bytes))
  | Reject _ => None end.
Theorem local_only a b i pl c d out :
  receive_update (a,b) i pl = Some ((c,d),out) ->
  b = d /\ out = [] /\ update a i pl = MoreCredit c.
Proof.
  unfold receive_update. cbn [fst snd]. destruct (update a i pl); [|discriminate].
  intros H. injection H as <- <- <-. auto.
Qed.

(** Sending a credit grant is a local decision. A policy can batch
    small increments or send early, e.g. to avoid a stalled peer. *)
Definition grant w i inc threshold (urgent : Prop) next :=
  1 <= inc <= max_window /\ (threshold <= inc \/ urgent) /\
  apply_update w i inc = MoreCredit next.
Theorem connection_only w n threshold urgent next :
  grant w 0%nat n threshold urgent next ->
  total next = total w + n /\ credit next = credit w.
Proof.
  intros [_ [_ G]]. unfold apply_update in G. cbn [Nat.eqb] in G.
  destruct (n =? 0); [discriminate|]. destruct (_ <? _); [discriminate|].
  injection G as <-. auto.
Qed.
Theorem stream_only w i n threshold urgent next :
  grant w (S i) n threshold urgent next ->
  total next = total w /\ credit next (S i) = credit w (S i) + n /\
  forall j, j <> S i -> credit next j = credit w j.
Proof.
  intros [_ [_ G]]. unfold apply_update in G. cbn [Nat.eqb] in G.
  destruct (n =? 0); [discriminate|]. destruct (_ <? _); [discriminate|].
  injection G as <-. cbn [put total credit]. rewrite Nat.eqb_refl.
  split; [reflexivity|]. split; [reflexivity|]. intros j D.
  now rewrite (proj2 (Nat.eqb_neq _ _) D).
Qed.

Definition adjust w old new :=
  Windows (total w) (fun i => credit w i + (new - old)).
Theorem adjust_settings w old new ids :
  total (adjust w old new) = total w /\
  map (credit (adjust w old new)) ids = shift old new (map (credit w) ids).
Proof. unfold shift. rewrite map_map. auto. Qed.
Theorem adjust_twice w a b c i :
  credit (adjust (adjust w a b) b c) i = credit w i + (c-a).
Proof. cbn [adjust credit]. lia. Qed.

(** Track a stream that receives WINDOW_UPDATE without intervening
    DATA or SETTINGS. Connection grants never erase stream debt. *)
Inductive grants (i : nat) (w : windows) : windows -> Z -> Prop :=
| start : grants i w w 0
| more u v sum j n threshold urgent :
    grants i w u sum -> grant u j n threshold urgent v ->
    grants i w v (sum + if Nat.eqb j (S i) then n else 0).
Theorem balance i w v sum :
  grants i w v sum -> credit v (S i) = credit w (S i) + sum.
Proof.
  induction 1 as [|u v sum j n th urgent G IH A]; [lia|].
  destruct j as [|j].
  - rewrite (proj2 (connection_only _ _ _ _ _ A)). cbn [Nat.eqb]. lia.
  - destruct (stream_only _ _ _ _ _ _ A) as [_ [E F]].
    destruct (Nat.eqb (S j) (S i)) eqn:K.
    + apply Nat.eqb_eq in K. injection K as ->. lia.
    + apply Nat.eqb_neq in K. rewrite F; [lia|congruence].
Qed.
Theorem debt_persists i w v sum pl fin next :
  grants i w v sum -> credit w (S i) + sum < 0 ->
  sent v (S i) pl fin next -> pl = [] /\ fin = true.
Proof.
  intros G L [A _]. rewrite <- (balance _ _ _ _ G) in L.
  destruct (debt_blocks _ _ _ _ L A) as [E F]. split; [destruct pl; [auto|discriminate]|exact F].
Qed.

Definition flow_reset i h pl := reset_frame i FlowError h pl.
Theorem reset_for_flow i : in_range i ->
  flow_reset i (Header 4 3 0 (Z.of_nat i)) [Byte.x00;Byte.x00;Byte.x00;Byte.x03].
Proof. intros I. split; [exact I|]. split; reflexivity. Qed.
Definition overflow_output w i n h pl :=
  match apply_update w i n with
  | Reject (Stream,FlowError) => flow_reset i h pl
  | Reject (Connection,FlowError) =>
      exists g, parse_notice pl = Some g /\ reason g = 3 /\
        h = Header (Z.of_nat (length pl)) 7 0 0
  | _ => False end.
Theorem connection_report w n h pl :
  0 < n -> max_window < total w + n -> overflow_output w 0%nat n h pl ->
  kind h = 7 /\ sid h = 0 /\ exists g, parse_notice pl = Some g /\ reason g = 3.
Proof.
  intros P L. unfold overflow_output. rewrite (connection_overflow _ _ P L).
  intros (g & E & R & ->). split; [reflexivity|]. split; [reflexivity|]. eauto.
Qed.
Theorem stream_report w i n h pl :
  0 < n -> max_window < credit w (S i) + n -> overflow_output w (S i) n h pl ->
  flow_reset (S i) h pl.
Proof. intros P L. unfold overflow_output. now rewrite (stream_overflow _ _ _ P L). Qed.
