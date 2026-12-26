(** RFC 9113 §§6.9.1-2. A successful interval on one hop, one sending
    direction, with a fixed set of live streams. End the interval on
    membership changes. The final DATA may be the last step. Stream
    states and SETTINGS validation are checked by the caller. *)
From Stdlib Require Import List Bool ZArith Lia.
From FvHttp Require Import Bytes HFH2ControlSettings HFH2StateFlow HFH2Credit.
Import ListNotations.
Local Open Scope Z_scope.

Inductive event :=
| Increase (id : nat) (amount : Z)
| Resize (value : Z)
| Payload (id : nat) (raw : bytes) (fin : bool).

Definition delta (i : nat) e :=
  match e with
  | Increase j n => if Nat.eqb i j then n else 0
  | Resize _ => 0
  | Payload j pl _ =>
      if Nat.eqb i 0 || Nat.eqb i j then - Z.of_nat (length pl) else 0
  end.
Fixpoint net i events :=
  match events with [] => 0 | e :: rest => delta i e + net i rest end.

Section Interval.
Variable live : list nat.
Inductive step (w : windows) (old : Z) : event -> windows -> Z -> Prop :=
| Increased j n v :
    (j = 0%nat \/ In j live) ->
    grant w j n 1 True v ->
    step w old (Increase j n) v old
| Resized new :
    0 <= new <= max_window ->
    (forall j, In j live -> credit w j + (new-old) <= max_window) ->
    step w old (Resize new) (adjust w old new) new
| SentData i pl fin v :
    In (S i) live -> sent w (S i) pl fin v ->
    step w old (Payload (S i) pl fin) v old.

Inductive history (w : windows) (old : Z) : list event -> windows -> Z -> Prop :=
| Empty : history w old [] w old
| Next e u mid rest v new :
    step w old e u mid -> history u mid rest v new ->
    history w old (e::rest) v new.

Lemma one w old e v new i :
  step w old e v new ->
  total v = total w + delta 0%nat e /\
  credit v (S i) = credit w (S i) + (new-old) + delta (S i) e.
Proof.
  intros H. destruct H as [j n v _ G|new _ _|j pl fin v _ D].
  - destruct j as [|j].
    + destruct (connection_only _ _ _ _ _ G) as [T E].
      cbn [delta Nat.eqb]. rewrite E. lia.
    + destruct (stream_only _ _ _ _ _ _ G) as [T [E F]].
      unfold delta. replace (Nat.eqb 0 (S j)) with false by reflexivity.
      destruct (Nat.eqb (S i) (S j)) eqn:K.
      * apply Nat.eqb_eq in K. injection K as ->. lia.
      * apply Nat.eqb_neq in K. rewrite F by exact K. lia.
  - cbn [adjust total credit delta]. lia.
  - destruct (both_charged _ _ _ _ _ D) as [T E].
    change (total v = total w + - Z.of_nat (length pl) /\
       credit v (S i) = credit w (S i) + (old-old) +
         (if Nat.eqb (S i) (S j) then - Z.of_nat (length pl) else 0)).
    destruct (Nat.eqb (S i) (S j)) eqn:K.
    + apply Nat.eqb_eq in K. injection K as ->. lia.
    + apply Nat.eqb_neq in K. destruct D as [_ ->].
      rewrite separate_stream by congruence. lia.
Qed.

Theorem balances w old events v new i :
  history w old events v new -> In (S i) live ->
  total v = total w + net 0%nat events /\
  credit v (S i) = credit w (S i) + (new-old) + net (S i) events.
Proof.
  intros H L. induction H as [|w old e u mid es v new A R IH].
  - cbn [net]. lia.
  - pose proof (one _ _ _ _ _ i A). cbn [net]. lia.
Qed.

Theorem blocked w old events v new i pl fin u :
  history w old events v new -> In (S i) live ->
  credit w (S i) + (new-old) + net (S i) events < 0 ->
  sent v (S i) pl fin u -> pl = [] /\ fin = true.
Proof.
  intros R L D [A _]. rewrite <- (proj2 (balances _ _ _ _ _ i R L)) in D.
  destruct (debt_blocks _ _ _ _ D A) as [E F].
  split; [destruct pl; [auto|discriminate]|exact F].
Qed.

Theorem overflow w old new i :
  In i live -> max_window < credit w i + (new-old) ->
  forall v a, ~step w old (Resize new) v a.
Proof. intros L B v a H. inversion H as [|? ? Bound|]; subst. specialize (Bound i L). lia. Qed.
End Interval.

(** Interleaving a connection grant and another stream's traffic with
    a reduction cannot lift the first stream's debt. *)
Example interleaving w :
  credit w 1%nat = 1 -> credit w 3%nat = 5 -> total w = 9 ->
  exists v, history [1%nat;3%nat] w 5
    [Resize 2; Increase 0%nat 8; Payload 3%nat [x00] false; Increase 1%nat 1] v 2 /\
    total v = 16 /\ credit v 1%nat = -1 /\ credit v 3%nat = 1.
Proof.
  intros A B C. eexists. split.
  - econstructor.
    + apply Resized; unfold max_window; [lia|].
      intros j [<-|[<-|[]]]; lia.
    + econstructor.
      * apply Increased; [now left|]. split; [unfold max_window; lia|].
        split; [right; trivial|]. unfold apply_update. cbn [adjust total Nat.eqb].
        rewrite C. reflexivity.
      * econstructor.
        -- apply SentData; [now right; left|]. split; [|reflexivity].
           right. cbn [length adjust total credit]. rewrite B. vm_compute. intuition congruence.
        -- econstructor.
           ++ apply Increased; [right; now left|]. split; [unfold max_window; lia|].
              split; [right; trivial|]. apply arbitrary_credit; unfold max_window; [lia|].
              rewrite separate_stream by discriminate. cbn [credit adjust]. lia.
           ++ constructor.
  - cbn [debit put credit total adjust length Nat.eqb]. rewrite A,B. vm_compute. auto.
Qed.
