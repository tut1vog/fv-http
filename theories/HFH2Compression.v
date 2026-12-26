(** RFC 9113 §§4.3.1 and 6.5.3. A local decoder observes acknowledgments
    in connection order. SETTINGS and ACK refer to opposite directions.
    Each transition below is between whole field blocks. *)
From Stdlib Require Import List Arith Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFH2ControlSettings HFH2ControlSync
  HFHpackWire HFHpackTable HFHpack HFHpackLimits.
Import ListNotations.

Record state := Pair { control : session; decoder : context }.
Definition fresh := Pair HFH2ControlSync.fresh HFHpack.initial.
Definition limit v := Z.to_N (HFH2ControlSettings.capacity v).
Definition agrees s := ceiling (decoder s) = limit (confirmed (control s)).
Definition advance e t d :=
  match e with
  | Incoming Ack => acknowledge d (limit (confirmed t))
  | _ => d end.

Inductive transition who p : state -> state -> Prop :=
| ControlStep s e writes t :
    progress who (control s) e writes t ->
    transition who p s (Pair t (advance e t (decoder s)))
| FieldBlock s x r :
    received (control s) = true -> accepts p (decoder s) x r ->
    transition who p s (Pair (control s) (next (decoder s) r)).
Inductive reachable who p : state -> Prop :=
| Begin : reachable who p fresh
| Step s t : reachable who p s -> transition who p s t -> reachable who p t.

Theorem invariant who p s : reachable who p s ->
  agrees s /\ fits (current (decoder s)).
Proof.
  induction 1 as [|s t R [A B] T].
  - split; [reflexivity|]. unfold fits. cbn. lia.
  - destruct T.
    + inversion H; subst; split; try exact A; try exact B; reflexivity.
    + split; [exact A|]. exact (received_fits _ _ _ _ B (proj2 H0)).
Qed.

Theorem acknowledged who s t writes :
  progress who (control s) (Incoming Ack) writes t ->
  exists rest, awaiting (control s) = confirmed t :: rest /\ awaiting t = rest /\
  ceiling (advance (Incoming Ack) t (decoder s)) = limit (confirmed t).
Proof. intros H. inversion H; subst. eexists. split; [eassumption|auto]. Qed.

Theorem not_yet who s t ps writes :
  progress who (control s) (Advertise ps) writes t ->
  advance (Advertise ps) t (decoder s) = decoder s /\
  confirmed t = confirmed (control s).
Proof. intros H. inversion H; subst; auto. Qed.

Lemma integer_unlimited p w x r :
  integer p w x = Some r -> integer unlimited w x = Some r.
Proof. destruct r. intros H. apply limits_only in H as [R _]. unfold integer. rewrite R. reflexivity. Qed.

Lemma literal_unlimited p w x r :
  literal p w x = Some r -> literal unlimited w x = Some r.
Proof.
  unfold literal. destruct x as [|b xs]; [discriminate|].
  destruct (integer p _ _) as [[n z]|] eqn:E; [|discriminate].
  now rewrite (integer_unlimited _ _ _ _ E).
Qed.
Lemma name_unlimited p t w x r :
  name p t w x = Some r -> name arbitrary t w x = Some r.
Proof.
  unfold name. destruct (integer (index_bound p) _ _) as [[n z]|] eqn:E; [|discriminate].
  change (index_bound arbitrary) with unlimited. rewrite (integer_unlimited _ _ _ _ E).
  destruct n; [apply literal_unlimited|auto].
Qed.
Lemma field_unlimited p t h xs r :
  read_field p t h xs = Some r -> read_field arbitrary t h xs = Some r.
Proof.
  unfold read_field. destruct (flag h 7).
  - destruct (integer (index_bound p) _ _) as [[n z]|] eqn:E; [|discriminate].
    change (index_bound arbitrary) with unlimited. now rewrite (integer_unlimited _ _ _ _ E).
  - destruct (name p _ _ _) as [[k z]|] eqn:E; [|discriminate].
    rewrite (name_unlimited _ _ _ _ _ E).
    destruct (literal (value_bound p) _ _) eqn:V; [|discriminate].
    change (value_bound arbitrary) with unlimited. now rewrite (literal_unlimited _ _ _ _ V).
Qed.

Lemma parse_unlimited p m n : forall b t x r,
  parse n p m b t x = Some r -> parse n arbitrary m b t x = Some r.
Proof.
  induction n as [|n IH]; intros b t [|h xs] r; cbn [parse]; try discriminate; try tauto.
  destruct (update h).
  - destruct b; [|discriminate].
    destruct (integer (size_bound p) _ _) as [[i z]|] eqn:E; [|discriminate].
    change (size_bound arbitrary) with unlimited. rewrite (integer_unlimited _ _ _ _ E).
    destruct (N.leb _ _); [|discriminate].
    destruct (parse n p _ _ _ _) eqn:R; [|discriminate].
    now rewrite (IH _ _ _ _ R).
  - destruct (read_field p _ _ _) as [[f z]|] eqn:E; [|discriminate].
    rewrite (field_unlimited _ _ _ _ _ E).
    destruct (parse n p _ _ _ _) eqn:R; [|discriminate].
    now rewrite (IH _ _ _ _ R).
Qed.

Theorem received_unlimited p d x got :
  receive p d x = Some got -> receive arbitrary d x = Some got.
Proof.
  unfold receive. destruct (parse _ p _ _ _ _) eqn:E; [|discriminate].
  now rewrite (parse_unlimited _ _ _ _ _ _ _ E).
Qed.

(** Sender and receiver meet at the same compressed octets. A sender
    history not known to the receiver cannot justify a mismatch. *)
Theorem transmit p d history fs x sent got :
  encode d history fs x sent -> accepts p d x got ->
  plain got = fs /\ next d sent = next d got.
Proof.
  intros [_ [H [_ F]]] [_ G]. apply received_unlimited in G. rewrite G in H. injection H as ->. auto.
Qed.

Theorem first_after_ack who s t writes p x r :
  progress who (control s) (Incoming Ack) writes t ->
  (limit (confirmed t) < HFHpackTable.capacity (current (decoder s)))%N ->
  accepts p (advance (Incoming Ack) t (decoder s)) x r ->
  exists n tail, changes r = n :: tail /\ (n <= limit (confirmed t))%N.
Proof.
  intros P L [_ A]. apply required_shrink in A.
  - destruct A as (n & tail & C & H). exists n,tail. split; [exact C|].
    eapply N.le_trans; [exact H|apply N.le_min_r].
  - cbn [advance acknowledge low current]. lia.
Qed.

Definition zero := Values 0 1 None 65535 16384 None.
Definition pending := publish (adopt HFH2ControlSync.fresh HFH2ControlSettings.initial) zero.
Definition acknowledged_zero := confirm pending zero [].
Definition limited := Bound (Some 4294967295%N) (Some 16).
Definition limits16 := Policy limited limited limited limited.
Example applied_before_reply :
  progress HFH2Control.Client pending (Incoming Ack) [] acknowledged_zero /\
  let d := advance (Incoming Ack) acknowledged_zero HFHpack.initial in
  receive limits16 d [x88] = None /\
  exists r, accepts limits16 d [x20;x88] r /\ changes r = [0%N].
Proof.
  split; [apply Confirm; reflexivity|]. split; [reflexivity|].
  eexists. split; [split|].
  - unfold bounded, finite. repeat split; exists 4294967295%N,16; split; reflexivity.
  - vm_compute. reflexivity.
  - reflexivity.
Qed.
