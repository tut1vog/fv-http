(** RFC 9113 §§6.8,8.7 and RFC 9114 §5.2. A notice affects one
    upstream connection, not the downstream pipeline. Keep its native
    boundary until the comparison with a particular assigned stream. *)
From Stdlib Require Import List Arith ZArith Lia.
From FvHttp Require Import Bytes Response HFTranslateTarget HFTranslateQueue.
From FvHttp Require HFH2EnvelopeSignals HFGoaway HFH3Transport.
Import ListNotations.
Module Two := HFH2EnvelopeSignals.
Module Three := HFGoaway.

Inductive limit := Last (notice : Two.notice) | First (id : nat).
Definition side l := match l with Last _ => H2 | First _ => H3 end.
Definition beyond l i :=
  match l with
  | Last g => (Two.last g < Z.of_nat i)%Z
  | First n => Three.refused n i
  end.
Definition excludes conn l k :=
  protocol k = side l /\ connection k = conn /\ beyond l (stream k).

Definition truthful conn l (processed dispatched : key -> Prop) :=
  match l with
  | Last g => exists prev, Two.announce
      (fun i => processed (Key H2 conn i)) (fun i => dispatched (Key H2 conn i)) prev g
  | First n => HFH3Transport.in_range n /\ exists prev,
      Three.send Three.Client prev n
        (fun i => processed (Key H3 conn i) \/ dispatched (Key H3 conn i))
  end.

Theorem not_handled conn l p d k :
  truthful conn l p d -> excludes conn l k -> ~ p k /\ ~ d k.
Proof.
  destruct k as [v c i]. intros T [V [C X]]. cbn in V,C. subst v c.
  destruct l as [g|n].
  - destruct T as [prev H]. exact (Two.untouched _ _ _ _ _ H X).
  - destruct T as [_ [prev [_ [_ H]]]]. change (n <= i) in X.
    split; intros J; apply (Nat.lt_irrefl i);
      eapply Nat.lt_le_trans; [apply (H i); now left|exact X|apply (H i); now right|exact X].
Qed.

Theorem isolated conn l k : connection k <> conn -> ~ excludes conn l k.
Proof. unfold excludes. tauto. Qed.

(** Dense allocations in the independent implementation. No assumption
    that the RFC requires every lower stream to have been used. *)
Definition assigned v conn index :=
  Key v conn (match v with H2 => 2 * index + 1 | H3 => 4 * index end).
Theorem last_inclusive conn g count i :
  Two.last g = Z.of_nat (2 * count - 1) ->
  (excludes conn (Last g) (assigned H2 conn i) <-> count <= i).
Proof.
  intros E. unfold excludes,assigned. cbn [protocol connection stream side beyond].
  rewrite E. split; [intros (_&_&X); lia|intros H; repeat split; lia].
Qed.
Theorem first_exclusive conn count i :
  excludes conn (First (4 * count)) (assigned H3 conn i) <-> count <= i.
Proof.
  unfold excludes,assigned. cbn [protocol connection stream side beyond].
  unfold Three.refused. split; [intros (_&_&X); lia|intros H; repeat split; lia].
Qed.

(** The terminal observation belongs to this exact connection and stream.
    A completed origin response entails processing. The local error policy
    and the choice not to retry belong to the gateway. *)
Definition consistent (terminal : key -> result -> Prop) (p : key -> Prop) :=
  forall k status data, terminal k (Complete status data) -> p k.

Theorem excluded_release conn l p d terminal local q a h s r :
  truthful conn l p d -> consistent terminal p ->
  run terminal local q a h -> In (s,r) h -> excludes conn l (channel s) ->
  terminal (channel s) Failed /\ local s r /\ framed s r.
Proof.
  intros T C H I X. destruct (provenance _ _ _ _ _ _ _ H I) as [[F L]|[O _]].
  - split; [exact F|]. split; [exact L|]. exact (proj1 (sent _ _ _ _ _ H _ _ I)).
  - exact (False_rect _ ((proj1 (not_handled _ _ _ _ _ T X)) (C _ _ _ O))).
Qed.

Definition tightens l l' :=
  match l,l' with
  | Last g,Last h => (Two.last h <= Two.last g)%Z
  | First n,First m => m <= n
  | _,_ => False
  end.

Theorem refusal_persists conn l l' k :
  tightens l l' -> excludes conn l k -> excludes conn l' k.
Proof.
  destruct l,l'; cbn [tightens]; try contradiction;
    intros T (P&C&X); repeat split; try assumption;
    cbn [beyond] in *; unfold Three.refused in *; lia.
Qed.

Example different_edges :
  ~ beyond (Last (Two.Notice 1 0 [])) 1 /\ beyond (First 4) 4.
Proof. split; [discriminate|exact (le_n 4)]. Qed.
