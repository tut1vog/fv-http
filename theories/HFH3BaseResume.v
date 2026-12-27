(** RFC 9114 §§4.2.2,7.2.4.2,10.5.1 and RFC 9204 §§2,3.2.3.
    Base SETTINGS compatibility probes are amounts, not assertions
    that every amount is reachable on this particular transport.
    Include the advertised field limit in the no-reduction check,
    while retaining the independent permission to exceed advice. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import HFH3Fields HFH3ControlSettings HFH3Resumption
  HFQpackBridge HFQpackState.
Import ListNotations.

Inductive probe :=
| Table (octets : nat)
| Blocked (streams : nat)
| Advertised (octets : nat).
Definition fits limit n := match limit with Some k => n <= k | None => True end.
Definition valid (v : parameters) item :=
  match item with
  | Table n => n <= setting v 1
  | Blocked n => n <= setting v 7
  | Advertised n => fits (v 6) n end.
Definition weaker (x y : option nat) :=
  match x,y with
  | _,None => True
  | None,Some _ => False
  | Some a, Some b => a <= b end.

Lemma limit_iff x y : (forall n, fits x n -> fits y n) <-> weaker x y.
Proof.
  destruct x as [a|],y as [b|]; cbn [fits weaker]; try tauto.
  - split; [intros H; apply (H a); lia|intros; lia].
  - split; [intros H; specialize (H (S b) I); lia|contradiction].
Qed.

Theorem all_limits old fresh :
  compatible valid old fresh <->
  setting old 1 <= setting fresh 1 /\
  setting old 7 <= setting fresh 7 /\ weaker (old 6) (fresh 6).
Proof.
  rewrite <- limit_iff. split.
  - intros C. split; [apply (C (Table (setting old 1))); exact (le_n _)|].
    split; [apply (C (Blocked (setting old 7))); exact (le_n _)|].
    intros n. exact (C (Advertised n)).
  - intros [T [B A]] [n|n|n]; cbn [valid]; [lia|lia|apply A].
Qed.

Theorem block_budget old fresh count pending :
  compatible valid old fresh ->
  within_limit (setting old 7) count pending ->
  within_limit (setting fresh 7) count pending.
Proof. rewrite all_limits. unfold within_limit. lia. Qed.

Theorem advisory old fresh fs reason :
  compatible valid old fresh ->
  peer_advice (old 6) fs reason -> peer_advice (fresh 6) fs reason.
Proof.
  rewrite all_limits. unfold peer_advice,exceeds,weaker.
  intros [_ [_ W]] R E. apply R. destruct (old 6),(fresh 6); simpl in *; tauto || lia.
Qed.

Theorem override_remains (v : parameters) fs : peer_advice (v 6) fs True.
Proof. intros _. exact I. Qed.

Definition base_ok old fresh pairs :=
  compliant valid (fun _ => False) old fresh pairs.
Theorem remembered_capacity old fresh pairs n :
  base_ok old fresh pairs -> old 1 = Some (S n) ->
  values pairs 1 <> [] /\ fresh 1 = Some (S n).
Proof. apply exact_capacity. Qed.

Theorem reduced old fresh pairs :
  setting fresh 1 < setting old 1 \/ setting fresh 7 < setting old 7 \/
  ~weaker (old 6) (fresh 6) ->
  diagnostic valid (fun _ => False) old fresh pairs 265.
Proof.
  intros L. left. split; [reflexivity|]. intros [C _].
  rewrite all_limits in C. intuition lia.
Qed.

(** Extensions supply their additional probes. Neither an empty type
    nor an always-true extension predicate erases the base checks. *)
Definition combined {A : Type} (extra : parameters -> A -> Prop) v (action : probe + A) :=
  match action with inl b => valid v b | inr a => extra v a end.
Theorem extensions {A : Type} (extra : parameters -> A -> Prop) old fresh :
  compatible (combined extra) old fresh <->
  compatible valid old fresh /\ compatible extra old fresh.
Proof.
  split.
  - intros C. split; intros a; [exact (C (inl a))|exact (C (inr a))].
  - intros [B E] [a|a]; [exact (B a)|exact (E a)].
Qed.
