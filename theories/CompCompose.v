(** * Composition: from safe hops to a safe chain

    Phase two of the composition theory.  A system A -> B -> C: A
    forwards [sentA]; B commits [recvB] and forwards [sentB]; C commits
    [recvC].  The pair theorems give the two hops:

      [Safe R1 recvB sentA]  and  [Safe R2 recvC sentB]

    where [Safe R r s := prefix_by R r s].  When is the chain safe,
    [Safe R3 recvC sentA]?

    - [Relay phi recvB sentB]: B forwards, in order, a translation [phi]
      of what it committed, and nothing else (it may stop early).  A
      connection pool that interleaves several client connections, or a
      multiplexer that reorders, is not a relay in this sense.
    - [Compatible R1 phi R2 R3]: what C may take for B's translation of a
      request is what A's request may be taken for:
      [R1 b a -> R2 c (phi b) -> R3 c a].  With one observation [R] on
      all hops this is: [R] is transitive and [phi] stays within [R]
      ([compatible_same]).

    [safe_trans] is the theorem
      Safe(A,B) /\ Safe(B,C) /\ Relay /\ Compatible -> Safe(A,C),
    for hops of different protocols (four request types).  [chain_safe]
    extends it to any number of intermediaries.  Each premise is needed:

    - [relay_rewrite_breaks]: B rewrites outside the observation (e.g. the
      authority); both hops are safe, the chain is not;
    - [tolerance_breaks]: an observation that is not transitive (equal
      "up to one step") on both hops does not compose;
    - [reorder_breaks]: B forwards what it committed in another order;
      both hops are safe, the chain loses identity.

    Readers compose too: a well-behaved reader after a monotone,
    end-preserving translation of its input (a de-framing layer) is well
    behaved ([precompose_well_behaved]), and agreement carries over
    ([agree_precompose]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Observe CompSpec CompStream CompAgree CompRefine.
Import ListNotations.

Definition Safe {X Y} (R : X -> Y -> Prop) (r : list X) (s : list Y) : Prop := prefix_by R r s.

Definition Relay {Y Z} (phi : Y -> Z) (recv : list Y) (sent : list Z) : Prop :=
  prefix_by (fun z y => z = phi y) sent recv.

Definition Compatible {X Y Z U} (R1 : Y -> X -> Prop) (phi : Y -> Z) (R2 : U -> Z -> Prop)
    (R3 : U -> X -> Prop) : Prop :=
  forall a b c, R1 b a -> R2 c (phi b) -> R3 c a.

Theorem safe_trans {X Y Z U} (R1 : Y -> X -> Prop) (phi : Y -> Z) (R2 : U -> Z -> Prop) (R3 : U -> X -> Prop)
    (sentA : list X) (recvB : list Y) (sentB : list Z) (recvC : list U) :
  Safe R1 recvB sentA -> Relay phi recvB sentB -> Safe R2 recvC sentB ->
  Compatible R1 phi R2 R3 -> Safe R3 recvC sentA.
Proof.
  intros H1 Hr H2 Hc.
  pose proof (prefix_by_trans _ _ _ _ _ H2 Hr) as T1.
  pose proof (prefix_by_trans _ _ _ _ _ T1 H1) as T2.
  eapply prefix_by_impl; [|exact T2].
  intros c a (b & (z & Hcz & ->) & Hba). exact (Hc a b c Hba Hcz).
Qed.

(** One observation on every hop. *)
Theorem compatible_same {X} (R : X -> X -> Prop) (phi : X -> X) :
  (forall a b c, R a b -> R b c -> R a c) -> (forall b, R (phi b) b) -> Compatible R phi R R.
Proof. intros T P a b c H1 H2. apply (T _ _ _ (T _ _ _ H2 (P b)) H1). Qed.

(** ** Any number of intermediaries

    [mids] lists, for each intermediary in order, what it committed, what
    it forwarded, and its translation. *)
Section Chain.
  Variable X : Type.
  Variable R : X -> X -> Prop.

  Fixpoint chain_ok (sent0 : list X) (mids : list (list X * list X * (X -> X))) (rlast : list X) : Prop :=
    match mids with
    | [] => Safe R rlast sent0
    | (recv, sent, phi) :: mids' =>
        Safe R recv sent0 /\ Relay phi recv sent /\ (forall b, R (phi b) b) /\ chain_ok sent mids' rlast
    end.

  Theorem chain_safe :
    (forall a b c, R a b -> R b c -> R a c) ->
    forall mids sent0 rlast, chain_ok sent0 mids rlast -> Safe R rlast sent0.
  Proof.
    intros T. induction mids as [|[[recv sent] phi] mids IH]; intros sent0 rlast H; [exact H|].
    destruct H as (H1 & Hr & Hp & Hc).
    exact (safe_trans R phi R R sent0 recv sent rlast H1 Hr (IH _ _ Hc) (compatible_same R phi T Hp)).
  Qed.
End Chain.

(** ** Each premise is needed *)

(** B adds one to what it forwards (think: rewrites the authority).  A ->
    B and B -> C are each exact, A -> C is not. *)
Theorem relay_rewrite_breaks :
  Safe eq [0] [0] /\ Relay S [0] [1] /\ Safe eq [1] [1] /\ ~ Safe eq [1] [0].
Proof.
  split; [exists 1; split; [cbn; lia|repeat constructor]|].
  split; [exists 1; split; [cbn; lia|repeat constructor]|].
  split; [exists 1; split; [cbn; lia|repeat constructor]|].
  intros (k & _ & F). destruct k; inversion F; subst. discriminate.
Qed.

(** An observation "equal up to one step" holds on each hop and fails
    end to end: compatibility is a real condition, not a formality. *)
Definition near (a b : nat) : Prop := a <= S b /\ b <= S a.

Theorem tolerance_breaks :
  Safe near [1] [0] /\ Relay (fun b => b) [1] [1] /\ Safe near [2] [1] /\ ~ Safe near [2] [0].
Proof.
  unfold near. split; [exists 1; split; [cbn; lia|repeat constructor; lia]|].
  split; [exists 1; split; [cbn; lia|repeat constructor]|].
  split; [exists 1; split; [cbn; lia|repeat constructor; lia]|].
  intros (k & _ & F). destruct k; inversion F as [|? ? ? ? [H _]]; subst. lia.
Qed.

(** B commits two requests and forwards them swapped (a pool that does
    not keep per-connection order).  A -> B and B -> C are each exact;
    end to end the first request C takes is A's second. *)
Theorem reorder_breaks :
  Safe eq [0; 1] [0; 1] /\ ~ Relay (fun b => b) [0; 1] [1; 0] /\ Safe eq [1; 0] [1; 0]
  /\ ~ Safe eq [1; 0] [0; 1].
Proof.
  split; [exists 2; split; [cbn; lia|repeat constructor]|].
  split; [intros (k & _ & F); destruct k; inversion F; subst; discriminate|].
  split; [exists 2; split; [cbn; lia|repeat constructor]|].
  intros (k & _ & F). destruct k; inversion F; subst. discriminate.
Qed.

(** ** Readers compose

    A translation [T] of inputs placed in front of a reader: a de-framing
    layer (frames to stream events), a decompression step, a protocol
    downgrade seen from the back end. *)
Definition precompose (R : reader) (I : Type) (le : I -> I -> Prop) (ended : I -> bool)
    (T : I -> r_inp R) : reader :=
  mkReader (r_env R) I (r_out R) (r_obs R) (env_le R) le ended
           (fun e x => r_read R e (T x)) (r_state R) (r_view R).

Theorem precompose_well_behaved R I le ended T :
  WellBehaved R ->
  (forall x, le x x) -> (forall x y z, le x y -> le y z -> le x z) ->
  (forall x x', le x x' -> inp_le R (T x) (T x')) ->
  (forall x, ended x = true -> r_ended R (T x) = true) ->
  WellBehaved (precompose R I le ended T).
Proof.
  intros ((Er & Et & _ & _) & V & S & O & P) Lr Lt M En.
  split; [split; [exact Er|split; [exact Et|split; [exact Lr|exact Lt]]]|].
  split; [exact V|]. split; [|split].
  - intros e e' x x' He Hx D. exact (S _ _ _ _ He (M _ _ Hx) D).
  - intros e e' x He N. exact (O _ _ _ He N).
  - intros e x Ex. exact (P _ _ (En _ Ex)).
Qed.

Theorem agree_precompose R1 R2 I le ended T fe fi rel :
  Agree R1 R2 fe fi rel ->
  Agree (precompose R1 I le ended T) R2 fe (fun x => fi (T x)) rel.
Proof. intros A e x D1 D2. exact (A e (T x) D1 D2). Qed.
