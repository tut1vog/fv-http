(** * P3-F06: state projection, state independence and strict ownership

    [P3System.SDecomp] decomposes the behaviour of a system [I] through
    two state projections [d1], [d2]: initial states and every step
    factor through them.  It does not say that the two projections carry
    disjoint information, nor that together they determine the system
    state.  This file separates three notions, without strengthening
    [SDecomp] (so [P3System.system_refines] keeps its scope):

    - behaviour decomposition: [SDecomp] itself;
    - state independence [Indep]: the joint image of the projections is a
      rectangle (any first-component state goes with any second-component
      state that occurs), so neither projection constrains the other;
    - joint injectivity [JointInj]: the two projections together determine
      the system state (no state of [I] outside the two components);
    - strict ownership [StrictOwn]: both, i.e. the system state is, up to
      a bijection, a product of a set of first-component states and a set
      of second-component states ([strictown_product]).

    Results:
    - [seq_strictown]: the decomposition of a composite into its parts is
      strict ownership;
    - [sys_indep_not_jointinj]: [P3System.sys_dec] (the P359 instance) is
      independent but not jointly injective (its step counter is owned by
      neither component);
    - [diag_dec], [diag_jointinj_not_indep]: a decomposition whose projections are
      the same state (both components read one copy) is jointly injective
      but not independent;
    - [diag_refines]: [system_refines] applies to it all the same, so the
      system theorem needs neither property;
    - [p3_own_baseline].

    Finite abstract models only.  No axiom. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import INVCore IPCompose P3Core P3Compose P3System.
Import ListNotations.

Section Own.
  Context {In Mid Out : Type}.
  Context {I : @SP In Out} {I1 : @SP In Mid} {I2 : @SP Mid Out}.

  Definition Indep (D : SDecomp I I1 I2) : Prop :=
    forall s s', exists s'', d1 D s'' = d1 D s /\ d2 D s'' = d2 D s'.

  Definition JointInj (D : SDecomp I I1 I2) : Prop :=
    forall s s', d1 D s = d1 D s' -> d2 D s = d2 D s' -> s = s'.

  Definition StrictOwn (D : SDecomp I I1 I2) : Prop := Indep D /\ JointInj D.

  (** Under strict ownership the system state is the product of the two
      images: every pair of occurring component states is the image of
      exactly one system state. *)
  Theorem strictown_product (D : SDecomp I I1 I2) : StrictOwn D ->
    forall s s', exists s'', d1 D s'' = d1 D s /\ d2 D s'' = d2 D s' /\
      forall t, d1 D t = d1 D s -> d2 D t = d2 D s' -> t = s''.
  Proof.
    intros (Ind & Inj) s s'. destruct (Ind s s') as (s'' & E1 & E2). exists s''.
    split; [exact E1|split; [exact E2|]]. intros t T1 T2. apply Inj; congruence.
  Qed.
End Own.

Theorem seq_strictown {In Mid Out} (I1 : @SP In Mid) (I2 : @SP Mid Out) : StrictOwn (seq_decomp I1 I2).
Proof.
  split.
  - intros (a, b) (c, e). exists (a, e). split; reflexivity.
  - intros (a, b) (c, e). cbn. intros -> ->. reflexivity.
Qed.

Theorem sys_indep_not_jointinj : Indep sys_dec /\ ~ JointInj sys_dec.
Proof.
  split.
  - intros ((b, a), k) ((b', a'), k'). exists ((b, a'), 0). split; reflexivity.
  - intros H. assert (E : ((false, 0), 0) = ((false, 0), 1)) by (apply H; reflexivity). discriminate E.
Qed.

(** Both components read one copy of the state: a toggle that outputs
    its state, split into a part that forwards the state and a part that
    copies the message. *)
Definition tog : @SP unit bool := mkSP bool (fun b => b = false) (fun b _ o b' => o = b /\ b' = negb b).
Definition tog1 : @SP unit bool := mkSP bool (fun b => b = false) (fun b _ m b' => m = b /\ b' = negb b).
Definition tog2 : @SP bool bool := mkSP bool (fun c => c = false) (fun c m o c' => o = m /\ c' = negb c).

Definition diag_dec : SDecomp tog tog1 tog2.
Proof.
  refine (mkDec tog tog1 tog2 (fun b => b) (fun b => b) _ _).
  - intros s E. split; exact E.
  - intros s x o s' (E & E'). exists o. split; split; [exact E|exact E'|reflexivity|exact E'].
Defined.

Theorem diag_jointinj_not_indep : JointInj diag_dec /\ ~ Indep diag_dec.
Proof.
  split.
  - intros s s' E _. exact E.
  - intros H. destruct (H false true) as (s & E1 & E2). cbn in E1, E2. congruence.
Qed.

(** [system_refines] needs neither independence nor joint injectivity. *)
Theorem diag_refines : Refines KTrace tog (seq tog1 tog2).
Proof. exact (system_refines KTrace KTrace tog tog1 tog2 tog1 tog2 (fun _ _ O => O) (fun _ _ O => O) diag_dec I). Qed.

Definition P3OwnBaseline : Prop :=
  (forall (In Mid Out : Type) (I1 : @SP In Mid) (I2 : @SP Mid Out), StrictOwn (seq_decomp I1 I2)) /\
  (Indep sys_dec /\ ~ JointInj sys_dec) /\
  (JointInj diag_dec /\ ~ Indep diag_dec) /\
  Refines KTrace tog (seq tog1 tog2) /\
  Refines KStep sysI (seq spec1 spec2).

Theorem p3_own_baseline : P3OwnBaseline.
Proof.
  split; [intros; apply seq_strictown|]. split; [exact sys_indep_not_jointinj|].
  split; [exact diag_jointinj_not_indep|]. split; [exact diag_refines|].
  destruct sys_inst as (_ & _ & _ & H & _). exact H.
Qed.
