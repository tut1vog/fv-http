(** * P3-F04: auxiliary results for the composition audit

    Small facts that pin down the exact premises of the P3-III-A
    composition theorems ([docs/p3-composition-audit.md]).

    - [sobsLeBy_eq_iff]: inclusion up to equality is trace inclusion.
    - [resp_eq]: the interface condition [Resp] holds by itself when the
      first stage is refined up to equality and the second relation is
      reflexive; [seq_mono_by_eq]: then neither [Resp] nor transitivity is
      needed.  [Resp] matters only when the first stage's refinement
      relaxes the intermediate messages.
    - [sobsle_not_stepsim]: trace inclusion does not give a lockstep
      simulation (branching after an output versus before it): [StepSim]
      is strictly stronger than [SObsLe], so [stepsim_seq] and
      [seq_mono] are two different composition results, the second not a
      corollary of the first.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore IPCompose P3Core P3Compose.
Import ListNotations.

Section Audit.
  Context {In Mid Out : Type}.

  Lemma forall2_eq {A} (l l' : list A) : Forall2 eq l l' <-> l = l'.
  Proof.
    split.
    - induction 1; [reflexivity|subst; reflexivity].
    - intros <-. induction l; constructor; [reflexivity|exact IHl].
  Qed.

  Theorem sobsLeBy_eq_iff {A B} (P Q : @SP A B) : SObsLeBy eq P Q <-> SObsLe P Q.
  Proof.
    split.
    - intros H xs os Ob. destruct (H _ _ Ob) as (os' & O' & F). apply forall2_eq in F. subst. exact O'.
    - intros H xs os Ob. exists os. split; [exact (H _ _ Ob)|apply forall2_eq; reflexivity].
  Qed.

  Theorem resp_eq (R2 : Out -> Out -> Prop) (Q2 : @SP Mid Out) : (forall o, R2 o o) -> Resp eq R2 Q2.
  Proof.
    intros Rf ms ms' os F Ob. apply forall2_eq in F. subst. exists os. split; [exact Ob|].
    clear Ob. induction os; constructor; [apply Rf|exact IHos].
  Qed.

  Theorem seq_mono_by_eq R2 (P1 Q1 : @SP In Mid) (P2 Q2 : @SP Mid Out) :
    SObsLeBy eq P1 Q1 -> SObsLeBy R2 P2 Q2 -> SObsLeBy R2 (seq P1 P2) (seq Q1 Q2).
  Proof.
    intros H1 H2 xs os H. apply seq_sobs in H. destruct H as (ms & O1 & O2).
    destruct (H1 _ _ O1) as (ms' & O1' & F). apply forall2_eq in F. subst ms'.
    destruct (H2 _ _ O2) as (os' & O2' & F2). exists os'. split; [apply seq_sobs; exists ms; split; assumption|exact F2].
  Qed.
End Audit.

(** Output [0], then branch to [1] or [2]; versus branch first. *)
Inductive lstep : nat -> unit -> nat -> nat -> Prop :=
| L0 : lstep 0 tt 0 1
| L1a : lstep 1 tt 1 2
| L1b : lstep 1 tt 2 2.

Inductive estep : nat -> unit -> nat -> nat -> Prop :=
| E0a : estep 0 tt 0 1
| E0b : estep 0 tt 0 3
| E1 : estep 1 tt 1 2
| E3 : estep 3 tt 2 2.

Definition late3 : @SP unit nat := mkSP nat (fun s => s = 0) lstep.
Definition early3 : @SP unit nat := mkSP nat (fun s => s = 0) estep.

Lemma srun_len {A B} (P : @SP A B) s xs os : SRun P s xs os -> length xs = length os.
Proof. induction 1; [reflexivity|cbn; f_equal; assumption]. Qed.

Lemma late_runs xs os : SObs late3 xs os ->
  os = [] \/ os = [0] \/ os = [0; 1] \/ os = [0; 2].
Proof.
  intros (s & I & R). cbn in I. subst s.
  inversion R as [|s x o s' xs1 os1 St R1]; subst; [left; reflexivity|].
  inversion St; subst. inversion R1 as [|s x o s' xs2 os2 St2 R2]; subst; [right; left; reflexivity|].
  inversion St2; subst; inversion R2 as [|s x o s' xs3 os3 St3 _]; subst;
    try (right; right; left; reflexivity); try (right; right; right; reflexivity); inversion St3.
Qed.

Theorem sobsle_not_stepsim :
  SObsLe late3 early3 /\ forall Rel, ~ StepSim late3 early3 Rel.
Proof.
  split.
  - intros xs os O. pose proof (late_runs xs os O) as Hs.
    assert (Lx : length xs = length os) by (destruct O as (s & _ & R); exact (srun_len _ _ _ _ R)).
    exists 0. split; [reflexivity|].
    destruct xs as [|[] [|[] [|[] xs]]]; destruct Hs as [->|[->|[->| ->]]]; cbn in Lx; try discriminate Lx; try constructor.
    + exact (SCons early3 0 tt 0 1 [] [] E0a (SNil _ _)).
    + exact (SCons early3 0 tt 0 1 _ _ E0a (SCons early3 1 tt 1 2 [] [] E1 (SNil _ _))).
    + exact (SCons early3 0 tt 0 3 _ _ E0b (SCons early3 3 tt 2 2 [] [] E3 (SNil _ _))).
  - intros Rel (Hi & Hs). destruct (Hi 0 eq_refl) as (t & It & R0). cbn in It. subst t.
    destruct (Hs _ _ _ _ _ R0 L0) as (t1 & St & R1). inversion St; subst.
    + destruct (Hs _ _ _ _ _ R1 L1b) as (t2 & St2 & _). inversion St2.
    + destruct (Hs _ _ _ _ _ R1 L1a) as (t2 & St2 & _). inversion St2.
Qed.

Definition P3AuditBaseline : Prop :=
  (forall (A B : Type) (P Q : @SP A B), SObsLeBy eq P Q <-> SObsLe P Q) /\
  (forall (Mid Out : Type) (R2 : Out -> Out -> Prop) (Q2 : @SP Mid Out), (forall o, R2 o o) -> Resp eq R2 Q2) /\
  (forall (In Mid Out : Type) R2 (P1 Q1 : @SP In Mid) (P2 Q2 : @SP Mid Out),
     SObsLeBy eq P1 Q1 -> SObsLeBy R2 P2 Q2 -> SObsLeBy R2 (seq P1 P2) (seq Q1 Q2)) /\
  (SObsLe late3 early3 /\ forall Rel, ~ StepSim late3 early3 Rel).

Theorem p3_audit_baseline : P3AuditBaseline.
Proof.
  split; [intros; apply sobsLeBy_eq_iff|]. split; [intros; apply resp_eq; assumption|].
  split; [intros; apply seq_mono_by_eq; assumption|exact sobsle_not_stepsim].
Qed.
