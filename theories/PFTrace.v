(* PF01–PF03: abstract systems, trace semantics, Safety and Violation.

   Proof and Falsification (PF), phase 1.  Nothing here mentions HTTP or
   any implementation: the objects are a set of traces and a property of
   single traces.  No axiom is used; the classical steps of PF04 are taken
   as explicit hypotheses there, never imported.

   Levels (PF05 makes them precise):
   - mathematical objects (this file): [Sys], [Safe], [Violation] are
     Rocq propositions, i.e. statements of the metalogic;
   - an object language with its own provability is in PFProof.v;
   - a run of Rocq on a file is not modelled; only its outcome, a closed
     proof term, is cited (scripts/check-pf.sh). *)

From Stdlib Require Import List.
Import ListNotations.

(* ------------------------------------------------------------------ *)
(* PF01. Abstract system: a type of traces and the traces it allows.   *)

Record Sys := {
  Tr : Type;              (* the observable trace space *)
  Allows : Tr -> Prop     (* t ∈ Traces(M) *)
}.

(* A trace property P : Tr M -> Prop is the meaning of "good". *)
Definition Prop_on (M : Sys) := Tr M -> Prop.

(* Transition-system presentation: finite executions from an initial
   state.  It is one way to produce a [Sys]; every theorem stated over
   [Sys] applies to it. *)
Record LTS := {
  St : Type;
  Lbl : Type;
  Init : St -> Prop;
  Step : St -> Lbl -> St -> Prop
}.

(* exec L s ls s' : from s, the labels ls lead to s'. *)
Inductive exec (L : LTS) : St L -> list (Lbl L) -> St L -> Prop :=
| exec_nil : forall s, exec L s [] s
| exec_cons : forall s a s1 ls s',
    Step L s a s1 -> exec L s1 ls s' -> exec L s (a :: ls) s'.

(* Observable traces of an LTS: label sequences of finite executions
   from an initial state. *)
Definition lts_sys (L : LTS) : Sys := {|
  Tr := list (Lbl L);
  Allows := fun t => exists s0 s, Init L s0 /\ exec L s0 t s
|}.

(* Traces of an LTS are prefix closed. *)
Lemma exec_app_inv : forall L s l1 l2 s',
  exec L s (l1 ++ l2) s' -> exists m, exec L s l1 m /\ exec L m l2 s'.
Proof.
  intros L s l1; revert s; induction l1 as [|a l1 IH]; intros s l2 s' H.
  - exists s; split; [constructor | exact H].
  - simpl in H; inversion H as [|s0 a0 s1 ls s'0 Hs Hr]; subst.
    destruct (IH _ _ _ Hr) as [m [H1 H2]].
    exists m; split; [econstructor; eauto | exact H2].
Qed.

Theorem lts_prefix_closed : forall L t u,
  Allows (lts_sys L) (t ++ u) -> Allows (lts_sys L) t.
Proof.
  intros L t u [s0 [s [Hi He]]].
  destruct (exec_app_inv _ _ _ _ _ He) as [m [Hm _]].
  exists s0, m; auto.
Qed.

(* ------------------------------------------------------------------ *)
(* PF02. Safety and Violation, from one property P.                     *)

(* Safe(M) := ∀ t ∈ Traces(M), P t *)
Definition Safe (M : Sys) (P : Prop_on M) : Prop :=
  forall t, Allows M t -> P t.

(* Violation(M) := ∃ t ∈ Traces(M), ¬ P t — with the witness trace. *)
Definition Violation (M : Sys) (P : Prop_on M) : Prop :=
  exists t, Allows M t /\ ~ P t.

(* A violation together with the trace that shows it, as data. *)
Definition Witness (M : Sys) (P : Prop_on M) : Type :=
  { t : Tr M | Allows M t /\ ~ P t }.

Lemma witness_violation : forall M P, Witness M P -> Violation M P.
Proof. intros M P [t H]; exists t; exact H. Qed.

(* ------------------------------------------------------------------ *)
(* PF03. Safety and Violation exclude each other (constructive).        *)

Theorem safe_not_violation : forall M P, Safe M P -> ~ Violation M P.
Proof. intros M P Hs [t [Ha Hn]]; exact (Hn (Hs t Ha)). Qed.

Theorem violation_not_safe : forall M P, Violation M P -> ~ Safe M P.
Proof. intros M P Hv Hs; exact (safe_not_violation M P Hs Hv). Qed.

Theorem safe_violation_exclusive : forall M P, ~ (Safe M P /\ Violation M P).
Proof. intros M P [Hs Hv]; exact (safe_not_violation M P Hs Hv). Qed.

(* The sharper fact, constructive: ~Violation ⇒ every allowed trace is
   ¬¬P.  Turning ¬¬P into P is the step PF04 studies. *)
Theorem not_violation_nn : forall M P,
  ~ Violation M P -> forall t, Allows M t -> ~ ~ P t.
Proof. intros M P Hv t Ha Hn; apply Hv; exists t; auto. Qed.

(* Safe and Violation are each preserved in the expected direction by
   inclusion of trace sets (used by PF09 and the phase-2 transfer work). *)
Definition Included (M : Sys) (A B : Tr M -> Prop) := forall t, A t -> B t.

Definition restrict (M : Sys) (A : Tr M -> Prop) : Sys :=
  {| Tr := Tr M; Allows := A |}.

Theorem safe_antitone : forall M (A B : Tr M -> Prop) (P : Prop_on M),
  Included M A B -> Safe (restrict M B) P -> Safe (restrict M A) P.
Proof. intros M A B P Hi Hs t Ha; apply Hs, Hi, Ha. Qed.

Theorem violation_monotone : forall M (A B : Tr M -> Prop) (P : Prop_on M),
  Included M A B -> Violation (restrict M A) P -> Violation (restrict M B) P.
Proof. intros M A B P Hi [t [Ha Hn]]; exists t; split; [apply Hi, Ha | exact Hn]. Qed.

(* ------------------------------------------------------------------ *)
(* Instances: both outcomes occur, so neither definition is vacuous.    *)

Definition nat_sys (A : nat -> Prop) : Sys := {| Tr := nat; Allows := A |}.

Example safe_inhabited :
  Safe (nat_sys (fun n => n = 0)) (fun n => n < 1).
Proof. intros t Ht; simpl in Ht; subst; auto. Qed.

Example violation_inhabited :
  Violation (nat_sys (fun n => n <= 1)) (fun n => n < 1).
Proof. exists 1; simpl; split; [auto | intro H; inversion H; inversion H1]. Qed.
