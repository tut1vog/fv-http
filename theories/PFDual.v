(* PF04: logical duality of Safe and Violation, constructive vs classical.

   Safe M P      := ∀ t, Allows M t → P t
   Violation M P := ∃ t, Allows M t ∧ ¬ P t

   What each implication needs (every row is a theorem below; no axiom
   is used, a principle appears as an explicit hypothesis):

   | implication               | needs                                         |
   |---------------------------+-----------------------------------------------|
   | Safe → ¬Violation         | nothing (constructive)                        |
   | Violation → ¬Safe         | nothing (constructive)                        |
   | ¬Violation → Safe         | P stable on allowed traces (per instance);    |
   |                           | for all M,P: exactly DNE                      |
   | ¬Safe → Violation         | finite trace list + P decidable on it          |
   |                           | (per instance); for nat-indexed decidable P:  |
   |                           | exactly MP; for all M,P: exactly DNE          |
   | Safe ∨ Violation          | finite list + decidable P (per instance);     |
   |                           | nat-indexed decidable P: exactly LPO;         |
   |                           | for all M,P: exactly LEM                      |
   | ¬Safe ∨ ¬Violation        | for all M,P: exactly WLEM                     |

   "exactly X" means: the statement quantified over all systems and
   properties (of the given class) is provably equivalent to X. *)

From Stdlib Require Import List.
Import ListNotations.
From FvHttp Require Import PFTrace PFLogic.

(* ------------------------------------------------------------------ *)
(* a) Constructive directions.                                          *)

(* PF04a: Safe excludes Violation (re-export of PF03). *)
Theorem dual_safe_not_violation : forall M P, Safe M P -> ~ Violation M P.
Proof. exact safe_not_violation. Qed.

(* PF04a: Violation excludes Safe (re-export of PF03). *)
Theorem dual_violation_not_safe : forall M P, Violation M P -> ~ Safe M P.
Proof. exact violation_not_safe. Qed.

(* PF04a: ¬Violation gives ¬¬P on every allowed trace. *)
Theorem dual_not_violation_nn : forall M P,
  ~ Violation M P -> forall t, Allows M t -> ~ ~ P t.
Proof. exact not_violation_nn. Qed.

(* PF04a: ¬Violation is equivalent to "Safe for ¬¬P" (constructive). *)
Theorem not_violation_iff_safe_nn : forall M P,
  ~ Violation M P <-> Safe M (fun t => ~ ~ P t).
Proof.
  intros M P; split.
  - intros H t Ha; exact (not_violation_nn M P H t Ha).
  - intros Hs [t [Ha Hn]]; exact (Hs t Ha Hn).
Qed.

(* ------------------------------------------------------------------ *)
(* b) Per-instance condition: stability of P.                           *)

(* PF04b: if P is stable on allowed traces, ¬Violation → Safe. *)
Theorem stable_not_violation_safe : forall M P,
  (forall t, Allows M t -> Stable (P t)) -> ~ Violation M P -> Safe M P.
Proof.
  intros M P Hst Hv t Ha; apply (Hst t Ha), (not_violation_nn M P Hv t Ha).
Qed.

(* PF04b: under stability, Safe ↔ ¬Violation. *)
Theorem stable_safe_iff : forall M P,
  (forall t, Allows M t -> Stable (P t)) -> (Safe M P <-> ~ Violation M P).
Proof.
  intros M P Hst; split;
    [apply safe_not_violation | apply stable_not_violation_safe; exact Hst].
Qed.

(* PF04b: decidable P (on allowed traces) is a special case. *)
Theorem dec_not_violation_safe : forall M P,
  (forall t, Allows M t -> Dec (P t)) -> ~ Violation M P -> Safe M P.
Proof.
  intros M P Hd; apply stable_not_violation_safe.
  intros t Ha; apply dec_stable, Hd, Ha.
Qed.

(* PF04b: Safe is itself stable once P is stable on allowed traces. *)
Theorem stable_safe_stable : forall M P,
  (forall t, Allows M t -> Stable (P t)) -> Stable (Safe M P).
Proof.
  intros M P Hst Hnn; apply stable_not_violation_safe; [exact Hst|].
  intro Hv; apply Hnn; intro Hs; exact (safe_not_violation M P Hs Hv).
Qed.

(* PF04b: per instance, decidability of the verdict gives both dualities. *)
Theorem dichotomy_dualities : forall M P,
  Safe M P \/ Violation M P ->
  (~ Safe M P -> Violation M P) /\ (~ Violation M P -> Safe M P).
Proof.
  intros M P [Hs|Hv]; split; intro H.
  - contradiction (H Hs).
  - exact Hs.
  - exact Hv.
  - contradiction (H Hv).
Qed.

(* ------------------------------------------------------------------ *)
(* c) Finite trace sets with decidable P: constructive dichotomy.       *)

(* A system given by an explicit finite list of traces. *)
Definition list_sys (T : Type) (l : list T) : Sys :=
  {| Tr := T; Allows := fun t => In t l |}.

(* PF04c: on a finite list with P decidable on its members, Safe ∨ Violation. *)
Lemma list_dichotomy : forall (T : Type) (P : T -> Prop) (l : list T),
  (forall t, In t l -> Dec (P t)) ->
  (forall t, In t l -> P t) \/ (exists t, In t l /\ ~ P t).
Proof.
  intros T P l; induction l as [|a l IH]; intro Hd.
  - left; intros t [].
  - destruct (Hd a (or_introl eq_refl)) as [Ha|Ha].
    + destruct IH as [H|[t [Hi Hn]]].
      * intros t Hi; apply Hd; right; exact Hi.
      * left; intros t [<-|Hi]; [exact Ha | exact (H t Hi)].
      * right; exists t; split; [right; exact Hi | exact Hn].
    + right; exists a; split; [left; reflexivity | exact Ha].
Qed.

(* PF04c: finite + decidable ⇒ Safe ∨ Violation, constructively. *)
Theorem finite_dec_dichotomy : forall (T : Type) (l : list T) (P : T -> Prop),
  (forall t, In t l -> Dec (P t)) ->
  Safe (list_sys T l) P \/ Violation (list_sys T l) P.
Proof. intros T l P Hd; exact (list_dichotomy T P l Hd). Qed.

(* PF04c: finite + decidable ⇒ ¬Safe → Violation. *)
Theorem finite_dec_not_safe_violation : forall (T : Type) (l : list T) (P : T -> Prop),
  (forall t, In t l -> Dec (P t)) ->
  ~ Safe (list_sys T l) P -> Violation (list_sys T l) P.
Proof.
  intros T l P Hd; apply (dichotomy_dualities (list_sys T l) P), finite_dec_dichotomy, Hd.
Qed.

(* PF04c: finite + decidable ⇒ Safe ↔ ¬Violation and ¬Safe ↔ Violation. *)
Theorem finite_dec_dual : forall (T : Type) (l : list T) (P : T -> Prop),
  (forall t, In t l -> Dec (P t)) ->
  (Safe (list_sys T l) P <-> ~ Violation (list_sys T l) P) /\
  (~ Safe (list_sys T l) P <-> Violation (list_sys T l) P).
Proof.
  intros T l P Hd.
  destruct (dichotomy_dualities _ _ (finite_dec_dichotomy T l P Hd)) as [H1 H2].
  split; split.
  - apply safe_not_violation.
  - exact H2.
  - exact H1.
  - apply violation_not_safe.
Qed.

(* ------------------------------------------------------------------ *)
(* d) Global calibration: the quantified dualities are exactly          *)
(*    DNE, LEM, WLEM, MP, LPO.                                          *)

(* One-trace system, P constantly Q: Safe ≈ Q, Violation ≈ ¬Q. *)
Definition unit_sys : Sys := {| Tr := unit; Allows := fun _ => True |}.

(* PF04d: (∀ M P, ¬Violation → Safe) ↔ DNE. *)
Theorem calib_not_violation_safe_dne :
  (forall M P, ~ Violation M P -> Safe M P) <-> DNE.
Proof.
  split.
  - intros H Q Hnn.
    refine (H unit_sys (fun _ => Q) _ tt I).
    intros [t [_ Hn]]; exact (Hnn Hn).
  - intros D M P Hv t Ha; apply D, (not_violation_nn M P Hv t Ha).
Qed.

(* System whose traces are the proofs of Q. *)
Definition prop_sys (Q : Prop) : Sys := {| Tr := Q; Allows := fun _ => True |}.

(* PF04d: (∀ M P, ¬Safe → Violation) ↔ DNE. *)
Theorem calib_not_safe_violation_dne :
  (forall M P, ~ Safe M P -> Violation M P) <-> DNE.
Proof.
  split.
  - intros H Q Hnn.
    destruct (H (prop_sys Q) (fun _ => False)) as [q _].
    + intro Hs; apply Hnn; intro q; exact (Hs q I).
    + exact q.
  - intros D M P Hns; apply D; intro Hnv; apply Hns.
    apply (calib_not_violation_safe_dne); [exact D | exact Hnv].
Qed.

(* PF04d: (∀ M P, Safe ∨ Violation) ↔ LEM. *)
Theorem calib_dichotomy_lem :
  (forall M P, Safe M P \/ Violation M P) <-> LEM.
Proof.
  split.
  - intros H Q; destruct (H unit_sys (fun _ => Q)) as [Hs|[t [_ Hn]]].
    + left; exact (Hs tt I).
    + right; exact Hn.
  - intros XM M P; destruct (XM (Violation M P)) as [Hv|Hv]; [right; exact Hv | left].
    apply (calib_not_violation_safe_dne); [apply lem_dne, XM | exact Hv].
Qed.

(* PF04d: (∀ M P, ¬Safe ∨ ¬Violation) ↔ WLEM. *)
Theorem calib_weak_dichotomy_wlem :
  (forall M P, ~ Safe M P \/ ~ Violation M P) <-> WLEM.
Proof.
  split.
  - intros H Q; destruct (H unit_sys (fun _ => Q)) as [Hs|Hv].
    + left; intro q; apply Hs; intros t _; exact q.
    + right; intro Hn; apply Hv; exists tt; split; [exact I | exact Hn].
  - intros W M P; destruct (W (Violation M P)) as [Hv|Hv]; [right; exact Hv | left].
    intro Hs; exact (Hv (safe_not_violation M P Hs)).
Qed.

(* Nat-indexed, decidable class: every n is a trace, P n := f n = false. *)
Definition bool_sys : Sys := {| Tr := nat; Allows := fun _ => True |}.
Definition bool_prop (f : nat -> bool) : Prop_on bool_sys := fun n => f n = false.

Lemma bool_safe_iff : forall f,
  Safe bool_sys (bool_prop f) <-> forall n, f n = false.
Proof. intro f; split; [intros H n; exact (H n I) | intros H n _; exact (H n)]. Qed.

Lemma bool_violation_iff : forall f,
  Violation bool_sys (bool_prop f) <-> exists n, f n = true.
Proof.
  intro f; split.
  - intros [n [_ Hn]]; exists n; unfold bool_prop in Hn; destruct (f n); [reflexivity | contradiction (Hn eq_refl)].
  - intros [n Hn]; exists n; split; [exact I|]; unfold bool_prop; rewrite Hn; discriminate.
Qed.

(* PF04d: on the nat-indexed decidable class, (¬Safe → Violation) ↔ MP. *)
Theorem calib_not_safe_violation_mp :
  (forall f, ~ Safe bool_sys (bool_prop f) -> Violation bool_sys (bool_prop f)) <-> MP.
Proof.
  split.
  - intros H f Hn; apply bool_violation_iff, H; intro Hs; apply Hn, bool_safe_iff, Hs.
  - intros Hm f Hns; apply bool_violation_iff, Hm; intro Hs; apply Hns, bool_safe_iff, Hs.
Qed.

(* PF04d: on the nat-indexed decidable class, (Safe ∨ Violation) ↔ LPO. *)
Theorem calib_dichotomy_lpo :
  (forall f, Safe bool_sys (bool_prop f) \/ Violation bool_sys (bool_prop f)) <-> LPO.
Proof.
  split.
  - intros H f; destruct (H f) as [Hs|Hv];
      [left; apply bool_safe_iff, Hs | right; apply bool_violation_iff, Hv].
  - intros L f; destruct (L f) as [Hs|Hv];
      [left; apply bool_safe_iff, Hs | right; apply bool_violation_iff, Hv].
Qed.

(* PF04d: on the same class ¬Violation → Safe needs nothing (P decidable). *)
Theorem bool_not_violation_safe : forall f,
  ~ Violation bool_sys (bool_prop f) -> Safe bool_sys (bool_prop f).
Proof.
  intro f; apply dec_not_violation_safe; intros n _; unfold bool_prop.
  destruct (f n); [right; discriminate | left; reflexivity].
Qed.

(* ------------------------------------------------------------------ *)
(* e) Under LEM both equivalences hold for every M and P.               *)

(* PF04e: LEM ⇒ Safe ↔ ¬Violation. *)
Theorem lem_safe_iff_not_violation : forall (XM : LEM) M P,
  Safe M P <-> ~ Violation M P.
Proof.
  intros XM M P; split; [apply safe_not_violation|].
  apply calib_not_violation_safe_dne, lem_dne, XM.
Qed.

(* PF04e: LEM ⇒ ¬Safe ↔ Violation. *)
Theorem lem_not_safe_iff_violation : forall (XM : LEM) M P,
  ~ Safe M P <-> Violation M P.
Proof.
  intros XM M P; split; [|apply violation_not_safe].
  apply calib_not_safe_violation_dne, lem_dne, XM.
Qed.

(* PF04e: DNE ⇒ both equivalences (the weaker-looking but equivalent hypothesis). *)
Theorem dne_dualities : forall (D : DNE) M P,
  (Safe M P <-> ~ Violation M P) /\ (~ Safe M P <-> Violation M P).
Proof.
  intros D M P; split; split.
  - apply safe_not_violation.
  - apply calib_not_violation_safe_dne, D.
  - apply calib_not_safe_violation_dne, D.
  - apply violation_not_safe.
Qed.
