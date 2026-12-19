(* PF31–PF40 (PF-IV): semantic transfer of safety guarantees.

   PF-I to PF-III studied what a proof inside a model establishes, and
   when that is consistent and non-vacuous.  This file asks the external
   question: when does a guarantee proved about a model M apply to the
   system R that M describes?

   Two semantic spaces are kept apart throughout:
   - R : Sys, the concrete semantics, traces of type [Tr R];
   - M : Sys, the abstract model, traces of type [Tr M];
   - alpha : Tr R -> Tr M, the observation (abstraction) map;
   - P_R : Prop_on R and P_M : Prop_on M, two properties.
   The trace types are never assumed equal, and P_R is never assumed to
   be P_M composed with alpha, except where a theorem says so.

   A. PF31: concrete and abstract semantics, bundled as [Abs].
   B. PF32: observation equivalence and observable properties.
   C. PF33: behavioural coverage (over- and under-approximation).
   D. PF34: property preservation and its reflection.
   E. PF35: the safety transfer theorem; necessity of each premise;
      violation transfer; the level of negative verdicts.
   F. PF36: transfer of guarantees under assumptions.
   G. PF37: transfer of PF-II conditional guarantees between frames.
   H. PF38: non-vacuity of transferred guarantees.
   I. PF39: composition of abstraction layers.
   J. PF40: the transfer boundary, collected.

   Everything is constructive; no classical principle is needed. *)

From Stdlib Require Import List Bool Arith.
Import ListNotations.
From FvHttp Require Import PFTrace PFLogic PFOblig PFRoute PFCons.

(* Split conjunctions and iffs only. *)
Ltac splits := repeat match goal with
  | |- _ /\ _ => split
  | |- _ <-> _ => split
  end.

(* ------------------------------------------------------------------ *)
(* A. PF31: two independent semantic spaces.                            *)

(* A system from any trace type and any trace set. *)
Definition sys_of (T : Type) (A : T -> Prop) : Sys := {| Tr := T; Allows := A |}.

(* An abstraction: a concrete system, an abstract system, and a map
   from concrete traces to abstract observations.  Nothing relates the
   two trace types except alpha. *)
Record Abs := {
  conc : Sys;
  abs : Sys;
  alpha : Tr conc -> Tr abs
}.

(* ------------------------------------------------------------------ *)
(* B. PF32: observation map and observation equivalence.                *)

Section Obs.
Context {R M : Sys} (alpha : Tr R -> Tr M).

(* Two concrete traces are observationally equivalent when the model
   cannot tell them apart. *)
Definition ObsEq (t1 t2 : Tr R) : Prop := alpha t1 = alpha t2.

(* A concrete property is observable when it does not separate
   observationally equivalent traces. *)
Definition Observable (P : Prop_on R) : Prop :=
  forall t1 t2, ObsEq t1 t2 -> P t1 -> P t2.

(* The pull-back of an abstract property along alpha. *)
Definition pullP (PM : Prop_on M) : Prop_on R := fun t => PM (alpha t).

End Obs.

(* PF32: observation equivalence is an equivalence relation. *)
Lemma obseq_equiv : forall R M (alpha : Tr R -> Tr M),
  (forall t, ObsEq alpha t t) /\
  (forall t1 t2, ObsEq alpha t1 t2 -> ObsEq alpha t2 t1) /\
  (forall t1 t2 t3, ObsEq alpha t1 t2 -> ObsEq alpha t2 t3 -> ObsEq alpha t1 t3).
Proof.
  unfold ObsEq; intros R M alpha; splits.
  - intro t; reflexivity.
  - intros t1 t2 H; symmetry; exact H.
  - intros t1 t2 t3 H1 H2; rewrite H1; exact H2.
Qed.

(* PF32: a pulled-back abstract property is observable. *)
Theorem pullP_observable : forall R M (alpha : Tr R -> Tr M) (PM : Prop_on M),
  Observable alpha (pullP alpha PM).
Proof. unfold Observable, ObsEq, pullP; intros R M alpha PM t1 t2 H HP; rewrite <- H; exact HP. Qed.

(* PF32: conversely, every observable property is a pull-back
   (constructive: the abstract property is the image). *)
Theorem observable_factors : forall R M (alpha : Tr R -> Tr M) (P : Prop_on R),
  Observable alpha P ->
  exists PM : Prop_on M, forall t, P t <-> pullP alpha PM t.
Proof.
  intros R M alpha P Ho.
  exists (fun u => exists t, alpha t = u /\ P t); intro t; split.
  - intro H; exists t; split; [reflexivity | exact H].
  - intros [t' [He Hp]]; exact (Ho t' t He Hp).
Qed.

(* PF32: a property that separates two observationally equivalent traces
   is not observable, hence no abstract property expresses it. *)
Theorem not_observable_no_factor : forall R M (alpha : Tr R -> Tr M) (P : Prop_on R) t1 t2,
  ObsEq alpha t1 t2 -> P t1 -> ~ P t2 ->
  ~ Observable alpha P /\ ~ exists PM : Prop_on M, forall t, P t <-> pullP alpha PM t.
Proof.
  intros R M alpha P t1 t2 He H1 H2; split.
  - intro Ho; exact (H2 (Ho t1 t2 He H1)).
  - intros [PM HPM]; apply H2, HPM; unfold pullP; rewrite <- He; apply HPM, H1.
Qed.

(* Relational abstraction: a concrete trace may correspond to several
   abstract traces, or none. *)
Section RelAbs.
Context {R M : Sys} (rel : Tr R -> Tr M -> Prop).

Definition CoversRel : Prop :=
  forall t, Allows R t -> exists u, rel t u /\ Allows M u.

Definition PreservesRel (PR : Prop_on R) (PM : Prop_on M) : Prop :=
  forall t u, Allows R t -> rel t u -> Allows M u -> PM u -> PR t.

End RelAbs.

(* The graph of a function. *)
Definition graph {R M : Sys} (alpha : Tr R -> Tr M) : Tr R -> Tr M -> Prop :=
  fun t u => alpha t = u.

(* PF32: relational safety transfer. *)
Theorem safe_transfer_rel : forall R M (rel : Tr R -> Tr M -> Prop) PR PM,
  CoversRel rel -> PreservesRel rel PR PM -> Safe M PM -> Safe R PR.
Proof.
  intros R M rel PR PM Hc Hp Hs t Ht.
  destruct (Hc t Ht) as [u [Hr Hu]]; exact (Hp t u Ht Hr Hu (Hs u Hu)).
Qed.

(* ------------------------------------------------------------------ *)
(* C. PF33: behavioural coverage.                                       *)

Section Cover.
Context {R M : Sys} (alpha : Tr R -> Tr M).

(* Over-approximation: every concrete behaviour is a model behaviour. *)
Definition Covers : Prop := forall t, Allows R t -> Allows M (alpha t).

(* Under-approximation: every model behaviour is realised concretely. *)
Definition Reflects : Prop :=
  forall u, Allows M u -> exists t, Allows R t /\ alpha t = u.

(* The same with the realising trace as data. *)
Definition ReflectsT : Type :=
  forall u, Allows M u -> { t : Tr R | Allows R t /\ alpha t = u }.

Definition Exact : Prop := Covers /\ Reflects.

(* ------------------------------------------------------------------ *)
(* D. PF34: property preservation.                                      *)

(* Abstract goodness implies concrete goodness on concrete behaviours. *)
Definition Preserves (PR : Prop_on R) (PM : Prop_on M) : Prop :=
  forall t, Allows R t -> PM (alpha t) -> PR t.

(* Concrete goodness implies abstract goodness: equivalently, an
   abstract violation of an observation is a concrete violation. *)
Definition ReflectsP (PR : Prop_on R) (PM : Prop_on M) : Prop :=
  forall t, Allows R t -> PR t -> PM (alpha t).

End Cover.

(* PF33: the functional and relational notions of coverage agree. *)
Theorem covers_graph : forall R M (alpha : Tr R -> Tr M),
  Covers alpha <-> CoversRel (graph alpha).
Proof.
  unfold Covers, CoversRel, graph; intros R M alpha; split.
  - intros H t Ht; exists (alpha t); auto.
  - intros H t Ht; destruct (H t Ht) as [u [<- Hu]]; exact Hu.
Qed.

(* PF34: the functional and relational notions of preservation agree
   under coverage. *)
Theorem preserves_graph : forall R M (alpha : Tr R -> Tr M) PR PM,
  Covers alpha -> (Preserves alpha PR PM <-> PreservesRel (graph alpha) PR PM).
Proof.
  unfold Preserves, PreservesRel, graph; intros R M alpha PR PM Hc; split.
  - intros H t u Ht <- _ Hp; exact (H t Ht Hp).
  - intros H t Ht Hp; exact (H t (alpha t) Ht eq_refl (Hc t Ht) Hp).
Qed.

(* PF34: a pulled-back property is preserved and reflected. *)
Theorem pullP_preserves : forall R M (alpha : Tr R -> Tr M) PM,
  Preserves alpha (pullP alpha PM) PM /\ ReflectsP alpha (pullP alpha PM) PM.
Proof. intros R M alpha PM; split; intros t _ H; exact H. Qed.

(* PF34: preservation and reflection on all concrete behaviours make the
   concrete property agree with the pull-back there. *)
Theorem preserves_reflects_iff : forall R M (alpha : Tr R -> Tr M) PR PM,
  Preserves alpha PR PM -> ReflectsP alpha PR PM ->
  forall t, Allows R t -> (PR t <-> pullP alpha PM t).
Proof. intros R M alpha PR PM Hp Hr t Ht; split; [apply Hr, Ht | apply Hp, Ht]. Qed.

(* ------------------------------------------------------------------ *)
(* E. PF35: safety transfer.                                            *)

(* PF35 (acceptance 1): coverage and preservation transfer safety. *)
Theorem safe_transfer : forall R M (alpha : Tr R -> Tr M) PR PM,
  Covers alpha -> Preserves alpha PR PM -> Safe M PM -> Safe R PR.
Proof. intros R M alpha PR PM Hc Hp Hs t Ht; exact (Hp t Ht (Hs _ (Hc t Ht))). Qed.

(* PF35: the same for a bundled abstraction. *)
Corollary safe_transfer_abs : forall (A : Abs) (PR : Prop_on (conc A)) (PM : Prop_on (abs A)),
  Covers (alpha A) -> Preserves (alpha A) PR PM -> Safe (abs A) PM -> Safe (conc A) PR.
Proof. intros A PR PM; exact (safe_transfer (conc A) (abs A) (alpha A) PR PM). Qed.

(* PF35: for a pulled-back property only coverage is needed. *)
Corollary safe_transfer_pull : forall R M (alpha : Tr R -> Tr M) PM,
  Covers alpha -> Safe M PM -> Safe R (pullP alpha PM).
Proof. intros R M alpha PM Hc; exact (safe_transfer R M alpha _ PM Hc (proj1 (pullP_preserves R M alpha PM))). Qed.

(* PF35: coverage cannot be dropped: a concrete behaviour outside the
   model escapes the guarantee (traces: nat concrete, bool abstract). *)
Theorem safe_transfer_needs_covers :
  exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
    Preserves alpha PR PM /\ Safe M PM /\ ~ Covers alpha /\ ~ Safe R PR.
Proof.
  exists (sys_of nat (fun _ => True)), (sys_of bool (fun b => b = true)),
         (fun n : nat => Nat.eqb n 0), (fun n : nat => n = 0), (fun b : bool => b = true).
  splits.
  - intros t _ H; apply Nat.eqb_eq, H.
  - intros u Hu; exact Hu.
  - intro H; specialize (H 1 Logic.I); discriminate.
  - intro H; specialize (H 1 Logic.I); discriminate.
Qed.

(* PF35: preservation cannot be dropped: the concrete property is not
   observable (0 and 1 have the same observation), the model is safe,
   the system is not. *)
Theorem safe_transfer_needs_preserves :
  exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
    Covers alpha /\ Safe M PM /\ ~ Preserves alpha PR PM /\
    ~ Observable alpha PR /\ ~ Safe R PR.
Proof.
  exists (sys_of nat (fun _ => True)), (sys_of unit (fun _ => True)),
         (fun _ : nat => tt), (fun n : nat => n = 0), (fun _ : unit => True).
  splits.
  - intros t _; exact Logic.I.
  - intros u _; exact Logic.I.
  - intro H; specialize (H 1 Logic.I Logic.I); discriminate.
  - intro H; specialize (H 0 1 eq_refl eq_refl); discriminate.
  - intro H; specialize (H 1 Logic.I); discriminate.
Qed.

(* PF35: under-approximation and reflection transfer violations, with
   the concrete witness constructed (no DNE). *)
Theorem violation_transfer : forall R M (alpha : Tr R -> Tr M) PR PM,
  Reflects alpha -> ReflectsP alpha PR PM -> Violation M PM -> Violation R PR.
Proof.
  intros R M alpha PR PM Hr Hp [u [Hu Hn]].
  destruct (Hr u Hu) as [t [Ht He]]; exists t; split; [exact Ht |].
  intro HP; apply Hn; rewrite <- He; exact (Hp t Ht HP).
Qed.

(* PF35: the same at the level of witnesses (data). *)
Definition witness_transfer {R M : Sys} (alpha : Tr R -> Tr M) PR PM
  (Hr : ReflectsT alpha) (Hp : ReflectsP alpha PR PM) (w : Witness M PM) : Witness R PR.
Proof.
  destruct w as [u [Hu Hn]]; destruct (Hr u Hu) as [t [Ht He]].
  exists t; split; [exact Ht |].
  intro HP; apply Hn; rewrite <- He; exact (Hp t Ht HP).
Defined.

(* PF35: the transferred witness is a concrete violation. *)
Theorem witness_transfer_violation : forall R M (alpha : Tr R -> Tr M) PR PM
  (Hr : ReflectsT alpha) (Hp : ReflectsP alpha PR PM) (w : Witness M PM),
  Violation R PR.
Proof. intros R M a PR PM Hr Hp w; exact (witness_violation _ _ (witness_transfer a PR PM Hr Hp w)). Qed.

(* PF35: an over-approximation may report a spurious counterexample:
   coverage and preservation hold, the model is violated, the system is
   safe. *)
Theorem spurious_counterexample :
  exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
    Covers alpha /\ Preserves alpha PR PM /\ Violation M PM /\ Safe R PR /\
    ~ Reflects alpha.
Proof.
  exists (sys_of nat (fun n => n = 0)), (sys_of bool (fun _ => True)),
         (fun n : nat => Nat.eqb n 0), (fun n : nat => n = 0), (fun b : bool => b = true).
  splits.
  - intros t _; exact Logic.I.
  - intros t Ht _; exact Ht.
  - exists false; split; [exact Logic.I | discriminate].
  - intros t Ht; exact Ht.
  - intro H; destruct (H false Logic.I) as [t [Ht He]]; simpl in Ht, He.
    subst t; discriminate.
Qed.

(* PF35: concrete safety goes back to the model under reflection. *)
Theorem safe_reflect : forall R M (alpha : Tr R -> Tr M) PR PM,
  Reflects alpha -> ReflectsP alpha PR PM -> Safe R PR -> Safe M PM.
Proof.
  intros R M alpha PR PM Hr Hp Hs u Hu.
  destruct (Hr u Hu) as [t [Ht <-]]; exact (Hp t Ht (Hs t Ht)).
Qed.

(* PF35: a concrete violation is a model violation under coverage and
   preservation (no spurious safety). *)
Theorem violation_reflect : forall R M (alpha : Tr R -> Tr M) PR PM,
  Covers alpha -> Preserves alpha PR PM -> Violation R PR -> Violation M PM.
Proof.
  intros R M alpha PR PM Hc Hp [t [Ht Hn]].
  exists (alpha t); split; [exact (Hc t Ht) | intro H; exact (Hn (Hp t Ht H))].
Qed.

(* PF35: all four directions under exactness, preservation and reflection. *)
Theorem exact_transfer_iff : forall R M (alpha : Tr R -> Tr M) PR PM,
  Exact alpha -> Preserves alpha PR PM -> ReflectsP alpha PR PM ->
  (Safe M PM <-> Safe R PR) /\ (Violation M PM <-> Violation R PR).
Proof.
  intros R M alpha PR PM [Hc Hr] Hp Hq; split; split.
  - apply (safe_transfer _ _ alpha); assumption.
  - apply (safe_reflect _ _ alpha); assumption.
  - apply (violation_transfer _ _ alpha); assumption.
  - apply (violation_reflect _ _ alpha); assumption.
Qed.

(* PF35: the exact case for a pulled-back property. *)
Corollary exact_transfer_pull : forall R M (alpha : Tr R -> Tr M) PM,
  Exact alpha ->
  (Safe M PM <-> Safe R (pullP alpha PM)) /\
  (Violation M PM <-> Violation R (pullP alpha PM)).
Proof.
  intros R M alpha PM He; destruct (pullP_preserves R M alpha PM) as [Hp Hq].
  exact (exact_transfer_iff R M alpha _ PM He Hp Hq).
Qed.

(* PF35: the negative verdict "~Safe M" transfers under reflection. *)
Theorem notsafe_transfer : forall R M (alpha : Tr R -> Tr M) PR PM,
  Reflects alpha -> ReflectsP alpha PR PM -> ~ Safe M PM -> ~ Safe R PR.
Proof. intros R M alpha PR PM Hr Hp Hn Hs; exact (Hn (safe_reflect _ _ alpha PR PM Hr Hp Hs)). Qed.

(* PF35: "~Violation M" transfers under coverage and preservation. *)
Theorem noviolation_transfer : forall R M (alpha : Tr R -> Tr M) PR PM,
  Covers alpha -> Preserves alpha PR PM -> ~ Violation M PM -> ~ Violation R PR.
Proof. intros R M alpha PR PM Hc Hp Hn Hv; exact (Hn (violation_reflect _ _ alpha PR PM Hc Hp Hv)). Qed.

(* PF35: under coverage and preservation alone, "~Safe M" does not
   transfer: the over-approximation is unsafe, the system safe. *)
Theorem notsafe_not_transfer :
  exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
    Covers alpha /\ Preserves alpha PR PM /\ ~ Safe M PM /\ Safe R PR.
Proof.
  destruct spurious_counterexample as (R & M & alpha & PR & PM & Hc & Hp & Hv & Hs & _).
  exists R, M, alpha, PR, PM; splits; try assumption.
  exact (violation_not_safe M PM Hv).
Qed.

(* ------------------------------------------------------------------ *)
(* F. PF36: assumption transfer.                                        *)

(* Safety of the model under an assumption on abstract traces. *)
Definition SafeUnder (M : Sys) (A : Tr M -> Prop) (P : Prop_on M) : Prop :=
  forall u, Allows M u -> A u -> P u.

(* PF36: safety under A is safety of the implication A -> P. *)
Lemma safe_under_iff : forall M A P, SafeUnder M A P <-> Safe M (fun u => A u -> P u).
Proof. intros M A P; split; intros H; exact H. Qed.

(* PF36 (acceptance 2): transfer keeps the assumption, pulled back. *)
Theorem transfer_under : forall R M (alpha : Tr R -> Tr M) A PR PM,
  Covers alpha -> Preserves alpha PR PM -> SafeUnder M A PM ->
  SafeUnder R (pullP alpha A) PR.
Proof. intros R M alpha A PR PM Hc Hp Hs t Ht Ha; exact (Hp t Ht (Hs _ (Hc t Ht) Ha)). Qed.

(* PF36: a concrete assumption that implies the pulled-back one may
   replace it. *)
Theorem transfer_under_conc : forall R M (alpha : Tr R -> Tr M) A AR PR PM,
  (forall t, Allows R t -> AR t -> A (alpha t)) ->
  Covers alpha -> Preserves alpha PR PM -> SafeUnder M A PM -> SafeUnder R AR PR.
Proof.
  intros R M alpha A AR PR PM Ha Hc Hp Hs t Ht Hr.
  exact (transfer_under R M alpha A PR PM Hc Hp Hs t Ht (Ha t Ht Hr)).
Qed.

(* PF36: the assumption cannot be dropped: the model is safe under A,
   coverage and preservation hold, a concrete trace violates A∘alpha and
   the system is unsafe. *)
Theorem assumption_not_dropped :
  exists (R M : Sys) (alpha : Tr R -> Tr M) A PR PM,
    SafeUnder M A PM /\ Covers alpha /\ Preserves alpha PR PM /\
    (exists t, Allows R t /\ ~ A (alpha t)) /\ ~ Safe R PR.
Proof.
  exists (sys_of nat (fun _ => True)), (sys_of bool (fun _ => True)),
         (fun n : nat => Nat.eqb n 0), (fun b : bool => b = true),
         (fun n : nat => n = 0), (fun b : bool => b = true).
  splits.
  - intros u _ H; exact H.
  - intros t _; exact Logic.I.
  - intros t _ H; apply Nat.eqb_eq, H.
  - exists 1; split; [exact Logic.I | discriminate].
  - intro H; specialize (H 1 Logic.I); discriminate.
Qed.

(* PF36: discharging the pulled-back assumption on the concrete
   semantics gives unconditional concrete safety. *)
Theorem assumption_discharge : forall R M (alpha : Tr R -> Tr M) A PR PM,
  Covers alpha -> Preserves alpha PR PM -> SafeUnder M A PM ->
  (forall t, Allows R t -> A (alpha t)) -> Safe R PR.
Proof.
  intros R M alpha A PR PM Hc Hp Hs Ha t Ht.
  exact (transfer_under R M alpha A PR PM Hc Hp Hs t Ht (Ha t Ht)).
Qed.

(* PF36: an assumption valid on every model trace holds on every
   concrete trace, provided the model covers the system. *)
Theorem model_assumption_covers : forall R M (alpha : Tr R -> Tr M) (A : Tr M -> Prop),
  (forall u, Allows M u -> A u) -> Covers alpha -> forall t, Allows R t -> A (alpha t).
Proof. intros R M alpha A Ha Hc t Ht; exact (Ha _ (Hc t Ht)). Qed.

(* PF36: without coverage, an assumption valid on all model traces can
   fail on a concrete trace, and the transferred guarantee fails. *)
Theorem model_assumption_uncovered :
  exists (R M : Sys) (alpha : Tr R -> Tr M) A PR PM,
    (forall u, Allows M u -> A u) /\ SafeUnder M A PM /\ Preserves alpha PR PM /\
    (exists t, Allows R t /\ ~ A (alpha t)) /\ ~ Covers alpha /\ ~ Safe R PR.
Proof.
  exists (sys_of nat (fun _ => True)), (sys_of bool (fun b => b = true)),
         (fun n : nat => Nat.eqb n 0), (fun b : bool => b = true),
         (fun n : nat => n = 0), (fun b : bool => b = true).
  splits.
  - intros u Hu; exact Hu.
  - intros u _ H; exact H.
  - intros t _ H; apply Nat.eqb_eq, H.
  - exists 1; split; [exact Logic.I | discriminate].
  - intro H; specialize (H 1 Logic.I); discriminate.
  - intro H; specialize (H 1 Logic.I); discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* G. PF37: transfer of PF-II conditional guarantees between frames.    *)

Section PullRoute.
Context {FR FM : Frame} (g : W FR -> W FM)
        (HG : forall w, Goal FM (g w) -> Goal FR w).

(* PF37 support: soundness of a pulled-back route. *)
Lemma pull_sound : forall (Rt : Route FM) w,
  (forall i, In i (idx Rt) -> ob Rt i (g w)) -> Goal FR w.
Proof. intros Rt w H; exact (HG w (rsound Rt (g w) H)). Qed.

(* The pull-back of an abstract route: the same obligations, read at the
   abstract image of a concrete world. *)
Definition pull (Rt : Route FM) : Route FR :=
  {| I := I Rt; ob := fun i w => ob Rt i (g w); idx := idx Rt;
     rsound := pull_sound Rt |}.

(* A state of the abstract route is a state of its pull-back. *)
Definition pull_st {Rt : Route FM} (st : PState Rt) : PState (pull Rt) := st.

End PullRoute.

(* GoalT: the abstract goal at the image implies the concrete goal. *)
Definition GoalT {FR FM : Frame} (g : W FR -> W FM) : Prop :=
  forall w, Goal FM (g w) -> Goal FR w.

(* PF37: the facts of the pulled-back state are the abstract facts at g w. *)
Theorem pull_facts : forall FR FM (g : W FR -> W FM) (HG : GoalT g) (Rt : Route FM) st w,
  Facts (pull g HG Rt) (pull_st g HG st) w <-> Facts Rt st (g w).
Proof. intros; split; intro H; exact H. Qed.

(* PF37: abstract guarantees transfer, read at g. *)
Theorem pull_entails : forall FR FM (g : W FR -> W FM) (HG : GoalT g) (Rt : Route FM) st Q,
  Entails Rt st Q -> Entails (pull g HG Rt) (pull_st g HG st) (fun w => Q (g w)).
Proof. intros FR FM g HG Rt st Q H w Hf; exact (H (g w) Hf). Qed.

(* PF37: when g is surjective, the transferred guarantees are exactly
   the abstract ones. *)
Theorem pull_entails_surj : forall FR FM (g : W FR -> W FM) (HG : GoalT g) (Rt : Route FM) st Q,
  (forall u, exists w, g w = u) ->
  (Entails Rt st Q <-> Entails (pull g HG Rt) (pull_st g HG st) (fun w => Q (g w))).
Proof.
  intros FR FM g HG Rt st Q Hs; split; [apply pull_entails |].
  intros H u Hf; destruct (Hs u) as [w <-]; exact (H w Hf).
Qed.

(* PF37: the PF15 conditional guarantee transfers; the residual
   obligations stay, as abstract obligations at g w. *)
Theorem pull_partial_sound : forall FR FM (g : W FR -> W FM) (HG : GoalT g) (Rt : Route FM) st,
  Entails (pull g HG Rt) (pull_st g HG st) (fun w => Residual Rt st (g w) -> Goal FR w).
Proof. intros FR FM g HG Rt st; exact (pf15_partial_sound FR (pull g HG Rt) st). Qed.

(* PF37: validity of the pulled-back state at the actual concrete world
   is validity of the abstract state at its image. *)
Theorem pull_valid : forall FR FM (g : W FR -> W FM) (HG : GoalT g) (Rt : Route FM) st w0,
  Valid Rt st (g w0) <-> Valid (pull g HG Rt) (pull_st g HG st) w0.
Proof. intros; split; intro H; exact H. Qed.

(* PF37: a valid pulled-back state gives the concrete goal once the
   abstract residual holds at the image. *)
Theorem pull_partial_valid : forall FR FM (g : W FR -> W FM) (HG : GoalT g) (Rt : Route FM) st w0,
  Valid Rt st (g w0) -> Residual Rt st (g w0) -> Goal FR w0.
Proof. intros FR FM g HG Rt st w0 Hv Hr; exact (pull_partial_sound FR FM g HG Rt st w0 Hv Hr). Qed.

(* A concrete frame with one world; its image in bfr is false. *)
Definition ufr : Frame := {| W := unit; Goal := fun _ => True |}.
Definition g_false : W ufr -> W bfr := fun _ => false.

(* PF37 support: g_false trivially transfers the goal. *)
Lemma g_false_goal : GoalT g_false.
Proof. intros w _; exact Logic.I. Qed.

(* PF37: an abstract state valid at some abstract world is not valid at
   the image of the actual concrete world. *)
Theorem pull_valid_gap :
  Valid rt1 st1_proved true /\
  ~ Valid (pull g_false g_false_goal rt1) (pull_st g_false g_false_goal st1_proved) tt.
Proof.
  split.
  - intros [] _; split; [intros _; reflexivity | discriminate].
  - intro H; specialize (proj1 (H tt (or_introl eq_refl)) eq_refl); discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* H. PF38: non-vacuity of transfer.                                    *)

(* (a) the model has a behaviour; (b) the system has a behaviour;
   (c) an abstract assumption holds on some concrete behaviour. *)
Definition AbsSat (M : Sys) : Prop := exists u, Allows M u.
Definition ConcSat (R : Sys) : Prop := exists t, Allows R t.
Definition AssumSat {R M : Sys} (alpha : Tr R -> Tr M) (A : Tr M -> Prop) : Prop :=
  exists t, Allows R t /\ A (alpha t).

(* PF38: a system without behaviours is safe for every property. *)
Theorem safe_empty : forall R (P : Prop_on R), ~ ConcSat R -> Safe R P.
Proof. intros R P Hn t Ht; exfalso; apply Hn; exists t; exact Ht. Qed.

(* PF38 (acceptance 3): abstract non-emptiness does not give concrete
   non-emptiness under coverage and preservation; the transferred
   guarantee, here of the impossible property, is vacuous. *)
Theorem abs_sat_not_conc :
  exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
    Covers alpha /\ Preserves alpha PR PM /\ Safe M PM /\ AbsSat M /\
    ~ ConcSat R /\ Safe R PR /\ (forall t, ~ PR t).
Proof.
  exists (sys_of nat (fun _ => False)), (sys_of nat (fun n => n = 0)),
         (fun n : nat => n), (fun _ : nat => False), (fun n : nat => n = 0).
  splits.
  - intros t [].
  - intros t [].
  - intros u Hu; exact Hu.
  - exists 0; reflexivity.
  - intros [t []].
  - intros t [].
  - intros t [].
Qed.

(* PF38: under-approximation transfers non-emptiness downwards. *)
Theorem reflects_conc_sat : forall R M (alpha : Tr R -> Tr M),
  Reflects alpha -> AbsSat M -> ConcSat R.
Proof. intros R M alpha Hr [u Hu]; destruct (Hr u Hu) as [t [Ht _]]; exists t; exact Ht. Qed.

(* PF38: coverage transfers non-emptiness upwards. *)
Theorem covers_abs_sat : forall R M (alpha : Tr R -> Tr M),
  Covers alpha -> ConcSat R -> AbsSat M.
Proof. intros R M alpha Hc [t Ht]; exists (alpha t); exact (Hc t Ht). Qed.

(* PF38: the pulled-back state is satisfiable iff some concrete world
   maps into the abstract facts. *)
Theorem sat_pull_iff : forall FR FM (g : W FR -> W FM) (HG : GoalT g) (Rt : Route FM) st,
  Sat (pull g HG Rt) (pull_st g HG st) <-> exists w, Facts Rt st (g w).
Proof. intros; split; intros [w H]; exists w; exact H. Qed.

(* PF38: satisfiability of the pull-back implies abstract satisfiability. *)
Theorem sat_pull_abs : forall FR FM (g : W FR -> W FM) (HG : GoalT g) (Rt : Route FM) st,
  Sat (pull g HG Rt) (pull_st g HG st) -> Sat Rt st.
Proof. intros FR FM g HG Rt st [w H]; exists (g w); exact H. Qed.

(* PF38: abstract satisfiability gives concrete satisfiability when the
   facts are hit by g. *)
Theorem sat_abs_pull : forall FR FM (g : W FR -> W FM) (HG : GoalT g) (Rt : Route FM) st,
  (forall u, Facts Rt st u -> exists w, g w = u) ->
  Sat Rt st -> Sat (pull g HG Rt) (pull_st g HG st).
Proof.
  intros FR FM g HG Rt st Hs [u Hu]; destruct (Hs u Hu) as [w <-]; exists w; exact Hu.
Qed.

(* PF38: an abstractly satisfiable state whose pull-back is unsatisfiable:
   no concrete world maps into the abstract facts. *)
Theorem sat_pull_gap :
  Sat rt1 st1_proved /\
  ~ Sat (pull g_false g_false_goal rt1) (pull_st g_false g_false_goal st1_proved).
Proof.
  split.
  - exists true; exact (proj1 pull_valid_gap).
  - intros [w H]; destruct w; exact (proj2 pull_valid_gap H).
Qed.

(* PF38: a transferred conditional guarantee is vacuous when the
   assumption is abstractly satisfiable but holds on no concrete trace. *)
Theorem transfer_under_vacuous :
  exists (R M : Sys) (alpha : Tr R -> Tr M) A PR PM,
    Covers alpha /\ Preserves alpha PR PM /\ SafeUnder M A PM /\
    (exists u, Allows M u /\ A u) /\ ConcSat R /\ ~ AssumSat alpha A /\
    SafeUnder R (pullP alpha A) PR /\ (forall t, ~ PR t).
Proof.
  exists (sys_of nat (fun _ => True)), (sys_of bool (fun _ => True)),
         (fun _ : nat => false), (fun b : bool => b = true),
         (fun _ : nat => False), (fun b : bool => b = true).
  splits.
  - intros t _; exact Logic.I.
  - intros t _ H; discriminate.
  - intros u _ H; exact H.
  - exists true; split; [exact Logic.I | reflexivity].
  - exists 0; exact Logic.I.
  - intros [t [_ H]]; discriminate.
  - intros t _ H; discriminate.
  - intros t [].
Qed.

(* PF38: with a concrete trace satisfying the assumption, the transferred
   guarantee is non-vacuous: some actual behaviour has P_R. *)
Theorem transfer_under_nv : forall R M (alpha : Tr R -> Tr M) A PR PM,
  Covers alpha -> Preserves alpha PR PM -> SafeUnder M A PM -> AssumSat alpha A ->
  exists t, Allows R t /\ A (alpha t) /\ PR t.
Proof.
  intros R M alpha A PR PM Hc Hp Hs [t [Ht Ha]].
  exists t; splits; try assumption.
  exact (transfer_under R M alpha A PR PM Hc Hp Hs t Ht Ha).
Qed.

(* ------------------------------------------------------------------ *)
(* I. PF39: composition of abstraction layers.                          *)

(* PF39: coverage composes. *)
Theorem covers_comp : forall R M1 M2 (a1 : Tr R -> Tr M1) (a2 : Tr M1 -> Tr M2),
  Covers a1 -> Covers a2 -> Covers (fun t => a2 (a1 t)).
Proof. intros R M1 M2 a1 a2 H1 H2 t Ht; exact (H2 _ (H1 t Ht)). Qed.

(* PF39: preservation composes through the intermediate property P1;
   the second layer is used on covered traces only. *)
Theorem preserves_comp : forall R M1 M2 (a1 : Tr R -> Tr M1) (a2 : Tr M1 -> Tr M2) PR P1 P2,
  Covers a1 -> Preserves a1 PR P1 -> Preserves a2 P1 P2 ->
  Preserves (fun t => a2 (a1 t)) PR P2.
Proof. intros R M1 M2 a1 a2 PR P1 P2 Hc H1 H2 t Ht H; exact (H1 t Ht (H2 _ (Hc t Ht) H)). Qed.

(* PF39: under-approximation composes. *)
Theorem reflects_comp : forall R M1 M2 (a1 : Tr R -> Tr M1) (a2 : Tr M1 -> Tr M2),
  Reflects a1 -> Reflects a2 -> Reflects (fun t => a2 (a1 t)).
Proof.
  intros R M1 M2 a1 a2 H1 H2 u Hu.
  destruct (H2 u Hu) as [v [Hv <-]]; destruct (H1 v Hv) as [t [Ht <-]].
  exists t; split; [exact Ht | reflexivity].
Qed.

(* PF39: reflection of the property composes. *)
Theorem reflectsP_comp : forall R M1 M2 (a1 : Tr R -> Tr M1) (a2 : Tr M1 -> Tr M2) PR P1 P2,
  Covers a1 -> ReflectsP a1 PR P1 -> ReflectsP a2 P1 P2 ->
  ReflectsP (fun t => a2 (a1 t)) PR P2.
Proof. intros R M1 M2 a1 a2 PR P1 P2 Hc H1 H2 t Ht H; exact (H2 _ (Hc t Ht) (H1 t Ht H)). Qed.

(* PF39 (acceptance 4): end-to-end safety transfer through two layers. *)
Theorem safe_transfer_comp : forall R M1 M2 (a1 : Tr R -> Tr M1) (a2 : Tr M1 -> Tr M2) PR P1 P2,
  Covers a1 -> Preserves a1 PR P1 -> Covers a2 -> Preserves a2 P1 P2 ->
  Safe M2 P2 -> Safe R PR.
Proof.
  intros R M1 M2 a1 a2 PR P1 P2 Hc1 Hp1 Hc2 Hp2 Hs.
  exact (safe_transfer R M1 a1 PR P1 Hc1 Hp1 (safe_transfer M1 M2 a2 P1 P2 Hc2 Hp2 Hs)).
Qed.

(* PF39: the same via the composite abstraction. *)
Corollary safe_transfer_comp' : forall R M1 M2 (a1 : Tr R -> Tr M1) (a2 : Tr M1 -> Tr M2) PR P1 P2,
  Covers a1 -> Preserves a1 PR P1 -> Covers a2 -> Preserves a2 P1 P2 ->
  Safe M2 P2 -> Safe R PR.
Proof.
  intros R M1 M2 a1 a2 PR P1 P2 Hc1 Hp1 Hc2 Hp2.
  apply (safe_transfer R M2 (fun t => a2 (a1 t)) PR P2).
  - apply covers_comp; assumption.
  - apply (preserves_comp R M1 M2 a1 a2 PR P1 P2); assumption.
Qed.

(* PF39: end-to-end violation transfer through two layers. *)
Theorem violation_transfer_comp : forall R M1 M2 (a1 : Tr R -> Tr M1) (a2 : Tr M1 -> Tr M2) PR P1 P2,
  Reflects a1 -> ReflectsP a1 PR P1 -> Reflects a2 -> ReflectsP a2 P1 P2 ->
  Violation M2 P2 -> Violation R PR.
Proof.
  intros R M1 M2 a1 a2 PR P1 P2 Hr1 Hp1 Hr2 Hp2 Hv.
  exact (violation_transfer R M1 a1 PR P1 Hr1 Hp1 (violation_transfer M1 M2 a2 P1 P2 Hr2 Hp2 Hv)).
Qed.

(* PF39: the identity abstraction is exact, preserves and reflects. *)
Theorem id_exact : forall M (P : Prop_on M),
  Exact (fun u : Tr M => u) /\ Preserves (fun u : Tr M => u) P P /\
  ReflectsP (fun u : Tr M => u) P P.
Proof.
  intros M P; unfold Exact; splits.
  - intros u Hu; exact Hu.
  - intros u Hu; exists u; split; [exact Hu | reflexivity].
  - intros u _ H; exact H.
  - intros u _ H; exact H.
Qed.

(* PF39: composition of abstractions is associative and has the identity
   as unit (pointwise, definitionally). *)
Theorem comp_assoc_id : forall R M1 M2 M3
  (a1 : Tr R -> Tr M1) (a2 : Tr M1 -> Tr M2) (a3 : Tr M2 -> Tr M3) t,
  a3 (a2 (a1 t)) = (fun v => a3 (a2 v)) (a1 t) /\
  (fun u => u) (a1 t) = a1 t /\ a1 ((fun u => u) t) = a1 t.
Proof. intros; splits; reflexivity. Qed.

(* PF39: a middle layer with coverage but without preservation breaks
   the chain: layer 1 is fully proved, the top model is safe, the system
   is not. *)
Theorem comp_unproved_layer :
  exists (R M1 M2 : Sys) (a1 : Tr R -> Tr M1) (a2 : Tr M1 -> Tr M2) PR P1 P2,
    Covers a1 /\ Preserves a1 PR P1 /\ Covers a2 /\ ~ Preserves a2 P1 P2 /\
    Safe M2 P2 /\ ~ Safe R PR.
Proof.
  exists (sys_of nat (fun _ => True)), (sys_of nat (fun _ => True)), (sys_of unit (fun _ => True)),
         (fun n : nat => n), (fun _ : nat => tt),
         (fun n : nat => n = 0), (fun n : nat => n = 0), (fun _ : unit => True).
  splits.
  - intros t _; exact Logic.I.
  - intros t _ H; exact H.
  - intros t _; exact Logic.I.
  - intro H; specialize (H 1 Logic.I Logic.I); discriminate.
  - intros u _; exact Logic.I.
  - intro H; specialize (H 1 Logic.I); discriminate.
Qed.

(* An n-layer chain of abstractions, each with coverage and preservation
   between the property of its source and that of its target. *)
Inductive Chain : forall R : Sys, Prop_on R -> forall N : Sys, Prop_on N -> Prop :=
| ch_nil : forall N (PN : Prop_on N), Chain N PN N PN
| ch_cons : forall R (PR : Prop_on R) M (PM : Prop_on M) N (PN : Prop_on N)
    (a : Tr R -> Tr M),
    Covers a -> Preserves a PR PM -> Chain M PM N PN -> Chain R PR N PN.

(* PF39: n-layer safety transfer. *)
Theorem chain_transfer : forall R PR N PN,
  Chain R PR N PN -> Safe N PN -> Safe R PR.
Proof.
  intros R PR N PN c; induction c as [N PN | R PR M PM N PN a Hc Hp c IH]; intro Hs.
  - exact Hs.
  - exact (safe_transfer R M a PR PM Hc Hp (IH Hs)).
Qed.

(* PF39: an n-layer chain collapses to one end-to-end abstraction. *)
Theorem chain_compose : forall R PR N PN,
  Chain R PR N PN ->
  exists a : Tr R -> Tr N, Covers a /\ Preserves a PR PN.
Proof.
  intros R PR N PN c; induction c as [N PN | R PR M PM N PN a Hc Hp c IH].
  - exists (fun u => u); split; [intros u Hu; exact Hu | intros u _ H; exact H].
  - destruct IH as [b [Hcb Hpb]].
    exists (fun t => b (a t)); split.
    + exact (covers_comp R M N a b Hc Hcb).
    + exact (preserves_comp R M N a b PR PM PN Hc Hp Hpb).
Qed.

(* ------------------------------------------------------------------ *)
(* J. PF40: the transfer boundary.                                      *)

(* PF40: what transfers, and under which conditions. *)
Theorem pf40_transfer_table : forall R M (alpha : Tr R -> Tr M) PR PM,
  (Covers alpha -> Preserves alpha PR PM -> Safe M PM -> Safe R PR) /\
  (Reflects alpha -> ReflectsP alpha PR PM -> Violation M PM -> Violation R PR) /\
  (Reflects alpha -> ReflectsP alpha PR PM -> Safe R PR -> Safe M PM) /\
  (Covers alpha -> Preserves alpha PR PM -> Violation R PR -> Violation M PM) /\
  (forall A, Covers alpha -> Preserves alpha PR PM -> SafeUnder M A PM ->
     SafeUnder R (pullP alpha A) PR) /\
  (Reflects alpha -> AbsSat M -> ConcSat R) /\
  (~ ConcSat R -> Safe R PR).
Proof.
  intros R M alpha PR PM; splits.
  - apply safe_transfer.
  - apply violation_transfer.
  - apply safe_reflect.
  - apply violation_reflect.
  - intros A; apply transfer_under.
  - apply reflects_conc_sat.
  - apply safe_empty.
Qed.

(* PF40: what does not transfer: each premise of the table is needed. *)
Theorem pf40_transfer_limits :
  (exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
     Preserves alpha PR PM /\ Safe M PM /\ ~ Safe R PR) /\
  (exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
     Covers alpha /\ Safe M PM /\ ~ Safe R PR) /\
  (exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
     Covers alpha /\ Preserves alpha PR PM /\ Violation M PM /\ Safe R PR) /\
  (exists (R M : Sys) (alpha : Tr R -> Tr M) A PR PM,
     SafeUnder M A PM /\ Covers alpha /\ Preserves alpha PR PM /\ ~ Safe R PR) /\
  (exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
     Covers alpha /\ Preserves alpha PR PM /\ AbsSat M /\ ~ ConcSat R) /\
  (exists (R M1 M2 : Sys) (a1 : Tr R -> Tr M1) (a2 : Tr M1 -> Tr M2) PR P1 P2,
     Covers a1 /\ Preserves a1 PR P1 /\ Covers a2 /\ Safe M2 P2 /\ ~ Safe R PR).
Proof.
  splits.
  - destruct safe_transfer_needs_covers as (R & M & a & PR & PM & H1 & H2 & _ & H4).
    exists R, M, a, PR, PM; auto.
  - destruct safe_transfer_needs_preserves as (R & M & a & PR & PM & H1 & H2 & _ & _ & H5).
    exists R, M, a, PR, PM; auto.
  - destruct spurious_counterexample as (R & M & a & PR & PM & H1 & H2 & H3 & H4 & _).
    exists R, M, a, PR, PM; auto.
  - destruct assumption_not_dropped as (R & M & a & A & PR & PM & H1 & H2 & H3 & _ & H5).
    exists R, M, a, A, PR, PM; auto.
  - destruct abs_sat_not_conc as (R & M & a & PR & PM & H1 & H2 & _ & H4 & H5 & _).
    exists R, M, a, PR, PM; auto.
  - destruct comp_unproved_layer as (R & M1 & M2 & a1 & a2 & PR & P1 & P2 & H1 & H2 & H3 & _ & H5 & H6).
    exists R, M1, M2, a1, a2, PR, P1, P2; auto.
Qed.
