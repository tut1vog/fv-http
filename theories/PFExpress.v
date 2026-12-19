(* PF-F03: exact expression versus one-way preservation.

   PFTransfer.not_observable_no_factor shows that a concrete property
   that separates two observationally equivalent traces is not the
   pull-back of any abstract property: it cannot be *expressed* through
   the observation map.  Safety transfer (PFTransfer.safe_transfer) needs
   less: [Preserves], a one-way implication from the abstract property to
   the concrete one.  This file separates the two notions:

   - exact expression implies preservation (and reflection);
   - preservation does not imply exact expression;
   - a concrete property that no abstract property expresses can still
     have a non-vacuous sufficient abstract guarantee, and that guarantee
     transfers safety for the behaviours the model covers. *)

From Stdlib Require Import Arith Lia.
From FvHttp Require Import PFTrace PFTransfer.

(* Exact expression on the allowed concrete traces. *)
Definition Expresses {R M : Sys} (alpha : Tr R -> Tr M)
  (PR : Prop_on R) (PM : Prop_on M) : Prop :=
  forall t, Allows R t -> (PR t <-> PM (alpha t)).

(* Expressible at all through alpha. *)
Definition Expressible {R M : Sys} (alpha : Tr R -> Tr M) (PR : Prop_on R) : Prop :=
  exists PM : Prop_on M, Expresses alpha PR PM.

(* PF-F03 (1): exact expression implies preservation and reflection. *)
Theorem expresses_preserves : forall R M (alpha : Tr R -> Tr M) PR PM,
  Expresses alpha PR PM -> Preserves alpha PR PM /\ ReflectsP alpha PR PM.
Proof.
  intros R M alpha PR PM He; split; intros t Ht H; apply (He t Ht); exact H.
Qed.

(* PF-F03: preservation and reflection together are exact expression. *)
Theorem preserves_reflects_expresses : forall R M (alpha : Tr R -> Tr M) PR PM,
  Preserves alpha PR PM -> ReflectsP alpha PR PM -> Expresses alpha PR PM.
Proof. intros R M alpha PR PM Hp Hr t Ht; split; [apply Hr | apply Hp]; exact Ht. Qed.

(* The running instance: traces 0, 1, 2; the observation only says
   whether the trace is 0; the concrete property is "not 1". *)
Definition cR : Sys := sys_of nat (fun n => n <= 2).
Definition aM : Sys := sys_of bool (fun _ => True).
Definition obs0 : Tr cR -> Tr aM := fun n => Nat.eqb n 0.
Definition not1 : Prop_on cR := fun n => n <> 1.
Definition is_zero : Prop_on aM := fun b => b = true.

(* PF-F03: "not 1" is not expressible through obs0 on the allowed traces
   (1 and 2 have the same observation). *)
Theorem not1_not_expressible : ~ Expressible obs0 not1.
Proof.
  intros [PM He].
  assert (H2 : not1 2) by (unfold not1; lia).
  apply (He 2) in H2; [| cbn; lia].
  assert (H1 : PM (obs0 1)) by exact H2.
  apply (He 1) in H1; [| cbn; lia].
  apply H1; reflexivity.
Qed.

(* PF-F03: ... and it is not observable through obs0. *)
Theorem not1_not_observable : ~ Observable obs0 not1.
Proof.
  intros Ho. apply (Ho 2 1); [reflexivity | unfold not1; lia | reflexivity].
Qed.

(* PF-F03: yet "observation is 0" is a sufficient guarantee for it. *)
Theorem is_zero_preserves : Preserves obs0 not1 is_zero.
Proof.
  intros t _ H; unfold is_zero, obs0 in H; apply Nat.eqb_eq in H; subst; unfold not1; lia.
Qed.

(* PF-F03 (2): preservation does not imply exact expression. *)
Theorem preserves_not_expresses :
  exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
    Preserves alpha PR PM /\ ~ Expresses alpha PR PM.
Proof.
  exists cR, aM, obs0, not1, is_zero; split; [exact is_zero_preserves |].
  intros He; apply not1_not_expressible; exists is_zero; exact He.
Qed.

(* PF-F03: the guarantee is not vacuous: an allowed concrete trace meets it. *)
Theorem is_zero_nonvacuous : exists t, Allows cR t /\ is_zero (obs0 t) /\ not1 t.
Proof. exists 0; cbn; repeat split; [lia | unfold not1; lia]. Qed.

(* The part of the system the guarantee is about: traces observed as 0,
   and the abstract model of exactly those observations. *)
Definition cR0 : Sys := sys_of nat (fun n => n <= 2 /\ Nat.eqb n 0 = true).
Definition aM0 : Sys := sys_of bool (fun b => b = true).

(* PF-F03 (3): a property that no abstract property expresses still has
   a non-vacuous sufficient abstract guarantee, and the guarantee gives
   safety of the covered behaviours by PFTransfer.safe_transfer. *)
Theorem unexpressible_but_transferable :
  ~ Expressible obs0 not1 /\
  Preserves obs0 not1 is_zero /\
  (exists t, Allows cR t /\ is_zero (obs0 t)) /\
  Covers (R := cR0) (M := aM0) obs0 /\
  Safe aM0 is_zero /\
  Safe cR0 not1 /\
  (exists t, Allows cR0 t).
Proof.
  assert (Hc : Covers (R := cR0) (M := aM0) obs0) by (intros t [_ H]; exact H).
  assert (Hs : Safe aM0 is_zero) by (intros u Hu; exact Hu).
  assert (Hp : Preserves (R := cR0) (M := aM0) obs0 not1 is_zero).
  { intros t _ H; unfold is_zero, obs0 in H; apply Nat.eqb_eq in H; subst; unfold not1; lia. }
  split; [exact not1_not_expressible |].
  split; [exact is_zero_preserves |].
  split; [exists 0; cbn; split; [lia | reflexivity] |].
  split; [exact Hc |].
  split; [exact Hs |].
  split; [exact (safe_transfer cR0 aM0 obs0 not1 is_zero Hc Hp Hs) |].
  exists 0; cbn; split; [lia | reflexivity].
Qed.

(* PF-F03: what fails without expression is the converse direction:
   the whole system is not safe for "not 1", and no abstract property
   that the model proves safe can be preserved to it. *)
Theorem unexpressible_whole_unsafe : ~ Safe cR not1 /\
  forall PM : Prop_on aM, Safe aM PM -> ~ Preserves obs0 not1 PM.
Proof.
  assert (Hu : ~ Safe cR not1).
  { intros Hs; apply (Hs 1); [cbn; lia | reflexivity]. }
  split; [exact Hu |].
  intros PM Hs Hp; apply Hu.
  exact (safe_transfer cR aM obs0 not1 PM (fun _ _ => Logic.I) Hp Hs).
Qed.
