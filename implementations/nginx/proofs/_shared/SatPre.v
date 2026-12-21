(** * SAT02: satisfiability of a VST precondition

    [SatPre P]: at every step index there is an argument environment
    [ae] and a resource map [phi] of that level that holds [P ae]
    (and possibly more, [* TT]).  [P] is the precondition of an actual
    funspec, read off it, never restated: for [DECLARE f WITH x PRE ...]
    it is [Pre x], the function [NDmk_funspec] carries (docs/sat.md).
    It covers every part of the precondition: PROP, PARAMS, GLOBALS and
    SEP.  [SatPre_false]: the false precondition is not satisfiable, so
    [SatPre] rules out vacuous contracts.

    [pre_intro]: a [PROP P PARAMS vs GLOBALS (g) SEP R] precondition holds
    at [ae] once [P] holds, the arguments of [ae] are [vs] and [g] is the
    global environment of [ae]; what remains is [R]. *)

Require Import VST.floyd.proofauto.
Require VST.msl.ageable VST.veric.compcert_rmaps VST.veric.initialize.

Definition SatPre (P : argsEnviron -> mpred) : Prop :=
  forall n : nat, exists (ae : argsEnviron) (phi : compcert_rmaps.RML.R.rmap),
    ageable.level phi = n /\ predicates_hered.app_pred (P ae * TT)%logic phi.

Lemma SatPre_false : ~ SatPre (fun _ => FF).
Proof.
  intro H. destruct (H O) as (ae & phi & _ & H1).
  destruct H1 as (p1 & p2 & _ & HF & _). exact HF.
Qed.

Lemma app_pred_derives (P Q : mpred) phi :
  P |-- Q -> predicates_hered.app_pred P phi -> predicates_hered.app_pred Q phi.
Proof. intros H. apply H. Qed.

Lemma pre_intro (P : list Prop) vs g R (ae : argsEnviron) :
  fold_right and True P -> snd ae = vs ->
  g = initialize.genviron2globals (fst ae) ->
  (fold_right_sepcon R * TT |-- PROPx P (PARAMSx vs (GLOBALSx [g] (SEPx R))) ae * TT)%logic.
Proof.
  intros HP Hv Hg. apply sepcon_derives; [|apply derives_refl].
  unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx, argsassert2assert, local, lift1. simpl.
  apply andp_right; [apply prop_right; auto|].
  apply andp_right; [apply prop_right; auto|].
  apply andp_right; [apply prop_right|apply derives_refl].
  split; [|exact I]. subst g. unfold gvars_denote. simpl. reflexivity.
Qed.

Lemma sl_sepcon (P Q : mpred) : predicates_sl.sepcon P Q = (P * Q)%logic.
Proof. reflexivity. Qed.

Lemma sl_emp : (predicates_sl.emp : mpred) = emp.
Proof. reflexivity. Qed.
