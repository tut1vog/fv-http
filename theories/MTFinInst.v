(** * MT104, MT109 (file MTFinInst): a closed bounded decider

    On the synthetic universe of [MTToy], whose codes each have one
    execution: the size of an execution is the number of its rows,
    [toy_bounded] is a closed [MTDecision.BoundedDec], [toy_cutoff] a
    computable cutoff, and [toy_bounded_runs] evaluates both.  An
    instance file: the foundation never requires it. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import MTUniverse MTSemantics MTDecision MTToy MTFinite.
Import ListNotations.

Definition toy_size (t : PTr toyP) : nat := length (t : list (list bool)).

Lemma toy_enum : Enum toyU toyP toy_pres toy_en.
Proof. intros x _ t. cbn. split; [intros ->; left; reflexivity|intros [<-|[]]; reflexivity]. Qed.

Theorem toy_bounded : BoundedDec toyU toyP toy_sd toy_pres toy_size (Db toyU toyP toy_pres toy_size toy_en toy_vb).
Proof. exact (enum_bounded toyU toyP toy_sd toy_pres toy_size toy_en toy_vb toy_enum toy_vb_spec). Qed.

Theorem toy_cutoff : Cutoff toyU toyP toy_sd toy_pres toy_size (cut toyU toyP toy_pres toy_size toy_en).
Proof. exact (enum_cutoff toyU toyP toy_sd toy_pres toy_size toy_en toy_enum). Qed.

(** A code whose two profiles disagree on one row: the bounded decider is
    true below the first disagreeing row and false from it on. *)
Definition toy_code : Code toy_pres := (2, [true; false], [true]).

Theorem toy_bounded_runs :
  Db toyU toyP toy_pres toy_size toy_en toy_vb 0 toy_code = true /\
  Db toyU toyP toy_pres toy_size toy_en toy_vb 1 toy_code = false /\
  cut toyU toyP toy_pres toy_size toy_en toy_code = 1.
Proof. repeat split; vm_compute; reflexivity. Qed.
