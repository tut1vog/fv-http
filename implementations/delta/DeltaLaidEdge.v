(** * IV-R2 (file DeltaLaidEdge): the least facts that [Laid] allows

    [DeltaReuse.no_desync_any] is about the facts it is given, and it says
    nothing of whether they are all.  To see what that means:

    - [no_facts_not_laid]: with no fact at all [Laid] does not hold, because
      [ld_come] asks for what was sent to the client on both connections.
      The implication is then vacuous and there is no instance;
    - [least_laid]: two facts are enough, that nothing was sent to either
      reader of responses;
    - [least_silent]: of these two facts no deed is had.

    So an extraction that leaves out every message satisfies the premise and
    gets "no desync" for nothing.  That each deed of the program is among the
    facts has to be shown for each instance.  No axiom. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes HFXOctets.
From IVDelta Require Import DeltaCover DeltaWhose DeltaFact DeltaFactTR DeltaLaid DeltaHalf DeltaReuse.
Import ListNotations.
Set Default Goal Selector "!".

Theorem no_facts_not_laid M : ~ Laid (fun _ _ => False) M.
Proof. intros L. destruct (ld_come _ _ L) as (zf & _ & [] & _). Qed.

Definition least (_ : nat) (f : ifact) : Prop := exists c, f = FSent c ToClient [].
Theorem least_laid M : Laid least M.
Proof.
  constructor; try (intros; match goal with H : least _ _ |- _ => destruct H as (? & H); discriminate H end).
  - exists [], []. split; [exists Front; reflexivity|]. split; [exists Back; reflexivity|]. repeat split; intros; match goal with H : least _ _ |- _ => destruct H as (? & H); discriminate H end.
Qed.
Theorem least_silent x : ~ Did_h least (fun _ _ _ _ _ _ => False) x.
Proof. intros H. destruct H; try contradiction; match goal with D : Did _ _ |- _ => destruct D end; repeat match goal with H : least _ _ |- _ => destruct H as (? & H); try discriminate H end. Qed.
Theorem least_safe : ~ FvHttp.TRUnits.Desync_u (Did_h least (fun _ _ _ _ _ _ => False)) (Took_h least (fun _ _ _ _ _ _ => False)) (Unsent_h least (fun _ _ _ _ _ _ => False)).
Proof. apply (no_desync_any least 0); [apply least_laid|intros; contradiction|intros; contradiction]. Qed.
Print Assumptions least_safe.
