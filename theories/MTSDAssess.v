(** * MT71–MT77 instances (file MTSDAssess): SD v1.0 in the layers of semantic adequacy

    The general layers are in [MTSemAdequacy]; this file reads existing
    SD, DA and MT-III-B results through them.  It proves no new fact about
    SD and changes no frozen definition: every theorem is a corollary of
    a named earlier result.

    - MT72, internal completeness of SD's classification: with excluded
      middle as a premise and well-anchored sends, [BoundaryViolation] is
      exactly the union of the three literature readings
      ([sd_internal], from [DAExternal.bv_iff_readings]).  Semantic
      completeness against [DADefs.DToken] needs neither premise
      ([sd_dtoken_faithful], from [DACompare.dtoken_iff]).
    - MT77, two independent criteria and one predicate.
      [dtoken_dauth_agree]: since SD is faithful to both [DToken] (always)
      and [DAuth] (on hops whose sends are pairwise covered), the two
      criteria agree on such hops ([MTSemAdequacy.faithful_unique]).
      [no_count_view_faithful]: on the buffered back end with the eager
      reader, count integrity and view correspondence differ on a
      reachable run, so no predicate of the carrier, SD or any other, is
      faithful to both ([MTSemAdequacy.faithful_excl]).
    - MT74/MT75 on the buffered back end: SD is sound for count integrity
      for every reader ([sd_count_sound], from [MTBaseline.sdsafe_count])
      and not complete for it ([sd_count_not_complete], from
      [MTBaseline.count_not_sdsafe]); it is neither sound nor complete
      for semantic integrity ([sd_sem_neither], from
      [MTBaseline.classification]). *)
From Stdlib Require Import List.
From FvHttp Require Import Bytes Spec CompSpec CompTrace ReqFwd ReqFwdSp SpRun ChainRun
  SDGeneric SDTrans SDContract SDAudit DADefs DACompare DAExternal
  MTHttp MTHttpBuf MTHttpCrit MTSemAdequacy MTSDCarrier MTBaseline.
Import ListNotations.

(** ** MT72 *)
Section Internal.
  Variable A : Type.

  Theorem sd_internal (LEM : forall P : Prop, P \/ ~ P) :
    Exhaustive (fun h : hop A => WellAnchored A (hw h)) BoundaryViolation
      [fun h => Hidden (hw h) (hr h); fun h => Overread (hw h) (hr h); fun h => DupRead (hr h)].
  Proof.
    intros [W M] WA. cbn in WA. rewrite (bv_iff_readings A LEM W M WA). split.
    - intros [H|[O|D]]; [exists (fun h => Hidden (hw h) (hr h))|exists (fun h => Overread (hw h) (hr h))|exists (fun h => DupRead (hr h))];
        (split; [cbn; tauto|assumption]).
    - intros (P & [<-|[<-|[<-|[]]]] & H); cbn in H; tauto.
  Qed.

  Definition everyhop (_ : hop A) : Prop := True.

  Theorem sd_dtoken_faithful :
    Faithful (hop A) (hop A) everyhop (fun h => h) (fun h => HopSI h /\ Exclusive (hr h)) DToken.
  Proof. apply faithful_iff. intros h _. exact (dtoken_iff A h). Qed.

  Theorem sd_dauth_faithful :
    Faithful (hop A) (hop A) (fun h => PairCover (hw h)) (fun h => h) (fun h => HopSI h /\ Exclusive (hr h)) DAuth.
  Proof.
    split; intros h PC; [intros (S & X); exact (nobv_dauth A h S X)|exact (dauth_nobv A h PC)].
  Qed.

  (** ** MT77 *)
  Theorem dtoken_dauth_agree : forall h : hop A, PairCover (hw h) -> (DToken h <-> DAuth h).
  Proof.
    intros h PC.
    exact (faithful_unique _ _ _ _ _ DToken DAuth
             (faithful_sub _ _ everyhop _ _ _ _ (fun _ _ => Logic.I) sd_dtoken_faithful) sd_dauth_faithful h PC).
  Qed.
End Internal.

(** ** MT74/MT75 on the buffered back end *)
Theorem sd_count_sound mr :
  Sound (HRun (bufC mr)) (hop nat) (HReachR (bufC mr)) (alphaX (cons_end mr)) SDsafe (CountIntegrity mr).
Proof. intros x R S. exact (sdsafe_count mr (cons_end mr) x R S). Qed.

Theorem sd_count_not_complete :
  ~ Complete (HRun (bufC mrb)) (hop nat) (HReachR (bufC mrb)) (alphaX (cons_end mrb)) SDsafe (CountIntegrity mrb).
Proof.
  destruct count_not_sdsafe as ((R & C & N) & _). intros Co. exact (N (Co xb R C)).
Qed.

Theorem sd_sem_neither :
  ~ Complete (HRun (bufC mrb)) (hop nat) (HReachR (bufC mrb)) (alphaX (cons_end mrb)) SDsafe (SemanticIntegrity mrb) /\
  ~ Sound (HRun (bufC (mr1 q0))) (hop nat) (HReachR (bufC (mr1 q0))) (alphaX (cons_end (mr1 q0))) SDsafe
      (SemanticIntegrity (mr1 q0)).
Proof.
  destruct classification as (SV & _ & _ & (Rb & Sb & Nb) & _ & (Rc & Sc & _ & Nc)). split.
  - intros Co. exact (Nb (proj1 (Co xb Rb Sb))).
  - intros So. exact (Nc (SV _ _ (So xc Rc Sc))).
Qed.

(** ** MT77 on the buffered back end *)
Theorem no_count_view_faithful (S : hop nat -> Prop) :
  ~ (Faithful (HRun (bufC (mr1 q0))) (hop nat) (HReachR (bufC (mr1 q0))) (alphaX (cons_end (mr1 q0))) S
       (CountIntegrity (mr1 q0)) /\
     Faithful (HRun (bufC (mr1 q0))) (hop nat) (HReachR (bufC (mr1 q0))) (alphaX (cons_end (mr1 q0))) S
       (CommitCorrespondence (mr1 q0))).
Proof.
  apply faithful_excl. destruct classification as (_ & _ & _ & _ & _ & (Rc & _ & Cc & Nc)).
  exists xc. split; [exact Rc|split; [exact Cc|exact Nc]].
Qed.
