(** * MT05 (file MTCriterion): the independent security criterion

    The criterion Q is a field of the universe, [Crit U : Ob U -> Prop],
    fixed with the universe and before any security definition.  Three
    things are kept apart:
    - the independent requirement [Crit U];
    - a formal SD predicate, [SDverdict SD = SDsafe ∘ alpha] (MT03);
    - the correspondence between them, [AgreesOn W SD] here and
      [Adequate] in MT07.

    Trace-level criteria.  A requirement first stated on concrete traces,
    [QT : ITr U -> Prop], is a criterion of the universe when it is
    determined by the observation: [Represented W QT] on a set [W] of
    traces.  [trace_crit_factors] (reusing [PSRealize.expressible_iff]):
    some predicate on observations represents [QT] on [W] exactly when
    [QT] is constant on the traces of [W] with the same observation;
    [hidden_not_represented]: a requirement on information [obsI] drops
    is not a criterion of the universe at all.  Choosing [Ob U] therefore
    fixes which requirements can be stated, before SD is chosen.

    Independence.  [Crit := SDverdict SD] is not a solution: it makes
    adequacy true by definition.  It cannot be excluded by a property of
    the verdicts alone: [oracle_agrees] and [ext_cannot_separate] show
    that the oracle definition of MT03 agrees with [Crit] everywhere and
    that every predicate of security definitions that depends only on
    their verdicts on [W] gives the oracle whatever it gives an honest
    adequate definition.  Independence is thus a constraint on how [Crit]
    and SD are written, checked on the source: the closure of the
    criterion mentions no SD name and the closure of the SD instance
    mentions no criterion name ([scripts/check-mt.sh], following
    [scripts/da-indep.py]).

    Non-triviality on a set of observations, [CritNonTrivialOn], is the
    observation-level form of [MTUniverse.CritNonTrivial]. *)
From Stdlib Require Import List.
From FvHttp Require Import PFTrace PFTransfer PFExpress PSRealize MTUniverse MTSemantics MTObservation.
Import ListNotations.

Section Criterion.
  Variable U : Universe.

  (** ** Trace-level criteria *)
  Definition Represented (W : ITr U -> Prop) (QT : ITr U -> Prop) : Prop :=
    forall t, W t -> (QT t <-> Crit U (obsI U t)).

  Definition ObsDetermined (W : ITr U -> Prop) (QT : ITr U -> Prop) : Prop :=
    exists q : Ob U -> Prop, forall t, W t -> (QT t <-> q (obsI U t)).

  Theorem trace_crit_factors (W : ITr U -> Prop) (QT : ITr U -> Prop) :
    ObsDetermined W QT <-> ConstW W (obsI U) QT.
  Proof.
    rewrite <- (expressible_iff W (obsI U) QT). split; intros (q & H); exists q; exact H.
  Qed.

  Theorem represented_determined W QT : Represented W QT -> ObsDetermined W QT.
  Proof. intros H. exists (Crit U). exact H. Qed.

  Theorem represented_const W QT : Represented W QT -> ConstW W (obsI U) QT.
  Proof. intros H. apply trace_crit_factors, represented_determined, H. Qed.

  (** ** Agreement of a security definition with the criterion *)
  Definition AgreesOn (W : Ob U -> Prop) (SD : SecDef U) : Prop :=
    forall o, W o -> (SDverdict SD o <-> Crit U o).

  Theorem oracle_agrees (W : Ob U -> Prop) : AgreesOn W oracle.
  Proof. intros o _. reflexivity. Qed.

  Definition VerdictEq (W : Ob U -> Prop) (SD1 SD2 : SecDef U) : Prop :=
    forall o, W o -> (SDverdict SD1 o <-> SDverdict SD2 o).

  Theorem ext_cannot_separate (W : Ob U -> Prop) (Phi : SecDef U -> Prop) :
    (forall SD1 SD2, VerdictEq W SD1 SD2 -> Phi SD1 -> Phi SD2) ->
    forall SD, AgreesOn W SD -> Phi SD -> Phi oracle.
  Proof.
    intros Inv SD A P. apply (Inv SD oracle); [|exact P].
    intros o Wo. rewrite (A o Wo). reflexivity.
  Qed.

  (** ** Non-triviality on observations *)
  Definition CritNonTrivialOn (W : Ob U -> Prop) : Prop :=
    (exists o, W o /\ Crit U o) /\ (exists o, W o /\ ~ Crit U o).

  Theorem nontrivial_on_ireach : CritNonTrivial (U := U) -> CritNonTrivialOn IReach.
  Proof.
    intros H. destruct (nontrivial_separates U H) as (o1 & o2 & R1 & R2 & C1 & C2).
    split; [exists o1|exists o2]; auto.
  Qed.

  (** A criterion that is constant on [W] is trivial there. *)
  Theorem const_true_trivial (W : Ob U -> Prop) :
    (forall o, W o -> Crit U o) -> ~ CritNonTrivialOn W.
  Proof. intros H (_ & (o & Wo & N)). exact (N (H o Wo)). Qed.

  Theorem const_false_trivial (W : Ob U -> Prop) :
    (forall o, W o -> ~ Crit U o) -> ~ CritNonTrivialOn W.
  Proof. intros H ((o & Wo & C) & _). exact (H o Wo C). Qed.
End Criterion.

Arguments Represented {U}. Arguments ObsDetermined {U}. Arguments AgreesOn {U}.
Arguments VerdictEq {U}. Arguments CritNonTrivialOn {U}.

(** ** A trace-level requirement on dropped information *)

(** Traces carry an internal bit that the observation drops. *)
Definition uhidden : Universe := {|
  Impl := unit; InDom := fun _ => True;
  Env := unit; EnvOK := fun _ => True;
  Ctx := unit; arity := fun _ => 1; LegalCtx := fun _ => True;
  ITr := bool * bool; IExec := fun _ _ _ _ => True;
  Ob := bool; obsI := fst;
  Crit := fun o => o = true
|}.

Theorem hidden_not_represented :
  ~ ObsDetermined (U := uhidden) (fun _ => True) (fun t => snd t = true).
Proof.
  intros (q & H).
  pose proof (proj1 (H (true, true) Logic.I) eq_refl) as Q1.
  pose proof (proj2 (H (true, false) Logic.I) Q1) as Q2. discriminate Q2.
Qed.
