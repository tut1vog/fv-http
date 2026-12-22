(** * MT41–MT45 (file MTSufficiency): independent criteria on executions and observational sufficiency

    MT-III-A asks, before any SD soundness or completeness question,
    whether the common observation keeps enough information to state an
    independent criterion at all.

    - MT41: the criterion lives on executions.  An execution layer is a
      type [T] of executions, the reachable ones [XReach], an observation
      map [beta : T -> O], and a criterion [QT : T -> Prop] stated on
      executions (not on observations, not on SD carriers).
    - MT42–MT43 [ObsSufficient]: some predicate [QO] on observations
      agrees with [QT] on every reachable execution.  This is PS34's
      exact expressibility on the realizable behaviours:
      [obs_sufficient_expressible] is [PFExpress.Expressible] on
      [PSRealize.rsys XReach], and [obs_sufficient_iff] is
      [PSRealize.expressible_iff]: sufficiency holds exactly when [QT] is
      constant on reachable executions with the same observation
      ([PSRealize.ConstW]).  The general factorisation is not reproved.
      What is new here is the reading on executions and three
      consequences: [canonical_witness] (the possibility image [DiaW] is a
      witness whenever one exists), [witness_unique] (all witnesses agree
      on reachable observations, and nothing constrains them elsewhere),
      [reach_matters] (sufficiency on reachable executions does not give
      it on all executions).
    - MT44 [refine_sufficient]: an observation that separates at least
      as much on reachable executions keeps sufficiency;
      [factor_sufficient]: in particular one through which the coarser
      one factors; [coarsen_breaks]: coarsening can lose it.
    - MT45 multi-stage abstraction [T -> O -> A] ([beta] then the SD map
      [alpha]), three obligations kept apart:
      1. information kept by [beta]: [ObsSufficient];
      2. information kept by [alpha] on the reachable image:
         [AlphaKeeps QO];
      3. the SD predicate is the right one there: [SDMatches QO].
      [sd_correct_iff]: SD correctness on reachable executions is exactly
      a witness of 1 that satisfies 3; [matches_keeps]: 3 implies 2;
      [stage1_blocks]: if 1 fails, no SD map and no SD predicate is
      correct; [stage2_blocks]: if [alpha] merges two reachable
      executions that the criterion separates, no SD predicate on that
      [alpha] is correct; [three_failures]: three examples, each failing
      at exactly one stage.

    No axiom. *)
From Stdlib Require Import List.
From FvHttp Require Import PFTrace PFTransfer PFExpress PSRealize.
Import ListNotations.

Section Suff.
  Variables (T O : Type) (XReach : T -> Prop) (beta : T -> O) (QT : T -> Prop).

  Definition ObsSufficient : Prop := exists QO : O -> Prop, forall t, XReach t -> (QT t <-> QO (beta t)).

  Theorem obs_sufficient_expressible :
    ObsSufficient <-> Expressible (R := rsys XReach) (M := osys) beta QT.
  Proof. split; intros (F & H); exists F; exact H. Qed.

  Theorem obs_sufficient_iff : ObsSufficient <-> ConstW XReach beta QT.
  Proof. rewrite obs_sufficient_expressible. apply expressible_iff. Qed.

  Theorem obs_insufficient : UnrepW XReach beta QT -> ~ ObsSufficient.
  Proof. intros U S. apply (unrepw_not_expressible XReach beta QT U). apply obs_sufficient_expressible, S. Qed.

  Theorem canonical_witness : ObsSufficient -> forall t, XReach t -> (QT t <-> DiaW XReach beta QT (beta t)).
  Proof.
    intros S t Rt. apply obs_sufficient_iff in S. split.
    - intros Q. exists t. auto.
    - intros (u & Ru & E & Qu). exact (proj1 (S u t Ru Rt E) Qu).
  Qed.

  Theorem witness_unique (QO1 QO2 : O -> Prop) :
    (forall t, XReach t -> (QT t <-> QO1 (beta t))) -> (forall t, XReach t -> (QT t <-> QO2 (beta t))) ->
    forall o, Img XReach beta o -> (QO1 o <-> QO2 o).
  Proof. intros H1 H2 o (t & Rt & <-). rewrite <- H1, <- H2 by exact Rt. reflexivity. Qed.
End Suff.

(** Reachability matters: on [true] only, a constant observation is
    sufficient for [b = true]; on all of [bool] it is not. *)
Theorem reach_matters :
  ObsSufficient bool unit (fun b => b = true) (fun _ => tt) (fun b => b = true) /\
  ~ ObsSufficient bool unit (fun _ => True) (fun _ => tt) (fun b => b = true).
Proof.
  split.
  - exists (fun _ => True). intros t Rt. split; [intros _; exact Logic.I|intros _; exact Rt].
  - apply obs_insufficient. exists true, false. repeat split; discriminate.
Qed.

(** ** MT44: refinement *)
Section Refine.
  Variables (T O1 O2 : Type) (XReach : T -> Prop) (beta1 : T -> O1) (beta2 : T -> O2) (QT : T -> Prop).

  Theorem refine_sufficient :
    (forall t1 t2, XReach t1 -> XReach t2 -> beta1 t1 = beta1 t2 -> beta2 t1 = beta2 t2) ->
    ObsSufficient T O2 XReach beta2 QT -> ObsSufficient T O1 XReach beta1 QT.
  Proof.
    intros K S. apply obs_sufficient_iff. apply obs_sufficient_iff in S.
    intros u v Ru Rv E. exact (S u v Ru Rv (K u v Ru Rv E)).
  Qed.

  Theorem factor_sufficient (g : O1 -> O2) : (forall t, XReach t -> beta2 t = g (beta1 t)) ->
    ObsSufficient T O2 XReach beta2 QT -> ObsSufficient T O1 XReach beta1 QT.
  Proof.
    intros G. apply refine_sufficient. intros t1 t2 R1 R2 E. rewrite (G t1 R1), (G t2 R2), E. reflexivity.
  Qed.
End Refine.

Theorem coarsen_breaks :
  ObsSufficient bool bool (fun _ => True) (fun b => b) (fun b => b = true) /\
  ~ ObsSufficient bool unit (fun _ => True) (fun _ => tt) (fun b => b = true).
Proof.
  split; [exists (fun b => b = true); intros t _; reflexivity|exact (proj2 reach_matters)].
Qed.

(** ** MT45: three stages *)
Section Stages.
  Variables (T O A : Type) (XReach : T -> Prop) (beta : T -> O) (QT : T -> Prop).
  Variables (alpha : O -> A) (SDsafe : A -> Prop).

  Definition SDCorrect : Prop := forall t, XReach t -> (QT t <-> SDsafe (alpha (beta t))).
  Definition AlphaKeeps (QO : O -> Prop) : Prop :=
    exists F : A -> Prop, forall o, Img XReach beta o -> (QO o <-> F (alpha o)).
  Definition SDMatches (QO : O -> Prop) : Prop := forall o, Img XReach beta o -> (QO o <-> SDsafe (alpha o)).

  Theorem sd_correct_iff :
    SDCorrect <-> exists QO, (forall t, XReach t -> (QT t <-> QO (beta t))) /\ SDMatches QO.
  Proof.
    split.
    - intros H. exists (fun o => SDsafe (alpha o)). split; [exact H|intros o _; reflexivity].
    - intros (QO & H1 & H3) t Rt. rewrite (H1 t Rt). apply H3. exists t. auto.
  Qed.

  Theorem matches_keeps QO : SDMatches QO -> AlphaKeeps QO.
  Proof. intros H. exists SDsafe. exact H. Qed.

  Theorem correct_stages : SDCorrect -> ObsSufficient T O XReach beta QT /\
    exists QO, (forall t, XReach t -> (QT t <-> QO (beta t))) /\ AlphaKeeps QO /\ SDMatches QO.
  Proof.
    intros H. destruct (proj1 sd_correct_iff H) as (QO & H1 & H3). split; [exists QO; exact H1|].
    exists QO. split; [exact H1|split; [exact (matches_keeps QO H3)|exact H3]].
  Qed.
End Stages.

Theorem stage1_blocks (T O : Type) (XReach : T -> Prop) (beta : T -> O) (QT : T -> Prop) :
  ~ ObsSufficient T O XReach beta QT -> forall (A : Type) (alpha : O -> A) (SDsafe : A -> Prop),
  ~ SDCorrect T O A XReach beta QT alpha SDsafe.
Proof. intros N A alpha SDsafe H. apply N. exact (proj1 (correct_stages T O A XReach beta QT alpha SDsafe H)). Qed.

Theorem stage2_blocks (T O A : Type) (XReach : T -> Prop) (beta : T -> O) (QT : T -> Prop) (alpha : O -> A) :
  (exists t1 t2, XReach t1 /\ XReach t2 /\ alpha (beta t1) = alpha (beta t2) /\ QT t1 /\ ~ QT t2) ->
  forall SDsafe : A -> Prop, ~ SDCorrect T O A XReach beta QT alpha SDsafe.
Proof.
  intros (t1 & t2 & R1 & R2 & E & Q1 & N2) SDsafe H. apply N2. apply (H t2 R2). rewrite <- E. apply (H t1 R1). exact Q1.
Qed.

(** One failure per stage, for the criterion [b = true] on [bool]. *)
Theorem three_failures :
  (~ ObsSufficient bool unit (fun _ => True) (fun _ => tt) (fun b => b = true)) /\
  (ObsSufficient bool bool (fun _ => True) (fun b => b) (fun b => b = true) /\
   forall SDsafe : unit -> Prop, ~ SDCorrect bool bool unit (fun _ => True) (fun b => b) (fun b => b = true) (fun _ => tt) SDsafe) /\
  (AlphaKeeps bool bool bool (fun _ => True) (fun b => b) (fun b => b) (fun b => b = true) /\
   ~ SDCorrect bool bool bool (fun _ => True) (fun b => b) (fun b => b = true) (fun b => b) (fun b => b = false) /\
   SDCorrect bool bool bool (fun _ => True) (fun b => b) (fun b => b = true) (fun b => b) (fun b => b = true)).
Proof.
  split; [exact (proj2 reach_matters)|split; [split|]].
  - exact (proj1 coarsen_breaks).
  - apply stage2_blocks. exists true, false. repeat split; discriminate.
  - split; [exists (fun b => b = true); intros o _; reflexivity|split].
    + intros H. pose proof (proj1 (H true Logic.I) eq_refl) as E. discriminate E.
    + intros t _. reflexivity.
Qed.
