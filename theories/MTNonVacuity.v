(** * MT09 (file MTNonVacuity): non-vacuity and degenerate models

    Each degenerate case makes (part of) the central question true for a
    reason that has nothing to do with HTTP security:

    | case | result |
    | NV1 empty implementation space | [nv1_expressive]: every Profile space, even an empty one, is expressive |
    | NV2 no legal context of positive arity | [nv2_central]: the central question holds |
    | NV3 no executions | [nv3_central]: the central question holds on [unotr] |
    | NV4 constant observation | [nv4_trivial]: the criterion is constant on reachable observations |
    | NV5 constant criterion | [nv5_true]: a constant SD and the constant decider [true] are adequate and correct; [nv5_false]: a constant SD is adequate |
    | NV6 verdict carried by the code | [nv6_oracle]: annotating codes with the verdict gives a sound, complete, decided presentation (with excluded middle); [nv6_blocked]: if its validity is decidable, so is the original question |
    | NV7 shrinking the domain | [nv7_central]: the empty restriction of every universe satisfies the central question; [restrict_central]: restricting never makes it harder |

    Constraints that exclude them:
    - [nontrivial_excludes]: the universe-level non-triviality of the
      criterion ([MTUniverse.CritNonTrivial]: some legal composition is
      safe and has a trace, some legal composition has a violating trace)
      excludes NV1–NV5 at once.  It does not ask any single system to have
      both safe and unsafe behaviour.
    - NV6 is excluded by [Admissible]'s decidable validity
      ([nv6_blocked]); that the codes are written without the verdict is
      a construction constraint, not an extensional one.  NV6b, the
      verdict in the code *type* (a dependent pair, validity [True]), is
      not excluded: MTSemanticStrength ([sigpres], [cq_iff_logical],
      [lem_central]) shows that the semantic question is pointwise
      excluded middle on [ISafe].  Only the effective question
      (MTEffective, first-order code types) excludes it.
    - NV7 is excluded by fixing the domain with the universe, before the
      candidates: [CentralQuestion] takes the universe as its argument.
      A restricted universe is a different question, and a result on it
      can be valuable: [toy_restricted_safe] proves every composition
      safe on a restricted, non-empty domain of [MTToy], which is a
      theorem about that domain, not a vacuity. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import PFLogic MTUniverse MTSemantics MTObservation MTContext MTCriterion
  MTExpressiveness MTAdequacy MTDecision MTCentral MTToy.
Import ListNotations.

(** ** NV1 *)
Theorem nv1_expressive (U : Universe) (PS : ProfileSpace U) :
  (forall i, ~ InDom U i) -> Expressive (PS := PS).
Proof.
  intros N. exists (fun _ _ => False). split; [intros i D; contradiction (N i D)|split].
  - intros i p [].
  - intros C cs ps e L. destruct (legal_nonempty U C cs e L) as (i & _ & D). contradiction (N i D).
Qed.

(** ** An empty Profile space, for NV2 and NV7 *)
Section Empty.
  Variable U : Universe.

  (** No profile trace; [ip] says whether the single profile is in the
      space. *)
  Variable ip : Prop.
  Definition pempty : ProfileSpace U :=
    Build_ProfileSpace U unit (fun _ => ip) Empty_set (fun _ _ _ _ => False) (fun t => match t with end).

  Definition prempty : Pres U pempty :=
    Build_Pres U pempty Empty_set (fun _ => False)
      (fun x => match x with end) (fun x => match x with end) (fun x => match x with end).

  Lemma pempty_no_reach o : ~ PReach (PS := pempty) o.
  Proof. intros (C & ps & e & _ & (t & _)). destruct t. Qed.

  Theorem pempty_adequate (SD : SecDef U) : Adequate pempty SD.
  Proof. split; intros o R; contradiction (pempty_no_reach o R). Qed.

  Theorem prempty_decidable (SD : SecDef U) (D : Code prempty -> bool) : Decidable SD prempty D.
  Proof. intros []. Qed.
End Empty.

(** ** NV2 *)
Theorem nv2_central (U : Universe) :
  (forall C, LegalCtx U C -> 1 <= arity U C -> False) -> CentralQuestion U.
Proof.
  intros N. exists (pempty U True), oracle, (prempty U True), (fun _ => true). split; [|split; [|split]].
  - split.
    + intros [].
    + intros C ps e (Lc & A & _). contradiction (N C Lc A).
    + exists (fun _ => false). intros [].
  - exists (fun _ _ => True). split; [intros i _; exists tt; exact Logic.I|split].
    + intros i p _ _. exact Logic.I.
    + intros C cs ps e (Lc & A & _). contradiction (N C Lc A).
  - apply pempty_adequate.
  - apply prempty_decidable.
Qed.

(** ** NV3: no executions *)
Definition unotr : Universe := {|
  Impl := bool; InDom := fun _ => True;
  Env := unit; EnvOK := fun _ => True;
  Ctx := nat; arity := fun n => n; LegalCtx := fun _ => True;
  ITr := bool; IExec := fun _ _ _ _ => False;
  Ob := bool; obsI := fun t => t;
  Crit := fun o => o = true
|}.

Definition pnotr : ProfileSpace unotr :=
  Build_ProfileSpace unotr unit (fun _ => True) bool (fun _ _ _ _ => False) (fun t => t).

Definition prnotr : Pres unotr pnotr :=
  Build_Pres unotr pnotr (nat * list unit) (fun x => 1 <= fst x /\ length (snd x) = fst x)
    fst snd (fun _ => tt).

Theorem nv3_central : CentralQuestion unotr /\ ~ CritNonTrivial (U := unotr).
Proof.
  split.
  - exists pnotr, oracle, prnotr, (fun _ => true). split; [|split; [|split]].
    + split.
      * intros (n, ps) (A & L). refine (conj Logic.I (conj A (conj L (conj _ Logic.I)))).
        apply Forall_forall. intros. exact Logic.I.
      * intros C ps [] (_ & A & L & _). exists (C, ps). cbn. auto.
      * exists (fun x => (1 <=? fst x) && (length (snd x) =? fst x)). intros (n, ps). cbn [fst snd Valid prnotr].
        rewrite andb_true_iff, Nat.leb_le, Nat.eqb_eq. reflexivity.
    + exists (fun _ _ => True). split; [intros i _; exists tt; exact Logic.I|split].
      * intros i p _ _. exact Logic.I.
      * intros C cs ps e _ _ o. split; intros (t & T & _); destruct T.
    + split; intros o (C & ps & e & _ & (t & T & _)); destruct T.
    + intros x _. split; [intros _ t T; destruct T|reflexivity].
  - intros ((C & cs & e & t & _ & T & _) & _). exact T.
Qed.

(** ** NV4: constant observations *)
Theorem nv4_trivial (U : Universe) :
  (forall t1 t2 : ITr U, obsI U t1 = obsI U t2) -> ~ CritNonTrivial (U := U).
Proof.
  intros K H. destruct (nontrivial_separates U H) as (o1 & o2 & (C & cs & e & _ & (t1 & _ & <-)) &
    (C' & cs' & e' & _ & (t2 & _ & <-)) & Q1 & Q2).
  apply Q2. rewrite <- (K t1 t2). exact Q1.
Qed.

(** ** NV5: constant criterion *)
Definition sd_true (U : Universe) : SecDef U := {| OSD := unit; alpha := fun _ => tt; SDsafe := fun _ => True |}.
Definition sd_false (U : Universe) : SecDef U := {| OSD := unit; alpha := fun _ => tt; SDsafe := fun _ => False |}.

Theorem nv5_true (U : Universe) (PS : ProfileSpace U) (pr : Pres U PS) :
  (forall o, Crit U o) -> Adequate PS (sd_true U) /\ Decidable (sd_true U) pr (fun _ => true) /\ ~ CritNonTrivial (U := U).
Proof.
  intros H. split; [|split].
  - split; intros o _ _; [exact (H o)|exact Logic.I].
  - intros x _. split; [intros _ t _; exact Logic.I|reflexivity].
  - intros (_ & (C & cs & e & _ & (t & _ & N))). exact (N (H _)).
Qed.

Theorem nv5_false (U : Universe) (PS : ProfileSpace U) :
  (forall o, ~ Crit U o) -> Adequate PS (sd_false U) /\ ~ CritNonTrivial (U := U).
Proof.
  intros H. split.
  - split; intros o _ X; [destruct X|exact (H o X)].
  - intros ((C & cs & e & t & _ & T & S) & _). exact (H _ (S t T)).
Qed.

(** ** NV6: the verdict in the code *)
Section NV6.
  Variables (U : Universe) (PS : ProfileSpace U) (SD : SecDef U) (pr : Pres U PS).

  Definition annot : Pres U PS :=
    Build_Pres U PS (Code pr * bool)
      (fun x => Valid pr (fst x) /\ (snd x = true <-> SafeCode SD (fst x)))
      (fun x => dctx pr (fst x)) (fun x => dprof pr (fst x)) (fun x => denv pr (fst x)).

  Theorem nv6_oracle (XM : LEM) :
    PresSound pr -> PresComplete pr ->
    PresSound annot /\ PresComplete annot /\ Decidable SD annot snd.
  Proof.
    intros S Cp. split; [|split].
    - intros (x, b) (V & _). exact (S x V).
    - intros C ps e L. destruct (Cp C ps e L) as (x & V & E).
      destruct (XM (SafeCode SD x)) as [H|H].
      + exists (x, true). cbn. split; [split; [exact V|split; auto]|exact E].
      + exists (x, false). cbn. split; [split; [exact V|split; [discriminate|intros X; contradiction]]|exact E].
    - intros (x, b) (V & E). exact E.
  Qed.

  Theorem nv6_blocked : ValidDec annot -> exists D, Decidable SD pr D.
  Proof.
    intros (vd & H). exists (fun x => vd (x, true)). intros x V. rewrite H. cbn. split.
    - intros (_ & E). apply E. reflexivity.
    - intros S. split; [exact V|split; auto].
  Qed.
End NV6.

(** ** NV7: shrinking the domain *)
Theorem nv7_central (U : Universe) : CentralQuestion (restrict U (fun _ => False)).
Proof.
  exists (pempty _ False), oracle, (prempty _ False), (fun _ => true). split; [|split; [|split]].
  - split.
    + intros [].
    + intros C ps e (_ & A & E & F & _). destruct ps as [|p ps].
      * cbn in E, A. rewrite <- E in A. inversion A.
      * inversion F. contradiction.
    + exists (fun _ => false). intros [].
  - apply nv1_expressive. intros i (_ & F). exact F.
  - apply pempty_adequate.
  - apply prempty_decidable.
Qed.

(** Restricting the domain never makes the question harder: the same
    candidates serve. *)
Section Restrict.
  Variables (U : Universe) (W : Impl U -> Prop).

  Definition prestrict (PS : ProfileSpace U) : ProfileSpace (restrict U W) :=
    Build_ProfileSpace (restrict U W) (Prof PS) (InP PS) (PTr PS) (PExec PS) (obsP PS).
  Definition sdrestrict (SD : SecDef U) : SecDef (restrict U W) :=
    Build_SecDef (restrict U W) (OSD SD) (alpha SD) (SDsafe SD).
  Definition prrestrict {PS : ProfileSpace U} (pr : Pres U PS) : Pres (restrict U W) (prestrict PS) :=
    Build_Pres (restrict U W) (prestrict PS) (Code pr) (Valid pr) (dctx pr) (dprof pr) (denv pr).

  Theorem restrict_central : CentralQuestion U -> CentralQuestion (restrict U W).
  Proof.
    intros (PS & SD & pr & D & Ad & (R & T & (DP & X)) & (Sd & Cp) & Dc).
    exists (prestrict PS), (sdrestrict SD), (prrestrict pr), D. split; [|split; [|split]].
    - destruct Ad as [As Ac [vd Vd]]. split.
      + exact As.
      + exact Ac.
      + exists vd. exact Vd.
    - exists R. split; [intros i (Di & _); exact (T i Di)|split].
      + intros i p Rp (Di & _). exact (DP i p Rp Di).
      + intros C cs ps e L F. exact (X C cs ps e (legal_restrict U W C cs e L) F).
    - split; [exact Sd|exact Cp].
    - exact Dc.
  Qed.
End Restrict.

(** ** What universe-level non-triviality excludes *)
Theorem nontrivial_excludes (U : Universe) : CritNonTrivial (U := U) ->
  (exists i, InDom U i) /\
  (exists C, LegalCtx U C /\ 1 <= arity U C) /\
  (exists C cs e t, LegalI C cs e /\ IExec U C cs e t) /\
  ~ (forall t1 t2 : ITr U, obsI U t1 = obsI U t2) /\
  (exists o, IReach o /\ Crit U o) /\ (exists o, IReach o /\ ~ Crit U o).
Proof.
  intros H. destruct (nontrivial_nonempty U H) as [Hd Hc He Ht].
  destruct (nontrivial_separates U H) as (o1 & o2 & R1 & R2 & C1 & C2).
  split; [exact Hd|split; [exact Hc|split; [exact Ht|split]]].
  - intros K. exact (nv4_trivial U K H).
  - split; [exists o1|exists o2]; auto.
Qed.

(** ** A restricted-domain theorem that is not a vacuity *)
Definition picks_true (i : timpl) : Prop := pick i = true.

Theorem toy_restricted_safe :
  NonEmpty (restrict toyU picks_true) /\
  forall C cs e, @LegalI (restrict toyU picks_true) C cs e -> @ISafe (restrict toyU picks_true) C cs e.
Proof.
  split.
  - assert (L : @LegalI (restrict toyU picks_true) 1 [TI true 0] [true]).
    { refine (conj Logic.I (conj (le_n 1) (conj eq_refl (conj _ Logic.I)))). repeat constructor. }
    constructor.
    + exists (TI true 0). split; [exact Logic.I|reflexivity].
    + exists 1. split; [exact Logic.I|exact (le_n 1)].
    + exists [true]. exact Logic.I.
    + exists 1, [TI true 0], [true], (itable [TI true 0] [true]). split; [exact L|reflexivity].
  - intros C cs e (_ & _ & _ & F & _) t T. cbn in T. subst t. cbn.
    unfold toy_crit, itable. rewrite map_map. apply Forall_forall. intros row Ir.
    apply in_map_iff in Ir. destruct Ir as (m & <- & _). rewrite map_map.
    assert (A : forall a, In a (map (fun x => interp (pick x) m) cs) -> a = true).
    { intros a Ia. apply in_map_iff in Ia. destruct Ia as (i & <- & Ii).
      rewrite Forall_forall in F. destruct (F i Ii) as (_ & P). unfold interp. destruct m; [exact P|reflexivity]. }
    intros a b Ia Ib. rewrite (A a Ia), (A b Ib). reflexivity.
Qed.
