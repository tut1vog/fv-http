(** * JDC05, JDC08, JDC10 (file JCBound): T2, a verdict from two bounds on what a system can do

    A system is the set [U] of its executions, and its question is
    [JDSystem.Can Q U]: can the violation happen.  T2 does not claim to know
    [U].  Its knowledge is a pair of sets of observations: [lo], behaviours
    shown to occur, and [hi], behaviours not excluded ([Fits]).  Its verdict
    has three values ([Says]): the violation can happen if [lo] has one, it
    cannot if [hi] has none, and otherwise the verdict is open.

    - [t2_sound]: both definite verdicts are right, for every system
      that fits, if the observation is sufficient on single executions.
    - [t2_best]: no rule that is right on every system that fits says more:
      where it answers yes, [lo] has a violation; where it answers no, [hi]
      has none.  [open_forced]: when T2 is open, two systems fit and
      differ, so the open verdict is not a defect of the rule.
    - [t2_mono]: better bounds keep every definite verdict.
    - JD-F15, which systems count.  [t2_best] lets the smallest and the
      largest system that fit be systems.  [best_in]: so it holds in any
      class [Adm] of systems that contains both.  If a unit must have an execution
      (docs/jd-v1.md, RQ-04), the smallest one counts when [lo] is not empty
      ([best_nonempty]).  When [lo] is empty it does not: [empty_lo_gap],
      T2 is open and every nonempty system that fits violates;
      [best_empty_lo]: then a right rule may say yes only if no observation of
      [hi] is without violation, and [judge_ne], [judge_ne_sound],
      [judge_ne_best] are the rule for listed bounds.  [class_matters]: a
      class with a further constraint can settle what T2 leaves open.
    - One bound alone, on D1: [upper_never_yes] (a rule that sees only [hi]
      and is right never says yes, unless every observation in [hi]
      violates) and [lower_never_no] (a rule that sees only [lo] never says no).
      Refinement of an implementation by a Profile is the first case.
      [upper_same]: two states of knowledge with one [hi] and different
      best verdicts.
    - [t2_listed]: over listed bounds the verdict is a closed function, here
      on the observation of T1.

    Joining two components (JDC03, JDC10).  A writer is a set of chunk
    lists, a reader a relation from the bytes to what it takes: it never
    receives the writer's boundaries.  [joint] is the system they form.  Each
    side is abstracted by itself, with a key of the bytes they share.
    - [join_over]: the join of the two abstractions contains the image;
    - [join_exact]: it is the image when what the reader takes depends on
      the bytes only through the key ([Keyed]);
    - [join_spurious]: with a key that forgets the bytes, two components
      whose system violates neither target have a join that violates both.
      So the information T1 needs to judge one execution is not enough to
      build the executions from components.

    The general guarantees of two bounds are JD26; this file treats them as
    a candidate.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes PSRealize MTSufficiency MTSystem JDDomain JDProfile JDSystem JCOrder JCLocal.
Import ListNotations.

Inductive ans := Yes | No | Open.

Section Bounds.
  Context {T O : Type}.
  Variables (W : T -> Prop) (alpha : T -> O) (Q : T -> Prop) (QO : O -> Prop).

  Definition Fits (lo hi : O -> Prop) (U : T -> Prop) : Prop :=
    (forall x, U x -> W x) /\ (forall o, lo o -> image alpha U o) /\ (forall o, image alpha U o -> hi o).

  Definition Says (lo hi : O -> Prop) (v : ans) : Prop :=
    match v with Yes => Can QO lo | No => ~ Can QO hi | Open => ~ Can QO lo /\ Can QO hi end.

  (** A verdict that is right for the system [U]. *)
  Definition True_of (v : ans) (U : T -> Prop) : Prop := match v with Yes => Can Q U | No => ~ Can Q U | Open => True end.

  Hypothesis HQ : forall x, W x -> (Q x <-> QO (alpha x)).

  Theorem t2_sound lo hi U v : Fits lo hi U -> Says lo hi v -> True_of v U.
  Proof.
    intros (I & L & H) S. destruct v; cbn in *; [| |exact Logic.I].
    - destruct S as (o & Lo & Qo). destruct (L o Lo) as (x & Ux & <-). exists x. split; [exact Ux|apply HQ; auto].
    - intros (x & Ux & Qx). apply S. exists (alpha x). split; [apply H; exists x; auto|apply HQ; auto].
  Qed.

  (** The largest and the smallest system that fit. *)
  Definition pull (S : O -> Prop) : T -> Prop := fun x => W x /\ S (alpha x).

  Lemma can_pull S : (forall o, S o -> image alpha W o) -> (Can Q (pull S) <-> Can QO S).
  Proof.
    intros R. split.
    - intros (x & (Wx & Sx) & Qx). exists (alpha x). split; [exact Sx|apply HQ; auto].
    - intros (o & So & Qo). destruct (R o So) as (x & Wx & <-). exists x. split; [split; assumption|apply HQ; auto].
  Qed.

  Lemma pull_fits lo hi S : (forall o, S o -> image alpha W o) -> (forall o, lo o -> S o) -> (forall o, S o -> hi o) -> Fits lo hi (pull S).
  Proof.
    intros R L H. split; [intros x (Wx & _); exact Wx|]. split.
    - intros o Lo. destruct (R o (L o Lo)) as (x & Wx & <-). exists x. split; [split; auto|reflexivity].
    - intros o (x & (_ & Sx) & <-). auto.
  Qed.

  Section Best.
    Variables lo hi : O -> Prop.
    Hypothesis Hin : forall o, hi o -> image alpha W o.
    Hypothesis Hle : forall o, lo o -> hi o.

    Theorem t2_best v : (forall U, Fits lo hi U -> True_of v U) -> v <> Open -> Says lo hi v.
    Proof.
      intros R N. destruct v; cbn; [| |congruence].
      - apply (can_pull lo); [auto|]. apply (R (pull lo)), pull_fits; auto.
      - intros C. apply (R (pull hi)); [apply pull_fits; auto|]. apply can_pull; auto.
    Qed.

    Theorem open_forced : Says lo hi Open -> (Fits lo hi (pull hi) /\ Can Q (pull hi)) /\ (Fits lo hi (pull lo) /\ ~ Can Q (pull lo)).
    Proof.
      intros (N & C). split; (split; [apply pull_fits; auto|]); [apply can_pull; auto|]. intros X. apply N, (can_pull lo); auto.
    Qed.
  End Best.

  (** *** JD-F15: a class of systems *)
  Definition RightIn (Adm : (T -> Prop) -> Prop) (lo hi : O -> Prop) (v : ans) : Prop :=
    forall U, Adm U -> Fits lo hi U -> True_of v U.
  Definition Nonempty (U : T -> Prop) : Prop := exists x, U x.

  Section InClass.
    Variables lo hi : O -> Prop.
    Hypothesis Hin : forall o, hi o -> image alpha W o.
    Hypothesis Hle : forall o, lo o -> hi o.

    Theorem best_in (Adm : (T -> Prop) -> Prop) v : Adm (pull lo) -> Adm (pull hi) -> RightIn Adm lo hi v -> v <> Open -> Says lo hi v.
    Proof.
      intros Al Ah R N. destruct v; cbn; [| |congruence].
      - apply (can_pull lo); [auto|]. apply (R (pull lo) Al), pull_fits; auto.
      - intros C. apply (R (pull hi) Ah); [apply pull_fits; auto|]. apply can_pull; auto.
    Qed.

    Theorem best_nonempty v : (exists o, lo o) -> RightIn Nonempty lo hi v -> v <> Open -> Says lo hi v.
    Proof.
      intros (o & Lo). destruct (Hin o (Hle o Lo)) as (x & Wx & <-). apply best_in; exists x; split; auto.
    Qed.

    Theorem best_empty_lo : (forall o, ~ lo o) -> RightIn Nonempty lo hi Yes -> forall o, hi o -> ~ ~ QO o.
    Proof.
      intros E R o Ho N. destruct (Hin o Ho) as (x & Wx & <-). destruct (R (fun y => y = x)) as (y & -> & Qx).
      - exists x. reflexivity.
      - split; [intros y ->; exact Wx|]. split; [intros o Lo; destruct (E o Lo)|]. intros o (y & -> & <-). exact Ho.
      - apply N, HQ; assumption.
    Qed.
  End InClass.

  Theorem t2_mono (lo hi lo' hi' : O -> Prop) v : (forall o, lo o -> lo' o) -> (forall o, hi' o -> hi o) -> v <> Open ->
    Says lo hi v -> Says lo' hi' v.
  Proof.
    intros L H N. destruct v; cbn; [| |congruence].
    - intros (o & Lo & Qo). exists o. auto.
    - intros X (o & Ho & Qo). apply X. exists o. auto.
  Qed.

  (** A rule that sees one bound only. *)
  Theorem upper_never_yes hi o : hi o -> image alpha W o -> ~ QO o ->
    ~ (forall U, Fits (fun _ => False) hi U -> (exists x, U x) -> True_of Yes U).
  Proof.
    intros Ho (x & Wx & <-) N R. destruct (R (fun y => y = x)) as (y & -> & Qx); [|exists x; reflexivity|apply N, HQ; assumption].
    split; [intros y ->; exact Wx|]. split; [intros ? []|]. intros o (y & -> & <-). exact Ho.
  Qed.

  Theorem lower_never_no lo x : (forall o, lo o -> image alpha W o) -> W x -> Q x ->
    ~ (forall U, Fits lo (fun _ => True) U -> True_of No U).
  Proof.
    intros R Wx Qx H. apply (H W); [|exists x; auto]. split; [auto|]. split; [exact R|auto].
  Qed.
End Bounds.

(** ** On D1 *)
(** The observation is the whole execution: nothing here is lost on one execution. *)
Theorem upper_same : let hi := fun e => e = agree \/ e = split4 in
  Says QCross (fun e => e = agree) hi Open /\ Says QEnd (fun e => e = agree) hi Open /\ Says QCross hi hi Yes /\ Says QEnd hi hi Yes.
Proof.
  destruct agree_free as (Nc & Ne). destruct split_both as (Yc & Ye). cbn.
  split; [|split; [|split]]; [split; [intros (e & -> & X); contradiction|]|split; [intros (e & -> & X); contradiction|]| |];
    exists split4; auto.
Qed.

(** *** Listed bounds, on the observation of T1 *)
Definition judge {O} (q : O -> bool) (lo hi : list O) : ans := if existsb q lo then Yes else if existsb q hi then Open else No.

Theorem t2_listed {O} (q : O -> bool) lo hi : (forall o, In o lo -> In o hi) ->
  forall v, judge q lo hi = v <-> Says (fun o => q o = true) (fun o => In o lo) (fun o => In o hi) v.
Proof.
  intros L. assert (E : forall l, existsb q l = true <-> Can (fun o => q o = true) (fun o => In o l)).
  { intros l. rewrite existsb_exists. reflexivity. }
  assert (K : Can (fun o => q o = true) (fun o => In o lo) -> Can (fun o => q o = true) (fun o => In o hi)) by (intros (o & I & Qo); exists o; auto).
  unfold judge. rewrite <- !E in K. intros v.
  destruct v; cbn; rewrite <- ?E; destruct (existsb q lo), (existsb q hi); intuition (try congruence).
Qed.

(** The rule for listed bounds when a system must have an execution. *)
Definition judge_ne {O} (q : O -> bool) (lo hi : list O) : ans :=
  match lo with [] => if forallb q hi then Yes else judge q lo hi | _ => judge q lo hi end.

Section JudgeNe.
  Context {T O : Type} (W : T -> Prop) (alpha : T -> O) (Q : T -> Prop) (q : O -> bool).
  Hypothesis HQ : forall x, W x -> (Q x <-> q (alpha x) = true).

  Theorem judge_ne_sound lo hi : (forall o, In o lo -> In o hi) ->
    RightIn W alpha Q Nonempty (fun o => In o lo) (fun o => In o hi) (judge_ne q lo hi).
  Proof.
    intros L U (x & Ux) F. assert (G : True_of Q (judge q lo hi) U) by (apply (t2_sound W alpha Q (fun o => q o = true) HQ _ _ U _ F); apply t2_listed; [exact L|reflexivity]).
    destruct lo as [|o lo]; [|exact G]. cbn [judge_ne]. destruct (forallb q hi) eqn:E; [|exact G].
    rewrite forallb_forall in E. exists x. split; [exact Ux|]. destruct F as (I & _ & H). apply HQ; [auto|]. apply E, H. exists x. auto.
  Qed.

  Theorem judge_ne_best lo hi v : (forall o, In o hi -> image alpha W o) -> (forall o, In o lo -> In o hi) -> hi <> [] ->
    RightIn W alpha Q Nonempty (fun o => In o lo) (fun o => In o hi) v -> v <> Open -> judge_ne q lo hi = v.
  Proof.
    intros Hin L Ne R N. destruct lo as [|o lo].
    - destruct hi as [|h hi]; [congruence|]. destruct v; [| |congruence]; cbn [judge_ne].
      + enough (E : forallb q (h :: hi) = true) by (rewrite E; reflexivity). apply forallb_forall. intros o I.
        pose proof (best_empty_lo W alpha Q (fun o => q o = true) HQ _ _ Hin (fun o X => X) R o I) as Hn. destruct (q o) eqn:Eq; [reflexivity|]. exfalso. apply Hn. intros X. congruence.
      + assert (S : Says (fun o => q o = true) (fun o => In o []) (fun o => In o (h :: hi)) No).
        { cbn. intros C. destruct C as (o & I & Qo). destruct (Hin o I) as (x & Wx & <-). apply (R (fun y => y = x)).
          - exists x. reflexivity.
          - split; [intros y ->; exact Wx|]. split; [intros ? []|]. intros o (y & -> & <-). exact I.
          - exists x. split; [reflexivity|apply HQ; assumption]. }
        assert (E : forallb q (h :: hi) = false).
        { cbn. destruct (q h) eqn:Eh; [|reflexivity]. exfalso. apply S. exists h. split; [left; reflexivity|exact Eh]. }
        rewrite E. apply t2_listed; [exact L|exact S].
    - cbn [judge_ne]. apply t2_listed; [exact L|].
      apply (best_nonempty W alpha Q (fun o => q o = true) HQ); auto. exists o. left. reflexivity.
  Qed.
End JudgeNe.

Theorem empty_lo_gap : let lo := fun _ : exec => False in let hi := fun e => e = split4 in
  Says QCross lo hi Open /\ RightIn Legal (fun e => e) QCross Nonempty lo hi Yes /\ judge qcrossb [] [split4] = Open /\ judge_ne qcrossb [] [split4] = Yes.
Proof.
  destruct split_both as (Yc & _). cbn. split; [split; [intros (? & [] & _)|exists split4; auto]|]. split; [|split; reflexivity].
  intros U (x & Ux) (_ & _ & F). exists x. split; [exact Ux|]. rewrite (F x (ex_intro _ x (conj Ux eq_refl))). exact Yc.
Qed.

(** Here: a system that can do [agree] can also do [split4]. *)
Theorem class_matters : let lo := fun e => e = agree in let hi := fun e => e = agree \/ e = split4 in
  let Adm := fun U : exec -> Prop => U agree -> U split4 in
  Says QCross lo hi Open /\ RightIn Legal (fun e => e) QCross Adm lo hi Yes.
Proof.
  destruct split_both as (Yc & _). cbn. split; [apply upper_same|]. intros U A (_ & L & _).
  destruct (L agree eq_refl) as (x & Ux & E). subst x. exists split4. auto.
Qed.

Corollary t2_on_t1 lo hi U : Fits Legal t1_obs (fun o => In o lo) (fun o => In o hi) U ->
  True_of QCross (judge t1_cross lo hi) U /\ True_of QEnd (judge t1_end lo hi) U.
Proof.
  intros F. assert (L : forall o, In o lo -> In o hi) by (intros o I; apply F, F, I).
  split; (eapply t2_sound; [|exact F|apply t2_listed; [exact L|reflexivity]]); intros e _; symmetry; apply t1_exact.
Qed.

(** ** Two components and the bytes they share *)
Section Join.
  Variables (Ws : list bytes -> Prop) (Rd : bytes -> list (nat * nat * nat) -> Prop).
  Context {K : Type} (key : bytes -> K).

  (** The reader receives the bytes, not the chunks. *)
  Definition joint (e : exec) : Prop := exists ws, Ws ws /\ wr e = wmsgs 0 ws /\ Rd (concat ws) (rd e).

  Definition abs_w (x : K * list (nat * nat)) : Prop := exists ws, Ws ws /\ x = (key (concat ws), wmsgs 0 ws).
  Definition abs_r (x : K * list (nat * nat)) : Prop := exists s r, Rd s r /\ x = (key s, marks r).
  Definition join (o : list (nat * nat) * list (nat * nat)) : Prop := exists k, abs_w (k, fst o) /\ abs_r (k, snd o).

  Definition Keyed : Prop := forall s s' r, key s = key s' -> Rd s r -> exists r', Rd s' r' /\ marks r' = marks r.

  Theorem join_over o : image t1_obs joint o -> join o.
  Proof.
    intros (e & (ws & I & E & R) & <-). exists (key (concat ws)). split; [exists ws; split; [exact I|]|exists (concat ws), (rd e); split; [exact R|reflexivity]].
    unfold t1_obs. cbn. rewrite E. reflexivity.
  Qed.

  Theorem join_exact : Keyed -> forall o, join o <-> image t1_obs joint o.
  Proof.
    intros H (w, m). split; [|apply join_over]. intros (k & (ws & I & E) & (s & r & R & E')). cbn in E, E'.
    injection E as -> ->. injection E' as Ek ->. destruct (H _ _ _ (eq_sym Ek) R) as (r' & R' & Em).
    exists (Ex (wmsgs 0 ws) r'). split; [exists ws; auto|]. unfold t1_obs. cbn [wr rd]. rewrite Em. reflexivity.
  Qed.
End Join.

(** Two streams: one written and read as two messages of one byte, one as one message of two. *)
Definition by2 : byte := Byte.x42.
Definition w12 (ws : list bytes) : Prop := ws = [[by1]; [by1]] \/ ws = [[by2; by2]].
Definition r12 (s : bytes) (r : list (nat * nat * nat)) : Prop :=
  (s = [by1; by1] /\ r = [(0, 1, 1); (1, 2, 2)]) \/ (s = [by2; by2] /\ r = [(0, 2, 2)]).

Theorem join_spurious :
  (forall e, joint w12 r12 e -> Legal e) /\ ~ Can QCross (joint w12 r12) /\ ~ Can QEnd (joint w12 r12) /\
  Can (fun o => t1_cross o = true) (join w12 r12 (fun _ => tt)) /\ Can (fun o => t1_end o = true) (join w12 r12 (fun _ => tt)).
Proof.
  assert (Two : forall e, joint w12 r12 e -> e = Ex [(0, 1); (1, 2)] [(0, 1, 1); (1, 2, 2)] \/ e = Ex [(0, 2)] [(0, 2, 2)]).
  { intros [w r] (ws & [-> | ->] & E & [(Es & Er)|(Es & Er)]); cbn in *; subst; try discriminate Es; auto. }
  assert (J : join w12 r12 (fun _ => tt) ([(0, 2)], [(0, 1); (1, 2)])).
  { exists tt. split; [exists [[by2; by2]]; split; [right; reflexivity|reflexivity]|].
    exists [by1; by1], [(0, 1, 1); (1, 2, 2)]. split; [left; auto|reflexivity]. }
  split; [intros e X; destruct (Two e X) as [-> | ->]; legal|].
  split; [intros (e & X & Y); destruct (Two e X) as [-> | ->]; revert Y; byb|].
  split; [intros (e & X & Y); destruct (Two e X) as [-> | ->]; revert Y; byb|].
  split; eexists; (split; [exact J|reflexivity]).
Qed.
