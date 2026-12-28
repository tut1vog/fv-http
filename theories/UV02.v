(** * SD-II-VI-1: an integrated HCC-X v0.2 candidate (one hop and two hops)

    A candidate only: HCC-X v0.1 is frozen and not changed.  It puts the
    registered candidates into the three layers the user set out:
    observation validity (Invalid), communication consistency (Viol),
    evidence completeness (Safe / Gap).

    One hop ([QSafe], [QViol], [QGap]):
    - consistency: [QConflict] is V-C8's [UViewC.HConflictC] (only the
      terminating connection-level 408 may differ in its body rule) or
      V-C2's [UCand.SameStartD];
    - completeness: [QComplete u] takes V-C8's [Res408C], V-C7's declared
      unconsumed requests [u] ([UClose.Unconsumed]) and V-C1's legally
      abandoned request ([UClose.Abandoned], [UClose.settle]).
    Two hops ([QTSafe], [QTViol], [QTGap], [QTIll]): V-C9's record checks
    ([UCand2.TWFV], [UCand2.TConflictV]) with V-C6's abandoned requests
    ([UCand.TCompleteR]).

    Results:
    - [samestart_conflictC], [q_conflict_C]: where the writer's record is
      complete, V-C2 adds nothing to V-C8's conflict;
    - [safe_Q], [safeC_Q], [safeA_Q], [safeU_Q], [tsafe_Q], [tsafeR_Q]:
      every safe verdict of v0.1 and of the separate candidates stays safe;
    - [qviol_violD]: every violation is a v0.1 violation or V-C2's;
      [viol_out]: a v0.1 violation leaves only through V-C8's 408;
      [qtviol_tviol], [faithful_Q], [qtsafe_not_viol]: two hops as V-C9;
    - regressions: [r_early_viol] (Gap to Viol, V-C2), [r_abandon_safe]
      (Gap to Safe, V-C1), [r_unread_safe] (Gap to Safe only with the
      declaration, V-C7), [r_head_safe] (Viol to Safe, V-C8),
      [r_two_ill] (Viol to ill-recorded, V-C9), [r_two_kept].

    Not yet here (SD-II-VI-2): V-C1, V-C6 and V-C7 still rest on record
    flags ([Aborted], the list [u]); the user asks for HF-X's execution
    facts ([HFXStatus.GivenUp], [HFXStatus.Unconsumed],
    [HFXWhole.Forsaken]) behind them.  [UViewC.MethCons] stays out of the
    validity layer until a record error and a real use of the wrong method
    are told apart (the user's ruling on F263). *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import XOne XOneDec XOneH1B UHist1 UHist1F UClose UCand UViewC.
From FvHttp Require XOneH1Ex UFaith3 UCand2 UErr2 XTwoHF UMech UFaith.
From FvHttp Require XTwo.
Import ListNotations.

(** ** One hop *)
Definition QConflict (o : hobs) : Prop := HConflictC o \/ SameStartD o.

Definition TakenQQ (u : list nat) (o : hobs) : Prop :=
  let d := xdir (hq o) in
  forall y, In y (w d) -> (exists x, In x (r d) /\ rs x = Some (wi y)) \/
    (exists k, wk y = Some k /\ (lookup (hcq o) k = Some Aborted \/ lookup (hsq o) k = Some Aborted \/ Res408C o k \/ In k u)).

Definition HFinishedQ (u : list nat) (o : hobs) : Prop :=
  let e := xone o in let ks := wkeys (rqs e) in let rd := rkeys (rqs e) in
  Closed (cq e) ks /\ Closed (cr e) ks /\
  (forall k, In k ks -> (In k rd /\ Closed (sq e) [k] /\ Closed (sr e) [k]) \/ (~ In k rd /\ (lookup (cq e) k = Some Aborted \/ Res408C o k \/ In k u))) /\
  TakenQQ u o /\ TakenR o /\
  (forall k, lookup (cr e) k = Some Ended -> exists x, In x (r (rsp e)) /\ rk x = Some k /\ hfinal (rv x) = true) /\
  bp (hq o) = None /\ bp (hr o) = None.

Definition QComp (u : list nat) (o : hobs) : Prop := Unconsumed o u /\ Evidence hfull (xone o) /\ MethFull o /\ HFinishedQ u o.
Definition QComplete (u : list nat) (o : hobs) : Prop := QComp u o \/ exists k, Abandoned o k /\ QComp u (settle o).

Definition QSafe (u : list nat) (o : hobs) : Prop := HWF o /\ ~ QConflict o /\ QComplete u o.
Definition QViol (o : hobs) : Prop := HWF o /\ QConflict o.
Definition QGap (u : list nat) (o : hobs) : Prop := HWF o /\ ~ QConflict o /\ ~ QComplete u o.

Theorem qverdicts_disjoint u o : ~ (QSafe u o /\ QViol o) /\ ~ (QSafe u o /\ QGap u o) /\ ~ (QViol o /\ QGap u o).
Proof. unfold QSafe, QViol, QGap. tauto. Qed.

(** SameStart adds nothing where the writer's record is complete. *)
Lemma samestart_conflictC o : HWF o -> bwc (hq o) = true -> SameStartD o -> HConflictC o.
Proof.
  intros W C (y & x & Y & X & F & D). pose proof (UFaith3.same_start_boundary o x y W C Y X F D) as B.
  split; [right; left; exact B|intros k _; right; left; exact B].
Qed.
Lemma q_conflict_C o : HWF o -> bwc (hq o) = true -> (QConflict o <-> HConflictC o).
Proof. intros W C. split; [intros [X|X]; [exact X|exact (samestart_conflictC o W C X)]|intros X; left; exact X]. Qed.

(** ** Embeddings of the earlier verdicts *)
Lemma finishedC_Q o : HFinishedC o -> HFinishedQ [] o.
Proof.
  intros (A & B & Cc & D & T & F & P & Q). refine (conj A (conj B (conj _ (conj _ (conj T (conj F (conj P Q))))))).
  - intros k K. destruct (Cc k K) as [X|(X & [Y|Y])]; [left; exact X|right; split; [exact X|left; exact Y]|right; split; [exact X|right; left; exact Y]].
  - intros y Y. destruct (D y Y) as [X|(k & K & [Z|[Z|Z]])]; [left; exact X|right; exists k; auto|right; exists k; auto|right; exists k; auto].
Qed.
Lemma finishedU_Q u o : HFinishedU u o -> HFinishedQ u o.
Proof.
  intros (A & B & Cc & D & T & F & P & Q). refine (conj A (conj B (conj _ (conj _ (conj T (conj F (conj P Q))))))).
  - intros k K. destruct (Cc k K) as [X|(X & [Y|[Y|Y]])]; [left; exact X|right; split; [exact X|left; exact Y]|right; split; [exact X|right; left; exact (res408_C o k Y)]|right; split; [exact X|right; right; exact Y]].
  - intros y Y. destruct (D y Y) as [X|(k & K & [Z|[Z|[Z|Z]]])]; [left; exact X|right; exists k; auto|right; exists k; auto|right; exists k; split; [exact K|right; right; left; exact (res408_C o k Z)]|right; exists k; auto].
Qed.
Lemma completeC_Q o : HCompleteC o -> QComp [] o.
Proof. intros (E & M & F). split; [intros k []|split; [exact E|split; [exact M|exact (finishedC_Q o F)]]]. Qed.
Lemma complete_Q o : HComplete o -> QComp [] o.
Proof. intros C. exact (completeC_Q o (complete_C o C)). Qed.

Lemma evidence_bwc o : Evidence hfull (xone o) -> bwc (hq o) = true.
Proof. intros (_ & (C & _) & _). exact C. Qed.

Theorem safe_Q o : HSafe o -> QSafe [] o.
Proof.
  intros S. destruct (safe_safeC o S) as (W & N & C). pose proof (completeC_Q o C) as Q.
  split; [exact W|split; [|left; exact Q]]. destruct Q as (_ & E & _). rewrite (q_conflict_C o W (evidence_bwc o E)). exact N.
Qed.

Theorem safeC_Q o : HSafeC o -> QSafe [] o.
Proof.
  intros (W & N & C). pose proof (completeC_Q o C) as Q.
  split; [exact W|split; [|left; exact Q]]. destruct Q as (_ & E & _). rewrite (q_conflict_C o W (evidence_bwc o E)). exact N.
Qed.

Theorem safeU_Q u o : HSafeU u o -> QSafe u o.
Proof.
  intros (W & N & U & E & M & F). split; [exact W|split; [|left; exact (conj U (conj E (conj M (finishedU_Q u o F))))]].
  rewrite (q_conflict_C o W (evidence_bwc o E)). intros X. exact (N (conflictC_conflict o X)).
Qed.

Theorem safeA_Q o : HSafeA o -> QSafe [] o.
Proof.
  intros (W & N & [C|(k & A & C)]); [exact (safe_Q o (conj W (conj N C)))|].
  pose proof (complete_Q _ C) as Q. split; [exact W|split; [|right; exists k; exact (conj A Q)]].
  destruct Q as (_ & E & _). rewrite (q_conflict_C o W (evidence_bwc (settle o) E)). intros X. exact (N (conflictC_conflict o X)).
Qed.

(** ** What changes *)
Theorem qviol_violD o : QViol o -> HViolD o.
Proof. intros (W & [C|S]); [exact (conj W (or_introl (conflictC_conflict o C)))|exact (conj W (or_intror S))]. Qed.

(** The only way out of a v0.1 violation is V-C8's connection-level 408. *)
Theorem viol_out o : HViol o -> ~ QViol o -> ~ (forall k, Res408C o k -> HConflict0 (strip o)).
Proof. intros (W & C & _) N S. apply N. split; [exact W|left; exact (conj C S)]. Qed.

(** ** Regressions *)
Theorem r_early_viol : HGap o_early /\ QViol o_early.
Proof. destruct early_violD as (G & W & [C|S]); [destruct G as (_ & N & _); contradiction|split; [exact G|exact (conj W (or_intror S))]]. Qed.

Theorem r_abandon_safe : HGap (XOneH1Ex.early 0 10) /\ QSafe [] (XOneH1Ex.early 0 10).
Proof.
  destruct early_safeA as (S & N). split; [|exact (safeA_Q _ S)].
  destruct S as (W & C & _). split; [exact W|split; [exact C|intros X; exact (N (conj W (conj C X)))]].
Qed.

Theorem r_unread_safe : HGap sent_unread /\ QSafe [0] sent_unread /\ ~ QSafe [] sent_unread.
Proof.
  destruct sent_unread_safeU as (G & N & S). split; [exact G|split; [exact (safeU_Q _ _ S)|]].
  intros (W & Nq & [(U & E & M & F)|(k & A & _)]).
  - destruct F as (_ & _ & _ & T & _). destruct (T (Wr (0, 0) (Some 0) XOneH1Ex.qa)) as [(x & X & _)|(k & K & R)].
    + cbn. left. reflexivity.
    + cbn in X. destruct X.
    + cbn in K. injection K as <-. destruct R as [R|[R|[R|[]]]]; [cbn in R; discriminate R|cbn in R; discriminate R|].
      destruct R as (pre & z & _ & _ & E1 & _). destruct pre; discriminate E1.
  - destruct A as (pre & y & p & _ & _ & P & _). discriminate P.
Qed.

Theorem r_head_safe : HViol UViewC.o_head /\ QSafe [] UViewC.o_head.
Proof. destruct head_viol_safe as (_ & _ & V & S). split; [exact V|exact (safeC_Q _ S)]. Qed.

(** ** Two hops: V-C9's record checks with V-C6's abandoned requests *)
Section Two.
  Context {HA HB VA VB : Type} (J : XTwo.judge HA HB VA VB).

  Definition QTSafe t := UCand2.TWFV J t /\ ~ UCand2.TConflictV J t /\ UCand.TCompleteR J t.
  Definition QTViol t := UCand2.TWFV J t /\ UCand2.TConflictV J t.
  Definition QTGap t := UCand2.TWFV J t /\ ~ UCand2.TConflictV J t /\ ~ UCand.TCompleteR J t.
  Definition QTIll t := ~ UCand2.TWFV J t.

  Theorem qtverdicts_disjoint t : ~ (QTSafe t /\ QTViol t) /\ ~ (QTSafe t /\ QTGap t) /\ ~ (QTViol t /\ QTGap t) /\
    ~ (QTSafe t /\ QTIll t) /\ ~ (QTViol t /\ QTIll t) /\ ~ (QTGap t /\ QTIll t).
  Proof. unfold QTSafe, QTViol, QTGap, QTIll. tauto. Qed.

  Theorem tsafeR_Q t : UCand.TSafeR J t -> QTSafe t.
  Proof.
    intros (W & N & C). split; [|split; [|exact C]].
    - split; [exact W|split; intros X; apply N; unfold XTwo.TConflict; tauto].
    - intros X. exact (N (UCand2.conflictV_conflict J t X)).
  Qed.
  Theorem tsafe_Q t : XTwo.TSafe J t -> QTSafe t.
  Proof. intros S. exact (tsafeR_Q t (UCand.tsafe_tsafeR J t S)). Qed.

  Theorem qtviol_tviol t : QTViol t -> XTwo.TViol J t.
  Proof. intros V. exact (UCand2.tviolV_tviol J t V). Qed.
  Theorem faithful_Q t p : UErr2.Physical p -> UErr2.FaithfulP J t p -> (XTwo.TViol J t <-> QTViol t).
  Proof. intros P F. exact (UCand2.faithful_same J t p P F). Qed.
  Theorem qtsafe_not_viol t : XTwo.TViol J t -> ~ QTSafe t.
  Proof. intros V (W & N & _). apply N. destruct W as (_ & U & D). exact (UCand2.conflict_V J t U D (proj2 V)). Qed.
End Two.

Theorem r_two_ill : XTwo.TViol XTwoHF.J21 UMech.t30 /\ QTIll XTwoHF.J21 UMech.t30 /\ UCand2.TConflictV XTwoHF.J21 UMech.t30.
Proof. destruct UCand2.mixed_kept as (_ & _ & N & _ & _ & C). split; [exact (proj1 UCand2.m30_changes)|split; [exact N|exact C]]. Qed.

Theorem r_two_kept : QTViol XTwoHF.J21 (UFaith.ftwo UMech.va30 75 UMech.req30 (nth 0 UMech.rd30 UMech.dreq)).
Proof. exact UCand2.f30_kept. Qed.
