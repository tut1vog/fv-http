(** * MT18–MT19 (file MTMinimal): minimal representation and observation refinement

    - MT18.  A total security relation sends a finite family of pairwise
      inequivalent implementations to a family of pairwise inequivalent
      profiles ([class_family]).  If finitely many profiles [reps] cover
      every [PCE] class, a pairwise [ICE]-inequivalent family is no longer
      than [reps] ([class_bound]): a constructive, finite form of
      [|I/ICE| ≤ |P/PCE|].  The bound is necessary, not sufficient:
      [count_not_sufficient] has two implementation classes, two profile
      classes and no security relation.
    - MT19.  Coarsening the observation by any map [g] keeps every
      security relation ([coarsen_secrel], [coarsen_expressive]).  Refining
      it can destroy expressiveness: MTRepresentation shows a toy space
      that is expressive for the coarse observation and for no
      observation map once buffers are observed ([fine_not_expressive]). *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import MTUniverse MTSemantics MTContext MTExpressiveness MTEquivalence MTCharacterization.
Import ListNotations.

Inductive Pairwise {A : Type} (P : A -> A -> Prop) : list A -> Prop :=
| pw_nil : Pairwise P []
| pw_cons x l : Forall (P x) l -> Pairwise P l -> Pairwise P (x :: l).

Lemma pairwise_nodup {A} (l : list A) : Pairwise (fun a b => a <> b) l -> NoDup l.
Proof.
  induction 1 as [|x l F _ IH]; constructor; [|exact IH].
  intros I. rewrite Forall_forall in F. exact (F x I eq_refl).
Qed.

Section Minimal.
  Variables (U : Universe) (PS : ProfileSpace U).

  Lemma forall_sep (R : Corr U PS) i p l ps :
    Total R -> SecRel R -> InDom U i -> R i p -> Forall (InDom U) l ->
    Forall (fun j => ~ ICE i j) l -> Forall2 R l ps -> Forall (fun q => ~ PCE p q) ps.
  Proof.
    intros T S Di Rp Dl N F. induction F as [|j q l ps Rq F IH]; [constructor|].
    inversion Dl as [|? ? Dj Dl']; inversion N as [|? ? Nj N']; subst. constructor.
    - exact (class_separation U PS R i j p q T S Di Dj Rp Rq Nj).
    - exact (IH Dl' N').
  Qed.

  Theorem class_family (R : Corr U PS) : Total R -> SecRel R ->
    forall xs, Forall (InDom U) xs -> Pairwise (fun a b => ~ ICE a b) xs ->
      exists ps : list (Prof PS), Forall2 R xs ps /\ Pairwise (fun a b => ~ PCE a b) ps.
  Proof.
    intros T S xs D Pw. induction Pw as [|i l F Pw IH].
    - exists []. split; constructor.
    - inversion D as [|? ? Di Dl]; subst. destruct (T i Di) as (p & Rp). destruct (IH Dl) as (ps & F2 & Pp).
      exists (p :: ps). split; [constructor; assumption|constructor; [|exact Pp]].
      exact (forall_sep R i p l ps T S Di Rp Dl F F2).
  Qed.

  Lemma forall2_inp (R : Corr U PS) xs ps : DomPreserving R -> Forall (InDom U) xs -> Forall2 R xs ps -> Forall (InP PS) ps.
  Proof.
    intros DP D F. induction F as [|i p xs ps Rp F IH]; [constructor|].
    inversion D as [|? ? Di D']; subst. constructor; [exact (DP i p Rp Di)|exact (IH D')].
  Qed.

  Lemma choose_reps (reps : list (Prof PS)) :
    (forall q, InP PS q -> exists q', In q' reps /\ PCE q q') ->
    forall ps, Forall (InP PS) ps -> exists qs, Forall2 (fun p q' => In q' reps /\ PCE p q') ps qs.
  Proof.
    intros Cov ps D. induction D as [|p ps Dp _ (qs & F)]; [exists []; constructor|].
    destruct (Cov p Dp) as (q' & I & H). exists (q' :: qs). constructor; [split; assumption|exact F].
  Qed.

  Lemma reps_distinct (reps : list (Prof PS)) ps qs :
    Pairwise (fun a b => ~ PCE a b) ps -> Forall2 (fun p q' => In q' reps /\ PCE p q') ps qs ->
    Pairwise (fun a b => a <> b) qs.
  Proof.
    intros Pw F. revert Pw. induction F as [|p q ps qs (_ & Hp) F IH]; intros Pw; [constructor|].
    inversion Pw as [|? ? Fp Pw']; subst. constructor; [|exact (IH Pw')].
    clear IH Pw Pw'. induction F as [|p' q' ps' qs' (_ & Hp') F IH]; constructor.
    - inversion Fp as [|? ? N Fp']; subst. intros ->. apply N. exact (pce_trans U PS _ _ _ Hp (pce_sym U PS _ _ Hp')).
    - inversion Fp as [|? ? N Fp']; subst. exact (IH Fp').
  Qed.

  Theorem class_bound (reps : list (Prof PS)) :
    Expressive (PS := PS) -> (forall q, InP PS q -> exists q', In q' reps /\ PCE q q') ->
    forall xs, Forall (InDom U) xs -> Pairwise (fun a b => ~ ICE a b) xs -> length xs <= length reps.
  Proof.
    intros (R & T & S) Cov xs D Pw. destruct (class_family R T S xs D Pw) as (ps & F & Pp).
    destruct (choose_reps reps Cov ps (forall2_inp R xs ps (proj1 S) D F)) as (qs & G).
    rewrite (Forall2_length F), (Forall2_length G). apply NoDup_incl_length.
    - exact (pairwise_nodup qs (reps_distinct reps ps qs Pp G)).
    - intros q I. clear -G I. induction G as [|p q' ps qs (Iq & _) G IH]; [destruct I|].
      destruct I as [<-|I]; [exact Iq|exact (IH I)].
  Qed.
End Minimal.

(** ** The bound xs not sufficient *)
Definition phead : ProfileSpace uagree :=
  Build_ProfileSpace uagree bool (fun _ => True) bool (fun _ ps _ t => t = hd true ps) (fun t => t).

Lemma legal_u n (cs : list bool) : 1 <= n -> length cs = n -> @LegalI uagree n cs tt.
Proof.
  intros A E. refine (conj Logic.I (conj A (conj E (conj _ Logic.I)))). apply Forall_forall. intros. exact Logic.I.
Qed.

Theorem agree_two_classes : ~ ICE (U := uagree) true false.
Proof.
  intros (_ & _ & H). assert (I : IObs (U := uagree) 2 [true; true] tt true) by (exists true; split; reflexivity).
  destruct (proj1 (H 2 [] [true] tt (legal_u 2 [true; true] (le_n_S _ _ (le_0_n _)) eq_refl) true) I) as (t & T & E).
  cbn in T, E. congruence.
Qed.

Theorem head_two_classes : ~ PCE (PS := phead) true false.
Proof.
  intros (_ & _ & H).
  assert (L : @LegalP uagree phead 1 [true] tt).
  { refine (conj Logic.I (conj (le_n _) (conj eq_refl (conj _ Logic.I)))). repeat constructor. }
  assert (I : PObs (PS := phead) 1 [true] tt true) by (exists true; split; reflexivity).
  destruct (proj1 (H 1 [] [] tt L true) I) as (t & T & E). cbn in T, E. congruence.
Qed.

Theorem count_not_sufficient :
  Pairwise (fun a b => ~ ICE (U := uagree) a b) [true; false] /\
  Pairwise (fun a b => ~ PCE (PS := phead) a b) [true; false] /\
  (forall q, InP phead q -> exists q', In q' [true; false] /\ PCE (PS := phead) q q') /\
  ~ Expressive (PS := phead).
Proof.
  split; [repeat constructor; exact agree_two_classes|split; [repeat constructor; exact head_two_classes|split]].
  - intros q Dq. exists q. split; [destruct q; cbn; auto|apply pce_refl, Dq].
  - intros (R & T & _ & X). destruct (T true Logic.I) as (p & Rp). destruct (T false Logic.I) as (q & Rq).
    assert (Hq : q = true).
    { assert (I : IObs (U := uagree) 1 [false] tt true) by (exists true; split; reflexivity).
      destruct (proj1 (X 1 [false] [q] tt (legal_u 1 [false] (le_n _) eq_refl)
        (Forall2_cons _ _ Rq (Forall2_nil _)) true) I) as (t & T' & E). cbn in T', E. congruence. }
    subst q. assert (I : PObs (PS := phead) 2 [true; p] tt true) by (exists true; split; reflexivity).
    destruct (proj2 (X 2 [false; true] [true; p] tt (legal_u 2 [false; true] (le_n_S _ _ (le_0_n _)) eq_refl)
      (Forall2_cons _ _ Rq (Forall2_cons _ _ Rp (Forall2_nil _))) true) I) as (t & T' & E).
    cbn in T', E. congruence.
Qed.

(** ** MT19: coarsening the observation *)
Definition coarsen (U : Universe) (O' : Type) (g : Ob U -> O') (Q : O' -> Prop) : Universe := {|
  Impl := Impl U; InDom := InDom U; Env := Env U; EnvOK := EnvOK U;
  Ctx := Ctx U; arity := arity U; LegalCtx := LegalCtx U;
  ITr := ITr U; IExec := IExec U; Ob := O'; obsI := fun t => g (obsI U t); Crit := Q |}.

Definition pcoarsen (U : Universe) (PS : ProfileSpace U) (O' : Type) (g : Ob U -> O') (Q : O' -> Prop) :
  ProfileSpace (coarsen U O' g Q) :=
  Build_ProfileSpace (coarsen U O' g Q) (Prof PS) (InP PS) (PTr PS) (PExec PS) (fun t => g (obsP PS t)).

Section Coarsen.
  Variables (U : Universe) (PS : ProfileSpace U) (O' : Type) (g : Ob U -> O') (Q : O' -> Prop).

  Theorem coarsen_secrel (R : Corr U PS) :
    SecRel R -> SecRel (U := coarsen U O' g Q) (PS := pcoarsen U PS O' g Q) R.
  Proof.
    intros (DP & X). split; [exact DP|]. intros C cs ps e L F o. split.
    - intros (t & T & <-). destruct (proj1 (X C cs ps e L F (obsI U t)) (ex_intro _ t (conj T eq_refl))) as (u & Tu & E).
      exists u. split; [exact Tu|]. cbn. rewrite E. reflexivity.
    - intros (u & Tu & <-). destruct (proj2 (X C cs ps e L F (obsP PS u)) (ex_intro _ u (conj Tu eq_refl))) as (t & T & E).
      exists t. split; [exact T|]. cbn. rewrite E. reflexivity.
  Qed.

  Theorem coarsen_expressive : Expressive (PS := PS) -> Expressive (PS := pcoarsen U PS O' g Q).
  Proof. intros (R & T & S). exists R. split; [exact T|exact (coarsen_secrel R S)]. Qed.
End Coarsen.
