(** * MT14–MT17 (file MTCharacterization): conditions for expressiveness

    - MT14, necessary condition.  A total security relation reflects
      profile equivalence to implementation equivalence
      ([secrel_reflects]): implementations in different [ICE] classes go
      to profiles in different [PCE] classes ([class_separation]).  The
      Profile space must separate every pair of implementation classes
      ([expressive_separates]).  With a relation onto the profile domain,
      it also preserves equivalence ([secrel_preserves]).
    - MT15, sufficient condition.  It is enough to represent one
      implementation per [ICE] class ([expressive_from_reps]).
    - MT16, global coherence.  Pointwise equivalence (each implementation
      is [SecEq] to some profile, through its own relation) does not give
      [Expressive]: [punit_pointwise] and [punit_not_expressive] on the
      agreement universe of MTContext with a one-profile space; two
      security relations whose union is not one ([union_not_secrel]).
      It does when the security relations are directed (any two are
      contained in a third): [directed_seceq] makes [SecEq] itself a
      security relation, and [directed_expressive] gives the implication.
      [pointwise_exact_expressive]: the same when [SecEq] is context exact.
    - MT17, compositional closure.  Security relations compose with
      profile-to-profile security relations ([secrel_compose],
      [expressive_compose]): an abstraction of an abstraction is an
      abstraction; they are closed under saturation (MT13) and, in a
      directed family, under binary union ([directed_union]).
    - MT-F07 (end of file): class separation, equivalence preservation
      and quotient correspondence are kept apart; see the section
      comment there. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import MTUniverse MTSemantics MTContext MTExpressiveness MTEquivalence.
Import ListNotations.

Section Characterization.
  Variables (U : Universe) (PS : ProfileSpace U).

  Lemma forall2_app_cons {A B} (R : A -> B -> Prop) l r x l' r' y :
    Forall2 R l l' -> R x y -> Forall2 R r r' -> Forall2 R (l ++ x :: r) (l' ++ y :: r').
  Proof. intros F1 H F2. apply Forall2_app; [exact F1|constructor; assumption]. Qed.

  (** ** MT14 *)
  Theorem secrel_reflects (R : Corr U PS) i j (p q : Prof PS) :
    Total R -> SecRel R -> InDom U i -> InDom U j -> R i p -> R j q -> PCE p q -> ICE i j.
  Proof.
    intros T (DP & X) Di Dj Rp Rq (_ & _ & Hpq). split; [exact Di|split; [exact Dj|]].
    intros C l r e L o. pose proof L as (_ & _ & _ & D & _).
    apply Forall_app in D as (Dl & Dr). inversion Dr as [|? ? _ Dr']; subst.
    destruct (lift_total U PS R l T Dl) as (ls & Fl). destruct (lift_total U PS R r T Dr') as (rs & Fr).
    pose proof (forall2_app_cons R l r i ls rs p Fl Rp Fr) as Fi.
    pose proof (forall2_app_cons R l r j ls rs q Fl Rq Fr) as Fj.
    rewrite (X C _ _ e L Fi o), (Hpq C ls rs e (legal_lift U PS R C _ _ e DP Fi L) o).
    symmetry. exact (X C _ _ e (legal_swap U C l i j r e Dj L) Fj o).
  Qed.

  Theorem class_separation (R : Corr U PS) i j (p q : Prof PS) :
    Total R -> SecRel R -> InDom U i -> InDom U j -> R i p -> R j q -> ~ ICE i j -> ~ PCE p q.
  Proof. intros T S Di Dj Rp Rq N H. exact (N (secrel_reflects R i j p q T S Di Dj Rp Rq H)). Qed.

  Theorem expressive_separates : Expressive (PS := PS) ->
    forall i j, InDom U i -> InDom U j -> ~ ICE i j ->
      exists p q : Prof PS, SecEq i p /\ SecEq j q /\ ~ PCE p q.
  Proof.
    intros (R & T & S) i j Di Dj N. destruct (T i Di) as (p & Rp). destruct (T j Dj) as (q & Rq).
    exists p, q. split; [exists R; auto|split; [exists R; auto|]].
    exact (class_separation R i j p q T S Di Dj Rp Rq N).
  Qed.

  Definition Onto (R : Corr U PS) : Prop := forall q, InP PS q -> exists i, InDom U i /\ R i q.

  Theorem secrel_preserves (R : Corr U PS) i j (p q : Prof PS) :
    Onto R -> SecRel R -> InDom U i -> InDom U j -> R i p -> R j q -> ICE i j -> PCE p q.
  Proof.
    intros On (DP & X) Di Dj Rp Rq (_ & _ & Hij). pose proof (DP i p Rp Di) as Dp. pose proof (DP j q Rq Dj) as Dq.
    split; [exact Dp|split; [exact Dq|]]. intros C l r e L o.
    assert (Ch : forall ps, Forall (InP PS) ps -> exists cs, Forall (InDom U) cs /\ Forall2 R cs ps).
    { induction 1 as [|x ps Dx _ (cs & Dc & F)]; [exists []; split; constructor|].
      destruct (On x Dx) as (y & Dy & Ry). exists (y :: cs). split; constructor; assumption. }
    pose proof L as (Lc & A & E & D & Ok). apply Forall_app in D as (Dl & Dr). inversion Dr as [|? ? _ Dr']; subst.
    destruct (Ch l Dl) as (ls & Dls & Fl). destruct (Ch r Dr') as (rs & Drs & Fr).
    assert (Li : LegalI C (ls ++ i :: rs) e).
    { refine (conj Lc (conj A (conj _ (conj _ Ok)))).
      - rewrite length_app in *. cbn in *. rewrite (Forall2_length Fl), (Forall2_length Fr). exact E.
      - apply Forall_app. split; [exact Dls|constructor; assumption]. }
    pose proof (forall2_app_cons R ls rs i l r p Fl Rp Fr) as Fi.
    pose proof (forall2_app_cons R ls rs j l r q Fl Rq Fr) as Fj.
    rewrite <- (X C _ _ e Li Fi o), (Hij C ls rs e Li o).
    exact (X C _ _ e (legal_swap U C ls i j rs e Dj Li) Fj o).
  Qed.

  (** ** MT15 *)
  Theorem expressive_from_reps (S : Impl U -> Prop) (R : Corr U PS) :
    (forall i, InDom U i -> exists s, S s /\ ICE i s) -> SecRel R -> (forall s, S s -> exists p, R s p) ->
    Expressive (PS := PS).
  Proof.
    intros Rep (DP & X) TS. exists (fun i p => exists s, ICE i s /\ R s p). split; [|split].
    - intros i Di. destruct (Rep i Di) as (s & Ss & H). destruct (TS s Ss) as (p & Rp). exists p, s. auto.
    - intros i p (s & (_ & Ds & _) & Rp) _. exact (DP s p Rp Ds).
    - intros C cs ps e L F o.
      assert (G : exists ss, Forall2 ICE cs ss /\ Forall2 R ss ps).
      { clear L. induction F as [|i p cs ps (s & H & Rp) F (ss & F1 & F2)]; [exists []; split; constructor|].
        exists (s :: ss). split; constructor; assumption. }
      destruct G as (ss & F1 & F2). rewrite (ice_lift U C cs ss e F1 L o).
      exact (X C ss ps e (ice_legal U C cs ss e F1 L) F2 o).
  Qed.

  (** ** MT16 *)
  Lemma empty_secrel : SecRel (U := U) (PS := PS) (fun _ _ => False).
  Proof.
    split; [intros i p []|]. intros C cs ps e (_ & A & E & _) F.
    destruct F as [|i p _ _ []]. cbn in E. rewrite <- E in A. inversion A.
  Qed.

  Definition Directed : Prop :=
    forall R1 R2 : Corr U PS, SecRel R1 -> SecRel R2 ->
      exists R3 : Corr U PS, SecRel R3 /\ forall i p, R1 i p \/ R2 i p -> R3 i p.

  Lemma forall2_directed : Directed -> forall cs (ps : list (Prof PS)), Forall2 SecEq cs ps -> exists R : Corr U PS, SecRel R /\ Forall2 R cs ps.
  Proof.
    intros Dr cs ps F. induction F as [|i p cs ps (R1 & S1 & H1) F (R2 & S2 & F2)].
    - exists (fun _ _ => False). split; [exact empty_secrel|constructor].
    - destruct (Dr R1 R2 S1 S2) as (R3 & S3 & H3). exists R3. split; [exact S3|constructor].
      + apply H3. left. exact H1.
      + eapply Forall2_impl; [|exact F2]. intros a b H. apply H3. right. exact H.
  Qed.

  Theorem directed_seceq : Directed -> SecRel (U := U) (PS := PS) SecEq.
  Proof.
    intros Dr. split.
    - intros i p (R & (DP & _) & Rp) Di. exact (DP i p Rp Di).
    - intros C cs ps e L F. destruct (forall2_directed Dr cs ps F) as (R & (_ & X) & G). exact (X C cs ps e L G).
  Qed.

  Definition Pointwise : Prop := forall i, InDom U i -> exists p : Prof PS, SecEq i p.

  Theorem pointwise_of_expressive : Expressive (PS := PS) -> Pointwise.
  Proof. intros (R & T & S) i Di. destruct (T i Di) as (p & Rp). exists p, R. auto. Qed.

  Theorem directed_expressive : Directed -> Pointwise -> Expressive (PS := PS).
  Proof. intros Dr P. exists SecEq. split; [exact P|exact (directed_seceq Dr)]. Qed.

  Theorem pointwise_exact_expressive : Pointwise -> CompExact (U := U) (PS := PS) SecEq -> Expressive (PS := PS).
  Proof.
    intros P X. exists SecEq. split; [exact P|split; [|exact X]].
    intros i p (R & (DP & _) & Rp) Di. exact (DP i p Rp Di).
  Qed.

  Theorem directed_union : Directed -> forall R1 R2 : Corr U PS, SecRel R1 -> SecRel R2 ->
    SecRel (fun i p => R1 i p \/ R2 i p).
  Proof.
    intros Dr R1 R2 S1 S2. destruct (Dr R1 R2 S1 S2) as (R3 & (DP & X) & H). split.
    - intros i p [Hp|Hp] Di; [exact (proj1 S1 i p Hp Di)|exact (proj1 S2 i p Hp Di)].
    - intros C cs ps e L F. apply (X C cs ps e L). eapply Forall2_impl; [|exact F]. exact H.
  Qed.
End Characterization.

Arguments Onto {U PS}. Arguments Directed {U} PS. Arguments Pointwise {U} PS.

(** ** MT16: pointwise equivalence without a global relation *)
Definition punit : ProfileSpace uagree :=
  Build_ProfileSpace uagree unit (fun _ => True) bool (fun _ _ _ t => t = true) (fun t => t).

Definition rconst (b : bool) : Corr uagree punit := fun i _ => i = b.

Lemma alleq_const b cs : Forall (fun i => i = b) cs -> alleq cs = true.
Proof.
  intros F. unfold alleq. destruct cs as [|x cs]; [reflexivity|]. inversion F; subst.
  cbn. rewrite Bool.eqb_reflx. cbn. apply forallb_forall. intros y Iy.
  rewrite Forall_forall in H2. rewrite (H2 y Iy). apply Bool.eqb_reflx.
Qed.

Theorem rconst_secrel b : SecRel (rconst b).
Proof.
  split; [intros i p _ _; exact Logic.I|]. intros C cs ps e _ F o.
  assert (Fb : Forall (fun i => i = b) cs) by (clear -F; induction F; constructor; assumption).
  pose proof (alleq_const b cs Fb) as A. split.
  - intros (t & T & <-). exists t. split; [|reflexivity]. change (t = true). change (t = alleq cs) in T. congruence.
  - intros (t & T & <-). exists t. split; [|reflexivity]. change (t = alleq cs). change (t = true) in T. congruence.
Qed.

Theorem punit_pointwise : Pointwise punit.
Proof. intros i _. exists tt, (rconst i). split; [apply rconst_secrel|reflexivity]. Qed.

Lemma legal2 : @LegalI uagree 2 [true; false] tt.
Proof. refine (conj Logic.I (conj _ (conj eq_refl (conj _ Logic.I)))); cbn; repeat constructor. Qed.

Theorem punit_not_expressive : ~ Expressive (PS := punit).
Proof.
  intros (R & T & _ & X). destruct (T true Logic.I) as ([] & Rt). destruct (T false Logic.I) as ([] & Rf).
  assert (P : PObs (PS := punit) 2 [tt; tt] tt true) by (exists true; split; reflexivity).
  destruct (proj2 (X 2 [true; false] [tt; tt] tt legal2
    (Forall2_cons _ _ Rt (Forall2_cons _ _ Rf (Forall2_nil _))) true) P) as (t & Tt & E).
  cbn in Tt, E. congruence.
Qed.

Theorem union_not_secrel :
  SecRel (rconst true) /\ SecRel (rconst false) /\ ~ SecRel (fun i p => rconst true i p \/ rconst false i p).
Proof.
  split; [apply rconst_secrel|split; [apply rconst_secrel|]]. intros (_ & X).
  assert (P : PObs (PS := punit) 2 [tt; tt] tt true) by (exists true; split; reflexivity).
  destruct (proj2 (X 2 [true; false] [tt; tt] tt legal2
    (Forall2_cons _ _ (or_introl eq_refl) (Forall2_cons _ _ (or_intror eq_refl) (Forall2_nil _))) true) P)
    as (t & Tt & E).
  cbn in Tt, E. congruence.
Qed.

Theorem pointwise_not_global : Pointwise punit /\ ~ Expressive (PS := punit) /\ ~ Directed punit.
Proof.
  split; [exact punit_pointwise|split; [exact punit_not_expressive|]].
  intros Dr. exact (punit_not_expressive (directed_expressive uagree punit Dr punit_pointwise)).
Qed.

(** ** MT17: composing abstractions *)
Section Compose.
  Variables (U : Universe) (P1 P2 : ProfileSpace U).

  Definition PCorr : Type := Prof P1 -> Prof P2 -> Prop.

  Definition PSecRel (S : PCorr) : Prop :=
    (forall p q, S p q -> InP P1 p -> InP P2 q) /\
    forall C ps qs e, LegalP C ps e -> Forall2 S ps qs -> forall o, PObs C ps e o <-> PObs C qs e o.

  Definition rcomp (R : Corr U P1) (S : PCorr) : Corr U P2 := fun i q => exists p, R i p /\ S p q.

  Theorem secrel_compose (R : Corr U P1) (S : PCorr) : SecRel R -> PSecRel S -> SecRel (rcomp R S).
  Proof.
    intros (DP & X) (DS & Y). split.
    - intros i q (p & Rp & Sq) Di. exact (DS p q Sq (DP i p Rp Di)).
    - intros C cs qs e L F o.
      assert (G : exists ps, Forall2 R cs ps /\ Forall2 S ps qs).
      { clear L. induction F as [|i q cs qs (p & Rp & Sq) F (ps & F1 & F2)]; [exists []; split; constructor|].
        exists (p :: ps). split; constructor; assumption. }
      destruct G as (ps & F1 & F2). rewrite (X C cs ps e L F1 o).
      exact (Y C ps qs e (legal_lift U P1 R C cs ps e DP F1 L) F2 o).
  Qed.

  Theorem expressive_compose (S : PCorr) :
    Expressive (PS := P1) -> PSecRel S -> (forall p, InP P1 p -> exists q, S p q) -> Expressive (PS := P2).
  Proof.
    intros (R & T & SR) PS' TS. exists (rcomp R S). split; [|exact (secrel_compose R S SR PS')].
    intros i Di. destruct (T i Di) as (p & Rp). destruct (TS p (proj1 SR i p Rp Di)) as (q & Sq).
    exists q, p. auto.
  Qed.
End Compose.

(** ** MT-F07: class separation, equivalence preservation, quotient correspondence

    Three properties of a relation [R] on related pairs:
    - class separation ([ClassSep]): different implementation classes go to
      different profile classes ([class_separation] under Total, SecRel);
    - equivalence preservation ([EqPres]): equivalent implementations go to
      equivalent profiles ([secrel_preserves] under Onto, SecRel);
    - quotient correspondence ([QuotCorr]): both, so [ICE i j ↔ PCE p q]
      for related pairs, and [R] induces a well-defined injective map
      [I/ICE → P/PCE] ([quot_corr] under Total, SecRel, Onto).
    For a function [f] the map is [f] itself on classes ([quot_function]).
    Without Onto equivalence preservation fails ([eqpres_needs_onto]): a
    profile outside the image distinguishes two images of one
    implementation, so a total security relation separates classes but
    need not induce a map on quotients. *)
Section Quotient.
  Variables (U : Universe) (PS : ProfileSpace U).

  Definition ClassSep (R : Corr U PS) : Prop :=
    forall i j p q, InDom U i -> InDom U j -> R i p -> R j q -> ~ ICE i j -> ~ PCE p q.
  Definition EqPres (R : Corr U PS) : Prop :=
    forall i j p q, InDom U i -> InDom U j -> R i p -> R j q -> ICE i j -> PCE p q.
  Definition QuotCorr (R : Corr U PS) : Prop :=
    forall i j p q, InDom U i -> InDom U j -> R i p -> R j q -> (ICE i j <-> PCE p q).

  Theorem quot_corr_split R : QuotCorr R -> ClassSep R /\ EqPres R.
  Proof.
    intros Q. split.
    - intros i j p q Di Dj Rp Rq N H. apply N, (Q i j p q Di Dj Rp Rq), H.
    - intros i j p q Di Dj Rp Rq H. apply (Q i j p q Di Dj Rp Rq), H.
  Qed.

  Theorem secrel_classsep R : Total R -> SecRel R -> ClassSep R.
  Proof. intros T S i j p q Di Dj Rp Rq. exact (class_separation U PS R i j p q T S Di Dj Rp Rq). Qed.

  Theorem secrel_eqpres R : Onto R -> SecRel R -> EqPres R.
  Proof. intros O S i j p q Di Dj Rp Rq. exact (secrel_preserves U PS R i j p q O S Di Dj Rp Rq). Qed.

  Theorem quot_corr R : Total R -> SecRel R -> Onto R -> QuotCorr R.
  Proof.
    intros T S O i j p q Di Dj Rp Rq. split.
    - exact (secrel_preserves U PS R i j p q O S Di Dj Rp Rq).
    - exact (secrel_reflects U PS R i j p q T S Di Dj Rp Rq).
  Qed.

  (** In a quotient correspondence two images of one implementation are
      equivalent: the induced map on classes is well defined. *)
  Theorem quot_well_defined R i p q : QuotCorr R -> InDom U i -> R i p -> R i q -> PCE p q.
  Proof. intros Q Di Rp Rq. apply (Q i i p q Di Di Rp Rq), ice_refl, Di. Qed.

  Theorem quot_function (f : Impl U -> Prof PS) :
    (forall i, InDom U i -> InP PS (f i)) -> CompExact (fun i p => p = f i) -> Onto (fun i p => p = f i) ->
    forall i j, InDom U i -> InDom U j -> (ICE i j <-> PCE (f i) (f j)).
  Proof.
    intros D X O i j Di Dj. assert (S : SecRel (fun i p => p = f i)) by (split; [intros i' p -> Di'; exact (D i' Di')|exact X]).
    apply (quot_corr _ (fun i' _ => ex_intro _ (f i') eq_refl) S O i j (f i) (f j) Di Dj eq_refl eq_refl).
  Qed.
End Quotient.

Arguments ClassSep {U PS}. Arguments EqPres {U PS}. Arguments QuotCorr {U PS}.

(** One implementation, three profiles; profile 2 is never an image and
    distinguishes 0 from 1. *)
Definition uone : Universe := {|
  Impl := unit; InDom := fun _ => True; Env := unit; EnvOK := fun _ => True;
  Ctx := nat; arity := fun n => n; LegalCtx := fun _ => True;
  ITr := bool; IExec := fun _ _ _ t => t = true; Ob := bool; obsI := fun t => t;
  Crit := fun o => o = true |}.

Definition pthree : ProfileSpace uone :=
  Build_ProfileSpace uone nat (fun _ => True) bool
    (fun _ ps _ t => t = negb (existsb (Nat.eqb 2) ps && existsb (Nat.eqb 0) ps)) (fun t => t).

Definition r01 : Corr uone pthree := fun _ p => p = 0 \/ p = 1.

Theorem eqpres_needs_onto :
  Total r01 /\ SecRel r01 /\ ~ Onto r01 /\ ICE (U := uone) tt tt /\ r01 tt 0 /\ r01 tt 1 /\
  ~ PCE (PS := pthree) 0 1 /\ ~ EqPres r01.
Proof.
  assert (N : ~ PCE (PS := pthree) 0 1).
  { intros (_ & _ & H).
    assert (L : @LegalP uone pthree 2 [2; 0] tt).
    { refine (conj Logic.I (conj _ (conj eq_refl (conj _ Logic.I)))); cbn; repeat constructor. }
    assert (I : PObs (PS := pthree) 2 [2; 0] tt false) by (exists false; split; reflexivity).
    destruct (proj1 (H 2 [2] [] tt L false) I) as (t & T & E). cbn in T, E. congruence. }
  assert (S : SecRel r01).
  { split; [intros i p _ _; exact Logic.I|]. intros C cs ps e _ F o.
    assert (Z : existsb (Nat.eqb 2) ps = false).
    { clear -F. induction F as [|i p cs ps [-> | ->] F IH]; [reflexivity|cbn; exact IH|cbn; exact IH]. }
    split; intros (t & T & <-); exists t; (split; [|reflexivity]).
    - change (t = negb (existsb (Nat.eqb 2) ps && existsb (Nat.eqb 0) ps)). rewrite Z. exact T.
    - change (t = negb (existsb (Nat.eqb 2) ps && existsb (Nat.eqb 0) ps)) in T. rewrite Z in T. exact T. }
  split; [intros i _; exists 0; left; reflexivity|split; [exact S|split; [|split; [|split; [left; reflexivity|split; [right; reflexivity|split; [exact N|]]]]]]].
  - intros O. destruct (O 2 Logic.I) as (i & _ & [E|E]); discriminate E.
  - apply ice_refl. exact Logic.I.
  - intros H. apply N. apply (H tt tt 0 1 Logic.I Logic.I (or_introl eq_refl) (or_intror eq_refl)), ice_refl, Logic.I.
Qed.
