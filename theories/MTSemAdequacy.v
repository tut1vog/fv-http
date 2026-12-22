(** * MT72, MT74–MT79 (file MTSemAdequacy): layers of semantic adequacy

    A pointwise reading of MT07.  A domain [W] of points (executions or
    observations), an independent criterion [Q], a carrier map
    [alpha : T -> A] and a fixed safety predicate [S] on the carrier.
    [Sound]: S(alpha x) -> Q x on W; [Complete]: Q x -> S(alpha x) on W;
    [Faithful]: both.  [adequate_pointwise]: MT07's [Adequate] is
    [Faithful] on reachable observations.

    - MT72, three kinds of completeness that do not replace one another.
      Internal: a violation predicate is the union of named classes
      ([Exhaustive]).  Semantic: [Complete] against an independent
      criterion.  External: agreement with labelled samples
      ([SampleAgree]).  [exhaustive_not_complete],
      [complete_not_exhaustive]: neither of the first two gives the other;
      [sample_not_faithful] (MT79): agreement on any finite list of
      samples, with one point of [W] left out, does not give
      faithfulness.
    - MT74/MT75, stages: criterion on executions [QT], on observations
      [QO] (via [beta]), on carriers [QA] (via [alpha]), then [S].  Each
      stage has a sound and a complete direction ([StageSound],
      [StageComplete]); [compose_sound], [compose_complete],
      [compose_faithful]: the directions compose; [one_way_stage]: a
      stage that is only sound leaves the composite only sound (a
      composite that is sound and not complete exists).  Safety and
      violation: [viol_from_sound] (a criterion violation is a carrier
      violation, constructively, from soundness); the converse for all
      propositions is [MTAdequacy.contra_dne].
    - MT76, transfer: [faithful_suff] (a faithful criterion is
      observation sufficient for the carrier map, so a criterion that is
      not sufficient for [alpha] has no faithful predicate on that
      carrier: [not_suff_no_faithful]); [faithful_reencode] (a second
      carrier with the same verdicts); [faithful_refine] (a finer carrier
      through which [alpha] factors).
    - MT77, alternative criteria: [faithful_unique] (two criteria faithful
      to one predicate agree on W); [faithful_excl] (a point that
      separates them rules out faithfulness to both, constructively);
      [sound_weaken], [complete_strengthen] (one-way transfer to weaker
      and stronger criteria); [between] (a faithful predicate is complete
      for every stronger criterion and sound for every weaker one).
    - MT78, domains: [faithful_sub] (restriction); [faithful_union]
      (gluing); [sub_not_sup] (not conversely); [vacuous_faithful] (a
      criterion and a predicate both constantly true agree);
      [Discriminating]; [vacuous_equiv] (two criteria constant on a
      subdomain agree there while differing on the whole domain).

    No axiom; classical principles appear only through
    [MTAdequacy.contra_dne]. *)
From Stdlib Require Import List.
From FvHttp Require Import PSRealize MTUniverse MTSemantics MTObservation MTCriterion MTAdequacy MTSufficiency.
Import ListNotations.

Section Pointwise.
  Variables (T A : Type) (W : T -> Prop) (alpha : T -> A) (S : A -> Prop).

  Definition Sound (Q : T -> Prop) : Prop := forall x, W x -> S (alpha x) -> Q x.
  Definition Complete (Q : T -> Prop) : Prop := forall x, W x -> Q x -> S (alpha x).
  Definition Faithful (Q : T -> Prop) : Prop := Sound Q /\ Complete Q.

  Theorem faithful_iff Q : Faithful Q <-> forall x, W x -> (Q x <-> S (alpha x)).
  Proof.
    split; [intros (So & Co) x Wx; split; [apply Co, Wx|apply So, Wx]|].
    intros H. split; intros x Wx; apply (H x Wx).
  Qed.

  (** Violation direction (MT74): a criterion violation is a carrier
      violation, from soundness, constructively. *)
  Theorem viol_from_sound Q : Sound Q -> forall x, W x -> ~ Q x -> ~ S (alpha x).
  Proof. intros So x Wx N Sx. exact (N (So x Wx Sx)). Qed.

  (** ** MT76: a faithful criterion is observation sufficient for the carrier map *)
  Theorem faithful_suff Q : Faithful Q -> ObsSufficient T A W alpha Q.
  Proof. intros F. exists S. intros x Wx. exact (proj1 (faithful_iff Q) F x Wx). Qed.

  Theorem not_suff_no_faithful Q : ~ ObsSufficient T A W alpha Q -> ~ Faithful Q.
  Proof. intros N F. exact (N (faithful_suff Q F)). Qed.

  (** ** MT77: alternative criteria *)
  Theorem faithful_unique Q1 Q2 : Faithful Q1 -> Faithful Q2 -> forall x, W x -> (Q1 x <-> Q2 x).
  Proof.
    intros F1 F2 x Wx. rewrite (proj1 (faithful_iff Q1) F1 x Wx), (proj1 (faithful_iff Q2) F2 x Wx). reflexivity.
  Qed.

  Theorem faithful_excl Q1 Q2 : (exists x, W x /\ Q1 x /\ ~ Q2 x) -> ~ (Faithful Q1 /\ Faithful Q2).
  Proof. intros (x & Wx & H1 & N2) (F1 & F2). exact (N2 (proj1 (faithful_unique Q1 Q2 F1 F2 x Wx) H1)). Qed.

  Theorem sound_weaken Q1 Q2 : (forall x, W x -> Q1 x -> Q2 x) -> Sound Q1 -> Sound Q2.
  Proof. intros I So x Wx Sx. exact (I x Wx (So x Wx Sx)). Qed.

  Theorem complete_strengthen Q1 Q2 : (forall x, W x -> Q1 x -> Q2 x) -> Complete Q2 -> Complete Q1.
  Proof. intros I Co x Wx H. exact (Co x Wx (I x Wx H)). Qed.

  Theorem between Q Qs Qw :
    Faithful Q -> (forall x, W x -> Qs x -> Q x) -> (forall x, W x -> Q x -> Qw x) ->
    Complete Qs /\ Sound Qw.
  Proof.
    intros (So & Co) Is Iw. split; [exact (complete_strengthen Qs Q Is Co)|exact (sound_weaken Q Qw Iw So)].
  Qed.

  (** Trivial agreement. *)
  Theorem vacuous_faithful Q : (forall x, W x -> Q x) -> (forall x, W x -> S (alpha x)) -> Faithful Q.
  Proof. intros H1 H2. split; intros x Wx _; [apply H1|apply H2]; exact Wx. Qed.
End Pointwise.

(** MT07's adequacy is the pointwise notion on reachable observations. *)
Theorem adequate_pointwise (U : Universe) (PS : ProfileSpace U) (SD : SecDef U) :
  Adequate PS SD <-> Faithful (Ob U) (OSD SD) (PReach (PS := PS)) (alpha SD) (SDsafe SD) (Crit U).
Proof. split; intros (So & Co); split; intros o R H; [apply So|apply Co|apply So|apply Co]; assumption. Qed.

(** ** MT76: re-encoding and refinement of the carrier *)
Theorem faithful_reencode (T A A' : Type) (W : T -> Prop) (alpha : T -> A) (S : A -> Prop)
    (alpha' : T -> A') (S' : A' -> Prop) Q :
  (forall x, W x -> (S (alpha x) <-> S' (alpha' x))) ->
  Faithful T A W alpha S Q -> Faithful T A' W alpha' S' Q.
Proof.
  intros E F. apply faithful_iff. intros x Wx. rewrite <- (E x Wx). exact (proj1 (faithful_iff _ _ _ _ _ Q) F x Wx).
Qed.

Theorem faithful_refine (T A A' : Type) (W : T -> Prop) (alpha : T -> A) (S : A -> Prop)
    (alpha' : T -> A') (f : A' -> A) Q :
  (forall x, W x -> alpha x = f (alpha' x)) ->
  Faithful T A W alpha S Q -> Faithful T A' W alpha' (fun a => S (f a)) Q.
Proof. intros E. apply faithful_reencode. intros x Wx. rewrite (E x Wx). reflexivity. Qed.

(** ** MT74/MT75: stages *)
Section Stages.
  Variables (T O A : Type) (W : T -> Prop) (beta : T -> O) (alpha : O -> A)
    (QT : T -> Prop) (QO : O -> Prop) (QA : A -> Prop) (S : A -> Prop).

  (** The three stages, each with two directions, all on [W]. *)
  Definition StageSound : Prop :=
    (forall t, W t -> QO (beta t) -> QT t) /\
    (forall t, W t -> QA (alpha (beta t)) -> QO (beta t)) /\
    (forall t, W t -> S (alpha (beta t)) -> QA (alpha (beta t))).
  Definition StageComplete : Prop :=
    (forall t, W t -> QT t -> QO (beta t)) /\
    (forall t, W t -> QO (beta t) -> QA (alpha (beta t))) /\
    (forall t, W t -> QA (alpha (beta t)) -> S (alpha (beta t))).

  Definition carrier (t : T) : A := alpha (beta t).

  Theorem compose_sound : StageSound -> Sound T A W carrier S QT.
  Proof. intros (H1 & H2 & H3) t Wt St. exact (H1 t Wt (H2 t Wt (H3 t Wt St))). Qed.

  Theorem compose_complete : StageComplete -> Complete T A W carrier S QT.
  Proof. intros (H1 & H2 & H3) t Wt Q. exact (H3 t Wt (H2 t Wt (H1 t Wt Q))). Qed.

  Theorem compose_faithful : StageSound -> StageComplete -> Faithful T A W carrier S QT.
  Proof. intros So Co. split; [exact (compose_sound So)|exact (compose_complete Co)]. Qed.
End Stages.

(** A stage that is only sound: on [bool], the criterion holds of [true]
    only, every other stage is the identity and exact, and the last stage
    is sound and not complete.  The composite is sound and not complete. *)
Definition allb2 (_ : bool) : Prop := True.
Definition qtrue (b : bool) : Prop := b = true.
Definition sfalse (_ : bool) : Prop := False.

Theorem one_way_stage :
  StageSound bool bool bool allb2 (fun b => b) (fun b => b) qtrue qtrue qtrue sfalse /\
  ~ StageComplete bool bool bool allb2 (fun b => b) (fun b => b) qtrue qtrue qtrue sfalse /\
  Sound bool bool allb2 (carrier bool bool bool (fun b => b) (fun b => b)) sfalse qtrue /\
  ~ Complete bool bool allb2 (carrier bool bool bool (fun b => b) (fun b => b)) sfalse qtrue.
Proof.
  split; [split; [intros t _ H; exact H|split; [intros t _ H; exact H|intros t _ []]]|].
  split; [intros (_ & _ & H3); exact (H3 true Logic.I eq_refl)|].
  split; [intros t _ []|]. intros H. exact (H true Logic.I eq_refl).
Qed.

(** ** MT72: three kinds of completeness *)
Definition Exhaustive {A : Type} (WF : A -> Prop) (V : A -> Prop) (Vs : list (A -> Prop)) : Prop :=
  forall a, WF a -> (V a <-> exists P, In P Vs /\ P a).

(** Internal exhaustiveness says nothing about an independent criterion:
    on [bool] the violation [V := b = false] is exactly its one named
    class, and the safety predicate [~ V] is not complete for the
    criterion "always safe". *)
Theorem exhaustive_not_complete :
  Exhaustive allb2 (fun b => b = false) [fun b => b = false] /\
  ~ Complete bool bool allb2 (fun b => b) (fun b => ~ b = false) (fun _ => True).
Proof.
  split.
  - intros a _. split; [intros H; exists (fun b => b = false); split; [left; reflexivity|exact H]|].
    intros (P & [<-|[]] & H). exact H.
  - intros H. exact (H false Logic.I Logic.I eq_refl).
Qed.

(** Semantic completeness says nothing about the named classes: the
    predicate is complete (indeed faithful) for its own criterion while the
    list of classes is empty, hence not exhaustive. *)
Theorem complete_not_exhaustive :
  Faithful bool bool allb2 (fun b => b) qtrue qtrue /\
  ~ Exhaustive allb2 (fun b => ~ qtrue b) [].
Proof.
  split; [split; intros x _ H; exact H|].
  intros H. destruct (proj1 (H false Logic.I) (fun E => ltac:(discriminate E))) as (P & [] & _).
Qed.

(** ** MT79: finite samples *)
Definition SampleAgree {T A : Type} (ls : list T) (alpha : T -> A) (S : A -> Prop) (Q : T -> Prop) : Prop :=
  forall x, In x ls -> (Q x <-> S (alpha x)).

(** For any finite list of samples and any point of [W] outside it, there
    is a criterion that agrees with the predicate on every sample and is
    not faithful on [W]. *)
Theorem sample_not_faithful (T A : Type) (W : T -> Prop) (alpha : T -> A) (S : A -> Prop) (ls : list T) (x0 : T) :
  W x0 -> ~ In x0 ls ->
  exists Q, SampleAgree ls alpha S Q /\ ~ Faithful T A W alpha S Q.
Proof.
  intros W0 N0.
  exists (fun x => (In x ls /\ S (alpha x)) \/ (~ In x ls /\ ~ S (alpha x))). split.
  - intros x I. split; [intros [(_ & H)|(N & _)]; [exact H|contradiction]|intros H; left; split; assumption].
  - intros F. pose proof (proj1 (faithful_iff _ _ _ _ _ _) F x0 W0) as E.
    assert (NS : ~ S (alpha x0)).
    { intros Sx. destruct (proj2 E Sx) as [(I & _)|(_ & NS)]; [exact (N0 I)|exact (NS Sx)]. }
    exact (NS (proj1 E (or_intror (conj N0 NS)))).
Qed.

(** MT-F23: the range of the sample result.  With the whole domain
    sampled, sample agreement is faithfulness; with samples inside the
    domain, faithfulness gives sample agreement.  [sample_not_faithful]
    needs a point of [W] outside the sample and builds the criterion from
    the sample: it refutes the inference rule, not any criterion fixed in
    advance. *)
Theorem sample_cover_faithful (T A : Type) (W : T -> Prop) (alpha : T -> A) (S : A -> Prop) (ls : list T) Q :
  (forall x, W x -> In x ls) -> SampleAgree ls alpha S Q -> Faithful T A W alpha S Q.
Proof. intros C H. apply faithful_iff. intros x Wx. exact (H x (C x Wx)). Qed.

Theorem faithful_sample (T A : Type) (W : T -> Prop) (alpha : T -> A) (S : A -> Prop) (ls : list T) Q :
  (forall x, In x ls -> W x) -> Faithful T A W alpha S Q -> SampleAgree ls alpha S Q.
Proof. intros I F x H. exact (proj1 (faithful_iff _ _ _ _ _ Q) F x (I x H)). Qed.

(** MT-F24: strict strength.  [between] gives one direction for a weaker
    or stronger criterion; with a strictness witness in [W] the other
    direction fails. *)
Section Strength.
  Variables (T A : Type) (W : T -> Prop) (alpha : T -> A) (S : A -> Prop) (Q Q' : T -> Prop).

  Theorem strictly_stronger :
    Faithful T A W alpha S Q -> (forall x, W x -> Q' x -> Q x) -> (exists x, W x /\ Q x /\ ~ Q' x) ->
    Complete T A W alpha S Q' /\ ~ Sound T A W alpha S Q'.
  Proof.
    intros (So & Co) I (x & Wx & Qx & N). split; [exact (complete_strengthen _ _ _ _ _ Q' Q I Co)|].
    intros So'. exact (N (So' x Wx (Co x Wx Qx))).
  Qed.

  Theorem strictly_weaker :
    Faithful T A W alpha S Q -> (forall x, W x -> Q x -> Q' x) -> (exists x, W x /\ Q' x /\ ~ Q x) ->
    Sound T A W alpha S Q' /\ ~ Complete T A W alpha S Q'.
  Proof.
    intros (So & Co) I (x & Wx & Qx & N). split; [exact (sound_weaken _ _ _ _ _ Q Q' I So)|].
    intros Co'. exact (N (So x Wx (Co' x Wx Qx))).
  Qed.

  Theorem equiv_faithful :
    (forall x, W x -> (Q' x <-> Q x)) -> Faithful T A W alpha S Q -> Faithful T A W alpha S Q'.
  Proof.
    intros E F. apply faithful_iff. intros x Wx. rewrite (E x Wx).
    exact (proj1 (faithful_iff _ _ _ _ _ Q) F x Wx).
  Qed.
End Strength.

(** ** MT78: domains *)
Theorem faithful_sub (T A : Type) (W W' : T -> Prop) (alpha : T -> A) (S : A -> Prop) Q :
  (forall x, W' x -> W x) -> Faithful T A W alpha S Q -> Faithful T A W' alpha S Q.
Proof. intros I (So & Co). split; intros x Wx; [apply So|apply Co]; apply I; exact Wx. Qed.

Theorem faithful_union (T A : Type) (W1 W2 : T -> Prop) (alpha : T -> A) (S : A -> Prop) Q :
  Faithful T A W1 alpha S Q -> Faithful T A W2 alpha S Q ->
  Faithful T A (fun x => W1 x \/ W2 x) alpha S Q.
Proof.
  intros (S1 & C1) (S2 & C2). split; intros x [W|W]; [apply S1|apply S2|apply C1|apply C2]; exact W.
Qed.

Theorem sub_not_sup :
  Faithful bool bool (fun b => b = true) (fun b => b) qtrue (fun _ => True) /\
  ~ Faithful bool bool allb2 (fun b => b) qtrue (fun _ => True).
Proof.
  split; [split; intros x Wx _; [exact Logic.I|exact Wx]|].
  intros (_ & Co). discriminate (Co false Logic.I Logic.I).
Qed.

Definition Discriminating {T : Type} (W : T -> Prop) (Q : T -> Prop) : Prop :=
  (exists x, W x /\ Q x) /\ (exists y, W y /\ ~ Q y).

(** Two criteria constant on a subdomain agree there, whatever they say
    elsewhere; agreement on such a subdomain is no evidence of shared
    meaning. *)
Theorem vacuous_equiv :
  (forall x, (fun b => b = true) x -> ((fun _ : bool => True) x <-> qtrue x)) /\
  ~ Discriminating (fun b => b = true) qtrue /\
  ~ (forall x, allb2 x -> ((fun _ : bool => True) x <-> qtrue x)) /\
  Discriminating allb2 qtrue.
Proof.
  split; [intros x Wx; split; [intros _; exact Wx|intros _; exact Logic.I]|].
  split; [intros (_ & y & Wy & N); exact (N Wy)|].
  split; [intros H; discriminate (proj1 (H false Logic.I) Logic.I)|].
  split; [exists true; split; [exact Logic.I|reflexivity]|exists false; split; [exact Logic.I|discriminate]].
Qed.
