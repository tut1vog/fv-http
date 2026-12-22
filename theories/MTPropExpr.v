(** * MT61–MT67, MT-F16, MT-F18 (file MTPropExpr): property-relative expressiveness

    The question changes from "does the abstraction express the whole
    behaviour?" to "does it express the security property in question?".
    Everything here is abstract (a type [T] of executions or
    implementations, a domain [W], an abstraction [alpha : T -> O]); the
    examples are on [bool] and [unit], not HTTP.

    - MT62, three equivalences on [W]: an implementation-level relation
      [I] (a parameter), observational equivalence [EqA alpha] (same
      abstraction) and property equivalence [EqQ Q] (same truth value).
    - MT63: [ObsSufficient W alpha Q] is exactly [EqA alpha] included in
      [EqQ Q] on [W] ([suff_iff_incl], from
      [MTSufficiency.obs_sufficient_iff]); [I] is included in [EqA alpha]
      exactly when [I] preserves the abstraction ([incl_ia]); the chain
      gives [I] included in [EqQ Q] ([chain_incl]).  The second
      inclusion is the sufficiency to be proved for each pair: it is never
      a hypothesis of this file.
    - MT64, every inclusion is strict and none reverses, on finite
      models ([strict_ia], [strict_aq], [fail_ia], [fail_aq]).
    - MT65 [refine_rel]: [MTSufficiency.refine_sufficient] in the
      relational form; [kernel_suff]: sufficiency depends on the
      abstraction only through its kernel on [W].
    - MT66, a family [Qf : J -> T -> Prop] of properties.
      [FamilySufficient] (one inclusion into the joint property
      equivalence), [EachSufficient] (each member has a predicate),
      [UniformSufficient] (one map from indices to predicates).
      [family_iff_each], [uniform_iff_family]: the three coincide, and the
      uniform map is built from [PSRealize.DiaW] without any choice
      principle ([uniform_canonical]).  [BoolUniform] (a Boolean
      predicate for each index) is strictly stronger: with the identity
      abstraction it holds for every one-member family on [unit] only if
      excluded middle holds ([bool_uniform_lem]).
      [conj_of_family]: family sufficiency gives sufficiency of the
      conjunction; [conj_not_family]: not conversely.
    - MT67, the bridge to the whole behaviour [b : T -> B].
      [Separates Qf b]: properties of the family agree only on equal
      behaviours.  [fam_full]: for a fixed abstraction, family sufficiency
      and separation give that the abstraction keeps the behaviour;
      [full_fam]: if every member is a function of the behaviour, keeping
      the behaviour gives family sufficiency; [fam_iff_full]: under both
      conditions the two coincide.  For all abstractions at once, on
      kernels: [FamEq] is the coarsest sufficient kernel
      ([fameq_coarsest]), so "every sufficient kernel keeps the
      behaviour" holds exactly when the family separates behaviours
      ([all_kernels_iff]).  [prop_weaker]: without separation, a property
      family can be expressed by an abstraction that loses the behaviour.
    - MT-F16 [carrier_to_property]: if a carrier factors through the
      observation, every property of the carrier is observation
      sufficient; [property_not_carrier]: not conversely.
    - MT-F18, families of models [K]: [PerModel] (each model has its own
      observation predicate) and [UniformModels] (one predicate for all
      models).  [uniform_per_model]; [per_model_not_uniform];
      [uniform_iff_union]: uniform sufficiency is sufficiency on the
      disjoint union of the models.

    No axiom; classical principles appear only as conclusions to be
    avoided ([bool_uniform_lem]). *)
From Stdlib Require Import Bool.
From FvHttp Require Import PSRealize MTSufficiency.

(** ** MT62 *)
Section Eqs.
  Variables (T O : Type) (W : T -> Prop) (alpha : T -> O).

  Definition EqA (x y : T) : Prop := alpha x = alpha y.
  Definition EqQ (Q : T -> Prop) (x y : T) : Prop := Q x <-> Q y.
  Definition InclW (R1 R2 : T -> T -> Prop) : Prop := forall x y, W x -> W y -> R1 x y -> R2 x y.

  (** ** MT63 *)
  Theorem suff_iff_incl Q : ObsSufficient T O W alpha Q <-> InclW EqA (EqQ Q).
  Proof. rewrite obs_sufficient_iff. split; intros H x y Wx Wy E; exact (H x y Wx Wy E). Qed.

  Theorem incl_ia (I : T -> T -> Prop) : InclW I EqA <-> forall x y, W x -> W y -> I x y -> alpha x = alpha y.
  Proof. reflexivity. Qed.

  Theorem chain_incl (I : T -> T -> Prop) Q : InclW I EqA -> ObsSufficient T O W alpha Q -> InclW I (EqQ Q).
  Proof. intros H S. apply suff_iff_incl in S. intros x y Wx Wy Ixy. exact (S x y Wx Wy (H x y Wx Wy Ixy)). Qed.

  (** ** MT65 *)
  Theorem kernel_suff (O' : Type) (alpha' : T -> O') Q :
    (forall x y, W x -> W y -> (alpha x = alpha y <-> alpha' x = alpha' y)) ->
    (ObsSufficient T O W alpha Q <-> ObsSufficient T O' W alpha' Q).
  Proof.
    intros K. split; apply refine_sufficient; intros x y Wx Wy E; apply (K x y Wx Wy); exact E.
  Qed.
End Eqs.

Theorem refine_rel (T O1 O2 : Type) (W : T -> Prop) (a1 : T -> O1) (a2 : T -> O2) Q :
  InclW T W (EqA T O1 a1) (EqA T O2 a2) -> ObsSufficient T O2 W a2 Q -> ObsSufficient T O1 W a1 Q.
Proof. intros K. apply refine_sufficient. exact K. Qed.

(** ** MT64: finite separations *)
Definition allb (_ : bool) : Prop := True.

(** Observational equivalence does not give implementation equality. *)
Theorem strict_ia : InclW bool allb eq (EqA bool unit (fun _ => tt)) /\ ~ InclW bool allb (EqA bool unit (fun _ => tt)) eq.
Proof. split; [intros x y _ _ _; reflexivity|intros H; discriminate (H true false I I eq_refl)]. Qed.

(** Property equivalence does not give observational equivalence. *)
Theorem strict_aq : ObsSufficient bool bool allb (fun b => b) (fun _ => True) /\
  ~ InclW bool allb (EqQ bool (fun _ => True)) (EqA bool bool (fun b => b)).
Proof.
  split; [exists (fun _ => True); intros; reflexivity|].
  intros H. discriminate (H true false I I (conj (fun _ => I) (fun _ => I))).
Qed.

(** An implementation relation need not preserve the abstraction. *)
Theorem fail_ia : ~ InclW bool allb (fun _ _ => True) (EqA bool bool (fun b => b)).
Proof. intros H. discriminate (H true false I I I). Qed.

(** Observational equivalence need not preserve the property. *)
Theorem fail_aq : ~ ObsSufficient bool unit allb (fun _ => tt) (fun b => b = true).
Proof. exact (proj2 reach_matters). Qed.

(** ** MT66: families of properties *)
Section Family.
  Variables (T O J : Type) (W : T -> Prop) (alpha : T -> O) (Qf : J -> T -> Prop).

  Definition FamEq (x y : T) : Prop := forall i, Qf i x <-> Qf i y.
  Definition FamilySufficient : Prop := InclW T W (EqA T O alpha) FamEq.
  Definition EachSufficient : Prop := forall i, ObsSufficient T O W alpha (Qf i).
  Definition UniformSufficient : Prop := exists F : J -> O -> Prop, forall i x, W x -> (Qf i x <-> F i (alpha x)).
  Definition BoolUniform : Prop := exists D : J -> O -> bool, forall i x, W x -> (Qf i x <-> D i (alpha x) = true).

  Theorem family_iff_each : FamilySufficient <-> EachSufficient.
  Proof.
    split.
    - intros H i. apply suff_iff_incl. intros x y Wx Wy E. exact (H x y Wx Wy E i).
    - intros H x y Wx Wy E i. exact (proj1 (suff_iff_incl T O W alpha (Qf i)) (H i) x y Wx Wy E).
  Qed.

  (** The uniform map is the possibility image, index by index: no choice. *)
  Theorem uniform_canonical : FamilySufficient ->
    forall i x, W x -> (Qf i x <-> DiaW W alpha (Qf i) (alpha x)).
  Proof. intros H i x Wx. apply canonical_witness; [exact (proj1 family_iff_each H i)|exact Wx]. Qed.

  Theorem uniform_iff_family : UniformSufficient <-> FamilySufficient.
  Proof.
    split.
    - intros (F & H) x y Wx Wy E i. rewrite (H i x Wx), (H i y Wy), E. reflexivity.
    - intros H. exists (fun i => DiaW W alpha (Qf i)). exact (uniform_canonical H).
  Qed.

  Theorem bool_uniform_family : BoolUniform -> UniformSufficient.
  Proof. intros (D & H). exists (fun i o => D i o = true). exact H. Qed.

  Theorem bool_uniform_dec : BoolUniform -> forall i x, W x -> Qf i x \/ ~ Qf i x.
  Proof.
    intros (D & H) i x Wx. destruct (D i (alpha x)) eqn:E; [left|right]; rewrite (H i x Wx); [exact E|rewrite E; discriminate].
  Qed.

  Theorem conj_of_family i1 i2 : FamilySufficient -> ObsSufficient T O W alpha (fun x => Qf i1 x /\ Qf i2 x).
  Proof.
    intros H. apply suff_iff_incl. intros x y Wx Wy E. pose proof (H x y Wx Wy E) as F. unfold EqQ.
    rewrite (F i1), (F i2). reflexivity.
  Qed.
End Family.

(** A Boolean uniform map for every one-member family on [unit] is excluded middle. *)
Theorem bool_uniform_lem :
  (forall Q : unit -> Prop, BoolUniform unit unit unit (fun _ => True) (fun u => u) (fun _ => Q)) -> forall P : Prop, P \/ ~ P.
Proof.
  intros H P. exact (bool_uniform_dec unit unit unit _ _ _ (H (fun _ => P)) tt tt I).
Qed.

(** The conjunction can be sufficient while no member is. *)
Definition q12 (i : bool) (b : bool) : Prop := b = i.

Theorem conj_not_family :
  ObsSufficient bool unit allb (fun _ => tt) (fun b => q12 true b /\ q12 false b) /\
  ~ FamilySufficient bool unit bool allb (fun _ => tt) q12.
Proof.
  split.
  - exists (fun _ => False). intros b _. unfold q12. split; [intros (-> & E); discriminate E|intros []].
  - intros H. discriminate (proj1 (H true false I I eq_refl true) eq_refl).
Qed.

(** ** MT67: properties and the whole behaviour *)
Section Behaviour.
  Variables (T O B J : Type) (W : T -> Prop) (alpha : T -> O) (b : T -> B) (Qf : J -> T -> Prop).

  Definition Separates : Prop := InclW T W (FamEq T J Qf) (EqA T B b).
  Definition KeepsBehaviour : Prop := InclW T W (EqA T O alpha) (EqA T B b).
  Definition ThroughBehaviour : Prop := EachSufficient T B J W b Qf.

  Theorem fam_full : Separates -> FamilySufficient T O J W alpha Qf -> KeepsBehaviour.
  Proof. intros S F x y Wx Wy E. exact (S x y Wx Wy (F x y Wx Wy E)). Qed.

  Theorem full_fam : ThroughBehaviour -> KeepsBehaviour -> FamilySufficient T O J W alpha Qf.
  Proof.
    intros Tb K. apply (proj2 (family_iff_each T B J W b Qf)) in Tb.
    intros x y Wx Wy E. exact (Tb x y Wx Wy (K x y Wx Wy E)).
  Qed.

  Theorem fam_iff_full : Separates -> ThroughBehaviour -> (FamilySufficient T O J W alpha Qf <-> KeepsBehaviour).
  Proof. intros S Tb. split; [exact (fam_full S)|exact (full_fam Tb)]. Qed.

  (** For all abstractions at once, read on kernels (relations on [W]). *)
  Definition KSufficient (K : T -> T -> Prop) : Prop := InclW T W K (FamEq T J Qf).

  Theorem fameq_coarsest : KSufficient (FamEq T J Qf) /\ forall K, KSufficient K -> InclW T W K (FamEq T J Qf).
  Proof. split; [intros x y _ _ H; exact H|intros K H; exact H]. Qed.

  Theorem all_kernels_iff : (forall K, KSufficient K -> InclW T W K (EqA T B b)) <-> Separates.
  Proof. split; [intros H; apply H; exact (proj1 fameq_coarsest)|intros S K H x y Wx Wy Kxy; exact (S x y Wx Wy (H x y Wx Wy Kxy))]. Qed.

  (** Every abstraction is a kernel. *)
  Theorem kernel_of_alpha : FamilySufficient T O J W alpha Qf <-> KSufficient (EqA T O alpha).
  Proof. reflexivity. Qed.
End Behaviour.

(** Without separation a property family is expressed by an abstraction
    that loses the behaviour: the identity behaviour on [bool], the
    constant abstraction, the family [{True}]. *)
Theorem prop_weaker :
  FamilySufficient bool unit unit allb (fun _ => tt) (fun _ _ => True) /\
  ~ KeepsBehaviour bool unit bool allb (fun _ => tt) (fun b => b) /\
  ~ Separates bool bool unit allb (fun b => b) (fun _ _ => True).
Proof.
  split; [intros x y _ _ _ i; reflexivity|].
  split; [intros H; discriminate (H true false I I eq_refl)|].
  intros H. discriminate (H true false I I (fun _ => conj (fun _ => I) (fun _ => I))).
Qed.

(** ** MT-F16: carrier factorisation and property factorisation *)
Theorem carrier_to_property (T O A : Type) (W : T -> Prop) (beta : T -> O) (gamma : T -> A) (g : O -> A) :
  (forall x, W x -> gamma x = g (beta x)) -> forall P : A -> Prop, ObsSufficient T O W beta (fun x => P (gamma x)).
Proof. intros G P. exists (fun o => P (g o)). intros x Wx. rewrite (G x Wx). reflexivity. Qed.

(** A property of the carrier can be sufficient while the carrier does not factor. *)
Theorem property_not_carrier :
  ObsSufficient bool unit allb (fun _ => tt) (fun b => (fun _ : bool => True) b) /\
  ~ exists g : unit -> bool, forall x, allb x -> x = g tt.
Proof.
  split; [exists (fun _ => True); intros; reflexivity|].
  intros (g & G). pose proof (G true I) as A. pose proof (G false I) as B. rewrite <- A in B. discriminate B.
Qed.

(** ** MT-F18: one model, or one predicate for several models *)
Section Models.
  Variables (K T O : Type) (W : K -> T -> Prop) (alpha : K -> T -> O) (Q : K -> T -> Prop).

  Definition PerModel : Prop := forall m, ObsSufficient T O (W m) (alpha m) (Q m).
  Definition UniformModels : Prop := exists F : O -> Prop, forall m x, W m x -> (Q m x <-> F (alpha m x)).

  Theorem uniform_per_model : UniformModels -> PerModel.
  Proof. intros (F & H) m. exists F. exact (H m). Qed.

  (** The disjoint union of the models. *)
  Definition UW (p : K * T) : Prop := W (fst p) (snd p).
  Definition Ualpha (p : K * T) : O := alpha (fst p) (snd p).
  Definition UQ (p : K * T) : Prop := Q (fst p) (snd p).

  Theorem uniform_iff_union : UniformModels <-> ObsSufficient (K * T) O UW Ualpha UQ.
  Proof.
    split.
    - intros (F & H). exists F. intros [m x] Wx. exact (H m x Wx).
    - intros (F & H). exists F. intros m x Wx. exact (H (m, x) Wx).
  Qed.
End Models.

Theorem per_model_not_uniform :
  PerModel bool bool bool (fun _ => allb) (fun _ b => b) (fun m b => b = m) /\
  ~ UniformModels bool bool bool (fun _ => allb) (fun _ b => b) (fun m b => b = m).
Proof.
  split; [intros m; exists (fun o => o = m); intros x _; reflexivity|].
  intros (F & H). pose proof (proj1 (H true true I) eq_refl) as A. pose proof (proj2 (H false true I) A) as E. discriminate E.
Qed.
