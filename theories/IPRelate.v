(** * IP09 (file IPRelate): intent equivalence against raw equality, normalisation equality and field semantics

    Abstract part (no HTTP); the comparison with the SD policies is in
    IPBridge.

    Raw content.  [raw_ieq]: equal messages are intent-equivalent (for any
    interpretation and observer); [ieq_not_raw]: not conversely.  Raw
    equality is defined only within one message space; across protocols
    intent equivalence is the only one of the three that is typed.

    Every "equality of a computed value" is an intent equivalence.
    [ker_ieq]: [σ x = σ y] iff [x] and [y] are intent-equivalent for the
    deterministic interpretation [fsem σ] and the finest observer.  Raw
    equality ([σ] the identity), normalisation equality ([σ] a
    normaliser) and field-semantic equality ([σ] a field reading) are
    all of this form; they differ in the interpretation, not in the
    notion of preservation.  [ieq_largest]: for a fixed interpretation,
    finest-observer equivalence is the largest relation on which the
    interpretation is invariant.

    Normalisation.  A normaliser [norm : M -> M] is meaning-invariant
    ([NormInv]) if a message and its normal form have the same intents.
    [norm_ip_iff]: [NormInv] is exactly "the normaliser, as a
    transformation, is exact for the finest observer"; [norm_ip]: then it
    is exact for every observer.  [normeq_ieq]: under [NormInv], equal
    normal forms give intent equivalence; [ieq_normeq]: the converse needs
    [Canonical] (intent-equivalent messages have the same normal form);
    [norm_char]: with both, normalisation equality is intent
    equivalence.  Counterexamples: [normeq_not_ieq] (a normaliser that
    merges messages of different meaning), [ieq_not_normeq] (a
    normaliser that keeps apart messages of the same meaning).

    Transformations.  [NormPres norm T]: every output has the input's
    normal form.  [normpres_ip]: under [NormInv] it gives [IPExact];
    [normpres_not_ip], [ip_not_normpres]: neither implies the other in
    general.

    Field semantics.  An interpretation [Factors] through a field view
    [fs : M -> F] and an interpretation of field values [G : Sem F I]
    when [S x = G (fs x)].  [factor_ieq]: then intent equivalence of
    messages is intent equivalence of their field views, for every
    observer; [field_ieq]: equal field views give intent equivalence.  So
    field-semantic equality is sufficient for intent preservation only
    for an interpretation that factors through the fields compared;
    [field_not_factor]: equal field views and different intents when the
    interpretation reads something the view drops. *)
From Stdlib Require Import Setoid.
From FvHttp Require Import IPIntent IPPreserve IPRefine.

(** ** Raw content *)
Theorem raw_ieq {M I} (S : Sem M I) O x y : x = y -> IEq S S O x y.
Proof. intros <-. apply ieq_refl. Qed.

Theorem ieq_not_raw : IEq (fsem (fun _ : nat => tt)) (fsem (fun _ : nat => tt)) (obs_eq unit) 0 1 /\ 0 <> 1.
Proof. split; [apply ieq_fsem; reflexivity|discriminate]. Qed.

(** ** Computed values *)
Theorem ker_ieq {M V} (σ : M -> V) x y : σ x = σ y <-> IEq (fsem σ) (fsem σ) (obs_eq V) x y.
Proof. rewrite ieq_fsem. reflexivity. Qed.

Theorem ieq_largest {M I} (S : Sem M I) (R : M -> M -> Prop) :
  (forall x y, R x y -> forall i, S x i <-> S y i) <-> (forall x y, R x y -> IEq S S (obs_eq I) x y).
Proof. split; intros H x y Rxy; [apply ieq_eq, H, Rxy|apply ieq_eq, H, Rxy]. Qed.

(** ** Normalisation *)
Section Norm.
  Context {M I : Type} (S : Sem M I) (norm : M -> M).

  Definition NormInv : Prop := forall x i, S (norm x) i <-> S x i.
  Definition Canonical : Prop := forall x y, IEq S S (obs_eq I) x y -> norm x = norm y.
  Definition NormPres (T : Trans M M) : Prop := forall x y, T x y -> norm x = norm y.

  Theorem norm_ip_iff : NormInv <-> IPExactF S S (obs_eq I) norm.
  Proof.
    unfold IPExactF. split.
    - intros H x. apply ieq_eq. intros i. symmetry. apply H.
    - intros H x i. symmetry. apply (proj1 (ieq_eq S S x (norm x)) (H x)).
  Qed.

  Theorem norm_ip O : NormInv -> IPExactF S S O norm.
  Proof.
    intros H. apply ipf_exact_graph. apply (ip_exact_finer (obs_eq I) O (finer_eq O)).
    apply ipf_exact_graph, norm_ip_iff, H.
  Qed.

  Theorem normeq_ieq O x y : NormInv -> norm x = norm y -> IEq S S O x y.
  Proof.
    intros H E. pose proof (norm_ip O H) as K.
    exact (ieq_trans _ _ _ _ _ _ _ (K x) (ieq_trans _ _ _ _ _ _ _ (raw_ieq S O _ _ E) (ieq_sym _ _ _ _ _ (K y)))).
  Qed.

  Theorem ieq_normeq x y : Canonical -> IEq S S (obs_eq I) x y -> norm x = norm y.
  Proof. intros C. apply C. Qed.

  Theorem norm_char x y : NormInv -> Canonical -> (norm x = norm y <-> IEq S S (obs_eq I) x y).
  Proof. intros H C. split; [apply normeq_ieq, H|apply C]. Qed.

  Theorem normpres_ip O T : NormInv -> NormPres T -> IPExact S S O T.
  Proof. intros H P x y Txy. apply normeq_ieq; [exact H|exact (P x y Txy)]. Qed.
End Norm.

(** A normaliser that merges different meanings (every [nat] to [0]), and one that keeps apart equal meanings
    (the identity, on an interpretation where every message means the same). *)
Theorem normeq_not_ieq :
  (fun _ : nat => 0) 1 = (fun _ : nat => 0) 2 /\ ~ IEq (fsem (fun n : nat => n)) (fsem (fun n : nat => n)) (obs_eq nat) 1 2 /\
  ~ NormInv (fsem (fun n : nat => n)) (fun _ => 0).
Proof.
  split; [reflexivity|]. split; [rewrite ieq_fsem; discriminate|].
  intros H. specialize (H 1 1). unfold fsem in H. destruct H as [_ H]. discriminate (H eq_refl).
Qed.

Theorem ieq_not_normeq :
  IEq (fsem (fun _ : nat => tt)) (fsem (fun _ : nat => tt)) (obs_eq unit) 1 2 /\ (fun n : nat => n) 1 <> (fun n : nat => n) 2 /\
  ~ Canonical (fsem (fun _ : nat => tt)) (fun n => n).
Proof.
  split; [apply ieq_fsem; reflexivity|]. split; [discriminate|].
  intros C. discriminate (C 1 2 (proj2 (ieq_fsem (fun _ : nat => tt) (fun _ : nat => tt) (obs_eq unit) 1 2) eq_refl)).
Qed.

Theorem normpres_not_ip :
  NormPres (fun _ : nat => 0) (fun x y => y = S x) /\ ~ IPExact (fsem (fun n : nat => n)) (fsem (fun n => n)) (obs_eq nat) (fun x y => y = S x).
Proof.
  split; [intros x y _; reflexivity|]. intros H. specialize (H 0 1 eq_refl). rewrite ieq_fsem in H. discriminate H.
Qed.

Theorem ip_not_normpres :
  IPExact (fsem (fun _ : nat => tt)) (fsem (fun _ : nat => tt)) (obs_eq unit) (fun x y => y = S x) /\
  ~ NormPres (fun n : nat => n) (fun x y => y = S x).
Proof.
  split; [intros x y _; apply ieq_fsem; reflexivity|]. intros H. discriminate (H 0 1 eq_refl).
Qed.

(** ** Field semantics *)
Definition Factors {M F I} (S : Sem M I) (fs : M -> F) (G : Sem F I) : Prop := forall x i, S x i <-> G (fs x) i.

Theorem factor_ieq {M F I} (S : Sem M I) (fs : M -> F) (G : Sem F I) O x y :
  Factors S fs G -> (IEq S S O x y <-> IEq G G O (fs x) (fs y)).
Proof.
  intros H. assert (K : forall z i, Seen S O z i <-> Seen G O (fs z) i).
  { intros z i. split; intros (i' & Si & E); exists i'; split; try exact E; apply H, Si. }
  unfold IEq. split; intros Q i.
  - rewrite <- !K. apply Q.
  - rewrite !K. apply Q.
Qed.

Theorem field_ieq {M F I} (S : Sem M I) (fs : M -> F) (G : Sem F I) O x y :
  Factors S fs G -> fs x = fs y -> IEq S S O x y.
Proof. intros H E. apply (factor_ieq S fs G O x y H). rewrite E. apply ieq_refl. Qed.

(** The interpretation reads the second component, the field view keeps the first. *)
Theorem field_not_factor :
  fst (0, true) = fst (0, false) /\
  ~ IEq (fsem (@snd nat bool)) (fsem (@snd nat bool)) (obs_eq bool) (0, true) (0, false) /\
  ~ exists G : Sem nat bool, Factors (fsem (@snd nat bool)) fst G.
Proof.
  split; [reflexivity|]. split; [rewrite ieq_fsem; discriminate|].
  intros (G & H). pose proof (proj1 (H (0, true) true) eq_refl) as A. apply (H (0, false)) in A.
  discriminate A.
Qed.
