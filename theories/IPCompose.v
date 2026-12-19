(** * IP07 (file IPCompose): sequential composition of intent-preserving transformations

    [comp T U x z := exists y, T x y /\ U y z] (relational composition;
    for functions, [graph_comp]).

    Same intermediate interpretation.  If both stages are judged against
    the same interpretation [S2] of the intermediate space, the three
    guarantees compose with no extra hypothesis: [ip_exact_comp],
    [ip_sound_comp], [ip_complete_comp], [ipf_exact_comp] (functions),
    [ip_exact_iter] (n stages of one transformation on one space).

    Acceptance needs a range condition: [ipaccept_comp] asks that every
    output of the first stage on [D] be in the domain [D'] of the second;
    [ipaccept_comp_needs_range]: without it the composite may reject an
    input of [D] although each stage accepts and preserves on its own
    domain.

    Different intermediate interpretations.  A stage is judged against
    the interpretation it uses: the first stage writes [y] meaning
    [S2 y], the second reads [y] as [S2' y].  [ip_exact_comp_agree]: the
    composite is exact if the two readings of every intermediate message
    the first stage produces are intent-equivalent ([IEq S2 S2' O y y]);
    [ip_exact_comp_needs_agree]: without that, both stages exact (each
    against its own reading) and the composite not.  This is the
    abstract shape of a reader discrepancy: each component is correct by
    its own reading of the intermediate message.  [ip_exact_comp_agree_iff]:
    for exact stages, the agreement is necessary as well as sufficient
    on the messages that the first stage produces and the second
    consumes.

    Composition does not reflect preservation: [comp_not_reflect], an
    exact composite of two stages neither of which is exact against the
    chosen intermediate interpretation.  Mixed guarantees do not compose
    into either: [sound_complete_comp_neither]. *)
From Stdlib Require Import Setoid.
From FvHttp Require Import IPIntent IPPreserve.

Definition comp {M1 M2 M3} (T : Trans M1 M2) (U : Trans M2 M3) : Trans M1 M3 := fun x z => exists y, T x y /\ U y z.

Lemma graph_comp {M1 M2 M3} (f : M1 -> M2) (g : M2 -> M3) x z : comp (graph f) (graph g) x z <-> graph (fun a => g (f a)) x z.
Proof. unfold comp, graph. split; [intros (y & -> & ->); reflexivity|intros ->; exists (f x); auto]. Qed.

Section Comp.
  Context {M1 M2 M3 I : Type} (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) (O : Observer I).

  Theorem ip_exact_comp T U : IPExact S1 S2 O T -> IPExact S2 S3 O U -> IPExact S1 S3 O (comp T U).
  Proof. intros H K x z (y & Txy & Uyz). exact (ieq_trans _ _ _ _ _ _ _ (H x y Txy) (K y z Uyz)). Qed.

  Theorem ip_sound_comp T U : IPSound S1 S2 O T -> IPSound S2 S3 O U -> IPSound S1 S3 O (comp T U).
  Proof. intros H K x z (y & Txy & Uyz). exact (isub_trans _ _ _ _ _ _ _ (K y z Uyz) (H x y Txy)). Qed.

  Theorem ip_complete_comp T U : IPComplete S1 S2 O T -> IPComplete S2 S3 O U -> IPComplete S1 S3 O (comp T U).
  Proof. intros H K x z (y & Txy & Uyz). exact (isub_trans _ _ _ _ _ _ _ (H x y Txy) (K y z Uyz)). Qed.

  Theorem ipf_exact_comp f g : IPExactF S1 S2 O f -> IPExactF S2 S3 O g -> IPExactF S1 S3 O (fun x => g (f x)).
  Proof. intros H K x. exact (ieq_trans _ _ _ _ _ _ _ (H x) (K (f x))). Qed.

  Theorem ipaccept_comp (D : M1 -> Prop) (D' : M2 -> Prop) T U :
    IPAccept S1 S2 O D T -> IPAccept S2 S3 O D' U -> (forall x y, D x -> T x y -> D' y) -> IPAccept S1 S3 O D (comp T U).
  Proof.
    intros (Hi & Ha & Hp) (Ki & Ka & Kp) R. split; [exact Hi|]. split.
    - intros x Dx. destruct (Ha x Dx) as (y & Txy). destruct (Ka y (R x y Dx Txy)) as (z & Uyz). exists z, y. auto.
    - intros x z Dx (y & Txy & Uyz). exact (ieq_trans _ _ _ _ _ _ _ (Hp x y Dx Txy) (Kp y z (R x y Dx Txy) Uyz)).
  Qed.

  (** Two readings of the intermediate space. *)
  Theorem ip_exact_comp_agree (S2' : Sem M2 I) T U :
    IPExact S1 S2 O T -> IPExact S2' S3 O U -> (forall x y, T x y -> IEq S2 S2' O y y) -> IPExact S1 S3 O (comp T U).
  Proof.
    intros H K A x z (y & Txy & Uyz).
    exact (ieq_trans _ _ _ _ _ _ _ (ieq_trans _ _ _ _ _ _ _ (H x y Txy) (A x y Txy)) (K y z Uyz)).
  Qed.

  Theorem ip_exact_comp_agree_iff (S2' : Sem M2 I) T U x y z :
    IPExact S1 S2 O T -> IPExact S2' S3 O U -> T x y -> U y z ->
    (IEq S1 S3 O x z <-> IEq S2 S2' O y y).
  Proof.
    intros H K Txy Uyz. pose proof (H x y Txy) as A. pose proof (K y z Uyz) as B. split.
    - intros C. exact (ieq_trans _ _ _ _ _ _ _ (ieq_sym _ _ _ _ _ A) (ieq_trans _ _ _ _ _ _ _ C (ieq_sym _ _ _ _ _ B))).
    - intros C. exact (ieq_trans _ _ _ _ _ _ _ (ieq_trans _ _ _ _ _ _ _ A C) B).
  Qed.
End Comp.

Theorem ip_exact_iter {M I} (S : Sem M I) O (T : Trans M M) :
  IPExact S S O T -> forall n, IPExact S S O (Nat.iter n (fun R => comp R T) eq).
Proof.
  intros H n. induction n as [|n IH]; [apply ip_id_exact|]. cbn. exact (ip_exact_comp S S S O _ T IH H).
Qed.

(** ** Counterexamples, on [bool] *)
Definition sid : Sem bool bool := fsem (fun b => b).
Definition sneg : Sem bool bool := fsem negb.

Lemma sid_sneg_not b : ~ IEq sid sneg (obs_eq bool) b b.
Proof. unfold sid, sneg. rewrite ieq_fsem. destruct b; discriminate. Qed.

(** Both stages exact against their own reading of the intermediate message; the composite is not. *)
Theorem ip_exact_comp_needs_agree :
  IPExact sid sid (obs_eq bool) eq /\ IPExact sneg sid (obs_eq bool) (graph negb) /\
  ~ IPExact sid sid (obs_eq bool) (comp eq (graph negb)).
Proof.
  split; [apply ip_id_exact|]. split.
  - intros y z ->. unfold sneg, sid. rewrite ieq_fsem. reflexivity.
  - intros H. specialize (H true false (ex_intro _ true (conj eq_refl eq_refl))). unfold sid in H.
    rewrite ieq_fsem in H. discriminate H.
Qed.

(** The composite is exact, neither stage is (against the intermediate reading [sneg]). *)
Theorem comp_not_reflect :
  IPExact sid sid (obs_eq bool) (comp eq eq) /\ ~ IPExact sid sneg (obs_eq bool) eq /\ ~ IPExact sneg sid (obs_eq bool) eq.
Proof.
  split; [intros x z (y & <- & <-); apply ieq_refl|]. split.
  - intros H. exact (sid_sneg_not true (H true true eq_refl)).
  - intros H. exact (sid_sneg_not true (ieq_sym _ _ _ _ _ (H true true eq_refl))).
Qed.

(** Acceptance: each stage accepts and preserves on its domain; the composite rejects.  Every
    message of [bool] means the same here ([sconst]), so only acceptance can fail. *)
Definition sconst : Sem bool unit := fsem (fun _ => tt).

Theorem ipaccept_comp_needs_range :
  IPAccept sconst sconst (obs_eq unit) (fun b => b = true) (graph negb) /\
  IPAccept sconst sconst (obs_eq unit) (fun b => b = true) (pgraph (fun b : bool => if b then Some b else None)) /\
  ~ IPAccept sconst sconst (obs_eq unit) (fun b => b = true)
      (comp (graph negb) (pgraph (fun b : bool => if b then Some b else None))).
Proof.
  split; [|split].
  - apply ipaccept_graph. split; [intros; apply fsem_interpretable|]. intros x _. unfold sconst. apply ieq_fsem. reflexivity.
  - apply ipaccept_pgraph. intros x ->. split; [apply fsem_interpretable|]. exists true. split; [reflexivity|apply ieq_refl].
  - intros (_ & Ha & _). destruct (Ha true eq_refl) as (z & y & E1 & E2). unfold graph in E1. subst y.
    discriminate E2.
Qed.

(** Mixed guarantees: a sound stage then a complete one give neither.  Message 0 means [true],
    message 1 means nothing, message 2 means [false]. *)
Definition s3 : Sem nat bool := fun n i => (n = 0 /\ i = true) \/ (n = 2 /\ i = false).

Theorem sound_complete_comp_neither :
  IPSound s3 s3 (obs_eq bool) (fun x y => x = 0 /\ y = 1) /\ IPComplete s3 s3 (obs_eq bool) (fun y z => y = 1 /\ z = 2) /\
  ~ IPSound s3 s3 (obs_eq bool) (comp (fun x y => x = 0 /\ y = 1) (fun y z => y = 1 /\ z = 2)) /\
  ~ IPComplete s3 s3 (obs_eq bool) (comp (fun x y => x = 0 /\ y = 1) (fun y z => y = 1 /\ z = 2)).
Proof.
  assert (N1 : ~ Interpretable s3 1) by (intros (i & Hi); unfold s3 in Hi; destruct Hi as [[E _]|[E _]]; discriminate E).
  assert (C : comp (fun x y => x = 0 /\ y = 1) (fun y z => y = 1 /\ z = 2) 0 2) by (exists 1; auto).
  split; [apply sound_into_junk; intros x y [_ ->]; exact N1|]. split; [apply complete_from_junk; intros y z [-> _]; exact N1|].
  split.
  - intros H. specialize (H 0 2 C false (seen_intro _ _ _ _ (or_intror (conj eq_refl eq_refl)))).
    apply (proj1 (seen_eq _ _ _)) in H. unfold s3 in H. destruct H as [[_ E]|[E _]]; discriminate E.
  - intros H. specialize (H 0 2 C true (seen_intro _ _ _ _ (or_introl (conj eq_refl eq_refl)))).
    apply (proj1 (seen_eq _ _ _)) in H. unfold s3 in H. destruct H as [[E _]|[_ E]]; discriminate E.
Qed.
