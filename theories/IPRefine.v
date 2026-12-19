(** * IP08 (file IPRefine): observer refinement and intent preservation; degenerate observers

    [Finer O1 O2]: whatever [O1] cannot distinguish, [O2] cannot either
    ([O1] sees at least as much).  It is a preorder ([finer_refl],
    [finer_trans]) with least element [obs_eq] ([finer_eq]) and greatest
    element [obs_total] ([finer_total]); [obs_meet O1 O2] is the greatest
    lower bound ([meet_finer_l], [meet_finer_r], [meet_glb]).

    Monotonicity (the direction that holds): preservation for a finer
    observer gives preservation for a coarser one, for every guarantee:
    [ieq_finer], [isub_finer], [ip_exact_finer], [ip_sound_finer],
    [ip_complete_finer], [ipaccept_finer].  The proof uses reflexivity of
    the finer observer and transitivity of the coarser.

    Converse refuted: [finer_converse_fails] (the degenerate observer is
    preserved by negation on [bool], the identity observer is not).

    Refinement is exactly the preservation order ([finer_iff_ip]): [O1]
    is finer than [O2] iff, on the canonical interpretation (a message is
    its intent), every transformation exact for [O1] is exact for [O2].
    So comparing observers and comparing what they let through are the
    same question.

    Composition across observers: [ip_exact_comp_coarser], two stages
    exact for different observers compose into a stage exact for any
    common coarsening.

    Observers do not combine under nondeterminism: [meet_ieq_unamb], for
    unambiguous messages (at most one intent each), preserving for [O1]
    and for [O2] is preserving for [obs_meet O1 O2]; [meet_not_ieq],
    without unambiguity it is not (two messages with intents
    {(0,0),(1,1)} and {(0,1),(1,0)} agree on each coordinate's set of
    values and not on the pairs).

    Degenerate observer.  [total_ieq]: under [obs_total] intent
    equivalence is only "both interpretable or both not";
    [total_ipaccept]: any transformation that accepts on [D] and maps
    interpretable inputs to interpretable outputs accepts and preserves
    for [obs_total]; [degenerate_iff]: an observer makes every
    transformation exact on the canonical interpretation iff it relates
    all intents, i.e. is [obs_total] up to equivalence.  [obs_ker] of a
    constant function is such an observer ([ker_const_total]). *)
From Stdlib Require Import Setoid.
From FvHttp Require Import IPIntent IPPreserve IPCompose.

Definition Finer {I} (O1 O2 : Observer I) : Prop := forall i j, oeq O1 i j -> oeq O2 i j.

Lemma finer_refl {I} (O : Observer I) : Finer O O.
Proof. intros i j H. exact H. Qed.

Lemma finer_trans {I} (O1 O2 O3 : Observer I) : Finer O1 O2 -> Finer O2 O3 -> Finer O1 O3.
Proof. intros A B i j H. apply B, A, H. Qed.

Lemma finer_eq {I} (O : Observer I) : Finer (obs_eq I) O.
Proof. intros i j E. cbn in E. subst. apply o_refl. Qed.

Lemma finer_total {I} (O : Observer I) : Finer O (obs_total I).
Proof. intros i j _. exact Logic.I. Qed.

Lemma meet_finer_l {I} (O1 O2 : Observer I) : Finer (obs_meet O1 O2) O1.
Proof. intros i j [A _]. exact A. Qed.

Lemma meet_finer_r {I} (O1 O2 : Observer I) : Finer (obs_meet O1 O2) O2.
Proof. intros i j [_ B]. exact B. Qed.

Lemma meet_glb {I} (O O1 O2 : Observer I) : Finer O O1 -> Finer O O2 -> Finer O (obs_meet O1 O2).
Proof. intros A B i j H. split; [apply A, H|apply B, H]. Qed.

Lemma ker_finer {I V W} (f : I -> V) (g : V -> W) : Finer (obs_ker f) (obs_ker (fun i => g (f i))).
Proof. intros i j E. cbn in *. rewrite E. reflexivity. Qed.

(** ** Monotonicity *)
Section Mono.
  Context {I : Type} (O1 O2 : Observer I) (F : Finer O1 O2).

  Theorem isub_finer {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y : ISub S1 S2 O1 x y -> ISub S1 S2 O2 x y.
  Proof.
    rewrite !isub_lift. intros H i Si. destruct (H i Si) as (j & Sj & E). exists j. split; [exact Sj|apply F, E].
  Qed.

  Theorem ieq_finer {M1 M2} (S1 : Sem M1 I) (S2 : Sem M2 I) x y : IEq S1 S2 O1 x y -> IEq S1 S2 O2 x y.
  Proof. rewrite !ieq_isub. intros [A B]. split; [apply isub_finer, A|apply isub_finer, B]. Qed.

  Context {M1 M2 : Type} (S1 : Sem M1 I) (S2 : Sem M2 I).

  Theorem ip_exact_finer T : IPExact S1 S2 O1 T -> IPExact S1 S2 O2 T.
  Proof. intros H x y Txy. apply ieq_finer, H, Txy. Qed.

  Theorem ip_sound_finer T : IPSound S1 S2 O1 T -> IPSound S1 S2 O2 T.
  Proof. intros H x y Txy. apply isub_finer, H, Txy. Qed.

  Theorem ip_complete_finer T : IPComplete S1 S2 O1 T -> IPComplete S1 S2 O2 T.
  Proof. intros H x y Txy. apply isub_finer, H, Txy. Qed.

  Theorem ipaccept_finer D T : IPAccept S1 S2 O1 D T -> IPAccept S1 S2 O2 D T.
  Proof. intros (Hi & Ha & Hp). split; [exact Hi|]. split; [exact Ha|]. intros x y Dx Txy. apply ieq_finer, Hp; assumption. Qed.
End Mono.

(** The canonical interpretation: a message is its intent. *)
Definition sself (I : Type) : Sem I I := fsem (fun i => i).

Lemma ieq_self {I} (O : Observer I) i j : IEq (sself I) (sself I) O i j <-> oeq O i j.
Proof. unfold sself. apply ieq_fsem. Qed.

(** ** The converse fails *)
Theorem finer_converse_fails :
  Finer (obs_eq bool) (obs_total bool) /\
  IPExact (sself bool) (sself bool) (obs_total bool) (graph negb) /\
  ~ IPExact (sself bool) (sself bool) (obs_eq bool) (graph negb).
Proof.
  split; [apply finer_eq|]. split.
  - intros x y ->. apply ieq_self. exact Logic.I.
  - intros H. specialize (H true false eq_refl). apply ieq_self in H. discriminate H.
Qed.

(** Refinement is the preservation order. *)
Theorem finer_iff_ip {I} (O1 O2 : Observer I) :
  Finer O1 O2 <-> forall T, IPExact (sself I) (sself I) O1 T -> IPExact (sself I) (sself I) O2 T.
Proof.
  split; [intros F T; apply ip_exact_finer, F|]. intros H i j E.
  assert (K : IPExact (sself I) (sself I) O1 (fun a b => a = i /\ b = j)) by (intros a b [-> ->]; apply ieq_self, E).
  apply (ieq_self O2), (H _ K). auto.
Qed.

Theorem ip_exact_comp_coarser {M1 M2 M3 I} (S1 : Sem M1 I) (S2 : Sem M2 I) (S3 : Sem M3 I) (O1 O2 O : Observer I) T U :
  Finer O1 O -> Finer O2 O -> IPExact S1 S2 O1 T -> IPExact S2 S3 O2 U -> IPExact S1 S3 O (comp T U).
Proof.
  intros F1 F2 H K. apply (ip_exact_comp S1 S2 S3 O); [exact (ip_exact_finer O1 O F1 S1 S2 T H)|exact (ip_exact_finer O2 O F2 S2 S3 U K)].
Qed.

(** ** Observers under nondeterminism *)
Theorem meet_ieq_unamb {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) (O1 O2 : Observer I) x y :
  Unambiguous S1 x -> Unambiguous S2 y ->
  IEq S1 S2 O1 x y -> IEq S1 S2 O2 x y -> IEq S1 S2 (obs_meet O1 O2) x y.
Proof.
  intros U1 U2 A B. apply ieq_lift. apply ieq_lift in A as [A1 A2]. apply ieq_lift in B as [B1 B2]. split.
  - intros i Si. destruct (A1 i Si) as (j & Sj & E). destruct (B1 i Si) as (j' & Sj' & E').
    rewrite (U2 j' j Sj' Sj) in E'. exists j. split; [exact Sj|split; assumption].
  - intros j Sj. destruct (A2 j Sj) as (i & Si & E). destruct (B2 j Sj) as (i' & Si' & E').
    rewrite (U1 i' i Si' Si) in E'. exists i. split; [exact Si|split; assumption].
Qed.

Definition sdiag : Sem bool (bool * bool) := fun b p => if b then fst p <> snd p else fst p = snd p.

Theorem meet_not_ieq :
  IEq sdiag sdiag (obs_ker (@fst bool bool)) false true /\ IEq sdiag sdiag (obs_ker (@snd bool bool)) false true /\
  ~ IEq sdiag sdiag (obs_meet (obs_ker (@fst bool bool)) (obs_ker (@snd bool bool))) false true.
Proof.
  split; [|split].
  - apply ieq_lift. cbn. split.
    + intros [a b] E. exists (a, negb a). cbn in *. split; [destruct a; discriminate|reflexivity].
    + intros [a b] E. exists (a, a). cbn in *. split; reflexivity.
  - apply ieq_lift. cbn. split.
    + intros [a b] E. exists (negb b, b). cbn in *. split; [destruct b; discriminate|reflexivity].
    + intros [a b] E. exists (b, b). cbn in *. split; reflexivity.
  - intros H. apply ieq_lift in H as [A _]. destruct (A (true, true) eq_refl) as ([a b] & N & E1 & E2).
    cbn in *. subst. exact (N eq_refl).
Qed.

(** ** The degenerate observer *)
Theorem total_ieq {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
  IEq S1 S2 (obs_total I) x y <-> (Interpretable S1 x <-> Interpretable S2 y).
Proof.
  split; [apply ieq_interp|]. intros H i. rewrite !seen_total. exact H.
Qed.

Theorem total_ipaccept {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) D T :
  (forall x, D x -> Interpretable S1 x) -> Accepts D T -> (forall x y, D x -> T x y -> Interpretable S2 y) ->
  IPAccept S1 S2 (obs_total I) D T.
Proof.
  intros Hi Ha Ho. split; [exact Hi|]. split; [exact Ha|]. intros x y Dx Txy. apply total_ieq.
  split; [intros _; apply (Ho x y Dx Txy)|intros _; apply Hi, Dx].
Qed.

Theorem degenerate_iff {I} (O : Observer I) :
  (forall T, IPExact (sself I) (sself I) O T) <-> forall i j, oeq O i j.
Proof.
  split.
  - intros H i j. apply (ieq_self O), (H (fun a b => a = i /\ b = j)). auto.
  - intros H T x y _. apply ieq_self, H.
Qed.

Lemma ker_const_total {I V} (v : V) i j : oeq (obs_ker (fun _ : I => v)) i j.
Proof. reflexivity. Qed.
