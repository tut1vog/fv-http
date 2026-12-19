(** * IP05-IP06 (file IPPreserve): intent preservation of a transformation, its degenerate cases, the identity

    IP05.  A transformation from [M1] to [M2] is a relation
    [T : M1 -> M2 -> Prop] (nondeterministic: an input may have several
    outputs; partial: an input may have none, it is rejected).  A
    deterministic transformation is a function ([graph f]); a
    deterministic transformation that may reject is a function into
    [option] ([pgraph f], [None] is the explicit rejection outcome).

    Three guarantees, each relative to an interpretation of the input
    space, one of the output space and an observer:
    - [IPExact]: every output has the same observed meaning as its input;
    - [IPSound]: every output's observed meaning is included in its
      input's (no intent invented);
    - [IPComplete]: every input's observed meaning is included in each of
      its outputs' (no intent lost).
    [ip_exact_iff]: exact = sound /\ complete.  [ipf_exact_graph],
    [ipf_sound_graph], [ipf_complete_graph]: the function versions
    ([IPExactF], ...) are the relation versions on the graph;
    [ipp_exact_graph]: the partial-function version on [pgraph].

    Degenerate cases (why the three are not enough on their own):
    - [ip_empty]: the transformation that rejects everything satisfies
      all three; [ipp_reject_all]: so does the partial function that
      always answers [None].  They only constrain what is accepted.
    - [sound_into_junk]: a transformation whose outputs mean nothing is
      sound; [complete_from_junk]: one whose inputs mean nothing is
      complete (and [exact_junk]: exact if both sides mean nothing).
    - [complete_into_all]: an output that means everything makes any
      transformation complete.
    So the guarded definition [IPAccept D] is the one meant by "the
    transformation preserves intent on D": every input in [D] is
    interpretable, it is accepted (some output), and every output has
    the same observed meaning.  [ipaccept_witness]: on a non-empty [D] it
    produces an actual pair of related intents (it is never vacuous);
    [ipaccept_reject_all]: the always-rejecting transformation does not
    satisfy it on a non-empty [D]; [ipon_true]: on everything, the
    preservation half is [IPExact]; [ipaccept_graph], [ipaccept_pgraph]:
    for functions and partial functions.

    What an exact transformation may do on meaningless input:
    [exact_no_meaning_in] (it maps it to meaningless output),
    [exact_keeps_meaning] (meaningful input to meaningful output);
    [sound_needs_meaning], [complete_keeps_meaning] are the halves.

    IP06, identity: [ip_id_exact], [ip_id_sound], [ip_id_complete],
    [ipf_id_exact]; [ipaccept_id]: the identity accepts and preserves on
    [D] exactly when [D] is interpretable.

    Restricting the transformation keeps every guarantee except
    acceptance ([ip_exact_sub], [ip_sound_sub], [ip_complete_sub]). *)
From Stdlib Require Import Setoid.
From FvHttp Require Import IPIntent.

(** ** IP05 *)
Definition Trans (M1 M2 : Type) : Type := M1 -> M2 -> Prop.

Definition graph {M1 M2} (f : M1 -> M2) : Trans M1 M2 := fun x y => y = f x.
Definition pgraph {M1 M2} (f : M1 -> option M2) : Trans M1 M2 := fun x y => f x = Some y.

Section Preserve.
  Context {M1 M2 I : Type} (S1 : Sem M1 I) (S2 : Sem M2 I) (O : Observer I).

  Definition IPExact (T : Trans M1 M2) : Prop := forall x y, T x y -> IEq S1 S2 O x y.
  Definition IPSound (T : Trans M1 M2) : Prop := forall x y, T x y -> ISub S2 S1 O y x.
  Definition IPComplete (T : Trans M1 M2) : Prop := forall x y, T x y -> ISub S1 S2 O x y.

  Definition IPExactF (f : M1 -> M2) : Prop := forall x, IEq S1 S2 O x (f x).
  Definition IPSoundF (f : M1 -> M2) : Prop := forall x, ISub S2 S1 O (f x) x.
  Definition IPCompleteF (f : M1 -> M2) : Prop := forall x, ISub S1 S2 O x (f x).

  (** Partial functions: what is accepted is preserved. *)
  Definition IPExactP (f : M1 -> option M2) : Prop := forall x y, f x = Some y -> IEq S1 S2 O x y.

  Definition Accepts (D : M1 -> Prop) (T : Trans M1 M2) : Prop := forall x, D x -> exists y, T x y.
  Definition Rejects (T : Trans M1 M2) (x : M1) : Prop := forall y, ~ T x y.

  Definition IPOn (D : M1 -> Prop) (T : Trans M1 M2) : Prop := forall x y, D x -> T x y -> IEq S1 S2 O x y.

  (** The guarded definition: on [D], inputs mean something, are accepted, and keep their meaning. *)
  Definition IPAccept (D : M1 -> Prop) (T : Trans M1 M2) : Prop :=
    (forall x, D x -> Interpretable S1 x) /\ Accepts D T /\ IPOn D T.

  Theorem ip_exact_iff T : IPExact T <-> IPSound T /\ IPComplete T.
  Proof.
    unfold IPExact, IPSound, IPComplete. split.
    - intros H. split; intros x y Txy; destruct (proj1 (ieq_isub _ _ _ _ _) (H x y Txy)) as [A B]; assumption.
    - intros [A B] x y Txy. apply isub_antisym; auto.
  Qed.

  Theorem ipf_exact_graph f : IPExactF f <-> IPExact (graph f).
  Proof. split; [intros H x y ->; apply H|intros H x; apply H; reflexivity]. Qed.

  Theorem ipf_sound_graph f : IPSoundF f <-> IPSound (graph f).
  Proof. split; [intros H x y ->; apply H|intros H x; apply H; reflexivity]. Qed.

  Theorem ipf_complete_graph f : IPCompleteF f <-> IPComplete (graph f).
  Proof. split; [intros H x y ->; apply H|intros H x; apply H; reflexivity]. Qed.

  Theorem ipp_exact_graph f : IPExactP f <-> IPExact (pgraph f).
  Proof. reflexivity. Qed.

  (** A total function is the partial function that never rejects. *)
  Theorem ipf_exact_partial f : IPExactF f <-> IPExactP (fun x => Some (f x)).
  Proof.
    split; [intros H x y E; injection E as <-; apply H|intros H x; apply H; reflexivity].
  Qed.

  Theorem ipon_true T : IPOn (fun _ => True) T <-> IPExact T.
  Proof. split; [intros H x y; apply H; exact Logic.I|intros H x y _; apply H]. Qed.

  Theorem ipon_exact D T : IPExact T -> IPOn D T.
  Proof. intros H x y _. apply H. Qed.

  Theorem ipon_mono (D D' : M1 -> Prop) T : (forall x, D' x -> D x) -> IPOn D T -> IPOn D' T.
  Proof. intros S H x y Dx. apply H, S, Dx. Qed.

  (** Restricting a transformation keeps every guarantee but acceptance. *)
  Theorem ip_exact_sub (T T' : Trans M1 M2) : (forall x y, T' x y -> T x y) -> IPExact T -> IPExact T'.
  Proof. intros S H x y Txy. apply H, S, Txy. Qed.

  Theorem ip_sound_sub (T T' : Trans M1 M2) : (forall x y, T' x y -> T x y) -> IPSound T -> IPSound T'.
  Proof. intros S H x y Txy. apply H, S, Txy. Qed.

  Theorem ip_complete_sub (T T' : Trans M1 M2) : (forall x y, T' x y -> T x y) -> IPComplete T -> IPComplete T'.
  Proof. intros S H x y Txy. apply H, S, Txy. Qed.

  (** *** Degenerate cases *)
  Theorem ip_empty : IPExact (fun _ _ => False) /\ IPSound (fun _ _ => False) /\ IPComplete (fun _ _ => False).
  Proof. split; [|split]; intros x y []. Qed.

  Theorem ipp_reject_all : IPExactP (fun _ => None).
  Proof. intros x y E. discriminate E. Qed.

  Theorem sound_into_junk T : (forall x y, T x y -> ~ Interpretable S2 y) -> IPSound T.
  Proof. intros H x y Txy. apply uninterp_isub, (H x y Txy). Qed.

  Theorem complete_from_junk T : (forall x y, T x y -> ~ Interpretable S1 x) -> IPComplete T.
  Proof. intros H x y Txy. apply uninterp_isub, (H x y Txy). Qed.

  Theorem exact_junk T : (forall x y, T x y -> ~ Interpretable S1 x /\ ~ Interpretable S2 y) -> IPExact T.
  Proof. intros H x y Txy. destruct (H x y Txy). apply uninterp_ieq; assumption. Qed.

  Theorem complete_into_all T : (forall x y, T x y -> forall i, S2 y i) -> IPComplete T.
  Proof. intros H x y Txy i _. apply seen_intro, (H x y Txy). Qed.

  Theorem exact_no_meaning_in T x y : IPExact T -> T x y -> ~ Interpretable S1 x -> ~ Interpretable S2 y.
  Proof. intros H Txy N. rewrite <- (ieq_interp _ _ _ _ _ (H x y Txy)). exact N. Qed.

  Theorem exact_keeps_meaning T x y : IPExact T -> T x y -> Interpretable S1 x -> Interpretable S2 y.
  Proof. intros H Txy. apply (ieq_interp _ _ _ _ _ (H x y Txy)). Qed.

  Theorem sound_needs_meaning T x y : IPSound T -> T x y -> Interpretable S2 y -> Interpretable S1 x.
  Proof. intros H Txy. apply (isub_interp _ _ _ _ _ (H x y Txy)). Qed.

  Theorem complete_keeps_meaning T x y : IPComplete T -> T x y -> Interpretable S1 x -> Interpretable S2 y.
  Proof. intros H Txy. apply (isub_interp _ _ _ _ _ (H x y Txy)). Qed.

  (** *** The guarded definition *)
  Theorem ipaccept_witness D T x : IPAccept D T -> D x ->
    exists y i j, T x y /\ S1 x i /\ S2 y j /\ oeq O i j.
  Proof.
    intros (Hi & Ha & Hp) Dx. destruct (Ha x Dx) as (y & Txy). destruct (Hi x Dx) as (i & Si).
    destruct (proj1 (ieq_lift _ _ _ _ _) (Hp x y Dx Txy)) as [A _]. destruct (A i Si) as (j & Sj & E).
    exists y, i, j. auto.
  Qed.

  Theorem ipaccept_exact D T : IPAccept D T -> IPOn D T.
  Proof. intros (_ & _ & H). exact H. Qed.

  Theorem ipaccept_rejects D T x : IPAccept D T -> D x -> ~ Rejects T x.
  Proof. intros (_ & Ha & _) Dx R. destruct (Ha x Dx) as (y & Txy). exact (R y Txy). Qed.

  Theorem ipaccept_reject_all D x : D x -> ~ IPAccept D (pgraph (fun _ => None)).
  Proof. intros Dx (_ & Ha & _). destruct (Ha x Dx) as (y & E). discriminate E. Qed.

  Theorem ipaccept_empty D x : D x -> ~ IPAccept D (fun _ _ => False).
  Proof. intros Dx (_ & Ha & _). destruct (Ha x Dx) as (y & []). Qed.

  Theorem ipaccept_mono (D D' : M1 -> Prop) T : (forall x, D' x -> D x) -> IPAccept D T -> IPAccept D' T.
  Proof.
    intros S (Hi & Ha & Hp). split; [intros x Dx; apply Hi, S, Dx|]. split; [intros x Dx; apply Ha, S, Dx|].
    exact (ipon_mono D D' T S Hp).
  Qed.

  (** An exact transformation accepted on every interpretable input. *)
  Theorem ipaccept_interp T : IPExact T -> Accepts (Interpretable S1) T -> IPAccept (Interpretable S1) T.
  Proof. intros H A. split; [auto|]. split; [exact A|]. apply ipon_exact, H. Qed.

  Theorem ipaccept_graph D f :
    IPAccept D (graph f) <-> (forall x, D x -> Interpretable S1 x) /\ forall x, D x -> IEq S1 S2 O x (f x).
  Proof.
    split.
    - intros (Hi & _ & Hp). split; [exact Hi|]. intros x Dx. apply (Hp x (f x) Dx eq_refl).
    - intros (Hi & H). split; [exact Hi|]. split; [intros x _; exists (f x); reflexivity|]. intros x y Dx ->. apply H, Dx.
  Qed.

  Theorem ipaccept_pgraph D f :
    IPAccept D (pgraph f) <-> forall x, D x -> Interpretable S1 x /\ exists y, f x = Some y /\ IEq S1 S2 O x y.
  Proof.
    split.
    - intros (Hi & Ha & Hp) x Dx. split; [apply Hi, Dx|]. destruct (Ha x Dx) as (y & E). exists y. split; [exact E|].
      apply (Hp x y Dx E).
    - intros H. split; [intros x Dx; apply (H x Dx)|]. split.
      + intros x Dx. destruct (H x Dx) as (_ & y & E & _). exists y. exact E.
      + intros x y Dx E. destruct (H x Dx) as (_ & y' & E' & Q). unfold pgraph in E. rewrite E in E'.
        injection E' as <-. exact Q.
  Qed.
End Preserve.

(** ** IP06 *)
Section Identity.
  Context {M I : Type} (S : Sem M I) (O : Observer I).

  Theorem ip_id_exact : IPExact S S O eq.
  Proof. intros x y <-. apply ieq_refl. Qed.

  Theorem ip_id_sound : IPSound S S O eq.
  Proof. intros x y <-. apply isub_refl. Qed.

  Theorem ip_id_complete : IPComplete S S O eq.
  Proof. intros x y <-. apply isub_refl. Qed.

  Theorem ipf_id_exact : IPExactF S S O (fun x => x).
  Proof. intros x. apply ieq_refl. Qed.

  Theorem ipf_id_sound : IPSoundF S S O (fun x => x).
  Proof. intros x. apply isub_refl. Qed.

  Theorem ipf_id_complete : IPCompleteF S S O (fun x => x).
  Proof. intros x. apply isub_refl. Qed.

  (** The identity accepts and preserves on [D] exactly when everything in [D] means something. *)
  Theorem ipaccept_id D : IPAccept S S O D eq <-> forall x, D x -> Interpretable S x.
  Proof.
    split; [intros (H & _); exact H|]. intros H. split; [exact H|]. split; [intros x _; exists x; reflexivity|].
    apply ipon_exact, ip_id_exact.
  Qed.
End Identity.
