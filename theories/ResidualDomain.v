(** * Profile v2: a finite abstract domain for the residual (BS01–BS10)

    BR split [A(I)] into a core inside [L = A(lenient)] and a residual
    outside it, and showed that an extended upper bound [(P, R)] with [R]
    outside [L] is a v1 bound on the core plus [Residual(I) ⊆ R].  But any
    [R] outside [L] is allowed, the complement of [L] included, which
    covers every implementation ([CoreResidual.outside_top_trivial]).  BS
    restricts [R] to unions of finitely many fixed classes:

      complement of L = C_0 ⊎ ... ⊎ C_(n-1),   gamma(S) = ⋃_{i ∈ S} C_i,

    with the classes given by a classifier [rc] that takes only the bytes
    (no parser, no implementation).  An extended profile is a pair [(P, S)]
    with language [A(P) ∪ gamma(S)].

    - BS01 [RDom]: a number of classes and a classifier into them.
    - BS02 [rclass_outside], [rgamma_outside]: every class, and every
      [gamma S], lies outside [L].
    - BS03 [rclass_disjoint], [rclass_cover]: the classes are pairwise
      disjoint and cover the complement of [L]; [rgamma_inter] uses it.
    - BS04 [gamma], [rgamma_spec], [rgamma_mono], [rgamma_union].
    - BS05 [InAlpha] (a class meets [X]: an existence statement),
      [IsAlpha]; [alpha_dec], [alpha_em] (when it exists); [alpha_list]
      (computable on a finite list of inputs, e.g. a record).
    - BS06 [galois]: for [X] outside [L], [alpha X ⊆ S] iff [X ⊆ gamma S].
    - BS07 [best_sound], [best_least]: [alpha(Residual I)] is the least
      admissible class set; [record_alpha_lower]: the classes of the
      residual certificates of a faithful record are in it.
    - BS08 [rgamma_top], [top_admissible]: all classes always cover;
      [Exact], [exact_iff], [Informative], [informative_iff],
      [best_informative_iff].
    - BS09 [Ext], [eacc], [ext_le], [eacc_mono], [ext_le_iff],
      [ExtUp], [ext_up_iff], [ext_conservative], [ext_up_v1].
    - BS10 [optimal_extended]: [(P*, alpha(Residual I))], with [P*] the
      least upper bound of the core, is the least extended profile above
      [I], componentwise and in language; [optimal_exists_em];
      [residual_domain_matrix]: a three-class instance [rd3], the HAProxy
      and nginx models, a synthetic implementation with an exact and
      informative optimum, and the independent family.

    Only acceptance is treated, as in BR: nothing here gives a [Contract],
    [SafeLife] or [SoundPlus].  Profile v1 is unchanged. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Mono H1Infer Candidates InferResult Coverage ProfileEquiv BehaviourOrder
  Approximation BestApprox ImplContract IndepParser IndepFamily UpperEvidence ObsEvidence BlindCompare Expressiveness
  CoreResidual.
From FvHttp Require ContractEvidence.
Import ListNotations.

(** ** BS01–BS04 *)

Record RDom := mkRD { rn : nat; rc : bytes -> nat; rc_lt : forall x, rc x < rn }.

Definition rclass (D : RDom) (i : nat) (x : bytes) : bool := negb (facc lenient x) && Nat.eqb (rc D x) i.

Definition gamma (D : RDom) (S : nat -> bool) (x : bytes) : bool := negb (facc lenient x) && S (rc D x).

Theorem rclass_outside D i : Outside (rclass D i).
Proof. intros x H. unfold rclass in H. apply andb_true_iff in H as [H _]. apply negb_true_iff. exact H. Qed.

Theorem rgamma_outside D S : Outside (gamma D S).
Proof. intros x H. unfold gamma in H. apply andb_true_iff in H as [H _]. apply negb_true_iff. exact H. Qed.

Theorem rclass_disjoint D i j x : i <> j -> rclass D i x && rclass D j x = false.
Proof.
  intros N. unfold rclass. destruct (facc lenient x); [reflexivity|]. cbn.
  destruct (Nat.eqb_spec (rc D x) i), (Nat.eqb_spec (rc D x) j); try reflexivity. lia.
Qed.

Theorem rclass_cover D x : facc lenient x = false -> exists i, i < rn D /\ rclass D i x = true.
Proof.
  intros F. exists (rc D x). split; [exact (rc_lt D x)|]. unfold rclass. rewrite F, Nat.eqb_refl. reflexivity.
Qed.

Theorem rgamma_spec D S x : gamma D S x = true <-> exists i, i < rn D /\ S i = true /\ rclass D i x = true.
Proof.
  unfold gamma, rclass. split.
  - intros H. apply andb_true_iff in H as [F H]. exists (rc D x). rewrite F, Nat.eqb_refl, H.
    split; [exact (rc_lt D x)|split; reflexivity].
  - intros (i & _ & Si & H). apply andb_true_iff in H as [F E]. apply Nat.eqb_eq in E. subst i.
    rewrite F, Si. reflexivity.
Qed.

Theorem rgamma_mono D (S T : nat -> bool) x : (forall i, i < rn D -> S i = true -> T i = true) ->
  gamma D S x = true -> gamma D T x = true.
Proof.
  intros M H. unfold gamma in *. apply andb_true_iff in H as [F H]. rewrite F, (M _ (rc_lt D x) H). reflexivity.
Qed.

Theorem rgamma_union D S T x : gamma D (fun i => S i || T i) x = gamma D S x || gamma D T x.
Proof. unfold gamma. destruct (facc lenient x), (S (rc D x)), (T (rc D x)); reflexivity. Qed.

(** Intersection commutes with [gamma] because each input is in one class. *)
Theorem rgamma_inter D S T x : gamma D (fun i => S i && T i) x = gamma D S x && gamma D T x.
Proof. unfold gamma. destruct (facc lenient x), (S (rc D x)), (T (rc D x)); reflexivity. Qed.

(** ** BS05: abstraction *)

(** Class [i] meets [X]: an existence statement, not a computation. *)
Definition InAlpha (D : RDom) (X : bytes -> bool) (i : nat) : Prop := exists x, X x = true /\ rclass D i x = true.

(** [S] is the abstraction of [X]. *)
Definition IsAlpha (D : RDom) (X : bytes -> bool) (S : nat -> bool) : Prop := forall i, S i = true <-> InAlpha D X i.

Theorem alpha_dec D X : (forall i, {InAlpha D X i} + {~ InAlpha D X i}) -> exists S, IsAlpha D X S.
Proof.
  intros dec. exists (fun i => if dec i then true else false). intros i.
  destruct (dec i); split; intros H; try reflexivity; try assumption; [discriminate|contradiction].
Qed.

Lemma inalpha_lt D X i : InAlpha D X i -> i < rn D.
Proof.
  intros (x & _ & C). unfold rclass in C. apply andb_true_iff in C as [_ C]. apply Nat.eqb_eq in C. subst i.
  exact (rc_lt D x).
Qed.

(** With excluded middle the abstraction exists: the classes are finitely
    many, so the class set is built one class at a time. *)
Theorem alpha_em (em : forall P : Prop, P \/ ~ P) D X : exists S, IsAlpha D X S.
Proof.
  assert (H : forall n, exists S : nat -> bool, forall i, i < n -> (S i = true <-> InAlpha D X i)).
  { induction n as [|n [S HS]].
    - exists (fun _ => false). intros i Hi. lia.
    - destruct (em (InAlpha D X n)) as [Y|N].
      + exists (fun i => if Nat.eqb i n then true else S i). intros i Hi.
        destruct (Nat.eqb_spec i n); [subst i; split; [intros _; exact Y|reflexivity]|apply HS; lia].
      + exists (fun i => if Nat.eqb i n then false else S i). intros i Hi.
        destruct (Nat.eqb_spec i n); [subst i; split; [discriminate|contradiction]|apply HS; lia]. }
  destruct (H (rn D)) as [S HS]. exists (fun i => Nat.ltb i (rn D) && S i). intros i.
  destruct (Nat.ltb_spec i (rn D)); cbn.
  - apply HS. exact H0.
  - split; [discriminate|]. intros A. apply inalpha_lt in A. lia.
Qed.

(** On a finite list of inputs the abstraction is computable. *)
Definition mem (xs : list bytes) (x : bytes) : bool := existsb (bytes_eqb x) xs.
Definition alpha_list (D : RDom) (xs : list bytes) (i : nat) : bool := existsb (rclass D i) xs.

Theorem alpha_list_spec D xs : IsAlpha D (mem xs) (alpha_list D xs).
Proof.
  intros i. unfold alpha_list, InAlpha, mem. rewrite existsb_exists. split.
  - intros (x & Hx & C). exists x. split; [|exact C]. apply existsb_exists. exists x.
    split; [exact Hx|]. apply bytes_eqb_eq. reflexivity.
  - intros (x & M & C). apply existsb_exists in M as (y & Hy & E). apply bytes_eqb_eq in E. subst y.
    exists x. split; assumption.
Qed.

(** ** BS06: Galois connection *)

Theorem galois D X S : Outside X ->
  ((forall i, InAlpha D X i -> S i = true) <-> (forall x, X x = true -> gamma D S x = true)).
Proof.
  intros O. split.
  - intros A x Xx. unfold gamma. rewrite (O x Xx). cbn. apply A. exists x. split; [exact Xx|].
    unfold rclass. rewrite (O x Xx), Nat.eqb_refl. reflexivity.
  - intros G i (x & Xx & C). specialize (G x Xx). unfold gamma in G. unfold rclass in C.
    apply andb_true_iff in G as [_ G]. apply andb_true_iff in C as [_ C]. apply Nat.eqb_eq in C. subst i. exact G.
Qed.

(** ** BS07: the best residual approximation *)

Theorem best_sound D I S : IsAlpha D (residual I) S -> forall x, residual I x = true -> gamma D S x = true.
Proof. intros A. apply (galois D _ S (residual_outside I)). intros i H. apply A. exact H. Qed.

Theorem best_least D I Sa S : IsAlpha D (residual I) Sa ->
  (forall x, residual I x = true -> gamma D S x = true) -> forall i, Sa i = true -> S i = true.
Proof. intros A G i H. apply (proj2 (galois D _ S (residual_outside I)) G). apply A. exact H. Qed.

(** The classes of the residual certificates in a faithful record are
    in the best class set: a record gives a computable lower bound. *)
Theorem record_alpha_lower D R I Sa : Faithful (or_entries R) I -> IsAlpha D (residual I) Sa ->
  forall i, alpha_list D (record_cert R) i = true -> Sa i = true.
Proof.
  intros F A i H. apply A. apply (alpha_list_spec D) in H as (x & M & C). exists x. split; [|exact C].
  apply existsb_exists in M as (y & Hy & E). apply bytes_eqb_eq in E. subst y.
  apply filter_In in Hy as [_ Hc]. unfold residual_cert in Hc.
  destruct (answer (or_entries R) x) as [[|]| |] eqn:Ax; try discriminate.
  apply negb_true_iff in Hc. unfold residual. rewrite Hc, andb_true_r.
  exact (faithful_answer _ _ _ _ F Ax).
Qed.

(** ** BS08: degeneracy and precision *)

Definition top (_ : nat) : bool := true.

Theorem rgamma_top D x : gamma D top x = negb (facc lenient x).
Proof. unfold gamma, top. rewrite andb_true_r. reflexivity. Qed.

Theorem top_admissible D I : ExtendedUpper I lenient (gamma D top).
Proof. intros x _. rewrite rgamma_top. destruct (facc lenient x); [left|right]; reflexivity. Qed.

Definition Exact (D : RDom) (I : parser) (S : nat -> bool) : Prop := forall x, gamma D S x = residual I x.

(** The best class set is exact iff every class the residual meets lies
    wholly in the residual. *)
Theorem exact_iff D I S : IsAlpha D (residual I) S ->
  (Exact D I S <-> forall i x, InAlpha D (residual I) i -> rclass D i x = true -> residual I x = true).
Proof.
  intros A. split.
  - intros E i x Hi C. rewrite <- E. apply (rgamma_spec D S x). exists i.
    split; [|split; [apply A; exact Hi|exact C]].
    unfold rclass in C. apply andb_true_iff in C as [_ C]. apply Nat.eqb_eq in C. subst i. exact (rc_lt D x).
  - intros W x. destruct (gamma D S x) eqn:G.
    + apply rgamma_spec in G as (i & _ & Si & C). symmetry. apply (W i x); [apply A; exact Si|exact C].
    + destruct (residual I x) eqn:Rx; [|reflexivity]. rewrite (best_sound D I S A x Rx) in G. discriminate.
Qed.

(** Informative: the class set leaves out a non-empty class, so its
    language is not the whole complement of [L]. *)
Definition Informative (D : RDom) (S : nat -> bool) : Prop := exists i x, S i = false /\ rclass D i x = true.

Theorem informative_iff D S : Informative D S <-> exists x, facc lenient x = false /\ gamma D S x = false.
Proof.
  unfold Informative, gamma, rclass. split.
  - intros (i & x & Si & C). apply andb_true_iff in C as [F E]. apply Nat.eqb_eq in E. subst i.
    exists x. apply negb_true_iff in F. rewrite F, Si. split; reflexivity.
  - intros (x & F & G). exists (rc D x), x. rewrite F in *. cbn in *. rewrite Nat.eqb_refl. split; [exact G|reflexivity].
Qed.

Theorem best_informative_iff D I S : IsAlpha D (residual I) S ->
  (Informative D S <-> exists i x, rclass D i x = true /\ ~ InAlpha D (residual I) i).
Proof.
  intros A. split.
  - intros (i & x & Si & C). exists i, x. split; [exact C|]. intros H. apply A in H. congruence.
  - intros (i & x & C & N). exists i, x. split; [|exact C]. destruct (S i) eqn:Si; [|reflexivity].
    exfalso. apply N. apply A. exact Si.
Qed.

(** ** BS09: extended profiles *)

Definition Ext : Type := (Profile * (nat -> bool))%type.

Definition eacc (D : RDom) (E : Ext) (x : bytes) : bool := facc (fst E) x || gamma D (snd E) x.

Definition ext_le (D : RDom) (E F : Ext) : Prop :=
  accept_le (fst E) (fst F) /\ forall i, i < rn D -> snd E i = true -> snd F i = true.

Definition NonEmpty (D : RDom) : Prop := forall i, i < rn D -> exists x, rclass D i x = true.

Lemma facc_lenient p x : facc p x = true -> facc lenient x = true.
Proof. exact (facc_mono p lenient x (profile_le_lenient p)). Qed.

Theorem eacc_mono D E F : ext_le D E F -> forall x, eacc D E x = true -> eacc D F x = true.
Proof.
  intros [P S] x H. unfold eacc in *. apply orb_true_iff in H as [H|H].
  - rewrite (P x H). reflexivity.
  - rewrite (rgamma_mono D _ _ x S H). apply orb_true_r.
Qed.

(** With non-empty classes, the componentwise order is the language order. *)
Theorem ext_le_iff D E F : NonEmpty D -> (ext_le D E F <-> forall x, eacc D E x = true -> eacc D F x = true).
Proof.
  intros NE. split; [exact (eacc_mono D E F)|]. intros M. split.
  - intros x H. specialize (M x). unfold eacc in M. rewrite H in M. specialize (M eq_refl).
    apply orb_true_iff in M as [M|M]; [exact M|].
    unfold gamma in M. rewrite (facc_lenient _ x H) in M. discriminate.
  - intros i Hi Si. destruct (NE i Hi) as (x & C). specialize (M x).
    unfold rclass in C. apply andb_true_iff in C as [Fx Ei]. apply Nat.eqb_eq in Ei. subst i.
    apply negb_true_iff in Fx.
    assert (G : eacc D E x = true).
    { unfold eacc, gamma. rewrite Fx, Si. apply orb_true_r. }
    specialize (M G). unfold eacc, gamma in M. rewrite Fx in M.
    destruct (facc (fst F) x) eqn:Q; [rewrite (facc_lenient _ x Q) in Fx; discriminate|]. exact M.
Qed.

Definition empty (_ : nat) : bool := false.

Theorem ext_conservative D p x : eacc D (p, empty) x = facc p x.
Proof. unfold eacc, gamma, empty. cbn. rewrite andb_false_r, orb_false_r. reflexivity. Qed.

Theorem ext_le_v1 D p q : ext_le D (p, empty) (q, empty) <-> accept_le p q.
Proof. split; [intros [P _]; exact P|intros P; split; [exact P|intros i _ H; discriminate]]. Qed.

Definition ExtUp (D : RDom) (I : parser) (E : Ext) : Prop := ExtendedUpper I (fst E) (gamma D (snd E)).

Theorem ext_up_eacc D I E : ExtUp D I E <-> forall x, acc (I x) = true -> eacc D E x = true.
Proof.
  unfold ExtUp, ExtendedUpper, eacc. split; intros H x A; specialize (H x A); [apply orb_true_iff|apply orb_true_iff in H];
    exact H.
Qed.

Theorem ext_up_iff D I p S : ExtUp D I (p, S) <->
  Upper (core_parser I) p /\ forall x, residual I x = true -> gamma D S x = true.
Proof. exact (extended_iff I p (gamma D S) (rgamma_outside D S)). Qed.

Theorem ext_up_v1 D I p : ExtUp D I (p, empty) <-> Upper I p.
Proof.
  unfold ExtUp. cbn. rewrite <- (conservative_empty I p). unfold ExtendedUpper, gamma, empty.
  split; intros H x A; specialize (H x A); rewrite andb_false_r in *; exact H.
Qed.

(** ** BS10: the optimal extended profile *)

Theorem optimal_extended D I P S : LeastUpper (core_parser I) P -> IsAlpha D (residual I) S ->
  ExtUp D I (P, S) /\ forall E, ExtUp D I E -> ext_le D (P, S) E.
Proof.
  intros [U L] A. split.
  - apply ext_up_iff. split; [exact U|exact (best_sound D I S A)].
  - intros [q T] H. apply ext_up_iff in H as [Uq G]. split.
    + exact (L q Uq).
    + intros i _ Si. exact (best_least D I S T A G i Si).
Qed.

Corollary optimal_language D I P S : LeastUpper (core_parser I) P -> IsAlpha D (residual I) S ->
  forall E, ExtUp D I E -> forall x, eacc D (P, S) x = true -> eacc D E x = true.
Proof. intros L A E H. apply eacc_mono. exact (proj2 (optimal_extended D I P S L A) E H). Qed.

Theorem optimal_exists_em (em : forall P : Prop, P \/ ~ P) D I :
  exists E, ExtUp D I E /\ forall E', ExtUp D I E' -> ext_le D E E'.
Proof.
  destruct (core_least_em em I) as [P L]. destruct (alpha_em em D (residual I)) as [S A].
  exists (P, S). exact (optimal_extended D I P S L A).
Qed.

(** ** BS10: instances *)

(** Three classes, read off the bytes alone: a byte not allowed in a
    request target on the first line; otherwise a percent sign anywhere;
    otherwise the rest. *)
Definition bad_target_byte (b : byte) : bool :=
  existsb (byte_eqb b) [x22; x3c; x3e; x7b; x7d; x7c; x5c; x5e; x60].
Definition first_line (x : bytes) : bytes := fst (span (fun b => negb (byte_eqb b CR)) x).
Definition rc3 (x : bytes) : nat :=
  if existsb bad_target_byte (first_line x) then 0 else if existsb (byte_eqb x25) x then 1 else 2.

Lemma rc3_lt x : rc3 x < 3.
Proof. unfold rc3. destruct (existsb _ _); [lia|]. destruct (existsb _ _); lia. Qed.

Definition rd3 : RDom := mkRD 3 rc3 rc3_lt.

Lemma rd3_w_hap : rclass rd3 0 w_hap = true. Proof. vm_compute. reflexivity. Qed.
Lemma rd3_w_ngx : rclass rd3 1 w_ngx = true. Proof. vm_compute. reflexivity. Qed.
Lemma rd3_nil : rclass rd3 2 [] = true. Proof. vm_compute. reflexivity. Qed.

Theorem rd3_nonempty : NonEmpty rd3.
Proof.
  intros i Hi. cbn in Hi. destruct i as [|[|[|i]]]; [exists w_hap; exact rd3_w_hap|exists w_ngx; exact rd3_w_ngx
    |exists []; exact rd3_nil|lia].
Qed.

(** Every extended profile over [rd3] above a model takes the class of
    its source deviation. *)
Theorem hap_needs_class E : ExtUp rd3 (set_parser o_hap) E -> snd E 0 = true.
Proof.
  destruct E as [p S]. intros H. apply ext_up_iff in H as [_ G].
  specialize (G w_hap hap_residual_w). unfold gamma in G. rewrite lenient_w_hap in G. exact G.
Qed.

Theorem ngx_needs_class E : ExtUp rd3 (set_parser o_ngx) E -> snd E 1 = true.
Proof.
  destruct E as [p S]. intros H. apply ext_up_iff in H as [_ G].
  specialize (G w_ngx ngx_residual_w). unfold gamma in G. rewrite lenient_w_ngx in G. exact G.
Qed.

(** A synthetic implementation: [L] plus class 0.  Its optimum is
    [(lenient, {0})]: exact, and strictly below the top. *)
Definition syn : parser := set_parser (fun x => facc lenient x || rclass rd3 0 x).
Definition s0 (i : nat) : bool := Nat.eqb i 0.

Lemma syn_residual x : residual syn x = rclass rd3 0 x.
Proof.
  unfold residual, syn. rewrite set_parser_acc. unfold rclass. destruct (facc lenient x); cbn; [reflexivity|]; rewrite andb_true_r; reflexivity.
Qed.

Lemma syn_alpha : IsAlpha rd3 (residual syn) s0.
Proof.
  intros i. unfold s0. split.
  - intros E. apply Nat.eqb_eq in E. subst i. exists w_hap. rewrite syn_residual. split; exact rd3_w_hap.
  - intros (x & Rx & C). rewrite syn_residual in Rx. destruct (Nat.eqb_spec i 0); [reflexivity|].
    pose proof (rclass_disjoint rd3 0 i x (fun e => n (eq_sym e))) as Dj. rewrite Rx, C in Dj. discriminate.
Qed.

Lemma syn_least : LeastUpper (core_parser syn) lenient.
Proof.
  split.
  - intros x A. rewrite core_parser_acc in A. unfold core in A. apply andb_true_iff in A as [_ A]. exact A.
  - intros p U x Fx. apply U. rewrite core_parser_acc. unfold core, syn. rewrite set_parser_acc, Fx. reflexivity.
Qed.

Theorem syn_optimal :
  (ExtUp rd3 syn (lenient, s0) /\ forall E, ExtUp rd3 syn E -> ext_le rd3 (lenient, s0) E) /\
  Exact rd3 syn s0 /\ Informative rd3 s0 /\
  ExtUp rd3 syn (lenient, top) /\ ~ ext_le rd3 (lenient, top) (lenient, s0).
Proof.
  split; [exact (optimal_extended rd3 syn lenient s0 syn_least syn_alpha)|].
  split.
  - intros x. unfold gamma. rewrite syn_residual. unfold rclass, s0. reflexivity.
  - split; [exists 2, []; split; [reflexivity|exact rd3_nil]|]. split.
    + exact (top_admissible rd3 syn).
    + intros [_ T]. specialize (T 2 ltac:(cbn; lia) eq_refl). discriminate.
Qed.

(** The independent family: empty residual, so the optimum has no class
    and is the v1 least upper bound. *)
Lemma fam_alpha theta : IsAlpha rd3 (residual (fam theta)) empty.
Proof.
  intros i. split; [discriminate|]. intros (x & Rx & _). rewrite fam_no_residual in Rx. discriminate.
Qed.

Theorem fam_optimal theta :
  ExtUp rd3 (fam theta) (ptheta theta, empty) /\
  forall E, ExtUp rd3 (fam theta) E -> ext_le rd3 (ptheta theta, empty) E.
Proof.
  apply optimal_extended; [|exact (fam_alpha theta)].
  destruct core_residual_matrix as (_ & _ & F). exact (proj2 (F theta (fun _ => false) (fun x H => ltac:(discriminate)))).
Qed.

Theorem residual_domain_matrix :
  NonEmpty rd3 /\
  (forall E, ExtUp rd3 (set_parser o_hap) E -> snd E 0 = true) /\
  (forall E, ExtUp rd3 (set_parser o_ngx) E -> snd E 1 = true) /\
  (forall I, ExtUp rd3 I (lenient, top)) /\
  Exact rd3 syn s0 /\ Informative rd3 s0 /\ ~ ext_le rd3 (lenient, top) (lenient, s0) /\
  (forall theta, ExtUp rd3 (fam theta) (ptheta theta, empty)).
Proof.
  destruct syn_optimal as (_ & Ex & Inf & _ & Nt).
  split; [exact rd3_nonempty|]. split; [exact hap_needs_class|]. split; [exact ngx_needs_class|].
  split; [intros I; exact (top_admissible rd3 I)|].
  split; [exact Ex|]. split; [exact Inf|]. split; [exact Nt|].
  intros theta. exact (proj1 (fam_optimal theta)).
Qed.
