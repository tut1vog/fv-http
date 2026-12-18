(** * The closure of languages under the profile abstraction (BH01–BH05).

    The concrete side is the space of input languages [L : bytes -> bool]
    ordered by inclusion ([LSub]); the abstract side is the profiles
    ordered by acceptance ([accept_le]), a preorder whose quotient is the
    behaviour classes.  [gamma p] (AcceptFilter.v) is the acceptance set of
    [p].  The connection is relational: [Galois L a] says [a] is a best
    profile upper bound of [L]; it is a proposition, not a function of [L].

    - BH01: [alpha_by u]: when a boolean [u] decides "is an upper bound of
      [L]", the meet of the normal forms passing [u] is an executable
      abstraction ([alpha_by_galois]).  Two language spaces get one this
      way: finite languages [lang xs] ([alpha_fin_galois]), and acceptance
      sets [gamma q] ([alpha_gamma_exec]).  [alpha_join xs], the join of
      the [minacc x], is the same abstraction of [lang xs]
      ([alpha_join_galois], [alpha_fin_join]).  [galois_ext]: [Galois]
      only depends on [L] pointwise.
    - BH02: [alpha_mono]; [galois_insertion]: [Galois (gamma p) a] iff [a]
      is equivalent to [p], so abstraction after concretization is the
      identity on behaviour classes; [galois_canonical]: on canonical
      profiles it is the identity; [concretize_inj], [concretize_canon_inj].
    - BH03: [Rho L M]: [M] is the closure [gamma (alpha L)] of [L];
      [rho_of], [rho_functional] (at most one closure, pointwise),
      [rho_extensive], [rho_monotone], [rho_closed] and [rho_idempotent],
      [rho_least]: the closure is the least exactly representable
      language above [L]; [rho_fin] (executable for finite [L]).
    - BH04: [ExactRep L]: [L] is the acceptance set of a profile;
      [exact_iff_fixpoint]: iff [L] is its own closure;
      [exact_iff_rho]; [rho_exact].
    - BH05: [galois_union]: [alpha (L ∪ M) = alpha L ∨ alpha M];
      [join_galois], [join_rho]: [gamma (join p q)] is the closure of
      [gamma p ∪ gamma q]; [join_rho_strict]: the closure can add inputs
      (by [join_not_union]); [meet_exact]: [gamma (meet p q)] is exactly
      [gamma p ∩ gamma q], with no closure needed. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec H1Infer ProfileEquiv ClassCount BehaviourOrder Approximation
  BestApprox AcceptFilter MeetClosure.
Import ListNotations.

Definition LSub (L M : bytes -> bool) : Prop := forall x, L x = true -> M x = true.
Definition LEq (L M : bytes -> bool) : Prop := forall x, L x = M x.

Lemma lsub_refl L : LSub L L.
Proof. intros x H. exact H. Qed.

Lemma lsub_trans L M N : LSub L M -> LSub M N -> LSub L N.
Proof. intros H1 H2 x H. apply H2, H1, H. Qed.

Lemma leq_lsub L M : LEq L M -> LSub L M.
Proof. intros E x H. rewrite <- E. exact H. Qed.

Lemma leq_sym L M : LEq L M -> LEq M L.
Proof. intros E x. symmetry. apply E. Qed.

Lemma upperL_ext L M p : LEq L M -> UpperL L p -> UpperL M p.
Proof. intros E H x Hx. apply H. rewrite E. exact Hx. Qed.

Lemma upperL_sub L M p : LSub L M -> UpperL M p -> UpperL L p.
Proof. intros S H x Hx. apply H, S, Hx. Qed.

Theorem galois_ext L M a : LEq L M -> Galois L a -> Galois M a.
Proof.
  intros E G p. split; intros H.
  - apply G. exact (upperL_ext M L p (leq_sym L M E) H).
  - exact (upperL_ext L M p E (proj2 (G p) H)).
Qed.

(** ** BH01: an executable abstraction where upper bounds are decidable *)

Definition DecidesUpper (L : bytes -> bool) (u : Profile -> bool) : Prop :=
  forall p, u p = true <-> UpperL L p.

Definition alpha_by (u : Profile -> bool) : Profile := fold_right meet top (filter u nf_list).

Theorem alpha_by_galois L u : DecidesUpper L u -> Representable L -> Galois L (alpha_by u).
Proof.
  intros Hu Hr. apply representable_iff in Hr.
  assert (Ha : UpperL L (alpha_by u)).
  { unfold alpha_by. induction nf_list as [|a l IH]; cbn [filter].
    - intros x Hx. cbn [fold_right]. exact (top_max lenient x (Hr x Hx)).
    - destruct (u a) eqn:E; [|exact IH]. cbn [fold_right]. intros x Hx. unfold gamma.
      apply meet_inter; [exact (proj1 (Hu a) E x Hx)|exact (IH x Hx)]. }
  intros p. split.
  - intros Hp. assert (Hn : In (norm p) (filter u nf_list)).
    { apply filter_In. split; [apply nf_list_iff, norm_idem|]. apply Hu.
      intros x Hx. unfold gamma. rewrite <- (norm_equiv p x). exact (Hp x Hx). }
    apply (accept_le_trans _ _ _ (meet_fold_le _ _ Hn)). intros y Hy. rewrite (norm_equiv p y). exact Hy.
  - intros Hle x Hx. exact (Hle x (Ha x Hx)).
Qed.

(** Finite languages. *)
Definition lang (xs : list bytes) (x : bytes) : bool := existsb (bytes_eqb x) xs.

Lemma lang_in xs x : lang xs x = true <-> In x xs.
Proof.
  unfold lang. rewrite existsb_exists. split.
  - intros (y & Hy & E). apply bytes_eqb_eq in E. subst. exact Hy.
  - intros H. exists x. split; [exact H|apply bytes_eqb_eq; reflexivity].
Qed.

Definition upper_fin (xs : list bytes) (p : Profile) : bool := forallb (facc p) xs.

Lemma decides_fin xs : DecidesUpper (lang xs) (upper_fin xs).
Proof.
  intros p. unfold upper_fin. rewrite forallb_forall. split.
  - intros H x Hx. apply H, lang_in, Hx.
  - intros H x Hx. apply H, lang_in, Hx.
Qed.

Definition alpha_fin (xs : list bytes) : Profile := alpha_by (upper_fin xs).

Theorem alpha_fin_galois xs : Representable (lang xs) -> Galois (lang xs) (alpha_fin xs).
Proof. apply alpha_by_galois, decides_fin. Qed.

(** Acceptance sets: the upper bounds of [gamma q] are decided by
    [obs_leb q]. *)
Lemma decides_gamma q : DecidesUpper (gamma q) (obs_leb q).
Proof. intros p. rewrite obs_leb_spec. reflexivity. Qed.

Theorem alpha_gamma_exec q : Galois (gamma q) (alpha_by (obs_leb q)) /\ acc_equiv (alpha_by (obs_leb q)) q.
Proof.
  assert (G : Galois (gamma q) (alpha_by (obs_leb q))).
  { apply alpha_by_galois; [apply decides_gamma|]. exists q. intros x Hx. exact Hx. }
  split; [exact G|exact (galois_unique _ _ _ G (alpha_gamma q))].
Qed.

(** The join of the [minacc x] is the same abstraction of a finite
    language. *)
Definition alpha_join (xs : list bytes) : Profile := fold_right (fun x a => join (minacc x) a) bot xs.

Lemma alpha_join_le xs p : accept_le (alpha_join xs) p <-> forall x, In x xs -> accept_le (minacc x) p.
Proof.
  induction xs as [|y ys IH]; cbn [alpha_join fold_right].
  - split; [intros _ x []|intros _; apply bot_min].
  - split.
    + intros H x [<-|Hx].
      * exact (accept_le_trans _ _ _ (join_ub_l _ _) H).
      * apply IH; [|exact Hx]. exact (accept_le_trans _ _ _ (join_ub_r _ _) H).
    + intros H. apply join_least; [apply H; left; reflexivity|]. apply IH. intros x Hx. apply H. right. exact Hx.
Qed.

Theorem alpha_join_galois xs : Representable (lang xs) -> Galois (lang xs) (alpha_join xs).
Proof.
  intros Hr p. rewrite (upper_iff_minacc_all (lang xs) p Hr), alpha_join_le. split.
  - intros H x Hx. apply H, lang_in, Hx.
  - intros H x Hx. apply H, lang_in, Hx.
Qed.

Corollary alpha_fin_join xs : Representable (lang xs) -> acc_equiv (alpha_fin xs) (alpha_join xs).
Proof. intros Hr. exact (galois_unique _ _ _ (alpha_fin_galois xs Hr) (alpha_join_galois xs Hr)). Qed.

(** ** BH02: monotonicity, and insertion on the quotient *)

Theorem alpha_mono L1 L2 a1 a2 : Galois L1 a1 -> Galois L2 a2 -> LSub L1 L2 -> accept_le a1 a2.
Proof. intros G1 G2 S. apply G1. exact (upperL_sub L1 L2 a2 S (galois_unit L2 a2 G2)). Qed.

Theorem galois_insertion p a : Galois (gamma p) a <-> acc_equiv a p.
Proof.
  split; [intros G; exact (galois_unique _ _ _ G (alpha_gamma p))|].
  intros E q. split.
  - intros H x Hx. apply H. unfold gamma. rewrite <- (E x). exact Hx.
  - intros H x Hx. apply H. rewrite (E x). exact Hx.
Qed.

Theorem galois_canonical p a : Galois (gamma p) a -> canonical a -> a = canon p.
Proof.
  intros G Ca. apply galois_insertion in G.
  apply (canonical_antisym a (canon p) Ca (canon_canonical p)).
  - intros x Hx. rewrite <- (canon_equiv p x), <- (G x). exact Hx.
  - intros x Hx. rewrite (G x), (canon_equiv p x). exact Hx.
Qed.

Theorem concretize_inj p q : LEq (gamma p) (gamma q) <-> acc_equiv p q.
Proof. reflexivity. Qed.

Theorem concretize_canon_inj p q : canonical p -> canonical q -> LEq (gamma p) (gamma q) -> p = q.
Proof.
  intros Cp Cq E. apply (canonical_antisym p q Cp Cq); intros x Hx.
  - change (gamma q x = true). rewrite <- (E x). exact Hx.
  - change (gamma p x = true). rewrite (E x). exact Hx.
Qed.

(** ** BH03: the closure [rho L = gamma (alpha L)] *)

Definition Rho (L M : bytes -> bool) : Prop := exists a, Galois L a /\ LEq M (gamma a).

Lemma rho_of L a : Galois L a -> Rho L (gamma a).
Proof. intros G. exists a. split; [exact G|intros x; reflexivity]. Qed.

Theorem rho_functional L M1 M2 : Rho L M1 -> Rho L M2 -> LEq M1 M2.
Proof.
  intros (a1 & G1 & E1) (a2 & G2 & E2) x. rewrite (E1 x), (E2 x). exact (galois_unique _ _ _ G1 G2 x).
Qed.

Theorem rho_extensive L M : Rho L M -> LSub L M.
Proof. intros (a & G & E) x Hx. rewrite (E x). exact (galois_unit L a G x Hx). Qed.

Theorem rho_monotone L1 L2 M1 M2 : LSub L1 L2 -> Rho L1 M1 -> Rho L2 M2 -> LSub M1 M2.
Proof.
  intros S (a1 & G1 & E1) (a2 & G2 & E2) x Hx. rewrite (E2 x). rewrite (E1 x) in Hx.
  exact (alpha_mono L1 L2 a1 a2 G1 G2 S x Hx).
Qed.

Theorem rho_closed L M : Rho L M -> Rho M M.
Proof.
  intros (a & G & E). exists a. split; [|exact E].
  exact (galois_ext (gamma a) M a (leq_sym _ _ E) (alpha_gamma a)).
Qed.

Theorem rho_idempotent L M N : Rho L M -> Rho M N -> LEq N M.
Proof. intros H1 H2. exact (rho_functional M N M H2 (rho_closed L M H1)). Qed.

Theorem rho_least L M p : Rho L M -> LSub L (gamma p) -> LSub M (gamma p).
Proof.
  intros (a & G & E) S x Hx. rewrite (E x) in Hx. exact (proj1 (G p) S x Hx).
Qed.

Theorem rho_fin xs : Representable (lang xs) -> Rho (lang xs) (gamma (alpha_fin xs)).
Proof. intros Hr. apply rho_of, alpha_fin_galois, Hr. Qed.

(** ** BH04: the exactly representable languages are the fixpoints *)

Definition ExactRep (L : bytes -> bool) : Prop := exists p, LEq L (gamma p).

Theorem exact_iff_fixpoint L : ExactRep L <-> Rho L L.
Proof.
  split.
  - intros (p & E). exists p. split; [|exact E].
    exact (galois_ext (gamma p) L p (leq_sym _ _ E) (alpha_gamma p)).
  - intros (a & _ & E). exists a. exact E.
Qed.

Theorem exact_iff_rho L M : Rho L M -> (ExactRep L <-> LEq L M).
Proof.
  intros H. split.
  - intros Hx. exact (rho_functional L L M (proj1 (exact_iff_fixpoint L) Hx) H).
  - intros E. destruct H as (a & _ & Ea). exists a. intros x. rewrite (E x). apply Ea.
Qed.

Theorem rho_exact L M : Rho L M -> ExactRep M.
Proof. intros (a & _ & E). exists a. exact E. Qed.

(** ** BH05: unions, joins and meets *)

Definition lunion (L M : bytes -> bool) (x : bytes) : bool := L x || M x.
Definition linter (L M : bytes -> bool) (x : bytes) : bool := L x && M x.

Theorem galois_union L M a b : Galois L a -> Galois M b -> Galois (lunion L M) (join a b).
Proof.
  intros GL GM r. split.
  - intros H. apply join_least; [apply GL|apply GM]; intros x Hx; apply H; unfold lunion; rewrite Hx;
      [reflexivity|apply orb_true_r].
  - intros H x Hx. unfold lunion in Hx. apply orb_true_iff in Hx as [Hx|Hx].
    + exact (proj2 (GL r) (accept_le_trans _ _ _ (join_ub_l a b) H) x Hx).
    + exact (proj2 (GM r) (accept_le_trans _ _ _ (join_ub_r a b) H) x Hx).
Qed.

Theorem join_galois p q : Galois (lunion (gamma p) (gamma q)) (join p q).
Proof. exact (galois_union _ _ p q (alpha_gamma p) (alpha_gamma q)). Qed.

Theorem join_rho p q : Rho (lunion (gamma p) (gamma q)) (gamma (join p q)).
Proof. apply rho_of, join_galois. Qed.

Theorem join_rho_strict : exists p q x, gamma (join p q) x = true /\ lunion (gamma p) (gamma q) x = false.
Proof.
  destruct join_not_union as (p & q & x & H & Hp & Hq). exists p, q, x. split; [exact H|].
  unfold lunion, gamma. rewrite Hp, Hq. reflexivity.
Qed.

Theorem meet_exact p q : LEq (linter (gamma p) (gamma q)) (gamma (meet p q)).
Proof. intros x. unfold linter, gamma. symmetry. apply meet_is_intersection. Qed.

Corollary meet_rho p q : Rho (linter (gamma p) (gamma q)) (linter (gamma p) (gamma q)).
Proof. apply exact_iff_fixpoint. exists (meet p q). apply meet_exact. Qed.
