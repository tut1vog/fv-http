(** * PS-III-D1 (PS82–PS89): weakest liberal preconditions of relations

    Protocol Security branch, phase PS-III-D1 ([docs/ps-v9.md]).
    PS-III-C2 ([PSH1Defense]) separated inherited from established
    guarantees.  Here: given a relation [T y x] ("[y] may be seen after
    the step when [x] was written before it"), an input domain [D] and a
    back-end policy [Q], which front-end condition is the weakest one
    that is sufficient?

    The weakest liberal precondition is textbook program-verification
    theory (Dijkstra; for relations, the box modality); nothing here is a
    new contribution to it.  The point is the link to what PS has: the
    PS-II-B necessity image [PSAdequacy.Box] is a [WLP] ([box_wlp]); the
    IL order notions [ILCore.greatest], [ILCore.union_closed] give
    weakness and uniqueness ([wlp_greatest], [weakest_unique]); the
    PS-III field contracts and Host chains have explicit [WLP]s; and the
    HTTP prefix semantics is liberal ([empty_hop_policy]).

    - PS82 [WLP], [Enabled], [WP], [Total].
    - PS83 [preserve_iff_wlp], [establish_iff_wlp], [wlp_sufficient].
    - PS84 [dwlp], [wlp_greatest], [weakest_unique], [weakest_on_domain].
    - PS85 [wlp_mono_Q], [wlp_anti_T] (an implementation inside the
      contract needs a weaker precondition), [dwlp_dom_anti], [wlp_and],
      [wlp_or], with strictness witnesses.
    - PS86 [wlp_comp], [rchain], [wlps], [wlp_rchain], [chain_preserve_iff].
    - PS87 [wlp_disabled], [wp_some], [total_preserve], [enabled_comp_iff],
      [wp_comp], [wp_comp_strict]; [empty_hop_policy]: the prefix
      semantics does not promise delivery.
    - PS88 [wlp_exact], [wlp_norm], [wlp_norm_inv], [wlp_norm_strict],
      [wlp_rewrite], [wlp_free], [wlp_host_chain].
    - PS89 [wlp_keepson], [established_wlp], [inherits_wlp], [box_wlp],
      [field_wlp_policy], [host_wlp_policy], [contract_stronger_than_impl]. *)

From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec FwdSer ReqFwd Pair.
From FvHttp Require PSCompose PSH1Field PSH1Defense PSAdequacy ILCore IPCompose TwoHop.
Import ListNotations.
Local Open Scope list_scope.

Import PSH1Field PSH1Defense.

(** ** PS82: definitions *)

Section Gen.
Context {A B : Type}.
Implicit Types (D : A -> Prop) (T I : B -> A -> Prop) (P L : A -> Prop) (Q : B -> Prop) (x : A).

Definition WLP (T : B -> A -> Prop) (Q : B -> Prop) (x : A) : Prop := forall y, T y x -> Q y.

(** Some successor exists: the step does not reject or stop on [x]. *)
Definition Enabled (T : B -> A -> Prop) (x : A) : Prop := exists y, T y x.

(** Total correctness at [x]. *)
Definition WP (T : B -> A -> Prop) (Q : B -> Prop) (x : A) : Prop := Enabled T x /\ WLP T Q x.

Definition Total (D : A -> Prop) (T : B -> A -> Prop) : Prop := forall x, D x -> Enabled T x.

(** ** PS83: weakest sufficient condition *)

Theorem preserve_iff_wlp D T P Q : Preserve D T P Q <-> (forall x, D x -> P x -> WLP T Q x).
Proof. split; [intros H x Hd Hp y Ht; exact (H x y Hd Ht Hp)|intros H x y Hd Ht Hp; exact (H x Hd Hp y Ht)]. Qed.

Theorem establish_iff_wlp D T Q : Establish D T Q <-> (forall x, D x -> WLP T Q x).
Proof. split; [intros H x Hd y Ht; exact (H x y Hd Ht)|intros H x y Hd Ht; exact (H x Hd y Ht)]. Qed.

Theorem wlp_sufficient D T Q : Preserve D T (WLP T Q) Q.
Proof. intros x y _ Ht H. exact (H y Ht). Qed.

(** ** PS84: weakest, and unique *)

(** On the domain [WLP]; outside it, no condition is needed. *)
Definition dwlp (D : A -> Prop) (T : B -> A -> Prop) (Q : B -> Prop) (x : A) : Prop := D x -> WLP T Q x.

(** [dwlp] is the greatest sufficient precondition, in the order of
    [ILCore]. *)
Theorem wlp_greatest D T Q : ILCore.greatest (fun P => Preserve D T P Q) (dwlp D T Q).
Proof.
  split; [intros x y Hd Ht H; exact (H Hd y Ht)|].
  intros P H x Hp Hd. exact (proj1 (preserve_iff_wlp D T P Q) H x Hd Hp).
Qed.

Theorem preserve_union_closed D T Q : ILCore.union_closed (fun P => Preserve D T P Q).
Proof. intros J Ps H x y Hd Ht (j & Hj). exact (H j x y Hd Ht Hj). Qed.

(** So a maximal sufficient precondition is the greatest one
    ([ILCore.maximal_greatest]), and any two coincide everywhere. *)
Theorem weakest_unique D T Q L :
  ILCore.maximal (fun P => Preserve D T P Q) L -> forall x, L x <-> dwlp D T Q x.
Proof.
  intros M. apply (ILCore.maximal_greatest _ _ L (preserve_union_closed D T Q)) in M.
  destruct (ILCore.greatest_unique _ _ L _ M (wlp_greatest D T Q)) as [S1 S2].
  intros x. split; [apply S1|apply S2].
Qed.

Theorem weakest_on_domain D T Q L :
  ILCore.maximal (fun P => Preserve D T P Q) L -> forall x, D x -> (L x <-> WLP T Q x).
Proof.
  intros M x Hd. rewrite (weakest_unique D T Q L M x). unfold dwlp. split; [intros H; exact (H Hd)|intros H _; exact H].
Qed.

(** ** PS85: monotonicity *)

Theorem wlp_mono_Q T (Q Q' : B -> Prop) x : (forall y, Q y -> Q' y) -> WLP T Q x -> WLP T Q' x.
Proof. intros S H y Ht. apply S, H, Ht. Qed.

(** Fewer behaviours, weaker precondition: an implementation [I] inside
    the contract [T] needs at most what [T] needs. *)
Theorem wlp_anti_T (I T : B -> A -> Prop) Q x : (forall y x, I y x -> T y x) -> WLP T Q x -> WLP I Q x.
Proof. intros S H y Hi. exact (H y (S y x Hi)). Qed.

Theorem dwlp_dom_anti (D D' : A -> Prop) T Q x : (forall x, D' x -> D x) -> dwlp D T Q x -> dwlp D' T Q x.
Proof. intros S H Hd. exact (H (S x Hd)). Qed.

Theorem wlp_and T (Q1 Q2 : B -> Prop) x : WLP T (fun y => Q1 y /\ Q2 y) x <-> WLP T Q1 x /\ WLP T Q2 x.
Proof. split; [intros H; split; intros y Ht; apply (H y Ht)|intros [H1 H2] y Ht; split; auto]. Qed.

Theorem wlp_or T (Q1 Q2 : B -> Prop) x : WLP T Q1 x \/ WLP T Q2 x -> WLP T (fun y => Q1 y \/ Q2 y) x.
Proof. intros [H|H] y Ht; [left|right]; auto. Qed.

Theorem wlp_false_iff T x : WLP T (fun _ => False) x <-> ~ Enabled T x.
Proof. split; [intros H (y & Ht); exact (H y Ht)|intros H y Ht; apply H; exists y; exact Ht]. Qed.

(** ** PS86: composition *)


(** ** PS87: non-emptiness and progress *)

Theorem wlp_disabled T Q x : ~ Enabled T x -> WLP T Q x.
Proof. intros H y Ht. exfalso. apply H. exists y. exact Ht. Qed.

Theorem wp_some T Q x : WP T Q x -> exists y, T y x /\ Q y.
Proof. intros [(y & Ht) H]. exists y. split; [exact Ht|exact (H y Ht)]. Qed.

Theorem total_preserve D T P Q : Total D T -> Preserve D T P Q -> forall x, D x -> P x -> exists y, T y x /\ Q y.
Proof. intros Tt H x Hd Hp. destruct (Tt x Hd) as (y & Hy). exists y. split; [exact Hy|exact (H x y Hd Hy Hp)]. Qed.



End Gen.

(** [IPCompose.comp T2 T1]: [T1] first, then [T2]. *)
Theorem wlp_comp {A B C} (T1 : B -> A -> Prop) (T2 : C -> B -> Prop) (Q : C -> Prop) x :
  WLP (IPCompose.comp T2 T1) Q x <-> WLP T1 (WLP T2 Q) x.
Proof.
  split; [intros H y H1 z H2; exact (H z (ex_intro _ y (conj H2 H1)))|].
  intros H z (y & H2 & H1). exact (H y H1 z H2).
Qed.

Theorem enabled_comp_iff {A B C} (T1 : B -> A -> Prop) (T2 : C -> B -> Prop) x :
  Enabled (IPCompose.comp T2 T1) x <-> exists y, T1 y x /\ Enabled T2 y.
Proof.
  split; [intros (z & y & H2 & H1); exists y; split; [exact H1|exists z; exact H2]|].
  intros (y & H1 & z & H2). exists z, y. split; assumption.
Qed.

Theorem wp_comp {A B C} (T1 : B -> A -> Prop) (T2 : C -> B -> Prop) (Q : C -> Prop) x :
  WP T1 (WP T2 Q) x -> WP (IPCompose.comp T2 T1) Q x.
Proof.
  intros [(y & Hy) H]. split.
  - destruct (H y Hy) as [(z & Hz) _]. exists z, y. split; assumption.
  - apply wlp_comp. intros y' H1. exact (proj2 (H y' H1)).
Qed.

Theorem wlp_vacuous_witness :
  WLP (fun (_ : unit) (_ : unit) => False) (fun _ => False) tt /\ ~ Enabled (fun (_ : unit) (_ : unit) => False) tt.
Proof. split; [intros _ []|intros (_ & [])]. Qed.

Theorem wlp_anti_strict :
  (forall y x : bool, y = x -> True) /\ WLP (fun y x : bool => y = x) (fun y => y = true) true /\
  ~ WLP (fun _ _ : bool => True) (fun y => y = true) true.
Proof. split; [auto|split; [intros y ->; reflexivity|intros H; discriminate (H false I)]]. Qed.

Theorem wlp_or_strict :
  WLP (fun _ _ : bool => True) (fun y => y = true \/ y = false) true /\
  ~ (WLP (fun _ _ : bool => True) (fun y => y = true) true \/ WLP (fun _ _ : bool => True) (fun y => y = false) true).
Proof.
  split; [intros [|] _; auto|intros [H|H]; [discriminate (H false I)|discriminate (H true I)]].
Qed.

(** Total correctness does not compose backwards: the composite is
    enabled through one branch while another branch of [T1] is stuck. *)
Theorem wp_comp_strict :
  WP (IPCompose.comp (fun z y : bool => y = true /\ z = true) (fun _ _ : bool => True)) (fun _ => True) false /\
  ~ WP (fun _ _ : bool => True) (WP (fun z y : bool => y = true /\ z = true) (fun _ => True)) false.
Proof.
  split.
  - split; [exists true, true; split; [split; reflexivity|exact I]|intros _ _; exact I].
  - intros [_ H]. destruct (H false I) as [(z & E & _) _]. discriminate E.
Qed.

(** Finite chains: the same shape as [PSH1Field.tcomp], on any type. *)
Fixpoint rchain {A} (Ts : list (A -> A -> Prop)) : A -> A -> Prop :=
  match Ts with [] => eq | T :: Ts' => IPCompose.comp (rchain Ts') T end.

Fixpoint wlps {A} (Ts : list (A -> A -> Prop)) (Q : A -> Prop) : A -> Prop :=
  match Ts with [] => Q | T :: Ts' => WLP T (wlps Ts' Q) end.

Lemma tcomp_rchain Ts : tcomp Ts = rchain Ts.
Proof. induction Ts as [|T Ts IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

Theorem wlp_eq {A} (Q : A -> Prop) x : WLP eq Q x <-> Q x.
Proof. split; [intros H; exact (H x eq_refl)|intros H y ->; exact H]. Qed.

Theorem wlp_rchain {A} (Ts : list (A -> A -> Prop)) Q x : WLP (rchain Ts) Q x <-> wlps Ts Q x.
Proof.
  revert x. induction Ts as [|T Ts IH]; intros x; cbn [rchain wlps]; [apply wlp_eq|].
  rewrite wlp_comp. split; intros H y Ht; apply IH, H, Ht.
Qed.

Theorem chain_preserve_iff {A} (D : A -> Prop) Ts P Q :
  Preserve D (rchain Ts) P Q <-> (forall x, D x -> P x -> wlps Ts Q x).
Proof.
  rewrite preserve_iff_wlp. split; intros H x Hd Hp; [apply wlp_rchain|apply (proj2 (wlp_rchain Ts Q x))]; apply H; assumption.
Qed.

(** The prefix semantics of [PSCompose] is liberal: a hop that delivers
    nothing satisfies every integrity and policy statement. *)
Theorem empty_hop_policy {M N} (W P : M -> Prop) (R : N -> M -> Prop) (Q : N -> Prop) :
  PSCompose.Integ W R (fun _ => []) /\ PSCompose.PolicyPres W P Q (fun _ => []).
Proof. split; [intros ms _; exists 0; split; [apply le_0_n|constructor]|intros ms _ _; constructor]. Qed.

(** ** PS88: the four field contracts *)

Abbreviation vals := (list bytes).

Theorem wlp_exact (Q : vals -> Prop) x : WLP (fk_rel FExact) Q x <-> Q x.
Proof. apply wlp_eq. Qed.

Theorem wlp_norm N (Q : vals -> Prop) x : WLP (fk_rel (FNorm N)) Q x <-> (forall y, map N y = map N x -> Q y).
Proof. reflexivity. Qed.

(** A policy that only looks through [N]: the precondition is the policy. *)
Theorem wlp_norm_inv N (Q : vals -> Prop) x :
  (forall y y', map N y = map N y' -> Q y' -> Q y) -> (WLP (fk_rel (FNorm N)) Q x <-> Q x).
Proof. intros I. split; [intros H; exact (H x eq_refl)|intros H y E; exact (I y x E H)]. Qed.

(** Otherwise it can be strictly stronger than the policy. *)
Theorem wlp_norm_strict :
  (fun y => y = [h_a]) [h_a] /\ ~ WLP (fk_rel (FNorm (fun _ => []))) (fun y => y = [h_a]) [h_a].
Proof. split; [reflexivity|intros H; discriminate (H [h_b] eq_refl)]. Qed.

Theorem wlp_rewrite f (Q : vals -> Prop) x : WLP (fk_rel (FRewrite f)) Q x <-> Q (f x).
Proof. split; [intros H; exact (H (f x) eq_refl)|intros H y E; cbn in E; subst; exact H]. Qed.

Theorem wlp_free (Q : vals -> Prop) x : WLP (fk_rel FFree) Q x <-> (forall y, Q y).
Proof. split; [intros H y; exact (H y I)|intros H y _; exact (H y)]. Qed.

(** A chain of Host relays ([PSH1Defense]): the precondition is the
    policy of the composed Host function. *)
Theorem wlp_host_chain hops (Q : vals -> Prop) x :
  WLP (tcomp (map snd (hk_rs hops))) Q x <-> Q (map (gcomp (map hk_g hops)) x).
Proof.
  split; [intros H; apply H, tcomp_rewrites; reflexivity|intros H y Ht; apply tcomp_rewrites in Ht; subst; exact H].
Qed.

(** ** PS89: links to the PS policy notions *)

Theorem wlp_keepson {A B} (D : A -> Prop) (T : B -> A -> Prop) P Q :
  PSCompose.KeepsOn D P Q T <-> (forall x, D x -> P x -> WLP T Q x).
Proof. rewrite <- preserve_keepson. apply preserve_iff_wlp. Qed.

Theorem established_wlp {A B} (D : A -> Prop) (T : B -> A -> Prop) Q :
  Established D T Q <-> (forall x, D x -> WLP T Q x) /\ (exists x, D x /\ Enabled T x).
Proof.
  unfold Established, NonVac. rewrite establish_iff_wlp. split.
  - intros [H (x & y & Hd & _ & Ht)]. split; [exact H|exists x; split; [exact Hd|exists y; exact Ht]].
  - intros [H (x & Hd & y & Ht)]. split; [exact H|exists x, y; auto].
Qed.

(** An inherited guarantee: the front-end policy is needed exactly on
    inputs outside [WLP]. *)
Theorem inherits_wlp {A B} (D : A -> Prop) (T : B -> A -> Prop) P Q :
  Inherits D T P Q -> (forall x, D x -> P x -> WLP T Q x) /\ exists x, D x /\ ~ WLP T Q x /\ ~ P x.
Proof.
  intros (H & _ & (x & y & Hd & Ht & Hn)). split; [exact (proj1 (preserve_iff_wlp D T P Q) H)|].
  exists x. split; [exact Hd|split].
  - intros W. exact (Hn (W y Ht)).
  - intros Hp. exact (Hn (H x y Hd Ht Hp)).
Qed.

(** The PS-II-B necessity image is a [WLP]: [Box S] is the weakest
    carrier property whose lift implies [S] ([PSAdequacy.box_greatest]). *)
Theorem box_wlp {U B} (pi : U -> B) (S : U -> Prop) b :
  PSAdequacy.Box pi S b <-> WLP (fun u b => pi u = b) S b.
Proof. reflexivity. Qed.

(** Message level: the [WLP] of the end-to-end field contract, checked by
    the front end, is a sufficient policy; by [wlp_greatest] it is the
    weakest one that the contract alone justifies. *)
Theorem field_wlp_policy (W : qwrite -> Prop) n rs be R Tr fuel (Q : vals -> Prop) :
  FChainOK W n rs -> TwoHop.ffaithful_on W R be -> RContract n Tr R ->
  PSCompose.PolicyPres W (fun w => WLP (IPCompose.comp Tr (tcomp (map snd rs))) Q (fval n w)) (fun o => Q (svals n o))
    (fun ws => fwire be fuel (PSCompose.run (map fhop (map fst rs)) ws)).
Proof. intros C F RC. apply (field_preserve W n rs be R Tr fuel _ Q C F RC). apply wlp_sufficient. Qed.

Theorem host_wlp_policy hops lim fuel (Q : vals -> Prop) :
  HopsOk hops ->
  PSCompose.PolicyPres WH (fun w => Q (map (gcomp (map hk_g hops)) (fval s_host w))) (fun o => Q (svals s_host o))
    (fun ws => fwire (TwoHop.fbe_ngx lim) fuel (PSCompose.run (map fhop (map fst (hk_rs hops))) ws)).
Proof.
  intros H. apply (host_ngx_preserve hops lim fuel (fun x => Q (map (gcomp (map hk_g hops)) x)) Q H).
  intros x y _ E Hp. cbn in E. subst. exact Hp.
Qed.

(** The abstract contract can ask for more than the component: exact
    forwarding is inside [FNorm N], and its precondition is strictly
    weaker. *)
Theorem contract_stronger_than_impl :
  (forall y x, fk_rel FExact y x -> fk_rel (FNorm (fun _ => [])) y x) /\
  WLP (fk_rel FExact) (fun y => y = [h_a]) [h_a] /\
  ~ WLP (fk_rel (FNorm (fun _ => []))) (fun y => y = [h_a]) [h_a].
Proof.
  split; [intros y x E; cbn in *; subst; reflexivity|split; [apply wlp_exact; reflexivity|exact (proj2 wlp_norm_strict)]].
Qed.
