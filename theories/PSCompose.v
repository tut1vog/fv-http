(** * PS-III-A (PS42–PS48): local guarantees, system guarantees, and
      when a chain of components inherits a guarantee

    Protocol Security branch, phase PS-III-A ([docs/ps-v5.md]).  Generic:
    nothing here is about HTTP.  The HTTP instances that connect these
    notions to the existing composition theorems ([Refine.compose],
    [TwoHop.pair_hosts], [TwoHop.validation_each_safe]) are in
    [PSH1Compose].

    A hop is what one component does to a forwarded message sequence, as
    seen by the next component: [hop M N := list M -> list N].  The
    relation [R : N -> M -> Prop] says when an observed message counts as
    the forwarded one.  Relation composition is IP's [IPCompose.comp]; it
    is reused, not redefined.

    - PS42/PS43 [PrefixR], [Integ]: the system guarantee "the next
      component observes a prefix of what was forwarded, message by
      message up to [R]", on a write class [W].  With [R] equality this
      is [Refine.obs_prefix] / [Refine.NoSmuggle] ([prefix_eq_iff]).
    - [Keeps], [PolicyPres]: a policy [P] checked on forwarded messages
      becomes [P'] on observed ones.
    - PS44 [integ_policy]: [Integ] and [Keeps] are sufficient for
      [PolicyPres]; [keeps_iff_all_hops]: under decidable equality on
      [M], [KeepsOn W] is also necessary for the policy to be kept
      by every hop with [Integ]; the unrestricted [Keeps] is sufficient
      but not necessary ([keepson_not_keeps], PS-F13).  [integ_not_policy]: [Integ] alone is not
      sufficient.  [first_only_not_policy]: checking only the first
      forwarded message is not sufficient.
    - [integ_class_mono], [integ_rel_mono]: the guarantee survives a
      narrower write class and a weaker relation.
    - PS47 [prefixr_comp], [integ_comp]: two hops compose when the first
      hop's output stays inside the second hop's write class
      ([Outputs]); the relation composes by [IPCompose.comp].
      [integ_comp_needs_outputs]: without [Outputs] each hop can have
      [Integ] and the chain not.  [integ_chain], [policy_chain]: a finite
      chain of hops over one message type, with a reflexive and
      transitive relation.
    - PS48 [contract_compose]: a front-end contract (validate every
      forwarded message, stay in [W]), a back-end contract ([Integ] on
      [W]) and the interface condition [Keeps] give the end-to-end
      policy; [contract_needs_keeps] (as [integ_not_policy]) and
      [contract_needs_class]: dropping the interface or the class
      condition breaks it.

    Nothing here is an attack: the witnesses are on [bool] and [nat]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require IPCompose.
Import ListNotations.

Section Hop.
Variables M N : Type.

(** ** PS42/PS43: system guarantees *)

(** [ns] is a prefix of [ms], message by message up to [R]. *)
Definition PrefixR (R : N -> M -> Prop) (ns : list N) (ms : list M) : Prop :=
  exists k, k <= length ms /\ Forall2 R ns (firstn k ms).

Definition hop : Type := list M -> list N.

(** Boundary/request integrity of a hop on the write class [W]. *)
Definition Integ (W : M -> Prop) (R : N -> M -> Prop) (h : hop) : Prop :=
  forall ms, Forall W ms -> PrefixR R (h ms) ms.

(** A policy [P] on forwarded messages becomes [P'] on observed ones. *)
Definition Keeps (P : M -> Prop) (P' : N -> Prop) (R : N -> M -> Prop) : Prop :=
  forall n m, R n m -> P m -> P' n.

(** PS-F13: [Keeps] restricted to the write class.  This, not [Keeps],
    is what [keeps_needed] shows necessary; [Keeps] implies it
    ([keeps_keepson]) and is strictly stronger ([keepson_not_keeps]). *)
Definition KeepsOn (W : M -> Prop) (P : M -> Prop) (P' : N -> Prop) (R : N -> M -> Prop) : Prop :=
  forall n m, W m -> R n m -> P m -> P' n.

Lemma keeps_keepson W P P' R : Keeps P P' R -> KeepsOn W P P' R.
Proof. intros K n m _. apply K. Qed.

Definition PolicyPres (W : M -> Prop) (P : M -> Prop) (P' : N -> Prop) (h : hop) : Prop :=
  forall ms, Forall W ms -> Forall P ms -> Forall P' (h ms).

Lemma forall2_keeps P P' R ns ms : Keeps P P' R -> Forall2 R ns ms -> Forall P ms -> Forall P' ns.
Proof.
  intros K H. induction H; intros Hp; constructor; inversion Hp; subst; eauto.
Qed.

Lemma forall_firstn {A} (P : A -> Prop) k l : Forall P l -> Forall P (firstn k l).
Proof.
  revert l. induction k; intros l H; [constructor|].
  destruct H; cbn; constructor; auto.
Qed.

(** ** PS44: sufficient and necessary conditions *)

Theorem integ_policy W R P P' h : Integ W R h -> Keeps P P' R -> PolicyPres W P P' h.
Proof.
  intros I K ms Hw Hp. destruct (I ms Hw) as (k & _ & F).
  exact (forall2_keeps P P' R _ _ K F (forall_firstn P k ms Hp)).
Qed.

Theorem integ_policy_on W R P P' h : Integ W R h -> KeepsOn W P P' R -> PolicyPres W P P' h.
Proof.
  intros I K ms Hw Hp. destruct (I ms Hw) as (k & _ & F).
  assert (Hwp : Forall (fun m => W m /\ P m) (firstn k ms)).
  { apply forall_firstn. clear F. induction ms; [constructor|].
    inversion Hw; inversion Hp; subst. constructor; auto. }
  clear I Hw Hp. revert F Hwp. generalize (firstn k ms). intros l F.
  induction F; intros Hx; [constructor|]. inversion Hx as [|? ? [Hw' Hp'] Ht]; subst.
  constructor; [exact (K _ _ Hw' H Hp')|exact (IHF Ht)].
Qed.

(** [KeepsOn W] (not the unrestricted [Keeps]) is necessary: if every hop with [Integ]
    keeps the policy, then [R] carries [P] to [P'] on [W].  The hop used
    observes [n] exactly when the forwarded sequence is [[m]]; building
    it needs decidable equality on [M]. *)
Theorem keeps_needed (dec : forall a b : M, {a = b} + {a <> b}) W R P P' :
  (forall h, Integ W R h -> PolicyPres W P P' h) ->
  KeepsOn W P P' R.
Proof.
  intros H n m Hw Hr Hp.
  set (h := fun ms : list M => if list_eq_dec dec ms [m] then [n] else []).
  assert (I : Integ W R h).
  { intros ms _. unfold h. destruct (list_eq_dec dec ms [m]) as [->|].
    - exists 1. split; [cbn; lia|]. cbn. constructor; [exact Hr|constructor].
    - exists 0. split; [lia|]. constructor. }
  specialize (H h I [m] (Forall_cons _ Hw (Forall_nil _)) (Forall_cons _ Hp (Forall_nil _))).
  unfold h in H. destruct (list_eq_dec dec [m] [m]) as [_|C]; [|exfalso; exact (C eq_refl)].
  inversion H; assumption.
Qed.

Theorem keeps_iff_all_hops (dec : forall a b : M, {a = b} + {a <> b}) W R P P' :
  (forall h, Integ W R h -> PolicyPres W P P' h) <-> KeepsOn W P P' R.
Proof.
  split; [apply keeps_needed; exact dec|].
  intros K h I. exact (integ_policy_on W R P P' h I K).
Qed.

Theorem integ_class_mono (W W' : M -> Prop) R h :
  (forall m, W' m -> W m) -> Integ W R h -> Integ W' R h.
Proof. intros S I ms H. apply I. exact (Forall_impl _ S H). Qed.

Theorem integ_rel_mono W (R R' : N -> M -> Prop) h :
  (forall n m, R n m -> R' n m) -> Integ W R h -> Integ W R' h.
Proof.
  intros S I ms H. destruct (I ms H) as (k & Hk & F).
  exists k. split; [exact Hk|]. exact (Forall2_impl _ S F).
Qed.

End Hop.

Arguments PrefixR {M N}.
Arguments hop : clear implicits.
Arguments Integ {M N}.
Arguments Keeps {M N}.
Arguments PolicyPres {M N}.
Arguments KeepsOn {M N}.

(** With [R] equality, [PrefixR] is the plain prefix order
    ([Refine.obs_prefix] has this right-hand side). *)
Lemma forall2_eq {A} (l l' : list A) : Forall2 eq l l' <-> l = l'.
Proof.
  split.
  - induction 1; subst; reflexivity.
  - intros ->. induction l'; constructor; auto.
Qed.

Theorem prefix_eq_iff {A} (ns ms : list A) :
  PrefixR eq ns ms <-> exists k, k <= length ms /\ ns = firstn k ms.
Proof.
  split; intros (k & Hk & F); exists k; split; auto; apply forall2_eq; auto.
Qed.

(** ** Witnesses for PS44 (on [bool]) *)

(** PS-F13: the unrestricted [Keeps] is not necessary: [KeepsOn W] can
    hold while [Keeps] fails outside [W]. *)
Theorem keepson_not_keeps :
  KeepsOn (fun b => b = true) (fun _ => True) (fun b => b = true) eq /\
  ~ Keeps (fun _ => True) (fun b => b = true) (@eq bool).
Proof.
  split.
  - intros n m Hw Hr _. subst. reflexivity.
  - intros K. discriminate (K false false eq_refl I).
Qed.

(** [Integ] alone does not keep a policy: the relation can forget the
    property the policy is about. *)
Theorem integ_not_policy :
  exists (W : bool -> Prop) (R : bool -> bool -> Prop) (h : hop bool bool) (P : bool -> Prop),
    Integ W R h /\ ~ PolicyPres W P P h.
Proof.
  exists (fun _ => True), (fun _ _ => True), (map negb), (fun b => b = true). split.
  - intros ms _. exists (length ms). split; [lia|]. rewrite firstn_all.
    induction ms; cbn; constructor; auto.
  - intros H. specialize (H [true] (Forall_cons _ I (Forall_nil _)) (Forall_cons _ eq_refl (Forall_nil _))).
    inversion H; discriminate.
Qed.

(** Checking only the first forwarded message is not enough, even for a
    hop that observes exactly what was forwarded. *)
Theorem first_only_not_policy :
  exists (ms : list bool),
    Integ (fun _ : bool => True) eq (fun l : list bool => l) /\
    hd false ms = true /\ ~ Forall (fun b => b = true) ms.
Proof.
  exists [true; false]. split; [|split; [reflexivity|]].
  - intros ms _. exists (length ms). split; [lia|]. rewrite firstn_all. apply forall2_eq. reflexivity.
  - intros H. inversion H as [|? ? _ H']; subst. inversion H'; discriminate.
Qed.

(** ** PS47: composition along a chain *)

Definition Outputs {M N} (W1 : M -> Prop) (W2 : N -> Prop) (h : hop M N) : Prop :=
  forall ms, Forall W1 ms -> Forall W2 (h ms).

Lemma forall2_length {A B} (R : A -> B -> Prop) l l' : Forall2 R l l' -> length l = length l'.
Proof. induction 1; cbn; auto. Qed.

Lemma forall2_firstn {A B} (R : A -> B -> Prop) k l l' :
  Forall2 R l l' -> Forall2 R (firstn k l) (firstn k l').
Proof.
  intros H. revert k. induction H; intros k; [destruct k; constructor|].
  destruct k; cbn; constructor; auto.
Qed.

Lemma firstn_firstn' {A} (l : list A) i j : firstn i (firstn j l) = firstn (Nat.min i j) l.
Proof. apply firstn_firstn. Qed.

Lemma forall2_comp {A B C} (R1 : B -> C -> Prop) (R2 : A -> B -> Prop) a b c :
  Forall2 R2 a b -> Forall2 R1 b c -> Forall2 (IPCompose.comp R2 R1) a c.
Proof.
  intros H. revert c. induction H as [|x y a' b' Hxy _ IH]; intros c H1; inversion H1; subst; constructor.
  - exists y. split; assumption.
  - apply IH. assumption.
Qed.

Theorem prefixr_comp {M N O} (R1 : N -> M -> Prop) (R2 : O -> N -> Prop) os ns ms :
  PrefixR R2 os ns -> PrefixR R1 ns ms -> PrefixR (IPCompose.comp R2 R1) os ms.
Proof.
  intros (k2 & Hk2 & F2) (k1 & Hk1 & F1).
  exists (Nat.min k2 k1). split; [lia|].
  rewrite <- firstn_firstn'.
  assert (L : length ns = length (firstn k1 ms)) by exact (forall2_length _ _ _ F1).
  exact (forall2_comp _ _ _ _ _ F2 (forall2_firstn _ k2 _ _ F1)).
Qed.

Theorem integ_comp {M N O} (W1 : M -> Prop) (W2 : N -> Prop) R1 (R2 : O -> N -> Prop)
    (h1 : hop M N) (h2 : hop N O) :
  Integ W1 R1 h1 -> Outputs W1 W2 h1 -> Integ W2 R2 h2 ->
  Integ W1 (IPCompose.comp R2 R1) (fun ms => h2 (h1 ms)).
Proof.
  intros I1 O1 I2 ms H. exact (prefixr_comp R1 R2 _ _ _ (I2 _ (O1 _ H)) (I1 _ H)).
Qed.

(** Without [Outputs] the chain loses the guarantee: the first hop is
    the identity, the second hop is faithful only on [true] and turns a
    forwarded [false] into [true]. *)
Theorem integ_comp_needs_outputs :
  exists (h1 h2 : hop bool bool),
    Integ (fun _ => True) eq h1 /\ Integ (fun b => b = true) eq h2 /\
    ~ Integ (fun _ => True) (IPCompose.comp eq eq) (fun ms => h2 (h1 ms)).
Proof.
  exists (fun l => l), (map (fun _ => true)). split; [|split].
  - intros ms _. exists (length ms). split; [lia|]. rewrite firstn_all. apply forall2_eq. reflexivity.
  - intros ms H. exists (length ms). split; [lia|]. rewrite firstn_all. apply forall2_eq.
    induction H; cbn; [reflexivity|]. rewrite IHForall, H. reflexivity.
  - intros I. destruct (I [false] (Forall_cons _ Logic.I (Forall_nil _))) as (k & Hk & F).
    destruct k as [|k]; cbn in F; inversion F; subst.
    match goal with Hc : IPCompose.comp eq eq true false |- _ => destruct Hc as (y & E1 & E2) end.
    subst. discriminate.
Qed.

(** [Outputs] composes: a chain of hops each staying in [W] stays in [W]. *)
Theorem outputs_comp {M N O} (W1 : M -> Prop) (W2 : N -> Prop) (W3 : O -> Prop) h1 h2 :
  Outputs W1 W2 h1 -> Outputs W2 W3 h2 -> Outputs W1 W3 (fun ms => h2 (h1 ms)).
Proof. intros O1 O2 ms H. exact (O2 _ (O1 _ H)). Qed.

(** A finite chain of hops over one message type. *)
Fixpoint run {M} (hs : list (hop M M)) (ms : list M) : list M :=
  match hs with [] => ms | h :: hs' => run hs' (h ms) end.

Theorem integ_chain {M} (W : M -> Prop) (R : M -> M -> Prop) (hs : list (hop M M)) :
  (forall m, R m m) -> (forall a b c, R a b -> R b c -> R a c) ->
  Forall (fun h => Integ W R h /\ Outputs W W h) hs ->
  Integ W R (run hs).
Proof.
  intros Rr Rt H. induction H as [|h hs [Ih Oh] _ IH]; intros ms Hw.
  - exists (length ms). split; [lia|]. rewrite firstn_all. clear Hw. induction ms; constructor; auto.
  - cbn. destruct (prefixr_comp R R _ _ _ (IH _ (Oh _ Hw)) (Ih _ Hw)) as (k & Hk & F).
    exists k. split; [exact Hk|]. refine (Forall2_impl _ _ F).
    intros a c (b & E1 & E2). exact (Rt _ _ _ E1 E2).
Qed.

Theorem outputs_chain {M} (W : M -> Prop) (hs : list (hop M M)) :
  Forall (Outputs W W) hs -> Outputs W W (run hs).
Proof. induction 1 as [|h hs Oh _ IH]; intros ms H; [exact H|]. exact (IH _ (Oh _ H)). Qed.

Theorem policy_chain {M} (W P : M -> Prop) (R : M -> M -> Prop) (hs : list (hop M M)) :
  (forall m, R m m) -> (forall a b c, R a b -> R b c -> R a c) -> Keeps P P R ->
  Forall (fun h => Integ W R h /\ Outputs W W h) hs ->
  PolicyPres W P P (run hs).
Proof. intros Rr Rt K H. apply (integ_policy M M W R P P); [apply integ_chain|]; assumption. Qed.

(** ** PS48: defence contracts *)

(** Front-end contract: every forwarded message satisfies the policy and
    stays in the class [W].  Back-end contract: [Integ W R h].
    Interface: [Keeps P P' R]. *)
Definition FrontContract {M} (W P : M -> Prop) (ms : list M) : Prop := Forall W ms /\ Forall P ms.

Theorem contract_compose {M N} (W P : M -> Prop) (P' : N -> Prop) R (h : hop M N) ms :
  FrontContract W P ms -> Integ W R h -> Keeps P P' R -> Forall P' (h ms).
Proof. intros [Hw Hp] I K. exact (integ_policy M N W R P P' h I K ms Hw Hp). Qed.

(** The front-end validation and the back-end's guarantee on its own
    class do not combine when the front end writes outside the class:
    the class condition is part of the front-end contract. *)
Theorem contract_needs_class :
  exists (h : hop bool bool) (ms : list bool),
    Integ (fun b => b = true) eq h /\ Forall (fun b => b = false) ms /\
    ~ Forall (fun b => b = false) (h ms).
Proof.
  exists (map (fun _ => true)), [false]. split; [|split].
  - intros ms H. exists (length ms). split; [lia|]. rewrite firstn_all. apply forall2_eq.
    induction H; cbn; [reflexivity|]. rewrite IHForall, H. reflexivity.
  - constructor; [reflexivity|constructor].
  - intros H. inversion H; discriminate.
Qed.

Theorem contract_needs_keeps :
  exists (W : bool -> Prop) (R : bool -> bool -> Prop) (h : hop bool bool) (P : bool -> Prop) ms,
    FrontContract W P ms /\ Integ W R h /\ ~ Forall P (h ms).
Proof.
  exists (fun _ => True), (fun _ _ => True), (map negb), (fun b => b = true), [true].
  split; [|split].
  - split; constructor; auto.
  - intros ms _. exists (length ms). split; [lia|]. rewrite firstn_all.
    induction ms; cbn; constructor; auto.
  - intros H. inversion H; discriminate.
Qed.
