(** * SD217-SD218 (file HISem): R3, the semantic integrity of a forwarded message

    A candidate requirement of SD-II (docs/sd-ii-b-v1.md), not a frozen
    definition.  Revised after the review of PR #623 (SDII-F06 to F08).

    Policy.  Everything that decides what is legal is fixed in a [policy],
    outside the executions: the normal form [p_nf] of each aspect (it also
    holds the interpretation contracts taken from outside HTTP), the step
    [p_st k] of each component ([edit], and the aspects [granted] to it),
    and for each purpose [q] of a check the condition [p_guard q k], the
    aspects it reads [p_dom q k] and who may decide it again [p_renews].
    An execution has only messages, views, uses and checks.  [Safe P X]:
    the policy is authorized and every execution in [X] meets R3 under the
    same [P].  [policy_not_per_case]: two executions, each explained by a
    policy of its own, that no single policy explains.  ([allowed_determined]
    only says that a fixed step leaves no choice for a fixed input.)

    Authorization.  [Authorized P]: every step leaves the aspects it is not
    granted alone.  R3 does not imply it ([r3_not_authorized]); [R3plus]
    adds it, and then an aspect no later step is granted is the same on
    every later view ([r3plus_keeps]).

    R3 has three clauses: [R3sem] (each view is the declared result of the
    previous one), [R3int] (a check is made on the component's own view)
    and a decision clause, in two versions:
    - [R3dec_strict]: a condition once checked holds on every later view;
    - [R3dec_live]: it holds on every later view that is relied on
      ([relied]: acted on, or forwarded), unless a later component entitled
      to it has checked the same purpose again on the way ([Superseded]).
    [strict_live]: the first gives the second.  [recheck_live_not_strict]: an
    authorized rewrite, checked again, meets the second only;
    [recheck_missing]: without the second check it meets neither;
    [recheck_rejected]: a message the second check refuses is not relied on.
    [live_effective]: under the live version every relied view of a checked
    message satisfies the condition of some check made on its way.

    Removing a check record makes the decision clauses easier and is caught
    by R6: [Gated] ([deleted_check], [r3_not_gated]); [gated_live]: with the
    gate, every relied view downstream has an effective decision.

    [SDAudit.RequestIntegrity] (SD218): [sem_of_csi], [ri_not_r3];
    [SDSemPolicy.Preserve]: [allowed_preserve], [preserve_id]. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec SDGeneric SDTrans SDSemPolicy SDAudit.
From FvHttp Require SDTransMulti.
Import ListNotations.

Section Step.
  Context {V A N : Type}.
  Record step := Step { edit : V -> V; granted : A -> Prop }.
  Variable nf : A -> V -> N.

  Definition Framed (t : step) : Prop := forall x a, ~ granted t x -> nf x (edit t a) = nf x a.
  Definition allowed (t : step) (a b : V) : Prop := forall x, nf x b = nf x (edit t a).
  Definition Reads (G : V -> Prop) (D : A -> Prop) : Prop :=
    forall a b, (forall x, D x -> nf x a = nf x b) -> G a -> G b.

  Theorem allowed_determined t a b c : allowed t a b -> allowed t a c -> forall x, nf x b = nf x c.
  Proof. intros B C x. rewrite (B x), (C x). reflexivity. Qed.

  Theorem allowed_keeps t a b x : Framed t -> ~ granted t x -> allowed t a b -> nf x b = nf x a.
  Proof. intros F G H. rewrite (H x). exact (F x a G). Qed.
End Step.

Section R3.
  Context {V A N Q : Type}.

  Record policy := Policy {
    p_last : nat;                               (* components [0 .. p_last] *)
    p_nf : A -> V -> N;
    p_st : nat -> @step V A;
    p_guard : Q -> nat -> V -> Prop;
    p_dom : Q -> nat -> A -> Prop;
    p_renews : Q -> nat -> Prop }.

  Record exec := Exec {
    msgs : nat -> nat;
    src : nat -> nat -> nat -> Prop;            (* [src k j i]: message [j] of [S k] comes from message [i] of [k] *)
    view : nat -> nat -> V;
    used : nat -> nat -> Prop;                  (* the component acts on the message *)
    chk : nat -> nat -> V -> Q -> Prop }.       (* it passed the condition of [q] on this view *)

  Variables (P : policy) (e : exec).

  Inductive anc (k i : nat) : nat -> nat -> Prop :=
  | anc_refl : anc k i k i
  | anc_step m j j' : anc k i m j -> m < p_last P -> j' < msgs e (S m) -> src e m j' j -> anc k i (S m) j'.

  Definition Authorized : Prop := forall k, k < p_last P -> Framed (p_nf P) (p_st P k).

  Definition R3sem : Prop :=
    forall k j, k < p_last P -> j < msgs e (S k) ->
      (exists i, i < msgs e k /\ src e k j i) /\
      (forall i, src e k j i -> allowed (p_nf P) (p_st P k) (view e k i) (view e (S k) j)).
  Definition R3int : Prop :=
    forall k i v q, chk e k i v q ->
      p_guard P q k v /\ Reads (p_nf P) (p_guard P q k) (p_dom P q k) /\ forall x, p_dom P q k x -> p_nf P x v = p_nf P x (view e k i).

  Definition R3dec_strict : Prop :=
    forall k i v q, chk e k i v q -> forall m j, anc k i m j -> p_guard P q k (view e m j).

  Definition relied (m j : nat) : Prop :=
    used e m j \/ exists j', m < p_last P /\ j' < msgs e (S m) /\ src e m j' j.
  Definition Superseded (k i : nat) (q : Q) (m j : nat) : Prop :=
    exists k' i' v', k < k' /\ anc k i k' i' /\ anc k' i' m j /\ p_renews P q k' /\ chk e k' i' v' q.
  Definition R3dec_live : Prop :=
    forall k i v q, chk e k i v q -> forall m j, anc k i m j -> relied m j -> p_guard P q k (view e m j) \/ Superseded k i q m j.

  Definition R3 : Prop := R3sem /\ R3int /\ R3dec_strict.
  Definition R3live : Prop := R3sem /\ R3int /\ R3dec_live.
  Definition R3plus : Prop := Authorized /\ R3.
  Definition R3plus_live : Prop := Authorized /\ R3live.

  Lemma anc_le k i m j : anc k i m j -> k <= m.
  Proof. induction 1; lia. Qed.

  Theorem strict_live : R3 -> R3live.
  Proof. intros (S & I & D). split; [exact S|]. split; [exact I|]. intros k i v q C m j H _. left. exact (D _ _ _ _ C m j H). Qed.

  (** An aspect no step on the way is granted is the same at both ends. *)
  Theorem sem_keeps k i m j x : Authorized -> R3sem -> anc k i m j ->
    (forall m', k <= m' -> m' < m -> ~ granted (p_st P m') x) -> p_nf P x (view e m j) = p_nf P x (view e k i).
  Proof.
    intros F S H. induction H as [|m j j' H IH Lm Lj Sr]; intros U; [reflexivity|].
    rewrite <- (IH (fun m' L1 L2 => U m' L1 (Nat.lt_lt_succ_r _ _ L2))).
    exact (allowed_keeps _ _ _ _ x (F m Lm) (U m (anc_le _ _ _ _ H) (Nat.lt_succ_diag_r m)) (proj2 (S m j' Lm Lj) j Sr)).
  Qed.

  Theorem r3plus_keeps k i m j x : R3plus -> anc k i m j ->
    (forall m', k <= m' -> m' < m -> ~ granted (p_st P m') x) -> p_nf P x (view e m j) = p_nf P x (view e k i).
  Proof. intros (F & S & _). exact (sem_keeps k i m j x F S). Qed.

  (** No step from [k] to [m] is granted an aspect the condition reads. *)
  Definition Untouched (q : Q) (k m : nat) : Prop :=
    forall m', k <= m' -> m' < m -> forall x, p_dom P q k x -> ~ granted (p_st P m') x.

  Lemma untouched_guard k i v q m j : Authorized -> R3sem -> R3int -> chk e k i v q -> anc k i m j -> Untouched q k m ->
    p_guard P q k (view e m j).
  Proof.
    intros F S I C H U. destruct (I _ _ _ _ C) as (G & R & E). apply (R v); [|exact G]. intros x Dx.
    rewrite (E x Dx). symmetry. apply (sem_keeps k i m j x F S H). intros m' L1 L2. exact (U m' L1 L2 x Dx).
  Qed.

  Theorem r3_transport : Authorized -> R3sem -> R3int ->
    (forall k i v q, chk e k i v q -> forall m j, anc k i m j -> Untouched q k m) -> R3plus.
  Proof.
    intros F S I U. split; [exact F|]. split; [exact S|]. split; [exact I|].
    intros k i v q C m j H. exact (untouched_guard k i v q m j F S I C H (U _ _ _ _ C m j H)).
  Qed.

  Theorem r3_transport_live : Authorized -> R3sem -> R3int ->
    (forall k i v q, chk e k i v q -> forall m j, anc k i m j -> relied m j -> Untouched q k m \/ Superseded k i q m j) -> R3plus_live.
  Proof.
    intros F S I U. split; [exact F|]. split; [exact S|]. split; [exact I|].
    intros k i v q C m j H Rl. destruct (U _ _ _ _ C m j H Rl) as [T|T]; [left|right; exact T].
    exact (untouched_guard k i v q m j F S I C H T).
  Qed.

  (** Some check made on the way is still good where the message is relied on. *)
  Theorem live_effective : R3dec_live -> forall k i v q m j, chk e k i v q -> anc k i m j -> relied m j ->
    exists k' i' v', k <= k' /\ anc k' i' m j /\ chk e k' i' v' q /\ p_guard P q k' (view e m j).
  Proof.
    intros D k i v q m j. remember (m - k) as d eqn:Ed. revert k i v Ed.
    induction d as [d IH] using lt_wf_ind. intros k i v Ed C H Rl.
    destruct (D _ _ _ _ C m j H Rl) as [G|(k' & i' & v' & L & _ & H' & _ & C')].
    - exists k, i, v. auto.
    - pose proof (anc_le _ _ _ _ H'). destruct (IH (m - k') ltac:(lia) k' i' v' eq_refl C' H' Rl) as (k2 & i2 & v2 & L2 & X).
      exists k2, i2, v2. split; [lia|exact X].
  Qed.

  (** ** R6: every forwarded message was itself checked *)
  Definition Gated (q : Q) (k : nat) : Prop :=
    forall i m j, k < m -> anc k i m j -> exists v, chk e k i v q.

  Theorem gated_strict q k : R3dec_strict -> Gated q k -> forall i m j, k < m -> anc k i m j -> p_guard P q k (view e m j).
  Proof. intros D Gt i m j L H. destruct (Gt i m j L H) as (v & C). exact (D _ _ _ _ C m j H). Qed.

  Theorem gated_live q k : R3dec_live -> Gated q k -> forall i m j, k < m -> anc k i m j -> relied m j ->
    exists k' i' v', k <= k' /\ anc k' i' m j /\ chk e k' i' v' q /\ p_guard P q k' (view e m j).
  Proof. intros D Gt i m j L H Rl. destruct (Gt i m j L H) as (v & C). exact (live_effective D k i v q m j C H Rl). Qed.
End R3.

(** ** Safety of a policy: one policy, all its executions *)
Definition Safe {V A N Q} (P : @policy V A N Q) (X : @exec V Q -> Prop) : Prop := Authorized P /\ forall e, X e -> R3 P e.
Definition Safe_live {V A N Q} (P : @policy V A N Q) (X : @exec V Q -> Prop) : Prop := Authorized P /\ forall e, X e -> R3live P e.

Theorem safe_live {V A N Q} (P : @policy V A N Q) X : Safe P X -> Safe_live P X.
Proof. intros (F & S). split; [exact F|]. intros e Xe. exact (strict_live P e (S e Xe)). Qed.

(** ** Witnesses.  One aspect, the target; targets are numbers, 9 is the restricted one. *)
Definition nf1 (_ : unit) (v : nat) : nat := v.
Definition all1 (_ : unit) : Prop := True.
Definition none1 (_ : unit) : Prop := False.
Definition idstep : @step nat unit := Step (fun v => v) none1.
Definition rewrite_to (n : nat) : @step nat unit := Step (fun _ => n) all1.
Definition sneaky : @step nat unit := Step (fun _ => 9) none1.
Definition open_t (_ : nat) (v : nat) : Prop := v <> 9.
(** Two components, one purpose; [g k] is the condition at [k]; component 1 may renew it. *)
Definition pol (t : @step nat unit) (g : nat -> nat -> Prop) : @policy nat unit nat unit :=
  Policy 1 nf1 (fun _ => t) (fun _ => g) (fun _ _ => all1) (fun _ k => k = 1).
Definition same (k j i : nat) : Prop := j = i.
(** One message, seen as [a] by component 0 and [b] by component 1. *)
Definition two (a b : nat) (u : Prop) (c : nat -> nat -> Prop) : @exec nat unit :=
  Exec (fun _ => 1) same (fun k _ => match k with 0 => a | _ => b end) (fun k _ => k = 1 /\ u) (fun k i v _ => i = 0 /\ c k v).
Definition at0 (n k v : nat) : Prop := k = 0 /\ v = n.
Definition nochk (k v : nat) : Prop := False.

Lemma reads1 (G : nat -> Prop) : Reads nf1 G all1.
Proof. intros a b E H. specialize (E tt I). unfold nf1 in E. rewrite <- E. exact H. Qed.

Lemma two_sem t g a b u c : allowed nf1 t a b -> R3sem (pol t g) (two a b u c).
Proof.
  intros H k j Lk Lj. cbn in *. assert (k = 0) as -> by lia. assert (j = 0) as -> by lia.
  split; [exists 0; split; [lia|reflexivity]|]. intros i _. exact H.
Qed.

Lemma two_anc t g a b u c : anc (pol t g) (two a b u c) 0 0 1 0.
Proof. apply (anc_step _ _ 0 0 0 0 0); [constructor|cbn; lia|cbn; lia|reflexivity]. Qed.

Lemma two_int t g a b u c : (forall k v, c k v -> g k v /\ v = match k with 0 => a | _ => b end) -> R3int (pol t g) (two a b u c).
Proof. intros H k i v q (-> & C). destruct (H k v C) as (G & ->). split; [exact G|]. split; [apply reads1|]. intros x _. reflexivity. Qed.

Lemma two_live_bad t g a b c v : c 0 v -> (forall w, ~ c 1 w) -> ~ g 0 b -> ~ R3dec_live (pol t g) (two a b True c).
Proof.
  intros C0 C1 G D. destruct (D 0 0 v tt (conj eq_refl C0) 1 0 (two_anc _ _ _ _ _ _)) as [H|(k' & i' & v' & L & _ & H & R & (_ & C))].
  - left. cbn. auto.
  - exact (G H).
  - cbn in R. subst k'. exact (C1 v' C).
Qed.

Lemma live_strict {V A N Q} (P : @policy V A N Q) e : ~ R3dec_live P e -> ~ R3dec_strict P e.
Proof. intros N0 D. apply N0. intros k i v q C m j H _. left. exact (D _ _ _ _ C m j H). Qed.

(** The two parties read different targets (PH-13 to PH-15) and no step is declared. *)
Theorem views_differ :
  let e := two 1 9 True (at0 1) in ~ R3sem (pol idstep open_t) e /\ ~ R3dec_strict (pol idstep open_t) e /\ ~ R3dec_live (pol idstep open_t) e.
Proof.
  intros e. assert (L : ~ R3dec_live (pol idstep open_t) e).
  { apply (two_live_bad _ _ _ _ _ 1); [split; reflexivity|intros w (E & _); discriminate E|intros H; apply H; reflexivity]. }
  split; [|split; [apply live_strict; exact L|exact L]].
  intros H. destruct (H 0 0) as (_ & E); [cbn; lia|cbn; lia|]. specialize (E 0 eq_refl tt). discriminate E.
Qed.

(** One component decides on one reading and uses another. *)
Theorem int_needed :
  let e := two 9 9 True (at0 1) in R3sem (pol idstep open_t) e /\ ~ R3int (pol idstep open_t) e.
Proof.
  split; [apply two_sem; intros x; reflexivity|].
  intros H. destruct (H 0 0 1 tt) as (_ & _ & E); [repeat split|]. specialize (E tt I). discriminate E.
Qed.

(** An authorized rewrite after the check, not checked again: the decision is lost. *)
Theorem sem_int_not_dec :
  let P := pol (rewrite_to 9) open_t in let e := two 1 9 True (at0 1) in
  Authorized P /\ R3sem P e /\ R3int P e /\ ~ R3dec_strict P e /\ ~ R3dec_live P e.
Proof.
  intros P e. assert (L : ~ R3dec_live P e).
  { apply (two_live_bad _ _ _ _ _ 1); [split; reflexivity|intros w (E & _); discriminate E|intros H; apply H; reflexivity]. }
  split; [intros k _ x a H; destruct (H I)|]. split; [apply two_sem; intros x; reflexivity|].
  split; [apply two_int; intros k v (-> & ->); split; [discriminate|reflexivity]|]. split; [apply live_strict; exact L|exact L].
Qed.

Lemma id_authorized g : Authorized (pol idstep g).
Proof. intros k _ x a _. reflexivity. Qed.

(** The unchanged message: all of it holds. *)
Theorem r3plus_holds : R3plus (pol idstep open_t) (two 1 1 True (at0 1)) /\ R3plus_live (pol idstep open_t) (two 1 1 True (at0 1)).
Proof.
  assert (H : R3plus (pol idstep open_t) (two 1 1 True (at0 1))).
  { apply r3_transport; [apply id_authorized|apply two_sem; intros x; reflexivity| |intros k i v q _ m j _ m' _ _ x _ F; exact F].
    apply two_int. intros k v (-> & ->). split; [discriminate|reflexivity]. }
  split; [exact H|]. destruct H as (F & R). split; [exact F|exact (strict_live _ _ R)].
Qed.

(** SDII-F06: R3 accepts a step that changes an aspect it was not granted. *)
Theorem r3_not_authorized :
  let P := pol sneaky open_t in let e := two 1 9 True nochk in R3 P e /\ R3live P e /\ ~ Authorized P /\ nf1 tt (view e 1 0) <> nf1 tt (view e 0 0).
Proof.
  intros P e. assert (H : R3 P e).
  { split; [apply two_sem; intros x; reflexivity|]. split; [intros k i v q (_ & [])|intros k i v q (_ & [])]. }
  split; [exact H|]. split; [exact (strict_live _ _ H)|]. split; [|discriminate].
  intros F. specialize (F 0 ltac:(cbn; lia) tt 1 (fun H => H)). discriminate F.
Qed.

(** SDII-F07: each execution has a policy, the two together have none. *)
Theorem policy_not_per_case :
  let e1 := two 1 1 True nochk in let e2 := two 1 9 True nochk in
  R3plus (pol idstep open_t) e1 /\ R3plus (pol (rewrite_to 9) open_t) e2 /\
  forall t g, ~ (R3sem (pol t g) e1 /\ R3sem (pol t g) e2).
Proof.
  intros e1 e2. split; [|split].
  - split; [apply id_authorized|]. split; [apply two_sem; intros x; reflexivity|]. split; intros k i v q (_ & []).
  - split; [intros k _ x a H; destruct (H I)|]. split; [apply two_sem; intros x; reflexivity|]. split; intros k i v q (_ & []).
  - intros t g (S1 & S2). destruct (S1 0 0) as (_ & E1); [cbn; lia|cbn; lia|]. destruct (S2 0 0) as (_ & E2); [cbn; lia|cbn; lia|].
    pose proof (allowed_determined nf1 t 1 1 9 (E1 0 eq_refl) (E2 0 eq_refl) tt) as E. discriminate E.
Qed.

(** SDII-F08: target 1 is checked, rewritten to 2, and 2 is checked against its own condition. *)
Definition g12 (k v : nat) : Prop := v = S k.
Definition both (k v : nat) : Prop := k <= 1 /\ v = S k.

Theorem recheck_live_not_strict :
  let P := pol (rewrite_to 2) g12 in let e := two 1 2 True both in R3plus_live P e /\ ~ R3dec_strict P e.
Proof.
  intros P e. split.
  - apply r3_transport_live; [intros k _ x a H; destruct (H I)|apply two_sem; intros x; reflexivity| |].
    + apply two_int. intros k v (L & ->). split; [reflexivity|]. destruct k as [|[|k]]; [reflexivity|reflexivity|lia].
    + intros k i v q (-> & L & ->) m j H Rl. destruct k as [|k].
      * inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; subst; [left; intros m' L1 L2; lia|]. right. cbn in Lm, Lj.
        assert (m0 = 0) as -> by lia. assert (j = 0) as -> by lia.
        exists 1, 0, 2. split; [lia|]. split; [apply two_anc|]. split; [constructor|]. split; [reflexivity|]. repeat split; lia.
      * left. intros m' L1 L2. assert (m <= 1) by (inversion H; subst; cbn in *; lia). lia.
  - intros D. specialize (D 0 0 1 tt (conj eq_refl (conj (Nat.le_0_l 1) eq_refl)) 1 0 (two_anc _ _ _ _ _ _)). discriminate D.
Qed.

Theorem recheck_missing : ~ R3dec_live (pol (rewrite_to 2) g12) (two 1 2 True (at0 1)).
Proof. apply (two_live_bad _ _ _ _ _ 1); [split; reflexivity|intros w (E & _); discriminate E|discriminate]. Qed.

(** The second check refuses the rewritten message, and nothing relies on it. *)
Theorem recheck_rejected : R3plus_live (pol (rewrite_to 9) open_t) (two 1 9 False (at0 1)).
Proof.
  apply r3_transport_live; [intros k _ x a H; destruct (H I)|apply two_sem; intros x; reflexivity| |].
  - apply two_int. intros k v (-> & ->). split; [discriminate|reflexivity].
  - intros k i v q (-> & -> & ->) m j H Rl. left. intros m' _ L2. exfalso.
    destruct Rl as [(_ & [])|(j' & Lm & _)]. cbn in Lm. lia.
Qed.

(** Dropping the check record: the decision clauses hold, the gate does not. *)
Theorem deleted_check :
  let P := pol (rewrite_to 9) open_t in let e := two 1 9 True nochk in R3plus P e /\ ~ Gated P e tt 0 /\ ~ open_t 1 (view e 1 0).
Proof.
  intros P e. split; [exact (proj1 (proj2 policy_not_per_case))|]. split; [|intros H; apply H; reflexivity].
  intros H. destruct (H 0 1 0) as (v & _ & []); [lia|apply two_anc].
Qed.

(** Only the first of two requests is checked (PH-11). *)
Definition first_only : @exec nat unit :=
  Exec (fun _ => 2) same (fun _ i => match i with 0 => 1 | _ => 9 end) (fun k _ => k = 1) (fun k i v _ => k = 0 /\ i = 0 /\ v = 1).

Theorem r3_not_gated :
  let P := pol idstep open_t in R3plus P first_only /\ ~ Gated P first_only tt 0 /\ ~ open_t 1 (view first_only 1 1).
Proof.
  intros P. split; [|split].
  - apply r3_transport; [apply id_authorized| | |intros k i v q _ m j _ m' _ _ x _ F; exact F].
    + intros k j Lk Lj. split; [exists j; split; [exact Lj|reflexivity]|]. intros i E. cbn in E. unfold same in E. subst i. intros x. reflexivity.
    + intros k i v q (-> & -> & ->). split; [discriminate|]. split; [apply reads1|]. intros x _. reflexivity.
  - intros H. destruct (H 1 1 1) as (v & _ & C & _); [lia| |discriminate C].
    apply (anc_step _ _ 0 1 0 1 1); [constructor|cbn; lia|cbn; lia|reflexivity].
  - intros H. apply H. reflexivity.
Qed.

(** ** SD218: the existing RequestIntegrity *)
Section RI.
  Context {V A N Q UA : Type}.
  Variables (P : @policy V A N Q) (H0 : hop UA) (Hn : hop nat) (s : nat -> option nat) (c0 cf : nat -> V).

  Definition hop_exec (chk : nat -> nat -> V -> Q -> Prop) : @exec V Q :=
    Exec (fun k => match k with 0 => length (hr H0) | _ => length (hr Hn) end)
      (fun _ p i => exists j, SDTransMulti.Own Hn p j /\ s j = Some i)
      (fun k => match k with 0 => c0 | _ => cf end) (fun k _ => k = 1) chk.

  Theorem sem_of_csi chk : p_last P = 1 ->
    CommitSemIntegrity _ _ _ H0 Hn s (fun i => Some (c0 i)) (fun p => Some (cf p)) (allowed (p_nf P) (p_st P 0)) -> R3sem P (hop_exec chk).
  Proof.
    intros L1 C k p Lk Lp. assert (k = 0) as -> by lia. cbn in Lp.
    destruct (C p Lp) as (j & i & a & c & O & S & L & Ea & Ec & Pl & U). injection Ea as <-. injection Ec as <-.
    split; [exists i; split; [exact L|exists j; auto]|].
    intros i' (j' & O' & S'). destruct (U j' i' O' S') as (_ & ->). exact Pl.
  Qed.
End RI.

Theorem ri_not_r3 :
  let P := pol (rewrite_to 9) open_t in
  let e := hop_exec H0a H0a (fun j => Some j) (fun _ => 1) (fun _ => 9) (fun k i v (_ : unit) => i = 0 /\ at0 1 k v) in
  Authorized P /\
  RequestIntegrity H0a H0a (fun j => Some j) (fun _ => Some 1) (fun _ => Some 9) (allowed nf1 (rewrite_to 9)) /\
  ~ R3dec_strict P e /\ ~ R3dec_live P e.
Proof.
  intros P e.
  assert (OW : forall p j, SDTransMulti.Own H0a p j <-> p = 0 /\ j = 0).
  { intros p j. split.
    - intros (m & w & E & Iw & <- & _). destruct Iw as [<-|[]]. destruct p as [|[|p]]; cbn in E; try discriminate E. auto.
    - intros (-> & ->). exists (RM 0 (fu 0)), (WM 0 0 (fu 0)). repeat split; cbn; auto. }
  assert (L : ~ R3dec_live P e).
  { intros D. destruct (D 0 0 1 tt) with (m := 1) (j := 0) as [H|(k' & i' & v' & Lk & _ & _ & R & (_ & C & _))].
    - repeat split.
    - apply (anc_step _ _ 0 0 0 0 0); [constructor|cbn; lia|cbn; lia|]. exists 0. split; [apply OW; auto|reflexivity].
    - left. reflexivity.
    - apply H. reflexivity.
    - cbn in R. rewrite R in C. discriminate C. }
  split; [intros k _ x a H; destruct (H I)|]. split; [|split; [apply live_strict; exact L|exact L]].
  split; [|split; [|split]].
  - intros m [<-|[]]. exists (WM 0 0 (fu 0)). split; [cbn; auto|split; [reflexivity|auto]].
  - intros j k a b Ej Ek _. destruct j as [|[|j]], k as [|[|k]]; cbn in Ej, Ek; try discriminate; reflexivity.
  - intros k k' m m' i Ek Ek' _ _. destruct k as [|[|k]], k' as [|[|k']]; cbn in Ek, Ek'; try discriminate; reflexivity.
  - intros p Lp. cbn in Lp. assert (p = 0) as -> by lia. exists 0, 0, 1, 9.
    split; [apply OW; auto|]. split; [reflexivity|]. split; [cbn; lia|]. split; [reflexivity|]. split; [reflexivity|].
    split; [intros x; reflexivity|]. intros j' i' O E. apply OW in O as (_ & ->). injection E as <-. auto.
Qed.

(** ** The request aspects, and [Preserve] *)
Inductive aspect := AMethod | ATarget | AField (nm : bytes) | AContent.

Definition rnf (x : aspect) (r : request) : list bytes :=
  match x with
  | AMethod => [req_method r]
  | ATarget => [req_target r]
  | AField nm => fnorm (field_values nm (req_fields r))
  | AContent => [req_body r]
  end.

Definition rid : @step request aspect := Step (fun r => r) (fun _ => False).

Theorem allowed_preserve (t : @step request aspect) (keep : bytes -> bool) a c :
  Framed rnf t -> ~ granted t AMethod -> ~ granted t ATarget -> ~ granted t AContent ->
  (forall nm, keep nm = true -> ~ granted t (AField nm)) -> allowed rnf t a c -> Preserve keep a c.
Proof.
  intros F M T B K H. repeat split.
  - pose proof (allowed_keeps rnf t a c AMethod F M H) as E. injection E as E. exact E.
  - pose proof (allowed_keeps rnf t a c ATarget F T H) as E. injection E as E. exact E.
  - pose proof (allowed_keeps rnf t a c AContent F B H) as E. injection E as E. exact E.
  - intros nm Kn. exact (allowed_keeps rnf t a c (AField nm) F (K nm Kn) H).
Qed.

Theorem preserve_id a c : Preserve (fun _ => true) a c <-> allowed rnf rid a c.
Proof.
  split.
  - intros (M & T & B & F) x. destruct x as [| |nm|]; cbn; [rewrite M|rewrite T|apply F|rewrite B]; reflexivity.
  - apply allowed_preserve; [intros x r _; reflexivity|intros []|intros []|intros []|intros nm _ []].
Qed.
