(** * MT114–MT119 (file MTComput): computation models and three notions
      of decision

    - [LogicalDecidable P]: each instance is true or false ([Prop]).
    - [ConstructivelyDecidable P]: a Rocq function decides [P].
    - [Computable M P]: a program of the computation model [M] decides [P].

    A [Model] is a type of programs with a fuelled evaluator whose answers
    are stable under more fuel.  Nothing in the interface says which
    functions are computable.

    - MT116: [computable_data] (a model decider yields a Rocq decider, by
      search) and [computable_logical]; the converse depends on the model
      ([mod_not_computable], [all_computable]).
    - MT-F39: [decides_data] (a given program yields decision data),
      evaluated in [div3_decides_runs].
    - MT-F40: [reduction_must_compute] ([parM]: composition holds, the
      reduction is not computable) and [composition_must_hold] ([modM]:
      both are computable, composition fails).
    - MT117: [preserve] (a computable reduction, in a model closed under
      composition); [reduction_not_enough] (a mathematical reduction is
      not enough).
    - MT118: [diagonal] (in every model whose programs can be enumerated,
      the diagonal predicate has no program; no axiom); [lem_not_computable]
      (excluded middle makes it logically decidable all the same).
    - MT115: [lpo_forms], [mp_search], and the collected relations
      [principle_relations].
    - MT119: [modM] (programs test divisibility; enumerable, with a
      computable example [div3_computable]) and [allM] (programs are all
      Rocq functions; closed under composition).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import PFLogic PFDecide MTEffPres.
Import ListNotations.

(** ** MT114: the interface *)
Record Model := {
  Prog : Type;
  peval : Prog -> nat -> nat -> option nat;
  peval_mono : forall p n k k' v, peval p n k = Some v -> k <= k' -> peval p n k' = Some v
}.
Arguments peval {m}.

Definition Outputs {M : Model} (p : Prog M) (n v : nat) : Prop := exists k, peval p n k = Some v.
Definition bit (b : bool) : nat := if b then 1 else 0.

Definition LogicalDecidable (P : nat -> Prop) : Prop := forall n, P n \/ ~ P n.
Definition ConstructivelyDecidable (P : nat -> Prop) : Type := BoolDec nat P.
Definition Decides {M : Model} (p : Prog M) (P : nat -> Prop) : Prop :=
  forall n, exists b, Outputs p n (bit b) /\ (b = true <-> P n).
Definition Computable (M : Model) (P : nat -> Prop) : Prop := exists p : Prog M, Decides p P.
Definition ComputableFun (M : Model) (f : nat -> nat) : Prop := exists p : Prog M, forall n, Outputs p n (f n).

Lemma outputs_fun (M : Model) (p : Prog M) n v w : Outputs p n v -> Outputs p n w -> v = w.
Proof.
  intros (k & H) (k' & H').
  apply (peval_mono M p n k (Nat.max k k')) in H; [|apply Nat.le_max_l].
  apply (peval_mono M p n k' (Nat.max k k')) in H'; [|apply Nat.le_max_r].
  congruence.
Qed.

(** ** MT116, MT-F39 *)
(** From a given program and its correctness proof to decision data, by
    search over the fuel. *)
Lemma halting_fuel (M : Model) (p : Prog M) P (H : Decides p P) n :
  exists k, (match peval p n k with Some _ => true | None => false end) = true.
Proof. destruct (H n) as (b & (k & E) & _). exists k. rewrite E. reflexivity. Defined.

Definition decides_data (M : Model) (p : Prog M) P (H : Decides p P) : ConstructivelyDecidable P.
Proof.
  exists (fun n => match peval p n (proj1_sig (search _ (halting_fuel M p P H n))) with
                   | Some v => Nat.eqb v 1 | None => false end).
  intros n. pose proof (proj2_sig (search _ (halting_fuel M p P H n))) as S. cbn beta in S.
  destruct (peval p n (proj1_sig (search _ (halting_fuel M p P H n)))) as [v|] eqn:E; [|discriminate S].
  destruct (H n) as (b & O & Q).
  assert (v = bit b) as ->
    by (apply (outputs_fun M p n); [exists (proj1_sig (search _ (halting_fuel M p P H n))); exact E|exact O]).
  rewrite <- Q. destruct b; cbn; split; intros Z; solve [reflexivity|discriminate Z].
Defined.

Theorem computable_data (M : Model) P : Computable M P -> inhabited (ConstructivelyDecidable P).
Proof. intros (p & H). constructor. exact (decides_data M p P H). Qed.

Theorem computable_logical (M : Model) P : Computable M P -> LogicalDecidable P.
Proof. intros H. destruct (computable_data M P H) as [d]. exact (bool_log nat P (inhabits d)). Qed.

(** ** MT119: two reference models *)
Definition modM : Model.
Proof.
  refine (Build_Model nat (fun p n _ => Some (bit (n mod S p =? 0))) _). intros; assumption.
Defined.

Definition allM : Model.
Proof. refine (Build_Model (nat -> nat) (fun p n _ => Some (p n)) _). intros; assumption. Defined.

Lemma mod_outputs (p n v : nat) : Outputs (M := modM) p n v <-> bit (n mod S p =? 0) = v.
Proof.
  split.
  - intros (k & E). change (Some (bit (n mod S p =? 0)) = Some v) in E. injection E. auto.
  - intros <-. exists 0. reflexivity.
Qed.

Lemma mod_decides (p : nat) P : (forall n, n mod S p = 0 <-> P n) -> Decides (M := modM) p P.
Proof.
  intros H n. exists (n mod S p =? 0). split; [apply mod_outputs; reflexivity|].
  rewrite Nat.eqb_eq. apply H.
Qed.

(** The closed arithmetic example of [MTEffPres] is computable in [modM]. *)
Theorem div3_computable : Computable modM Div3.
Proof.
  exists 2. apply mod_decides. intros n. unfold Div3. split.
  - intros H. exists (n / 3). apply Nat.Div0.div_exact in H. lia.
  - intros (k & <-). rewrite Nat.mul_comm. apply Nat.Div0.mod_mul.
Qed.

(** Constructive data does not give computability in a given model. *)
Theorem mod_not_computable :
  inhabited (ConstructivelyDecidable (fun n => n = 0)) /\ ~ Computable modM (fun n => n = 0).
Proof.
  split.
  - constructor. exists (fun n => n =? 0). intros n. apply Nat.eqb_eq.
  - intros (p & H). destruct (H (S p)) as (b & O & Q). apply mod_outputs in O.
    rewrite Nat.Div0.mod_same in O. destruct b; [|discriminate O].
    pose proof (proj1 Q eq_refl) as E. discriminate E.
Qed.

(** In the model of all functions the two notions coincide. *)
Theorem all_computable P : Computable allM P <-> inhabited (ConstructivelyDecidable P).
Proof.
  split; [apply computable_data|]. intros [(d & H)]. exists (fun n => bit (d n)). intros n.
  exists (d n). split; [exists 0; reflexivity|apply H].
Qed.

(** ** MT117: preservation *)
Definition Composes (M : Model) : Prop :=
  forall f g, ComputableFun M f -> ComputableFun M g -> ComputableFun M (fun n => g (f n)).

Lemma computable_as_fun (M : Model) P :
  Computable M P <-> exists g, ComputableFun M g /\ forall n, exists b, g n = bit b /\ (b = true <-> P n).
Proof.
  split.
  - intros (p & H). destruct (computable_data M P (ex_intro _ p H)) as [(d & Hd)].
    exists (fun n => bit (d n)). split.
    + exists p. intros n. destruct (H n) as (b & O & Q).
      assert (d n = b) as ->; [|exact O].
      apply eq_true_iff_eq. rewrite Hd, Q. reflexivity.
    + intros n. exists (d n). split; [reflexivity|apply Hd].
  - intros (g & (p & H) & S). exists p. intros n. destruct (S n) as (b & E & Q).
    exists b. split; [rewrite <- E; apply H|exact Q].
Qed.

Theorem preserve (M : Model) (f : nat -> nat) (P Q : nat -> Prop) :
  Composes M -> ComputableFun M f -> (forall n, P n <-> Q (f n)) -> Computable M Q -> Computable M P.
Proof.
  intros C F R H. apply computable_as_fun in H. destruct H as (g & G & S). apply computable_as_fun.
  exists (fun n => g (f n)). split; [exact (C f g F G)|]. intros n. destruct (S (f n)) as (b & E & Qb).
  exists b. split; [exact E|]. rewrite Qb. symmetry. apply R.
Qed.

Theorem all_composes : Composes allM.
Proof. intros f g _ _. exists (fun n => g (f n)). intros n. exists 0. reflexivity. Qed.

(** A reduction that is only mathematical carries nothing: zero reduces to
    evenness, which [modM] decides, while zero is not computable there. *)
Theorem reduction_not_enough :
  (forall n, n = 0 <-> Nat.Even (if n =? 0 then 0 else 1)) /\
  Computable modM Nat.Even /\ ~ Computable modM (fun n => n = 0).
Proof.
  split; [|split; [|exact (proj2 mod_not_computable)]].
  - intros [|n]; cbn.
    + split; [intros _; exists 0; reflexivity|reflexivity].
    + split; [discriminate|]. intros (k & E). lia.
  - exists 1. apply mod_decides. intros n. unfold Nat.Even. split.
    + intros H. exists (n / 2). apply Nat.Div0.div_exact in H. lia.
    + intros (k & ->). rewrite Nat.mul_comm. apply Nat.Div0.mod_mul.
Qed.

(** A closed evaluation of [decides_data]: the witnesses are transparent. *)
Definition div3_decides : Decides (M := modM) 2 Div3.
Proof.
  intros n. exists (n mod 3 =? 0). split; [exists 0; reflexivity|]. rewrite Nat.eqb_eq. unfold Div3. split.
  - intros H. exists (n / 3). apply Nat.Div0.div_exact in H. lia.
  - intros (k & <-). rewrite Nat.mul_comm. apply Nat.Div0.mod_mul.
Defined.

Theorem div3_decides_runs :
  proj1_sig (decides_data modM 2 Div3 div3_decides) 9 = true /\
  proj1_sig (decides_data modM 2 Div3 div3_decides) 10 = false.
Proof. split; vm_compute; reflexivity. Qed.

(** ** MT-F40: each premise of [preserve] on its own *)
(** Programs compute the identity or a function of the parity only. *)
Definition par_fun (p : option (nat * nat)) (n : nat) : nat :=
  match p with None => n | Some (a, b) => if Nat.even n then a else b end.

Definition parM : Model.
Proof. refine (Build_Model (option (nat * nat)) (fun p n _ => Some (par_fun p n)) _). intros; assumption. Defined.

Lemma par_outputs (p : option (nat * nat)) n v : Outputs (M := parM) p n v <-> par_fun p n = v.
Proof.
  split.
  - intros (k & E). change (Some (par_fun p n) = Some v) in E. injection E. auto.
  - intros <-. exists 0. reflexivity.
Qed.

Theorem par_composes : Composes parM.
Proof.
  intros f g (p & F) (q & G).
  assert (Ep : forall n, par_fun p n = f n) by (intros n; apply par_outputs, F).
  assert (Eq : forall n, par_fun q n = g n) by (intros n; apply par_outputs, G).
  destruct p as [[a b]|].
  - exists (Some (g a, g b)). intros n. apply par_outputs. rewrite <- Ep. cbn. destruct (Nat.even n); reflexivity.
  - exists q. intros n. apply par_outputs. rewrite Eq, <- Ep. reflexivity.
Qed.

(** Composition holds, the reduction is not computable in the model. *)
Theorem reduction_must_compute :
  Composes parM /\ Computable parM Nat.Even /\
  (forall n, n = 0 <-> Nat.Even (if n =? 0 then 0 else 1)) /\
  ~ ComputableFun parM (fun n => if n =? 0 then 0 else 1) /\ ~ Computable parM (fun n => n = 0).
Proof.
  split; [exact par_composes|]. split.
  { exists (Some (1, 0)). intros n. exists (Nat.even n). split.
    - apply par_outputs. cbn. destruct (Nat.even n); reflexivity.
    - rewrite Nat.even_spec. reflexivity. }
  split; [exact (proj1 reduction_not_enough)|]. split.
  - intros (p & H). pose proof (proj1 (par_outputs p 0 _) (H 0)) as A.
    pose proof (proj1 (par_outputs p 1 _) (H 1)) as B.
    pose proof (proj1 (par_outputs p 2 _) (H 2)) as C. destruct p as [[a b]|]; cbn in A, B, C; congruence.
  - intros (p & H). destruct (H 0) as (b0 & O0 & Q0). destruct (H 1) as (b1 & O1 & Q1).
    destruct (H 2) as (b2 & O2 & Q2). apply par_outputs in O0, O1, O2.
    assert (b0 = true) as -> by (apply Q0; reflexivity).
    assert (b1 = false) as -> by (destruct b1; [discriminate (proj1 Q1 eq_refl)|reflexivity]).
    assert (b2 = false) as -> by (destruct b2; [discriminate (proj1 Q2 eq_refl)|reflexivity]).
    destruct p as [[a b]|]; cbn in O0, O1, O2; congruence.
Qed.

Lemma mod_no_odd : ~ Computable modM Nat.Odd.
Proof.
  intros (p & H). destruct (H 0) as (b & O & Q). apply mod_outputs in O. rewrite Nat.Div0.mod_0_l in O.
  destruct b; [|discriminate O]. destruct (proj1 Q eq_refl) as (k & E). lia.
Qed.

(** The reduction and the target are computable, composition is missing. *)
Theorem composition_must_hold :
  ComputableFun modM (fun n => bit (Nat.even n)) /\ Computable modM Nat.Even /\
  (forall n, Nat.Odd n <-> Nat.Even (bit (Nat.even n))) /\
  ~ Computable modM Nat.Odd /\ ~ Composes modM.
Proof.
  assert (F : ComputableFun modM (fun n => bit (Nat.even n))).
  { exists 1. intros n. apply mod_outputs. f_equal. apply eq_true_iff_eq.
    rewrite Nat.eqb_eq, Nat.even_spec. split.
    - intros H. exists (n / 2). apply Nat.Div0.div_exact in H. lia.
    - intros (k & ->). rewrite Nat.mul_comm. apply Nat.Div0.mod_mul. }
  assert (R : forall n, Nat.Odd n <-> Nat.Even (bit (Nat.even n))).
  { intros n. destruct (Nat.even n) eqn:E; cbn.
    - apply Nat.even_spec in E. split.
      + intros O. destruct (Nat.Even_Odd_False n E O).
      + intros (k & X). lia.
    - split; [intros _; exists 0; reflexivity|]. intros _.
      apply Nat.odd_spec. unfold Nat.odd. rewrite E. reflexivity. }
  split; [exact F|]. split; [exact (proj1 (proj2 reduction_not_enough))|]. split; [exact R|].
  split; [exact mod_no_odd|]. intros C. apply mod_no_odd.
  exact (preserve modM _ Nat.Odd Nat.Even C F R (proj1 (proj2 reduction_not_enough))).
Qed.

(** ** MT118: what a model cannot do *)
Definition Enumerates (M : Model) (prog : nat -> Prog M) : Prop := forall p, exists n, prog n = p.
Definition Diag (M : Model) (prog : nat -> Prog M) (n : nat) : Prop := ~ Outputs (prog n) n 1.

Theorem diagonal (M : Model) prog : Enumerates M prog -> ~ Computable M (Diag M prog).
Proof.
  intros E (p & H). destruct (E p) as (i & <-). destruct (H i) as (b & O & Q).
  destruct b; cbn in O.
  - exact (proj1 Q eq_refl O).
  - assert (D : Diag M prog i).
    { intros O1. pose proof (outputs_fun M _ _ _ _ O O1) as X. discriminate X. }
    apply Q in D. discriminate D.
Qed.

Theorem mod_enumerates : Enumerates modM (fun n => n).
Proof. intros p. exists p. reflexivity. Qed.

(** The model of all functions has no enumeration of its programs. *)
Theorem all_not_enumerable (prog : nat -> Prog allM) : ~ Enumerates allM prog.
Proof.
  intros E. destruct (E (fun n => S (prog n n))) as (i & H).
  pose proof (f_equal (fun g => g i) H) as X. cbn beta in X. change (prog i i = S (prog i i)) in X. lia.
Qed.

(** Logically decidable under excluded middle, computable in no
    enumerable model. *)
Theorem lem_not_computable (XM : LEM) (M : Model) prog : Enumerates M prog ->
  LogicalDecidable (Diag M prog) /\ ~ Computable M (Diag M prog).
Proof. intros E. split; [intros n; apply XM|exact (diagonal M prog E)]. Qed.

(** ** MT115: relations between the principles *)
Lemma lpo_forms : MTEffPres.LPO <-> PFLogic.LPO.
Proof.
  split.
  - intros H g. destruct (H g) as [E|N]; [right; exact E|left]. intros n.
    destruct (g n) eqn:G; [|reflexivity]. exfalso. apply N. exists n. exact G.
  - intros H g. destruct (H g) as [Z|E]; [right|left; exact E]. intros (n & G). rewrite Z in G. discriminate G.
Qed.

(** Search needs no principle once existence is given; Markov's principle
    is what turns a double negation into that existence. *)
Theorem mp_search : MP -> forall f : nat -> bool, ~ (forall n, f n = false) -> inhabited { n | f n = true }.
Proof. intros M f H. constructor. exact (search f (M f H)). Qed.

Theorem principle_relations :
  (LEM <-> DNE) /\ (LEM -> PFLogic.LPO) /\ (PFLogic.LPO -> MP) /\ (PFLogic.LPO -> WLPO) /\
  (WLPO -> MP -> PFLogic.LPO).
Proof.
  split; [split; [exact lem_dne|exact dne_lem]|]. split; [exact lem_lpo|]. split; [exact lpo_mp|].
  split; [|exact wlpo_mp_lpo].
  intros L f. destruct (L f) as [Z|(n & G)]; [left; exact Z|right]. intros Z. rewrite Z in G. discriminate G.
Qed.
