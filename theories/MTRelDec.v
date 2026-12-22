(** * MT122–MT129 (file MTRelDec): decidability relative to a property

    [W] is a research domain, [Q] a property, [alpha] an abstraction.

    - MT122: [KerSufficient] (the abstraction does not identify objects
      that disagree), [ker_iff_factor] (the same as
      [MTSufficiency.ObsSufficient]), [sufficient_sub] (smaller domains),
      [domain_matters].
    - MT123, MT124: [AbsDec] (a total Boolean decider on abstract values,
      correct on the image of [W]); [abs_to_pointwise]; [abs_from_rep] (a
      representative function on abstract values is enough);
      [image_dec] (over [nat] with decidable domain, a decider on the image
      is found by search); [rep_not_needed].
    - MT125: [no_total_abstract]: in a model with enumerable programs and
      closed under negation, a sufficient abstraction with a directly
      decidable property can have no computable total abstract decider.
      [modnM] is such a model ([modn_no_total_abstract]).
    - MT126: [effective_refine] (a given factor map transfers the
      decider); [refinement_not_effective].
    - MT127: [finite_uniform] (finitely many properties);
      [each_not_uniform] (each computable, no computable uniform one).
    - MT128: [pointwise_not_universal].
    - MT129: [DecidesOn] (correct and halting on legal inputs only),
      [decides_on_all], [PreComposes], [on_transfer], [legal_domain_matters]
      and [even_transferred].

    - MT-F42: [modn_domain_total], [modn_image_total]: in the [modnM]
      instance the domain is everything and the image is all of [nat];
      the obstruction there is the model, not values outside the image.
    - MT-F43: [MathRep], [RepData], [rep_data_math], [no_computable_rep]
      (a computable abstract decider, no computable representative).
    - MT-F44: [refine_preserves], [semantic_refinement_not_enough].
    - MT-F45: [finite_uniform_data], [finite_uniform_runs].
    - MT-F46: [refine_computable], [refine_correct].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import PFLogic MTSufficiency MTEffPres MTFinite MTComput.
Import ListNotations.

(** ** MT122 *)
Section Domain.
  Variables (X A : Type) (W : X -> Prop) (alpha : X -> A) (Q : X -> Prop).

  Definition KerSufficient : Prop := forall x y, W x -> W y -> alpha x = alpha y -> (Q x <-> Q y).

  Theorem ker_iff_factor : KerSufficient <-> ObsSufficient X A W alpha Q.
  Proof.
    split.
    - intros K. exists (fun a => exists x, W x /\ alpha x = a /\ Q x). intros x Wx. split.
      + intros Qx. exists x. auto.
      + intros (y & Wy & E & Qy). apply (K y x Wy Wx E). exact Qy.
    - intros (QO & H) x y Wx Wy E. rewrite (H x Wx), (H y Wy), E. reflexivity.
  Qed.

  Theorem sufficient_sub (W' : X -> Prop) : (forall x, W' x -> W x) -> KerSufficient ->
    forall x y, W' x -> W' y -> alpha x = alpha y -> (Q x <-> Q y).
  Proof. intros S K x y Wx Wy. apply K; apply S; assumption. Qed.

  (** ** MT123, MT124 *)
  Definition AbsDec (d : A -> bool) : Prop := forall x, W x -> (d (alpha x) = true <-> Q x).

  Theorem abs_dec_sufficient d : AbsDec d -> KerSufficient.
  Proof. intros H x y Wx Wy E. rewrite <- (H x Wx), <- (H y Wy), E. reflexivity. Qed.

  Definition abs_to_pointwise (d : A -> bool) (H : AbsDec d) :
    { e : X -> bool | forall x, W x -> (e x = true <-> Q x) }.
  Proof. exists (fun x => d (alpha x)). exact H. Defined.

  (** A representative function, legal and in the right fibre on the image. *)
  Definition abs_from_rep (e : X -> bool) (He : forall x, W x -> (e x = true <-> Q x))
      (rep : A -> X) (Hr : forall x, W x -> W (rep (alpha x)) /\ alpha (rep (alpha x)) = alpha x)
      (K : KerSufficient) : { d : A -> bool | AbsDec d }.
  Proof.
    exists (fun a => e (rep a)). intros x Wx. destruct (Hr x Wx) as (Wr & E).
    rewrite (He _ Wr). exact (K _ _ Wr Wx E).
  Defined.
End Domain.

(** Over [nat] with a decidable domain, a decider on the image needs no
    representative function: it searches the fibre. *)
Section Image.
  Variables (A : Type) (eqA : forall a b : A, {a = b} + {a <> b})
    (w : nat -> bool) (alpha : nat -> A) (e : nat -> bool) (Q : nat -> Prop).
  Hypotheses (He : forall x, w x = true -> (e x = true <-> Q x))
    (K : KerSufficient nat A (fun x => w x = true) alpha Q).

  Definition hits (a : A) (x : nat) : bool := w x && (if eqA (alpha x) a then true else false).

  Definition image_dec (a : A) (I : exists x, w x = true /\ alpha x = a) :
    { b : bool | forall x, w x = true -> alpha x = a -> (b = true <-> Q x) }.
  Proof.
    assert (T : exists x, hits a x = true).
    { destruct I as (x & Wx & E). exists x. unfold hits. rewrite Wx. destruct (eqA (alpha x) a); [reflexivity|contradiction]. }
    destruct (search _ T) as (y & H). unfold hits in H. apply andb_true_iff in H. destruct H as (Wy & E).
    exists (e y). intros x Wx Ex. rewrite (He y Wy). apply K; try assumption.
    destruct (eqA (alpha y) a); [congruence|discriminate E].
  Defined.
End Image.

(** A representative function is not necessary. *)
Theorem rep_not_needed (X A : Type) (W : X -> Prop) (alpha : X -> A) :
  AbsDec X A W alpha (fun _ => True) (fun _ => true).
Proof. intros x _. split; auto. Qed.

(** ** MT125 *)
Definition NegClosed (M : Model) : Prop :=
  forall p : Prog M, exists q : Prog M, forall n v, Outputs p n v -> v <= 1 -> Outputs q n (1 - v).

(** Objects: a program index [i] and a fuel [k] at which program [i] on
    input [i] has answered a bit.  The property: that bit is 1.  The
    abstraction: forget the fuel. *)
Section Total.
  Variables (M : Model) (prog : nat -> Prog M).

  Definition DomT (x : nat * nat) : Prop := exists v, v <= 1 /\ peval (prog (fst x)) (fst x) (snd x) = Some v.
  Definition QT (x : nat * nat) : Prop := peval (prog (fst x)) (fst x) (snd x) = Some 1.

  Definition qt_dec : BoolDec (nat * nat) QT.
  Proof.
    exists (fun x => match peval (prog (fst x)) (fst x) (snd x) with Some v => Nat.eqb v 1 | None => false end).
    intros x. unfold QT. destruct (peval (prog (fst x)) (fst x) (snd x)) as [v|]; [|split; discriminate].
    rewrite Nat.eqb_eq. split; congruence.
  Defined.

  Theorem total_sufficient : KerSufficient (nat * nat) nat DomT fst QT.
  Proof.
    intros [i k] [j k'] (v & _ & E) (v' & _ & E') S. cbn [fst snd] in *. subst j. unfold QT. cbn [fst snd].
    assert (v = v') as <- by (apply (outputs_fun M (prog i) i); [exists k|exists k']; assumption).
    rewrite E, E'. reflexivity.
  Qed.

  Theorem no_total_abstract : Enumerates M prog -> NegClosed M ->
    ~ exists p : Prog M, exists d : nat -> bool,
        (forall n, Outputs p n (bit (d n))) /\ AbsDec (nat * nat) nat DomT fst QT d.
  Proof.
    intros En Neg (p & d & Hp & Hd). destruct (Neg p) as (q & Hq). destruct (En q) as (i & <-).
    assert (B : bit (d i) <= 1) by (destruct (d i); cbn; lia).
    destruct (Hq i _ (Hp i) B) as (k & E).
    assert (W : DomT (i, k)) by (exists (1 - bit (d i)); split; [lia|exact E]).
    pose proof (Hd _ W) as C. unfold QT in C. cbn [fst snd] in C. rewrite E in C.
    destruct (d i); cbn in C.
    - destruct C as (C & _). specialize (C eq_refl). discriminate C.
    - destruct C as (_ & C). specialize (C eq_refl). discriminate C.
  Qed.
End Total.

(** A model with enumerable programs that is closed under negation: test
    divisibility, possibly negated. *)
Definition modn_fun (p : bool * nat) (n : nat) : nat := bit (xorb (fst p) (n mod S (snd p) =? 0)).

Definition modnM : Model.
Proof. refine (Build_Model (bool * nat) (fun p n _ => Some (modn_fun p n)) _). intros; assumption. Defined.

Definition modn_prog (n : nat) : Prog modnM := (Nat.odd n, Nat.div2 n).

Theorem modn_enumerates : Enumerates modnM modn_prog.
Proof.
  intros [b k]. exists (2 * k + Nat.b2n b). unfold modn_prog. f_equal.
  - rewrite Nat.add_comm, Nat.odd_add_mul_2. destruct b; reflexivity.
  - rewrite Nat.add_comm, Nat.mul_comm, Nat.div2_div, Nat.div_add by lia. destruct b; reflexivity.
Qed.

Lemma modn_outputs (p : bool * nat) n v : Outputs (M := modnM) p n v <-> modn_fun p n = v.
Proof.
  split.
  - intros (k & E). change (Some (modn_fun p n) = Some v) in E. injection E. auto.
  - intros <-. exists 0. reflexivity.
Qed.

Theorem modn_neg_closed : NegClosed modnM.
Proof.
  intros [b k]. exists (negb b, k). intros n v O _. apply modn_outputs in O. apply modn_outputs.
  subst v. unfold modn_fun. cbn [fst snd]. destruct b, (n mod S k =? 0); reflexivity.
Qed.

Theorem modn_no_total_abstract :
  inhabited (BoolDec (nat * nat) (QT modnM modn_prog)) /\
  KerSufficient (nat * nat) nat (DomT modnM modn_prog) fst (QT modnM modn_prog) /\
  ~ exists p : Prog modnM, exists d : nat -> bool,
      (forall n, Outputs p n (bit (d n))) /\
      AbsDec (nat * nat) nat (DomT modnM modn_prog) fst (QT modnM modn_prog) d.
Proof.
  split; [constructor; apply qt_dec|]. split; [apply total_sufficient|].
  exact (no_total_abstract modnM modn_prog modn_enumerates modn_neg_closed).
Qed.

(** ** MT126 *)
Definition effective_refine {X A B} (W : X -> Prop) (alpha : X -> A) (beta : X -> B) (Q : X -> Prop)
    (g : B -> A) (F : forall x, W x -> alpha x = g (beta x)) (d : A -> bool) (H : AbsDec X A W alpha Q d) :
  { d' : B -> bool | AbsDec X B W beta Q d' }.
Proof. exists (fun b => d (g b)). intros x Wx. rewrite <- (F x Wx). exact (H x Wx). Defined.

(** A semantically finer abstraction, the identity, whose predicate is not
    computable in the model, although abstraction and predicate of the
    coarser one are. *)
Theorem refinement_not_effective :
  ComputableFun modM (fun n => bit (Nat.even n)) /\ Computable modM Nat.Even /\
  (forall n, Nat.Even (bit (Nat.even n)) <-> Nat.Odd n) /\
  KerSufficient nat nat (fun _ => True) (fun n => n) Nat.Odd /\ ~ Computable modM Nat.Odd.
Proof.
  destruct composition_must_hold as (F & E & R & N & _).
  split; [exact F|]. split; [exact E|]. split; [intros n; symmetry; apply R|].
  split; [intros x y _ _ ->; reflexivity|exact N].
Qed.

(** ** MT127 *)
Definition finite_uniform {I X} (eqI : forall i j : I, {i = j} + {i <> j}) (Q : I -> X -> Prop) (l : list I) :
  (forall i, In i l -> inhabited (BoolDec X (Q i))) ->
  inhabited { D : I -> X -> bool | forall i, In i l -> forall x, D i x = true <-> Q i x }.
Proof.
  induction l as [|j l IH]; intros H.
  - constructor. exists (fun _ _ => true). intros i [].
  - destruct (IH (fun i Hi => H i (or_intror Hi))) as [(D & HD)].
    destruct (H j (or_introl eq_refl)) as [(d & Hd)].
    constructor. exists (fun i => if eqI i j then d else D i). intros i Hi x.
    destruct (eqI i j) as [->|N]; [apply Hd|]. apply HD. destruct Hi as [<-|Hi]; [contradiction|exact Hi].
Qed.

(** Every member of the family is computable; no program decides the family
    uniformly.  Excluded middle chooses the member programs. *)
Theorem each_not_uniform (XM : LEM) :
  (forall i, Computable modnM (fun _ => Diag modnM modn_prog i)) /\
  ~ Computable modnM (fun i => Diag modnM modn_prog i).
Proof.
  split; [|exact (diagonal modnM modn_prog modn_enumerates)].
  intros i. destruct (XM (Diag modnM modn_prog i)) as [D|N].
  - exists (false, 0). intros n. exists true. split; [apply modn_outputs; unfold modn_fun; cbn [fst snd];
      rewrite Nat.mod_1_r; reflexivity|split; auto].
  - exists (true, 0). intros n. exists false. split; [apply modn_outputs; unfold modn_fun; cbn [fst snd];
      rewrite Nat.mod_1_r; reflexivity|]. split; [discriminate|contradiction].
Qed.

(** ** MT128 *)
Theorem pointwise_not_universal :
  (forall g : nat -> bool, inhabited (BoolDec nat (fun n => g n = false))) /\
  ((forall g : nat -> bool, inhabited { b : bool | b = true <-> forall n, g n = false }) -> WLPO).
Proof.
  split.
  - intros g. constructor. exists (fun n => negb (g n)). intros n. apply negb_true_iff.
  - intros H g. destruct (H g) as [([|] & E)]; [left; apply E; reflexivity|right].
    intros Z. apply E in Z. discriminate Z.
Qed.

(** ** MT129 *)
Definition DecidesOn {M : Model} (V : nat -> Prop) (p : Prog M) (P : nat -> Prop) : Prop :=
  forall n, V n -> exists b, Outputs p n (bit b) /\ (b = true <-> P n).
Definition ComputableOn (M : Model) (V : nat -> Prop) (P : nat -> Prop) : Prop := exists p : Prog M, DecidesOn V p P.

Theorem decides_on_all (M : Model) (p : Prog M) P : DecidesOn (fun _ => True) p P <-> Decides p P.
Proof. split; intros H n; [exact (H n Logic.I)|intros _; exact (H n)]. Qed.

(** Any program, halting or not, can be run after a computable function. *)
Definition PreComposes (M : Model) : Prop :=
  forall f, ComputableFun M f -> forall q : Prog M, exists r : Prog M, forall n v, Outputs q (f n) v -> Outputs r n v.

Theorem on_transfer (M : Model) f (V V' P Q : nat -> Prop) :
  PreComposes M -> ComputableFun M f -> (forall n, V n -> V' (f n) /\ (P n <-> Q (f n))) ->
  ComputableOn M V' Q -> ComputableOn M V P.
Proof.
  intros C F R (q & H). destruct (C f F q) as (r & Hr). exists r. intros n Vn.
  destruct (R n Vn) as (V2 & E). destruct (H (f n) V2) as (b & O & Qb).
  exists b. split; [exact (Hr n _ O)|]. rewrite Qb. symmetry. exact E.
Qed.

Theorem par_precomposes : PreComposes parM.
Proof.
  intros f (p & F) q.
  assert (Ep : forall n, par_fun p n = f n) by (intros n; apply par_outputs, F).
  destruct p as [[a b]|].
  - exists (Some (par_fun q a, par_fun q b)). intros n v O. apply par_outputs in O. apply par_outputs.
    rewrite <- O, <- Ep. cbn. destruct (Nat.even n); reflexivity.
  - exists q. intros n v O. rewrite <- Ep in O. exact O.
Qed.

(** On the legal abstract values 0 and 1, "equals zero" is computable in
    [parM]; on all of [nat] it is not. *)
Theorem legal_domain_matters :
  ComputableOn parM (fun a => a < 2) (fun a => a = 0) /\ ~ Computable parM (fun a => a = 0).
Proof.
  split; [|exact (proj2 (proj2 (proj2 (proj2 reduction_must_compute))))].
  exists (Some (1, 0)). intros a L. exists (Nat.even a). split.
  - apply par_outputs. cbn. destruct (Nat.even a); reflexivity.
  - destruct a as [|[|a]]; [cbn; split; reflexivity|cbn; split; discriminate|lia].
Qed.

Theorem domain_matters :
  KerSufficient nat bool (fun a => a < 2) Nat.even (fun a => a = 0) /\
  ~ KerSufficient nat bool (fun _ => True) Nat.even (fun a => a = 0).
Proof.
  split.
  - intros [|[|x]] [|[|y]] Lx Ly E; try lia; try discriminate E; reflexivity.
  - intros K. pose proof (proj1 (K 0 2 Logic.I Logic.I eq_refl) eq_refl) as H. discriminate H.
Qed.

(** The positive reference instance: evenness through the parity
    abstraction, both steps inside [parM]. *)
Theorem even_transferred : ComputableOn parM (fun _ => True) Nat.Even.
Proof.
  apply (on_transfer parM (fun n => if Nat.even n then 0 else 1) _ (fun a => a < 2) _ (fun a => a = 0)
           par_precomposes).
  - exists (Some (0, 1)). intros n. apply par_outputs. reflexivity.
  - intros n _. destruct (Nat.even n) eqn:E.
    + split; [lia|]. split; [reflexivity|]. intros _. apply Nat.even_spec, E.
    + split; [lia|]. split; [|discriminate]. intros H. apply Nat.even_spec in H. congruence.
  - exact (proj1 legal_domain_matters).
Qed.

(** ** MT-F42 *)
Theorem modn_domain_total : forall x, DomT modnM modn_prog x.
Proof.
  intros [i k]. exists (modn_fun (modn_prog i) i). split; [|reflexivity].
  unfold modn_fun, bit. destruct (xorb _ _); lia.
Qed.

Theorem modn_image_total : forall a, exists x, DomT modnM modn_prog x /\ fst x = a.
Proof. intros a. exists (a, 0). split; [apply modn_domain_total|reflexivity]. Qed.

(** ** MT-F43: representatives at three levels *)
Definition Rep {X A} (W : X -> Prop) (alpha : X -> A) (rep : A -> X) : Prop :=
  forall x, W x -> W (rep (alpha x)) /\ alpha (rep (alpha x)) = alpha x.
Definition MathRep {X A} (W : X -> Prop) (alpha : X -> A) : Prop := exists rep, Rep W alpha rep.
Definition RepData {X A} (W : X -> Prop) (alpha : X -> A) : Type := { rep : A -> X | Rep W alpha rep }.
Definition ComputableRep (M : Model) (W : nat -> Prop) (alpha : nat -> nat) : Prop :=
  exists rep, ComputableFun M rep /\ Rep W alpha rep.

Theorem rep_data_math {X A} (W : X -> Prop) (alpha : X -> A) : RepData W alpha -> MathRep W alpha.
Proof. intros (rep & H). exists rep. exact H. Qed.

(** Three legal objects with three abstract values.  The model composes,
    the property has a computable total abstract decider, a
    representative function exists as data, and none is computable. *)
Definition W3 (x : nat) : Prop := x = 4 \/ x = 6 \/ x = 8.
Definition alpha3 (x : nat) : nat := Nat.div2 x - 2.

Definition rep3 : RepData W3 alpha3.
Proof. exists (fun a => 2 * a + 4). intros x [->|[->| ->]]; cbn; unfold W3; auto. Defined.

Theorem no_computable_rep :
  Composes parM /\
  (exists p : Prog parM, forall n, Outputs p n (bit true)) /\
  AbsDec nat nat W3 alpha3 (fun _ => True) (fun _ => true) /\
  inhabited (RepData W3 alpha3) /\ ~ ComputableRep parM W3 alpha3.
Proof.
  split; [exact par_composes|]. split.
  { exists (Some (1, 1)). intros n. apply par_outputs. cbn. destruct (Nat.even n); reflexivity. }
  split; [intros x _; split; auto|]. split; [constructor; exact rep3|].
  intros (rep & (p & C) & R).
  assert (E : forall a x, W3 x -> alpha3 x = a -> (forall y, W3 y -> alpha3 y = a -> y = x) -> rep a = x).
  { intros a x Wx Ex U. destruct (R x Wx) as (W' & E'). rewrite Ex in W', E'. exact (U _ W' E'). }
  assert (U : forall x y, W3 x -> W3 y -> alpha3 y = alpha3 x -> y = x).
  { intros x y [->|[->| ->]] [->|[->| ->]] H; cbn in H; lia. }
  assert (R0 : rep 0 = 4).
  { apply E; [left; reflexivity|reflexivity|]. intros y Wy Ey. apply U; [left; reflexivity|exact Wy|exact Ey]. }
  assert (R2 : rep 2 = 8).
  { apply E; [right; right; reflexivity|reflexivity|]. intros y Wy Ey.
    apply U; [right; right; reflexivity|exact Wy|exact Ey]. }
  pose proof (proj1 (par_outputs p 0 _) (C 0)) as P0.
  pose proof (proj1 (par_outputs p 2 _) (C 2)) as P2.
  rewrite R0 in P0. rewrite R2 in P2. destruct p as [[a b]|]; cbn in P0, P2; congruence.
Qed.

(** ** MT-F44 *)
(** With a composing model and a computable factor map the decider
    carries over. *)
Theorem refine_preserves (M : Model) (g alpha beta : nat -> nat) (QA : nat -> Prop) :
  Composes M -> ComputableFun M g -> (forall x, alpha x = g (beta x)) ->
  Computable M (fun x => QA (alpha x)) -> ComputableFun M beta -> Computable M (fun x => QA (g (beta x))).
Proof.
  intros _ _ F (p & H) _. exists p. intros n. destruct (H n) as (b & O & Q). exists b.
  split; [exact O|]. rewrite <- F. exact Q.
Qed.

(** The model composes and the finer abstraction (the identity) is
    computable; the coarser one has a computable predicate; only the
    factor map between them is not computable, and the finer predicate is
    not. *)
Theorem semantic_refinement_not_enough :
  let alpha := fun n => if n =? 0 then 0 else 1 in
  let beta := fun n : nat => n in
  Composes parM /\ ComputableFun parM beta /\
  (forall x y, beta x = beta y -> alpha x = alpha y) /\
  Computable parM Nat.Even /\ (forall n, Nat.Even (alpha n) <-> n = 0) /\
  ~ ComputableFun parM alpha /\ ~ Computable parM (fun b => b = 0).
Proof.
  intros alpha beta. destruct reduction_must_compute as (C & E & R & NF & NP).
  split; [exact C|]. split; [exists None; intros n; apply par_outputs; reflexivity|].
  split; [intros x y H; unfold beta in H; rewrite H; reflexivity|].
  split; [exact E|]. split; [intros n; symmetry; apply R|]. split; [exact NF|exact NP].
Qed.

(** ** MT-F46 *)
(** The transfer proper: from a computable predicate on the coarse
    abstract values and a computable factor map to the predicate on the
    fine ones.  ([refine_preserves] above starts from the composed
    predicate and only rewrites it.) *)
Theorem refine_computable (M : Model) (g : nat -> nat) (QA : nat -> Prop) :
  Composes M -> ComputableFun M g -> Computable M QA -> Computable M (fun b => QA (g b)).
Proof. intros C F H. exact (preserve M g (fun b => QA (g b)) QA C F (fun _ => iff_refl _) H). Qed.

Theorem refine_correct {X} (W : X -> Prop) (alpha beta : X -> nat) (g : nat -> nat) (Q : X -> Prop)
    (QA : nat -> Prop) :
  (forall x, W x -> alpha x = g (beta x)) -> (forall x, W x -> (Q x <-> QA (alpha x))) ->
  forall x, W x -> (Q x <-> QA (g (beta x))).
Proof. intros F H x Wx. rewrite <- (F x Wx). exact (H x Wx). Qed.

(** ** MT-F45 *)
Definition finite_uniform_data {I X} (eqI : forall i j : I, {i = j} + {i <> j}) (Q : I -> X -> Prop)
    (l : list I) :
  (forall i, In i l -> BoolDec X (Q i)) ->
  { D : I -> X -> bool | forall i, In i l -> forall x, D i x = true <-> Q i x }.
Proof.
  induction l as [|j l IH]; intros H.
  - exists (fun _ _ => true). intros i [].
  - destruct (IH (fun i Hi => H i (or_intror Hi))) as (D & HD).
    destruct (H j (or_introl eq_refl)) as (d & Hd).
    exists (fun i => if eqI i j then d else D i). intros i Hi x.
    destruct (eqI i j) as [->|N]; [apply Hd|]. apply HD. destruct Hi as [E|Hi]; [|exact Hi].
    exfalso. apply N. symmetry. exact E.
Defined.

Definition eq_dec_family (i : nat) : BoolDec nat (fun x => x = i).
Proof. exists (fun x => x =? i). intros x. apply Nat.eqb_eq. Defined.

Theorem finite_uniform_runs :
  let D := proj1_sig (finite_uniform_data Nat.eq_dec (fun i x => x = i) [2; 5] (fun i _ => eq_dec_family i)) in
  D 2 2 = true /\ D 5 2 = false /\ D 5 5 = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
