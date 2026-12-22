(** * MT132–MT137 (file MTSynth): from sufficiency to system deciders

    - MT132, bridges: [decidable_absdec] ([MTDecision.Decidable] is an
      abstract decider with the identity abstraction on valid codes),
      [obsrep_absdec].  ([MTDecision.Decidable D] is the correctness
      specification of a given function [D], not the existence of one.)
    - MT133: [object_dec] (a factorisation through the abstraction and
      decision data for the predicate on abstract values decide each
      legal object).
    - MT134: [system_dec] (with a uniform exact listing of the abstract
      values of each legal system, "every observation of the system is
      good" is decided; the observations of legal systems must lie in
      the research domain, hypothesis [Inside]).
    - MT135: three halting specifications, [Decides], [TotalOn],
      [DecidesOn]; [decides_totalon], [totalon_decideson], and both
      converses fail ([totalon_not_total], [decideson_not_totalon]).
    - MT136: [empty_domain_vacuous], [single_instance_computable],
      [NonTrivial], [single_not_nontrivial].
    - MT137: [equivalent_representations].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import PFLogic MTUniverse MTSemantics MTObservation MTDecision MTEffPres MTFinite MTComput MTRelDec.
Import ListNotations.

(** ** MT132 *)
Theorem decidable_absdec (U : Universe) (PS : ProfileSpace U) (SD : SecDef U) (pr : Pres U PS) D :
  Decidable SD pr D <-> AbsDec (Code pr) (Code pr) (Valid pr) (fun x => x) (SafeCode SD) D.
Proof. split; intros H x V; exact (H x V). Qed.

Theorem obsrep_absdec {X A} (alpha : X -> A) (Q : X -> Prop) (r : ObsRep alpha Q) :
  AbsDec X A (fun _ => True) alpha Q (proj1_sig r).
Proof. intros x _. symmetry. exact (proj2_sig r x). Qed.

(** ** MT133 *)
Definition object_dec {X A} (W : X -> Prop) (alpha : X -> A) (Q : X -> Prop) (QA : A -> Prop)
    (F : forall x, W x -> (Q x <-> QA (alpha x))) (d : BoolDec A QA) :
  { e : A -> bool | AbsDec X A W alpha Q e }.
Proof.
  destruct d as (d & H). exists d. intros x Wx. rewrite H. symmetry. exact (F x Wx).
Defined.

(** ** MT134 *)
Section System.
  Variables (S X A : Type) (Dom : S -> Prop) (Obs : S -> X -> Prop) (W : X -> Prop)
    (alpha : X -> A) (Q : X -> Prop).
  Hypothesis Inside : forall s, Dom s -> forall x, Obs s x -> W x.

  Definition system_dec (d : A -> bool) (H : AbsDec X A W alpha Q d) (values : S -> list A)
      (V : forall s, Dom s -> forall a, In a (values s) <-> image alpha (Obs s) a) :
    { D : S -> bool | forall s, Dom s -> (D s = true <-> forall x, Obs s x -> Q x) }.
  Proof.
    exists (fun s => forallb d (values s)). intros s Ds. rewrite forallb_forall. split.
    - intros F x O. apply (H x (Inside s Ds x O)), F, (V s Ds). exists x. auto.
    - intros F a I. apply (V s Ds) in I. destruct I as (x & O & <-).
      apply (H x (Inside s Ds x O)), F, O.
  Defined.
End System.

(** A closed instance: a system is a bound, its observations are the
    numbers up to it, the abstraction is parity and the property is
    evenness.  The decider answers whether every number up to the bound
    is even. *)
Definition parity_values (s : nat) : list bool := match s with 0 => [true] | S _ => [true; false] end.

Theorem parity_values_exact s a :
  In a (parity_values s) <-> image Nat.even (fun x => x <= s) a.
Proof.
  unfold image. split.
  - destruct s as [|s]; cbn.
    + intros [<-|[]]. exists 0. split; [lia|reflexivity].
    + intros [<-|[<-|[]]]; [exists 0|exists 1]; split; try lia; reflexivity.
  - intros (x & L & <-). destruct s as [|s].
    + assert (x = 0) as -> by lia. left. reflexivity.
    + destruct (Nat.even x); cbn; auto.
Qed.

Definition all_even_dec : { D : nat -> bool | forall s, True -> (D s = true <-> forall x, x <= s -> Nat.even x = true) }.
Proof.
  apply (system_dec nat nat bool (fun _ => True) (fun s x => x <= s) (fun _ => True) Nat.even
           (fun x => Nat.even x = true) (fun _ _ _ _ => Logic.I) (fun b => b) (fun _ _ => iff_refl _)
           parity_values (fun s _ a => parity_values_exact s a)).
Defined.

Theorem all_even_runs : proj1_sig all_even_dec 0 = true /\ proj1_sig all_even_dec 3 = false.
Proof. split; vm_compute; reflexivity. Qed.

(** ** MT135 *)
(** Halts everywhere, correct on the legal inputs. *)
Definition TotalOn {M : Model} (V : nat -> Prop) (p : Prog M) (P : nat -> Prop) : Prop :=
  (forall n, exists b, Outputs p n (bit b)) /\ DecidesOn V p P.

Theorem decides_totalon (M : Model) V (p : Prog M) P : Decides p P -> TotalOn V p P.
Proof.
  intros H. split; [intros n; destruct (H n) as (b & O & _); exists b; exact O|intros n _; exact (H n)].
Qed.

Theorem totalon_decideson (M : Model) V (p : Prog M) P : TotalOn V p P -> DecidesOn V p P.
Proof. intros (_ & H). exact H. Qed.

(** Some program halts everywhere and is right on the legal inputs, while
    no program is right everywhere. *)
Theorem totalon_not_total :
  (exists p : Prog modM, TotalOn (fun n => n = 0) p (fun n => n = 0)) /\ ~ Computable modM (fun n => n = 0).
Proof.
  split; [|exact (proj2 mod_not_computable)]. exists 0. split.
  - intros n. exists true. apply mod_outputs. rewrite Nat.mod_1_r. reflexivity.
  - intros n ->. exists true. split; [apply mod_outputs; reflexivity|split; reflexivity].
Qed.

(** A model with one program, which answers only on input 0. *)
Definition partM : Model.
Proof.
  refine (Build_Model unit (fun _ n _ => if n =? 0 then Some 1 else None) _). intros p n k k' v H _. exact H.
Defined.

Theorem decideson_not_totalon :
  ComputableOn partM (fun n => n = 0) (fun _ => True) /\
  ~ exists p : Prog partM, TotalOn (fun n => n = 0) p (fun _ => True).
Proof.
  split.
  - exists tt. intros n ->. exists true. split; [exists 0; reflexivity|split; auto].
  - intros (p & T & _). destruct (T 1) as (b & (k & E)). discriminate E.
Qed.

(** ** MT136: what a small domain does not show *)
Theorem empty_domain_vacuous (M : Model) (p : Prog M) P : DecidesOn (fun _ => False) p P.
Proof. intros n []. Qed.

Theorem single_instance_computable (n : nat) (P : nat -> Prop) :
  P n \/ ~ P n -> ComputableOn modnM (eq n) P.
Proof.
  intros [H|H].
  - exists (false, 0). intros m <-. exists true. split; [|split; auto].
    apply modn_outputs. unfold modn_fun. cbn [fst snd]. rewrite Nat.mod_1_r. reflexivity.
  - exists (true, 0). intros m <-. exists false. split; [|split; [discriminate|contradiction]].
    apply modn_outputs. unfold modn_fun. cbn [fst snd]. rewrite Nat.mod_1_r. reflexivity.
Qed.

(** The domain exhibits both truth values. *)
Definition NonTrivial (V P : nat -> Prop) : Prop := (exists n, V n /\ P n) /\ (exists n, V n /\ ~ P n).

Theorem single_not_nontrivial n P : ~ NonTrivial (eq n) P.
Proof. intros ((a & <- & H) & (b & <- & N)). exact (N H). Qed.

(** ** MT137 *)
Theorem equivalent_representations (M : Model) (f g : nat -> nat) (V1 V2 P1 P2 : nat -> Prop) :
  PreComposes M -> ComputableFun M f -> ComputableFun M g ->
  (forall n, V1 n -> V2 (f n) /\ (P1 n <-> P2 (f n))) ->
  (forall m, V2 m -> V1 (g m) /\ (P2 m <-> P1 (g m))) ->
  (ComputableOn M V1 P1 <-> ComputableOn M V2 P2).
Proof.
  intros C F G A B. split.
  - exact (on_transfer M g V2 V1 P2 P1 C G B).
  - exact (on_transfer M f V1 V2 P1 P2 C F A).
Qed.
