(* PF05: proof status vs semantic truth.

   Three levels are kept apart:
   - object language: a proof system [PSys] with formulas [Form], proof
     objects [Prf] and the relation [proves]; [Provable S φ] is a
     statement *about* that system;
   - metalogic: Rocq propositions.  [Sem S φ] (and [Safe M P] from
     PFTrace) is what a formula means; [Provable S φ] is also a Rocq
     proposition, but about derivations, not about the meaning;
   - execution of the proof assistant: not modelled.  The only model of a
     proof *attempt* is a fuel-bounded [search]; a Rocq tactic failing on
     some goal is outside this theory and supports no conclusion here.

   Four notions, and their separations (all in this file):
     proof failure     search n φ = None for some n
     unprovability     ¬ Provable S φ
     semantic falsity  ¬ Sem S φ
     provable negation Provable S (neg φ)
   Valid implications (sound system):
     provable negation ⇒ semantic falsity ⇒ unprovability
     unprovability ⇒ failure at every fuel (search sound)
   None of these reverses in general (counterexamples below).  They
   coincide under: Sound+Complete (unprovability ⇔ falsity),
   Sound+NegComplete (all three of the last notions coincide), and
   SearchSound+SearchComplete (failure at every fuel ⇔ unprovability). *)

From FvHttp Require Import PFTrace PFLogic PFDual.

Record PSys := {
  Form : Type;
  neg : Form -> Form;
  Prf : Type;
  proves : Prf -> Form -> Prop;
  Sem : Form -> Prop;
  sem_neg : forall φ, Sem (neg φ) <-> ~ Sem φ
}.

Arguments neg {_} _.
Arguments proves {_} _ _.
Arguments Sem {_} _.

Definition Provable (S : PSys) (φ : Form S) : Prop := exists p : Prf S, proves p φ.

Definition Sound (S : PSys) : Prop := forall φ, Provable S φ -> Sem φ.
Definition Complete (S : PSys) : Prop := forall φ, Sem φ -> Provable S φ.
Definition NegComplete (S : PSys) : Prop :=
  forall φ, Provable S φ \/ Provable S (neg φ).

(* A proof attempt: search with fuel n. *)
Definition Search (S : PSys) := nat -> Form S -> option (Prf S).

Definition SearchSound (S : PSys) (search : Search S) : Prop :=
  forall n φ p, search n φ = Some p -> proves p φ.
Definition SearchComplete (S : PSys) (search : Search S) : Prop :=
  forall φ, Provable S φ -> exists n p, search n φ = Some p.

(* ------------------------------------------------------------------ *)
(* 1–2. Implications valid in any sound system.                         *)

(* PF05: soundness ⇒ provable negation implies semantic falsity. *)
Theorem sound_neg_false : forall S φ,
  Sound S -> Provable S (neg φ) -> ~ Sem φ.
Proof. intros S φ Hs Hp; apply (sem_neg S φ), Hs, Hp. Qed.

(* PF05: soundness ⇒ consistency: provable negation implies unprovability. *)
Theorem sound_consistent : forall S φ,
  Sound S -> Provable S (neg φ) -> ~ Provable S φ.
Proof. intros S φ Hs Hn Hp; exact (sound_neg_false S φ Hs Hn (Hs φ Hp)). Qed.

(* PF05: soundness ⇒ semantic falsity implies unprovability. *)
Theorem sound_false_unprovable : forall S φ,
  Sound S -> ~ Sem φ -> ~ Provable S φ.
Proof. intros S φ Hs Hf Hp; exact (Hf (Hs φ Hp)). Qed.

(* PF05: a sound search fails at every fuel on an unprovable formula. *)
Theorem unprovable_search_fails : forall S (search : Search S) φ,
  SearchSound S search -> ~ Provable S φ -> forall n, search n φ = None.
Proof.
  intros S search φ Hs Hu n; destruct (search n φ) as [p|] eqn:E; [|reflexivity].
  exfalso; apply Hu; exists p; exact (Hs n φ p E).
Qed.

(* ------------------------------------------------------------------ *)
(* 3. Separations: one small sound system shows all three gaps.         *)

(* Formulas: (polarity, atom); every atom is true; only (true,0) has a
   proof.  sem_neg holds because the meaning is bool-valued. *)
Definition toy_sem (φ : bool * nat) : Prop := fst φ = true.

Lemma toy_sem_neg : forall φ : bool * nat,
  toy_sem (negb (fst φ), snd φ) <-> ~ toy_sem φ.
Proof.
  intros [b n]; unfold toy_sem; simpl; destruct b; simpl; split; intro H.
  - discriminate H.
  - contradiction (H eq_refl).
  - intro H'; discriminate H'.
  - reflexivity.
Qed.

Definition toy : PSys := {|
  Form := bool * nat;
  neg := fun φ => (negb (fst φ), snd φ);
  Prf := unit;
  proves := fun _ φ => φ = (true, 0);
  Sem := toy_sem;
  sem_neg := toy_sem_neg
|}.

(* PF05: the toy system is sound. *)
Theorem toy_sound : Sound toy.
Proof. intros φ [p H]; simpl in H; subst φ; reflexivity. Qed.

(* PF05: in the toy system, exactly (true,0) is provable. *)
Lemma toy_provable_iff : forall φ, Provable toy φ <-> φ = (true, 0).
Proof. intro φ; split; [intros [p H]; exact H | intro H; exists tt; exact H]. Qed.

(* A search that needs fuel 1 before it finds anything. *)
Definition toy_search : Search toy := fun n φ =>
  match n, φ with
  | S _, (true, 0) => Some tt
  | _, _ => None
  end.

(* PF05: toy_search is sound. *)
Theorem toy_search_sound : SearchSound toy toy_search.
Proof.
  intros [|n] [[|] [|m]] p H; simpl in H; try discriminate; reflexivity.
Qed.

(* PF05: toy_search is complete. *)
Theorem toy_search_complete : SearchComplete toy toy_search.
Proof.
  intros φ Hp; apply toy_provable_iff in Hp; subst; exists 1, tt; reflexivity.
Qed.

(* PF05: proof failure ≠ unprovability: a sound and complete search fails
   at fuel 0 on a provable formula. *)
Theorem failure_not_unprovability :
  toy_search 0 (true, 0) = None /\ Provable toy (true, 0).
Proof. split; [reflexivity | exists tt; reflexivity]. Qed.

(* PF05: unprovability ≠ falsity: a sound system with a true, unprovable formula. *)
Theorem unprovable_not_false :
  Sound toy /\ ~ Provable toy (true, 1) /\ @Sem toy (true, 1).
Proof.
  split; [exact toy_sound | split; [|reflexivity]].
  intro H; apply toy_provable_iff in H; discriminate.
Qed.

(* PF05: falsity ≠ provable negation: a sound system with a false formula
   whose negation is not provable. *)
Theorem false_not_neg_provable :
  Sound toy /\ ~ @Sem toy (false, 1) /\ ~ Provable toy (@neg toy (false, 1)).
Proof.
  split; [exact toy_sound | split].
  - intro H; discriminate H.
  - intro H; apply toy_provable_iff in H; discriminate.
Qed.

(* PF05: the toy system is neither complete nor negation complete. *)
Theorem toy_incomplete : ~ Complete toy /\ ~ NegComplete toy.
Proof.
  split.
  - intro Hc; destruct (proj2 (proj2 unprovable_not_false)) as [];
      apply (proj1 (proj2 unprovable_not_false)), Hc; reflexivity.
  - intro Hn; destruct (Hn (true, 1)) as [H|H]; apply toy_provable_iff in H; discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* 4. Coincidences.                                                     *)

(* PF05: Sound+Complete ⇒ provability ⇔ truth. *)
Theorem sound_complete_iff : forall S φ,
  Sound S -> Complete S -> (Provable S φ <-> Sem φ).
Proof. intros S φ Hs Hc; split; [apply Hs | apply Hc]. Qed.

(* PF05: Sound+Complete ⇒ unprovability ⇔ falsity. *)
Theorem sound_complete_unprovable_iff : forall S φ,
  Sound S -> Complete S -> (~ Provable S φ <-> ~ Sem φ).
Proof.
  intros S φ Hs Hc; split; intros H1 H2; apply H1; [apply Hc | apply Hs]; exact H2.
Qed.

(* PF05: Sound+Complete ⇒ falsity ⇔ provable negation. *)
Theorem sound_complete_false_iff_neg : forall S φ,
  Sound S -> Complete S -> (~ Sem φ <-> Provable S (neg φ)).
Proof.
  intros S φ Hs Hc; split.
  - intro H; apply Hc, (sem_neg S φ), H.
  - apply sound_neg_false, Hs.
Qed.

(* PF05: NegComplete alone ⇒ unprovability implies provable negation. *)
Theorem negcomplete_unprovable_neg : forall S φ,
  NegComplete S -> ~ Provable S φ -> Provable S (neg φ).
Proof. intros S φ Hn Hu; destruct (Hn φ) as [H|H]; [contradiction (Hu H) | exact H]. Qed.

(* PF05: Sound+NegComplete ⇒ falsity ⇔ provable negation. *)
Theorem sound_negcomplete_false_iff_neg : forall S φ,
  Sound S -> NegComplete S -> (~ Sem φ <-> Provable S (neg φ)).
Proof.
  intros S φ Hs Hn; split.
  - intro Hf; apply negcomplete_unprovable_neg; [exact Hn|].
    apply sound_false_unprovable; assumption.
  - apply sound_neg_false, Hs.
Qed.

(* PF05: Sound+NegComplete ⇒ complete. *)
Theorem sound_negcomplete_complete : forall S,
  Sound S -> NegComplete S -> Complete S.
Proof.
  intros S Hs Hn φ Ht; destruct (Hn φ) as [H|H]; [exact H|].
  contradiction (sound_neg_false S φ Hs H Ht).
Qed.

(* PF05: Sound+NegComplete ⇒ every formula's meaning is decidable. *)
Theorem sound_negcomplete_sem_dec : forall S,
  Sound S -> NegComplete S -> forall φ : Form S, Dec (Sem φ).
Proof.
  intros S Hs Hn φ; destruct (Hn φ) as [H|H];
    [left; apply Hs, H | right; apply sound_neg_false; assumption].
Qed.

(* PF05: Sound+NegComplete ⇒ the four notions except failure coincide. *)
Theorem sound_negcomplete_coincide : forall S φ,
  Sound S -> NegComplete S ->
  (~ Provable S φ <-> ~ Sem φ) /\ (~ Sem φ <-> Provable S (neg φ)).
Proof.
  intros S φ Hs Hn; split.
  - apply sound_complete_unprovable_iff; [exact Hs | apply sound_negcomplete_complete; assumption].
  - apply sound_negcomplete_false_iff_neg; assumption.
Qed.

(* PF05: Sound+Complete gives NegComplete exactly when meaning is decidable. *)
Theorem sound_complete_negcomplete_iff_dec : forall S,
  Sound S -> Complete S -> (NegComplete S <-> forall φ : Form S, Dec (Sem φ)).
Proof.
  intros S Hs Hc; split.
  - apply sound_negcomplete_sem_dec, Hs.
  - intros Hd φ; destruct (Hd φ) as [H|H];
      [left; apply Hc, H | right; apply Hc, (sem_neg S φ), H].
Qed.

(* PF05: sound search: success implies provability. *)
Theorem search_success_provable : forall S (search : Search S) φ,
  SearchSound S search -> (exists n p, search n φ = Some p) -> Provable S φ.
Proof. intros S search φ Hs [n [p H]]; exists p; exact (Hs n φ p H). Qed.

(* PF05: sound+complete search: success at some fuel ⇔ provability. *)
Theorem search_success_iff : forall S (search : Search S) φ,
  SearchSound S search -> SearchComplete S search ->
  ((exists n p, search n φ = Some p) <-> Provable S φ).
Proof.
  intros S search φ Hs Hc; split; [apply search_success_provable, Hs | apply Hc].
Qed.

(* PF05: sound+complete search: failure at every fuel ⇔ unprovability. *)
Theorem search_fail_all_iff : forall S (search : Search S) φ,
  SearchSound S search -> SearchComplete S search ->
  ((forall n, search n φ = None) <-> ~ Provable S φ).
Proof.
  intros S search φ Hs Hc; split.
  - intros Hf Hp; destruct (Hc φ Hp) as [n [p H]]; rewrite Hf in H; discriminate.
  - apply unprovable_search_fails, Hs.
Qed.

(* PF05: failure at one fuel never gives unprovability in general, even
   for a sound and complete search. *)
Theorem single_failure_not_unprovable :
  ~ (forall (S : PSys) (search : Search S) φ n,
       SearchSound S search -> SearchComplete S search ->
       search n φ = None -> ~ Provable S φ).
Proof.
  intro H; apply (H toy toy_search (true, 0) 0 toy_search_sound toy_search_complete);
    apply failure_not_unprovability.
Qed.

(* ------------------------------------------------------------------ *)
(* 5. Connection to PFTrace: formulas about Safe.                       *)

(* Safety formulas for a fixed class (M i, P i), with a negation former. *)
Inductive SForm (I : Type) : Type :=
| SAt : I -> SForm I
| SNeg : SForm I -> SForm I.

Arguments SAt {I} _.
Arguments SNeg {I} _.

Fixpoint ssem {I : Type} (M : I -> Sys) (P : forall i, Prop_on (M i)) (φ : SForm I) : Prop :=
  match φ with
  | SAt i => Safe (M i) (P i)
  | SNeg ψ => ~ ssem M P ψ
  end.

(* A proof system over the safety formulas of a class, with any proof
   objects and any derivation relation. *)
Definition safety_psys (I : Type) (M : I -> Sys) (P : forall i, Prop_on (M i))
  (Pr : Type) (pr : Pr -> SForm I -> Prop) : PSys := {|
  Form := SForm I;
  neg := SNeg;
  Prf := Pr;
  proves := pr;
  Sem := ssem M P;
  sem_neg := fun φ => iff_refl _
|}.

(* PF05: sound + provable ¬Safe(M i) ⇒ ¬Safe(M i) (only ¬Safe: Violation
   further needs the PF04 conditions). *)
Theorem safety_neg_provable_not_safe : forall I M P Pr pr i,
  Sound (safety_psys I M P Pr pr) ->
  Provable (safety_psys I M P Pr pr) (SNeg (SAt i)) -> ~ Safe (M i) (P i).
Proof. intros I M P Pr pr i Hs Hp; exact (Hs _ Hp). Qed.

(* PF05: sound + provable ¬Safe(M i) + DNE ⇒ Violation (M i). *)
Theorem safety_neg_provable_violation : forall (D : DNE) I M P Pr pr i,
  Sound (safety_psys I M P Pr pr) ->
  Provable (safety_psys I M P Pr pr) (SNeg (SAt i)) -> Violation (M i) (P i).
Proof.
  intros D I M P Pr pr i Hs Hp.
  apply (proj2 calib_not_safe_violation_dne D).
  exact (safety_neg_provable_not_safe I M P Pr pr i Hs Hp).
Qed.

(* Concrete class: one system, safe (PFTrace.safe_inhabited); a proof
   system with no proofs at all (vacuously sound); a search that always
   fails. *)
Definition one_M (_ : unit) : Sys := nat_sys (fun n => n = 0).
Definition one_P (i : unit) : Prop_on (one_M i) := fun n => n < 1.
Definition empty_psys : PSys := safety_psys unit one_M one_P Empty_set (fun _ _ => True).
Definition fail_search : Search empty_psys := fun _ _ => None.

(* PF05: the empty proof system is sound and its search is sound and complete. *)
Theorem empty_psys_sound :
  Sound empty_psys /\ SearchSound empty_psys fail_search /\ SearchComplete empty_psys fail_search.
Proof.
  split; [|split].
  - intros φ [[] _].
  - intros n φ p H; discriminate.
  - intros φ [[] _].
Qed.

(* PF05: proof failure on Safe(M) at every fuel, Safe(M) unprovable, yet
   no Violation (in fact Safe). *)
Theorem unprovable_safe_not_violation :
  Sound empty_psys /\
  (forall n, fail_search n (SAt tt) = None) /\
  ~ Provable empty_psys (SAt tt) /\
  Safe (one_M tt) (one_P tt) /\ ~ Violation (one_M tt) (one_P tt).
Proof.
  split; [apply empty_psys_sound|split; [reflexivity|split; [intros [[] _]|]]].
  split; [exact safe_inhabited | apply safe_not_violation, safe_inhabited].
Qed.

(* PF05: in a sound system, unprovability of Safe does not imply Violation. *)
Theorem unprovable_safe_not_implies_violation :
  ~ (forall (I : Type) M P Pr pr (i : I),
       Sound (safety_psys I M P Pr pr) ->
       ~ Provable (safety_psys I M P Pr pr) (SAt i) -> Violation (M i) (P i)).
Proof.
  intro H.
  destruct unprovable_safe_not_violation as [Hs [_ [Hu [_ Hv]]]].
  exact (Hv (H unit one_M one_P Empty_set (fun _ _ => True) tt Hs Hu)).
Qed.
