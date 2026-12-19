(* PF09: three-valued verification results (Safe, Violated, Unknown).

   A verdict is the output of a verifier, not a truth value.  VUnknown
   records only that no conclusion was reached; it is never read as
   "unsafe" (the theorems below show it carries no information about
   the system).  No axiom is used; LEM appears as an explicit hypothesis
   in the one place it is needed. *)

From Stdlib Require Import Arith Lia.
From FvHttp Require Import PFTrace PFLogic PFDecide.

Inductive Verdict := VSafe | VViolated | VUnknown.

Definition verdict_eq_dec : forall a b : Verdict, {a = b} + {a <> b}.
Proof. decide equality. Defined.

(* ------------------------------------------------------------------ *)
(* Soundness and completeness of a verifier on a family.               *)

Definition VSound (F : Fam) (ver : Idx F -> Verdict) : Prop :=
  forall i, (ver i = VSafe -> FSafe F i) /\ (ver i = VViolated -> FViol F i).

Definition VComplete (F : Fam) (ver : Idx F -> Verdict) : Prop :=
  forall i, (FSafe F i -> ver i = VSafe) /\ (FViol F i -> ver i = VViolated).

(* PF09: a sound verifier never says VSafe on a violating member. *)
Theorem vsound_no_safe_on_viol : forall F ver,
  VSound F ver -> forall i, FViol F i -> ver i <> VSafe.
Proof. intros F ver H i Hv E; exact (violation_not_safe _ _ Hv (proj1 (H i) E)). Qed.

(* PF09: a sound verifier never says VViolated on a safe member. *)
Theorem vsound_no_viol_on_safe : forall F ver,
  VSound F ver -> forall i, FSafe F i -> ver i <> VViolated.
Proof. intros F ver H i Hs E; exact (safe_not_violation _ _ Hs (proj2 (H i) E)). Qed.

(* PF09: a definite answer of a sound verifier settles Safe ∨ Violation. *)
Theorem vsound_definite : forall F ver,
  VSound F ver -> forall i, ver i <> VUnknown -> FSafe F i \/ FViol F i.
Proof.
  intros F ver H i Hn; destruct (ver i) eqn:E.
  - left; apply (proj1 (H i)), E.
  - right; apply (proj2 (H i)), E.
  - contradiction.
Qed.

(* ------------------------------------------------------------------ *)
(* VUnknown is uninformative.                                           *)

(* PF09: the constant-VUnknown verifier is sound on every family. *)
Theorem const_unknown_sound : forall F, VSound F (fun _ => VUnknown).
Proof. intros F i; split; discriminate. Qed.

(* PF09: a sound verifier may answer VUnknown on a safe and on a violating
   system alike. *)
Theorem unknown_on_both :
  exists (F : Fam) (ver : Idx F -> Verdict) (i j : Idx F),
    VSound F ver /\ ver i = VUnknown /\ ver j = VUnknown /\
    FSafe F i /\ FViol F j.
Proof.
  exists two_fam, (fun _ => VUnknown), true, false.
  split; [apply const_unknown_sound|].
  split; [reflexivity|]; split; [reflexivity|].
  split; [apply two_fam_safe | apply two_fam_viol].
Qed.

(* PF09: VUnknown from a sound verifier does not imply ¬Safe. *)
Theorem unknown_not_imp_not_safe :
  ~ (forall F ver i, VSound F ver -> ver i = VUnknown -> ~ FSafe F i).
Proof.
  intros H; destruct unknown_on_both as [F [ver [i [j [Hs [Ei [_ [Hi _]]]]]]]].
  exact (H F ver i Hs Ei Hi).
Qed.

(* PF09: VUnknown from a sound verifier does not imply Violation. *)
Theorem unknown_not_imp_viol :
  ~ (forall F ver i, VSound F ver -> ver i = VUnknown -> FViol F i).
Proof.
  intros H; destruct unknown_on_both as [F [ver [i [j [Hs [Ei [_ [Hi _]]]]]]]].
  exact (violation_not_safe _ _ (H F ver i Hs Ei) Hi).
Qed.

(* PF09: VUnknown from a sound verifier does not imply Safe. *)
Theorem unknown_not_imp_safe :
  ~ (forall F ver i, VSound F ver -> ver i = VUnknown -> FSafe F i).
Proof.
  intros H; destruct unknown_on_both as [F [ver [i [j [Hs [_ [Ej [_ Hj]]]]]]]].
  exact (violation_not_safe _ _ Hj (H F ver j Hs Ej)).
Qed.

(* ------------------------------------------------------------------ *)
(* Information order: VUnknown below VSafe and VViolated.              *)

Definition vle (a b : Verdict) : Prop := a = VUnknown \/ a = b.

(* PF09: vle is reflexive. *)
Theorem vle_refl : forall a, vle a a.
Proof. right; reflexivity. Qed.

(* PF09: vle is transitive. *)
Theorem vle_trans : forall a b c, vle a b -> vle b c -> vle a c.
Proof. intros a b c [H|H] [H'|H']; subst; unfold vle; auto. Qed.

(* PF09: vle is antisymmetric. *)
Theorem vle_antisym : forall a b, vle a b -> vle b a -> a = b.
Proof. intros a b [H|H] [H'|H']; subst; auto. Qed.

(* PF09: VUnknown is the least element. *)
Theorem vle_unknown_bot : forall a, vle VUnknown a.
Proof. left; reflexivity. Qed.

(* PF09: VSafe and VViolated are incomparable. *)
Theorem vle_safe_viol_incomparable : ~ vle VSafe VViolated /\ ~ vle VViolated VSafe.
Proof. split; intros [H|H]; discriminate. Qed.

(* PF09: lowering verdicts (toward VUnknown) preserves soundness. *)
Theorem vsound_lower : forall F ver ver',
  VSound F ver -> (forall i, vle (ver' i) (ver i)) -> VSound F ver'.
Proof.
  intros F ver ver' H Hle i; destruct (Hle i) as [E|E]; rewrite E;
    [split; discriminate | exact (H i)].
Qed.

(* Two verdicts conflict when one is VSafe and the other VViolated. *)
Definition vconflict (a b : Verdict) : Prop :=
  (a = VSafe /\ b = VViolated) \/ (a = VViolated /\ b = VSafe).

(* PF09: two sound verifiers never conflict. *)
Theorem vsound_no_conflict : forall F v1 v2,
  VSound F v1 -> VSound F v2 -> forall i, ~ vconflict (v1 i) (v2 i).
Proof.
  intros F v1 v2 H1 H2 i [[A B]|[A B]].
  - exact (vsound_no_viol_on_safe F v2 H2 i (proj1 (H1 i) A) B).
  - exact (vsound_no_safe_on_viol F v2 H2 i (proj2 (H1 i) A) B).
Qed.

(* Join: take the more informative verdict (left-biased on a conflict,
   which cannot arise between sound verifiers). *)
Definition vjoin (a b : Verdict) : Verdict :=
  match a with VUnknown => b | _ => a end.

(* PF09: the join of two sound verifiers is sound. *)
Theorem vjoin_sound : forall F v1 v2,
  VSound F v1 -> VSound F v2 -> VSound F (fun i => vjoin (v1 i) (v2 i)).
Proof.
  intros F v1 v2 H1 H2 i; unfold vjoin; destruct (H1 i) as [A B];
    destruct (v1 i); [split; auto; discriminate | split; auto; discriminate | exact (H2 i)].
Qed.

(* PF09: without a conflict the join is an upper bound of both. *)
Theorem vjoin_upper : forall a b,
  ~ vconflict a b -> vle a (vjoin a b) /\ vle b (vjoin a b).
Proof.
  intros a b Hc; destruct a, b; unfold vle, vjoin; simpl; auto;
    exfalso; apply Hc; unfold vconflict; auto.
Qed.

(* PF09: for sound verifiers the join is pointwise an upper bound. *)
Theorem vjoin_sound_upper : forall F v1 v2,
  VSound F v1 -> VSound F v2 -> forall i,
  vle (v1 i) (vjoin (v1 i) (v2 i)) /\ vle (v2 i) (vjoin (v1 i) (v2 i)).
Proof. intros F v1 v2 H1 H2 i; apply vjoin_upper, (vsound_no_conflict F v1 v2 H1 H2 i). Qed.

(* ------------------------------------------------------------------ *)
(* Completeness for three-valued verifiers.                            *)

(* PF09: Sound + Complete ⇒ each verdict means exactly its semantic case. *)
Theorem vsound_complete_iff : forall F ver,
  VSound F ver -> VComplete F ver -> forall i,
  (ver i = VSafe <-> FSafe F i) /\
  (ver i = VViolated <-> FViol F i) /\
  (ver i = VUnknown <-> ~ FSafe F i /\ ~ FViol F i).
Proof.
  intros F ver Hs Hc i; split; [|split].
  - split; [apply (proj1 (Hs i)) | apply (proj1 (Hc i))].
  - split; [apply (proj2 (Hs i)) | apply (proj2 (Hc i))].
  - split.
    + intros E; split; intro H;
        [rewrite (proj1 (Hc i) H) in E | rewrite (proj2 (Hc i) H) in E]; discriminate.
    + intros [A B]; destruct (ver i) eqn:E; auto.
      * contradiction (A (proj1 (Hs i) E)).
      * contradiction (B (proj2 (Hs i) E)).
Qed.

(* PF09: Sound + Complete ⇒ (ver i ≠ VUnknown ↔ Safe ∨ Violation),
   constructively. *)
Theorem vsound_complete_definite_iff : forall F ver,
  VSound F ver -> VComplete F ver -> forall i,
  ver i <> VUnknown <-> FSafe F i \/ FViol F i.
Proof.
  intros F ver Hs Hc i; split; [apply vsound_definite, Hs|].
  intros [H|H]; [rewrite (proj1 (Hc i) H) | rewrite (proj2 (Hc i) H)]; discriminate.
Qed.

(* PF09: under LEM (explicit) every system is Safe or Violated. *)
Lemma lem_safe_or_viol : LEM -> forall M P, Safe M P \/ Violation M P.
Proof.
  intros XM M P; destruct (XM (Violation M P)) as [H|H]; [right; exact H | left].
  intros t Ha; destruct (XM (P t)) as [Hp|Hp]; [exact Hp|].
  exfalso; apply H; exists t; auto.
Qed.

(* PF09: Sound + Complete with LEM (explicit) ⇒ VUnknown never occurs. *)
Theorem vsound_complete_lem_no_unknown : forall F ver,
  LEM -> VSound F ver -> VComplete F ver -> forall i, ver i <> VUnknown.
Proof.
  intros F ver XM Hs Hc i; apply (vsound_complete_definite_iff F ver Hs Hc i).
  apply lem_safe_or_viol, XM.
Qed.

(* PF09: Sound + Complete ⇒ VUnknown is never provably present:
   ver i = VUnknown is refutable as soon as Safe ∨ Violation is known. *)
Theorem vsound_complete_unknown_nn : forall F ver,
  VSound F ver -> VComplete F ver -> forall i,
  ver i = VUnknown -> ~ (FSafe F i \/ FViol F i).
Proof.
  intros F ver Hs Hc i E H; exact (proj2 (vsound_complete_definite_iff F ver Hs Hc i) H E).
Qed.

(* PF09: a total boolean decider sound in both directions yields a sound
   and complete verifier. *)
Definition of_bool (b : bool) : Verdict := if b then VSafe else VViolated.

Theorem of_bool_sound_complete : forall F d,
  SoundSafe F d -> SoundViol F d ->
  VSound F (fun i => of_bool (d i)) /\ VComplete F (fun i => of_bool (d i)).
Proof.
  intros F d Hs Hv; destruct (sound_both_complete F d Hs Hv) as [Cs Cv]; split; intro i;
    unfold of_bool; split; intro H.
  - destruct (d i) eqn:E; [apply Hs, E | discriminate].
  - destruct (d i) eqn:E; [discriminate | apply Hv, E].
  - rewrite (Cs i H); reflexivity.
  - rewrite (Cv i H); reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Verdicts of a fuel-based procedure.                                  *)

Definition vat {F : Fam} (v : nat -> Idx F -> option bool) (n : nat) (i : Idx F)
  : Verdict :=
  match v n i with
  | Some true => VSafe
  | Some false => VViolated
  | None => VUnknown
  end.

(* PF09: soundness of the procedure transfers to its verdict at any fuel. *)
Theorem vat_sound : forall F v,
  VSoundSafe F v -> VSoundViol F v -> forall n, VSound F (vat v n).
Proof.
  intros F v Hs Hv n i; unfold vat; split; intro E;
    destruct (v n i) as [[|]|] eqn:R; try discriminate;
    [exact (Hs _ _ R) | exact (Hv _ _ R)].
Qed.

(* PF09: with monotonicity, a definite verdict persists at larger fuel. *)
Theorem vat_persist : forall F v,
  Monotone F v -> forall n m i, n <= m -> vat v n i <> VUnknown -> vat v m i = vat v n i.
Proof.
  intros F v Hm n m i Hnm Hn; unfold vat in *.
  destruct (v n i) as [b|] eqn:R; [|contradiction].
  rewrite (Hm _ _ _ R m Hnm); reflexivity.
Qed.

(* PF09: with monotonicity, verdicts only grow in the information order. *)
Theorem vat_monotone_vle : forall F v,
  Monotone F v -> forall n m i, n <= m -> vle (vat v n i) (vat v m i).
Proof.
  intros F v Hm n m i Hnm; destruct (verdict_eq_dec (vat v n i) VUnknown) as [E|E];
    [left; exact E | right; symmetry; apply vat_persist; auto].
Qed.

(* A procedure on two_fam that answers only after fuel n. *)
Definition late (n : nat) : nat -> Idx two_fam -> option bool :=
  fun m b => if m <=? n then None else Some b.

(* PF09: VUnknown at fuel n says nothing: for every n there is a sound,
   monotone, terminating procedure that is VUnknown at n on a safe and on
   a violating member, and VSafe resp. VViolated at n+1. *)
Theorem unknown_at_fuel_uninformative : forall n,
  exists (F : Fam) (v : nat -> Idx F -> option bool) (i j : Idx F),
    VSoundSafe F v /\ VSoundViol F v /\ Monotone F v /\ Terminates F v /\
    vat v n i = VUnknown /\ vat v (S n) i = VSafe /\
    vat v n j = VUnknown /\ vat v (S n) j = VViolated.
Proof.
  intros n; exists two_fam, (late n), true, false.
  unfold late, vat; repeat split.
  - intros m b E; destruct (m <=? n); [discriminate|]; injection E as ->; apply two_fam_safe.
  - intros m b E; destruct (m <=? n); [discriminate|]; injection E as ->; apply two_fam_viol.
  - intros m b b' E k Hk; destruct (m <=? n) eqn:R; [discriminate|].
    apply Nat.leb_gt in R; replace (k <=? n) with false; [exact E|].
    symmetry; apply Nat.leb_gt; lia.
  - intros b; exists (S n), b; replace (S n <=? n) with false; [reflexivity|].
    symmetry; apply Nat.leb_gt; lia.
  - rewrite Nat.leb_refl; reflexivity.
  - replace (S n <=? n) with false; [reflexivity|]; symmetry; apply Nat.leb_gt; lia.
  - rewrite Nat.leb_refl; reflexivity.
  - replace (S n <=? n) with false; [reflexivity|]; symmetry; apply Nat.leb_gt; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Verdicts that carry their evidence (single system).                 *)

(* A violation verdict must carry a witness trace. *)
Inductive WVerdict (M : Sys) (P : Prop_on M) : Type :=
| WSafe : WVerdict M P
| WViolated : forall t : Tr M, Allows M t /\ ~ P t -> WVerdict M P
| WUnknown : WVerdict M P.

Arguments WSafe {M P}.
Arguments WViolated {M P} t _.
Arguments WUnknown {M P}.

Definition forget {M P} (w : WVerdict M P) : Verdict :=
  match w with WSafe => VSafe | WViolated _ _ => VViolated | WUnknown => VUnknown end.

(* Soundness only constrains WSafe; WViolated is self-certifying. *)
Definition WSound {M P} (w : WVerdict M P) : Prop :=
  forget w = VSafe -> Safe M P.

(* PF09: a WViolated verdict is a genuine violation, with no soundness
   hypothesis. *)
Theorem wviolated_sound : forall M P (w : WVerdict M P),
  forget w = VViolated -> Violation M P.
Proof. intros M P [|t H|] E; try discriminate; exists t; exact H. Qed.

(* PF09: the witness can be extracted as data. *)
Definition wwitness {M P} (w : WVerdict M P) : forget w = VViolated -> Witness M P :=
  match w as w0 return forget w0 = VViolated -> Witness M P with
  | WViolated t H => fun _ => exist _ t H
  | WSafe => fun E => match E in _ = x return match x with VViolated => Witness M P | _ => True end with eq_refl => I end
  | WUnknown => fun E => match E in _ = x return match x with VViolated => Witness M P | _ => True end with eq_refl => I end
  end.

(* PF09: a sound evidence-carrying verdict forgets to a sound verdict. *)
Theorem wsound_forget : forall M P (w : WVerdict M P),
  WSound w -> (forget w = VSafe -> Safe M P) /\ (forget w = VViolated -> Violation M P).
Proof. intros M P w H; split; [exact H | apply wviolated_sound]. Qed.
