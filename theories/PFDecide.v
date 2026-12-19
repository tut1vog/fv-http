(* PF06–PF08: deciders, soundness, completeness, and semantic truth.

   A decider is a total boolean function on an indexed family of
   (system, property) pairs.  Totality is by construction (a Rocq
   function), so termination of [d] is not a hypothesis.  A fuel-based
   semi-procedure [v : nat -> Idx -> option bool] models verification
   that may not answer; [None] means "no answer yet", never "unsafe".

   Nothing here presupposes that safety is decidable: decidability of
   [Safe] is derived from the existence of a sound and complete decider
   (PF08), and the calibration family shows that such a decider for all
   systems would give LPO / WLPO.  No axiom is used. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import PFTrace PFLogic.
Import ListNotations.

(* ------------------------------------------------------------------ *)
(* Families of verification problems.                                   *)

Record Fam := {
  Idx : Type;
  sys : Idx -> Sys;
  prop : forall i, Prop_on (sys i)
}.

Definition FSafe (F : Fam) (i : Idx F) : Prop := Safe (sys F i) (prop F i).
Definition FViol (F : Fam) (i : Idx F) : Prop := Violation (sys F i) (prop F i).

(* ------------------------------------------------------------------ *)
(* PF06. Soundness notions for a total decider d : Idx -> bool.        *)

(* true is a proof of safety *)
Definition SoundSafe (F : Fam) (d : Idx F -> bool) : Prop :=
  forall i, d i = true -> FSafe F i.
(* false is a violation (an existential, with a trace) *)
Definition SoundViol (F : Fam) (d : Idx F -> bool) : Prop :=
  forall i, d i = false -> FViol F i.
(* false only refutes safety ("not safe"), weaker than SoundViol *)
Definition SoundNeg (F : Fam) (d : Idx F -> bool) : Prop :=
  forall i, d i = false -> ~ FSafe F i.

(* PF07. Completeness notions. *)
Definition CompleteSafe (F : Fam) (d : Idx F -> bool) : Prop :=
  forall i, FSafe F i -> d i = true.
Definition CompleteViol (F : Fam) (d : Idx F -> bool) : Prop :=
  forall i, FViol F i -> d i = false.

(* PF06: SoundViol is stronger than SoundNeg. *)
Theorem soundviol_soundneg : forall F d, SoundViol F d -> SoundNeg F d.
Proof. intros F d H i Hd; apply violation_not_safe, H, Hd. Qed.

(* PF07: on bool, CompleteSafe and SoundNeg coincide (constructively). *)
Theorem completesafe_iff_soundneg : forall F d,
  CompleteSafe F d <-> SoundNeg F d.
Proof.
  intros F d; split.
  - intros H i Hd Hs; rewrite (H i Hs) in Hd; discriminate.
  - intros H i Hs; destruct (d i) eqn:E; [reflexivity | contradiction (H i E Hs)].
Qed.

(* PF07: SoundSafe implies CompleteViol. *)
Theorem soundsafe_completeviol : forall F d, SoundSafe F d -> CompleteViol F d.
Proof.
  intros F d H i Hv; destruct (d i) eqn:E; [|reflexivity].
  exfalso; exact (violation_not_safe _ _ Hv (H i E)).
Qed.

(* ------------------------------------------------------------------ *)
(* PF08. Sound and complete deciders agree with semantic truth.        *)

(* PF08: SoundSafe + CompleteSafe ⇒ d i = true ↔ Safe, d i = false ↔ ¬Safe. *)
Theorem sound_complete_iff : forall F d,
  SoundSafe F d -> CompleteSafe F d -> forall i,
  (d i = true <-> FSafe F i) /\ (d i = false <-> ~ FSafe F i).
Proof.
  intros F d Hs Hc i; split; split.
  - apply Hs.
  - apply Hc.
  - intros E Hsafe; rewrite (Hc i Hsafe) in E; discriminate.
  - intros Hn; destruct (d i) eqn:E; [contradiction (Hn (Hs i E)) | reflexivity].
Qed.

(* PF08: soundness in both directions ⇒ exact agreement, and every member
   is Safe or Violated (constructive). *)
Theorem sound_both_iff : forall F d,
  SoundSafe F d -> SoundViol F d -> forall i,
  (d i = true <-> FSafe F i) /\ (d i = false <-> FViol F i) /\
  (FSafe F i \/ FViol F i).
Proof.
  intros F d Hs Hv i; split; [|split].
  - split; [apply Hs|].
    intros Hsafe; destruct (d i) eqn:E; [reflexivity|].
    contradiction (safe_not_violation _ _ Hsafe (Hv i E)).
  - split; [apply Hv|].
    intros Hviol; destruct (d i) eqn:E; [|reflexivity].
    contradiction (violation_not_safe _ _ Hviol (Hs i E)).
  - destruct (d i) eqn:E; [left; apply Hs, E | right; apply Hv, E].
Qed.

(* PF08: on a family with a two-sided sound decider, ¬Safe ⇒ Violation. *)
Theorem sound_both_not_safe_viol : forall F d,
  SoundSafe F d -> SoundViol F d -> forall i, ~ FSafe F i -> FViol F i.
Proof.
  intros F d Hs Hv i Hn; destruct (proj2 (proj2 (sound_both_iff F d Hs Hv i))) as [H|H];
    [contradiction | exact H].
Qed.

(* PF08: two-sided soundness implies both completeness notions. *)
Theorem sound_both_complete : forall F d,
  SoundSafe F d -> SoundViol F d -> CompleteSafe F d /\ CompleteViol F d.
Proof.
  intros F d Hs Hv; split; intros i H; apply (sound_both_iff F d Hs Hv i); exact H.
Qed.

(* PF08: a sound and complete total decider makes Safe decidable on its
   family, without any classical principle. *)
Theorem decider_dec : forall F d,
  SoundSafe F d -> CompleteSafe F d -> forall i, Dec (FSafe F i).
Proof.
  intros F d Hs Hc i; destruct (d i) eqn:E.
  - left; apply Hs, E.
  - right; apply (sound_complete_iff F d Hs Hc i), E.
Qed.

(* ------------------------------------------------------------------ *)
(* PF08: soundness and completeness are independent.                   *)

Definition const_false {A : Type} : A -> bool := fun _ => false.
Definition const_true {A : Type} : A -> bool := fun _ => true.

(* PF08: constant false is SoundSafe on every family. *)
Theorem const_false_soundsafe : forall F, SoundSafe F const_false.
Proof. intros F i H; discriminate. Qed.

(* PF08: constant false is not CompleteSafe on a family with a safe member. *)
Theorem const_false_not_completesafe : forall F,
  (exists i, FSafe F i) -> ~ CompleteSafe F const_false.
Proof. intros F [i Hi] Hc; discriminate (Hc i Hi). Qed.

(* PF08: constant true is CompleteSafe on every family. *)
Theorem const_true_completesafe : forall F, CompleteSafe F const_true.
Proof. intros F i _; reflexivity. Qed.

(* PF08: constant true is not SoundSafe on a family with a violating member. *)
Theorem const_true_not_soundsafe : forall F,
  (exists i, FViol F i) -> ~ SoundSafe F const_true.
Proof. intros F [i Hi] Hs; exact (violation_not_safe _ _ Hi (Hs i eq_refl)). Qed.

(* A concrete two-member family: true ↦ safe system, false ↦ violating one. *)
Definition two_fam : Fam := {|
  Idx := bool;
  sys := fun b => nat_sys (fun n => if b then n = 0 else n <= 1);
  prop := fun b n => n < 1
|}.

(* PF08: member true of two_fam is safe. *)
Lemma two_fam_safe : FSafe two_fam true.
Proof. intros t Ht; simpl in *; lia. Qed.

(* PF08: member false of two_fam is violated. *)
Lemma two_fam_viol : FViol two_fam false.
Proof. exists 1; simpl; split; lia. Qed.

(* PF08: soundness without completeness, concretely. *)
Theorem sound_not_complete :
  SoundSafe two_fam const_false /\ ~ CompleteSafe two_fam const_false.
Proof.
  split; [apply const_false_soundsafe|].
  apply const_false_not_completesafe; exists true; apply two_fam_safe.
Qed.

(* PF08: completeness without soundness, concretely. *)
Theorem complete_not_sound :
  CompleteSafe two_fam const_true /\ ~ SoundSafe two_fam const_true.
Proof.
  split; [apply const_true_completesafe|].
  apply const_true_not_soundsafe; exists false; apply two_fam_viol.
Qed.

(* ------------------------------------------------------------------ *)
(* Fuel-based semi-procedures v : nat -> Idx -> option bool.          *)

Definition Terminates (F : Fam) (v : nat -> Idx F -> option bool) : Prop :=
  forall i, exists n b, v n i = Some b.

Definition Monotone (F : Fam) (v : nat -> Idx F -> option bool) : Prop :=
  forall n i b, v n i = Some b -> forall m, n <= m -> v m i = Some b.

Definition VSoundSafe (F : Fam) (v : nat -> Idx F -> option bool) : Prop :=
  forall n i, v n i = Some true -> FSafe F i.
Definition VSoundViol (F : Fam) (v : nat -> Idx F -> option bool) : Prop :=
  forall n i, v n i = Some false -> FViol F i.

(* Completeness = some fuel suffices. *)
Definition VCompleteSafe (F : Fam) (v : nat -> Idx F -> option bool) : Prop :=
  forall i, FSafe F i -> exists n, v n i = Some true.
Definition VCompleteViol (F : Fam) (v : nat -> Idx F -> option bool) : Prop :=
  forall i, FViol F i -> exists n, v n i = Some false.

(* PF08: two-sided sound + terminating ⇒ each member is Safe or Violated. *)
Theorem fuel_total : forall F v,
  VSoundSafe F v -> VSoundViol F v -> Terminates F v ->
  forall i, FSafe F i \/ FViol F i.
Proof.
  intros F v Hs Hv Ht i; destruct (Ht i) as [n [[|] E]];
    [left; exact (Hs _ _ E) | right; exact (Hv _ _ E)].
Qed.

(* PF08: two-sided sound + terminating ⇒ complete in both directions. *)
Theorem fuel_sound_term_complete : forall F v,
  VSoundSafe F v -> VSoundViol F v -> Terminates F v ->
  VCompleteSafe F v /\ VCompleteViol F v.
Proof.
  intros F v Hs Hv Ht; split; intros i H; destruct (Ht i) as [n [[|] E]];
    try (exists n; exact E).
  - contradiction (safe_not_violation _ _ H (Hv _ _ E)).
  - contradiction (violation_not_safe _ _ H (Hs _ _ E)).
Qed.

(* PF08: two-sided sound + terminating ⇒ Safe is decidable per member. *)
Theorem fuel_dec : forall F v,
  VSoundSafe F v -> VSoundViol F v -> Terminates F v -> forall i, Dec (FSafe F i).
Proof.
  intros F v Hs Hv Ht i; destruct (fuel_total F v Hs Hv Ht i) as [H|H];
    [left; exact H | right; apply violation_not_safe, H].
Qed.

(* PF08: a monotone procedure never gives two different answers. *)
Theorem fuel_monotone_consistent : forall F v,
  Monotone F v -> forall n m i b b',
  v n i = Some b -> v m i = Some b' -> b = b'.
Proof.
  intros F v Hm n m i b b' E1 E2.
  pose proof (Hm _ _ _ E1 (max n m) (Nat.le_max_l n m)) as A.
  pose proof (Hm _ _ _ E2 (max n m) (Nat.le_max_r n m)) as B.
  rewrite A in B; injection B; auto.
Qed.

(* PF08: the never-answering procedure is sound but not terminating on a
   nonempty family: soundness alone gives no verdict. *)
Theorem never_sound_not_terminating : forall F,
  inhabited (Idx F) ->
  VSoundSafe F (fun _ _ => None) /\ VSoundViol F (fun _ _ => None) /\
  ~ Terminates F (fun _ _ => None).
Proof.
  intros F [i]; split; [|split]; try (intros n j E; discriminate).
  intros Ht; destruct (Ht i) as [n [b E]]; discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* Calibration: a decider for all systems costs omniscience.           *)

(* The family of all bool-sequences: Tr = nat, every trace allowed,
   P t := f t = false. *)
Definition seq_fam : Fam := {|
  Idx := nat -> bool;
  sys := fun _ => nat_sys (fun _ => True);
  prop := fun f t => f t = false
|}.

(* PF08 calibration: Safe on seq_fam is "f is all false". *)
Lemma seq_safe_iff : forall f, FSafe seq_fam f <-> forall n, f n = false.
Proof. intros f; split; intros H n; [apply H; exact I | intros _; apply H]. Qed.

(* PF08 calibration: Violation on seq_fam is "f hits true". *)
Lemma seq_viol_iff : forall f, FViol seq_fam f <-> exists n, f n = true.
Proof.
  intros f; split.
  - intros [n [_ H]]; exists n; simpl in *; destruct (f n); [reflexivity | contradiction (H eq_refl)].
  - intros [n H]; exists n; split; [exact I | simpl; rewrite H; discriminate].
Qed.

(* PF08 calibration: LPO is exactly "every member of seq_fam is Safe or
   Violated" (both directions constructive). *)
Theorem lpo_iff_seq_total : LPO <-> forall f, FSafe seq_fam f \/ FViol seq_fam f.
Proof.
  split.
  - intros L f; destruct (L f) as [H|H];
      [left; apply seq_safe_iff, H | right; apply seq_viol_iff, H].
  - intros H f; destruct (H f) as [A|A];
      [left; apply seq_safe_iff, A | right; apply seq_viol_iff, A].
Qed.

(* PF08 calibration: a two-sided sound total decider for seq_fam gives LPO. *)
Theorem seq_sound_both_lpo : forall d,
  SoundSafe seq_fam d -> SoundViol seq_fam d -> LPO.
Proof.
  intros d Hs Hv; apply lpo_iff_seq_total; intro f.
  exact (proj2 (proj2 (sound_both_iff seq_fam d Hs Hv f))).
Qed.

(* PF08 calibration: a SoundSafe + CompleteSafe total decider for seq_fam
   gives WLPO (it decides Safe, which here is "all false"). *)
Theorem seq_sound_complete_wlpo : forall d,
  SoundSafe seq_fam d -> CompleteSafe seq_fam d -> WLPO.
Proof.
  intros d Hs Hc f; destruct (decider_dec seq_fam d Hs Hc f) as [H|H].
  - left; apply seq_safe_iff, H.
  - right; intro A; apply H, seq_safe_iff, A.
Qed.

(* PF08 calibration: WLPO + MP ⇒ LPO, so SoundSafe + CompleteSafe on
   seq_fam yields LPO under Markov's principle (explicit hypothesis). *)
Theorem wlpo_mp_lpo : WLPO -> MP -> LPO.
Proof.
  intros W M f; destruct (W f) as [H|H]; [left; exact H | right; apply M, H].
Qed.

(* PF08 calibration: SoundSafe + CompleteSafe on seq_fam, with MP ⇒ LPO. *)
Theorem seq_sound_complete_mp_lpo : forall d,
  SoundSafe seq_fam d -> CompleteSafe seq_fam d -> MP -> LPO.
Proof. intros d Hs Hc M; apply wlpo_mp_lpo; [eapply seq_sound_complete_wlpo; eauto | exact M]. Qed.

(* PF08 calibration: two-sided sound + terminating semi-procedure for
   seq_fam also gives LPO. *)
Theorem seq_fuel_lpo : forall v,
  VSoundSafe seq_fam v -> VSoundViol seq_fam v -> Terminates seq_fam v -> LPO.
Proof. intros v Hs Hv Ht; apply lpo_iff_seq_total, (fuel_total _ v Hs Hv Ht). Qed.

(* ------------------------------------------------------------------ *)
(* PF-RQ3 (i): finite trace sets with decidable P.                     *)

Section FiniteTraces.
  Variable A : Type.
  Variable P : A -> Prop.
  Variable Pdec : forall a, {P a} + {~ P a}.

  Definition pb (a : A) : bool := if Pdec a then true else false.

  (* PF-RQ3: the boolean reflects P. *)
  Lemma pb_true : forall a, pb a = true <-> P a.
  Proof. intro a; unfold pb; destruct (Pdec a); split; auto; discriminate. Qed.

  (* Systems given by an explicit list of traces. *)
  Definition list_fam : Fam := {|
    Idx := list A;
    sys := fun l => {| Tr := A; Allows := fun t => In t l |};
    prop := fun _ => P
  |}.

  Definition list_dec (l : list A) : bool := forallb pb l.

  (* PF-RQ3: the forallb decider is SoundSafe on finite trace sets. *)
  Theorem list_dec_soundsafe : SoundSafe list_fam list_dec.
  Proof.
    intros l H t Ht; apply pb_true; exact (proj1 (forallb_forall pb l) H t Ht).
  Qed.

  (* PF-RQ3: the forallb decider is CompleteSafe on finite trace sets. *)
  Theorem list_dec_completesafe : CompleteSafe list_fam list_dec.
  Proof.
    intros l H; apply forallb_forall; intros t Ht; apply pb_true, H, Ht.
  Qed.

  (* PF-RQ3: a failing forallb has a failing element. *)
  Lemma forallb_false_ex : forall (f : A -> bool) l,
    forallb f l = false -> exists x, In x l /\ f x = false.
  Proof.
    intros f l; induction l as [|a l IH]; simpl; [discriminate|].
    intro H; destruct (f a) eqn:E; simpl in H.
    - destruct (IH H) as [x [Hx Fx]]; exists x; auto.
    - exists a; auto.
  Qed.

  (* PF-RQ3: the forallb decider is SoundViol on finite trace sets. *)
  Theorem list_dec_soundviol : SoundViol list_fam list_dec.
  Proof.
    intros l H; destruct (forallb_false_ex pb l H) as [x [Hx Fx]].
    exists x; split; [exact Hx|]; intro Hp; apply pb_true in Hp; congruence.
  Qed.

  (* PF-RQ3: and CompleteViol. *)
  Theorem list_dec_completeviol : CompleteViol list_fam list_dec.
  Proof. apply soundsafe_completeviol, list_dec_soundsafe. Qed.

  (* PF-RQ3: hence Safe ∨ Violation for every finite trace set. *)
  Theorem list_total : forall l, FSafe list_fam l \/ FViol list_fam l.
  Proof.
    intro l; exact (proj2 (proj2 (sound_both_iff _ _ list_dec_soundsafe list_dec_soundviol l))).
  Qed.
End FiniteTraces.

(* ------------------------------------------------------------------ *)
(* PF-RQ3 (ii): finitely branching LTS, bounded observation.           *)

Record FLTS := {
  FSt : Type;
  FLbl : Type;
  finit : list FSt;
  fnext : FSt -> list (FLbl * FSt)
}.

(* fexec L s t : label list t is executable from s. *)
Inductive fexec (L : FLTS) : FSt L -> list (FLbl L) -> Prop :=
| fe_nil : forall s, fexec L s []
| fe_cons : forall s a s' t,
    In (a, s') (fnext L s) -> fexec L s' t -> fexec L s (a :: t).

Definition flts_sys (L : FLTS) : Sys := {|
  Tr := list (FLbl L);
  Allows := fun t => exists s0, In s0 (finit L) /\ fexec L s0 t
|}.

(* The same object as a PFTrace LTS. *)
Definition to_lts (L : FLTS) : LTS := {|
  St := FSt L;
  Lbl := FLbl L;
  Init := fun s => In s (finit L);
  Step := fun s a s' => In (a, s') (fnext L s)
|}.

(* PF-RQ3: fexec is exec of to_lts, forgetting the end state. *)
Lemma fexec_exec : forall L s t, fexec L s t <-> exists s', exec (to_lts L) s t s'.
Proof.
  intros L s t; split.
  - induction 1 as [s|s a s1 t Hin _ [s' IH]].
    + exists s; constructor.
    + exists s'; econstructor; [exact Hin | exact IH].
  - intros [s' H]; induction H as [s|s a s1 ls s' Hs _ IH]; [constructor|].
    econstructor; [exact Hs | exact IH].
Qed.

(* PF-RQ3: traces of an FLTS are exactly those of the corresponding lts_sys. *)
Theorem flts_lts_allows : forall L t,
  Allows (flts_sys L) t <-> Allows (lts_sys (to_lts L)) t.
Proof.
  intros L t; split.
  - intros [s0 [Hi He]]; apply fexec_exec in He as [s' He]; exists s0, s'; auto.
  - intros [s0 [s' [Hi He]]]; exists s0; split; [exact Hi|].
    apply fexec_exec; exists s'; exact He.
Qed.

Section Bounded.
  Variable L : FLTS.
  Variable P : list (FLbl L) -> Prop.
  Variable Pdec : forall t, {P t} + {~ P t}.

  Definition pbt (t : list (FLbl L)) : bool := if Pdec t then true else false.

  (* PF-RQ3: the boolean reflects P. *)
  Lemma pbt_true : forall t, pbt t = true <-> P t.
  Proof. intro t; unfold pbt; destruct (Pdec t); split; auto; discriminate. Qed.

  (* Bounded safety: all allowed traces of length ≤ k satisfy P. *)
  Definition SafeUpTo (k : nat) : Prop :=
    forall t, length t <= k -> Allows (flts_sys L) t -> P t.

  (* chk k pre s: every pre ++ t with fexec s t, |t| ≤ k, satisfies P. *)
  Fixpoint chk (k : nat) (pre : list (FLbl L)) (s : FSt L) : bool :=
    pbt pre &&
    match k with
    | 0 => true
    | S k' => forallb (fun x => chk k' (pre ++ [fst x]) (snd x)) (fnext L s)
    end.

  (* PF-RQ3: specification of chk. *)
  Lemma chk_spec : forall k pre s,
    chk k pre s = true <->
    forall t, length t <= k -> fexec L s t -> P (pre ++ t).
  Proof.
    induction k as [|k IH]; intros pre s; simpl; split.
    - rewrite andb_true_r; intros H t Hl He.
      destruct t; [rewrite app_nil_r; apply pbt_true, H | simpl in Hl; lia].
    - intros H; rewrite andb_true_r; apply pbt_true.
      rewrite <- (app_nil_r pre); apply H; [simpl; lia | constructor].
    - intros H t Hl He; apply andb_prop in H as [H0 H1].
      destruct He as [s|s a s' t Hin He].
      + rewrite app_nil_r; apply pbt_true, H0.
      + pose proof (proj1 (forallb_forall _ _) H1 (a, s') Hin) as Hc; simpl in Hc.
        apply IH with (t := t) in Hc; [| simpl in Hl; lia | exact He].
        rewrite <- app_assoc in Hc; exact Hc.
    - intros H; apply andb_true_intro; split.
      + apply pbt_true; rewrite <- (app_nil_r pre); apply H; [simpl; lia | constructor].
      + apply forallb_forall; intros [a s'] Hin; simpl; apply IH.
        intros t Hl He; rewrite <- app_assoc; apply H; [simpl; lia|].
        econstructor; eauto.
  Qed.

  (* The bounded decider. *)
  Definition dec_upto (k : nat) : bool := forallb (fun s0 => chk k [] s0) (finit L).

  (* PF-RQ3: dec_upto is sound and complete for SafeUpTo k. *)
  Theorem dec_upto_spec : forall k, dec_upto k = true <-> SafeUpTo k.
  Proof.
    intros k; unfold dec_upto; split.
    - intros H t Hl [s0 [Hi He]].
      exact (proj1 (chk_spec k [] s0) (proj1 (forallb_forall _ _) H s0 Hi) t Hl He).
    - intros H; apply forallb_forall; intros s0 Hi; apply chk_spec.
      intros t Hl He; apply H; [exact Hl | exists s0; auto].
  Qed.

  (* PF-RQ3: false is a refutation of SafeUpTo k. *)
  Theorem dec_upto_false : forall k, dec_upto k = false <-> ~ SafeUpTo k.
  Proof.
    intros k; rewrite <- dec_upto_spec; destruct (dec_upto k); split;
      congruence || (intros; congruence) || auto.
  Qed.

  (* PF-RQ3: witness extraction for chk. *)
  Lemma chk_false : forall k pre s, chk k pre s = false ->
    exists t, length t <= k /\ fexec L s t /\ ~ P (pre ++ t).
  Proof.
    induction k as [|k IH]; intros pre s H; simpl in H.
    - rewrite andb_true_r in H; exists []; split; [simpl; lia|]; split; [constructor|].
      rewrite app_nil_r; intro Hp; apply pbt_true in Hp; congruence.
    - destruct (pbt pre) eqn:E; simpl in H.
      + destruct (forallb_false_ex _ _ _ H) as [[a s'] [Hin Hc]]; simpl in Hc.
        destruct (IH _ _ Hc) as [t [Hl [He Hn]]].
        exists (a :: t); split; [simpl; lia|]; split; [econstructor; eauto|].
        rewrite <- app_assoc in Hn; exact Hn.
      + exists []; split; [simpl; lia|]; split; [constructor|].
        rewrite app_nil_r; intro Hp; apply pbt_true in Hp; congruence.
  Qed.

  (* PF-RQ3: false yields a bounded violation (a trace of length ≤ k). *)
  Theorem dec_upto_false_witness : forall k, dec_upto k = false ->
    exists t, length t <= k /\ Allows (flts_sys L) t /\ ~ P t.
  Proof.
    intros k H; unfold dec_upto in H.
    destruct (forallb_false_ex _ _ _ H) as [s0 [Hi Hc]].
    destruct (chk_false _ _ _ Hc) as [t [Hl [He Hn]]].
    exists t; split; [exact Hl|]; split; [exists s0; auto | exact Hn].
  Qed.

  (* PF-RQ3: bounded safety is decidable, with a witness on failure. *)
  Theorem upto_total : forall k,
    SafeUpTo k \/ exists t, length t <= k /\ Allows (flts_sys L) t /\ ~ P t.
  Proof.
    intros k; destruct (dec_upto k) eqn:E;
      [left; apply dec_upto_spec, E | right; apply dec_upto_false_witness, E].
  Qed.

  (* PF-RQ3: SafeUpTo is antitone in k. *)
  Theorem safeupto_antitone : forall j k, j <= k -> SafeUpTo k -> SafeUpTo j.
  Proof. intros j k Hjk H t Hl Ha; apply H; [lia | exact Ha]. Qed.

  (* PF-RQ3: Safe is exactly SafeUpTo k for every k (constructive). *)
  Theorem safe_iff_all_upto : Safe (flts_sys L) P <-> forall k, SafeUpTo k.
  Proof.
    split.
    - intros H k t _ Ha; apply H, Ha.
    - intros H t Ha; apply (H (length t) t); [lia | exact Ha].
  Qed.
End Bounded.

(* The counter LTS: one initial state, one label, every length allowed. *)
Definition counter : FLTS := {|
  FSt := nat;
  FLbl := unit;
  finit := [0];
  fnext := fun n => [(tt, S n)]
|}.

(* PF-RQ3: the counter allows every label list. *)
Lemma counter_all : forall t s, fexec counter s t.
Proof.
  induction t as [|[] t IH]; intros s; [constructor|].
  econstructor; [simpl; left; reflexivity | apply IH].
Qed.

(* PF-RQ3: for every k, a system safe up to depth k yet violated (at
   depth k+1): no finite bound certifies Safe. *)
Theorem upto_not_safe : forall k,
  exists (L : FLTS) (P : list (FLbl L) -> Prop)
         (Pdec : forall t, {P t} + {~ P t}),
    (forall j, j <= k -> SafeUpTo L P j) /\
    Violation (flts_sys L) P.
Proof.
  intros k; exists counter, (fun t => length t <= k), (fun t => le_dec _ _); split.
  - intros j Hj t Hl _; lia.
  - exists (repeat tt (S k)); split.
    + exists 0; split; [simpl; auto | apply counter_all].
    + rewrite repeat_length; lia.
Qed.
