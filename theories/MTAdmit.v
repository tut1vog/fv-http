(** * MT-F49–MT-F53, MT153–MT158 (file MTAdmit): what may be studied, and what the joint goal then asks

    [MTJoint] fixed a [Context] and a [Candidate].  This file separates
    notions that were run together there, and states the parts of
    admissibility that are mathematical.

    - MT-F49: [ResearchGoal], [wellposed_stronger], [joint_without_wellposed].
    - MT-F50, MT157: [Correct] (a decider quantified apart from the
      candidate), [HasDecider], [ModelDecider]; [decider_levels],
      [correct_not_computable], [hasdecider_logical], [redecide].
    - MT-F51: [Result], [EvalSound], [StrongE]; [strongE_strong],
      [strong_strongE], [unknown_not_strongE], [unknown_not_contrary].
    - MT-F52: [Preserving]; [exact_preserving], [preserving_exact_verdict],
      [preserving_not_exact].
    - MT-F54: [diag_has_decider] (a correct decider exists for that instance).
    - MT-F57: [DomCovers], [EncData], [RepInvariant]; [domcovers_codecovers],
      [encdata_domcovers], [modeldecider_invariant].
    - MT-F56: [admmath_redundant].
    - MT-F53: [ReqImage], [CodeCovers]; [req_image_dom], [merged_same_verdict],
      [merged_loses_completeness].
    - MT153: [linked_top].
    - MT152: [AdmMath], [admmath_nonempty], [admmath_not_adequate].
    - MT155, MT158: [ReadDerived] (the reading of facts is derived from a
      context-fixed meaning of facts), [ReadLegal]; [strong_derived],
      [derived_strong_independent], [oracle_passes], [derived_blocks_lookup],
      [copy_joint].

    Whether the answers were used when a candidate was designed, whether
    the historical facts and the standard are faithful, and how the cases
    were chosen are not mathematical conditions and are not stated here.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import MTJoint MTComput MTRelDec.
Import ListNotations.

(** ** MT-F49: the research goal is well-posedness together with [JointIn] *)
Definition ResearchGoal (X : Context) (Adm : Candidate X -> Prop) : Prop := WellPosed X /\ JointIn X Adm.

(** A required composition without any execution: the decision domain is
    not empty, yet the context is not well posed, although a candidate
    meets all goals. *)
Definition X0 : Context.
Proof.
  refine {| Ex := bool; Wd := fun _ => True; Idx := unit; Qf := fun _ x => x = true; std := tt;
            IC := unit; impl := fun _ _ => False; Req := fun _ => True; Case := unit; Facts := unit;
            history := [tt]; facts := fun _ => tt; Known := fun _ => True; answer := fun _ => true;
            tau_num := 1; tau_den := 1 |}.
  intros c x [].
Defined.

Theorem wellposed_stronger :
  (exists i, Req X0 i) /\ history X0 <> [] /\ NoDup (history X0) /\ ~ WellPosed X0.
Proof.
  split; [exists tt; exact I|]. split; [discriminate|]. split; [constructor; [intros []|constructor]|].
  intros ((c & x & _ & []) & _).
Qed.

Theorem joint_without_wellposed : JointIn X0 (fun _ => True) /\ ~ ResearchGoal X0 (fun _ => True).
Proof.
  split.
  - apply (trivial_joint X0 (fun _ => true) (fun b => b)).
    + intros i. split; [intros _ x []|reflexivity].
    + reflexivity.
    + discriminate.
    + constructor; [intros []|constructor].
    + apply le_n.
    + intros; exact I.
    + reflexivity.
  - intros (W & _). exact (proj2 (proj2 (proj2 wellposed_stronger)) W).
Qed.

(** ** MT-F50, MT157: the decider apart from the candidate *)
Section Decider.
  Context {X : Context} (c : Candidate X).

  Definition SafeSys (s : Sys c) : Prop := forall a, sem c s a -> sd c a.
  Definition Correct (D : Sys c -> bool) : Prop := forall s, dom c s -> (D s = true <-> SafeSys s).
  Definition Covers : Prop := forall i, Req X i -> dom c (rep c i).
  Definition HasDecider : Prop := exists D, Correct D.
  (** A program of [M] on codes. *)
  Definition ModelDecider (M : Model) (code : nat -> Sys c) : Prop :=
    exists p : Prog M, forall n, dom c (code n) ->
      exists b, Outputs p n (bit b) /\ (b = true <-> SafeSys (code n)).

  Theorem decides_dom_iff : Decides_dom c <-> Correct (dec c) /\ Covers.
  Proof. reflexivity. Qed.

  Theorem hasdecider_logical : HasDecider -> forall s, dom c s -> SafeSys s \/ ~ SafeSys s.
  Proof.
    intros (D & H) s Ds. destruct (D s) eqn:E.
    - left. apply (H s Ds), E.
    - right. intros S. apply (H s Ds) in S. congruence.
  Qed.

  (** Replacing the decider changes none of the other goals. *)
  Definition redecide (D : Sys c -> bool) : Candidate X :=
    Build_Candidate X (Abs c) (alpha c) (Sys c) (sem c) (rep c) (sd c) (read c) (dom c) D.

  Theorem joint_redecide D :
    Joint (redecide D) <->
    Linked c /\ Expressive c /\ Adequate c /\ (Correct D /\ Covers) /\ Explanatory c.
  Proof. reflexivity. Qed.
End Decider.

(** One candidate over [X2]: its Profile compositions are numbers, safe
    exactly on the diagonal predicate of [modnM]. *)
Definition diag_dec (s : nat) : bool := negb (modn_fun (modn_prog s) s =? 1).

Lemma diag_dec_spec s : diag_dec s = true <-> Diag modnM modn_prog s.
Proof.
  unfold diag_dec, Diag. rewrite negb_true_iff, Nat.eqb_neq, modn_outputs. reflexivity.
Qed.

Definition diag_cand (D : nat -> bool) : Candidate X2 :=
  Build_Candidate X2 bool (fun x => x) nat (fun s a => a = true \/ ~ Diag modnM modn_prog s)
    (fun _ => 0) (fun a => a = true) (fun _ a => a = true) (fun _ => True) D.

Lemma diag_safe D s : SafeSys (diag_cand D) s <-> Diag modnM modn_prog s.
Proof.
  unfold SafeSys. cbn. split.
  - intros H. destruct (diag_dec s) eqn:E; [apply diag_dec_spec, E|].
    assert (N : ~ Diag modnM modn_prog s) by (rewrite <- diag_dec_spec; congruence).
    discriminate (H false (or_intror N)).
  - intros Ds a [E|N]; [exact E|contradiction].
Qed.

(** The candidate with the right decider meets the four goals... *)
Theorem diag_joint : Joint (diag_cand diag_dec).
Proof.
  split; [intros i x E; left; exact E|]. split; [intros j; exists (fun a => a = true); intros x _; reflexivity|].
  split; [intros x _; reflexivity|]. split.
  - split; [|intros; exact I]. intros s _. change (diag_dec s = true <-> SafeSys (diag_cand diag_dec) s).
    rewrite diag_safe. apply diag_dec_spec.
  - exists [tt]. split; [constructor; [intros []|constructor]|]. split; [apply incl_refl|]. split; [|apply le_n].
    intros h _. split; [exact I|]. split; [exists true; reflexivity|]. intros a E. exact E.
Qed.

(** ...and no program of [modnM] decides it on the codes [s]. *)
Theorem correct_not_computable D : ~ ModelDecider (diag_cand D) modnM (fun n => n).
Proof.
  intros (p & H). apply (diagonal modnM modn_prog modn_enumerates). exists p. intros n.
  destruct (H n I) as (b & O & Q). exists b. split; [exact O|]. rewrite Q. apply diag_safe.
Qed.

(** The three negations are different: a given decider is wrong while a
    correct one exists; a correct one exists while no program of the model
    computes one. *)
Theorem decider_levels :
  (~ Correct (diag_cand diag_dec) (fun _ => true) /\ HasDecider (diag_cand diag_dec)) /\
  (HasDecider (diag_cand diag_dec) /\ ~ ModelDecider (diag_cand diag_dec) modnM (fun n => n)).
Proof.
  assert (H : HasDecider (diag_cand diag_dec)).
  { exists diag_dec. exact (proj1 (proj1 (proj2 (proj2 (proj2 diag_joint))))). }
  split; split; try exact H; [|apply correct_not_computable].
  intros C. assert (N : ~ forall s, Diag modnM modn_prog s).
  { intros A. apply (diagonal modnM modn_prog modn_enumerates). exists (false, 0). intros n. exists true.
    split; [apply modn_outputs; unfold modn_fun; cbn [fst snd]; rewrite Nat.mod_1_r; reflexivity|].
    split; [intros _; apply A|reflexivity]. }
  apply N. intros s. apply (diag_safe diag_dec). apply (C s I). reflexivity.
Qed.

(** MT-F54: for this instance a correct decider exists (in Rocq, with no
    classical premise), so "no correct decider" is false here; what is true
    is that no program of [modnM] on the codes computes one.  Whether some
    candidate has no correct decider at all is a separate, general question. *)
Theorem diag_has_decider : HasDecider (diag_cand diag_dec).
Proof. exists diag_dec. exact (proj1 (proj1 (proj2 (proj2 (proj2 diag_joint))))). Qed.

(** ** MT-F51: evaluation results *)
Inductive Result := RTrue | RFalse | RUnknown.

Section Eval.
  Context {X : Context} (c : Candidate X) (ev : Abs c -> Result).

  (** A determined result is correct; [RUnknown] claims nothing. *)
  Definition EvalSound : Prop := forall a, (ev a = RTrue -> sd c a) /\ (ev a = RFalse -> ~ sd c a).
  Definition VerdictE (a : Abs c) (y : bool) : Prop := ev a = if y then RTrue else RFalse.
  Definition StrongE (h : Case X) : Prop :=
    Known X h /\ (exists a, read c (facts X h) a) /\ forall a, read c (facts X h) a -> VerdictE a (answer X h).
  Definition Contrary (h : Case X) : Prop := exists a, read c (facts X h) a /\ Verdict c a (negb (answer X h)).

  Theorem verdictE_verdict a y : EvalSound -> VerdictE a y -> Verdict c a y.
  Proof. intros S H. unfold Verdict, VerdictE in *. destruct y; apply (S a), H. Qed.

  Theorem strongE_strong h : EvalSound -> StrongE h -> Strong c h.
  Proof.
    intros S (K & N & F). split; [exact K|]. split; [exact N|]. intros a R. apply verdictE_verdict; auto.
  Qed.

  (** The two layers agree when every legal interpretation is determined. *)
  Theorem strong_strongE h : EvalSound -> (forall a, read c (facts X h) a -> ev a <> RUnknown) ->
    (Strong c h <-> StrongE h).
  Proof.
    intros S U. split; [|apply strongE_strong, S]. intros (K & N & F). split; [exact K|]. split; [exact N|].
    intros a R. pose proof (F a R) as V. unfold VerdictE, Verdict in *. specialize (U a R).
    destruct (ev a) eqn:E; [| |congruence]; destruct (answer X h); try reflexivity; exfalso.
    - exact (V (proj1 (S a) E)).
    - exact (proj2 (S a) E V).
  Qed.

  Theorem unknown_not_strongE h a : read c (facts X h) a -> ev a = RUnknown -> ~ StrongE h.
  Proof. intros R U (_ & _ & F). specialize (F a R). unfold VerdictE in F. destruct (answer X h); congruence. Qed.

  (** A case explained by the semantics has no contrary interpretation,
      whatever the evaluation returns. *)
  Theorem strong_not_contrary h : Strong c h -> ~ Contrary h.
  Proof.
    intros (_ & _ & F) (a & R & V). specialize (F a R). unfold Verdict in *.
    destruct (answer X h); cbn in V; [exact (V F)|exact (F V)].
  Qed.
End Eval.

(** An evaluation that always answers "unknown" is sound; the case is
    then strongly explained by the semantics, not by the evaluation, and
    nothing contradicts it. *)
Theorem unknown_not_contrary :
  let ev : Abs (diag_cand diag_dec) -> Result := fun _ => RUnknown in
  EvalSound (diag_cand diag_dec) ev /\ Strong (diag_cand diag_dec) tt /\
  ~ StrongE (diag_cand diag_dec) ev tt /\ ~ Contrary (diag_cand diag_dec) tt.
Proof.
  intros ev.
  assert (S : Strong (diag_cand diag_dec) tt).
  { split; [exact I|]. split; [exists true; reflexivity|]. intros a E. exact E. }
  split; [intros a; split; discriminate|]. split; [exact S|]. split.
  - apply (unknown_not_strongE _ ev tt true); reflexivity.
  - apply strong_not_contrary, S.
Qed.

(** ** MT-F52: what completeness needs for one property *)
Section Preserve.
  Context {X : Context} (c : Candidate X).

  Definition ImplSafe (i : IC X) : Prop := forall x, impl X i x -> sd c (alpha c x).
  Definition Exact (i : IC X) : Prop := forall a, sem c (rep c i) a -> exists x, impl X i x /\ alpha c x = a.
  Definition Preserving (i : IC X) : Prop := ImplSafe i -> SafeSys c (rep c i).

  Theorem exact_preserving i : Exact i -> Preserving i.
  Proof. intros E S a H. destruct (E a H) as (x & I' & <-). apply S, I'. Qed.

  Lemma implsafe_std i : Adequate c -> (ImplSafe i <-> forall x, impl X i x -> Qf X (std X) x).
  Proof.
    intros A. split; intros H x I'; apply (A x (impl_legal X i x I')), H, I'.
  Qed.

  (** Under the other goals, preservation is exactly completeness of the
      verdict on the implementation. *)
  Theorem preserving_exact_verdict i : Linked c -> Adequate c -> Decides_dom c -> Req X i ->
    (Preserving i <-> (dec c (rep c i) = true <-> forall x, impl X i x -> Qf X (std X) x)).
  Proof.
    intros L A D Ri. pose proof D as (Cor & Co). pose proof (Cor _ (Co i Ri)) as V.
    pose proof (impl_guarantee X c L A D i Ri) as Sound. unfold Preserving. split.
    - intros P. split; [exact Sound|]. intros H. apply (proj2 V), P, (proj2 (implsafe_std i A)), H.
    - intros E S. exact (proj1 V (proj2 E (proj1 (implsafe_std i A) S))).
  Qed.
End Preserve.

(** Executions are numbers, the property is [x < 10]; the implementation
    only produces [0], the Profile composition allows [0 .. 5]. *)
Definition Xn : Context.
Proof.
  refine {| Ex := nat; Wd := fun _ => True; Idx := unit; Qf := fun _ x => x < 10; std := tt;
            IC := unit; impl := fun _ x => x = 0; Req := fun _ => True; Case := unit; Facts := unit;
            history := [tt]; facts := fun _ => tt; Known := fun _ => True; answer := fun _ => true;
            tau_num := 1; tau_den := 1 |}.
  auto.
Defined.

Definition loose : Candidate Xn :=
  Build_Candidate Xn nat (fun x => x) unit (fun _ a => a <= 5) (fun _ => tt) (fun a => a < 10)
    (fun _ a => a = 0) (fun _ => True) (fun _ => true).

Theorem preserving_not_exact : Linked loose /\ Preserving loose tt /\ ~ Exact loose tt.
Proof.
  split; [intros i x E; cbn in *; lia|]. split.
  - intros _ a H. cbn in *. lia.
  - intros E. destruct (E 1) as (x & H & A); cbn in *; lia.
Qed.

(** ** MT-F53: the domains of the decision goal *)
Section Domains.
  Context {X : Context} (c : Candidate X).

  (** The abstract image of the required compositions; [dom c] may be larger. *)
  Definition ReqImage (s : Sys c) : Prop := exists i, Req X i /\ rep c i = s.
  (** An encoding of decision inputs covers the image. *)
  Definition CodeCovers (code : nat -> Sys c) : Prop := forall i, Req X i -> exists n, code n = rep c i.

  (** MT-F57: layers of coverage and encoding. *)
  Definition DomCovers (code : nat -> Sys c) : Prop := forall s, dom c s -> exists n, code n = s.
  Definition EncData (code : nat -> Sys c) : Type := { enc : Sys c -> nat | forall s, dom c s -> code (enc s) = s }.
  Definition RepInvariant (D : nat -> bool) (code : nat -> Sys c) : Prop :=
    forall n m, dom c (code n) -> code n = code m -> D n = D m.

  Theorem domcovers_codecovers code : Covers c -> DomCovers code -> CodeCovers code.
  Proof. intros Co Dc i Ri. apply Dc, Co, Ri. Qed.

  Theorem encdata_domcovers code : EncData code -> DomCovers code.
  Proof. intros (enc & H) s Ds. exists (enc s). apply H, Ds. Qed.

  (** A correct program decides each system the same way under any two
      codes of it; the model does not have to be told so. *)
  Theorem modeldecider_invariant M code (p : Prog M) :
    (forall n, dom c (code n) -> exists b, Outputs p n (bit b) /\ (b = true <-> SafeSys c (code n))) ->
    forall n m, dom c (code n) -> code n = code m ->
      forall b b', Outputs p n (bit b) -> Outputs p m (bit b') -> b = b'.
  Proof.
    intros H n m Dn E b b' Ob Ob'.
    destruct (H n Dn) as (b0 & O0 & Q0). assert (Dm : dom c (code m)) by (rewrite <- E; exact Dn).
    destruct (H m Dm) as (b1 & O1 & Q1).
    assert (e0 : bit b0 = bit b) by exact (outputs_fun M p n _ _ O0 Ob).
    assert (e1 : bit b1 = bit b') by exact (outputs_fun M p m _ _ O1 Ob').
    assert (E0 : b0 = b) by (destruct b0, b; cbn in e0; congruence).
    assert (E1 : b1 = b') by (destruct b1, b'; cbn in e1; congruence).
    subst b0 b1. rewrite <- E in Q1. destruct b, b'; auto; exfalso.
    - discriminate (proj2 Q1 (proj1 Q0 eq_refl)).
    - discriminate (proj2 Q0 (proj1 Q1 eq_refl)).
  Qed.

  Theorem req_image_dom : Covers c -> forall s, ReqImage s -> dom c s.
  Proof. intros Co s (i & Ri & <-). apply Co, Ri. Qed.

  (** Compositions with one representative get one verdict... *)
  Theorem merged_same_verdict i j : rep c i = rep c j -> dec c (rep c i) = dec c (rep c j).
  Proof. intros ->. reflexivity. Qed.

  (** ...so merging a safe with an unsafe one costs completeness. *)
  Theorem merged_loses_completeness i j : Linked c -> Adequate c -> rep c i = rep c j ->
    ~ (forall x, impl X j x -> Qf X (std X) x) -> ~ SafeSys c (rep c i).
  Proof.
    intros L A E N S. apply N. intros x I'. apply (A x (impl_legal X j x I')).
    apply S. rewrite E. apply L, I'.
  Qed.
End Domains.

(** ** MT153: what [Linked] cannot guarantee *)
Theorem linked_top (X : Context) (A : Type) (al : Ex X -> A) (S : Type) (r : IC X -> S)
    (p : A -> Prop) (rd : Facts X -> A -> Prop) (dm : S -> Prop) (d : S -> bool) :
  Linked (Build_Candidate X A al S (fun _ _ => True) r p rd dm d).
Proof. intros i x _. exact I. Qed.

(** ** MT155, MT158: admissibility of the reading of facts *)
Section Reading.
  (** [Holds f x]: the recorded facts [f] are true of the execution [x].
      It belongs to the context, fixed before any candidate. *)
  Context {X : Context} (Holds : Facts X -> Ex X -> Prop).

  (** Every interpretation is the abstraction of a legal execution. *)
  Definition ReadLegal (c : Candidate X) : Prop :=
    forall f a, read c f a -> exists x, Wd X x /\ alpha c x = a.
  (** The interpretations are exactly the abstractions of the legal
      executions of which the facts are true. *)
  Definition ReadDerived (c : Candidate X) : Prop :=
    forall f a, read c f a <-> exists x, Wd X x /\ Holds f x /\ alpha c x = a.

  Theorem derived_legal c : ReadDerived c -> ReadLegal c.
  Proof. intros D f a R. apply D in R. destruct R as (x & W & _ & E). exists x. auto. Qed.

  (** The context-level truth of a case: no candidate occurs in it. *)
  Definition Settled (h : Case X) : Prop :=
    Known X h /\ (exists x, Wd X x /\ Holds (facts X h) x) /\
    forall x, Wd X x -> Holds (facts X h) x ->
      if answer X h then Qf X (std X) x else ~ Qf X (std X) x.

  Lemma verdict_std (c : Candidate X) x y : Adequate c -> Wd X x ->
    (Verdict c (alpha c x) y <-> if y then Qf X (std X) x else ~ Qf X (std X) x).
  Proof. intros A W. unfold Verdict. destruct y; rewrite (A x W); reflexivity. Qed.

  Theorem strong_derived c h : ReadDerived c -> Adequate c -> (Strong c h <-> Settled h).
  Proof.
    intros D A. split.
    - intros (K & (a & R) & F). split; [exact K|]. split.
      + apply D in R. destruct R as (x & W & H & _). exists x. auto.
      + intros x W H. apply (verdict_std c x _ A W), F, D. exists x. auto.
    - intros (K & (x & W & H) & F). split; [exact K|]. split.
      + exists (alpha c x). apply D. exists x. auto.
      + intros a R. apply D in R. destruct R as (y & Wy & Hy & <-). apply (verdict_std c y _ A Wy), F; auto.
  Qed.

  (** With the reading derived, adequate candidates explain the same
      cases: the explanation rate no longer selects among them. *)
  Theorem derived_strong_independent c c' h :
    ReadDerived c -> Adequate c -> ReadDerived c' -> Adequate c' -> (Strong c h <-> Strong c' h).
  Proof. intros D A D' A'. rewrite (strong_derived c h D A), (strong_derived c' h D' A'). reflexivity. Qed.

  (** Facts true of executions on both sides of the standard settle no
      case, so no admissible adequate candidate can look the answer up. *)
  Theorem derived_blocks_lookup c h x y : ReadDerived c -> Adequate c ->
    Wd X x -> Holds (facts X h) x -> Qf X (std X) x ->
    Wd X y -> Holds (facts X h) y -> ~ Qf X (std X) y -> ~ Strong c h.
  Proof.
    intros D A Wx Hx Qx Wy Hy Ny S. apply (strong_derived c h D A) in S. destruct S as (_ & _ & F).
    pose proof (F x Wx Hx) as Fx. pose proof (F y Wy Hy) as Fy. destruct (answer X h); [exact (Ny Fy)|exact (Fx Qx)].
  Qed.

  (** The candidate that copies executions and the standard is admissible,
      and meets the goals as soon as the context has a decider and enough
      settled cases. *)
  Definition copy (d : IC X -> bool) : Candidate X :=
    Build_Candidate X (Ex X) (fun x => x) (IC X) (impl X) (fun i => i) (Qf X (std X))
      (fun f a => Wd X a /\ Holds f a) (fun _ => True) d.

  Lemma copy_derived d : ReadDerived (copy d).
  Proof.
    intros f a. cbn. split.
    - intros (W & H). exists a. auto.
    - intros (x & W & H & <-). auto.
  Qed.

  Theorem copy_joint d :
    (forall i, d i = true <-> forall x, impl X i x -> Qf X (std X) x) ->
    (exists l, NoDup l /\ incl l (history X) /\ (forall h, In h l -> Settled h) /\
       tau_num X * length (history X) <= tau_den X * length l) ->
    Joint (copy d).
  Proof.
    intros Hd (l & N & In_l & S & T).
    assert (A : Adequate (copy d)) by (intros x _; reflexivity).
    split; [intros i x I'; exact I'|]. split; [intros j; exists (Qf X j); intros x _; reflexivity|].
    split; [exact A|]. split.
    - split; [intros i _; exact (Hd i)|intros i _; exact I].
    - exists l. split; [exact N|]. split; [exact In_l|]. split; [|exact T].
      intros h Hh. apply (strong_derived _ h (copy_derived d) A), S, Hh.
  Qed.
End Reading.

(** ** MT152: the mathematical layer of admissibility.  It restricts the
    reading of facts only; it does not mention the four goals. *)
Definition AdmMath {X : Context} (Holds : Facts X -> Ex X -> Prop) (c : Candidate X) : Prop :=
  ReadLegal c /\ ReadDerived Holds c.

(** The two clauses are not independent obligations. *)
Theorem admmath_redundant {X : Context} (Holds : Facts X -> Ex X -> Prop) c : AdmMath Holds c <-> ReadDerived Holds c.
Proof. split; [intros (_ & D); exact D|intros D; split; [exact (derived_legal Holds c D)|exact D]]. Qed.

Theorem admmath_nonempty (X : Context) (Holds : Facts X -> Ex X -> Prop) d : AdmMath Holds (copy Holds d).
Proof. split; [apply (derived_legal Holds); apply copy_derived|apply copy_derived]. Qed.

(** An admissible candidate need not be adequate: admissibility does not
    presuppose the goal. *)
Theorem admmath_not_adequate :
  exists c : Candidate X2, AdmMath (fun _ _ => True) c /\ ~ Adequate c.
Proof.
  exists (Build_Candidate X2 bool (fun x => x) unit (fun _ _ => True) (fun _ => tt) (fun _ => False)
            (fun f a => exists x, Wd X2 x /\ True /\ x = a) (fun _ => True) (fun _ => false)).
  assert (D : ReadDerived (fun _ _ => True) (Build_Candidate X2 bool (fun x => x) unit (fun _ _ => True)
            (fun _ => tt) (fun _ => False) (fun f a => exists x, Wd X2 x /\ True /\ x = a) (fun _ => True) (fun _ => false)))
    by (intros f a; reflexivity).
  split; [split; [apply (derived_legal (fun (_ : Facts X2) (_ : Ex X2) => True)), D|exact D]|].
  intros A. exact (proj1 (A true I) eq_refl).
Qed.

(** Without derivation: if the recorded answers are a function of the
    recorded facts, one candidate, built from that function and no list of
    cases, explains every case that agrees with it. *)
Theorem oracle_passes (X : Context) (orc : Facts X -> bool) (w : bool -> Ex X) (d : IC X -> bool) :
  Qf X (std X) (w true) -> ~ Qf X (std X) (w false) ->
  exists c : Candidate X, Adequate c /\ Linked c /\
    forall h, Known X h -> answer X h = orc (facts X h) -> Strong c h.
Proof.
  intros T F.
  exists (Build_Candidate X (Ex X) (fun x => x) (IC X) (impl X) (fun i => i) (Qf X (std X))
            (fun f a => a = w (orc f)) (fun _ => True) d).
  split; [intros x _; reflexivity|]. split; [intros i x I'; exact I'|].
  intros h K E. split; [exact K|]. split; [exists (w (orc (facts X h))); reflexivity|].
  intros a ->. unfold Verdict. cbn. rewrite E. destruct (orc (facts X h)); assumption.
Qed.
