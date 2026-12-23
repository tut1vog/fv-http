(** * TD-F30-TD-F35, TD71-TD73 (file TDAlphaEntry): the entry of TD-alpha v1.0

    TD-IV-C and TD-V, docs/td-iv-c-v1.md, docs/td-v1.0.md.  The entry takes
    exactly the evidence of the two fixed languages, by name.  The reader's
    contract is the reachable-history one, [TDAlphaReach.ReadsAllR] (TD-F34).

    - TD-F30.  [AlphaEvidence]: five items, each named by its language.
      [decideAlpha], [reportAlpha]; [decideAlpha_guar]: a guarantee is a
      guarantee of v1.0 ([TDAlphaReach.GuarR]) by [L_alpha].
    - TD-F31, TD-F35.  The entry derives a missing item along GenMsg in
      RfcMsg: a writer of GenMsg is a writer of RfcMsg, a reader of RfcMsg is
      a reader of GenMsg.  It derives only into an UNKNOWN item
      ([derive_only_unknown]).  An item that is OUT_OF_SCOPE or
      UNREPRESENTED while the other language's item is established is a
      registration conflict ([Conflict]); it is reported, not covered.
      [WellFormed]: the component-level states (out of scope, not
      represented) agree across the languages; then there is no conflict
      ([wf_no_conflict]), and the guarantee is exactly the three admissible
      combinations ([decideAlpha_iff_wf]).  [decideAlpha_iff]: the general
      case.  [derived_needed]: the raw items alone stay undecided.
    - TD-F32.  [ACompletes]: completion of every item, as
      [TDAlphaDef.Completes].  [decideAlpha_stable] (towards well-formed
      evidence), [decideAlpha_final]; [completes_preserve].
      [one_refuted]: a refuted language does not stop the other.
    - [migrate]: evidence of the full-history contract becomes evidence of
      v1.0; establishment carries, refutation does not.
    - TD-F40.  [conflicts], [consistent]; [consistent_iff]: the check passes
      iff the evidence is well-formed.  [submitAlpha]: the formal entry for
      evaluation; [submit_eligible], [submit_ineligible]: a registration that
      is not well-formed is reported with its conflicts and is never an
      evaluation result; [submit_sound].  [conflict_readers],
      [conflict_writers]: both directions.

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec JCComp TDLayer TDContract TDAlpha TDAlphaDef TDAlphaMulti TDAlphaReach.
Import ListNotations.

Section Entry.
  Variables (W : list bytes -> Prop) (R : hdesc -> Prop).

  Record AlphaEvidence : Type := AE {
    gen_w : evid (WritesAll GenMsg W); gen_r : evid (ReadsAllR GenMsg R);
    rfc_w : evid (WritesAll RfcMsg W); rfc_r : evid (ReadsAllR RfcMsg R);
    scope : evid (InScope R) }.

  Inductive src := Raw | Derived | Missing | Conflict.

  Definition comp {P} (e : evid P) : option estate :=
    match e with Out => Some OUT_OF_SCOPE | Unrep => Some UNREPRESENTED | _ => None end.
  (** Out of scope and not represented are states of the component, not of a language. *)
  Definition WellFormed (a : AlphaEvidence) : Prop := comp (gen_w a) = comp (rfc_w a) /\ comp (gen_r a) = comp (rfc_r a).

  Lemma mono_w : WritesAll GenMsg W -> WritesAll RfcMsg W.
  Proof. exact (proj1 (guarR_mono_lang GenMsg RfcMsg W R gen_rfc)). Qed.
  Lemma mono_r : ReadsAllR RfcMsg R -> ReadsAllR GenMsg R.
  Proof. exact (proj2 (guarR_mono_lang GenMsg RfcMsg W R gen_rfc)). Qed.

  (** The reader of GenMsg: raw; derived into an unknown item from an
      established reader of RfcMsg; a conflict when the item is out of scope
      or not represented and the other is established. *)
  Definition d_gen_r (a : AlphaEvidence) : evid (ReadsAllR GenMsg R) * src :=
    match gen_r a, rfc_r a with
    | Est p, _ => (Est p, Raw)
    | Unk, Est q => (Est (mono_r q), Derived)
    | Out, Est _ => (Out, Conflict)
    | Unrep, Est _ => (Unrep, Conflict)
    | e, _ => (e, Missing)
    end.
  Definition d_rfc_w (a : AlphaEvidence) : evid (WritesAll RfcMsg W) * src :=
    match rfc_w a, gen_w a with
    | Est p, _ => (Est p, Raw)
    | Unk, Est q => (Est (mono_w q), Derived)
    | Out, Est _ => (Out, Conflict)
    | Unrep, Est _ => (Unrep, Conflict)
    | e, _ => (e, Missing)
    end.

  Definition v_gen a : averdict := decide (gen_w a) (fst (d_gen_r a)) (scope a).
  Definition v_rfc a : averdict := decide (fst (d_rfc_w a)) (rfc_r a) (scope a).
  Definition decideAlpha a : averdict :=
    match v_gen a, v_rfc a with Undecided, Undecided => Undecided | _, _ => Guaranteed end.

  (** Three layers: the raw states, the derived states with their source,
      the verdict of each language and the joint one. *)
  Record AlphaReport : Type := AR {
    raw : list estate; derived : (estate * src) * (estate * src);
    by_gen : averdict; by_rfc : averdict; joint : averdict }.
  Definition reportAlpha a : AlphaReport :=
    AR [state (gen_w a); state (gen_r a); state (rfc_w a); state (rfc_r a); state (scope a)]
       ((state (fst (d_gen_r a)), snd (d_gen_r a)), (state (fst (d_rfc_w a)), snd (d_rfc_w a)))
       (v_gen a) (v_rfc a) (decideAlpha a).

  Theorem report_joint_alpha a : joint (reportAlpha a) = Guaranteed <-> by_gen (reportAlpha a) = Guaranteed \/ by_rfc (reportAlpha a) = Guaranteed.
  Proof. cbn. unfold decideAlpha. destruct (v_gen a), (v_rfc a); intuition congruence. Qed.

  Theorem derive_only_unknown a : (snd (d_gen_r a) = Derived -> state (gen_r a) = UNKNOWN) /\ (snd (d_rfc_w a) = Derived -> state (rfc_w a) = UNKNOWN).
  Proof. unfold d_gen_r, d_rfc_w. destruct (gen_r a), (rfc_r a), (rfc_w a), (gen_w a); cbn; split; congruence. Qed.

  Theorem wf_no_conflict a : WellFormed a -> snd (d_gen_r a) <> Conflict /\ snd (d_rfc_w a) <> Conflict.
  Proof. unfold WellFormed, d_gen_r, d_rfc_w. destruct (gen_r a), (rfc_r a), (rfc_w a), (gen_w a); cbn; intros (X & Y); split; congruence. Qed.

  Theorem decideAlpha_guar a : decideAlpha a = Guaranteed -> GuarR L_alpha W R.
  Proof.
    unfold decideAlpha, v_gen, v_rfc, decide.
    destruct (scope a) as [s| | | |]; [|destruct (gen_w a), (fst (d_gen_r a)), (fst (d_rfc_w a)), (rfc_r a); discriminate ..].
    split; [exact s|].
    destruct (gen_w a) as [p| | | |], (fst (d_gen_r a)) as [q| | | |];
      try (exists GenMsg; split; [left; reflexivity|split; [exact gen_lang|split; assumption]]);
      destruct (fst (d_rfc_w a)) as [p'| | | |], (rfc_r a) as [q'| | | |]; try discriminate;
      exists RfcMsg; (split; [right; left; reflexivity|split; [exact rfc_lang'|split; assumption]]).
  Qed.

  Corollary decideAlpha_sound a : decideAlpha a = Guaranteed -> SysSafe W R.
  Proof. intros D. exact (guarR_sound _ W R (decideAlpha_guar a D)). Qed.

  Definition E {P} (e : evid P) : Prop := state e = ESTABLISHED.
  Definition U {P} (e : evid P) : Prop := state e = UNKNOWN.

  Theorem decideAlpha_iff a : decideAlpha a = Guaranteed <->
    E (scope a) /\ ((E (gen_w a) /\ (E (gen_r a) \/ (U (gen_r a) /\ E (rfc_r a)))) \/
                    (E (rfc_r a) /\ (E (rfc_w a) \/ (U (rfc_w a) /\ E (gen_w a))))).
  Proof.
    unfold decideAlpha, v_gen, v_rfc, decide, d_gen_r, d_rfc_w, E, U.
    destruct (scope a), (gen_w a), (gen_r a), (rfc_w a), (rfc_r a); cbn; intuition congruence.
  Qed.

  (** With well-formed evidence, exactly the three combinations of JDC-R1-A. *)
  Theorem decideAlpha_iff_wf a : WellFormed a -> (decideAlpha a = Guaranteed <->
    E (scope a) /\ ((E (gen_w a) /\ E (gen_r a)) \/ (E (gen_w a) /\ E (rfc_r a)) \/ (E (rfc_w a) /\ E (rfc_r a)))).
  Proof.
    intros Wf. rewrite decideAlpha_iff. unfold WellFormed, E, U in *. destruct Wf as (X & Y).
    destruct (scope a), (gen_w a) as [gw|gw| | |], (gen_r a) as [gr|gr| | |], (rfc_w a) as [rw|rw| | |], (rfc_r a) as [rr|rr| | |];
      cbn in *; try discriminate X; try discriminate Y; try (exfalso; exact (gr (mono_r rr))); try (exfalso; exact (rw (mono_w gw)));
      intuition congruence.
  Qed.

  (** ** TD-F32 *)
  Definition ACompletes (a a' : AlphaEvidence) : Prop :=
    Completes (gen_w a) (gen_w a') /\ Completes (gen_r a) (gen_r a') /\ Completes (rfc_w a) (rfc_w a') /\
    Completes (rfc_r a) (rfc_r a') /\ Completes (scope a) (scope a').

  Lemma completes_preserve {P} (e e' : evid P) : Completes e e' -> E e -> E e'.
  Proof. unfold E. destruct e, e'; cbn; try tauto; discriminate. Qed.

  Theorem decideAlpha_stable a a' : ACompletes a a' -> WellFormed a' -> decideAlpha a = Guaranteed -> decideAlpha a' = Guaranteed.
  Proof.
    intros (C1 & C2 & C3 & C4 & C5) Wf. rewrite (decideAlpha_iff_wf a' Wf), decideAlpha_iff. intros (S & H).
    split; [exact (completes_preserve _ _ C5 S)|].
    destruct H as [(A & [B|(_ & B)])|(A & [B|(_ & B)])].
    - left. split; eapply completes_preserve; eassumption.
    - right; left. split; eapply completes_preserve; eassumption.
    - right; right. split; eapply completes_preserve; eassumption.
    - right; left. split; eapply completes_preserve; eassumption.
  Qed.

  Theorem decideAlpha_final a a' : Final (scope a) -> ACompletes a a' -> decideAlpha a' = Undecided.
  Proof.
    intros Fi (_ & _ & _ & _ & C). unfold decideAlpha, v_gen, v_rfc, decide.
    destruct (scope a); try contradiction; destruct (scope a'); try contradiction;
      destruct (gen_w a'), (fst (d_gen_r a')), (fst (d_rfc_w a')), (rfc_r a'); reflexivity.
  Qed.
  (** ** TD-F40: eligibility for evaluation *)
  Inductive side := Writers | Readers.
  (** Each pair of items whose component-level states differ, with both states. *)
  Definition cnum {P} (e : evid P) : nat := match e with Out => 1 | Unrep => 2 | _ => 0 end.
  Definition conflicts (a : AlphaEvidence) : list (side * estate * estate) :=
    (if cnum (gen_w a) =? cnum (rfc_w a) then [] else [(Writers, state (gen_w a), state (rfc_w a))]) ++
    (if cnum (gen_r a) =? cnum (rfc_r a) then [] else [(Readers, state (gen_r a), state (rfc_r a))]).
  Definition consistent (a : AlphaEvidence) : bool := match conflicts a with [] => true | _ => false end.

  Lemma comp_eqb {P Q} (e : evid P) (f : evid Q) : (cnum e =? cnum f) = true <-> comp e = comp f.
  Proof. destruct e, f; cbn; split; congruence. Qed.

  Theorem consistent_iff a : consistent a = true <-> WellFormed a.
  Proof.
    unfold consistent, conflicts, WellFormed.
    destruct (cnum (gen_w a) =? cnum (rfc_w a)) eqn:X, (cnum (gen_r a) =? cnum (rfc_r a)) eqn:Y; cbn;
      pose proof (comp_eqb (gen_w a) (rfc_w a)) as CX; pose proof (comp_eqb (gen_r a) (rfc_r a)) as CY;
      rewrite X in CX; rewrite Y in CY;
      (split; [intros H; first [discriminate H|split; [apply CX|apply CY]; reflexivity]
              |intros (A & B); first [reflexivity|apply CX in A; discriminate A|apply CY in B; discriminate B]]).
  Qed.

  (** The formal entry for evaluation: a well-formed registration gives its
      report; any other gives the conflicts, with the raw evidence and the
      internal report kept, and is not an evaluation result. *)
  Inductive Submission := Eligible (r : AlphaReport) | Ineligible (c : list (side * estate * estate)) (r : AlphaReport).
  Definition submitAlpha (a : AlphaEvidence) : Submission :=
    match conflicts a with [] => Eligible (reportAlpha a) | c => Ineligible c (reportAlpha a) end.

  Theorem submit_eligible a : (exists r, submitAlpha a = Eligible r) <-> WellFormed a.
  Proof.
    rewrite <- consistent_iff. unfold submitAlpha, consistent. destruct (conflicts a); split.
    - intros _. reflexivity.
    - intros _. eexists. reflexivity.
    - intros (r & E). discriminate E.
    - discriminate.
  Qed.

  Theorem submit_ineligible a : ~ WellFormed a -> exists c r, submitAlpha a = Ineligible c r /\ c <> [] /\ r = reportAlpha a.
  Proof.
    rewrite <- consistent_iff. unfold submitAlpha, consistent. destruct (conflicts a) as [|x c]; [tauto|].
    intros _. exists (x :: c), (reportAlpha a). split; [reflexivity|split; [discriminate|reflexivity]].
  Qed.

  Corollary submit_sound a r : submitAlpha a = Eligible r -> joint r = Guaranteed -> SysSafe W R.
  Proof.
    unfold submitAlpha. destruct (conflicts a); [|discriminate]. intros E J. injection E as <-. exact (decideAlpha_sound a J).
  Qed.
End Entry.

(** Evidence of the full-history contract, as evidence of v1.0. *)
Definition migrate {M R} (e : evid (ReadsAll M R)) : evid (ReadsAllR M R) :=
  match e with Est p => Est (readsAll_R M R p) | Out => Out | Unrep => Unrep | _ => Unk end.

Theorem migrate_state M R (e : evid (ReadsAll M R)) :
  (state (migrate e) = ESTABLISHED <-> state e = ESTABLISHED) /\ state (migrate e) <> REFUTED.
Proof. destruct e; cbn; split; try split; congruence. Qed.

(** ** Examples *)
Definition W1 := eq [msg_chunked].
Definition R1 := eq (stateless (rfc_read lenient_req)).

Lemma r1_scope : InScope R1.
Proof. intros hr <- h. exact (rfc_valid lenient_req). Qed.
Lemma w1_gen : WritesAll GenMsg W1.
Proof. intros w <-. repeat constructor. exact gen_chunked. Qed.
Lemma r1_rfc : ReadsAllR RfcMsg R1.
Proof. apply readsAll_R. intros hr <-. apply hreads_stateless. intros x ts Mx Mt. exact (rfc_reads lenient_req x ts Mx Mt). Qed.

(** A writer of GenMsg and a reader of RfcMsg: each language alone, on the raw
    entries, is undecided; the entry derives the missing items. *)
Theorem derived_needed : let a := AE W1 R1 (Est w1_gen) Unk Unk (Est r1_rfc) (Est r1_scope) in
  decide (gen_w _ _ a) (gen_r _ _ a) (scope _ _ a) = Undecided /\ decide (rfc_w _ _ a) (rfc_r _ _ a) (scope _ _ a) = Undecided /\
  decideAlpha _ _ a = Guaranteed /\ snd (d_gen_r _ _ a) = Derived /\ snd (d_rfc_w _ _ a) = Derived.
Proof. repeat split. Qed.

(** A conflict is reported and not covered. *)
Theorem conflict_reported : let a := AE W1 R1 (Est w1_gen) Out Unk (Est r1_rfc) (Est r1_scope) in
  ~ WellFormed _ _ a /\ snd (d_gen_r _ _ a) = Conflict /\ v_gen _ _ a = Undecided.
Proof. cbn zeta. split; [intros (_ & X); discriminate X|split; reflexivity]. Qed.

(** The two directions of conflict are both reported, and neither is an
    evaluation result, although the internal decision may guarantee. *)
Theorem conflict_readers : let a := AE W1 R1 (Est w1_gen) Out Unk (Est r1_rfc) (Est r1_scope) in
  submitAlpha _ _ a = Ineligible [(Readers, OUT_OF_SCOPE, ESTABLISHED)] (reportAlpha _ _ a).
Proof. reflexivity. Qed.

(** One language refuted, the other guarantees. *)
Definition W2 := eq [msg_lf].
Lemma w2_not_gen : ~ WritesAll GenMsg W2.
Proof.
  destruct lang_tradeoff as ((A & B) & N & _). intros H. apply N. split; [exact H|].
  exact (proj2 (guar_mono GenMsg RfcMsg W2 R1 gen_rfc) B).
Qed.

Theorem one_refuted : let a := AE W2 R1 (Ref w2_not_gen) Unk (Est (proj1 (proj1 lang_tradeoff))) (Est (readsAll_R _ _ (proj2 (proj1 lang_tradeoff)))) (Est r1_scope) in
  Final (gen_w _ _ a) /\ WellFormed _ _ a /\ decideAlpha _ _ a = Guaranteed.
Proof. split; [exact I|split; [split; reflexivity|reflexivity]]. Qed.

Theorem conflict_writers : let a := AE W2 R1 Out Unk (Est (proj1 (proj1 lang_tradeoff))) (Est (readsAll_R _ _ (proj2 (proj1 lang_tradeoff)))) (Est r1_scope) in
  ~ WellFormed _ _ a /\ decideAlpha _ _ a = Guaranteed /\
  submitAlpha _ _ a = Ineligible [(Writers, OUT_OF_SCOPE, ESTABLISHED)] (reportAlpha _ _ a).
Proof. cbn zeta. split; [intros (X & _); discriminate X|split; reflexivity]. Qed.
