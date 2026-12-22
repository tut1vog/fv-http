(** * TD-F30-TD-F32 (file TDAlphaEntry): the entry of TD-alpha over L_alpha

    TD-IV-C, docs/td-iv-c-v1.md.  [TDAlphaMulti.decideF] takes any list of
    languages.  The entry of the candidate takes exactly the evidence of the
    two fixed languages, by name.

    - TD-F30.  [AlphaEvidence]: five items, each named by its language.
      [decideAlpha], [reportAlpha]; [decideAlpha_guar]: a guarantee is a
      guarantee by [L_alpha].
    - TD-F31.  The entry completes the evidence along GenMsg in RfcMsg
      before it decides: a writer of GenMsg is a writer of RfcMsg, a reader
      of RfcMsg is a reader of GenMsg.  Only establishment is carried, and
      the report says where each item comes from ([src]).
      [decideAlpha_iff]: the guarantee is exactly the three admissible
      combinations; [derived_needed]: the raw entries alone stay undecided.
    - TD-F32.  [ACompletes]: completion of every item, as
      [TDAlphaDef.Completes].  [decideAlpha_stable], [decideAlpha_final];
      [completes_preserve]: completion preserves establishment, the
      weaker condition of [TDAlphaMulti.decideF_stable].
      [one_refuted]: a refuted language does not stop the other.

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec JCComp TDLayer TDContract TDAlpha TDAlphaDef TDAlphaMulti.
Import ListNotations.

Section Entry.
  Variables (W : list bytes -> Prop) (R : hdesc -> Prop).

  Record AlphaEvidence : Type := AE {
    gen_w : evid (WritesAll GenMsg W); gen_r : evid (ReadsAll GenMsg R);
    rfc_w : evid (WritesAll RfcMsg W); rfc_r : evid (ReadsAll RfcMsg R);
    scope : evid (InScope R) }.

  Inductive src := Raw | Derived | Missing.

  (** The reader of GenMsg: raw, or derived from an established reader of RfcMsg. *)
  Definition d_gen_r (a : AlphaEvidence) : evid (ReadsAll GenMsg R) * src :=
    match gen_r a with
    | Est p => (Est p, Raw)
    | e => match rfc_r a with Est q => (Est (proj2 (guar_mono GenMsg RfcMsg W R gen_rfc) q), Derived) | _ => (e, Missing) end
    end.
  (** The writer of RfcMsg: raw, or derived from an established writer of GenMsg. *)
  Definition d_rfc_w (a : AlphaEvidence) : evid (WritesAll RfcMsg W) * src :=
    match rfc_w a with
    | Est p => (Est p, Raw)
    | e => match gen_w a with Est q => (Est (proj1 (guar_mono GenMsg RfcMsg W R gen_rfc) q), Derived) | _ => (e, Missing) end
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

  Theorem decideAlpha_guar a : decideAlpha a = Guaranteed -> GuarF L_alpha W R.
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
  Proof. intros D. exact (guarF_sound _ W R (decideAlpha_guar a D)). Qed.

  Definition E {P} (e : evid P) : Prop := state e = ESTABLISHED.

  Theorem decideAlpha_iff a : decideAlpha a = Guaranteed <->
    E (scope a) /\ ((E (gen_w a) /\ (E (gen_r a) \/ E (rfc_r a))) \/ (E (rfc_r a) /\ (E (rfc_w a) \/ E (gen_w a)))).
  Proof.
    unfold decideAlpha, v_gen, v_rfc, decide, d_gen_r, d_rfc_w, E.
    destruct (scope a), (gen_w a), (gen_r a), (rfc_w a), (rfc_r a); cbn; intuition congruence.
  Qed.

  (** ** TD-F32 *)
  Definition ACompletes (a a' : AlphaEvidence) : Prop :=
    Completes (gen_w a) (gen_w a') /\ Completes (gen_r a) (gen_r a') /\ Completes (rfc_w a) (rfc_w a') /\
    Completes (rfc_r a) (rfc_r a') /\ Completes (scope a) (scope a').

  Lemma completes_preserve {P} (e e' : evid P) : Completes e e' -> E e -> E e'.
  Proof. unfold E. destruct e, e'; cbn; try tauto; discriminate. Qed.

  Theorem decideAlpha_stable a a' : ACompletes a a' -> decideAlpha a = Guaranteed -> decideAlpha a' = Guaranteed.
  Proof.
    intros (C1 & C2 & C3 & C4 & C5). rewrite !decideAlpha_iff. intros (S & H). split; [exact (completes_preserve _ _ C5 S)|].
    destruct H as [(A & [B|B])|(A & [B|B])]; [left|left|right|right]; split; try (left; eapply completes_preserve; eassumption);
      try (right; eapply completes_preserve; eassumption); eapply completes_preserve; eassumption.
  Qed.

  Theorem decideAlpha_final a a' : Final (scope a) -> ACompletes a a' -> decideAlpha a' = Undecided.
  Proof.
    intros Fi (_ & _ & _ & _ & C). unfold decideAlpha, v_gen, v_rfc, decide.
    destruct (scope a); try contradiction; destruct (scope a'); try contradiction;
      destruct (gen_w a'), (fst (d_gen_r a')), (fst (d_rfc_w a')), (rfc_r a'); reflexivity.
  Qed.
End Entry.

(** ** Examples *)
Definition W1 := eq [msg_chunked].
Definition R1 := eq (stateless (rfc_read lenient_req)).

Lemma r1_scope : InScope R1.
Proof. intros hr <- h. exact (rfc_valid lenient_req). Qed.
Lemma w1_gen : WritesAll GenMsg W1.
Proof. intros w <-. repeat constructor. exact gen_chunked. Qed.
Lemma r1_rfc : ReadsAll RfcMsg R1.
Proof. intros hr <-. apply hreads_stateless. intros x ts Mx Mt. exact (rfc_reads lenient_req x ts Mx Mt). Qed.

(** A writer of GenMsg and a reader of RfcMsg: each language alone, on the raw
    entries, is undecided; the entry derives the missing items. *)
Theorem derived_needed : let a := AE W1 R1 (Est w1_gen) Unk Unk (Est r1_rfc) (Est r1_scope) in
  decide (gen_w _ _ a) (gen_r _ _ a) (scope _ _ a) = Undecided /\ decide (rfc_w _ _ a) (rfc_r _ _ a) (scope _ _ a) = Undecided /\
  decideAlpha _ _ a = Guaranteed /\ snd (d_gen_r _ _ a) = Derived /\ snd (d_rfc_w _ _ a) = Derived.
Proof. repeat split. Qed.

(** One language refuted, the other guarantees: refutation is final for its
    item only, not for the entry. *)
Definition W2 := eq [msg_lf].
Lemma w2_not_gen : ~ WritesAll GenMsg W2.
Proof.
  destruct lang_tradeoff as ((A & B) & N & _). intros H. apply N. split; [exact H|].
  exact (proj2 (guar_mono GenMsg RfcMsg W2 R1 gen_rfc) B).
Qed.

Theorem one_refuted : let a := AE W2 R1 (Ref w2_not_gen) Unk (Est (proj1 (proj1 lang_tradeoff))) (Est (proj2 (proj1 lang_tradeoff))) (Est r1_scope) in
  Final (gen_w _ _ a) /\ decideAlpha _ _ a = Guaranteed.
Proof. split; [exact I|reflexivity]. Qed.
