(* PF79 (PF-VIII): the research questions, closed.

   One corollary per question of the final review, each proved from the
   theorems that answer it, and one per original research question
   PF-RQ1–PF-RQ5 (docs/pf-v1.md).  No old result is proved again here:
   every proof only combines existing theorems.

   Final-review questions:
   - Q1 证明失败是否意味着不安全？ No, in general:
     [q1_failure_not_unsafe].
   - Q2 Unknown 是否意味着没有获得知识？ No: [q2_unknown_not_ignorance].
   - Q3 部分证明能否提供严格的条件性保证？ Yes:
     [q3_partial_conditional].
   - Q4 所有证明义务完成是否必然可信？ No, validity and non-vacuity are
     still needed: [q4_discharged_not_trustworthy].
   - Q5 模型安全是否意味着具体系统安全？ Only under transfer conditions:
     [q5_model_not_concrete].
   - Q6 机器检查通过是否意味着部署安全？ No, implementation and
     deployment evidence are still needed: [q6_checked_not_deployed].
   - Q7 证据等级能否完整表达可信程度？ No single level does:
     [q7_no_single_level].

   Original questions (docs/pf-v1.md names RQ3–RQ5; RQ1 and RQ2 are the
   questions of PF-I and PF-II as stated at the top of docs/pf-v1.md and
   docs/pf-v2.md):
   - RQ1 does failing to prove Safe show unsafe?  [rq1_failure_vs_violation]
     (also Q1).
   - RQ2 what does an unfinished proof establish?  [rq2_partial_knowledge]
     (also Q2, Q3).
   - RQ3 where is safety decidable?  [rq3_decidable_scope].
   - RQ4 model–reality transfer in both directions:  [rq4_transfer]
     (PFTransfer.pf40_transfer_table, pf40_transfer_limits).
   - RQ5 three-valued conclusions over a candidate set:
     [rq5_candidates] for the HTTP-free part (sound verdicts on a family
     never conflict and join soundly; an empty candidate set entails
     everything).  The Profile instance is the connection module
     ProfileAssure (candidate_assurance, candidate_assurance_nv, CJudge),
     which a PF file may not import. *)

From Stdlib Require Import List Arith.
From FvHttp Require Import PFTrace PFLogic PFDecide PFProof PFDual PFAssure PFCert PFTransfer PFEvidence PFUnify.
From FvHttp Require PFOblig PFRoute PFInfo PFVerdict PFCons.
Import ListNotations.

(* ================================================================== *)
(* Final-review questions.                                              *)

(* Q1: proof failure does not mean unsafe: a refuted route does not
   refute the goal (PF17); failure at one fuel is not unprovability
   (PF05); unprovability of Safe gives no violation (PF05). *)
Corollary q1_failure_not_unsafe :
  ~ (forall F (R : PFOblig.Route F) st w0,
       PFOblig.Valid R st w0 -> PFOblig.SomeRefuted R st -> ~ PFOblig.Goal F w0) /\
  ~ (forall (S : PSys) (search : Search S) φ n,
       SearchSound S search -> SearchComplete S search -> search n φ = None -> ~ Provable S φ) /\
  ~ (forall (I : Type) M P Pr pr (i : I),
       PFProof.Sound (safety_psys I M P Pr pr) ->
       ~ Provable (safety_psys I M P Pr pr) (SAt i) -> Violation (M i) (P i)).
Proof.
  split; [exact PFRoute.pf17_route_failure_not_falsity|].
  split; [exact single_failure_not_unprovable|exact unprovable_safe_not_implies_violation].
Qed.

(* Q2: Unknown is not ignorance.  A sound Unknown says nothing about the
   system (PF09), but two states that both forget to Unknown carry
   strictly different knowledge, and the better one entails a
   non-trivial conditional guarantee (PF19). *)
Corollary q2_unknown_not_ignorance :
  (exists (F : Fam) (ver : Idx F -> PFVerdict.Verdict) (i j : Idx F),
     PFVerdict.VSound F ver /\ ver i = PFVerdict.VUnknown /\ ver j = PFVerdict.VUnknown /\
     FSafe F i /\ FViol F j) /\
  (PFInfo.forget PFInfo.rt3 PFInfo.D1 = PFVerdict.VUnknown /\
   PFInfo.forget PFInfo.rt3 PFInfo.D2 = PFVerdict.VUnknown /\
   PFInfo.info_lt PFInfo.rt3 PFInfo.D1 PFInfo.D2 /\
   PFOblig.Entails PFInfo.rt3 PFInfo.D2 PFInfo.QC /\ ~ PFOblig.Entails PFInfo.rt3 PFInfo.D1 PFInfo.QC) /\
  ~ exists rec : PFVerdict.Verdict -> (PFOblig.W PFInfo.fr3 -> Prop),
      forall st w, rec (PFInfo.forget PFInfo.rt3 st) w <-> PFOblig.Facts PFInfo.rt3 st w.
Proof.
  split; [exact PFVerdict.unknown_on_both|split; [|exact PFInfo.forget_no_decoder]].
  destruct PFInfo.forget_information_loss as (A & B & C & D & E & _). auto.
Qed.

(* Q3: a partial proof gives a strict conditional guarantee: every state
   entails "residual ⇒ goal" (PF15), the guarantee survives refinement
   (PF18), and an unfinished certificate gives its claim under its
   residual assumptions and External ids (PF76). *)
Corollary q3_partial_conditional :
  (forall F (R : PFOblig.Route F) st,
     PFOblig.Entails R st (fun w => PFOblig.Residual R st w -> PFOblig.Goal F w)) /\
  (forall F (R : PFOblig.Route F) st1 st2 Q,
     PFInfo.stle R st1 st2 -> PFOblig.Entails R st1 Q -> PFOblig.Entails R st2 Q) /\
  (forall den (c : Cert den) l,
     cert_final c = Open l -> CheckedOK den (ce_base c) -> HypsHold den l -> HypsHold den (cert_ext c) ->
     Holds (ce_claim c)).
Proof.
  split; [exact PFRoute.pf15_partial_sound|split; [exact PFInfo.stle_entails|]].
  intros den c l. apply cert_open_sound.
Qed.

(* Q4: all obligations discharged is not enough: a Full report of a
   vacuous claim (PF-VI), a computed Full whose derived entry is false
   (PF61), and an unsatisfiable evidence state that entails everything
   (PF23).  The repairs: a valid history (PFCert.cert_full_sound) and a
   witness (PFCert.cert_full_witness, PF73 Witnessed). *)
Corollary q4_discharged_not_trustworthy :
  (exists kind c d, r_final (report kind c d) = Full /\ Holds c /\ ~ NonVac c /\ (forall x, ~ goal c x)) /\
  (exists kind den c d,
     r_final (report kind c d) = Full /\ Valid den c /\ CheckedOK den d /\ ~ DerivedOK den d /\ ~ Holds c) /\
  (forall F (E : PFCons.Ev F), ~ PFCons.SatE E -> forall Q, PFCons.EntailsE E Q) /\
  (forall den (c : Cert den), CertifiedFull c -> CheckedOK den (ce_base c) -> cert_nonvac c = true ->
     exists x, InScope (cscope (ce_claim c)) x /\ goal (ce_claim c) x).
Proof.
  split; [exact full_vacuous|split; [exact computed_full_unsound|split; [exact PFCons.unsat_entails_all|]]].
  intros den c. apply cert_full_witness.
Qed.

(* Q5: model safety is not concrete safety without transfer conditions:
   without coverage the model is safe and the system is not; with
   coverage and preservation it transfers (PF35); and PF75 puts the two
   conditions in the concrete claim's assumption list. *)
Corollary q5_model_not_concrete :
  (exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
     Preserves alpha PR PM /\ Safe M PM /\ ~ Covers alpha /\ ~ Safe R PR) /\
  (exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
     Covers alpha /\ Safe M PM /\ ~ Preserves alpha PR PM /\ ~ Safe R PR) /\
  (forall R M (alpha : Tr R -> Tr M) PR PM, Covers alpha -> Preserves alpha PR PM -> Safe M PM -> Safe R PR) /\
  (cert_final ui_conc = ConditionalOn [1; 2] /\ Safe ui_R ui_PR).
Proof.
  split; [exact unified_needs_covers|split; [exact unified_needs_preserves|split; [exact safe_transfer|]]].
  destruct unified_instance as (F & _ & _ & _ & _ & S & _). auto.
Qed.

(* Q6: a machine check is not deployment safety: no logical assumption
   left and still false while a refinement is open (PF58); the same for
   an open environment assumption alone. *)
Corollary q6_checked_not_deployed :
  (exists kind den c d, Valid den c /\ Sound den d /\ LogicClosed kind d (hyps c) /\ ~ Holds c) /\
  (exists kind den c d,
     Valid den c /\ Sound den d /\ ~ closed_at kind d (hyps c) KEnv /\
     (forall k', k' <> KEnv -> closed_at kind d (hyps c) k') /\ ~ Holds c).
Proof. split; [exact axiom_closed_not_real|exact (level_separation KEnv)]. Qed.

(* Q7: no single level is faithful to the evidence order (PF57). *)
Corollary q7_no_single_level :
  ~ (forall a b, vle a b \/ vle b a) /\
  (exists a b, level a <= level b /\ ~ vle a b) /\
  ~ exists f : Vec -> nat, forall a b, length a = 2 -> length b = 2 -> (vle a b <-> f a <= f b).
Proof.
  split; [exact vle_not_total|split; [exact level_not_reflect|]].
  apply no_faithful_level. apply le_n.
Qed.

(* ================================================================== *)
(* Original research questions.                                         *)

(* RQ1: ¬Safe gives a violation witness for all systems exactly under
   DNE (PF04), and proof failure is not unsafety (Q1). *)
Corollary rq1_failure_vs_violation :
  ((forall M P, ~ Safe M P -> Violation M P) <-> DNE) /\
  ~ (forall (I : Type) M P Pr pr (i : I),
       PFProof.Sound (safety_psys I M P Pr pr) ->
       ~ Provable (safety_psys I M P Pr pr) (SAt i) -> Violation (M i) (P i)).
Proof. split; [exact calib_not_safe_violation_dne|exact unprovable_safe_not_implies_violation]. Qed.

(* RQ2: an unfinished proof establishes its conditional guarantee, more
   proofs keep every guarantee, and the forgotten verdict loses
   information (PF15, PF18, PF19). *)
Corollary rq2_partial_knowledge :
  (forall F (R : PFOblig.Route F) st,
     PFOblig.Entails R st (fun w => PFOblig.Residual R st w -> PFOblig.Goal F w)) /\
  (forall F (R : PFOblig.Route F) st1 st2 Q,
     PFInfo.stle R st1 st2 -> PFOblig.Entails R st1 Q -> PFOblig.Entails R st2 Q) /\
  PFInfo.info_lt PFInfo.rt3 PFInfo.D1 PFInfo.D2.
Proof.
  split; [exact PFRoute.pf15_partial_sound|split; [exact PFInfo.stle_entails|]].
  destruct PFInfo.forget_information_loss as (_ & _ & C & _). exact C.
Qed.

(* RQ3: decidable on finite trace sets; no finite depth bound certifies
   Safe; a two-way decider on nat-indexed decidable properties costs LPO
   (PF06–PF08). *)
Corollary rq3_decidable_scope :
  (forall A (P : A -> Prop) (Pdec : forall a, {P a} + {~ P a}),
     SoundSafe (list_fam A P) (list_dec A P Pdec)) /\
  (forall k, exists (L : FLTS) (P : list (FLbl L) -> Prop) (Pdec : forall t, {P t} + {~ P t}),
     (forall j, j <= k -> SafeUpTo L P j) /\ Violation (flts_sys L) P) /\
  (forall d, SoundSafe seq_fam d -> SoundViol seq_fam d -> LPO).
Proof. split; [exact list_dec_soundsafe|split; [exact upto_not_safe|exact seq_sound_both_lpo]]. Qed.

(* RQ4: the transfer table and its limits (PF40). *)
Corollary rq4_transfer :
  (forall R M (alpha : Tr R -> Tr M) PR PM,
     (Covers alpha -> Preserves alpha PR PM -> Safe M PM -> Safe R PR) /\
     (Reflects alpha -> ReflectsP alpha PR PM -> Violation M PM -> Violation R PR)) /\
  (exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
     Covers alpha /\ Preserves alpha PR PM /\ Violation M PM /\ Safe R PR).
Proof.
  split.
  - intros R M alpha PR PM. destruct (pf40_transfer_table R M alpha PR PM) as (A & B & _). auto.
  - destruct pf40_transfer_limits as (_ & _ & C & _). exact C.
Qed.

(* RQ5, HTTP-free part: sound verdicts on a family never conflict and
   join soundly (PF09); an empty candidate set (an unsatisfiable
   evidence state) entails every conclusion, so non-emptiness is a
   separate check (PF23). *)
Corollary rq5_candidates :
  (forall F v1 v2, PFVerdict.VSound F v1 -> PFVerdict.VSound F v2 -> forall i, ~ PFVerdict.vconflict (v1 i) (v2 i)) /\
  (forall F v1 v2, PFVerdict.VSound F v1 -> PFVerdict.VSound F v2 ->
     PFVerdict.VSound F (fun i => PFVerdict.vjoin (v1 i) (v2 i))) /\
  (forall F (E : PFCons.Ev F), ~ PFCons.SatE E -> forall Q, PFCons.EntailsE E Q).
Proof.
  split; [exact PFVerdict.vsound_no_conflict|split; [exact PFVerdict.vjoin_sound|exact PFCons.unsat_entails_all]].
Qed.
