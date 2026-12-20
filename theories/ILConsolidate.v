(** * IL-F01 (file ILConsolidate): IL v1.0, one entry point

    The interoperability-language branch (IL01–IL180) in one file.  No
    result is proved again: each theorem below restates an existing one
    (its proof is that result), so that the statements a reader needs
    are in one place and the freeze ([scripts/il-freeze.py]) can protect
    them.  Each closure theorem of a phase is quoted by its type
    ([ltac:(let T := type of X in exact T)]): the statement is the
    closure's own, not a new conjunction.

    Order, as in [docs/interoperability-language-summary.md]: the final
    guarantee first ([il_e2e_recv], [il_e2e_send], [il_sd_safe], what it
    does not give: [il_integrity_boundary]), then the bridge to ES
    ([il_es_contract]), then the language theory (maximality, Galois
    connection, coding, online realisability, finite state, resources),
    then HTTP (profile reduction, independent grammars, the gap, decision
    of [Repr], the Weak boundary).

    Model only: nothing is run against an implementation. *)

From Stdlib Require Import List.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompStream CompTrace CompInst.
From FvHttp Require Import SDCorrespondence SDCarrier SDH1 SDMsg SDTrans SDTransChain SDAudit.
From FvHttp Require Import ILCore ILByte ILCode ILOnline ILFinite ILResidual ILCompute ILProfile ILSender ILSyntax ILRecv
  ILDecode ILResource ILRepr ILWeak ILPending ILDecide ILExec ILSD.
Import ListNotations.

(** ** The final guarantee: from the HTTP grammars to SD boundary safety *)

(** Writes in the independent receiver grammar, read by any RFC profile:
    every execution keeps the observation prefix, its SD trace is
    provenance-free, and there is no boundary violation. *)
Theorem il_e2e_recv q s t :
  SDMsg.Exec byte qwrite V qw_bytes RecvL (spec_view_mr q) (s :: t) ->
  prefix_by eq (s_got _ _ _ s) (map qw_view (s_fwd _ _ _ s)) /\
  ProvFree P_h1 (SDCarrier.ctrace (SDH1.ends byte qwrite qw_bytes (s_fwd _ _ _ s))
                   (recm byte qwrite V qw_bytes (me_rem (spec_view_mr q)) (s :: t))) /\
  ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem (spec_view_mr q)) (s :: t) s).
Proof. exact (e2e_recv q s t). Qed.

(** The independent sender grammar: [SendBO] is the canonical part of
    [RecvBO] ([ILRecv.send_canon]), so its writes have the same guarantee. *)
Definition SendL : lang := fun w => SendBO (qw_bytes w) (qw_view w).

Theorem il_e2e_send q s t :
  SDMsg.Exec byte qwrite V qw_bytes SendL (spec_view_mr q) (s :: t) ->
  ProvFree P_h1 (SDCarrier.ctrace (SDH1.ends byte qwrite qw_bytes (s_fwd _ _ _ s))
                   (recm byte qwrite V qw_bytes (me_rem (spec_view_mr q)) (s :: t))) /\
  ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem (spec_view_mr q)) (s :: t) s).
Proof.
  apply spec_sd_safe_sub. intros w H. apply ilp_recv. exact (proj1 (proj1 (send_canon _ _) H)).
Qed.

(** The abstract form: Persistent compatibility and stability. *)
Theorem il_sd_safe_main : ltac:(let T := type of ILSD.il_sd_safe in exact T).
Proof. exact ILSD.il_sd_safe. Qed.

(** What the guarantee does not give. *)
Theorem il_integrity_boundary : ltac:(let T := type of ILSD.integrity_boundary in exact T).
Proof. exact ILSD.integrity_boundary. Qed.

Theorem il_sd_closure : ltac:(let T := type of ILSD.sd_closure in exact T).
Proof. exact ILSD.sd_closure. Qed.

(** ** The bridge to the execution semantics *)

Theorem il_es_contract L mr :
  ESContract L mr <-> CompatP L (fone (pkeep mr)) /\ accept_stable mr.
Proof. exact (es_contract_iff L mr). Qed.

Theorem il_es_greatest L mr :
  ESContract L mr <-> WF (fone (pkeep mr)) /\ accept_stable mr /\ sub L (ILp (fone (pkeep mr))).
Proof. exact (es_contract_greatest L mr). Qed.

Theorem il_exec_closure : ltac:(let T := type of ILExec.exec_closure in exact T).
Proof. exact ILExec.exec_closure. Qed.

(** ** Language theory *)

Theorem il_greatest B : WF B -> greatest (fun L => CompatP L B) (ILp B).
Proof. exact (ILp_is_greatest B). Qed.

Theorem il_galois_main L B : WF B /\ sub L (ILw B) <-> fsub B (gfam L).
Proof. exact (il_galois L B). Qed.

Theorem il_prefix_code B : ix B -> forall w1 w2 s, ILp B w1 -> ILp B w2 ->
  qw_bytes w1 ++ s = qw_bytes w2 -> s = [] /\ qw_view w1 = qw_view w2.
Proof. exact (ilp_prefix_view B). Qed.

Theorem il_rel_char : ltac:(let T := type of ILCode.rel_char in exact T).
Proof. exact ILCode.rel_char. Qed.

Theorem il_online_char : ltac:(let T := type of ILFinite.online_char in exact T).
Proof. exact ILFinite.online_char. Qed.

Theorem il_finite_state : ltac:(let T := type of ILCompute.finite_state_iff in exact T).
Proof. exact ILCompute.finite_state_iff. Qed.

Theorem il_realizability : ltac:(let T := type of ILCompute.realizability_hierarchy in exact T).
Proof. exact ILCompute.realizability_hierarchy. Qed.

Theorem il_resources : ltac:(let T := type of ILResource.resource_closure in exact T).
Proof. exact ILResource.resource_closure. Qed.

(** ** HTTP *)

Theorem il_profile_reduction w :
  ILp fam_spec w <-> be_spec strict (qw_bytes w) = Some (qw_m w, qw_t w, qw_body w, []).
Proof. exact (ilp_spec_char w). Qed.

Theorem il_weak_lenient w : ILw fam_spec w <-> weak_at (be_spec lenient) w.
Proof. exact (ilw_lenient w). Qed.

Theorem il_recv_grammar w : ILp fam_spec w <-> RecvBO (qw_bytes w) (qw_view w).
Proof. exact (ilp_recv w). Qed.

Theorem il_send_grammar w : Sat qw_ok w <-> SendBO (qw_bytes w) (qw_view w).
Proof. exact (sat_send w). Qed.

Theorem il_send_canon x v : SendBO x v <-> RecvBO x v /\ Canonical x.
Proof. exact (send_canon x v). Qed.

Theorem il_gap_classes : ltac:(let T := type of ILRecv.gap_classes in exact T).
Proof. exact ILRecv.gap_classes. Qed.

Theorem il_repr_classes : ltac:(let T := type of ILRepr.repr_classes in exact T).
Proof. exact ILRepr.repr_classes. Qed.

Theorem il_repr_closure : ltac:(let T := type of ILRepr.repr_closure in exact T).
Proof. exact ILRepr.repr_closure. Qed.

Theorem il_pers_online_not_finite : ltac:(let T := type of ILRepr.ilp_online_not_finite in exact T).
Proof. exact ILRepr.ilp_online_not_finite. Qed.

Theorem il_weak_closure : ltac:(let T := type of ILWeak.weak_closure in exact T).
Proof. exact ILWeak.weak_closure. Qed.

Theorem il_pending_closure : ltac:(let T := type of ILPending.pending_closure in exact T).
Proof. exact ILPending.pending_closure. Qed.

Theorem il_decide_closure : ltac:(let T := type of ILDecide.decide_closure in exact T).
Proof. exact ILDecide.decide_closure. Qed.
