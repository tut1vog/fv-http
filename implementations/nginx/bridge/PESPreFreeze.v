(** * PES155: PESPreFreeze, the candidate PES 1.0 baseline entry

    One file that loads every PES theory and both nginx bridges and names
    the candidate main statements of PES01–PES155, one alias per
    statement, grouped by stage.  An alias is the original proof term:
    [Print Assumptions] on it is [Print Assumptions] on the original.

    - [scripts/pes-freeze.py] reads the alias list below, prints each
      statement with [Check] and the core definitions with [Print], and
      compares them with the candidate manifest [docs/pes-v1-candidate.txt].
      PES-IV-C does not freeze: the manifest is the candidate list that
      the FINAL round freezes.
    - [scripts/pes-audit.sh] is the unified audit: it builds this file,
      checks that every alias is closed under the global context, and
      runs the matrix, freeze-candidate and dependency checks.
    - Summary and status of each statement: [docs/pes-v16.md].

    No axiom; no new definition beyond the aliases. *)
From FvHttp Require PESChain PESChainInst PESCodec PESContracts PESCorr PESCorrEntry PESCross PESDomain PESEntry PESExec PESExecEntry PESH1 PESInc PESJoint PESJointInstance PESJointInv PESMigrate PESObs PESRel PESResp PESState PESStream PESStreamMigrate PESSys PESSysEntry PESTrans PESWriter.
From FvNgxBridge Require PESNgxChain PESNgxRfc.

(** ** PES-I (PES01–PES10) *)
Definition pes09_h1 := @PESH1.pes09_h1.
Definition pes09_ext := @PESH1.pes09_ext.
Definition contract_not_compat := @PESH1.contract_not_compat.
Definition pes_vacuous := @PESH1.pes_vacuous.
Definition pes06_contracts := @PESContracts.pes06_contracts.

(** ** PES-II-A (PES11–PES20) *)
Definition pes18 := @PESWriter.pes18.
Definition pes18_rfc := @PESWriter.pes18_rfc.
Definition compat_independent := @PESWriter.compat_independent.

(** ** PES-II-B (PES21–PES30) *)
Definition pes28 := @PESState.pes28.
Definition pes29_writer := @PESState.pes29_writer.
Definition scontract_iff := @PESState.scontract_iff.
Definition pes21_not_h1 := @PESState.pes21_not_h1.

(** ** PES-II-C (PES31–PES40, PES-F02) *)
Definition pes37 := @PESInc.pes37.
Definition pes38 := @PESInc.pes38.
Definition pes39 := @PESInc.pes39.
Definition pesf02_gap := @PESInc.pesf02_gap.

(** ** PES-III-A (PES41–PES50), PES-F04 *)
Definition pes48 := @PESJoint.pes48.
Definition pes41_gap := @PESJoint.pes41_gap.
Definition pesf04 := @PESJointInstance.pesf04.

(** ** PES-III-B (PES51–PES60) *)
Definition pes54 := @PESObs.pes54.
Definition pes55 := @PESObs.pes55.
Definition pes56_nonunique := @PESObs.pes56_nonunique.
Definition pes58 := @PESObs.pes58.
Definition pes59 := @PESObs.pes59.

(** ** PES-III-C1 (PES61–PES70) *)
Definition pes63 := @PESCodec.pes63.
Definition pes64 := @PESCodec.pes64.
Definition pes64_domain := @PESCodec.pes64_domain.
Definition pes65_info := @PESCross.pes65_info.
Definition pes67_ctx := @PESCross.pes67_ctx.
Definition pes66 := @PESTrans.pes66.
Definition pes66_gap := @PESTrans.pes66_gap.
Definition pes68_echo_lost := @PESCodec.pes68_echo_lost.
Definition pes69_final := @PESMigrate.pes69_final.

(** ** PES-III-C1-B (PES71–PES80) *)
Definition pes73 := @PESDomain.pes73.
Definition pes74 := @PESDomain.pes74.
Definition pes75_not_global := @PESDomain.pes75_not_global.
Definition pes77 := @PESDomain.pes77.
Definition pes78_jinv := @PESJointInv.pes78_jinv.

(** ** PES-III-C2-A (PES81–PES90) *)
Definition pes83 := @PESStream.pes83.
Definition pes84 := @PESStream.pes84.
Definition pes85 := @PESStream.pes85.
Definition pes86 := @PESStream.pes86.
Definition pes87 := @PESStream.pes87.
Definition pes88_prefix_strict := @PESStream.pes88_prefix_strict.
Definition pes89_final := @PESStreamMigrate.pes89_final.

(** ** PES-III-C2-B (PES91–PES100) *)
Definition pes95_online := @PESResp.pes95_online.
Definition pes96 := @PESResp.pes96.
Definition pes99_final := @PESEntry.pes99_final.
Definition pes99_legal_final := @PESEntry.pes99_legal_final.

(** ** PES-III-D1 (PES101–PES110) *)
Definition pes109 := @PESExec.pes109.
Definition pes109_components := @PESExecEntry.pes109_components.

(** ** PES-III-D2 (PES111–PES120, PES-F11) *)
Definition pes113 := @PESSys.pes113.
Definition pes112 := @PESSys.pes112.
Definition pes116_iff := @PESSys.pes116_iff.
Definition jsys_safe := @PESSys.jsys_safe.
Definition pes117_det := @PESSys.pes117_det.
Definition pes117_nondet := @PESSys.pes117_nondet.
Definition pes118 := @PESSys.pes118.
Definition pes119 := @PESSysEntry.pes119.
Definition pes119_ord := @PESSysEntry.pes119_ord.
Definition pes119_state := @PESSysEntry.pes119_state.
Definition pes119_instance := @PESSysEntry.pes119_instance.

(** ** PES-IV-A (PES121–PES130) *)
Definition pes125_state := @PESCorr.pes125_state.
Definition pes125 := @PESCorr.pes125.
Definition pes127_close := @PESCorr.pes127_close.
Definition pes129 := @PESCorrEntry.pes129.
Definition pes130_on := @PESCorrEntry.pes130_on.
Definition pes128_instance := @PESCorrEntry.pes128_instance.

(** ** PES-IV-B (PES131–PES140, PES-F12) *)
Definition chain_aseq := @PESChain.chain_aseq.
Definition pes138 := @PESChain.pes138.
Definition pes140_impl := @PESChain.pes140_impl.
Definition pes139_rfc := @PESChainInst.pes139_rfc.
Definition pes139 := @PESChainInst.pes139.

(** ** PES-IV-B-FINAL (PES141–PES145, PES-F13) *)
Definition ka_model := @PESChainInst.ka_model.
Definition pes143 := @PESNgxChain.pes143.
Definition pes144 := @PESNgxRfc.pes144.

(** ** PES-IV-C (PES149) *)
Definition rel_sd_attr := @PESRel.rel_sd_attr.
Definition rel_attr_guar := @PESRel.rel_attr_guar.
Definition rel_sd_guar := @PESRel.rel_sd_guar.
Definition rel_guar_not_causal := @PESRel.rel_guar_not_causal.
Definition rel_causal_not_guar := @PESRel.rel_causal_not_guar.
Definition rel_attr_not_guar := @PESRel.rel_attr_not_guar.
Definition rel_attr_not_causal := @PESRel.rel_attr_not_causal.
Definition rel_causal_not_attr := @PESRel.rel_causal_not_attr.
