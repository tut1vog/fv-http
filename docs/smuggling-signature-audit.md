# SD37：SD 分支的定理签名审计与前提使用审计

本文回应 v4 评审的 SD-R14。SD35 的矩阵（[`smuggling-trusted-base.md`](smuggling-trusted-base.md) §2，由 `scripts/sd-premises.sh` 生成）只检查契约名称是否出现在定理的类型里。它有三个限制：契约出现在结论里也会被标记；出现在否定之下也会被标记；藏在另一个定义里面的依赖认不出来。所以它是**定理签名审计**（Theorem Signature Audit），不是证明项依赖审计。SD35 原文说它「与主线的证明项依赖审计是同一做法」，这句话过强，已在原处标注「SD37 修订」。

本阶段把这两种审计分开，由新脚本 `scripts/sd-signature.py` 一次给出：

| 审计 | 回答的问题 | 做法 | 标记 |
| --- | --- | --- | --- |
| 定理签名审计 | 契约出现在陈述的哪个位置 | 在 `Set Printing All` 下取 Rocq 检查过的类型（节关闭之后）。记号全部展开，`->` 打印成 `forall (_ : _)`，`~` 打印成 `not`。开头的全部约束变量算前提，其余算结论 | `C` 出现在结论里；`N` 出现在结论里的 `not` 之下 |
| 前提使用审计（证明项级） | 证明项是否真的用到这个前提 | 取 `Print` 给出的证明项，开头的 `fun` 约束变量按位置对应类型中的约束变量。约束名是 `_`，或者之后不再出现，就说明证明没有用到这个前提 | `P` 用到；`p` 没用到；`P?` 前提落在证明项开头的 `fun` 之外，无法判定 |
| 定义展开审计 | 契约是否只经由定义间接进入前提 | 从前提类型里出现的 SD 定义出发，沿 `Print` 的定义体逐层展开 | `d` 只经由定义间接出现 |

判定方向是保守的。内层约束变量与前提同名时，没用到的前提可能被误标为 `P`；用到的前提不会被误标为 `p`。所以 `p` 是可靠的「冗余前提」证据，`P` 只是上界。

## 结果

- 当前数目见下方生成节的首行（v1.0：765 条 SD 结果中 181 条提到契约，新增 5 条来自 SDCore（`h1_smuggling_chain`）和 SDCoreJoint（两个统一定理及其非空实例）；v19 时为 744 条中 176 条，新增 7 条来自 SDConsolidate（`h1_exclusive`、`h1_msg_boundary`、`h1_free_boundary`）和 SDChainInt（两个联合执行链级完整性定理及其非空实例）；v18 时为 703 条中 169 条；v17 时为 680 条中 168 条；v16 时为 656 条中 163 条；v15 时为 589 条中 153 条；v14 时为 533 条中 146 条；v13 时为 494 条中 136 条；v12 时为 476 条中 136 条；v11 时为 425 条中 134 条）。
- 6 个前提单元格无法判定（`P?`）。它们的证明项在 `let` 或策略生成的结构之后才引入该前提。
- **2 个前提被证明项判为没有用到**：`SDCarrier.idx_bound` 与 `SDSyntax.locate` 的 `Incr cs`。这两个引理的结论只用列表长度与「最后一个元素」的比较就能推出，不需要单调性。这是签名审计看不到的信息。
- 稳定性前提一表回答 SD-R13：关于执行的结果里，**只有 `SDUnique.record_unique_on` 用 `StableOn`**。`trace_safe` 的全部推论（`exec_refexact`、`h1_exec_msg_provfree_nms`、`exec_no_swallow` 等）仍然以 `accept_stable` 为前提。
- `d` 列：`UWF` 包含 `Incr`，所以以 `UWF` 为前提的定理在 `Incr` 列标 `d`。另外，`record_unique_on` 一类定理的 `Exec` 不经由定义引入任何契约：`Exec` 只引用 `Step`，契约都是显式前提。

矩阵与两张附表由脚本生成，`scripts/check-sd.sh` 每次运行时会重新生成并与本文比对，不一致就失败。

<!-- sd-signature:begin -->

181 of 765 SD results mention a contract; 6 premise cells are undetermined; 2 contract premises are unused by their proof terms.

| theorem | Exec | Reach | RunRec | faithful_tr | accept_stable | StableOn | MsgFaithful | MsgStable | HeadFaithful | WHead | UWF | DWF | InRange | HeadAgree | Incr | Within |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `SDAudit.h1_smuggling_boundary` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDCarrier.incr_le` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P |  |
| `SDCarrier.idx_bound` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | p |  |
| `SDCarrier.pure_end_le` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P | P |
| `SDCarrier.pure_end_ge` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P |  |
| `SDCarrier.pure_aligned` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P | P |
| `SDCarrier.pure_almost` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P | P |
| `SDCarrier.almost_csingle` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P |  |
| `SDCarrier.h1_provfree_iff` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P | P |
| `SDCarrier.h1_struct_iff` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P | P |
| `SDCarrier.h1_no_desync_provfree` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P |  |
| `SDCarrier.h1_smuggle_desync` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P |  |
| `SDCarrier.h1_desync_provfree` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | C | C |
| `SDCausal.mclean_dec` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDCausal.refviolation_split` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDChainInt.h2_joint_chain_integrity` | C |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDChainInt.h3_joint_chain_integrity` | C |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDChainInt.h2_joint_chain_nonvacuous` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDChainInt.h3_joint_chain_nonvacuous` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDConsolidate.h1_exclusive` |  |  |  |  |  |  |  |  |  |  |  | P |  |  |  |  |
| `SDConsolidate.h1_msg_boundary` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDConsolidate.h1_free_boundary` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDContract.commit_decomp` |  | P |  | P | P |  |  |  |  |  |  |  |  |  |  |  |
| `SDContract.commit_msg_end` |  | P |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDContract.exec_ends_nms` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDContract.h1_exec_msg_provfree_nms` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDContract.consumption_msgfaithful` |  |  |  | P |  |  | C |  |  |  |  |  |  |  |  |  |
| `SDContract.mr5c_faithful` |  |  |  | C |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDContract.mr5c_stable` |  |  |  |  | C |  |  |  |  |  |  |  |  |  |  |  |
| `SDContract.msgfaithful_unsatisfiable` |  |  |  | C | C |  | N |  |  |  |  |  |  |  |  |  |
| `SDControls.dwf_incr` |  |  |  |  |  |  |  |  |  |  |  | P |  |  | C |  |
| `SDControls.incrb_spec` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | C |  |
| `SDControls.uwfb_spec` |  |  |  |  |  |  |  |  |  |  | C |  |  |  |  |  |
| `SDControls.dwfb_spec` |  |  |  |  |  |  |  |  |  |  |  | C |  |  |  |  |
| `SDControls.rangeb_inrange` |  |  |  |  |  |  |  |  |  |  |  |  | C |  |  |  |
| `SDControls.rangeb_within` |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | C |
| `SDControls.msgb_spec` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDControls.agreeb_spec` |  |  |  |  |  |  |  |  |  |  |  |  |  | C |  |  |
| `SDControls.wfb_spec` |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | C |
| `SDControls.classify_sound` |  |  |  |  |  |  |  |  |  |  |  |  |  | C |  |  |
| `SDControls.exec_no_swallow` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDCore.h1_smuggling_chain` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDCoreJoint.h2_joint_full` | C |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDCoreJoint.h3_joint_full` | C |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDCoreJoint.h2_joint_full_nonvacuous` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDCoreJoint.h3_joint_full_nonvacuous` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDCorrespondence.incr_mono` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P |  |
| `SDCorrespondence.no_desync_provenance` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P |  |
| `SDCorrespondence.desync_without_smuggling` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | C |  |
| `SDGenericH1.h1_conservative` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDGenericWF.h1_si_formula_incr` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P |  |
| `SDGenericWF.h1_wf` |  |  |  |  |  |  |  |  |  |  | P | P? |  |  | d |  |
| `SDH1.runrec_reach` |  | C | P |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.runrec_inv` |  |  | P | P | P |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.ends_incr` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | C |  |
| `SDH1.recorded_no_desync` |  |  | P | P | P |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.h1_run_provfree_open` |  |  | P | P | P |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.h1_run_provfree_closed` |  |  | P | P | P |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.mr5_faithful` |  |  |  | C |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.mr5_stable` |  |  |  |  | C |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.closing_read_inadequate` |  |  | C |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_runrec` | P |  | C |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.runrec_exec` | C |  | P |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.reach_runrec` |  | P | C |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.reach_exec` | C | P |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_reach` | P | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.runrec_length` |  |  | P |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.runrec_last` |  |  | P |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.runrec_unique` |  |  | P | P | P |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_record_unique` | P |  |  | P | P |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.commit_ends` |  | P |  | P | P |  | P | P |  |  |  |  |  |  |  |  |
| `SDMsg.exec_ends` | P |  |  | P | P |  | P | P |  |  |  |  |  |  |  |  |
| `SDMsg.exec_discard` | P |  |  | P | P |  | P | P |  |  |  |  |  |  |  |  |
| `SDMsg.h1_exec_msg_provfree` | P |  |  | P | P |  | P | P |  |  |  |  |  |  |  |  |
| `SDMsg.exec_open_records` | P |  |  | P | P |  | P | P |  |  |  |  |  |  |  |  |
| `SDMsg.mrx_faithful` |  |  |  | C |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.mrx_not_stable` |  |  |  |  | N |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_x2` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_a` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_b` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.runrec_not_unique` | C |  |  | C | N |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.me5_faithful` |  |  |  |  |  |  | C |  |  |  |  |  |  |  |  |  |
| `SDMsg.me5_stable` |  |  |  |  |  |  |  | C |  |  |  |  |  |  |  |  |
| `SDMsg.consumption_not_msgfaithful` |  |  |  |  |  |  | N |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_closing` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.closing_read_adequate` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.exec_phys` | P |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.otr_lists` | P |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.otr_causal` | P |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.obs_normal_iff` | P |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.obs_normal_consumption` | P |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.real_trace_open` | P |  |  | P | P |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.real_trace_msg` | P |  |  | P | P |  | P | P |  |  |  |  |  |  |  |  |
| `SDObsH1.exec_recx` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDObsH1.h1_obs_adequate` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDPoint.pointwise_iff` |  |  |  |  |  |  |  |  |  |  | P | P | P | C | d |  |
| `SDPoint.refok_all_headagree` |  |  |  |  |  |  |  |  |  |  |  |  |  | C | P |  |
| `SDPoint.no_refviolation_headagree` |  |  |  |  |  |  |  |  |  |  |  |  |  | C | P |  |
| `SDPoint.trace_agree_not_headagree` |  |  |  |  |  |  |  |  |  |  | C | C | C | N |  |  |
| `SDPoint.refok_not_refok2` |  |  |  |  |  |  |  |  |  |  | C | C |  |  |  |  |
| `SDPoint.refok_allows_swallow` |  |  |  |  |  |  |  |  |  |  | C | C | C |  |  |  |
| `SDPoint.truncation_structural` |  |  |  |  |  |  |  |  |  |  | C | C | C |  |  |  |
| `SDPoint.determined_refine` |  |  |  |  |  |  |  |  |  |  | d | d | d |  | d |  |
| `SDPoint.abstraction_sound` |  |  |  |  |  |  |  |  |  |  | d | d | d |  | d |  |
| `SDPoint.abstraction_complete` |  |  |  |  |  |  |  |  |  |  | d | d | d | P? | d |  |
| `SDSemJoint.h2_joint_integrity` | C |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDSemJoint.h3_joint_integrity` | C |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDSemJoint.h2_joint_integrity_nonvacuous` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDSemJoint.h3_joint_integrity_nonvacuous` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDSemPolicy.h1_read_bridge` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDSpec.smuggling_free_iff` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDSpec.smuggling_iff` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDSpec.exec_smuggling_free` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDSynObs.commit_head` |  | P |  | P | P |  |  |  | P |  |  |  |  |  |  |  |
| `SDSynObs.exec_heads` | P |  |  | P | P |  |  |  | P |  |  |  |  |  |  |  |
| `SDSynObs.exec_refexact` | P |  |  | P | P |  | P |  | P | P | C | C | C |  |  |  |
| `SDSynObs.exec_headagree` | P |  |  | P | P |  | P |  | P | P |  |  |  | C |  |  |
| `SDSynObs.mr4_faithful` |  |  |  | C |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDSynObs.me4_faithful` |  |  |  |  |  |  | C |  |  |  |  |  |  |  |  |  |
| `SDSynObs.hb2_whead` |  |  |  |  |  |  |  |  |  | C |  |  |  |  |  |  |
| `SDSynObs.ge3_not_headfaithful` |  |  |  |  |  |  |  |  | N |  |  |  |  |  |  |  |
| `SDSynObs.exec_e` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDSynObs.head_report_matters` | C |  |  | C | C |  | C |  | N | C |  |  |  |  |  |  |
| `SDSyntax.locate` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | p |  |
| `SDSyntax.prev_lt` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P |  |
| `SDSyntax.prev_inj` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P |  |
| `SDSyntax.msrc_rsrc` |  |  |  |  |  |  |  |  |  |  | P | P? |  |  | d |  |
| `SDSyntax.msrc_csrc` |  |  |  |  |  |  |  |  |  |  |  | P |  |  |  |  |
| `SDSyntax.csrc_extra` |  |  |  |  |  |  |  |  |  |  | P |  |  |  | d |  |
| `SDSyntax.aligned_clean` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | P |  |
| `SDSyntax.clean_aligned` |  |  |  |  |  |  |  |  |  |  | P | P? | P? |  | d |  |
| `SDSyntax.mclean_iff` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDSyntax.ref_sound` |  |  |  |  |  |  |  |  |  |  | P |  |  |  | d |  |
| `SDSyntax.ref_iff` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDSyntax.headok_iff` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDSyntax.headagree_iff` |  |  |  |  |  |  |  |  |  |  | P | P | P | C | d |  |
| `SDSyntax.struct_ref_sound` |  |  |  |  |  |  |  |  |  |  | P |  |  |  | d |  |
| `SDSyntax.struct_ref_agree` |  |  |  |  |  |  |  |  |  |  | P | P | P | P | d |  |
| `SDSyntax.ref_violation_iff` |  |  |  |  |  |  |  |  |  |  | P | P | P |  | d |  |
| `SDSyntax.role_of_not_syntactic` |  |  |  |  |  |  |  |  |  |  | C | C | C |  |  |  |
| `SDSyntax.interval_obs_incomplete` |  |  |  |  |  |  |  |  |  |  | C | C |  |  |  |  |
| `SDSyntax.consumption_obs_incomplete` |  |  |  |  |  |  |  |  |  |  | C | C | C |  |  |  |
| `SDSyntax.interval_misses_data_as_struct` |  |  |  |  |  |  |  |  |  |  | C | C | C | N |  |  |
| `SDTransChain.exec_facts` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransChain.exec_hop_si` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransChain.exec_hop_excl` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransChain.exec_hop_indep` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransH23.h2B_indep` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransH23.h2_h1_translation` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransH23.h2_writer_exclusive` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransH23.h3B_indep` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransH23.h3_h1_translation` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransH23.h3_writer_exclusive` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransJoint.h1_bridge` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransJoint.h1_owner` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransJoint.kinv` |  | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDTransJoint.joint_seg` | P |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransJoint.joint_trace` |  |  |  | P | P |  |  |  |  |  |  |  |  |  |  |  |
| `SDTransJointH.h2_joint_e2e` | C |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransJointH.h3_joint_e2e` | C |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransJointH.me_sp_faithful_ok` |  |  |  |  |  |  | C |  |  |  |  |  |  |  |  |  |
| `SDTransJointH.h2_joint_nonvacuous` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDTransJointH.h3_joint_nonvacuous` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDTransRun.h2_exec_of_run` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDTransRun.h2_translation_run` | C |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransRun.h3_exec_of_run` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDTransRun.h3_translation_run` | C |  |  | P | P |  | P |  |  |  |  |  |  |  |  |  |
| `SDTransRun.me_sp_faithful` |  |  |  |  |  |  | C |  |  |  |  |  |  |  |  |  |
| `SDTransRun.h2_translation_nonvacuous` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDTransRun.h3_translation_nonvacuous` | C |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.wire_step` | P |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.exec_alphabet` | P |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.rec_le_pos` | P |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.prev_le_pos` | P |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.exec_det` | P |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.record_unique_on` | P |  |  |  |  | P |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.record_unique_stable` | P? |  |  |  | P |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.mr1_faithful` |  |  |  | C |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.mr1_not_stable` |  |  |  |  | N |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.mr1_stable_on` |  |  |  |  |  | C |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.stable_not_necessary` | C |  |  | C | N |  |  |  |  |  |  |  |  |  |  |  |

Stability premise of every result about executions (`Exec`, `Reach` or `RunRec` among its premises):

| theorem | stability premise |
| --- | --- |
| `SDContract.commit_decomp` | `accept_stable` |
| `SDContract.commit_msg_end` | `accept_stable` |
| `SDContract.exec_ends_nms` | `accept_stable` |
| `SDContract.h1_exec_msg_provfree_nms` | `accept_stable` |
| `SDControls.exec_no_swallow` | `accept_stable` |
| `SDH1.runrec_reach` | none |
| `SDH1.runrec_inv` | `accept_stable` |
| `SDH1.recorded_no_desync` | `accept_stable` |
| `SDH1.h1_run_provfree_open` | `accept_stable` |
| `SDH1.h1_run_provfree_closed` | `accept_stable` |
| `SDMsg.exec_runrec` | none |
| `SDMsg.runrec_exec` | none |
| `SDMsg.reach_runrec` | none |
| `SDMsg.reach_exec` | none |
| `SDMsg.exec_reach` | none |
| `SDMsg.runrec_length` | none |
| `SDMsg.runrec_last` | none |
| `SDMsg.runrec_unique` | `accept_stable` |
| `SDMsg.exec_record_unique` | `accept_stable` |
| `SDMsg.commit_ends` | `accept_stable` |
| `SDMsg.exec_ends` | `accept_stable` |
| `SDMsg.exec_discard` | `accept_stable` |
| `SDMsg.h1_exec_msg_provfree` | `accept_stable` |
| `SDMsg.exec_open_records` | `accept_stable` |
| `SDObs.exec_phys` | none |
| `SDObs.otr_lists` | none |
| `SDObs.otr_causal` | none |
| `SDObs.obs_normal_iff` | none |
| `SDObs.obs_normal_consumption` | none |
| `SDObs.real_trace_open` | `accept_stable` |
| `SDObs.real_trace_msg` | `accept_stable` |
| `SDObsH1.exec_recx` | `accept_stable` |
| `SDObsH1.h1_obs_adequate` | `accept_stable` |
| `SDSemPolicy.h1_read_bridge` | `accept_stable` |
| `SDSpec.exec_smuggling_free` | `accept_stable` |
| `SDSynObs.commit_head` | `accept_stable` |
| `SDSynObs.exec_heads` | `accept_stable` |
| `SDSynObs.exec_refexact` | `accept_stable` |
| `SDSynObs.exec_headagree` | `accept_stable` |
| `SDTransChain.exec_facts` | `accept_stable` |
| `SDTransChain.exec_hop_si` | `accept_stable` |
| `SDTransChain.exec_hop_excl` | `accept_stable` |
| `SDTransChain.exec_hop_indep` | `accept_stable` |
| `SDTransH23.h2B_indep` | `accept_stable` |
| `SDTransH23.h2_h1_translation` | `accept_stable` |
| `SDTransH23.h2_writer_exclusive` | `accept_stable` |
| `SDTransH23.h3B_indep` | `accept_stable` |
| `SDTransH23.h3_h1_translation` | `accept_stable` |
| `SDTransH23.h3_writer_exclusive` | `accept_stable` |
| `SDTransJoint.h1_bridge` | `accept_stable` |
| `SDTransJoint.h1_owner` | `accept_stable` |
| `SDTransJoint.joint_seg` | `accept_stable` |
| `SDUnique.wire_step` | none |
| `SDUnique.exec_alphabet` | none |
| `SDUnique.rec_le_pos` | none |
| `SDUnique.prev_le_pos` | none |
| `SDUnique.exec_det` | none |
| `SDUnique.record_unique_on` | `StableOn` |
| `SDUnique.record_unique_stable` | `accept_stable` |

Contract premises not used by the proof term:

- `SDCarrier.idx_bound`: `SDCorrespondence.Incr cs`
- `SDSyntax.locate`: `SDCorrespondence.Incr cs`

<!-- sd-signature:end -->
