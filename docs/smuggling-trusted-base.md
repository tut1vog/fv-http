# SD35：SD 分支的可信基与前提矩阵

本文有两部分：建模层的可信基（没有被证明、由建模选择承担的内容），以及由 Rocq 检查过的前提矩阵。

## 1. 可信基

| # | 项 | 承担它的定义 | 证据：去掉它会怎样 |
| --- | --- | --- | --- |
| T1 | 单跳执行模型：一个前端、一条连接、一个后端，写入、中止、交付、读取、拒绝、关闭任意交错 | `CompTrace.Step` | 多跳（O3）、多路复用（O2）不在内 |
| T2 | 读取器忠实 | `faithful_tr` | `trace_safe` 及其推论的前提；记录唯一性不需要它（`SDUnique.record_unique_stable`） |
| T3 | 读取器稳定（只需在写入字母表上；**SD37 修订**：这一弱化只对记录唯一性 `record_unique_on` 证明过，`trace_safe` 及其全部推论仍以 `accept_stable` 为前提，见 [`smuggling-signature-audit.md`](smuggling-signature-audit.md) 稳定性一表） | `accept_stable`、`SDUnique.StableOn` | `runrec_not_unique`：忠实而不稳定时记录不唯一；`stable_not_necessary`：`accept_stable` 不必要 |
| T4 | 消息结束报告 | `MsgFaithful` | `consumption_not_msgfaithful`、`closing_read_adequate`：用消耗结束代替时关闭读取不可信；`msgfaithful_unsatisfiable`：某些关闭读取器无法满足 |
| T5 | 头部结束报告 | `SDSynObs.HeadFaithful`、`WHead` | `head_report_matters`：去掉后参照违反而 `ProvFree` 成立 |
| T6 | 两种语法角色（头部、正文） | `SDSyntax.srole`、`RefOK` | `SDPoint.refok_not_refok2`：更细的语法给出更强的参照 |
| T7 | 参照允许截短 | `RefOK` 的 `me_j ≤ cs_i` | `refok_split`、`truncation_structural`：截短只影响内容；在忠实读取器的执行上不出现（`exec_refexact`） |
| T8 | 参照只看提交了的消息 | `RefOK` | `refok_allows_swallow`：整条请求被丢弃时仍全部 `RefOK` |
| T9 | 身份按位置 | `ctrace`、`otr` | 在单连接 H1 上是自然的；多路复用上不成立 |
| T10 | 策略 `P_h1` | `one_to_one` | `h1_rel_irrelevant`：关系字段不起作用 |

`MsgStable` 不在可信基中：`SDContract.h1_exec_msg_provfree_nms` 证明它多余。

## 2. 前提矩阵

由 `scripts/sd-premises.sh` 生成。脚本对 `theories/SD*.v` 中每条 `Theorem`、`Lemma`、`Corollary` 取 Rocq **检查过的类型**（节关闭之后的类型），列出其中出现的契约。节里声明了而证明没有用到的假设不会出现在类型里，所以矩阵反映的是证明实际依赖的前提，而不是源文件声明的前提。这与主线的证明项依赖审计是同一做法。（**SD37 修订**：过强。本矩阵是**定理签名审计**：它不区分前提与结论、肯定与否定，也看不到经由定义的依赖；「证明实际依赖」只对节假设成立，对陈述中显式写出的前提不成立。前提的证明项使用情况见 [`smuggling-signature-audit.md`](smuggling-signature-audit.md)，那里发现两条显式前提并未被证明使用。）

读法：

- 一行中出现 `Exec`、`Reach` 或 `RunRec`，表示结论是关于 `CompTrace` 执行的；
- 见证定理（具体反例）在结论里提到契约（例如 `~ accept_stable mr1`），它们的勾号表示「陈述中出现」，不是前提；
- `MsgStable` 一列只在 `SDMsg` 的原有定理中出现，`SDContract` 的对应定理不再需要它。

| theorem | Exec | Reach | RunRec | faithful_tr | accept_stable | StableOn | MsgFaithful | MsgStable | HeadFaithful | WHead | UWF | DWF | InRange | HeadAgree | Incr | Within |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `SDCarrier.incr_le` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDCarrier.idx_bound` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDCarrier.pure_end_le` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ |
| `SDCarrier.pure_end_ge` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDCarrier.pure_aligned` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ |
| `SDCarrier.pure_almost` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ |
| `SDCarrier.almost_csingle` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDCarrier.h1_provfree_iff` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ |
| `SDCarrier.h1_struct_iff` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ |
| `SDCarrier.h1_no_desync_provfree` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDCarrier.h1_smuggle_desync` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDCarrier.h1_desync_provfree` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ |
| `SDContract.commit_decomp` |  | ✓ |  | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDContract.commit_msg_end` |  | ✓ |  | ✓ | ✓ |  | ✓ |  |  |  |  |  |  |  |  |  |
| `SDContract.exec_ends_nms` | ✓ |  |  | ✓ | ✓ |  | ✓ |  |  |  |  |  |  |  |  |  |
| `SDContract.h1_exec_msg_provfree_nms` | ✓ |  |  | ✓ | ✓ |  | ✓ |  |  |  |  |  |  |  |  |  |
| `SDContract.consumption_msgfaithful` |  |  |  | ✓ |  |  | ✓ |  |  |  |  |  |  |  |  |  |
| `SDContract.mr5c_faithful` |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDContract.mr5c_stable` |  |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDContract.msgfaithful_unsatisfiable` |  |  |  | ✓ | ✓ |  | ✓ |  |  |  |  |  |  |  |  |  |
| `SDCorrespondence.incr_mono` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDCorrespondence.no_desync_provenance` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDCorrespondence.desync_without_smuggling` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDH1.runrec_reach` |  | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.runrec_inv` |  |  | ✓ | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.ends_incr` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDH1.recorded_no_desync` |  |  | ✓ | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.h1_run_provfree_open` |  |  | ✓ | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.h1_run_provfree_closed` |  |  | ✓ | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.mr5_faithful` |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.mr5_stable` |  |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDH1.closing_read_inadequate` |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_runrec` | ✓ |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.runrec_exec` | ✓ |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.reach_runrec` |  | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.reach_exec` | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_reach` | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.runrec_length` |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.runrec_last` |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.runrec_unique` |  |  | ✓ | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_record_unique` | ✓ |  |  | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.commit_ends` |  | ✓ |  | ✓ | ✓ |  | ✓ | ✓ |  |  |  |  |  |  |  |  |
| `SDMsg.exec_ends` | ✓ |  |  | ✓ | ✓ |  | ✓ | ✓ |  |  |  |  |  |  |  |  |
| `SDMsg.exec_discard` | ✓ |  |  | ✓ | ✓ |  | ✓ | ✓ |  |  |  |  |  |  |  |  |
| `SDMsg.h1_exec_msg_provfree` | ✓ |  |  | ✓ | ✓ |  | ✓ | ✓ |  |  |  |  |  |  |  |  |
| `SDMsg.exec_open_records` | ✓ |  |  | ✓ | ✓ |  | ✓ | ✓ |  |  |  |  |  |  |  |  |
| `SDMsg.mrx_faithful` |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.mrx_not_stable` |  |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_x2` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_a` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_b` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.runrec_not_unique` | ✓ |  |  | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.me5_faithful` |  |  |  |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |
| `SDMsg.me5_stable` |  |  |  |  |  |  |  | ✓ |  |  |  |  |  |  |  |  |
| `SDMsg.consumption_not_msgfaithful` |  |  |  |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |
| `SDMsg.exec_closing` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDMsg.closing_read_adequate` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.exec_phys` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.otr_lists` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.otr_causal` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.obs_normal_iff` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.obs_normal_consumption` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.real_trace_open` | ✓ |  |  | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDObs.real_trace_msg` | ✓ |  |  | ✓ | ✓ |  | ✓ | ✓ |  |  |  |  |  |  |  |  |
| `SDPoint.pointwise_iff` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ | ✓ |  |  |
| `SDPoint.refok_all_headagree` |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ |  |
| `SDPoint.no_refviolation_headagree` |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ |  |
| `SDPoint.trace_agree_not_headagree` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ | ✓ |  |  |
| `SDPoint.refok_not_refok2` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ |  |  |  |  |
| `SDPoint.refok_allows_swallow` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ |  |  |  |
| `SDPoint.truncation_structural` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ |  |  |  |
| `SDPoint.abstraction_complete` |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |  |
| `SDSynObs.commit_head` |  | ✓ |  | ✓ | ✓ |  |  |  | ✓ |  |  |  |  |  |  |  |
| `SDSynObs.exec_heads` | ✓ |  |  | ✓ | ✓ |  |  |  | ✓ |  |  |  |  |  |  |  |
| `SDSynObs.exec_refexact` | ✓ |  |  | ✓ | ✓ |  | ✓ |  | ✓ | ✓ | ✓ | ✓ | ✓ |  |  |  |
| `SDSynObs.exec_headagree` | ✓ |  |  | ✓ | ✓ |  | ✓ |  | ✓ | ✓ |  |  |  | ✓ |  |  |
| `SDSynObs.mr4_faithful` |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDSynObs.me4_faithful` |  |  |  |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |
| `SDSynObs.hb2_whead` |  |  |  |  |  |  |  |  |  | ✓ |  |  |  |  |  |  |
| `SDSynObs.ge3_not_headfaithful` |  |  |  |  |  |  |  |  | ✓ |  |  |  |  |  |  |  |
| `SDSynObs.exec_e` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDSynObs.head_report_matters` | ✓ |  |  | ✓ | ✓ |  | ✓ |  | ✓ | ✓ |  |  |  |  |  |  |
| `SDSyntax.locate` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDSyntax.prev_lt` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDSyntax.prev_inj` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDSyntax.msrc_rsrc` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ |  |  |  |  |
| `SDSyntax.msrc_csrc` |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |  |  |  |
| `SDSyntax.csrc_extra` |  |  |  |  |  |  |  |  |  |  | ✓ |  |  |  |  |  |
| `SDSyntax.aligned_clean` |  |  |  |  |  |  |  |  |  |  |  |  |  |  | ✓ |  |
| `SDSyntax.clean_aligned` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ |  |  |  |
| `SDSyntax.mclean_iff` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ |  |  |  |
| `SDSyntax.ref_sound` |  |  |  |  |  |  |  |  |  |  | ✓ |  |  |  |  |  |
| `SDSyntax.ref_iff` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ |  |  |  |
| `SDSyntax.headok_iff` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ |  |  |  |
| `SDSyntax.headagree_iff` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ | ✓ |  |  |
| `SDSyntax.struct_ref_sound` |  |  |  |  |  |  |  |  |  |  | ✓ |  |  |  |  |  |
| `SDSyntax.struct_ref_agree` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ | ✓ |  |  |
| `SDSyntax.ref_violation_iff` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ |  |  |  |
| `SDSyntax.role_of_not_syntactic` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ |  |  |  |
| `SDSyntax.interval_obs_incomplete` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ |  |  |  |  |
| `SDSyntax.consumption_obs_incomplete` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ |  |  |  |
| `SDSyntax.interval_misses_data_as_struct` |  |  |  |  |  |  |  |  |  |  | ✓ | ✓ | ✓ | ✓ |  |  |
| `SDUnique.wire_step` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.exec_alphabet` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.rec_le_pos` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.prev_le_pos` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.exec_det` | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.record_unique_on` | ✓ |  |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.record_unique_stable` | ✓ |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.mr1_faithful` |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.mr1_not_stable` |  |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.mr1_stable_on` |  |  |  |  |  | ✓ |  |  |  |  |  |  |  |  |  |  |
| `SDUnique.stable_not_necessary` | ✓ |  |  | ✓ | ✓ |  |  |  |  |  |  |  |  |  |  |  |
