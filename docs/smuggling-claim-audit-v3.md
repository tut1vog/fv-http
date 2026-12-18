# SD27：第三版陈述的逐条核对（Claim Audit v3）

本文核对基线 v3（[`smuggling-definition-v3.md`](smuggling-definition-v3.md)）中与评审意见 SD-R9 到 SD-R12 有关的陈述。格式与 SD09、SD17 相同：**成立**、**过度**（已在 v3 原文标出「SD27 修订」并收窄）、**已补证**。v3 原文共 13 处标注。

| # | 原陈述（v3 位置） | 所引定理的实际内容 | 判定 | 处理 |
| --- | --- | --- | --- | --- |
| C1 | §5「`StructViolation` 恰好在 `HeadAgree` 下不遗漏」；§5 表「区间来源对参照完全，当且仅当 `HeadAgree`」；R66；§9 结论 5「这一前提不可去掉」 | `headagree_iff` 是逐消息的：`(∀ j, MClean j → RefOK j) ↔ HeadAgree`；`struct_ref_agree` 只给出 `HeadAgree → (StructViolation ↔ RefViolation)` | **过度**（SD-R9） | 收窄为「逐消息完全」。**已补证**：`SDPoint.pointwise_iff`（`HeadAgree` 等价于两种判定逐消息一致）；`refok_all_headagree`、`no_refviolation_headagree`（没有参照违反的轨迹满足 `HeadAgree`）；`trace_agree_not_headagree`（轨迹级等价成立而 `HeadAgree` 不成立，两边由不同消息见证）。「不可去掉」只指一般定理不能删去该前提 |
| C2 | §3「O9 因此解决」；O9「已解决」；§9 结论 1 | 在 `MsgFaithful`（与 `MsgStable`）这一抽象契约下成立 | **过度**（SD-R10） | 改为「抽象层已解决，实例化待完成」。**已补证**：`SDContract.consumption_msgfaithful`（不关闭的读取器用消耗结束即满足契约）；`msgfaithful_unsatisfiable`（一个忠实、稳定的关闭读取器，没有任何消息结束报告能满足契约） |
| C3 | §1「所以唯一性需要稳定性」；§9 结论 2「这一点已证明为必要」 | `runrec_not_unique` 只说明「只有忠实」不够 | **过度**（SD-R11） | **已补证**：`SDUnique.record_unique_on`（写入字母表上的稳定性就足够，不需要忠实）；`stable_not_necessary`（一个忠实、不满足 `accept_stable` 的读取器，所有可达状态上记录都唯一）。所以 `accept_stable` 充分但不必要 |
| C4 | R45 前提栏「`faithful_tr`、`accept_stable`」 | 证明用了两者 | 成立，但前提多余 | `record_unique_stable` 只用 `accept_stable` |
| C5 | R47–R49 与 §7 第 2 条：「关闭读取另需 `MsgFaithful`、`MsgStable`……说明这些前提不能省略」 | 证明用了 `MsgStable` | **过度** | **已补证**：`SDContract.commit_decomp` 证明提交时读取器手里的字节以整条下一个写入开头，`MsgFaithful` 可以直接作用；`exec_ends_nms`、`h1_exec_msg_provfree_nms` 去掉了 `MsgStable` |
| C6 | §5「独立参照」 | `RefOK` 不用 `role_of`、`StructViolation`，但它本身是建模选择 | 成立（独立性），需补充范围（SD-R12） | **已补证**范围：`SDPoint.refok_not_refok2`（更细的语法给出更强的参照，`RefOK` 依赖头部/正文二分）；`refok_allows_swallow`（每条消息都满足 `RefOK`，但一整个上游请求落在丢弃区间）；`refok_split`、`truncation_structural`（截短只改变正文内容，不改变结构） |
| C7 | §7 第 3 条：`hs`、`gs`「尚未从 `CompTrace` 的执行中导出」 | 当时如此 | 成立，现已补证 | `SDSynObs.exec_refexact`：在 `HeadFaithful`、`WHead` 下，每个执行导出的配置都良构、在范围内，每条消息都 `RefExact`；`exec_headagree`；`head_report_matters`：去掉 `HeadFaithful`，消息轨迹满足 `ProvFree` 而违反参照 |
| C8 | O14 | 开放 | 已补证（充分性与必要性分开） | C3 |
| C9 | §6 R62、R63「不可定义性（见证）」 | 两组见证配置 | 成立 | **已补证**为不可定义性定理：`SDPoint.no_msg_definition`、`no_cons_definition`（没有任何只依赖相应偏移的性质与参照或消息来源判定一致） |
| C10 | §2「`obs_normal_iff` …… 对每个执行」 | 成立 | 成立 | 无 |

## 评审意见与本阶段的对应

| 评审意见 | 对应 |
| --- | --- |
| SD-R9：`HeadAgree` 的量词层次 | C1；`SDPoint` 的 SD28 部分 |
| SD-R10：`MsgFaithful` 的实现假设 | C2、C5；`SDContract` |
| SD-R11：稳定性必要性表述过强 | C3、C4；`SDUnique` |
| SD-R12：`RefOK` 的参照范围 | C6、C7；`SDPoint` 的 SD32–SD34 部分、`SDSynObs` |
