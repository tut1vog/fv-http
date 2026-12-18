# SD17：第二版陈述的逐条核对（Claim Audit v2）

本文核对基线 v2（[`smuggling-definition-v2.md`](smuggling-definition-v2.md)）中 R32–R41 的适用范围，以及评审意见 SD-R5 到 SD-R8 涉及的陈述。格式与 SD09 的 [`smuggling-claim-audit.md`](smuggling-claim-audit.md) 相同。

- **成立**：文档陈述与定理一致；
- **过度**：文档陈述比定理强，已在 v2 原文标出「SD17 修订」并收窄；
- **已补证**：原陈述过度或缺少支撑，第三阶段补上了定理。

## 1. 统一的适用范围

R32–R36 的执行域都是 `SDCarrier.ctrace cs es`。它有四个特点，v2 没有逐条写明：

1. **规范化的事件顺序**：先列出全部写入（每个写入是一次接受加一次转发），再列出全部提交。真实运行中写入与提交是交错的。
2. **按位置的身份**：第 `i` 个写入的身份是 `i`（`cw i`），第 `j` 次提交的身份是 `j`（`cd cs es j`）。
3. **按区间派生的来源与角色**：来源是与提交区间重叠的写入；角色由 `role_of` 决定，即提交起点是否等于写入起点。这是区间起点的判断，不是对消息语法角色的判断（SD-R5）。
4. **策略 `P_h1 = one_to_one (fun _ _ => True)`**：关系恒真。`SDObs.h1_rel_irrelevant` 证明 `ProvFree` 根本不读关系字段，起作用的只是 `p_fanin = false`、`p_fanout = false`、`p_order = true`、`p_self = False`。所以关系恒真不是放宽，但也说明这些定理与内容完整性无关。

因此 R32–R36 的准确读法是：**在规范化的 HTTP/1.1 字节区间轨迹 `ctrace` 上，满足所列前提时**。第三阶段补上了第一点的语义保持（SD19，见 B1），第三点的语义差距由 SD22–SD25 刻画（见 B8、B11）。

## 2. 逐条核对

| # | 原陈述（v2 位置） | 所引定理的实际内容 | 判定 | 处理 |
| --- | --- | --- | --- | --- |
| B1 | R32：`ProvFree P_h1 (ctrace) ↔ AlmostBoundary`；§8 结论 3「在 H1 的统一执行域上，失步与走私的关系现在是精确的」 | 定理只对 `ctrace cs es` 成立，前提 `Incr cs`、`Incr es`、`Within` | **过度**（SD-R6） | 原文标注，收窄为「在规范化的 `ctrace` 上」。**已补证**规范化保持判定：`SDObs.obs_normal_iff`，对 `CompTrace` 的每个执行（任意读取器），真实交错的轨迹 `otr` 与 `ctrace` 的 `ProvFree P_h1` 判定相同 |
| B2 | R33：`StructIntegrity (ctrace) ↔ ProvFree P_h1 (ctrace)`；§2「不遗漏（只在 H1 载体上）」 | 等价是相对 `ProvFree P_h1`、在区间派生来源下的 | **过度**（SD-R5、SD-R6） | 原文标注。「不遗漏」只是相对 `ProvFree P_h1`。相对独立参照 `RefOK`，区间来源会漏掉同一写入内的头部边界分歧：`SDSyntax.interval_misses_data_as_struct` |
| B3 | R34：`¬ProvFree P_h1 (ctrace) → Desync`；§4.2「走私 ⟹ 失步」 | 前件是 `ctrace` 上的 `ProvFree` 违反 | 成立（范围按 §1 读） | 原文标注范围 |
| B4 | R35、R36 | 同上，`ctrace` 上 | 成立（范围按 §1 读） | 原文标注范围 |
| B5 | R37、R38：`CompTrace` 运行 → 派生轨迹 `ProvFree`；§3「已验证来源：`RunRec`」 | `RunRec s es → …`；没有证明每个可达状态都有记录，也没有说明记录是否唯一（SD-R7） | **过度** | 原文标注。**已补证**：`SDMsg.reach_runrec`（`Reach s → ∃ es, RunRec s es`）；`exec_runrec`、`runrec_exec`（记录是执行的函数，`RunRec` 恰好是这些函数值）；`runrec_unique`（忠实且稳定的读取器，记录由状态唯一决定）；`runrec_not_unique`（忠实但不稳定的读取器，同一状态有两个执行、两个不同记录）。两条唯一性陈述都不预设 |
| B6 | R39 与 §3：「要让关闭读取也可信，读取器需要分别报告消息结束位置与消耗结束位置」（O9） | 当时没有定理 | **已补证** | `SDMsg.h1_exec_msg_provfree`：在 `MsgFaithful`、`MsgStable` 下，按消息结束位置派生的轨迹对每个执行（含关闭读取）满足 `ProvFree P_h1`；`closing_read_adequate`：O9 的例子中消息记录 `[3]`、消耗记录 `[5]`、丢弃区间 `[3,5)`；`consumption_not_msgfaithful`：消耗结束位置本身不满足 `MsgFaithful` |
| B7 | §4.2：「`ctrace` 与真实交错的差别只影响 `Causality` 的读法……没有单独形式化」 | 当时没有定理 | **已补证** | `SDObs.nc_transfer`：除 `Causality` 外，`ProvFree` 只依赖接受列表与提交列表；`order_matters`：`Causality` 确实对顺序敏感；`otr_causal`：`CompTrace` 的真实轨迹总是因果的（任意读取器） |
| B8 | §2：「接收方提交的某个请求，把某个上游请求的**数据**当成了自己的**消息结构**。这正是……消息来源纯性违反」 | `StructViolation` 只看 `role_of`，即提交起点是否等于写入起点 | **过度**（SD-R5） | 原文标注。`SDSyntax.role_of_not_syntactic`：两个方向都不一致。一个例子里下游头部用了上游正文（`rsrc … SHead SBody`），区间角色却全是 `KMsg`；另一个例子里只有同角色的字节对应，区间角色却是 `KData`。准确的读法是：「某次提交的（消息）区间与某个写入重叠，但不从该写入的起点开始」 |
| B9 | §3 的表：已验证来源「证明了与执行语义一致」 | `runrec_inv` 对消耗区间成立，最后一次关闭读取除外 | 成立（v2 已写明例外） | 现在由消息记录覆盖例外（B6） |
| B10 | §8 结论 4：「唯一的缺口是关闭读取（R39）」 | 当时如此 | 成立，现已关闭 | B6 |
| B11 | §8 结论 2：`StructViolation`「在 H1 载体上不遗漏（R33）」 | 同 B2 | **过度** | 原文标注。相对独立参照：`SDSyntax.struct_ref_sound`（`StructViolation` ⟹ 参照违反，在消息轨迹上）；`struct_ref_agree`（在 `HeadAgree` 下等价）；`ref_violation_iff`（一般情形下，参照违反恰好是 `StructViolation`，或者对齐的消息出现头部边界分歧） |
| B12 | O11：「不误收的全称形式：在什么执行类上，所有非结构违反的 `ProvFree` 违反都不是走私」 | 若把「走私」定义为 `StructViolation`，命题循环（SD-R8） | **表述有循环** | 重新表述为相对独立参照的比较，见 v3 §5。参照 `RefOK` 只用两侧解析器的头部结束、消息结束位置定义，不用 `role_of`、`csrc` 或 `StructViolation` |
| B13 | R40、R41 | 未定 | 成立（陈述本身是「未定」） | 不变；R41（O2）按评审建议继续暂缓 |
| B14 | R37 的前提栏「写入非空」 | 定理还要求读取器忠实且稳定 | 成立 | 无 |

## 3. 评审意见与本阶段的对应

| 评审意见 | 对应 |
| --- | --- |
| SD-R5：`role_of` 是区间起点判断，未证明等于消息结构语义 | B8、B11；`SDSyntax` 的三种来源（`csrc`、`msrc`、`rsrc`）、`role_of_not_syntactic`、`ref_iff`、`headok_iff` |
| SD-R6：`h1_struct_iff` 的适用范围窄 | §1、B1–B4；`SDObs.obs_normal_iff`、`h1_rel_irrelevant` |
| SD-R7：缺少 `Reach ⇒ ∃ RunRec`，唯一性不应预设 | B5；`SDMsg` 的 SD18 部分 |
| SD-R8：O11 循环 | B12；`SDSyntax.RefOK` 与 SD25 的定理 |
