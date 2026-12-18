# SD26：请求走私的形式化定义——基线 v3

第三阶段（SD17–SD26）的主题是**来源语义的可信性与执行观察的充分性**，回应 v2 评审的 SD-R5 到 SD-R8。核心问题是：

> 一个 HTTP 消息的哪些字节真正构成了它的来源？这种来源能否从系统的执行语义中独立、可靠地确定？

按评审要求，以下内容不变：`ProvFree` 的原有语义；`StructViolation` 的 v2 候选定义；`AlmostBoundary` 的已有证明；`CompTrace` 的现有安全定理。新的语义全部通过新定义和精化关系引入，放在四个新文件中。v2 中的过度陈述已在原处标注「SD17 修订」。

| 任务 | 交付 |
| --- | --- |
| SD17 陈述核对 v2 | [`smuggling-claim-audit-v2.md`](smuggling-claim-audit-v2.md)；v2 原文 10 处「SD17 修订」标注 |
| SD18 记录的覆盖 | `theories/SDMsg.v`（`Exec`、`recf`、`reach_runrec`、`exec_runrec`、`runrec_exec`、`runrec_last`、`runrec_unique`、`runrec_not_unique`） |
| SD19 观察语义 | `theories/SDObs.v`（`ProvFreeNC`、`nc_transfer`、`order_matters`、`otr`、`otr_causal`、`obs_normal_iff`、`real_trace_open`、`real_trace_msg`、`h1_rel_irrelevant`） |
| SD20 消息与消耗 | `theories/SDMsg.v`（`MsgFaithful`、`MsgStable`、`recm`、`exec_ends`、`exec_discard`、`exec_open_records`） |
| SD21 关闭读取 | `theories/SDMsg.v`（`h1_exec_msg_provfree`、`closing_read_adequate`、`consumption_not_msgfaithful`） |
| SD22 来源语义 | `theories/SDSyntax.v`（`msrc`、`rsrc`、`msrc_rsrc`、`role_of_not_syntactic`） |
| SD23 来源可靠性 | `theories/SDSyntax.v`（`msrc_csrc`、`csrc_extra`、`msrc_eq_csrc`、`msrc_is_ctrace`、`ref_sound`、`struct_ref_sound`） |
| SD24 来源完全性 | `theories/SDSyntax.v`（`mclean_iff`、`interval_obs_incomplete`、`consumption_obs_incomplete`） |
| SD25 定义充分性 | `theories/SDSyntax.v`（`RefOK`、`ref_iff`、`headok_iff`、`headagree_iff`、`struct_ref_agree`、`ref_violation_iff`、`interval_misses_data_as_struct`） |
| SD26 基线 v3 | 本文 |

检查：`scripts/check-sd.sh` 对 `theories/SD*.v` 中全部 226 条 `Theorem`、`Lemma`、`Corollary` 运行 `Print Assumptions`，全部「Closed under the global context」（v2 为 151 条）。没有 `Admitted`，没有公理。

## 1. 执行与记录（SD18）

`SDMsg.Exec h` 是 `CompTrace` 的一次执行，表示为它经过的状态列表（最新的在前）；`recf h` 是它产生的记录，即每次提交后接收方的位置。记录是执行的**函数**。SD-R7 区分的四件事分别是：

| 问题 | 结论 | 定理 |
| --- | --- | --- |
| 每个可达状态都有记录吗？ | 是，任意读取器 | `reach_runrec : Reach s → ∃ es, RunRec s es`；`reach_exec` |
| 每个执行都产生记录吗？ | 是，任意读取器；`RunRec s es` 恰好是「某个到达 `s` 的执行的记录是 `es`」 | `exec_runrec`、`runrec_exec` |
| 记录是否唯一？ | 忠实且稳定的读取器：是。一般：否 | `runrec_unique`；`runrec_not_unique` |
| 到达同一状态的不同执行是否恢复同一历史？ | 同上 | `exec_record_unique`；`runrec_not_unique` |

`runrec_not_unique` 的读取器 `mrx` 满足 `faithful_tr`，但不满足 `accept_stable`：恰好两个字节时它取一个请求并消耗这两个字节，更长的输入上它不会做同样的决定。两个执行写入相同、交付的分段不同，到达同一状态，记录分别是 `[4; 6]` 和 `[2; 6]`。所以唯一性需要稳定性；只靠忠实不够。**SD27 修订**（[`smuggling-claim-audit-v3.md`](smuggling-claim-audit-v3.md) C3）：这只说明不能只靠忠实；没有证明稳定性是必要的。`SDUnique.record_unique_on` 证明只需写入字母表上的稳定性（不需要忠实），`stable_not_necessary` 给出一个不满足 `accept_stable`、记录却唯一的读取器。另有一条不需要任何前提的事实：记录的最后一项就是接收方当前的位置（`runrec_last`）。

## 2. 观察语义（SD19）

`ctrace` 把全部写入放在全部提交之前。`SDObs.otr` 是同一执行按真实顺序生成的 SD 轨迹：写入步骤产生接受与转发，提交步骤产生提交，来源仍由最终的偏移派生。

- `nc_transfer`：`ProvFree` 去掉 `Causality` 后的部分（`ProvFreeNC`）只依赖接受列表和提交列表，与事件顺序无关。证明的关键是 `aidx_le_iff`：接受事件在轨迹中的先后，与它们在接受列表中的先后一致，所以 `OrderPres` 也不受顺序影响。
- `order_matters`：`Causality` 对顺序敏感。同样的事件，只把一次提交移到它的写入之前，`ProvFree` 就不成立。
- `otr_causal`：对**任意读取器**（不要求忠实或稳定），真实轨迹都满足 `Causality`。理由是物理的：提交消耗的字节已经交付，交付的字节已经写入；中止写入留下的尾部不属于任何写入，而中止之后前端不再写入。
- `obs_normal_iff`：因此对每个执行，以及任何不晚于消耗记录的记录（消耗记录本身、SD20 的消息记录），

  ```
  ProvFree P_h1 (otr …)  ↔  ProvFree P_h1 (ctrace …)
  ```

  也就是说，在 `CompTrace` 上，规范化不改变判定；在一般的 SD 轨迹上，规范化会改变判定（`order_matters`）。
- `real_trace_open`、`real_trace_msg`：v2 的单跳结论，以及本阶段关闭读取的结论，直接在真实轨迹上成立。
- `h1_rel_irrelevant`：`P_h1` 中关系恒真对 `ProvFree` 没有影响，因为 `ProvFree` 不读关系字段。

## 3. 消息结束与消耗结束（SD20、SD21）

读取器另外给出 `me : list A → nat`，即它取出的消息在可用字节中的结束位置。消耗结束位置是 `length x - length r`。两个前提是：

```
MsgFaithful : P w → mr (wbytes w ++ y) = MAcc … → me (wbytes w ++ y) = length (wbytes w)
MsgStable   : mr x = MAcc … → me (x ++ z) = me x
```

`recm h` 是同一执行的消息结束记录。在忠实、稳定、`MsgFaithful`、`MsgStable` 下：

- `exec_ends`：每个消息结束都是对应写入的结束；每个消耗结束都不早于它；
- `exec_discard`：两者只在**关闭的接收方的最后一次提交**上不同，差出来的区间 `[me_j, ce_j)` 是被丢弃的字节；
- `exec_open_records`：接收方打开时，两份记录相同；
- `h1_exec_msg_provfree`：按消息结束派生的轨迹，对**每个执行**（含关闭读取）满足 `ProvFree P_h1`。

O9 因此解决。`closing_read_adequate` 把 v2 的反例重新走了一遍：消息记录 `[3]`，消耗记录 `[5]`，丢弃区间 `[3,5)`；消息轨迹满足 `ProvFree`，消耗轨迹不满足。`consumption_not_msgfaithful` 说明消耗结束位置本身不满足 `MsgFaithful`，所以 O9 恰好就是两个位置的差别。关闭读取的证明前提是：**读取器报告的消息结束满足 `MsgFaithful` 与 `MsgStable`**。

> **SD27 修订**（C2、C5）：O9 应读作**抽象层已解决，实例化待完成**。`MsgStable` 是多余的（`SDContract.h1_exec_msg_provfree_nms`）；`MsgFaithful` 是实现必须承担的义务，对不关闭的读取器可以免费满足（`consumption_msgfaithful`），对某些关闭读取器根本无法满足（`msgfaithful_unsatisfiable`）。

## 4. 三种来源（SD22–SD24）

`SDSyntax` 在 H1 字节流上给两侧都加上语法：写入 `i` 是 `[prev cs i, cs_i)`，其中头部（请求行与头字段）是 `[prev cs i, hs_i)`，正文是 `[hs_i, cs_i)`；下游消息 `j` 从 `ms j = prev ce j` 开始，头部是 `[ms j, gs_j)`，正文是 `[gs_j, me_j)`，`[me_j, ce_j)` 被消耗后丢弃。

| 来源 | 定义 | 角色的含义 |
| --- | --- | --- |
| 区间（消耗）来源 | `csrc cs ce j i k`：消耗区间与写入重叠 | 起点是否对齐（`role_of`） |
| 消息来源 | `msrc j i k`：消息区间与写入重叠 | 同上 |
| 语法角色来源 | `rsrc j i dr ur`：消息 `j` 的 `dr` 段（头部或正文）与写入 `i` 的 `ur` 段共享字节 | 语法角色本身 |

`DataAsStruct j := ∃ i, rsrc j i SHead SBody` 是「上游的数据被下游当作消息结构」的字面意思；`StructAsData` 是反方向。

**关系（SD22）：**

- `msrc_rsrc`：两者对「哪些写入是来源」的判断一致；
- `role_of_not_syntactic`：对角色的判断两个方向都不一致（SD-R5）。一个配置里下游头部用了上游正文，区间角色却全是 `KMsg`；另一个配置里只有同角色的字节对应（上游一个头部被下游切成两个头部），区间角色却是 `KData`。

**可靠性（SD23）：**

- `msrc_csrc`：消息来源包含在消耗来源中；`csrc_extra`：多出来的来源一定与丢弃区间相交；`msrc_eq_csrc`：没有丢弃时两者相同；
- `msrc_is_ctrace`：只有最后一次提交有丢弃时（SD20 的 `exec_discard` 保证了这一点），消息来源恰好是 `ctrace cs me` 的派生来源；
- `ref_sound`：消息来源中出现 `KData`，下游消息就一定不是上游消息（见 §5 的参照）。

**完全性（SD24）：**

- `mclean_iff`：消息来源看到的恰好是「消息从某个写入的起点开始，并在该写入内结束」；
- `interval_obs_incomplete`：两个配置的 `cs`、`ce`、`me` 相同、头部结束位置不同，参照判定不同。所以**头部结束位置不在偏移中**，任何只看 `cs ce me` 的判定都无法与参照一致；
- `consumption_obs_incomplete`：两个配置的 `cs`、`ce` 相同、消息结束不同，消息来源的判定不同。所以只看消耗结束不够（这正是 O9）。

## 5. 定义的充分性：独立参照（SD25）

SD-R8 指出：若把「走私」定义为 `StructViolation`，O11（不误收的全称形式）是循环的。本阶段引入一个只用两侧解析器的语法位置定义的参照：

```
RefOK j := ∃ i, ms j = prev cs i ∧ gs_j = hs_i ∧ me_j ≤ cs_i
RefViolation := ∃ j, ¬RefOK j
```

即下游消息 `j` **就是**某个上游请求：起点相同，头部相同，在该请求内结束（正文可以被截短）。它不使用 `role_of`、`csrc`、`StructViolation`。

| 结论 | 定理 |
| --- | --- |
| `RefOK j ↔ MClean j ∧ HeadOK j` | `ref_iff` |
| 对齐且在写入内结束的消息，头部边界分歧恰好是 `DataAsStruct`、`StructAsData` 或 `EndInHead` 之一 | `headok_iff` |
| 区间来源对参照是**可靠的**：`StructViolation (ctrace cs me) → RefViolation` | `struct_ref_sound` |
| 区间来源对参照**逐消息完全**（每条区间干净的消息都满足参照），当且仅当 `HeadAgree`；`HeadAgree` 足以保证轨迹级等价（**SD27 修订** C1：轨迹级等价不推出 `HeadAgree`，见 `SDPoint.trace_agree_not_headagree`） | `headagree_iff`、`struct_ref_agree` |
| 一般情形：`RefViolation ↔ StructViolation (ctrace cs me) ∨` 对齐消息上的头部边界分歧 | `ref_violation_iff` |
| 不完全的见证：`ProvFree P_h1`、无 `StructViolation`，但有 `DataAsStruct`、有 `RefViolation`，`HeadAgree` 不成立 | `interval_misses_data_as_struct` |

于是 O11 可以非循环地表述并在 H1 载体上回答：**在消息轨迹上，`StructViolation` 不误收（相对 `RefOK`）；它恰好在 `HeadAgree` 下不遗漏；不满足 `HeadAgree` 时，漏掉的恰好是同一写入内的头部边界分歧。**

> **SD27 修订**（C1，SD-R9）：「恰好在 `HeadAgree` 下」是**逐消息**意义上的。轨迹级的 `StructViolation ↔ RefViolation` 可以在 `HeadAgree` 不成立时成立（两边由不同的消息见证），见 `SDPoint.trace_agree_not_headagree`。

## 6. 逻辑关系矩阵 v3

R1–R22 见 `smuggling-definition.md` §3，R23–R41 见 `smuggling-definition-v2.md` §6（R32–R39 的适用范围已按 SD17 收窄）。下表是新增的。

| # | 关系 | 分类 | Rocq | 前提或备注 |
| --- | --- | --- | --- | --- |
| R42 | `Reach s → ∃ es, RunRec s es` | 蕴含 | `SDMsg.reach_runrec` | 任意读取器 |
| R43 | `RunRec s es ↔ ∃ h, Exec (s :: h) ∧ recf (s :: h) = es` | 等价 | `exec_runrec`、`runrec_exec` | 任意读取器 |
| R44 | 记录的最后一项等于当前位置 | 已证 | `runrec_last` | 任意读取器 |
| R45 | 记录由状态唯一决定 | 附加前提（蕴含） | `runrec_unique`、`exec_record_unique` | `faithful_tr`、`accept_stable`（**SD27 修订** C4：忠实不需要，见 `SDUnique.record_unique_stable`） |
| R46 | 忠实 ⇏ 记录唯一 | 独立（反例） | `runrec_not_unique` | 读取器不稳定 |
| R47 | 消息结束 = 写入结束 ≤ 消耗结束 | 附加前提（蕴含） | `exec_ends` | 忠实、稳定、`MsgFaithful`、`MsgStable`（**SD27 修订** C5：`MsgStable` 多余，见 `SDContract.exec_ends_nms`） |
| R48 | 丢弃区间只出现在关闭接收方的最后一次提交 | 附加前提（蕴含） | `exec_discard`、`exec_open_records` | 同上 |
| R49 | 消息轨迹对每个执行满足 `ProvFree P_h1` | 附加前提（蕴含） | `h1_exec_msg_provfree` | 同上，写入非空 |
| R50 | O9 的例子：消息轨迹满足、消耗轨迹不满足 `ProvFree` | 已证（场景） | `closing_read_adequate` | |
| R51 | 消耗结束不是忠实的消息结束 | 独立（反例） | `consumption_not_msgfaithful` | |
| R52 | `ProvFreeNC` 只依赖接受列表与提交列表 | 蕴含 | `SDObs.nc_transfer` | |
| R53 | `Causality` 对顺序敏感 | 独立（反例） | `order_matters` | |
| R54 | `CompTrace` 的真实轨迹满足 `Causality` | 蕴含 | `otr_causal` | 任意读取器 |
| R55 | `ProvFree P_h1 (otr) ↔ ProvFree P_h1 (ctrace)` | 等价 | `obs_normal_iff`、`obs_normal_consumption` | 记录不晚于消耗记录 |
| R56 | 真实轨迹上的单跳结论 | 附加前提（蕴含） | `real_trace_open`、`real_trace_msg` | 同 R37、R49 |
| R57 | `P_h1` 的关系不影响 `ProvFree` | 等价 | `h1_rel_irrelevant` | |
| R58 | 消息来源与语法角色来源对来源集合一致 | 附加前提（等价） | `SDSyntax.msrc_rsrc` | `UWF`、`DWF` |
| R59 | 区间角色 ≠ 语法角色（两个方向） | 独立（反例） | `role_of_not_syntactic` | |
| R60 | 消息来源 ⊆ 消耗来源；差集与丢弃区间相交；无丢弃时相等 | 蕴含 / 等价 | `msrc_csrc`、`csrc_extra`、`msrc_eq_csrc`、`msrc_is_ctrace` | `DWF` 等 |
| R61 | `MClean j ↔` 起点对齐且在写入内结束 | 附加前提（等价） | `mclean_iff` | `UWF`、`DWF`、`InRange` |
| R62 | 偏移 `cs ce me` 不决定参照 | 不可定义性（见证） | `interval_obs_incomplete` | |
| R63 | 偏移 `cs ce` 不决定消息来源 | 不可定义性（见证） | `consumption_obs_incomplete` | |
| R64 | `RefOK → MClean` | 蕴含 | `ref_sound` | `UWF` |
| R65 | `RefOK ↔ MClean ∧ HeadOK`；`HeadOK` 的三种失败 | 附加前提（等价） | `ref_iff`、`headok_iff` | `UWF`、`DWF`、`InRange` |
| R66 | 区间来源对参照**逐消息**完全 ⟺ `HeadAgree` | 等价 | `headagree_iff` | 同上（**SD27 修订** C1） |
| R67 | `StructViolation (ctrace cs me) → RefViolation` | 附加前提（蕴含） | `struct_ref_sound` | `UWF`，只有最后一次提交有丢弃 |
| R68 | `StructViolation ↔ RefViolation` | 附加前提（等价） | `struct_ref_agree` | 再加 `DWF`、`InRange`、`HeadAgree` |
| R69 | `RefViolation ↔ StructViolation ∨` 对齐消息的头部边界分歧 | 附加前提（等价） | `ref_violation_iff` | 同 R67 加 `DWF`、`InRange` |
| R70 | `HeadAgree` 不可去掉 | 独立（反例） | `interval_misses_data_as_struct` | |

## 7. 可信基

本阶段的结论依赖以下建模选择与前提。它们没有被证明，是结论的可信基。

1. **执行模型**：`CompTrace` 的单跳语义（一个前端、一条连接、一个后端，写入、中止、交付、读取、拒绝、关闭任意交错）。多跳与多路复用不在内。
2. **读取器前提**：`faithful_tr`、`accept_stable`（v2 已有）；关闭读取另需 `MsgFaithful`、`MsgStable`，即读取器报告的消息结束位置与它取出的消息一致，且不受后续字节影响。`runrec_not_unique` 与 `consumption_not_msgfaithful` 说明这些前提不能省略。 **SD27 修订**（C3、C5）：这句过度。`MsgStable` 可以省略；`runrec_not_unique` 只说明不能只靠忠实。
3. **语法配置的来源**：`SDSyntax` 中的头部结束位置 `hs`（上游）与 `gs`（下游）是配置的输入，尚未从 `CompTrace` 的执行中导出（见 O13）。 **SD27 修订**（C7）：已导出，见 `SDSynObs.exec_refexact`，前提是 `HeadFaithful` 与 `WHead`。消息结束 `me` 与消耗结束 `ce` 已由 SD20 从执行中导出。
4. **参照的选择**：`RefOK` 把「下游消息就是某个上游请求（正文可截短）」作为合法。允许截短与 `AlmostBoundary` 一致。它按位置比较，不比较内容；内容的变换属于 `Integrity`。
5. **身份按位置**：`ctrace` 与 `otr` 中第 `i` 个写入的身份是 `i`。在单连接、按序写入的 H1 上这是自然的；在多路复用上不再成立。
6. **策略 `P_h1`**：起作用的字段是 `p_fanin = false`、`p_fanout = false`、`p_order = true`、`p_self = False`（`h1_rel_irrelevant`）。

## 8. 开放问题 v3

| # | 问题 | 状态 |
| --- | --- | --- |
| O1 | `CompTrace` 运行接到 SD 轨迹 | **完成**（单跳 H1）：覆盖（R42、R43）、关闭读取（R49）、真实顺序（R55、R56） |
| O2 | H2/H3 联合执行；`StructViolation` 在多路复用上的完备性 | 暂缓（按评审建议） |
| O3 | 多跳组合 | 暂缓 |
| O4 | 协议无关的失步 | 未动 |
| O5 | 安全影响 | 暂缓 |
| O6 | 合并（`p_fanin`）的语义一致 | 未动 |
| O7 | 来源的可观察性 | 加强：R62、R63 给出 H1 上偏移观察不足的具体见证 |
| O8 | 前端误解析客户端是否归入走私 | 未动 |
| O9 | 关闭读取下的来源可信性 | **已解决**（R47–R51）。**SD27 修订**：抽象层已解决，实例化待完成 |
| O10 | 授权的有效期与次数 | 未动 |
| O11 | 不误收与不遗漏的全称形式 | **在 H1 载体上非循环地回答**（R67–R70）；其他载体上需要各自的参照 |
| O12 | 没有来源的提交是否属于类别 | 未动 |
| O13 | 新增：从执行语义导出头部结束位置（读取器报告 `gs`，写入类给出 `hs`），并从两侧解析器的性质推出 `HeadAgree` | 新增 |
| O14 | 新增：只有稳定性（不要求忠实）时记录是否唯一 | 新增：R45 用了两者，R46 说明只有忠实不够。**SD27**：充分性已证（`SDUnique`） |
| O15 | 新增：参照是否应允许最后一条消息截短（与 `AlmostBoundary` 的取舍一致） | 新增：建模选择 |

## 9. 结论

1. **消息的来源是它的消息区间，不是消耗区间。** 在单跳 H1 上，消息区间可以从执行语义中可靠地确定，前提是读取器报告的消息结束满足 `MsgFaithful` 与 `MsgStable`（R47–R49）。 **SD27 修订**（C2）：只需 `MsgFaithful`，它是实现义务，尚待实例化。消耗区间只在关闭读取时多出丢弃区间（R48），这是 O9 的全部内容。
2. **记录语义现在与可达执行完全对应**（R42、R43）。记录唯一需要读取器稳定，这一点已证明为必要（R45、R46）。 **SD27 修订**（C3）：过度。已证明的是不能只靠忠实；稳定性充分但不必要（`SDUnique`）。
3. **规范化是语义保持的，但只在 `CompTrace` 上。** `ProvFree` 中只有 `Causality` 对顺序敏感（R52、R53），而 `CompTrace` 的真实轨迹总是因果的（R54），所以 R32–R39 的结论对真实交错同样成立（R55、R56）。
4. **区间来源决定「哪些写入是来源」，但不决定「字节扮演什么角色」。** `role_of` 是起点对齐的判断（R59）；要判定语法角色，还需要两侧的头部结束位置，而这些位置不在偏移中（R62）。
5. **`StructViolation` 相对独立参照是可靠的；它在 `HeadAgree` 下完全，且这一前提不可去掉**（R66–R70）。 **SD27 修订**（C1）：「完全」是逐消息的；「不可去掉」指一般定理不能删去这一前提，不指每条轨迹上的等价都要求它。v2 的「不遗漏」只相对 `ProvFree P_h1` 成立。剩下的可信基（§7）里最重要的一项是头部结束位置的来源（O13）。
