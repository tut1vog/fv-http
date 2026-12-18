# SD36：请求走私的形式化定义——基线 v4

第四阶段（SD27–SD36）的主题是**语法参照的可信基与定义的适用范围**，回应 v3 评审的 SD-R9 到 SD-R12。按评审建议分层冻结（§1）：冻结指保留定义和已有定理的数学含义，以后只通过新的精化关系扩展。v3 中的过度陈述已在原处标注「SD27 修订」（13 处），逐条核对见 [`smuggling-claim-audit-v3.md`](smuggling-claim-audit-v3.md)。

| 任务 | 交付 |
| --- | --- |
| SD27 陈述核对 v3 | [`smuggling-claim-audit-v3.md`](smuggling-claim-audit-v3.md)（C1–C10） |
| SD28 逐消息与轨迹性质 | `theories/SDPoint.v`（`pointwise_iff`、`refok_all_headagree`、`no_refviolation_headagree`、`trace_agree_not_headagree`） |
| SD29 记录唯一性 | `theories/SDUnique.v`（`exec_det`、`record_unique_on`、`record_unique_stable`、`stable_not_necessary`） |
| SD30 读取器契约 | `theories/SDContract.v`（`commit_decomp`、`exec_ends_nms`、`h1_exec_msg_provfree_nms`、`consumption_msgfaithful`、`msgfaithful_unsatisfiable`） |
| SD31 语法观察 | `theories/SDSynObs.v`（`hsl`、`recg`、`HeadFaithful`、`WHead`、`exec_refexact`、`exec_headagree`、`head_report_matters`） |
| SD32 参照的范围 | `theories/SDPoint.v`（`RefOK2`、`refok2_refok`、`refok_not_refok2`、`refok_allows_swallow`） |
| SD33 截短语义 | `theories/SDPoint.v`（`RefExact`、`RefTrunc`、`refok_split`、`truncation_structural`）；`SDSynObs.exec_refexact` |
| SD34 观察精度 | `theories/SDPoint.v`（`Determined`、`determined_refine`、`determined_msg_mclean`、`no_cons_definition`、`no_msg_definition`、`no_syn_definition_fine`、`abstraction_sound`、`abstraction_complete`） |
| SD35 可信基矩阵 | [`smuggling-trusted-base.md`](smuggling-trusted-base.md)；`scripts/sd-premises.sh` |
| SD36 基线 v4 | 本文 |

检查：`scripts/check-sd.sh` 对 `theories/SD*.v` 中全部 285 条 `Theorem`、`Lemma`、`Corollary` 运行 `Print Assumptions`，全部「Closed under the global context」（v3 为 226 条）。没有 `Admitted`，没有公理。

## 1. 分层冻结

| 理论组件 | 状态 | 依据 |
| --- | --- | --- |
| `SDExecution` 抽象事件模型 | 冻结 | v1 |
| `ProvFree`、`CorrLegal` | 冻结 | v1；`ProvFreeNC` 是新的分解，不改原义 |
| `SDLayers` 分层理论 | 冻结 | v2 |
| `AlmostBoundary` 等价定理 | 冻结 | v2，适用范围按 SD17 |
| `RunRec` 与 `Exec` 的对应 | 冻结 | v3 R42–R44；唯一性的前提按 SD29 改为「写入字母表上的稳定性」 |
| 消耗来源与消息来源的区分 | 冻结 | v3；关闭读取的前提只剩 `MsgFaithful`（SD30） |
| `StructViolation` | 冻结为**区间来源性质** | 相对参照可靠；逐消息完全当且仅当 `HeadAgree` |
| `RefOK` | 保留为 v3 语法参照 | 范围见 §4 |
| `HeadAgree` 的满足性 | 在单跳 H1 执行上由 `HeadFaithful` 推出（SD31） | 一般读取器上仍需实例化 |
| 请求走私的最终定义 | 不冻结 | §6 |

## 2. 量词层次（SD28）

在 `UWF`、`DWF`、`InRange` 下：

| 结论 | 层次 | 定理 |
| --- | --- | --- |
| `HeadAgree ↔ ∀ j, (MClean j ↔ RefOK j)` | 逐消息 | `pointwise_iff` |
| `HeadAgree ↔ ∀ j, (MClean j → RefOK j)` | 逐消息 | `headagree_iff`（v3） |
| `HeadAgree → (StructViolation ↔ RefViolation)` | 轨迹 | `struct_ref_agree`（v3） |
| `¬RefViolation → HeadAgree` | 轨迹 ⟹ 逐消息 | `no_refviolation_headagree` |
| `(StructViolation ↔ RefViolation) ⇏ HeadAgree` | 轨迹 ⇏ 逐消息 | `trace_agree_not_headagree` |

最后一行的见证是三条消息：第 0 条起点对齐但头部结束不一致（`HeadAgree` 不成立、参照违反），第 2 条从写入中间开始（`StructViolation`）。两个存在命题都真，但由不同的消息见证。

## 3. 读取器契约（SD29、SD30）

| 契约 | 用在哪里 | 充分性 | 必要性 |
| --- | --- | --- | --- |
| `faithful_tr` | `trace_safe` 及其推论 | — | 记录唯一性**不需要**它（`record_unique_stable`） |
| 稳定性 | 记录唯一性、`trace_safe` | 记录唯一性只需写入字母表上的稳定性（`record_unique_on`）；**SD37 修订**：`trace_safe` 与 R77–R83 仍需 `accept_stable`，弱化不推广到它们 | `accept_stable` 不必要（`stable_not_necessary`）；只有忠实时不够（`runrec_not_unique`） |
| `MsgFaithful` | 关闭读取的消息来源 | `h1_exec_msg_provfree_nms` | 用消耗结束代替时失败（`closing_read_adequate`）；不关闭的读取器免费满足（`consumption_msgfaithful`）；某些关闭读取器无法满足（`msgfaithful_unsatisfiable`） |
| `MsgStable` | v3 的证明 | — | **多余**（`exec_ends_nms`） |
| `HeadFaithful`、`WHead` | 执行上的参照 | `exec_refexact` | 去掉后参照违反而 `ProvFree` 成立（`head_report_matters`） |

`msgfaithful_unsatisfiable` 的含义：写入类里同时有 3 字节和 4 字节的请求，读取器读到 5 字节就取一个请求并关闭。字节 `[1;2;3;4;5]` 既可以是「3 字节请求加 2 字节」，也可以是「4 字节请求加 1 字节」，读取器的行为相同。这时消息到底在哪里结束，字节流本身没有回答。所以 O9 在抽象层已解决，在实例层是对具体读取器的一项义务：它必须能报告消息结束。

## 4. 参照的范围（SD31–SD33）

**观察语义（SD31）。** 上游头部结束由写入类给出（`hb`、`hsl`），下游头部结束由读取器报告（`ge`、`recg`），与 SD20 的消息结束并列。在忠实、稳定、`MsgFaithful`、`HeadFaithful`、`WHead` 下，每个执行导出的配置都满足 `UWF`、`DWF`、`InRange`，每条消息都 `RefExact`（`exec_refexact`）；`HeadAgree` 由此推出（`exec_headagree`）。O13 在单跳 H1 上解决，前提是 `HeadFaithful`，它和 `MsgFaithful` 一样是实现义务。

**参照依赖的抽象（SD32）。**

- 二元语法：`RefOK` 只比较头部结束。再加一条头部内部的边界（例如请求行结束），得到严格更强的 `RefOK2`（`refok2_refok`、`refok_not_refok2`）。字段级语义、分帧元数据等更细的成分同理，每加一层都可能把 `RefOK` 判为正常的执行判为违反。
- 只看提交了的消息：`refok_allows_swallow` 中每条消息都 `RefOK`，但第 1 个上游请求整个落在第 0 条消息之后的丢弃区间里。请求的消失属于来源完整性或前缀性质（`CompSpec`），不在 `RefOK` 内。（**SD37 修订**：这是抽象配置上的见证，不是执行上的。在忠实、稳定、`MsgFaithful` 的执行上，最后一条消息结束之前的请求不会被吞掉（`SDControls.exec_no_swallow`）；关闭读取丢弃的只能是最后一条消息之后的请求。）

**截短（SD33，O15）。** `RefOK ↔ RefExact ∨ RefTrunc`（`refok_split`）。截短的消息保留头部、失去正文末尾：结构完整、`ProvFree` 成立，改变的是内容（`truncation_structural`），属于 `Integrity` 层。在忠实读取器的执行上不出现截短（`exec_refexact`）。（**SD37 修订**：「忠实读取器」是简写，实际前提是忠实、`accept_stable`、`MsgFaithful`、`HeadFaithful`、`WHead` 五项。）所以「允许截短」不影响执行上的结论，只影响抽象配置上的分类；本阶段把它定为：**截短是内容问题，不是结构问题**。

## 5. 观察精度（SD34）

`Determined f Pr`：在良构配置上，`Pr` 是观察 `f` 的函数。

| 观察 | 能确定 | 不能确定 | 定理 |
| --- | --- | --- | --- |
| `(cs, ce)` 消耗偏移 | — | 消息来源是否干净 | `no_cons_definition` |
| `(cs, ce, me)` 消息偏移 | 消息来源是否干净 | 参照 `RefOK` | `determined_msg_mclean`、`no_msg_definition` |
| `(cs, hs, ce, me, gs)` 二元语法 | `RefOK` | 更细的参照 `RefOK2` | `no_syn_definition_fine` |

保持条件：

- 更细的观察确定的性质，在更粗的观察能确定时也能确定（`determined_refine`，观察的因子分解）；
- 更细的安全判定蕴含更粗的（`abstraction_sound`：`RefAll → MCleanAll`）；
- 反方向在 `HeadAgree` 下成立（`abstraction_complete`），且按 §2 只能逐消息地要求。

这一节回答评审提出的问题：**为了证明一个 HTTP 系统满足某个层次的结构性质，观察语义至少要保留该层次的边界**。消耗边界不够判定消息来源，消息边界不够判定头部结构，二元语法不够判定更细的结构。每一层的不可定义性都有定理。

## 6. 逻辑关系矩阵 v4

R1–R70 见前三版。下表是新增的。

| # | 关系 | 分类 | Rocq | 前提或备注 |
| --- | --- | --- | --- | --- |
| R71 | `HeadAgree ↔` 逐消息判定一致 | 附加前提（等价） | `SDPoint.pointwise_iff` | `UWF`、`DWF`、`InRange` |
| R72 | 全部 `RefOK` → `HeadAgree` | 蕴含 | `refok_all_headagree`、`no_refviolation_headagree` | `Incr cs` |
| R73 | 轨迹级等价 ⇏ `HeadAgree` | 独立（反例） | `trace_agree_not_headagree` | |
| R74 | 记录唯一 | 附加前提（蕴含） | `SDUnique.record_unique_on` | 写入字母表上的稳定性；不要求忠实 |
| R75 | `accept_stable` → 记录唯一 | 蕴含 | `record_unique_stable` | |
| R76 | 记录唯一 ⇏ `accept_stable` | 独立（反例） | `stable_not_necessary` | 读取器忠实 |
| R77 | 提交时可用字节以下一个写入开头 | 附加前提（蕴含） | `SDContract.commit_decomp` | 忠实、稳定 |
| R78 | 消息轨迹满足 `ProvFree P_h1`，不需 `MsgStable` | 附加前提（蕴含） | `exec_ends_nms`、`h1_exec_msg_provfree_nms` | 忠实、稳定、`MsgFaithful` |
| R79 | 不关闭的读取器：消耗结束满足 `MsgFaithful` | 蕴含 | `consumption_msgfaithful` | |
| R80 | 某些关闭读取器没有满足 `MsgFaithful` 的报告 | 不可满足性（见证） | `msgfaithful_unsatisfiable` | |
| R81 | 执行上导出的配置良构，且每条消息 `RefExact` | 附加前提（蕴含） | `SDSynObs.exec_refexact` | 忠实、稳定、`MsgFaithful`、`HeadFaithful`、`WHead` |
| R82 | 执行上 `HeadAgree` 成立 | 附加前提（蕴含） | `exec_headagree` | 同上 |
| R83 | 去掉 `HeadFaithful`：`ProvFree` 成立而参照违反 | 独立（反例） | `head_report_matters` | |
| R84 | `RefOK2 → RefOK`，反之不然 | 蕴含 / 独立 | `SDPoint.refok2_refok`、`refok_not_refok2` | |
| R85 | 全部 `RefOK` 时仍可整条丢弃请求 | 独立（见证） | `refok_allows_swallow` | |
| R86 | `RefOK ↔ RefExact ∨ RefTrunc` | 等价 | `refok_split` | |
| R87 | 截短保持结构与 `ProvFree` | 已证（场景） | `truncation_structural` | |
| R88 | 消息偏移确定消息来源 | 已证 | `determined_msg_mclean` | |
| R89 | 消耗偏移不确定消息来源；消息偏移不确定参照；二元语法不确定细参照 | 不可定义性 | `no_cons_definition`、`no_msg_definition`、`no_syn_definition_fine` | |
| R90 | 细判定蕴含粗判定；反向需 `HeadAgree` | 蕴含 / 附加前提（等价） | `abstraction_sound`、`abstraction_complete` | |

## 7. 开放问题 v4

| # | 问题 | 状态 |
| --- | --- | --- |
| O1 | `CompTrace` 运行接到 SD 轨迹 | 完成（单跳 H1） |
| O2 | H2/H3；多路复用上的完备性 | 暂缓 |
| O3 | 多跳组合 | 暂缓 |
| O4 | 协议无关的失步 | 未动 |
| O5 | 安全影响 | 暂缓 |
| O6 | 合并的语义一致 | 未动 |
| O7 | 来源的可观察性 | **加强**：§5 的三层不可定义性 |
| O8 | 前端误解析客户端是否归入走私 | 未动 |
| O9 | 关闭读取下的来源可信性 | **抽象层已解决，实例化待完成**：具体读取器须满足 `MsgFaithful`；R80 说明并非所有读取器都能满足 |
| O10 | 授权的有效期 | 未动 |
| O11 | 不误收与不遗漏 | H1 载体上已回答（v3），量词层次已澄清（§2） |
| O12 | 没有来源的提交 | 未动 |
| O13 | 从执行导出头部结束位置 | **单跳 H1 上已解决**（R81、R82），前提 `HeadFaithful` 待实例化（**SD37 修订**：应读作「条件性解决」，具体读取器的契约未证） |
| O14 | 记录唯一性 | **已解决**：充分条件 R74，非必要性 R76 |
| O15 | 截短 | **已定**：截短是内容问题（§4） |
| O16 | 新增：对具体读取器（例如仓库中已验证的解析器）建立 `MsgFaithful`、`HeadFaithful` | 新增，接 O9、O13 |
| O17 | 新增：语法层次的选择。哪些成分（请求行、分帧头、字段、正文）属于「结构」，由什么原则决定 | 新增，接 SD32 |
| O18 | 新增：请求被整条丢弃（R85）应归入哪一层 | 新增 |

## 8. 结论

1. **v3 的三处过度陈述已收窄并补证**：`HeadAgree` 的完全性是逐消息的（R71–R73）；关闭读取的结论只依赖 `MsgFaithful`，而它是实现义务（R78–R80）；稳定性对记录唯一是充分的，不是必要的（R74–R76）。
2. **语法参照在单跳 H1 执行上有了观察语义**（R81–R83）：只要读取器如实报告头部结束和消息结束，每个执行都满足参照，`HeadAgree` 是推论而不是假设。
3. **`RefOK` 的范围现在是明确的**：它依赖二元语法（R84），只看提交了的消息（R85），把截短归为内容问题（R86、R87）。所以它是一个**结构一致性参照**，不是请求走私的通用类别定义。
4. **观察精度与可证明性质之间的关系有了一组不可定义性定理**（R88–R90）：每个结构层次都要求观察保留该层次的边界。这与闭源 Profile 分支研究的「有限行为观察能确立什么」是同一类问题，两条路线可以在可观察性这一层汇合。
5. 请求走私的最终定义**不冻结**。下一步的核心是 O16（对具体读取器实例化契约）与 O17（结构层次的选择原则）。
