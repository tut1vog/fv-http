# SD09：第一版定义陈述的逐条核对

本文逐条核对第一版文档（`smuggling-definition.md`、`smuggling-taxonomy.md`、`smuggling-definition-candidates.md`）中的数学陈述，把每条文档陈述与它所引用定理的**量词和结论**对照。判定分三类：

- **成立**：文档陈述与定理一致；
- **过度**：文档陈述比定理强，已在原文标出「SD09 修订」并收窄；
- **已补证**：原陈述过度，第二阶段补上了能支持原陈述（或其修正版）的定理。

| # | 原陈述（位置） | 所引定理的实际内容 | 判定 | 处理 |
| --- | --- | --- | --- | --- |
| A1 | 「请求走私（作为漏洞类别）：执行违反 `ProvFree P`」（定义 §2） | `ProvFree` 是七个合取项，其中单射、函数性、顺序是策略项 | **过度**（SD-R1） | 原文标注。`ProvFree` 改称综合的来源完整性性质；类别候选改为 `SDLayers.StructViolation`；`classify_duplicate`、`classify_reorder`、`classify_internal`、`classify_unauthorized` 证明这四类执行违反 `ProvFree` 而不违反结构 |
| A2 | 「`no_policy_independent_definition` 证明不存在与策略无关的谓词同所有 `ProvFree P` 一致」（定义 §2） | `~ ∃ Dfn, ∀ P tr, WF tr → (Dfn tr ↔ ProvFree P tr)` | 成立 | 无 |
| A3 | 「没有一个脱离转发策略和观察语义的唯一通用定义：`no_policy_independent_definition` 与 `no_content_definition` 是这一点的形式化」（定义 §5.1） | 两个定理都只涉及 `ProvFree` | **过度** | 原文标注。第二阶段证明 `StructViolation` 不带策略参数（`struct_policy_free`），但仍不能由内容观察判定（`no_content_struct`） |
| A4 | 「在 HTTP/1.1 字节载体上，走私蕴含失步（`no_desync_provenance` 的逆否）」（定义 §4.2、分类 §4） | `Incr cs → ¬Desync cs es → ∀ j < |es|, csingle cs es j`；结论是字节区间来源，不是 `ProvFree` | **过度**（SD-R2） | 原文标注。**已补证**：`SDCarrier.h1_smuggle_desync : Incr cs → ¬ProvFree P_h1 (ctrace cs es) → Desync cs es` |
| A5 | 「失步不蕴含走私（`desync_without_smuggling`）」（定义 §4.2、分类 §4） | `Incr [10] ∧ Desync [10] [5] ∧ csingle [10] [5] 0`；是一组偏移，不是执行 | **过度**（SD-R2） | 原文标注。**已补证**：`SDCarrier.h1_desync_provfree` 给出满足完整 `ProvFree` 的失步执行 `ctrace [10] [5]`；`almost_desync_last` 证明这是唯一的形式（最后一次提交提前结束） |
| A6 | 「C 满足语义精确」（候选 §评价、§取舍） | `integrity_provfree_independent` 只说明与内容完整性独立 | **过度** | 原文标注。它混入了策略违反 |
| A7 | 「B ⟹ C 的来源部分（H1 载体）」（候选 §关系） | `no_desync_provenance` | 成立 | 现已有完整版本 `h1_no_desync_provfree` |
| A8 | 「`ProvFree` 是安全性质（前缀封闭）」（R19） | `WF tr → ProvFree P tr → ProvFree P (firstn n tr)` | 成立 | 前提 `WF` 已写明 |
| A9 | 「4.8：`CompTrace.trace_safe` …… 经 R14 给出来源正确，正式连接需要 O1」 | 第一版没有连接 | 成立（陈述本身说了需要 O1） | **已补证一部分**：`SDH1.h1_run_provfree_open`、`h1_run_provfree_closed`；剩余缺口由 `closing_read_inadequate` 刻画 |
| A10 | 「来源 `d_src` 是执行的事实，由实例计算」（定义 §1） | 第一版里 `d_src` 是轨迹的输入字段，只有 `csrc` 是从偏移计算的，而且没有被接成轨迹 | **过度**（SD-R3） | v2 区分声明来源、派生来源、已验证来源（v2 §3）；H1 的派生来源接成轨迹（`SDCarrier.ctrace_provenance`） |
| A11 | 「`WF`：良构轨迹」（SDExecution） | 只约束身份唯一与先接受后转发 | 成立，但范围窄（SD-R4） | 新增 `StructWF`（来源列表无重复）与 `LifecycleWF`，并证明二者都不排除走私（`wf_not_circular`） |
| A12 | R7、R21、R22「未定」 | — | 成立 | R7 仍未定；见 v2 矩阵 |
| A13 | 定理计数「共 91 条」 | 第一版时如此 | 成立 | 改为 151（第二阶段） |
| A14 | `desync_without_smuggling` 的 Rocq 注释「committed nothing smuggled」 | 结论是 `csingle` | **过度** | 已改注释，指向 `SDCarrier` 的完整版本（只改注释，定理不变） |

## 审查意见 SD-R1–SD-R4 的处理

| 意见 | 处理 | 文件 |
| --- | --- | --- |
| SD-R1 定义可能把普通策略违反归为走私 | `ProvFree` 不改；新增分层 `SourceIntegrity`、`StructIntegrity`、`PolicyCompliance`，`provfree_decompose` 证明三者的合取等于 `ProvFree`（前提 `StructWF`），`layers_independent` 证明三层互相独立，`classify_*` 给出分类 | `theories/SDLayers.v` |
| SD-R2 失步与走私的关系有证明跨度 | 文档收窄；在字节载体的统一执行域上补证 | `theories/SDCarrier.v` |
| SD-R3 `KMsg`/`KData` 的可信基 | 区分声明、派生、已验证来源；H1 派生来源；`CompTrace` 运行到轨迹的观察语义；关闭读取下派生来源不可信的反例 | `theories/SDCarrier.v`、`theories/SDH1.v` |
| SD-R4 `WF` 只是最小结构约束 | 分成 `StructWF`、`LifecycleWF`、`PolicyCompliance`，证明它们不循环 | `theories/SDLayers.v` |
