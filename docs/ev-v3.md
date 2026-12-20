# EV-III：安全原则之间的关系（Security Principle Relationships）

本报告是独立评价分支 EV 的第三阶段（EV21–EV30），同时完成 EV-F03、EV-F04。协议见 [ev-protocol-v3.md](ev-protocol-v3.md)。协议在任何 EV-III 结果之前单独提交（4f625cc），并在写结果之前推送到远端分支。证据文件在 `evidence/ev/`，由 `make check-ev` 检查。本轮没有新增 Rocq 定理，也没有扩充安全模型。

核心问题：**fv-http 已有的形式化成果，是否证明了传统 HTTP 安全研究中没有被明确论证的安全原则之间的数学关系？**

简短回答：

- **部分是。** 14 项被评价的关系中，7 项是 **N2（统一解释）**：fv-http 把文献中分别讨论的原则联系起来，并给出精确的前提。例如：端到端请求完整性恰好分解为「边界一致」与「逐消息的语义策略」（CT-06）；它也等价于认证理论中的单射对应（CT-07）；持久连接复用正好落在编码理论的前缀码与 EverParse 强前缀性质的交点上（CT-09）。
- **只有 1 项是 N3 候选。** CT-12（`Ambiguity.req_unique`）说的是：任意两个 RFC 允许的接收方，即使在单独 LF、续行替换、TE 与 CL 并存等 MAY 选项上的选择不同，只要都接受同一输入，就切出相同的边界。最接近的先例 lean-http1 证明了范围更窄的陈述（同一个一致性检查器下的两种读法）。在本轮的检索范围内，没有找到跨选项的等价陈述。这只是候选，不是已确认的创新。
- **没有 N4。** 没有任何外部专家审阅，N3 不会自动升级。
- 其余各项：1 项 N0（不变式加强，教科书结论）；3 项 N1（已有自然语言结论获得机器检查）；2 项是 fv-http 自身定义之间的内部结论（NA）。

> **更正（EV-IV，EV-F05）。** 本报告对 CT-12 的说法以 [ev-v4.md](ev-v4.md) 第 9 节为准。lean-http1 的 `no_desync`（58a8184）与字节边界定理的提交日期为 2026-09-28，早于 fv-http 中 `req_unique` 的最早记录。CT-12 由 CT-12.2 取代：仍为 N3，但不主张首次形式化证明 HTTP/1.1 分帧无歧义，只主张跨 profile 的共同接受一致性与请求流前缀可比性。下文「日期不明」等说法已过时，原文保留。

## 1. 外部知识基准（EV21、EV22）

`evidence/ev/facts-3.json` 登记了 15 条外部事实：8 条安全原则，7 条文献已陈述的关系，其中 5 条是数学陈述。新增 11 个文献来源（`SRC-LIT-*`），另外沿用 RFC 9112、RFC 9110。外部知识基准在任何贡献评价之前写定，整文件冻结；陈述中不使用 fv-http 的定义名与判定词。

| 类别 | 事实 | 来源 |
| --- | --- | --- |
| 读完或关闭 | F-LIT-01 | RFC 9112 §9.3 |
| 早答时说明关闭还是继续读 | F-LIT-02 | RFC 9110 §10.1.1 |
| 走私成因：入口与出口的边界判断不一致 | F-LIT-03（关系，自然语言） | T-Reqs（CCS 2021） |
| 解析差异是攻击基础，且不总能从网关输出看出 | F-LIT-04 | HTTP Garden（2024） |
| 不同实现的解析应当等价 | F-LIT-05 | LangSec（2011） |
| 解析等价从非确定上下文无关语言起不可判定 | F-LIT-06（关系，数学） | LangSec（2011） |
| 容忍偏离使实现分化 | F-LIT-07（关系，自然语言） | RFC 9413 |
| 解析器不可塑 | F-LIT-08 | EverParse（USENIX Sec 2019） |
| 顺序拼接需要强前缀性质 | F-LIT-09（关系，数学） | EverParse |
| 前缀码 = 即时可译 ⊊ 唯一可译 | F-LIT-10（关系，数学） | 编码理论讲义 |
| 单射一致 | F-LIT-11 | Cremers、Mauw、de Vink（转述 Lowe） |
| 符合 RFC 9112 §6.1 的消息上两种读法分帧相同 | F-LIT-12（关系，数学，机器检查） | lean-http1（Lean 4，GitHub） |
| 处理链上 Host 解释不一致导致漏洞 | F-LIT-13 | ietf-http-wg 邮件列表（2016） |
| 不变式可以加强为归纳不变式 | F-LIT-14（关系，数学） | 课程讲义 |
| 保证论证依赖写明的假设 | F-LIT-15 | Rushby（2015） |

## 2. 成果盘点与对应（EV23、EV24）

候选定理取自研究负责人建议的清单，另外补充了 IL（截至 IL180）中陈述原则关系的定理，以及 EV-II 中已登记的核心规约定理。每个形式引用都在 `theorems.json` 中登记了范围：量词、前提、结论、它不说什么、模型覆盖前提。本轮新增 19 条范围登记。

几处需要注意的范围：

- `SDConsolidate.corruption_strict`、`indep_integrity`、`indep_e2e`、`DAExternal.hidden_only`、`ILCode.ud_not_prefix_free`、`layer_witnesses`、`INVCore.inv_not_preserved` 都是**见证**：它们只说明模型中存在分离，不是一般结论。
- `IPBridge.csi_decompose` 与 `IPLinearBridge.ri_linear` 在节变量（固定的跳与源映射）上是一般的；`ri_linear` 需要末跳写出起点互不相同（WellAnchored），去掉这一前提时见 `ri_linear_general`。
- `ILSD.il_sd_safe` 的前提是读取器在单 profile 族上持久兼容并接受稳定；真实接收方要满足这一点，需要其读法等于模型读取器。
- `Ambiguity.req_unique` 的覆盖前提沿用 EV-II：真实接收方的读法等于某个 RFC profile 的 `Req`（O9）。

## 3. 等价、蕴含与独立（EV25–EV27）

**等价与刻画（EV25）**

| 贡献 | 关系 | 解释性知识 |
| --- | --- | --- |
| CT-01 `h1_msg_boundary` | 新旧定义的保守扩展 | 无对外增量：说明重构没有改变 H1 上的含义 |
| CT-04 `contract_layer` | 合同可达 ⇔ 精确表示 | 无对外增量：连接 DA 的表示层与 ES 的执行层 |
| CT-05 `inv_iff_strengthen` | 不变式 ⇔ 可加强为归纳不变式 | 教科书结论（N0） |
| CT-07 `ri_linear` | 请求完整性 ⇔ 单射授权 | 把请求完整性与认证理论的单射对应联系起来（N2） |
| CT-09 `rel_char` | 持久可实现 ⇔ 非空一致前缀码 | 把连接复用解释为前缀码与强前缀性质的交点（N2） |

**分解、蕴含与严格包含（EV26）**

| 贡献 | 关系 | 前提 | 非空性 |
| --- | --- | --- | --- |
| CT-03 `bv_iff_readings` | 边界违反 = 三种读法之一 | 写出起点互不相同；排中律作为前提 | `hidden_only` 等三个见证 |
| CT-06 `csi_decompose` | 语义完整性 = 边界 ∧ 逐对策略 | 无 | `corruption_strict` 给出边界成立、策略失败的实例 |
| CT-02 `corruption_strict` | 结构完整 ⊊ 语义完整 | 见证 | 自身是见证 |
| CT-11 `il_sd_safe` | 持久兼容 ∧ 稳定 ⇒ 无边界违反 | CompatP、accept_stable | IL 的见证（`layer_witnesses`）说明 Strong、Weak 不够 |
| CT-12 `req_unique` | 两个 RFC 读法都接受 ⇒ 边界相同 | 模型覆盖前提 O9 | EV-II RM-RFC-01 的非空性记录 |
| CT-13 `Refine.compose` | 写出合同 ∧ 后端忠实 ⇒ 前缀 | F ⊆ W、gamma W be | EV-II RM-RFC-02 的非空性记录 |
| CT-14 `expect_timing_safe` | 读完或关闭 ∧ 发送方合规 ⇒ 前缀 | 任意排程；不跳过；不停发后复用 | EV-II RM-PG-01 的非空性记录；k 可以为 0，没有活性 |
| CT-10 `frame_not_finite` | 任意长度帧 ⇒ 非有限状态 | 前缀无关、每个长度都有帧 | — |

**独立性与不可推出性（EV27）**

| 贡献 | 独立的对象 | 研究贡献 |
| --- | --- | --- |
| CT-08 `five_separation` | 可信基五个维度逐一可以单独失败 | 把保证论证中的常识（证明只覆盖模型）机器检查（N1）；它也是 EV-F04 的依据：规约充分（R2）与实现符合（R3）必须分别登记 |
| CT-02、`indep_integrity`、`indep_e2e` | 请求完整性的三个成员互不推出 | 说明完整性不能只检查边界 |
| CT-03、`hidden_only` 等 | 三种文献读法互不推出 | 说明「边界不一致」不是单一现象 |
| CT-09、`ud_not_prefix_free` | 唯一可译不推出持久可实现 | 编码理论已知（F-LIT-10），在 HTTP 中的含义是：能整体切分不等于能在连接上逐条读取 |

## 4. 文献优先性（EV28）

检索在 2026-12-20 进行，用通用网页搜索与逐页读取。关键词包括：HTTP request smuggling formal verification；HTTP/1.1 message framing proof unambiguous；parser differential equivalence；non-malleability strong prefix property；linear logic resource message integrity；injective agreement；inductive invariant strengthening；assurance case assumptions。

已查阅的来源见第 1 节。检索局限如下：

- 没有使用 ACM DL、IEEE Xplore、Google Scholar，也没有做引文追踪；
- 论文只读取了摘要，或抓取工具返回的片段；
- LangSec 技术报告因站点 robots 规则无法读取；
- 没有检索 IETF HTTP 工作组的邮件存档，也没有检索非英语文献。

检索改变了两项判断：

- **CT-07** 原本可能是 N3 候选。检索发现认证理论中的单射一致（Lowe）是同一种数学结构，所以按协议降为 N2。降级后仍然成立的是：检索中没有找到把 HTTP 请求完整性与单射一致联系起来的先例。
- **CT-12** 有一个范围更窄的机器检查先例 lean-http1。该先例没有日期，fv-http 与它的先后无法确定。fv-http 超出先例的部分是跨 RFC 可选行为的陈述。证明方法是把每个选项组合嵌入最宽松的确定性读法（`Req_mono` 与 `spec_complete`）。因此 CT-12 保留为 N3 候选，检索记录在 `contributions.json` 的 `prior_art` 中。

## 5. 知识增量矩阵（EV29）

<!-- ev3-summary:begin -->
由 `scripts/check-ev.py --write-summary` 生成，CI 检查一致。

**知识增量矩阵**（EV29）

| 贡献 | 分支 | 关系 | 形式引用 | 范围 | 对应 | 外部原则与已知关系 | 等级 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| CT-01 | SD | conservative_extension | `SDConsolidate.h1_msg_boundary` | general | M | — | `NA` |
| CT-02 | SD | strict_inclusion | `SDConsolidate.corruption_strict`、`SDConsolidate.ri_general` | general、witness | I | F-LIT-13 | `N1` |
| CT-03 | DA | decomposition | `DAExternal.bv_iff_readings`、`DAExternal.core_readings`、`DAExternal.hidden_only` | general、witness | C | F-LIT-04、F-LIT-03 | `N2` |
| CT-04 | ES | equivalence | `ESReach.contract_layer` | general | M | — | `NA` |
| CT-05 | INV | characterization | `INVCore.inv_iff_strengthen`、`INVCore.inv_not_preserved` | general、witness | M | F-LIT-14 | `N0` |
| CT-06 | IP | decomposition | `IPBridge.csi_decompose` | general | C | F-LIT-13、F-LIT-03 | `N2` |
| CT-07 | IP | equivalence | `IPLinearBridge.ri_linear`、`IPLinearBridge.ri_linear_general` | general | I | F-LIT-11、F-LIT-03 | `N2` |
| CT-08 | PF | independence | `PFUnify.five_separation`、`PFUnify.five_closed_intended` | general | I | F-LIT-15 | `N1` |
| CT-09 | IL | characterization | `ILCode.rel_char`、`ILCode.ud_not_prefix_free`、`ILCode.layer_witnesses` | general、witness | C | F-LIT-10、F-LIT-09 | `N2` |
| CT-10 | IL | implication | `ILResource.frame_not_finite` | general | I | F-LIT-05 | `N1` |
| CT-11 | IL | implication | `ILSD.il_sd_safe` | general | C | F-LIT-05、F-LIT-08、F-LIT-03 | `N2` |
| CT-12 | 核心规约 | implication | `Ambiguity.req_unique`、`Stream.stream_comparable` | general | C | F-LIT-01、F-LIT-12、F-LIT-06 | `N3` |
| CT-13 | 核心规约 | implication | `Refine.compose` | general | C | F-LIT-01、F-LIT-09、F-LIT-03 | `N2` |
| CT-14 | 核心规约 | implication | `ExpectTiming.expect_timing_safe` | general | C | F-LIT-01、F-LIT-02 | `N2` |
| CT-12.2 | 核心规约 | implication | `Ambiguity.req_unique`、`Stream.stream_comparable` | general | C | F-LIT-01、F-LIT-16、F-LIT-17、F-LIT-18、F-LIT-06 | `N3` |
| CT-03.2 | DA | decomposition | `DAExternal.bv_iff_readings`、`DAExternal.core_readings`、`DAExternal.hidden_only`、`DAExternal.overread_only`、`DAExternal.dupread_only`、`DAExternal.readings_overlap`、`DAExternal.hidden_overread_at` | general、witness | C | F-LIT-04、F-LIT-03 | `N2` |
| CT-07.2 | IP | equivalence | `IPLinearBridge.ri_linear`、`IPLinearBridge.ri_linear_general` | general | I | F-LIT-11、F-LIT-03 | `N2` |
| CT-09.2 | IL | characterization | `ILCode.rel_char`、`ILCode.ud_not_prefix_free`、`ILCode.layer_witnesses` | general、witness | C | F-LIT-10、F-LIT-09 | `N2` |
| CT-12.3 | 核心规约 | implication | `Ambiguity.req_unique`、`Stream.stream_comparable` | general | C | F-LIT-01、F-LIT-16、F-LIT-17、F-LIT-18、F-LIT-06 | `N3` |
| CT-03.3 | DA | decomposition | `DAExternal.bv_iff_readings`、`DAExternal.core_readings`、`DAExternal.hidden_only`、`DAExternal.overread_only`、`DAExternal.dupread_only`、`DAExternal.readings_overlap`、`DAExternal.hidden_overread_at` | general、witness | C | F-LIT-04、F-LIT-03 | `N2` |

| 等级 | 含义 | 条数 |
| --- | --- | --- |
| `N0` | 外部已有同等数学结论 | 1 |
| `N1` | 自然语言结论获得机器检查 | 3 |
| `N2` | 已有知识的新统一解释 | 11 |
| `N3` | 检索范围内未找到等价先例的候选 | 3 |
| `N4` | 经独立专家确认 | 0 |
| `NA` | 内部结论 | 2 |

外部知识基准：8 条原则，10 条已知关系（其中 8 条是数学陈述）。

**评价轮次 `EV-III-r3`**

| 结果 | 主张 | 贡献 | 符合程度 | 等级 | 创新 |
| --- | --- | --- | --- | --- | --- |
| RES-32 | CLM-30 | CT-01 | `OUT_OF_SCOPE` | U | `UNASSESSED` |
| RES-33 | CLM-31 | CT-02 | `SUPPORTED` | I | `FORMALIZED` |
| RES-34 | CLM-32 | CT-03 | `SUPPORTED` | C | `EXPLANATORY` |
| RES-35 | CLM-33 | CT-04 | `OUT_OF_SCOPE` | U | `UNASSESSED` |
| RES-36 | CLM-34 | CT-05 | `SUPPORTED` | C | `KNOWN` |
| RES-37 | CLM-35 | CT-06 | `SUPPORTED` | C | `EXPLANATORY` |
| RES-38 | CLM-36 | CT-07 | `SUPPORTED` | I | `EXPLANATORY` |
| RES-39 | CLM-37 | CT-08 | `SUPPORTED` | I | `FORMALIZED` |
| RES-40 | CLM-38 | CT-09 | `SUPPORTED` | C | `EXPLANATORY` |
| RES-41 | CLM-39 | CT-10 | `SUPPORTED` | I | `FORMALIZED` |
| RES-42 | CLM-40 | CT-11 | `SUPPORTED` | C | `EXPLANATORY` |
| RES-43 | CLM-41 | CT-12 | `SUPPORTED` | C | `THEORETICAL` |
| RES-44 | CLM-42 | CT-13 | `SUPPORTED` | C | `EXPLANATORY` |
| RES-45 | CLM-43 | CT-14 | `SUPPORTED` | C | `EXPLANATORY` |
| RES-46 | CLM-44 | — | `UNKNOWN` | U | `UNASSESSED` |
<!-- ev3-summary:end -->

## 6. 能够公开主张的内容与仍需外部确认的内容（EV30）

**可以公开主张（有机器检查的证明，对外部材料的对应至少到 C 级，或在矩阵中如实标为 I 级）：**

1. 对 HTTP/1.1 请求，任意两个按 RFC 9112 可选行为配置的接收方，只要都接受同一输入，就切出相同的边界。这一结论需要模型覆盖前提，即真实接收方的读法等于某个 RFC profile。
2. 端到端请求完整性恰好分解为边界一致与逐消息的语义策略；在写出起点互不相同时，它等价于一种单射授权。
3. 持久连接上的逐条读取可实现，当且仅当写出语言是非空、一致的前缀码；唯一可译码不够。
4. RFC 的「读完或关闭」规则在任意时机排程下对单连接前缀性质充分，但还需要发送方不在停发内容后复用连接。
5. 修复保证的规约充分、实现符合与部署符合是逻辑上独立的三件事（五维分离）。

**仍需外部确认：**

- CT-12 是否确实没有等价先例：需要领域专家与更完整的文献检索（学术数据库、IETF 存档、lean-http1 的日期）；
- CT-06、CT-07、CT-09 的统一解释是否被领域专家认为有价值；
- 所有 N 等级都由同一代理评定，没有独立标注者或评价者；
- 文献引文经抓取工具读取，需要人工按原文复核。

## 7. EV-F03 与 EV-F04

**EV-F03.** `theorems.json`、`remediation.json`，以及新增的 `contributions.json`，现在都按条目冻结。修改已登记的定理结论、把修复充分性条件改成「任意服务器，无前提」、清空修复条目，都会被拒绝。改变登记内容只能用新条目：定理用 `rev` 与 `supersedes`，修复与贡献用新标识与 `supersedes`。变异测试覆盖了这些情形。

**EV-F04.** 检查器不再要求 R4 ≤ R3 ≤ R2。R2（规约充分）、R3（实现符合）、R4（部署符合）各自有证据要求：

- R3 至少为 CONDITIONAL 时，需要同版本模型或桥接证据，以及模型满足或源码精化的证据；
- R4 至少为 CONDITIONAL 时，需要部署证据。

系统层面的保证由检查器组合计算：版本保证 = min(R2, R3)，部署保证 = min(R2, R3, R4)；R1 不参与组合。[ev-v2.md](ev-v2.md) 的汇总表已加上这两列；对 EV-II 的六个条目，组合后都是 `NONE`。一个验收测试确认：R2 为 UNKNOWN 而 R3 有证据时，检查器接受这一记录。

## 8. 独立性与限制

| 轮次 | 材料独立 | 样本未用于定义设计 | 标注者独立 | 评价者独立 | 协议先于结果 |
| --- | --- | --- | --- | --- | --- |
| EV-III-r3 | yes | partial | no | no | git_history_self_controlled |

- 候选定理由研究负责人指定，本身就是被评价对象，所以样本一项标为 partial。
- 外部知识基准、对应强度、N 等级与检索都由同一代理完成，所以 `THEORETICAL` 只用于检索范围内的候选，不能读作已确认的创新。
- 协议先于结果推送到远端分支，但 git 历史仍由同一方控制。
- 本轮不评价定理本身是否正确：那由 Rocq 检查。本轮也不评价被引用定理对真实实现的意义：那是 EV-II 与外部义务 O9 的问题。

更多限制见 [ev-limitations.md](ev-limitations.md)。

**EV-VI 的后续更正。** 本报告中的三处表述已由 EV-VI 的陈述核对更正（[ev-v6.md](ev-v6.md) 第 2 节），数据中的旧条目保持冻结：

- CT-09 的「非空、一致的前缀码」中，「非空」指每个合法码字的编码非空，不是写出语言非空（CT-09.2）。
- CT-03 缺少排中律前提；「相互独立」不成立，三种读法可以在同一历史中同时出现（CT-03.2）。
- CT-07 缺少两个列表长度前提（CT-07.2）。

CT-13 的创新等级在 EV-VI 复核中由 N2 降为 N1。
