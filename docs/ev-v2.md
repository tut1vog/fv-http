# EV-II：修复保证评价（Remediation Assurance）

本报告是独立评价分支 EV 的第二阶段（EV11–EV20）。协议见 [ev-protocol-v2.md](ev-protocol-v2.md)（在任何 EV-II 结果之前单独提交，见 §8 的限制）。证据文件在 `evidence/ev/`，`make check-ev` 检查全部规则。

本轮要回答的问题：**安全研究人员已经知道一项修复方案时，使用 fv-http 还能让他们多知道什么？**

简短回答：

- 对两条 RFC 层面的防御原则（RFC 的分帧规则、代理只写出合规报文），fv-http 给出机器检查的、条件写明的充分性（R2 = CONDITIONAL）。这是厂商材料和 RFC 本身都没有的。
- 对 Pingora 的修复（复用前排空，否则不复用），fv-http 在一个抽象时机模型中给出条件充分性，并指出厂商材料没有提到的发送方前提。
- 对 Node.js / llhttp 的三项修复，fv-http 不能说明单项改动是否充分（R2 = UNKNOWN），只能把改动对到 RFC 规约的位置，说明它们是充分条件的一部分，或者与 RFC 接收方之间的边界一致无关。
- 对任何修复版本，fv-http 都没有实现层保证（R3 = NONE）。没有任何条目到达 R4。

## 1. 四层保证与不升级规则

> **更正（EV-F04，见 [`ev-v3.md`](ev-v3.md) §7）。** 本节原先要求 R4 ≤ R3 ≤ R2。这不正确：规约充分（R2）与实现符合（R3）在逻辑上可以分别成立。现在 R2、R3、R4 分别评价，系统保证由组合得到：版本保证 = min(R2, R3)，部署保证 = min(R2, R3, R4)。下面的汇总表已加上这两列；EV-II 六个条目的状态没有改变，组合结果都是 `NONE`。

| 层 | 含义 | 证据种类 |
| --- | --- | --- |
| R1 | 厂商声明已修复 | 厂商公告、CVE 记录、修复提交 |
| R2 | 修复规约对某个性质充分 | 一般范围（general）的定理，带条件 |
| R3 | 某个具体版本满足该规约 | 同版本模型或桥接证据，加精化 |
| R4 | 某个部署满足该规约 | 部署证据 |

各层独立评价，不自动升级：R1 = ESTABLISHED 不推出 R2；R2 = CONDITIONAL 不推出 R3；`check-ev.py` 拒绝 R2 = ESTABLISHED（模型中的充分性最多是 CONDITIONAL，因为规约充分性依赖 PF 303/304 等 Supported 项）。

## 2. 修复主张分类（EV11）

每条厂商声明分为四类：版本（version）、行为（behaviour）、局部性质（local_property）、系统保证（system_guarantee）。在本轮的三个厂商修复中，**没有一条厂商声明属于系统保证**：公告给出版本与缺陷描述，修复提交给出局部规则。「修复后不再走私」这一系统性表述只出现在二手转述中，厂商原文没有。分类逐条记录在 `remediation.json` 的 `statements`。

## 3. 修复规约（EV12）与性质对应（EV13）

| 条目 | 规约（保持原范围） | 对应的性质 | 对应强度 |
| --- | --- | --- | --- |
| RM-PG-01 | 复用下游 HTTP/1.x 连接前读完前一请求的内容；读不完或不保持连接则关闭（pingora-core 0.5.0 起） | 单连接前缀性质（`ExpectTiming.expect_timing_safe`） | C |
| RM-ND-01 | llhttp v6.0.7：请求中 chunked 之后不得再有 TE 值 | `Spec.Body` 的 B_chunked 分支（合并后最后一个是 chunked）的一个必要部分 | C |
| RM-ND-02 | llhttp v6.0.7：字段值后只接受 CRLF | profile 决策点 `bare_lf_fields = false` | C |
| RM-ND-03 | llhttp v6.0.10：chunked 之后的续行取消 chunked；空白中的单独 LF 报错 | `Spec.Body` 的元素文法；代理场景对应 `Refine.compose` | I |
| RM-RFC-01 | RFC 9112 的分帧规则（作为某个 RFC profile） | 两个 RFC 接收方边界一致 | C |
| RM-RFC-02 | 代理只写出满足写出合同、与所读一致的报文 | 后端读出的是转发序列的前缀 | C |

## 4. 被复用定理的确切范围（EV14）

`evidence/ev/theorems.json` 逐条记录被引用定理的量词、前提、结论、「没有说的内容」与模型覆盖前提。v2 轮次引用的每个形式引用都必须在其中登记（checker 规则）。对 EV-I 验收中指出的两处范围问题：

- `Ambiguity.req_unique`：说的是**两个满足本仓库 `Req` 关系的结果**剩余输入相同。用于真实接收方时，前提是该接收方在该输入上的读法等于某个 RFC profile 的 `Req`（模型覆盖前提）。它不说双方都接受，不说连接关闭决定相同。
- `Kettle.cl0_needs_a_deviation`：只对固定输入 `w_cl` 成立，是实例，不是一般结论。

EV-I 中依赖这两个定理的主张 CLM-02、CLM-07、CLM-08 已按 EV-F01 规则出新版本（CLM-02.2、CLM-07.2、CLM-08.2，`supersedes` 指向旧版本），旧版本与 EV-I-r1 的评价原样保留。新版本把实例与一般结论分开，并写明覆盖前提。

## 5. 充分性、非空性与组合（EV15–EV17）

**条件充分性（EV15）。** R2 = CONDITIONAL 的条目及其条件：

- RM-PG-01（`expect_timing_safe`，一般定理）：服务器在每个读取位置的读法等于某个 RFC profile；每个位置都不早答后跳过内容；发送方每条写出满足 `qw_ok_ctl`，且不在停发内容后复用连接；单条 HTTP/1.1 连接，时机是任意排程而非时钟，排空超时按关闭处理。结论是前缀性质，k 可以为 0，**不含活性**。另一个前提缺口：Pingora 与 RFC profile 的一致只在函数模型层有证明（`PingoraReq.pg_req_agree`），且该模型不含复用代码。
- RM-RFC-01（`req_unique`、`stream_comparable`）：双方读法都等于某个 RFC profile 的 `Req`；只比较都接受的情形；关闭决定可以不同。
- RM-RFC-02（`Refine.compose`）：前端写出属于谓词 F 且 F ⊆ W；后端在 W 上忠实并在关闭时停止；前缀性质，不含活性。

RM-ND-01、02、03 的 R2 为 UNKNOWN：fv-http 证明的是整套 RFC 规则下的一致，不是单项改动的充分性。

**非空性（EV16）。** 每个 R2 = CONDITIONAL 的条目都要有三部分，checker 强制：

| 条目 | 前提可满足 | 正常行为仍被接受 | 排除的行为确实有害 |
| --- | --- | --- | --- |
| RM-PG-01 | `ExpectTiming.w_ok` | `expect_skip_smuggles` 的第三个合取项：不跳过内容的动作下 strict 服务器读出 POST 与完整内容（k = 1） | `expect_skip_smuggles`、`expect_abort_reuse_desyncs` |
| RM-RFC-01 | `Kettle.prefix_is_a_request` | 同上（实例） | `NodeReq.node_dev_upgrade_chunked` |
| RM-RFC-02 | `NonVacuous.ngx_front_w0` | `NonVacuous.live_ngx_pg` | `NgxNgx.ngx_ngx_set_cl_smuggles` |

「正常行为仍被接受」都只有实例证据，不是一般的活性定理。

**组合（EV17）。** Pingora 的单连接保证迁移到「CDN 前端 → Pingora」时，需要前端写出满足 `qw_ok_ctl` 且不停发后复用；前端没有模型，这一前提是 UNKNOWN。多跳链还需要各跳的读方合同（O5）。Node.js 作为代理时的写出没有模型，`Refine.compose` 无法实例化（RM-ND-03 组合为 UNKNOWN）。

## 6. 实现证据（EV18）

| 条目 | 版本对齐 | 规约成立 | 模型满足 | 源码精化 | 部署 |
| --- | --- | --- | --- | --- | --- |
| RM-PG-01 | 不同（模型 0.9.1 无复用代码；修复 0.5.0） | Established | OpenS | OpenS | OpenS |
| RM-ND-01 | 不同（模型 llhttp 9.5.0；修复 6.0.7） | NA | OpenS | OpenS | OpenS |
| RM-ND-02 | 不同 | NA | OpenS | OpenS | OpenS |
| RM-ND-03 | 不同（修复 6.0.10） | NA | OpenS | OpenS | OpenS |
| RM-RFC-01 | n/a | Established | Supported（当前 llhttp 模型在都接受时一致，但不完全满足规则） | Assumed | OpenS |
| RM-RFC-02 | n/a | Established | NA（本轮案例中的代理没有模型） | OpenS | OpenS |

当前模型（Pingora 0.9.1、Node.js 26.15.0）不是修复版本行为的证据；没有桥接证据时 R3 为 NONE 或 UNKNOWN。

## 7. 增量价值（EV19）

| 条目 | 只有厂商材料时知道什么 | 加上 fv-http 多知道什么 | 评价 |
| --- | --- | --- | --- |
| RM-PG-01 | 修复做法（复用前排空，否则不复用）、版本、受影响配置 | 在任意排程下「每个位置都排空或关闭」对前缀性质充分（条件写明）；单个位置跳过内容就足以出错，与修复把责任从各过滤器移到会话结束处一致；**保证还依赖厂商材料没有提到的发送方条件**：上游不得停发内容后复用连接 | EXPLANATORY |
| RM-ND-01 | 版本、缺陷类别、提交中的规则 | 把规则对到 RFC 规约的确切位置，说明它只是充分条件的一部分，解释了为什么局部修复后仍可能被更正（但不能预测更正） | EXPLANATORY |
| RM-ND-02 | 修复要求 CRLF、版本（16.x 冲突） | 在 RFC 接收方之间这一取值与边界一致无关；这项修复的安全作用不在于恢复 RFC 接收方之间的一致，厂商材料也没有说明防的是哪类对端 | EXPLANATORY |
| RM-ND-03 | 续行与 chunked 的交互被修正、版本 | 区分两种修法：厂商改读取，形式化的充分条件约束写出；后者覆盖整类转发错误，但需要代理的写出模型 | EXPLANATORY |
| RM-RFC-01 | RFC 给出规则并说明目的，无充分性论证 | 机器检查：满足规则的任意两个接收方在都接受的输入上边界相同；RFC 的 MAY 选项不影响这一结论 | FORMALIZED |
| RM-RFC-02 | 公告描述了违反该原则的代理 | 与具体缺陷无关的充分条件（约束写出），以及违反时的反例 | FORMALIZED |

没有条目达到 THEORETICAL（新的、可推广的理论结论）或 EMPIRICAL（独立样本上的经验发现）。EXPLANATORY 的意思是：厂商材料已经给出事实，fv-http 给出解释或位置，而不是新的事实。

**对研究人员的线索价值。** 对已知修复，fv-http 最有用的三类信息是：(1) 修复保证依赖的**未写明前提**（RM-PG-01 的发送方条件；RM-RFC-01 的模型覆盖前提）；(2) 局部修复与**整套充分条件之间的差距**（RM-ND-01、03），这正是后续更正出现的位置；(3) 某项修复与 RFC 接收方之间的边界一致**无关**（RM-ND-02），提示其作用要到 RFC 之外的对端去找。这些都是检查方向，不是漏洞结论。

## 8. 独立性与协议先后（EV-F02）

本轮的独立性分四个维度评价，记录在 `results.json` 的 `independence`：

| 轮次 | 材料独立 | 样本未用于定义设计 | 标注者独立 | 评价者独立 | 协议先于结果 |
| --- | --- | --- | --- | --- | --- |
| EV-I-r1 | yes | partial | no | no | none |
| EV-II-r2 | yes | partial | no | no | git_history_self_controlled |

- 材料独立：事实来自厂商与 RFC 原文，不来自 SD/DA 文件。
- 样本：DA78 的样本参与过 fv-http 的定义设计，标为 partial。
- 标注者与评价者：事实抽取、主张撰写与评价都由同一个代理完成，与形式化工作的作者属于同一来源，标为 no。所以本轮**不能**宣称独立专家验证；`check-ev.py` 规定 EMPIRICAL 只能在标注者与评价者都为 yes 时使用。
- 协议先后：EV-II 协议在单独的提交中先于结果提交，但 git 历史由同一方控制，可以改写。单个提交本身不能证明协议先于结果（EV-I 就是这种情况，记为 none）。真正的先后证明需要第三方时间戳或外部登记，本轮没有。

## 9. 冻结（EV-F01）

- 每个来源与每条主张按条目登记 sha256（`freeze.json` 的 `entries`）；任何文字或版本信息改动都会被拒绝，除非作为新版本（新 id，`supersedes` 指向旧版本）。
- 每个轮次登记它引用的主张的快照（`round_claims`）。
- 事实文件、对照文件与两份协议整文件冻结。
- `scripts/test_check_ev.py` 的变异测试包括：改动 CLM-01 文字、改动或删除来源、删除主张、错误的 `supersedes`、缺独立性记录、在依赖性评价上用 EMPIRICAL，以及修复保证的层次违规。

## 10. 生成的证据矩阵

<!-- ev2-summary:begin -->
由 `scripts/check-ev.py --write-summary` 生成，CI 检查一致。

**修复保证的四层状态**（R2、R3、R4 分别评价；版本保证 = min(R2, R3)，部署保证 = min(R2, R3, R4)，R1 不参与组合，EV-F04）

| 条目 | 案例 | R1 | R2 | R3 | R4 | 版本保证 | 部署保证 | 充分性 | 增量 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| RM-PG-01 | CASE-PG-01 | `ESTABLISHED` | `CONDITIONAL` | `NONE` | `NONE` | `NONE` | `NONE` | `SUFFICIENT_IN_MODEL` | `EXPLANATORY` |
| RM-ND-01 | CASE-ND-03 | `ESTABLISHED` | `UNKNOWN` | `NONE` | `NONE` | `NONE` | `NONE` | `UNKNOWN` | `EXPLANATORY` |
| RM-ND-02 | CASE-ND-02 | `ESTABLISHED` | `UNKNOWN` | `NONE` | `NONE` | `NONE` | `NONE` | `UNKNOWN` | `EXPLANATORY` |
| RM-ND-03 | CASE-ND-01 | `ESTABLISHED` | `UNKNOWN` | `NONE` | `NONE` | `NONE` | `NONE` | `UNKNOWN` | `EXPLANATORY` |
| RM-RFC-01 | NORM | `NA` | `CONDITIONAL` | `UNKNOWN` | `NONE` | `UNKNOWN` | `NONE` | `SUFFICIENT_IN_MODEL` | `FORMALIZED` |
| RM-RFC-02 | NORM | `NA` | `CONDITIONAL` | `NONE` | `NONE` | `NONE` | `NONE` | `SUFFICIENT_IN_MODEL` | `FORMALIZED` |

**被引用定理的范围**（EV14）

| 定理 | 范围 |
| --- | --- |
| `Ambiguity.req_unique` | general |
| `Stream.stream_comparable` | general |
| `Spec.Body` | general |
| `Kettle.cl0_needs_a_deviation` | instance |
| `Kettle.prefix_is_a_request` | witness |
| `BodyDev.cl0_backend_smuggles` | witness |
| `Expect.early_skip_smuggles` | witness |
| `Expect.pair_ngx_eclose` | general |
| `ExpectTiming.expect_timing_safe` | general |
| `ExpectTiming.expect_skip_smuggles` | witness |
| `ExpectTiming.expect_abort_reuse_desyncs` | witness |
| `ExpectTiming.w_ok` | instance |
| `Refine.compose` | general |
| `ReqFwd.qw_ok` | general |
| `NonVacuous.live_ngx_pg` | witness |
| `NonVacuous.ngx_front_w0` | witness |
| `NgxNgx.ngx_ngx_set_cl_smuggles` | witness |
| `LlhttpHeaders.ll_headers_refines` | general |
| `LlhttpReq.node_req_agree` | general |
| `NodeReq.node_dev_te_junk` | witness |
| `NodeReq.node_dev_upgrade_chunked` | witness |
| `DAExternal.hidden_bv` | general |
| `DAExternal.core_readings` | general |
| `DAExternal.bv_iff_readings` | general |

**评价轮次 `EV-II-r2`**

| | `KNOWN` | `FORMALIZED` | `EXPLANATORY` | `THEORETICAL` | `EMPIRICAL` | `UNASSESSED` | 合计 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `SUPPORTED` | 0 | 2 | 7 | 0 | 0 | 0 | 9 |
| `REFUTED` | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `UNKNOWN` | 0 | 0 | 0 | 0 | 0 | 2 | 2 |
| `OUT_OF_SCOPE` | 0 | 0 | 0 | 0 | 0 | 1 | 1 |

| 结果 | 主张 | 取代 | 符合程度 | 等级 | 创新 |
| --- | --- | --- | --- | --- | --- |
| RES-20 | CLM-02.2 | CLM-02 | `SUPPORTED` | C | `FORMALIZED` |
| RES-21 | CLM-07.2 | CLM-07 | `SUPPORTED` | C | `EXPLANATORY` |
| RES-22 | CLM-08.2 | CLM-08 | `UNKNOWN` | U | `UNASSESSED` |
| RES-23 | CLM-20 | — | `SUPPORTED` | C | `FORMALIZED` |
| RES-24 | CLM-21 | — | `SUPPORTED` | I | `EXPLANATORY` |
| RES-25 | CLM-22 | — | `SUPPORTED` | C | `EXPLANATORY` |
| RES-26 | CLM-23 | — | `SUPPORTED` | C | `EXPLANATORY` |
| RES-27 | CLM-24 | — | `SUPPORTED` | I | `EXPLANATORY` |
| RES-28 | CLM-25 | — | `SUPPORTED` | C | `EXPLANATORY` |
| RES-29 | CLM-26 | — | `SUPPORTED` | I | `EXPLANATORY` |
| RES-30 | CLM-27 | — | `OUT_OF_SCOPE` | U | `UNASSESSED` |
| RES-31 | CLM-28 | — | `UNKNOWN` | I | `UNASSESSED` |
<!-- ev2-summary:end -->

## 11. 限制

- 修复版本都没有模型；R3 对所有厂商修复都是 NONE。
- R2 = CONDITIONAL 的条件中，「读法等于某个 RFC profile」对真实实现只在函数模型层有支持（Supported/Assumed），不是 Established。
- 时机模型是排程，不是时钟；没有活性定理，只有活性实例。
- Pingora 修复是否覆盖缓存命中路径为 UNKNOWN（RES-31）：EV 没有阅读 0.5.0 的缓存路径源码。
- 部分来源（Cloudflare 博客、RFC 编辑站点）经抓取工具读取，无法在本环境中取得原始字节；这一点记在来源的 `retrieval` 字段。
- 独立性限制见 §8。

更多限制见 [ev-limitations.md](ev-limitations.md)。
