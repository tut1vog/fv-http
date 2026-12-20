# 独立评价 EV-I：历史研究的解释能力（EV01–EV10）

EV 是 fv-http 的独立评价分支：用不由 fv-http 产生的公开材料检验其他分支的结论，并允许否定它们。EV-I 用五个有修复记录的公开历史案例（Pingora 一例、Node.js 四例）、RFC 9112 的规范性条款和 DA78 的十个既有情形，检验 SD、DA 与实现模型的结论。本轮没有新增 Rocq 定理，也不涉及任何复现、探测或实验环境。

> **勘误（EV-II，见 [`ev-v2.md`](ev-v2.md) §4）。** 本轮的 CLM-02、CLM-07、CLM-08 对定理范围表述过宽：`Kettle.cl0_needs_a_deviation` 只对固定输入 `w_cl` 成立；`Ambiguity.req_unique` 说的是两个满足本仓库 `Req` 关系的结果剩余输入相同，用于真实接收方需要「读法等于某个 RFC profile 的 `Req`」这一模型覆盖前提。三条主张已出新版本 CLM-02.2、CLM-07.2、CLM-08.2（`supersedes`），在 EV-II-r2 中重新评价；下面 EV-I-r1 的结果按冻结规则原样保留。另：EV-I 只有一次提交，不能证明协议先于结果；四个独立性维度的评价见 `results.json` 的 `independence`。

## 结论概要

1. **事实基准独立于 fv-http，但规模很小。** 24 条事实全部引用外部来源，陈述中不出现 fv-http 的定义名与判定词（`check-ev.py` 检查）。五个案例的来源此前没有被仓库使用过；RFC 9112 已被 DA 使用，标为既有来源，DA78 情形标为既有样本。
2. **在独立案例上，SD 只能判定一例。** Pingora 案例（CVE-2025-4366）的描述足以读作 `Hidden`，与厂商的分类一致（`SUPPORTED`，C 级，`KNOWN`）。Node.js 的四个案例公告只描述解析器机制，没有字节、拓扑和另一方的读法，SD 在不额外假设部署时无法判定（`UNKNOWN`）。这不是 SD 判错，而是 SD 的现象层与公告的机制层之间缺一层可以核对的映射。
3. **当前模型不能说明历史版本。** Pingora 0.9.1 模型不含缓存路径，对该 CVE 是 `OUT_OF_SCOPE`；Node.js 26.15.0 模型与 2022 年受影响的版本之间没有桥接证据，相关结论都是 `UNKNOWN`。
4. **两条厂商修复声明被后续证据反驳，但反驳来自厂商自己。** 2022-07 对 CVE-2022-32213、CVE-2022-32215 的修复声明被 2022-09 的更正与 CVE 记录反驳（`REFUTED`，`KNOWN`）。fv-http 对发现这两处不充分没有贡献。另发现一处来源冲突：CVE-2022-32214 的记录与公告对 16.x 的修复版本不一致，保留为 `UNKNOWN`。
5. **fv-http 增加的知识是形式化与解释，没有新的现实知识。** 19 条结果中没有 `THEORETICAL`，没有 `EMPIRICAL`。`FORMALIZED` 两条（§9.3 的要求与 CL.0 的已知形状），`EXPLANATORY` 两条：`req_unique` 把历史分帧分歧统一归到「至少一方偏离 RFC」上；Node.js 2022-09 的 obs-fold 更正恰好落在配对定理的写出器前提之外。
6. **在这些案例上，形式化工作没有提供额外研究价值的地方**：修复是否充分（三条 `UNKNOWN`、两条 `REFUTED` 全由厂商材料决定）、受影响版本的确定、历史版本的行为。这些问题上 fv-http 的贡献为零，报告如实记录。

## 交付物

| 任务 | 文件 | 内容 |
| --- | --- | --- |
| EV01 | [`ev-protocol.md`](ev-protocol.md) | 研究问题、纳入与排除、独立性规则、两个评价维度、版本规则、冻结规则；按哈希冻结 |
| EV02 | `evidence/ev/sources.json` | 10 个来源：URL、发布方、发布与取得日期、取得方式、版本范围、独立性、此前是否被使用 |
| EV03 | `evidence/ev/facts.json` | 6 个案例（5 个独立案例与规范条款），24 条中性事实，冻结 |
| EV04 | `evidence/ev/claims.json`、`results.json` | SD/DA 的分类与对应（CLM-01、CLM-16 到 CLM-18） |
| EV05 | `evidence/ev/controls.json` | 7 条 RFC 正常行为对照与 10 条 DA78 既有样本，预期标签先于 fv-http 判定写定，冻结 |
| EV06 | 同上 | 5 条厂商修复声明（CLM-06、CLM-12 到 CLM-15），与形式化保证分开记录 |
| EV07 | 同上 | 每条结果的创新类别及依据 |
| EV08 | 同上 | 每条结果的五维可信基（PF80）与证据状态（PF71） |
| EV09 | `scripts/check-ev.py`、`scripts/test_check_ev.py`、`Makefile` | `make check-ev`；14 个变异测试 |
| EV10 | 本文、[`ev-limitations.md`](ev-limitations.md) | 阶段报告与局限 |

## 1. 研究协议（EV01）

协议在登记事实之前写定并冻结（[`ev-protocol.md`](ev-protocol.md)）。要点：事实只引用外部来源；陈述不使用 fv-http 的定义名；已被 DA 用过的来源和样本单独标注；版本不同又没有桥接证据时，关于历史实现的结论只能是 `UNKNOWN` 或 `OUT_OF_SCOPE`；冻结后的事实、对照与评价轮次只增不改。

## 2. 来源（EV02）

| 来源 | 发布方 | 日期 | 取得方式 | 此前被 fv-http 使用 |
| --- | --- | --- | --- | --- |
| RFC 9112 | IETF | 2022-06 | 抓取工具 + 仓库抽取（互相核对） | 是（DA 的 R1，条款基线） |
| Pingora 公告 | Cloudflare | 2025-05-22 | 抓取工具（短引文） | 否 |
| CVE-2025-4366 | CVE（CNA：Cloudflare） | 2025-05-22 | 抓取工具 | 否 |
| Node.js 2022-07 公告 | Node.js | 2022-07-07 | 原始 HTML 全文 | 否 |
| Node.js 2022-09 公告 | Node.js | 2022-09-23 | 原始 HTML 全文 | 否 |
| CVE-2022-32213、32214、32215、35256 | CVE（CNA：HackerOne） | 2022-07-14、2022-12-05 | 抓取工具 | 否 |
| DA78 情形 | fv-http | 2026-12-19 | 仓库 | 是（既有样本） |

本会话的网络策略不允许直接访问 blog.cloudflare.com 与 www.rfc-editor.org，所以这两处来源经抓取工具读取，只保留了短引文。Node.js 的两份公告是从原始 HTML 抽取的全文，引文逐字。

## 3. 事实基准（EV03）

| 案例 | 事实 | 要点 |
| --- | --- | --- |
| CASE-PG-01 Pingora | F-PG-01 到 F-PG-05 | 缓存命中时跳过请求内容的消费，未读字节留在连接上；只在启用缓存时受影响；< 0.5.0 受影响，0.5.0 修复；时间线 |
| CASE-ND-01 CVE-2022-32213 | F-ND-01、F-ND-04、F-ND-06、F-ND-08 | Transfer-Encoding 的解析与校验；2022-07 称已修复；2022-09 称可借 obs-fold 绕过；CVE 记录把 2022-07 的发布版本列为受影响 |
| CASE-ND-02 CVE-2022-32214 | F-ND-02、F-ND-09 | 不严格以 CRLF 分隔；**来源冲突**：16.x 的修复版本，公告是 16.16.0，CVE 记录是 16.20.0 |
| CASE-ND-03 CVE-2022-32215 | F-ND-03、F-ND-05、F-ND-08 | 多行 Transfer-Encoding；2022-09 称 2022-07 的修复不完整 |
| CASE-ND-04 CVE-2022-35256 | F-ND-07、F-ND-10 | 字段行不以 CRLF 结束；作为新编号发布，没有被称为 32214 的不完整修复 |
| 规范 | F-RFC-01 到 F-RFC-08 | §9.3 读完内容或关闭；§2.2 单独 LF（MAY）；§5.2 obs-fold；§6.1 TE 与 CL 并存；§6.3 chunked 不是最后编码；§11.2；§9.3.2 流水线；§9.6 close |

F-ND-11 是一条缺失事实：两份 Node.js 公告关于这四个编号的段落都没有给出字节、拓扑或另一方的读法。这条缺失决定了第 4 节的大部分结论。

## 4. SD/DA 忠实性审计（EV04）

| 主张 | 结果 | 说明 |
| --- | --- | --- |
| CLM-01 SD 把 Pingora 案例判为 `Hidden` | `SUPPORTED`，C，`KNOWN` | 外部来源称之为请求走私（CWE-444），机制与 §9.3 所说的「剩余数据被误读为下一条请求」一致；读作 `Hidden` 是解释步骤 |
| CLM-16 SD 能判定 Node.js 的四个案例 | `UNKNOWN` | 公告在机制层，SD 在现象层；不假设部署就无法判定 |
| CLM-17 ¬`HopSI` 与 RFC 9112 §11.2 的 C 级对应 | `UNKNOWN` | EV 使用的 RFC 正是 DA 的 R1，不能独立确认；没有严格意义上的循环（DA 没有由 SD 反推 RFC 的标签），但也没有 DA 之外的确认。O2.1 维持 C 级 |
| CLM-18 `DupRead` 没有外部文献支持 | `OUT_OF_SCOPE` | EV-I 只有 HTTP/1.1 案例，不能检验身份唯一性扩展 |

**对 DA 外部对应的判断。** DA 对 RFC 9112 的对应不存在「由 SD 判定生成事实标签」的循环，但它的证据与 EV-I 的规范性事实同源。EV-I 能提供的独立证据只有一例（CASE-PG-01），而且对应的是厂商与 CWE 的分类，不是 RFC §11.2 的定义。所以 O2.1、O2.3、O2-r 的状态都不变。

## 5. 正常行为对照（EV05）

七条 RFC 对照的预期标签由条款给出（全部 `normal`），在比较之前写定。fv-http 在这七条上都读作非边界违反，没有误报。这一结果的力度有限：

- 其中三条（CTL-01 到 CTL-03）借用的是 SD 冻结前的对照 `n_close`、`n_pipe`、`n_tailclose`，由定义作者构造，经 `SDConsolidate.h1_msg_boundary` 转到 SD v1.0，转写步骤没有单独的定理；冻结前的 K1、K2 在其中两条上会误报，SD v1.0 不会。
- 另外四条（CTL-04 到 CTL-07）是把情形映射到 `req_unique` 的解释，强度为 interpretive。
- 七条都是正常行为，只能检验误报，不能检验漏报。

DA78 的十个情形作为既有样本单独统计：EV 按情形描述与 RFC 条款给出的预期中，四条与 SD 一致（情形 1、5、8、10），其余六条无法比较（情形 2、3、4、6、7 的预期为 undetermined，情形 9 为响应方向）。在 SD 判为边界违反、而 EV 无法从 RFC 确认的四个情形（2、3、6、7）上，SD 是否过宽仍然未决；这与 DA79 对 R1 的 U 判断一致，需要 O2-r 的外部审阅。

## 6. 修复声明登记（EV06）

| 声明 | 厂商实际声明 | 研究者解释 | 形式化保证 | 结果 |
| --- | --- | --- | --- | --- |
| Pingora 0.5.0 修复 CVE-2025-4366 | 有（公告、CVE 记录；两者都出自 Cloudflare） | 本轮未收集 | 无：0.9.1 模型不含缓存路径 | `UNKNOWN` |
| 2022-07 修复 CVE-2022-32213 | 有 | 2022-09 更正：可借 obs-fold 绕过（报告者 Haxatron） | 无 | `REFUTED` |
| 2022-07 修复 CVE-2022-32215 | 有 | 2022-09 更正：修复不完整（报告者 JFrog） | 无 | `REFUTED` |
| 2022-07 修复 CVE-2022-32214（16.x 为 16.16.0） | 有 | CVE 记录写 16.20.0，冲突 | 无 | `UNKNOWN` |
| 2022-09 修复（llhttp 6.0.10） | 有 | CVE 记录的范围与之一致，但同出一个披露流程 | 无 | `UNKNOWN` |

五条修复声明都没有形式化保证。fv-http 的 Node.js 与 Pingora 模型都是当前版本，与这些修复版本之间没有桥接。

## 7. 知识增量（EV07）

| 案例 | 原始文献已有的 | fv-http 增加的 | 类别 |
| --- | --- | --- | --- |
| CASE-PG-01 | 现象、机制、后果、修复版本；RFC §9.3 的要求与后果 | 把「RFC 读法唯一，所以不读完内容的一方必是偏离方」写成定理（`Kettle.cl0_needs_a_deviation`）；关闭连接时的配对定理 | `FORMALIZED` |
| CASE-ND-01、03 | 解析器缺陷、修复与更正 | `req_unique`：RFC 内的接收方之间没有边界分歧，所以每个分歧都要有偏离方；obs-fold 更正落在写出器前提 `qw_ok` 之外 | `EXPLANATORY` |
| CASE-ND-02、04 | 解析器缺陷 | 指出「不严格使用 CRLF」同时覆盖 RFC 允许与不允许的行为，有意义的分歧只能出在后者（作为线索，不是结论） | 无（结果为 `UNKNOWN`） |
| 修复声明 | 全部 | 无 | `KNOWN` |

`req_unique` 作为数学结论是否已有先例，本轮没有核查优先性，所以记为 `EXPLANATORY` 而不是 `THEORETICAL`。

**给安全研究人员的线索**（`results.json` 的 `clue` 字段，均为模型层的观察，不是漏洞）：

- 「不严格使用 CRLF」这类描述同时覆盖 §2.2 允许的单独 LF 与不允许的其他行为，修复范围因此不清楚；按 `req_unique`，有意义的分歧只能出在超出 §2.2 的部分（RES-08）。
- llhttp 9.5.0 对 Transfer-Encoding 元素只检查最后一个是否为 chunked（`NodeReq.node_dev_te_junk`，D8），与 2022 年同一字段的校验问题相邻；按模型它单独不挪动边界（RES-19）。
- 五个独立案例中四个无法用 SD 直接判定：形式化定义需要的现象层事实，厂商公告通常不提供（RES-16）。

## 8. 可信基审计（EV08）

每条结果按 PF80 的五个维度登记状态：

- **逻辑**：引用的定理都闭合（`Established`）；与修复声明有关的结果不涉及定理（`NA`）。
- **充分性**：涉及 SD 的结果都依赖 `OpenS` 的 348（O2-r）；涉及 RFC 主规约的依赖 `Supported` 的 303、304。没有一条结果的充分性维度是 `Established`。
- **精化**：历史版本全部 `OpenS`；Node.js 26.15.0 模型为 `Assumed`（读源码转写，llparse 生成的 C 没有与模型机器比较）。
- **证据**：抓取工具读取的来源记为 `Supported`；两条 `REFUTED` 依据的更正公告是逐字引文，记为 `Established`。
- **部署**：默认配置、缓存启用与否等记为 `Assumed`。

没有任何一条主张是实现保证，更没有无条件实现保证；`check-ev.py` 检查这一点。

## 9. 机器检查（EV09）

`make check-ev` 运行 `scripts/check-ev.py` 与 `scripts/test_check_ev.py`，CI 的 build 任务中也运行这两项。检查规则见 [`ev-protocol.md`](ev-protocol.md) 第 7 节。回归测试对数据做 14 种变异（事实中出现定义名、事实引用内部来源、定理名不存在、对历史版本给出 SUPPORTED、UNKNOWN 不写缺少的证据、EMPIRICAL 没有第三方确认、THEORETICAL 没有 M 级定理、无条件实现保证、删除已冻结轮次、修改已冻结结果、DA78 情形不标既有样本、结论没有证据、标识重复、汇总表过期），每一种都必须被拒绝。

## 10. 汇总（EV10）

<!-- ev-summary:begin -->
评价轮次 `EV-I-r1`（由 `scripts/check-ev.py --write-summary` 生成，CI 检查一致）。

**两个维度的交叉表**（行：事实符合程度；列：知识创新程度）

| | `KNOWN` | `FORMALIZED` | `EXPLANATORY` | `THEORETICAL` | `EMPIRICAL` | `UNASSESSED` | 合计 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `SUPPORTED` | 1 | 2 | 2 | 0 | 0 | 0 | 5 |
| `REFUTED` | 2 | 0 | 0 | 0 | 0 | 0 | 2 |
| `UNKNOWN` | 3 | 0 | 0 | 0 | 0 | 7 | 10 |
| `OUT_OF_SCOPE` | 0 | 0 | 0 | 0 | 0 | 2 | 2 |
| 合计 | 6 | 2 | 2 | 0 | 0 | 9 | 19 |

**逐条结果**

| 结果 | 主张 | 来源 | 对象 | 案例 | 符合程度 | 等级 | 创新 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| RES-01 | CLM-01 | formal | sd_definition | CASE-PG-01 | `SUPPORTED` | C | `KNOWN` |
| RES-02 | CLM-02 | formal | framework | CASE-PG-01 | `SUPPORTED` | C | `FORMALIZED` |
| RES-03 | CLM-03 | formal | framework | CASE-PG-01 | `SUPPORTED` | C | `FORMALIZED` |
| RES-04 | CLM-04 | inferred | current_model | CASE-PG-01 | `OUT_OF_SCOPE` | U | `UNASSESSED` |
| RES-05 | CLM-05 | inferred | historical_impl | CASE-PG-01 | `UNKNOWN` | U | `UNASSESSED` |
| RES-06 | CLM-06 | vendor | fix | CASE-PG-01 | `UNKNOWN` | I | `KNOWN` |
| RES-07 | CLM-07 | formal | framework | CASE-ND-01、CASE-ND-03 | `SUPPORTED` | C | `EXPLANATORY` |
| RES-08 | CLM-08 | formal | framework | CASE-ND-02、CASE-ND-04 | `UNKNOWN` | U | `UNASSESSED` |
| RES-09 | CLM-09 | formal | framework | CASE-ND-01 | `SUPPORTED` | I | `EXPLANATORY` |
| RES-10 | CLM-10 | inferred | current_model | CASE-ND-01、CASE-ND-02、CASE-ND-03、CASE-ND-04 | `UNKNOWN` | I | `UNASSESSED` |
| RES-11 | CLM-11 | inferred | historical_impl | CASE-ND-01、CASE-ND-02、CASE-ND-03、CASE-ND-04 | `UNKNOWN` | U | `UNASSESSED` |
| RES-12 | CLM-12 | vendor | fix | CASE-ND-01 | `REFUTED` | I | `KNOWN` |
| RES-13 | CLM-13 | vendor | fix | CASE-ND-03 | `REFUTED` | I | `KNOWN` |
| RES-14 | CLM-14 | vendor | fix | CASE-ND-02 | `UNKNOWN` | I | `KNOWN` |
| RES-15 | CLM-15 | vendor | fix | CASE-ND-01、CASE-ND-03、CASE-ND-04 | `UNKNOWN` | I | `KNOWN` |
| RES-16 | CLM-16 | formal | sd_definition | CASE-ND-01、CASE-ND-02、CASE-ND-03、CASE-ND-04 | `UNKNOWN` | U | `UNASSESSED` |
| RES-17 | CLM-17 | formal | sd_definition | NORM | `UNKNOWN` | C | `UNASSESSED` |
| RES-18 | CLM-18 | formal | sd_definition | — | `OUT_OF_SCOPE` | U | `UNASSESSED` |
| RES-19 | CLM-19 | inferred | current_model | CASE-ND-01 | `UNKNOWN` | I | `UNASSESSED` |

**对照**（`prior_sample` 为既有样本，不计入独立对照）

| 对照 | 来源 | 既有样本 | 预期 | fv-http 读法 | 强度 | 比较 |
| --- | --- | --- | --- | --- | --- | --- |
| CTL-01 | rfc | 否 | `normal` | `not_BV` | composed | 一致 |
| CTL-02 | rfc | 否 | `normal` | `not_BV` | composed | 一致 |
| CTL-03 | rfc | 否 | `normal` | `not_BV` | composed | 一致 |
| CTL-04 | rfc | 否 | `normal` | `not_BV` | interpretive | 一致 |
| CTL-05 | rfc | 否 | `normal` | `not_BV` | interpretive | 一致 |
| CTL-06 | rfc | 否 | `normal` | `not_BV` | interpretive | 一致 |
| CTL-07 | rfc | 否 | `normal` | `not_BV` | interpretive | 一致 |
| CTL-DA78-1 | DA78 | 是 | `boundary_problem` | `BV` | interpretive | 一致 |
| CTL-DA78-2 | DA78 | 是 | `undetermined` | `BV` | interpretive | 不比较 |
| CTL-DA78-3 | DA78 | 是 | `undetermined` | `BV` | interpretive | 不比较 |
| CTL-DA78-4 | DA78 | 是 | `undetermined` | `U` | interpretive | 不比较 |
| CTL-DA78-5 | DA78 | 是 | `not_boundary_problem` | `not_BV` | interpretive | 一致 |
| CTL-DA78-6 | DA78 | 是 | `undetermined` | `BV` | interpretive | 不比较 |
| CTL-DA78-7 | DA78 | 是 | `undetermined` | `BV` | interpretive | 不比较 |
| CTL-DA78-8 | DA78 | 是 | `not_boundary_problem` | `not_BV` | interpretive | 一致 |
| CTL-DA78-9 | DA78 | 是 | `out_of_scope` | `not_BV` | interpretive | 不比较 |
| CTL-DA78-10 | DA78 | 是 | `not_boundary_problem` | `not_BV` | interpretive | 一致 |

| 样本 | 一致 | SD 过宽 | SD 过窄 | 不比较 |
| --- | --- | --- | --- | --- |
| 独立 | 7 | 0 | 0 | 0 |
| 既有 | 4 | 0 | 0 | 6 |
<!-- ev-summary:end -->

### 对五个验收问题的回答

| 问题 | 回答 |
| --- | --- |
| 有没有真正独立于 fv-http 的事实基准？ | 有，但小：五个案例、十个外部来源；RFC 9112 与 DA78 是既有来源，已单独标注。事实陈述不使用 fv-http 的定义名，由检查脚本保证；两个来源只经抓取工具读取，引文需要人工复核 |
| 有没有足以检验错误分类的正常行为对照？ | 部分：七条 RFC 正常行为对照上没有误报，但三条借用定义作者构造的对照，四条是解释性映射，而且只能检验误报，不能检验漏报 |
| 有没有明确区分历史事实与模型假设？ | 有：每条主张记录模型版本、历史版本与对齐情况；版本不同又没有桥接时只给 `UNKNOWN` 或 `OUT_OF_SCOPE`（检查脚本强制） |
| 有没有诚实保留无法评价的案例？ | 有：19 条结果中 10 条 `UNKNOWN`、2 条 `OUT_OF_SCOPE`，每条 `UNKNOWN` 都写明缺少什么证据 |
| fv-http 相比原始文献增加了什么？ | 两条形式化、两条统一解释；没有新的数学关系（未核查优先性），没有新的现实知识。修复充分性、受影响版本、历史版本行为三个问题上，形式化工作没有提供额外价值 |

### 建议的下一步

- 登记第三方原始报告（HackerOne 报告、修复提交及其测试），补上现象层事实，再检验 CLM-16。
- 核查 `req_unique` 一类结论的优先性，决定它们是 `EXPLANATORY` 还是 `THEORETICAL`。
- 人工按原文复核经抓取工具读取的来源（Cloudflare 公告、RFC 9112、CVE 记录）。
- EV-II（历史修复保证）可以从第 6 节的修复声明表出发；在没有历史版本模型的前提下，它的结论预计主要是 `UNKNOWN`。

局限见 [`ev-limitations.md`](ev-limitations.md)。
