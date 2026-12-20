# EV-V：增量研究价值（Incremental Research Value）

本报告是独立评价分支 EV 的第五阶段（EV41–EV50），同时完成 EV-F07、EV-F08。协议见 [ev-protocol-v5.md](ev-protocol-v5.md)，它在任何 EV-V 结果之前单独提交并推送（0da2884）。证据文件在 `evidence/ev/`：对照数据是 `comparison.json`，B1 工程组的事实是 `facts-5.json`，实现保证的 v5 记录是 `implementation-2.json`，证明项依赖是 `term-deps.json`。它们都由 `make check-ev` 检查，`term-deps.json` 另由 CI 的 audit 任务对照 Rocq 的实际输出核对。本轮没有新增 Rocq 定理。

核心问题：**在相同的外部证据和研究范围下，使用 fv-http 比只使用传统研究材料，究竟增加了哪些可验证的安全知识？**

**研究类型。** 这是基于现有材料的回顾性对照评价。三个评价组由同一代理依次作答，没有相互隔离的研究团队，所以它不是受控实验，也不能推断安全研究人员的实际工作效率。

简短回答：

- **八个问题中，七个有增量，一个没有。** 形式化组（B2）相对工程组（B1）的增量是：
  - 候选理论 1 个（Q01）；
  - 解释 3 个（Q02、Q07、Q08）；
  - 条件保证 2 个（Q03、Q04）；
  - 否定 1 个（Q05）；
  - 无增量 1 个（Q06，实际部署）。
- **增量最大的地方是精确程度。** 在有增量的七个问题上，B2 都把量词、适用范围、前提和结论写成了形式命题。B1 大多停在有限测试，B0 停在自然语言陈述。
- **最需要复核的是否定性贡献。** fv-http 能精确指出一项保证建立在哪些证据和假设上。本轮登记了 6 条被纠正的过度主张，其中 4 条是 fv-http 自己的结论：首次证明分帧无歧义；组合定理由 VST 证明推出；两组前提联合满足；整体达到 L4。
- **EV-F08 用证明项确认了 EV-IV 的判断。** `impl_no_smuggle` 的证明项到达全部七条桥接定理，但不到达任何调用方组合定理，也不到达任何 VST 或 Clight 常量。因此 IA-E03 可以从源码扫描改记为内核依赖，而 VST 与主定理之间仍然只是共享源文件。
- **EV-F07 修正了 EV-IV 自己的记录。** `implementation.json` 的 R3c 用了 R3a 的模型定理作证据，`implementation-2.json` 按类型化证据重写了这一点。审阅者的严格测试（R3a–R3d 全部 ESTABLISHED、共用一条模型定理、源码精化为 OpenS）现在会被拒绝。

## 1. 对照设计（EV41）

三组材料逐级嵌套，回答同样的八个问题（协议 §2、§3）：

| 组 | 材料 |
| --- | --- |
| B0 文献组 | RFC 9110、9112，公开论文与讲义，厂商公告、提交与漏洞记录，公开的外部形式化成果（lean-http1） |
| B1 工程组 | B0，加上 nginx 1.31.10 源码（`release-1.31.10`，6c42fae）、nginx-tests（2dc600e）、llhttp 的测试记录（1392482）。这三处都由 EV 直接核查上游仓库并固定提交 |
| B2 形式化组 | B1，加上 fv-http 的规约、定理（必须在 `theorems.json` 登记过范围）与实现审计条目 |

检查器执行的公平性规则：
- B0、B1 不得引用 fv-http 的定理或审计条目，所引事实的来源必须属于本组允许的类型。
- 后一组的强度与精确度不得低于前一组，因为它的材料包含前一组的材料。
- 每一行增量必须引用 B1 没有引用过的证据，各行的证据集合互不相同。
- 允许判定为无增量。

**成功标准**不是「B2 优于 B1」，而是每一行的判定都能追溯到证据，包括判定为无增量的那一行。

## 2. 三组回答（EV42–EV44）

完整回答在 `comparison.json` 的 `answers` 中，这里只列要点。

- **Q01 边界一致性。**
  - B0：RFC 给出接收方可以选择的读法；lean-http1 证明了同一个检查器下两种读法一致。
  - B1：两个实现在有限输入上各自的选择。
  - B2：任意两个 RFC 选项组合只要都接受，边界就相同。这是条件定理，需要模型覆盖。
- **Q02 完整性组成。**
  - B0 与 B1：原则分别陈述。
  - B2：完整性 = 边界 ∧ 逐对策略，且等价于单射授权。
- **Q03 修复充分性。**
  - B0：厂商声明修复，后来又更正为不完整。
  - B1：修复规则的有限测试。
  - B2：Pingora 规则在模型中条件充分，必要条件不可去掉；llhttp 单项修复的充分性为 UNKNOWN。
- **Q04 nginx 解析正确性。**
  - B0：不能回答。
  - B1：源码中的拒绝路径与有限测试。
  - B2：六个函数有函数级 VST 证明（部分正确性，被调合同为假设）。
- **Q05 端到端实现安全。**
  - B0：不能回答。
  - B1：nginx 自身的流水线测试。
  - B2：模型层条件定理，以及未解除的义务。
- **Q06 部署安全。** 三组都不能回答。
- **Q07 持久连接复用。**
  - B0：前缀码与强前缀性质分别陈述。
  - B1：有限的流水线测试。
  - B2：可以持久读取，当且仅当写出语言是非空、一致的前缀码。
- **Q08 解析差异的可观察性。**
  - B0 与 B1：并非都能从输出看出。
  - B2：边界违反恰好分为三种读法，只有一种在输出中隐藏。

## 3. 增量知识矩阵（EV45–EV50）

下面的汇总块由检查器从数据生成。表中的「强度，精确度」是该组回答的支持强度与精确度总分（四项各 0–2，满分 8）。

<!-- ev5-summary:begin -->
由 `scripts/check-ev.py --write-summary` 生成，CI 检查一致。

**增量知识矩阵**（EV50）。强度：陈述 < 测试 < 条件证明 < 证明；精确度为量词、范围、前提、结论四项之和（0–8）。

| 问题 | 研究问题 | B0 文献组 | B1 工程组 | B2 形式化组 | 增量类型 | B2 独有证据 |
| --- | --- | --- | --- | --- | --- | --- |
| Q01 | RFC 接收方边界一致性 | 陈述，2 | 测试，3 | 条件证明，8 | 候选理论贡献 | `Ambiguity.req_unique`、`Stream.stream_comparable`、CT-12.2 |
| Q02 | 请求完整性的组成 | 陈述，2 | 陈述，2 | 条件证明，8 | 解释性贡献 | `IPBridge.csi_decompose`、`IPLinearBridge.ri_linear`、`SDConsolidate.ri_general`、CT-06、CT-07 |
| Q03 | 历史修复充分性 | 陈述，2 | 测试，3 | 条件证明，8 | 条件保证 | `ExpectTiming.expect_timing_safe`、`ExpectTiming.expect_abort_reuse_desyncs`、F-PG-12 |
| Q04 | nginx 实现正确性 | 无，0 | 测试，3 | 条件证明，8 | 条件保证 | `Verif_request_line.body_ngx_http_parse_request_line`、`BridgeReqLine.reqline_bridge`、IA2-L3、IA2-L4 |
| Q05 | 端到端实现安全 | 无，0 | 测试，3 | 条件证明，8 | 否定性贡献 | `ImplSecure.impl_no_smuggle`、IA2-E05、IA2-E08、IA2-L6、NEG-02、NEG-03、NEG-04 |
| Q06 | 实际部署安全 | 无，0 | 无，0 | 无，0 | 无增量 | IA2-L7 |
| Q07 | 持久连接复用的条件 | 陈述，3 | 测试，4 | 条件证明，8 | 解释性贡献 | `ILCode.rel_char`、`ILCode.ud_not_prefix_free`、`ILResource.frame_not_finite`、CT-09 |
| Q08 | 解析差异的可观察性 | 陈述，2 | 陈述，2 | 条件证明，8 | 解释性贡献 | `DAExternal.bv_iff_readings`、`DAExternal.hidden_only`、CT-03 |

**否定性贡献**（EV48）

| 编号 | 过度主张 | 出处 | 更正 | 证据 |
| --- | --- | --- | --- | --- |
| NEG-01 | fv-http 首次形式化证明 HTTP/1.1 分帧无歧义 | CT-12（EV-III） | lean-http1 更早证明了分帧一致与字节边界；只保留跨 profile 的共同接受一致性与前缀可比性（CT-12.2） | CT-12 |
| NEG-02 | 组合安全定理由 nginx C 函数的 VST 证明推出 | CLM-47（EV-IV） | impl_no_smuggle 的证明项只到达桥接定理与 NginxFV 纯函数；与 VST 证明经共享源文件相连 | RES-49 |
| NEG-03 | VST 合同前置条件与主定理前提在同一实例上联合满足 | CLM-48（EV-IV） | impl_sat 只覆盖桥接层前提；sat-matrix 只覆盖部分全局前置条件 | RES-50 |
| NEG-04 | impl_no_smuggle 整体达到 L4（模型与 C 代码之间有机器证明） | CLM-53（EV-IV） | 调用顺序、分派与 unique 头处理是人工核对，按取最低规则达不到 L4 | RES-55 |
| NEG-05 | 2022-07 的 llhttp 发布修复了 CVE-2022-32213、32215 | Node.js 2022-07 公告 | 2022-09 公告更正为修复不完整；fv-http 解释了差距：单项规则不能使解析器成为 RFC profile | RES-12、RES-13 |
| NEG-06 | CT-12 最接近的先例日期不明，先后无法确定 | ev-v3.md 与 SRC-LIT-LEANHTTP1 | 直接核查提交日期：lean-http1 早于 fv-http | SRC-LIT-LEANHTTP1 |

**成本与局限**（EV49）

| 编号 | 度量 | 值 | 方法 |
| --- | --- | --- | --- |
| COST-01 | theories/ 的 Rocq 源码行数 | 188417 行 | find theories -name '*.v' \| xargs cat \| wc -l |
| COST-02 | theories/ 的定理、引理与推论声明数 | 12273 条 | grep -E '^\s*(Theorem\|Lemma\|Corollary)\s' |
| COST-03 | nginx VST 证明（implementations/nginx/proofs）行数 | 40871 行 | wc -l，排除 _build |
| COST-04 | nginx 桥接层（implementations/nginx/bridge）行数 | 16811 行 | wc -l |
| COST-05 | nginx 纯函数模型（implementations/nginx/model）行数 | 6791 行 | wc -l |
| COST-06 | impl_no_smuggle 的证明项到达的常量数 | 3900 个 | term-deps.json 中各命名空间计数之和（Print All Dependencies，解析模块别名并去重后） |
| COST-07 | 实现保证矩阵中登记的外部假设条数 | 17 条 | implementation-2.json 各层 external_assumptions 之和 |
| COST-08 | 无任何证明的被调合同数 | 41 个 | callee-contracts.tsv 的 where 列为 - |
| COST-09 | CI 任务 nginx-vst 的墙钟时间 | 127 分钟 | main 上 run 50590496586 的 job 起止时间（06:36:29 至 08:43:28 UTC） |
| COST-10 | 维护成本（随 nginx 版本更新所需的证明改动） | UNKNOWN（本仓库只有一个 nginx 版本的证明，历史从 2026-12-19 开始，没有跨版本维护的观测） | 需要跨版本的改动记录 |
| COST-11 | 人力投入 | UNKNOWN（没有工时记录；提交历史不能反映人力） | 需要工时记录 |

**EV-F07：`implementation-2.json` 的 R3 分维证据**（取代 `implementation.json`）：R3 = `UNKNOWN`

| 维度 | 状态 | 证据（类型：对象） |
| --- | --- | --- |
| R3a | `CONDITIONAL` | `ImplSecure.impl_no_smuggle`（model_theorem：nginx 实现状态机（ImplConn，由 C 模型组合）上的组合不走私）；`ImplConn.creach_jreach`（model_theorem：实现可达状态到模型可达状态） |
| R3b | `UNKNOWN` | `Verif_request_line.body_ngx_http_parse_request_line`（source_proof：ngx_http_parse_request_line 的 Clight 函数体）；`BridgeReqLine.reqline_bridge`（bridge_theorem：请求行 Spec 纯函数与 fv-http 的 nginx 模型） |
| R3c | `CONDITIONAL` | `tools/nginx-src.sha256`（version_record：nginx 1.31.10 的三个源文件）；`flake.nix .#nginx`（build_record：Rocq 9.1.1、VST 2.17、CompCert 3.18（arm64-macosx 配置））；`docs/impl-refinement.md T9`（config_record：声明的反向代理配置） |
| R3d | `UNKNOWN` | `implementations/nginx/callee-contracts.tsv`（contract_proof：本仓库已证的 8 个被调合同） |

**EV-F08：依赖边的核对方式**

| 边 | 从 | 到 | 种类 | 核对 |
| --- | --- | --- | --- | --- |
| IA2-E01 | ImplSecure.impl_no_smuggle | ImplSecure.impl_chain_secure | `kernel` | term-deps：`ImplSecure.impl_no_smuggle` 到达 impl_chain_secure |
| IA2-E02 | ImplSecure.impl_chain_secure | ImplConn.creach_jreach、ChainSecure.h1_chain_secure | `kernel` | term-deps：`ImplSecure.impl_chain_secure` 到达 creach_jreach、h1_chain_secure |
| IA2-E03 | ImplSecure.impl_no_smuggle（经 ImplConn、ImplDecide.c_req） | 七条桥接定理 | `kernel` | term-deps：`ImplSecure.impl_no_smuggle` 到达 reqline_bridge、headers_bridge、chunked_bridge、prh_bridge、validate_host_bridge、create_request_bridge、conn_bridge |
| IA2-E04a | BridgeReqLine.reqline_bridge | model/ 的 NginxFV.SpecRequestLine | `kernel` | term-deps：`BridgeReqLine.reqline_bridge` 到达 SpecRequestLine |
| IA2-E04b | BridgeHeaders.headers_bridge | model/ 的 NginxFV.SpecHash、NginxFV.SpecHeader | `kernel` | term-deps：`BridgeHeaders.headers_bridge` 到达 SpecHash、SpecHeader |
| IA2-E04c | BridgeChunked.chunked_bridge | model/ 的 NginxFV.SpecChunked | `kernel` | term-deps：`BridgeChunked.chunked_bridge` 到达 SpecChunked |
| IA2-E04d | BridgePrh.prh_bridge | model/ 的 NginxFV.SpecPrhHeader、NginxFV.SpecRequestLine | `kernel` | term-deps：`BridgePrh.prh_bridge` 到达 SpecPrhHeader、SpecRequestLine |
| IA2-E04e | BridgeHost.validate_host_bridge | model/ 的 NginxFV.SpecHost | `kernel` | term-deps：`BridgeHost.validate_host_bridge` 到达 SpecHost |
| IA2-E04f | BridgeProxyRequest.create_request_bridge | model/ 的 NginxFV.SpecProxyRequest | `kernel` | term-deps：`BridgeProxyRequest.create_request_bridge` 到达 SpecProxyRequest |
| IA2-E04g | BridgeConn.conn_bridge | model/ 的 NginxFV.SpecConnType | `kernel` | term-deps：`BridgeConn.conn_bridge` 到达 SpecConnType |
| IA2-E05 | model/ 的 Spec* 纯函数（Rocq 9.3 编译） | VST 函数体证明（Rocq 9.1.1 编译同一份源文件） | `shared_source` | — |
| IA2-E06 | VST 函数体证明 | Clight（clightgen 从 clight/<单元>/ 的 C 生成） | `kernel` | vst-build |
| IA2-E07 | clight/<单元>/ 的 C | nginx 1.31.10 原始源码 | `manual` | — |
| IA2-E08 | ImplDecide.c_req 的调用顺序 | nginx 的调用方控制流 | `manual` | — |
| IA2-E09 | VST 单元之间 | 调用边的合同 | `premise` | — |
| IA2-E10 | impl_no_smuggle 的前提 | VST 合同的前置条件 | `premise` | — |

**证明项依赖**（`scripts/ev-term-deps.py`，CI 运行 50624507050，提交 793b237）

| 根定理 | 到达的桥接定理 | 到达的 NginxFV 模块 | 到达 VST/Clight |
| --- | --- | --- | --- |
| `ImplSecure.impl_no_smuggle` | 7：chunked_bridge、conn_bridge、headers_bridge、validate_host_bridge、prh_bridge、create_request_bridge、reqline_bridge | SpecChunked、SpecConnType、SpecHash、SpecHeader、SpecHost、SpecPrhHeader、SpecProxyRequest、SpecRequestLine | 否 |
| `ImplSecure.impl_chain_secure` | 7：chunked_bridge、conn_bridge、headers_bridge、validate_host_bridge、prh_bridge、create_request_bridge、reqline_bridge | SpecChunked、SpecConnType、SpecHash、SpecHeader、SpecHost、SpecPrhHeader、SpecProxyRequest、SpecRequestLine | 否 |
| `ImplSecure.impl_sat` | 7：chunked_bridge、conn_bridge、headers_bridge、validate_host_bridge、prh_bridge、create_request_bridge、reqline_bridge | SpecChunked、SpecConnType、SpecHash、SpecHeader、SpecHost、SpecPrhHeader、SpecProxyRequest、SpecRequestLine | 否 |
| `BridgeReqLine.reqline_bridge` | 1：reqline_bridge | SpecRequestLine | 否 |
| `BridgeHeaders.headers_bridge` | 1：headers_bridge | SpecHash、SpecHeader | 否 |
| `BridgeChunked.chunked_bridge` | 1：chunked_bridge | SpecChunked | 否 |
| `BridgePrh.prh_bridge` | 1：prh_bridge | SpecPrhHeader、SpecRequestLine | 否 |
| `BridgeHost.validate_host_bridge` | 1：validate_host_bridge | SpecHost | 否 |
| `BridgeProxyRequest.create_request_bridge` | 1：create_request_bridge | SpecProxyRequest | 否 |
| `BridgeConn.conn_bridge` | 1：conn_bridge | SpecConnType | 否 |

**评价轮次 `EV-V-r5`**

| 结果 | 主张 | 取代 | 符合程度 | 等级 | 创新 |
| --- | --- | --- | --- | --- | --- |
| RES-56 | CLM-54 | — | `SUPPORTED` | C | `UNASSESSED` |
| RES-57 | CLM-55 | — | `SUPPORTED` | C | `UNASSESSED` |
| RES-58 | CLM-56 | — | `SUPPORTED` | C | `UNASSESSED` |
| RES-59 | CLM-57 | — | `SUPPORTED` | C | `UNASSESSED` |
| RES-60 | CLM-58 | — | `REFUTED` | C | `UNASSESSED` |
| RES-61 | CLM-59 | — | `REFUTED` | C | `UNASSESSED` |
| RES-62 | CLM-60 | — | `SUPPORTED` | C | `UNASSESSED` |
| RES-63 | CLM-61 | — | `SUPPORTED` | C | `UNASSESSED` |
| RES-64 | CLM-62 | — | `SUPPORTED` | C | `UNASSESSED` |
| RES-65 | CLM-63 | — | `UNKNOWN` | I | `UNASSESSED` |
| RES-66 | CLM-64 | — | `SUPPORTED` | C | `UNASSESSED` |
| RES-67 | CLM-65 | — | `SUPPORTED` | C | `UNASSESSED` |
<!-- ev5-summary:end -->

按研究负责人要求的格式整理如下：

| 研究问题 | 传统材料可支持 | fv-http 额外提供 | 增量类型 |
| --- | --- | --- | --- |
| RFC 接收方边界一致性 | 规范描述；两个实现的有限测试 | 跨 profile 条件定理（`req_unique`、`stream_comparable`） | 候选理论贡献（CT-12.2，N3） |
| 请求完整性的组成 | 自然语言原则 | 数学分解与等价关系（`csi_decompose`、`ri_linear`） | 解释性贡献 |
| 历史修复充分性 | 厂商声明与修复规则的测试 | 部分条件充分性证明，并写出不可去掉的条件 | 条件保证 |
| nginx 实现正确性 | 源码与工程测试 | 函数级证明与模型组合定理 | 条件保证 |
| 端到端实现安全 | 有限依据 | 明确列出未解除的证明义务 | 否定性贡献 |
| 实际部署安全 | 证据不足 | 证据仍然不足 | 无增量 |
| 持久连接复用的条件 | 前缀码、强前缀性质分别陈述；流水线测试 | 充要条件（非空一致前缀码），唯一可译码不够 | 解释性贡献 |
| 解析差异的可观察性 | 「并非都能从输出看出」 | 三种读法的精确划分，只有一种隐藏 | 解释性贡献 |

几点读法：

- **精确性（EV45）。** 在有增量的七个问题上，B2 的精确度都是 8。B1 在 Q01、Q03、Q04、Q05 是 3，Q07 是 4，Q02、Q08 是 2。差距主要在「前提」一项：B0、B1 的材料几乎都不写前提。
- **解释性（EV46）。** 三个解释性增量都对应 EV-III 中 N2 的贡献（CT-03、CT-06/07、CT-09）。它们能复用：同一个分解可以用来检查任意一项新提出的防御原则是否只覆盖了边界部分。
- **保证（EV47）。** 有两处保证变强，都是条件保证：Q03 只到规约层（修复版本没有模型），Q04 只到函数层（被调合同与调用方未闭合）。没有一处达到无条件保证。
- **否定性（EV48）。** 见汇总块中的否定性贡献表。NEG-05 由厂商自己的更正得到，B0 就能知道；fv-http 在这一条上只提供解释，不计为它的否定性贡献。
- **成本（EV49）。** theories/ 约 18.8 万行 Rocq，其中有 1.2 万条定理与引理；nginx 的 VST 证明 4.1 万行，桥接层 1.7 万行；`nginx-vst` 一次 CI 约 2 小时。跨版本的维护成本与人力投入都是 UNKNOWN，因为没有观测数据。

## 4. EV-F07：实现证据一致性

审阅者构造的登记是：模型满足为 Supported，源码精化为 OpenS，R3a–R3d 全部为 ESTABLISHED，四项都引用同一条模型定理，R3 为 ESTABLISHED。旧规则接受了它，因为每个维度的评级都可以自行声明。

协议 v5 §6 的新规则：

1. 每项证据写成 `{ref, type, object}`，类型必须属于该维度（R3a 是模型定理，R3b 是源码证明、桥接或精化定理，R3c 是版本、构建、配置记录，R3d 是合同或环境证明）。
2. 同一个 `ref` 只能服务一个维度。
3. 维度评级与证据状态不得高于底层的 `impl_evidence`；对实现记录，不得高于承载该维度的各层评级；主路径上有非 kernel 边时 R3b 不能 ESTABLISHED；仍有无证明合同时 R3d 不能 ESTABLISHED。
4. R3c、R3d 要成为 ESTABLISHED，必须各类证据齐全。

变异测试覆盖了：审阅者的原始测试，以及没有类型、共用引用、类型错误、高于源码证据、证据状态过高、R3c 证据不全、缺合同证据这几种单项情形。

**协议提交之后检查器的两处改动**（都在登记结果之前）：
- 第一处：没有任何层承载的维度（R3c）原先被默认压为 UNKNOWN。现在改为只受类型完整性约束。同时，主路径上有非 kernel 边时，R3b 仍不得高于 CONDITIONAL。
- 第二处：汇总表中的竖线改为转义。

两处都不放宽 §6 列出的规则。

这些规则也查出了 EV-IV 自己的问题：`implementation.json` 的 R3c 以 `impl_no_smuggle` 为证据，而它同时是 R3a 的证据。`implementation.json` 已冻结，保持不变；`implementation-2.json` 取代它，R3c 改用版本、构建、配置三类记录（仍为 CONDITIONAL）。R3 仍为 UNKNOWN。

## 5. EV-F08：证明项级依赖

`scripts/ev-term-deps.py` 对 `impl_no_smuggle`、`impl_chain_secure`、`impl_sat` 与七条桥接定理运行 `Print All Dependencies`。结果登记在 `term-deps.json`，此后每次 CI 由 audit 任务核对。汇总块的最后两张表给出逐条结果。

结论：

- 三个根定理的证明项都到达全部七条桥接定理。IA-E03 因此在 `implementation-2.json` 中改记为 `kernel`，依据是证明项，不是源码扫描。
- 三个根定理都没有到达任何调用方组合定理（`line_caller`、`header_caller`、`callers_c_req`、`unified_c_req` 等），与 EV-IV 的源码扫描一致。调用顺序（T3）仍是人工核对。
- 三个根定理都没有到达 VST 或 Clight 常量。这是结构性的：VST 证明由 Rocq 9.1.1 编译，不在桥接层（Rocq 9.3）的加载路径上。所以「没有到达」本身不是发现。发现在于连接方式：VST 与主定理之间只有 IA-E05（共享源文件）这一条连接。
- 每条桥接定理到达的 NginxFV 模块分别登记（IA2-E04a 到 IA2-E04g），也就是它与 VST 证明所关于的哪个纯函数相连。

**工具本身的两处修正。** 第一次 CI 运行显示 chunked、Host、Connection 三条桥接没有到达 NginxFV 常量。查明原因：Rocq 在打印通过模块别名到达的常量时，用的是别名路径。例如 `Module C := NginxFV.SpecChunked.` 之后，`NginxFV.SpecChunked.chunked` 打印为 `FvNgxBridge.BridgeChunked.C.chunked`，而 `Locate` 给出的是真实名称。脚本改为先把桥接文件中声明的别名解析回原模块，再分类；诊断字段记录了有多少条目经别名打印。这一现象不影响 `impl-deps-term.py` 按短名匹配引理的结论，但任何按命名空间前缀判断依赖的工具都需要注意。

## 6. 对外介绍的同步

根据 EV-IV 的结论与审阅意见，README 与 docs/limitations.md 现在明确区分三项主张：

| 主张 | 当前评价 |
| --- | --- |
| nginx 的部分 C 函数具有 VST 正确性证明 | 有条件支持 |
| nginx 实现模型具有组合安全证明 | 有条件支持 |
| 已从真实 nginx C 程序完整推出组合安全性 | 尚未建立 |

## 7. 独立性与限制

| 轮次 | 材料独立 | 样本未用于定义设计 | 标注者独立 | 评价者独立 | 协议先于结果 |
| --- | --- | --- | --- | --- | --- |
| EV-V-r5 | partial | no | no | no | git_history_self_controlled |

- 三组由同一代理依次作答。B2 的作答者知道 B0、B1 的回答，B0、B1 的作答者也知道 fv-http 的存在，所以「B0、B1 能支持什么」可能被低估或高估。
- 问题由研究负责人与 EV 选定，不是抽样；增量分布不能外推到其他问题。
- B1 只取了三个上游仓库。更多工程材料（例如其他实现的测试、设计文档）可能缩小部分增量。
- 强度与精确度的评分由同一代理给出，没有第二位标注者。
- 本报告不构成独立专家验证。「fv-http 当前最有价值的贡献是什么」（CLM-63）记为 UNKNOWN：EV 的判断是否定性贡献与解释性统一，但价值排序需要外部专家。

更多限制见 [ev-limitations.md](ev-limitations.md)。

**EV-VI 的后续更正。** 本报告的以下结论已由 EV-VI 修正（[ev-v6.md](ev-v6.md)），`comparison.json` 保持冻结，由 `comparison-2.json` 取代：

- Q07 的 B2 回答把 `NonEmpty`（每个码字编码非空）读成写出语言非空（EV-F10）。
- Q02 的 B2 回答缺少 `ri_linear` 的两个列表长度前提（EV-F10）。
- Q08 的「只有一种在输出中隐藏」没有形式依据，增量改为 UNKNOWN（EV-F09）。
- 精确度评分奖励表达形式，强度与精确度的单调要求不成立（EV-F11）。改为分维评分后，v5 的 B2 回答在 Q01、Q02、Q07、Q08 下调。
- 「七个问题有增量」不再成立。修正后的分布是：候选理论 1、解释 2、条件保证 2、否定 1、无增量 1、无法判定 1。
