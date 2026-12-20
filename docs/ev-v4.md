# EV-IV：实现保证（Implementation Assurance）

本报告是独立评价分支 EV 的第四阶段（EV31–EV40），同时完成 EV-F05、EV-F06。协议见 [ev-protocol-v4.md](ev-protocol-v4.md)。协议在任何 EV-IV 结果之前单独提交（91e2261），并在写结果之前推送到远端分支。证据文件是 `evidence/ev/implementation.json` 与 `facts-4.json`，由 `make check-ev` 检查。本轮没有新增 Rocq 定理，也没有在本地重新构建 VST 证明：代码层的机器检查证据取自 CI。

核心问题：**对一个具有明确版本、配置和源码范围的真实 HTTP 软件，fv-http 究竟能够提供哪些机器可检查的安全保证？**

评价对象：nginx 1.31.10（标签 `release-1.31.10`），配置为 [impl-refinement.md](impl-refinement.md) 的 T9，源码范围为 `implementations/nginx/units.tsv` 登记的单元。评价时的 fv-http 提交是 main e27886f。

简短回答：

- **最终组合定理依赖 nginx 函数的纯函数模型，但不在内核层面依赖 VST 证明。** `ImplSecure.impl_no_smuggle` 经过七条桥接定理，到达 `model/` 中的 Spec 纯函数（CLM-46，SUPPORTED）。VST 证明说的是 C 函数体计算同一份 Spec 源文件。两边由两个 Rocq 版本分别编译这份源文件，靠 `units.tsv` 中登记的哈希相连。主定理的证明项不引用任何 VST 定理（CLM-47，REFUTED）。
- **两组前提没有在同一个陈述里连接。** 主定理的前提（CReach、AllFwdable、HostCfg 等）与 VST 合同的前置条件（内存布局、被调合同）分属两层。`impl_sat` 证明主定理的前提不是空真的（CLM-49，SUPPORTED），但这次运行不涉及 VST 前置条件。#358 的 `sat-matrix.tsv` 只覆盖部分全局前置条件（CLM-48，REFUTED）。
- **R3 = UNKNOWN。** 按 EV-F06 的四维拆分：R3a（模型满足规约）CONDITIONAL，R3b（源码精化到模型）UNKNOWN，R3c（版本、构建与配置对应）CONDITIONAL，R3d（外部合同与环境）UNKNOWN。版本保证与部署保证因此都不能高于 UNKNOWN（CLM-50，UNKNOWN）。
- **调用关系与部署是最弱的两层。** 67 个被调理想合同中，41 个没有任何证明。调用方循环与缓冲区搬移是人工核对。部署层没有证据（NONE）。
- **HAProxy 与 curl** 有函数级 VST 证明，但没有接到组合安全定理（CLM-52，SUPPORTED）。

> **后续（EV-V）。** 第 3 节说 IA-E03 是源码扫描；EV-F08 已用证明项确认它，`implementation-2.json` 把它改记为 kernel。EV-F07 还查出本报告的 R3c 以 R3a 的模型定理为证据，`implementation-2.json` 已改正。见 [ev-v5.md](ev-v5.md) 第 4、5 节。

## 1. 冻结的评价协议（EV31）

[ev-protocol-v4.md](ev-protocol-v4.md) §2 在结果之前固定了以下内容：

| 项目 | 冻结值 |
| --- | --- |
| 版本 | nginx 1.31.10，`tools/nginx-src.sha256` 核对三个源文件 |
| 配置 | T9：默认 proxy_pass（无 URI、无变量）、proxy_request_buffering on、proxy_http_version 1.1、underscores_in_headers off、ignore_invalid_headers on、不允许 CONNECT、默认虚拟主机 |
| 源码范围 | `units.tsv` 登记的单元；其中六个 C 函数与 process_connection 接入组合定理 |
| 目标性质 | `ImplSecure.impl_no_smuggle`、`ImplScope.impl_chain_secure_scoped`、`ImplRaw.impl_raw_secure` |
| 工具链 | 代码层 Rocq 9.1.1、VST 2.17、CompCert 3.18（arm64-macosx；create_request 单元为 x86_64-linux）；桥接与主定理 Rocq 9.3 |
| 可信基 | Rocq 内核、VST 程序逻辑、CompCert Clight 语义与 clightgen、被调合同、手写副本与原函数的一致性、环境模型 T10 |
| CI 证据规则 | 代码层以 CI 任务 `nginx-vst` 的成功记录为准；当前提交没有成功记录时，机器检查记为 Supported 而不是 Established |

## 2. 实现证明盘点（EV32）

| 软件 | 覆盖 | 接到组合安全 |
| --- | --- | --- |
| nginx 1.31.10 | 14 个 VST 单元；桥接；调用方建模；连接状态机精化；组合定理 | 是（唯一） |
| HAProxy v3.5.0 | chunk-size 行、chunk 扩展、hex2i、字符类表、Content-Length（7 条定理，部分正确性） | 否，只接到 chunk 行规范关系 |
| curl 8.24.0 | 数字解析、chunk 与 Content-Length 相关函数 | 否 |

## 3. 纵向链条（EV33、EV34）

从主定理向下追溯，每条边都标出它由什么保证（协议 v4 §3 的边类型）：

| 边 | 从 | 到 | 类型 |
| --- | --- | --- | --- |
| IA-E01 | `impl_no_smuggle` | `impl_chain_secure` | kernel |
| IA-E02 | `impl_chain_secure` | `creach_jreach`、`h1_chain_secure` | kernel |
| IA-E03 | ImplConn（`c_req`、`cwrite_k`） | 七条桥接定理 | source_scan |
| IA-E04 | 桥接定理 | `model/` 的 Spec 纯函数 | kernel |
| IA-E05 | Spec 纯函数（Rocq 9.3） | VST 函数体证明（Rocq 9.1.1） | **shared_source** |
| IA-E06 | VST 函数体证明 | Clight | kernel |
| IA-E07 | Clight 的 C 输入 | nginx 1.31.10 原始源码 | **manual** |
| IA-E08 | `c_req` 的调用顺序 | nginx 调用方控制流 | **manual** |

几点说明：

- **IA-E03 是源码扫描，不是证明项检查。** CI 中的 `impl-deps-term.py` 对 13 条根定理做证明项级核对，`impl_no_smuggle` 不在其中。本轮以 `impl_no_smuggle` 为根运行 `impl-deps.py` 源码扫描，看到七条桥接定理都被经过。
- **IA-E05 是本轮的关键发现。** 两个工具链分别编译同一份 `model/` 源文件。这种连接依赖于文件哈希一致与两个 Rocq 版本对同一源文件给出相同含义，不是一个内核检查的蕴含。
- **IA-E07：源码对应分两种。** validate_host 与 parse_chunked 由 `extract.sh` 逐字切出并核对源码哈希。其余单元是手写的结构调整副本，文件头列出差别，靠 `difftest/` 的差分测试支撑，这些测试不进 CI。
- **IA-E08：调用方组合定理不在主定理的依赖上。** `CallerCompose` 中的 `line_caller`、`unified_c_req` 等定理存在，但源码扫描显示主定理没有用到它们。调用顺序（T3）与分派、unique 头处理（T5）仍是人工核对。

## 4. 被调合同（EV35）

`callee-contracts.tsv` 登记了 VST 单元假设的 67 个被调理想合同：8 个在本仓库已证，18 个只在 fv-nginx 已证而未移植，41 个没有任何证明。`contract-links.tsv` 的 8 条调用边中，CL03、CL04、CL05、CL06、CL07a 是 L2 机器链接，CL07b、CL08a、CL08b 只有合同假设（A），没有 L3 程序级链接。另有 `Verif_hash_find.base_aligned8` 是一个 Parameter。检查器从 tsv 文件重新计数，与 `implementation.json` 不一致时拒绝。

## 5. 联合可满足性与组合（EV36、EV37）

- **IA-S01（`impl_sat`）：** 主定理的全部前提在一次具体运行上联合满足，并有转发与后端读出。它不涉及 VST 前置条件，实例用的是 early = never 与 strict profile。
- **IA-S02（#358 `sat-matrix.tsv`）：** 调用边 CL03、CL04、CL06、CL07a 的全局部分前置条件有机器见证；通过指针传入的请求结构、缓冲区、模块配置与函数指针列为未覆盖。

组合上的错配：

| 组合 | 共享 | 错配 |
| --- | --- | --- |
| VST 层 → 桥接层 | 同一份 Spec 源文件 | Rocq 版本不同；VST 前置条件不进入桥接定理；字节表示经 `zs` 转换 |
| 桥接层 → 连接状态机 | `c_req` 由 C 模型组合 | `c_req` 每次从头判定，nginx 跨 recv 续读；续读等价已证（ParseResume、HeaderReads），但不在主定理依赖上 |
| 连接状态机 → 组合安全 | `creach_jreach` | 无（内核检查） |

## 6. 实现保证矩阵与 R3 分级（EV38、EV40）

下面的汇总块由检查器从 `implementation.json` 生成。最终评级只能取 ESTABLISHED、CONDITIONAL、UNKNOWN、NONE。组合层（组合安全）在主路径上有非 kernel 边时，检查器不允许它为 ESTABLISHED。

<!-- ev4-summary:begin -->
由 `scripts/check-ev.py --write-summary` 生成，CI 检查一致。

评价对象：nginx 1.31.10（GitHub 标签 release-1.31.10；tools/nginx-src.sha256 核对 3 个源文件）；评价提交 `e27886f`；代码层证明的 CI 记录：CI 任务 nginx-vst 最后一次成功在 main 0a91624（2026-12-20，run 50602386867）；之后 #358（9b0499f）改动了 nginx 代码层证明，其后 main 上的 nginx-vst 被取消或尚未完成

**实现保证矩阵**（EV40）

| 层 | 证明层次 | 现有成果 | 机器检查 | 外部假设 | 评级 | R3 维度 |
| --- | --- | --- | --- | --- | --- | --- |
| IA-L1 | RFC 规约 | `Ambiguity.req_unique` | Established：dune build（CI build 任务） | 规范解释：RFC 主规约的充分性 PF 303、304 为 Supported；模型覆盖前提 O9 | `CONDITIONAL` | R2 |
| IA-L2 | Profile 与 nginx 函数模型 | `BridgeReqLine.reqline_bridge` | Established：dune build；桥接定理无公理（check-assumptions.sh） | fv-http 的 nginx 模型与 model/ 的 Spec 函数一致只对六个函数与 Connection 处理证明；其余处理函数（分派、unique 头）人工核对（T5） | `CONDITIONAL` | R3a |
| IA-L3 | 函数实现（VST） | `Verif_request_line.body_ngx_http_parse_request_line` | Supported：CI 任务 nginx-vst 最后一次成功在 main 0a91624（2026-12-20，run 50602386867）；之后 #358（9b0499f）改动了 nginx 代码层证明，其后 main 上的 nginx-vst 被取消或尚未完成 | 67 个被调理想合同作为假设（41 个没有任何证明）；Verif_hash_find.base_aligned8（Parameter）；CompCert Clight 语义与 clightgen；手写结构调整副本与原函数一致（difftest 差分测试，不进 CI）；部分正确性，不含终止 | `CONDITIONAL` | R3b |
| IA-L4 | 调用关系（CL/UL） | contract-links.tsv 的 8 条调用边 | Supported：CL03、CL04、CL05、CL06、CL07a 为 L2 机器链接；CL07b、CL08a、CL08b 为 A（被调合同假设）；没有 L3 程序级链接 | 调用方循环（ngx_http_read_request_header、process_request_headers、请求体过滤器）、缓冲区搬移人工核对（T3、T7）；统一 shim 与真实 nginx 结构体布局的对应（UL04） | `UNKNOWN` | R3b |
| IA-L5 | 状态机精化（Impl 系列） | `ImplConn.creach_jreach` | Established：dune build；impl-deps-term.py 在 CI 中核对根定理的证明项依赖 | 环境模型 T10：一客户端一上游、存储转发、socket 为字节流；T11 实现上限只会更早拒绝（ImplLimits 已证）；T12 后端是 RFC 读者 | `CONDITIONAL` | R3a |
| IA-L6 | 组合安全 | `ImplSecure.impl_no_smuggle`、`ImplScope.impl_chain_secure_scoped`、`ImplRaw.impl_raw_secure` | Established：dune build；check-assumptions.sh 无公理；impl-deps.py 源码扫描显示 impl_no_smuggle 经过七条桥接定理 | AllFwdable 或 TargetFieldsOk、origin-form、RawScope（不能由 nginx 判定推出）；HostCfg（部署）；concat (part b) = b；IA-L2 至 IA-L5 的全部假设 | `CONDITIONAL` | R3a |
| IA-L7 | 完整部署 | — | NA：没有部署证据 | — | `NONE` | R4 |

**依赖链**（EV33；`on_main_path` 的边决定组合层能否 ESTABLISHED）

| 边 | 从 | 到 | 种类 | 主路径 |
| --- | --- | --- | --- | --- |
| IA-E01 | ImplSecure.impl_no_smuggle | ImplSecure.impl_chain_secure | `kernel` | 是 |
| IA-E02 | ImplSecure.impl_chain_secure | ImplConn.creach_jreach、ChainSecure.h1_chain_secure | `kernel` | 是 |
| IA-E03 | ImplConn（ImplDecide.c_req、cwrite_k） | 七条桥接定理（reqline、headers、chunked、prh、validate_host、create_request、conn） | `source_scan` | 是 |
| IA-E04 | 桥接定理（Rocq 9.3） | model/ 的 Spec* 纯函数 | `kernel` | 是 |
| IA-E05 | model/ 的 Spec* 纯函数（Rocq 9.3 编译） | VST 函数体证明（Rocq 9.1.1 编译同一份源文件） | `shared_source` | 是 |
| IA-E06 | VST 函数体证明 | Clight（clightgen 从 clight/<单元>/ 的 C 生成） | `kernel` | 是 |
| IA-E07 | clight/<单元>/ 的 C | nginx 1.31.10 原始源码 | `manual` | 是 |
| IA-E08 | ImplDecide.c_req 的调用顺序 | nginx 的调用方控制流 | `manual` | 是 |
| IA-E09 | VST 单元之间 | 调用边的合同 | `premise` | 否 |
| IA-E10 | impl_no_smuggle 的前提 | VST 合同的前置条件 | `premise` | 否 |

**被调合同**（EV35，由 `callee-contracts.tsv` 核对）：共 67 个理想合同；在本仓库已证 8，在 fv-nginx 已证但未移植 18，没有证明 41。调用边：A 3 条（CL07b、CL08a、CL08b）；L2 5 条（CL03、CL04、CL05、CL06、CL07a）。

**R3 分维评级**（EV38，EV-F06；R3 = min）：R3 = `UNKNOWN`

| 维度 | 状态 | 证据状态 | 未解除的假设 |
| --- | --- | --- | --- |
| R3a | `CONDITIONAL` | Established | AllFwdable 或作用域前提（TargetFieldsOk、origin-form、RawScope）；HostCfg；后端为 RFC 读者；环境模型 T10 |
| R3b | `UNKNOWN` | Supported | 调用方循环与缓冲区搬移人工核对（T3、T7）；分派与 unique 头处理人工核对（T5）；VST 与主定理经共享源文件连接，不是同一证明项；手写副本与原函数的一致只有差分测试；当前 main 的 nginx-vst 尚无成功记录 |
| R3c | `CONDITIONAL` | Supported | 源码版本 1.31.10 由三个源文件的哈希核对，其余单元的 C 是手写副本；CompCert 配置为 arm64-macosx（create_request 单元为 x86_64-linux），与 x86_64 Linux 部署的 ABI 对应未论证；配置 T9 是定理外的部署前提 |
| R3d | `UNKNOWN` | OpenS | 41 个被调理想合同没有任何证明，18 个只在 fv-nginx 证明且未移植；Verif_hash_find.base_aligned8；CL07b、CL08a、CL08b 只有合同假设，没有 L3 程序级链接；环境与事件循环（T10） |

**评价轮次 `EV-IV-r4`**

| 结果 | 主张 | 取代 | 符合程度 | 等级 | 创新 |
| --- | --- | --- | --- | --- | --- |
| RES-47 | CLM-45 | CLM-41 | `SUPPORTED` | C | `THEORETICAL` |
| RES-48 | CLM-46 | — | `SUPPORTED` | C | `UNASSESSED` |
| RES-49 | CLM-47 | — | `REFUTED` | C | `UNASSESSED` |
| RES-50 | CLM-48 | — | `REFUTED` | C | `UNASSESSED` |
| RES-51 | CLM-49 | — | `SUPPORTED` | C | `UNASSESSED` |
| RES-52 | CLM-50 | — | `UNKNOWN` | U | `UNASSESSED` |
| RES-53 | CLM-51 | — | `SUPPORTED` | C | `UNASSESSED` |
| RES-54 | CLM-52 | — | `SUPPORTED` | C | `UNASSESSED` |
| RES-55 | CLM-53 | — | `REFUTED` | C | `UNASSESSED` |
<!-- ev4-summary:end -->

**R3 的读法（EV-F06）。** R3 = min(R3a, R3b, R3c, R3d)。一个子项要成为 ESTABLISHED，需要证据状态为 Established 且没有开放假设；CONDITIONAL 必须列出开放假设。用户给出的变异（同版本、模型满足 Supported、源码精化 OpenS、R3 ESTABLISHED）现在被拒绝，变异测试 `m_r3_established_loose` 覆盖了这一情形。

## 7. 工程增量（EV39）

| 对照 | 不用 fv-http | 使用 fv-http | 增量 |
| --- | --- | --- | --- |
| 源码审阅 | 人工判断函数行为是否符合 RFC | 六个函数的 C 计算一个具体纯函数（VST），该函数与 nginx 模型等价（桥接），模型满足组合安全 | 函数级行为由机器检查，人工判断缩小到调用方循环、手写副本与被调合同 |
| 规范声明 | 文档说明应当如何分帧 | 在实现状态机上，后端第 i 个请求对应客户端第 i 次写出，前提逐条写明且有联合满足的实例 | 条件保证，不是部署保证 |
| 已有测试 | 覆盖有限输入 | 对任意字节、任意分片、提前关闭的客户端成立，但需要 RawScope | 全称覆盖输入空间，代价是作用域前提 |

## 8. 未清偿义务与允许的公开主张（EV40）

**未清偿义务：**

1. VST 与主定理之间的内核级连接（目前只有 shared_source）；
2. VST 前置条件与主定理前提在同一实例上的联合满足；
3. 41 个无证明的被调合同，18 个未移植的合同，`base_aligned8`；
4. CL07b、CL08a、CL08b 的 L3 程序级链接；
5. 调用方循环、缓冲区搬移、分派与 unique 头处理（T3、T5、T7）的机器证明；
6. 手写副本与原函数一致的机器检查（目前只有差分测试，不进 CI）；
7. CompCert 配置（arm64-macosx）与 x86_64 Linux 部署 ABI 的对应；
8. `nginx-vst` 在当前 main 上的成功记录（最后一次成功在 0a91624，之后 #358 改动了代码层证明）；
9. 部署层（R4）的任何证据。

**可以公开主张：**

- nginx 1.31.10 的六个请求解析函数有 VST 证明：C 函数体计算 fv-http 中对应的纯函数（部分正确性，被调合同作为假设）（CLM-51）。
- 在声明的模型、配置与前提下，nginx 的实现状态机模型满足组合不走私性质，前提可以联合满足（CLM-46、CLM-49）。
- 函数级证明与组合定理通过同一份模型源文件相连，不是同一个内核检查的证明。

**不能公开主张：**

- 「nginx 1.31.10 被形式化证明不会发生请求走私」（R3 = UNKNOWN，R4 = NONE）；
- 「组合定理由 VST 证明推出」（CLM-47 REFUTED）；
- 「`impl_no_smuggle` 整体达到 L4」（CLM-53 REFUTED：按 README 的取最低规则，T3、T5 的人工核对使它停在更低等级）。

## 9. EV-F05：CT-12 的外部先例

本轮把 lean-http1 从工具摘要升级为直接源码审阅（`SRC-LIT-LEANHTTP1-SRC`，取代 `SRC-LIT-LEANHTTP1`），固定到具体提交：

| 提交 | 日期 | 内容 |
| --- | --- | --- |
| 58a8184 | 2026-09-28 | `no_desync`：`frame m ≠ Framing.reject → readerCL m = readerTE m`（F-LIT-16） |
| 84e4488 | 之后 | 字节边界：`takeExact_append`、`readChunked_writeChunked` |
| 18ab615 | 之后 | `readBlock_serBlock` 与整条消息的边界定理（F-LIT-17） |
| 65968fb | 之后 | `parseField_serField`、`full_message_boundary_length`（F-LIT-18） |
| aaf0960 | 2026-11-20 | 检索时的 HEAD |

这些提交早于 fv-http 中 `req_unique` 的最早记录（仓库历史从 2026-12-19 开始）。

**语义差异的重新评价。** lean-http1 的 `no_desync` 在一个抽象的已解析 `Msg` 上，对同一个 `frame` 检查器比较两种读法。它的边界定理是规范消息上的往返性质（先序列化，再解析），不涉及任意字节输入上两个不同接收方的比较，也不覆盖 obs-fold。CT-12 的差别因此收窄为两点：

- **跨 profile 的共同接受一致性：** RFC 可选行为组合不同的两个接收方，对任意字节输入，只要都接受，就切出相同的边界；
- **跨 profile 的请求流前缀可比性：** 整条请求流上，两边的读出序列在 `req_sim` 下互为前缀。

CT-12.2 取代 CT-12，保留 N3，并写明「本条不主张首次形式化证明 HTTP/1.1 分帧无歧义」。N3 不升级为 N4，因为仍然没有外部审阅（CLM-45，SUPPORTED，THEORETICAL）。[ev-v3.md](ev-v3.md) 中关于 CT-12 的说法以本节为准。

## 10. 独立性与限制

| 轮次 | 材料独立 | 样本未用于定义设计 | 标注者独立 | 评价者独立 | 协议先于结果 |
| --- | --- | --- | --- | --- | --- |
| EV-IV-r4 | partial | no | no | no | git_history_self_controlled |

- 材料一项是 partial：nginx 源码与 lean-http1 是外部材料，但链条、合同与组合的证据都来自 fv-http 自己的文档与登记表。
- 评价对象由研究负责人指定，所有判定由同一代理完成，没有第三方审阅。本报告不构成独立专家验证。
- 本轮没有在本地运行 Rocq 或 VST；代码层的机器检查以 CI 记录为准，当前 main 上 `nginx-vst` 没有成功记录。
- Rocq 检查通过只证明对应的形式化命题，不证明模型与真实 nginx 的对应，也不证明外部文献的解释正确。
- 本轮不做漏洞搜寻、攻击复现或真实部署探测。

更多限制见 [ev-limitations.md](ev-limitations.md)。

**合同统计是评价时的快照。** `implementation.json` 与 `implementation-2.json` 的 `contracts` 记录评价时 `callee-contracts.tsv` 与 `contract-links.tsv` 的状态，按哈希冻结。此后 nginx 证明工作的进展不改写冻结的评价。例如 PR #368 把 CL07b 从 A 推到 L2，但冻结记录中 CL07b 仍是 A。检查器只要求登记文件不弱于冻结快照：不能删去调用边，不能降级，已证合同不能减少，否则冻结的评价就会过强。在评价中计入更强的状态，需要新一轮的实现记录。

**EV-VI 的后续更正。** 上文「两边的读出序列在 `req_sim` 下互为前缀」应为「可比：其中一个是另一个的前缀」。`Stream.stream_comparable` 的 `comparable` 是两个方向的析取，不是合取。更正条目是 CT-12.3、CLM-71 与 `Stream.stream_comparable@2`（[ev-v6.md](ev-v6.md) 第 2 节）。
