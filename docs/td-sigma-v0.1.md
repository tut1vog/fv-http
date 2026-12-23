# TD-Σ v0.1：第一个异构候选理论

本轮是 TD-Σ-II-B，任务编号 TDS31–TDS40。TD-Σ-II-A 评审中批准的 TDS21–TDS30（互补性研究）已由用户撤回，这些编号不再使用。本轮直接构造候选本身：一个有实际成员的异构 Profile 空间、各成员的系统语义与安全谓词，以及已有形式化成果的嵌入。

机器可读的登记在 [`evidence/td-sigma/v01.json`](../evidence/td-sigma/v01.json)，Rocq 构造在 [`theories/TSCand.v`](../theories/TSCand.v)，由 `make check-td-sigma` 检查。

## 三个核心问题

- **TD-Q1：本轮产生或实质改善了哪个具体候选理论？** 产生了 TD-Σ v0.1：12 个成员的 P_Σ、S_Σ、sys_Σ 与 SD_Σ，含成员定理与五项跨成员对应。
- **TD-Q2：本轮对候选的现实解释能力获得了什么新证据？** 没有新增现实证据。首次登记了候选与已有形式化成果、历史类别之间的对应：7 类有部分数学内容，其中 6 类只有安全保证（GUARANTEE_ONLY），1 类有模型中的见证。
- **TD-Q3：距离候选能够接受独立评价还剩哪些具体阻碍？** 给定评价对象时如何确定适用成员、不同成员的回答如何形成输出、解释所需的事实与参数证据、按 JDC 1.2 的提交与适配程序。逐项见 admission_gaps。

交叉评审（2026-12-23）接受候选的数学构造，要求完成下列整改，暂不冻结，也不做独立评价：

| 整改 | 内容 |
|---|---|
| TDS-F11 | 登记每个成员的 Profile 语义层次；声明 P_Σ 是候选输入空间 |
| TDS-F12 | 登记每个成员的原生安全命题与共同评价问题的对应、方向、前提与依据 |
| TDS-F13 | 收紧四处陈述：T1 最小性的条件、TD-α v1.0 的固定语言与入口（tda_v1_safe）、MRFC 的共同接受前提、MBRW 的完整前提。整改时另发现 v0.1 初稿把 MBRW 的 ms 写成浏览器的方法集合，实际是后端偏差的方法集合，已更正 |
| TDS-F14 | 解释能力登记的错配检查：接入的类别有成员，引用的定理属于这些成员或其对应，完整解释有目标与依据，历史证据与候选证据分开 |
| TDS-F15 | 报告开头回答 TD-Q1、TD-Q2、TD-Q3；对照 jdc-contract/1.2 列准入差距，与研究义务分开 |

### 准入差距（对照 [`jdc-contract/1.2`](jdc-contract-v1.md)）

只列契约要求的事项。SO-17、SO-20、SO-21、SO-22 等研究义务（互补、信息互补、最小性、跨成员组合）不是准入要求。

| 项 | 内容 | 状态 | 差距 |
|---|---|---|---|
| C1 | 组件描述 | PARTIAL | 成员的 Profile 类型已定义；逐成员的定义闭包没有度量 |
| C2 | 观察空间 | PARTIAL | D1 三个执行级成员的观察已明确；其余成员的观察由哪一方给出没有登记 |
| C3 | 组合方法 | PARTIAL | sys_i 已定义；到 D1 执行的对应只有 MSD、MT1、MTDB、MTDA |
| C4 | 安全定义 | PARTIAL | SD_Σ 已定义；与 Q-CROSS、Q-END 的对应见成员的 alignment，八个成员尚无对应 |
| C5 | 研究域与适用域 | PARTIAL | 四个成员在 D1 上；其余为域外成员，识别成本与域外统计为 OPEN |
| C6 | 参数 | OPEN | 没有任何成员的参数登记了取值来源与证据等级 |
| C7 | 复杂度 | OPEN | 六个维度没有度量 |
| C8 | 解释接口 | NOT_STARTED | 没有适用判定与统一的输出；TD-Σ-II-C 的 TDS43、TDS44 |
| C9 | 独立性 | OPEN | 五类没有登记；设计者接触过公开开发材料，须逐项登记 |
| C10 | 已知限制 | PARTIAL | 成员的 missing 与报告第 10 节；反例与域外不一致没有汇总 |
| ET-VERDICT | 执行判定的适用条件 | PARTIAL | 输入是去标识化的 D1 执行：MT1、MTDB 可以直接接收，MSD 只答 Q-CROSS；没有实现输出接口 |
| ET-EXPLAIN | 历史解释的适配与参数规则 | NOT_STARTED | 没有统一适配程序，没有冻结的参数选择规则 |
| EVIDENCE | 证据来源与独立性 | OPEN | 候选没有自己的现实证据对应；机制事实的来源与同源审计没有做 |
| FREEZE | 候选版本冻结 | NOT_STARTED | v0.1 不冻结；须先完成 C6、C8 与适配程序，并在接触封存材料之前冻结 |

## 0. 结论与范围

- **候选**：P_Σ = ⊎ P_i 有 12 个成员，取自 17 项完整局部理论中的 12 项。每个成员保留原理论自己的 Profile 类型、系统类型与安全谓词。类型不要求互不相同，冗余保留：MRFC 与 MPS 的 Profile 类型相同，MPAIR 与 MDEV 的系统类型和安全谓词相同，MT1 与 MTDB 的类型相同、安全执行也相同。
- **安全定义**：S_Σ = ⊎ S_i，SD_Σ(ι_i s) := SD_i(s)，系统接口 sys_Σ(ι_i p) := ι_i(sys_i p)。嵌入等式按定义成立（`TSCand.SDSig_emb`、`TSCand.sysSig_emb`），成员的安全定理经 `TSCand.transfer` 原样迁移到 P_Σ。跨成员的系统组合不定义。
- **嵌入**：每个成员至少有一条成员定理，证明直接调用已有定理；检查器核对每条成员定理的证明确实使用了登记的来源定理。SD_Σ 不是常值：MRFC 的配置全部安全，MDEV 中 nginx 前端接 CL.0 偏差后端的配置由已有见证否定（`TSCand.sigma_nonuniform`）。
- **没有主张**：本轮不证明异构性必要，不证明候选优于 T1，不主张任何最小性，也不提取公共抽象。Σ-D、严格互补、最小观察与跨成员组合留作后续义务（SO-17、SO-20、SO-21、SO-22）。
- `TSCand.v` 不含公理（`Print Assumptions` 对全部成员定理显示 Closed under the global context）。

## 1. 任务

| 编号 | 内容 | 状态 |
|---|---|---|
| TDS31 | 审阅 17 项完整局部理论，逐项判定为 Profile 子空间、语义模块、观察模块或系统级理论（可兼有） | DONE |
| TDS32 | 写出 P_Σ = ⊎ P_i、S_Σ = ⊎ S_i、系统接口 sys_Σ 与 SD_Σ(ι_i s) := SD_i s，以及嵌入等式 | DONE |
| TDS33 | 每个成员用自己的安全谓词重述已有的安全定理或反例，证明直接调用原定理 | DONE |
| TDS34 | 登记成员之间已经成立的对应，并证明 SD_Σ 不是常值 | DONE |
| TDS35 | 候选成员清单：Profile 类型、系统语义、安全谓词、已有证明如何经嵌入迁移、缺失的对应、支持的解释任务 | DONE |
| TDS36 | 安全谓词登记：每个 SD_i 的对象、量词范围与语义差异；跨类型组合不定义 | DONE |
| TDS37 | 解释能力登记（回溯审计）：形式表示、接入候选、数学解释、可核查证据对应、待独立评价五项分开；不读 EB 封存材料，不重新评分 | DONE |
| TDS38 | 登记采用 LE-09 至 LE-14（LR-III-B）与 LE-15、LE-16、LE-17、LE-19（LR-III-C），不另做证明，不作为构造前提；Σ-D、严格互补、最小观察与跨成员组合留作后续义务 | DONE |
| TDS39 | 检查器扩展：成员、安全谓词、解释能力登记的字段、引用与状态；缺陷注入测试 | DONE |
| TDS40 | 研究报告与入口文档 | DONE |

撤回：TDS21、TDS22、TDS23、TDS24、TDS25、TDS26、TDS27、TDS28、TDS29、TDS30。TD-Σ-II-A 评审中批准的 TDS21–TDS30 已由用户撤回，编号不再使用。

## 2. 17 项完整局部理论的审阅（TDS31）

每项理论按它提供的对象分类，可以兼有多个角色。成为成员的条件是：理论有自己的参数空间（Profile），能从参数得到系统，且系统上有已经证明过结论的安全谓词。

| 理论 | 名称 | 角色 | 成员 | 理由 |
|---|---|---|---|---|
| TS-RFC | RFC 9112 选项语义与分帧唯一性 | Profile 子空间 | MRFC | Spec.Profile 是 RFC 9112 选择集合的参数空间；两个 Profile 对同一字节的读法构成系统，req_unique 是这类系统的一般安全定理 |
| TS-DEV | 偏差词汇与分歧归因 | Profile 子空间 | MDEV | 偏差（BodyDev 等）是 RFC 之外的读方参数；接在写出类之后与 TS-PAIR 共用系统类型和安全谓词，已有反例落在这个子空间 |
| TS-PAIR | 写出类与忠实读方的组合（配对定理） | Profile 子空间、系统级理论 | MPAIR | 写出类与读方组成两跳系统；Refine.compose 是组合规则，也是系统级定理 |
| TS-SD | SD v1.0：载体上的边界与结构完整性 | Profile 子空间、观察模块 | MSD | 写、读两侧的偏移表构成 SD 跳；SD 本身也是 D1 执行上的一种观察（sd_hop） |
| TS-P3 | Profile 3.0：有状态行为 Profile | 语义模块 | — | 有状态行为 Profile 给出连接上的状态机语义；of_parser_obs 把解析器嵌入状态机。v0.1 没有为 P3 机器选定安全谓词，不作为成员 |
| TS-IL | 互操作语言（IL v1.0） | 语义模块、Profile 子空间 | — | 互操作语言给出持久语言与 SD 结论（il_sd_safe），但它的执行轨迹到 SDTrans.hop 的对应在 TSCand 中没有写出；v0.1 只登记为语义模块 |
| TS-IP | 意图保持（IP） | 观察模块 | — | 意图保持比较两种观察判据（ri_linear 是等价），不提供新的 Profile 空间 |
| TS-ES | 执行语义（ES/INV v1.0） | 系统级理论 | — | 执行语义描述整条链上的状态与迁移（es_final），对象是系统而不是 Profile；v0.1 不定义跨成员组合，因此不接入 |
| TS-PS | 协议安全的共同接受理论（PS） | Profile 子空间 | MPS | 两个解析器作为消息读方，共同接受唯一是它们的安全谓词；与 TS-RFC 的 Profile 类型相同，系统类型与安全谓词不同 |
| TS-TDA | TD-α v1.0：报文语言合同 | Profile 子空间、系统级理论 | MTDA | 语言对 (W, R) 定义一类系统，SysSafe 量化在系统的全部执行上 |
| TS-TDB | TD-β：端点先后的关系表 | 观察模块、Profile 子空间 | MTDB | 关系表是 D1 执行上的观察；以对齐关系作为安全谓词时可作为成员，与 T1 在合法执行上一致 |
| TS-T1 | T1：性质导向的最小充分观察 | 观察模块、Profile 子空间 | MT1 | T1 是 D1 上对两个目标精确的观察（t1_exact）；在写、读两侧分别观察、且另知写方终点的观察中它最小（t1_least 的 TwoSided 条件，length_matters 说明终点不可省）。成员 MT1 取 D1 的合法执行为对象，安全谓词为没有 Q-CROSS 与 Q-END |
| TS-T2 | T2：系统可能行为的上下界 | 观察模块 | — | 上下界是两个观察集合之间的关系（JCBound.join），不是一类系统 |
| TS-TIME | Expect 时机与连接状态 | Profile 子空间 | MTIME | 服务器时机表 sa 与读方 Profile 一起决定逐请求的读方；安全谓词在调度后的连接上 |
| TS-BROWSER | 浏览器作客户端的配对理论 | Profile 子空间 | MBRW | Host 与 UA 是前端参数，ms 是后端按方法忽略正文的偏差参数；系统是允许的 fetch、写出函数与读方 |
| TS-H2 | HTTP/2、HTTP/3 降级 | Profile 子空间 | MH2 | HTTP/2 到 HTTP/1 的翻译 Profile 与后端 Profile 组成系统；安全谓词是翻译后读回一条请求 |
| TS-RESP | 响应方向：写出、转发与配对 | Profile 子空间 | MRESP | 响应方向的上下游 Profile、代理参数组成系统；安全谓词是经代理后响应的状态、原因与正文不变 |

没有成为成员的五项（TS-P3、TS-IL、TS-IP、TS-ES、TS-T2）登记为模块，仍在理论族中；它们不进入 P_Σ，是因为 v0.1 没有为它们选定系统上的安全谓词，或者它们的对象本身不是一类系统。

## 3. 构造（TDS32）

```
mem      : 12 个成员的标签                         TSCand.mem
P i      : 成员 i 的 Profile 类型                  TSCand.P
Sys i    : 成员 i 的系统类型                       TSCand.Sys
sys i    : P i → Sys i，系统语义接口                TSCand.sys
SD i     : Sys i → Prop，成员 i 的安全谓词         TSCand.SD
P_Σ      = {i : mem & P i}                         TSCand.PSig
S_Σ      = {i : mem & Sys i}                       TSCand.SSig
SD_Σ (existT i s) := SD i s                        TSCand.SDSig
```

嵌入：`TSCand.SDSig_emb`、`TSCand.sysSig_emb`、`TSCand.transfer`。非常值：`TSCand.sigma_nonuniform`。组合：UNDEFINED，跨成员的系统组合不定义；成员之间只登记已证明的对应（correspondences）。

## 4. 候选成员清单（TDS33、TDS35）

| 成员 | 理论 | Profile 类型 | 系统 | 安全谓词 | 成员定理（来源） | 缺失的对应 |
|---|---|---|---|---|---|---|
| MRFC | TS-RFC | Profile × Profile | sys(p, q) = (Req p, Req q)：两种读法对同一字节的接受关系 | `TSCand.SD_rfc` | `rfc_safe` DIRECT（`Ambiguity.req_unique`） | Stream.stream_comparable 的请求流可比性没有写成这个成员的安全谓词；偏差读法不在这个子空间（见 MDEV） |
| MPS | TS-PS | Profile × Profile | sys(p, q) = (h1 p, h1 q)：两种读法作为消息读方 | `TSCand.SD_ps` | `ps_safe` DIRECT（`PSH1.h1_coaccept_unique`） | MPS 与 MRFC 的安全谓词之间的蕴涵没有在 TSCand 中写出（PSDefs.coaccept_unique_iff 给出了一般形式） |
| MPAIR | TS-PAIR | (qwrite → Prop) × Profile | sys(F, q) = (F, be_spec q) | `TSCand.SD_pair` | `rfc_backend_safe` COMPOSED（`Refine.compose_faithful`、`ReqFwd.faithful_spec`）；`compose_safe` DIRECT（`Refine.compose`） | TwoHop 的多跳结论没有接入；具体前端（如 Pair.ngx_front）与 RFC 后端的配对定理没有逐个重述 |
| MDEV | TS-DEV | (qwrite → Prop) × BodyDev × Profile | sys(F, d, q) = (F, be_xspec d q) | `TSCand.SD_pair` | `dev_is_pair` DEFINITIONAL（无）；`dev_refuted` WITNESS（`BodyDev.cl0_backend_smuggles`） | Deviation 的其余偏差（ChunkDev 等）没有逐项接入；Kettle.zero_cl_second_request 的见证没有接入 |
| MBRW | TS-BROWSER | list bytes × Profile × bytes × list field | sys = (允许的 fetch, br_write, be_xspec (cl0_methods ms) q) | `TSCand.SD_brw` | `brw_safe` RESTATED（`Browser.browser_get_only_safe`）；`brw_of_pair` BRIDGE（无） | Browser.csd_smuggles 的见证没有接入；MBRW 到 MPAIR 只有单向的充分条件 |
| MTIME | TS-TIME | Profile × (nat → sact) | sys(q, sa) = 第 j 条请求用 be_sact q (sa j) 读 | `TSCand.SD_time` | `time_safe` DIRECT（`ExpectTiming.expect_timing_safe`） | ExpectTiming.expect_abort_reuse_desyncs 与 ConnState.pause_desync 的见证没有接入 |
| MH2 | TS-H2 | tprofile × Profile | sys 为恒等 | `TSCand.SD_h2` | `h2_safe` DIRECT（`DowngradeAgree.from_data_reads_one`） | DowngradeUnchecked.unchecked_boundary 的见证没有接入；H3 的对应没有写出 |
| MRESP | TS-RESP | RProfile × RProfile × bool × bool × bytes × bytes | sys 为恒等 | `TSCand.SD_resp` | `resp_safe` DIRECT（`RSer.no_response_splitting_through_proxy`） | RespWriters.node_cl_poison 与 RPairs.rpair_gen 没有接入 |
| MSD | TS-SD | list (nat × nat) × list (nat × nat) | sys = TSProto.sd_of | `MTSDCarrier.SDsafe` | `sd_t1` BRIDGE（`JDCarrier.cross_sd`、`TSProto.sd_factor`） | SDConsolidate、DAExternal 的结论没有逐个重述；SDControls 的构造对象不作为解释证据（SO-15） |
| MT1 | TS-T1 | lexec | sys = TSProto.ex（取出执行） | `TSCand.SD_t1` | `tdb_t1` BRIDGE（`TDBeta.aligned_safe`）；`tda_t1` BRIDGE（`TSProto.alpha_legal`、`TDAlphaReach.guarR_sound`） | T1 观察的精确性（JCLocal.t1_exact）与有条件的最小性（JCLocal.t1_least：两侧分开观察，并给出写方终点）没有作为成员定理重述 |
| MTDB | TS-TDB | lexec | sys = TSProto.ex | `TSCand.SD_tdb` | `tdb_t1` BRIDGE（`TDBeta.aligned_safe`） | 关系表的来源信息（origin）没有进入安全谓词 |
| MTDA | TS-TDA | (list bytes → Prop) × (hdesc → Prop) | sys 为恒等；系统的执行由 TDAlphaDef.Sys 给出 | `TDAlphaDef.SysSafe` | `tda_safe` DIRECT（`TDAlphaReach.guarR_sound`）；`tda_v1_safe` COMPOSED（`TDAlphaEntry.decideAlpha_guar`、`TDAlphaEntry.decideAlpha_sound`）；`tda_t1` BRIDGE（`TSProto.alpha_legal`、`TDAlphaReach.guarR_sound`） | SysSafe 成立不说明 decideAlpha 能给出 Guaranteed：判定依赖提交的证据，逆方向为 OPEN（SO-19） |

嵌入方式：DIRECT 直接以原定理为证明；RESTATED 把原定理的结论改写到成员的安全谓词；COMPOSED 组合两条原定理；WITNESS 由原有见证推出安全谓词不成立；BRIDGE 是成员之间的对应；DEFINITIONAL 按定义成立。

各成员支持的解释任务：

- **MRFC**：说明两个已形式化的 RFC 读法共同接受同一输入时，为什么请求（至 req_sim）与剩余字节相同；双方都接受而剩余字节不同时，推出至少一方的读法不是任何已形式化的 RFC Profile。
- **MPS**：用共同接受唯一说明两个读方不会对同一输入给出不同边界。
- **MPAIR**：说明为什么前端只写出后端忠实读取的请求时不会走私；给出写出类与后端之间的充分条件。
- **MDEV**：指出一个具体偏差配置下安全谓词不成立，并给出模型中的见证；说明偏差使后端多读出一条请求。
- **MBRW**：说明后端只对 POST 之外的方法忽略正文时，允许的非 Cors fetch 为什么不会使后端读出转发之外的请求；把浏览器情形归约到配对定理。
- **MTIME**：说明 Expect 时机下安全的条件（不跳过最终响应）。
- **MH2**：说明 HTTP/2 降级在什么翻译策略下不会产生边界分歧。
- **MRESP**：说明响应拆分在经过序列化闸门的代理后为什么不会发生。
- **MSD**：用读写消息表说明边界违规；把 D1 上的 Q-CROSS 翻译成 SD 安全。
- **MT1**：作为 D1 的比较基线（LE-19）。
- **MTDB**：用对齐关系说明一条执行为什么安全。
- **MTDA**：说明一类写方与读方的系统为什么在全部执行上安全。

## 5. 安全谓词登记（TDS36）

| 成员 | 谓词 | 对象 | 量词范围 | 与其他成员的语义差异 |
|---|---|---|---|---|
| MRFC | `TSCand.SD_rfc` | 两个读法关系 | 全部字节、两侧的全部接受结果 | 比较请求（至 req_sim）与剩余字节；不涉及写方，也不涉及连接上的多条请求 |
| MPS | `TSCand.SD_ps` | 两个消息读方 | 全部输入上的共同接受 | 与 MRFC 的 Profile 类型相同，系统是消息读方而不是关系；安全谓词是 BoundaryAgree，可以跨协议实例化 |
| MPAIR | `TSCand.SD_pair` | 写出类与后端 | F 中的全部写出序列、全部燃料 | 后端观察到的请求序列是前端转发序列的前缀；比较的是两跳之间，不是两个读方之间 |
| MDEV | `TSCand.SD_pair` | 写出类与偏差后端 | 同 MPAIR | 与 MPAIR 共用系统类型和安全谓词；Profile 空间多出偏差参数，可以取到 RFC 之外的读方 |
| MBRW | `TSCand.SD_brw` | 浏览器允许的 fetch 序列、写出函数与后端 | 全部允许的 fetch 序列、全部燃料 | 量词在 fetch 上而不是写出上；后端对 ms 中的方法忽略声明的正文 |
| MTIME | `TSCand.SD_time` | 逐请求的后端序列 | 全部客户端动作序列（含中止）、全部起点与燃料 | 系统随请求序号变化；比较的是实际发出的请求，中止的请求不计 |
| MH2 | `TSCand.SD_h2` | 翻译与后端 | 全部通过 h1_ok 的 HTTP/2 请求、全部后续字节 | 对象跨协议：输入是 HTTP/2 请求，读方是 HTTP/1；安全谓词要求恰好读回一条与翻译结果相似的请求 |
| MRESP | `TSCand.SD_resp` | 响应经代理的转发链 | 全部上游响应与后续字节，以 rser_ok 为闸门 | 方向相反：对象是响应；比较状态、原因与正文，不比较请求 |
| MSD | `MTSDCarrier.SDsafe` | 一跳的写出与读取消息表 | 一跳内的全部消息 | 结构完整性与读取互斥；不知道 Q-END |
| MT1 | `TSCand.SD_t1` | D1 的一条执行 | 单条执行 | 同时要求合法、没有 Q-CROSS、没有 Q-END |
| MTDB | `TSCand.SD_tdb` | D1 的一条执行 | 单条执行 | 用对齐关系表达：读出的每条消息都是写出的消息；与 MT1 在合法执行上外延相同，表示不同 |
| MTDA | `TDAlphaDef.SysSafe` | 语言对 (W, R) 定义的一类系统 | 系统的全部执行 | 量词在系统的全部执行上；其余成员多数在单个配置上 |

这些谓词的对象分属请求方向的单跳读法、两跳转发、浏览器前端、服务器调度、跨协议翻译、响应方向、SD 载体、D1 执行与语言对系统。是否存在统一它们的公共安全概念，v0.1 不作判断，也不尝试统一。

### 5.1 元素的语义层次（TDS-F11）

P_Σ 是异构的候选输入空间，不是实现 Profile 的空间。得到一条执行或一份观察的表示，不等于得到产生它的实现 Profile。

| 成员 | Profile 层次 | 组成 | 说明 |
|---|---|---|---|
| MRFC | COMPONENT_PROFILE | COMPONENT_PROFILE、COMPONENT_PROFILE | 两个读方配置并排比较，不是相连的系统 |
| MPS | COMPONENT_PROFILE | COMPONENT_PROFILE、COMPONENT_PROFILE | 两个读方配置并排比较，不是相连的系统 |
| MPAIR | SYSTEM_PROFILE | BEHAVIOR_SET、COMPONENT_PROFILE | 写出类是前端可能写出的集合，不是前端的实现 Profile |
| MDEV | SYSTEM_PROFILE | BEHAVIOR_SET、COMPONENT_PROFILE、COMPONENT_PROFILE | 写出类是前端可能写出的集合，不是前端的实现 Profile |
| MBRW | SYSTEM_PROFILE | COMPONENT_PROFILE、COMPONENT_PROFILE | 前端为 Host 与 UA，后端为 ms 与读法 Profile；允许的 fetch 由模型固定 |
| MTIME | COMPONENT_PROFILE | COMPONENT_PROFILE、BEHAVIOR_SET | 时机表给出一条连接上逐请求的服务器动作，是一次调度，不是服务器策略 |
| MH2 | SYSTEM_PROFILE | COMPONENT_PROFILE、COMPONENT_PROFILE | 翻译方与后端的配置 |
| MRESP | SYSTEM_PROFILE | COMPONENT_PROFILE、COMPONENT_PROFILE、OBSERVATION | 含两侧连接是否结束与请求方法，这些是具体情形的事实，不是组件参数 |
| MSD | OBSERVATION | OBSERVATION | 偏移表是一条执行的观察；不能由它得到产生执行的组件 Profile |
| MT1 | EXECUTION | EXECUTION | 元素已经是一条合法执行；不能由它得到产生执行的实现 Profile |
| MTDB | EXECUTION | EXECUTION | 元素已经是一条合法执行；不能由它得到产生执行的实现 Profile |
| MTDA | BEHAVIOR_SET | BEHAVIOR_SET、BEHAVIOR_SET | 写方行为集合与读方行为族；不是某个实现的 Profile |

层次：COMPONENT_PROFILE 参数化组件及配置；SYSTEM_PROFILE 多组件配置；BEHAVIOR_SET 执行行为集合；EXECUTION 单条执行；OBSERVATION 观察对象。

### 5.2 与共同评价问题的对应（TDS-F12）

各成员的 SD_i 为真时表达不同的命题，不能直接互换为同一种系统级安全结论。direction 是 SD_i 相对目标的方向：EQUIVALENT 指 SD_i 与目标等价；SUFFICIENT 指 SD_i 推出目标；NECESSARY 指 目标推出 SD_i；NONE 指 尚无对应。

| 问题 | 内容 | 定义 | JDC 任务 |
|---|---|---|---|
| CQ-CROSS | 给定的 D1 执行没有 Q-CROSS | `JDDomain.QCross` | ET-VERDICT |
| CQ-END | 给定的 D1 执行没有 Q-END | `JDDomain.QEnd` | ET-VERDICT |
| CQ-SYS | 系统的全部 D1 执行都没有 Q-CROSS 与 Q-END | `TDAlphaDef.SysSafe` | 系统级判断 |
| CQ-PREFIX | 后端在一条连接上读出的请求是前端转发序列的前缀 | `Refine.NoSmuggle` | 尚无对应 |

| 成员 | 层级 | 原生安全命题 | 问题 | 方向 | 前提 | 依据 |
|---|---|---|---|---|---|---|
| MRFC | COMPONENT | 双方共同接受同一输入时，请求（至 req_sim）与剩余字节相同 | CQ-CROSS | NONE | 没有把该成员的系统对应到 D1 执行的定理 | OPEN |
| MRFC | COMPONENT | 双方共同接受同一输入时，请求（至 req_sim）与剩余字节相同 | CQ-END | NONE | 没有把该成员的系统对应到 D1 执行的定理 | OPEN |
| MPS | COMPONENT | 两个消息读方共同接受时边界一致（BoundaryAgree） | CQ-CROSS | NONE | 没有把该成员的系统对应到 D1 执行的定理 | OPEN |
| MPS | COMPONENT | 两个消息读方共同接受时边界一致（BoundaryAgree） | CQ-END | NONE | 没有把该成员的系统对应到 D1 执行的定理 | OPEN |
| MPAIR | SYSTEM | NoSmuggle：写出类内的全部写出序列上，后端读出转发序列的前缀 | CQ-PREFIX | EQUIVALENT | 无（同一谓词） | `TSCand.SD_pair` |
| MPAIR | SYSTEM | NoSmuggle：写出类内的全部写出序列上，后端读出转发序列的前缀 | CQ-SYS | NONE | 没有把该成员的系统对应到 D1 执行的定理 | OPEN |
| MDEV | SYSTEM | 同 MPAIR | CQ-PREFIX | EQUIVALENT | 无（同一谓词） | `TSCand.dev_is_pair` |
| MDEV | SYSTEM | 同 MPAIR | CQ-SYS | NONE | 没有把该成员的系统对应到 D1 执行的定理 | OPEN |
| MBRW | SYSTEM | 允许的 fetch 序列写出后，后端读出转发序列的前缀 | CQ-PREFIX | NECESSARY | 写出类 F 包含全部允许的 fetch 的写出，后端相同 | `TSCand.brw_of_pair` |
| MBRW | SYSTEM | 允许的 fetch 序列写出后，后端读出转发序列的前缀 | CQ-SYS | NONE | 没有把该成员的系统对应到 D1 执行的定理 | OPEN |
| MTIME | SYSTEM | 含中止的客户端序列上，后端读出实际发出的请求的前缀 | CQ-PREFIX | NONE | 后端随请求序号变化，且中止的请求不计入；与 NoSmuggle 的对应没有写出 | OPEN |
| MTIME | SYSTEM | 含中止的客户端序列上，后端读出实际发出的请求的前缀 | CQ-SYS | NONE | 没有把该成员的系统对应到 D1 执行的定理 | OPEN |
| MH2 | SYSTEM | 每条可写出的 HTTP/2 请求翻译后恰好读回一条相似的请求，后续字节不变 | CQ-PREFIX | NONE | 只陈述单条请求；没有写出到请求序列的归纳 | OPEN |
| MH2 | SYSTEM | 每条可写出的 HTTP/2 请求翻译后恰好读回一条相似的请求，后续字节不变 | CQ-SYS | NONE | 没有把该成员的系统对应到 D1 执行的定理 | OPEN |
| MRESP | SYSTEM | 响应转发后读回的状态、原因与正文不变，后续字节不变 | CQ-CROSS | NONE | D1 是请求方向的执行；响应方向没有对应 | OPEN |
| MRESP | SYSTEM | 响应转发后读回的状态、原因与正文不变，后续字节不变 | CQ-END | NONE | D1 是请求方向的执行；响应方向没有对应 | OPEN |
| MSD | EXECUTION | SDsafe：结构完整且读取互斥 | CQ-CROSS | EQUIVALENT | 偏移表来自 D1 的合法执行 | `TSCand.sd_t1` |
| MSD | EXECUTION | SDsafe：结构完整且读取互斥 | CQ-END | NONE | 已有反例：两条都 SD 安全的合法执行，一条有 Q-END | `JDCarrier.sd_verdict_not_end` |
| MT1 | EXECUTION | 执行合法，且没有 Q-CROSS 与 Q-END | CQ-CROSS | SUFFICIENT | 无 | `TSCand.SD_t1` |
| MT1 | EXECUTION | 执行合法，且没有 Q-CROSS 与 Q-END | CQ-END | SUFFICIENT | 无 | `TSCand.SD_t1` |
| MTDB | EXECUTION | 执行合法，且读出的每条消息都是写出的消息 | CQ-CROSS | SUFFICIENT | 无 | `TDBeta.aligned_safe` |
| MTDB | EXECUTION | 执行合法，且读出的每条消息都是写出的消息 | CQ-END | SUFFICIENT | 无 | `TDBeta.aligned_safe` |
| MTDA | SYSTEM | SysSafe：系统的全部执行没有 Q-CROSS 与 Q-END | CQ-SYS | EQUIVALENT | 无（同一谓词） | `TDAlphaDef.SysSafe` |

与 Q-CROSS、Q-END 有已证明对应的只有 MSD、MT1、MTDB、MTDA 四个成员；其余八个成员尚无对应。

## 6. 成员之间的对应（TDS34）

| 编号 | 成员 | 定理 | 内容 |
|---|---|---|---|
| CR-1 | MDEV – MPAIR | `TSCand.dev_is_pair` | 同一系统类型与安全谓词；偏差 Profile 映到配对系统 |
| CR-2 | MBRW – MPAIR | `TSCand.brw_of_pair` | 单向：允许的 fetch 的写出落在配对安全的写出类内，浏览器系统安全 |
| CR-3 | MSD – MT1 | `TSCand.sd_t1` | 合法执行上：SD 跳安全当且仅当没有 Q-CROSS |
| CR-4 | MTDB – MT1 | `TSCand.tdb_t1` | 合法执行上两个安全谓词等价 |
| CR-5 | MTDA – MT1 | `TSCand.tda_t1` | 单向：有保证（GuarR，任意 F）的语言对的系统执行都是 T1 安全的 |

这些是已经证明的对应，不是组合规则。CR-2 与 CR-5 只有单向。

## 7. 解释能力登记（TDS37，回溯审计）

回溯审计：成员在 TDS31 按理论审阅选定，之后才对历史类别逐项登记。五项分开记录，任何一项不由另一项推出（LV-1）。数学解释只说明模型中的定理或见证与该类现象相关，不说明历史解释成立。历史证据一栏照抄该类别此前登记的 H3，不属于候选，不重新评定；候选自身的证据对应一栏全部为 NONE；独立评价一栏全部为 PENDING，EB 封存材料未读。

| 类别 | 名称 | 成员 | 形式表示 | 接入候选 | 数学解释 | 依据类型 | 历史证据（H3） | 候选证据 | 独立评价 |
|---|---|---|---|---|---|---|---|---|---|
| HC-01 | TE/CL 混淆（CL.TE、TE.CL、TE.TE、CL.CL） | MRFC、MPS | REPRESENTED | CONNECTED（`TSCand.rfc_safe`、`TSCand.ps_safe`） | PARTIAL：两个已形式化的 RFC 读法在共同接受同一输入时，请求至 req_sim 相同、剩余字节相同。一方拒绝或等待时、req_sim 忽略的差别上，定理不作断言；偏离的一侧（SM-IMPL）不是成员 | GUARANTEE_ONLY | OPEN | NONE | PENDING |
| HC-02 | 行结尾与头部混淆（H-V、V-H） | MRFC、MPAIR | REPRESENTED | CONNECTED（`TSCand.compose_safe`、`TSCand.rfc_backend_safe`） | PARTIAL：给出写出类在后端忠实闭包内的安全条件；具体的行结尾与头部见证没有接入 | GUARANTEE_ONLY | PARTIAL | NONE | PENDING |
| HC-03 | 响应拆分与响应队列 | MRESP | REPRESENTED | CONNECTED（`TSCand.resp_safe`） | PARTIAL：说明经序列化闸门的代理后响应不变；响应队列的见证没有接入 | GUARANTEE_ONLY | PARTIAL | NONE | PENDING |
| HC-04 | HTTP/2 降级 | MH2 | REPRESENTED | CONNECTED（`TSCand.h2_safe`） | PARTIAL：说明按数据长度写 Content-Length 的翻译安全；不检查的翻译的见证没有接入 | GUARANTEE_ONLY | PARTIAL | NONE | PENDING |
| HC-05 | CL.0、H2.0 | MDEV、MRFC | REPRESENTED | CONNECTED（`TSCand.dev_refuted`、`TSCand.dev_is_pair`） | PARTIAL：在模型中给出 CL.0 偏差配置下安全谓词不成立的见证；H2.0 没有接入 | MODEL_EXPLANATION | PARTIAL | NONE | PENDING |
| HC-06 | 0.CL 与 double desync | MDEV、MTIME | REPRESENTED | CONNECTED（`TSCand.time_safe`） | NOT_EXPLAINED：安全一侧有成员定理；0.CL 与 double desync 的见证没有接入，不能说明现象 | NO_EXPLANATION | PARTIAL | NONE | PENDING |
| HC-07 | Expect / 100-continue | MTIME | REPRESENTED | CONNECTED（`TSCand.time_safe`） | PARTIAL：给出不跳过最终响应时的安全条件；中止复用的见证没有接入 | GUARANTEE_ONLY | OPEN | NONE | PENDING |
| HC-08 | 早响应 | MTIME、MH2 | PARTIAL | NOT_CONNECTED（无） | NOT_EXPLAINED：没有早响应的成员定理 | NO_EXPLANATION | OPEN | NONE | PENDING |
| HC-09 | 连接状态（首请求校验与路由、pause） | MTIME、MPAIR | PARTIAL | NOT_CONNECTED（无） | NOT_EXPLAINED：首请求校验、路由与 pause 没有成员定理 | NO_EXPLANATION | PARTIAL | NONE | PENDING |
| HC-10 | 客户端侧 desync | MBRW | REPRESENTED | CONNECTED（`TSCand.brw_safe`、`TSCand.brw_of_pair`） | PARTIAL：在 brw_safe 的完整前提下（ms 不含 POST、br_ok、允许的非 Cors fetch）给出安全保证；Cors 模式与 ms 含 POST 的情形不覆盖，已有见证没有接入 | GUARANTEE_ONLY | PARTIAL | NONE | PENDING |
| HC-OUT | Kettle 十类之外的主分母现象 | MPAIR | PARTIAL | NOT_CONNECTED（无） | NOT_EXPLAINED：缓存与 Kettle 十类之外的现象没有成员（SO-10） | NO_EXPLANATION | PARTIAL | NONE | PENDING |

数学解释一栏：NOT_EXPLAINED 4 类，PARTIAL 7 类。没有一类达到 EXPLAINED：成员定理多数给出安全一侧的条件，历史类别的见证大多没有接入成员。

依据类型是开发阶段的分类，可以多选，不替代 JDC 的评价等级：GUARANTEE_ONLY 证明指定条件下的安全保证；条件不成立时推不出不安全，也不解释现象；MODEL_EXPLANATION 已有模型结论能够解释指定现象的模型对应；CONDITIONAL_EXPLANATION 在额外、明确登记的假设下能够解释；EVIDENCE_LINKED 已建立模型结论与公开事实的可核对对应；NO_EXPLANATION 尚未形成解释。

七类 PARTIAL 中，六类只有安全保证：定理的形式是「前提 A 成立则安全」，由前提不成立推不出不安全，因此不能解释现象。只有 HC-05 有模型中的见证。逐类的重新审查在 TD-Σ-II-C（TDS45）。

## 8. 采用的 LR 建议（TDS38）

只登记采用，不为它们另做证明，也不作为构造候选的前置条件。LE-09 至 LE-14 来自 LR-III-B（用户裁决见 `docs/lr-v5.md` 第 8 节，定理在 `theories/LRHet.v`）；LE-15、LE-16、LE-17、LE-19 来自 LR-III-C 的评审（PR #572 已合入，定理在 `theories/LRComp.v`）。LE-18（`contract_probe`、`guar_exec`）是有条件接受，只有合成实例，不登记。

| 编号 | 对象 | 内容 | 在 TD-Σ 中的用法 | 已有定理 |
|---|---|---|---|---|
| LE-09 | TD（SO-01、SO-02） | 先固定子理论列表与共同回答的问题，再登记各子理论的适用判定与成本；允许适用判定只覆盖一部分对象，允许子理论各自不完整而合起来互补；声称统一判定时给出逐对象覆盖 | v0.1 的 12 个成员是固定列表；适用判定与逐对象覆盖仍在 SO-02，不作为本轮前提 | `LRHet.covered_decides`、`LRHet.ask_sound`、`LRHet.ask_some`、`LRHet.ask_order`、`LRHet.ask_more`、`LRHet.parts_complete`、`LRHet.domain_not_answer` |
| LE-10 | TD（SO-06、SO-15） | 标签审计：每个标签给出满足与不满足 Q 的对象，再检查适用标签集合是否决定答案；标签决定答案不等于评价泄漏，检查通过也不代表历史证据独立 | 成员标签 TSCand.mem 来自理论审阅；标签审计留给 SO-06、SO-15 | `LRHet.encodes_iff`、`LRHet.not_encoded`、`LRHet.pattern_iff`、`LRHet.pattern_not_single`、`LRHet.oracle_family` |
| LE-11 | TD（SO-12、SO-16） | 组织、联合评价、公共抽象分别用不交并、成对观察与商；只保存各子理论的结论会丢失系统级联合评价所需的关联 | v0.1 只用不交并组织成员；成对观察与商留给 SO-20、SO-21 | `LRHet.tuple_exact`、`LRHet.red_images`、`LRHet.http_correlation`、`LRHet.power_is_tuple` |
| LE-12 | TD（TD-Σ-IV） | 提取公共抽象之前先列出仍要回答的问题，包括来源与「不适用」；没有列出的不等于永久放弃，保留原始子理论以后可以重新提取 | v0.1 不提取公共抽象，保留全部原始成员 | `LRHet.keeps_split`、`LRHet.keeps_trans`、`LRHet.lost_forever`、`LRHet.http_origin_lost`、`LRHet.na_common`、`LRHet.no_common`、`LRHet.stages_coarsest` |
| LE-13 | JD（ET-VERDICT、ET-EXPLAIN） | 异构候选按适用关系评价：分别报告没有适用理论的对象、没有回答的对象与互相矛盾的回答 | TD-Σ 的候选交给 JD 评价时按这三类分别报告；v0.1 不做评价 | `LRHet.says_same`、`LRHet.sound_compatible`、`LRHet.covered_answer_domain`、`LRHet.domain_not_answer` |
| LE-14 | JD（联合解释） | 声称联合解释时给出同一对象上的共同解释：接口取值相同不够，还要给出实现它们的共同对象；不声称联合解释的任务不受此限 | v0.1 不声称联合解释；解释能力登记逐成员记录 | `LRHet.glue_iff`、`LRHet.realizable_iff`、`LRHet.coarse_interface`、`LRHet.each_joint_iff` |
| LE-15 | TD-Σ | 每项严格增益给出独立见证，并写明对象与问题范围 | 今后登记成员间的严格增益时，每项附见证（Gain 要求理论族非空）；v0.1 不主张严格增益 | `LRComp.gain_iff` |
| LE-16 | TD-Σ | 允许可靠但不完全的适用识别，另行报告损失的覆盖范围 | 成员的适用关系可以只识别一部分对象；未识别的部分单独登记 | `LRComp.recognised` |
| LE-17 | TD-Σ | 按五种冗余分别检查理论删除 | v0.1 保留冗余（MRFC 与 MPS、MT1 与 MTDB）；删除成员前按五种冗余逐项检查 | `LRComp.redundant_iff`、`LRComp.http_redundancy` |
| LE-19 | TD-Σ | T1 加消费终点作为公共核心研究起点，定位为 D1 比较基线 | MT1 是 D1 的比较基线；公共核心不在本轮提取 | `LRComp.d1_questions`、`LRComp.d1_not_coarsest` |

## 9. 后续义务

| 义务 | 状态 | 内容 |
|---|---|---|
| SO-17 | OPEN | 互补覆盖：把理论族扩到子理论的确定回答区域互不包含的地方（D1 之外的 TS-H2、TS-RESP、TS-BROWSER，或 D1 上的部分理论），检验联合回答区域是否严格大于每个子理论；工具为 LR 的逐对象覆盖判定（待合入） |
| SO-20 | OPEN | Σ-D 信息互补：在 TD-Σ v0.1 的成员之间，判断是否存在某个问题，其答案需要两个成员的信息联合才能确定、而任何一个成员单独不能确定；先固定问题族与「信息」的定义，不预设结论 |
| SO-21 | OPEN | 最小观察：对 TD-Σ v0.1 的成员或其子族，研究给定问题族的最粗充分观察是否存在、是否唯一；v0.1 不主张任何最小性 |
| SO-22 | OPEN | 跨成员组合：TD-Σ v0.1 只定义同一成员内的系统与安全谓词，跨类型组合（例如浏览器前端接配对后端、HTTP/2 翻译接 RFC 后端）未定义；已有的对应只有 TSCand.dev_is_pair、TSCand.brw_of_pair、TSCand.sd_t1、TSCand.tdb_t1、TSCand.tda_t1。逐项决定是否需要组合以及组合的语义 |

本轮推进的义务：SO-01（12 个成员的类型已写出，仍为 PARTIAL）、SO-13（TS-H2、TS-RESP、TS-BROWSER 作为 D1 之外的成员收入）、SO-14（TD-β 作为成员 MTDB 收入）。

## 10. 局限

- 成员只重述了每项理论的一两条代表定理，大量已有结论与见证没有接入（见第 4 节「缺失的对应」）。
- 跨成员组合没有定义；浏览器前端接配对后端、HTTP/2 翻译接 RFC 后端这类组合只能通过 CR-1 到 CR-5 的对应间接表达。
- 解释能力登记是回溯审计，只说明模型中的定理或见证与某类现象相关；它不说明历史解释成立，也不是评价。
- 适用关系（哪个成员适用于给定对象）沿用 SO-02，仍为 PARTIAL。

## 11. 复现

```sh
make check-td-sigma                     # 登记一致性与缺陷注入测试
dune build theories/TSCand.vo           # 构造与成员定理
```
