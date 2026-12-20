# 理论架构

本文说明 fv-http 各条研究线之间的关系，并标出每条关系的性质。三种性质：

- **已证**：Rocq 中有定理连接两端。除特别说明外，在主工具链（Rocq 9.3，dune）中编译，`Print Assumptions` 闭合。
- **概念**：设计上的对应。两端之间没有定理，靠定义的写法、人工核对、读源码或测试来支持。
- **待证**：两端都已形式化，但中间的定理还没有；或者问题本身是外部义务，本仓库不打算用定理覆盖。

核心定理按研究线列在 [`theorems.md`](theorems.md)，已知局限集中在 [`limitations.md`](limitations.md)，阅读顺序见 [`theory-guide.md`](theory-guide.md)。

## 1. 总图

实线表示已证，虚线表示概念或待证（边上标注）。

```mermaid
flowchart TD
    R["RFC 文本<br/>9110/9112/9113/9114/7541/9204"] -.->|概念：人工形式化 + 规约验证| A["HTTP 协议形式化<br/>Allowed、H2/H3 线格式与状态机"]
    A -->|已证：spec_sound / spec_complete| B["参考语义<br/>可执行 spec、stream"]
    B -->|已证：profile_v1_baseline| C1["Profile v1（冻结）"]
    C1 -->|已证：profile_v2_baseline| C["Profile v2（冻结）<br/>v1 + 有限残差域 + 残差读取器"]
    D["实现函数模型<br/>nginx、HAProxy、Node、Pingora、curl"] -->|已证：*_refines、*_agree| C1
    P["profile 模型<br/>Envoy、Tomcat、Apache、Go、浏览器"] -.->|概念：读源码、文档与有限实测| C1
    E["VST 代码证明<br/>implementations/"] -->|已证（VST 工具链）+ 桥接定理| D
    C1 -->|已证：compose、pair_*| F["精化与系统组合<br/>配对、降级、链、实现状态机"]
    C -->|已证：v2_lifecycle_baseline| F
    G["执行语义 ES<br/>异步、中止关闭、重试"] -->|已证：es_* 迁移定理| F
    H["请求走私定义 SD v1.0（冻结）<br/>BoundaryViolation、ChainSmuggling"] -->|已证：h1_msg_boundary 等| I["安全性质<br/>边界、请求完整性、生命周期"]
    J["定义充分性 DA"] -->|已证：独立原则 ⇔ SD 载体上的 NoBV| H
    F -->|已证：h2_joint_full、impl_chain_secure、es_h2_async 等| I
    I -.->|概念：等级与证据分类，CI 审计| K["Assurance 与可信基"]
    PF["证明与证伪 PF<br/>对偶、判定器、三值结果、部分证明、一致性、迁移、保证表示"] -.->|概念：抽象理论；已证：AssureMatrix、AssureAudit（矩阵与六类语义层的审计）| K
    INV["统一不变量框架 INV<br/>归纳、历史与事件、模拟迁移<br/>分类、依赖、模拟复合、多投影"] -->|已证：pinv_ind、res_fwdsim、share_fwdsim、unify_safe| G
    C1 -->|已证：ProfileAssure（接受语言）| PF
    IL["互操作语言 IL<br/>接收者族、三层语言、最大性、前缀码刻画、在线解码"] -->|已证：il_compose、il_galois| F
    IP["意图保持 IP v1.0（冻结）<br/>解释、观察者、授权改写、多消息身份、资源敏感保持、精确组合、H2/H3 统一定理"] -->|已证：csi_decompose、ri_linear（RequestIntegrity ⇔ LinearSound）、ipu_h2/ipu_h3| I
    X["现实中的走私类别<br/>RFC、CWE、PortSwigger、学术文献"] -.->|概念：条件对应（C 级），专家审阅待做 O2-r| H
    Y["真实实现与部署"] -.->|待证：外部义务 O5/O6/O9/O10| K
```

## 2. 逐条关系

| 关系 | 性质 | 依据 | 说明 |
| --- | --- | --- | --- |
| RFC 文本 → 协议形式化 | 概念 | `docs/rfc-requirements.md`、`docs/rfc-coverage.md`、`docs/validation.md`（ABNF 等价、RFC 示例、按文法生成）、`validation/xcheck/` | RFC 是自然语言，形式化的忠实性只能靠核对与用例对照 |
| 协议形式化 → 参考语义 | 已证 | `Main.spec_sound`、`Main.spec_complete`、`Ambiguity.allowed_accept_iff`、`Ambiguity.req_unique` | 可执行解析器留在 RFC 关系 `Allowed` 内；接受分支上 `Allowed` 恰好是 profile 的并。拒绝分支上 `Allowed` 有意更宽（`allowed_reject_not_complete`） |
| 参考语义 → Profile v1 | 已证 | `ProfileV1.profile_v1_baseline` | 五个命题（辨识、代数、覆盖、抽象、限制），接口与语义按哈希冻结（`docs/profile-v1-freeze.txt`） |
| Profile v1 → Profile v2 | 已证 | `ProfileV2.profile_v2_baseline` | 七个命题；扩展参考 `ext_model` 在残差类别上用残差读取器，其余输入用 v1 的 `spec`（`docs/profile-research-summary.md` 第 2 节） |
| 实现函数模型 → Profile | 已证 | `NgxChunked.ngx_refines`、`ngx_headers_refines`、`hap_req_agree`、`node_req_agree`、`pg_default_agree` 等（[`theorems.md`](theorems.md) 第 3 节） | 函数模型对 profile 的全称精化（等级 L3） |
| profile 模型 → Profile | 概念 | `docs/*-profile.md`、`docs/impl-evidence.md` | 没有函数模型，profile 是按源码、文档与有限实测写出的；闭源时只能得到候选 profile（`UpperEvidence.consistency_not_coverage`） |
| VST 代码证明 → 函数模型 | 已证，分两个工具链 | nginx：14 个单元（`implementations/nginx/proofs/`）+ 桥接定理（`BridgeReqLine`、`BridgeHeaders`、`BridgeChunked`、`BridgeHost`、`BridgePrh`、`BridgeStatusLine`、`BridgeProxyRequest`）；HAProxy、curl 见各自目录 | VST 证明在 Rocq 9.1.1 下检查，桥接在 Rocq 9.3 下检查，两边引用同一份纯模型源文件（`implementations/nginx/model/`）。被调方合同是假设，其中 5 条调用边已用 `funspec_sub` 或同一合同连到被调方证明（CL、UL，`contract-links.tsv`）；请求行处理、`parse_request_line`、`read_request_header`、头部处理、`parse_header_line` 五个单元共用最终布局 `ngx_http_shim.h`（`clight/_shared/`），共享复合环境为 `ShimEnv`；其余见 [`limitations.md`](limitations.md) 第 2 节 |
| 实现调用方 → 判定函数 | 已证（请求行、头部、请求体三段，及段间交接） | `CallerCompose.callers_c_req`、`CallerCompose.callers_run_c_req`、`CallerHandoff.unified_c_req`、`ImplDecide.c_req_refines` | 交接两端是 VST 定理，单元之间的字段对应（多数单元的 shim 布局不同，UL 正在统一）与初始化函数的合同仍是前提（`docs/impl-closure.md` CH、CL、UL 节） |
| Profile → 精化与系统组合 | 已证 | `Refine.compose`、`Pair.pair_ngx_ngx`、`Pair.ngx_fwd_is_qser`、`DownOrder.ngx_h3_downgrade`、`XSpec.h2_xsecure` | 前端写出器多是读源码写的模型，配对结论大多只到 L1；nginx 默认配置作前端例外 |
| Profile v2 → 组合 | 已证（经 EA3） | `ProfileV2Life.v2_lifecycle_baseline`、`ExtLifecycle.ext_life_secure` | 扩展 profile 的生命周期安全，前提是扩展契约与残差读取器良构、相容 |
| 实现状态机 → 链模型 | 已证 | `ImplConn.csim`、`ImplConn.creach_jreach`、`ImplSecure.impl_chain_secure`、`ImplScope.impl_chain_secure_scoped` | nginx HTTP/1.1 路径的连接状态机单步模拟到 `ChainTrace.JStep` |
| 执行语义 → 组合 | 已证 | `ESSim.es_sim`、`ESChainAsync.es_h2_async`、`ESAbortChain.es_h2_xboundary`、`ESCloseChain.es_h2_yfull`、`ESRetryConc.es_z_safe` | 异步 FIFO、部分写入与关闭、重试在各自模型内迁移 SD 的链级结论 |
| 观察历史 → 重试决定 | 已证 | `ESObs.ks_maximal`、`ESObsDec.es_exec_o01`、`ESObsDec.es_exec_o2`、`ESObsDec.es_exec_o3`、`ESObsDec.es_amo_ks` | 每个观察层级上，最大的可靠重试策略有可执行的精确判定；O2 需要读方接受完整请求（`ESObsDec.AccAll`），这个前提不能无条件删除（`ESObsDecWitness.kd2_needs_acc`），它是否为最弱必要条件仍待研究 |
| DA 历史 → 执行（反向可达） | 已证（按层级） | `ESReach.contract_layer`、`ESReach.h1rep_layer`、`ESReach.es_da_safety`、`ESReachWitness.exact_strict` | 满足读方合同的实例（并集）恰好产生 `ExactRep` 历史，严格小于 `H1Rep`；单个固定合同实例只到达其子集；`H1Rep` 由一个固定的无合同读方的良构执行产生；RFC 参考模型可达集合的精确刻画仍开放 |
| 单连接 → 连接池 | 已证（有限连接池，无中止、重试、多路复用） | `ESPool.es_pool_safe`、`ESRes.compose_provenance_sound`、`ESRes.compose_amo_unique`、`ESPoolWitness.w_assign` | 逐连接按位置的请求语义前缀（`LocalBoundary`）加连接隔离与可靠的提交记录推出全局来源；分配完整性加不重复的提交记录推出至多一次；只有逐连接安全不够，逐连接 SD 边界安全也推不出来源 |
| 逻辑连接池 → 有限资源池 | 已证（前向模拟，槽位复用，无持久连接复用与跨客户端共享） | `ESRes.res_sim_step`、`ESRes.res_refines`、`ESRes.res_safe`、`ESResWitness.w_stale` | 只保存 `N` 个槽位、按代次复用的资源模型被逻辑连接池模拟（清除是内部步骤），ghost 历史不参与调度；全局来源、至多一次与逐连接 SD 安全迁移到运行态性质；复用而不清除旧状态会破坏来源 |
| 连接池 → 客户端共享的持久连接 | 已证（请求方向，无响应、重试、多路复用；与资源池的组合见下一行） | `ESShare.share_fwdsim`、`ESShare.share_prov`、`ESShare.share_amo`、`ESShare.share_client_order` | 客户端共享模型被连接池多步模拟；每个提交有唯一来源与唯一客户端；同一客户端同一连接上按客户端顺序完成，跨连接不保证 |
| 客户端共享 + 有限资源池 → 统一模型 | 已证（请求方向，无响应、重试、多路复用、迁移） | `ESUnify.unify_share`、`ESUnify.unify_res`、`ESUnify.unify_obs_full`、`ESUnify.unify_safe`、`ESUnify.unify_client_order` | 统一模型分别被共享模型与资源模型模拟；经两者到连接池的复合模拟在共同观察上相容；来源、至多一次、身份由两边联合迁移，没有对统一模型重新归纳 |
| 统一模型 → 请求响应对应 | 已证（逐槽位逐代次的等待队列，中间与最终响应；无 HTTP/2、重试、失败恢复） | `ESResp.resp_owner`、`ESResp.resp_commit`、`ESResp.resp_order`、`ESResp.resp_proj`、`ImplRRCorr.rr_corr_partial` | 交付目标与对应关系来自不同记录，两者一致是不变量的结论；请求方向结论经隐藏响应步骤的观察模拟保持；ImplRR 是流水线深度 1 的特例 |
| 请求响应对应 → 端到端生成来源 | 已证（后端按提交生成响应，生成身份不由交付身份定义；无应用语义、重试、HTTP/2） | `ESGen.gen_e2e`、`ESGen.gen_queue`、`ESGen.gen_owned`、`ESGenWitness.gen_full_run` | 后端合同是模型前提；生成来源与前端队列对应一致是不变量的结论；隐藏生成步骤后观察模拟到响应模型 |
| 端到端生成来源 → 响应字节流 | 已证（RFC 写方与参考读方，增量刷出与读取；写方合同排除协议切换与隧道，实例不写分块与以关闭定界的响应） | `ESBytes.bytes_e2e`、`ESBytes.bread_exact`、`ESBytes.bytes_owned`、`ESBytesRFC.rfc_online`、`ESBytesWitness.bytes_full_run` | 读方分帧合同对 RFC 读方已证；读取结果与生成身份一致是字节不变量的结论；前端用自己派发记录里的请求方法解析；字节层观察模拟到生成模型 |
| 响应字节流 → 终止与未完成的交换 | 已证（请求级生命周期，派发之后；提前 EOF 只有整响应粒度；无重试、多路复用、复杂恢复；没有活性） | `ESLife.blife_adv`、`ESLife.bterm_not_completed`、`ESTerm.reader_stop_next`、`ESTerm.cls_last`、`ESLife.done_e2e`、`ESTermRFC.ht_done_e2e` | 生命周期是 `INVOblig.lclass` 的实例；EOF 合同 `RdEof` 独立于分帧合同；上下文一致 `Hcx` 是跨分支义务，可由 IP 意图等价推出（`ESTermRFC.hcx_of_ieq`），完整 HTTP 实例中已证 |
| 终止与未完成 → 双向联合闭合（HTTP/1.1） | 已证（同一条字节层执行；任意有限前缀上的安全性质；提前 EOF 只到有限延长与一条无限执行的存在；没有活性与公平性） | `ESJoint.joint_trace`、`ESJoint.JId`、`ESJoint.jstat_spec`、`ESJoint.wipe_bidir`、`ESJoint.reopen_bidir`、`ESJointMain.es180_joint`、`ESJointMain.ht_joint_main` | 复用 `ESBytes.bytes_proj`、`ESGen.gen_proj`、`ESResp.resp_proj` 与 `ESLife` 的生命周期，没有新的平行模型；联合不变量是 INV-VII 的 `INVJLife.JInv`；外部合同汇总见 `docs/execution-semantics-v18.md` 第 10 节 |
| 联合闭合 → 多路复用（HTTP/2，抽象流模型） | 已证（连接代次 + Stream ID 的身份、流生命周期、共享轨迹与单流投影、带显式前提的交换性；没有帧、流量控制、GOAWAY；没有后端生成关系） | `ESMux.local_commute`、`INVMux.run_local`、`INVMux.final_iff`、`ESMuxMain.es190_mux`、`ESMuxRFC.rfc_sim` | 提交状态复用 `INVJoint.jst`/`jadv`；与 RFC 9113 只到状态对应（`H2State`）；见 `docs/execution-semantics-v19.md` |
| 多路复用 → 终止与处理证据（RST_STREAM、GOAWAY） | 已证（本地与远端重置、GOAWAY 与 Last-Stream-ID、连接正常/排空/关闭、在途帧不交付；执行状态与处理证据分开，证据可靠性依赖显式合同 `Honest`；没有自动重试、没有帧语义） | `ESMuxTerm.late_no_delivery`、`INVMuxTerm.rst_owned`、`INVMuxTerm.goaway_owned`、`INVMuxTerm.evid_unproc_sound`、`INVMuxTerm.evid_possible_open`、`ESMuxTermMain.es200` |
| 终止 → 流量控制与共享资源（WINDOW_UPDATE、SETTINGS） | 已证（发送方与接收方的双层窗口、在途记账守恒、负窗口、重置后在途 DATA 消耗窗口；三种交换性分开，资源充足是不同流 DATA 交换的充要条件；投影到 ES200；帧层见下一行；没有客户端 DATA） | `INVFlow.finv_run`、`ESFlowMain.conn_accounting`、`ESFlowMain.send_send_enab_iff`、`ESFlowMain.es210`、`ESFlowMain.es210_es200` |
| 流量控制 → 帧与消息重组（HEADERS、CONTINUATION、DATA、HPACK 接口） | 已证（三种长度、发送端与接收端分开的帧级生命周期、连接级字段块独占与连续性、片段与消息体顺序、只交付完整消息；投影到 ES210 与 ES200；HPACK 只有抽象解码器合同，没有请求方向的帧；消息语义对应见下一行） | `INVFrame.xinv_run`、`ESFrameMain.block_order`、`ESFrameMain.deliver_complete`、`ESFrameMain.es220`、`ESFrameMain.es220_es200` |
| 帧与消息重组 → 响应消息语义 | 已证（`H2State` 的 CONTINUATION 中间状态已修正；独立的响应合法性判据与已有响应层判定等价；经过验证的交付可靠；分帧不变性；合法响应的可实现性在单流语义上成立；请求方法由环境给出） | `ESMsg.resp_check_iff`、`ESMsgMain.vdel_iff`、`ESMsgFrame.framing_invariance`、`ESMsgFrame.realize`、`ESMsgMain.es230` |
| 执行模型 → 统一不变量框架 INV | 已证（`PStep`、`QStep`、`RStep`、`ZStep`、共享模型、统一模型、响应模型已接入） | `INVPool.pinv_ind`、`INVPool.res_fwdsim`、`INVPool.res_ids_inv`、`ESShare.share_inv`、`INVRetry.safe_logical_amo_inv`、`INVEvent.trace_transfer` | 已有的初态与一步引理成为框架的局部义务；资源池性质经模拟迁移；INV-II 的模拟复合、多投影联合迁移与观察相容用于统一模型（`docs/inv-v2.md`）；INV-III 的事件对应与观察迹迁移用于响应模型（`docs/inv-v3.md`）；INV-IV 的多段对应复合用于生成来源（`docs/inv-v4.md`）；INV-V 的区间来源与模拟复合用于响应字节流（`docs/inv-v5.md`）；INV-VI 的义务状态用于 `ESClose`、`ESAbort` 与字节层生命周期（`docs/inv-v6.md`）；INV-VII 的两阶段义务与联合不变量 `JInv` 用于字节层联合执行，是 ES180 的第一项（`docs/inv-v7.md`）；INV-VIII 的多流联合不变量 `MInv` 用于多路复用模型，是 ES190 的第一项（`docs/inv-v8.md`）；其余 ES 模型的接入成本见 `docs/inv-v1.md` 第 7 节 |
| 执行语义 → 现实调度 | 待证（外部义务 O10） | `docs/execution-semantics-v6.md` 第 11 节、`docs/execution-semantics-v8.md` 第 9 节 | 无连接池、同一连接上的重试、响应驱动的调度；观察信息按可信建模 |
| SD v1.0 → 安全性质 | 已证 | `SDConsolidate.h1_msg_boundary`、`SDCore.no_smuggling_iff`、`SDAudit.boundary_not_integrity`、`SDConsolidate.ri_general` | 走私是请求完整性违反的真子类（`SDConsolidate.corruption_strict`） |
| 组合 → 安全性质 | 已证 | `SDCoreJoint.h2_joint_full`、`SDCoreJoint.h3_joint_full`、`ImplSecure.impl_no_smuggle` | 前提是读写契约与中间节点、后端的 `HopSpec` |
| DA → SD v1.0 | 已证（数学层） | `DACompare.dtoken_iff`、`DAAbs.evsafe_iff`、`DAH1.nobv_k3`、`DAMux.msafe_iff`、`DAMux.evsafe_msafe` | 从不引用 SD 定义的独立原则出发，在共享载体上重新得到 SD 的判定；独立性由 `scripts/da-indep.py` 检查 |
| 现实走私类别 → SD v1.0 | 概念（条件对应）；专家审阅待做（外部义务 O2-r） | `DAExternal.bv_iff_readings`、`DAExternal.core_readings`、`docs/da-external-v1.md`、`docs/da-external-v2.md`；`docs/kettle-mapping.md` 只是覆盖证据 | SD 刻画现象层。¬`HopSI` 与 RFC 9112 §11.2、PortSwigger、T-Reqs、Gudifu 的读法有条件对应；¬`Exclusive` 是身份唯一性扩展，无外部文献支持；CWE-444 更宽。读法是否代表作者原意不能由定理担保 |
| 公开历史记录 → 各分支结论（独立评价 EV） | 概念（评价，不是定理）；EV-I 完成 | `docs/ev-v1.md`、`evidence/ev/`、`scripts/check-ev.py` | 事实基准只引用外部来源，冻结后与 SD/DA、实现模型、修复声明比较；独立案例中 SD 只能判定一例（`SUPPORTED`，C 级），机制层的公告无法判定（`UNKNOWN`）；模型版本与历史版本不同时只给 `UNKNOWN` 或 `OUT_OF_SCOPE`；对 DA 的外部对应没有提供独立确认（O2.1 维持 C 级） |
| 修复规约 → 安全性质（EV-II 修复保证） | 概念（评价，不是定理）；EV-II 完成 | `docs/ev-v2.md`、`evidence/ev/remediation.json`、`evidence/ev/theorems.json` | 四层 R1–R4 独立评价、不自动升级；R2 只能由登记了范围的一般定理给出，且需前提可满足、正常行为被接受、排除行为有害三项非空性证据；R3 需同版本模型或桥接证据。Pingora 修复与两条 RFC 原则 R2 `CONDITIONAL`，llhttp 单项修复 `UNKNOWN`，所有修复版本 R3 `NONE`。EV-F04 起 R2、R3、R4 分别评价，系统保证由 min 组合 |
| 已证定理 → 外部安全原则（EV-III 原则关系） | 概念（评价，不是定理）；EV-III 完成 | `docs/ev-v3.md`、`evidence/ev/facts-3.json`、`evidence/ev/contributions.json` | 外部知识基准（原则与文献已陈述的关系）先于评价冻结；每项贡献登记对应强度与 N0–N4 等级，N3 需完整检索记录，N4 需外部审阅；14 项中 N0 1、N1 3、N2 7、N3 1、内部 2 |
| 已证定理 → nginx 1.31.10 实现（EV-IV 实现保证） | 概念（评价，不是定理）；EV-IV 完成 | `docs/ev-v4.md`、`evidence/ev/implementation.json` | 七层矩阵（RFC 规约到完整部署）与依赖链按边类型（kernel、source_scan、shared_source、manual、premise）登记；VST 与主定理之间是 shared_source，组合层因此不能 ESTABLISHED；R3 = min(R3a..R3d) = UNKNOWN |
| 已证定理 → 传统研究材料（EV-V 增量研究价值） | 概念（评价，不是定理）；EV-V 完成 | `docs/ev-v5.md`、`evidence/ev/comparison.json`、`evidence/ev/term-deps.json`、`evidence/ev/implementation-2.json` | 八个问题上 B0 文献、B1 工程、B2 形式化三组嵌套对照；增量类型逐行有独立证据；EV-F07 类型化 R3 证据，EV-F08 证明项级依赖由 CI 核对 |
| 证明与证伪 PF → Assurance | 概念（PF 内部已证） | `PFDual.calib_not_safe_violation_dne`、`PFDecide.sound_both_iff`、`PFVerdict.unknown_on_both`、`PFRoute.pf15_partial_sound`、`PFInfo.forget_information_loss`、`PFCons.valid_nv`、`PFCons.top_iff_unsat`、`PFTransfer.safe_transfer`、`PFTransfer.spurious_counterexample`；`PFAssure.chain_keeps_hyps`、`PFAssure.level_separation`、`AssureMatrix.report_env_none`、`PFCert.cert_full_sound`、`AssureAudit.audit_summary_values`、`PFUnify.unified_assurance`、`PFUnify.five_separation`；[`pf-v1.md`](pf-v1.md) 到 [`pf-v8.md`](pf-v8.md) | PF 在抽象轨迹语义上说明验证结论凭什么可信：证不出安全与不安全的距离、Unknown 的含义、部分证明的保证、保证非空的条件（一致性、证据合并），以及模型结论迁移到系统所需的覆盖、欠近似与性质保持。还没有把 SD、Profile 或 ES 的结论套进 PF 的 `Sys`、`Route` 中，迁移条件已在抽象层建立（PF-IV）；与 Profile 的连接见下一行。PF-VI 给出统一的保证表示（主张、假设、证据、四层可信基），`theories/AssureMatrix.v` 把 assurance 矩阵与三条配对定理写成主张；PF-VII 给出带派生历史的证书，并在 `theories/AssureAudit.v` 中审计六类语义层的代表定理；PF-VIII 给出统一安全保证定理与五维可信基，分支闭合 |
| Profile v1 → 证明与证伪 PF | 已证（接受语言） | `ProfileAssure.upper_covers`、`ProfileAssure.candidate_assurance`、`ProfileAssure.accept_not_parse`、`ProfileAssure.consistency_no_cover`；[`pf-v5.md`](pf-v5.md) | `Upper` 是 PF 的覆盖，候选集合是 PF 的相容世界；结论只关于接受语言与只依赖输入的解析层性质，请求边界等解析结果的性质不随 `Upper` 迁移 |
| 互操作语言 IL → 组合 | 已证 | `ILCore.compatW_iff`、`ILCore.ILw_is_greatest`、`ILCore.il_galois`、`ILCore.il_compose`、`ILCore.ils_compose_progress`、`ILCore.ilp_exact`、`ILWitness.weak_not_strong`、`ILByte.ilp_prefix_view`、`ILCode.rel_char`、`ILCode.finite_char`、`ILOnline.chunk_invariance`、`ILOnline.finite_online_char`、`ILFinite.online_char`、`ILFinite.finite_resource_char`、`ILResidual.state_lower_bound`、`ILResidual.rt_minimal`、`ILCompute.finite_state_iff`、`ILCompute.prompt_char`、`ILCompute.realizability_hierarchy`、`ILProfile.ilp_spec_char`、`ILProfile.ilw_lenient`、`ILSender.repr_strict`、`ILSender.sat_ilp_iff`、`ILSender.sat_ok_strict`、`ILSender.qlen_char`、`ILSender.chunk_char`、`ILSender.sender_il_char`、`ILSyntax.ilp_obs`、`ILSyntax.send_complete`、`ILSyntax.sat_send`、`ILSyntax.send_free_obs`、`ILSyntax.syntax_char`、`ILRecv.recv_obs`、`ILRecv.tree_unique`、`ILRecv.send_canon`、`ILRecv.ilp_gap`、`ILRecv.gap_classes`、`ILRecv.recv_closure`、`ILDecode.decode_iff`、`ILDecode.send_tbl_exact`、`ILDecode.qw_ok_table`、`ILDecode.qw_ok_online`、`ILDecode.decode_closure`、`ILResource.frame_not_finite`、`ILResource.obs_states`、`ILResource.resource_closure`、`ILRepr.repr_iff_frepr`、`ILRepr.repr_b_spec`、`ILRepr.ilp_exact_table`、`ILRepr.ilp_online_not_finite`、`ILRepr.repr_closure`、`ILWeak.weak_close_redundant`、`ILWeak.weak_char`、`ILWeak.ilw_pers_or_doomed`、`ILWeak.ilw_cases`、`ILWeak.ilw_b_ok`、`ILWeak.weak_closure`、`ILPending.spec_pending_more`、`ILPending.semwait_pending`、`ILPending.conn_doomed`、`ILPending.pending_char`、`ILPending.not_live_lenient`、`ILPending.pending_closure`、`ILDecide.qw_head_ended`、`ILDecide.len_wait_ext`、`ILDecide.ilw_decide_len`、`ILDecide.pos_cert_iff`、`ILDecide.ilw_dec_cert_exact`、`ILDecide.decide_closure`、`ILExec.es_contract_iff`、`ILExec.faithful_iff_weak`、`ILExec.strong_accall`、`ILExec.il_trace_safe`、`ILExec.il_exec_o2`、`ILExec.cl_contrast`、`ILExec.assumption_audit`、`ILExec.exec_closure`、`ILSD.recm_rem_recf`、`ILSD.pers_msgfaithful`、`ILSD.il_sd_safe`、`ILSD.strong_stable_pers`、`ILSD.skip_needs_me`、`ILSD.e2e_recv`、`ILSD.integrity_boundary`、`ILSD.sd_closure`、`ILConsolidate.il_e2e_recv`、`ILConsolidate.il_e2e_send`；[`il-v1.md`](il-v1.md)、[`il-v2.md`](il-v2.md)、[`il-v3.md`](il-v3.md)、[`il-v4.md`](il-v4.md)、[`il-v5.md`](il-v5.md)、[`il-v6.md`](il-v6.md)、[`il-v7.md`](il-v7.md)、[`il-v8.md`](il-v8.md)、[`il-v9.md`](il-v9.md)、[`il-v10.md`](il-v10.md)、[`il-v11.md`](il-v11.md)、[`il-v12.md`](il-v12.md)、[`il-v13.md`](il-v13.md)、[`il-v14.md`](il-v14.md)、[`il-v15.md`](il-v15.md)、[`il-v16.md`](il-v16.md)、[`il-v17.md`](il-v17.md)、[`il-v18.md`](il-v18.md)、[`il-v19.md`](il-v19.md)、[`interoperability-language-summary.md`](interoperability-language-summary.md) | 对接收者族，`compose` 需要的写出类 `W` 的最大者就是 Weak IL；Strong、Persistent 两层在连接上给出更强的结论。最大性是展开定义即得的基础性质。IL-II 给出不提接收者的刻画：可被某个接收者以 Persistent 语义实现的语言恰好是非空、观察一致的前缀码。IL-III-A：有限语言上在线（分块不变、零前瞻）可实现与之等价。IL-III-B：任意语言在线可实现 ⇔ 非空、观察一致、有精确码表的前缀码；有限码有显式有限载体的实现，缓存有界；在线可实现不推出有限状态，观察无界可迫使状态无界。IL-III-C：剩余等价给出任意正确解码器的状态下界，约化剩余表达到下界。IL-III-D：有限字母表上有限状态 ⇔ 剩余表；即时拒绝 ⇔ 在线 ∧ 可延伸性可判定；离线、在线、即时拒绝之间的分离以存在不可判定谓词为条件。IL-IV-A：`fam_spec` 的 Persistent、Strong 语言归约到 `strict` 一次解析，Weak 语言归约到 `lenient`。IL-IV-B：三层 IL 对观测等价封闭；`qw_ok` 在对象层严格小于其饱和（只差表示），在字节层严格小于 `ILp fam_spec`（差规范形式与 CONNECT）；在规范 Content-Length、chunked 片段上二者相等。IL-IV-C1：`ILp fam_spec` 的声明式充要条件 `ObsReq`（`Req strict` 的观察投影，尚非独立语法）；发送方字节语言的独立语法 `SendBO` 及其构造性完备性，`Sat qw_ok` 由它精确刻画。IL-IV-C2：接收语言的独立语法 `RecvBO`（不经 `Req`、`pline`、`line`），`RecvBO = ObsReq`，无歧义；`SendBO = RecvBO ∩ Canonical`；二者之差按七个显式、穷尽、独立的类分解。IL-IV-D1：语法树可从字节计算恢复，接收、发送语言（及 `qw_ok`）有精确码表并在线可实现（缓存无界）。IL-IV-D2：任意正确在线解码器的状态下界，分帧（常量观察）需 `N` 个状态、无界时不可有限状态，完整观察需 `256ⁿ` 个状态。IL-IV-D3：`Repr` 有有限表示并可判定，`ILp fam_spec` 有精确码表、在线可实现、不可有限状态；除版本类外每个规范性类都有 Persistent 见证。IL-IV-E1：Weak 语言 = `lenient` 的 Persistent 语言 ∪ 注定被拒的写出；等待分支恰为不可延伸；Weak 判定 ⇔ 等待输入上不可延伸性的判定，四个解码器性质各自必要。IL-IV-E2-A：`ONeedMore` = `More`；接受语言的真前缀都等待（完备），等待不推出可延伸（Connection 值中的控制字符），`LiveP lenient` 不成立；写出上 Weak 判定 ⇔ 等待像上的不可延伸性判定。IL-IV-E2-B：写出只在正文中等待，Content-Length 等待总可延伸，Weak 在 `dom_len` 上一次解析精确，正、负证书组合的判定在覆盖域上精确；剩余边界是 chunked 正文中的等待，登记为 IL-Open-01。IL-V-A：ES 读取器经 `pkeep`/`pclose` 投影为 IL 接收者；`ESObsDec` 的合同 ⇔ `pkeep` 下 Persistent 兼容 + 稳定性；忠实 ⇔ `pclose` 下 Weak + 关闭诚实；IL 性质加稳定性推出 `CompTrace` 不变式与 O2 重试结论；`pkeep` 下 Persistent 不保证持续读取。IL-V-B：`me_rem` 的消息记录就是消费记录；Persistent + 稳定性推出 `MsgFaithful`、`MsgStable`，从而每次执行 `ProvFree`、无 `BoundaryViolation`；稳定性下 Strong = Persistent，Weak 缺消息结束位置；从独立接收语法到 SD 边界安全的端到端定理。IL-F：统一入口 `theories/ILConsolidate.v`、可信基与完整性审计、开放问题 IL-Open-01–04、IL v1.0 冻结（核心定义与主定理陈述） |
| 意图保持 IP → 请求完整性 | 已证（内容部分；IP-IV-B 起含边界部分的归属对应；IP-IV-C 起含多跳链；IP-IV-D 起为资源敏感的单一保持性质） | `IPBridge.csi_decompose`、`IPBridge.csi_preserve_exact`、`IPBridge.csi_epol_sound`、`IPBridge.csi_not_relational`、`IPBridge.norm_sem_incomparable`；[`ip-v1.md`](ip-v1.md)；`IPSDBridge.csi_seqcsi_plus`、`IPSDBridge.ri_ternary`、`IPSDBridge.ri_lists`、`IPSDBridge.ri_identity`；[`ip-v7.md`](ip-v7.md)；`IPMultiBridge.e2e3_e3`、`IPMultiBridge.e2ep_acompN`、`IPMultiBridge.chain_ri`；[`ip-v8.md`](ip-v8.md)；`IPLinearBridge.ri_linear`、`IPLinearBridge.ri_resource`；[`ip-v9.md`](ip-v9.md) | `CommitSemIntegrity` = 边界唯一性 ∧ IP 内容保持；对 `EPol` 是可靠性保持，解码确定时是精确保持；边界部分不是诱导**关系**的性质，但是**三元归属**（源位置、写方标识、最终位置）的性质：`CommitSemIntegrity` ⇔ `SeqCSI⁺`（无前提），`RequestIntegrity` ⇔ `Exclusive` ∧ `SeqRI`（无前提），`WellAnchored` 下 ⇔ 二元投影的 `AttrWF ∧ OExists ∧ OUnique ∧ OExcl ∧ PairsIn`，并且 ⇔ 带身份意图上的授权可靠性 ∧ 归属是部分单射；`Exclusive` 在归属层不可表达（`IPInstance7.ri_not_attributional`）；`WellAnchored` 与长度匹配下 `RequestIntegrity` ⇔ 资源敏感（单射见证）的授权可靠性 `LinearSound`，不要 `WellAnchored` 时 ⇔ 锚点匹配 ∧ 双重唯一 ∧ `LinearSound`。IP 的抽象理论（`IPIntent`、`IPPreserve`、`IPCompose`、`IPRefine`、`IPRelate`，以及 IP-II 的 `IPJoint`、`IPRect`、`IPLift`、`IPFamily`，见 [`ip-v2.md`](ip-v2.md)；IP-II-B 的有限族充要条件 `IPFLift`、`IPFDep`，见 [`ip-v3.md`](ip-v3.md)；IP-III-A 的非对称提升 `IPAsym`、`IPRelRect`、`IPDual`，见 [`ip-v4.md`](ip-v4.md)；IP-III-B 的授权改写 `IPSat`、`IPAuth`、`IPAuthJoint`、`IPAuthComp`，见 [`ip-v5.md`](ip-v5.md)；IP-IV-A 的多消息序列与归属 `IPSeq`、`IPSeqAuth`、`IPSeqCount`、`IPSeqOrder`、`IPSeqBridge`，见 [`ip-v6.md`](ip-v6.md)，其中 `IPSeqBridge.seqcsi_decompose` 是 `CommitSemIntegrity` 形状的抽象镜像；IP-IV-B 的三元归属 `IPOrigin3`、`IPSeqCSI`、带身份意图 `IPSeqIntent`，见 [`ip-v7.md`](ip-v7.md)，与 SD 的正式对应在桥接文件 `IPSDBridge`、`IPInstance7`；IP-IV-C 的归属复合 `IPAttrComp`、n 跳路径 `IPPathN`、完整性组合 `IPSeqRIComp`，见 [`ip-v8.md`](ip-v8.md)，多跳链 `SDTransMulti.Path`/`srcN` 的对应与逐跳 `RequestIntegrity` 的组合在桥接文件 `IPMultiBridge`、`IPInstance8`；IP-IV-D 的资源敏感保持 `IPLinear`、`IPLinearComp`、多重集 `IPMultiset`，见 [`ip-v9.md`](ip-v9.md)，与 SD 的对应在桥接文件 `IPLinearBridge`、`IPInstance9`）不依赖 HTTP 定义；IP-V-A 起应用到主线 H2/H3→H1 联合执行（下一行） |
| 意图保持 IP → H2/H3 链级完整性 | 已证（IP-V-A：归属与计数、授权内容两层；完整 HTTP 字段语义未覆盖） | `IPH23Bridge.ri_lsound`、`IPH23Bridge.cilin_iff`、`IPH23Bridge.originp_chain2`、`IPH23Bridge.h2lin_sound`、`IPH23Bridge.h3lin_sound`、`IPH23Bridge.h2lin_count`、`IPH23Bridge.h2lin_witness`、`IPH23Instance.h2lin_nonempty`；[`ip-v10.md`](ip-v10.md)；主线 `SDChainInt.h2_joint_chain_integrity`、`SDChainInt.h3_joint_chain_integrity` 未修改，归属是主线的复合来源映射下的实际归属 |
| 意图保持 IP → HTTP 字段语义 | 已证（IP-V-B：形式模型中的字段语义范围逐项审计；原始表示、跨名顺序、伪首部未建模） | `IPFieldObs.fobs_preserve_split`、`IPFieldObs.fobs_not_finite`、`IPFieldObs.fobs_sim_ker`、`IPFieldAudit.ngxa_guar`、`IPFieldAudit.ngxa_not_fixes`、`IPFieldAudit.mida_fixes`、`IPFieldAudit.ngxa_conf_final`、`IPFieldAudit.ngxa_framing_gap`、`IPFieldChain.fsem_h2`、`IPFieldChain.fsem_h3`、`IPFieldChain.fsem_h2_nonempty`；[`ip-v11.md`](ip-v11.md) | `Preserve k` = 方法、目标、正文、保留名字规范化值的投影观察者之交；`ngx_spec` 的授权不固定任何受保护维度；具体 nginx 组合策略下的最终字段保证（复用 `SDChainInt.chain_final_auth`）与 IP-V-A 的实际来源、唯一解码请求共享同一见证；组合策略不保证成帧与最终正文一致 |
| 意图保持 IP → 精确组合与主线统一 | 已证（IP-VI-A：精确组合是 IP-IV-C 层次 (2)；位置层的实际中间内容见证未在 HTTP 执行上陈述） | `IPXComp.xc_model_conforms`、`IPXComp.xc_chain_sound`、`IPXComp.xc_strict`、`IPXComp.frm_xc_ngx`、`IPXComp.frm_chain_gap`、`IPXJoint.xj_h2_chain`、`IPXJoint.fsx_h2`、`IPXJoint.fsx_h3`、`IPXUnify.ipu_h2`、`IPXUnify.ipu_h3`、`IPXUnify.ipu_h2_nonempty`；[`ip-v12.md`](ip-v12.md) | 成帧缺口来自 `seq` 丢失中间请求的 `Preserve`；主线联合执行在逐字相同的前提下满足逐跳精确策略，最终提交的成帧一致性已证；统一定理把边界完整性、请求完整性、`LinearSound`、字段语义与成帧放在同一组见证上 |
| 意图保持 IP → SD 的 `HopSpec` | 已证 | `IPAuthBridge.conforms_apres`、`IPAuthBridge.conforms_seq_iff`、`IPAuthBridge.seq_not_chain`、`IPAuthBridge.econf_asound`、`IPAuthBridge.econf_not_split`；[`ip-v5.md`](ip-v5.md) | `Conforms P` = 受保护族 [`obs_preserve (keep P)`] 上意图等价 ∧ `auth P` 授权可靠；`seq` = 保留集之交 ∧ 授权的关系复合，严格弱于两跳链；`EConf` 是单见证的授权可靠性，解码有歧义时严格强于「`EPol` ∧ 授权可靠」。桥接文件 `theories/IPAuthBridge.v` 只导入 SD 定义，不修改它们 |
| 意图保持 IP v1.0 总结与冻结 | 冻结（IP-VI-B：无新证明） | `IPLinearBridge.ri_linear`、`IPXUnify.ipu_h2`、`IPXUnify.ipu_h3`；[`intent-preservation-summary.md`](intent-preservation-summary.md) | 核心结论、信息损失表、假设审计与开放问题登记；`theories/IP*.v` 按文件哈希冻结（`docs/ip-v1-freeze.txt`） |
| 安全性质 → Assurance | 概念 | `docs/assurance.md`（L1–L4）、`docs/smuggling-evidence-levels.md`（E1–E4）、`docs/trusted-base.md` | 等级是分类，不是定理；CI 中的审计脚本检查清单与源码一致 |
| 真实实现 → 模型 | 待证（外部义务 O5、O6、O9） | `docs/smuggling-core-v1.md` 第 5 节、`docs/modeling-gaps.md` | 读方契约、前端解码、profile 覆盖真实行为 |

## 3. 冻结的部分

| 研究线 | 冻结清单 | 检查 |
| --- | --- | --- |
| Profile v1 | `docs/profile-v1-freeze.txt` | `scripts/check-profile-v1.py` |
| Profile v2 | `docs/profile-v2-freeze.txt` | `scripts/check-profile-v2.py` |
| SD v1.0 | `docs/smuggling-candidates-frozen.txt`，接口指纹在 `docs/smuggling-core-v1.md` | `scripts/check-sd.sh`、`scripts/sd-core.py --check` |
| 旧证明迁移 | `docs/legacy-statements.txt` | `scripts/check-legacy.sh` |
| IP v1.0 | `docs/ip-v1-freeze.txt`（54 个 `theories/IP*.v` 的字节哈希、1139 条结论名单） | `scripts/check-ip.sh`（调用 `scripts/ip-freeze.py`） |
| IL v1.0 | `docs/il-v1-freeze.txt`（28 个核心定义与 `theories/ILConsolidate.v` 的 28 条主定理陈述，沿 IL 定义传递展开，283 段文本的 SHA-256；证明不冻结） | `scripts/check-il.sh`（调用 `scripts/il-freeze.py`） |
| EV 协议（v1、v2、v3）、事实基准（含外部知识基准）、对照、逐条来源、主张、定理范围、修复条目与贡献、各轮次的主张快照与已冻结的评价轮次 | `evidence/ev/freeze.json` | `scripts/check-ev.py` |

冻结的定义只增不改。DA 与 ES 都在 SD v1.0 之上新增结论，没有改动冻结定义（`check-da.sh`、`check-es.sh` 会再跑一次 `sd-freeze.py --check`）。IP v1.0 的冻结比定义冻结更严：`theories/IP*.v` 的任何字节改变或新增 IP 文件都会让 `check-ip.sh` 失败，只能经 `scripts/ip-freeze.py --write` 有意解冻。

## 4. 代码层证明的位置

代码层证明按实现组织，原则见 [`implementations/README.md`](../implementations/README.md)：

| 实现 | 目录 | 连接到 |
| --- | --- | --- |
| nginx 1.31.10 | `implementations/nginx/`（`model/` 纯模型、`proofs/` 14 个 VST 单元、`bridge/` 桥接与实现精化） | `theories/` 中 nginx 的函数模型；来源记录在 [`nginx-port.md`](nginx-port.md) |
| HAProxy 3.5.0 | `implementations/haproxy/` | chunk、Content-Length 与主解析器的一部分 |
| curl 8.24.0 | `implementations/curl/` | 数字解析、Content-Length、`Curl_verify_header`、chunk 解码器 |

nginx 的纯模型只有一份源文件，同时供 VST 证明与主理论使用，所以 VST 结论里的模型与桥接前提里的模型是同一个定义。
