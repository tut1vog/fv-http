# 核心定理索引

本文索引主要结论。早期公共抽象与候选比较的逐阶段定理见[整理前的索引](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/theorems.md)。每条都是关于模型的定理；它们推到真实程序时的等级见 [`assurance.md`](assurance.md)，前提的性质见 [`limitations.md`](limitations.md)，研究线之间的关系见 [`architecture.md`](architecture.md)。

- `theories/` 与 `implementations/nginx/bridge/` 不含 `Admitted`，不依赖公理（`scripts/check-assumptions.sh`、`check-sd.sh`、`check-da.sh`、`check-es.sh`、`check-ip.sh`、`check-ps.sh` 逐条 `Print Assumptions`）。
- 表中每个 `模块.名字` 由 `scripts/check-readme-theorems.py` 在 CI 中核对：名字必须在该模块中有定义。附录 A 的 `coq` 代码块与 README、[`results.md`](results.md) 中的陈述，由同一脚本与源码逐条比对。
- 「条件」一列写定理的实质前提。写「—」的是无前提的结论或具体实例；完整陈述以源码为准。

<!-- BEGIN entry theorems-lines -->
## 1. HTTP/1.1 主规范与参考语义

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Main.spec_sound` | 可执行解析器的输出都在 RFC 关系 `Allowed` 内 | profile 不打开「字段名与冒号间空白」决策点 |
| `Main.spec_complete` | profile 关系 `Req` 接受的请求，可执行解析器也接受，切出的位置相同，请求在 `req_sim` 意义下相同 | — |
| `Ambiguity.allowed_accept_iff` | 接受分支上，`Allowed` 恰好是所有 RFC profile 的并 | — |
| `Ambiguity.req_unique` | 同一输入上任何两个 profile 切出的边界相同 | — |
| `Stream.stream_comparable` | 一条连接上任何两个 profile 切出的请求序列可比：其中一个是另一个的前缀 | — |
| `Response.resp_unique` | 响应方向同上 | — |
| `H1Ser.no_smuggling_through_proxy` | 经 RFC 代理转发后，任何后端恰好读出一个请求，方法、目标、内容一致 | 转发结果可序列化 |

## 2. Profile v1 与 v2（冻结）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ProfileV1.profile_v1_baseline` | v1 的五个基线命题：辨识、代数、覆盖、抽象、限制 | 冻结，见 `profile-v1.md` |
| `ProfileV2.profile_v2_baseline` | v2 的七个基线命题：分解、抽象、可实现、契约、序、选择、限制 | 冻结，见 `profile-research-summary.md` 第 2 节 |
| `ProfileV2Life.v2_lifecycle_baseline` | 经 EA3 的 v2 生命周期命题 | 冻结 |
| `Candidates.inference_sound` | 候选 profile 推断可靠 | 观察来自模型 oracle |
| `Limits.finite_observation_insufficient` | 有限观测一般不能恢复完整实现语义 | — |
| `BestApprox.least_upper_computed` | 最小接受上界可计算 | `UpperRepresented` |
| `UpperEvidence.consistency_not_coverage` | 观测一致不推出覆盖 | — |
| `CoreResidual.extended_iff` | v1 无法表达的实现，在有限残差证据下可扩展表示 | 残差落在有限类别中 |
| `ExtLifecycle.ext_life_secure` | 扩展 profile 的生命周期安全 | 扩展契约；残差读取器良构、相容 |
| `StructOrder.minimal_not_least` | 结构化最优参考不一定唯一存在 | — |
| `StructSelect.fin_least_iff` | 有限类中最优候选可认证 | 比较证书正确（`CertOK`） |
| `BlindCompare.hap_accept_bound_false` | 某些前提在全部输入上不可满足，说明无条件保证不可得 | — |

## 3. 实现函数模型与代码层证明

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxReqLine.ngx_reqline_refines`、`NgxHeaders.ngx_headers_refines`、`NgxChunked.ngx_refines` | nginx 请求行、头部、chunked 的函数模型与 profile 关系精确对应 | nginx 对应的 profile 档 |
| `NgxChunked.nginx_rfc_agree` | nginx chunked 与 RFC chunked 在可接受输入上一致 | — |
| `HapHeaders.hap_headers_refines`、`HapChunked.hap_chunked_refines`、`HapReq.hap_req_agree` | HAProxy 函数模型对 profile 精化 | — |
| `LlhttpReq.node_req_agree`、`PingoraReq.pg_default_agree` | Node.js（llhttp）、Pingora 同上 | — |
| `BridgeReqLine`、`BridgeHeaders`、`BridgeChunked`、`BridgeHost`、`BridgePrh.prh_bridge`、`BridgeStatusLine.status_bridge` | nginx 的 C 函数（VST 证明）计算的就是函数模型 | VST 证明中的被调方合同假设（3 条已链接，CL）；桥接在 Rocq 9.3 中检查，与 VST 合同的同一内核连接见下方 `Link.*`（七个单元） |
| `BridgeProxyRequest.create_request_bridge` | nginx 上游请求写出器（默认配置）的 C 代码计算 `Pair.ngx_fwd` | 同上 |
| `CallerCompose.callers_c_req`、`CallerCompose.callers_run_c_req` | 请求行、头部、请求体三个调用方状态机的组合等于整条流上的判定 `c_req` | 调用方状态机由 VST 合同模拟（同一份纯模型） |
| `CallerHandoff.unified_c_req`、`CallerHandoff.unified_model` | 三个调用方按 nginx 的交接接起来（头部从请求行结束处、sw_start 开始；请求体从头部结束的 LF 之后开始），在它们读到的字节流上 `c_req` 接受同一请求 | 交接两端由 VST 定理给出；单元间字段对应与初始化仍是前提（`impl-closure.md` CH 节） |
| `LinkChunked.body_parse_chunked_caller_env`、`LinkHost.body_validate_host_caller_env`、`LinkHeader.parse_header_line_linked`、`LinkHeader.body_parse_header_line_caller_env`、`LinkReqLine.body_parse_caller_env`、`LinkReadHeader.body_read_shared_env`、`LinkReadHeaderB.body_read_header_shared_env`、`LinkReadHeaderB.body_process_headers_shared_env`、`LinkAlloc.alloc_link`、`LinkAlloc.body_alloc_shared_env`、`LinkReqLine.body_parse_shared_env`、`LinkHost.body_validate_host_shared_env`、`LinkHeader.body_parse_header_line_shared_env`、`LinkChunked.body_parse_chunked_shared_env`、`LinkChunked.body_chunked_filter_shared_env` | 七条调用边上，被调方的 C 函数体满足调用方证明所假设的合同（`funspec_sub` 或同一合同）；`LinkChunked`、`LinkHost`、`LinkReqLine`、`LinkHeader` 四条在调用方的复合类型环境中成立，`LinkReadHeader`、`LinkReadHeaderB`、`LinkAlloc` 在包含两个单元环境的共享环境 `ShimEnv` 中成立，调用方函数体也搬到了这个环境（`body_process_line_shared_env`、`body_process_headers_shared_env`）（链接等级 L2）。`LinkReadHeader` 把被调方的 `rec` 按每次调用实例化，`rd_of` 证明被调方的后置条件经事件翻译正是调用方的 `RD`；`LinkReadHeaderB` 对头部处理单元做同样的事（`R w`：终止事件前是请求其余部分，之后是连接字段、事件标志与日志），`RdRes.rd_res` 给出调用方的 `read_ok`；CL2-09 的 `*_shared_env` 把七条边的被调方函数体与三个调用方函数体都放进同一个环境 `ShimEnv`；`LinkAlloc` 在扩充后的 `REQ`（`brest_at`、`aux_at`）与 `CONF` 的实例 `ACONF` 上逐情形对应 alloc 的后置条件 | 程序级链接（L3）未做；`LinkChunked`、`LinkReqLine`、`LinkHeader`、`LinkReadHeader` 依赖统一布局 `ngx_http_shim.h`（UL），它与真实 nginx 的对应是可信基；`LinkReadHeader`、`LinkReadHeaderB` 的被调方被调合同（`Gl`）、`CONF` 与 `RF`/`RX` 的初始化仍是假设；`LinkAlloc` 的 `ACONF` 与 `RCONF` 的合成、被调方的被调合同仍是假设；其余 1 条边（CL08b）见 `contract-links.tsv` |
| `LinkStrlow.strlow_linked`、`LinkHl.hl_linked`、`Verif_hl.body_ngx_http_process_header_line` | MC：主路径合同闭合。`validate_host` 的 `Gprog` 中 `ngx_strlow` 的合同、`process_connection` 的 `Gprog` 中 `ngx_http_process_header_line` 的合同，在各自单元的同一环境中有函数体证明（后者从 fv-nginx 原样迁移），被调函数不再调用其他函数 | 主路径其余 16 条被调合同仍是假设（`main-links.tsv`、[`main-contracts.md`](main-contracts.md)） |
| `LinkStrcasestrn.body_strcasestrn_caller_env`、`LinkStrncasecmp.body_strncasecmp_caller_env`、`LinkStrncasecmpPcr.body_strncasecmp_pcr_env`、`StrncasecmpAdaptPcr.strncasecmp_pcr_sub` | MC04/MC05：`ngx_strcasestrn`（`process_connection`）与 `ngx_strncasecmp`（`process_request_header`、`proxy_create_request`）的函数体在调用方的复合类型环境中满足调用方合同；`ngx_strncasecmp` 的两种调用方形式（`"chunked"`、`"HEAD"`）都由同一份通用合同经 `funspec_sub` 推出，后者为本仓库新写 | 主路径其余 13 条被调合同仍是假设（`main-links.tsv`、[`main-contracts.md`](main-contracts.md)） |
| `MainLinks.main_links`、`MainLinks.nginx_c_no_smuggle_mc` | MC09：5 条闭合在端到端定理的同内核构建中陈述，并核对函数体证明针对的 funspec 就是 `Link.code_contracts` 所用 `Gprog` 的条目；`nginx_c_no_smuggle_mc` 是 `nginx_c_no_smuggle` 与它们的合取，公理经 `Audit.v` 审计 | 合取而非程序级链接：VST 的 `semax_func` 未在合并后的程序上实例化（[`vst-link.md`](vst-link.md)） |
| `SatParseLine.rl_pre_sat`、`SatE2E.rl_call_sat`、`SatE2E.nginx_c_sat_mem` | SAT：`ngx_http_parse_request_line` 合同的**完整**前置条件（直接从 funspec 读出，含 PROP、参数、全局量与 SEP）在真实内存中可满足：对每个长度小于 `2^64 - 1` 的字节串，在 `Link.rl_call` 的同一调用实例（`pos = 0`、新请求、`cap = |s| + 1`）上，有一个见证 Clight 程序的初始内存，在每个步数层级都满足前置条件（SAT-B）；端到端内核中对决策缓冲区 `xw` 实例化 | 见证程序的对象是静态变量（份额 `Ews`），不说明 nginx 运行到调用点时的内存就是它（SAT-C，留给 EX/L3）；其余六个单元未做（[`sat.md`](sat.md)） |
| `ExParseLine.ex_safe`、`ExE2E.nginx_c_exec_rl` | EX：请求行解析器的 Clight 函数体在一个经 VST 验证的整程序（`semax_prog`）中执行：程序由 SAT 的见证对象、单元原样的 `f_ngx_http_parse_request_line` 和调用它的 `main` 组成，`main` 检查返回码、`b->pos`、`r->state` 等于模型，否则卡死；实例化 VST 的可靠性定理，从 `Genv.init_mem` 给出的初始内存本身起任意步数安全（`VstInitSafe` 保留了 VST 顶层陈述丢掉的初始内存等式）；端到端内核中对决策缓冲区 `xw` 实例化 | 前提 `tcb.ec_mem_sub`（VST 顶层定理的假设）；终止性未证；对象是静态变量、调用方是 `main` 而不是 nginx；主定理的结论仍不由执行推出（[`ex.md`](ex.md)） |
| `ExRefine.reach_entry`、`ExRefine.entry_witness`、`ExRefine.parser_return_correct`、`ExRefine.parser_rc`、`ExE2E.nginx_c_exec_rl_ret` | EX-II：请求行解析器的显式执行精化。Clight_core 的多步关系上，初始状态经三步到达解析器入口（内存不变，实参与缓冲区即 SAT 的见证）；从初始状态可达的任何正常返回，返回值是 `Vlong (Int64.repr (r_rc))`（有符号读出即模型返回码），返回时内存中 `b->pos`、`r->state` 等于模型；端到端内核中对 `xw`、`rw` 实例化 | 部分正确性：不证明解析器会返回（终止性未证）；请求对象的其余字段未逐一检查；前提同上；新增 VST 公理 `Clight_core.ef_deterministic_fun`（[`ex.md`](ex.md)） |
| `LinkProgReqLine.prog_link_reqline`、`LinkProgHeader.prog_link_header`、`LinkProgChunked.prog_link_CL05` 与各边的 `prog_link_CLxx`；`LinkProgReqLine.ul06_clash_detected` | CompCert 的 Clight 链接接受 8 条调用边上调用方与被调方的程序（请求行组 5 个、头部组 4 个整体可链接），即同名全局定义相容、不引用对方私有符号、同名结构体相同；UL06 修正前的 `read_request_header` 副本与调用方链接失败 | 只是 L3 的前提，不是程序级验证；不说明合同可满足（CL2-03） |
| `SatReqLine.glob_wit_reqline`、`SatHeader.glob_wit_header` | 链接后程序全部全局变量的初始值（`globvars2pred`）推出 CL03、CL06、CL07a、CL04、CL07b 调用点处前置条件的全局部分（CL07b 的 `ngx_rrh_fmt_closed` 除外）（请求行的 `GLOB` 与 `read_request_header` 的格式串；`parse_header_line` 的 `lowcase` 表、"HTTP" 与头部处理的 6 个日志格式串），逐字节等于 C 初始化 | 只覆盖全局部分；外部全局量、经指针交给的对象、抽象谓词未覆盖（`sat-matrix.tsv`） |
| `LinkReqLine.reqline_layout` | 统一 shim 中 `ngx_http_request_t`、`ngx_buf_t` 的 CompCert 布局（大小、对齐、30 个字段偏移）在调用方与解析器两个环境中相同 | 是 shim 的布局，不是 nginx 的 |
| `ImplDecide.c_req_refines` | 实现层判定 `c_req` 精化模型判定 | — |
| `ImplConn.csim`、`ImplConn.creach_jreach` | nginx 实现层连接状态机单步模拟到链模型 `JStep` | — |
| `Link.code_contracts`、`Link.rl_call`、`Link.host_call`、`Link.hdr_call`、`Link.hdr_calls`、`Link.chk_call`、`Link.prh_call`、`Link.pcr_call`、`Link.conn_call`（`implementations/nginx/e2e/`，Rocq 9.1.1 单一内核） | 七个 VST 单元与主定理的全部依赖在同一次编译的 `model/` 上检查：七条 `semax_body` 原样成立；决策函数对模型函数的每类调用都是某个已证合同的实例，前置条件的 PROP 部分成立，合同的结果就是决策用的值（PROP 与返回值由 Ltac 从 funspec 对象读出，不复写合同）；`validate_host` 返回 `NGX_DECLINED` 当且仅当 fv-http 的 `validate_host` 拒绝；头部循环可能到达的每个位置都在 `parse_header_line` 合同范围内 | 主机名短于 `SIZE_MAX`；头部与 chunked 调用要求缓冲区非空；`process_request_header` 的配置前提（虚拟主机、日志）与 `create_request` 的前置条件不在调用点上检查；空间部分（SEP）只对请求行构造（下方 SAT）；见 [`vst-link.md`](vst-link.md) |

HAProxy、curl 的代码层结论以 VST 证明单元的形式在 `implementations/haproxy/`、`implementations/curl/`，尚未桥接到函数模型（[`limitations.md`](limitations.md) 第 2 节）。

## 4. 组合与端到端

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Refine.compose` | 前端写出类 `F` 包含在后端已证忠实的写出类 `W` 中时，前端加后端不走私 | `F ⊆ W`；`gamma W be` |
| `Pair.pair_ngx_ngx`、`Pair.pair_ngx_hap`、`Pair.pair_hap_ngx` | 后端读出的请求序列是前端转发序列的前缀 | 前端写出满足 `ngx_front`/`hap_front` |
| `Pair.ngx_fwd_is_qser`、`ReqFwd.qser_roundtrip` | nginx 写出是通用发送器的输出；严格接收方原样读回 | Host 合法；分片拼回原文 |
| `Waf.waf_no_bypass` | 后端读出的是 WAF 检查过的请求序列的前缀，每条都通过规则 | 前端写出类上后端忠实（`faithful_on`）；WAF 看到全部字节 |
| `DownOrder.ngx_h3_downgrade`、`DownOrder.h2f_h1_identity` | H2/H3 → H1 降级：写出合法、与提交一一对应、顺序与身份保持 | nginx 翻译模型；不提前转发 |
| `XSpec.h1_xsecure`、`XSpec.h2_xsecure`、`XSpec.h3_xsecure` | 每个可达链状态都安全 | Host 合法、分片拼回、后端读方忠实且前缀稳定 |
| `SFChain.h2_chain_store_forward`、`SFChain.h3_chain_store_forward` | 存储转发链上的同一结论 | 同上 |
| `ImplSecure.impl_chain_secure`、`ImplSecure.impl_no_smuggle` | `ChainSecure1` 与不走私传递到 nginx 实现状态机 | 后端是 RFC 读者；`AllFwdable` |
| `Link.nginx_c_no_smuggle`、`Joint.nginx_c_sat`（`implementations/nginx/e2e/`） | 一个证明项同时引用七条 VST 定理、调用覆盖与 `impl_no_smuggle`；`impl_sat` 的同一次运行上，主定理的前提与结论和这次运行中每次已证 C 函数调用（请求行、头部循环每一次、`process_request_header`、上游写出）的合同前提同时成立 | 是合取：主定理的结论不是由 VST 定理推出的（VST 的可靠性定理没有实例化到 Clight 执行）；调用顺序仍是人工核对；PROP 部分；见 [`vst-link.md`](vst-link.md) 第 5 节 |
| `ImplScope.impl_chain_secure_scoped`、`ImplPool.pool_isolation` | 同上，限定作用域；连接池中每条上游连接读出的请求都来自某条客户端连接上实际收到的请求 | Host 合法、分片拼回、实现上限与作用域 |
| `ImplRI.guarded_xsafe` | 请求与响应交换：加守卫的 nginx 交换在每个可达状态上安全 | Host 合法、分片拼回；守卫拒绝覆盖域外的响应 |

## 5. 请求走私定义 SD v1.0（冻结）

完整的 38 条清单与适用域在 [`smuggling-core-v1.md`](smuggling-core-v1.md) 第 2 节，由 `scripts/sd-core.py --check` 检查。这里只列主干。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SDSpec.smuggling_iff` | 报文违反 ⇔ 不满足冻结的 K3 定义 | 良构 H1 跳（`UWF`、`DWF`、`InRange`） |
| `SDConsolidate.h1_msg_boundary` | 良构 H1 上 K3 违反 ⇔ `BoundaryViolation`：新定义是保守扩展 | 同上 |
| `SDCore.h1_smuggling_chain` | 良构 H1 链上，链级走私 ⇔ 存在一跳违反 K3 | 每跳良构 |
| `SDCore.no_smuggling_iff` | ¬`ChainSmuggling` ⇔ 每跳 ¬`BoundaryViolation` | — |
| `SDAudit.boundary_not_integrity` | 边界违反蕴含请求完整性违反 | — |
| `SDConsolidate.corruption_strict` | 反方向不成立：走私是完整性违反的真子类 | 具体反例 |
| `SDConsolidate.ri_general` | `RequestIntegrity` ⇔ `Exclusive` ∧ `E2EExclusive` ∧ `CommitSemIntegrity` | — |
| `SDConsolidate.norm_not_sem`、`SDConsolidate.sem_not_norm` | 规范化保持与字段语义保持互不蕴含 | 具体反例 |
| `SDCore.ci3_not_life`、`SDCore.life_not_ci3` | 三跳完整性与生命周期互不蕴含 | 具体反例 |
| `SDCoreJoint.h2_joint_full`、`SDCoreJoint.h3_joint_full` | 每个可达 H2/H3 联合执行满足 `ChainIntegrityFull` 且无链级走私 | 读写契约、`rt_ok`、中间节点与后端的 `HopSpec` |

## 6. 定义充分性 DA（DA01–DA80）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DACompare.dtoken_iff` | 「来源真实性 + 起点令牌唯一」等价于 SD 的 NoBV | 无额外前提 |
| `DACompare.dauth_nobv`、`DACompare.dunit_iff`、`DACompare.nobv_matched` | 「授权唯一」「逐单元授权」「事件匹配」推出或等价于 NoBV | 分别需 `PairCover`、`MaxAt`、`AnchorInj`；必要性有反例 |
| `DACompare.resource_not_si` | 「资源消费」推不出 SD：漏掉跨发送的接收 | 具体反例 |
| `DAAbs.evsafe_iff` | 独立事件表示上的 `EvSafe` 经 `alpha` 等价于 SD 载体上的 NoBV | 两个域条件，各自必要 |
| `DAH1.evsafe_k3`、`DAH1.nobv_k3` | H1 上 `EvSafe`、K3、NoBV 两两等价 | `UWF`、`DWF`、`InRange` |
| `DAH1.ev_roundtrip` | 良构 H1 配置与 `H1Rep` 历史之间的往返 | 同上 |
| `DAMux.msafe_iff`、`DAMux.evsafe_msafe` | 多路复用表示 `MSafe` ⇔ NoBV(`beta`)；H1 的 `EvSafe` 是特例 | 映射定律 |
| `DAMuxH23.h2_chain_msafe`、`DAMuxH23.h3_chain_msafe` | nginx H2/H3 链的可达状态都 `MSafe` | 继承联合执行的契约前提 |
| `DAH2Obs.h2_obs_adequate` | H2 路由读方上，观察足迹与贡献足迹给出相同判定 | `Routed` |
| `DAMuxEvent.obs_agree_iff` | 两种足迹判定一致的确切条件 | — |
| `DAH3Obs.h3_obs_equal` | H3 可达执行中读方标签就是独立的字节归属 | — |
| `DAExternal.bv_iff_readings` | `BoundaryViolation` ⇔ `Hidden` ∨ `Overread` ∨ `DupRead`（不用 SD 谓词写出的文献读法；穷尽、可单独出现、不互斥） | `WellAnchored`；排中律作为前提 |
| `DAExternal.core_readings`、`DAExternal.ext_readings` | ¬`HopSI` ⇔ `Hidden` ∨ `Overread`（文献核心候选）；¬`Exclusive` ⇔ `DupRead`（身份唯一性扩展） | 同上 |
| `DAExternal.readings_overlap` | 三种读法在同一跳上可以同时出现 | 具体见证 |

## 7. 执行语义 ES（ES01–ES350、ES-F01–ES-F08）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ESSim.es_sim` | 异步 FIFO 执行被同步执行模拟（不假设模拟关系） | — |
| `ESCore.es_h2_boundary` | 未排空的异步状态上 `ChainBoundary` 与 ¬`ChainSmuggling` 成立 | SD 联合执行的前提 |
| `ESTrace.es_async_integrity` | 有限未完成执行的生命周期完整性 | — |
| `ESChainAsync.es_h2_async`、`ESChainAsync.es_h3_async` | `ChainIntegrityFull` 与 ¬`ChainSmuggling` 绑定到同一次异步执行的历史 | 同上 |
| `ESAbort.es_x_received` | 部分写入后中止：后端只收到完整写出的请求 | — |
| `ESAbortChain.es_h2_xboundary`、`ESAbortChain.es_h2_xintegrity` | 部分写入、关闭下的边界安全与显式终态完整性 | 语句中没有新增前提 |
| `ESCloseChain.es_h2_yfull` | 关闭执行上 `CommitCover`，写出投影上 `ChainIntegrityFull` | 含中止的完整轨迹上原定义不成立，定理如实说明 |
| `ESRetry.es_attempt_amo`、`ESRetry.es_safe_logical_amo` | 每尝试至多一次总成立；每逻辑请求至多一次在 `SafeRetry` 下成立 | 重试授权 |
| `ESRetryConc.es_z_sd_boundary` | 具体重试执行的每条连接满足 SD 边界完整性 | 读方合同（`faithful_tr`、`MsgFaithful`） |
| `ESRetryConc.es_z_safe` | `SafeRetry` 授权的具体执行每逻辑请求至多一次 | 同上 |
| `ESRetryWitness2.i_dup` | 每条连接都边界完整时，任意重试仍可重复提交：重复提交不是走私 | 具体实例 |
| `ESRetryWitness2.i_unobservable` | `SafeRetry` 不能由前端可观察的部分判定 | 具体实例 |
| `ESObs.ks_sound`、`ESObs.ks_maximal` | 观察层级上的保守策略 `KS` 可靠，并包含每个可靠的观察策略 | — |
| `ESObsWitness.no_exact_below_o3` | O2 及以下没有观察策略与 `SafeRetry` 处处一致 | 具体实例 |
| `ESObsDec.es_ks_o0_o1` | 在每个可达历史上 `KS O0 = KS O1`：交付反馈不扩大可靠重试的范围 | 读方合同 |
| `ESObsDec.es_exec_o01`、`ESObsDec.es_exec_o2`、`ESObsDec.es_exec_o3` | 每个观察层级上 `KS` 在可达决定点上由 `bool` 程序精确实现 | O0/O1：读方合同；O2：再加 `AccAll`；O3：无 |
| `ESObsDecWitness.kd_o2_incomplete`、`ESObsDecWitness.kd2_needs_acc` | 只读最终交付数的 `KD O2` 不完备；无条件删除 `AccAll` 时 O2 的完备性不成立（是否最弱待研究） | 具体实例 |
| `ESObsDec.es_amo_iff`、`ESObsDec.es_amo_ks` | 读方接受完整请求时，AMO 可靠的策略在其授权执行上只在 `SafeRetry` 允许时重试，并包含于 `KS` | 读方合同、`AccAll`、`HP` |
| `ESObsDecWitness.amo_not_safe` | 读方从不接受时，任意策略都 AMO 可靠，`KS` 不是 AMO 意义下最大的 | 具体实例 |
| `ESReach.exec_exactrep`、`ESReach.exec_h1rep`、`ESReach.exec_evsafe` | 每次执行的观察历史中第 j 条消息恰好是第 j 次写入（`ExactRep`），因而在 `H1Rep` 中且 `EvSafe` | 读方合同、`MsgFaithful`、不写空请求；不需要头部合同 |
| `ESReach.contract_layer`、`ESReach.ulp_uniform` | 满足合同的实例（并集）产生的历史恰好是 `ExactRep`，单个固定合同实例只到达其子集；一个固定的满足合同的实例到达全部 `ExactRep` 历史 | 无（实例与合同都是定理） |
| `ESReach.h1rep_layer` | `H1Rep` 恰好是一个固定的无合同读方、配置良构的执行产生的历史 | 无 |
| `ESReachWitness.exact_strict`、`ESReachWitness.refexact_not_exact`、`ESReachWitness.rfc_strict` | `ExactRep ⊊ H1Rep`（截断、跨写入、跳过写入）；逐条 `RefExact` 不蕴含合同可达；RFC 参考模型可达的历史严格在 `ExactRep` 之内 | 具体实例 |
| `ESPool.es_pinv`、`ESPool.es_proj_exec`、`ESPool.es_ids` | 连接池每个可达状态上：分配单射、连接隔离、生命周期合法、提交记录准确；每条连接的投影是合法单连接执行 | 无 |
| `ESPool.compose_provenance`、`ESPool.compose_amo` | `LocalBoundary ∧ Isolation ∧ LogOK ⇒ GlobalProvenance`；`AssignIntegrity ∧ LogOK ⇒ GlobalAMO`（`LocalBoundary` 是按位置的请求语义前缀，不是 SD 边界完整性；`LogOK` 充分但不是各自最弱，见 `ESRes` 一行） | 无（任意状态） |
| `ESPool.es_pool_safe`、`ESPool.es_pool_sd` | 连接池每个可达状态有全局来源与至多一次；每条连接 `SmugglingFree` | 读方合同（`es_pool_sd` 再加 `MsgFaithful`、不写空请求） |
| `ESPoolWitness.w_assign`、`ESPoolWitness.w_isolation`、`ESPoolWitness.w_local`、`ESPoolWitness.w_lifecycle` | 逐连接安全推不出连接池安全；组合定理的三个前提各自必要，生命周期完整性不必要 | 具体实例 |
| `ESRes.compose_provenance_sound`、`ESRes.compose_amo_unique`、`ESRes.logok_split` | `LogOK` 拆成可靠、完整、不重复；全局来源只用可靠，至多一次只用不重复 | 无（任意状态） |
| `ESResWitness.w_sound`、`ESResWitness.w_unique`、`ESResWitness.w_complete` | 去掉可靠则来源不成立，去掉不重复则至多一次不成立，去掉完整两者仍成立 | 具体实例 |
| `ESResWitness.w_sd_not_prov`、`ESRes.es_pool_system` | 逐连接 `SmugglingFree` 加隔离、分配单射、准确日志仍推不出全局来源（可达反例）；读方合同下 SD、`LocalBoundary`、来源与至多一次在每个可达状态上同时成立 | 反例：只满足 `MsgFaithful` 的读方；定理：读方合同、`MsgFaithful`、不写空请求 |
| `ESRes.res_sim_step`、`ESRes.res_refines` | 只保存 `N` 个槽位的资源模型的每一步由逻辑连接池模拟（清除为零步），对任意对应的 ghost 状态成立 | 无 |
| `ESRes.res_owner`、`ESRes.res_lifecycle`、`ESRes.res_gen_isolation`、`ESRes.res_gen_log`、`ESRes.res_ids` | 槽位中的连接有唯一逻辑所有者；代次小于计数器；槽位状态是从初态开始的执行；当前代的日志恰好是它自己的提交；（槽位，代次，序号）唯一确定提交 | 无 |
| `ESRes.res_safe`、`ESRes.res_sd` | 每个可达资源状态满足运行态上的来源 `RProv`、至多一次 `RAMO`、身份 `RIds`；槽位中的连接 `SmugglingFree` | 读方合同（`res_sd` 再加 `MsgFaithful`、不写空请求） |
| `ESResWitness.cap1_generations`、`ESResWitness.two_slots`、`ESResWitness.w_stale` | 容量 1 的两代连续运行；两槽交错运行；复用槽位不清除旧状态的管理器到达违反 `RProv` 的状态 | 具体实例 |
| `ESPool.single_embed`、`ESPoolWitness.two_conns` | 单连接执行是一条连接的连接池运行；两条连接交错、提交顺序与请求顺序相反的可达运行 | 无中止 |
| `ESReach.da_to_es`、`ESReach.es_to_da`、`ESReachWitness.h1rep_unsafe` | 历史性质在 DA 与执行之间恰好在 `ExactRep` 上双向迁移；不安全的 `H1Rep` 历史只由不满足合同的读方产生 | 读方合同（`da_to_es`） |

| `ESShare.share_fwdsim`、`ESShare.share_pool`、`ESShare.share_single` | 客户端共享模型被连接池多步模拟，可达状态的像可达；单客户端时派发顺序等于提交顺序 | 无 |
| `ESShare.share_inv`、`ESShare.share_ids`、`ESShare.cidx_inj` | 派发唯一、有来源、每个客户端内 FIFO、连接内按派发顺序；（客户端，客户端内序号）唯一确定提交 | 无（相对 `PInv` 归纳） |
| `ESShare.share_prov`、`ESShare.share_origin_fun`、`ESShare.share_client_unique`、`ESShare.share_amo` | 每个后端提交恰有一个来源，属于唯一客户端，读到的请求与该客户端自己的请求相关；一个来源只对应一个提交 | `share_prov`：读方合同 |
| `ESShare.share_lifecycle`、`ESShare.share_proj` | 持久连接的存活、占用、在途、等待；每个已分配请求已提交或在途；投影合法 | 无 |
| `ESShare.pool_logmono`、`ESShare.share_client_order`、`ESShareWitness.cross_conn_inversion` | 同一连接上提交按连接内顺序记录；同一客户端同一连接上按客户端顺序完成；跨连接可以反序 | 无；反例为具体实例 |
| `ESShareWitness.shared_persistent` | 一条连接先后承载两个客户端的请求，后提交的客户端先完成，来源各归其主 | 具体实例 |
| `ESUnify.unify_res`、`ESUnify.unify_share`、`ESUnify.unify_paths` | 共享客户端加有限槽位的统一模型被资源模型（函数 `aR`）和共享模型（关系 `RS`）多步模拟；两条复合路径到连接池 | 无 |
| `ESUnify.unify_obs`、`ESUnify.unify_obs_full` | 两条路径在请求序列、计数、后端提交的请求上相容；再加每条提交归属的派发来源（后端请求提交的来源归属，不是响应归属） | `unify_obs_full`：读方合同 |
| `ESUnify.unify_safe`、`ESUnify.unify_ids`、`ESUnify.unify_classes` | 每条提交有派发来源与客户端、读到的请求相关；没有提交被回答两次；（槽位，代次，序号）唯一；完整身份链；分类不变量族 | 读方合同 |
| `ESUnify.unify_sd`、`ESUnify.unify_gen_isolation`、`ESUnify.unify_lifecycle`、`ESUnify.unify_dispatch` | 槽位中的连接 `SmugglingFree`、是合法执行、生命周期合法；派发每客户端 FIFO 且不重复 | `unify_sd`：读方合同、`MsgFaithful`、不写空请求 |
| `ESUnify.unify_client_order`、`ESUnifyWitness.unify_cross_slot` | 同一客户端在同一（槽位，代次）上按客户端顺序提交；不同槽位可以反序 | 无；反例为具体实例 |
| `ESUnifyWitness.unify_multi_gen` | 一个槽位、两个客户端、两个代次的运行 | 具体实例 |
| `ESResp.resp_owner` | 交给客户端 c 的响应恰对应一个请求，且该请求由 c 发出（`DeliveredTo d c ⇒ ∃! p, Corresponds d p ∧ ReqOrigin p c`） | 无 |
| `ESResp.resp_src`、`ESResp.resp_commit` | 响应对应的请求是同一（槽位，代次，序号）上后端提交的来源；该提交读到的请求与交付目标的请求相关 | 读方合同 |
| `ESResp.resp_final_unique`、`ESResp.resp_exchange_shape`、`ESResp.resp_order` | 一个请求至多一个最终响应；最终响应之后没有同一请求的交付；同一（槽位，代次）上按请求顺序交付 | 无 |
| `ESResp.unify_gen_order` | 同一槽位上后代次的提交在前代次之后 | 无 |
| `ESResp.resp_proj`、`ESResp.resp_unify_reach`、`ESResp.resp_trace`、`ESResp.resp_release_not_final` | 隐藏响应步骤的观察模拟到统一模型，请求方向结论保持；释放连接不完成响应 | 无 |
| `ESRespWitness.resp_multi`、`ESRespWitness.resp_cross_slot` | 两个客户端、中间响应、释放早于最终响应、未完成请求；跨槽位交付反序 | 具体实例 |
| `ESGen.gen_proj`、`ESGen.ginv` | 加入后端生成步骤的模型观察模拟到响应模型；生成记录与读位置的不变量 | 无 |
| `ESGen.gen_src`、`ESGen.gen_queue` | 每个交付的响应恰有一个生成它的请求（后端记录给出）；生成来源与前端队列给出的对应一致 | 读方合同、报文合同 |
| `ESGen.gen_e2e`、`ESGen.gen_e2e_full`、`ESGen.gen_owned` | 交给客户端 c 的响应恰有一个生成来源请求，且该请求由 c 发出（`Delivered e c ⇒ ∃! p, GeneratedFor e p ∧ Origin p c`）；经 INV-IV 的复合得到 | 读方合同、报文合同 |
| `ESGenWitness.gen_full_run` | 中间与最终响应都由后端生成并交付给发出请求的客户端，另一请求未完成 | 具体实例 |
| `ESBytes.bytes_proj`、`ESBytes.bytes_resp_proj`、`ESBytes.bread_enabled` | 字节层执行观察模拟到生成模型与响应模型；前端能执行的读取总是生成模型的读取 | 无 |
| `ESBytes.binv`、`ESBytes.bread_exact`、`ESBytes.bread_fin` | 未读字节恰是已生成未读响应的写入；一次读取恰好消耗读位置上响应的写入并读回它（到 `eqv`），按解析结果更新队列与抽象模型一致 | 读方分帧合同、上下文一致、请求读方合同 |
| `ESBytes.bytes_unread`、`ESBytes.bytes_tiling`、`ESBytes.bytes_owned` | 槽位字节流按响应切成首尾相接的区间，每个位置唯一属于一个已生成响应；未读字节从读位置那个响应的区间起点开始 | 同上；合格写入非空 |
| `ESBytes.bytes_queue`、`ESBytes.bytes_e2e`、`ESBytes.bytes_e2e_full` | 生成来源与队列一致、端到端唯一归属、完整链在字节层成立，交付的解析结果与生成响应相关 | 同上 |
| `ESBytes.stop_no_read`、`ESBytes.stop_persist` | 读方说不再按 HTTP 读之后，该槽位不再读取，直到重新打开 | 无 |
| `ESBytesRFC.rfc_online`、`ESBytesRFC.resp_app`、`ESBytesRFC.rfc_read_written` | RFC 写方 `rser` 与参考读方 `spec_resp` 满足在线分帧合同：任意前缀上要么等待，要么读出所写响应并停在结尾；完整写入一定读出 | 写方合同 `rwok` |
| `ESBytesRFC.written_exchange`、`ESBytesRFC.written_spec_exchange`、`ESBytesRFC.exchange_fin`、`ImplRRCorr.rr_written` | 依次写出的中间响应与最终响应恰是 RFC `Exchange`，各客户端 profile 与 ImplRR 的交换读方都读回它们 | 写方合同；ImplRR：`ExchangeRefines` |
| `ESBytesRFC.rfc_tunnel_stops`、`ESBytesRFC.rfc_close_stops`、`ESBytesRFC.head_ctx_matters` | 101 与 “Connection: close” 之后读方停止；HEAD 的响应按 GET 读会吞掉下一个响应的字节 | 具体实例 |
| `ESBytesWitness.bytes_full_run`、`ESBytesWitness.w_partial` | RFC 字节下的完整运行：100 与 200，分两次刷出，切开的响应在补齐前读不出 | 具体实例 |
| `ImplRRCorr.rr_corr_owner`、`ImplRRCorr.rr_corr_partial` | nginx 响应路径（ImplRR）的交付满足同一对应：唯一归属、部分匹配 | ImplRR 的可达性 |
| `ESTerm.reader_stop_next`、`ESTerm.reader_keep_next`、`ESTerm.stop_iff`、`ESTerm.readctx_unique`、`ESTerm.reader_stop_next_reach` | 读方返回停止则下一状态停止，返回继续则不停止；可达状态上读取上下文唯一 | 无；`reach` 版本：读方合同、上下文一致 |
| `ESTerm.RdEof`、`ESTermRFC.online_not_eof`、`ESTerm.bread_cls_eof`、`ESTerm.bread_written_cls`、`ESTerm.cls_last` | 独立的 EOF 合同；分帧合同 `RdOnline` 推不出它；以关闭定界的响应只在后端关闭后读出、读走全部剩余字节、是连接上最后一个写入 | `RdEof`、读方合同、上下文一致 |
| `ESTermRFC.rfc_eof`、`ESTermRFC.rfc_cd_eof`、`ESTermRFC.rfc_cd_waits`、`ESTermRFC.rfc_conn_class`、`ESTermRFC.rfc_stop_scope`、`ESTermRFC.rfc_connect_stops` | RFC 读方满足 `RdEof`，以关闭定界的响应在关闭前等待；停止恰好是关闭或隧道，隧道恰好是 101 或对 CONNECT 的 2xx | 无 |
| `ESTerm.Drained`、`ESTerm.drained_run` | 后端已关闭且线上无字节时，在槽位重新打开前不再读取 | 无 |
| `ESLife.blstat_spec`、`ESLife.blife_adv`、`ESLife.blife_run`、`ESLife.bterm_not_completed`、`ESLife.bterm_forever`、`ESLife.bdone_forever` | 请求生命周期（未派发、等待、部分、完成、终止）互斥完备，按 `INVOblig.ladv` 推进；终止的请求永不完成 | 无 |
| `ESLife.quiet_req`、`ESLife.quiet_bytes`、`ESLife.term_causes`、`ESLife.assoc_stable`、`ESLife.reopen_isolates` | 关闭、回收、EOF、刷出、写入不改变请求状态；只有停止读取与清除槽位终止请求；交付与派发记录不变；重开后旧连接上的请求都在终态 | 无 |
| `ESLife.done_e2e`、`ESLife.final_unique`、`ESLife.stop_residual` | 完成的请求恰有一个最终响应，从字节解析、为它生成、交给它的客户端；停止后的残留字节仍是 tiling，重开前不读 | 读方合同、上下文一致 `Hcx` |
| `ESTermRFC.hcx_of_ieq`、`ESTermRFC.ht_hcx`、`ESTermRFC.ht_hcx_ip`、`ESTermRFC.ht_done_e2e`、`ESTermRFC.exchange_conn_class`、`ImplRRCorr.rr_conn_class` | `Hcx` 由 IP 意图等价推出；完整 HTTP 实例中 `Hcx` 成立，`done_e2e` 无额外前提；ImplRR 交换读方对停止的判定与 RFC 读方一致 | ImplRR：`ExchangeRefines` |
| `ESTermWitness.ht_run_head`、`ESTermWitness.ht_run_close`、`ESTermWitness.ht_run_eof`、`ESTermWitness.ht_run_interim` | 完整 HTTP 字节运行：HEAD 加 GET 都完成；Connection: close 后第二个请求终止；提前 EOF 后请求在这条有限执行的终点仍在等待；两个中间响应后停止，请求终止而未完成 | 具体实例 |
| `ESJoint.joint_trace`、`ESJoint.joint_req_resp` | 一条字节层执行同时投影为请求方向与响应方向的历史，终点是同一状态的两个分量；请求方向的历史恰是响应方向历史中的请求事件 | 无 |
| `ESJoint.JId`、`ESJoint.id_exists`、`ESJoint.id_sub_unique`、`ESJoint.id_key_unique`、`ESJoint.id_commit`、`ESJoint.id_delivery`、`ESJoint.id_generated` | 提交 ↔ 派发位置 ↔（槽位，代次，序号）双向单射；后端提交、交付、生成的响应各自指向唯一的派发位置 | `id_generated`：`faithful_tr`、`accept_stable` |
| `ESJoint.jstat`、`ESJoint.jstat_req`、`ESJoint.jstat_resp`、`ESJoint.jstat_spec` | 提交的六状态投影：未提交与排队只看请求方向，派发后看派发位置的 `ESLife.blstat` | 无 |
| `ESJoint.joint_owner`、`ESJoint.joint_final_unique`、`ESJoint.queued_excl`、`ESJoint.dispatched_partition` | 每个交付恰属于一个已派发、由收件客户端发出的提交；至多一个最终响应；排队的提交没有派发、后端提交与交付；派发的提交恰处于等待、部分、完成、终止之一 | 无 |
| `ESJoint.jstat_adv`、`ESJoint.jstat_run`、`ESJoint.terminal_stays` | 每一步、每条运行中提交的状态按 `INVJoint.jadv` 推进；终态保持 | 无 |
| `ESJoint.quiet_close`、`ESJoint.close_bidir`、`ESJoint.wipe_bidir`、`ESJoint.stop_bidir`、`ESJoint.reopen_bidir` | 正常关闭不改变状态，关闭后重开前不再派发到该槽位；清除槽位恰好终止该槽位的未完成请求；读方停止使该槽位请求全部进入终态；重开后旧请求保持终态，新交付不属于旧请求 | 无 |
| `ESJoint.drained_never_done`、`ESJoint.idle_forever`、`ESJoint.idle_reach` | 后端关闭且线上无字节时，派发到该槽位而未完成的请求在任何不重开的有限延长中不完成；从任何状态都有一条无限执行（空刷出），所有状态不变 | 空输入不读出响应 |
| `ESJointWitness.jt_run_normal`、`ESJointWitness.jt_run_stopped`、`ESJointWitness.jt_run_eof` | 完整 HTTP：流水线中的完成、排队与未提交；读方停止后派发的请求从排队直接终止；提前 EOF 后请求在有限延长中不完成，并存在一条一直等待的无限执行 | 具体实例 |
| `ESJointMain.es180_joint`、`ESJointMain.ht_joint_main` | 每个可达状态满足 `INVJLife.JInv`；完成的提交的最终响应从字节解析、为它生成、交给发出它的客户端；每个后端提交有唯一身份；任何延续中状态单调；完整 HTTP 实例中合同全部已证 | `faithful_tr`、`accept_stable`、`RdOnline`、`Hcx`；HTTP 实例：无 |
| `ESMux.mstep`、`ESMux.run`、`ESMux.run_reach`、`ESMux.proj`、`ESMux.proj_app`、`ESMux.proj_order` | 多路复用抽象模型：流身份（槽位，代次，Stream ID），连接级与流级事件，整个连接池的一条标签轨迹，单流投影按轨迹顺序 | 无 |
| `ESMux.lstep`、`ESMux.terminal_no_step`、`ESMuxRFC.rfc_create`、`ESMuxRFC.rfc_sim`、`ESMuxRFC.rfc_terminal` | 流生命周期的合法迁移，终态无迁移；每个抽象迁移是 RFC 9113 第 5.1 节客户端状态机的一个迁移 | 无 |
| `ESMux.local_commute`、`INVMux.start_commute` | 不同流的流级事件可交换（同一终态、相同标签）；开流与不结束流的事件可交换 | `start_commute`：`MInv` |
| `ESMuxWitness.start_start_order`、`ESMuxWitness.final_enables_start`、`ESMuxWitness.close_disables` | 交换性的前提是必要的：两次开流交换后所有者不同；最终响应使被并发上限挡住的开流可执行；关闭连接使流级事件不可执行 | 具体实例 |
| `ESMuxWitness.mx_reverse`、`ESMuxWitness.mx_generation`、`ESMuxWitness.sid_not_identity` | 后提交的请求先完成且两个交付都给发出请求的客户端；关闭重置打开的流，重开后 Stream ID 被复用；可达状态中两个流同槽位同 Stream ID 而所有者不同 | 具体实例 |
| `ESMuxMain.es190_mux` | 任意有限交错执行：`MInv`、单流投影合法、最终响应恰在完成时交付一次、每个交付给所有者的客户端且在当前代次、提交状态按 `jadv` 推进 | 初态 |
| `ESMuxTerm.tstep`、`ESMuxTerm.tstep_core`、`ESMuxTerm.trun_core`、`ESMuxTerm.treach_core` | 终止模型：本地与远端重置、GOAWAY、断开、在途帧；核心只经 `ESMux` 步改变，ES190 的结论直接用于核心 | 无 |
| `ESMuxTerm.goaway_bound`、`ESMuxTerm.goaway_drains`、`ESMuxTerm.drain_no_start` | 后一个 GOAWAY 的界不超过前一个；GOAWAY 后连接排空；排空中不开新流 | 无 |
| `ESMuxTerm.late_no_delivery`、`ESMuxTerm.late_local` | 在途帧只更新连接级计数，核心、原因与 GOAWAY 记录不变，没有交付；只在本地重置后出现 | 无 |
| `ESMuxTermWitness.tw_resets`、`ESMuxTermWitness.tw_no_late_remote`、`ESMuxTermWitness.tw_goaway2`、`ESMuxTermWitness.tw_goaway_rejects`、`ESMuxTermWitness.tw_drop`、`ESMuxTermWitness.tw_drop_open`、`ESMuxTermWitness.tw_contradiction`、`ESMuxTermWitness.tw_unproc_needs_contract` | 多流重置（本地重置为可能已处理、拒绝为确定未处理、第三个流完成）；远端重置后无在途帧；连续 GOAWAY 界下降、界内流完成；上升的界与排空中开流被拒绝；无 GOAWAY 断开为可能已处理且两种可能都满足合同；界低于已完成流时没有合同成立；没有合同时确定未处理不可靠 | 具体实例 |
| `ESMuxTermMain.es200` | 任意有限执行：`TInv`；核心上 ES190 的全部结论；在途到达无核心标签；`Honest` 下证据可靠；`EDone` 从任一前缀保持；GOAWAY 界单调；排空中不开新流 | 初态 |
| `ESFlow.fstep`、`ESFlow.fstep_base`、`ESFlow.frun_base` | 流量控制模型：双层窗口、DATA、WINDOW_UPDATE、SETTINGS、双向在途队列；每步对基础状态至多一步 ES-VI-B，任意执行的基础部分是 ES-VI-B 的执行 | 无 |
| `ESFlow.send_windows`、`ESFlow.send_nonpos`、`ESFlow.send_negative`、`ESFlow.recv_late` | DATA 需要两级窗口；发送方流窗口 ≤ 0 时不能发非空 DATA，严格为负时任何 DATA 都不可发送；本地重置后到达的 DATA 扣减接收方窗口而不交付 | 无 |
| `ESFlowMain.Enab`、`ESFlowMain.StateComm`、`ESFlowMain.ObsComm`、`ESFlowMain.state_enab`、`ESFlowMain.obs_enab` | 三种交换性：可执行性、资源与生命周期状态等价、逐流观察等价；后两者蕴含前者 | 无 |
| `ESFlowMain.send_send_enab_iff`、`ESFlowMain.send_send_comm`、`ESFlowMain.send_send_slots` | 同一连接上不同流的两个 DATA 两种顺序都可执行当且仅当连接窗口覆盖两者，此时状态等价、在途帧逐流相同、观察等价；不同连接上的两帧交换后终态相同 | 各自窗口足够 |
| `ESFlowWitness.fw_race`、`ESFlowWitness.fw_state_not_obs`、`ESFlowWitness.fw_obs_not_state`、`ESFlowWitness.fw_negative`、`ESFlowWitness.fw_late` | 共享窗口竞争使两个各自可执行的 DATA 不可交换；状态等价不蕴含观察等价，反之亦然；负窗口阻止发送并由 WINDOW_UPDATE 恢复；重置后在途 DATA 消耗连接窗口、不交付，WINDOW_UPDATE 归还 | 具体实例 |
| `ESFlowMain.es210`、`ESFlowMain.es210_es200` | 任意有限执行：`FInv`；基础部分是 ES-VI-B 的执行且 ES200 成立；接收方连接窗口非负；记账等式；窗口上界 | 初态 |
| `ESFrame.xframe`、`ESFrame.xwire`、`ESFrame.strip_xwire`、`ESFrame.strip_headers_xwire`、`ESFrame.cont_xwire` | 抽象帧（HEADERS、CONTINUATION、DATA，标志与填充）编码为 `H2Wire` 帧，去填充还原内容与片段；连续性检查与 `H2Frame.cont_step` 一致 | 无 |
| `ESFrame.len3`、`ESFrame.len3_data` | 帧载荷长度、流量控制长度、消息内容长度分开：流量控制长度 = 内容长度 + 填充 | 无 |
| `ESFrame.sauto`、`ESFrame.sauto_h2state`、`ESFrame.h2state_closed_forbids`、`ESFrame.h2state_cont_gap` | 逐流帧自动机与 `H2State.send_step` 对应；旧表 `H2State.send_step_core` 拒绝 END_STREAM 无 END_HEADERS 的 HEADERS 之后的 CONTINUATION，帧模型与修正后的 `send_step` 允许 | 无 |
| `ESFrame.send_contig`、`ESFrame.send_interleave`、`ESFrame.send_after_end` | 发送端的未完成字段块是连接级状态；字段块打开时只能发同一流的 CONTINUATION；发送端发出 END_STREAM 后不能再发 DATA 或 HEADERS | 无 |
| `ESFrame.xrun_flow`、`ESFrame.recv_data_flow`、`ESFrame.recv_late_frame` | 帧模型的执行投影到 ES-VI-C；DATA 的接收是 `FRecv`；本地重置后的帧不交付，字段块仍送入解码器 | 无 |
| `ESFrameWitness.fx_multi`、`ESFrameWitness.fx_split`、`ESFrameWitness.fx_malformed`、`ESFrameWitness.fx_decode_error` | 多流交错、字段块拆分、填充与尾部字段；END_STREAM 无 END_HEADERS 期间不能发 DATA，发送端已终止而接收端未见；DATA 先于 HEADERS 的畸形消息不交付；解码失败断开连接 | 具体实例 |
| `ESFrameMain.es220`、`ESFrameMain.es220_es200` | 任意有限执行：`XInv`；流量控制部分是 ES-VI-C 的执行，ES210 的记账与窗口界成立；基础部分是 ES-VI-B 的执行且 ES200 成立 | 初态 |
| `H2State.send_step_noncont`、`H2State.send_step_cont`、`H2State.send_core_cont_gap`、`ESFrame.sauto_h2state_all` | ES221：CONTINUATION 不改变流状态（只在 idle 流上禁止），其他帧与旧表相同；发送端帧自动机的每一步都是修正后 `send_step` 的一步 | 无 |
| `ESMsg.RespValid`、`ESMsg.resp_check_iff`、`ESMsg.status_sec_iff`、`ESMsg.status_code_iff`、`ESMsg.cl_consistent_iff`、`ESMsg.no_content_iff` | 独立的响应合法性判据（`:status`、字段、尾部字段、Content-Length、请求方法上下文）与 `H2Resp.accept_resp` 构成的判定等价 | 无 |
| `ESMsg.valid_project`、`ESMsg.valid_pseudo`、`ESMsg.valid_no_content` | 合法消息投影为响应，字段保持顺序；恰一个 `:status` 在首位；无内容的响应没有消息体 | `RespValid` |
| `ESMsgFrame.reasm`、`ESMsgFrame.on_block_mblock`、`ESMsgFrame.on_data_mdata`、`ESMsgFrame.rnext_lscan` | 单流帧语义（分帧、解码、组装）；`ESFrame` 接收端的每次消息更新是它的一步 | 无 |
| `ESMsgFrame.framing_invariance` | 重新分帧（片段拆分、DATA 拆分、填充）不改变重组结果、解码器状态、发送端判定与内容长度 | `Refr` |
| `ESMsgFrame.realize`、`ESMsgFrame.realize_refr` | 合法响应是其规范分帧及任何重新分帧的重组结果 | `EncOK` |
| `ESMsgMain.vdel_iff`、`ESMsgMain.invalid_not_delivered`、`ESMsgMain.es228_step`、`ESMsgMain.levels` | 经过验证的交付恰是合法的结构交付；它们是完整消息、两端已终止、响应体是 DATA 内容 | `XInv` |
| `ESMsgWitness.mw_refr`、`ESMsgWitness.mw_complete_invalid`、`ESMsgWitness.mw_messages` | 两种分帧交付同一消息；结构完整但不合法的消息不被验证交付；方法上下文、信息性响应与 `:status` 的实例 | 具体实例 |
| `ESMsgMain.es230`、`ESMsgMain.es230_es220` | 任意有限执行：`MsgInv`；ES220 的全部结论；每个经过验证的交付满足 ES228 | 初态 |
| `ESBi.qsend_shape`、`ESBi.qsend_interleave`、`ESBi.qsend_after_end`、`ESBi.qsend_reset` | 请求方向的发送：槽位、字段块与帧自动机、窗口、核心流状态的守卫；字段块未完成时不能交错；发送端终态与重置后不能发送 | 无 |
| `ESBi.qrecv_shape`、`ESBi.qnext_block`、`ESBi.qrout_data`、`ESBi.qdel_iff` | 请求方向的接收：按序重组字段块，DATA 内容与填充，解码失败与越过窗口是连接错误；请求在重组完成且 `H2Msg.accept` 接受时交付 | 无 |
| `ESReq.accept_head`、`ESReq.req_framing_invariance`、`ESReq.realize_req`、`ESReq.realize_req_refr` | `accept` 接受时首部检查接受且方法相同；请求的分帧不变性；合法请求可由规范分帧及其重新分帧实现 | `Refr`；`EncOK` |
| `ESBiMain.RequestMethod`、`ESBiMain.rm_unique`、`ESBiMain.shared_identity`、`ESBiMain.meth_rm` | 提交、流身份与请求方法的映射，方法来自同一流已验证的请求首部；对固定流提交与方法唯一 | `BInv` |
| `ESBiMain.bresp_sound`、`ESBiMain.delivered_has_method`、`ESBiMain.bqdel_sound` | 响应交付使用该流的请求方法且合法；请求交付满足 `ReqValid` | `BInv` |
| `ESBiMain.resp_needs_head`、`ESBiMain.late_isolation`、`ESBiMain.dead_slot`、`ESBiMain.reopen_isolation` | 响应开始只要求首部已验证；重置后、关闭后与重开后的隔离 | `BInv` |
| `ESBiMain.es240`、`ESBiMain.es240_es230` | 任意有限执行：`BInv`；响应方向是 `ESFrame` 执行；每个经过验证的响应有唯一的 `RequestMethod` 且合法；请求合法；同流请求与响应方法一致；ES230 取 `meth := bmeth s` 成立 | 初态 |
| `ESBiWitness.bw_early`、`ESBiWitness.bw_early_es240`、`ESBiWitness.bw_gate`、`ESBiWitness.bw_reopen` | 提前响应、方法门控、重开后同一 Stream ID 的隔离 | 具体实例 |
| `ESXJoint.XStep`、`ESXJoint.XReach`、`ESXJoint.xsubmit`、`ESXJoint.dels_once` | ES241–ES242：联合状态（HTTP/2 前端、HTTP/1.1 侧、翻译记录）与三类联合步骤；HTTP/2 交付请求的同一步以新客户端编号提交其降级；同一 ES240 执行中每个流键至多交付一次 | 无 |
| `ESXJoint.x_proj2`、`ESXJoint.x_proj1`、`ESXJoint.x_lift2`、`ESXJoint.x_lift1` | ES246–ES247：联合执行投影为 ES240 执行（翻译记录 = 交付序列）与 ES180 可达状态（提交序列 = 翻译记录的降级）；两侧执行可以提升为联合执行 | 无 |
| `ESXMain.x_chain`、`ESXMain.x_inj` | ES243：每个派发的来源链（翻译记录、`ReqValid`、`RequestMethod`、`JId`）；派发位置、HTTP/1.1 提交、流键、HTTP/2 提交、后端位置两两对应 | ES180 合同 |
| `ESXMain.x_preserve`、`ESXMain.x_order` | 方法与消息体保持，后端提交与写出视图一致并位于写出位置；同一后端连接上派发顺序等于写出顺序 | ES180 合同 |
| `ESXMain.es250` | 任意有限联合执行：`XInv`；ES240 的响应结论；ES180 的完成响应归属；来源链与保持；单连接顺序 | ES180 合同 |
| `ESXHttp.hx_es250`、`ESXHttp.hx_accept`、`ESXHttp.hx_down`、`ESXHttp.hx_write`、`ESXHttp.hx_ip` | 完整 HTTP 实例（nginx `fwd_of`、RFC 解析与响应读写）：ES244 派发的请求是 `H2Msg.accept` 接受的请求的降级；ES245 写出是 `fwd_of` 并满足 nginx 策略；ES248 后端提交与派发请求在 IP 观察量上一致，`Hcx` 由 IP 意图等价消去 | 无 |
| `ESXWitness.xw_run`、`ESXWitness.xw_chain` | ES249：两个流乱序完成、派发顺序不同于提交顺序、两个后端连接各自提交；经 `hx_es250` 读出来源流与方法 | 具体实例 |
| `ESBridge.full_view`、`ESBridge.same_boundary`、`ESBridge.view_of_full`、`ESBridge.view_transfer`、`ESBridge.common_class` | ES252–ES253（B4）：视图读方是完整读方的投影，两者边界、剩余字节、关闭标志相同；ES 写类上完整读方的视图就是写的视图（`qw_bytes` 与 `qw_bytes_sp`）；ES 写类包含于 IP 写类 | 无 |
| `ESBridge.view_loses` | 视图相同、完整提交的字段不同 | 具体实例 |
| `ESBridge.ngx_split`、`ESBridge.ngx_rfc_pseudos`、`ESBridge.dec_agree`、`ESBridge.dec_obs` | ES254（B3）：nginx 与 RFC 都接受时伪首部相同；nginx 解码与 `h1_req t q` 的方法、正文相同，origin-form 原样路径下目标相同 | 两者都接受 |
| `ESBridge.dec_sep` | 解码器在两个方向上不同，保留的字段也可不同 | 具体实例 |
| `ESBridgeRun.hq_iff`、`ESBridgeRun.absf`、`ESBridgeRun.rstep` | ES251、ES255：HPACK 是 ES 解码接口的实例；线上帧的抽象与 ES 的单连接接收方 | 无 |
| `ESBridgeRun.b1_run`、`ESBridgeRun.b1_prefix`、`ESBridgeRun.b1_log`、`ESBridgeRun.b1_msg` | ES256（B1）：字节级联合执行的每个前缀精化到 ES 请求接收语义，HPACK 状态、流输入与完整消息对应 | `Scope`（每帧被接受，`glue` 组装） |
| `ESBridgeRun.sid_sep` | 具体连接接受 ID 为 3 的第一个流，ES 核心按 1、3、5… 编号 | 具体实例 |
| `ESBridgeIP.b2_foot`、`ESBridgeIP.b2_commit`、`ESBridgeIP.b2_unique`、`ESBridgeIP.b2_pos` | ES257（B2）：IP 足迹等于 ES 路由；提交、写、日志同位置；提交不重复 | `Scope` |
| `ESBridgeIP.es260`、`ESBridgeIP.es259` | ES258–ES260：在 `ipu_h2` 的同一组见证上，IP 结论原样成立，加上 B1、B2 与逐提交的来源与请求一致；IP 具体实例上成立 | `ipu_h2` 的前提、`Scope` |
| `ESBridgeIP.es260_nonempty` | SD140 执行在范围内，ES 交付两个请求，与 IP 解码一致 | 具体实例 |
| `ESBridgeJoint.BridgeScope`、`ESBridgeJoint.bscope_iff` | ES261：适用范围等价于帧日志与配置数上的布尔判定，不含 ES 状态与模拟结论 | 无 |
| `ESBridgeSim.ren_inj`、`ESBridgeJoint.es262_rename` | ES262：流号重命名在已打开的流上单射；第一个流 3 以 (0, 1, 1) 交付 | 无 / 具体实例 |
| `ESBridgeSim.cr_idle`、`ESBridgeSim.cr_live`、`ESBridgeSim.kind_post`、`ESBridgeSim.sim_step` | ES263–ES265：具体状态机的接受推出 ES 核心启动、发送方自动机与窗口检查可行，后状态仍满足 `Inv` | `rsum ≤ W`、`limit ≤ lim` |
| `ESBridgeJoint.es266`、`ESBridgeJoint.es266_prefix` | ES266：`H2Chain` 的每个可达状态（及其每个前缀）由 ES240 从 `bi0` 的一条 `ESBi.brun` 运行模拟，满足 `RInv`、`Inv`、`DInv` | `BridgeScope` |
| `ESBridgeJoint.es267`、`ESBridgeJoint.es268` | ES267–ES268：ES250 联合状态可达，`xmap` 等于交付日志、键不重复、每项是具体流的完整消息；IP 的每个提交经同一具体流号对应到 `xmap` 中的同一请求 | `BridgeScope`；ES268 的最后一项要求该前缀上消息完整 |
| `ESBridgeJoint.es269` | ES269：SD140 执行在 `BridgeScope` 内，ES250 联合状态的 `xmap` 与视图已计算 | 具体实例 |
| `ESBridgeJoint.bound_rst`、`ESBridgeJoint.bound_win`、`ESBridgeJoint.bound_lim` | 边界：具体执行与 E1-B 接收方都接受、ES240 无运行的帧序列，分别对应 RST、窗口、并发条件 | 具体实例 |
| `ESBridgeJoint.es270` | ES270：在 SD140 参数上合取 IP 与 E1-B（`ESBridgeIP.Concl`）、ES266、ES267、ES268 与 ES250 的 `XInv` | `ipu_h2` 的前提、`BridgeScope` |
| `ESStream.facts_order` | ES272：提交 ⇒ 完整 ⇒ 首部已验证 ⇒ 已开始；开始写入 ⇒ 首部已验证 | 不变量 |
| `ESStreamH2.fin_accept`、`ESStreamH2.accept_head` | ES273：首部验证后再最终验证等于整条消息上的 `accept`；被接受的消息都通过首部验证 | 无 |
| `ESStream.hdet_contract`、`ESStreamH2.verbatim_contract` | ES277：首部决定的翻译满足 `Mono`、`PrefixC`、`CompleteC`；content-length 原样复制且尾部段不并入时 `serialize` 是实例 | `BfClVerbatim`、非 `TrMergeIfSafe` |
| `ESStreamH2.base_not_prefixc`、`ESStreamH2.merge_not_prefixc` | 分离：`t_base`、`t_merge` 下满足 `PrefixC` 的部分翻译在完成前到不了首部块末尾 | 具体实例 |
| `ESStream.cstream_step`、`ESStream.cstream_run` | ES277：每步、每条执行只延长每条后端连接的字节 | 不变量 |
| `ESStream.commit_full`、`ESStream.finish`、`ESStream.cstream_done`、`ESStream.obs_equiv` | ES278：已提交写入 = 完整翻译；完整请求总能完成；全部提交时连接字节等于完整缓冲输出 | `CompleteC` |
| `ESStreamH2.es279` | ES279：请求未完成时已写首部与一个正文字节，晚开始的请求先提交，最终写入 = `serialize t_verbatim q1` | 具体实例 |
| `ESStreamH2.stream_outruns` | 边界：首部声明长度 2、写出三个正文字节，任何被接受请求的翻译都不以连接字节为前缀，请求永不完成 | 具体实例 |
| `ESStream.es280`、`ESStreamH2.es280_h2` | ES280：流式请求方向主定理 | 翻译合同、`FinC` |
| `ESStreamLife.pp_pr` | ES281：前缀保持与前缀可实现性合起来，部分翻译是某个合法请求完整翻译的前缀 | `PrefixC`、`FinC` |
| `ESStreamLifeH2.iv2_sound` | ES282：补齐声明长度后跑最终验证的增量验证可靠（`IVSound`） | 无 |
| `ESStreamLife.backend_commit_sound` | ES284、INV175：后端的每个提交是这一代第 n 个请求，通过前端验证、合法、完整写入，区间恰是它的字节 | 保守策略、六条合同 |
| `ESStreamLife.abort_shape`、`ESStreamLife.abort_frozen` | ES286：中止的请求未写且离开连接，或是所在代最后一个，代上字节 = 此前请求 ++ 它的已写字节；此后记录不变 | 保守策略、合同 |
| `ESStreamLife.reuse_boundary` | ES287：连接代只在所有请求都已前端提交时接受新请求 | 不变量 |
| `ESStreamLife.closed_frozen` | ES288：关闭的代保持关闭，字节不变 | 不变量 |
| `ESStreamLifeH2.es289_normal`、`ESStreamLifeH2.es289_cancel`、`ESStreamLifeH2.es289_close` | ES289：正常完成；写入前取消后复用；部分写入后关闭，下一请求在新一代 | 具体实例 |
| `ESStreamLifeH2.no_withhold_commit`、`ESStreamLifeH2.no_close_misattribution` | 分离：不扣留时后端提交未经前端验证的请求；不关闭时后端把两个请求的字节拼成一个 | 具体实例 |
| `ESStreamLife.es290`、`ESStreamLifeH2.es290_h2` | ES290：部分写入、中止与连接生命周期主定理；实例合同全部已证 | 保守策略、六条合同 |
| `ESStreamResp.rst`、`ESStreamResp.rstep` | ES291：请求侧状态加每一代的最终响应、提前响应、停止标记、投递数 | 定义 |
| `ESStreamResp.resp_needs_commit`、`ESStreamRespH2.es292_separate` | ES292：最终响应需要同一位置的后端提交（它需要验证与完整写入）；五个事件两两可分离，投递可先于前端提交记录 | 不变量；具体实例 |
| `ESStreamResp.early_frozen`、`ESStreamResp.stopped_rl` | ES293、ES294：提前响应之后那一代的成员、后端提交与字节在任意执行中不变 | 保守策略、合同、`EfC` |
| `ESStreamResp.early_no_reuse`、`ESStreamResp.closed_both` | ES295：提前回答过的代不复用；关闭的代两侧冻结 | 不变量 |
| `ESStreamResp.proj_rrun` | ES296：每条执行去掉响应事件是 E2-B 的执行 | 无 |
| `ESStreamResp.req_obs_sound`、`ESStreamRespH2.sep_life`、`ESStreamRespH2.sep_resp`、`ESStreamRespH2.sep_early` | ES297：请求层观察对应后端提交的消息；三层观察互相独立 | 不变量；具体实例 |
| `ESStreamResp.resp_equiv`、`ESStreamResp.es298`、`ESStreamRespH2.es298_h2` | ES298：请求层相等（加投递数相等）⇒ 已投递的最终响应相等 | `RespC` |
| `ESStreamResp.fb_early_validated`、`ESStreamRespH2.es299_boundary` | 边界：完整缓冲下提前响应只回答已验证的请求；流式下可回答未验证的请求 | 同上；具体实例 |
| `ESStreamRespH2.es299_normal`、`ESStreamRespH2.es299_reuse`、`ESStreamRespH2.es299_early`、`ESStreamRespH2.es299_cancel` | ES299：正常响应、投递后复用、提前响应、提前响应后取消并在新一代回答 | 具体实例 |
| `ESStreamResp.es300`、`ESStreamRespH2.es300_h2` | ES300：流式请求与后端响应的联合生命周期主定理；实例合同全部已证 | 保守策略、六条合同、`EfC` |
| `ESXRoute.xrs`、`ESXRoute.XRStep` | ES301：ES250 的联合状态加转发记录；`XRFwd` 按 `route` 转发下一个交出的 HTTP/1.1 响应 | 定义 |
| `ESXRoute.route_chain` | ES302、ES303：响应的后端位置是其唯一所有者提交的派发位置，路由到 `xmap` 中该提交的流 | ES250 的前提 |
| `ESXRoute.route_iff` | ES303：两个响应同流 ⇔ 同客户端 ⇔ 同后端位置 | 同上 |
| `ESXRoute.route_final_unique` | ES304：每个流至多一个最终响应 | 同上 |
| `ESXRoute.route_interim` | ES305：同流上较早的响应是信息响应，同位置同客户端 | 同上 |
| `ESStreamRoute.early_route`、`ESStreamRoute.final_route` | ES306：提前响应路由到开始时记下的流，位置上没有后端提交；最终响应对应已验证并被提交的请求 | E2-C 的前提 |
| `ESXRoute.fwd_three`、`ESXRoute.term_no_delivery`、`ESStreamRoute.abort_drop` | ES307：归属、可投递性、投递分开；终止的流（中止的请求）此后不再投递 | 同上 |
| `ESXRoute.fwd_isolation` | ES308：不同后端位置去不同的流，同连接同代按序 | ES250 的前提 |
| `ESXRouteWitness.xr_run`、`ESStreamRouteH2.es309_stream` | ES309：多流乱序响应与流重置；提前响应、中止与重新打开的代 | 实例 |
| `ESXRoute.es310` | ES310：跨协议响应路由主定理 | ES250 的前提 |
| `ESRespConv.cv_info`、`ESRespConv.cv_final`、`ESRespConv.cv_seq` | ES311：HTTP/1.1 → HTTP/2 响应转换（部分函数，按原始方法） | 定义 |
| `ESRespConv.cv_status` | ES312：`:status` 是 HTTP/1.1 状态码 | 无 |
| `ESRespConv.kept_up` | ES313：保留字段与 hop-by-hop 丢弃 | 无 |
| `ESRespConv.norm_cvb`、`ESRespConv.cv_frames_body` | ES314：正文原样或按无内容规则为空；DATA 拼接即正文 | 无 |
| `ESRespConv.cv_head`、`ESRespConv.cv_none` | ES315：HEAD 无正文；101、CONNECT 的 2xx 无翻译 | 无 |
| `ESRespConv.cv_preserved`、`ESRespConv.cv_valid` | ES316：转换满足独立定义的 `RespPreserved`，结果合法 | 无 |
| `ESRespConv.cv_realize` | ES317：规范分帧重组回转换结果 | 编码与解码状态一致 |
| `ESXResp.deliv_source` | ES318：验证交付回答路由到该流的唯一已发送最终响应，身份链、方法、正文确定 | ES250 的前提 |
| `ESXRespWitness.yr_deliv`、`ESXRespWitness.h2_send`、`ESXRespWitness.cvx_normal` | ES319：转换、ES240 层收发、联合模型完整执行（发送、丢弃、交付） | 实例 |
| `ESXResp.es320` | ES320：跨协议响应转换与交付主定理 | ES250 的前提 |
| `ESXSync.rpc`、`ESXSync.canon_rpc` | ES321：编解码契约 `Sy`，在途帧的重放 | 契约 `sy_init`、`sy_step` |
| `ESXSync.CSync` | ES322：重放在途帧结束于与编码器状态相关的状态（不假设两端状态相等） | 同上 |
| `ESXSync.csync_init` | ES323：初始同步 | 同上 |
| `ESXSync.pframes_rpc`、`ESXSync.csync_sends` | ES324：发送保持同步 | 同上 |
| `ESXSync.csync_recv` | ES325、ES326：接收与解码保持同步；多流共享解码器，解码失败重置连接 | 同上 |
| `ESXSync.csync_lift`、`ESXSync.csync_step2` | ES327：重置、关闭、重开下的隔离，新一代从初始状态开始 | 同上 |
| `ESXSync.fold_items` | ES328：对计划的完整折叠就是转发响应序列的转换 | 接收端信息判定为 `info_st` |
| `ESXSyncWitness.hsy_step`、`ESXSyncWitness.hw_frames`、`ESXSyncWitness.hyr_sync` | ES329：一项动态表的有状态编解码；多流交错、连接重开、旧状态失步；联合模型实例 | 实例 |
| `ESXSync.es330`、`ESXSync.es330_main` | ES330：验证交付的消息是转发响应序列的转换并满足 `RespPreserved`；`Concl330` 加强 ES320 | ES250 的前提、契约、`info_st` |
| `ESXStream.zst`、`ESXStream.zstep`、`ESXStream.zguard`、`ESXStream.ZR` | ES331：流式前端与 ES240 双向执行的联合状态与步骤，前端步骤受守卫约束 | 定义 |
| `ESXStream.es332` | ES332：前端请求 ↔ 流键单射，流键是 ES240 的流并带原始提交 | ES300 的合同、ES330 的契约 |
| `ESXStream.es333` | ES333：前端验证的首部方法等于同一流上验证的方法，是该流的 `RequestMethod` | 同上、`HvC` |
| `ESXStream.es334`、`ESXStream.sstep_rfact` | ES334：前端正文是该流已收 DATA 的前缀 | 同上 |
| `ESXStream.es335`、`ESXStream.FinalSrc` | ES335：正常响应按已验证方法转换并满足 `RespPreserved`，来源请求经前端最终验证并被后端提交 | 同上、`info_st` |
| `ESXStream.es336`、`ESXStream.EarlySrc` | ES336：提前响应的转换与保持，来源请求唯一且在任何连接代上没有后端提交，不声称前端验证 | 同上 |
| `ESXStream.es337`、`ESXStream.zplan_some` | ES337：每个可达状态上编解码同步 `CSync` 成立 | 同上 |
| `ESXStream.es338_abort`、`ESXStream.es338_send`、`ESXStream.es338_fresh` | ES338：中止的流不再收到帧；只发往可投递、当前代、未中止的流；没有流的编码器为初始状态 | 同上 |
| `ESXStreamWitness.zw_early`、`ESXStreamWitness.zw_multi`、`ESXStreamWitness.zw_abort`、`ESXStreamWitness.zw_guards` | ES339：真实帧上的提前响应、两流交错、重置中止与守卫边界 | 实例 |
| `ESXStream.es340`、`ESXStream.es340_deliv`、`ESXStream.Deliv340` | ES340：联合不变量、前端的 ES300 结论与验证交付的分路保证 | 同上 |
| `ESE2E.Safe7`、`ESE2E.DelivSafe`、`ESE2E.EndToEndSafe` | ES341：两条路径共用的端到端谓词，七项性质共用同一个原始请求与回答 | 定义 |
| `ESE2E.es342_buffered`、`ESE2E.es342_streaming` | ES342：身份链，每一环单射；流式请求至多在一个后端位置 | 各路径的前提 |
| `ESE2E.es343`、`ESE2E.deliv_bidir` | ES343：正常响应的正向与反向对应，来源请求有后端提交 | 无 |
| `ESE2E.es344` | ES344：提前响应的对应，来源请求没有后端提交 | 无 |
| `ESE2E.es345`、`ESE2EBody.es345_body`、`ESE2EBody.inv235_body` | ES345：请求与响应语义保持；流式正常路径上正文完整相等，除非流的请求已变坏 | 各路径的前提 |
| `ESE2E.es346` | ES346：两条路径的共同保证（`EndToEndSafe`）与差异 | `E2EContracts` |
| `ESE2E.es347_once_buffered`、`ESE2E.es347_once_streaming`、`ESE2E.es347_abort_streaming`、`ESE2E.es347_send_buffered` | ES347：沿执行的至多一次、中止后不再发送、只发往可投递的当前代流 | 各路径的前提 |
| `ESE2EBridge.es348` | ES348：ES270 的同一组见证上 IP 结论、`xmap` 归属、IP 提交归属与每个延续上的 `EndToEndSafe` | ES270 的前提、`BridgeScope` |
| `ESE2EWitness.contracts`、`ESE2EWitness.es349`、`ESE2EWitness.es349_body` | ES349：一个实例上全部合同成立，五个场景非空，正常交付上完整正文相等 | 实例 |
| `ESE2E.es350_buffered`、`ESE2E.es350_streaming`、`ESE2E.es350` | ES350：一个合同记录下两条路径的每个可达状态满足 `EndToEndSafe` | `E2EContracts` |
| `ESE2EOnce.es_f01_buffered`、`ESE2EOnce.es_f01_streaming`、`ESE2EOnce.tr_once` | ES-F01：两条路径的任意执行在每个流上至多一次验证的最终交付 | 无 |
| `ESE2EWitness.es_f01_witness` | ES-F01：实例中交付计数达到一 | 实例 |
| `ESFinal.es_final`、`ESFinal.es_final_body` | ES-F03：ES v1.0 统一入口（ES350、ES-F01、正常路径完整正文） | `E2EContracts` |

## 9. 统一不变量框架 INV（INV01–INV240、INV-F01–INV-F05）

任意带标签迁移系统上的定理（`INVCore` 只依赖 Stdlib）。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `INVCore.ind_invariant`、`INVCore.reach_strongest`、`INVCore.inv_iff_strengthen` | 归纳不变量是不变量；可达集合是最强且归纳的不变量；每个不变量有归纳加强 | — |
| `INVCore.inv_not_preserved`、`INVCore.ind_not_weaken` | 不变量不一定在任意状态上保持；归纳性对弱化不封闭 | 具体实例 |
| `INVCore.inv_and`、`INVCore.inv_weaken`、`INVCore.ind_and` | 不变量对合取、弱化封闭；归纳不变量对合取封闭 | — |
| `INVCore.ind_aux`、`INVCore.rel_invariant`、`INVCore.joint_invariant` | 辅助不变量、相对已证不变量的归纳、联合归纳 | — |
| `INVCore.hist_iff`、`INVCore.event_iff`、`INVCore.state_as_history`、`INVCore.event_local` | 历史不变量与事件安全是历史扩展系统的状态不变量；状态不变量是历史不变量的特例；逐步检查得事件安全 | — |
| `INVCore.sim_reach`、`INVCore.sim_reach_star`、`INVCore.inv_transfer`、`INVCore.inv_transfer_reach`、`INVCore.inv_transfer_star` | 带停顿或多步的前向模拟下，具体可达状态与抽象可达状态相关，抽象不变量经桥接迁移 | 模拟由局部义务证明 |
| `INVPool.pinv_ind`、`INVPool.pool_log_event`、`INVPool.res_fwdsim` | `PInv` 是归纳不变量；日志只增是事件安全；资源池到连接池的前向模拟 | 无 |
| `INVPool.res_ids_inv`、`INVPool.res_life_inv`、`INVPool.res_prov_inv`、`INVPool.res_amo_inv` | 资源池的身份、生命周期、来源、至多一次经模拟从连接池迁移；来源的桥接经 `LogRel` 读出抽象的 `GlobalProvenance`，不调用 `res_safe` | `res_prov_inv`、`res_amo_inv`：读方合同 |
| `INVCompose.inv_allk`、`INVCompose.inv_select` | 带类别的性质族是不变量当且仅当每个成员是；按类选取保持 | — |
| `INVCompose.reach_implies_inv`、`INVCompose.rel_implies_inv`、`INVCompose.reach_equiv_inv`、`INVCompose.depends_inv`、`INVCompose.reach_implies_strict` | 可达蕴含、相对蕴含、可达等价下迁移不变量；依赖的性质都是不变量则被依赖者是；可达蕴含严格弱于全状态蕴含 | 反例为具体实例 |
| `INVCompose.simultaneous_inv`、`INVCompose.post_dep_inv`、`INVCompose.post_cycle_unsound` | 前状态上的循环依赖可以同步归纳；后状态上可用已证不变量；后状态上的循环假设不成立 | 反例为具体实例 |
| `INVCompose.fwdsim_compose`、`INVCompose.fwdsim_star_compose`、`INVCompose.star_lift` | 带停顿、多步的前向模拟可以复合 | 模拟由局部义务证明 |
| `INVCompose.joint_transfer`、`INVCompose.joint_bridge` | 两个抽象的不变量在具体系统上联合成立 | — |
| `INVCompose.compatible_via`、`INVCompose.common_transfer`、`INVCompose.proj_incompatible` | 观察相容由共同的具体观察推出，相容时观察性质跨抽象迁移；两条模拟分别存在不保证相容 | 反例为具体实例 |
| `ESUnify.unify_classes`、`ESUnify.unify_kinds_apart` | 执行合法（`KExec`）、语义一致（`KSem`）、SD 边界安全（`KBound`）分开登记 | 读方合同、报文合同 |
| `INVEvent.partial_snoc`、`INVEvent.owned_mono`、`INVEvent.owned_unstable`、`INVEvent.prefix_vacuous` | 事件对应在扩展下保持的条件；条件不满足时唯一归属失去；有限前缀不要求响应 | — |
| `INVEvent.obs_trace_sim`、`INVEvent.trace_transfer`、`INVEvent.state_sim_not_trace` | 保持观察的模拟下每个具体历史有观察迹相同的抽象历史，迹性质迁移；只保持状态的模拟不迁移 | — |
| `INVChain.owned_not_complete`、`INVChain.complete_not_owned`、`INVChain.amo_not_owned` | 存在、唯一、单射、完备、因果相互独立 | 具体实例 |
| `INVChain.owned_comp`、`INVChain.amo_comp`、`INVChain.partial_comp`、`INVChain.order_comp`、`INVChain.owned_comp_many` | 两段部分对应的复合保持唯一归属；至多一次需要中间层唯一；顺序保持可复合 | — |
| `INVChain.amo_comp_fails`、`INVChain.amo_terminal`、`INVChain.amo_chain2` | 中间层一对多时组合不再至多一次（两段都至多一次时保持，见 `amo_comp`）；限制到终态中间事件后恢复；两层链上的至多一次 | 反例为具体实例 |
| `INVChain.owned_chain`、`INVChain.term_snoc`、`INVChain.term_snoc_fail` | 有限链上的唯一归属；终止唯一在扩展下的稳定与失效 | — |
| `INVChain.owned_map`、`INVChain.owned_map_not_reflect`、`INVChain.partial_trace_transfer` | 观察投影保持唯一归属但不反射；部分对应经观察模拟迁移 | — |
| `INVInterval.tiling_unique`、`INVInterval.tiling_cover`、`INVInterval.tiling_owned`、`INVInterval.tiling_order`、`INVInterval.tiling_mono` | 首尾相接的非空区间中，范围内每个位置恰好属于一个区间，区间顺序与索引一致 | — |
| `INVInterval.overlap_not_unique`、`INVInterval.disjoint_not_cover`、`INVInterval.cover_not_tiling` | 唯一、覆盖、顺序互不蕴含 | 具体实例 |
| `INVInterval.tiling_anchored`、`INVInterval.tiling_si` | 区间到 `SDGeneric` 的适配：读方区间是写方区间时得到结构完整性、排他性与唯一写方 | — |
| `INVInterval.causal_comp`、`INVInterval.causal_two_clocks` | 中间事件共用一个时钟时因果先后可组合，两个时钟时不能 | 反例为具体实例 |
| `INVInterval.amo_chain`、`INVInterval.amo_filter`、`INVInterval.amo_chain_terminal` | 至多一次沿任意长度链成立；各层限制到终态事件后，一对多的层也成立 | — |
| `INVInterval.tiling_app`、`INVInterval.tiling_prefix`、`INVInterval.tiling_shift`、`INVInterval.segs_tiling`、`INVInterval.segs_at`、`INVInterval.merge_not_reflect` | 区间序列对扩展、前缀、平移稳定；拼接中的位置属于包含它的段；粗投影不反射来源 | — |
| `INVInterval.obsfwdsim_compose`、`INVInterval.trace_transfer2` | 观察保持的前向模拟可复合，观察迹性质跨两层迁移 | 模拟由局部义务证明 |
| `INVInterval.member_owns`、`INVInterval.foot_not_owns`、`INVInterval.owns_not_member` | 区间作为列表元素的包含、字节足迹的集合包含、锚点一致且足迹包含三者不同 | 反例为具体实例 |
| `INVOblig.ostat_spec`、`INVOblig.oblig_partition`、`INVOblig.obligation_cases_dec`、`INVOblig.term_not_done` | 五个义务状态用 `Matched`、`Terminated`、`Open` 刻画，互斥且完备；终止不蕴含完成 | 关联可判定 |
| `INVOblig.lclass_adv`、`INVOblig.ostat_ext`、`INVOblig.done_ext`、`INVOblig.ostat_revived`、`INVOblig.ladv_terminal`、`INVOblig.ladv_no_return`、`INVOblig.term_done_apart` | 状态按 `ladv` 推进；终止后无迟到回答（`NoLate`）时历史扩展保持推进，否则可被复活；完成与终止是终态，不回到等待 | `ostat_ext`：`NoLate` |
| `INVOblig.pm_answer_born`、`INVOblig.pm_done_unique`、`INVOblig.settled_iff`、`INVOblig.chain_done`、`INVOblig.chain_term`、`INVOblig.chain_term_many` | 部分匹配与终止；结清当且仅当全在终态；两段链上一对一时完成与终止都传播，一对多时终止不传播 | 反例为具体实例 |
| `INVOblig.final_amo_safety`、`INVOblig.nolate_safety`、`INVOblig.nolate_mono`、`INVOblig.settled_not_safety`、`INVOblig.settle_extend`、`INVOblig.next_decides` | 至多一个最终回答、终止后无迟到回答是安全性质；结清不是安全性质；每个有限历史可延长为结清，同一前缀可延长到完成或终止 | 反例为具体实例 |
| `INVLife.rst_life`、`INVLife.adv_life`、`INVLife.close_life`、`INVLife.abort_life`、`INVLife.adv_finer`、`INVLife.bytes_life_star`、`INVLife.bytes_terminal_star`、`INVLife.bytes_term_unique` | `ESClose`/`ESAbort` 与 ES-V-H 的生命周期是通用状态的实例，沿运行按通用顺序推进；字节层至多一个最终响应是 `TermUnique` | 无 |
| `INVRetry.rauth_reach`、`INVRetry.safe_logical_amo_inv`、`INVRetry.z_safe_inv` | 重试模型接入：历史授权等价于逐步授权，逻辑至多一次是不变量，并沿抽象映射迁移到具体模型 | `z_safe_inv`：读方合同 |
| `INVJoint.jst`、`INVJoint.jadv`、`INVJoint.jclass`、`INVJoint.jadv_lift`、`INVJoint.jclass_adv`、`INVJoint.jpartition`、`INVJoint.jadv_terminal`、`INVJoint.jadv_term_done` | 两阶段义务的六个状态与推进顺序：交出前排队，交出后按 `INVOblig.lst` 推进，不回到排队；完成与终止是终态且互不可达 | 无 |
| `INVJLife.JInv`、`INVJLife.Owner`、`INVJLife.jinv_init`、`INVJLife.jinv` | 字节层联合模型上的联合不变量（派发与提交一致、六状态分类、交付唯一所有者、至多一个最终响应、排队无交付）是不变量 | 无 |
| `INVJLife.jsubmit`、`INVJLife.jdispatch`、`INVJLife.jdispatch_stopped`、`INVJLife.jgen`、`INVJLife.jread` | 提交新增排队；派发使其等待，读方已停止时直接终止；生成不改变状态；读取交付恰有一个所有者，最终响应使其完成 | 无 |
| `INVJLife.interim_owned`、`INVJLife.final_owned`、`INVJLife.jclose`、`INVJLife.jwipe`、`INVJLife.jstop` | 中间与最终响应的唯一所有者；关闭保持状态；清除与停止使该槽位请求进入终态 | 无 |
| `INVJLife.jno_revival`、`INVJLife.jprefix` | 沿任何延续终止不复活、完成保持；任意有限历史中每一步状态按 `jadv` 推进，每个状态满足 `JInv` | 无 |
| `INVMux.MInv`、`INVMux.minv_init`、`INVMux.minv_step`、`INVMux.minv`、`INVMux.minv_run` | 多流联合不变量是直接的归纳不变量 | 无 |
| `INVMux.key_unique`、`INVMux.owner_unique`、`INVMux.start_fresh` | 流键唯一、每个提交至多一个流；开流使用新键与没有流的提交 | `MInv` |
| `INVMux.step_local`、`INVMux.run_local`、`INVMux.no_revival` | 一步对一个流的影响合法且决定其新状态；单流投影是合法生命周期运行；终态的流不再有影响 | `MInv` |
| `INVMux.mstat_adv`、`INVMux.mstat_run`、`INVMux.local_isolated`、`INVMux.delivery_owner` | 提交状态按 `INVJoint.jadv` 推进；流级事件不改变其他提交；交付给所有者的客户端 | `MInv` |
| `INVMux.final_iff`、`INVMux.final_count`、`INVMux.fx_current`、`INVMux.old_terminal` | 最终响应恰在所有者完成时交付、至多一次；每个影响在存活连接的当前代次上；旧代次的流在终态 | `MInv` |
| `INVMuxTerm.TInv`、`INVMuxTerm.tinv_init`、`INVMuxTerm.tinv_step`、`INVMuxTerm.tinv`、`INVMuxTerm.tinv_run` | 含终止原因、GOAWAY 记录与排空状态的联合不变量，初态成立、每步保持、沿任意有限执行保持 | 无 |
| `INVMuxTerm.rst_owned`、`INVMuxTerm.goaway_owned`、`INVMuxTerm.gaway_mono` | 重置与 GOAWAY 保持流键表与所有者表，只改变目标流或界之上的流；GOAWAY 界按记录顺序不增 | `TInv` |
| `INVMuxTerm.evid_done`、`INVMuxTerm.evid_unproc_state`、`INVMuxTerm.evid_possible_state`、`INVMuxTerm.evid_rst_possible` | 处理证据与执行状态的对应：完成恰是 `JDone`；确定未处理是排队或终止；可能已处理是等待、部分或终止；重置的流可以只是可能已处理 | `evid_unproc_state`：`TInv` |
| `INVMuxTerm.evid_done_sound`、`INVMuxTerm.evid_unproc_sound`、`INVMuxTerm.evid_possible_open`、`INVMuxTerm.unproc_needs_contract`、`INVMuxTerm.excluded_done_no_contract` | 在协议遵守合同 `Honest` 下证据可靠；可能已处理的两种结局都满足合同；没有合同时确定未处理不可靠；界低于已完成流时没有合同 | `Honest`；`TInv` |
| `INVMuxTerm.done_stays`、`INVMuxTerm.late_evid` | 完成的证据在每一步保持；在途帧不改变证据 | `TInv` |
| `INVFlow.FInv`、`INVFlow.SlotOK`、`INVFlow.finv_init`、`INVFlow.finv_step`、`INVFlow.finv`、`INVFlow.finv_run` | 流量控制联合不变量：基础 `TInv`、窗口表与流键一致、逐槽位的记账与范围；初态成立、每类事件保持、沿任意有限执行保持 | 无 |
| `ESFlowMain.conn_accounting`、`ESFlowMain.str_accounting`、`ESFlowMain.settings_accounting`、`ESFlowMain.rcw_nonneg`、`ESFlowMain.windows_bounded` | 连接级、流级、初始窗口的记账守恒；接收方连接窗口非负；窗口范围 | `FInv` |
| `ESFlowMain.nonpos_no_data`、`ESFlowMain.recv_accounting` | 流窗口 ≤ 0 时不能发非空 DATA；接收的窗口效果与是否交付无关 | 无 |
| `INVFrame.XInv`、`INVFrame.SlotX`、`INVFrame.StrOK`、`INVFrame.xinv_init`、`INVFrame.xinv_step`、`INVFrame.xinv_run`、`INVFrame.xinv_reach` | 帧层联合不变量：`FInv`、帧队列与在途 DATA 一致、连续性、帧归属、逐流的前缀、自动机与消息体条件；初态成立、每类事件保持、沿任意有限执行保持 | 无 |
| `ESFrameMain.own_unique`、`ESFrameMain.block_exclusive`、`ESFrameMain.wire_contig`、`ESFrameMain.recv_contig` | 每个在途帧恰属于一个流；同一连接至多一个未完成字段块；接收端收到的每帧通过连续性检查 | `XInv` |
| `ESFrameMain.block_order`、`ESFrameMain.body_order`、`ESFrameMain.len_stream`、`ESFrameMain.len_inflight` | 字段块片段按发送顺序拼接；消息体是已收 DATA 内容的拼接；流量控制长度 = 消息体长度 + 填充；连接级记账用帧长度表达 | `XInv` |
| `ESFrameMain.end_only_cont`、`ESFrameMain.no_send_after_end`、`ESFrameMain.deliver_complete` | END_STREAM 之后只有 CONTINUATION；发送端终态后不能发 DATA 或 HEADERS；交付时两端都已终止、没有在途帧与未完成字段块，消息体完整 | `XInv` |
| `INVMsg.MsgInv`、`INVMsg.Phase`、`INVMsg.msginv_init`、`INVMsg.msginv_step`、`INVMsg.msginv_run`、`INVMsg.phase_consistency` | 消息语义联合不变量：`XInv` 加逐流消息阶段条件；初态成立、每步保持、沿任意有限执行保持 | 无 |
| `INVMsg.rout_mstep`、`INVMsg.rout_keeps_head`、`INVMsg.xrecv_keeps_head` | 接收端的消息更新是消息步骤；最终响应头之后消息身份不变 | `XInv` |
| `INVMsg.malformed_no_delivery`、`ESMsgMain.body_len` | 发现畸形的一步不交付；消息体长度等于已收 DATA 内容长度 | `XInv` |
| `INVBi.BInv`、`INVBi.binv_init`、`INVBi.binv_step`、`INVBi.binv_run`、`INVBi.binv_reach` | 双向联合不变量：`XInv`、键与提交一致、响应发送需方法已知、请求记录与连接的记账、字段块归属；初态成立、每步保持 | 无 |
| `ESBiMain.rm_step`、`ESBiMain.rm_run`、`ESBiMain.meth_isolation` | 请求方法确定后不变；一步只能确定接收首部的那个流的方法 | 无 |
| `ESXMain.XInv`、`ESXMain.x_inv` | INV131、INV139：跨协议联合身份不变量（`BInv`、ES180 可达与 `JInv`、提交序列 = 翻译记录、流键不重复、来源合法、派发来自翻译记录），任意有限联合前缀成立 | ES180 合同 |
| `INVX.SentOrd`、`INVX.sent_order` | INV137：同一后端连接、同一代次上，先写出的派发在更前的连接位置 | 无 |
| `ESBridgeRun.RInv`、`ESBridgeRun.rinit_inv`、`ESBridgeRun.rinit_step`、`ESBridgeRun.rrun_rel` | INV141–INV143：跨模型对应不变量，初始成立，每接受一帧保持，ES 的一步在具体的一步存在时存在 | 字段块纪律 |
| `ESBridgeRun.msg_rel` | INV144：ES 消息完整时具体输入的首部与正文 | 无 |
| `ESBridgeSim.Inv`、`ESBridgeJoint.SimR`、`ESBridgeSim.inv_init`、`ESBridgeSim.dinv_init` | INV151–INV152：到 ES240 完整状态的模拟不变量，初始成立 | 无 |
| `ESBridgeSim.inv_life`、`ESBridgeSim.inv_win`、`ESBridgeSim.post_inv` | INV154–INV156：生命周期、资源记账、交付日志 | 无 |
| `ESBridgeSim.sim_run`、`ESBridgeSim.sim_bevs` | INV159：有限帧序列上保持模拟 | `no_rst`、`rsum ≤ W`、`limit ≤ lim` |
| `ESStream.SInv`、`ESStream.sinv_init`、`ESStream.sinv_step`、`ESStream.sinv_run` | INV161、INV169：流式联合不变量，初始成立，每步保持，任意有限执行成立 | `Mono`、`FinC` |
| `ESStream.step_mono`、`ESStream.run_mono`、`ESStream.progress`、`ESStream.cstream_src` | INV162–INV167：接收与写入只延长、已提交不变、三种进度、连接字节的来源 | `Mono`、`PrefixC` |
| `ESStreamH2.inv170` | INV168、INV170：已提交写入 = `serialize t (accept …)` | `BfClVerbatim`、非 `TrMergeIfSafe` |
| `ESStreamLife.LInv`、`ESStreamLife.linv_init`、`ESStreamLife.linv_step`、`ESStreamLife.linv_run` | INV171、INV172、INV179：生命周期联合不变量（含后端提交的 `BTile`），每步保持，任意有限执行成立 | 保守策略、六条合同 |
| `ESStreamLife.read_next`、`ESStreamLife.no_reattribution`、`ESStreamLife.member_output` | INV173、INV175、INV176：下一次后端读取只能读到下一个完整请求；未完成输出不被提交；输出是完整翻译或合法翻译的真前缀 | 同上 |
| `ESStreamLife.stream_head_done`、`ESStreamLife.kill_stream`、`ESStreamLife.close_inv` | INV177、INV178：代上除最后一个外都已前端提交；中止不改变代的字节；关闭保持不变量 | 不变量 |
| `ESStreamLife.inv180`、`ESStreamLifeH2.inv180_h2` | INV180：正常路径投影为 ES-VI-E2-A 的执行，`Concl280` 对投影成立 | `cl`、翻译合同、`FinC` |
| `ESStreamResp.RInv`、`ESStreamResp.rinv_init`、`ESStreamResp.rinv_step`、`ESStreamResp.rinv_run`、`ESStreamResp.rinv_reach` | INV181、INV189：请求与响应的联合不变量，每步保持，任意有限执行成立 | 保守策略、六条合同、`EfC` |
| `ESStreamResp.deliv_owner`、`ESStreamResp.deliv_step` | INV182：投递的响应属于唯一的请求，此后不变 | 同上 |
| `ESStreamResp.resp_no_request`、`ESStreamResp.rl_keeps` | INV183–INV185：响应事件不改请求侧；请求侧事件（含中止）不改响应事实，后端提交只延长 | 无；不变量 |
| `ESStreamResp.reuse_both`、`ESStreamResp.closed_both`、`ESStreamLife.stream_frozen` | INV186、INV187：复用需要两侧完成；关闭的代两侧冻结 | 不变量 |
| `ESStreamLifeH2.ivfin2` | INV188：实例的 `IVFin` 对每个配置成立 | 无 |
| `ESStreamResp.inv190` | INV190：请求侧是 E2-B 的执行，`Concl290` 成立 | 同 INV181 |
| `ESXRoute.XRInv`、`ESXRoute.xrinv_init` | INV191：转发项的流是对应交出响应的路由 | ES250 的前提 |
| `ESXRoute.route_chain` | INV192、INV193：唯一来源提交，反向映射恢复原始流 | 同上 |
| `ESXRoute.route_interim` | INV194：信息响应保持归属 | 同上 |
| `ESXRoute.fwd_final_once` | INV195：每流至多一项最终响应 | 同上 |
| `ESStreamRoute.fwd_keeps` | INV196：转发不改变请求与响应事实 | E2-C 的前提 |
| `ESXRoute.term_no_delivery` | INV197：终止的流没有新的投递 | ES250 的前提 |
| `ESXRoute.fwd_isolation` | INV198：跨连接与跨代隔离 | 同上 |
| `ESXRoute.xrinv_reach`、`ESStreamRoute.srinv_reach` | INV199：有限执行保持不变量 | 同上 |
| `ESXRoute.es310` | INV200：接入 ES310，复用 `XInv` | 同上 |
| `ESXResp.YInv`、`ESXResp.yinv_init` | INV201：转发、发送与帧日志的联合不变量 | ES250 的前提 |
| `ESXResp.sends_run`、`ESXResp.gen_key` | INV202：发送保持提交身份与流身份 | 同上 |
| `ESRespConv.cv_status` | INV203：状态码保持 | 无 |
| `ESRespConv.kept_up` | INV204：保留字段保持 | 无 |
| `ESRespConv.cv_frames_body`、`ESXResp.deliv_source` | INV205：正文与长度保持 | ES250 的前提 |
| `ESRespConv.cv_head`、`ESRespConv.cv_none` | INV206：特殊响应遵守方法上下文 | 无 |
| `ESRespConv.cv_realize` | INV207：分帧不改变内容 | 编码与解码状态一致 |
| `ESXResp.deliv_source` | INV208：实际交付满足 ES310 路由 | ES250 的前提 |
| `ESXResp.yinv_reach` | INV209：有限执行保持不变量 | 同上 |
| `ESXResp.es320` | INV210：ES320 复用 ES230、ES240、ES310 | 同上 |
| `ESXSync.CSync`、`ESXSync.YSync` | INV211：编解码同步不变式 | ES250 的前提、契约 |
| `ESXSync.planx`、`ESXSync.itx_in`、`ESXSync.planx_some` | INV212：已编码字段块有唯一来源 | 同上 |
| `ESXSync.CSync` | INV213：在途字段块保持连接顺序 | 同上 |
| `ESXSync.rpc_app`、`ESXSync.rpc_sids` | INV214：分段重放不改变解码，DATA 不改变解码器状态 | 无 |
| `ESXSync.sid_other`、`ESXSync.csync_recv` | INV215：共享解码器不破坏字段归属 | 同上 |
| `ESXSync.csync_recv`、`ESXSync.csync_lift` | INV216：丢弃与重置路径保持必要的状态更新 | 同上 |
| `ESXSync.keys_fresh`、`ESXSync.csync_lift` | INV217：新连接代从初始状态开始 | 同上 |
| `ESXSync.es330` | INV218：交付保持状态码、正文、字段与 trailers | 同上、`info_st` |
| `ESXSync.ysync_reach` | INV219：有限执行保持不变量 | 同上 |
| `ESXSync.es330_main` | INV220：接到 ES330 并加强 ES320 | 同上 |
| `ESXStream.ZInv`、`ESXStream.zinv_init`、`ESXStream.zinv_step` | INV221：流式与 HTTP/2 帧执行的联合不变式 | ES300 的合同、ES330 的契约 |
| `ESXStream.ZCore`、`ESXStream.es332` | INV222：提交身份与流式请求身份唯一对应 | 同上 |
| `ESXStream.es333` | INV223：方法上下文一致 | 同上、`HvC` |
| `ESXStream.es334`、`ESXStream.Kept` | INV224：正文推进与 DATA 投影一致 | 同上 |
| `ESXStream.es335` | INV225：正常响应转换保持来源与语义 | 同上、`info_st` |
| `ESXStream.es336` | INV226：提前响应来源唯一且不产生伪提交 | 同上 |
| `ESXStream.es337` | INV227：流式路径上的编解码同步 | 同上 |
| `ESXStream.zabort_step`、`ESXStream.es338_abort` | INV228：重置与跨代交付隔离 | 同上 |
| `ESXStream.zinv_reach` | INV229：有限执行保持不变量 | 同上 |
| `ESXStream.es340` | INV230：接到 ES340 | 同上 |
| `ESE2E.EndToEndSafe`、`ESE2E.Safe7` | INV231：两条路径共用的端到端不变式 | 定义 |
| `ESE2E.es342_buffered`、`ESE2E.es342_streaming` | INV232：原始提交唯一 | 各路径的前提 |
| `ESE2E.es342_buffered`、`ESE2E.es342_streaming` | INV233：后端提交来源唯一 | 同上 |
| `ESE2E.deliv_bidir` | INV234：正向与反向身份一致 | 无 |
| `ESE2E.es345`、`ESE2EBody.body_reach`、`ESE2EBody.es345_body` | INV235：请求语义；流式正常路径正文完整相等，除非流的请求已变坏 | 各路径的前提 |
| `ESE2E.EndToEndSafe` | INV236：响应语义与编解码同步 | 同上 |
| `ESE2E.es347_once_buffered`、`ESE2E.es347_once_streaming` | INV237：至多一次最终交付 | 同上 |
| `ESE2E.es347_abort_streaming`、`ESE2E.es347_send_buffered` | INV238：提前响应、中止与跨代隔离 | 同上 |
| `ESE2E.es350_buffered`、`ESE2E.es350_streaming` | INV239：有限执行保持不变量 | 同上 |
| `ESE2E.es350`、`ESE2E.E2EContracts`、`ESE2EWitness.contracts` | INV240：接到 ES350，依赖审计 | `E2EContracts` |
| `ESFinal.inv_final` | INV-F：INV v1.0 统一入口，两条路径上 `YInv`、`YSync`、`ZInv`、`VBody` 在每个可达状态成立 | `E2EContracts` |

## 8. 证明与证伪 PF（PF01–PF80）

抽象轨迹语义上的定理，不依赖任何 HTTP 定义。经典原则只作显式前提或等价式的一边（`PFLogic.LEM`、`PFLogic.DNE`、`PFLogic.MP`、`PFLogic.LPO`）。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PFTrace.safe_violation_exclusive` | `Safe` 与 `Violation` 互斥 | — |
| `PFDual.calib_not_safe_violation_dne` | 「¬Safe ⇒ Violation」对所有系统成立 ⇔ DNE | — |
| `PFDual.calib_not_safe_violation_mp` | 同一命题在 nat 上可判定性质的全体上 ⇔ Markov 原则 | — |
| `PFDual.calib_dichotomy_lem`、`PFDual.calib_dichotomy_lpo` | 「Safe ∨ Violation」对所有系统 ⇔ LEM；nat 可判定类上 ⇔ LPO | — |
| `PFDual.finite_dec_dual` | 有限轨迹集合、可判定性质上两个对偶都构造地成立 | 有限、可判定 |
| `PFProof.single_failure_not_unprovable` | 有限燃料的证明搜索失败不推出不可证明 | — |
| `PFProof.unprovable_safe_not_implies_violation` | 可靠系统中「安全」不可证不推出违反 | — |
| `PFProof.sound_complete_negcomplete_iff_dec` | 可靠完备系统否定完备 ⇔ 语义可判定 | 可靠、完备 |
| `PFDecide.sound_both_iff` | 两向可靠的判定器：答安全 ⇔ Safe，答违反 ⇔ Violation，且 Safe ∨ Violation | 判定器两向可靠 |
| `PFDecide.seq_sound_both_lpo`、`PFDecide.seq_sound_complete_wlpo` | 对 nat 可判定类构造这样的判定器 ⇒ LPO；只判定安全 ⇒ WLPO | — |
| `PFDecide.upto_not_safe` | 有界观察下的安全不推出完整安全 | — |
| `PFVerdict.unknown_on_both`、`PFVerdict.unknown_at_fuel_uninformative` | 可靠验证器可在安全与违反的系统上都答 Unknown；有限资源下的 Unknown 不区分两者 | — |
| `PFVerdict.vsound_complete_iff` | 可靠完备的三值验证器与语义真值逐值等价 | 可靠、完备 |
| `PFRoute.pf15_partial_sound` | 部分证明给出「剩余义务 ⇒ 目标」 | — |
| `PFRoute.pf14_necessary_refute`、`PFRoute.pf14_sufficient_refute_not_sound` | 否定必要条件推出目标为假；否定充分条件不提供信息 | — |
| `PFRoute.pf17_route_failure_not_falsity`、`PFRoute.pf17_spec_barrier` | 证明路线失败不推出目标为假；不变式太弱时路线失败而系统安全 | — |
| `PFRoute.pf17_model_barrier` | 模型假设允许反例时，只从模型假设推出义务的路线都不存在 | — |
| `PFRoute.pf17_route_refute_violation` | 否定的义务蕴含一条具体轨迹为好时，构造地得到 Violation | 该轨迹在所有世界中允许 |
| `PFInfo.stle_entails` | 增加有效证据不削弱已建立的保证 | 路线与框架不变 |
| `PFInfo.forget_information_loss`、`PFInfo.forget_loses_general` | 两个部分证明状态都压成 Unknown，但一个严格蕴含更多结论 | — |
| `PFCons.sat_not_entails_false`、`PFCons.cons_sat_dne` | 可满足的状态不蕴含 False；「一致 ⇒ 可满足」对所有框架 ⇔ DNE | — |
| `PFCons.entails_all_iff_unsat` | 状态蕴含一切 ⇔ 不可满足（空真蕴含） | — |
| `PFCons.valid_nv` | 对实际世界正确的状态，其保证非空且在实际世界成立 | 状态正确 |
| `PFCons.merge_valid`、`PFCons.pmerge_valid` | 对同一世界正确的证据合并后仍正确；路线状态不冲突 | 同一世界 |
| `PFCons.pf27_indirect_conflict`、`PFCons.pf27_pairwise_not_joint` | 分别（两两）可满足的证据合并后可以不可满足，即使没有同一义务上的冲突 | — |
| `PFCons.top_iff_unsat`、`PFCons.pf28_decided_top` | 信息序的最大元恰好是不可满足状态；完全决定、压成 VSafe 的状态可以不可满足 | — |
| `PFCons.cond_nv_iff`、`PFCons.refuted_residual_vacuous` | 条件性保证在前件与事实相容时等价于非空保证；有义务被否定后「剩余义务 ⇒ 目标」空真 | — |
| `PFCons.forgetx_violated_level`、`PFCons.forgetx_violation_upgrade_dne` | 路线压缩的 VViolated 只承诺 ¬Safe；统一升级为 Violation ⇔ DNE | 路线精确、状态正确 |
| `PFTransfer.safe_transfer` | 模型安全迁移到具体系统 | 覆盖（过近似）、性质保持 |
| `PFTransfer.violation_transfer`、`PFTransfer.notsafe_transfer` | 模型中的违反（¬Safe）迁移到具体系统，构造见证 | 欠近似、违反可见 |
| `PFTransfer.spurious_counterexample`、`PFTransfer.notsafe_not_transfer` | 只有覆盖与保持时，模型中的违反与 ¬Safe 都不迁移 | — |
| `PFTransfer.exact_transfer_iff` | 精确抽象下 Safe 与 Violation 两个方向都等价 | 精确、两种保持 |
| `PFTransfer.transfer_under`、`PFTransfer.assumption_not_dropped` | 迁移保留拉回的模型假设；假设不能自动消去 | 覆盖、性质保持 |
| `PFTransfer.abs_sat_not_conc`、`PFTransfer.transfer_under_vacuous` | 模型非空不推出具体系统非空；迁移后的条件性保证可能空真 | — |
| `PFTransfer.pull_valid_gap` | 抽象状态在某个抽象世界正确，不推出在实际具体世界的像上正确 | — |
| `PFTransfer.safe_transfer_comp`、`PFTransfer.chain_transfer`、`PFTransfer.comp_unproved_layer` | 多层迁移组合成端到端迁移；中间一层缺少保持时失败 | 每层覆盖与保持 |
| `PFExpress.preserves_not_expresses`、`PFExpress.unexpressible_but_transferable` | 性质保持不蕴含精确表达；不可表达的性质仍可有非空的充分保证并迁移安全 | — |
| `ProfileAssure.upper_covers`、`ProfileAssure.upper_safe_transfer` | `Upper` 恰好是 PF 的覆盖；profile 上的安全迁移到实现的接受语言 | — |
| `ProfileAssure.accept_not_parse` | 接受语言的覆盖不给出解析层覆盖，解析结果的性质不迁移 | — |
| `ProfileAssure.consistency_no_cover`、`ProfileAssure.probe_check_needed` | 观察一致的安全 profile 不推出实现安全；合同界限可靠而推断结果不可靠 | — |
| `ProfileAssure.contract_transfer`、`ProfileAssure.hcontract_transfer` | 合同（及探针检查）作为显式前提时安全迁移到实现 | 合同 |
| `ProfileAssure.candidate_assurance`、`ProfileAssure.c1_c3_not_c2`、`ProfileAssure.no_c1_vacuous`、`ProfileAssure.c3_needed` | 候选集合的实际覆盖（C2）与全部安全（C3）推出实现安全；C2 ⇒ C1，三者是三种不同的保证责任而非相互独立的必要条件：缺 C2 时实现可以违反，缺 C1 时 C3 空真，缺 C3 时模型层不安全 | 实际覆盖 |
| `ProfileAssure.cjudge_sound`、`ProfileAssure.cviolated_upper_not_enough` | 候选三值结论在上下界都有时可靠；只有上界时「全部违反」可以是虚假反例 | 上界、下界 |
| `ProfileAssure.pf47_jointly_unsat`、`ProfileAssure.c3_monotone`、`ProfileAssure.c2_lost` | 分别一致的观察证据可以联合不一致；增加证据保持全部安全，可能丢失非空与实际覆盖 | — |
| `PFAssure.reported_holds`、`PFAssure.residual_unsound` | 主张有效、证据可靠、剩余义务为空 ⇒ 主张成立；剩余不空就报告不可靠 | 证据可靠 |
| `PFAssure.chain_valid`、`PFAssure.chain_keeps_hyps`、`PFAssure.chain_report_needs`、`PFAssure.drop_unsound` | A ⇒ P 与 B ∧ P ⇒ Q 组合成 A ∧ B ⇒ Q，假设一个不丢；Q 只有在 A、B 都解除时才能报告；丢掉 A 不可靠 | 结论编号一致 |
| `PFAssure.external_not_dropped`、`PFAssure.derive_keeps_ext`、`PFAssure.circular_unsound` | 外部证据在报告与依赖中都不会被吞掉；循环依赖不给出保证 | — |
| `PFAssure.vle_not_total`、`PFAssure.model_proof_vs_tests`、`PFAssure.no_faithful_level` | 多维证据是偏序不是全序；函数模型的全称证明与真实程序的有限测试不可比较；不存在忠实反映偏序的一维等级 | 维数 ≥ 2 |
| `PFAssure.level_separation`、`PFAssure.axiom_closed_not_real` | 逻辑闭合、显式前提、精化、部署四层互不蕴含；公理闭合的有效主张仍可不成立 | — |
| `PFAssure.mono_report`、`PFAssure.widen_loses` | 增加证据保持报告与外部证据清单；放宽范围或增加假设可能失去保证 | — |
| `PFAssure.report_full_sound_checked`、`PFAssure.report_cond_lists`、`PFAssure.full_vacuous` | 计算得到的 `Full` 在 Checked 与 Derived 证据都可靠时给出主张成立（无派生历史时 Derived 可靠是前提，见下一行 PFCert）；`ConditionalOn` 恰好列出用到的外部证据；`Full` 还需非空 | — |
| `AssureMatrix.nginx_envoy_incomparable`、`AssureMatrix.envoy_nginx_level_lossy`、`AssureMatrix.report_env_none` | assurance 矩阵中 nginx 与 Envoy 的证据不可比较，取最低的等级有损；`EnvoyPair.pair_ngx_env` 的报告剩下两条精化、一条部署假设 | — |
| `PFCert.valid_history_derived_ok`、`PFCert.circular_not_history` | 有效派生历史（每步只用之前的状态）加可靠的基础证据 ⇒ 派生证据可靠；循环派生不是有效历史 | 基础证据可靠 |
| `PFCert.cert_full_sound`、`PFCert.computed_full_unsound` | 认证的 `Full` 只需 Rocq 检查的部分可靠；只计算得到的 `Full` 可以不可靠 | Checked 证据可靠 |
| `PFCert.cert_cond_trace`、`PFCert.src_split_partition` | `ConditionalOn` 的每个外部证据都能沿依赖追溯；外部证据按 Rocq、外部工具、人工与环境三种来源划分 | — |
| `PFCert.intended_holds`、`PFCert.holds_not_intended`、`PFCert.report_blind_to_intent` | 实现满足规范与规范充分表达想要的性质分开：两者合起来才给出想要的性质，报告看不出充分性 | 充分性 |
| `AssureMatrix.na_zero_vs_applicable` | 「不适用」读作零证据与只取适用维度的两种取最低只在规约核心与缓存上不同 | — |
| `AssureAudit.audit_summary_values`、`AssureAudit.reconcile_levels`、`AssureAudit.audit_sd` | 六类语义层十三份认证报告：只有模型层主张到 `Full`；与 assurance 等级一致之处与差异；SD 的充分性待外部审阅 | 登记的外部证据 |
| `PFEvidence.finite_support_general`、`PFEvidence.supported_not_established`、`PFEvidence.cert_status_sound` | 有限支持推不出全称命题；依赖 Supported 证据的报告被标记，这些证据始终需要信任 | — |
| `PFEvidence.str_le_sound`、`PFEvidence.obs_not_full`、`PFEvidence.obs_goal_transfer` | 精化强度的蕴含格及其严格性；只经过观察的目标在观察等价下迁移 | — |
| `PFEvidence.nv_unknown_both`、`PFEvidence.nonvac_false_not_empty` | 没有非空见证不等于范围为空 | — |
| `PFUnify.unified_assurance`、`PFUnify.unified_instance` | 统一安全保证：认证的模型保证加覆盖与保持推出具体系统安全，迁移条件是报告中列出的外部假设；全部前提可同时满足 | 外部假设清单 |
| `PFUnify.cert_partial_sound`、`PFUnify.route_residual_iff` | 未完成的证明在剩余义务下给出保证；与 PF-II 的路线剩余义务一致 | 剩余义务 |
| `PFUnify.five_closed_intended`、`PFUnify.five_separation` | 逻辑、充分性、精化、证据、部署五维都闭合才推出想要的性质；任何一维可以单独失败 | — |
| `AssureAudit.audit_v2_diff`、`AssureAudit.audit_open_by_dim`、`AssureAudit.audit_five_values` | 重算的审计报告与 PA-II 的差异；按维度列出的未履行前提；没有一份证书五维全部闭合 | 登记的外部证据 |
| `PFClosure.q1_failure_not_unsafe`、`PFClosure.q4_discharged_not_trustworthy`、`PFClosure.q7_no_single_level` | 研究问题的闭合：证明失败不推出不安全；义务完成仍需有效性与非空性；单一等级不能完整表达可信程度 | — |

## 9. 互操作语言 IL（IL01–IL180，IL-F01–IL-F05；IL v1.0 已冻结）

接收者族上的三层语言 `ILw`、`ILs`、`ILp`（`theories/ILCore.v`），严格性与空真见证在 `theories/ILWitness.v`。观察只到方法、请求目标、内容。抽象码论在 `theories/ILCode.v`，HTTP 实例在 `theories/ILByte.v`，在线解码在 `theories/ILOnline.v`，一般在线刻画与有限资源在 `theories/ILFinite.v`，剩余等价与最小状态在 `theories/ILResidual.v`，计算性边界在 `theories/ILCompute.v`，RFC profile 归约在 `theories/ILProfile.v`，`qw_ok` 与 Persistent IL 的精确关系在 `theories/ILSender.v`，声明式接收与发送语言在 `theories/ILSyntax.v`，独立接收语法与缺口分解在 `theories/ILRecv.v`，语法树恢复、精确码表与在线实现在 `theories/ILDecode.v`，状态下界在 `theories/ILResource.v`，可表示性判定与 Persistent 在线实现在 `theories/ILRepr.v`，Weak 语言的语言论刻画在 `theories/ILWeak.v`，等待语义与可延伸性在 `theories/ILPending.v`，写出上 Weak 判定性的边界在 `theories/ILDecide.v`，与 ES 执行语义的连接在 `theories/ILExec.v`，与 SD 请求走私定义的连接在 `theories/ILSD.v`，统一入口在 `theories/ILConsolidate.v`（IL v1.0 冻结，总结见 [`interoperability-language-summary.md`](interoperability-language-summary.md)）。详见 [`il-v1.md`](il-v1.md)、[`il-v2.md`](il-v2.md)、[`il-v3.md`](il-v3.md)、[`il-v4.md`](il-v4.md)、[`il-v5.md`](il-v5.md)、[`il-v6.md`](il-v6.md)、[`il-v7.md`](il-v7.md)、[`il-v8.md`](il-v8.md)、[`il-v9.md`](il-v9.md)、[`il-v10.md`](il-v10.md)、[`il-v11.md`](il-v11.md)、[`il-v12.md`](il-v12.md)、[`il-v13.md`](il-v13.md)、[`il-v14.md`](il-v14.md)、[`il-v15.md`](il-v15.md)、[`il-v16.md`](il-v16.md)、[`il-v17.md`](il-v17.md)、[`il-v18.md`](il-v18.md)、[`il-v19.md`](il-v19.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ILCore.weak_iff_gamma` | `gamma W be` ⇔ `be [] = None` 且 `W` 中每个写出 `weak_at be` | — |
| `ILCore.ILp_ILs`、`ILCore.ILs_ILw` | `ILp ⊆ ILs ⊆ ILw` | — |
| `ILCore.compatW_iff`、`ILCore.compatS_iff`、`ILCore.compatP_iff` | 兼容 ⇔ `WF B` 且包含于对应的 IL | — |
| `ILCore.ILw_is_greatest`、`ILCore.ILs_is_greatest`、`ILCore.ILp_is_greatest` | 每层 IL 是最大兼容语言（基础性质，展开定义即得） | `WF B` |
| `ILCore.ILw_unique`、`ILCore.ILs_unique`、`ILCore.ILp_unique` | 任何极大兼容语言外延等于对应的 IL | `WF B` |
| `ILCore.maximal_greatest`、`ILWitness.maximal_not_greatest` | 并封闭时极大即最大；不并封闭时可有两个极大、没有最大 | — |
| `ILCore.not_WF_no_compat`、`ILWitness.ilw_without_wf` | 有成员从空输入读出请求时没有任何兼容语言，即使 `ILw` 非空 | — |
| `ILCore.empty_compat`、`ILCore.fempty_all`、`ILWitness.all_reject` | 空语言兼容 ⇔ `WF`；空族的 IL 是全体写出；全拒绝时 `ILw` 为全体、`ILs`、`ILp` 为空 | 后者要求族非空 |
| `ILCore.ILw_antitone`、`ILCore.ILw_plus`、`ILWitness.antitone_strict` | 族变大语言变小；不交并的语言是交集；严格 | — |
| `ILCore.il_galois`、`ILCore.il_gamma_il` | `WF B ∧ L ⊆ ILw B` ⇔ `B` 是 `gamma L` 的子族；`ILw ∘ gamma ∘ ILw = ILw` | — |
| `ILCore.il_compose`、`ILCore.compat_compose` | 写出在 Weak IL 中，族的每个成员 `NoSmuggle` | `WF B` |
| `ILCore.ils_compose_progress` | Strong：观察到的前缀非空 | `WF B` |
| `ILCore.ilp_exact` | Persistent：燃料足够时观察到的恰好是全部转发 | `WF B` |
| `ILWitness.weak_not_strong`、`ILWitness.strong_not_pers`、`ILWitness.compat_strict` | 三层严格（抽象接收者） | — |
| `ILWitness.single_not_weak`、`ILWitness.accept_not_weak`、`ILWitness.weak_no_progress` | 单独读对不够；接受不等于一致；Weak 不是可用性 | — |
| `ILCore.ctl_weak_spec`、`ILCore.ok_pers_spec`、`ILCore.dev_weak_ngx_hap` | 已有写出类在全体 profile 族、nginx/HAProxy 模型族的 IL 中 | — |
| `ILByte.ilp_coherent`、`ILByte.ilp_prefix_view`、`ILByte.blp_prefix_free` | Persistent IL：编码相同则观察相同；码字后接 `s` 仍是码字则 `s = []` | 族非空 |
| `ILByte.ilp_nonempty` | Persistent IL 的码字非空 | 族非空、`WF B` |
| `ILCode.code_ud`、`ILByte.ilp_ud_code` | 非空、前缀、一致 ⇒ 唯一可解码（码论证明） | — |
| `ILCode.decoder_ud`、`ILByte.ilp_ud_exact` | 存在实现语言的解码器 ⇒ 唯一可解码（执行证明） | — |
| `ILCode.code_ud_premises`、`ILCode.ud_not_prefix_free` | `code_ud` 的三个前提各不可少；唯一可解码不推出前缀码，也不推出可实现 | — |
| `ILByte.ils_coherent`、`ILByte.ils_not_prefix_free`、`ILByte.ilw_not_coherent`、`ILCode.layer_witnesses` | Strong 保一致与非空但不保前缀与唯一可解码；Weak 都不保 | — |
| `ILByte.ilp_writes_not_unique` | 唯一的是观察，不是写出 | — |
| `ILCode.rel_char`、`ILCode.rcan_total_iff` | 函数关系实现 ⇔ 非空、前缀、一致；其全域性 ⇔「以码字开头」的排中 | — |
| `ILCode.finite_char` | 有限语言：Rocq 解码器存在 ⇔ 非空、前缀、一致 | 符号相等可判定 |
| `ILCode.table_char` | 任意语言：必要条件为非空、前缀、一致；加可计算精确码表则充分 | 码表 |
| `ILByte.qw_ok_code` | 写出器的写出是码字非空、观察一致、唯一可解码的前缀码 | — |
| `ILOnline.chunk_invariance`、`ILOnline.bytes_invariance` | 任意分块（含空块、逐字节）与整段输入的提交序列和最终状态相等 | 任意在线解码器 |
| `ILOnline.output_monotone`、`ILOnline.reject_absorbing` | 追加输入不撤销提交；拒绝不可恢复 | 任意在线解码器 |
| `ILOnline.online_seq`、`ILOnline.online_boundary` | 码字序列被完整读出；码字恰在最后一个符号处提交 | `OnlineRealizes` |
| `ILOnline.online_offline`、`ILOnline.online_code` | 在线解码器给出离线解码器；在线可实现推出非空、前缀、一致 | — |
| `ILOnline.odec_realizes`、`ILOnline.tbl_odec_realizes`、`ILOnline.fin_odec_realizes` | 由码表（与扩展测试）构造在线解码器；有限语言在无码字可接时立即拒绝 | 非空、前缀、一致 |
| `ILOnline.finite_online_char`、`ILOnline.finite_online_offline` | 有限语言：在线可实现 ⇔ 非空、前缀、一致 ⇔ 离线可实现 | 符号相等可判定 |
| `ILOnline.online_table_char` | 任意语言：必要条件为三条码性质；加可计算精确码表则充分 | 码表 |
| `ILFinite.online_exact_table` | 在线解码器给出精确码表：第一次提交恰在末尾的输入恰是码字 | `OnlineRealizes` |
| `ILFinite.online_char` | 任意语言：在线可实现 ⇔ 非空、前缀、一致 ∧ 存在精确码表 | — |
| `ILFinite.fin_reach_inv`、`ILFinite.fin_buffer_bound`、`ILFinite.fin_step_bound` | 有限构造的缓存为空或码字的非空真前缀，长度 `≤ M − 1`；步内临时缓存 `≤ M` | 有限语言，无需码性质 |
| `ILFinite.fin_state_bound`、`ILFinite.fin_finite_state` | 可达状态至多 `1 + |P|` 个 | 有限语言 |
| `ILFinite.fsd_realizes`、`ILFinite.fsd_carrier` | 状态类型为 `Fin.t (1 + |P|)` 的解码器实现有限码 | 非空、前缀、一致 |
| `ILFinite.fin_prompt_reject` | 有限构造拒绝 ⇔ 没有码字以已读符号开头 | 有限语言 |
| `ILFinite.l1_not_finite`、`ILFinite.l2_finite`、`ILFinite.l3_not_finite` | `{0ⁿ1ⁿ2}` 在线但无有限状态实现；`{0ⁿ1}` 无限而单状态；同样的帧以 `n` 为观察则无有限状态实现 | 见证 |
| `ILFinite.finite_resource_char` | IL40 汇总 | — |
| `ILResidual.req_congr`、`ILResidual.trans_complete`、`ILResidual.trans_extend` | 剩余等价对追加输入同余；等价前缀在完成与真延伸后缀上行为一致 | `OnlineRealizes` |
| `ILResidual.same_state_req`、`ILResidual.state_res` | 到达同一运行状态的前缀剩余等价；剩余由状态决定 | `OnlineRealizes` |
| `ILResidual.state_lower_bound`、`ILResidual.state_count_bound`、`ILResidual.unbounded_not_finite` | `k` 个两两不等价活前缀 ⇒ 至少 `k` 个可达运行状态；无界 ⇒ 无有限状态实现 | 任意正确解码器 |
| `ILResidual.rt_realizes`、`ILResidual.rt_finite` | 合法剩余表给出有限状态在线实现 | 非空、前缀、一致 |
| `ILResidual.rt_minimal` | 约化剩余表的解码器达到状态下界；活前缀恰与一个代表等价 | 非空、前缀、一致 |
| `ILResidual.compress_const`、`ILResidual.compress_view`、`ILResidual.reject_free` | `{00, 10}`：常量观察最小 2 态（前缀构造 3 态），不同观察最小 3 态；拒绝策略不唯一 | 见证 |
| `ILResidual.finite_state_char` | 有限状态可实现：必要条件（码性质、精确码表、剩余类有界）与充分条件（剩余表） | — |
| `ILCompute.shorten`、`ILCompute.table_ok` | 首次提交前可达的状态由短于状态数的字达到；有限状态解码器给出合法剩余表 | 有限字母表 |
| `ILCompute.finite_state_iff` | 有限状态在线可实现 ⇔ 三条码性质 ∧ 存在剩余表 | 有限字母表（`ILCompute.byte_fin`） |
| `ILCompute.offline_downward`、`ILCompute.lp_online`、`ILCompute.separation_iff` | 离线可实现对子语言封闭；`{0ⁿ1 \| P(n)}` 在线可实现 ⇔ `P` 可判定；该族中离线/在线分离 ⇔ 存在不可判定谓词 | — |
| `ILCompute.prompt_ext_dec`、`ILCompute.prompt_char` | 即时拒绝可实现 ⇔ 在线可实现 ∧ 非空前缀可延伸性可判定 | — |
| `ILCompute.lq_separation` | `{0ⁿ1 0ᵐ1 \| Q(n,m)}` 总是在线可实现；`∃m Q` 不可判定时不能即时拒绝 | — |
| `ILCompute.realizability_hierarchy` | IL-III 可实现性层次汇总 | — |
| `ILProfile.be_spec_mono`、`ILProfile.pers_up`、`ILProfile.strong_up`、`ILProfile.weak_down` | profile 序上接受单调（观察与剩余不变）；Persistent、Strong 向上传播，Weak 向下传播 | `profile_le` |
| `ILProfile.ilp_strict`、`ILProfile.ils_strict`、`ILProfile.ils_ilp_spec` | `fam_spec` 的 Persistent、Strong 语言等于 `strict` 的；二者在 `fam_spec` 上相等 | 任意写出 |
| `ILProfile.ilw_lenient`、`ILProfile.weak_strict_not_all`、`ILProfile.pers_lenient_not_all` | Weak 语言等于 `lenient` 的；两个代表不能互换 | 任意写出 |
| `ILProfile.be_spec_suffix`、`ILProfile.pers_once`、`ILProfile.once_not_pers` | 每个 profile 后缀稳定；后缀稳定时 Persistent ⇔ 单次完整解析；否则不然 | — |
| `ILProfile.ilp_spec_char`、`ILProfile.ilp_dec_ok` | `ILp fam_spec w ⇔ be_spec strict (qw_bytes w) = Some (观察, [])`；可执行判定正确且完备 | 任意写出 |
| `ILProfile.rfc_reduction` | IL-IV-A 汇总 | — |
| `ILSender.ilp_closed`、`ILSender.ils_closed`、`ILSender.ilw_closed` | 三层 IL 对观测等价 `oeq`（字节与观察相同）封闭 | 任意族 |
| `ILSender.sat_least`、`ILSender.sat_sub_iff`、`ILSender.sat_ok_ilp` | `Sat L` 是包含 `L` 的最小 `oeq` 封闭语言；饱和之间的包含 ⇔ 字节+观察投影包含；`Sat qw_ok ⊆ ILp fam_spec` | — |
| `ILSender.repr_strict`、`ILSender.ok_loc`、`ILSender.loc_sat`、`ILSender.loc_strict` | 对象层 `qw_ok ⊊ qw_ok_loc ⊊ Sat qw_ok`，投影相同（块长写出器、字段切分） | — |
| `ILSender.proj_bridge`、`ILSender.sat_ilp_iff` | 同一 `ILp B` 内字节包含 ⇔ 字节+观察包含；`Sat L = ILp B` ⇔ 字节投影包含 | `B` 有成员，`L ⊆ ILp B` |
| `ILSender.sat_ok_strict` | `Sat qw_ok ⊊ ILp fam_spec`：OWS 字段值、无内容 CONNECT、大写 `CHUNKED` | — |
| `ILSender.qlen_char`、`ILSender.chunk_char` | 规范 Content-Length / chunked 片段上 `ILp fam_spec = Sat qw_ok`，等于显式条件；`hx_ok`、`target_ok`、`host_ok`、帧一致性由 Persistent 推出 | 片段前提（`il-v8.md` 第 7、8 节） |
| `ILSender.sender_il_char` | IL-IV-B 汇总 | — |
| `ILSyntax.obs_req_bridge`、`ILSyntax.ilp_obs` | `ObsReq x v`（`Req strict` 的观察投影）⇔ `be_spec strict x = Some (v, [])`；`ILp fam_spec w ⇔ ObsReq (qw_bytes w) (qw_view w)` | 任意写出 |
| `ILSyntax.ilp_proj_char`、`ILSyntax.x10_not_repr` | `ILp fam_spec` 的字节+观察投影 = 可表示 ∩ `ObsReq`；HTTP/1.0 请求被接受但不可表示 | — |
| `ILSyntax.send_sound`、`ILSyntax.send_complete`、`ILSyntax.sat_send` | 独立发送语法 `SendBO`：`qw_ok` 写出满足它；满足它的字节+观察可构造性地重建为原始字节相等的 `qw_ok` 写出；`Sat qw_ok` 由它刻画 | — |
| `ILSyntax.consistency_needed`、`ILSyntax.consistency_bytes` | 块长一致性在对象层与字节层都必要 | — |
| `ILSyntax.send_free_obs`、`ILSyntax.sat_ilp_decl` | 发送语言（不要求一致性）包含于接收语言，在声明式层直接证明 | — |
| `ILSyntax.syntax_char` | IL-IV-C1 汇总 | — |
| `ILRecv.recv_sound`、`ILRecv.recv_complete`、`ILRecv.recv_obs` | 独立接收语法（语法树 `rtree`、合法性 `RValid`，不经 `Req`、`Head`、`Body`、`pline`、`line`）：`RecvBO x v ⇔ ObsReq x v` | — |
| `ILRecv.ilp_recv` | `ILp fam_spec w ⇔ RecvBO (qw_bytes w) (qw_view w)` | 任意写出 |
| `ILRecv.tree_unique` | 接收语法无歧义：合法树由产出唯一决定 | — |
| `ILRecv.send_canon` | `SendBO x v ⇔ RecvBO x v ∧ Canonical x`；`Canonical` 是语法树上的七个子句，不引用 `SendBO`、`qw_ok`、`Sat`、IL | — |
| `ILRecv.recv_gap`、`ILRecv.ilp_gap` | `RecvBO \ SendBO = RecvBO ∩ ¬Canonical`；`proj_bo (ILp fam_spec) \ SendBO = Repr ∩ RecvBO ∩ ¬Canonical` | — |
| `ILRecv.canon_classes`、`ILRecv.gap_classes`、`ILRecv.classes_independent` | 缺口按七个显式类穷尽覆盖；每类都有只违反它的合法树（类可重叠） | — |
| `ILRecv.w_ows_gap`、`ILRecv.w_conn_gap`、`ILRecv.w_tec_gap`、`ILRecv.w_ext_gap`、`ILRecv.w_trl_gap`、`ILRecv.w_ext_not_sat` | 五类各有 Persistent 而不在 `SendBO` 中的写出；`w_ext` 不在 `Sat qw_ok` 中 | — |
| `ILRecv.repr_version`、`ILRecv.class_status` | 版本类没有可表示成员；块长类的见证 `x_inc` 在 `RecvBO \ SendBO` 中，可表示性未判定 | — |
| `ILRecv.recv_closure` | IL-IV-C2 汇总 | — |
| `ILDecode.rvalid_b_iff` | 树检查器精确：`rvalid_b T = true ⇔ RValid T` | — |
| `ILDecode.decode_sound`、`ILDecode.decode_complete`、`ILDecode.decode_iff` | `decode_tree x = Some T ⇔ RValid T ∧ ryield T = x`（保持原始字节） | — |
| `ILDecode.recv_tbl_exact`、`ILDecode.recv_dec` | 接收语言的精确码表；成员可判定 | — |
| `ILDecode.send_tbl_exact`、`ILDecode.qw_ok_table`、`ILDecode.sat_table` | 发送语言的精确码表，同时是 `qw_ok`、`Sat qw_ok` 的精确码表 | — |
| `ILDecode.recv_code_of`、`ILDecode.recv_code`、`ILDecode.send_code`、`ILDecode.ilp_code` | 被接收语言读出的写出语言都是码字非空（没有空码字）、观察一致的前缀码 | — |
| `ILDecode.recv_online`、`ILDecode.send_online`、`ILDecode.qw_ok_online`、`ILDecode.sat_online` | 在线可实现（零前瞻、末字节提交、任意输入可靠；缓存无界） | — |
| `ILDecode.ilp_online_iff`、`ILDecode.ilp_not_recv_tbl` | `ILp fam_spec` 在线可实现 ⇔ 有精确码表；`recv_tbl` 不是它的码表（`Repr` 的判定未完成） | — |
| `ILDecode.decode_closure` | IL-IV-D1 汇总 | — |
| `ILResource.wl_ok`、`ILResource.wl_bytes` | 任意正文的规范 Content-Length 写出族，头部只依赖长度 | — |
| `ILResource.frame_sep`、`ILResource.frame_states`、`ILResource.frame_bits` | 剩余长度不同则剩余不等价；正文长度 `N` 需至少 `N` 个可达状态、`⌈log₂ N⌉` 比特 | 语言为前缀码且含长度 `N` 的码字；任意观察 |
| `ILResource.frame_not_finite`、`ILResource.frame_upto` | 长度无上限时没有有限状态解码器；长度上限 `N` 的子语言仍需 `N` 个状态 | 同上 |
| `ILResource.obs_sep`、`ILResource.obs_states`、`ILResource.obs_bits` | 完整观察下，长度 `n+1` 的正文需至少 `256ⁿ` 个可达状态、`8n` 比特 | 语言观察一致且含全部该长度正文 |
| `ILResource.qw_ok_seps`、`ILResource.sat_seps`、`ILResource.ilp_seps`、`ILResource.recv_seps`、`ILResource.send_seps` | 两类分离性质在五个语言中各自成立 | — |
| `ILResource.boundary_online`、`ILResource.resource_closure` | 常量观察下 `qw_ok` 在线可实现；IL-IV-D2 汇总 | — |
| `ILRepr.fields_collapse`、`ILRepr.chunks_collapse`、`ILRepr.repr_iff_frepr` | 字段列表、块列表可塌缩为至多一个（字节相同）；`Repr ⇔ FRepr`，`FRepr` 只量化有限数据 | — |
| `ILRepr.frep_bound`、`ILRepr.repr_bounded` | 存在大小不超过输入长度的表示（观察正文除外） | — |
| `ILRepr.repr_b_spec`、`ILRepr.repr_dec` | `Repr` 可判定（穷举切分点，不高效） | — |
| `ILRepr.ilp_tbl_exact`、`ILRepr.ilp_exact_table` | `ILp fam_spec` 的精确码表：`ilp_tbl x = Some v ⇔ Repr x v ∧ RecvBO x v` | — |
| `ILRepr.ilp_online`、`ILRepr.ilp_online_not_finite` | `ILp fam_spec` 在线可实现，且没有有限状态实现 | — |
| `ILRepr.x_inc_repr`、`ILRepr.x_inc_ilp_gap` | `x_inc` 可表示（长度行含 CRLF 的写出），块长类在 `ILp fam_spec \ SendBO` 中有见证 | — |
| `ILRepr.repr_classes` | 除版本类外，每个规范性类都有只违反它的 Persistent 写出；版本类没有 | — |
| `ILRepr.repr_closure` | IL-IV-D3 汇总 | — |
| `ILWeak.weak_close_redundant`、`ILWeak.weak_exact` | 后缀稳定时 `weak_at` 的关闭分支多余：每个接受的延伸读出观察且恰好停在边界 | 接收者后缀稳定 |
| `ILWeak.f_spec_acc`、`ILWeak.f_spec_rej`、`ILWeak.f_spec_sfx`、`ILWeak.f_spec_trim` | 每个 profile 的 `spec` 满足 `AccStable`、`RejStable`、`Sfx`、`Trim` | — |
| `ILWeak.pref_closed`、`ILWeak.pref_idem`、`ILWeak.ext_residual` | 前缀闭包对前缀封闭、幂等；`Ext` 与 IL-III 剩余的关系 | — |
| `ILWeak.acc_ext`、`ILWeak.leftover_dead`、`ILWeak.ext_pending` | 接受的输入可延伸 ⇔ 无剩余；有剩余则不可延伸但非注定失败；可延伸而未完整接受 ⇒ 等待 | 抽象性质 |
| `ILWeak.rej_doomed`、`ILWeak.doomed_dead`、`ILWeak.doomed_iff`、`ILWeak.pending_dead_doomed` | 拒绝 ⇒ 注定失败 ⇒ 不可延伸；注定失败 ⇔ 不可延伸且未接受；等待时不可延伸 ⇔ 注定失败 | 抽象性质 |
| `ILWeak.weak_char`、`ILWeak.weak_cases`、`ILWeak.weak_live` | Weak ⇔ 恰好接受 ∨ 注定失败；三分支形式的等待分支是不可延伸；`Live` 下一次解析决定 | 抽象性质 |
| `ILWeak.ilw_char`、`ILWeak.ilw_pers_or_doomed`、`ILWeak.ilw_cases` | `ILw fam_spec` = `lenient` 的 Persistent 语言 ∪ 注定被拒；等待分支为 `¬ Extendable lenient` | — |
| `ILWeak.weak_dec_of`、`ILWeak.dead_dec_of`、`ILWeak.weak_pi1` | Weak 可判定 ⇔ 等待输入上不可延伸性可判定；Weak 是可判定矩阵上的全称命题 | 抽象性质 |
| `ILWeak.ilw_b_ok`、`ILWeak.ilw_live_dec` | 以不可延伸性判定为参数的精确判定函数；`LiveP lenient` 下无需参数 | 参数在等待输入上正确 / `LiveP lenient` |
| `ILWeak.http_pending_ext`、`ILWeak.http_leftover` | `lenient` 上等待且可延伸的输入；接受后留剩余、不可延伸而非拒绝的输入 | — |
| `ILWeak.sep_acc`、`ILWeak.sep_trim`、`ILWeak.sep_rej`、`ILWeak.sep_sfx`、`ILWeak.sep_live` | 四个性质各自必要；四者不推出 `Live` | — |
| `ILWeak.weak_closure` | IL-IV-E1 汇总 | — |
| `ILPending.spec_pending_more`、`ILPending.oof_zero` | 标准 fuel 下 `ONeedMore ⇔ More`；fuel 0 时 `OutOfFuel` 可达 | — |
| `ILPending.pending_never_accepts`、`ILPending.pending_low_fuel`、`ILPending.settled_fuel` | 等待的输入在任何 fuel 下都不被接受，较小 fuel 下不被判定；已判定的结果在更多 fuel 下不变 | — |
| `ILPending.lacc_spec`、`ILPending.extendable_rel` | 由 `Req` 定义的接受语言与 `spec` 一致；`Extendable` 是它的前缀闭包 | — |
| `ILPending.semwait_pending` | 接受语言的真前缀都被报告为 `ONeedMore` | — |
| `ILPending.pending_char` | 等待时语义等待 ⇔ 可延伸，不可延伸 ⇔ 注定失败 | — |
| `ILPending.conn_doomed`、`ILPending.conn_not_extendable` | 未完成的 Connection 值中有控制字符（非 NUL、CR、LF、HTAB）时，任何延伸都不被接受 | 任意 profile |
| `ILPending.x_conn_pending`、`ILPending.x_conn_doomed`、`ILPending.x_conn_not_dead` | `x_conn` 在 `lenient`、`strict` 下等待，不可延伸，且不是 `HeadDead`、`BodyDead` | — |
| `ILPending.not_live_lenient`、`ILPending.not_live_strict` | `LiveP lenient`、`LiveP strict` 不成立 | — |
| `ILPending.ilw_dec_of_dead`、`ILPending.dead_dec_of_ilw`、`ILPending.qw_bytes_not_onto` | 写出上 Weak 可判定 ⇔ 等待像上不可延伸性可判定；`qw_bytes` 非满射 | — |
| `ILPending.ilw_b_sound`、`ILPending.ilw_b_complete`、`ILPending.conn_b_doomed`、`ILPending.ilw_sandwich` | `ilw_b` 的可靠下近似与完备上近似；`conn_b` 是可靠的可判定死亡检测 | 死亡检测可靠 / 完备 |
| `ILPending.pending_closure` | IL-IV-E2-A 汇总 | — |
| `ILDecide.semwait_doomed_disjoint`、`ILDecide.pending_nn`、`ILDecide.pending_split_lem` | 等待时语义等待与注定失败互斥、并集不可否定；析取需要排中律 | 析取：`Extendable` 的排中律 |
| `ILDecide.ext_nn`、`ILDecide.nnn_ext` | `Ext ⇒ ¬¬Ext`，`¬¬¬Ext ⇔ ¬Ext` | — |
| `ILDecide.qw_head_ended`、`ILDecide.pend_body` | 写出的字节总含完整头部；`lenient` 在写出上只在正文中等待 | — |
| `ILDecide.conn_not_ended`、`ILDecide.conn_not_write` | 死亡等待族 `conn_pre r` 头部未结束，不是任何写出的字节 | `r` 不含 LF |
| `ILDecide.wait_classes`、`ILDecide.len_wait_ext` | 头部结束后等待于 Content-Length 或 chunked 正文；前者总可延伸 | `HeadEnded` |
| `ILDecide.ilw_len_decided`、`ILDecide.ilw_chunk_only` | Content-Length 等待的写出不是 Weak 成员；其余等待写出在 chunked 正文中 | — |
| `ILDecide.dom_len_iff`、`ILDecide.ilw_decide_len` | 在可判定片段 `dom_len` 上 `ilw_b (fun _ => false)` 精确 | — |
| `ILDecide.compose_consistent`、`ILDecide.compose_exact` | 可靠的正、负半测试互不冲突，任一触发处精确 | 两测试可靠 |
| `ILDecide.pos_cert_iff`、`ILDecide.neg_cert_sound` | 正证书 ⇔ 可延伸；负证书推出注定失败与不可延伸 | — |
| `ILDecide.ilw_dec_cert_sound`、`ILDecide.ilw_dec_cert_exact` | 带证书的 Weak 判定处处可靠，在覆盖域上精确 | `Covered`（精确性） |
| `ILDecide.w_lenp_decided`、`ILDecide.w_chkp_cert` | Content-Length 等待与 chunked 等待的写出见证 | — |
| `ILDecide.decide_closure` | IL-IV-E2-B 汇总 | — |
| `ILExec.be_mr_audit`、`ILExec.proj_exec_split` | 现有嵌入 `be_mr` 把 IL 的 `None` 执行为拒绝；投影相同的读取器在空连接上一个关闭、一个等待 | — |
| `ILExec.keep_spec`、`ILExec.be_mr_keep`、`ILExec.keep_norm` | `pkeep (spec_view_mr q) = be_spec q`；`be_mr ∘ pkeep` 恰好清除关闭标志、把等待变成拒绝 | — |
| `ILExec.carrier_qstream`、`ILExec.faithful_vmap`、`ILExec.vmap_not_lift` | 载体即 `qstream`；完整请求下的忠实投影到三元组观察，反之不成立 | — |
| `ILExec.strong_accall`、`ILExec.strong_accall_close`、`ILExec.fam_accall`、`ILExec.accall_not_strong` | Strong（`pkeep` 或 `pclose`）推出 `ESObsDec.AccAll`；`AccAll` 严格更弱 | — |
| `ILExec.es_contract_iff`、`ILExec.es_contract_greatest`、`ILExec.fam_es_contract` | `faithful_tr ∧ accept_stable ∧ AccAll` ⇔ `pkeep` 下 `CompatP` ∧ 稳定；`ILp` 是 ES 合同成立的最大写出类 | `WF`、稳定（最大性） |
| `ILExec.faithful_iff_weak`、`ILExec.drain_strong_not_faithful` | 忠实 ⇔ `WF` ∧ `pclose` 下 `ILw` ∧ `CloseOK`；没有 `CloseOK` 时 Strong 也不推出忠实 | — |
| `ILExec.es_contract_strong_close` | ES 合同推出 `pclose` 下的 Strong | — |
| `ILExec.il_trace_safe`、`ILExec.il_trace_safe_w`、`ILExec.spec_il_trace` | IL 兼容加稳定性推出 `CompTrace` 每个可达状态的前缀与边界不变式 | 稳定；Weak 形式另需 `CloseOK` |
| `ILExec.il_exec_o2`、`ILExec.il_amo_safe`、`ILExec.spec_il_exec_o2` | O2 级精确可执行重试策略；AMO 可靠策略不超出 `SafeRetry` | 稳定；每个逻辑请求可写（AMO） |
| `ILExec.pers_close_noclose`、`ILExec.pers_close_iff_stable` | `pclose` 持久 ⇔ `pkeep` 持久且从不以关闭接受 | 稳定（等价） |
| `ILExec.cl_at_most_one`、`ILExec.cl_not_pers_close`、`ILExec.cl_contrast` | 总是关闭的 RFC 读取器满足 ES 合同与 `pkeep` 下 `ILp`，每次运行至多提交一个请求 | — |
| `ILExec.unstable_pers`、`ILExec.rej_faithful_stable`、`ILExec.assumption_audit` | 稳定性、`CloseOK`、后缀接受、`AccAll`、不关闭各自不可省略 | — |
| `ILExec.exec_closure` | IL-V-A 汇总 | — |
| `ILSD.recm_rem_recf` | 以解析器剩余定义的消息结束 `me_rem`：任意执行的 SD 消息记录等于消费记录 | — |
| `ILSD.rem_faithful_iff`、`ILSD.pers_nodiscard`、`ILSD.pers_msgfaithful` | 忠实读取器上 `MsgFaithful (me_rem) ⇔ NoDiscard`；`pkeep` 下 Persistent 推出它 | 忠实；稳定（`pers_msgfaithful`） |
| `ILSD.stable_msgstable` | `accept_stable` 推出 `MsgStable (me_rem)` | — |
| `ILSD.sd_safe_me` | 任意满足两前提的 `me`：`ProvFree`、`HopSI`、`Exclusive`、无 `BoundaryViolation` | 忠实、稳定、写出非空 |
| `ILSD.il_sd_safe`、`ILSD.il_sd_boundary` | Persistent 兼容加稳定性：每次执行 `ProvFree`、`HopSI`、`Exclusive`、无 `BoundaryViolation`，消息记录等于消费记录 | 稳定 |
| `ILSD.strong_stable_pers`、`ILSD.il_sd_safe_strong` | 稳定性下 `pkeep` 的 Strong 等于 Persistent，Strong 足以推出 SD 边界安全 | `WF`、稳定 |
| `ILSD.il_sd_safe_w`、`ILSD.skip_needs_me` | Weak 层需外部给出消息结束；`mr_skip1` 忠实、稳定、Weak，`me_rem` 不忠实 | `CloseOK`、稳定、给定 `me` |
| `ILSD.spec_sd_safe`、`ILSD.spec_sd_safe_sub`、`ILSD.spec_sd_ok`、`ILSD.spec_sd_sat` | 每个 RFC profile 在 `ILp fam_spec`、`qw_ok`、`Sat qw_ok` 上的 SD 边界安全 | — |
| `ILSD.e2e_recv` | 从独立接收语法 `RecvBO` 到任意 profile 每次执行的前缀不变式、`ProvFree` 与无 `BoundaryViolation` | — |
| `ILSD.integrity_boundary` | 边界安全不推出观察之外的内容正确、持续读取；Weak 层缺消息结束 | — |
| `ILSD.sd_closure` | IL-V-B 汇总 | — |
| `ILConsolidate.il_e2e_recv`、`ILConsolidate.il_e2e_send` | IL v1.0 主定理：独立接收（发送）语法的写出，任意 RFC profile 的每次执行前缀一致、`ProvFree`、无 `BoundaryViolation` | — |
| `ILConsolidate.il_sd_safe_main`、`ILConsolidate.il_integrity_boundary`、`ILConsolidate.il_es_contract`、`ILConsolidate.il_greatest`、`ILConsolidate.il_online_char`、`ILConsolidate.il_recv_grammar`、`ILConsolidate.il_send_canon` | IL v1.0 统一入口中的代表陈述（各以原定理为证明，由 `il-freeze.py` 冻结） | 同原定理 |

## 9. 意图保持 IP（IP01–IP120）

除桥接文件 `IPBridge`、`IPAuthBridge`、`IPSDBridge`、`IPInstance7`、`IPMultiBridge`、`IPInstance8`、`IPLinearBridge`、`IPInstance9`、`IPH23Bridge`、`IPH23Instance`、`IPFieldObs`、`IPFieldAudit`、`IPFieldChain`、`IPXComp`、`IPXJoint`、`IPXUnify` 外不依赖任何 HTTP 定义；桥接文件只导入 SD 与主线的定义，不修改它们。详见 [`ip-v1.md`](ip-v1.md)（IP01–IP10）、[`ip-v2.md`](ip-v2.md)（IP11–IP20）、[`ip-v3.md`](ip-v3.md)（IP21–IP30）、[`ip-v4.md`](ip-v4.md)（IP31–IP40）、[`ip-v5.md`](ip-v5.md)（IP41–IP50）、[`ip-v6.md`](ip-v6.md)（IP51–IP60）、[`ip-v7.md`](ip-v7.md)（IP61–IP70）、[`ip-v8.md`](ip-v8.md)（IP71–IP80）、[`ip-v9.md`](ip-v9.md)（IP81–IP90）、[`ip-v10.md`](ip-v10.md)（IP91–IP100）、[`ip-v11.md`](ip-v11.md)（IP101–IP110）与 [`ip-v12.md`](ip-v12.md)（IP111–IP120）。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPIntent.ieq_refl`、`IPIntent.ieq_sym`、`IPIntent.ieq_trans` | 意图等价是等价关系（对称、传递允许跨消息空间） | — |
| `IPIntent.ieq_lift` | 意图等价 ⇔ 两边每个意图在另一边有观察者等价的意图 | 观察者是等价关系 |
| `IPPreserve.ip_exact_iff` | 精确保持 ⇔ 可靠 ∧ 完备 | — |
| `IPPreserve.ipf_exact_graph`、`IPPreserve.ipp_exact_graph` | 函数、部分函数版本就是关系版本在函数图上 | — |
| `IPPreserve.ip_empty`、`IPPreserve.sound_into_junk`、`IPPreserve.complete_into_all` | 拒绝一切、输出无意义、输出意味一切时，相应保证空真地成立 | — |
| `IPPreserve.ipaccept_witness`、`IPPreserve.ipaccept_reject_all` | 「接受并保持」在非空定义域上给出实际相关的意图对；全拒绝不满足它 | 定义域非空 |
| `IPPreserve.ip_id_exact`、`IPPreserve.ipaccept_id` | 恒等转换保持意图；在 D 上接受并保持 ⇔ D 中消息都有意义 | — |
| `IPCompose.ip_exact_comp`、`IPCompose.ip_sound_comp`、`IPCompose.ip_complete_comp` | 三种保证在顺序组合下保持 | 同一中间解释 |
| `IPCompose.ip_exact_comp_agree_iff`、`IPCompose.ip_exact_comp_needs_agree` | 中间读法不一时，整体精确 ⇔ 两种读法在中间消息上等价；否则每段正确而整体不正确 | 两段各自精确 |
| `IPCompose.ipaccept_comp` | 接受并保持在组合下保持 | 值域落在下一段的定义域 |
| `IPRefine.ip_exact_finer`、`IPRefine.finer_converse_fails` | 细观察者的保持推出粗观察者的保持，反之不成立 | 观察者精化 |
| `IPRefine.finer_iff_ip` | 观察者精化序 ⇔ 保持序 | 规范解释 |
| `IPRefine.meet_ieq_unamb`、`IPRefine.meet_not_ieq` | 对两个观察者分别保持推出对其交保持；非确定解释下不成立 | 解释无歧义 |
| `IPRefine.degenerate_iff` | 观察者使所有转换都精确 ⇔ 它关联所有意图 | 规范解释 |
| `IPRelate.norm_ip_iff`、`IPRelate.norm_char` | 规范化函数保持意图 ⇔ 解释在规范化下不变；加上规范性时规范化相等 ⇔ 意图等价 | `NormInv`、`Canonical` |
| `IPRelate.normeq_not_ieq`、`IPRelate.ieq_not_normeq`、`IPRelate.field_not_factor` | 规范化相等、意图等价、字段视图相等之间缺少条件时互不蕴含 | — |
| `IPBridge.preserve_ieq` | `Preserve k` 是规范解释下的意图等价 | — |
| `IPBridge.norm_sem_incomparable`、`IPBridge.norm_sem_ip_split` | 规范化与字段语义观察者互不精化，各有只对一方保持的转换 | — |
| `IPBridge.epol_sound`、`IPBridge.epol_exact`、`IPBridge.epol_not_exact` | `EPol` 是 IP 可靠性；解码确定时是精确保持，有歧义时不是 | 解码确定到 `Preserve k` |
| `IPBridge.csi_decompose`、`IPBridge.csi_preserve_exact`、`IPBridge.csi_epol_sound` | `CommitSemIntegrity` = 边界部分 ∧ 诱导转换的 IP 内容保持 | — |
| `IPBridge.csi_not_relational` | 边界部分不是诱导转换关系的性质，所以 `CommitSemIntegrity` 不是 IP 实例 | — |
| `IPBridge.corruption_ip` | SD 的严格包含反例：边界完整，IP 精确保持失败 | — |
| `IPInstance.ip_nonvacuous` | 每个核心定义在跨协议小模型上都有成立与不成立的实例 | — |

IP-II（IP11–IP20，观察者组合与语义关联），详见 [`ip-v2.md`](ip-v2.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPJoint.jeq_meet`、`IPJoint.jeq_comp` | 联合观察相等 ⇔ 交观察者下意图等价；联合保持推出逐项保持 | — |
| `IPJoint.indep_loss` | 两个独立且非平凡的观察者下，存在逐项等价而联合不等价的消息 | 独立、非平凡 |
| `IPRect.jrect_iff`、`IPRect.rect_maximal` | 矩形 ⇔ 联合观察等于投影之积；矩形类是投影决定联合观察的极大类 | 独立（极大性） |
| `IPRect.rect_lift`、`IPRect.rect_in_sound`、`IPRect.one_rect_not_exact` | 两侧矩形：逐项 ⇒ 联合；单侧矩形只得一个方向的包含 | — |
| `IPRect.unamb_l_lift`、`IPRect.thin_l_lift` | 单侧无歧义、单侧细即可提升 | — |
| `IPLift.lifts_iff`、`IPLift.lift_iff_thin`、`IPLift.lifts_needs_indep` | 输入对所有目标都能提升 ⇔ 输入是细的；独立性不能去掉 | 独立、可判定 |
| `IPLift.strict_chain`、`IPLift.jpair_strict` | 无歧义 ⊊ 交无歧义 ⊊ 细 ⊊ 矩形；成对条件链的严格性 | — |
| `IPFamily.frect_lift`、`IPFamily.parity_not_joint` | 族矩形下逐项 ⇒ 族联合；三个字段时两两（联合）保持不推出整体保持 | 族非空 |
| `IPInstance2.rel_det_iff`、`IPInstance2.ip2_nonvacuous` | 关系被投影唯一决定 ⇔ 细；IP-II 各定义的非空实例 | 相等可判定 |

IP-II-B（IP21–IP30，有限观察者族的完整刻画），详见 [`ip-v3.md`](ip-v3.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPFLift.fthin_flifts` | 任意两个不同位置都 `JThin` ⇒ 族提升 | 族非空 |
| `IPFLift.flifts_thin` | 族提升 ⇒ 任意两个不同位置都 `JThin` | 整体独立、可判定 |
| `IPFLift.flifts_iff`、`IPFLift.flifts_iff_one`、`IPFLift.flifts_iff_lifts` | 族提升 ⇔ 两两细 ⇔ 存在一个维度其余都无歧义 ⇔ 两两二元提升 | 族非空、整体独立、可判定；存在形式另需歧义可判定 |
| `IPFLift.fone_fthin`、`IPFLift.fthin_fone`、`IPFLift.notwo_fthin` | 「至多一个维度有歧义」三种形式之间的蕴含 | 分别：无、歧义可判定、等价关系可判定 |
| `IPFLift.findep_pindep`、`IPFDep.findep_iff_split` | 整体独立 ⇒ 两两独立；整体独立 = 每个位置与其余之交独立 | — |
| `IPFLift.flifts_two`、`IPFLift.lifts_iff_via_family` | 二元退化与 IP18 一致 | — |
| `IPFLift.flifts_nil` | 空族提升 ⇔ 意图空间为空 | — |
| `IPFDep.xor_boundary`、`IPFDep.dup_boundary` | 两两独立不足以得到必要性；重复成员提升而不两两细 | — |
| `IPInstance3.parity_not_fthin`、`IPInstance3.ip3_nonvacuous` | 奇偶消息不两两细；IP-II-B 各定义的非空实例 | — |

IP-III-A（IP31–IP40，非对称提升与相对矩形闭包），详见 [`ip-v4.md`](ip-v4.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPRelRect.fsound_relrect_iff`、`IPRelRect.fsound_v_iff` | 逐项可靠对所有输出提升为联合可靠 ⇔ 输入相对矩形（可带可实现性约束 V） | — |
| `IPAsym.fsound_lifts_iff`、`IPAsym.fsound_two` | 可靠性提升 ⇔ 族矩形；二元时 ⇔ `JRect` | 族非空、整体独立（不需可判定） |
| `IPRelRect.relrect_frect_iff`、`IPRelRect.fthin_frect`、`IPRelRect.flifts_sound` | 独立时相对闭包 = 绝对闭包；细 ⇒ 矩形；精确提升 ⇒ 可靠提升 | 族非空、整体独立；后两者无 |
| `IPDual.fcomplete_into_iff`、`IPDual.fcomplete_lifts_iff`、`IPDual.fcomplete_degenerate_iff` | 目标侧完备 ⇔ 输出相对矩形；源侧完备 ⇔ 无逃逸，独立族上只剩无意义消息 | 无；可判定；整体独立、可判定、两个非平凡位置 |
| `IPDual.flifts_sound_completeeq`、`IPAsym.fsound_complete_flifts` | 精确提升 ⇔ 可靠提升 ∧ 完备一半；可靠 ∧ 完备提升 ⇒ 精确提升，反之不成立 | — |
| `IPInstance4.strict_asym`、`IPInstance4.asym_table`、`IPInstance4.ip4_nonvacuous` | 严格包含（XOR、重复成员、空解释、奇偶）、总表、非空实例 | — |

IP-III-B（IP41–IP50，授权改写与语义关联），详见 [`ip-v5.md`](ip-v5.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPSat.relrect_sat_iff`、`IPSat.fsound_sat_iff` | 相对闭包与可靠性提升只依赖约束 V 在联合观察者下的饱和（更正 ip-v4 第 13 节） | — |
| `IPAuth.asound_oeq`、`IPAuth.aexact_oeq`、`IPAuth.asound_isub_char` | A 为观察者等价时授权可靠 = 输出 ⊆ 输入，授权精确 = `IEq`；处处一致当且仅当 A 就是该等价 | — |
| `IPAuth.isub_of_asound`、`IPAuth.ieq_of_aexact`、`IPAuth.afixes_iff` | A 只改变受保护维度以外时：授权可靠 ⇒ 受保护维度可靠，授权精确 ⇒ 精确；假设一致地不可减弱 | A 固定 P |
| `IPAuthJoint.field_corr_loss`、`IPAuthJoint.fauth_lifts_iff` | 逐字段授权不推出联合授权（对角 → 反对角）；对一切相容逐字段授权提升 ⇔ 输入族矩形 | 族非空（不需独立、可判定） |
| `IPAuthComp.asound_comp`、`IPAuthComp.atrans_iff` | 分段授权 ⇒ 关系复合授权；单一策略封闭 ⇔ 传递 | — |
| `IPAuthBridge.conforms_apres`、`IPAuthBridge.seq_not_chain`、`IPAuthBridge.econf_asound`、`IPAuthBridge.econf_not_split` | `Conforms` = 保留字段等价 ∧ 授权可靠；`seq` 严格弱于两跳链；`EConf` = 单见证授权可靠 | — |
| `IPInstance5.ip5_nonvacuous`、`IPInstance5.taexact_duplicates`、`IPInstance5.taexact_merges` | 非空实例；授权精确的关系可以一对多、多对一（更正（IP-IV-A）：这是关系中的可能输出，不是一次执行实际产生两条输出；执行层面见 `IPSeqAuth.seq_duplicates`） | — |

IP-IV-A（IP51–IP60，多消息意图与消息身份），详见 [`ip-v6.md`](ip-v6.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPSeq.content_not_occ`、`IPSeq.semat_blind` | 出现位置的同一不是内容的同一；内容相同的位置对任何解释不可区分 | — |
| `IPSeq.indep_exists`、`IPSeq.indep_unique`、`IPSeq.indep_excl`、`IPSeq.indep_cover` | 来源存在、唯一、排他、覆盖互相独立 | — |
| `IPSeq.origin_le`、`IPSeq.cover_le`、`IPSeq.origin_count_eq` | 存在 ∧ 排他 ⇒ m ≤ n（不需唯一性）；覆盖 ∧ 唯一 ⇒ n ≤ m；四者 ⇒ m = n；构造性鸽巢 | 归属在界内 |
| `IPSeqCount.bij_funs`、`IPSeqCount.funs_bij` | 四个来源性质 ⇔ 位置之间一对互逆的有界函数 | — |
| `IPSeqOrder.idpres_diag`、`IPSeqOrder.swap_same_content`、`IPSeqOrder.same_content_dupdrop` | 双射 ∧ 保序 ⇒ 归属是恒等；内容序列相等与身份保持互不蕴含 | — |
| `IPSeqAuth.seq_duplicates`、`IPSeqAuth.count_not_auth`、`IPSeqAuth.sep_not_shared`、`IPSeqAuth.srcauth_unique_iff` | 一次执行上内容授权与数量互不蕴含；分离见证不给出共享见证（恒等双射上也不）；有唯一性时共享见证 = 存在 ∧ 每个归属对授权 | — |
| `IPSeqBridge.taexact_induced`、`IPSeqBridge.count_not_relational`、`IPSeqBridge.idpres_not_relational`、`IPSeqBridge.seqcsi_decompose` | 诱导关系上的 `TAExact` = 沿归属的授权精确内容；数量、双射、身份不能由诱导关系表达；`CommitSemIntegrity` 形状 = 存在 ∧ 唯一 ∧ 逐对 | P 外延不变 |
| `IPInstance6.dup_realised`、`IPInstance6.ip6_nonvacuous` | IP50 关系的执行实现；非空实例 | — |

IP-IV-B（IP61–IP70，SD 边界定义与多消息 IP 的形式对应），详见 [`ip-v7.md`](ip-v7.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPOrigin3.o3unique_iff`、`IPOrigin3.proj_loses`、`IPOrigin3.o3unique_not_proj`、`IPInstance7.proj_loss_sd` | SD 的双重唯一 ⇔ 投影唯一 ∧ 写方唯一；投影丢失写方唯一性（两个写方标识指向同一来源），且不能由投影的任何性质表达 | P 外延不变 |
| `IPSDBridge.wa_o3unique`、`IPSDBridge.wa_lossless` | `WellAnchored` 下两种唯一性自动成立，投影无损 | `WellAnchored` |
| `IPSDBridge.e2e_origin_iff`、`IPSDBridge.oexists_e2e`、`IPSDBridge.e2e_unique_si` | `E2EOrigin` 是存在与源锚定的共享见证形式；`OExists` ⇒ `E2EOrigin` 需要 `HopSI H0` 与源有效 | 见 ip-v7 第 5 节 |
| `IPSDBridge.e2e_exclusive_iff` | `E2EExclusive` ⇔ 投影的 `OExcl` | 无 |
| `IPSDBridge.csi_seqcsi_plus` | `CommitSemIntegrity Pol` ⇔ `SeqCSI⁺ Pol`（存在、双重唯一、源有效、内容存在、沿归属的策略） | 无 |
| `IPSDBridge.ri_ternary`、`IPSDBridge.ri_binary`、`IPSDBridge.ri_lists` | `RequestIntegrity` ⇔ `Exclusive` ∧ `SeqRI`；`WellAnchored` 下 ⇔ `AttrWF ∧ OExists ∧ OUnique ∧ OExcl ∧ PairsIn`（`OUnique` 可推出） | `WellAnchored`、长度 |
| `IPSDBridge.ri_identity`、`IPSeqIntent.idsound_mono`、`IPSeqIntent.seqsem_inj` | `RequestIntegrity` ⇔ 带身份意图上的授权可靠性 ∧ 归属是部分单射；唯一与排他不是包含意义下的保持性质 | 同上、一种内容类型 |
| `IPInstance7.ri_not_attributional`、`IPInstance7.hx_lossless_not_ri`、`IPInstance7.ri_not_cover`、`IPInstance7.ri_not_order` | `Exclusive` 在三元归属层不可表达；`RequestIntegrity` 不要求覆盖与顺序 | P 外延不变 |

IP-IV-C（IP71–IP80，多跳归属与精确组合），详见 [`ip-v8.md`](ip-v8.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPAttrComp.acomp_assoc`、`IPAttrComp.acomp_id_wf`、`IPAttrComp.acomp_id_needs_wf` | 二元归属复合结合；`rdiag` 只在有界位置上是恒等 | `AttrWF` |
| `IPAttrComp.acomp_unique`、`IPAttrComp.acomp_excl`、`IPAttrComp.acomp_order`、`IPAttrComp.acomp_exists`、`IPAttrComp.acomp_exists_needs_bound` | 唯一、排他、保序无条件封闭；存在需要第二段只读第一段产生的中间位置 | 中间界 |
| `IPPathN.pathunique_segs`、`IPPathN.path_loses`、`IPPathN.pathunique_not_e3`、`IPInstance8.mid_writer_loss` | 逐段双重唯一 ⇒ 完整路径唯一；端到端三元归属唯一时中间写方仍可丢失，且不可表达 | P 外延不变 |
| `IPMultiBridge.e2e3_e3`、`IPMultiBridge.e2ep_acompN`、`IPMultiBridge.e2e3_srcN`、`IPMultiBridge.e2e_origin_r_iff`、`IPMultiBridge.e2e_exclusive_r_iff` | `SDTransMulti.Path` 恰是 IP 多跳路径，投影恰是 n 重复合；`OwnerFaithful` 下等于 `srcN`；`E2EOriginR`、`E2EExclusiveR` 恰是复合归属的共享见证存在与排他 | `OwnerFaithful`（仅 `srcN`） |
| `IPSeqRIComp.seqri_acomp`、`IPSeqRIComp.seqri_acomp_needs_agree`、`IPSeqRIComp.seqri_N` | 逐段 `SeqRI` 组合为复合策略上的 `SeqRI`；中间读法不一致时不组合 | 共享中间内容映射与计数 |
| `IPMultiBridge.chain_ri`、`IPInstance8.toy_chain_ri` | 逐跳 `RequestIntegrity` ⇒ SD 关于 `srcN n` 的端到端 `RequestIntegrity`；非空 | `OwnerFaithful` |
| `IPMultiBridge.level2_not_level3`、`IPMultiBridge.seq_not_level2`、`IPMultiBridge.seq_level2_fixed` | 实际中间消息作见证 ⊊ 存在中间消息 ⊊ `Conforms (seq P Q)`；后两者在授权固定保留字段时相等 | `AFixes`（充分不必要） |
| `IPSeqRIComp.listri_not_local`、`IPAttrComp.acomp_not_reflect`、`IPMultiBridge.e2e_not_local_ip` | 端到端完整性不给出逐跳完整性 | — |

IP-IV-D（IP81–IP90，资源敏感的意图保持与统一表达），详见 [`ip-v9.md`](ip-v9.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPLinear.idlsound_linear`、`IPLinear.linear_idsound`、`IPLinear.linear_le` | 单射见证的带身份意图授权可靠 ⇔ `LinearSound`；它推出普通可靠与输出数 ≤ 输入数 | 同一内容类型（仅意图形式） |
| `IPLinear.excl_linear`、`IPLinear.linear_trap`、`IPLinear.linear_unique_iff`、`IPLinear.linear_needs_dstin`、`IPLinear.linear_sub_iff` | `OExcl ∧ IdASound ⇒ LinearSound`；反向不成立（存在匹配但归属不排他）；唯一与目标有效下等价；一般地 ⇔ 存在部分单射子归属 | `OUnique`、`DstIn` |
| `IPLinearBridge.ri_linear`、`IPInstance9.ri_linear_needs_wa`、`IPInstance9.ri_trap_sd` | `RequestIntegrity` ⇔ `LinearSound Pol X Y OriginP`；`WellAnchored` 与两个长度各不可去 | `WellAnchored`、长度 |
| `IPLinearBridge.ri_linear_general`、`IPLinearBridge.ri_resource`、`IPLinearBridge.exclusive_amatch`、`IPInstance9.ri_not_linear3` | 不要 `WellAnchored`：⇔ `Exclusive ∧ O3Unique ∧ LinearSound`，`Exclusive` ⇔ 锚点单射分配；三元归属上的资源性质不够 | 长度 |
| `IPLinear.linear_exact_iff`、`IPLinear.exact_unique_iff`、`IPLinear.exact_idpres` | 精确 ⇔ 可靠 ∧ 长度相等；唯一性下 ⇔ `Bij ∧ PairsIn`，保序时 ⇔ `IdPres ∧ PairsIn` | `OUnique`、`AttrWF` |
| `IPLinearComp.linear_acomp`、`IPLinearComp.linear_acomp_needs_agree`、`IPLinearComp.linear_not_reflect`、`IPLinearComp.linear_N` | 线性可靠沿共享中间列表无条件组合；中间不一致时不组合；逆命题不成立 | 共享中间列表 |
| `IPMultiset.linear_msub`、`IPMultiset.msub_iff`、`IPMultiset.perm_exact`、`IPMultiset.msub_not_identity` | 多重集包含 = 忘掉归属的线性可靠；置换 = 全关系上的精确；多重集不表达身份 | 内容可判定相等（计数） |

IP-V-A（IP91–IP100，H2/H3→H1 联合执行实例化），详见 [`ip-v10.md`](ip-v10.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPH23Bridge.ri_lsound`、`IPH23Bridge.cilin_sound`、`IPH23Instance.lsound_needs_ly`、`IPH23Instance.lsound_needs_rep` | `RequestIntegrity`（`ChainIntegrity3`）⇒ 实际归属上的 `LinearSound`；两个条件各不可去 | 源内容是 `X` 的条目、`length Y ≤ length (hr Hn)`；不需 `WellAnchored` |
| `IPH23Bridge.cilin_iff`、`IPH23Bridge.originp_chain2` | `ChainIntegrity3` ⇔ 三跳边界 ∧ `LinearSound` ∧ 迹性质；复合来源映射的归属 = 两段实际归属的关系复合 | `WellAnchored`、长度；`OwnerFaithful` |
| `IPH23Bridge.h2lin_sound`、`IPH23Bridge.h3lin_sound` | 主线每个可达 H2/H3→H1 联合执行：`LinearSound (EConf Dec (chain_spec …)) log (s_got K) (OriginP B2 s)`，含上两行 | 主线定理的全部前提 |
| `IPH23Bridge.h2lin_count`、`IPH23Bridge.h2lin_excl`、`IPH23Bridge.h2lin_witness`（及 `h3lin_*`） | 最终提交数 ≤ 源日志条数；来源排他且唯一，匹配被迫等于实际来源；来源、条目、解码、授权同位且唯一 | 同上 |
| `IPH23Instance.h2lin_nonempty`、`IPH23Instance.h3lin_nonempty` | SD140 的两个具体执行上两条后端提交匹配到两个不同源条目 | 无 |

IP-V-B（IP101–IP110，HTTP 字段语义与授权策略审计），详见 [`ip-v11.md`](ip-v11.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPFieldObs.fobs_preserve_split`、`IPFieldObs.fobs_preserve_iff`、`IPFieldObs.fobs_same` | `Preserve k` ⇔ 方法、目标、正文与每个 `k nm = true` 名字的规范化值观察者一致（接近定义） | 无 |
| `IPFieldObs.fobs_finite_meets`、`IPFieldObs.fobs_not_finite`、`IPFieldObs.fobs_upper_degenerate` | 保留名字有限时是有限族；`kall` 不是任何有限族；大写名字的观察者是全关系 | 有限支撑 |
| `IPFieldObs.fobs_blind_version`、`IPFieldObs.fobs_blind_trailers`、`IPFieldObs.fobs_blind_order`、`IPFieldObs.fobs_blind_case`、`IPFieldObs.fobs_blind_ows`、`IPFieldObs.fobs_lines_seen` | `Preserve kall` 不看版本、尾部、跨名顺序、名字大小写、OWS；区分单行列表与多行 | 无 |
| `IPFieldObs.fobs_sim_ker`、`IPFieldObs.fobs_sim_finer`、`IPFieldObs.fobs_sim_strict` | `req_sim` = `sview` 的核，严格细于 `obs_O kall` | 无 |
| `IPFieldAudit.ngxa_guar`、`IPFieldAudit.ngxa_hidden_split`、`IPFieldAudit.ngxa_cl_consistent`、`IPFieldAudit.ngxa_auth_input` | `ngx_spec` 逐项保证；隐藏名字 = 移除 ∪ 重新生成；单跳成帧与正文一致；授权只读输入正文长度 | 无 |
| `IPFieldAudit.ngxa_not_fixes`、`IPFieldAudit.mida_fixes`、`IPFieldAudit.mida_not_raw`、`IPFieldAudit.sima_fixes`、`IPFieldAudit.sima_not_raw`、`IPFieldAudit.chain_not_fixes` | `AFixes`：`sim_spec`、`mid_spec` 在规范化层成立、原始层不成立；`ngx_spec`、`chain_spec` 不成立 | 无 |
| `IPFieldAudit.ngxa_conf_final`、`IPFieldAudit.ngxa_final`、`IPFieldAudit.ngxa_needs_p2`、`IPFieldAudit.ngxa_needs_p3` | 具体组合策略：`obs_O ngx_kept` ∧ `NgxFinal`；两个下游规约不可替换 | `P2 = ngx_spec hostv'`、`P3s = sim_spec` |
| `IPFieldAudit.ngxa_framing_gap` | 组合策略允许 `content-length: 2` 而最终正文为空 | 无（具体见证） |
| `IPFieldChain.fsem_h2`、`IPFieldChain.fsem_h3`、`IPFieldChain.fsem_h2_gen`、`IPFieldChain.fsem_h3_gen` | 同一来源位置、源条目、唯一解码请求上的方法、目标、正文、字段保持与授权改写 | 主线全部前提 |
| `IPFieldChain.fsem_h2_nonempty`、`IPFieldChain.fsem_h3_nonempty` | SD140 两个具体执行上两条后端提交满足全部结论，来源不同 | 无 |

IP-VI-A（IP111–IP120，精确组合与联合执行统一），详见 [`ip-v12.md`](ip-v12.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPXComp.xc_chain_spec_eq`、`IPXComp.xc_model_conforms`、`IPXComp.xc_chain_conforms_factor` | `chain_spec` 是 `seq` 的左折叠；`chain_conforms` 的前提给出逐跳形式 `XEConf`，`chain_conforms` = 它 + 抽象 | `chain_conforms` 的前提 |
| `IPXComp.xc_list_sound`、`IPXComp.xc_chain_sound`、`IPXComp.xeconf_econf`、`IPXComp.xc_strict` | 精确组合（逐跳 `Conforms` 的关系复合）⇒ `Conforms (chain_spec …)`，反向不成立（成帧缺口对） | 无 |
| `IPXComp.xc_via`、`IPXComp.xc_pinf`、`IPXComp.xc_via_seq` | 以实际中间内容为见证（`PairsInVia`）⇒ 精确组合 ⇒ 组合规约 | 中间内容存在 |
| `IPXComp.frm_ngx`、`IPXComp.frm_preserve`、`IPXComp.frm_xc`、`IPXComp.frm_xc_ngx`、`IPXComp.frm_chain_gap`、`IPXComp.ipu_levels` | 成帧与最终正文一致：单跳与精确组合成立，组合规约不成立 | `P2` 建立或保留、`P3` 保留两个成帧名字（具体组合自动满足） |
| `IPXComp.frm_needs_p2`、`IPXComp.frm_needs_p3` | `frm_xc` 的两个前提不可去掉 | 无（具体见证） |
| `IPXJoint.xj_h2_chain`、`IPXJoint.xj_h3_chain`、`IPXJoint.xj_h2_sound`、`IPXJoint.xj_h3_sound` | 主线联合执行在逐字相同的前提下满足精确策略的 `ChainIntegrity3`；同一见证上 `LinearSound`、唯一来源与解码 | 主线全部前提 |
| `IPXJoint.fsx_h2`、`IPXJoint.fsx_h3`、`IPXJoint.fsx_h2_gen`、`IPXJoint.fsx_h3_gen` | `fsem_h2`/`fsem_h3` 加上同一见证上的精确组合与成帧一致性 | 同 `fsem_h2`/`fsem_h3`（一般规约另需成帧名字前提） |
| `IPXUnify.ipu_pol_chain`、`IPXUnify.ipu_pol_strict`、`IPXUnify.ipu_lsound_chain`、`IPXUnify.ipu_local_e2e` | 精确授权 ⊊ 抽象授权 ⊆ 保持集合上的意图保持；`LinearSound` 对策略单调；端到端与逐跳完整性互不蕴含 | 无 |
| `IPXUnify.ipu_h2`、`IPXUnify.ipu_h3` | 统一定理：逐跳边界完整性、请求完整性、两种策略的 `ChainIntegrity3` 与 `LinearSound`、复合归属、共享见证上的字段语义与成帧 | 主线全部前提，具体规约 |
| `IPXUnify.ipu_h2_nonempty`、`IPXUnify.ipu_h3_nonempty`、`IPXComp.xc_witness` | SD140 两个具体执行上两条后端提交满足全部结论，来源不同；精确组合的具体成员 | 无 |

IP-VI-B（总结与冻结，无新定理）：**IP v1.0 — Frozen**。核心结论、定理地图、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)；54 个 `theories/IP*.v` 与 1139 条结论按字节哈希冻结在 [`ip-v1-freeze.txt`](ip-v1-freeze.txt)，由 `scripts/check-ip.sh`（调用 `scripts/ip-freeze.py`）检查。总结中的核心结论：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPLinearBridge.ri_linear` | 请求完整性 ⇔ 实际归属上的资源敏感意图保持 `LinearSound`（协议无关、携带消息身份、允许授权改写、来源至多使用一次） | `WellAnchored`、两端内容列表长度等于读方报文数 |
| `IPLinearBridge.ri_linear_general`、`IPInstance9.ri_not_linear3` | 不要 `WellAnchored` 时还需 `Exclusive` 与双重唯一，后者不是资源性质 | 两个长度等式 |

---

## 10. 独立评价 EV（EV01–EV40）

EV-I 没有新增定理。它引用的已有定理（`Ambiguity.req_unique`、`Kettle.cl0_needs_a_deviation`、`DAExternal.hidden_bv` 等）由 `scripts/check-ev.py` 核对在 `theories/` 中存在；每条结论与历史事实的对应最高只到 C 级，见 [`ev-v1.md`](ev-v1.md)。

EV-II 也没有新增定理。被引用定理的确切范围登记在 `evidence/ev/theorems.json`（量词、前提、结论、它不说什么、对真实接收方需要的模型覆盖前提），v2 轮次只能引用登记过的定理，修复充分性只能由 `general` 范围的定理给出。两处范围更正：`Ambiguity.req_unique` 说的是两个满足本仓库 `Req` 关系的结果剩余输入相同，用于真实接收方需要读法等于某个 RFC profile 的 `Req`；`Kettle.cl0_needs_a_deviation` 只对固定输入 `w_cl` 成立。修复保证的四层结论见 [`ev-v2.md`](ev-v2.md)。

EV-III 也没有新增定理。它对 14 项已有定理评价其陈述的原则关系与知识增量（N0–N4），新增 19 条范围登记。按范围区分：`SDConsolidate.corruption_strict`、`indep_integrity`、`indep_e2e`、`DAExternal.hidden_only`、`ILCode.ud_not_prefix_free`、`layer_witnesses`、`INVCore.inv_not_preserved` 是见证；`IPBridge.csi_decompose`、`IPLinearBridge.ri_linear` 在节变量上一般，后者需要 WellAnchored；`ILSD.il_sd_safe` 需要持久兼容与接受稳定。见 [`ev-v3.md`](ev-v3.md)。

EV-IV 也没有新增定理。它为 nginx 实现链新增 8 条范围登记（`ImplSecure.impl_no_smuggle`、`impl_chain_secure`、`impl_sat`、`ImplScope.impl_chain_secure_scoped`、`ImplRaw.impl_raw_secure`、`ImplConn.creach_jreach`、`BridgeReqLine.reqline_bridge`、`Verif_request_line.body_ngx_http_parse_request_line`）。按依赖区分：`impl_no_smuggle` 的证明项经桥接定理到达 `model/` 的纯函数，不引用任何 VST 定理；VST 函数体证明在另一个 Rocq 版本中编译同一份模型源文件；`impl_sat` 只在桥接层见证前提非空。见 [`ev-v4.md`](ev-v4.md)。

EV-V 也没有新增定理，也没有新增范围登记。它引用的定理都已在 `theorems.json` 中登记。证明项级审计（`scripts/ev-term-deps.py`，CI 核对）显示：`ImplSecure.impl_no_smuggle`、`impl_chain_secure`、`impl_sat` 的证明项都到达七条桥接定理与八个 NginxFV 纯函数模块，不到达 `CallerCompose` 等调用方组合定理，也不到达 VST 或 Clight 常量。见 [`ev-v5.md`](ev-v5.md) 第 5 节。

EV-VI 也没有新增定理。它逐条核对已登记的范围，更正了四条：
- `ILCode.rel_char@2`：`NonEmpty` 指每个码字的编码非空，不是语言非空；
- `ILCode.layer_witnesses@2`：同一处措辞；
- `Stream.stream_comparable@2`：结论是可比，即一个序列是另一个的前缀，不是互为前缀；
- `ImplRaw.impl_raw_secure@2`：写出全部六个合取项。

它还为 DAExternal 中已有的四条定理补登范围：
- `overread_only`、`dupread_only`：各是一个只出现一种读法的见证；
- `readings_overlap`：三种读法在同一历史中同时成立的见证；
- `hidden_overread_at`：一般定理，只对同一条读出消息，Hidden 与 Overread 互斥。

因此三种读法是穷尽的析取（需要排中律与 WellAnchored），不是互斥分类；`Hidden` 是关于读写起点的定义，不涉及网关输出的观察；`DupRead` 是两次不同的读出提交具有相同起点，不要求这个起点对应任何写出。见 [`ev-v6.md`](ev-v6.md) 第 2 节。

EV-FINAL（协议 v7）同样没有新增定理，只更正一条登记：`ImplSecure.impl_no_smuggle@2`。`ImplConn.kst` 中的 `k_fwd` 是客户端写出的请求，nginx 转发的请求是 `n_fq`；定理说的是在满足前提的 nginx 实现状态机模型中，后端读到的第 i 个请求与客户端第 i 次写出的请求满足 `R_chain req_sim hostv`。见 [`ev-v6.md`](ev-v6.md) 第 9 节。

## 11. 协议安全基础 PS（PS01–PS10，PS-I）

PS-I 判断外部的 HTTP/1.1 协议安全主张（Kettle，*HTTP/1.1 Must Die*）哪些能在模型中严格陈述，见 [`ps-v1.md`](ps-v1.md)。不修改任何已有定义，`Ambiguity.req_unique` 与 `Stream.stream_comparable` 原样复用。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSDefs.accept_diff_not_boundary`、`accept_diff_not_sem`、`boundary_not_sem`、`boundary_coaccept`、`sem_coaccept`、`incomparable_diff` | 四种差异不是互相独立的：同一输入上部分互斥、部分蕴含（PS-F01） | — |
| `PSDefs.coaccept_unique_iff` | 共同接受唯一 ⇔ 每个输入上既无边界歧义也无语义差异 | 消息关系与字节相等可判定 |
| `PSDefs.below_common_coaccept` | 两个读方都在同一读方之下，则共同接受唯一 | 消息关系是等价关系 |
| `PSDefs.coaccept_unique_join` | 两个读方共同接受唯一 ⇔ 存在共同的上界读方 | 同上 |
| `PSDefs.coaccept_stream_comparable` | 共同接受唯一 ⇒ 同一连接上的消息序列可比 | — |
| `PSDefs.stream_eq_not_coaccept` | 反例：消息序列在每个输入、每个燃料上都相等，边界仍可不同 | — |
| `PSDefs.coaccept_not_full` | 反例：共同接受唯一不推出完整一致 | — |
| `PSH1.h1_below_lenient` | 每个 profile 的读方都在 `lenient` 之下（`req_unique` 成立的结构性原因） | — |
| `PSH1.h1_coaccept_unique` | 任意两个 profile 共同接受唯一；无边界歧义（`h1_no_boundary_amb`）、无语义差异（`h1_no_sem_diff`） | — |
| `PSH1.h1_coaccept_every_pair` | 非空性：任意两个 profile 至少在一个输入上共同接受 | — |
| `PSH1.h1_accept_diff` | 非空性：`strict` 与 `lenient` 接受的语言不同 | — |
| `PSH1.h1_coaccept_te_cl` | 非空性：共同接受的输入可以走到 TE+CL 这一分帧选择，两方按 chunked 读出同一边界 | — |
| `PSH1.h1_comparable_not_eq` | 两个 RFC profile 的请求序列可比但不相等（1 条对 2 条） | — |
| `PSH1.h1_not_full` | `strict` 与 `lenient` 不完整一致 | — |
| `PSH1.ps1_conditional_framing` | 条件分帧定理：两个读法都被某个 profile 覆盖的接收方共同接受唯一，且请求序列可比 | 两个读方各自 `Covered`（模型覆盖前提） |
| `PSH1.ps1_ambiguity_needs_uncovered` | 两个接收方之间的边界歧义或语义差异，意味着不是两方都被覆盖 | — |
| `PSH1.cl0_reader_not_covered` | 覆盖前提非平凡：CL.0 偏差读方与 `strict` 存在边界歧义，不被任何 profile 覆盖 | — |

## 12. 协议安全基础 PS-II-A（PS11–PS20）

见 [`ps-v2.md`](ps-v2.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSConform.full_conf_must`、`PSConform.may_irrelevant` | MUST+SHOULD 符合蕴含 MUST 符合；MAY 与未规定不改变符合的行为集合 | — |
| `PSConform.model_transfer`、`PSConform.impl_transfer` | S ⊆ M（或 I ⊆ M）且 M ⊨ φ ⇒ S ⊨ φ（I ⊨ φ），由 `PFTransfer.safe_transfer` 得到 | — |
| `PSConform.under_no_transfer` | M ⊆ S 且 M ⊨ φ 推不出 S ⊨ φ | — |
| `PSConform.down_transfer2` | S 在 M 的向下闭包内、性质反单调时，配对性质从 M 迁移到 S | 性质反单调 |
| `PSConform.intrinsic_conditional`、`conditional_true`、`conditional_not_intrinsic` | 内在 ⇒ 条件；合同恒真时等价；条件推不出内在 | — |
| `PSConform.impl_from_conditional`、`impl_not_intrinsic` | 实现在 S ∩ C 内时继承条件保证；实现安全推不出内在 | — |
| `PSConform.intrinsic_level`、`level_not_intrinsic` | MUST 级内在 ⇒ MUST+SHOULD 级内在，逆不成立 | — |
| `PSConform.coagree_not_transitive` | 与同一参考读方共同接受一致，不能传递到两个读方之间 | — |
| `PSH1Conform.rfc_reader_covered`、`lenient_not_rfc_reader` | 符合 `Allowed` 的读方被覆盖；被覆盖不推出符合 | — |
| `PSH1Conform.h1_intrinsic_framing` | 任意两个符合 `Allowed` 的请求读方共同接受唯一、请求序列可比。这是相对 `Allowed` 的内在分帧性质；归属于 RFC MUST 级符合性需要额外的规范覆盖证明或充分性假设（PS-F05） | 两个读方符合 `Allowed` |
| `PSH1Conform.rfc_reject_breaks_model_property` | fv-http 上的不足近似：每个 profile 都接受的输入，符合 `Allowed` 的读方可以拒绝 | — |
| `PSH1Conform.acceptbound_below`、`below_acceptbound` | `AcceptBound` 与 `BoundaryAgree` 一起推出后端在该 profile 之下；在其之下推出 `AcceptBound` | — |
| `PSH1Conform.ngx_not_covered`、`hap_not_covered`、`ngx_not_accept_conform` | nginx、HAProxy 函数模型不被任何 profile 覆盖；nginx 不符合 `Allowed` 的接受分支 | — |
| `PSH1Conform.ngx_coagree` | nginx 与同意其选择的 profile 共同接受时读法相同 | `ngx_agree_profile` |
| `PSH1Conform.expect_intrinsic_full`、`expect_not_intrinsic_must`、`expect_conditional_must`、`expect_level` | Expect/100-continue：任意时机下后端读到客户端完整发出请求的前缀，在 `LFull`（强化合同 `ob82` 读法）下内在，在 MUST 级不内在，在 MUST 级加合同「客户端继续发送」后成立。`ob82` 强于 RFC 9110 §7.5 原文，`expect_level` 不是 RFC 的 MUST/SHOULD 分界（PS-F06，见第 13 节） | 三条义务的表（#82 的强化版本、#100、写出谓词） |
| `PSH1Conform.expect_sender_not_enough` | 发送方完全符合、接收方违反 #100 时不成立 | — |
| `PSH1Conform.rfc_accept_diff`、`cl0_not_rfc` | S 内存在语言不同的读方；PS-I 的 CL.0 读方不符合 `Allowed` | — |

## 13. 协议安全基础 PS-II-B（PS21–PS30）

见 [`ps-v3.md`](ps-v3.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSAdequacy.drop_trig_stronger`、`drop_exc_stronger`、`drop_trig_strict`、`drop_exc_strict` | 去掉 RFC 要求的触发条件或例外得到更强的义务；存在不触发（或例外）且不履行的行为时严格更强 | — |
| `PSAdequacy.sysconfj_none`、`sysconfj_all`、`sysconfj_between` | SHOULD 的合理理由作为未知参数 `J`：`J` 恒假是 `LFull`，恒真是 `LMust`，任意 `J` 介于两者之间 | — |
| `PSAdequacy.should_robust_iff_must`、`should_contract_iff_full` | 对所有不受约束的理由谓词 `J` 均成立的保证等价于 MUST 级保证（现实中哪些理由合理需要 `Admissible J` 假设，PS-F07）；`J` 恒假时恰是 `LFull` 保证 | — |
| `PSAdequacy.trel_unique`、`trel_cases` | 等价、强化、弱化、不可比两两互斥，两个包含方向判定后恰有一种成立 | 包含关系可判定（`trel_cases`） |
| `PSAdequacy.unrep_no_exact`、`unrep_true_weak`、`unrep_false_strong` | 不可表达（UNREPRESENTABLE）时不存在等价翻译；默认取真是弱化，默认取假是强化 | `Unrep` |
| `PSAdequacy.box_greatest`、`dia_least`、`unrep_box_strong`、`unrep_dia_weak`、`rep_box_exact` | 必然像是最大的强化翻译，可能像是最小的弱化翻译；不可表达时二者都严格，可表达时必然像等价 | — |
| `PSAdequacy.exact_transfer`、`weak_transfer`、`strong_gap_transfer`、`strong_witness_transfer` | 安全性质沿等价与弱化迁移；强化时当且仅当差集上也成立才迁移；见证沿强化迁移 | — |
| `PSAdequacy.strong_no_transfer`、`incomp_no_transfer`、`weak_witness_no_transfer` | 强化、不可比不迁移安全性质；弱化不迁移见证 | — |
| `PSAdequacy.sysconf_mono` | 逐条强化义务（角色、强度不变）得到更小的符合集合 | — |
| `PSH1Adequacy.r82_unrep`、`ob82_box`、`ob82_strong`、`r82_dia_true` | RFC 9110 §7.5（#82）的触发与例外在 `xbeh` 上不可表达；`ob82` 恰是 #82 的必然像，严格更强；可能像平凡 | — |
| `PSH1Adequacy.expect_full_not_intrinsic_rfc82`、`expect_intrinsic_needs_strengthening` | 在自由上下文及三条义务的形式模型中，按原文 #82，Expect 的保证在 MUST+SHOULD 级也不是内在的（对可实现执行与完整 RFC 义务集合为 `UNKNOWN`，PS-F12）；PS-II-A 的 `expect_intrinsic_full` 依赖强化 | 三条义务的表，#82 按原文 |
| `PSH1Adequacy.expect_conditional_triggered`、`expect_conditional_noreuse`、`noreuse_weaker`、`noreuse_not_from_rfc82` | 每条请求都触发 #82 且无相反指示时成立；证明实际只需「截断后不复用连接」，它严格弱于 `ob82`，且不由原文 #82 推出 | `Triggered` 或 `NoReuse` |
| `PSH1Adequacy.sender_not_enough_rfc82`、`expect_not_should_robust` | 「只有发送方符合不够」迁移到原文 #82；Expect 的保证不是对所有不受约束的理由谓词都稳健（不说明存在现实中合理的例外） | — |
| `PSH1Adequacy.ob100_alphabet`、`skip_nocontent`、`skip_none` | `ob100` 在服务器动作字母表上等价于 RFC 9112 §9.3（#100）；对无内容请求，跳过与读取在后端不可区分 | — |
| `PSH1Adequacy.must_framing_if_bridge`、`must_framing_if_covered`、`bridge_needed` | 任意读方集合包含于 `RfcReader`（或 `Covered`）时 PS-I 分帧结论成立；这一包含不是自动的 | 桥梁包含 |
| `PSH1Adequacy.allowed_rejects_ungrammatical`、`rfc_reader_should_choice` | `Allowed` 拒绝 RFC 只以 SHOULD 要求拒绝的非文法输入；`RfcReader` 含采用 SHOULD 视为错误之选择的读方 | — |

## 14. 协议安全基础 PS-II-C（PS31–PS40）

见 [`ps-v4.md`](ps-v4.md)。PS-II 的核心定理索引、依赖图与冻结见 [`ps-ii.md`](ps-ii.md)。`W` 是可实现完整行为集合的参数。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSRealize.expressible_iff`、`const_box_expresses` | 规范性质在可实现行为上可由载体谓词精确表达（PF 的 `Expressible`），当且仅当它在每个可实现观察类上恒定；此时 `BoxW` 就是精确翻译 | — |
| `PSRealize.unrepw_iff_split`、`unrepw_not_expressible`、`free_unrep_iff`、`free_const_observable` | 不可表达等价于存在分裂的可实现观察；`W` 取全集时回到 PS-II-B 的 `Unrep` 与 PF 的 `Observable` | — |
| `PSRealize.box_free_w`、`dia_w_free` | 自由 `Box` ⊆ `BoxW`，`DiaW` ⊆ 自由 `Dia` | — |
| `PSRealize.box_vacuous`、`dia_empty`、`box_dia_img`、`boxne_dia` | 没有可实现行为的观察上 `BoxW` 空真、`DiaW` 为假；在可实现观察上 `BoxW` 蕴含 `DiaW` | `Img b`（后两条） |
| `PSRealize.factor_finer`、`finer_refl`、`finer_trans` | 观察精化是预序；由函数得到的观察更粗 | — |
| `PSRealize.const_finer`、`unrepw_coarser`、`const_restrict`、`unrepw_enlarge`、`coarser_loses`、`restrict_gains` | 可表达性沿观察变细、`W` 变小迁移，不可表达性反向迁移；反方向都不成立 | `Finer` 或 `W' ⊆ W` |
| `PSRealize.box_split_excl`、`notdia_split_excl`、`box_notdia_excl`、`trichotomy_dec` | 可实现观察上 `BoxW`、`¬DiaW`、`Split` 两两互斥；三者完备需要显式可判定前提（构造性逻辑下不能一般证明） | 可判定前提（`trichotomy_dec`） |
| `PSRealize.dia_guarantee`、`box_witness`、`guarantee_restrict`、`witness_restrict_lost` | 对可实现规范行为的载体保证恰是 `DiaW` 上的保证；可实现观察上的 `BoxW` 违反给出见证；缩小 `W` 保持保证、可能丢失见证 | `Img b`（见证） |
| `PSRealize.must_adm_robust`、`adm_robust_full`、`adm_robust_must`、`adm_none_full` | 相对显式可接受理由 `Adm` 的 SHOULD 稳健保证介于 MUST 级与 `LFull` 级之间；接受恒真理由时恰是 MUST 级 | `Adm` |
| `PSH1Realize.r82_unrep_w`、`r82_const_quiet`、`r82_const_triggered` | 两个指定完整行为可实现足以推出 #82 在 `xbeh` 上不可表达（充分条件，不是必要条件）；`W` 中从不在发送期间收到响应，或每条都触发且无相反指示时可表达 | 可实现性前提 |
| `PSH1Realize.ob82_boxw`、`boxw_ob82`、`r82_diaw` | `ob82 ⊆ BoxW`；在 `(b, ctx_loud)` 可实现处相等；在 `(b, ctx_quiet)` 可实现处 `DiaW` 为真 | 可实现性前提 |
| `PSH1Realize.expect_rfc82_not_intrinsic_w`、`expect_intrinsic_triggered_w` | `(xb_abort, ctx_quiet)` 可实现足以推出按原文 #82 的 Expect 保证不内在；`W` 中每条都触发且无相反指示时保证成立 | 可实现性前提 |

## 15. 协议安全基础 PS-III-A（PS41–PS50）

见 [`ps-v5.md`](ps-v5.md)。与协议无关的组合词汇在 `PSCompose`，HTTP/1.1 实例在 `PSH1Compose`；后者只是已有定理的重述。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSCompose.integ_policy`、`contract_compose` | 后端在写出类 `W` 上有 `Integ W R h`、关系 `R` 把策略 `P` 带到 `P'`（`Keeps`）时，前端逐条满足 `P` 推出后端观察逐条满足 `P'` | 前端写出在 `W` 中 |
| `PSCompose.keeps_needed`、`keeps_iff_all_hops`、`integ_policy_on`、`keepson_not_keeps` | 「每个满足 `Integ W R` 的跳都保持策略」⇔ 受限版本 `KeepsOn W P P' R`；`KeepsOn W` 已充分；不受限的 `Keeps` 严格更强、不必要（PS-F13） | 消息类型上相等可判定（仅必要方向） |
| `PSCompose.integ_not_policy`、`first_only_not_policy`、`contract_needs_class`、`contract_needs_keeps` | `Integ` 单独不保持策略；只检查首条不够；去掉写出类或 `Keeps` 条件后组合失败 | 见证（`bool`） |
| `PSCompose.integ_comp`、`prefixr_comp`、`integ_chain`、`policy_chain` | 第一跳输出落在第二跳写出类中（`Outputs`）时，`Integ` 沿链组合，关系为 `IPCompose.comp`；有限链上关系自反传递时同样成立 | `Outputs` |
| `PSCompose.integ_comp_needs_outputs` | 两跳各自有 `Integ`，缺少 `Outputs` 时链不再有 `Integ` | 见证（`bool`） |
| `PSH1Compose.integ_iff_nosmuggle`、`integ_of_compose` | `Refine.NoSmuggle F be` 恰是对每个燃料的 `Integ F (是其视图)`；`Refine.compose` 的这一形式 | — |
| `PSH1Compose.host_integ_spec`、`host_integ_ngx`、`validation_each_safe_integ`、`host_policy_scope` | `TwoHop.pair_hosts` 是 Host 关系上的 `Integ`；`validation_each_safe` 由 `integ_policy` 推出，只覆盖 Host 校验性质 | `qw_ok_ctl` |

## 16. 协议安全基础 PS-III-B（PS51–PS60）

见 [`ps-v6.md`](ps-v6.md)。中继 = 读方（`ReqFwd.backend`）+ 写方（`view → qwrite`）。只陈述充分条件。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSH1Chain.wire_integ`、`relay_integ_exact`、`relay_integ` | 忠实读方是视图上的 `Integ`；认证中继在 `qw_ok` 上有 `Integ ViewEq` | 读方忠实；`RwPres` |
| `PSH1Chain.relay_outputs` | `RwOk` 给出中继的 `Outputs qw_ok qw_ok` | 读方忠实 |
| `PSH1Chain.http_two_hop`、`http_chain_integrity`、`http_chain_policy` | 前端 → 有限中继链 → 忠实读方：末端读到前端转发请求视图的前缀；视图上的策略沿链保持 | 每个中继 `HopCertified ∧ InterfaceOK`；末端忠实 |
| `PSH1Chain.rw_ngx_ok`、`rw_hap_ok`、`canon_relay_ok`、`ngx_relay_ok`、`hap_relay_ok` | RFC 参考读方、nginx、HAProxy 函数模型读方配上 nginx、HAProxy 函数模型写方（不转发客户端字段）是认证中继 | Host 值合法 |
| `PSH1Chain.chain_nonempty` | 三个中继组成的链满足全部前提，一条请求经过后被读出 | 无（具体实例） |
| `PSH1Chain.rwok_independent`、`rwpres_independent` | `RwOk` 与 `RwPres` 互不蕴含 | 见证 |
| `PSCompose.outputs_comp`、`outputs_chain` | `Outputs` 沿链组合 | — |

## 17. 协议安全基础 PS-III-C1（PS61–PS70）

见 [`ps-v7.md`](ps-v7.md)。字段感知中继 = 报告字段的读方（`TwoHop.fbackend`）+ 写方（`fview → qwrite`）。只陈述充分条件。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSH1Field.sees_proj`、`field_view_integ`、`spec_proj`、`ngx_proj` | 字段观察投影到视图；字段级完整性推出 PS-III-B 的视图级完整性；字段读方投影后是 `be_spec`、`be_ngx` | — |
| `PSH1Field.obs_finer`、`host_not_view_expressible` | 字段观察比视图更细（`PSRealize.factor_finer`）；Host 性质在视图上不可表达（`PSRealize.unrepw_not_expressible`） | `qw_ok` |
| `PSH1Field.exact_keeps`、`norm_keeps`、`rewrite_keeps_iff`、`free_keeps_iff` | 四类字段合同下的策略保持条件；重写时前后策略可以不同 | `free_keeps_iff`：前端策略可满足 |
| `PSH1Field.fk_comp_exact_l`、`fk_comp_exact_r`、`fk_comp_rewrite`、`fk_comp_norm`、`fk_comp_free` | 字段合同的复合（与 `FFree` 复合只蕴含 `FFree`，非等价） | — |
| `PSH1Field.frelay_integ`、`frelay_outputs`、`fchain_integ`、`http_field_chain` | 字段感知中继及有限链的字段级完整性；端到端关系是各合同的复合 | `FCertified`、`FIfaceOK`、`FContract`；末端读方忠实且有字段合同 |
| `PSH1Field.field_policy` | 复合合同把前端策略带到后端策略时，字段策略沿链保持 | 同上；`VKeeps` |
| `PSH1Field.hfwd_ok`、`hset_ok`、`spec_reader_norm`、`ngx_reader_exact`、`ngx_reader_hides` | Host 转发写方为 `FExact`，Host 配置写方为 `FRewrite`；RFC 读方 `FNorm sq`，nginx 读方对 `alnum_dash` 名字 `FExact`、其他名字丢弃 | 写出类 `WH`；读方 `HostSeen` |
| `PSH1Field.host_policy_hfwd`、`host_chain_nonempty` | 任意多个 Host 转发中继加 RFC 读方，`sq` 不变的 Host 策略端到端保持；两中继参考链非空 | 同上 |

## 18. 协议安全基础 PS-III-C2（PS71–PS80）

见 [`ps-v8.md`](ps-v8.md)。`Preserve D T P Q`：输入域 `D` 上前端策略 `P` 推出后端策略 `Q`；`Establish D T Q`：不需要 `P`。只陈述充分条件，等价都带所写前提。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSH1Defense.preserve_keepson`、`establish_preserve`、`establish_iff_preserve_true`、`preserve_as_domain` | `Preserve` 就是 `KeepsOn`；建立蕴含保持；建立 ⇔ 从平凡策略保持；前端策略可看作更窄的输入域 | — |
| `PSH1Defense.preserve_dom_mono`、`preserve_rel_mono`、`dependent_not_establish`、`inherits_not_established`、`preserve_vacuous` | 单调性；继承与建立互斥；空域上一切都成立 | — |
| `PSH1Defense.exact_preserve`、`exact_establish_iff`、`exact_inherits` | 原样转发保持任意策略，只建立域内已成立的策略；域内有满足与违反 `P` 的值时为继承 | `exact_inherits`：两个见证值 |
| `PSH1Defense.norm_preserve`、`norm_establish_iff`、`rewrite_norm`、`normalize_establish` | 规范化合同保持 `Q ∘ map N`；规范化步是 `FNorm` 步并建立规范形 | 后两条：`N` 幂等 |
| `PSH1Defense.rewrite_preserve_iff`、`rewrite_establish_iff`、`const_establish_iff`、`const_preserve_iff`、`const_independent`、`const_not_inherits` | 固定重写：保持与建立都 ⇔ 策略对配置值成立；非空时保持即建立，不存在继承 | 域非空；前端策略在域上可满足 |
| `PSH1Defense.free_establish_iff`、`free_preserve_iff`、`free_not_inherits`、`free_refine` | 只用 `FFree` 推理只能保证普遍成立的策略；`FFree` 之内的关系可以保持更强策略 | 域非空或前端策略可满足 |
| `PSH1Defense.field_preserve`、`field_establish` | 消息层：复合合同在输入域上保持或建立时，字段策略沿有限链保持或对任意请求流成立 | `FChainOK`；末端读方忠实且有字段合同 |
| `PSH1Defense.hk_ok`、`host_ngx_preserve`、`host_ngx_establish` | Host 写方 `rw_hk g` 满足三条义务，合同 `FRewrite (map g)`；末端 nginx 读方的 Host 策略保持与建立 | `HopsOk`（读方忠实、`HostSeen`、`GOk g`） |
| `PSH1Defense.host_forward_preserve`、`host_normalize_preserve`、`host_normalize_establish`、`host_config_establish`、`fwd_depends` | Host 三种模型，各为单个中继、末端 nginx 函数模型读方：转发继承（`fwd_depends` 只针对策略「Host 为 a」：后端保证依赖该输入策略假设，不说明由哪个组件建立它）、规范化建立规范形、配置建立策略 | 同上；规范化 `N` 幂等；配置值合法 |
| `PSH1Defense.mixed_last_config`、`mixed_fwd_norm_preserve`、`mixed_chain_nonempty`、`mixed_establish` | 配置中继是链上最后一个中继时混合认证链建立策略（其后还有中继需另证保持配置值）；转发与 `sq` 规范化的混合链继承；非空实例 | 同上 |

## 19. 协议安全基础 PS-III-D1（PS81–PS90）

见 [`ps-v9.md`](ps-v9.md)。`WLP T Q x := ∀y, T y x → Q y`；`T y x`：`y` 在步后，`x` 在步前。WLP 是已有理论，这里的结论是它与 PS 对象的连接。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSWlp.preserve_iff_wlp`、`establish_iff_wlp`、`wlp_sufficient` | 保持 ⇔ `D ∧ P ⊆ WLP`；建立 ⇔ `D ⊆ WLP`；`WLP` 本身充分 | — |
| `PSWlp.wlp_greatest`、`preserve_union_closed`、`weakest_unique`、`weakest_on_domain` | `dwlp` 是最大的充分前置条件（`ILCore.greatest`）；极大即最大，按逻辑等价唯一 | — |
| `PSWlp.wlp_mono_Q`、`wlp_anti_T`、`dwlp_dom_anti`、`wlp_and`、`wlp_or`、`wlp_false_iff`、`wlp_anti_strict`、`wlp_or_strict` | 对目标单调，对行为关系与输入域反单调；合取精确，析取只单向 | — |
| `PSWlp.wlp_comp`、`tcomp_rchain`、`wlp_eq`、`wlp_rchain`、`chain_preserve_iff` | 复合与有限链上逐跳向前计算 `WLP` | — |
| `PSWlp.wlp_disabled`、`wlp_vacuous_witness`、`wp_some`、`total_preserve`、`enabled_comp_iff`、`wp_comp`、`wp_comp_strict`、`empty_hop_policy` | 空真；`WP` 的复合只单向；不交付的跳满足一切 `Integ` 与 `PolicyPres` | `total_preserve`：`Total` |
| `PSWlp.wlp_exact`、`wlp_norm`、`wlp_norm_inv`、`wlp_norm_strict`、`wlp_rewrite`、`wlp_free`、`wlp_host_chain` | 四类字段合同与 Host 链的 `WLP` | `wlp_norm_inv`：策略只依赖 `map N` |
| `PSWlp.wlp_keepson`、`established_wlp`、`inherits_wlp`、`box_wlp` | 与 `KeepsOn`、`Established`、`Inherits`、`PSAdequacy.Box` 的连接 | — |
| `PSWlp.field_wlp_policy`、`host_wlp_policy`、`contract_stronger_than_impl` | 消息层：`WLP` 作前端策略充分；抽象合同可比实现要求更强 | `FChainOK`；`HopsOk` |

## 20. 协议安全基础 PS-III-D2（PS91–PS100）

见 [`ps-v10.md`](ps-v10.md)。`StreamPre h Q xs := Forall Q (h xs)`，`h : list M → list N`。不需要消息类型的可判定相等。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSStream.policypres_iff_streampre`、`policypres_iff_forall_spre` | `PolicyPres` 就是流前置条件；逐消息策略充分 ⇔ 其流提升包含于 `spre` | — |
| `PSStream.spre_greatest`、`ssuff_union_closed`、`spre_unique` | `spre` 是最大的充分流谓词，按逻辑等价唯一 | — |
| `PSStream.integ_streampre` | 前缀完整性加逐消息 `WLP` 推出流前置条件 | `Integ` |
| `PSStream.decomp_iff`、`decomp_on_iff`、`decomp_on_true`、`decomp_needs_nil`、`decomp_needs_app` | 可逐消息表达 ⇔ 空流成立且与拼接相容；两个条件都必要 | 输入域版本：`Forall W` |
| `PSStream.streampre_map`、`policypres_map_iff`、`map_decomp`、`complete_iff` | 完整逐消息交付时流条件 = 逐消息 `Q ∘ f` | `complete_iff`：交付长度等于输入长度 |
| `PSStream.integ_graph_prefix`、`streampre_prefix_iff`、`first1_integ`、`prefix_not_decomp`、`prefix_not_necessary` | 前缀交付时只在交付前缀上精确；一般不可逐消息表达；逐消息条件不必要 | `Integ` 对函数图 |
| `PSStream.ngx_ffaithful_wh`、`host_hop_integ`、`host_stream_pre`、`host_stream_complete`、`host_stream_instances` | Host 链已交付前缀上的单消息条件是 Host 字段策略，完整交付时整个流条件等价于逐消息 Host 校验；两个实例完整交付 | `HopsOk`、`WH` |
| `PSStream.field_expr_decomp`、`method_not_field_expr`、`host_pre_field_expr` | 字段策略是逐消息谓词的真子类；Host 链条件是 Host 字段策略 | — |

## 21. 协议安全基础 PS-IV-A（PS101–PS110）

见 [`ps-v11.md`](ps-v11.md)。读方族 `rd : P → I → option M`；共同观察为 `PSH1Chain.view`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSCross.coagree_map`、`sub_coagree`、`sub_allacc`、`sub_nonempty`、`sub_cross` | 一致观察经函数仍一致；子集读方继承全称性质与一致性，非空性反向传递 | `Sub rd' rd` |
| `PSCross.h1_read_req`、`h1_cobs_coagree`、`h1_pos_coagree` | HTTP/1.1：任意两个 profile 接受同一字节串时，方法、目标、内容与剩余字节相同 | — |
| `PSCross.h2_id_coagree`、`h2_cobs_coagree`、`h2_length`、`h2_monotone` | HTTP/2：接受的请求相同；content-length 与 DATA 总长一致；更严 profile 只拒绝更多 | `h2_monotone`：`mp_le p q` |
| `PSCross.h3_sub_h2`、`h3_id_coagree`、`h3_length`、`h3_monotone`、`h3_h2_cross` | HTTP/3 是 HTTP/2 的子集读方，继承一致性与长度一致；与 HTTP/2 在任意 profile 下接受同一输入时请求相同 | `h3_monotone`：`mp_le p q` |
| `PSCross.downgrade_cobs` | HTTP/2 请求翻译后由任意 HTTP/1.1 profile 读出一个请求，剩余字节不变；目标保持 `:path` 时共同观察相同 | `tp_body t = BfClFromData`、`h1_ok t q` |
| `PSCross.factor_expressible`、`h1_boundary_unrep`、`h2_stream_unrep`、`h2_authority_unrep` | 共同观察的函数都可表达；连接位置、流标识、`:authority` 不可表达 | 可实现行为：某 profile 接受的消息；流标识用扩展载体 `RealS`，不含连接级可实现性 |
| `PSCross.h3_mp_ok_strict`、`h1_get_ok`、`h2_get_ok`、`h3_get_ok`、`common_instance` | 三个读方族非空，所选输入上共同观察均为 `(GET, /, ε)` | — |
| `PSCross.h3_not_above_h2_delivery` | 同一符合 RFC 9114 的 profile、同一输入，HTTP/2 接受而 HTTP/3 拒绝 | — |

## 22. 协议安全基础 PS-IV-B（PS111–PS120）

见 [`ps-v12.md`](ps-v12.md)。读方族与 `CoAgree` 沿用 `PSCross`；每行写明变化的参数。

| 定理 | 结论 | 可变参数 / 条件 |
| --- | --- | --- |
| `PSFrame.const_coagree`、`only_rejects_coagree` | 固定函数平凡一致；只拒绝的读方族共同接受一致 | `OnlyRejects rd base` |
| `PSFrame.h1_below_lenient`、`h1_rest_coagree` | HTTP/1.1 每种读法都是 `lenient` 的读法；共同接受时剩余字节与已消费长度相同 | profile |
| `PSFrame.h2_frames_only_rejects`、`h2_frames_coagree`、`h2_units_coagree`、`h2_stream_coagree` | HTTP/2 帧、单元序列、单流消息在共同接受时相同 | 帧大小上限、填充校验；流 id 固定 |
| `PSFrame.h2_scan_read_iff`、`h2_scan_coagree` | 干净帧扫描接受的帧相同 | `SETTINGS_MAX_FRAME_SIZE`；续帧状态固定 |
| `PSFrame.h2_frames_fuel_consumed`、`h2_frames_consumed`、`h2_frames_fuel_declared`、`h2_frames_declared` | 接受输入的长度等于各帧 9 字节帧头加载荷之和；每帧载荷长度通过接收方上限 | — |
| `PSFrame.h3_scan_end_free`、`h3_frames_only_rejects`、`h3_frames_coagree` | HTTP/3 接受的帧与结束标志、角色、流类型无关 | 角色、流类型、结束标志 |
| `PSFrame.h3_scan_fuel_consumed`、`h3_frames_consumed` | 每帧至少 2 字节帧头，载荷总长不超过输入（下界；精确分解见 PS-F28 的 `PSSplit`） | — |
| `PSFrame.h2_full_coagree`、`h3_full_coagree` | 帧层组合消息层：共同接受时整个请求相同 | 字段段解码器固定；HTTP/3 结束标志固定 |
| `PSFrame.h2_demo_ok`、`h3_demo_ok` | 两协议帧层与组合读方非空，共同观察 `(GET, /, ε)` | 占位解码器 |

## 23. 协议安全基础 PS-IV-C（PS121–PS130）

见 [`ps-v13.md`](ps-v13.md)。共同身份载体是 `DAMuxEvent.mhist`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSSplit.h3_split_exists`、`h3_split_exact` | 接受的 HTTP/3 流恰好是各帧编码的拼接，长度精确对应 | `h3_frames_read` 接受 |
| `PSSplit.h3_split_unique`、`h3_bytes_coagree` | 切分唯一并决定帧；两个都接受的接收方在同样位置切分 | — |
| `PSSplit.h3_width_unrep` | 编码长度不能由解码后的帧表达 | 可实现：纯扫描接受 |
| `PSIdent.msafe_exact_footprint`、`msafe_exactly_once` | `MSafe ∧ CompleteRecv` 时接收恰好消耗声称流的全部单元；`MSafe ∧ AtLeastOnce ⇒ ExactlyOnce` | — |
| `PSIdent.msafe_not_delivery`、`msafe_not_complete`、`once_complete_not_msafe` | 身份安全、完整提交、至少一次、身份级恰好一次提交互不替代 | 抽象历史上的反例 |
| `PSIdent.h1_ident_k3`、`h1_ident` | HTTP/1.1 配置：`MSafe ⇔ K3Formula`，加 `InRange` 后 `⇔ SmugglingFree` | `UWF`、`DWF` |
| `PSIdent.h2_ident`、`h2_claim_is_sid` | HTTP/2：归属正确，`MSafe ⇔ NoDup`；声称的流是消耗帧的流 id | `Routed`、初态、`Committed` |
| `PSIdent.h3_ident_obs` | HTTP/3：`NoDup ⇔ MSafe (h3ahist) ∧ Honest (h3hist)` | `StructIntegrity`、标识序列一致 |
| `PSIdent.h2_reach_ident`、`h3_reach_ident` | nginx 链可达状态：`MSafe`，提交不重复，消耗单元确定其声明身份（仅凭消息内容能否恢复为 `UNKNOWN`，PS-Open-19） | `HReach`、`J3T` |
| `PSIdent.h1_ident_nonempty`、`h2_ident_nonempty`、`h3_ident_nonempty` | 三种协议的非空正面实例 | — |

## 24. 协议安全基础 PS-IV-D1（PS131–PS140）

见 [`ps-v14.md`](ps-v14.md)。翻译器是 `H2Trans.serialize t`，输入域 `DomH2 t q := h1_ok t q = true`，目标读方 `rd_h1 b` 是 `PSCross.h1_read b`，关系 `RelH2 t q r := req_sim (h1_req t q) r`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSTrans.tguar_conj`、`tguar_dom` | 合取关系的保证 ⇔ 各项的保证；缩小输入域保持保证 | — |
| `PSTrans.rd_h1_spec`、`h2_h1_guar`、`h2_h1_real`、`h2_h1_content` | HTTP/2 到 HTTP/1.1：任意后端 profile 接受翻译结果加任意后续字节时停在后续字节处；方法、内容相等，目标为 `target t q`，版本 1.1，无 Trailer 段，字段 `fs_sim`；域内必接受 | `tp_body t = BfClFromData`、`h1_ok t q` |
| `PSTrans.h3_h1_guar` | HTTP/3 到 HTTP/1.1：同一保证，源域为 HTTP/3 可接受的消息 | 同上；经 `PSCross.h3_sub_h2` |
| `PSTrans.target_origin_verbatim`、`target_checked_vchar`、`target_absolute_differs`、`sp_path_contract` | 原点形式且路径不被改写时目标等于 `:path`；绝对形式下不等；路径重编码决定消息是否在翻译器域内 | 配置；后两条是模型中的配置对比 |
| `PSTrans.h1_host_single`、`fs_sim_values`、`h2_h1_host` | `:authority` 存在时翻译结果恰好一个 Host 值；后端读到恰好一个 Host 值，`sq` 后等于 `:authority` | `h1_ok`、`BfClFromData` |
| `PSTrans.fwd_src_sound`、`fwd_src_ge`、`fwd_src_sorted`、`h2_h1_positional` | 后端第 `k` 个请求对应第 `k` 个转发流，源映射单射保序并指回连接中被接受的流 | 前端分帧配置 `BfClFromData` |
| `PSTrans.trans_hop_forall2`、`trans_hop_integ`、`trans_hop_complete`、`trans_then` | 翻译跳满足 `PSCompose.Integ` 并在写出类内完整交付；与下游跳按 `integ_comp` 组合 | `BfClFromData`；下游写出类包含翻译后的读结果 |
| `PSTrans.h2_h1_nonempty` | 严格 profile 接受的 `fl_get` 在域内，任意后端读出相关请求，目标等于 `:path` | — |

## 25. 协议安全基础 PS-IV-E（PS141–PS150）

见 [`ps-v15.md`](ps-v15.md)。本阶段以评价已有证据为主，只新增两条桥梁定理。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSClaims.h3_h1_nonempty` | 严格 profile 的 HTTP/3 读方接受的 `fl_get` 在翻译合同内，任意后端读出满足 `RelH2` 的请求并停在空剩余字节处 | — |
| `PSClaims.frames_not_content` | 同一帧、同一单流消息、同一 profile，两个字段段解码器得到共同观察不同的两个被接受请求 | 解码器函数为参数；不说明解码器符合 HPACK、状态可达或解码器相同是必要条件 |

## 26. 统一证明资产登记 AR-I（AR01–AR10）、可信前提依赖图 AR-II（AR11–AR20）、实证证据登记 AR-III（AR21–AR30）、持续审计 AR-IV（AR31–AR40）与综合验收 AR-FINAL（AR v1.0）

AR-I 不新增定理。本索引中各研究线主干结论的一部分（31 条）登记在 [`registry/assets.json`](../registry/assets.json)：每条记录全限定名、源码位置、完整陈述（含 Section 上下文与内核打印陈述）、编译 / 独立内核检查 / 公理审计三种证明状态及其机器证据、逐前提的可信基分类、可计算性与已有证据等级的引用。规则见 [`asset-registry.md`](asset-registry.md)，阶段报告见 [`ar-i.md`](ar-i.md)。

AR-II 同样不新增定理。它为这 31 条建立依赖图，并对每条给出机器答案（[`registry/graph/trust-base.json`](../registry/graph/trust-base.json)）：完整陈述；实际依赖的定义与定理；逻辑公理；显式前提；陈述展开后依赖的未证明模型与实现对应假设；其中哪些有独立证据；证据适用的版本；仍为 UNKNOWN 的项。`python3 scripts/ar-graph.py explain <编号或名字>` 打印同样的内容。阶段报告见 [`ar-ii.md`](ar-ii.md)。

AR-III 也不新增定理。精化关系 `REFINES` 的状态现在只有在必要条件（由证明它的条目的信任项推出）确认完整时才可能是 PROVED。外部证据登记在 [`registry/evidence/external.json`](../registry/evidence/external.json)，每条证据回答八个问题（来源、支持或反驳的主张、适用版本、依赖、独立性、有效性、可复核性、冲突）；主张分为形式化、模型、实现、系统四层，状态由 `scripts/ar-evidence.py` 计算，没有 PROVED 一档。例如「Pingora 0.5.0 修复了缓存命中走私」只有 Cloudflare 一个来源（SINGLE_SOURCE），「K3 就是走私」的支持都建立在同一份人工编码上（NOT_INDEPENDENT），系统层主张都不被支持。阶段报告见 [`ar-iii.md`](ar-iii.md)。

AR-IV 也不新增定理。`scripts/ar-delta.py` 把三套登记连成持续审计：改动后算出受影响的资产，并区分证明事实（内核检查过的定理不因外部证据失效而失效）、模型结论与实现对应（证据失效时暂停实现层保证）；PR 上自动生成可信度变化报告并按 FAIL / REVIEW / INFO 门禁。阶段报告见 [`ar-iv.md`](ar-iv.md)。

AR-FINAL 也不新增定理，并把登记冻结为 AR v1.0。它修正了条件集合的审计（状态与等级不变而删去必要条件现在被拒绝，除非有当前有效的消除记录），把四个阶段连成一次追溯（`python3 scripts/ar-final.py trace <编号>`），在历史 PR 上回放审计，用随机性质测试检查状态推理（顺序无关、重复与失效证据不增强、条件保留），并给出四类研究结论的登记格式：Profile 表达能力、Profile 实现一致性、ES 执行语义适用性与 SD 安全性质。结论的级别只能计算，例如 nginx 实现状态机上的无走私（`ARCN-SD-03`）是模型级结论，经 `ARCN-CONF-01` 应用到真实 nginx 时实现层级别为 UNKNOWN，因为真实 C 到规格的那一段精化仍是 UNKNOWN。消费者通过 `python3 scripts/ar-query.py` 读取。阶段报告见 [`ar-final.md`](ar-final.md)。

## 26. Profile–执行–走私对应 PES-I（PES01–PES10）

见 [`pes-v1.md`](pes-v1.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESH1.pes_faithful`、`PESH1.pes_nodiscard` | 实现的读取器忠实于写出且不丢弃剩余字节（ES 的 `faithful_tr`） | `Contract all_inputs I b`、`CompatB b L` |
| `PESH1.pes_stable` | 实现的读取器接受稳定（ES 的 `accept_stable`） | `WellFormed I` |
| `PESH1.pes09_h1` | 单跳执行的提交是写出视图的前缀，SD 轨迹 `ProvFree P_h1`，`HopSI`、`Exclusive`、无 `BoundaryViolation`，消息记录等于消费记录 | `PContract I b`、`CompatB b L`、`ExecH1 I L` |
| `PESH1.pes09_ext` | 同上，Profile v2 扩展契约 | `PContractExt D S Mr I b`、`CompatB b L`、`ReadSoundOn (gamma D S) Mr L` |
| `PESH1.compatB_of_ilp`、`PESH1.compatB_ok` | IL 的持久语言 `ILp fam_spec`、发送方的 `qw_ok` 蕴含相容条件 | — |
| `PESH1.pes09_spec` | 非空：任意 RFC profile 与 `qw_ok` 写出是实例 | — |
| `PESH1.contract_not_compat` | 反例：`spec strict` 满足契约，对相容条件外的写出读出不同的请求 | — |
| `PESH1.pes_vacuous` | 拒绝一切的实现满足全部前提，从不提交（结论只是安全性质） | — |
| `PESH1.pes_faith`、`PESH1.pes_stab` | 流式后端合同 `Faith`、`Stab` | 同 `pes_faithful`，翻译的合法输出是 `L` 中的写出 |
| `PESContracts.pes06_contracts` | `E2EContracts` 由 Profile 前提与其余 12 项合同得到 | 同上 |
| `PESContracts.pes06_es_final` | 两条路径的每个可达状态 `EndToEndSafe`（`ESFinal.es_final`），后端读取器是实现 `I` | 同上 |

## 27. Profile–执行–走私对应 PES-II-A（PES11–PES20）

见 [`pes-v2.md`](pes-v2.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESWriter.exec_inputs` | 写出属于前端语言的执行都可以补上逐项输入记录 | — |
| `PESWriter.wcontract_iff` | 写出方契约恰是语言上界 `WLang F ⊆ Sat Lw` | — |
| `PESWriter.compatB_sat`、`PESWriter.compat_of_components` | 相容在 `oeq` 下闭合；写出方契约与规范相容推出实现语言相容 | — |
| `PESWriter.compat_rfc_writer`、`PESWriter.compat_recv_writer` | 写出规范为 `qw_ok` 或 `RecvL` 时与每个 profile 上界相容 | — |
| `PESWriter.compatB_antitone`、`PESWriter.compatB_below`、`PESWriter.compatB_lenient` | 缩小写出语言、收紧读取方上界都保持相容；在 `lenient` 相容即处处相容 | — |
| `PESWriter.pcontract_up`、`PESWriter.contract_refine` | 放宽上界、接受更少而读法相同的实现都保持读取方契约 | — |
| `PESWriter.pes18` | 双组件执行 `SDSafeH1`，每个提交是前端在同一序号输入上的输出的视图 | `WContract F Lw`、`PContract B b`、`CompatB b Lw` |
| `PESWriter.pes18_rfc` | 同上，无相容前提 | `WContract F qw_ok`、`PContract B b` |
| `PESWriter.pes19_pingora` | Pingora 前端模型与任意 RFC profile 后端 | — |
| `PESWriter.compat_independent` | 两个组件各自满足契约而不相容 | — |

## 27. Profile 3.0 P3-I（P301–P310）

见 [`p3-v1.md`](p3-v1.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3Core.stateless_iff` | 观察上无状态当且仅当观察集合是首输出的自由迭代 | 任意输入、输出事件 |
| `P3Core.histindep_stateless` | 历史无关推出观察上无状态 | 有初始状态 |
| `P3Baseline.hi_witness` | 历史无关不是必要条件 | — |
| `P3Core.stateless_residual` | 观察上无状态推出残差封闭 | — |
| `P3Embed.of_parser_obs` | 嵌入的观察恰好是 v2 的连接观察 `Conn` | — |
| `P3Embed.iota2_first`、`P3Embed.iota1_accept` | 嵌入保持单次读取结果与接受语言 | — |
| `P3Embed.iota2_empty` | 无残差类时 v2 嵌入与 v1 嵌入观察相等 | — |
| `P3Embed.obseq_reader` | 连接观察相等推出读取器逐点相等 | 两个读取器都有进展 |
| `P3Embed.ext_contract_conn` | 实现的每个连接观察都在参考的某个连接观察之下（`TLe`） | 扩展契约；残差读取器良构、相容 |
| `P3Embed.p3_strict` | 一个两状态对象不与任何读取函数、v1、v2 对象观察相等；单次读取域上等于 `iota1 lenient` | 固定观察域 |
| `P3Core.first_obs_collapse` | 单次读取域上任何 P3 对象都等于某个无状态对象 | — |
| `P3Core.table_strict` | 外部输入观察域上，一项动态表的编码器不是无状态的 | — |
| `P3Baseline.p3_i_baseline` | 以上三组结论的汇总 | — |

## 28. Profile–执行–走私对应 PES-II-B（PES21–PES30）

见 [`pes-v3.md`](pes-v3.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESState.pes21_not_h1`、`PESState.pes21_not_fb` | `two_req strict` 的一次执行的投影对任何 `I`、`L'` 都不是 `ExecH1 I L'`，也不是任何 `ExecFB` | — |
| `PESState.scontract_live`、`PESState.scontract_iff` | 归纳形式的有状态合同等价于每个可达状态满足局部契约且在上界之下 | — |
| `PESState.tighten_below` | 继续读取不放宽 profile 时，共享上界化归到初始状态 | `Tighten prof` |
| `PESState.live_faithful`、`PESState.live_reads` | 可达状态的读取器忠实、稳定、不丢弃，接受写出时读出该写出 | `SContract P prof b`、`CompatB b L` |
| `PESState.live_accept_stable`、`PESState.cross_state_unstable` | 状态内接受稳定；`keep1 strict` 满足合同但跨状态不稳定 | `SContract P prof b` |
| `PESState.sexec_live`、`PESState.sstep_h1`、`PESState.pes27` | 执行中的读取器状态可达；每一步是当前状态读取器下的 `CompTrace.Step` | `SContract P prof b` |
| `PESState.pes28` | 有状态执行 `SDSafeSt`：前缀、`ProvFree P_h1`、`HopSI`、`Exclusive`、无 `BoundaryViolation` | `SContract P prof b`、`CompatB b L`、`SExec P L` |
| `PESState.pes28_two_req` | PES21 的执行是实例 | — |
| `PESState.pes29_writer` | 双组件版本，提交来自前端在同一序号输入上的输出 | `WContract F Lw`、`SContract P prof b`、`CompatB b Lw` |
| `PESState.stateless_exec`、`PESState.exec_stateless`、`PESState.pes29` | `of_parser I` 的有状态执行恰是 `ExecH1 I L`，有状态合同恰是 `PContract I b` | — |
| `PESState.pes29_sd`、`PESState.pes29_via_pes28` | `SDSafeH1` 蕴含 `SDSafeSt`；PES09 的安全结论经 `pes28` 得到 | `PContract I b`、`CompatB b L` |

## 29. Profile–执行–走私对应 PES-II-C（PES31–PES40，PES-F02）

见 [`pes-v4.md`](pes-v4.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESInc.binv_step`、`PESInc.corr_consumed` | 位置、交付、线路长度的不变量；已交付前缀 = 已消费前缀 ++ P3 缓冲区 | — |
| `PESInc.deliver_facts`、`PESInc.consume_facts`、`PESInc.read_facts` | 交付把块接在 `avail` 后；接受后 `avail` 恰是剩余字节 | 读取消费前缀 |
| `PESInc.sim_step` | 一个 ES 步由到达与输出两个 P3 事件匹配，`Corr` 保持 | `LSuffix P` |
| `PESInc.pes37`、`PESInc.pes37_ipobs` | 每个有状态执行都有以其交付块为输入的增量路径与增量前缀观察，提交序列等于接受序列 | `LSuffix P` |
| `PESInc.pes38` | 以 `L` 写出前缀为输入、不以输入结束收尾的增量路径都能由执行重放 | `LSuffix P`、写出属于 `L` |
| `PESInc.pes39` | 同一执行上：增量路径、`Corr`、`IPObs`、`SDSafeSt` | `SContract P prof b`、`CompatB b L` |
| `PESInc.pes39_complete`、`PESInc.pes39_pf`、`PESInc.pes39_complete_via_pf`、`PESInc.pes39_simpl` | 观察也是已交付字节上的完整输入前缀观察 | 另加 `IStable P`、活状态 `PFStable` 或 `SImplContract P Q`，后端打开 |
| `PESInc.scontract_ostable`、`PESInc.pipe_not_fstable` | 合同推出活状态 `OStable`、`OutputDet`；`pipe strict` 的初始状态不 `FStable`、不 `PFStable` | `SContract P prof b` |
| `PESInc.scontract_outdet` | 活状态输出唯一 | `SContract P prof b` |
| `PESInc.pesf02_gap`、`PESInc.pipe_safe` | `pipe strict` 满足合同与相容、每个执行 SD 安全，但不 `IStable`，两种分段观察不同 | — |

## 32. Profile–执行–走私对应 PES-III-A（PES41–PES50）

见 [`pes-v5.md`](pes-v5.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESJoint.pes41_bound`、`PESJoint.pes41_sound` | 写出方与其无状态影子 `WRel` 的语言上界相同；每次运行是影子的运行 | — |
| `PESJoint.pes41_gap` | 两状态写出方 `ws2` 的影子接受 `[w_short; w_short]`，但没有运行产生它 | — |
| `PESJoint.srun_wrun`、`PESJoint.sobs_wrun`、`PESJoint.wreach_iff`、`PESJoint.wrun_nth` | `WRun` 与 P3 的 `SRun`、`SObs`、可达状态一致；第 `n` 个输出来自前 `n` 个输入运行到的状态 | — |
| `PESJoint.wscontract_iff`、`PESJoint.wscontract_live` | 写出方契约 ⇔ `WOut W ⊆ Sat Lw` | — |
| `PESJoint.pes44`、`PESJoint.pes44_sobs`、`PESJoint.pes44_wire` | 双端执行中写出方状态是在记录输入上的实际运行终点，已发送写出是记录输出（或去掉被中止的最后一个），线路是输出字节的前缀 | — |
| `PESJoint.pes45`、`PESJoint.pes45_joint` | 运行与执行的全部输出、已发送写出都在 `Sat Lw` 中 | `WSContract W Lw` |
| `PESJoint.pes46` | `CompatB b (WOut W) ⇔ ∃ Lw. WSContract W Lw ∧ CompatB b Lw` | — |
| `PESJoint.pes47`、`PESJoint.pes47_sat` | 双端执行投影为读取方的 `SExec B (WOut W)`（契约下为 `Sat Lw`） | — |
| `PESJoint.pes48`、`PESJoint.pes48_wout` | `SDSafeSt`，且第 `n` 个提交是实际运行第 `n` 步在第 `n` 个记录输入上的输出 | `WSContract W Lw`、`SContract B prof b`、`CompatB b Lw` |
| `PESJoint.pes48_instance` | 有两个提交的双端执行实例 | — |
| `PESJoint.wscontract_of_rel`、`PESJoint.pes49_lift`、`PESJoint.pes49_fb`、`PESJoint.pes49_of_fb` | 无状态写出方下契约即 `WContract F`；双端执行与 `ExecFB F I` 在轨迹层面互相对应 | — |
| `PESJoint.pes49_18`、`PESJoint.pes49_28` | PES18、PES28 由 PES48 推出 | 与 PES18、PES28 相同 |

## 33. Profile–执行–走私对应 PES-F04（两端有状态的实例）

见 [`pes-f001-review.md`](pes-f001-review.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESJointInstance.wh_not_stateless` | 合成写出方 `wh` 的观察不等于任何无状态写出方的观察 | — |
| `PESJointInstance.wh_contract`、`PESJointInstance.wh_wout` | `WSContract wh qw_ok`；`WOut wh` 恰是 `{w_ok, w_b}` | — |
| `PESJointInstance.jh_exec` | 写出方与 `two_req strict` 的六步双端执行，两端状态都变化，两次提交 | — |
| `PESJointInstance.pesf04` | 该执行上 `SDSafeSt`、`Attr`、`SObs wh [tt; tt] [w_ok; w_b]` | 经 `PESJoint.pes48` |
| `PESJointInstance.pesf05_contract_not_compat` | `ws2` 满足写出方契约（上界 `{w_ok, w_short}`），但 `CompatB strict (WOut ws2)` 不成立：写出方契约单独不推出相容 | — |
| `PESJointInstance.pesf04_history` | 两次提交不同；同一输入在两个状态下输出不同；第二次提交归属于第一个输入之后的状态 | — |

## 28. Profile 3.0 P3-II-A（P3-F01、P311–P320）

见 [`p3-v2.md`](p3-v2.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3Refine.obsLe_antisym` | 双向观察包含等价于观察相等 | — |
| `P3Refine.fwdsim_not_obsLe` | 反例：普通前向模拟成立，观察包含不成立 | 两个单状态对象 |
| `P3Refine.vissim_pobsLe`、`P3Refine.vissim_obsLe` | 保持事件的模拟推出前缀与完整观察包含 | `VisSim` |
| `P3Refine.pobsLe_obsLe` | 前缀包含推出完整包含 | — |
| `P3Refine.obsLe_not_pobsLe` | 反例：完整包含不推出前缀包含（不终止的执行） | — |
| `P3Refine.pobsLe_iff` | 前缀包含与完整包含等价 | 具体对象可延伸 |
| `P3Refine.isim_pobs`、`P3Refine.internal_diverge` | 内部步骤停顿时可见轨迹是前缀观察；内部发散不被观察 | `ISim` |
| `P3Refine.obsLe_not_vissim` | 反例：轨迹包含不推出模拟 | — |
| `P3Refine.vissim_iff_det` | 模拟存在当且仅当前缀包含 | 抽象对象确定 |
| `P3RefineH.obsLe_reader` | 嵌入读取器的观察包含是逐点相等 | 两个读取器都有进展 |
| `P3RefineH.contract_not_obsLe` | 反例：v1 契约不推出观察包含 | — |
| `P3RefineH.ext_contract_tle`、`P3RefineH.obsLeBy_tle_trans` | v2 扩展契约推出 `ObsLeBy TLe`，后者是预序 | 残差读取器良构、相容 |
| `P3RefineH.p3_iia_baseline` | 以上结论的汇总 | — |

## 34. Profile–执行–走私对应 PES-III-B（PES51–PES60）

见 [`pes-v6.md`](pes-v6.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESObs.jstep_shape`、`PESObs.xobs_counts` | 一步只增加输入或只增加提交；关闭标志单调 | — |
| `PESObs.pes54` | 外部观察保留输入序列、提交序列与两端关闭标志 | `JExec` |
| `PESObs.pes55` | 外部观察满足 `Guar`（写出方在观察到的输入上有运行，其输出视图延伸观察到的提交）与 `Causal`（任何前缀中提交数不超过输入数） | `SysC`、`JExec` |
| `PESObs.pes56_nonunique`、`PESObs.wh_det` | 两条执行外部观察相同、交付量不同；其写出方是确定的 | — |
| `PESObs.pes56_ident` | 写出方确定时，观察相同的执行有相同的写出方输出与状态 | `WDet` |
| `PESObs.pes58` | 系统契约逐状态迁移为 ES 读取器合同（`faithful_tr`、`accept_stable`、`NoDiscard`） | `SysC`、`JExec` |
| 流式翻译器、验证器组件合同 → `c_mono`、`c_fin`、`c_iv` → `E2EContracts`、ES-FINAL | 已证（全称范围；条件：对参考对象 `TrRef`、`VRef` 的观察包含，翻译器进展、确认实现 `fin`、`iv` 投影）；`c_prefix` 只在合法请求域上 | `PESStream.pes83`、`PESStream.pes85`、`PESStream.pes86`、`PESStream.pes84`、`PESStream.pes88_prefix_strict`、`PESStreamMigrate.pes89_final` | PES-III-C2-A：组件来自 P3-III-C2-A；受限域定理单独保留，不计入已消解的字段，见 [`pes-v9.md`](pes-v9.md) |
| 响应读取器、提前响应组件合同 → `c_online`、`c_ef` → `E2EContracts`、ES-FINAL | 已证（全称范围；条件：对参考对象 `RdRef`、`ERef` 的观察包含，`RdReal`、`EfReal`）；合法域入口在以合法请求为请求类型的实例上不需要全称 `PrefixC` | `PESResp.pes95_online`、`PESResp.pes96`、`PESEntry.pes99_final`、`PESEntry.pes99_legal_final`、`PESEntry.prefixc_RL` | PES-III-C2-B：组件来自 P3-III-C2-B；`PrefixC` 使用位置审计见 [`pes-v10.md`](pes-v10.md) PES97 |
| 合法请求实例 ↔ 原实例的执行对应 → 原实例上的 ES-FINAL（`PrefixC` 只在合法请求上） | 已证（单向模拟：原实例的每一步与可达状态都由合法请求实例对应；不含安全性质的对应关系） | `PESExec.zstep_sim`、`PESExec.zr_sim`、`PESExec.safes_rel`、`PESExec.pes109`、`PESExecEntry.pes109_components` | PES-III-D1：冻结定理在合法请求实例上使用，结论经对应搬回原实例，见 [`pes-v11.md`](pes-v11.md) |
| `PESObs.pes59` | 统一入口：内部 `SDSafeSt`、`Attr`；对应；可观察的 `Guar`、`Causal` | `SysC`、`JExec` |

## 29. Profile 3.0 P3-II-B（P321–P330）

见 [`p3-v3.md`](p3-v3.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3Inc.inc_complete`、`P3Inc.inc_pcomplete` | 完整输入（前缀）观察的视图是任意分段上的增量（前缀）观察 | — |
| `P3Inc.inc_sound`、`P3Inc.inc_psound` | 增量（前缀）观察是完整输入（前缀）观察的视图 | `IStable` |
| `P3Inc.inc_iff`、`P3Inc.seg_indep` | 增量观察等于完整输入观察，与分段无关 | `IStable` |
| `P3Inc.seg_dep` | 反例：一个读取器在两种分段上观察不同，其中一个不是完整输入观察 | — |
| `P3Inc.istable_necessary` | 所有分段的前缀包含推出接受与拒绝在追加后保持视图 | 嵌入读取器 |
| `P3Inc.stable_istable`、`P3Inc.istable_stable`、`P3Inc.wellformed_inc` | 读取器的 `IStable` 等价于 `ParserSpace.Stable`；v2 良构读取器满足 `IStable` 与 `ISuffix` | — |
| `P3Inc.accounted_inv`、`P3Inc.ended_unread`、`P3Inc.ended_incomplete` | 字节核算是不变式；结束时缓冲区是未读后缀，非空即不完整输入 | `ISuffix` |
| `P3Inc.wait_only`、`P3Inc.irun_terminal` | 只能等待时唯一的步骤是收字节或结束；终止状态由最后的输出决定 | — |
| `P3LifeBridge.inc_to_life`、`P3LifeBridge.life_to_inc` | 增量路径与未结束的 `lstep` 可达状态一一对应 | 嵌入读取器 |
| `P3LifeBridge.life_ended_iff`、`P3LifeBridge.life_eof_early` | 结束的 `lstep` 状态被增量语义到达当且仅当读取器等待；反例：`lstep` 可在读取器拒绝处结束 | — |
| `P3Inc.p3_iib_baseline`、`P3LifeBridge.p3_life_baseline` | 以上结论的汇总 | — |

## 30. Profile 3.0 P3-II-C（P3-F02、P331–P340）

见 [`p3-v4.md`](p3-v4.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3Stable.graph_outputdet` | 迁移服从读取函数推出输出唯一 | — |
| `P3Stable.graph_not_total`、`P3Stable.graph_not_nextdet_futuredet` | 反例：不推出全定义、后继唯一、未来等价 | — |
| `P3Stable.nextdet_futuredet`、`P3Stable.futuredet_not_nextdet`、`P3Stable.nextdet_not_outputdet` | 后继唯一推出未来等价，反之不成立；后继唯一不推出输出唯一 | — |
| `P3Stable.sstable_fstable`、`P3Stable.istable_sstable` | 后继相同的稳定性推出弱化稳定性；`IStable` 是每个状态的 `SStable` | — |
| `P3Stable.fstable_inc_iff`、`P3Stable.pfstable_inc_psound` | 增量（前缀）观察等于（包含于）完整输入（前缀）观察 | 活状态 `FStable`（`PFStable`） |
| `P3Stable.fstable_not_sstable` | `FStable` 成立、`IStable` 不成立，增量与完整观察相等 | — |
| `P3Stable.ostable_not_sound` | 反例：输出随追加保持、迁移服从读取函数，增量观察仍多出完整输入给不出的结果 | — |
| `P3Contract.tle_inc_lift`、`P3Contract.scontract_inc` | 完整输入 `TLe` 精化提升到每种分段上的增量 `VTLe` 精化 | 实现活状态 `FStable` |
| `P3Contract.sle_tle` | `StructOrder.SLe` 等价于嵌入之间的 `ObsLeBy TLe` | 两个读取器有进展 |
| `P3Contract.fstable_embedded`、`P3Contract.ext_contract_scontract`、`P3Contract.scontract_embedded_stable` | 嵌入上 `FStable` 即 `Stable`；稳定读取器的 v1、v2 契约是 `SImplContract`；反之推出稳定 | — |
| `P3Contract.p3_iic_baseline` | 以上结论的汇总 | — |

## 31. Profile 3.0 P3-III-A（P3-F03、P341–P350）

见 [`p3-v5.md`](p3-v5.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3PContract.scontract_not_prefix` | 反例：实现契约成立，增量前缀观察不在参考之下 | — |
| `P3PContract.scontract_prefix` | 实现契约推出增量前缀精化（`PVTLe`） | 实现可延伸 |
| `P3PContract.spcontract_inc`、`P3PContract.scontract_spcontract`、`P3PContract.spcontract_not_scontract` | 前缀契约推出增量前缀精化；完整契约加可延伸推出前缀契约，反之不成立 | — |
| `P3PContract.contract_prefix_inc` | 稳定、有进展读取器的 v1 契约给出增量前缀精化 | `Stable`、`Progress` |
| `P3Compose.seq_sobs` | 串行组合的观察是组件观察的关系复合 | — |
| `P3Compose.shared_breaks` | 反例：共享状态时局部观察的复合给不出组合观察 | — |
| `P3Compose.seq_mono`、`P3Compose.fseq_mono`、`P3Compose.stepsim_seq` | 轨迹包含、终态轨迹包含、步调模拟在串行组合下保持 | — |
| `P3Compose.seq_mono_by`、`P3Compose.resp_needed` | 按输出关系放宽的包含在接口条件下组合；没有接口条件不组合 | `Resp`、`R2` 传递 |
| `P3Compose.fwdsim_product` | 反例：停顿模拟在乘积关系下不组合 | — |
| `P3Compose.seq_cong`、`P3Compose.seq_assoc`、`P3Compose.seq_unit_l` | 轨迹等价是同余；结合律与单位 | 轨迹等价意义下 |
| `P3Compose.hide_loses` | 隐藏内部消息后不同的组合可能相等 | — |
| `P3PContract.p3_iiia_baseline` | 以上结论的汇总 | — |

## 32. Profile 3.0 P3-F04（组合审计辅助结论）

见 [`p3-composition-audit.md`](p3-composition-audit.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3Audit.sobsLeBy_eq_iff` | 按相等放宽的包含就是轨迹包含 | — |
| `P3Audit.resp_eq`、`P3Audit.seq_mono_by_eq` | 第一级按相等精化时接口条件自动成立，组合不需要传递性 | 第二级关系自反（`resp_eq`） |
| `P3Audit.sobsle_not_stepsim` | 反例：轨迹包含不推出步调模拟 | — |
| `P3Audit.p3_audit_baseline` | 以上结论的汇总 | — |

## 34. Profile 3.0 P3-III-B（P351–P360）

见 [`p3-v6.md`](p3-v6.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3System.scoped_mono`、`P3System.scope_no_extrapolation` | 适用范围可以缩小；范围外的配置不受声明约束 | — |
| `P3System.meta_not_evidence` | 对精化可靠的元数据检查不接受任何元数据 | 存在不满足声明的实现 |
| `P3System.sat_chain`、`P3System.ref_agree` | 实现精化模型、模型满足契约推出实现满足契约；精化使实现的记录与模型一致 | — |
| `P3System.agree_not_ref`、`P3System.sat_not_ref` | 反例：任意长度内的观测一致不推出精化；满足同一契约的模型不互相精化 | — |
| `P3System.step_trace`、`P3System.trace_by`、`P3System.trace_not_step`、`P3System.by_not_trace`、`P3System.refines_trans` | 组件精化种类的层次、严格性与传递性 | `trace_by` 要求关系自反 |
| `P3System.seq_decomp`、`P3System.shared_no_decomp` | 组合对象可分解；共享状态的组件没有分解 | — |
| `P3System.decomp_stepsim`、`P3System.decomp_sobs`、`P3System.tdecomp_not_sdecomp` | 分解是到组件组合的步调模拟；轨迹层分解严格更弱 | — |
| `P3System.sys_trace`、`P3System.sys_by`、`P3System.sys_step`、`P3System.system_refines` | 组件精化、分解合同、接口合同推出系统精化参考组合 | `sys_by` 需要 `Resp` 与传递性 |
| `P3System.sys_fin`、`P3System.fin_map_needed` | 终态轨迹包含的系统版本；终态映射不可省略 | 分解映射终态 |
| `P3System.fle_not_sobsle`、`P3System.sobsle_not_fle`、`P3System.fle_sobsle`、`P3System.sys_fin_prefix` | 系统级前缀与完整观察互不蕴含；系统可完成时完整推出前缀 | `FExt` |
| `P3System.sys_inst` | 非空实例：两个有状态组件、带额外状态的系统，系统精化成立且系统不是无状态的 | — |
| `P3System.indep_h1`、`P3System.indep_h2`、`P3System.indep_dec`、`P3System.indep_ic`、`P3System.decomp_not_necessary` | 四个前提互相独立；分解不是必要条件 | — |
| `P3System.p3_system_baseline` | 以上结论的汇总 | — |

## 35. Profile 3.0 P3-F06、P3-III-C1（P361–P370）

见 [`p3-v7.md`](p3-v7.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3Own.strictown_product`、`P3Own.seq_strictown` | 严格状态所有权下系统状态与组件状态的乘积一一对应；组合对象的分解是严格所有权 | — |
| `P3Own.sys_indep_not_jointinj`、`P3Own.diag_jointinj_not_indep`、`P3Own.diag_refines` | 行为分解不推出联合单射或状态独立，二者互不蕴含；系统精化定理不需要它们 | — |
| `P3Codec.codec_stepsim`、`P3Codec.codec_identity`、`P3Codec.codec_complete`、`P3Codec.codec_eq` | 编解码组合与合法输入上的恒等对象轨迹等价，模拟关系是同步关系 | `SyncOn`（ES 的 `c_sy_init`、`c_sy_step`，`P3Codec.es_sync`） |
| `P3Codec.sync_reach` | 可达状态都满足同步关系 | `SyncOn` |
| `P3Codec.sync_of_components`、`P3Codec.es_fields_of_sync`、`P3Codec.witness_components` | 编码器、解码器各自对照共同表语义的合同与初始表一致推出同步；同步给出 ES 两个字段的原式 | 合法性覆盖全部字段块（`es_fields_of_sync`） |
| `P3Codec.witness_codec_eq`、`P3Codec.sync_init_needed` | 单项动态表编解码器满足等价；初始状态不同步时消息不保持 | — |
| `P3Codec.hpack_sobs`、`P3Codec.hpack_profile_free` | HPACK 解码器的 P3 观察就是 `Hpack.run_st`；表大小上限相同的 profile 观察相同 | 同一 `hp_max` |
| `P3Codec.trans_trspec`、`P3Codec.trspec_sem`、`P3Codec.trans_sem` | 完整缓冲翻译器与任意 HTTP/1.1 后端组合后，读出的请求与源请求的 HTTP/1.1 渲染 `req_sim` 相等，或不读出 | `BfClFromData` |
| `P3Codec.trans_system` | 前端加后端的单体系统由 `system_refines` 精化组件参考的组合，进而精化语义参考 | `BfClFromData` |
| `P3Codec.codec_not_product` | 编解码器的恒等性质不能由乘积关系的步调模拟得到 | — |
| `P3Codec.p3_codec_baseline`、`P3Own.p3_own_baseline` | 以上结论的汇总 | — |

## 35. Profile–执行–走私对应 PES-III-C1（PES61–PES70）

见 [`pes-v7.md`](pes-v7.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESCodec.pes61_sy_seq` | `c_sy_init ∧ c_sy_step` 等价于 P3 的 `SyncOn`（合法性取全集） | — |
| `PESCodec.pes61_echo`、`PESCodec.pes61_http` | `SyncOn` 时编解码组合回显每个有限序列；已有 HTTP 编解码实例 | `SyncOn` |
| `PESCodec.pes62_enc_sobs`、`PESCodec.pes62_dec_sobs` | 投影时 Profile 的每个有限观察是 ES 函数的计算结果 | `ProjEnc`、`ProjDec` |
| `PESCodec.pes62_vacuous`、`PESCodec.pes62_nondet` | 投影不给出全性；非函数的编码器 Profile 不投影 | — |
| `PESCodec.pes63` | 两端各自从参考初始表开始 ⇒ `c_sy_init` | `EncInit`、`DecInit` |
| `PESCodec.pes64`、`PESCodec.pes64_on` | 编码器、解码器组件合同 ⇒ `c_sy_step`（全集合法性）；真子集时只得到受限版本 | `EncContract`、`DecContract` |
| `PESCodec.pes64_fields`、`PESCodec.pes64_http` | 两项字段与编解码恒等；已有 HTTP 编解码实例 | 组件合同、初始事实 |
| `PESCodec.pes64_domain` | 合法性为真子集时组件合同都成立而 `c_sy_step` 失败 | — |
| `PESCodec.pes68_dec_trace`、`PESCodec.pes68_echo_lost` | 轨迹包含保持可靠性投影；轨迹包含与逐步模拟都不保持回显 | — |
| `PESCross.pes65_info`、`PESCross.pes65_info_total` | 判定 Profile 的投影、正确性与全性 ⇒ `c_info`；全性不能去掉 | `ProjInfo`、`InfoCorrect`、`TotalAt` |
| `PESCross.pes67_ctx`、`PESCross.pes67_ctx_cross` | 两个局部合同加跨组件意图合同 ⇒ `c_ctx`；只有局部合同不够 | `LCtxD`、`LCtxR`、`XIntent` |
| `PESCross.pes67_hv`、`PESCross.pes67_hv_not_local` | `c_hv` 等价于验证器对首部解析的精化；不是验证器单独的性质 | — |
| `PESTrans.pes66`、`PESTrans.pes66_pos` | ES 完整缓冲路径的每个派发对应翻译器 Profile 在来源消息上的一步观察；正实例 | 可达执行 |
| `PESTrans.pes66_gap` | 已有执行派发了翻译器 Profile 拒绝的请求 | — |
| `PESMigrate.pes69`、`PESMigrate.pes69_final` | 组件合同、Profile 前提与其余 7 项 ES 字段 ⇒ `E2EContracts` 与 ES-FINAL 的全部四项结论 | 见 PES69 |

## 36. Profile 3.0 P3-III-C1-B（P371–P380）

见 [`p3-v8.md`](p3-v8.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3Joint.jinv_indinv`、`P3Joint.jinv_reach` | 联合不变量是组合对象上的 INV 归纳不变量，在所有可达状态成立 | `JointInv` |
| `P3Joint.jinv_product` | 局部不变量之积是联合不变量 | 各自保持 |
| `P3Joint.jconfrel_jconf`、`P3Joint.jconf_stepsim`、`P3Joint.joint_sobs` | 联合不变量下参考组合按步对应系统参考，因而轨迹包含 | `JointInv`、`JConf` |
| `P3Joint.joint_system_refines` | 组件精化、分解、接口合同与联合前提推出系统精化任意系统参考 | 以上 |
| `P3Joint.stepsim_seq_inv` | 乘积步调模拟组合时可携带实现之间的联合不变量 | 实现上的 `JointInv` |
| `P3Joint.system_refines_joint` | `system_refines` 是 `J = True` 的特例 | — |
| `P3Joint.abs_jinv`、`P3Joint.abs_jconf`、`P3Joint.enc_abs`、`P3Joint.dec_abs`、`P3Joint.codec_joint` | 编解码器的参考两端以表相等为联合不变量，组合是恒等；满足组件合同的编解码器经组合定理精化恒等 | `EncContract`、`DecSound`、初始表一致 |
| `P3Joint.witness_joint`、`P3Joint.jinit_needed`、`P3Joint.jpres_needed` | 合成编解码器上的非空实例；联合初始条件与联合保持都不可去掉 | — |
| `P3Joint.p3_joint_baseline` | 以上结论的汇总 | — |

## 32. Profile 符合性 PC（PC01–PC140）

见 [`pc.md`](pc.md)。不修改任何已有定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PCCore.conforms_sim`、`PCCore.conforms_on_sim` | 保持观察的前向模拟推出有限观察迹包含 | 带域时域在步上向回封闭 |
| `PCCore.conforms_hide` | 隐藏全部事件时任何实现都符合 | Profile 有初态 |
| `PCCore.conforms_trans_vis` | 符合性跨两个观察映射传递 | 中间系统事件全部可见 |
| `PCCore.par_sim_l`、`PCCore.par_sim_r` | 同步并行组合中一侧组件可换成符合它的实现 | Profile 事件全部可见；同步条件写在 Profile 事件上 |
| `PCCore.conforms_covers`、`PCCore.conforms_safe_pf` | 符合性就是 PF 的覆盖，安全性质迁移 | — |
| `PCCore.fintrace_prefix` | 有限观察迹前缀封闭 | — |
| `PCCore.conforms_not_live`、`PCCore.conforms_diverge` | 进展不迁移；内部发散不被观察 | — |
| `PCCore.contract_conforms`、`PCCore.contract_crash` | 部分正确合同推出调用方符合；被调方可崩溃时不成立 | 调用方步关系对结果单调 |
| `PCChain.jstepl_iff` | 带标签的联合步与 `JStep` 迁移相同 | — |
| `PCChain.model_frozen` | 联合模型的观察迹满足关闭后不再读 | — |
| `PCNginx.nginx_conforms` | nginx 连接状态机的观察迹是联合模型的观察迹 | 已提交请求 `Fwdable`；`hostv` 非空 |
| `PCNginx.nginx_frozen` | nginx 的运行里关闭后不再读 | 同上 |
| `PCComp.chain_par_traces` | 联合 Profile 与 nginx、后端两个组件的组合观察迹相同 | — |
| `PCComp.subst_both_on` | 两侧组件同时换成各自的实现，组合仍符合 | 左侧在向回封闭的域上模拟；Profile 事件全部可见 |
| `PCNginxComp.nginx_comp_conforms` | nginx 组件单独符合 nginx 组件 Profile | 已提交请求 `Fwdable`；`hostv` 非空；不依赖后端 |
| `PCNginxComp.nginx_any_backend` | nginx 与任何模拟后端 Profile 的实现组合后符合联合 Profile | 同上 |
| `PCNginxComp.nginx_conforms_via_comp` | 整机 `CStep` 的符合性可经组件重新得到 | 同上 |
| `PCComp.subst_both_on2` | 两侧组件各在自己的域上替换，组合在两个域上符合 | 两个域都在步上向回封闭 |
| `PCHap.hap_backend_conforms` | HAProxy 连接模型符合后端 Profile `BStep hap_full_mr` | 收到的写都 `qw_ok`；未因缓冲区满放弃 |
| `PCHap.hap_witness` | HAProxy 连接模型有一次收两个请求、都提交的可达运行 | — |
| `PCNginxHap.nginx_hap_conforms` | nginx 与 HAProxy 两个连接模型的组合符合联合 Profile | nginx 已提交请求 `Fwdable`；`hostv` 非空；HAProxy 未放弃 |
| `PCEvid.evidence_sufficient` | 四条局部义务推出实现在环境上符合连接模型 | 环境沿步向回封闭 |
| `PCEvid.evidence_to_profile` | 再与连接模型对 Profile 的符合性组合，实现符合 Profile | 环境推出模型一侧的域 |
| `PCEvid.evidence_par` | 两份证据在并行组合下组合 | 实现的同步与独立由标签决定 |
| `PCEvid.evidence_contract` | 用模型函数证出的证据对包含于其图的被调关系成立 | 实现步对被调关系单调 |
| `PCEvid.evidence_not_necessary` | 存在符合模型却没有任何证据的实现 | — |
| `PCEvidNginx.nh_impl_profile` | 分别有 nginx、HAProxy 证据的两个实现并排运行，符合联合 Profile | 环境推出 `AllFwdableN` 与 `h_gave = false`；`hostv` 非空 |
| `PCNginxHapRun.nginx_hap_witness` | nginx 与 HAProxy 组合有一次两请求转发并提交、留在两侧域内的可达运行 | — |
| `PCNgxDecide.idec_graph` | nginx 调用方运行得到的每个判定都是 `c_req` 的判定 | 五个局部合同（Host、处理器、`process_request_header`、目标、保活） |
| `PCNgxDecide.ngx_idec_profile` | 用该判定关系的 nginx 连接模型符合 nginx 组件 Profile | 同上；已提交请求 `Fwdable`；`hostv` 非空 |
| `PCNgxCover.caller_graph` | nginx 调用方的每个被覆盖判定都等于 `c_req` 的判定 | 五个局部合同；不含 chunked 错误与缓冲区上限 |
| `PCNgxCover.caller_uncovered` | 不被覆盖的调用方判定恰为 chunked 请求体错误与缓冲区上限 | — |
| `PCNgxFinal.crejbody_vacuous` | 原 `CRejBody` 的前提不可满足：chunked 解析器的返回码只有 `NGX_OK` 与 `NGX_AGAIN`，拒绝是 `OInval` | — |
| `PCNgxFinal.chunked_err_at` | chunked 解析器某次调用拒绝时，不管读入、等待、部分取数据与缓冲区复用，`c_read_body` 在流上给出 `BErr` | 字节在 0–255；流长不超过 `MAXOFF - 9` |
| `PCNgxFinal.idecy_graph` | 加入请求体拒绝的扩展判定关系包含于 `graph c_req` | 五个局部合同 |
| `PCNgxFinal.caller_classify` | 每个按阶段的调用方判定：有输出的等于 `c_req`；行、头部、`Content-Length` 的等待与行、头部的上限所在的流上 `c_req` 等待；无输出的都是等待或上限 | 五个局部合同 |
| `PCNgxFinal.wait_sim` | `c_req` 等待时，nginx 连接模型没有转发或拒绝步 | — |
| `PCNgxFinal.limit_abs_close` | 缓冲区上限由一步关闭模拟 | 抽象条件 `LimitAsClose`（由 P3 决定） |
| `PCNgxFinal.ngx_caller_profile2` | 用按阶段调用方判定的 nginx 连接模型符合 nginx 组件 Profile | 五个局部合同；已提交请求 `Fwdable`；`hostv` 非空 |
| `PCNgxConn.conn_internal` | 实现侧连接模型的内部步（等待的调用、缓冲区搬移与复用、请求体分段取数据、阶段交接）保持投影与不变式 | — |
| `PCNgxConn.conn_obs` | 实现侧连接模型的每个带标签步都是 nginx 连接模型到投影后继的一步 | 五个局部合同；连接累计收到字节不超过 `MAXOFF - 9` |
| `PCNgxConn.close_state` | 实现侧的关闭（含缓冲区上限）到达 `NLClose` 的后继 | — |
| `PCNgxConn.ngx_conn_profile` | 实现侧连接模型符合 nginx 组件 Profile | 五个局部合同；已提交请求 `Fwdable`；连接累计收到字节不超过 `MAXOFF - 9`；`hostv` 非空 |
| `PCNgxConnRun.conn_witness` | 实现侧连接模型有一条从初态出发、满足环境的可达运行：POST 带请求体被转发，请求行在两次接收之间等待一次，keep-alive 的第二个请求被转发后关闭 | 局部合同取函数模型；`early` 恒假；`full` 恒假 |
| `PCHapStage.stage_graph` | HAProxy 分段调用的每个结论（结束、错误、等待）都是 `hap_req` 在已消费历史加缓冲区上的结论；消费的调用保持不变式 | 不变式 `SInv` |
| `PCHapStage.kcall_go` | chunked 请求体按段读与整段 `hap_chunked` 一致 | — |
| `PCHapImpl.hap_stage_evidence` | 分阶段的 HAProxy 实现侧连接模型对 `HBStep` 满足四条义务 | 放弃条件 `hfull` 是参数 |
| `PCHapImpl.hap_stage_profile` | 该模型符合后端 Profile | 收到的写都 `qw_ok`；未放弃 |
| `PCHapImpl.ihap_witness_chunk` | 该模型有一条 chunked 请求分五次投递、六次静默调用后提交的可达运行 | — |
| `PCNgxHapStage.nh_stage_profile` | nginx 与 HAProxy 两个实现侧连接模型并排符合联合 Profile | nginx 五个局部合同；两侧环境 |
| `PCNgxHapStage.nh_stage_profile_dis` | 同上，HAProxy 一侧只需从未放弃：写入合法在组合中消去 | nginx 五个局部合同；nginx 环境；HAProxy 未放弃 |
| `PCNgxHapStageRun.nh_stage_witness` | 两个实现侧连接模型并排有一条可达运行：两次同步转发，HAProxy 分段读完并提交两个请求，两侧环境成立 | 局部合同取函数模型 |
| `PCEvidKit.case_profile` | 任何打包成案例的实现，其证据与连接模型的符合性推出它符合 Profile | 环境推出模型一侧的域 |
| `PCStaged.staged_graph` | 满足三条局部义务的分段解析，任何一串调用的结论都是整体解析器在已消费加缓冲区上的结论 | `StagedContract` |
| `PCNgxConnRun.conn_witness_profile` | 该运行的投影是带相同标签的 `CNStep` 运行 | 同上 |
| `PCNgxCover.idec_acc11` | 一个 HTTP/1.1 请求经请求行、头部、处理器、`process_request_header`、无请求体与保活决定被转发 | 局部合同取函数模型 |
| `PCSynth.synth_evidence`、`PCSynth.synth_conforms` | 合成中继的实现侧模型对其连接模型满足四条义务，因此在环境上符合（PC125，方法接入测试，不是 HTTP 实现） | 收到的字节都小于 256；累计不超过 `max` |
| `PCSynth.synth_witness` | 合成中继有一条两次内部搬移、观察为一次接收一次送出的可达运行 | — |
| `PCFinal.pcf_ngx_p3`、`PCFinal.pcf_nh_p3` | nginx 实现侧模型、nginx 与 HAProxy 实现侧模型的组合，在环境上的有序观察包含于 nginx 组件 profile、联合 profile（Profile 3.0 读法，PC137，单向） | 与 `ngx_conn_profile`、`nh_stage_profile_dis` 相同 |
| `PCFinal.pcf_p3o45` | P3 的链实例 `P3NgxChain.conn_hap_p3` 的 HAProxy 证据前提由 `hap_stage_evidence_gave` 代入（关闭 P3-O45） | 同上；HAProxy 未放弃（`IGave`） |

## 37. Profile 3.0 P3-III-D1（A01–A10）

见 [`p3-v9.md`](p3-v9.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3Async.seq_aseq` | 同步组合的观察是带缓冲组合的观察（左步后立即右步） | — |
| `P3Async.ajinv_indinv`、`P3Async.ajinv_reach` | 异步联合不变量是带缓冲组合对象上的 INV 归纳不变量，在所有可达状态成立 | `AJointInv` |
| `P3Async.ajinv_sync` | 异步联合不变量限制到空缓冲区是同步联合不变量 | `AJointInv` |
| `P3Async.aconf_stepsim`、`P3Async.async_trace` | 异步联合不变量下参考组合按步对应系统参考，因而轨迹包含 | `AJointInv`、`AConf` |
| `P3Async.aseq_stepsim` | 带缓冲组合对按步模拟单调 | 组件 `StepSim` |
| `P3Async.async_joint_refines`、`P3Async.async_joint_sobs` | 局部按步精化与异步联合前提推出带缓冲实现组合的系统精化 | 以上 |
| `P3Async.abs_ajinv`、`P3Async.abs_aconf`、`P3Async.async_codec` | 编解码器的参考两端以 `Replay` 为异步联合不变量，组合是带缓冲恒等；满足组件合同的编解码器经缓冲区组合精化带缓冲恒等 | `EncContract`、`DecSound`、初始表一致 |
| `P3Async.async_witness`、`P3Async.async_lag` | 合成编解码器上的非空实例；两条消息同时在途的执行 | — |
| `P3Async.async_desync`、`P3Async.sync_not_async`、`P3Async.ajinit_needed` | 表相等在可达状态上不成立，不是异步联合不变量；联合初始条件不可去掉 | — |
| `P3Async.p3_async_baseline` | 以上结论的汇总 | — |

## 38. Profile 3.0 P3-III-C2-A（P381–P390）

见 [`p3-v10.md`](p3-v10.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3Stream.cum_prefix` | 一次执行中累计输出只增长 | — |
| `P3Stream.trref_run`、`P3Stream.trref_sound`、`P3Stream.trref_prog_iff` | 参考部分翻译器的累计输出不变量；它有全部执行当且仅当 `F` 单调 | — |
| `P3Stream.stream_mono` | `TSound` 与 `TProg` 推出 `ESStream.Mono` | — |
| `P3Stream.stream_prefix_legal`、`P3Stream.stream_prefixc` | 合法请求上的 `PrefixC`；所有请求合法时为原合同 | `TSound`、`TFullSound`、`TFullProg`、`FinC` |
| `P3Stream.vref_sound`、`P3Stream.vsound_le`、`P3Stream.iv_sound` | 精化参考验证器的验证器实现的 `iv` 满足 `IVSound` | `iv` 的接受由验证器执行实现 |
| `P3Stream.vref_confkeep`、`P3Stream.fin_of_validator` | 最终确认保持内容；加上 `fin` 被实现推出 `FinC` | `ConfKeep`、`FinReal` |
| `P3Stream.pipe_jinv`、`P3Stream.pipe_jconf`、`P3Stream.pipe_sobs`、`P3Stream.pipe_safe` | 流水线上的联合不变量；接受时累计输出是合法请求完整翻译的前缀 | `FinC`、合法域 `PrefixC` |
| `P3Stream.hdet_stepsim`、`P3Stream.hdet_stream`、`P3Stream.hdet_contracts`、`P3Stream.h2_stream` | 头部决定的流式翻译器与 HTTP/2→HTTP/1.1 verbatim 实例 | `HDet`、`FinC` |
| `P3Stream.mono_needs_prog`、`P3Stream.prog_not_inherited`、`P3Stream.ivfin_needs_existence`、`P3Stream.confkeep_not_finc` | 存在性前提不可去掉；存在性不随精化继承 | — |
| `P3Stream.p3_stream_baseline` | 以上结论的汇总 | — |

## 37. Profile–执行–走私对应 PES-III-C1-B（PES71–PES80）

见 [`pes-v8.md`](pes-v8.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESDomain.pes73`、`PESDomain.pes75_not_global` | 受限域合同与“可达输入在域内”给出可达域上的合同；不给出全称合同 | — |
| `PESDomain.pes74`、`PESDomain.pes74_dom_needed` | 归纳不变量证明的执行定理只需要可达步骤标签上的合同；去掉可达性事实不成立 | `inv_init`、`inv_step` |
| `PESDomain.canon_rpc_on`、`PESDomain.pes74_pframes` | ES 响应成帧（`ESXSync.canon_rpc`、`ESXSync.pframes_rpc`）在编解码合同只对规划的块成立时仍成立 | `BlocksOk`、`PlanOk` |
| `PESDomain.pes74_components` | 由 P3-III-C1 的组件合同（合法域 `Ok`）得到上一条 | `EncContract`、`DecContract`、`PlanOk` |
| `PESDomain.pes79` | 合成编解码器：全称合同不成立，受限形式仍能成帧并重放 | — |
| `PESDomain.pes77`、`PESDomain.pes77_layer` | 每层都传递性质时复合对应传递性质；一层一致不推出另一层一致 | — |
| `PESJointInv.pes78_jinv`、`PESJointInv.pes78_jinv_contract`、`PESJointInv.pes78_reach` | `SyAbs` 是编码器、解码器组合的联合不变量，可达状态都同步 | 编码器合同、解码器可靠性或完整性、初始事实 |
| `PESJointInv.pes78_not_field` | 不解码的解码器：联合不变量与逐步精化恒等都成立，`c_sy_step` 不成立 | — |

## 39. Profile–执行–走私对应 PES-III-C2-A（PES81–PES90）

见 [`pes-v9.md`](pes-v9.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESStream.pes83`、`PESStream.pes83_hdet` | 翻译器观察包含于 `TrRef Tp` 且有进展 ⇒ `c_mono`（全称）；首部决定的翻译器满足前提 | `SObsLe`、`TProg` |
| `PESStream.pes84`、`PESStream.pes84_pp` | 翻译器部分、完整输出合同 ⇒ 合法请求上的 `PrefixC`（`PrefixL`）与 ES281 的结论 | `TFullSound`、`TFullProg`、`FinC` |
| `PESStream.pes84_all` | 每个请求都合法时得到全称 `PrefixC` | `∀q, Legal q` |
| `PESStream.pes85`、`PESStream.pes85_ref_iff` | 验证器观察包含于 `VRef` 且确认实现 `fin` ⇒ `c_fin`（全称）；参考验证器上二者等价 | `SObsLe`、`FinReal` |
| `PESStream.pes86` | 验证器观察包含于 `VRef`、`iv` 是验证器接受集的投影 ⇒ `c_iv`（全称） | `SObsLe`、`IvOf` |
| `PESStream.pes87` | 四个流式合同成立时 `LimC` 可成立也可不成立 | — |
| `PESStream.prefixc_l`、`PESStream.pp_pr_on`、`PESStream.pes88_prefix_strict` | 全称 ⇒ 合法域形式；合法域形式足以给出 ES281；反之不成立 | — |
| `PESStreamMigrate.pes89`、`PESStreamMigrate.pes89_final` | 原组件合同、流式组件合同与其余 4 项 ES 字段（含全称 `PrefixC`）⇒ `E2EContracts` 与 ES-FINAL 的全部四项结论 | 见 PES89 |

## 40. Profile–执行–走私对应 PES-III-C2-B（PES91–PES100）

见 [`pes-v10.md`](pes-v10.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESResp.pes93`、`PESResp.pes94`、`PESResp.pes95` | 读取器观察包含于 `RdRef` 且实现 `rd` ⇒ 空输入无响应、内容等价、剩余输入保持 | `SObsLe`、`RdReal` |
| `PESResp.pes95_online`、`PESResp.pes95_ref_iff` | 同上 ⇒ `RdOnline`（`c_online`）；参考读取器上前提与 `RdOnline` 等价 | `RdSuffix`（等价） |
| `PESResp.pes96`、`PESResp.pes96_ref_iff` | 提前响应组件不在空输入上响应且实现 `ef` ⇒ `c_ef`；参考对象上等价 | `ENoEmpty`、`EfReal` |
| `PESEntry.prefixc_RL` | `R` 上的 `PrefixL` 等价于合法请求类型 `RL` 上的 `PrefixC` | — |
| `PESEntry.pes99`、`PESEntry.pes99_final` | 原组件合同、流式与响应组件合同、`PrefixC`、`LimC` ⇒ `E2EContracts` 与 ES-FINAL 的全部四项结论 | 见 PES99 |
| `PESEntry.pes99_legal`、`PESEntry.pes99_legal_final` | 同上，以翻译器完整输出合同代替 `PrefixC` ⇒ 请求类型为 `RL` 的实例上的 `E2EContracts` 与四项结论 | 见 PES99；与原实例的对应未证明 |

## 41. Profile 3.0 P3-III-C2-B（P391–P400）

见 [`p3-v11.md`](p3-v11.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3Resp.rrun_srun`、`P3Resp.tryrd_account`、`P3Resp.rd_account` | 读取器执行的字节核算：读出消费的字节加未读字节等于已到达字节 | `RdSuffix` |
| `P3Resp.rnext_resp`、`P3Resp.stop_silent`、`P3Resp.eof_persist`、`P3Resp.rd_empty_wait` | 读取器生命周期：读出的条件、停止后不再读出、结束标志保持、空缓冲时等待 | `RdOnline`（空输入部分） |
| `P3Resp.resp_ajinv`、`P3Resp.resp_aconf`、`P3Resp.resp_system` | 写出方与读取器带缓冲组合的联合不变量；读出的响应按顺序与写出的等价，并恰好消费其字节 | `RdOnline`；不含按关闭定界的响应与输入结束 |
| `P3Resp.rdp_refines`、`P3Resp.online_of_ref` | 读取器精化参考读取器；参考精化加存在性推出 `RdOnline` 两部分 | `RdOnline`、`RdSuffix`；`RdReal` |
| `P3Resp.online_of_components`、`P3Resp.rounds_of_online` | 空输入不读、前缀稳定与可靠往返推出 `RdOnline`；`RdOnline` 推出可靠往返 | `RdEmpty`、`RdStable`、`RdRoundS` |
| `P3Resp.ref_needs_real`、`P3Resp.stable_not_necessary` | 只有可靠性推不出 `RdOnline`；前缀稳定不是必要条件 | — |
| `P3Resp.ef_of_component`、`P3Resp.eref_noempty_iff`、`P3Resp.ef_needs_real` | 提前响应组件推出 `c_ef`；存在性不可去掉 | `ENoEmpty`、`EfReal` |
| `P3Resp.rfc_system`、`P3Resp.rfc_reads` | RFC 读取器与写出方的非空实例 | `rwok` |
| `P3Resp.p3_resp_baseline` | 以上结论的汇总 | — |

## 42. Profile 3.0 P3-III-D2（P3-101–P3-110）

见 [`p3-v12.md`](p3-v12.md)。编号自 P3-101 起，P400 即 P3-100。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3ADec.aseq_not_both`、`P3ADec.sync_not_aseq` | `aseq` 一步不同时读入与输出；同步组合的轨迹不包含在 `aseq` 中 | — |
| `P3ADec.adec_stepsim`、`P3ADec.adec_sobs` | 系统被隐藏后的带缓冲组件组合按步模拟 | `ADecomp` |
| `P3ADec.adec_inv` | 组件的异步联合不变量经投影在系统可达状态上成立 | `ADecomp`、`AJointInv` |
| `P3ADec.ainit_needed` | 空缓冲初始条件不可去掉 | — |
| `P3ADec.hide_stepsim`、`P3ADec.hide_sobs`、`P3ADec.hide_vobs`、`P3ADec.sobs_vobs` | 隐藏保持按步模拟、轨迹包含与可见观察 | — |
| `P3ADec.adec_obsfwdsim` | 异步分解是 INV 的 `ObsFwdSim` | 系统每步至多一个可见事件 |
| `P3ADec.async_system_refines`、`P3ADec.async_system_vobs` | 系统按步精化隐藏后的系统参考；可见观察包含 | `ADecomp`、局部 `KStep`、`AJointInv`、`AConf` |
| `P3ADec.aseq_trace_mono`、`P3ADec.aseq_by`、`P3ADec.aseq_resp_needed` | 轨迹包含在带缓冲组合下保持；`KBy` 需要接口条件 | `Resp`（`KBy`） |
| `P3ADec.async_system_trace`、`P3ADec.async_system_kinds` | 轨迹层系统精化；`KTrace`/`KStep` 任意组合 | `ADecomp`、`AJointInv`、`AConf` |
| `P3ADec.sdec_adec`、`P3ADec.sync_system`、`P3ADec.sync_vis`、`P3ADec.seq_hide` | 同步分解是缓冲区恒空的异步分解 | `SDecomp` |
| `P3ADec.cut_inst` | 带直通 FIFO 的非空实例 | — |
| `P3ADec.p3_adec_baseline` | 以上结论的汇总 | — |

## 43. Profile–执行–走私对应 PES-III-D1（PES101–PES110）

见 [`pes-v11.md`](pes-v11.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESExec.lstep_sim`、`PESExec.rstep_sim`、`PESExec.sstep_sim`、`PESExec.zstep_sim` | 原实例的每一步由合法请求实例在同一事件上的一步模拟，对应保持 | 状态对应 |
| `PESExec.zr_sim` | 原实例的每个可达状态对应合法请求实例的某个可达状态 | — |
| `PESExec.safes_rel`、`PESExec.pes107` | `SafeS` 沿对应迁移；原实例每个可达状态满足 `SafeS` | `PrefixL` 与其余流式合同 |
| `PESExec.pes109`、`PESExec.contractsL_of` | 原实例上 ES-FINAL 的四项结论；原合同记录推出合法域记录 | `E2EContractsL` |
| `PESExecEntry.pes109_components` | 由组件合同得到原实例上 ES-FINAL 的四项结论，不假设全称 `PrefixC` | 组件合同、`LimC` |

## 44. Profile–执行–走私对应 PES-III-D2（PES111–PES120）

见 [`pes-v12.md`](pes-v12.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESSys.pes113` | `JSys` 的顺序观察恰好是双端执行的外部观察去掉关闭事件 | — |
| `PESSys.pes112` | `JSys` 在顺序观察上包含于 `aseq W Vview` | `SysC` |
| `PESSys.pes114_guar`、`PESSys.pes114_causal` | `Guar`、`Causal` 与顺序观察上的形式等价 | — |
| `PESSys.pes116_iff`、`PESSys.pes116` | 系统级 `Causal` 等价于可见观察上的计数界；沿 `VObsLe` 迁移 | — |
| `PESSys.pes115`、`PESSys.pes115_writer` | 系统级 `Guar` 沿 `VObsLe` 迁移；跨写出方模型需要 `SObsLe Wq Wp` | — |
| `PESSys.pes117_det`、`PESSys.pes117_transfer`、`PESSys.pes117_internal` | 确定写出方上 `Guar` 给出观察层归属；归属的迁移；状态对应下参考执行的 SD 安全与归属 | `WDet`；`StateCorr`、`SysC` |
| `PESSysEntry.pes119`、`PESSysEntry.pes119_ord` | 实现系统的每条顺序观察满足 `Guar`、`Causal`；顺序形式下 `JSys` 的任何顺序性质迁移 | P3 异步精化、`ObsCorr`（或 `OrdDec`、`OrdCorr`）、`SysC` |
| `PESSysEntry.pes119_instance` | 合成五层链：组件实现、局部精化、异步分解、系统精化、顺序观察对应到 PES 可观察安全 | — |

## 45. Profile 3.0 P3-F08、P3-III-D3（P3-111–P3-120）

见 [`p3-v13.md`](p3-v13.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3Ord.vobs_loses_order` | 可见包含不推出顺序包含，也不保持交错敏感的前缀封闭性质 | — |
| `P3Ord.oobs_vobs`、`P3Ord.oobsle_vobsle` | 顺序观察投影到可见观察 | — |
| `P3Ord.vobs_oclosed` | 参考接受全部交错时，可见包含推出顺序包含 | `OClosed` |
| `P3Ord.oobsle_refl`、`P3Ord.oobsle_trans`、`P3Ord.sobs_oobs`、`P3Ord.stepsim_oobs`、`P3Ord.oobs_not_sobs` | 顺序包含是预序；轨迹包含推出顺序包含，反之不成立 | — |
| `P3Ord.obsfwd_oobs`、`P3Ord.aseq_onevis` | INV 的事件模拟推出顺序包含；带缓冲组合每步至多一个可见事件 | `OneVis` |
| `P3Ord.ohstep_hstep`、`P3Ord.ohide_oobs`、`P3Ord.ohide_stepsim`、`P3Ord.hide_not_ordered` | 顺序合同下隐藏保持顺序观察；普通隐藏不保序 | `OHStep` |
| `P3Ord.orddec_stepsim`、`P3Ord.async_system_oref`、`P3Ord.async_system_oobs`、`P3Ord.async_system_otrace` | 异步系统精化迁移到顺序观察 | `ADecomp`、`OrdDec`、局部精化、`AJointInv`、`AConf` |
| `P3Ord.onevis_orddec`、`P3Ord.sync_orddec`、`P3Ord.cut_orddec` | 顺序合同的来源 | — |
| `P3Ord.safeo_transfer`、`P3Ord.safeo_prefix`、`P3Ord.aseq_fifo`、`P3Ord.cut_fifo` | 观察安全性质沿顺序包含迁移；FIFO 交付实例 | `PClosed`（前缀版本） |
| `P3Ord.p3_ord_baseline` | 以上结论的汇总 | — |

## 46. Profile–执行–走私对应 PES-IV-A（PES121–PES130）

见 [`pes-v13.md`](pes-v13.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESCorr.crel_init`、`PESCorr.crel_left`、`PESCorr.crel_right` | 初始对应；缓冲组合的左步对应一次写出，右步对应一次交付加一次读取 | `WSim`、`RAcc`、`P2View`、`SysC` |
| `PESCorr.pes124` | 缓冲组合的每条有限运行有输入、提交相同的双端执行，SD 安全且有归属 | 同上 |
| `PESCorr.pes125_state`、`PESCorr.pes125` | `StateCorr (aseq P1 P2)`、`OrdCorr (aseq P1 P2)` | 同上 |
| `PESCorr.pes126_ord`、`PESCorr.pes126_obs` | 参考系统 `Q` 得到 `OrdCorr`、`ObsCorr` | 同上，以及 `OObsLe Q (aseq P1 P2)`（或 `VObsLe`） |
| `PESCorr.pes127_close` | 只有后端关闭的执行与初始状态有相同的顺序观察 | — |
| `PESCorrEntry.pes129`、`PESCorrEntry.pes129_vis`、`PESCorrEntry.pes129_state` | 实现系统的顺序观察满足 `Guar`、`Causal`，`JSys` 的顺序性质迁移；每条运行有对应的 SD 安全执行 | P3 异步精化、局部义务、`SysC`（顺序形式另需 `OrdDec`） |
| `PESCorrEntry.pes130_on` | 终态域 `D` 上包含于 `JSys`，并满足 `Guar`、`Causal` | `OObsLeOn I (aseq P1 P2) D`、局部义务、`SysC` |
| `PESCorrEntry.pes128_instance`、`PESCorrEntry.pes128_state` | 无界合成实例：对每个 `k`，`k` 个请求的观察存在并满足 PES 保证 | — |

## 47. Profile 3.0 P3-IV-A（P3-121–P3-130）

见 [`p3-v14.md`](p3-v14.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3PC.star_runto`、`P3PC.runto_star_l`、`P3PC.hreach_star`、`P3PC.lsp_reach` | 迁移系统与适配后 P3 对象的执行、可达状态对应 | — |
| `P3PC.lsp_internal`、`P3PC.oev_evio`、`P3PC.oobs_fintrace`、`P3PC.oobson_fintrace` | 内部步是空事件步；顺序观察恰是 PC 有限轨迹的映射 | — |
| `P3PC.oobsleon_mono`、`P3PC.oobsleon_trans`、`P3PC.oobsleon_all`、`P3PC.oobsleon_true` | 环境域上的顺序包含：缩小域、与 P3 精化复合、在可达状态上消去域 | — |
| `P3PC.conforms_oobs`、`P3PC.oobs_conforms`、`P3PC.conforms_iff_oobs` | `ConformsOn` 推出环境域上的顺序包含，单射分类时等价 | 终态域 |
| `P3PC.oobson_prefix` | 环境域上的执行前缀仍在域内 | `EnvBack` |
| `P3PC.evidence_oobs`、`P3PC.evidence_vobs`、`P3PC.evidence_safe` | PC 证据推出实现对 profile 的顺序包含、可见投影与安全性质迁移 | `Evidence`、模型符合性、环境推出模型域 |
| `P3PC.q_evidence`、`P3PC.q_inst` | 带内部步的合成实例；非空顺序观察；先进先出交付迁移 | — |
| `P3PCNgx.ngx_impl_p3`、`P3PCNgx.ngx_impl_p3_iff`、`P3PCNgx.ngx_contract_p3`、`P3PCNgx.ngx_impl_vobs`、`P3PCNgx.ngx_impl_safe` | nginx 实现对前端 profile 的 P3 读法 | `Evidence` 对 `CNStep`、环境保持 `AllFwdableN` |
| `P3PC.p3_pc_baseline` | 以上结论的汇总 | — |

## 48. Profile–执行–走私对应 PES-F12、PES-IV-B（PES131–PES140）

见 [`pes-v14.md`](pes-v14.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESChain.cstep_fwd`、`PESChain.cstep_got`、`PESChain.crun_counts` | 链的 PES 投影：输入是转发，第二跳写出是其 `fwdf` 像；输出是后端新增提交的视图；转发不是提交 | — |
| `PESChain.chain_aseq` | 链在接受域 `DKA` 上顺序观察包含于 `aseq P1c P2c` | 后端 `faithful_tr`、`accept_stable`、`ViewAgree` |
| `PESChain.pes138` | 链在 `DKA` 上包含于 `JSys Wc B`，每条观察满足 `GuarE`、`CausalE` | 同上，以及 `RAcc`、`SysC` |
| `PESChain.pes140_trace`、`PESChain.pes140_impl` | 链轨迹、以及对链满足 PC 符合性的实现轨迹的 PES 投影满足 `GuarE`、`CausalE` | 同上，以及被转发请求满足 `KA`；实现层另需 `ConformsOn` |
| `PESChainInst.pes139_rfc` | RFC 后端与严格参考读取器上的链满足 PES138 的结论 | 接受条件 `KA_s`（域） |
| `PESChainInst.pes139` | `ChainRun` 的两请求运行：两个输入、两个输出，满足 `GuarE`、`CausalE` | — |

## 49. Profile 3.0 P3-IV-B（P3-F09、P3-131–P3-140）

见 [`p3-v15.md`](p3-v15.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3NgxChain.ngx_conn_p3`、`P3NgxChain.ngx_conn_p3_b`、`P3NgxChain.ngx_conn_p3_iff`、`P3NgxChain.ngx_conn_safe` | `IStep` 在 `Env` 上顺序包含于前端 profile，两条路径，与 PC 符合性等价，安全性质迁移 | `LocalContracts`、`hostv <> []`、`part` 拼接 |
| `P3NgxChain.ngx_conn_p3_witness` | 非空顺序观察：两次写入，两次交付，两次转发 | 函数模型合同 |
| `P3Chain.jio_inj`、`P3Chain.jclass_in`、`P3Chain.fwd_not_commit`、`P3Chain.commit_only_read2`、`P3Chain.in_only`、`P3Chain.fwd_only` | 联合事件分类；转发不改变后端已提交列表 | — |
| `P3Chain.front_sim`、`P3Chain.front_conforms`、`P3Chain.jprof_front` | 联合 profile 隐去后端是 nginx 组件 profile | — |
| `P3Chain.conforms_on_obind`、`P3Chain.oobsleon_proj`、`P3Chain.sys_front` | 逐事件投影保持顺序包含与域 | 源分类单射 |
| `P3Chain.evid_sys_oobs`、`P3Chain.agree_iff`、`P3Chain.parchain_jprof`、`P3Chain.jprof_parchain` | 组件证据、组合合同与观察一致推出系统级顺序包含；观察一致不可去掉 | 两份 `Evidence`、环境推出模型域 |
| `P3NgxChain.ngx_any_backend_p3`、`P3NgxChain.conn_backend_p3`、`P3NgxChain.conn_backend_conforms`、`P3NgxChain.conn_backend_front`、`P3NgxChain.conn_hap_p3` | nginx 与后端组合对联合 profile 的顺序包含 | 后端的模拟或 `Evidence` |
| `P3Chain.chain_entry`、`P3Chain.jprof_witness` | PES 链级入口；联合 profile 的非空顺序观察（含输入、转发、提交） | — |
| `P3NgxChain.n16_close` | 资源上限关闭与普通关闭标签相同 | — |
| `P3Chain.p3_chain_baseline` | 以上通用结论的汇总 | — |

## 50. 元理论 MT-I（MT01–MT10）

见 [`mt-v1.md`](mt-v1.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTCentral.central_decompose` | 终极命题等于存在一对候选满足三个性质与表示约束 | — |
| `MTCentral.central_system` | 每个合法实现组合的标准安全性等于某个合法 Profile 组合的 SD 安全性 | Expressive、Adequate |
| `MTCentral.impl_decision` | 判定过程经有效转换与组合编码判定实现组合的安全性 | 函数图是上下文精确关系；Adequate；Decidable；编码正确 |
| `MTCentral.central_nontrivial` | 判定过程在有效代码上两种答案都给出 | 标准非平凡；Admissible；Expressive；Adequate；Decidable |
| `MTCentral.id_expressive_adequate` | 研究域自身作 Profile 空间、oracle 作 SD，满足 Expressive 与 Adequate | 任意研究域 |
| `MTContext.secrel_substitution` | 安全关系下实现组合与 Profile 组合安全、违反都等价 | `SecRel`、合法组合 |
| `MTContext.over_not_under`、`MTContext.under_not_over` | 单向包含不给出另一方向，也不给出等价 | — |
| `MTContext.mono_not_ctx` | 单体等价不是上下文封闭的 | — |
| `MTExpressiveness.over_not_expressive` | 过近似不推出精确可表达 | — |
| `MTExpressiveness.expressive_functional_classical` | 精确可表达推出函数可表达 | 排中律、函数选择作为前提 |
| `MTAdequacy.adequate_traces` | 充分性等于每个合法组合每条轨迹上标准与 SD 判决等价 | — |
| `MTAdequacy.contra_dne` | 由违反方向推回安全方向对全部命题成立，恰好等价于双重否定消去 | — |
| `MTDecision.bounded_cutoff` | 有界判定加可计算截断界给出判定过程 | 截断界正确 |
| `MTDecision.count_not_finite` | 有限组合可以有无穷多条轨迹（单状态循环：无穷的是轨迹集合，不是状态空间） | — |
| `MTNonVacuity.nontrivial_excludes` | 标准非平凡排除 NV1–NV5 | — |
| `MTNonVacuity.nv6_blocked` | 带判决位的表示若有效性可判定，原问题已可判定 | — |
| `MTNonVacuity.nv7_central` | 任何研究域的空限制满足终极命题 | — |
| `MTToy.toy_central` | 合成实例（研究域无限）满足终极命题 | 合成模型（E1） |
| `MTBridge.sd_v10_dtoken_adequate` | SD v1.0 相对 `DToken` 充分 | 观察携带 SD 载体 |
| `MTBridge.sd_v10_dauth_adequate` | SD v1.0 相对 `DAuth` 充分 | 可达跳上 `PairCover` |
| `MTBridge.p3_obsle_over` | P3 的 `ObsLe` 是一元 Over 层 | — |

## 51. Profile 3.0 P3-IV-B-FINAL（P3-F10、P3-141–P3-145）

见 [`p3-v16.md`](p3-v16.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3NgxRfc.bref_evidence` | 参考后端 `BStep mr2` 对自身的 `Evidence` | —（模型自反事实） |
| `P3NgxRfc.ngx_rfc_conforms`、`P3NgxRfc.ngx_rfc_p3` | `IStep` ‖ RFC 参考后端在 nginx 的 `Env` 上符合联合 profile；P3 读法 | `LocalContracts`、`hostv <> []`、`part` 拼接 |
| `P3NgxRfc.pexec_sound`、`P3NgxRfc.prun_sound` | 组合执行器的每一步都是组合的步 | — |
| `P3NgxRfc.joint_witness`、`P3NgxRfc.joint_witness_chain` | 同一组合的一条联合执行：终态在 `Env` 内，两次转发、两次后端提交，观察是联合 profile 的轨迹 | 函数模型合同 |

## 52. 元理论 MT-II-A（MT-F01–MT-F04、MT11–MT20）

见 [`mt-v2.md`](mt-v2.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTSemanticStrength.cq_iff_logical` | 语义终极命题等价于每个合法实现组合安全或不安全 | — |
| `MTSemanticStrength.lem_central` | 排中律推出一切研究域满足语义终极命题 | 排中律作为前提 |
| `MTSemanticStrength.central_all_iff_lem` | 一切研究域满足语义终极命题，恰好等价于排中律 | — |
| `MTEffective.effective_semantic` | 有效终极命题推出语义终极命题 | — |
| `MTEffective.effective_raw_decider` | 有效实例给出原始输入上的 Σ 类型布尔判定器 | — |
| `MTEffective.unat_semantic_iff` | 谓词研究域上语义命题等价于逐点排中律 | — |
| `MTEffective.unat_effective_decider` | 谓词研究域上有效实例给出谓词的布尔判定器 | — |
| `MTExpressiveness.effective_functional` | 有效可表达推出函数可表达 | — |
| `MTEquivalence.ice_lift` | 单槽上下文等价提升到多槽同时替换 | 合法组合 |
| `MTEquivalence.saturate_secrel` | 安全关系按两侧上下文等价饱和后仍是安全关系 | `SecRel` |
| `MTCharacterization.class_separation` | 全的安全关系把不同实现类送到不同 Profile 类 | `Total`、`SecRel` |
| `MTCharacterization.expressive_from_reps` | 每个实现类一个代表上的安全关系给出可表达性 | 代表集合 |
| `MTCharacterization.pointwise_not_global` | 逐点安全等价推不出可表达 | — |
| `MTCharacterization.directed_expressive` | 安全关系族有向时逐点推出可表达 | 有向 |
| `MTCharacterization.secrel_compose` | 安全关系与 Profile 间安全关系复合仍是安全关系 | — |
| `MTMinimal.class_bound` | 可表达时两两不等价的实现族不长于 Profile 类的代表表 | 有限代表表 |
| `MTMinimal.count_not_sufficient` | 类数界不推出可表达 | — |
| `MTMinimal.coarsen_secrel` | 粗化观测保持安全关系 | — |
| `MTRepresentation.refinement_tradeoff` | 同一 Profile 空间，粗观测可表达，细观测对任何观测映射都不可表达 | 合成模型（E1） |
| `MTRepresentation.representation` | 可表达 ⇔ 某个安全关系在每类代表上有像 | 代表集合与每个类相交 |

## 53. 元理论 MT-II-B（MT-F05–MT-F07、MT21–MT30）

见 [`mt-v3.md`](mt-v3.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTEffective.effective_iff_raw` | 有效终极命题等价于原始输入上的有效可判定性 | — |
| `MTEffective.for_id_iff_raw` | 退化候选上的固定有效命题等价于原始可判定性 | — |
| `MTEffective.for_cq_for` | 固定候选的有效命题推出语义层的固定候选命题 | — |
| `MTCharacterization.quot_corr` | 全的、满射的安全关系使相关对两侧等价一致 | `Total`、`SecRel`、`Onto` |
| `MTCharacterization.eqpres_needs_onto` | 缺少满射时等价保持失败 | — |
| `MTHttp.simto_over` | 模拟关系在单独与前端两种上下文中都是 `CompOver` | — |
| `MTHttp.h1s_overapprox` | 可模拟子域上 Profile v3 后端空间过近似 | — |
| `MTHttp.h1_not_total` | 存在没有任何后端 profile 能模拟的组件（只关于 `SimTo`；不可表达性见第 59 节） | — |
| `MTHttp.stutter_ice` | 加入静默自循环的组件与原组件上下文等价 | 定义域 |
| `MTHttp.exact_alone` | 单独上下文中精确等价就是有限轨迹集合相等 | 模拟、反向包含 |
| `MTHttpHap.hap_over` | HAProxy 分阶段模型的观察在两种上下文中都是后端 profile 的观察 | PC 局部合同 H8a–H8g（模型层） |
| `MTHttpHap.hap_p3` | 同一包含的 Profile v3 有序观察读法 | 同上 |

## 54. Profile 3.0 P3-IV-C（P3-146–P3-155）

见 [`p3-v17.md`](p3-v17.md)。本轮是冻结前审计，没有新模型。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3PreFreeze.p3_stages` | 二十一个阶段基线命题同时成立 | — |
| `P3PreFreeze.p3_matrix` | 关系矩阵的十二项：`StepSim ⇒ SObsLe ⇒ OObsLe ⇒ VObsLe` 与各步反向的反例，`SObsLeBy eq ⇔ SObsLe`，`KStep ⇒ KTrace`，`KTrace ⇒ KBy R`，`KBy ⇏ KTrace`，`PObsLe ⇒ ObsLe` 与反向反例 | 顺序与可见观察限选项类型；`KBy R` 要求 `R` 自反 |
| `P3PreFreeze.p3_prefreeze` | 统一入口：上面两项的合取 | — |

## 55. Profile–执行–走私对应 PES-F13、PES-IV-B-FINAL（PES141–PES145）

见 [`pes-v15.md`](pes-v15.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESChainInst.ka_b_iff`、`PESChainInst.ka_model` | `KA_s` 可判定；与链模型后端 `spec_full_mr strict` 单独读取转发时整个接受且不关闭等价 | — |
| `PESNgxChain.conn_rfc_conforms` | nginx 实现模型与有证据的后端组合对链（RFC 后端）满足 PC 符合性 | nginx 局部合同、配置、后端 `Evidence` |
| `PESNgxChain.pes143`、`PESNgxChain.pes143_any` | 组合的每条域内运行，被转发请求满足 `KA_s` 时，PES 观察满足 `GuarE`、`CausalE` | 同上；任意后端形式另需读取器合同、`ViewAgree`、`RAcc`、`SysC` |
| `PESNgxRfc.pes144` | P3 联合执行见证：nginx 环境内，两次转发、两次提交，`KA_s` 成立，`GuarE`、`CausalE` 成立 | — |

## 56. Profile–执行–走私对应 PES-IV-C（PES146–PES155）

见 [`pes-v16.md`](pes-v16.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESRel.rel_sd_attr` | 同一条双端执行上，`SDSafeSt` 推出 `Attr` | `JExec` |
| `PESRel.rel_attr_guar`、`PESRel.rel_sd_guar` | 双端执行上的 `Attr`（从而 `SDSafeSt`）推出其顺序观察上的 `GuarE` | `JExec` |
| `PESRel.rel_guar_not_causal`、`PESRel.rel_causal_not_guar` | `GuarE`、`CausalE` 互不蕴含（反例） | — |
| `PESRel.rel_attr_not_guar`、`PESRel.rel_attr_not_causal`、`PESRel.rel_causal_not_attr` | `AttrE` 不推出 `GuarE`、`CausalE`，`CausalE` 不推出 `AttrE`（反例） | — |
| `PESPreFreeze`（今 `PESFinal`）的 84 个别名 | PES01–PES155 的候选主陈述，统一入口 | — |

## 57. Profile–执行–走私对应 PES-FINAL（PES-F14、PES156–PES160）

见 [`pes-final.md`](pes-final.md)。本阶段没有新定理：冻结 `PESFinal` 的 84 条主陈述（PES01–PES155），清单为 [`pes-v1-frozen.txt`](pes-v1-frozen.txt)。

| 入口 | 内容 | 条件 |
| --- | --- | --- |
| `PESFinal` 的 84 个别名 | PES 1.0 冻结的主陈述，每个闭合 | 各自原定理的前提 |

## 58. Profile 3.0 P3-FINAL（P3-F11、P3-156–P3-160）

见 [`p3-final.md`](p3-final.md)。Profile 3.0 — FROZEN；冻结清单 `docs/p3-v3-frozen.txt`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `P3Final.p3_compat` | 与 Profile v1、v2 的兼容性：`P3Conservative ∧ P3RefineEmbed` | 各项的前提照原文（`Progress`；`WellFormedPlus`、`Compatible`、`ExtContract`） |
| `P3Final.p3_final` | 冻结入口：兼容性与 `P3PreFreeze`（全部阶段基线、关系矩阵十二项） | — |

## 59. 元理论 MT-II-C（MT-F08–MT-F10、MT31–MT40）

见 [`mt-v4.md`](mt-v4.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTExpressiveness.witness_not_expressive` | 有观察见证的研究域不过近似、不可表达 | 一元上下文见证 |
| `MTHttp.h1_not_expressive` | 完整 H1 不可表达 | 研究域比现实 HTTP 后端宽 |
| `MTHttp.silent_move_visible` | 改变状态的静默步可以改变观察，破坏上下文等价 | — |
| `MTHttp.dom_not_init` | 定义域中有无初始状态、无轨迹、被每个 profile 模拟的组件 | — |
| `MTHttpEff.h1_no_rawrep` | 完整 H1 没有有效原始表示 | 任意标准 |
| `MTHttpEff.h1_no_class_code` | 没有 `list nat` 编码触到每个上下文等价类 | 任意标准 |
| `MTHttpEff.h1e_rawrep` | 有效子研究域有原始表示，并经恒等嵌入保持观察 | 代码索引的读取器族与前端族 |
| `MTPortTrace.par_fintrace` | `Par` 的观察轨迹 = 端口条件 ∧ 左轨迹 ∧ 右端口轨迹 | 同步读端口标签，左组件全部可见 |
| `MTPortTrace.par_trace_eq` | 右组件端口轨迹相等推出组合观察相等 | 同上 |
| `MTPortTrace.raw_sync_breaks` | 同步读内部事件时组合性失败 | — |
| `MTHttpCompose.ice_iff_traceeq` | H1 中上下文等价恰好是端口轨迹相等 | 定义域 |
| `MTHttpCompose.rev_ctx` | 反向端口轨迹包含推出每个上下文中的反向包含 | — |
| `MTHttpCompose.seceq_iff_traceeqp` | 组件与 profile 安全等价恰好是端口轨迹相等 | 定义域 |
| `MTHttpCompose.h1x_expressive` | 可表示子域上 Profile v3 后端空间精确可表达 | — |
| `MTHttpCompose.exacton_front` | 环境相对精确性在前端保证环境时提升到前端上下文 | 前端保证 |
| `MTHttpCompose.exacton_not_wider` | 受限环境上的精确性不推广到全部轨迹 | — |
| `MTHttpBuf.buf_ctx` | 缓冲式后端与 `BStep mr` 在一切 H1 上下文中观察相等 | 任意读取器 |
| `MTHttpBuf.buf_hap_exec` | 用 HAProxy 解析器时缓冲式后端有提交请求的执行 | — |

## 60. 元理论 MT-II 收尾与 MT-III-A（MT-F11、MT-F12、MT41–MT50）

见 [`mt-v5.md`](mt-v5.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTHttpCompose.h1w_expressive_iff` | 限制实现成员资格后精确可表达 ⇔ 限制内的定义域组件都可表示 | 固定上下文与候选语义 |
| `MTHttpCompose.h1x_maximal` | H1X 可表达且最大 | 同上 |
| `MTHttpEff.indexed_not_raw` | 可索引不推出原始表示 | — |
| `MTHttpEff.h1e_expressive` | 有效子研究域上族内读取器空间精确可表达 | — |
| `MTSufficiency.obs_sufficient_iff` | 观察充分 ⇔ 可达执行上同观察同判决 | — |
| `MTSufficiency.witness_unique` | 观察层见证在可达观察上唯一 | — |
| `MTSufficiency.refine_sufficient` | 观察精化保持充分性 | 可达执行上区分不少 |
| `MTSufficiency.sd_correct_iff` | SD 正确 ⇔ 存在满足 SD 匹配的观察层见证 | — |
| `MTSufficiency.stage1_blocks` | 观察不充分时任何 SD 都不正确 | — |
| `MTSufficiency.stage2_blocks` | SD 映射合并标准区分的执行时任何 SD 谓词都不正确 | — |
| `MTHttpCrit.hobs_img` | H1 执行层的可达运行投影恰好是 H1 单独观察 | — |
| `MTHttpCrit.buf_commit_sufficient` | 后端提交完整性在缓冲式后端的端口观察上充分 | 任意读取器、任意 `Rq` |
| `MTHttpCrit.hidden_insufficient` | 读内部状态的标准一般不充分 | — |
| `MTHttpCrit.buf_sd_reduces` | 相对 `CommitOK` 的 SD 正确性化为观察上的 `SDMatches` | — |

## 61. 元理论 MT-III-B（MT-F13–MT-F15、MT51–MT60）

见 [`mt-v6.md`](mt-v6.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTBaseline.baseline_chain` | 语义完整性 ⇒ 视图对应 ⇒ 计数完整性；HAProxy 关系 ⇒ 视图对应 | — |
| `MTBaseline.view_not_sem` | 视图对应不推出语义完整性 | 可达运行 |
| `MTBaseline.faithful_no_bad` | 忠实稳定读取器的模型中没有违反其关系的运行 | `faithful_tr`、`accept_stable` |
| `MTBaseline.spec_good_commit` | RFC profile 读取器有满足语义完整性的提交运行 | profile `strict` |
| `MTBaseline.fixed_nontrivial` | 一个固定合成模型内两种判决都有 | 急切读取器 |
| `MTBaseline.sd_count` | `HopSI` 与 `Exclusive` 推出读方消息不多于写方消息 | 任意载体 |
| `MTBaseline.classification` | 五个性质的蕴含与反例；SDsafe 只推出计数 | 可达运行 |
| `MTBaseline.view_not_on_carrier` | 没有一个载体谓词对两个模型同时判定视图对应 | 两个模型的并集 |
| `MTBaseline.wf_transfer` | 良构性从运行迁移到载体 | 任意读取器 |
| `MTBaseline.h1_instance` | 执行、观察、载体在 RFC 读取器的运行上贯通 | profile `strict`，一个运行 |
| `MTSDCarrier.buf_exec` | 每个可达运行与一个 `CompTrace` 执行锁步对应，记录相同 | 任意读取器 |
| `MTSDCarrier.alphaX_h1hop` | 执行级载体等于 SD 的 `h1hop` | 任意读取器 |
| `MTSDCarrier.reader_hidden` | 同一观察对应 SDsafe 与违反 `HopSI` 的载体 | 两个读取器 |
| `MTSDCarrier.carrier_factor` | 载体是观察的函数 | 忠实、稳定、消息终点忠实 |
| `MTSDCarrier.contract_sdsafe` | 载体满足 `BridgeSafe` | 同上 |
| `MTSDCarrier.noclose_chain` | 读取器自身关系下的提交完整性、SDsafe 与载体分解同时成立 | 忠实、稳定、从不在接受时关闭 |
| `MTSDCarrier.alphaO_needs_contract` | 合同之外观察级映射判错 | 不忠实读取器 |

## 62. 元理论 MT-III-B2（MT-F16–MT-F18、MT61–MT70）

见 [`mt-v7.md`](mt-v7.md)。一般抽象层，不含 HTTP；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTPropExpr.suff_iff_incl` | 观察充分 ⇔ 观察等价包含于性质等价 | 研究域 `W` |
| `MTPropExpr.chain_incl` | 实现关系保持观察且观察充分，推出实现关系包含于性质等价 | 两个包含分别给出 |
| `MTPropExpr.strict_ia`、`MTPropExpr.strict_aq` | 两个包含都不可逆 | 有限模型 |
| `MTPropExpr.fail_ia`、`MTPropExpr.fail_aq` | 两个包含都可能不成立 | 有限模型 |
| `MTPropExpr.kernel_suff` | 同核的观察充分性相同 | 研究域 `W` |
| `MTPropExpr.family_iff_each` | 族充分 ⇔ 每个成员充分 | — |
| `MTPropExpr.uniform_iff_family` | 统一映射 ⇔ 族充分，不用选择原则 | — |
| `MTPropExpr.bool_uniform_lem` | 布尔统一映射对 `unit` 上一切单成员族成立推出排中律 | — |
| `MTPropExpr.conj_not_family` | 合取充分推不出族充分 | 有限模型 |
| `MTPropExpr.fam_iff_full` | 族充分 ⇔ 保持完整行为 | 区分完整行为、经由完整行为 |
| `MTPropExpr.all_kernels_iff` | 每个充分关系（任意二元关系）包含于完整行为等价 ⇔ 性质族区分完整行为 | — |
| `MTPropExpr.strict_iff_nsep` | 关系层严格粗化 ⇔ 不区分 | `ThroughBehaviour` |
| `MTPropExpr.finite_fun_coarser` | 不区分推出存在丢失行为的充分抽象函数 | 索引与研究域有限，成员可判定，行为可比较 |
| `MTPropExpr.nontrivial_coarser` | 非恒真性质上的严格粗化 | 有限模型 |
| `MTPropExpr.eff_bool`、`MTPropExpr.bool_unif` | 有效统一 ⇒ 布尔统一 ⇒ 统一充分 | — |
| `MTPropExpr.prop_weaker` | 不区分时，性质族由丢失完整行为的抽象表达 | 有限模型 |
| `MTPropExpr.property_not_carrier` | 性质充分推不出载体可恢复 | 有限模型 |
| `MTPropExpr.uniform_iff_union`、`MTPropExpr.per_model_not_uniform` | 模型族统一充分等于不交并上充分，严格强于逐个充分 | — |
| `MTBaseline.sem_hap_incomparable` | `Rq_sem` 与 `Rq_hap` 互不蕴含 | 具体请求 |
| `MTBaseline.count_not_sdsafe` | 计数完整性推不出 SDsafe | 缓冲式后端 |

## 63. 元理论 MT-III-C（MT71–MT80）

见 [`mt-v8.md`](mt-v8.md)。不修改 SD 或任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTSemAdequacy.adequate_pointwise` | MT07 的 `Adequate` 是可达观察上的逐点忠实 | — |
| `MTSemAdequacy.exhaustive_not_complete`、`MTSemAdequacy.complete_not_exhaustive` | 内部分类完备与语义完备互不蕴含 | 有限模型 |
| `MTSemAdequacy.sample_not_faithful` | 与有限样本一致推不出忠实（一般规则的反例） | 研究域中有一点不在样本中 |
| `MTSemAdequacy.compose_faithful` | 各阶段两个方向组合成整体忠实 | — |
| `MTSemAdequacy.one_way_stage` | 一个阶段只可靠时整体可以只可靠 | 有限模型 |
| `MTSemAdequacy.faithful_suff` | 忠实推出观察充分 | — |
| `MTSemAdequacy.faithful_unique`、`MTSemAdequacy.faithful_excl` | 同时忠实推出两个标准等价；区分点排除同时忠实 | — |
| `MTSemAdequacy.between` | 忠实谓词对更强标准完备、对更弱标准可靠 | — |
| `MTSemAdequacy.faithful_sub`、`MTSemAdequacy.sub_not_sup` | 忠实对子域保持，反之不然 | — |
| `MTSemAdequacy.vacuous_equiv` | 子域上恒真的两个标准在那里等价 | 有限模型 |
| `MTSDAssess.sd_internal` | `BoundaryViolation` 恰好是三种文献读法的并 | 写方锚定；排中律作前提 |
| `MTSDAssess.sd_dtoken_faithful`、`MTSDAssess.sd_dauth_faithful` | SD 相对 `DToken`、`DAuth` 忠实 | — / `PairCover` |
| `MTSDAssess.dtoken_dauth_agree` | `DToken` 与 `DAuth` 等价 | `PairCover` |
| `MTSDAssess.sd_count_sound`、`MTSDAssess.sd_count_not_complete` | SD 对计数完整性可靠、不完备 | 缓冲式后端 |
| `MTSDAssess.sd_sem_neither` | SD 对语义完整性既不可靠也不完备 | 缓冲式后端 |
| `MTSDAssess.no_count_view_faithful` | 没有载体谓词同时忠实于计数完整性与视图对应 | 缓冲式后端，急切读取器 |

## 64. 元理论 MT-III-D（MT-F23–MT-F26、MT81–MT90）

见 [`mt-v9.md`](mt-v9.md)。一般抽象层；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTSemAdequacy.sample_cover_faithful` | 样本覆盖研究域时，样本一致即忠实 | 全覆盖 |
| `MTSemAdequacy.strictly_stronger`、`MTSemAdequacy.strictly_weaker` | 对严格更强的标准完备且不可靠，对严格更弱的可靠且不完备 | 忠实；研究域中的严格性见证 |
| `MTPropExpr.bool_eff_iff` | `BoolUniform` ⇔ `EffectiveUniform` | 两个编码有左逆 |
| `MTSystem.safe_form` | 安全型系统性质的刻画 | — |
| `MTSystem.syseq_iff_closure` | 性质族系统等价的轨迹层充要条件 | — |
| `MTSystem.all_props_iff_traces` | 全部性质上的系统等价 ⇔ 轨迹相等 | — |
| `MTSystem.syseq_not_traces` | 性质族系统等价推不出轨迹相等 | 有限模型 |
| `MTSystem.obs_syssuff`、`MTSystem.syssuff_obs` | 逐执行充分与系统级充分 | 系统类在 `W` 内 / 含单执行系统 |
| `MTSystem.syssuff_not_obs` | 系统级充分推不出逐执行充分 | 有限模型 |
| `MTSystem.transfer_all_iff`、`MTSystem.exact_all_iff` | 全部性质单向迁移 ⇔ 像包含；双向 ⇔ 像相等 | — |
| `MTSystem.uniform_sys_iff` | 跨模型统一 ⇔ 像相同的系统判决相同 | — |
| `MTSystem.per_not_uniform` | 逐模型推不出统一 | 有限模型 |
| `MTSystem.syseq_ctx`、`MTSystem.syseq_not_ctx` | 性质族等价的上下文封闭条件与反例 | 最弱前置条件封闭 |
| `MTSystem.repr_safe` | 抽象像覆盖加观察充分推出系统安全 | — |

## 65. 元理论 MT-IV-A（MT-F27–MT-F29、MT91–MT100）

见 [`mt-v10.md`](mt-v10.md)。一般抽象层；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTSystem.separates_iff_closed` | 性质族区分一切系统 ⇔ 每个系统对闭包封闭 | — |
| `MTSystem.proper_family_separates` | 真子族仍区分系统 | — |
| `MTSystem.reverse_without_exact` | 给定性质的反向迁移不需要精确对应 | 有限模型 |
| `MTEffPres.sum_bool`、`MTEffPres.bool_sum` | 和类型与布尔过程互换 | — |
| `MTEffPres.log_pointwise` | 逻辑判定 ⇔ 每点一个布尔值 | — |
| `MTEffPres.log_uniform_uc` | 逻辑判定给出统一函数 | 唯一选择 |
| `MTEffPres.post_dec_data` | 两个半判定加逻辑判定给出布尔过程数据 | — |
| `MTEffPres.enc_decides`、`MTEffPres.code_log` | 代码层判定的力量 | 编码器 / 无 |
| `MTEffPres.cover_encoder`、`MTEffPres.search_translation` | 覆盖给出编码器与翻译 | 研究对象有可判定相等 |
| `MTEffPres.transport_code` | 判定沿翻译迁移 | 翻译数据 |
| `MTEffPres.uniform_all_lem`、`MTEffPres.uniform_halt_lpo` | 过强的统一要求推出经典原则 | — |
| `MTEffPres.instance_not_decider` | 一个实例答对不是判定器 | 有限模型 |

## 66. 元理论 MT-IV-B（MT-F30–MT-F33、MT101–MT110）

见 [`mt-v11.md`](mt-v11.md)。一般抽象层与合成实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTEffPres.div3_runs` | 透明的 Post 构造可内核求值 | 闭合实例 |
| `MTEffPres.halts_logdec_lpo` | 一切半判定性质逻辑可判定 ⇔ 有限全知原则 | — |
| `MTEffPres.transport_prop` | 保持性质的对应足以迁移判定 | 翻译数据 |
| `MTFinite.fin_states_not_fin_traces`、`MTFinite.fin_alpha_not_fin_states`、`MTFinite.each_finite_not_bounded` | 有限性之间的分离 | 有限模型 |
| `MTFinite.bounded_listed`、`MTFinite.listed_bounded` | 有界长度与有限执行 | 字母有限 / — |
| `MTFinite.enum_bounded`、`MTFinite.enum_cutoff` | 枚举与可判定判决给出有界判定与截断界 | `Enum`、`VerdictDec` |
| `MTFinite.data_bound` | 逐点上界给出上界函数 | 上界条件可判定 |
| `MTFinite.uniform_bound_lpo`、`MTFinite.image_listing_lpo` | 过强的上界或像列表要求推出有限全知原则 | — |
| `MTFinite.verdict_abstraction` | 可判定性质有两值充分抽象 | 布尔过程 |
| `MTFinite.parity_sufficient` | 无限执行、有限充分抽象 | 有限模型 |
| `MTFinite.reach_dec` | 有限状态可达不变量的布尔过程 | 后继函数、状态相等、状态列表 |
| `MTFinite.history_not_state` | 历史性质不是末状态函数 | 有限模型 |

## 67. 元理论 MT-IV-C（MT-F34–MT-F37、MT111–MT120）

见 [`mt-v12.md`](mt-v12.md)。一般抽象层与合成实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTFinite.obs_rep_safety` | 观察上的布尔表示加像的精确列表判定全局性质 | 两项数据 |
| `MTFinite.obs_listing_not_decision` | 由充分性与精确像列表对任意性质统一得到判定数据，至少承担排中律 | 逻辑强度下界 |
| `MTFinite.listed_exact` | 有限覆盖加成员可判定给出精确列表 | `BoolDec` |
| `MTComput.computable_data` | 模型可计算推出有判定数据 | — |
| `MTComput.mod_not_computable` | 有判定数据不推出模型可计算 | 整除模型 |
| `MTComput.preserve` | 可计算归约保持可计算性 | 模型对复合封闭 |
| `MTComput.reduction_not_enough` | 数学归约不够 | 整除模型 |
| `MTComput.diagonal` | 对角谓词无程序 | 程序可枚举 |
| `MTComput.lem_not_computable` | 逻辑可判定不推出可计算 | LEM 作前提 |
| `MTComput.principle_relations` | LEM、DNE、LPO、WLPO、MP 之间已证关系 | — |

## 68. 元理论 MT-IV-D（MT-F38–MT-F41、MT121–MT130）

见 [`mt-v13.md`](mt-v13.md)。一般抽象层与合成模型；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTComput.decides_data` | 给定程序返回判定数据 | 正确性证明 |
| `MTComput.reduction_must_compute`、`MTComput.composition_must_hold` | 保持定理的两个前提各自不可省 | 参考模型 |
| `MTRelDec.ker_iff_factor` | 两种充分性表述等价 | — |
| `MTRelDec.abs_from_rep` | 代表元函数给出抽象判定器 | 充分性、判定数据 |
| `MTRelDec.image_dec` | 像上判定器由搜索取得 | `nat` 域、域可判定 |
| `MTRelDec.no_total_abstract` | 充分且性质可判定，仍无可计算的全局抽象判定器 | 模型可枚举、取反封闭 |
| `MTRelDec.each_not_uniform` | 逐个可计算而无统一程序 | LEM 作前提 |
| `MTRelDec.on_transfer` | 合法域上的可计算性传递 | `PreComposes`、可计算归约 |
| `MTRelDec.legal_domain_matters` | 合法域改变可计算性结论 | 参考模型 |

## 69. 元理论 MT-IV-FINAL（MT-F42–MT-F45、MT131–MT140）

见 [`mt-v14.md`](mt-v14.md)。一般抽象层与合成实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTRelDec.modn_domain_total`、`MTRelDec.modn_image_total` | 反例实例的研究域与抽象像都是全域 | 参考模型 |
| `MTRelDec.no_computable_rep` | 有可计算抽象判定器而无可计算代表元 | 参考模型 |
| `MTRelDec.semantic_refinement_not_enough` | 复合封闭下仅语义细化不够 | 参考模型 |
| `MTRelDec.finite_uniform_data` | 有限判定器集合合成统一判定数据 | 索引可比较 |
| `MTSynth.object_dec` | 因子分解加抽象判定数据给出逐对象判定 | 数据 |
| `MTSynth.system_dec` | 加统一精确列表给出系统级判定 | 数据 |
| `MTSynth.totalon_not_total`、`MTSynth.decideson_not_totalon` | 三种停机规约严格不同 | 参考模型 |
| `MTSynth.single_instance_computable` | 单一实例由常值程序判定 | 逻辑二选一 |
| `MTSynth.equivalent_representations` | 双向可计算归约保持可计算性 | `PreComposes` |

## 70. 元理论 MT-V-A（MT-F46–MT-F48、MT141–MT150）

见 [`mt-v15.md`](mt-v15.md)。与候选无关的框架与极小实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTRelDec.refine_computable` | 抽象谓词沿可计算因子映射传递 | 模型复合封闭 |
| `MTJoint.separate_not_joint` | 各项分别有候选达到，联合没有 | 两个候选的类 |
| `MTJoint.trivial_joint` | 不限候选类时联合命题可由查表候选满足 | 判定数据、见证、事实一致 |
| `MTJoint.expressive_std_iff_some_sd` | 单一标准的表达能力即存在充分谓词 | — |
| `MTJoint.faithful_strong` | 充分性给出强解释 | 解释非空、事实忠实 |
| `MTJoint.linked_iff_transfer` | 全部抽象谓词可迁移等价于观察覆盖 | — |
| `MTJoint.impl_guarantee`、`MTJoint.impl_exact` | 实现保证与其反向 | 连接、充分、判定；精确覆盖 |

## 71. 元理论 MT-V-B1（MT-F49–MT-F53、MT151–MT160）

见 [`mt-v16.md`](mt-v16.md)。一般层与小实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTAdmit.wellposed_stronger`、`MTAdmit.joint_without_wellposed` | 良构性强于判定域非空 | — |
| `MTAdmit.decider_levels`、`MTAdmit.correct_not_computable` | 判定器的三种否定不同；模型内无程序 | 参考模型 |
| `MTAdmit.strong_strongE`、`MTAdmit.unknown_not_contrary` | 两层评价的等价与 `Unknown` | 可靠评价；解释均有确定结果 |
| `MTAdmit.preserving_exact_verdict`、`MTAdmit.preserving_not_exact` | 保持等价于判定完备，精确覆盖非必要 | 连接、充分、判定 |
| `MTAdmit.merged_loses_completeness` | 合并组合损失完备性 | 连接、充分 |
| `MTAdmit.strong_derived`、`MTAdmit.derived_blocks_lookup` | 派生读取下强解释与候选无关；事实允许相反结论时没有强解释 | 充分、`ReadDerived` |
| `MTAdmit.oracle_passes`、`MTAdmit.copy_joint` | 冻结读取不够；复制候选通过 | 答案是事实的函数；判定数据 |
| `MTAdmit.admmath_redundant`、`MTAdmit.admmath_nonempty`、`MTAdmit.admmath_not_adequate` | `AdmMath` 等价于 `ReadDerived`；非空；存在准入而不充分的候选 | — |
| `MTAdmit.diag_has_decider` | 对角实例存在正确的 Rocq 判定器 | — |
| `MTAdmit.modeldecider_invariant`、`MTAdmit.encdata_domcovers` | 正确的模型内程序对同一系统的不同代码给同一判决；编码数据给出域覆盖 | — |

## 72. 元理论 MT-V-B2（MT-F54–MT-F58、MT161–MT170）

见 [`mt-v17.md`](mt-v17.md)。一般层与小实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTEval.dep_linked_sd`、`MTEval.dep_expressive_sem`、`MTEval.dep_adequate_read`、`MTEval.dep_decides_dom_alpha`、`MTEval.dep_decides_dom_read`、`MTEval.dep_explanatory_alpha`、`MTEval.dep_explanatory_dec` | 目标不读的字段被替换后目标不变 | — |
| `MTEval.strong_failure_is_evidence` | 已证明的强解释失败 ⇒ 证据未定案 | `ReadDerived`、`Adequate` |
| `MTEval.settled_not_strong_fault` | 证据已定案而强解释失败 ⇒ 候选不充分 | `ReadDerived` |
| `MTEval.strong_shared` | 读取对应则案例强解释一致 | `ReadCorr` |
| `MTEval.settled_not_strong`、`MTEval.strong_not_settled`、`MTEval.settled_strong_unknown`、`MTEval.strongE_not_strong`、`MTEval.strongE_not_settled` | 强解释、证据定案与评价的六个蕴含方向都有反例 | 不加前提 |
| `MTEval.jointin_mono`、`MTEval.admission_changes_joint` | 候选类单调；缩小可使联合命题不成立 | — |
| `MTEval.joint_exists_iff`、`MTEval.joint_exists_of_joint`、`MTEval.diag_exists_not_model` | 三种判定器版本的关系 | 参考模型 |
## 73. 元理论 MT-V-C（MT-F59–MT-F62、MT171–MT180）

见 [`mt-v18.md`](mt-v18.md)。以综合为主，新增定理都是小实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTEval.joint_not_preserving` | 满足联合命题的候选可以把安全的实现判为不安全；推不出 `Preserving` 与精确覆盖 | `X2` 上的实例 |
| `MTEval.settled_not_strong` | 证据定案、候选充分，仍可以没有强解释 | 读取非派生的实例 |
| `MTEval.strongE_not_strong` | 不可靠的评价可以给出语义上不成立的强解释 | 评价不可靠的实例 |
| `MTEval.strongE_not_settled` | 评价可靠、候选充分且有强评价，证据仍可以未定案 | 读取非派生的实例 |
| `MTEval.dep_decides_dom_alpha`、`MTEval.dep_explanatory_alpha` | 判定与解释不读 `alpha` | 抽象类型不变 |
## 74. 元理论 MT-FINAL（MT-F63–MT-F66、MT181–MT190）

见 [`mt-final.md`](mt-final.md)；五组核心定理的完整索引在它的第 11 节。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTEval.joint_model_without_impl_code` | 上下文良构，任何代码都不能触到全部实现，候选仍满足 `JointModel`，且判定对每个实现双向正确 | 合成实例；参考模型 `modM` |

## 68. 理论解释能力评价 EVAL-I（EVAL01–EVAL10）

EVAL-I 没有新增定理。它在 `evidence/eval/prior-results.json` 中登记 62 条已有定理，每条都按源码陈述记下量词、前提、结论、是否固定实例，以及「它不说什么」。陈述散列由 `scripts/check-eval.py` 核对。登记不评分，也不表示定理能解释所关联的现象。例如：`Kettle.cl0_needs_a_deviation` 对所有 RFC profile 成立，但只在一段固定载荷上；`SDControls.ctl_p_clte` 是作者按公开类别写出的抽象配置上的计算，属于分类；`BodyDev.pair_ngx_xspec` 的前提恰好排除了 CL.0 所需的情形。见 [`eval-v1.md`](eval-v1.md) 第 5 节。

## 具体实现验证 IV-I（IV01–IV10）

见 [`iv-v1.md`](iv-v1.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IVHapPES.view_hap` | `R_hap` 保持 PES 视图（method、target、content） | — |
| `IVHapPES.hap_reader`、`IVHapPES.rfc_reader` | HAProxy 模型、RFC 后端都满足链对后端读取器的三项要求 | — |
| `IVHapPES.ka_fwd` | nginx 的每个合法转发都满足接受条件 `KA_s` | `ok_of`、`part` 拼回原文 |
| `IVHapPES.pesh_ok` | 链轨迹上被转发的请求都满足 `ok_of` 与 `KA_s` | `part` 拼回原文 |
| `IVHapPES.racc_hap` | HAProxy 自己的解析器在自身接受条件 `KA_h` 上满足 `RAcc` | — |
| `IVHapPES.hap_no_contract`、`IVHapPES.sysc_hap_false` | HAProxy 的解析器不满足任何界下的 `PContract`，以它为参考读取器时 `SysC` 恒为假 | — |
| `IVHapPES.ka_h_not_all` | 有合法转发被严格读取器接受而被 HAProxy 拒绝 | 见证 |
| `IVHapPES.chain_pes`、`IVHapPES.chain_trace_pes`、`IVHapPES.chain_impl_pes` | 链、链轨迹、符合链的实现满足 `GuarE`、`CausalE`，不需要 `KA`、`RAcc`、`SysC` 前提 | 后端读取器满足 `BackReader`、`part` 拼回原文 |
| `IVNgxHap.nh_pes_cond` | 双实现组合的 `pes140_impl` 实例，保留 `KA`、`RAcc`、`SysC` | nginx 局部合同、配置、`Env`、`IGave` |
| `IVNgxHap.nh_pes` | 同上，三个前提已消去；观察属于参考双端系统 | nginx 局部合同、配置、`Env`、`IGave` |
| `IVNgxHap.nh_pes_witness` | 两请求联合运行同时满足全部前提，观察有两个输入、两个输出 | 具体配置 |
| `IVNgxHap.nh_pes_excludes` | 没有转发的提交违反 `GuarE` 与 `CausalE` | — |

## 69. 理论解释能力评价 EVAL-II（EVAL11–EVAL20）

EVAL-II 没有新增或修改定理。`evidence/eval/round-2/audit.json` 按源码陈述复核 62 条已有定理，记下普遍性、每条前提的种类与依据、可满足性见证和定理侧结论泄漏。要点：全称与参数化定理（如 `Ambiguity.req_unique`、`BodyDev.pair_ngx_xspec`、`TwoHop.two_hop_no_hv`）说明的是「满足前提时不发生」；正面描述现象的固定实例（如 `BodyDev.cl0_backend_smuggles`、`ConnState.pause_desync`、`Browser.csd_smuggles`）把偏差写在陈述里；round-2 曾登记 `NgxNgx.ngx_ngx_uri_var_smuggles` 严格蕴含来源主张，round-2b 按主张级复核后撤回（[`eval-v2b.md`](eval-v2b.md)）；`RSer.no_response_splitting_through_proxy`、`NgxFwd.ngx_fwd_dev_1xx_split`、`H2Resp.head_response_no_content` 没有登记可满足性见证。见 [`eval-v2.md`](eval-v2.md) 第 3、7 节。

## 70. 理论解释能力评价 EVAL-III（EVAL21–EVAL30）

EVAL-III 没有新增或修改定理。`evidence/eval/round-3/embeddings.json` 登记表示中经过的 7 项：`P3Embed.of_parser_obs`、`P3Core.of_rel_obs`（读取器进入 P）；`P3Chain.JProf`、`P3Chain.jprof_parchain`（两跳请求链，前端固定为 nginx 读取器模型）；`P3Codec.ftb_dec`（降级链，后端只在读完整条转发时给出请求）；`P3Resp.WrP`、`P3Resp.RdP`（响应方向，写出与读取共用一个响应类型）。每项记下保持与不保持的观察。见 [`eval-v3.md`](eval-v3.md) 第 2 节。

## 71. 理论解释能力评价 EVAL-IV（EVAL31–EVAL40）

EVAL-IV 没有新增或修改定理。`evidence/eval/round-4/inventory.json` 是检索清单：`theories/` 中陈述含 `BoundaryViolation`、`HopSI`、`StructIntegrity`、`Exclusive`、`SDsafe`、`NoBV` 或 `MsgViolation` 的全部 245 条定理，由 `scripts/check-eval.py --sd-inventory` 生成并核对完整。判定用到的定理链：`SDControls.ctl_*`、`wfb_spec`、`classify_sound` 与 `SDConsolidate.h1_msg_boundary`、`h1_exclusive`、`bv_excl`（配置上的 `¬HopSI` 或安全）；对应关系的依据是 `DAExternal.core_readings`（边界）与 `MTBaseline.sd_count`（数目，单向）。见 [`eval-v4.md`](eval-v4.md) 第 2、8 节。

## 72. 理论解释能力评价 EVAL-V（EVAL41–EVAL50）

EVAL-V 没有新增或修改定理。条件推导沿用 round-2b 的 13 条推导定理（`BodyDev.cl0_backend_smuggles`、`ConnState.pause_desync`、`Browser.csd_smuggles` 等，另有 H2Stream 与 H2Trans 中的两个计算例子），逐条登记前提依据、结果泄漏、来源特化与可满足性。一般主张的形式对应引用 `SDConsolidate.bv_excl`、`DAExternal.dupread_only`、`MTBaseline.sd_count`、`DAExternal.overread_only`、`Stream.stream_comparable`、`SDAudit.BoundaryViolation`、`DAExternal.core_readings`、`Downgrade.TransAgree` 等已有项。见 [`eval-v5.md`](eval-v5.md) 第 5、9 节。

## 73. 理论解释能力评价 EVAL-VI（EVAL51–EVAL60）

EVAL-VI 没有新增或修改定理。跨轮次一致性审计重算了 round-2b 登记的 62 条定理的陈述散列，与当前源码相同。推导拆分逐条说明定理实际推出的部分：例如 `ExpectTiming.expect_timing_safe` 推出「不跳过内容时没有走私」，没有推出出口会关闭连接；`TwoHop.two_hop_no_hv` 推出合规重新序列化之后变体不到达出口，没有推出入口会改写。见 [`eval-final.md`](eval-final.md) 第 2、4 节。

## 具体实现验证 IV-II-A（IV11–IV20）

见 [`iv-v2.md`](iv-v2.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ClightDet.step2_det`、`ClightDet.quiet_first_call` | 无外部事件的 Clight 步骤是确定的；到达指定调用的一条路径决定所有执行 | — |
| `KaRun.handler_runs`、`KaRun.ka_run_model` | `ngx_http_handler` 从入口运行到 `ngx_http_core_run_phases`，此时 `r->keepalive` 等于 `handler_keepalive` | 内存满足 `ReqRep`（非内部请求） |
| `KaWit.ka_run_exact` | 范围内的每组字段都有真实执行，`KaRun` 恰好是模型函数的图 | 字段在 C 类型范围内 |
| `IVNgxClose.closek_contract` | 程序侧关闭结果等于 `t_close` | 程序关系的答案符合 `handler_keepalive` |
| `IVNgxClose.accepted_rep`、`IVNgxClose.closek_total` | `c_req` 接受的请求都满足状态表示，关系在其上有答案 | — |
| `IVNgxClose.final_close` | 最终关闭标志是局部决策与之后清零的析取 | 同上 |
| `IVNgxCloseConn.ngx_conn_evidence_k`、`IVNgxCloseConn.ngx_conn_profile_k`、`IVNgxClosePES.nh_pes_k` | 连接级证据、Profile 符合性与双实现 PES 结论，不再以关闭合同为前提 | 其余四个局部合同与原有环境前提 |
| `KeepLink.keepalive_close`、`KeepLink.close_contract` | 上面的程序关系取 Clight 执行 `KaRun ge`，在同一内核中得到关闭合同 | — |
| `SemKeep.prh_keeps` | `ngx_http_process_request_header` 的 VST 合同归还 `method`、`http_version`、`connection_type` | — |

## 75. 联合设计评审 JD-II-A（JD11–JD20）

见 [`jd-ii-a-v1.md`](jd-ii-a-v1.md)。不修改任何冻结定义；MT 的一般结果没有重证，只做实例化。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JDDomain.qcrossb_spec`、`JDDomain.qendb_spec` | 两个目标各有与定义等价的布尔判定 | — |
| `JDDomain.end_split`、`JDDomain.cross_not_end` | 消费终点在报文终点上时，Q-END 恰是 Q-CROSS 或最后一条读到中间；一般情况下 Q-CROSS 不蕴含 Q-END | `Legal`、`GapLast` |
| `JDDomain.declared_hidden` | 记录不区分「读到此处」与「读方认为报文在此结束」 | — |
| `JDCarrier.cross_sd` | SD 1.0 判安全当且仅当不违反 Q-CROSS | D1 的执行 |
| `JDCarrier.end_hop`、`JDCarrier.sd_verdict_not_end` | SD 1.0 的载体表达 Q-END，判定不决定它 | D1 的执行 |
| `JDCarrier.trace_insufficient`、`JDCarrier.reader_trace_sufficient` | 端口轨迹对两个目标都不充分；加上读方后充分 | 带缓冲后端 |
| `JDProfile.reader_insufficient`、`JDProfile.view_insufficient` | 读方单独的连接观察、不含剩余字节的观察都不充分 | 合成读方 |
| `JDProfile.split_sufficient`、`JDProfile.split_insufficient`、`JDProfile.split_decider` | 写方分段加读方连接观察：`Exact` 下充分并可判定，否则不充分 | `Exact` |
| `JDProfile.ordered_insufficient` | Profile v3 的有序观察对两个目标都不充分 | 任意事件分类 |
| `JDSystem.over_spurious`、`JDSystem.over_right_iff`、`JDSystem.can_lpo` | 过度近似只保证「没有抽象违反则没有违反」；枚举单元上的判定蕴含 LPO | — |

## 76. 联合设计评审 JD-II-B（JD21–JD30）

见 [`jd-ii-b-v1.md`](jd-ii-b-v1.md)。不修改任何冻结定义；MT 的一般结果没有重证。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JDLift.propeq_iff`、`JDLift.beheq_propeq` | 存在性答案一致恰是两项单向保证；行为等价推出它 | 执行级充分 |
| `JDLift.levels_strict` | 行为等价、性质等价与两项单向保证互不可逆 | D1 上的实例 |
| `JDLift.weakest`、`JDLift.pointwise_not_needed` | 过度近似时，系统级正确等价于抽象违反都真实；逐点条件不必要 | 过度近似 |
| `JDLift.two_sided` | 上下界：下界有违反则真实有，上界无违反则真实无，一致时精确 | 下界 ⊆ 像 ⊆ 上界 |
| `JDLift.explicit_dec`、`JDLift.listed_decides` | 显式列表给出算法；只证明列表存在时只得到命题层的答案 | 目标可判定 |
| `JDLift.finite_not_decidable`、`JDLift.listed_iff_lem` | 在列表存在性只有双重否定的系统上统一判定任一目标，蕴含排中律 | Q-CROSS 或 Q-END |
| `JDLift.covered_dec`、`JDLift.can_search` | 覆盖列表上可判定；枚举上肯定答案可搜索 | 成员与目标可判定 |
| `JDProfile.exact_excludes`、`JDProfile.exact_sd_cross`、`JDProfile.exact_sd_not_end` | `Exact` 排除合法执行；其子域上 SD 对 Q-CROSS 端到端正确，对 Q-END 不正确 | Profile v3 连接观察 |

## 候选理论比较 JD-C-I（JDC01–JDC10）

见 [`jd-c-v1.md`](jd-c-v1.md)。研究域与目标沿用 JD-II-A，不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCOrder.info_prop`、`JCOrder.prop_all_info`、`JCOrder.prop_not_info` | 信息更多则性质不弱；逆命题对全部性质成立，对固定的性质族不成立 | — |
| `JCOrder.answer_least`、`JCLocal.answers_not_local` | 答案是信息最少的充分观察；它不是两侧观察的配对 | 后者在 D1 上 |
| `JCLocal.t1_exact` | T₁ 的观察上，两个目标各有布尔判定函数 | — |
| `JCLocal.writer_bound`、`JCLocal.reader_bound`、`JCLocal.t1_least` | 充分的两侧观察必须确定写方边界（写入字节数已知时）与读方报文的起点、终点 | D1；两侧分开观察 |
| `JCLocal.no_finite_side`、`JCLocal.no_finite_reader` | 只取有限多个值的单侧观察不充分 | 分别对 Q-CROSS、Q-END |
| `JCCompare.info_inc`、`JCCompare.targets_strict` | T₀ 与 T₁ 信息不可比较；对两个目标 T₁ 严格更强 | `CReach` |
| `JCCompare.info_lt`、`JCCompare.targets_eq`、`JCCompare.t0_cross`、`JCCompare.t0_not_end` | T₁ 信息严格更少，观察都充分；T₀ 的判定对 Q-CROSS 正确，对 Q-END 不正确 | `Exact` |
| `JCBound.t2_sound`、`JCBound.t2_best`、`JCBound.open_forced` | 三值判定可靠且最强；未决时有两个相容的系统答案相反 | 系统落在上下界之间；观察充分 |
| `JCBound.upper_never_yes`、`JCBound.lower_never_no` | 只有上界的可靠规则不答「能发生」，只有下界的不答「不能发生」 | 前者要求上界中有不违反的观察 |
| `JCBound.join_over`、`JCBound.join_exact`、`JCBound.join_spurious` | 按键连接两侧抽象是过度近似；读方只通过键依赖字节时精确；忘掉字节时产生虚假违反 | `Keyed` |

## 从机制事实到充分抽象 JD-C-II（JD-F15、JDC11–JDC20）

见 [`jd-c-ii-v1.md`](jd-c-ii-v1.md)。组件语言是合成的。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCComp.sys_legal`、`JCComp.t1_derived` | 组件描述组合出 D1 的合法执行；T₁ 的观察是两份描述的函数 | 写方分段非空；读方合法 |
| `JCComp.consumption_not_enough` | 只知道读方消费多少，两个目标都推不出 | — |
| `JCComp.comp_writer_bound` | 组合充分的写方观察在至少两条报文的写方上是单射（可区分性要求，不是存储成本） | Q-CROSS；全部合法读方 |
| `JCComp.comp_reader_bound` | 组合充分的读方观察确定每个输入上的起点与报文终点 | Q-END；没有报文结束在输入末尾 |
| `JCComp.all_keyed`、`JCComp.comp_gap` | 写方本身与读方的起点终点足够；只有边界不够 | — |
| `JCComp.keyed_comp`、`JCComp.dsl_keyed`、`JCComp.dsl_needs_delims` | 读方只通过键读字节时键与边界足够；合成语言的键是长度与定界字节位置；只有边界仍不够 | 读方类受限 |
| `JCComp.answer_not_rect` | 违反目标的系统不是一对单侧谓词的合取；不推出其他形式的独立性 | — |
| `JCBound.best_in`、`JCBound.best_nonempty`、`JCBound.empty_lo_gap`、`JCBound.class_matters` | T₂ 最强性的适用范围 | 系统类 |
| `JCBound.judge_ne_sound`、`JCBound.judge_ne_best` | 非空系统类上的修正判定可靠且最强 | 上界非空 |
| `JCComp.insufficient_unsound`、`JCComp.open_rule_sound`、`JCComp.merged_open`、`JCComp.t2_if2_unsound`、`JCComp.if2_open`、`JCComp.t2_t0_exact` | 观察不充分时 T₂ 形式的判定不可靠；总答未决的规则可靠，任何可靠规则在合并的观察上只能未决；T₀ 完整接口上如此，`Exact` 上 T₂ 可靠 | — |

## 现实解释能力的准入审查 JD-C-III（JDC21–JDC30）

见 [`jd-c-iii-v1.md`](jd-c-iii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCReady.faithful_enough`、`JCReady.faithful_needed` | 描述与真实读方报文起止相同，则 T₁ 的两个判定对每个写方都正确；Q-END 判定都正确则要求起止相同（受限必要性） | 后者：两份记录都没有报文结束在输入末尾 |
| `JCReady.epist_fits`、`JCReady.epist_sound` | 下界取可能系统的交、上界取并，每个可能系统都相容，T₂ 可靠 | 观察充分 |
| `JCReady.union_lo_unsound`、`JCReady.epist_gap`、`JCReady.gap_ne_yes`、`JCReady.family_finer` | 下界取并会错答「能发生」；取交时原始 `Says` 可能丢掉「能发生」，`judge_ne` 在该例答「能发生」；上下界本身比系统族粗，任何在上下界上可靠的规则都可能只能未决 | 例子 |

## nginx 接进 T₁（CO-08）

见 [`jd-c-co08-v1.md`](jd-c-co08-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCNgx.desc_valid`、`JCNgx.desc_cuts`、`JCNgx.run_cuts` | 流式读者读成 T₁ 的合法描述；剩余字节为真后缀时切分与 `mstream` 一致 | `Shrinks` |
| `JCNgx.ngx_req_sfx`、`JCNgx.ngx_shrinks`、`JCNgx.ngx_cuts` | nginx 请求解析留下真后缀，T₁ 对 nginx 模型的切分一致 | — |
| `JCNgx.ngx_t1`、`JCNgx.ngx_close_same` | T₁ 的两个判定等于 nginx 模型上的判定；IV 精化到的读者给出同一描述 | nginx 模型，不是 C 程序 |
| `JCNgx.ngx_needs_field` | nginx 不满足只记录定界字节位置的组合键 | 键不含 Content-Length 的两个数字 |

## 从实现模型适配走向独立组件抽象 JD-C-IV（JDC31–JDC40）

见 [`jd-c-iv-v1.md`](jd-c-iv-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCIndep.rdesc_not_universal` | 有合法读取记录不由任何读方描述产生；描述不能记住此前读过的内容 | — |
| `JCIndep.sim_faithful`、`JCIndep.faithful_not_sim` | 模拟蕴含忠实，反之不成立 | — |
| `JCIndep.faithful_reads_field` | 与 nginx 模型忠实的描述必须区分只差 Content-Length 一个数字的输入 | `lim = 100` |
| `JCIndep.fwd_safe` | nginx 转发的请求与 nginx 读方组成的系统两个目标都不违反 | `qw_ok_dev`；序列化非空 |
| `JCIndep.t1_adapt_legal` | 候选无关的读方、写方事实经 T₁ 适配总得到合法执行 | — |

## 不依赖 nginx 解析器的长度字段读方（CO-10）

见 [`jd-c-co10-v1.md`](jd-c-co10-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCLen.len_valid`、`JCLen.len_normal`、`JCLen.len_run` | 规范读方是合法描述，在正常请求的末尾结束，在流上逐条切分 | 后两条：`Normal` |
| `JCLenNgx.ngx_normal` | nginx 解析模型接受每条正常请求，返回预期的内容与剩余字节 | `Normal` |
| `JCLenNgx.len_agrees`、`JCLenNgx.len_t1` | 两者的读取记录相同，T₁ 的两个判定相同，写方分段任意 | 正常请求流；nginx 不提前应答并关闭 |
| `JCLenNgx.normal_safe`、`JCLenNgx.split_end` | 写方按请求分段则两个目标都不违反；把两条当成一条则违反 Q-END | `Normal`；后者为例子 |
| `JCLenNgx.len_spec` | RFC 接收关系接受正常请求时，结束位置与规范读方相同 | `ngx_agree_profile` |
| `JCLenNgx.len_not_faithful`、`JCLenNgx.len_no_chunked` | 正常请求类之外两者不一致 | 例子 |

## 单独的 LF 作为读方参数（CO-11）

见 [`jd-c-co11-v1.md`](jd-c-co11-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCLf.lf_valid`、`JCLf.lf_normal` | 三种读法都是合法描述，在 CO-10 的正常请求上结果相同 | 后者：`Normal` |
| `JCLf.lf_end_normal`、`JCLf.ngx_lnormal` | 「当行尾」与 nginx 模型都在每行任意行尾的正常请求末尾结束 | `LNormal` |
| `JCLf.lf_agrees`、`JCLf.lf_t1` | 流上记录相同，T₁ 判定相同，写方分段任意 | `LNormal`；nginx 不提前应答并关闭 |
| `JCLf.lf_modes`、`JCLf.lf_not_faithful` | 三种读法在同一请求上切分不同；只有「当行尾」可能与 nginx 模型忠实 | 例子 |
| `JCLf.lf_pair` | 按「当行尾」定界原样转发的写方，配「换成空格」的读方违反 Q-END；配另两种都不违反 | 例子，模型内 |

## 候选理论的统一比较 JD-C-V（JDC-F10–F14、JDC41–JDC50）

见 [`jd-c-v-v1.md`](jd-c-v-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCContract.marks_not_universal` | 有合法读方，它的报文起止不等于任何无状态描述的起止 | — |
| `JCContract.verdict_stable` | 逐维度比较的结论不是「证据不足」时，任何补全证据的方式都给出同一结论 | — |
| `JCContract.insufficient_open`、`JCContract.insufficient_not_defect` | 「证据不足」有两种补全给出不同结论；对每一方都有补全使它不处于严格劣势 | — |

## 评价契约的修订与冻结 JDC-FINAL（JDC-F15–F20）

见 [`jdc-final-v1.md`](jdc-final-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCContract.insufficient_one_sided`、`JCContract.one_sided_example` | 一方已有优于对方的维度时，任何补全都不让对方严格占优 | — |
| `JCContract.equal_iff` | 结论为 EQUAL 当且仅当每个维度都已知且相同 | — |
| `JCContract.revision_unprotected` | 推翻已知维度或增加维度会改变已判出的结论；增加维度不是补全 | 例子 |

## 联合观察的准入判定（TD-F08）

见 [`jdc-closure-v1.md`](jdc-closure-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCAdmit.joint_split` | 联合观察等于两个答案加剩余部分 | 合法执行 |
| `JCAdmit.rest_ext` | 剩余部分不用标志即可续算 | — |
| `JCAdmit.flags_ext` | 标志是在旧剩余部分上逐步检查两个目标条件 | — |

## 设计章程与基本假设审查 TD-I（TD01–TD10）

见 [`td-v1.md`](td-v1.md)。不定义候选，不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDAudit.reader_ctx`、`TDAudit.reader_ctx_cross` | 没有写方能经 Q-END 区分两个读方，当且仅当起点与报文终点相同；此时 Q-CROSS 也不能区分 | D1 |
| `TDAudit.writer_ctx` | 没有读方能经 Q-CROSS 区分的两个写方相等 | D1；字节数相同 |
| `TDAudit.comp_ctx` | 没有合法读方能区分的两个组件写方相等 | 其中一个至少两条报文；全部合法读方 |
| `TDAudit.no_finite_contracts`、`TDAudit.no_exact_contract` | 有限多份可靠合同不能接受全部安全组合；没有一份恰好接受安全组合 | 读方类能在任意字节数处切断输入；两个目标分别成立 |

## 抽象边界与表示独立性 TD-II-A（TD11–TD20）

见 [`td-ii-a-v1.md`](td-ii-a-v1.md)。组件语言是合成的。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDContext.eqv_mono`、`TDContext.eqv_union`、`TDContext.mono_strict` | 对方类或性质族变大，等价关系变细，可以严格 | — |
| `TDContext.quot_least`、`TDContext.quot_suff` | 充分的一对观察恰是细于两侧商的一对 | — |
| `TDContext.ctx_dec_wlem` | 对任意读方类统一判定等价，蕴含弱排中律 | — |
| `TDContext.dsl_not_coarsest`、`TDContext.dsl_dec` | 键加边界充分但不是最粗；商的关系可判定 | 合成语言 |
| `TDContext.len_merges`、`TDContext.len_forgets` | 加入长度字段读方后，边界与内容字节仍有可合并的 | 合成语言加首字节长度 |
| `TDContext.stream_merges`、`TDContext.probes_bytes`、`TDContext.stream_bytes` | 只看所取字节的读方类上，商不是恒等，但保留全部字节 | 后两条：至少两条报文，Q-CROSS |
| `TDJoint.joint_spec`、`TDJoint.joint_ext`、`TDJoint.joint_write` | 联合观察的标志就是两个答案；它可以续算 | D1 |
| `TDJoint.joint_below_t1`、`TDJoint.joint_below`、`TDJoint.joint_above`、`TDJoint.joint_not_local` | 严格少于 T₁（或 T₁ 加消费终点），严格多于答案，不是两侧观察 | 第一条：消费终点等于报文终点 |
| `TDJoint.answers_not_ext`、`TDJoint.t1_not_ext` | 只有答案、只有 T₁ 都不能续算 | D1 |
| `TDJoint.ext_lower` | 可续算且对 Q-CROSS 充分的观察决定未消费的长度 | 未越界；停在报文起点；剩余字节数相同 |

## 组件描述与联合观察的分离 TD-II-B（TD21–TD30）

见 [`td-ii-b-v1.md`](td-ii-b-v1.md)。组件语言是合成的。Tight：继续读时从本条报文终点开始。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDLayer.derives_answers`、`TDLayer.derives_valid` | 能推出联合观察的描述足以判断两个目标，组件级下界照旧 | 读方合法；后者至少两条报文 |
| `TDLayer.derives_bounds`、`TDLayer.derives_strict` | 类中有不读的读方时须保留全部边界；两个答案不要求 | 后者：合成语言 |
| `TDLayer.key_not_needed` | 完整的定界字节位置不必要 | 合成语言，任意非空定界字节集合 |
| `TDLayer.walk_end`、`TDLayer.walk_safe`、`TDLayer.agree_end` | Q-END 与两个目标都安全只取决于读方在写方报文起点的行为 | Valid、Tight |
| `TDLayer.head_forgets`、`TDLayer.head_not_cross` | 正文对 Q-END 与安全可以忘掉，对 Q-CROSS 不行 | 决定只依赖首部 |
| `TDLayer.joint_not_least`、`TDLayer.rest_not_enough`、`TDLayer.padding_passes` | 联合观察有多余部分；两个标志不能同时去掉；闭包与续算挡不住附加数据 | D1 |
| `TDLayer.rend_not_forced` | 可续算的观察不必决定消费终点 | D1 |
| `TDContract.contract_sound`、`TDContract.contract_all` | 双方各自满足合同则安全；每个组件证明一次 | Valid、Tight |
| `TDContract.contract_exact` | 对读方的要求等价于与该集合的每个写方安全 | Valid、Tight |
| `TDContract.covered_iff`、`TDContract.stream_covered` | 有合同当且仅当报文任意重排仍安全；只看所取字节、且与写方逐条起止一致的读方总有 | Valid、Tight |
| `TDContract.contract_joint` | 合同之下联合观察没有标志，形状限定为写方某个后缀的长度；读了几条不由合同确定 | 消费终点等于报文终点 |

## 两个独立的候选概念 TD-III-A（TD31–TD40）

见 [`td-iii-a-v1.md`](td-iii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDAlpha.rfc_dec`、`TDAlpha.rfc_code` | RFC 请求语言可判定，由它连成的字节流第一条唯一 | 已形式化的请求片段 |
| `TDAlpha.rfc_reads`、`TDAlpha.rfc_safe` | 按语法读取的读方，无论取哪些许可选择都满足合同，与该语言的每个写方组合都安全 | 拒绝算安全 |
| `TDAlpha.gen_weaker` | 不用许可选择的语言对读方要求严格更弱 | — |
| `TDAlpha.blame_reader`、`TDAlpha.blame_writer` | 一方满足合同时，第一处分歧归于另一方 | — |
| `TDAlpha.verdict_sound`、`TDAlpha.open_safe` | 「保证」可靠；「未决」可以是安全的 | 第一条：Lang、Valid、Tight |
| `TDAlpha.count_open`、`TDAlpha.contract_equal` | 合同不确定读了几条；每条读到的都是写出的某一条 | 第二条：Lang、Valid、Tight |
| `TDBeta.table_cross`、`TDBeta.table_end` | 关系表能读出两个目标 | 任意执行 |
| `TDBeta.tab_order` | 关系表只依赖端点的先后 | 严格递增的变换 |
| `TDBeta.joint_no_origin`、`TDBeta.origin_not_enough` | 联合观察答不了来源问题；来源判断不了 Q-END | D1 |
| `TDBeta.table_below_t1`、`TDBeta.table_joint`、`TDBeta.table_not_local` | 严格少于 T₁，与联合观察互不包含，不是两侧观察 | D1 |
| `TDBeta.no_compose`、`TDBeta.aligned_safe` | 关系表不能复合；可复合的对齐关系恰好等价于两个目标都不发生 | 第二条：合法执行 |
| `TDBeta.hub`、`TDBeta.compat_not_trans` | 与不拒绝的参照读方相容恰好是满足合同；相容本身不传递 | 报文集合固定 |
| `TDLayer.dsl_computes`、`TDLayer.red_updates` | 由有限描述算出联合观察；多余部分在读写交错时仍多余 | 第一条：合成语言 |

## TD-α 的数学定义 TD-IV-A（TD41–TD50）

见 [`td-iv-a-v1.md`](td-iv-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDAlphaDef.lift`、`TDAlphaDef.lift_can` | 写方集合与读方族对同一语言满足合同，系统的每条执行上两个目标都不发生 | 读方每个状态 Valid、Tight；语言非空 |
| `TDAlphaDef.hreads_not_needed` | 带状态读方的合同不必要 | 合成语言 |
| `TDAlphaDef.decide_sound`、`TDAlphaDef.decide_stable`、`TDAlphaDef.decide_final` | 保证可靠；补全证据不推翻保证；被否定或域外则永远未决 | — |
| `TDAlphaDef.refuted_safe_w`、`TDAlphaDef.refuted_safe_r` | 合同被否定，系统仍可以安全 | 合成语言 |
| `TDAlphaDef.explain_diverge`、`TDAlphaDef.guaranteed_no_part`、`TDAlphaDef.refuse_all` | 执行结局中的分歧就是第一处分歧；保证时没有分歧；保证不推出读取完成 | — |
| `TDAlphaDef.diverge_end`、`TDAlphaDef.diverge_not_cross` | 分歧位置给出 Q-END，给不出 Q-CROSS | 第一条：Valid、Tight |
| `TDAlphaDef.guar_rect`、`TDAlphaDef.lang_tradeoff`、`TDAlphaDef.cross_lang_unsafe` | 同一语言下保证可任意配对；两个语言互不包含；跨语言组合可以不安全 | 后两条：人为构造的严格读方 |
| `TDAlphaDef.gen_strict`、`TDAlphaDef.rfc_empty_line` | GenMsg 严格小于 RfcMsg；请求前的空行属于 RfcMsg 的报文 | 已形式化的请求片段 |
| `TDLayer.computes_vacuous`、`TDLayer.computes_consistent` | 没有覆盖条件时构造性推导可以空真；有覆盖时不同描述结果一致 | — |
| `TDBeta.no_compose_chain` | 关系表在同一串字节的三种切分上也不能复合 | — |

## 固定语言族上的 TD-α TD-IV-B（TD51–TD60）

见 [`td-iv-b-v1.md`](td-iv-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDAlphaMulti.guarF_sound` | 读方在范围内，且语言族中某一语言承载双方合同，系统的每条执行上两个目标都不发生 | 语言族中的语言满足 Lang |
| `TDAlphaMulti.conv_states` | 语言包含下证据转换不产生新的确立或否定 | — |
| `TDAlphaMulti.decideF_one`、`TDAlphaMulti.report_joint`、`TDAlphaMulti.decideF_sound`、`TDAlphaMulti.decideF_stable` | 联合判定等价于某个语言的逐语言判定，二者同时报告；可靠；补全不撤回 | — |
| `TDAlphaMulti.alpha_evidence`、`TDAlphaMulti.alpha_evidence_cross` | 写方 GenMsg 配读方 RfcMsg 可经包含关系得到共同语言；反过来不够 | 后一条：人为构造的严格读方 |
| `TDAlphaMulti.guarF_rect`、`TDAlphaMulti.guarF_mono`、`TDAlphaMulti.guarF_redundant` | 保证是矩形之并；语言族增大不缩小保证；被覆盖的语言可删 | — |
| `TDAlphaMulti.alpha_irredundant`、`TDAlphaMulti.alpha_not_rect` | 两个语言都不多余；并集不是矩形 | 人为构造的严格读方 |
| `TDAlphaMulti.finite_langs_incomplete`、`TDAlphaMulti.alpha_incomplete` | 有限语言族覆盖不了全部安全组合 | 合成读方 |
| `TDAlphaMulti.guarF_dec_wlem` | 对任意写方集合判定共同语言存在，推出弱排中律 | — |
| `TDAlphaMulti.sys_inhabited`、`TDAlphaMulti.refuser_degenerate`、`TDAlphaMulti.nondeg_example` | 非空等价于有执行；保证且有执行不推出读取完成 | — |
| `TDAlphaMulti.iface_consistent`、`TDAlphaMulti.parted_record`、`TDAlphaMulti.same_record` | 合同层与执行记录不冲突；Parted 恰是 Q-END；拒绝与关闭不能从执行区分 | 后两条：Valid、Tight |

## 文献与理论定位 LR-I（LR01–LR10）

见 [`lr-v1.md`](lr-v1.md)。这些定理把本仓库的定义与经典概念对上，不主张是新数学。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRCorr.suff_forward`、`LRCorr.suff_backward` | 观察充分，当且仅当诱导的闭包对该性质前向完备；也当且仅当对「与该性质取交」后向完备 | 第二条：集合取在可达域内 |
| `LRCorr.stable_forward`、`LRCorr.nerode_coarsest`、`LRCorr.suff_not_stable` | 核对操作稳定，当且仅当对各逆像前向完备；最粗的稳定充分关系是任意操作序列后答案相同；充分不推出稳定 | 前两条：操作在可达域内封闭 |
| `LRCorr.first_prefix_free`、`LRCorr.rfc_prefix_free` | `TDAlpha.rfc_code` 的形式等价于无前缀冲突；RFC 报文语言满足它 | 后缀任意 |
| `LRCorr.silent_reads`、`LRCorr.serves_iff_code`、`LRCorr.stream_iff_prefix` | 允许拒绝时合同对语言没有要求；存在满足首条报文服务的读方当且仅当唯一可译；其中的 Stream 读方存在当且仅当前缀码 | 后两条：无空报文，成员关系有布尔判定 |
| `LRCorr.code_no_stream`、`LRCorr.rfc_served` | 两级严格不同；RFC 语言有满足首条报文服务的 Stream 读方 | 第一条：两条报文的例子 |
| `LRCorr.writes_adjoint`、`LRCorr.covered_set` | 合同只看到写方用到的报文集合；存在覆盖合同，当且仅当读方与这些报文的任意序列都安全 | 第二条：无状态读方，Valid、Tight |
| `LRCorr.strong_iff`、`LRCorr.weak_iff`、`LRCorr.empty_certain`、`LRCorr.certain_consistent` | Strong、Weak 是确定答案与可能答案加附加条件；解释集为空时正反结论都确定，非空时不会 | — |
| `LRCorr.v1_moore`、`LRCorr.v3_galois`、`LRCorr.v3_gen` | v1 的接受语言在有限交下封闭；v3 的全部状态机与迹集合构成 Galois 连接，闭包是补全前缀 | v3：全部状态机，按迹包含排序 |

### LR-II-A：服务、延迟、合同与完备壳（LR11–LR20）

见 [`lr-v2.md`](lr-v2.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRServe.full_iff`、`LRServe.first_not_full`、`LRServe.goes_not_first` | 完整服务等于首条服务加「还有报文时不关闭」；任一单独都不够 | 反例：语言非空 |
| `LRServe.full_iff_code`、`LRServe.stream_full_iff_prefix`、`LRServe.hfull_code` | 完整服务的读方存在当且仅当唯一可译；其中的 Stream 读方存在当且仅当前缀码；状态不扩大可服务的语言 | 前两条：无空报文，成员关系有布尔判定 |
| `LRServe.persist_prefix`、`LRServe.look_iff`、`LRServe.abb_no_look` | 不用结尾信息的服务要求前缀码；所需前瞻就是语言的字节延迟；有的唯一可译语言没有有界前瞻 | 读方满足首条报文服务 |
| `LRServe.bdelay_wdelay`、`LRServe.wdelay_cdelay`、`LRServe.cdelay_pdelay`、`LRServe.pdelay_code` | 四种有限延迟依次变弱，都强于唯一可译 | 第一条：无空报文 |
| `LRServe.longs_no_byte_delay`、`LRServe.graded_delay`、`LRServe.staged_delay`、`LRServe.abb_no_delay` | 上述蕴涵都不能反过来 | 具体语言 |
| `LRServe.stream_online` | 有限语言上，流式的完整服务与 `ILOnline` 的在线解码器同时存在 | 无空报文 |
| `LRServe.over_read`、`LRServe.full_record` | 结局 Finished 不保证记录正确；加上 Tight 就恰好是写出的报文 | 第二条：Valid、Tight，无空报文 |
| `LRServe.hfull_reads` | 按声明的终点完整服务的带状态读方，必定满足 `TDAlphaDef.HReads`；不说明执行到过哪里 | — |
| `LRServe.hfull_record`、`LRServe.hfull_reached`、`LRServe.hfull_not_reached` | 执行记录恰好是写出的报文，每个报文边界都有一次读取从那里开始；去掉 Tight 不成立 | 各状态 Valid、Tight，无空报文 |
| `LRServe.look_end_only` | 声明的终点不需要前瞻时，消费量与关闭仍可随任意远的输入改变 | 具体读方，Valid、Tight |
| `LRServe.conj_not_mixed` | 分别完整服务两种语言，在混合流上仍可能读错 | 具体语言；合并后仍唯一可译 |
| `LRServe.shell_char`、`LRServe.shell_not_part`、`LRServe.agree_iff`、`LRServe.shell_agree`、`LRServe.op_shell` | 完备壳的显式形式；它可以严格小于划分域；一致的充要条件；带操作时的形式 | 最后一条：全操作 |

### LR-II-B：固定基准与任意两方（LR21–LR30）

见 [`lr-v3.md`](lr-v3.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRBaseline.two_base`、`LRBaseline.base_pair` | 任意两方一致推出固定基准一致，反之亦然 | 前者：基准的读数在族内出现，一致关系传递。后者：基准接受两方共同接受的输入，一致关系对称且传递。都是充分条件 |
| `LRBaseline.base_pair_euclid`、`LRBaseline.euclid_exact`、`LRBaseline.cover_not_needed` | 对称加传递可以换成「与同一读数一致的两个读数彼此一致」，它恰是规则普遍成立的条件；覆盖条件对具体实例不是必要的 | — |
| `LRBaseline.base_not_pair`、`LRBaseline.base_not_trans`、`LRBaseline.base_not_sym`、`LRBaseline.two_not_base` | 去掉上述任一条件，规则失效 | 有限例子 |
| `LRBaseline.two_split`、`LRBaseline.silent` | 两种陈述的差额就是基准不接受处的一致；固定基准对那里没有约束 | 前者：基准在族内，是否接受可判定 |
| `LRBaseline.two_top`、`LRBaseline.conflict_no_top` | 族内有最大元时，任意两方一致等价于它的读数唯一；有冲突时不存在读数唯一的上界 | — |
| `LRBaseline.req_top`、`LRBaseline.req_top_rfc` | `Ambiguity.req_unique` 等价于 `lenient` 在 `same1` 下读数唯一；请求方向的合规子域以 `lenient_req` 为最大元，同样成立 | 每个开关只增加可推导的输入；`same1` 不比较连续空格的个数与关闭标志 |
| `LRBaseline.same1_not_eq`、`LRBaseline.close_free` | 同一输入可以读成不相等的请求；关闭标志总可以取真 | 前者：带折行的请求 |
| `LRBaseline.req_framing` | 两组选择都接受时，报文头终点、分帧投影 `framing_of`、正文与剩余字节都相同 | 投影由本仓库定义 |
| `LRBaseline.framing_faithful` | 该投影说明正文实际按分块还是按长度读取 | 方法不是 CONNECT；CONNECT 没有正文 |
| `LRBaseline.lf_not_vh`、`LRBaseline.vh_not_rfc` | verilith-http 的报文头文法与 RFC 文法互不包含 | 前者的文法是手工转写 |

### LR-III-A：抽象解释（LR31–LR40）

见 [`lr-v4.md`](lr-v4.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRAbs.obs_exact`、`LRAbs.obs_coarsest`、`LRAbs.normv_step` | `obs` 相同，当且仅当剩余字节数相同且任何可用的读写续接之后两个目标的答案都相同；其他能续算并给出剩余字节数的观察都不比它粗；它可以自己更新 | 合法执行 |
| `LRAbs.normr_exact` | 只允许续读时的最粗观察 | 合法状态 |
| `LRAbs.joint_not_coarsest`、`LRAbs.joint_coarsest` | `joint` 不是最粗的；没有错误终点时是 | 后者：非 Q-END |
| `LRAbs.no_coarsest`、`LRAbs.no_coarsest_end`、`LRAbs.no_coarsest_both` | 只比较两边都可用的续读，最粗的可续算观察不存在 | 分别对 Q-CROSS、Q-END、两者 |
| `LRAbs.obsc_exact`、`LRAbs.obsc_coarsest`、`LRAbs.obsc_not_enabled` | 比较两边都可用的读写续接，最粗的观察存在；它不能判断读是否可用 | 两个目标合起来 |
| `LRAbs.obs_many`、`LRAbs.states_all` | 剩余 k+1 字节时至少有 2^k 个值；有上界时可以列出 | — |
| `LRAbs.bounded_decides`、`LRAbs.bounded_targets` | 判定积压不超过上界的执行中有没有满足目标的 | 控制状态已列出，事件按长度给出 |
| `LRAbs.runs_all`、`LRAbs.fits_decides`、`LRAbs.bound_hides` | 系统自身有界时，上述执行就是全部执行；是否有界可以判定；不核对这一点，不安全的系统可以被判为安全 | 同上 |
| `LRAbs.sd_adequate`、`LRAbs.sd_decides_all`、`LRAbs.sd_decides_safe`、`LRAbs.sd_decides_unsafe` | 联合命题的表达、可靠与完备、可判定三项同时成立；安全与不安全的系统各一例 | 同上，且系统自身有界；不涉及历史解释与真实组件 |
| `LRAbs.local_iff`、`LRAbs.chain_exact`、`LRAbs.local_propeq`、`LRAbs.alarm_blame` | 一步对所有合法状态集合精确的充要条件；沿运行局部完备推出系统答案相同；有假告警就不可能每步都局部完备 | 操作在合法域内封闭 |
| `LRAbs.obs_no_alarm`、`LRAbs.control_no_alarm`、`LRAbs.answers_alarm`、`LRAbs.sound_enough` | 用 `obs`，对全部可用的读写与对固定的系统都没有假告警；只记两个答案则有；「没有违反」只需可靠 | 起点合法 |
| `LRAbs.grounded_not_local` | 答案正确不推出每一步局部完备 | 具体例子 |
| `LRAbs.dom_both`、`LRAbs.dom_strict` | 单向的违反序严格粗于等价关系 | — |
| `LRAbs.targets_apart`、`LRAbs.both_not_from_each` | 单条执行上两个目标可以分开；系统层面「同一条执行同时违反」不能由各自答案得到 | — |
| `LRAbs.writes_maximal`、`LRAbs.rfc_maximal`、`LRAbs.one_byte_free` | 与语言的全部合同读方都安全的写方，恰好只写该语言的报文 | 语言无空报文、唯一可译、成员关系可判定；写方无空报文；读方遍历全部无状态的 Valid、Tight 合同读方；写出总长不是 1 字节 |
| `LRAbs.parted_tuple` | Parted 结局的元组就是记录中的第一处分歧 | 无空报文；读方 Valid、Tight |

### LR-III-B：异构理论族与公共抽象（LR41–LR50）

见 [`lr-v5.md`](lr-v5.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRHet.emb_inj`、`LRHet.union_universal` | 子理论单射嵌入带标签的不交并；各自的解释唯一地合成 | 单射：标签相等可判定 |
| `LRHet.union_sound`、`LRHet.sound_compatible` | 不交并可靠当且仅当各子理论可靠；可靠的理论不互相矛盾 | 回答同一个问题 |
| `LRHet.ask_sound`、`LRHet.ask_some`、`LRHet.covered_decides` | 依次询问可靠；有回答当且仅当某个适用的理论有回答；每个对象都有回答时可判定 | 适用关系可判定，标签已列出，各理论可靠 |
| `LRHet.ask_order`、`LRHet.ask_more` | 结果与询问顺序无关；加入可靠的理论不改变已有回答 | 同上 |
| `LRHet.parts_complete`、`LRHet.domain_not_answer` | 各理论都不完整，合起来可以完整；有理论适用不等于有回答 | 具体例子 |
| `LRHet.oracle_family`、`LRHet.encodes_iff`、`LRHet.not_encoded` | 任何问题都有标签即答案的理论族；只看单个标签就能回答当且仅当各理论的回答是常数 | 第二条：各理论可靠、完整 |
| `LRHet.pattern_iff`、`LRHet.pattern_not_single` | 适用标签的集合决定答案，当且仅当标签集合相同的对象答案相同；单个标签都不决定时它仍可能决定 | — |
| `LRHet.switch_breaks` | 各理论可续算不推出整体可续算 | 具体例子 |
| `LRHet.keeps_split`、`LRHet.lost_forever`、`LRHet.keeps_trans` | 公共表示保留答案，当且仅当在各理论之内与之间都保留；丢失的不能由它恢复；保留可以传递 | 第一条：标签相等可判定 |
| `LRHet.stage_finer`、`LRHet.stages_coarsest` | 分步提取可以比直接提取细；两者一样粗，当且仅当最后一步在留下的表示上最粗 | 不考虑操作 |
| `LRHet.common_nerode`、`LRHet.no_common`、`LRHet.na_common` | 不交并上最粗的可续算公共抽象存在；把「没有回答」视为与一切相容时可能不存在，作为独立的值则存在 | 第一条：操作处处可用 |
| `LRHet.each_joint_iff`、`LRHet.all_splits` | 各自的解释总能合成共同解释，当且仅当系统是矩形的；「所有执行都满足」可以分开证明 | — |
| `LRHet.tuple_exact`、`LRHet.power_is_tuple` | 成对观察的像恰好回答全部同时出现的问题；它与「给定一侧，另一侧可能的值」互相决定 | 信息层面，不含降基数幂的序与运算 |
| `LRHet.red_same`、`LRHet.red_least`、`LRHet.red_empty`、`LRHet.red_images` | 降积保持含义、最小，为空当且仅当没有共同对象；系统的两个像不能再收紧 | 同一个具体域 |
| `LRHet.http_correlation`、`LRHet.http_origin_lost` | 两组合法执行的降积相同，只有一组有同时违反两个目标的执行；经 `joint` 得到的任何表示都不保留来源 | — |
| `LRHet.glue_iff`、`LRHet.glue_free`、`LRHet.glue_not_each` | 两个具体域有公共接口时，相容的一对描述存在，当且仅当两侧在接口上取同一个值 | 不说有共同对象 |
| `LRHet.realizable_iff`、`LRHet.coarse_interface` | 相容的描述都有共同对象，当且仅当接口值相同的局部对象都来自同一个对象；接口太粗时不成立 | 共同对象的域独立给出 |
| `LRHet.joint_search`、`LRHet.joint_not_computable` | 各自的解释总存在、逐个可检查，共同解释仍可等价于无界搜索；后者不可计算时前者也不可计算 | 第二条：计算模型取 `MTComput.Model`，搜索的不可计算性是前提 |

### LR-III-C：互补性与语义整合（LR51–LR60）

见 [`lr-v6.md`](lr-v6.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRComp.status_iff`、`LRComp.recognised` | 每个对象恰好处于不适用、没有回答、是、否之一；适用关系可以换成只找出部分适用对象的判定 | 各理论可靠；第一条要适用关系可判定 |
| `LRComp.gain_iff`、`LRComp.top_no_gain`、`LRComp.gain_or_top` | 联合严格多于每个理论，当且仅当每个理论都有别人回答而它没有回答的对象；有一个理论包含全部时没有增益；两者可判定 | 理论族非空；最后一条：对象可以列完，范围可判定 |
| `LRComp.sides_complete`、`LRComp.sides_alone` | 一个只说「是」、一个只说「否」的理论何时联合完整；两种对象都存在时各自不完整 | 两者可靠 |
| `LRComp.contract_says`、`LRComp.run_says`、`LRComp.contract_probe` | 「对语言中的每个写方都安全」：合同与执行各说一边，联合有严格增益而不完整 | 读方 `Valid`、`Tight`；增益在三个合成读方上给出 |
| `LRComp.redundant_iff`、`LRComp.remove_ask`、`LRComp.prune` | 可以删去当且仅当范围被其余覆盖；删去后回答逐个不变；总有范围相同而不可再删的子族 | 第二条：各理论可靠；第三条：冗余可判定 |
| `LRComp.redundant_not_dominated`、`LRComp.not_both`、`LRComp.irreducible_not_smallest` | 冗余不等于被某一个支配；两个各自冗余不能同时删；不可再删的子族不一定个数最少 | 具体例子 |
| `LRComp.levels`、`LRComp.pairwise_not_all`、`LRComp.certain_vacuous` | 共同对象推出接口相容，再推出各自存在；两两有共同对象不推出全体有；没有共同解释时「一致」自动成立 | — |
| `LRComp.weak_chain`、`LRComp.strong_chain` | 三个理论成链时，每两个有一对相容取值仍不够；相邻两个的投影集合相等时，任何局部解释都能扩展 | 三个理论的链 |
| `LRComp.http_interface`、`LRComp.http_coarse` | 写方记录与读方记录在总长度上一致时来自同一条合法执行；接口什么都不说时不成立 | D1 的合法记录 |
| `LRComp.switch_iff` | 带标签的观察可以续算，当且仅当下一个标签与新观察都由它决定 | 操作处处可用，每个对象选定一个标签 |
| `LRComp.nerode_stages`、`LRComp.partial_coarsest` | 有操作时分步提取与直接提取相同；部分操作下，把可用的操作计入观察时最粗的可续算关系存在 | 第一条：第一步与操作相容，问题在其结果上有定义 |
| `LRComp.d1_no_gain` | 含有 T1 的理论族，对两个目标没有判断增益 | 单条执行 |
| `LRComp.d1_questions`、`LRComp.d1_gain` | T1 与关系表回答两个目标与来源，`joint` 回答两个目标与合法续读之后的两个目标；T1 与 `joint` 联合严格多于各自，关系表冗余 | D1 的合法执行 |
| `LRComp.d1_one_number`、`LRComp.d1_not_coarsest` | T1 加消费终点单独回答四个问题；它不是最粗的，「来源加 `joint`」更粗 | D1 的合法执行 |
| `LRComp.three_abilities`、`LRComp.later_not_enables` | `joint` 与 T1 加消费终点能判断读取是否合法并随之更新，T1 与关系表都不能；能回答续读之后的问题，不推出能判断读取是否合法 | D1 的合法执行 |
| `LRComp.no_coarsest_four`、`LRComp.coarsest_enabled` | 只要求回答四个问题时没有最粗的观察；把合法的读取计入观察后，最粗的关系存在 | D1 的合法执行，只考虑读取 |
| `LRComp.guar_exec` | TD-α 的保证推出系统的每条执行合法，且没有 Q-CROSS 与 Q-END | v1.0 的 `GuarR` |

### LR-IV-A：保持解释能力的抽象（LR61–LR70）

见 [`lr-v7.md`](lr-v7.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRExpl.some_abduction`、`LRExpl.every_abduction`、`LRExpl.no_rival` | Weak 是加某个假设能解释，Strong 是不加假设能解释；Strong 等价于有解释而没有竞争解释 | 假设取任意谓词；第三条：判断非此即彼 |
| `LRExpl.same_explanations` | 解释不少、不多、判断不变时，Weak 与 Strong 都保持 | — |
| `LRExpl.some_exact`、`LRExpl.every_exact` | 具体判断取为 V′∘f 时，对每个 V′ 都保持，当且仅当抽象层的解释恰好是像 | V′ 取遍任意谓词；对一个指定的判断未必必要（`LRExpl.one_verdict_inexact`） |
| `LRExpl.fake_strong`、`LRExpl.lost_strong` | 每个解释的判断不变，Strong 仍可能由假变真或由真变假 | 具体例子 |
| `LRExpl.levels_free` | 判断、机制与第三类问题（如报文来源）可以各自单独丢失 | 具体例子 |
| `LRExpl.min_inside`、`LRExpl.why_iff`、`LRExpl.verdict_not_why` | 极小事实依据存在；依据相同当且仅当对每组事实判断相同；只在手头的事实上相同不够 | 事实增加时结论保持 |
| `LRExpl.forget_exact`、`LRExpl.forget_fact`、`LRExpl.forget_late` | 去掉词汇后，保留词汇能说的结论不变；用保留词汇的事实可以后加，其他事实不可以 | 结论与事实取任意谓词 |
| `LRExpl.insep_iff` | 用保留词汇的事实与问题分不开两个理论，当且仅当去掉词汇后相同 | 同上 |
| `LRExpl.drop_iff`、`LRExpl.same_cases_more_assumed` | 删去一个理论不损失「案例、机制、假设范围」的能力，当且仅当它的每个解释都有别的理论以同一机制、不更多的假设给出；案例与判断相同不够 | 假设按包含关系比较；能力不含判断 |
| `LRExpl.drop_fake_strong`、`LRExpl.drop_safe`、`LRExpl.drop_by_mech` | 只满足上一条，删去后 Strong 可能虚假地成立；替代的解释判断相同，或机制决定判断，则 Weak 与 Strong 不变 | 后两条是充分条件 |
| `LRExpl.weak_not_mono`、`LRExpl.strong_mono`、`LRExpl.strong_not_mono` | 加入事实后 Weak 可能丢失；Strong 在仍有解释时保持，否则丢失 | 解释取为满足全部事实的取值 |
| `LRExpl.compress`、`LRExpl.core_with_local` | 一族理论换成一个公共理论而保持 Weak 与 Strong 的检查；局部扩展至少要分开什么 | 第二条：答案相等可判定 |
| `LRExpl.http_joint_explains`、`LRExpl.http_joint_source`、`LRExpl.http_late_fact` | `joint` 保持两个目标的 Weak 与 Strong，不保持报文来源，也不能表达报文来源类事实 | D1 的合法执行；抽象层的解释取为像 |

### LR-IV-A 的应用：TD-Σ v0.1 的成员

见 [`lr-v8.md`](lr-v8.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRSigma.brw_pair`、`LRSigma.time_pair`、`LRSigma.h2_pair`、`LRSigma.dev_pair` | 每个成员各有一对只差一个参数的 Profile，一个安全、一个由已有见证否定 | 具体 Profile |
| `LRSigma.forgets_loses` | 把这样一对 Profile 视为相同的抽象，不能保持安全判断 | — |
| `LRSigma.brw_ms_needed`、`LRSigma.time_sa_needed`、`LRSigma.dev_d_needed`、`LRSigma.h2_body_needed` | 完全遗忘后端的方法表、时机表、偏差或正文分帧所作的区分，判断丢失；保留派生属性即可 | — |
| `LRSigma.mpair_is_mdev` | MPAIR 的系统就是 MDEV 在 RFC 偏差处的系统，安全谓词相同 | 不涉及评价接口 |
| `LRSigma.sd_outside` | MSD 有不来自任何合法执行的 Profile | 只说沿 T1 观察合并不能覆盖 |
| `LRSigma.constant_members` | MRFC、MPS、MRESP 的安全谓词在全部 Profile 上成立，任何抽象都保持判断 | — |

## 可达历史与解释充分性 TD-IV-C（TD61–TD70）

见 [`td-iv-c-v1.md`](td-iv-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDAlphaEntry.decideAlpha_guar`、`TDAlphaEntry.decideAlpha_iff` | 固定语言族入口的保证推出统一保证；保证恰是三种合法证据组合 | — |
| `TDAlphaEntry.decideAlpha_stable`、`TDAlphaEntry.decideAlpha_final`、`TDAlphaEntry.one_refuted` | 严格补全下不撤回；公共范围终局时永远未决；单个语言被否定不终结入口 | — |
| `TDAlphaReach.reach_exact`、`TDAlphaReach.reach_on_exact` | 可达历史合同恰是与语言内（或任意集合内）全部写方都安全 | Lang（或 WOk）；每个状态 Valid、Tight |
| `TDAlphaReach.reach_strict`、`TDAlphaReach.reach_stateless` | 严格弱于全历史合同；无状态时等于 Reads | — |
| `TDAlphaReach.reach_env_reuse`、`TDAlphaReach.reach_env_strict`、`TDAlphaReach.reach_writer`、`TDAlphaReach.reach_exec` | 语言级复用到环境；环境级可更宽；写方级等于系统安全；执行级等于一条执行的安全 | — |
| `TDAlphaReach.finished_record`、`TDAlphaReach.stop_position` | Finished 由执行记录与条数恢复；拒绝与关闭只恢复位置 | WOk、Valid、Tight |
| `TDAlphaReach.blame_reader_reach`、`TDAlphaReach.blame_writer_reach` | 一方合同确立时分歧否定另一方合同 | 有状态读方 |
| `TDAlphaReach.t1_same` | T₁ 的观察与关系表分不出拒绝与关闭 | — |

## 具体实现验证 IV-II-B1（IV21–IV30）

见 [`iv-v3.md`](iv-v3.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SpecHeadersIn.dispatch_static` | 在运行时散列表中查小写名字，得到静态表中的行 | 散列表符合建表形式并恰好保存这些行 |
| `SpecHeadersIn.run_table_exists` | 每组条件编译开关都有这样的散列表 | — |
| `IVNgxHand.unique_refines` | 不可重复头部的处理函数（M11）等于 `NgxReq.handle` 的一步 | 状态满足 `Wf` |
| `IVNgxHand.connection_refines` | Connection 处理函数等于 `BridgeConn.c_handle` 的一步 | 状态满足 `Wf` |
| `IVNgxHand.lines_refine`、`IVNgxHand.hand_contract` | 逐行处理的结果等于 `c_handle_all`，所以 `HandP` 满足头部处理合同 | 每个处理函数与查表的合同 |
| `IVNgxHand.ghand_graph`、`IVNgxHand.handp_total` | 取函数模型时关系恰好是 `t_handle` 的图；调用有答案时列表也有答案 | — |
| `SemHand.unique_call`、`SemHand.conn_call`、`SemHand.line_call` | 三个处理函数的 VST 合同给出上述合同 | — |
| `HandLink.hand_contract_c`、`HandLink.hand_total_c` | 头部处理合同，取 VST 合同；每个列表都有答案 | 其余三个处理函数的合同、散列表的内容 |
| `HandLink.conn_evidence_c`、`HandLink.conn_profile_c`、`IVNgxHandPES.nh_pes_h` | 连接级证据、Profile 符合性与双实现 PES 结论，头部处理与关闭合同都来自程序一侧 | 其余三个局部合同与原有环境前提 |

## TD-α v1.0 TD-V（TD71–TD80）

见 [`td-v1.0.md`](td-v1.0.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDAlphaReach.guarR_sound`、`TDAlphaReach.readsAll_R`、`TDAlphaReach.guarF_R` | v1.0 的保证可靠；全历史合同的证据可用 | 读方在范围内 |
| `TDAlphaReach.readsR_mono`、`TDAlphaReach.guarR_mono`、`TDAlphaReach.guarR_redundant` | 可达历史合同随语言向下单调；保证随语言族单调；被覆盖的语言可删 | — |
| `TDAlphaReach.alpha_irredundant_R`、`TDAlphaReach.alpha_not_rect_R`、`TDAlphaReach.alpha_incomplete_R`、`TDAlphaReach.guarR_dec_wlem` | TD-IV-B 的权衡、并集、不完整与弱排中律限制在 v1.0 上成立 | — |
| `TDAlphaEntry.decideAlpha_iff_wf`、`TDAlphaEntry.wf_no_conflict`、`TDAlphaEntry.derive_only_unknown` | 良构证据下保证恰是三种组合；推导只填入未知项 | — |
| `TDAlphaEntry.consistent_iff`、`TDAlphaEntry.submit_eligible`、`TDAlphaEntry.submit_ineligible`、`TDAlphaEntry.conflict_writers`、`TDAlphaEntry.conflict_readers` | 一致性检查通过当且仅当良构；正式评价入口 `submitAlpha` 对非良构登记一律报告冲突项并保留原始证据与内部结果，不作为评价结果；两个方向都有例子（TD-F40） | — |
| `TDAlphaReach.through_not_complete` | 不拒绝不分歧不推出完整读取 | — |

## 异构理论族原型 TD-Σ-II-A（TDS11–TDS20）

见 [`td-sigma-ii-a-v1.md`](td-sigma-ii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSFamily.emb_label`、`TSFamily.emb_apart`、`TSFamily.emb_inj` | 标签区分理论；嵌入是单射 | 单射要求标签相等可判定 |
| `TSFamily.says_emb`、`TSFamily.sound_emb` | 不交并在嵌入的观察上所说的就是原理论所说的；局部可靠性保留（Σ-A） | — |
| `TSFamily.sound_no_conflict`、`TSFamily.sound_answer`、`TSFamily.says_perm`、`TSFamily.blind_same` | 适用的理论都可靠时回答为真且没有矛盾；结果与顺序无关；由声明事实计算的适用关系看不到答案 | 适用推出在研究域内 |
| `TSFamily.sound_conservative` | 增加子理论不减少已有的确定回答（Σ-B 的正面部分） | 扩展后的子理论都可靠 |
| `TSFamily.conflict_blame` | 矛盾推出适用关系越出研究域或有子理论不可靠 | — |
| `TSFamily.Synthetic.cons_changes`、`TSFamily.Synthetic.unsound_breaks`、`TSFamily.Synthetic.first_breaks` | 结论整体不保持；去掉可靠性或改用按顺序选择时，一般保证会失效 | 合成例子 |
| `TSProto.fam_sound`、`TSProto.fam_no_conflict`、`TSProto.fam_agree` | SD、T1、关系表在三类问题上可靠、不矛盾、回答一致 | D1 的合法执行 |
| `TSProto.sd_factor`、`TSProto.product_t1`、`TSProto.union_is_t1` | SD 载体与关系表是 T1 观察的函数；三者的积与 T1 区分相同；理论族的回答等于 T1 的（Σ-C） | D1 的合法执行；Q-CROSS、Q-END、来源 |
| `TSProto.tb_coarser` | 关系表严格少于 T1，对三类问题仍可靠且完整 | D1 的合法执行 |
| `TSProto.sd_qc_complete`、`TSProto.sd_silent` | SD 只回答 Q-CROSS | D1 的合法执行 |
| `TSProto.alpha_legal`、`TSProto.alpha_sd`、`TSProto.entry_sd`、`TSProto.alpha_t1` | TD-α 保证的系统，每条执行合法、SD 安全且没有 Q-END | GuarR，或 `decideAlpha` 为 Guaranteed |

## 异构候选 TD-Σ v0.1（TDS31–TDS40）

见 [`td-sigma-v0.1.md`](td-sigma-v0.1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSCand.SDSig_emb`、`TSCand.sysSig_emb`、`TSCand.transfer` | SD_Σ 在 ι_i 上就是 SD_i；成员的安全定理原样迁移到 P_Σ | — |
| `TSCand.rfc_safe`、`TSCand.ps_safe` | 两个 RFC 读法在共同接受处边界相同；作为消息读方共同接受唯一 | 全部 Profile 对 |
| `TSCand.compose_safe`、`TSCand.rfc_backend_safe` | 写出类落在后端忠实闭包内即不走私；合规写出接 RFC 后端安全 | — |
| `TSCand.dev_is_pair`、`TSCand.dev_refuted` | 偏差后端的系统就是配对系统；nginx 前端接 CL.0 偏差后端时安全谓词不成立 | 已有见证 |
| `TSCand.brw_safe`、`TSCand.brw_of_pair` | 浏览器的允许请求序列上，后端读出转发序列的前缀；配对安全推出浏览器系统安全 | 后端只对 POST 之外的方法忽略正文；`br_ok`；允许的非 Cors fetch |
| `TSCand.time_safe`、`TSCand.h2_safe`、`TSCand.resp_safe`、`TSCand.tda_safe` | Expect 时机、HTTP/2 降级、响应经代理、TD-α 语言对各自的安全定理 | 服务器不跳过最终响应；按数据长度写 Content-Length；序列化闸门；GuarR |
| `TSCand.sd_t1`、`TSCand.tdb_t1`、`TSCand.tda_t1` | SD 载体、TD-β、TD-α 与 T1 的对应 | D1 的合法执行 |
| `TSCand.tda_v1_safe` | TD-α v1.0 判定为 Guaranteed 时，得到 L_alpha 上的 GuarR 与原生 SysSafe | `decideAlpha` 的证据 |
| `TSCand.sigma_nonuniform` | SD_Σ 不是常值 | — |

## 评价接口 TD-Σ v0.2（TDS41–TDS50）

见 [`td-sigma-v0.2.md`](td-sigma-v0.2.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSEval.D1.d1_blind`、`TSEval.Pair.prefix_blind` | 哪些成员适用只由哪些事实给出决定 | — |
| `TSEval.D1.d1_sound`、`TSEval.D1.d1_answer`、`TSEval.D1.d1_no_conflict` | D1 评价族的四个成员可靠；回答为真；没有冲突 | 事实是值加证明 |
| `TSEval.Pair.prefix_sound`、`TSEval.Pair.prefix_answer`、`TSEval.Pair.prefix_no_conflict` | 两跳评价族的两个成员可靠；回答为真；没有冲突 | 同上 |
| `TSEval.D1.skip2_out`、`TSEval.D1.close4_out`、`TSEval.D1.bare_out` | 记录上的确定回答；没有事实时不适用 | JDDomain 的示例执行 |
| `TSEval.D1.close4_sd_undecided`、`TSEval.D1.system_undecided` | 成员适用而沉默：证据不足时未决 | 只有 MSD；或 TD-α 未判为 Guaranteed |
| `TSEval.D1.system_out` | 没有执行记录时，TD-α v1.0 的 Guaranteed 判定回答两个目标都不发生 | decideAlpha 为 Guaranteed |
| `TSEval.Pair.rfc_pair_out`、`TSEval.Pair.cl0_pair_out` | 两跳问题的两个方向：RFC 后端不可能，cl0_all 偏差后端可能 | — |

## 输出记录 TD-Σ v0.3（TDS51–TDS54）

见 [`td-sigma-v0.3.md`](td-sigma-v0.3.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSOut.legalb_spec`、`TSOut.Out.explain_exec_refuses` | 合法性可判定；执行入口恰好拒绝不合法的输入 | — |
| `TSOut.Out.step_said`、`TSOut.Out.step_complete`、`TSOut.Out.sd_not_kept` | 记录中的每一个回答都是成员真正说的话；MT1、MTDB、MTDA 的回答都进入记录，MSD 的不进入 | — |
| `TSOut.Out.explain_correct`、`TSOut.Out.explain_iff` | 计算出的判断就是 TSEval.D1 的结果；从不是冲突 | — |
| `TSOut.Out.v_exec_no_sys`、`TSOut.Out.v_sys_no_rec`、`TSOut.Out.exec_sys_consistent` | 执行判断与系统判断分开计算，两者都回答时相同；`TSOut.Out.exec_without_sys`：一个回答、另一个未决是可能的 | — |
| `TSOut.Out.out_skip2` 等九个实例 | 原始输入上的完整记录 | `out_system` 等需要 decideAlpha 的判定 |

## 独立证据 TD-Σ v0.4（TDS66、TDS69）

见 [`td-sigma-v0.4.md`](td-sigma-v0.4.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSIV.reads_legal`、`TSIV.reads_explained` | 读方的接受连成合法的 D1 读记录，执行入口接受它 | 每次接受消耗字节；写方首尾相接写完整条流 |
| `TSIV.reads_bytes` | 第 i 条读 (s, m, c) 是流上从第 s 个字节起的接受，剩下第 c 个字节起的输入 | `Leaves`（没有它时不成立：`TSIV.jump_legal_not_bytes`） |
| `TSIV.reads_unique` | 同一输入上的两份完整记录相同 | `Settled`（只用到它蕴含的 `Determined`） |
| `TSIV.reads_scope` | `Reads` 的记录读完整个输入 | — |
| `TSET.exec_verdict`、`TSET.verdict_pairs` | 合法执行上的判断是 MT1 的回答，只看写方报文和读的 (s, m) | 执行合法 |
| `TSIV.reads_no_skip` | 这样的记录中每条读都停在消耗的末尾 | — |
| `TSIV.one_two_messages`、`TSIV.one_one_message` | 同一份读记录，写方边界不同，答案相反 | — |

## 同一内核的 IV 对应 TD-Σ v0.5（TDS72、TDS73）

见 [`td-sigma-v0.5.md`](td-sigma-v0.5.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSIVLink.chain` | 有 Leaves、Consumes、Settled 的读方：接受链与字节对应、唯一，执行入口的判断是 MT1 的回答 | 接受链读到流的末尾；写方边界 |
| `TSIVLink.ngx_chain` | 同上，nginx 的读方 | Calls；固定配置；IV 的可信前提 |
| `TSIVLink.hap_chain` | 同上，HAProxy 的读方 | IncOk、QuietOk；QuietReports |
| `TSIV.consumes_reads` | 有 Consumes 时接受链就是 Reads 记录 | — |

## 历史解释报告 TD-Σ v0.6（TD-L2-I）

见 [`td-sigma-v0.6.md`](td-sigma-v0.6.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSL2.cl0_iff_skip`、`TSL2.cl0_iff_skip_sp` | nginx 转发 Kettle 载荷后，后端读出 POST（无内容）与 GET /evil 当且仅当它跳过这一请求的内容，否则读出带内容的一条 POST | 一条连接、一条转发请求、strict |
| `TSL2.skip_is_cl0` | 跳过这一请求内容的读法，等于把 Content-Length 读成 0 | 载荷 |
| `TSL2.w_cl_valid`、`TSL2.kw_valid_sp` | 客户端请求与转发请求都是一条 strict 请求 | 载荷 |
| `TSL2Link.cl0_c` | 上述结论在规格 `SpecUpstream.bufs` 为这一输入算出的字节上成立；C 代码写出这些字节靠外部 VST 合同 | 输入对应、NGX_OK、部分正确性；接到读方还要 MI3-P1 与传输 |
| `TSL2Link.joint_model` | 全部条件在模型中同时成立的一个见证 | 模型层，不是一次 C 执行 |

## 解释方法的复用 TD-L2-II-A

见 [`td-sigma-l2-ii-a.md`](td-sigma-l2-ii-a.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSL2X.get_iff_skip` | 带任意内容偏差的一跳，读出无内容的 GET 并留下内容，当且仅当它跳过这一请求的内容 | 固定载荷、strict |
| `TSL2X.get_rfc_all` | 所有接受这一 GET 载荷的 RFC Profile 都读出内容、不留剩余 | 固定载荷 |
| `TSL2X.h2_progressive` | 逐步转发的 HTTP/2 前端发现消息不合法时内容已转发，后端读出两条请求；截到声明长度后只读出一条 | 固定消息、lenient |

## 评价方法修订 TD-L2-R1

见 [`td-sigma-l2-r1.md`](td-sigma-l2-r1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSL2R.skip_sd` | 跳过 v0.6 那一请求内容的任何偏差，使（nginx 前端、该后端、strict）不满足 SD | 偏差 d 跳过 POST /x 的内容 |
| `TSL2R.sd_contrast` | 同一前端下，RFC 后端满足 SD，这样的 d 不满足 | 同上 |

## 共同陈述 TD-L2-II-B

见 [`td-sigma-l2-ii-b.md`](td-sigma-l2-ii-b.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSL2B.excess_refutes` | 读方从一组写出读出的请求多于写出的条数，则这一写方类与后端不满足 `Refine.NoSmuggle` | 写出属于该类 |
| `TSL2B.l21_excess`、`l22_excess`、`l23_excess`、`l24_excess` | 四个见证在 `CompStream.mstream` 上读出两条，对照（有的话）读出一条 | 固定实例 |
| `TSL2B.l24_shape` | 只含 L2-4 见证写出的类与 nginx 后端不满足 NoSmuggle | 固定写出 |

## 候选冻结说明 TD-L2-II-D

见 [`td-sigma-l2-ii-d.md`](td-sigma-l2-ii-d.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSL2D.l22_profiles` | 在固定输入及两种消息 Profile 与两种读方 Profile 的四种组合下，Excess 与 Exact 两项观察均保持成立 | 固定消息 |
| `TSL2D.l22_tprofiles` | 同一消息上，连接字段不加 `Connection: close` 的全部转换 Profile 下两项观察都成立 | 固定消息 |
| `TSL2D.l22_close` | 一个固定配置（`p_strict`、`strict`、连接字段改为 close 的 `t_base`）上 Excess 不成立 | 固定消息、固定配置 |
| `TSL2D.ngx_fwd_part_unused` | 缓冲开启时 nginx 写方不用 part 参数 | 无 |

## 具体实现验证 IV-II-B2（IV31–IV40）

见 [`iv-v4.md`](iv-v4.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SpecTarget.target_total`、`SpecTarget.target_det` | 请求行解析成功时，指针标出唯一的 target | 解析函数返回 `NGX_OK` |
| `SpecTarget.target_hist`、`SpecTarget.target_delimited` | target 等于解析器在 target 状态读过的字节，恰好是两个分隔符之间的极大区间 | 同上 |
| `SpecTarget.target_caller` | 经过多次读取与缓冲区移动，结论不变 | 调用方状态机 `LStar` |
| `IVNgxTarget.target_contract`、`IVNgxTarget.target_graph` | 指针标出的 target 就是 `t_target` | 解析函数返回 `NGX_OK` |
| `IVNgxTarget.origin_uri`、`IVNgxTarget.absolute_uri`、`IVNgxTarget.target_uri_of` | origin-form 的 URI 等于 target；absolute-form 的 URI 严格短于 target；两者都是 `uri_of` 作用于 target | 对应的形式；`target_uri_of` 不含 authority-form |
| `IVNgxTarget.accepted_form`、`IVNgxTarget.accepted_target` | 被接受的请求有 target，并且不是 authority-form | `c_req` 接受 |
| `SemTarget.c_target`、`TargetLink.c_target_of` | 从 VST 后置条件的五个字段读出的 target 满足合同 | — |
| `SemTarget.c_target_total` | 返回 `NGX_OK` 的调用留下这样的 target | 从新请求的初始状态开始的调用；缓冲区不绕过地址空间末尾（`buf_ok`） |
| `IVNgxTarget.local_contracts_t`、`IVNgxTargetConn.conn_profile_t`、`IVNgxTargetPES.nh_pes_t`、`TargetLink.conn_profile_ct` | 局部合同、连接级 Profile 与双实现 PES 结论，头部处理、target 与关闭都来自程序一侧 | Host 检查与 `process_request_header` 的合同、处理函数的剩余合同、原有环境前提 |

## 具体实现验证 IV-II-B3（IV41–IV50）

见 [`iv-v5.md`](iv-v5.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SpecHostCheck.host_seg`、`SpecHostCheck.hostp_total` | Host 的两个指针为空或标出请求行之内的一段；检查有回答 | 解析函数返回 `NGX_OK`；后者还要求被调函数有回答 |
| `IVNgxHost.host_contract`、`IVNgxHost.host_graph` | 指针区间上的检查满足 Host 合同，恰好是 `c_host_ok` 的图 | 被调函数的合同；后者还要求解析成功、被调函数有回答 |
| `IVNgxHost.host_reference` | 检查的回答等于参考读者从 method 与 target 取出的 Host 的校验结果 | 参考读者读完请求行 |
| `IVNgxHost.handler_refines` | Host 处理函数接受的恰好是 `NgxReq.handle` 接受的行 | 环境没有中止（内存、虚拟服务器） |
| `IVNgxHost.accepted_hosts`、`IVNgxHost.line_host_wins`、`IVNgxHost.header_host_else` | 被接受的请求中两处 Host 都合法，头部至多一个；请求行的 Host 优先决定服务器名 | `ngx_req` 接受；对应的 Host 存在 |
| `IVNgxHost.two_hosts` | 两处名字不同的请求被接受 | 见证 |
| `Verif_process_host.body_ngx_http_process_host` | `ngx_http_process_host` 满足六种结局的合同 | 被调函数的合同 |
| `SemHost.check_contract`、`HostLink.host_line_of`、`SemHost.host_line_total` | 从 VST 合同读出的请求行检查满足 Host 合同；解析器接受的每一行都有回答 | — |
| `SemHost.host_call`、`HostLink.hand_contract_ch` | Host 处理函数的合同，以及只剩两个处理函数前提的头部处理合同 | 后者：其余两个处理函数的合同、散列表的内容 |
| `HostLink.local_contracts_ch`、`HostLink.conn_profile_ch`、`IVNgxHostPES.nh_pes_s` | 局部合同、连接级 Profile 与双实现 PES 结论，四个关系都来自程序一侧 | `process_request_header` 的合同、处理函数的剩余合同、原有环境前提 |

## 具体实现验证 IV-II-B4（IV51–IV60）

见 [`iv-v6.md`](iv-v6.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SpecPrhCall.seen_spec`、`SpecPrhCall.prh_contract` | 模型在两个输入上的回答，对连接模型读取的部分相同；调用关系满足合同时，`PrhP` 在函数模型的图之内 | 输入由 `Rep` 联系；环境条件 `Env` |
| `SpecPrhCall.env_server`、`SpecPrhCall.env_connect`、`SemPrh.env_failure` | 环境条件不能省略：失败时结果可以与模型不同 | 反例与失败情形 |
| `IVNgxPrh.at_rep`、`IVNgxPrh.handed_over` | 处理函数留下的状态，给出 `process_request_header` 的模型输入 | 内存与处理函数的状态一致（`AtHeaders`） |
| `Verif_ua.body_ngx_http_process_user_agent`、`Verif_proxy.body_ngx_http_process_proxy_connection` | 两个处理函数的函数体证明 | 被调函数的合同 |
| `SemPrh.prh_call`、`PrhLink.prh_contract_c`、`PrhLink.prh_total_m` | 从 VST 合同读出的头部整理结果满足合同；连接模型的每个输入都有回答 | 后者：方法码与版本在 64 位范围内 |
| `SemPrh.last_two`、`PrhLink.hand_contract_all`、`PrhLink.hand_total_all` | 六个处理函数都从 VST 合同读出的头部处理合同；每个行列表都有回答 | 前两项中的后者：散列表的内容；最后一项：每个值不以空格结尾 |
| `PrhLink.local_contracts_all`、`PrhLink.conn_profile_all` | 五个局部合同同时实例化，以及由此得到的连接级 Profile 结论 | 散列表的内容；后者另有原有环境前提 |
| `IVNgxPrhPES.nh_pes_p` | 双实现 PES 结论，nginx 的五个局部关系都在接口之后 | 五个接口、原有环境前提 |

## 具体实现验证 IV-II-C1（IV61–IV70）

见 [`iv-v7.md`](iv-v7.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IVNgxObs.idec_obs`、`IVNgxObsConn.step_obs`、`IVNgxObsConn.run_obs` | 连接模型的决策、步骤与运行只依赖头部整理结果的返回值、`content_length_n` 与 `chunked` | 两个关系的回答在这三项上相同 |
| `IVNgxAgent.value_clean`、`IVNgxState.caller_lines` | 头部调用者保存的每个值不以空格结尾，也不含 NUL | 从请求行之后的初始状态出发 |
| `IVNgxState.run_at_headers`、`IVNgxState.run_prh`、`IVNgxState.run_state_rep` | 头部整理与关闭判定的输入条件由前面的阶段推出 | 处理函数与头部整理的合同 |
| `IVNgxState.joint_local`、`IVNgxState.joint_refines`、`IVNgxState.joint_idec` | 同一份状态上五个关系同时有回答；每条运行的结局等于参考决策；与三个调用者的运行合为连接模型的一次决策 | 单次调用的合同 |
| `IVNgxState.joint_exists`、`IVNgxState.joint_accepts` | 解析器接受的行有这样的运行；参考读者接受时有接受的运行 | 每个调用有回答 |
| `StateMem.plain_state`、`StateMem.conn_state`、`StateMem.ua_state`、`StateMem2.unique_state`、`StateMem2.proxy_state`、`StateMem2.host_state` | 六个处理函数在整块共享内存上的合同 | `ua_state`：值不以空格结尾；`host_state`：环境失败时返回 `NGX_ERROR` |
| `StateLine.line_to_state` | 请求行函数交给头部读取的请求，保存这一行的解析结果，Host 检查用的是同一份 | 一次解析调用读完这一行 |
| `SemLink.new_state`、`SemLink.lines_state`、`SemLink.first_value`、`SemLink.prh_to_close` | 阶段之间传递的字段，从合同的前后置条件读出 | — |
| `StateLink.joint_refines_c`、`StateLink.joint_exists_c` | 联合精化与联合存在性，取程序的关系 | 散列表的内容；后者另需字节与长度条件、每个值不以空格结尾 |

## 具体实现验证 IV-II-C2-A（IV71–IV80）

见 [`iv-v8.md`](iv-v8.md)。前六行所在的文件不加载参考解析器、连接模型、Profile v3、SD 与 PES。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IVNgxSemRun.run_is_fun`、`IVNgxSemRun.run_exists` | 一个请求的联合运行等于函数 `sem_fun` 的值；解析器接受的每一行都有运行 | 单次调用的合同 `Calls`；后者另需每次调用有回答、配置有值 |
| `IVNgxSemObs.obs_state`、`IVNgxSemObs.accepted_request` | 观察是请求行与头部行的函数；被接受的请求满足 Host、正文分界、CONNECT、TRACE 的条件 | 单次调用的合同 |
| `IVNgxSemRun.run_det`、`IVNgxSemObs.result_det` | 两次 `JRun` 的观察相同，与服务器名的长度无关；不是 `WRun` 在任意流上的确定性 | 查找虚拟服务器只能成功，`allow_connect` 的值唯一；请求行、头部行、正文与剩余字节相同；单次调用的合同 |
| `IVNgxReqState.jrun_mono`、`IVNgxSemObs.connect_configured` | 更窄的配置或服务器名规则只减少运行；同一个 CONNECT 请求，默认配置下总以 405 拒绝，打开 `allow_connect` 后总被接受 | 后者：函数模型上的例子 |
| `IVNgxSemObs.wire_example` | 一个带正文的请求从字节流运行到接受，后面留有下一个请求的字节 | 函数模型上的例子 |
| `SemLink.calls_c`、`SemLink.run_is_fun_c`、`SemLink.obs_state_c`、`SemLink.run_exists_c` | 上述定理取从 VST 合同与 Clight 执行读出的关系 | 散列表的内容；最后一项另需字节与长度条件、每个值不以空格结尾 |
| `IVNgxState.target_of_calls`、`IVNgxState.wire_idec`、`StateLink.wire_idec_c` | `WRun` 的结局 `RsAcc` 是连接模型的决策，也是参考解析器的回答 | 默认配置；单次调用的合同；`bytes_ok w` 且 `blen w ≤ MAXOFF - 9`；不含 HTTP/0.9 |

## 具体实现验证 IV-II-C2-B（IV81–IV90）

见 [`iv-v9.md`](iv-v9.md)。这些文件不加载参考解析器、连接模型、Profile v3、SD 与 PES。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IVNgxCallerRun.caller_refines`、`SemCaller.caller_refines_c` | 调用者的每次完整运行都对应同一条流上的一次 `WRun`，结局与程序状态一致 | 没有被外部打断，不是格式错误的 chunked 正文；字节流；被接受的行有 target。后者另需散列表的内容 |
| `IVNgxCallerRun.line_continuity`、`IVNgxCallerRun.lobs_continuity`、`IVNgxCallerRun.host_continuity`、`IVNgxCallerRun.target_continuity` | 任意多次读取与移动之后，请求的指针指向流中同样的字节 | 请求从缓冲区起点开始 |
| `IVNgxCallerRun.caller_order` | 调用顺序只有一种，每个已保存的头部行恰好一次 | — |
| `IVNgxCallerRun.prh_input`、`IVNgxCallerRun.body_source`、`IVNgxCallerRun.close_source` | 头部整理、正文与关闭判定的输入是流与头部行的函数 | 处理函数、查表与关闭判定的合同 |
| `IVNgxCallerRun.head_cases`、`IVNgxCallerRun.caller_progress` | 解析器的回答没有遗漏；没有结束的调用者总有下一步，或在等待正文 | 后者：下一个被调函数有回答 |
| `SemCaller.line_steps`、`SemCaller.head_steps` | 请求行与头部循环的 VST 合同的每次运行都是调用者的运行 | 新请求；处理函数的回答；`allow_underscores` 关闭、`ignore_invalid_headers` 打开 |

## 具体实现验证 IV-II-FINAL（IV-F20–IV-F27）

见 [`iv-final.md`](iv-final.md)。这些文件不加载参考解析器、连接模型、Profile v3、SD 与 PES。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IVNgxCallerRun.cut_where`、`IVNgxCallerRun.done_outcome` | 没有结局的结束只发生在 `may_cut` 允许的位置；`Done` 恰好是正常完成与协议拒绝，格式错误的 chunked 正文除外 | — |
| `IVNgxCallerRun.cut_line_waits` | 因读取失败或缓冲区上限在请求行中结束时，解析器在全部已读字节上没有回答 | 还没有调用任何函数 |
| `SemCaller.line_sure`、`SemCaller.head_sure`、`SemCaller.empty_not_cut` | 合同中正常完成、交接或拒绝的请求，不会被记成没有结局的结束 | 请求行或头部循环的 VST 合同 |
| `SemCaller.loop_order` | 每个保存的行在自己的一轮处理；结束循环的一轮是最后一轮；头部整理至多调用一次，在最后一轮 | 只有头部循环的合同 |
| `SemCaller.handled_lines` | 全部头部行依次经过处理函数，有拒绝时循环在拒绝处结束 | 处理函数的回答 `Handled` |
| `SemCaller.contracts_refine` | 请求行与头部循环的合同的运行合为一次调用者运行；`Done` 时有结局一致的 `WRun` | 两个合同的连接 `HRel`；`Handled`；散列表的内容；`allow_underscores` 关闭、`ignore_invalid_headers` 打开 |

## 具体实现验证 IV-III-A（IV91–IV100）

见 [`iv-hap-v1.md`](iv-hap-v1.md)。前五行的文件不加载 fv-http 的任何其他部分。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Verif_clen.clen_post_ret`、`HapClen.clen_ret_ok`、`HapClen.clen_scan_shape`、`HapClen.clen_ret_det` | `http_parse_cont_len_header` 接受的值是空白、一个不超过 64 位且没有前导零的十进制数、空白；写出的长度就是这个数；返回码唯一，成功时长度与数字串也唯一 | 值的长度至少为 1；`http_harden` 为 1；部分正确性 |
| `Verif_line.line_post_ret`、`HapChunk.size_ret_ok`、`HapChunk.size_line_own` | size 行的返回值是这一行的长度，大小小于 2^52，结果只由这一行决定 | 连续内存；部分正确性 |
| `HapObs.hrun_account`、`HapObs.hrun_done` | 收到的字节按顺序消费或仍在缓冲区；结束的请求由头部段与三种正文之一组成 | 后者：头部与 trailer 阶段满足 `StagesOk` |
| `HapObs.hrun_result` | 同一字节流上两次结束的运行消费与交出的都相同，与到达方式和每次交出的大小无关 | `StagesOk` |
| `HapObs.hrun_err_final`、`HapObs.stage_err_keeps`、`HapObs.hrun_streamed`、`HapWit.wit_err` | 出错之后没有下一步，已交给流的内容不收回；正文出错时流可以已经开始 | — |
| `HapCandFns.size_line_cand`、`HapCandFns.clen_call_cand` | 实现语义的两个函数就是手写模型的 `chunk_line` 与 `cl_parse` | — |
| `IVHapCand.cand_ok`、`IVHapCand.run_hap_req`、`IVHapCand.cand_witness` | 手写模型的头部与 trailer 阶段满足 `StagesOk`；其上每次结束的运行都是 `hap_req` 的一次接受，各部分与剩余字节相同；有这样的运行 | C 的头部与 trailer 阶段就是这两个读法，没有证明（H8f、H8k3） |

## 具体实现验证 IV-III-B1（IV101–IV110）

见 [`iv-hap-v2.md`](iv-hap-v2.md)。这些文件不加载 fv-http 的参考解析器、手写模型与候选。不修改任何冻结定义。`mcfg_ok` 是关于字段值解析函数的三条性质（H8k1）。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MachStage.mach_ok` | `h1_headers_to_hdr_list` 的标签机，读成头部阶段与 trailer 阶段，满足 `StagesOk`；头部之后的检查可以是任意函数 | `mcfg_ok` |
| `MachStage.mach_total`、`MachStage.mach_fun` | 每个缓冲区恰好有一个结果：完成、等待或错误 | 前者：`mcfg_ok`。不是 C 函数终止 |
| `MachStage.body_head` | 从 `http_msg_rqbefore` 开始，C 代码到达标签机的结局 `f` 所描述的 `return`；阶段结果是 `f` 的投影，后处理（H8f）不在结论内；返回时的缓冲区见 `MachBuf.body_fields` | H8e 的前提；`mcfg_ok`；全新的调用 |
| `MachObs.mach_result`、`MachObs.mach_finished` | `HapObs` 关于结束的运行的定理在这两个阶段上成立 | `mcfg_ok` |
| `MachWit.wit_cfg`、`MachWit.mach_run` | 前提可以同时成立；分三段到达的带 trailer 的 chunked 请求有结束的运行 | 语义实例的见证：字段值解析与后处理都是为见证写的，不是 C 函数 |
| `HapObs.hstage_progress`、`HapObs.hstage_kind` | 没有结束也没有出错时有下一次调用；等待、出错、继续三者互斥 | `StageTotal`；`StageFun` |
| `HapWit.mute_ok`、`HapWit.mute_empty` | 从不给出结果的阶段也满足 `StagesOk`，所以覆盖性要单独证明 | — |

## 具体实现验证 IV-III-B2（IV111–IV120）

见 [`iv-hap-v3.md`](iv-hap-v3.md)。这些文件不加载 fv-http 的参考解析器、手写模型与候选。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Verif_data.body_parse_msg_data` | `h1_parse_msg_data` 的一次调用是 `HStage` 的有限步；写回的状态与剩余长度是这几步的，`body_len` 是累计长度模 2^64。成功时返回的字节数与交付的正文也是这几步的；错误时返回 0，真实交付不作承诺；缓冲区上限时返回 0，正文不变 | 六个被调函数的规范（H8k8）；请求的定长或 chunked 正文；部分正确性 |
| `Verif_chunks.body_parse_msg_chunks`、`Verif_chunk.body_parse_chunk` | 多个 chunk、单个 chunk 的同样结论 | 同上 |
| `Verif_size.body_parse_chunk_size`、`Verif_buf.body_crlf` | 在可以回绕的缓冲区上，size 行与 CRLF 的返回值满足 `SizeRet`、`CrlfRet` | 前者：`b_slow_realign_ofs` 的规范 |
| `HapBodyObs.run_ready`、`HapBodyObs.run_fits`、`BodyObs.data_pre` | 正文合同对请求的要求由此前的运行推出 | `StagesOk`、`HeadFit` |
| `BodyObs.data_run`、`BodyObs.data_done` | 调用之后仍是同一请求的运行，字节账目与不变式保持，错误是最终的；读完时交付的内容就是正文 | 同上 |
| `MachObs.mach_fit`、`MachObs.mach_ready` | 头部标签机不会同时留下定长与 chunked 标志，数值放得进 C 的字段 | `mcfg_ok`（H8k1） |
| `BodyObs.ends_ok`、`BodyObs.ends_err`、`BodyObs.ends_limit` | 三种结束各有实例 | 语义实例，头部阶段是为见证写的 |

## HTTP 标准安全性 HS-I（HS01–HS10）

见 [`hs-v1.md`](hs-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSMain.hs_no_iff`、`HSMain.hs_no_of_boundary` | 对任意研究域与观察映射，NO 等价于非 YES；每个合规执行有 `ChainBoundary` 时为 NO | — |
| `HSDomain.allowed_on_write`、`HSDomain.reader_faithful` | 合规写入后接任意字节，`Allowed` 的任何接受在写入末尾停下并取出写入的请求；合规读方是忠实读方 | 写入满足 `qw_ok` |
| `HSDomain.spec_reader_compliant` | RFC 读法选择都是合规读方 | `ws_colon = false` |
| `HSDomain.pi_reader_is_run`、`HSDomain.pi_can_violate` | 观察映射只读执行本身；对不合规读方会报告 `BoundaryViolation` | 反例为具体实例 |
| `HSDomain.pi_boundary`、`HSDomain.pi_no_violation` | 合规一跳满足 `HopSI` 与 `Exclusive`，没有 `BoundaryViolation` | 写方 `qw_ok`，读方接受在 `Allowed` 内 |
| `HSMain.hs_h1_boundary`、`HSMain.hs_h1_no`、`HSMain.hs_h1_not_yes` | H1-v1 域上每个合规执行有 `ChainBoundary`，答案为 NO | H1-v1 域 |
| `HSMain.hs_h1_nonvacuous` | 两跳、每跳两条请求（一条 chunked）的合规执行，读方取出两条且无走私 | 具体实例 |
| `HSMain.hs_h1_reduction`、`HSMain.qw_selfdelim`、`HSMain.hs_h1_no_gen` | 任意发送方类满足 `SelfDelim` 与非空时为 NO（充分条件，逆命题未证）；H1-v1 写方满足 | `SelfDelim`、非空 |

## HTTP 标准安全性 HS-II-A（HS11–HS20）

见 [`hs-ii-a-v1.md`](hs-ii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSSend.selfdelim_of_req` | 某个 RFC profile 以正确的剩余字节读回每个写入时，写方类满足 `SelfDelim` | — |
| `HSSend.xchunks_roundtrip`、`HSSend.rfc_sends_roundtrip` | 按 RFC 文法写出的 chunked 内容与整个 H1-v2 写入被读回，剩余字节恰好是后缀 | `RfcSends` |
| `HSSend.rfc_sends_allowed`、`HSSend.rfc_sends_accept_unique` | `Allowed` 接受每个 H1-v2 写入；每个接受读出写入的请求并停在写入末尾 | `RfcSends` |
| `HSSend.xw_ext_strict_rejects` | 严格读法对 `gzip, chunked` 的写入回复 501 | 具体实例 |
| `HSSend.rfc_sends_selfdelim`、`HSSend.rfc_sends_nonempty`、`HSSend.hs_h1v2_no`、`HSSend.hs_h1v2_not_yes` | H1-v2 域上的 `SelfDelim`、非空与 NO | H1-v2 域 |
| `HSSend.of_qw_bytes`、`HSSend.of_xw_sends`、`HSSend.of_qw_sends`、`HSSend.h1v1_bytes_in_h1v2` | H1-v1 与 OWS 中间层在 H1-v2 内，字节不变 | — |
| `HSSend.h1v2_strictly_larger`、`HSSend.h1v2_bytes_strictly_larger` | H1-v2 作为结构化发送方域、也作为字节语言严格更大 | 具体实例 |
| `HSSend.hs_h1v2c_nonvacuous` | 只用 chunked、含块长 `002`、扩展、last-chunk `00`、带 OWS 的 Host 与 trailer 的两跳合规执行，严格读法取出两条且无走私 | 具体实例 |
| `HSSend.hs_h1v2x_nonvacuous` | 同上但声明 `gzip, chunked`：分帧层见证，内容不是 gzip 数据 | 具体实例 |

## HTTP 标准安全性 HS-II-B（HS21–HS30）

见 [`hs-ii-b-v1.md`](hs-ii-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSSpec.field_line_split`、`HSSpec.lines_fields` | 字段行在首个冒号处切开，得到的字段对满足 `xfield_ok`，重新序列化就是原行 | 行匹配 `field_line` |
| `HSSpec.hdline_inj`、`HSSpec.hdlines_inj` | 不含 LF、以 CRLF 结束的行终点唯一；到第一个空行为止的各行唯一确定 | 各行非空且不含 LF |
| `HSSpec.size_ext_split`、`HSSpec.cbody_unique` | 块长行的切分唯一；chunked 正文的内容、trailer 与终点唯一 | `CBody` |
| `HSSpec.spec_sends_covered` | 每个规范发送方报文都是 H1-v2（`RfcSends`）的写入，字节相同 | `SpecSends` |
| `HSSpec.rfc_reads_frames` | 强义务 `RfcReads` 蕴含只在给定输入集上要求、且不绑定正文表示的弱义务 `RfcFramesOn` | `RfcReads` |
| `HSSpec.spec_end_framed`、`HSSpec.spec_end` | 满足 RFC 分帧义务的接收方在规范报文后接任意字节时，每次接受都在报文末尾停下 | `SpecSends`、`RfcFramesOn` |
| `HSSpec.hs_reduction_reader` | 写入非空、接收方空输入不取请求且在写入末尾停下时，该域上为 NO（不经过 `Allowed`） | 三条前提 |
| `HSSpec.hs_h1v3_no`、`hs_h1v3_not_yes` | H1-v3 域（规范发送方 × 义务接收方）上的 NO | H1-v3 域 |
| `HSSpec.hs_h1v3_nonvacuous` | 两跳、每跳两条 GET 的合规执行，接收方取出两条且无走私 | 具体实例 |

## HTTP 标准安全性 HS-II-C（HS31–HS40）

见 [`hs-ii-c-v1.md`](hs-ii-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSRecv.spec_sends_frames`、`HSRecv.frames_not_sends` | 每条规范发送方报文满足分帧前提 `SpecFrames`；反之不然，所以该前提严格更弱 | `SpecSends` / 具体实例 |
| `HSRecv.frames_end` | 只凭分帧前提：满足义务的接收方每次接受都在报文末尾停下 | `SpecFrames`、`FramedAccept` |
| `HSRecv.frames_framed` | 发送方自己的分帧就是一份停在报文末尾的分帧见证 | `SpecFrames` |
| `HSRecv.frames_on_iff` | 在一类合规报文流上，分帧义务等价于「空输入不取请求且每次接受停在报文末尾」 | 该类流都满足 `SpecFrames` |
| `HSRecv.rfc_reads_boundary` | 强义务蕴含规范报文流上的边界正确性 | `RfcReads` |
| `HSRecv.wire_body_not_content` | chunked 报文的线上字节不是这组字段的 §6.3 正文内容 | 具体实例 |
| `HSRecv.be_spec_frames`、`HSRecv.be_spec_lenient_frames` | `Spec.Profile` 描述的接收方族里每个成员都满足义务，容错选择任意 | `ws_colon` 为假，发送方域为 `SpecSends` |
| `HSRecv.frames_on_antitone`、`HSRecv.frames_on_frames_sends` | 分帧义务对发送方类反单调：发送方类越大，接收方类越小 | — |
| `HSRecv.lenient_accepts_lf` | `be_spec lenient_req` 接受三行都以裸 LF 结束的报文，`be_spec strict` 不接受 | 计算判定 |
| `HSRecv.msg_cl_sends`、`HSRecv.msg_ch_sends`、`HSRecv.hs_h1v3_nonvacuous_spec` | 按 Content-Length 与按 chunked 分帧的两条规范报文；接收方是 `be_spec lenient_req` 的两跳执行取出两条且无走私 | 具体实例 |
| `HSRecv.hs_h1v4_no`、`hs_h1v4_not_yes`、`hs_h1v4_nonvacuous` | H1-v4 域（发送方只需 `SpecFrames`）上的 NO 与非空性 | H1-v4 域 |

## 具体实现验证 IV-III-C1（IV121–IV130）

见 [`iv-hap-v4.md`](iv-hap-v4.md)。这些文件不加载 fv-http 的参考解析器、手写模型与候选。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MachBuf.head_return`、`MachBuf.body_fields` | 首次头部调用返回时，C 的缓冲区就是标签机的缓冲区；完成时，顺着 C 的指针读到的字段就是阶段结果的，调用者提供了起始行结构时起始行也是 | H8e 的前提；`mcfg_ok`；请求的首次调用；等待与错误时只有缓冲区内容 |
| `HapInc.inc_account`、`HapIncObs.inc_run`、`HapIncObs.inc_done_history` | 头部分多次调用读完的请求，是 `HapRun` 从完成时的缓冲区开始的一次运行；缓冲区与输入一样长，从保存的位置起相同 | `IncOk` |
| `MachInc.mach_inc_ok` | 标签机的首次调用、等待、恢复与重新解析满足 `IncOk`；完成的调用是对当前缓冲区的完整解析 | `mcfg_ok`；C 的恢复路径就是 `mcall`（H8k5） |
| `MachCatch.mach_quiet_ok`、`MachCatch.mach_catchup`、`MachCatch.mach_wait_not_done` | 等待前没有改写时，恢复调用完成当且仅当一次调用完成，结果相同 | 同上；`Quiet` |
| `HapIncObs.quiet_result` | 这样的两个结束的请求，结果与到达方式无关 | `IncOk`、`QuietOk`；`Quiet` |
| `MachCatch.mcall_total`、`MachCatch.mcall_fun` | 每次调用恰好有一个结果 | `mcfg_ok`；状态与缓冲区满足 `minvar`。不是 C 函数终止 |
| `MachCnt.HW_cnt`、`MachCatch.mcall_cnt` | 结果不依赖所有请求共用的加固计数器 | `mcfg_ok`、`ccs_cnt`（H8k1） |
| `MachIncWit.delayed`、`MachIncWit.not_prompt` | 一次调用拒绝时，恢复调用可以仍在等待 | 语义实例的见证 |
| `MachIncWit.conn_twice`、`MachIncWit.rewritten` | Connection 的改写不是幂等的；分段到达时交付的字段值可以与一次到达时不同 | 见证；Connection 解析是手工转写 |

## HTTP 标准安全性 HS-III-A（HS41–HS50）

见 [`hs-iii-a-v1.md`](hs-iii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSExec.be_spec_prefix_stable` | 形式化的接收方族满足流式接受稳定性：接受之后追加字节不改变结果 | — |
| `HSExec.x_boundary` | 执行的每个可达状态上，消费掉的字节恰好是发送方的前 k 条报文，接受位置恰好是累积边界的前 k 项 | 发送方报文都在域内，接收方满足 `XReader`（分帧义务 + `PrefixStable`） |
| `HSExec.hop_firstn_boundary` | 严格递增的累积边界取前 k 项时，载体上的 `HopSI` 与 `Exclusive` 成立 | 边界严格递增 |
| `HSExec.xpi_boundary` | 每个可达状态的观察满足 `HopSI` 与 `Exclusive` | 同 `x_boundary`，且每条报文非空 |
| `HSExec.hs_exec_reduction`、`HSExec.hs_h1v5_no`、`HSExec.hs_h1v5_not_yes` | 任意发送方类（报文非空）上执行域的 NO；H1-v5（规范发送方）上的 NO | 执行域成员资格 |
| `HSExec.hs_h1v5_nonvacuous` | 两跳、每跳一条 Content-Length 与一条 chunked 请求、接收方是 `be_spec lenient_req` 的执行在域内，每跳取出两条且无走私 | 具体实例 |
| `HSExec.x_read_at` | 在分帧义务下，对已到达字节的任何一次接受恰好消费当前这条报文 | 发送方报文在域内，`BoundaryOn` |
| `HSExec.x_reads_reachable`、`HSExec.x_full_reach` | 「写完整条流再逐条读」的状态可达；对最宽容的 RFC 解析器无需额外假设 | `XReader`，且接收方在每条报文起点接受 |
| `HSExec.be_spec_lenient_accepts` | 最宽容的 RFC 解析器接受任何规范报文加任意后缀，并停在报文末尾 | `SpecSends` |
| `HSExec.xpi_can_violate`、`HSExec.be_half_not_reader` | 每五个字节接受一次的接收方在可达状态上使 `HopSI` 不成立；它违反分帧义务 | 具体实例 |
| `HSExec.xreader_needs_prefix_stable` | 存在满足分帧义务、违反 `PrefixStable` 的接收方，它在可达状态上产生边界违例：只有分帧义务不足以得到动态安全性（必要性未证） | 具体实例 |

## 具体实现验证 IV-III-C2（IV131–IV140）

见 [`iv-hap-v5.md`](iv-hap-v5.md)。这些文件不加载 fv-http 的参考解析器、手写模型与候选。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapDemuxSem.demux_sem` | 调用者的任意有限运行，都有一个只用收到的字节陈述的请求结果与它一致 | `IncOk`、撤销规则；调用者的定义从 C 代码读出（H8k4） |
| `HapDemuxSem.demux_done` | 报告完成的请求由头部段与正文组成，之后的字节留在缓冲区 | 同上；头部段按完成时的缓冲区陈述 |
| `HapDemuxSem.call_next`、`HapDemuxSem.call_decr` | 处在调用中的状态总有一个正常的下一步，且最多五步返回；不排除同一状态也允许资源退出 | 另需 `HeadFit`、阶段调用有结果。不是 C 函数终止 |
| `HapDemuxSem.step_ground` | 调用中的每一步由状态或阶段的回答决定，除了六种抽象退出（空间不足、无法创建 stream） | 没有前提 |
| `HapDemuxSem.end_cause`、`HapDemuxSem.end_final` | 完成、拒绝、资源限制、环境中断、无法创建 stream 各有原因，并且是最终的 | 前者没有前提；后者同 `demux_sem` |
| `HapDemuxSem.demux_same` | 等待时没有改写、没有撤销的两次完成的运行，收到的字节相容时，起始行、字段、标志、正文、trailer 相同；不含剩余字节 | `IncOk`、`QuietOk` |
| `DemuxObs.demux_body_pre`、`DemuxObs.demux_body_step` | 运行到正文时 C 合同的前置条件成立，合同的三种结束各是调用者的一步 | H8k8；调用前的内存 `Holds`、`clean`，以及缓冲区已满的两个条件 `FULL`、`WAIT`（H8k4） |
| `MachDemux.mach_demux`、`MachDemux.mach_comes_back` | 以上结论在标签机上成立 | `mcfg_ok`（H8k1）；恢复调用另需 H8k5 |
| `MachDemux.call_fresh` | 从起点开始的头部调用是对缓冲区的一次完整解析 | `mcfg_ok` |
| `MachDemux.run_ok`、`MachDemux.run_refused`、`MachDemux.run_limited`、`MachDemux.run_cut`、`MachDemux.run_no_stream`、`MachDemux.run_undone` | 完整运行、其余四种结束、撤销后重新解析，各有实例 | 语义实例的见证 |

## HTTP 标准安全性 HS-III-B（HS51–HS60）

见 [`hs-iii-b-v1.md`](hs-iii-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSLife.frames_prefix_unique`、`HSLife.complete_prefix_eq` | 完整请求前缀无关：一条完整请求不是另一条的真前缀；同一段字节上的两条完整请求相等 | `SpecFrames` |
| `HSLife.commit_at_message` | 消费了一条完整请求的提交，消费的就是发送方的下一条请求 | 域内报文都完整分帧 |
| `HSLife.y_ends_only_commit`、`HSLife.y_commit_ends` | 只有提交事件改变读方观察；每次提交恰好新增一条读方报文 | — |
| `HSLife.commits_complete_boundary_on_arrivals` | 同输入域、同接收方表示下，新义务给出边界性质（不是无限定的蕴含） | 函数式接收方，输入是 `Arrival` |
| `HSLife.y_boundary` | 每个可达状态已提交的边界恰好是发送方累积边界的前 k 项 | 发送方报文完整分帧且非空，接收方满足 `CommitsComplete`（不需要 `PrefixStable`、不需要无状态或确定） |
| `HSLife.xlen_xfull`、`HSLife.xfull_next`、`HSLife.xfull_spec` | 写出 n 字节时完整写出的报文条数的刻画 | — |
| `HSLife.ypi_boundary`、`HSLife.hs_life_reduction`、`HSLife.hs_h1v6_no`、`HSLife.hs_h1v6_not_yes` | 可达状态的观察满足 `HopSI` 与 `Exclusive`；H1-v6 域上的 NO | 域成员资格 |
| `HSLife.hs_h1v6_nonvacuous` | 两跳、每跳一条 Content-Length 与一条 chunked 请求的执行在 H1-v6 内，每跳取出两条且无走私 | 具体实例 |
| `HSLife.prefix_rest_stable`、`HSLife.be_wobbly_rest_stable`、`HSLife.be_wobbly_not_prefix_stable` | 边界论证只需要剩余字节稳定；该削弱是严格的 | 具体实例 |
| `HSLife.commits_complete_of_backend`、`HSLife.reader_commits_complete`、`HSLife.rd_count_complete`、`HSLife.be_spec_commits_complete` | 提交动作与某个 backend 一致的带状态接收方满足新义务；形式化接收方族（含带计数器的版本）在域内 | `BoundaryOn` 与 `RestStable`，`ws_colon` 为假 |
| `HSLife.h1v6_strictly_wider` | 存在满足新义务却不在 `HSExec.XReader` 内的接收方：H1-v6 的接收方类严格更宽 | 具体实例 |
| `HSLife.x_to_y`、`HSLife.x_in_h1v6` | H1-v5 的每条执行连同观察嵌入 H1-v6 | H1-v5 域 |
| `HSLife.y_partial_write_safe`、`HSLife.ypi_can_violate`、`HSLife.rd_eager_not_complete` | 半条报文在路上不算违例；三字节就提交的接收方在可达状态上使 `HopSI` 不成立并违反义务 | 具体实例 |

## 具体实现验证 IV-III-FINAL（IV141–IV150）

见 [`iv-hap-final.md`](iv-hap-final.md)。这些文件不加载 fv-http 的参考解析器、手写模型与候选。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapFinal.reports_history` | 解析完成的请求所在的缓冲区，由哪些接收、等待与撤销得到（`HPoint`）；相同后缀的起点由这段历史决定 | `IncOk`、撤销规则；调用者的定义（H8k4） |
| `HapFinal.reports_returned`、`HapFinal.quiet_returned` | 有运行解析完成一个请求，当且仅当有运行带着它返回。这里比较的是存在的运行，不是说手上这次运行一定返回 | 同上 |
| `HapFinal.reports_buffer`、`HapFinal.reports_rest` | 解析完成的请求从一个与输入等长的缓冲区读出，从某个位置起两者相同；消息的结尾不早于该位置时，剩余字节就是输入的末尾 | `IncOk`、撤销规则；调用者的定义（H8k4） |
| `HapFinal.quiet_exact` | 没有改写与撤销时，输入就是头部段、正文、剩余字节依次相接 | 另需 `QuietOk` |
| `HapFinal.quiet_same` | 这样的两次运行，输入相容时请求相同，并停在同一个字节 | 同上；两次都完成 |
| `MachFinal.mach_reports`、`MachFinal.mach_history`、`MachFinal.mach_returned`、`MachFinal.mach_quiet_exact`、`MachFinal.mach_quiet_same` | 以上结论在标签机上成立 | `mcfg_ok`（H8k1）；恢复调用另需 H8k5 |
| `MachFinal.in_one`、`MachFinal.in_pieces` | 同一个 chunked 请求一次与分三次到达，结果相同 | 语义实例的见证 |
| `MachFinal.reported_not_returned` | 解析已完成，但这次调用因无法创建 stream 而没有成功返回 | 语义实例的见证 |
| `MachFinal.counted`、`MachFinal.no_body`、`MachFinal.body_refused`、`MachFinal.trailer_refused`、`MachFinal.body_limited` | 定长与无正文的请求，正文与 trailer 的拒绝，正文的资源限制 | 语义实例的见证 |

## HTTP 标准安全性 HS-III-C（HS61–HS70）

见 [`hs-iii-c-v1.md`](hs-iii-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSConn.ClaimsComplete`、`HSConn.ConsumesClaim`、`HSConn.ConsumesClaimOn` | 归属义务（归于一条已收到请求的字节是一条完整规范请求且是已到达字节的前缀）与逻辑消费义务（消费量等于归属长度；全局形式与限定到 `Arrival P` 的形式）的定义 | 定义 |
| `HSConn.consumes_claim_on`、`HSConn.z_compliant_on` | 全局消费义务是限定形式的特例；H1-v7 ⊆ H1-v7On | — |
| `HSConn.claims_commits_complete_on`、`HSConn.claims_commits_complete` | 两条义务合起来推出 HS-III-B 的提交义务 `HSLife.CommitsComplete` | (A)、(B)（后者只需在 `Arrival P` 的输入上成立） |
| `HSConn.claim_without_consume_violates` | (A) 单独不够：归属正确却多消费一个字节的接收方可达的状态使 `HopSI` 不成立 | 具体实例 |
| `HSConn.z_ord`、`HSConn.xfull_mono` | 写入、交付、消费三个游标的序关系是归纳不变量；写方观察随字节数单调 | — |
| `HSConn.z_to_y`、`HSConn.z_boundary_on`、`HSConn.z_boundary` | H1-v7 的每条可达执行是 H1-v6 的执行；每个可达状态已提交的边界恰好是发送方累积边界的前 k 项 | 发送方报文完整分帧且非空，(A)、(B) |
| `HSConn.xs_take_firstn`、`HSConn.z_consumed_exact` | 已逻辑消费的字节恰好是前 k 条完整请求的拼接，未消费的恰好是其余请求的拼接（`z_pos` 是逻辑消费位置，与实现的物理读指针的对应是 HS-O14） | 同上 |
| `HSConn.zpi_reads`、`HSConn.zpi_boundary_on`、`HSConn.zpi_boundary` | 读方报文条数恒等于提交次数；可达状态的观察满足 `HopSI` 与 `Exclusive` | 同上 |
| `HSConn.hs_conn_reduction_on`、`HSConn.hs_conn_reduction`、`HSConn.hs_h1v7_on_no`、`HSConn.hs_h1v7_on_not_yes`、`HSConn.hs_h1v7_no`、`HSConn.hs_h1v7_not_yes` | H1-v7 与更宽的 H1-v7On 域上的 NO | 域成员资格 |
| `HSConn.zr_of_backend_claims`、`HSConn.zr_of_backend_consumes` | 形式化接收方族在 H1-v7 域内（归属与消费都取 backend 实际消费的字节） | `BoundaryOn` 与 `RestStable` |
| `HSConn.hs_h1v7_nonvacuous` | 两跳、每跳一条 Content-Length 与一条 chunked 请求、写入与交付分两步的执行在 H1-v7 内，每跳取出两条且无走私 | 具体实例 |

## 具体实现验证 IV-V-A（IV161–IV170）

见 [`iv-v-a.md`](iv-v-a.md)。文件在 `implementations/interfaces/`，由 `scripts/check-iv-clients.sh` 编译，不加载 fv-http。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IVConsume.ngx_consumes` | nginx 接受带头部的请求后，剩余字节严格短于输入 | 没有前提；HTTP/0.9 见 `ngx_line09` |
| `IVConsume.hap_consumes`、`IVConsume.hap_quiet_consumes` | HAProxy 解析完成的请求同样如此，含改写与撤销 | `IncOk`；前者另需撤销规则 |
| `IVSettled.hstar_hrun`、`IVSettled.body_fun` | 头部行、头部段的结尾、三种正文的内容与结尾，都是字节流的函数 | 头部段读完；正文读完 |
| `IVSettled.accepted_reading`、`IVSettled.reading_fun` | 每个接受的请求就是它的字节流的读法 `Reading`，读法至多一个 | 单次调用的合同 `Calls`；延长后的流仍由字节组成 |
| `IVSettled.ngx_settled` | 相容输入上的两次接受，观察与正文相同，停在同一个字节 | `Calls` |
| `IVSettled.ngx_settled_models` | 函数模型上，对每个固定的配置成立 | 头部处理函数的表 `RunTable` |

## HTTP 标准安全性 HS-III-D（HS71–HS80）

见 [`hs-iii-d-v1.md`](hs-iii-d-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSCons.c_ord` | 已逻辑消费 ≤ 已物理读取 ≤ 已交付 ≤ 已写出 ≤ 流长度 | 可达，接收方无义务 |
| `HSCons.framing_gives_obligations` | 提交与消费由分帧函数给出的接收方满足 HS-III-C 的归属义务与消费义务 | `BoundaryOn`、`RestStable`、报文非空 |
| `HSCons.c_to_z`、`HSCons.c_boundary` | H1-v8 的每条可达执行是 H1-v7 的执行；可达状态已提交的边界恰好是发送方累积边界的前 k 项 | 发送方报文完整分帧且非空，`BoundaryOn`、`RestStable` |
| `HSCons.c_consumed_exact`、`HSCons.cbuf_prefix`、`HSCons.cbuf_in_remaining` | 已逻辑消费的字节恰好是前 k 条完整请求的拼接，完整计划流中尚未消费的部分恰好是其余请求；当前缓冲区是它的一个前缀 | 同上 |
| `HSCons.c_commit_at_ends`、`HSCons.c_reuse_body_read` | 每次提交落在报文边界上；提交第 k+1 条前已把前 k 条（含正文）消费完且没有越界（关于提交的陈述，模型无响应事件与复用决策） | 同上 |
| `HSCons.c_closed_stuck` | 关闭之后任何一步都不再增加读方报文 | — |
| `HSCons.cpi_reads`、`HSCons.cpi_boundary` | 读方报文条数恒等于提交次数；可达状态的观察满足 `HopSI` 与 `Exclusive` | 同上 |
| `HSCons.hs_cons_reduction`、`HSCons.hs_h1v8_no`、`HSCons.hs_h1v8_not_yes` | H1-v8 域上的 NO | 域成员资格 |
| `HSCons.be_spec_h1v8` | 形式化接收方族满足 H1-v8 的两条分帧条件 | `ws_colon` 为假 |
| `HSCons.c_ahead_safe` | 缓冲区里完整躺着第二条请求、只提交了一条的可达状态，观察安全且读方报文恰好一条 | 具体实例 |
| `HSCons.hs_h1v8_nonvacuous` | 写完、交付完、全部读入、提交两次的执行在 H1-v8 内，每跳取出两条且无走私 | 具体实例 |

## 具体实现验证 IV-V-B（IV171–IV180）

见 [`iv-v-b.md`](iv-v-b.md)。`SpecUpstream` 在 `implementations/nginx/model/`，不加载 fv-http；`Verif_pcr_writer` 在 `ngx_http_proxy_create_request-proof` 单元中。不修改 IV 1.0 的定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Verif_pcr_writer.body_pcr_writer` | 函数返回 `NGX_OK` 时，`u->request_bufs` 处的缓冲区链是组装好的请求：头部，后接请求体的各个缓冲区 | `body_pcr` 的前提；调用者拥有请求体的字节，每个在 [0,255] 内，数据从 `start` 开始 |
| `Verif_pcr_writer.req_chain_bytes`、`Verif_pcr_writer.bytes_at_exact` | 链中每个数都在 [0,255] 内；范围内的列表由内存表示唯一确定 | 头部的范围由 `body_pcr` 的前提推出，请求体的是合同前提 |
| `Verif_pcr_writer.reinit_data` | 重试时把 `pos` 设回 `start`，得到原来的缓冲区 | 数据从 `start` 开始 |
| `SpecUpstream.w1`、`SpecUpstream.w1_bounds` | 连接上的字节是完整请求首尾相接，每段非空，最后至多一个没有写完；写成区间 | `Sends`（MI3-P1）；组装结果来自成功的组装 |
| `SpecUpstream.w1_all` | 区间恰好覆盖整条流 | 同上；每次尝试都写完 |
| `SpecUpstream.ustar_sends` | 从源码读出的发送机器，每条连接都满足 MI3-P1 | 机器与 C 一致靠人工审查 |
| `SpecUpstream.next_needed`、`SpecUpstream.length_free` | 去掉 MI3-P1 的第三部分，分段不成立；分段不涉及声明长度 | 见证 |

## 具体实现验证 IV-VI-A（IV181–IV190）

见 [`iv-vi-a.md`](iv-vi-a.md)。文件在 `implementations/conformance/`，实现语义与 HF 都不加载它。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxHF.enc_dec` | 接受的请求的每一部分，C 的整数与 HF 的字节互相转换没有损失 | 单次调用的合同 `Calls`；输入短于约 2^63 字节 |
| `NgxHF.request_same`、`NgxHF.control_same`、`NgxHF.fields_same`、`NgxHF.body_same` | HF 读出 `q` 且 nginx 接受时，方法、target、版本、正文、保留的字段经空白规范化后（名、值、次序）与 `q` 相同，剩余字节相同 | 同上；HF 的 Profile 在 `Reader` 中 |
| `NgxHF.message_same` | RFC 9110 §6 的抽象消息对应：控制数据（目标 URI 由 HF 的 `target_of` 重建）、版本、正文、保留的字段名上的值 | 同上 |
| `NgxHF.plain_same`、`NgxHF.first_same` | 是同一个 HF 请求，在每个服务器环境中是同一个消息 | 同上；没有 trailer，字段名只含字母、数字与连字符；后者限于第一个子域与 `strict` |
| `NgxHF.client_means` | 客户端为一个 URI 发出的请求，nginx 得到的消息就是客户端的意思 | `Calls`；`Sends`、`ser_ok` |
| `HapHF.hap_same`、`HapHF.hap_message`、`HapHF.hap_plain_same`、`HapHF.hap_client_means` | HAProxy 的对应结论，字段限于它不改写的 | `HeadReads`（对标签机已证，IV-VII-A）；`IncOk`、`QuietOk`；没有改写与撤销，没有 Transfer-Encoding，恰好一个 Host，不是 CONNECT；头部不超过 2^31 - 1 字节 |
| `NgxHFWitness.get_witness`、`NgxHFWitness.post_witness`、`HapHFWitness.get_witness`、`HapHFWitness.post_witness` | 前提同时成立的具体请求 | 模型内的见证；HAProxy 的头部阶段取参考模型 |
| `NgxHFWitness.drops_name`、`NgxHFWitness.keeps_tab`、`NgxHFWitness.accepts_more` | 字段名的限制与去掉空白都不能省；有 nginx 接受而 `Req` 读不出的输入 | 见证 |

## 具体实现验证 IV-VI-B（IV191–IV200）

见 [`iv-vi-b.md`](iv-vi-b.md)。文件在 `implementations/lifecycle/`，别的文件都不加载它。不修改任何冻结定义，不添加事件。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxLife.step_reads`、`NgxLife.scan_in`、`NgxLife.scan_mono` | 每一步只在末尾追加已收到的字节；`b->pos` 在流中的位置不越界、不后退 | 无 |
| `NgxLife.accept_parts` | 接受时，收到的字节是头部段、正文、后续字节；后续字节是下一个请求的开头 | 无 |
| `NgxLife.handed_at`、`NgxLife.accepted_handed`、`NgxLife.handed_body` | 处理程序在正文之前被调用；接受的请求都交给过它 | 无 |
| `NgxLife.refused_no_end` | 其他结局没有结束位置，也没有下一步 | 无 |
| `HapLife.step_deletes`、`HapLife.deleted`、`HapLife.deleted_used` | 收到的等于删除的加缓冲区里的；两次调用之间，删除的等于各阶段用掉的 | `IncOk` 与撤销条件；后者限于请求进行中或已读完 |
| `HapLife.owned_history`、`HapLife.past_content`、`HapLife.owned` | 收到的字节是用掉的后接未使用的；改写范围 `m` 来自等待与撤销的历史 | 同上；从 `m` 起与原始输入相同 |
| `HapLife.deleted_history`、`HapLife.deleted_quiet` | 留在缓冲区里的就是原始输入去掉前 `n` 个字节；没有改写时，删除的就是用掉的，内容相同 | 调用之外、离开头部之后；前者限于 `m <= n` |
| `HapLife.refuse_keeps`、`HapLife.complete_keeps`、`HapLife.peer_end_keeps` | 拒绝不删除字节；读完之后只删除已用的；对端关闭不改变字节 | 无，或 `IncOk` |
| `HapLife.complete_first`、`HapLife.stream_created` | 读完发生在调用返回之前；流只在返回时创建 | 无 |
| `LifeHS.ngx_sim`、`LifeHS.ngx_reach`、`LifeHS.hap_reach` | 调用者的步骤或状态是 HS 的执行 | 接受时 HS 的读关系也读出同一末尾 |
| `LifeHS.ngx_client` | 首个请求读取完成时，恰好一次提交，区间是客户端的请求，满足 `ProcOrigin` | `Calls`；`ser_ok`；输入短于约 2^63 字节 |
| `LifeHS.hap_client` | HAProxy 的对应结论 | 另需 `HeadReads`（对标签机已证，IV-VII-A）；没有改写与撤销，没有 Transfer-Encoding，不是 CONNECT |
| `LifeWit.handed_not_read`、`LifeWit.stream_before_body`、`LifeWit.complete_no_stream`、`LifeWit.refused_buffer` | 上述事件确实会分开 | 模型内的见证 |
| `LifeWit.ngx_committed`、`LifeWit.hap_committed` | 客户端定理的前提同时成立 | 同上；HAProxy 的头部阶段取参考模型 |

## 具体实现验证 IV-VI-C（IV201–IV210）

见 [`iv-vi-c.md`](iv-vi-c.md)。文件在 `implementations/lifecycle/`。不修改任何冻结定义，不添加步骤。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxReuse.keep_handed`、`NgxReuse.keep_ends` | 决定保持连接的请求都交给过处理程序；它结束时不一定被接受 | 无 |
| `NgxReuse.reuse_input`、`NgxReuse.two_runs` | 第二个请求的输入是连接的字节去掉第一个请求；两个都是单请求的运行 | `Reuse`（没有证明） |
| `HapReuse.next_input`、`HapReuse.next_input_quiet` | HAProxy 的同一结论，前者写明改写范围 | `IncOk` 与撤销条件；第二次运行从剩下的缓冲区开始 |
| `ConnHS.own_writes`、`ConnHS.two_sources` | 每个提交区间恰好是一次写入时 `ProcOrigin` 成立；两次提交的来源不同 | 写入不为空 |
| `ConnHS.reuse_silent` | 复用在 HS 中没有动作 | `Reuse`；映射的结果 |
| `ConnHS.ngx_two` | 两个请求的内容、消费位置、两次提交与 `ProcOrigin` | `Reuse`、`Calls`；`ser_ok`；输入短于约 2^63 字节 |
| `ConnHS.hap_two`、`ConnHS.hap_two_stream` | HAProxy 的对应结论；后者由总输入推出第二次输入的内容 | `HReuse`、`HeadReads`、`QuietOk`；没有改写与撤销，没有 Transfer-Encoding，不是 CONNECT；两个请求都完整收到。去掉 `HReuse` 的版本见 IV-VII-A |
| `ConnWit.two_requests`、`ConnWit.kept_unfinished` | 前提同时成立的两个请求；决定保持但没有下一个请求的运行 | 模型内的见证；HAProxy 的头部阶段取参考模型 |

## 具体实现验证 IV-VI-D1（IV211–IV220）

见 [`iv-vi-d1.md`](iv-vi-d1.md)。文件在 `implementations/lifecycle/`。不修改任何冻结定义，不添加步骤。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxEntry.sim_step`、`NgxEntry.entry_refines` | 从 `b->pos` 处开始的请求，逐步对应从缓冲区开头开始的请求 | 新请求的字段是初值 |
| `NgxEntry.srel_got` | 已读的字节只差前面的 `K` | 无 |
| `NgxEntry.shows_same`、`NgxEntry.entry_shows` | 结束时显示的结果相同 | 流由 0 到 255 的字节组成 |
| `NgxEntry.entry_line` | C 合同给出的请求行循环是这样的运行；结果码、版本与停止的字节相同 | `run_headers_stream` 形式的步骤 |
| `NgxEntry.srv_unread` | 调用者语义中，换一个 `headers_in.server` 的初值仍有对应的运行；不涉及 C 程序实际读哪些内存 | 无 |
| `NgxEntry.two_in`、`ConnHS.ngx_two_in` | 两个请求的结论，复用条件较弱 | `ReuseIn`（没有证明）；后者另需 `Calls`、`ser_ok`、`Short` |
| `ConnWit.two_inside` | 满足 `ReuseIn` 而不满足 `Reuse` 的两个请求 | 模型内的见证 |

## 具体实现验证 IV-VI-D2（IV221–IV230）

见 [`iv-vi-d2.md`](iv-vi-d2.md)。C 证明在 `implementations/nginx/proofs/ngx_http_create_request-proof/`，接回两个请求的部分在 `implementations/lifecycle/NgxInit.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `CreateRun.create_request_init`、`CreateRun.init_model` | `ngx_http_create_request` 返回 `NULL`，或返回一个字段为 `SpecRequestInit.new_request` 的请求 | `InitRun.Unit`、`ReqMem.Alloc`、`CreateRun.Entry`；固定的版本、配置与 ABI；调用已返回 |
| `InitWit.wit_run`、`InitWit.init_run_exact` | 确有一次执行返回请求；在这个程序上记录恰好是 `new_request` | 模型分配器 |
| `ClightExec.run_returns` | 解释器算出的执行是 CompCert 语义中的执行 | 没有 `switch`、`goto` 与内存中的局部变量 |
| `Verif_process_line_new.line_inv_new` | 新请求在任意偏移满足请求行循环的不变式 | `LineInit`；缓冲区、连接与事件的条件 |
| `NgxInit.init_fresh`、`NgxInit.reuse_init` | 初始字段满足 `Fresh`；由此得到 `ReuseIn` | `InitRep`、`IR_model`；剩余字节的交接、正常完成与保持连接仍是前提 |
| `NgxInit.two_init`、`ConnHS.ngx_two_init` | 两个请求的结论，字段来自 C 函数 | 同上；后者另需 `Calls`、`ser_ok`、`Short` |

## HTTP 标准安全性 HS-IV-A（HS81–HS90）

见 [`hs-iv-a-v1.md`](hs-iv-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSProto.proto_recv_lenient` | 把全部容错选择都打开（`ws_colon` 除外）的接收方在族内 | — |
| `HSProto.proto_framing` | 形式化 RFC 接收方族的成员满足 `BoundaryOn` 与 `RestStable` | 族成员资格（含 `ws_colon` 为假） |
| `HSProto.proto_in_h1v8` | 冻结协议域的每条执行都是 H1-v8 执行 | 域成员资格 |
| `HSProto.hs_proto_no`、`HSProto.hs_proto_not_yes` | 冻结协议执行域上的 NO，**定义里不含任何安全条件** | 域成员资格 |
| `HSProto.hs_proto_nonvacuous` | 两跳、每跳两条请求、全部读入后提交两次的执行在域内且无走私 | 具体实例 |
| `HSProto.be_half_not_boundary` | 每五字节切一刀的分帧函数违反分帧义务 | 具体实例 |
| `HSProto.cs_half_reach`、`HSProto.proto_model_permits_violation` | 同一执行模型里，违反分帧义务的分帧函数可达一个观察不满足 `HopSI` 的状态：模型本身不预设结论 | 具体实例 |

## 具体实现验证 IV-VI-D3（IV231–IV240）

见 [`iv-vi-d3.md`](iv-vi-d3.md)。C 证明在 `implementations/nginx/proofs/ngx_http_create_request-proof/`，接回两个请求的部分在 `implementations/lifecycle/NgxHand.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Handoff.keep_handoff` | `ngx_http_set_keepalive` 返回时，本次执行调用了 `ngx_http_close_connection` 且以它返回时的内存结束，或下一次解析读到恰好没有消费的字节与 `new_request` 的字段 | `InitRun.Unit`、`ReqMem.Alloc`、`KeepRun.Callees`、`Handoff.KeepEntry`；固定的版本、配置与 ABI；调用已返回 |
| `Handoff.hand_model` | 同一结论写成记录 `SpecHandoff.handed` | 已在 `HandRun` 中 |
| `KeepRun.pick_own`、`KeepRun.pick_large` | 普通缓冲区与大缓冲区路径都让新请求找到同一个缓冲区 | 各自的入口条件 |
| `CreateRun.create_runs` | `ngx_http_create_request` 返回的请求以选定的缓冲区为 `header_in`，调用者的其他区域不变 | `Unit`、`Alloc`、`Entry`、`Src` |
| `HandWit.hand_paths`、`HandWit.hand_run` | 两条路径各有一次执行，不经过 `ngx_http_close_connection` | 模型分配器与空的外部函数 |
| `NgxHand.hand_reuse`、`NgxHand.hand_whole` | 由交接得到 `ReuseInit`；前面的字节是同一个缓冲区中已消费的部分 | `HR_model`、`HandInit`（含 `Left`） |
| `NgxHand.two_hand`、`ConnHS.ngx_two_hand` | 两个请求的结论，初始字段与剩余字节都来自 C 函数 | `IR_model`、`HR_model`、`TwoHand`；后者另需 `Calls`、`ser_ok`、`Short` |

## 具体实现验证 IV-VI-D4（IV241–IV250）

见 [`iv-vi-d4.md`](iv-vi-d4.md)。C 证明与 IV-VI-D3 在同一个单元，接回两个请求的部分在 `implementations/lifecycle/NgxBody.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `BodyEnd.body_handoff` | 正文在 `header_in` 中时，`skipn k w_keep = skipn (h + Z.to_nat cl) w_parse` | `InitRun.Unit`、`ReqMem.Alloc`、`BodyRun.BodyFns`、`BodyEnd.BodyEntry`、`BodyEnd.Held`、`Handoff.KeepEntry`；调用已返回 |
| `BodyEnd.copy_handoff` | 正文在独立缓冲区中时，保持连接看到 `header_in` 的未读字节接上多读的字节 | `CopyRun.CopyFns`、`BodyEnd.CopyEntry` 代替 `BodyFns`、`BodyEntry`；返回值为 0 |
| `BodyEnd.body_next`、`BodyEnd.copy_next` | 接上 IV-VI-D3，直到下一次解析的入口；或者本次执行调用了 `ngx_http_close_connection` | 另加 `KeepRun.Callees` |
| `BodyEnd.unread_det` | 未读字节由内存唯一决定，可以比较不同的缓冲区 | — |
| `BodyWit.kept_run`、`BodyWit.copied_runs` | 正文 `abc` 的一次执行，三条复制路径的执行 | 模型分配器、逐字节的 `memcpy` 与空的外部函数 |
| `NgxBody.close_pos` | 非分块请求的结束位置是空行之后再加正文长度 | 调用者语义的运行 |
| `NgxBody.body_left` | 由两份合同推出 `NgxHand.Left` | `BR_model`、`CR_model`；`InPlace` 或 `Copied` |
| `NgxBody.two_body`、`ConnHS.ngx_two_body` | 两个请求的结论，不再以 `Left` 为前提 | `IR_model`、`BR_model`、`CR_model`、`TwoBody`；后者另需 `Calls`、`ser_ok`、`Short` |

## 具体实现验证 IV-VI-D5（IV251–IV260）

见 [`iv-vi-d5.md`](iv-vi-d5.md)。定理分在四处：`implementations/nginx/e2e/SemEntry.v`、`ngx_http_create_request-proof` 与 `ngx_http_process_request_line-proof` 两个单元、`implementations/lifecycle/NgxExit.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NextBuf.keep_buffer` | `ngx_http_set_keepalive` 返回后，缓冲区从 `start` 到 `last` 的字节、`pos` 与 `end` 不变；或者本次执行调用了 `ngx_http_close_connection` | `InitRun.Unit`、`ReqMem.Alloc`、`KeepRun.Callees`、`KeepBuf`；连接自己的缓冲区；调用已返回 |
| `Verif_process_line_new.line_inv_next` | 请求行循环的不变式在前一个请求结束处成立，输入是没有消费的字节 | `nextbuf_ok`、`AtEntry` |
| `SemEntry.line_exit_at` | 从任意起点，请求行循环的合同给出调用者的运行、`HeldLine` 与缓冲区对应 | `line_inv`、请求行循环的执行记录 |
| `SemEntry.buf_hrel`、`SemEntry.head_exit` | 头部循环的入口关系由请求行出口推出；空行处的字节与内存相同 | `SameReq`；头部循环的执行记录 |
| `SemEntry.entry_to_exit` | 以上合并，从请求行入口到空行 | 同上，新请求 `Fresh` |
| `NgxExit.prh_exit`、`SemEntry.entry_to_close` | 经过 `ngx_http_process_request_header` 的成功返回，到达正文入口 | `PCall` 的答案为 `NGX_OK`；正文入口的 `content_length_n` 等于该答案 |
| `NgxExit.exit_in_place`、`NgxExit.exit_ends` | 推出 `InPlace`：存在一条不再读取的完成运行，正文之后是下一个请求 | `kept_ok`、`kept_in`、`ExitAt` |
| `NgxExit.request_next` | 任意起点的请求对应单请求运行，下一个请求以同样形式开始 | 同上，`Fresh`、`InitRep` |
| `NgxExit.two_exit`、`ConnHS.ngx_two_exit` | 两个请求的条件性结论，不再以 `InPlace` 为前提；第一个请求从缓冲区开头开始 | `IR_model`、`BR_model`、`BR_in`、`TwoExit`；后者另需 `Calls`、`ser_ok`、`Short` |
| `BodyWit.buf_run`、`ExitWit.joined` | 起点 26、正文 `abc`、下一个请求起点 74 的见证；下一个请求没有读完，不是两个完整请求的 C 执行 | 模型程序；模型的调用关系 |

## 具体实现验证 IV-VI-D6（IV261–IV270）

见 [`iv-vi-d.md`](iv-vi-d.md)。定理在 `implementations/lifecycle/` 的 `NgxTwo.v`、`NgxTwoHS.v` 与 `TwoWit.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxTwoHS.ngx_two_requests` | 对每个给定的双请求执行，两个请求按 `Corresponds` 与客户端写出的对应（只比较 nginx 保留的字段），结束位置一致，HS 的两次提交各自恰好覆盖一次写出 | `TwoExec`、`TwoRepr`；三条 C 合同（`IRm`、`BRm`、`BRi`）；`Calls`、`ser_ok`、`Short` |
| `NgxTwoHS.ngx_two_requests_continuous` | 另外得到：两段输入在连接上首尾相接，第一段的剩余字节是第二段的初始输入，HS 连续 | 同上，另加 `NgxTwo.Continuous` |
| `NgxTwo.kept_answer` | 从正文入口到请求被接受，保持连接的回答只产生一次并保持不变 | 给定的运行 |
| `NgxTwo.request_here` | 从同一个正文入口存在一条不再读取的完成运行，其后就是下一请求的入口 | `kept_ok`、`kept_in`、`ExitAt`、`InitRep` |
| `TwoWit.two_exec`、`TwoWit.two_accepted` | 带正文 `abc` 的 `POST` 与其后的 `GET` 都被接受，连续执行版本的前提同时成立 | 被调函数是函数模型；C 一侧另由 `BodyWit.kept_run` 给出，不是贯穿两个请求的 C 执行 |

## 具体实现验证 IV-VI-E（IV271–IV280）

见 [`iv-vi-e.md`](iv-vi-e.md)。定理在 `implementations/lifecycle/` 的 `NgxTwoHF.v` 与 `HFWit.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxTwoHF.ngx_two_taken` | 给定的双请求执行对应一条 HF 服务器运行：字节逐状态到达，依次取走两个请求，剩余字节相同 | `TwoExec`、`TwoRepr`、`Continuous`；三条 C 合同；`Calls`、`ser_ok`、`Short`；`ReqPersists false q1`；`k_proxy d = false` |
| `NgxTwoHF.taken_requests` | HF 取走的请求、它们占用的字节，与 nginx 的接受位置和请求内容对应 | 上一条的结论，`TwoConform` |
| `NgxTwoHF.persists_goes_on` | 由 `ReqPersists` 得到 `MayGoOn` 的两个合取项 | `ser_ok` |
| `NgxTwoHF.persist_needed` | HF 服务器在一个请求之后还取走内容，则该请求允许连接保持 | 任意 `SRun` |
| `NgxTwoHF.ngx_two_taken_iff` | 其他前提固定时，存在对应的 HF 运行，当且仅当 `ReqPersists false q1` | 同 `ngx_two_taken`，去掉该条件 |
| `NgxTwoHF.taken_only` | HF 运行凡是取走的第 `i` 个请求，就是客户端的第 `i` 个，至多相差连续空格；不说明一定取走 | `ser_ok`；到达的字节不超出两个请求 |
| `HFWit.two_taken` | 带正文 `abc` 的 `POST` 与其后的 `GET` 满足全部前提 | 函数模型 |
| `HFWit.dev_exec`、`HFWit.dev_kept_open` | 两行 `Connection` 时 nginx 接受两个请求，HF 的服务器一旦取走第一个就不能继续 | 函数模型；C 记录为选取 |

## 具体实现验证 IV-VI-F（IV281–IV290）

见 [`iv-vi-f.md`](iv-vi-f.md)。定理在 `implementations/lifecycle/` 的 `NgxTwoSafe.v` 与 `SafeWit.v`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxTwoSafe.ngx_two_safe_drained` | 存在客户端写出两个请求的 `JRun`，它的观察等于 nginx 执行的观察，后者没有链式走私 | `NgxTwoHF.ngx_two_taken` 的前提；`c_persist c = true`；没有剩余输入 |
| `NgxTwoSafe.ngx_two_safe` | 同上，允许剩余输入 | `NgxTwoHF.ngx_two_taken` 的前提；一条覆盖全部到达字节的 HF 客户端运行 |
| `NgxTwoSafe.ngx_two_safe_direct` | nginx 执行的观察没有链式走私，不经过 HF | `NgxTwoHS.ngx_two_requests_continuous` 的前提；写方的前两段给定为 `ser q1`、`ser q2` |
| `NgxTwoSafe.accepted_written` | 与 nginx 两次接受对应的客户端请求均已完整写出 | `ngx_two_safe` 的结论 |
| `NgxTwoSafe.client_two_run` | HF 客户端写出两个请求的运行 | `ser_ok`、`ReqPersists false q1`、`c_persist c = true` |
| `NgxTwoSafe.joint` | 客户端与服务器各自的运行合成一条 `JRun` | 客户端尚未收到响应，写出覆盖到达 |
| `NgxTwoSafe.writers_same`、`NgxTwoSafe.readers_same` | HS 的写方与读方就是由文本和 nginx 接受位置得到的区间 | 前者只需客户端的文本；后者需要 IV-VI-D6 连续版本的前提 |
| `NgxTwoSafe.close_no_more` | 第二个请求说了 `close` 时，没有客户端运行能覆盖其后的字节 | `ser_ok` |
| `SafeWit.two_safe`、`SafeWit.ahead_safe` | 两层的前提都可以同时成立，后者有 5 个预读字节 | 函数模型 |
| `SafeWit.dev_safe` | IV-VI-E 的偏差执行没有 HF 对应，但观察没有走私 | 函数模型；C 记录为选取 |
| `SafeWit.obs_can_fail` | 这种形式的观察可以有链式走私 | 状态直接写出，不是运行到达的 |

## 具体实现验证 IV-VII-A、IV-VII-B（IV291–IV310）

见 [`iv-vii-a.md`](iv-vii-a.md)。定理在 `implementations/lifecycle/`、`implementations/haproxy/bridge/` 与 `implementations/haproxy/h1/bridge/`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapMany.hap_conn` | 任意多个请求：收到的字节、每个请求的内容、HS 的执行与 `ProcOrigin` | `IncOk`、`QuietOk`、`InitOk`、`HeadReads`；没有改写、没有 Transfer-Encoding、不是 CONNECT；最后一个请求已完成 |
| `ConnHS.hap_two_next` | 恰好两个请求的版本 | 同上 |
| `HapMany.conn_runs` | 每个请求是一次独立的运行，从前一个剩余的字节开始 | `InitOk` |
| `HapMany.conn_allowed`、`HapMode.goes_on`、`HapMode.stops` | 继续读取的必要条件；不满足时模型中没有 `Next` | `At`、`Next`；请求标志与响应部分以给定的 `History` 为条件；连接模式的函数模型 |
| `HapMode.stops_unsaid` | 模式可以变为关闭而响应没有说明 | 模式函数层的见证，不是连接执行 |
| `HeadMain.mach_reads`、`HeadInc.mach_inc_reads` | 标签机完成的头部调用与参考读法相同 | `mcfg_ok`、`CcRead`、`PostRead` |
| `HeadInc.mach_premises` | 标签机满足上层定理的四个阶段前提 | 同上 |
| `HeadCon.connect_differs` | 不排除 CONNECT 时该结论为假 | 函数模型 |
| `HapReuse.reuse_derived`、`HapNext.next_start` | 复用条件由代码路径推出；新请求恰好是初始状态加剩余字节 | `InitOk`、`At`、`Next` |
| `LifeHS.hap_whole`、`HapHF.hap_ahead` | 完成的请求已完整收到 | `HeadReads`、`QuietOk` |
| `ConnWit.HapC.posts_conn`、`ConnWit.HapC.two_posts`、`HeadTwo.two_on_machine` | 两个带正文的 POST，前提可以同时成立 | 函数模型 |

## 具体实现验证 IV-VII-C（IV311–IV330）

见 [`iv-vii-c.md`](iv-vii-c.md)。定理在 `implementations/lifecycle/`、`implementations/conformance/`、`implementations/haproxy/bridge/` 与 `implementations/haproxy/h1/bridge/`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapServer.hap_conform` | 任意多个请求：持久条件、内容、HF 的服务器运行、HS 的执行 | `HapServer.ConnM`、`IncOk`、`QuietOk`、`InitOk`、`HeadReads`、`HeadFlags`；没有改写、没有 Transfer-Encoding、不是 CONNECT；最后一个请求已完成 |
| `HapServer.kept_reqs_persist` | 后面还有请求的每个请求都满足 `ReqPersists`，对代理与非代理都成立 | 同上 |
| `HapServer.hap_server` | HF 的服务器运行；每个请求之后的位置与剩余字节相同 | 同上 |
| `HapServer.mode_histories`、`HapStream.tracked`、`HapStream.stream_history` | 每次复用都有连接模式的历史，其中恰好有一次请求自己的变化 | 流的标志等于各次写入的结果 |
| `HapHFConn.flags_persist`、`HapHFConn.kept_persists` | HAProxy 的保持条件等于 §9.3 的持久条件，HTTP/1.0 带 Transfer-Encoding 除外 | `HeadReads`、`HeadFlags` |
| `HapHFConn.kept_proxy`、`HapHFConn.old_client` | 对代理，恰好在 HTTP/1.1 及以上成立；HTTP/1.0 带 `keep-alive` 时请求侧判定的差异，不是一条复用的执行 | 后者是模型见证 |
| `HeadMain.mach_flags`、`HeadInc.mach_inc_flags`、`HeadWit.ref_flags` | 标签机的 `VER_11`、`CONN_CLO`、`CONN_KAL` 等于参考标志 | `mcfg_ok`、`CcRead`、`PostRead`；首次调用时两个标志为假 |
| `HapServerWit.three_requests` | 三个请求，含预读、等待期间到达的字节与最后的 `close` | 函数模型 |

## 具体实现验证 IV-VII-D（IV331–IV350）

见 [`iv-vii-d.md`](iv-vii-d.md)。定理在 `implementations/lifecycle/`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapSafe.hap_safe` | HAProxy 的观察等于一条 `JRun` 的观察，没有链式走私；完成的请求都已完整写出 | `HapServer.hap_conform` 的前提；`HapSafe.Wrote`、`ConnSafe.Client`；`us` 是该客户端已开始的文本（`ConnSafe.TextsOf`），合起来是已写出与待写出的字节；见到 FIN 时 `ConnSafe.Ended` |
| `HapSafe.hap_safe_texts` | 同上，客户端由定理给出 | 后续文本来自满足 `ser_ok` 的请求；有剩余输入时，除最后开始的请求外没有请求说 `close` |
| `HapSafe.hap_safe_direct` | 没有链式走私，不经过 HF | `HapSafe.Exe`、`IncOk`、`QuietOk`、`InitOk`、`HeadReads`；给定写方划分 |
| `HapSafe.reads_at` | 各读方恰好位于客户端各请求文本的位置 | 同上 |
| `HapSafe.log_conn`、`HapSafe.conn_log`、`HapSafe.log_connm`、`HapSafe.connm_log` | 执行记录与 `HapMany.Conn`、`HapServer.ConnM` 相同 | 无 |
| `HapSafe.no_client` | 最后一个请求说了 `close` 而仍有剩余输入时，没有客户端能覆盖 | `HapSafe.hap_safe` 对执行的前提 |
| `ConnSafe.joint`、`ConnSafe.client_covers`、`ConnSafe.close_no_more` | 与实现无关：两端运行的合成（允许 FIN），恰好写出给定字节的客户端，`close` 之后不再写 | 见报告 |
| `ConnSafe.obs_same`、`ConnSafe.places_safe`、`ConnSafe.persist_needed` | 与实现无关：观察的相等，给定位置的安全，持久条件的必要性 | 见报告 |
| `HapSafeWit.closed_safe`、`HapSafeWit.ahead_safe` | 含 FIN、含预读的见证 | 函数模型 |
| `HapSafeWit.mode_free` | 边界安全而不符合持久连接义务；`Conn` 不能推出 `ConnM` | 调用者语义中的执行 |
| `HapSafeWit.obs_can_fail` | 这种形式的观察可以有链式走私 | 状态直接写出，不是执行到达的 |

## 具体实现验证 IV-VIII-A（IV363–IV382）

见 [`iv-viii-a.md`](iv-viii-a.md)。函数模型 `HapHtx.D`、`HapEmit.W` 在 `implementations/haproxy/bridge/`，定理在 `implementations/lifecycle/`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapForward.forward` | 输出是一个满足 `ser_ok` 的请求，与客户端请求对应（`HapForward.FwdCorr`），严格语法恰好在输出末尾停下；没有满足 `ser_ok` 的请求能用 `ser` 写出它 | `ser_ok q`，不是 CONNECT，HAProxy 已读完，`HapForward.FlagsOf`，`HapHtx.D` 给出转发 |
| `HapForward.forward_octets` | 输出满足 `HFOctets.ReqOctets strict`，并且请求满足 `ser_ok`、与客户端请求对应 | 同上 |
| `HapForward.forward_held` | 同一结论，直接陈述在多路分解器的状态上：D 要么拒绝，要么转发 | `ser_ok q`，不是 CONNECT，运行已结束，`HapForward.FlagsOf`，目标以 `/` 或 `*` 开头，没有协议切换 |
| `HapForward.record_held` | 完成的状态给出 D 的输入，`body_len` 等于正文长度 | 运行已结束；长度部分另需没有分块编码 |
| `HapForward.client_record` | HAProxy 保存的字段列表恰好是 `index_all` 的结果，含次序 | `ser_ok q`，HAProxy 已读完 |
| `HapForward.decides` | 域内的请求不是被转发就是被拒绝 | 同 `HapForward.forward`，目标以 `/` 或 `*` 开头，没有协议切换 |
| `HapForward.fwd_connection`、`HapForward.fwd_upgrade`、`HapForward.fwd_kept` | 输出中 `Connection`、`Upgrade` 与保留字段的值和次序 | 函数模型；`HapForward.fwd_upgrade` 另需 `HapOutput.Good` |
| `HapOutput.w_bytes`、`HapOutput.w_request` | 完整输出的字节，以及它的读法 | `HapOutput.Good`、`HapOutput.Sound`（关于记录） |
| `HapOutput.written_prefix`、`HapOutput.written_whole`、`HapOutput.writes_all`、`HapOutput.no_error` | 部分输出是前缀，块用完时完整，可以写完，不会出错 | `HapEmit.W` 有定义 |
| `HapOutput.w_not_ser` | 输出不在 `ser` 的像里 | 同 `HapOutput.w_request` |
| `HapForwardWit.get_forward`、`HapForwardWit.post_forward`、`HapForwardWit.many_forward` | 无正文、定长正文、多字段的完整见证 | 函数阶段 |
| `HapForwardWit.length_lost`、`HapForwardWit.line_end_written` | 没有 `HapOutput.Good` 时，`HapEmit.W` 会丢掉正文，或把值中的换行原样写出 | 记录直接写出，不是执行到达的 |

## 具体实现验证 IV-VIII-B1（IV383–IV394）

见 [`iv-viii-b1.md`](iv-viii-b1.md)。`u` 是 `HFOctets.ReqOctets strict` 意义下的请求文本。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapNgx.hap_ngx_two` | HAProxy 的输出 `o1`、`o2` 原样由 nginx 连续读取：边界、内容对应、没有链式走私 | `HapNgx.Through`；连接上的字节是 `o1 ++ o2 ++ …`；nginx 的双请求执行前提 |
| `HapNgx.through_octets`、`HapNgx.through_not_ser` | 输出是合法文本，并且不等于任何 `ser q` | `HapNgx.Through` |
| `LifeHS.ngx_first_text`、`LifeHS.ngx_client_text` | nginx 停在 `u` 的末尾，内容对应，后续字节原样剩余 | nginx 接受了请求 |
| `ConnHS.ngx_two_text`、`ConnHS.ngx_two_in_text` | 两个文本的两次运行，第二次可以从缓冲区中间开始 | 同上 |
| `NgxTwoHS.ngx_two_texts`、`NgxTwoHS.ngx_two_texts_continuous` | 双请求执行的对应；`NgxTwo.Continuous` 时两次读取是同一段字节 | `NgxTwo.TwoExec`、`NgxTwo.TwoRepr` |
| `NgxTwoSafe.text_safe_direct` | 没有链式走私，其他写入任意 | 同上，`NgxTwo.Continuous` |
| `HapNgxWit.hap_ngx_joined` | 全部前提同时成立的一次执行 | 函数模型；正文结束时的记录直接写出 |

## 具体实现验证 IV-VIII-B2（IV395–IV412）

见 [`iv-viii-b2.md`](iv-viii-b2.md)。函数模型 `HapBack.bstep` 在 `implementations/haproxy/bridge/`，定理在 `implementations/lifecycle/`。所有结论都对从新连接开始的任意有限运行 `HapBack.brun` 成立。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapBackConn.hap_sent`、`HapBackConn.hap_put` | 发送的、进入缓冲区的字节是 `o1 ++ … ++ om ++ p`，`p` 是下一个文本的真前缀；每个文本合法并对应一个客户端请求 | `HapBackConn.Sourced` |
| `HapBackConn.hap_sent_two` | 至少两个请求完整被内核接受时，接受的字节是 `o1 ++ o2 ++ 后续` | 同上 |
| `HapBackConn.sent_arranged`、`HapBackConn.put_arranged` | 只有排列 | 每个消息有文本 |
| `HapBackConn.order` | 进入的字节 = 已发送 ++ 已丢弃 ++ 仍在缓冲区 | 同上 |
| `HapBackConn.put_whole` | 空闲时全部请求完整进入缓冲区；有流附着时它之前的请求完整进入缓冲区 | 同上 |
| `HapBackConn.fin_sent`、`HapBackConn.err_stops`、`HapBackConn.sent_grows` | 正常结束时全部发送；出错后不再发送；已发送的只增加 | `HapBackConn.fin_sent` 需要每个消息有文本 |
| `HapBackConn.received_arranged` | 服务器收到的字节有同样的排列 | 收到的是已发送字节的前缀（IV-O389） |
| `HapBackWit.two_and_part`、`HapBackWit.idle_unsent`、`HapBackWit.normal_end` | 两个完整请求加第三个的一部分；未被内核全部接受即可复用；正常结束而最后一个不完整 | 函数模型的运行 |
| `HapBackWit.unfinished_then_next` | 一个文本的真前缀后接另一个文本，不是排列 | 字节直接写出，不是运行到达的；不是某一项复用条件的必要性证明 |

## HTTP 标准安全性 HS-IV-B（HS91–HS100）

见 [`hs-iv-b-v1.md`](hs-iv-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSRel.rel_of_sound`、`HSRel.rel_of_complete`、`HSRel.rel_of_iff` | 一个 profile 的解析函数与它的规范关系在（提交的方法、边界）上逐点等价 | 无前提（`Main.spec_accept`、`Main.spec_complete`） |
| `HSRel.rel_rfc_iff` | `ws_colon` 为假的 profile 族的许可之并，等于最宽那个 profile 的解析函数 | 无前提（`Mono.Req_mono`） |
| `HSRel.rel_rfc_unique` | 任意两个 profile 的两次接受，方法相同、剩余字节相同 | 无前提（`Ambiguity.req_unique`，证明里不出现解析函数） |
| `HSRel.rel_rfc_boundary`、`HSRel.rel_rfc_empty` | 合规写入后接任意字节时，关系的接受都停在报文末尾；空输入不接受 | 发送方合规 |
| `HSRel.rel_ord` | 对**任意**关系，可达状态的四个位置有序 | 无（模型自带） |
| `HSRel.rreach_creach_iff`、`HSRel.robs_rexec_of` | 函数驱动的接收方在关系语义与 H1-v8 语义下可达状态相同，观察逐跳相等 | 无 |
| `HSRel.proto_rel_functional` | 准入之后的关系在「方法 + 剩余字节」上是偏函数 | `ProtoRel` |
| `HSRel.proto_in_rel`、`HSRel.rel_in_proto`、`HSRel.proto_exec_in_rel`、`HSRel.rel_exec_in_proto`、`HSRel.proto_rel_same_obs` | 关系域与 HS-IV-A 冻结域在执行级互相嵌入，观察集合相等（链长与各跳 SD 观察） | 域成员资格（含 `ws_colon` 为假） |
| `HSRel.hs_rel_no`、`HSRel.hs_rel_not_yes` | 关系域上的 NO，**准入条件里只有「每次提交都是协议关系允许的解析」** | 域成员资格 |
| `HSRel.hs_rel_nonvacuous` | 两跳、每跳两条请求、接收方就是整条关系的执行在域内且无走私 | 具体实例 |
| `HSRel.rel_excludes_be_half`、`HSRel.rel_model_permits_violation` | 每五字节切一刀的接收方装得进同一套语义并到达不安全观察，但不满足准入条件 | 具体实例 |

## 具体实现验证 IV-VIII-C（IV413–IV442）

见 [`iv-viii-c.md`](iv-viii-c.md)。执行域是 `HapToNgx.Hops`，来源绑定的前提是 `HapOrigin.xstep`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapToNgx.content` | nginx 接受的请求与它追溯到的客户端请求有相同的方法、目标、版本、正文与双方保留的字段 | `HapToNgx.Hops` |
| `HapToNgx.boundaries` | 两个请求占 `[0, 长度(o1))` 与其后的 `长度(o2)` 个字节，`o1`、`o2` 是 HAProxy 的实际文本 | 同上 |
| `HapToNgx.origins`、`HapToNgx.origin_unique`、`HapToNgx.origin_once`、`HapToNgx.origin_order` | 每个接受的请求有唯一的客户端序号，不重复，次序保持 | 同上 |
| `HapToNgx.origins_first` | 来源恰好是第一个与第二个客户端请求 | 同上，且这两个请求都没有去往别处 |
| `HapToNgx.covers`、`HapToNgx.two_accepted_whole` | nginx 接受两个请求时，两个文本已完整到达 | 收到的字节是文本序列的前缀 |
| `HapToNgx.second_hop_safe`、`HapToNgx.both_hops_safe` | 第二跳、两跳各自没有链式走私 | `HapToNgx.Hops` |
| `HapOrigin.reads_records` | 一次执行中第 `n` 个完成的状态是客户端第 `n` 个请求的完整读取 | `HapSafe.Exe`，客户端写出的是 `ser q` |
| `HapOrigin.run_who`、`HapOrigin.run_sorted`、`HapOrigin.first_two`、`HapOrigin.sourced` | 附着的消息与请求序号的对应，序号严格递增，推出 `HapBackConn.Sourced` | `HapOrigin.xrun`；`HapOrigin.sourced` 另需标志字的含义 |
| `HapToNgxWit.bound`、`HapToNgxWit.post_then_get`、`HapToNgxWit.post_twice` | 来源绑定；POST 与 GET 的完整执行；两个相同的 POST 有不同的来源 | 函数模型的运行 |

## HTTP 标准安全性 HS-IV-C1（HS101–HS110）

见 [`hs-iv-c1-v1.md`](hs-iv-c1-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSResp.l_resp_ord`、`HSResp.l_resp_scope` | 响应只指向已提交的请求或正在接收的那一条；临时响应不越过最终响应的进度 | 无（对任意关系成立） |
| `HSResp.l_final_before_commit` | 最终响应先于提交的状态可达（RFC 9110 §10.1.1）：模型没有预设响应在提交之后 | 具体实例 |
| `HSResp.l_close_available` | 关闭动作在任何状态可用（不是 RFC 9112 §9.3 的关闭义务） | 无 |
| `HSResp.l_committed_consumed` | 凡已提交的请求，其字节已完整逻辑消费（与响应无关） | 准入条件 + 发送方合规 |
| `HSResp.life_rel_same_obs` | 生命周期域与 HS-IV-B 关系域的观察集合相同（跳数与逐跳观察） | 无 |
| `HSResp.lpi_resp_blind` | 响应记账不进入 SD 观察：观察只是投影后状态的函数 | 无 |
| `HSResp.rreach_to_lreach`、`HSResp.lreach_to_rreach` | 生命周期模型与 HS-IV-B 模型双向对应，响应事件在投影下是原地步 | 无 |
| `HSResp.l_boundary` | 边界不变量迁移到生命周期域 | 准入条件 + 发送方合规 |
| `HSResp.hs_resp_no`、`HSResp.hs_resp_not_yes` | 生命周期域上的 NO，**准入条件里没有任何安全谓词，也没有响应时机的假设** | 域成员资格 |
| `HSResp.hs_resp_nonvacuous` | 两跳、每跳两条请求全部提交，请求 0 有临时响应、两条都已最终答复的执行在域内且无走私 | 具体实例 |

## 具体实现验证 IV-IX-A（IV443–IV456）

见 [`iv-ix-a.md`](iv-ix-a.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapToNgxHF.second_client` | 有一个 HF 客户端恰好写出内核从 HAProxy 接受的字节，它的请求对应客户端的请求 | `HapToNgx.Hops`，已发送的字节非空 |
| `HapToNgxHF.second_hop_run` | HAProxy 到 nginx 的连接是一条 HF 连接运行，服务器取走 nginx 接受的两个请求，观察相同 | `HapToNgx.Hops`；客户端支持持久连接，服务器不是代理 |
| `HapToNgxHF.both_hops_run` | 两跳的 HF 连接运行并列，取走的请求内容与来源对应，次序保持 | 同上，加 `HapSafe.hap_safe` 的条件 |
| `HapKeep.left_clean` | HAProxy 重写后的 `Connection` 值没有 `close` 与 `keep-alive` 元素 | 值中没有 CR、LF |
| `HapKeep.closes_iff_own`、`HapKeep.persists_iff_own` | 写出的请求不持久，当且仅当 HAProxy 自己加了 `close` | `HapOutput.Good` |
| `HapKeep.reused_open`、`HapKeep.reused_persists` | 后端连接上除最后一个外的每个消息都没有要求关闭，读出的请求都持久 | `HapBack.brun`；持久另需 `HapBackConn.Sourced` |
| `NgxTextHF.ngx_texts_taken`、`NgxTextHF.texts_taken_iff` | nginx 对两个合法文本的执行对应 HF 服务器的运行；存在当且仅当第一个请求持久 | 与 `NgxTwoHS.ngx_two_texts_continuous` 相同 |
| `NgxTextHF.text_taken_ser` | 文本是 `ser q` 时就是 `NgxTwoHF.TwoTaken` | 无 |
| `NgxTextHF.texts_cover` | 任何合法文本序列的开头都由某个 HF 客户端恰好写出 | 除最后一个外的请求不说 `close` |
| `NgxTextHF.ngx_texts_safe` | 两端是一条连接运行，没有链式走私，两个请求已完整写出 | 第一个请求持久，客户端覆盖到达的字节 |
| `HapToNgxHFWit.both_twice`、`HapToNgxHFWit.both_get` | 全部条件同时成立的两个见证 | 函数模型的运行 |

## HTTP 标准安全性 HS-IV-C2（HS111–HS120）

见 [`hs-iv-c2-v1.md`](hs-iv-c2-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSKeep.k_stage` | 头部阶段与响应记账的不变量：`|k_ends| ≤ k_head ≤ |k_ends|+1`、`k_fin ≤ k_head`、`k_skip ≤ k_pos`、发出过响应就说明有字节已读到 | 无（对任意关系成立） |
| `HSKeep.k_resp_arrived` | 发出过响应时连接上已有字节读到（HS-O17a 的第一层） | 无（任意域） |
| `HSKeep.k_head_arrival` | 为第 i 条请求落头部标记的那一刻，这条请求本身已经开始到达（标记不等于头部解析完成；一般执行域中响应与对应请求到达的完整关系仍待证） | 准入条件 + 发送方合规 + 提交侧守卫 + 该状态的前提 |
| `HSKeep.rreach_to_kreach` | HS-IV-B 的每条执行都是本轮的执行（提交前插入头部事件），两种模式都如此 | 准入条件 |
| `HSKeep.k_boundary` | 带守卫时读方边界仍是写方边界的前缀，消费指针与报文边界的差额恰是放弃的字节数 | 准入条件 + 发送方合规 + 提交侧守卫 |
| `HSKeep.kreach_erase`、`HSKeep.kpi_erase` | 带守卫的执行擦除成 HS-IV-B 的执行，擦除不改变观察 | 提交侧守卫 |
| `HSKeep.k_close_terminal` | 关闭是终态：之后唯一可用的步骤是再关闭一次，状态不变 | 无 |
| `HSKeep.hs_keep_no`、`HSKeep.hs_keep_not_yes` | 带守卫的域上 NO，准入条件与 HS-IV-B 相同、无安全谓词 | 发送方合规 + 每次提交都是协议关系允许的解析 + 提交侧守卫 |
| `HSKeep.hs_keep_nonvacuous` | 域非空：两跳、每跳两条请求全部提交，响应真的发出过，没有放弃任何字节 | 具体实例 |
| `HSKeep.ks_bad_reach`、`HSKeep.kpi_bad_violates`、`HSKeep.hs_keep_yes` | 去掉守卫后，H1 观察下的违反可达：答复后放弃该请求的头部字节再提交下一条，读方的一条请求被记成横跨写方两条报文（登记为 `MODEL_OBSERVATION_VIOLATION`，见 HS-IV-C2-R） | 具体实例 |
| `HSKeep.ks_bad_not_strict` | 同一个状态在守卫之下不可达 | 提交侧守卫 |
| `HSKeep.hs_keep_guard_separation` | 第四个二值结论在两个域上不同：带守卫为 NO，去掉为 YES（不蕴涵守卫与 §9.3 等价，也不蕴涵普遍必要性） | 上面两条 |
| `HSKeep.hs_keep_no_expect` | 安全结论在加了 Expect 等待条件的子域上照旧成立——证明只是把 `hs_keep_no` 重述一遍，没有用到该条件，所以它不构成任何关于 Expect 的保证（HS-O19 仍 OPEN） | 同 `hs_keep_no` |

## 具体实现验证 IV-IX-B（IV457–IV486）

见 [`iv-ix-b.md`](iv-ix-b.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapOptions.source_sent` | 后端连接上附着的每个消息都满足 `HapOptions.Sent` | `HapBackConn.Source` |
| `HapOptions.rw_elems`、`HapOptions.options_out` | 列表改写恰好保留通过检查的元素；输出的连接选项是客户端的选项去掉三个，可能加上 `close` | 值中没有 CR、LF；`HapOptions.Sent` |
| `HapLength.parse_dec`、`HapLength.length_text` | HAProxy 接受的 `Content-Length` 恰好是十进制文本 | 拒绝前导零的固定配置 |
| `HapRules.rules_kept`、`HapRules.rule_length` | 编码、scheme、方法、目标、版本、`Host`、`Authorization`、正文、trailer 与长度义务对任何配置成立 | `HapOptions.Sent` |
| `HapRules.rule_max`、`HapRules.rule_fields`、`HapRules.rule_proxy_auth` | 三项义务成立的充要条件 | 同上 |
| `HapRules.rule_host_named`、`HapRules.rule_named`、`HapRules.rule_known` | `Host` 与 `Connection` 点名的字段带原值转发；`Keep-Alive`、`Proxy-Connection` 未点名时违反 SHOULD | 同上 |
| `HapRules.named_twice`、`HapRules.rule_keep_alive` | 点名的字段值不同的两个请求，没有配置能使两者都满足；`keep-alive` 点名 `Keep-Alive` 时单个请求就不满足 | 同上 |
| `HapRules.rule_via`、`HapRules.never_forwarded` | 请求的 `Via` 中没有代理的名字时，输出不满足 `FwdReq` | 同上 |
| `HapRules.forward_iff`、`HapRules.only_via` | `FwdReq` 剩余条件的充要形式（七项）；在输出记录中补上 `Via` 成员后满足全部义务 | 同上；后者另需 `HapRules.Simple` |
| `HapToNgxRules.hop_sent`、`HapToNgxRules.hop_rules` | 结论适用于第二跳取走的两个请求 | `HapToNgx.Hops` |
| `HapToNgxRules.hops_with_via`、`HapRulesWit.all_go` | 两跳上的正向见证；全部例子满足前提 | 函数模型的运行 |
| `HapRulesWit.trace_zero`、`HapRulesWit.keep_alive_left`、`HapRulesWit.hop_differs`、`HapRulesWit.host_named`、`HapRulesWit.te_unnamed`、`HapRulesWit.loop_goes` | 各项差异的反例 | 函数模型的运行 |

## 语义对应 SC-I（SC01–SC10）

见 [`sc-i-v1.md`](sc-i-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SCPair.core_both`、`SCPair.core_both_sys` | 在写方类 `W` 上忠实的后端同时满足 `TSCand.SD_pair` 与 SD 1.0 | `faithful_on W be` |
| `SCPair.sdpair_not_sd10`、`SCPair.sd10_not_pair`、`SCPair.sdpair_sd10_incomparable` | 一般 PAIR 系统空间上 `SD_pair` 与 SD 1.0（经 `HSDomain.pi`）互不蕴含 | 具体反例；MPAIR、MDEV 可构造子域未审 |
| `SCL2.sc01_iff`、`SCL2.sc01_both` | L2-1 见证上 SD 1.0 边界违例当且仅当偏差跳过 POST /x 的内容（违例与行为属性的等价）；跳过时两谓词同时失败 | 固定输入、任意偏差 |
| `SCL2.sc01_family`、`SCL2.sc01_rfc_family`、`SCL2.sc04_safe_family` | 安全侧的 SD 1.0 族结论 | 写方类上的忠实性 |
| `SCL2.sc02_violation`、`SCL2.sc02_capped_safe`、`SCL2.sc03_proxy_violation`、`SCL2.sc03_server_safe`、`SCL2.sc04_violation`、`SCL2.sc04_violation_ngx` | L2-2、L2-3、L2-4 的 SD 1.0 实例结论 | 固定实例 |
| `SCHS.spec_suffix` | RFC 接收方留下的剩余字节是输入的后缀 | `spec q x = OAccept r rest c` |
| `SCHS.sc07_cover`、`SCHS.sc07_transfer`、`SCHS.sc07_transfer_pi` | 写方是 `SpecSends`、后端在 `ProtoRecv` 的局部执行被一跳 `ProtoExec` 执行精确覆盖，由 `hs_proto_no` 得 SD 1.0 安全 | 协议合规子域 |
| `SCHS.sc07_nogo`、`SCHS.sc07_writer_or_reader`、`SCL2.sc07_attribution` | 违例观察不被当前 `ProtoExec` 中任何执行产生；四个见证的归因 | 只到当前冻结域 |

## 语义对应 SC-II（SC11–SC20）

见 [`sc-ii-v1.md`](sc-ii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SCCount.excess_bv`、`SCCount.count_bound` | 读方报文多于写方报文的一跳有边界违例 | 任意 `hop nat` |
| `SCCount.excess_hobs`、`SCCount.excess_pi` | `TSL2B.Excess`（参考数为写入条数）推出 SD 1.0 违例 | 任意读方、任意写方切分 |
| `SCCount.rends_mstream_length` | π 的读方终点与 #605 的读方流条数相同 | — |
| `SCCount.common_necessary`、`SCCount.noexcess_not_or` | `SD_pair` 与 SD 1.0 都推出 `NoExcess`（读方请求数量不超过写入数量）；它不是两者的析取 | 不保证来源完整性 |
| `SCSub.tight_pair_sd10` | 视图紧致时 `SD_pair` 推出 SD 1.0 | `ViewTight F be` |
| `SCSub.mpair_both`、`SCSub.mdev_pair_sd10` | 合规写方上 MPAIR 两者恒成立；MDEV 上 `SD_pair` 推出 SD 1.0 | `F ⊆ qw_ok_ctl` |
| `SCSub.mpair_sd10_not_pair`、`SCSub.mdev_sd10_not_pair` | 可构造子域上 SD 1.0 不推出 `SD_pair` | 写方声明的视图与字节不符 |
| `SCSub.spec_not_tight` | `be_spec` 在不合规写方上不紧致 | 具体写入 |
| `SCSub.pim_be_mr`、`SCSub.eclose_pair_sd10m`、`SCSub.close_aware_safe` | 经 `be_mr` 嵌入的读方上关闭感知观察等于 π；`be_eclose` 族上 `SD_pair` 推出其下的 SD 1.0；SC-I 的反例在其下无违例 | `F ⊆ qw_ok_ctl`；一般关闭型读方的忠实性未证 |
| `SCSub.stream_same_ends_differ`、`SCSub.ends_same_stream_differ` | 同一输入上完整视图流相同而终点不同、终点相同而视图流不同 | 具体输入 |

## 语义对应 SC-III（SC21–SC30）

见 [`sc-iii-v1.md`](sc-iii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SCChar.sd10_aligned`、`SCChar.sd10_iff_pos` | SD 1.0 在 π 上等价于读方终点逐条等于写方终点、最后一次可提前结束；否定形式与正面形式等价 | 任意写入、后端、读取次数 |
| `SCChar.srcby_count`、`SCChar.noexcess_srcby`、`SCChar.sd10_srcby`、`SCChar.pairx_srcview` | `NoExcess`、SD 1.0、`SD_pair` 与单射来源的关系 | — |
| `SCChar.noexcess_not_srcview`、`SCChar.three_dims` | 数量与边界都不推出内容来源；三个维度的八种组合 | 见证均为已有 |
| `SCChar.exact_sd10_iff`、`SCChar.sd10_full`、`SCChar.exact_hop_not_sd10` | 读出条数恰好相等时的 SD 1.0；读到末尾时终点全部相等；条数相等不推出 SD 1.0 | 最后一条只到 hop 级 |
| `SCDev.sp_sd10sys`、`SCDev.mdev_reverse_fails` | 合规写方的 MDEV 上 SD 1.0 不推出 `SD_pair` | 系统级，具体系统 |
| `SCDev.sd10_content`、`SCDev.covers_needed`、`SCDev.endview_needed` | SD 1.0 推出 `SD_pair` 的两个补充条件及其必要性 | `BeSuf be` |
| `SCDev.mdev_pair_iff` | `SD_pair` 等价于读取覆盖写入，也等价于终点是写方终点的前缀 | `F ⊆ qw_ok_ctl`，任意偏差与 profile |
| `SCRead.mobs_er_safe`、`SCRead.mobs_zr_safe`、`SCRead.mobs_noclose` | 关闭感知观察不增加违例；不关闭时与忽略关闭相同 | 写方报文非空；第二条要求读方不接受空输入 |
| `SCRead.ho2_same`、`SCRead.ho4_same`、`SCRead.same_eq` | `spec_view_mr` 与 `be_spec`、`ngx_mr` 与 `be_ngx` 取出相同的请求，不关闭时流相等 | — |
| `SCRead.mexcess_bv`、`SCRead.four_not_noexcessm` | 任意读方上多读即 SD 1.0 违例；四项 TD-L2 主张否定各自的计数界 | 后者的写方类只含一条连接 |
| `SCRead.sdh2_sd10`、`SCRead.sdh2_noexcess` | MH2 的 SD 推出 SD 1.0 与计数界 | 写方报文为 `h1_ok` 请求的翻译 |
| `SCInt.ri_pair_iff`、`SCInt.ri_sys`、`SCInt.csi_content` | `RequestIntegrity` 等于 SD 1.0 与 `SD_pair` 的合取；给定 SD 1.0 时 `CommitSemIntegrity` 是内容条款 | PAIR 执行，视图相等为策略 |
| `SCCore.ri_srcby`、`SCCore.ri_count_origin`、`SCCore.csi_not_count` | `RequestIntegrity` 推出满足策略的单射来源与计数界；`CommitSemIntegrity` 单独不给计数界 | 任意链；后者为 SD 已有见证 |
| `SCCore.rim_iff`、`SCCore.sdh2_ri` | 任意读方上 `RequestIntegrity` 的分解；MH2 的 SD 推出它 | 写方报文非空；`h1_ok` 请求，策略 `req_sim` |
| `SCInt.mdev_pair_ri`、`SCInt.mpair_ri` | 合规 MDEV 上 `SD_pair` 等价于 `RequestIntegrity`；合规 MPAIR 上恒成立 | `F ⊆ qw_ok_ctl` |

## HTTP 标准安全性 HS-IV-C2-R（HS121–HS130）

见 [`hs-iv-c2-r-v1.md`](hs-iv-c2-r-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSObs.kstep_relax`、`HSObs.kreach_relax` | 严格域的每一步、每个可达状态都在放宽域里 | 无 |
| `HSObs.kstep_strict_of_noskip` | 没有放弃过字节的状态上，两个域的步骤集合相同——两域的全部分歧都在「放弃之后的提交」这一件事上 | `k_skip s = 0` |
| `HSObs.msg_get_content_empty`、`HSObs.witness_abandons_head` | 见证放弃的 `length msg_get` 个字节是那条请求的头部：这条请求的内容为空（机器计算），所以见证不能证明违反「读完整个请求正文」 | 无（`vm_compute`） |
| `HSObs.ostep_kstep`、`HSObs.oreach_kreach`、`HSObs.kreach_oreach` | 把提交起点记进状态的精化域与原域双向对应：这不是一个新的执行域 | 无 |
| `HSObs.opi_kpi_of_contiguous`、`HSObs.contiguous_iff` | 两种观察**表示相等**当且仅当每次提交都从上一条提交的终点开始（`Contiguous`）；必要方向来自 SC 线的交叉评审。**安全判定相等**只有充分方向 | 无 |
| `HSObs.o_starts_length` | 观察记录的良构性：每个提交终点对应一个起点，对两个模式都成立 | 无（只由 `OStep` 的结构推出） |
| `HSObs.o_starts_strict`、`HSObs.o_contiguous_strict` | 严格域满足这个条件，而且第 j 次提交的起点恰是写方前 j 条报文的总长 | 发送方合规 + 准入条件 + 提交侧守卫 |
| `HSObs.opi_boundary_strict`、`HSObs.hs_keep_no_faithful` | 换成执行自身记录起点的忠实观察之后，严格域上的 NO 照旧成立 | 同 `hs_keep_no` |
| `HSObs.opi_bad_sound`、`HSObs.keep_yes_observation_artifact` | 同一个见证状态：H1 观察下 `~ HopSI`，忠实观察下 `HopSI` 且 `Exclusive`，且它不满足 `Contiguous`——否定结果登记为 `MODEL_OBSERVATION_VIOLATION` | 具体实例 |
| `HSObs.skip_unclaimed` | 被放弃的字节不被忠实观察里的任何读方报文认领：它们被消费，但不被归属 | 具体实例 |
| `HSObs.k_head_one_byte`、`HSObs.k_head_one_byte_buf` | 一个字节到达就能让头部阶段标记落下，所以标记不蕴涵头部解析完成（HS-O17b 未证、HS-O17c OPEN） | `0 < length (xs ws)` |

## 具体实现验证 IV-IX-FINAL（IV487–IV500）

见 [`iv-ix-final.md`](iv-ix-final.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapToNgxFinal.request_direction` | 对同一组请求与同一条 HF 运行，内容、边界、来源、次序、持久条件、第二跳的边界安全同时成立，转发义务的分类适用 | `HapToNgx.Hops`，以及 HAProxy 读取合同、容量上界、nginx 初始化、缓冲区与 `Calls` 合同，客户端支持持久连接，服务器不是代理；完整列表见报告 |
| `HapToNgxFinal.safe_not_forwarding` | 一条第二跳运行边界安全，取走的两个请求都不满足完整的 `FwdReq` | 函数模型的运行；代理配置取 `HapRulesWit.px0` |

## 具体实现验证 IV-X-A（IV501–IV530）

见 [`iv-x-a.md`](iv-x-a.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapFwdRec.fwds_step`、`HapFwdRec.fwds_source`、`HapFwdRec.fates` | 转发记录只由附着产生；每一项来自该序号的客户端请求；每个读完的请求恰好处于四种状态之一 | `HapOrigin.xrun`；来源另需读取合同与标志字的含义 |
| `HapFwdRec.fwds_once`、`HapFwdRec.fwds_order` | 不重复，次序相同 | `HapOrigin.xrun` |
| `HapFwdObs.up_text`、`HapFwdObs.up_seq`、`HapFwdObs.kernel_phase` | 上游写方记录的值就是其区间中文本的内容；区间有序不相交；只有最后一个已开始的消息可以是部分的 | `HapFwdRec.Bound` 与读取合同 |
| `HapFwdC.req_fwdc`、`HapFwdC.fwdc_iff` | `FwdC` 的前三项在 `FwdCorr` 下成立，`FwdC` 等价于第四项；任意有限个请求，任意截取处 | 同上 |
| `HapFwdC.cut_together` | 前三项成立当且仅当两份记录在同一处截取 | 同上 |
| `HapFwdC.relation_iff`、`HapFwdC.equal_not`、`HapFwdC.rules_never` | 前三项对关系 `T` 成立当且仅当 `T` 对每一对成立；相等与 `FwdReq` 一般不成立 | 同上；`kept` 选出的字段名不是小写；`Via` 中没有该代理 |
| `HapFwdC.known_rest`、`HapFwdC.hcc2_rest` | `Known2` 与 `HCC2` 的剩余条件 | 同上，一条客户端连接，客户端的写方记录恰好是读完的请求 |
| `HapFwdRules.loose_bound`、`HapFwdRules.strange_uncovered`、`HapFwdRules.mixed_wrong`、`HapFwdRules.again_twice` | 没有“只附着一次”时前三项仍成立；另两条规则去掉后各有一个反例 | 函数模型的运行 |
| `HapFwdHops.hops_fwdc` | 请求方向总定理中的两个请求就是转发记录的前两项 | `HapToNgx.Hops` 等，同 `HapToNgxFinal.request_direction` |
| `HapFwdHops.twins_seen`、`HapFwdHops.three_cuts`、`HapFwdHops.equal_case` | 相同请求、未完成的写出与相等成立的见证 | 函数模型的运行 |

## 具体实现验证 IV-X-B（IV531–IV560）

见 [`iv-x-b.md`](iv-x-b.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ReqProj.hcci_req`、`ReqProj.hcci_split`、`ReqProj.hcc2_split`、`ReqProj.req2_local` | `HCCI`、`HCC2` 的请求投影；原定义等于投影加响应条件；两跳的投影等于每跳的投影加 `ReqFwdC` | 蕴含无条件；等价需要写方已知，拆分另需 `ObsWF`、`Known` 或 `Known2` |
| `HapReads.places_reads`、`HapReads.hap_reads`、`HapReads.unread` | HAProxy 的读取记录；第 `n` 个读取在客户端第 `n` 个请求处，内容满足 `HapReads.Held`；剩余字节是后续文本的前缀 | `HapSafe` 的执行域与读取合同 |
| `NgxReads.takes_one`、`NgxReads.ngx_texts`、`NgxReads.holds_values`、`NgxReads.behind` | nginx 持有的请求唯一；两个区间与内容对应 HAProxy 的前两个消息；后续消息的到达状态 | `HapToNgx.Hops` 等 |
| `HapReqC.first_hop`、`HapReqC.second_hop` | 每一跳的请求一致，当且仅当未完成的读取位于下一个消息处 | 第一跳不需要服务器；第二跳需要 `HapToNgx.Hops` 等与 `2 <= j` |
| `HapReqC.request_history` | 两跳请求一致与请求转发一致在同一次执行上成立，条件同上 | `HapToNgx.Hops` 等，`HapReqC.Sees` |
| `HapReqC.chain`、`HapReqC.origin_chain` | nginx 的每个读取有唯一的客户端来源，内容逐段对应 | 同上 |
| `HapReqC.whole_rest` | `HCC2` 恰好还要求响应条款 | 同上，加 `Known2` 与两个位置条件 |
| `HapReqHop3.lift_values`、`HapReqHop3.lift_iff`、`HapReqHop3.cuts` | `RHop3.Cons3` 的转发值条款成立，其余条款是每跳的 `HCCIx` 与响应；转发记录落后于写方时不良构，超前时不被发现 | `fo` 为空依赖 IV-O390 |
| `HapFwdKeeps.decisions_kept`、`HapFwdKeeps.end_to_end` | 定界、目标、列出的转发决定与 100 (Continue) 的期待在转发前后相同 | `ser_ok` 与 `FwdCorr`；到 nginx 另需 `NgxHF.Corresponds` |
| `HapFwdKeeps.persistence_open`、`HapFwdKeeps.persistence_free`、`HapFwdKeeps.upgrade_free`、`HapFwdKeeps.te_free`、`HapFwdKeeps.underscore_free` | 同一输入的两个合法输出可以有不同的持久性；关系不约束后三类字段 | `FwdCorr`；第一条是具体见证 |
| `HapFwdKeeps.sent_more`、`HapFwdKeeps.more_persistence` | HAProxy 的消息满足更强的关系 `HapFwdKeeps.FwdMore`；保持连接只取决于 HAProxy 是否加 `close` | `HapOptions.Sent` |
| `HapReqWit.suffix_history` | 主定理的见证与 `ip` 位置错误的反例 | 函数模型的运行 |

## 具体实现验证 IV-X-C1（IV561–IV590）

见 [`iv-x-c1.md`](iv-x-c1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapRelay.read_stream`、`HapRelay.relay_ends`、`HapRelay.relay_forwarded` | 每个读出的响应有唯一的流；回传的两端存在且值相同；回传沿请求转发关系 | `HapRelay.yrun`，三条规则可以全部关闭 |
| `HapRelay.reads_in_order`、`HapRelay.writes_in_order`、`HapRelay.relay_numbers`、`HapRelay.relay_up`、`HapRelay.relay_once` | 响应的序号等于请求的序号；次序保持，不重复 | 规则 `r_done`、`r_next` |
| `HapRespSrc.reads1_app`、`HapRespSrc.read_places`、`HapRespSrc.relay_source` | 后续字节不影响响应的读取；HAProxy 的切分与服务器的文本相同；回传的响应是为该消息生成的 | 规则同上；服务器接口 `HapRespSrc.Served`（IV-O397a） |
| `HapRespSrc.rest_closes` | 有未读字节时后端连接不再复用 | 规则 `r_rest` |
| `HapRespObs.relays_ok`、`HapRespObs.relays` | R-IV 中关于 `fr` 的条款 | 三条规则；`HapRespObs.relays` 另需 `HapRespObs.history` 的条件 |
| `HapRespObs.cut_refs`、`HapRespObs.cut_covers`、`HapRespObs.cut_same` | 转发记录与写方截取的条件 | `HapFwdRec.Bound` |
| `HapRespObs.answers`、`HapRespObs.known`、`HapRespObs.history` | `Answers`、`Known2` 成立；完整 `HCC2` 当且仅当两个未完成的读取位置正确 | `HapToNgx.Hops`、`HapReqC.Sees`、`HapRespSrc.Served`、`HapRespObs.SeesResp` |
| `HapRespHop4.wf4`、`HapRespHop4.cons4`、`HapRespHop4.safe4` | 同一观察满足 `RHop4.WF4`；满足 `Cons4` 当且仅当两个未完成的读取位置正确；请求的值完整时为 `Safe4` | 同上；`full` 是参数 |
| `HapRelayRules.equal_answers`、`HapRespWit.answered_twice` | 相同请求与相同响应的见证，全部前提同时成立 | 函数模型的运行 |
| `HapRelayRules.undone`、`HapRelayRules.skipped`、`HapRelayRules.left_over`、`HapRelayRules.late_excess`、`HapRespWit.undone_seen` | 关闭规则或违反服务器接口时错误归属的执行 | 函数模型的运行，不是真实程序的行为 |

## 具体实现验证 IV-X-C2（IV591–IV610、IV621–IV629）

见 [`iv-x-c2.md`](iv-x-c2.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxRespGen.gen_source`、`NgxRespGen.gen_order`、`NgxRespGen.gen_step`、`NgxRespGen.gen_bound` | nginx 的每个响应有唯一的请求对象；次序相同；每个响应在请求接受之后才开始；数目不超过已接受的请求 | `NgxRespGen.nrun`，四条规则打开 |
| `NgxRespGen.gen_octets`、`NgxRespGen.gen_bound_early` | 内核取走的字节是响应文本的前缀；允许提前回答时至多多出一个响应 | 同上；第二条不需要 `g_wait` |
| `NgxRespText.ngx_reads`、`NgxRespText.ngx_client` | HAProxy 与 RFC 客户端把 nginx 的响应文本读成同一个状态码与正文 | `NgxRespText.nresp_ok`，方法不是 CONNECT |
| `NgxServed.log_method`、`NgxServed.served_made`、`NgxServed.relayed_made` | HAProxy 与 nginx 记得的方法相同；`HapRespSrc.Served` 成立；回传的响应是 nginx 持有该请求时生成的 | `HapToNgx.Hops`、`NgxReads.Holds`、`NgxRespGen.nrun`、`NgxServed.Wire` |
| `NgxServed.history_ngx`、`NgxServed.wf4_ngx`、`NgxServed.cons4_ngx` | IV-X-C1 的 `HCC2`、`WF4`、`Cons4`，不含服务器接口 | 同上，加 `HapReqC.Sees`、`NgxServed.SeesNgx` |
| `HapRespOut.put_kept`、`HapRespOut.put_values`、`HapRespOut.put_length` | HAProxy 写出的响应保持除三个字段外的全部字段，保持内容长度 | 函数模型，没有执行域限制 |
| `HapRespOut.put_fields_ok`、`HapRespOut.put_client`、`HapRespOut.put_status` | 字段的变化只有小写名与至多一个 `connection: close`；RFC 客户端读回状态码、正文与这些字段 | `HapRespOut.Out_ok`、`HapRespOut.Fits_m` |
| `HapRespOut.z_run`、`HapRespOut.z_len`、`HapRespOut.z_at` | 带字节的执行是原来执行的受限精化；区间是这些字节的位置；回传的响应所在区间是它的文本 | `HapRespOut.zrun` |
| `NgxToClient.relayed_octets`、`NgxToClient.relayed_read`、`NgxToClient.relayed_fields` | 客户端以请求 `j` 的方法读回 nginx 为该请求生成的状态码、正文与字段，并停在下一个响应开始处 | `NgxServed.served_made` 的条件，`HapRespOut.zrun`，响应已到达 |
| `NgxToClient.client_places`、`NgxToClient.took_ok` | 按次序读取的 RFC 客户端找到 HAProxy 写出响应的位置 | 同上，前 `c` 个响应都是回传的 |
| `NgxRespGenWit.two_made`、`NgxToClientWit.both_ways`、`NgxToClientWit.sizes`、`NgxToClientWit.other_content` | 全部前提同时成立的见证；内容不同时观察相同 | 函数模型的运行 |
| `NgxRespGenWit.made_twice`、`NgxRespGenWit.none_made`、`NgxRespGenWit.lost`、`NgxRespGenWit.early` | 每条规则关闭后的执行 | 函数模型的运行，不是真实程序的行为 |
## 具体实现验证 IV-X-C2 之二：HCC v1（IV611–IV620、IV629–IV630）

见 [`iv-x-c2-hcc.md`](iv-x-c2-hcc.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HccView.held_view`、`HccView.ngx_view`、`HccView.fwd_view`、`HccView.cons_views` | 四份请求视图满足 HCC v1 的 `qok`、`qok` 与 `qfwd` | `HapToNgx.Hops`、`HccView.Dom` |
| `HccView.star_out` | `*` 不在 `HccView.Dom` 中 | 无 |
| `HccLife.wf_up`、`HccLife.wf_cl`、`HccLife.stat_wf`、`HccLife.agree_up`、`HccLife.agree_client`、`HccLife.relay_views` | 四份响应视图的良构、同连接一致与跨连接保持 | `NgxServed.served_made` 的条件，`HapRespOut.zrun`，响应已到达 |
| `HccLife.hcc_wf`、`HccLife.hcc_needs` | 观察良构；宣布关闭的响应是最后一个，这是良构的必要条件 | 第一条以 IV-O404 为前提 |
| `HccLife.hcc_consistent`、`HccLife.hcc_complete` | `HCCv1.Consistent` 与 `HCCv1.Complete` 的充要条件 | 同上 |
| `HccLife.hcc_safe`、`HccLife.hcc_gap`、`HccLife.hcc_viol`、`HccLife.hcc_observed` | HCC v1 的判定 | 同上，P1 至 P9 |
| `HccLife.client_goes`、`HccLife.client_stops` | 收到关闭宣布后停止的客户端读到哪些响应 | 前 `c` 个响应都是回传的；第二条以 IV-O404 为前提 |
| `HccConn.end_wf`、`HccConn.end_needs`、`HccConn.end_free` | 连接结束标志的良构；最后的宣布未知时取值不影响良构 | 无 |
| `HccLifeWit.judged_safe`、`HccLifeWit.judged_gap` | `Safe` 与 `Gap` 的见证 | 函数模型的运行 |

## 具体实现验证 IV-X-C3：连接关闭与复用（IV631–IV660）

见 [`iv-x-c3.md`](iv-x-c3.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxClose.crun_n`、`HapClose.hrun_z` | 带控制状态的执行仍是原来的执行 | 无 |
| `NgxClose.ann_says`、`HapClose.mode_says` | 响应头宣布的内容等于当时的控制状态 | IV-O406、IV-O407 的 `c_head` |
| `NgxClose.ngx_last`、`HapClose.hap_last` | 控制状态禁止复用时生成的响应是连接上的最后一个 | IV-O406、IV-O407 的 `c_down` 与 `c_use` |
| `HccClose.last_up`、`HccClose.last_client` | 两条连接上，视图宣布关闭的响应是最后一个 | `HapToNgx.Hops`，带控制状态的两个执行 |
| `HccClose.client_reads` | 遇到关闭就停止的客户端读到前 `c` 个响应 | 前 `c` 个响应都是回传的 |
| `HccClose.end_ctl`、`HccClose.closed_other` | 控制记录给出的结束标志满足 `EndWF`；连接实际结束不能充当它 | 无 |
| `HccClose.may_end` | HAProxy 在任何时候都可以结束连接，记录不变 | 无 |
| `HccClose.ctl_wf`、`HccClose.closed_consistent`、`HccClose.closed_complete`、`HccClose.closed_safe`、`HccClose.closed_gap`、`HccClose.closed_viol`、`HccClose.closed_observed` | HCC v1 的良构、一致、完整与判定，不以 IV-O404 为前提 | P1 至 P7、P9 至 P11 |
| `HccCloseWit.closes`、`HccCloseWit.first_keeps`、`HccCloseWit.hops_differ`、`HccCloseWit.one_arrived`、`HccCloseWit.one_unread` | 关闭决定、到达与未读请求不同的执行，判定都是 `Safe` | 函数模型的运行 |
| `HccCloseWit.head_or_not` | 同一响应头按 HEAD 与按 POST 读取的边界不同 | 字节层，没有双向执行 |
| `HccCloseWit.ngx_no_head`、`HccCloseWit.ngx_no_down`、`HccCloseWit.ngx_no_use`、`HccCloseWit.hap_no_head`、`HccCloseWit.hap_no_down`、`HccCloseWit.hap_no_use` | 去掉任一规则，宣布关闭的响应后面可以还有响应 | 函数模型的运行 |

## 具体实现验证 IV-X-D1：请求与响应执行的实现对应（IV661–IV690）

见 [`iv-x-d1.md`](iv-x-d1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxJoint.control` | 共同执行的响应部分是 `NgxClose.crun` 的执行，第 `i` 个对象回答第 `i` 个生命周期保存的值 | IV-O410 |
| `NgxJoint.requests`、`NgxJoint.two_exec` | 每个生命周期是一次被接受的请求执行；两个生命周期给出 `NgxTwo` 的全部条件 | IV-O410 |
| `NgxJoint.any_place` | 对象的地址任意改变，包括全部相同，执行与生命周期不变 | 无 |
| `NgxJoint.all_lives_of`、`NgxJoint.all_lives` | `NgxTwo` 的执行是一次共同执行，两个生命周期的终点是原来的两个接受状态 | 两个请求值、两个合法响应、保持决定相符、第二个请求经过处理器入口 |
| `HapPtr.simulated_log`、`HapPtr.simulated` | 指针执行都能补上编号，成为 `HapClose.hrun` 的执行 | IV-O408、IV-O409 |
| `HapPtr.ptr_bound`、`HapPtr.ptr_relayed` | 后端消息依次是客户端请求的转发决定；回传沿转发记录 | 同上，IV-O394、IV-O395 |
| `HapPtr.apart` | 等待附着的流不是后端连接指向的流 | 释放规则 `f_free` |
| `HapPtr.stale` | 没有释放规则时，地址重用使后端连接指向第二个请求的流 | 函数模型的运行 |
| `HccJoint.joined` | 由 `HccJoint.Joint` 得到 IV-X-C3 主定理的全部实现条件 | `HccJoint.Joint` |
| `HccJoint.joint_observed`、`HccJoint.joint_safe_bound`、`HccJoint.joint_safe` | HCC v1 的良构、一致与判定，不以 IV-O390、IV-O393、IV-O401b 为前提；这次执行的观察存在 | P1、P3、P4、P6、P7、P9 至 P11，IV-O394、IV-O395、IV-O401a、IV-O401c、IV-O408 至 IV-O410 |
| `HccJointWit.ngx_head`、`HccJointWit.hap_head`、`HccJointWit.head_place`、`HccJointWit.head_joint`、`HccJointWit.head_both` | HEAD 与 POST 的双向执行，两个流先后在同一地址，判定是 `Safe` | 函数模型的运行 |
| `HccJointWit.head_forgotten` | 把 HEAD 的响应当作 POST 的响应读取，会多取两个字节 | 字节层 |

## 具体实现验证 IV-X-D2：未完成读取的实现语义（IV691–IV720）

见 [`iv-x-d2.md`](iv-x-d2.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapPartial.partial`、`HapPartial.seen_none` | HAProxy 已检查与已交出的字节在当前请求之内；没有头部调用时为零 | IV-O411；不是 CONNECT，没有 Transfer-Encoding，没有拒绝 |
| `HapPartial.ahead_fits`、`HapPartial.ahead_received` | 未完成读取的区间非空，从最后一个完成的请求的末尾开始，在客户端的下一条消息与已收到的字节之内 | 同上 |
| `NgxPartial.partial_in` | nginx 的 `b->pos` 在当前请求之内，头部区中严格在末尾之前 | 没有拒绝或截断，正文按长度读取 |
| `NgxPartial.carried` | 保持连接时留给下一个对象的，是前一个请求之后已读入的字节 | 继承的交接合同 |
| `NgxPartial.ngx_ip_in` | 第三个请求的未完成读取在写方的第三条消息之内 | 两个已接受的请求；同上 |
| `HccPartial.client_reading`、`HccPartial.server_reading`、`HccPartial.server_place` | 两侧的 `IpOK` 与 `Fits`；nginx 正在读取的消息已有字节发出 | `HccJoint.Joint` 与 `HccPartial.Reading` |
| `HccPartial.silent_client`、`HccPartial.silent_server` | 区间是 `None` 的准确条件 | 无 |
| `HccPartial.partial_verdict`、`HccPartial.partial_exists` | HCC v1 的良构、一致与判定，两个 `ip` 由状态给出；这样的观察存在 | P1、P3、P4、P6、P7、P10、P11，IV-O394 至 IV-O396、IV-O401a、IV-O401c、IV-O405、IV-O408 至 IV-O411 |
| `HccPartial.numbers_free` | 不同的合法编号给出相同的 `ip` 与相同的判定 | 同上 |
| `MachStop.mach_stops`、`HeadInc.mach_inc_stops` | 仍在等待的头部调用没有越过第一个空行 | 标签机；没有改写过的执行 |
| `HccPartialWit.partial_run` | 两侧各停在请求中途的二十种状态，条件同时成立，判定是 `Safe` | 函数模型的运行 |

## 具体实现验证 IV-X-D3-A：信息性响应（IV721–IV740）

见 [`iv-x-d3a.md`](iv-x-d3a.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxInterim.once`、`NgxInterim.counted`、`NgxInterim.answered` | nginx 为每个请求至多写一个 100，在它的最终响应之前；最终响应由该请求的对象生成 | IV-O410、IV-O413 |
| `HapInterim.stays`、`HapInterim.taken` | 100 不推进事务；已发生的事件中每个请求至多一个最终响应，是它的最后一个事件 | IV-O408、IV-O409、IV-O412 |
| `HapInterim.owner`、`HapInterim.ordered`、`HapInterim.none_lost` | 回传的事件属于转发出去的那条消息；次序保持，没有跳过 | 同上 |
| `HccInterim.matched`、`HccInterim.relayed_for` | HAProxy 读到的事件就是 nginx 的前若干个事件；回传归属于原请求 | `HccInterim.IJoint` |
| `HccInterim.projected`、`HccInterim.plain_joint` | 去掉 100 是 IV-X-D2 的执行，反之亦然 | 同上 |
| `HccInterim.client_events` | 客户端读到的位置就是响应事件的位置 | 这些事件都是回传的，并且已经到达 |
| `HccInterim.interim_observed` | 含 100 的观察良构、一致；后续请求的目标都能识别时是 `Safe` | `HccInterim.IJoint`、`HccPartial.Reading`，写出的事件都是回传的 |
| `HccMerge.merged` | 一般的 HCC v1 观察：加入回传的信息性响应之后仍然良构、一致、完整 | 无程序内容 |
| `HccExpand.mixed_hcc` | 一个请求既有回传的响应又有无来源的响应时，观察不是 `Safe` | 观察良构 |
| `HccInterimWit.twice_safe`、`HccInterimWit.told_apart` | 两个相同的请求、四个响应事件，客户端的五个位置都是 `Safe` | 函数模型的运行 |

## HTTP 标准安全性 HS-IV-D（HS156–HS164）

见 [`hs-iv-d-v1.md`](hs-iv-d-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSOct.SendsOctets`、`HSOct.OctetSender`、`HSOct.sends_octets_req_octets` | 发送方按字节刻画：`u` 非空，且在每条流 `u ++ z` 上严格读方取走同一条请求、剩下恰好 `z`。`OctetSender` 直接用协议线的 `HFOctets.ReqOctets` 写成，`sends_octets_req_octets` 给出 HS 写法与它的等价 | 定义；等价按定义展开即得 |
| `HSOct.hs_octet_no`、`HSOct.hs_octet_not_yes` | 发送方为 `OctetSender`、接收方为 `ReaderCompliant` 的域上没有链式走私 | `HSMain.hs_h1_reduction`；自定界来自 `Ambiguity.req_unique` |
| `HSOct.xw_octets`、`HSOct.xw_octet_sender` | HS 的严格写方类（OWS 层 `HSSend.xw_ok`）的每个写都拼出它自己的请求，落在 `OctetSender` 里 | `HSSend.xw_roundtrip` |
| `HSOct.octet_sender_get`、`HSOct.hs_octet_nonvacuous` | 域非空；两条消息、严格读方的一条执行里读方消息恰为 2，且没有链式走私 | 具体见证 |
| `HSOct.h1v2_not_octets` | `xw_ext` 是 H1-v2 的写，但它的字节拼不出请求（严格读方 501 拒绝）：H1-v2 不在新类之内 | `HSSend.xw_ext_strict_rejects`、`Main.spec_complete` |
| `HSOct.octets_not_h1v2` | `GET / HTTP/1.0` 拼得出请求，却不是任何 H1-v2 写的字节：新类也不在 H1-v2 之内 | `HSSend.rfc_sends_roundtrip`、`Ambiguity.req_unique` |
| `HSOct.hs_octet_boundary` | NO 背后的两条载体性质（`HopSI` 与 `Exclusive`）单独成立 | 同 `hs_octet_no` |
| `HSOct.octet_one_cut` | 该类前缀自由：同一条流上它的两条消息不会在不同位置结束 | `Ambiguity.req_unique` |
| `HSOct.octet_sender_sends` | 用 HS 的写法说同一个类 | 同上 |
| `HSOct.octets_not_spec_sends` | `GET / HTTP/1.0` 在字节类里而不在 `HSSpec.SpecSends` 里：字节类不包含在规范发送方域里 | `HSSpec.spec_sends_covered` ＋ `HSOct.octets_not_h1v2` |

## 具体实现验证 IV-X-D3-B1：定长请求的流式转发（IV741–IV770）

见 [`iv-x-d3b1.md`](iv-x-d3b1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapFeed.projection`、`HapFeed.embedding` | 当前请求到齐时，流式执行的终态与某个 `HapInterim` 执行的终态在程序状态与事件清单上一致；`HapInterim` 的每个执行有状态与事件相同的流式执行。不保持中间时序 | IV-O414；后者要求客户端侧符合 `HapSafe.Exe` |
| `HapFeedOut.now_put`、`HapFeedOut.body_prefix`、`HapFeedOut.not_done` | 正文到达途中，写出的是先前消息的完整文本加上“头部与已取得正文”的前缀；写出方不会结束这条消息 | 定长正文，仍有剩余；头部良好（`HapFeedOut.Goods`） |
| `HapFeedOut.end_put`、`HapFeedOut.body_all` | 正文到齐并写完时，写出的正文等于收到的正文 | 同上，正文已到齐 |
| `HapFeedOut.put_grows`、`HapFeedOut.sent_order` | 已写出的内容不变；内核接受的是写入内容的前缀 | 无 |
| `HapFeedSrc.feed_source` | 写出的字节是对应于当前客户端请求的一条合法请求的真前缀 | IV-O380，也用于正在到达的请求 |
| `HccFeed.causal`、`HccFeed.feed_ngx`、`HccFeed.feed_partial` | 每个接收方只有发送方已给出的字节；nginx 已读的内容在这些字节之内 | 同上；`feed_partial` 限于第三个请求 |
| `HccFeed.to_interim`、`HccFeed.feed_observed` | 两个请求到齐后满足 `HccInterim.IJoint`；观察良构、一致，目标都能识别时是 `Safe` | `HccFeed.Done`、`HccPartial.Reading` |
| `HccFeedWit.waits_run`、`HccFeedWit.waits_safe` | HAProxy 写出 100 时正文尚未发送，随后正文发送、转发并得到回答；同一终态的四种观察都是 `Safe` | 函数模型的运行 |
| `HccFeedWit.body_waits` | 对这个客户端的每个执行：HAProxy 有第二个请求的正文字节时，它的输出已经含有 100 | 客户端策略 `Waits` |

## HTTP 语义完整性 SD-II（SD-II-B 至 SD-II-F）

见 [`sd-ii-b-v1.md`](sd-ii-b-v1.md)、[`sd-ii-c-v1.md`](sd-ii-c-v1.md)、[`sd-ii-d-v1.md`](sd-ii-d-v1.md)、[`sd-ii-e-v1.md`](sd-ii-e-v1.md)、[`sd-ii-f-v1.md`](sd-ii-f-v1.md)。都是候选规约上的结论，不是冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HISem.r3_not_authorized`、`HISem.r3plus_keeps` | R3 不蕴含授权；$R3^+$ 下途中没有获权改变的方面在两端相同 | 抽象模型 |
| `HISem.recheck_live_not_strict`、`HISem.sem_int_not_dec`、`HISem.live_effective` | 合法改写后重新检查只满足有效版；改写后不再检查两版都不满足；有效版下被依赖的视图满足途中某次检查 | 抽象模型 |
| `HIResp.r7_iff_emits` | 客户端正确识别最终响应时，R7 等价于响应按请求次序发出 | 一条 HTTP/1.1 连接，请求数与次序给定 |
| `HIHttp.twohop_r3sem`、`HIHttp.twohop_front_safe` | 后端读到的每个请求在六个方面与前端写出的一致；只由这些方面决定、在写出视图上成立的条件在后端仍成立 | `qw_ok_ctl`、任一 RFC 解析配置、恒等步骤、`hnf`；检查记录是构造的 |
| `HITarget.twohop_r3sem_t` | 同上，对任意目标语义 `tsem` | 同上 |
| `HIAdmit.framed_not_admissible`、`HIAdmit.wire_differs`、`HIAdmit.proxy_keeps_target` | 声明一致不等于授权合法；同一字节的写方与读方之间任何方面不同即违反 `R3sem`；经过 Proxy 方法、目标、内容不变 | 角色表是人工读法 |
| `HIAdmit.ph13_r3plus`、`HIAdmit.ph13_canon` | 按第一个 Host 定键的决定满足 $R3^+$；加上 `R3canon` 后通不过 `R3int` | 固定实例 |
| `HIRespHttp.resp_r1_r7`、`HIRespHttp.view_not_bytes` | 响应视图前缀，R7 当且仅当按次序回答；视图前缀推不出字节级 R1 | `rfaithful`、`rs_ok`；归属列表给定 |
| `H1Joint.req_spans`、`H1Joint.resp_spans` | 请求与响应方向的字节级 R1：读出的区间恰好是前 $k$ 个写出的区间 | 忠实的读取器、正确的写出 |
| `H1Joint.r7_of_parts` | R1req、R1resp、后端按读取次序回答、前端识别最终响应推出 R7；归属由事件推出 | 联合事件模型 |
| `H1Joint.h1_transport`、`H1Joint.h1_integrity`、`H1Joint.h1_integrity_fails` | 合规执行域的每次运行上传输层条款成立；`H1Integrity` 当且仅当 `R3int` 与 R6 | `qw_ok_ctl`、RFC 解析配置、`answers_f`、`rfaithful`；一条 HTTP/1.1 连接 |
| `H1Exact.r1exact_sd10`、`H1Exact.sd10_early`、`H1Exact.exact_iff` | `R1Exact` 蕴含 SD 1.0，逆向不成立；相继读取上 `R1Exact` 等价于 SD 1.0 加上最后一次读取完整 | 非空写出；`exact_iff` 要求写出递增、相继读取终点不减 |
| `H1Joint.h1_exists_fail`、`H1Joint.sel_control`、`H1Joint.h1_split` | 域中一个前端不检查的成员使 `H1Integrity` 不成立；只执行适用检查的前端也不满足当前 R6；`H1Integrity` 拆成 `TransportIntegrity` 与 `PolicyIntegrity` | 具体运行 `u0`（一个 GET、RFC 后端、204 回答） |
| `SSOrigin.hidden_safe`、`SSOrigin.overread_safe`、`SSOrigin.dupread_safe` | SD 1.0 违反的三种读法各自出现在一个按序原样处理发出请求（`IsoSafe`）的执行上 | 抽象后端，两个相同的 GET |
| `SSOrigin.cons_sound`、`SSOrigin.cons_violation`、`SSOrigin.cons_needed` | 读取器满足 `ConsHonest` 时，`IsoSafe` 推出 SD 1.0 与最后一次读取完整，因此 SD 1.0 违反单向推出 `IsoSafe` 违反；三个见证的后端都不满足该条件（不说明条件必要） | `ConsHonest W be`、写出属于 `W`；PAIR 执行与 `pi` |
| `SSOrigin.early_stop` | `IsoSafe` 与 SD 1.0 成立而 `R1Exact` 不成立 | 抽象后端，一个 GET；未证明是 RFC 合法执行 |
| `SSOrigin.cons_nontrivial` | 一个不忠实的读取器在 `qw_ok` 上满足 `ConsHonest`，并在两个合规 GET 上违反 SD 1.0 | 抽象后端：RFC 分帧后多读一字节 |
| `SFOrigin.content_not_origin`、`SFOrigin.cons_origin`、`SFOrigin.close_not_origin` | 内容一致推不出事件来源一致；`ConsHonest` 下可以；回答后关闭的读取有两个来源 | 来源由字节的产生与消费定义；PAIR 执行与 `pi` |
| `SFAuth.auth_not_gated`、`SFAuth.gated_auth` | 满足有效授权 `AuthSafe` 而违反 R6 的运行；`R3dec_strict` 下 R6 推出 `AuthSafe` | SD-II-D 的运行 `u0`；策略守卫为真 |

## 具体实现验证 IV-X-D3-B1-R：正文晚到后的 nginx 连接复用（IV771–IV800）

见 [`iv-x-d3b1r.md`](iv-x-d3b1r.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxLate.reader_exact`、`NgxLate.reader_same` | 缓冲区中的字节加上读到的字节，等于取走的正文加上剩下的字节；剩下的与分段方式无关 | IV-O418 |
| `NgxLate.reader_tight` | 正文有一部分是后来读到的时，结束时两个缓冲区都是空的 | IV-O418，读取长度有 C 代码中的上界 |
| `NgxLate.no_lag` | 正文晚到的执行的终态，也由先读到相同字节的执行到达 | `SpecBodyEnd.copied_ok`（C 合同） |
| `NgxLateRun.brought`、`NgxLateRun.old_runs` | 每个新执行旁边有一个 `NgxInterim` 的执行，响应、编号、字节与当前对象相同；先前的执行都在内。不保持时间次序 | 对 `Expect` 的检查只看请求字段 |
| `NgxLateNext.exchange`、`NgxLateNext.exchange_text` | `R_0 ++ D = M ++ R_1`，`D` 是从请求开始到请求结束读到的全部字节，`M` 是请求的完整文本，下一个请求从 `R_1` 开始 | 后者要求连接上是合法请求 |
| `NgxLateNext.same_next` | 交接时已经取得的完整字节序列相同，下一个请求就得到相同的字节 | 同上 |
| `HccLate.late_order`、`HccLate.old_grun` | 三方时序中，每个接收方只有发送方已给出的字节；先前的执行都在内 | 无 |
| `HccLate.late_ngx`、`HccLate.late_partial` | nginx 已读的内容与未完成读取的区间 | 同 `HccFeed.feed_ngx`、`HccFeed.feed_partial` |
| `HccLate.late_interim`、`HccLate.late_observed` | 两个请求到齐后满足 `HccInterim.IJoint`；观察良构、一致，目标都能识别时是 `Safe` | `HccFeed.Done`、`HccPartial.Reading` |
| `HccLateWit.both_wait`、`HccLateWit.both_safe` | 两个请求在同一条后端连接上各自等到 100 才发送正文；同一终态的五种观察都是 `Safe` | 函数模型的运行 |
| `HccLateWit.both_order` | 对这个客户端的每个执行：HAProxy 有某个正文的字节时，它的输出已经含有对应的 100 | 客户端策略 `Waits2` |
| `HccLateWit.read_ahead` | 一次读取同时带来正文与下一个请求的 20 个字节，下一个请求从这些字节开始 | 没有读取上界的模型；定长正文在 C 代码中不出现 |

## 具体实现验证 IV-X-D3-B2-A：提前最终响应（IV801–IV830）

见 [`iv-x-d3b2a.md`](iv-x-d3b2a.md)。结果 C，两个子域达到 A。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxEarly.attributed`、`NgxEarly.attributed_after` | 每个最终响应属于一个已完成的请求，或者是最后一个事件，属于处理器手中的当前请求 | 对 `Expect` 的检查只看请求字段 |
| `NgxEarly.early_counted` | 每个请求至多一个最终响应 | 同上 |
| `NgxEarly.settled`、`NgxEarly.late_runs` | 没有提前响应的状态由 `NgxLateRun` 的执行到达；先前的执行都在内。不保持时间次序 | 同上 |
| `NgxFate.fate_past` | 已完成请求的正文，每个字节都为它取走，全部是处理或全部是丢弃 | IV-O419、IV-O420b |
| `NgxFate.fate_open`、`NgxFate.shut_stays` | 未完成请求中，读取位置之后的字节既没有处理也没有丢弃；连接关闭后保持不变 | 同上 |
| `NgxFate.reuse_done`、`NgxFate.no_reuse_early` | 连接交给下一个请求时，正文已经全部取走，响应已经写完；提前响应的状态不能直接复用 | 同上 |
| `NgxEarlyNext.early_exchange`、`NgxEarlyNext.second_ip` | 下一个请求从上一个请求的结尾开始；第二个请求已读的区间 | 后者要求连接上是合法请求 |
| `HccEarly.early_order` | 三方时序中，每个接收方只有发送方已给出的字节 | 函数模型 `HccEarly.egrun` |
| `HccEarly.early_observed` | 第二个请求的正文未读完、响应可以已写出时，观察良构、一致，目标都能识别时是 `Safe` | `HccEarly.Whole`：HAProxy 已读完两个请求；并且已写完它们 |
| `HccLess.less_Safe`、`HccLess.less_Gap` | 只减少读方的信息，`Safe` 保持；去掉写方的列表，成为 `Gap` | 原观察良构、一致 |
| `HccLess.unfinished_viol`、`HccLess.safe_needs_message` | 只列已写完的消息时判为 `Viol`；`Safe` 的记录必须列出响应所属的完整消息 | 只涉及 HCC v1 的定义；要求没有连接级响应 |
| `HccEarlyWit.early_runs` | 提前响应、随后丢弃正文、关闭、复用四种执行 | 函数模型的运行 |
| `HccEarlyWit.no_duty` | 没有 IV-O419 时，交接给下一请求的缓冲区仍包含上一请求的未处理正文 | 去掉前提的模型，不是关于 nginx 的结论 |
| `HccEarlyTwo.early_two_safe` | 第二个请求提前响应时的五种观察都是 `Safe`，去掉写方列表后是 `Gap` | 函数模型的状态；同样形状的状态由一次执行到达（`HccEarlyRun.run_safe`） |

## 具体实现验证 IV-X-D3-B2-B：提前响应的端到端证据（IV831–IV860）

见 [`iv-x-d3b2b.md`](iv-x-d3b2b.md)。结果 C，三个子项达到 A。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HapNums.forwarded`、`HapNums.relayed_unfinished` | 每条后端消息由哪个客户端请求生成，写给该请求的响应从哪里读到；请求可以未完成 | 只用 HAProxy 的执行 |
| `NgxPlace.begins_at`、`NgxPlace.answers_message` | nginx 的第 `n` 个请求对象从第 `n` 条消息的开头开始，编号为 `n` 的响应按这条消息的方法生成 | 连接上是合法请求文本的前缀 |
| `HccWhose.whose`、`HccWhose.whose_apart` | 回传给客户端的每个响应，对应一个客户端请求、一条后端消息与 nginx 的一个生成事件；按编号而不是内容区分 | IV-O419、IV-O420b；`HccWhose.Scene` |
| `NgxOctets.took_once`、`NgxOctets.apart`、`NgxOctets.handed_rest` | 每个位置至多取走一次；取走与丢弃的区间不重叠；下一个请求得到其后的全部字节 | IV-O419、IV-O420b |
| `HccOctets.where_is`、`HccOctets.taken_was` | 当前正文剩余的每个字节恰好处于四种状态之一；已取走的字节只属于一个请求 | 同上 |
| `HccOctets.lost_came`、`HccOctets.closed_run` | 延迟关闭丢弃的字节确实到达过；关闭之后已有的归属记录不再改变，新的字节仍可能到达 | 函数模型 `HccEarly.egrun` |
| `HccEarlyRun.run_all`、`HccEarlyRun.lingers` | 两个请求都被提前回答的一次完整执行；失败关闭与延迟关闭 | 函数模型的运行 |
| `HccEarlyRun.run_safe`、`HccEarlyRun.run_whose` | 执行到达的状态在 HCC v1 中是 `Safe`；第二个响应的归属 | 同上 |
| `HccXLess.safe_reads`、`HccXLess.unread_not_safe` | HCC-X v0.1 的 `Safe` 要求每个被回答的请求都被完整读取 | 只涉及 HCC-X v0.1 的定义 |
| `HccXRun.run_seen` | 同一次执行的七个状态在 HCC-X v0.1 中的判定 | 具体执行 |
| `HccXSeen.begun_not_safe`、`HccXRun.closed_never_safe`、`HccXRun.lingers_never_safe` | 当前请求未读完时不是 `Safe`；带着未读正文关闭之后永远不是 `Safe` | 后两条限于见证的配置 |

## 具体实现验证 IV-X-D3-B2-C：一般的 Safe（IV861–IV890）

见 [`iv-x-d3b2c.md`](iv-x-d3b2c.md)。结果 A。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HccXSafe.never_viol` | 任意执行的任意时刻，观察都不是 `Viol` | `HccXSafe.Env`；内容符合 `HccXSeen.Views`；列出正在写的消息 |
| `HccXSafe.settled_safe`、`HccXSafe.safe_iff`、`HccXSafe.two_verdicts` | 观察是 `Safe`，当且仅当状态已完成；否则是 `Gap` | 同上，并且声明写方的列表完整 |
| `HccXSafe.views_there` | 符合条件的内容存在 | `HccXSafe.Env` |
| `HccXSafe.settled_means` | 已完成时没有读到一半的请求，消息全部写出并取得，响应全部读到，每个正文都已取完 | 同上 |
| `HccXSafe.settled_whose` | 已完成时写给客户端的每个响应属于哪个请求 | 同上 |
| `NgxSpans.life_place`、`NgxSpans.ip_place` | nginx 的第 `n` 个请求对象占据第 `n` 条消息；当前请求的读取从它的开头开始 | 连接上是合法请求文本的前缀 |
| `HapSpans.texts_now`、`HapSpans.made_whole` | HAProxy 的消息都非空，只有最后一条可以不完整；完整消息的内容来自哪个请求 | 只用 HAProxy 的执行 |
| `HccPlainRun.run_plain` | 先读完正文再回答的执行 | 函数模型的运行 |
| `HccXSafeWit.closed_stays_gap` | 带着未读正文关闭之后，域内的后续状态都是 `Gap` | 见证的配置；后续状态仍在域内 |
| `HccXSafeWit.verdicts`、`HccXSafeWit.f_apart` | 九个状态由一般定理得到的判定；内容相同的两个请求各自的响应 | 具体执行 |

## 具体实现验证 IV-X-E1：完整两跳的转发一致性（IV891–IV920）

见 [`iv-x-e1.md`](iv-x-e1.md)。结果 A。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HccTwoSafe.two_never_viol` | 任意执行的任意时刻，两跳观察都不是 `TViol` | `HccTwoFirst.Env2`；内容符合 `HccTwoSeen.Views1` 与 `HccXSeen.Views` |
| `HccTwoSafe.two_safe`、`HccTwoSafe.two_safe_iff`、`HccTwoSafe.two_hop_verdicts` | 整链是 `TSafe`，当且仅当状态已完成（`HccTwoSafe.Settled2`）；否则是 `TGap` | 同上 |
| `HccTwoSafe.two_views` | 两跳符合条件的内容存在 | `HccTwoFirst.Env2` |
| `HccTwoSafe.proxy_evidence` | 每条消息由哪个客户端请求生成，每个响应由哪个 nginx 响应转来，两者经由同一条消息相连，没有重复 | 同上 |
| `HccTwoSafe.converted`、`HccTwoSafe.converted_back` | 请求与响应的转发符合 HCC-X 的转换条件 | 同上 |
| `HccTwoFirst.first_never_viol`、`HccTwoFirst.first_safe` | 客户端到 HAProxy 一跳不是 `Viol`；已完成则 `Safe` | 同上 |
| `HccClient.client_matches` | 按 RFC 9112 读取的客户端，读出的响应就是写出的响应的前若干个 | 收到的字节是响应文本序列的前缀 |
| `HapTaken.taken_at`、`HapTaken.taking_at` | HAProxy 读取的位置就是客户端请求的位置 | 只用 HAProxy 的执行；后者需要 IV-O411 |
| `HccTwoSafe.rest_reached` | 第二跳已完成、响应都已写出时，客户端可以读出全部响应 | `HccXSafe.Env` 等 |
| `HccTwoWit.early_two`、`HccTwoWit.reuse_two`、`HccTwoWit.unread_gap` | 提前响应、正文丢弃与连接复用；内容相同的两个请求，以及对调记录后的 `TViol`；客户端没有读取时是 `TGap` | 具体执行 |

## 具体实现验证 IV-X-FINAL：总报告（IV921–IV930）

见 [`iv-x-final.md`](iv-x-final.md)。这是引用 IV-X 的统一入口，所列定理已冻结。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HccTwoFinal.two_hop_final` | 域内执行的任一状态：内容存在，两跳观察良构且无冲突，`TSafe` 当且仅当已完成，否则 `TGap`；转发记录正确 | `HccTwoFirst.Env2` 与执行模型的合同 |
| `HccTwoFinal.chain_of_hops`、`HccTwoFinal.hops_settled` | 域内两跳各自 `Safe`，当且仅当整链 `TSafe` | 同上 |
| `HccTwoFinal.hops_not_chain` | 两份观察只有转发记录不同，两跳都是 `Safe`，整链一个是 `TSafe`，一个是 `TViol` | 具体观察；后一份没有执行见证 |

## 语义差分试点 IV-XI（IV931–IV940）

见 [`iv-xi.md`](iv-xi.md)。用户裁决：技术上记为 A（限静止状态），处置按 B。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaFinal.state_cover` | IV-X 的状态有一条 HF-X 加差分的执行，两跳观察与它的完全相等 | 状态静止（`HccTwoSafe.Settled2`）；`HccTwoFirst.Env2`；两侧角色愿意保持连接 |
| `DeltaTwo.two_safe` | HF-X 代理的任意执行是 `TSafe` | 连接普通而且静止，关联正确（`DeltaTwo.Straight`），转换保持含义（`DeltaTwo.Faithful`） |
| `DeltaFinal.state_safe` | IV-X 的静止状态在 v0.1 与 v0.2 判定下都安全，不用 IV-X 的安全定理 | 同第一行，不需要角色的条件 |
| `DeltaClauses.covered_iff` | 状态能被覆盖，当且仅当它静止 | `HccTwoFirst.Env2` |
| `DeltaFinal.part_front`、`DeltaFinal.part_back` | 正读到一条消息的一半时，没有任何 HF-X 执行的投影等于 IV-X 的观察 | 无 |
| `DeltaWit.crossed_run` | 线上相同的两条执行，一条 `TSafe`，一条把响应对调而是 `TViol` | 具体执行 |
| `DeltaChain.chain_covered` | IV-X 的一次运行被覆盖，对调它的转发记录之后没有差分执行与之相同 | 具体执行 |

## 差分执行语义 IV-XII-A（IV941–IV950）

见 [`iv-xii-a.md`](iv-xii-a.md)。结果 B。证明不依赖任何安全定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaDuo.lead` | 一条连接的 HF-X 执行可以从原处延伸到任何以后的计数，两个方向都在内 | `DeltaDuo.Fits`、`DeltaDuo.Before`；与实现无关 |
| `DeltaUp.up_on`、`DeltaUp.up_shows` | HAProxy 到 nginx：执行随程序延伸，字节、请求、响应与读取等于程序的记录 | `HccTwoFirst.Env2`、`DeltaUp.Stays`、`DeltaUp.Followable` |
| `DeltaDown.down_on`、`DeltaDown.down_shows` | 客户端到 HAProxy：同上 | `HccTwoFirst.Env2`、`DeltaDown.DFollowable`；客户端只写所给的请求 |
| `DeltaBoth.two_on`、`DeltaBoth.two_fork` | 同一次运行中两条执行一起延伸，跨跳关联不变；不同的未来共用同一对前缀 | 以上两行的条件 |
| `DeltaBoth.linked` | 每个写给客户端的响应，在两条执行中的实例、它们的请求与消息，由实现的记录关联 | `HccTwoFirst.Env2` |
| `DeltaBoth.declared_actual`、`DeltaWhose.origin_only` | 最终响应的声明来源有实际来源的见证：从可达状态出发、恰好写出它的一步，内容由所标的事件读入该流对象；在给定状态与对象上来源唯一。没有说这一步属于给定的历史 | 可达；不含 1xx |
| `DeltaEnds.ends_order`、`DeltaEnds.declared_generated`、`DeltaEnds.committed_kept` | 生成、写出、承诺、读到、确认五类终点的次序，与随延伸的保持 | HF-X 执行；与实现无关 |
| `DeltaMute.shut_silent`、`DeltaMute.closed_silent`、`DeltaMute.late_interim` | HF-X 不能跟随的三种延伸 | 无 |
| `DeltaForkEx.four_futures` | 一个前缀，四种未来：正常完成、丢弃正文、连接复用、连接关闭 | HF-X 层的具体执行，文本取自实现模型 |
| `DeltaBothWit.both_early`、`DeltaBothWit.both_twins` | 实现的运行上，非静止状态有这样一对执行并能延伸；内容相同的两个响应保持分开 | 具体执行；移动的只是客户端 |

## 响应执行语义 IV-XII-B（IV951–IV960）

见 [`iv-xii-b.md`](iv-xii-b.md)。结果 B。证明不依赖任何安全定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RplyPlus.path_down`、`RplyPlus.path_up` | 加上六个字段的运行，去掉字段后恰好是 IV-X 的运行；反过来每条 IV-X 的运行都由它得到 | 无另外条件 |
| `RplyLook.done_first`、`RplyPlus.looked_first` | 检查到终点之前没有终点；响应只在终点被检查到之后取走 | 可达 |
| `NgxShut.closed_quiet`、`RplyPlus.eof_closed`、`RplyPlus.ceof_closed` | 关闭之后不再写出；观察到关闭推出写方已关闭且字节全部到达 | 可达 |
| `DeltaPast.final_past`、`DeltaPast.interim_past` | 给定历史中，最终响应与 1xx 各由一步放进 HAProxy 的输出，由更早的一步读入同一个流对象，编号与记录相同；不含实际发送 | 任意给定历史；最终响应须标有来源 |
| `DeltaPast.read_once`、`DeltaPast.wrote_once` | 这样的读入与输出生成各只有一步 | 同上 |
| `DeltaReply.up_places`、`DeltaReply.up_looks` | HAProxy 读响应的位置与确认的终点，在 HF-X 执行中的位置 | `HccTwoFirst.Env2`，与该状态对应的执行 |
| `DeltaReply.down_places`、`DeltaReply.down_looks`、`DeltaReply.out_between` | 客户端同上；HAProxy 实际写出的位置在到达与生成之间 | 同上 |
| `DeltaReply.up_shut`、`DeltaReply.down_shut` | 写方关闭与观察到关闭可以接在执行末尾 | 同上；没有说之后还能延伸 |
| `DeltaReplyWit.both_move` | nginx 与 HAProxy 各自移动的五个非静止状态，同一对执行依次延伸 | 具体执行 |
| `DeltaReplyWit.places_apart`、`DeltaReplyWit.moments_apart` | 一个状态上写出 144、到达 25、检查 10、消费 0；nginx 已关闭而 HAProxy 尚未观察到，且从未声明关闭 | 具体执行 |

## 联合执行 IV-XII-C（IV961–IV970）

见 [`iv-xii-c.md`](iv-xii-c.md)。结果 B。证明不依赖任何安全定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaShut.shut_on`、`DeltaSide.side_on` | 服务端关闭写方向、客户端观察到末尾之后，HF-X 执行仍能延伸到以后的计数 | `DeltaShut.Quiet`；与实现无关 |
| `DeltaSent.d_step`、`DeltaSent.u_step` | 程序走一步，这条连接的执行从原处延伸；写出按实际发送计，关闭之后也成立 | `HccTwoFirst.Env2`、`DeltaSent.DFol` 或 `DeltaSent.UFol` |
| `DeltaJoint.plain` | 加上六个字段的历史，去掉字段后是 IV-X 的历史，时刻单调对应 | 无另外条件 |
| `DeltaJoint.joint_there` | 每段给定历史有联合执行 | `DeltaJoint.Dom` |
| `DeltaJoint.joint_on`、`DeltaJoint.joint_fork` | 任意联合执行随历史延长，原有的事件、先后与来源不变；两个未来共用同一前缀 | 更长的历史在域内 |
| `DeltaJoint.prec_order`、`DeltaJoint.same_step_open` | 先后是严格偏序；同一步内两条连接上的事件没有先后 | 无 |
| `DeltaJoint.source_first` | 响应的生成事件严格晚于读到其来源的事件 | 同 `joint_there`；第 0 段以后 |
| `DeltaJoint.caused_past`、`DeltaJoint.joint_past_origins` | 联合执行的来源就是 `DeltaPast` 在同一历史中找到的读入与输出步骤，其间满足 `Kept` 或 `Queued`；读入严格早于生成 | 从初始状态开始的历史 |
| `DeltaJoint.source_first_start` | 同 `source_first`，对所有生成事件成立 | 从初始状态开始的历史，在域内 |
| `DeltaJoint.sent_later` | 每个发出的字节属于唯一一个已生成的响应，内容与位置相同 | 同 `joint_there` |
| `DeltaJoint.client_ends`、`DeltaJoint.proxy_ends` | 读方观察到末尾时，写方已关闭，写出的字节全部到达，此后不再增加 | 同 `joint_there` |
| `DeltaJoint.causes_same` | 一段历史的所有联合执行有相同的来源 | 给定历史 |
| `DeltaJointWit.joint_moves` | 非静止运行上的联合执行：一个响应分两次发出，一次发送含两个响应；来源对调就不是联合执行 | 具体执行 |

## 响应流式转发 IV-XII-D（IV971–IV980）

见 [`iv-xii-d.md`](iv-xii-d.md)。证明不依赖任何安全定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RplyPart.opens_more`、`RplyPart.part_at` | 后来的字节不改变头部与已转发的部分；每个字节属于头部文本，或等于正文对应位置的字节 | 分块除外 |
| `RplyPart.opens_whole` | 有长度的响应到齐时，等待与不等待写出相同的字节 | 同上 |
| `RplyStream.made_at`、`RplyStream.got_from` | 每个字节都存在一次到达该状态的执行，其中有一步生成它，依据在那一步之前已到达并检查过 | 任意可达状态；给定历史上的唯一性见 `DeltaFlowJoint.octet_step`；完整响应的来源另引 IV-XII-B/C |
| `RplyStream.delivered_stays` | 已生成、已发送、已收到的都保持 | 同上 |
| `RplyStream.whose_stays`、`RplyStream.told_late` | 归属在转发头部时决定，转发途中不变，完成时日志照此登记 | 同上 |
| `RplyStream.completes` | 全部转发之后，原模型一次读写到达相同的位置 | 有长度的响应，两侧未关闭 |
| `RplyStream.until_reads` | 关闭定界：看到关闭后，任何前面部分都读作完整响应 | 头部可以严格读回；没有组合见证 |
| `RplyStream.missing_told`、`RplyStream.cut_told` | 有长度：缺任何内容都不读成响应，看到关闭之前与之后都如此 | 头部可以严格读回；不表示客户端已观察到关闭 |
| `RplyStream.waits_too`、`RplyStream.steps_down` | 与原模型的关系 | 无另外条件 |
| `RplyStream.not_yet`、`RplyStream.old_waits` | 响应没有到齐时原模型读不了它，流式模型已有额外输出 | 正在转发 |
| `DeltaStream.next_fixed`、`DeltaStream.no_follower` | HF-X 写到一半时下一个字节已固定，无法同时承接两个不同的正文延伸 | 保持已输出字节、共同执行前缀与 `Unwritten` |
| `DeltaStreamJoint.stream_joint` | 流式执行继续时，存在原模型历史的延伸；它在域内时，已有的联合执行随之延伸 | 后半句以所构造的历史满足 `DeltaJoint.Dom` 为前提 |
| `DeltaStreamWit.two_ways` | 同一个转发到一半的状态，一条走到完成，一条走到上游提前关闭 | 具体执行 |

## 流式联合执行 IV-XII-E（IV981–IV990）

见 [`iv-xii-e.md`](iv-xii-e.md)。证明不依赖任何安全定义。条件“域内”指 `DeltaFlowJoint.SDom`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaGrow.grow_open`、`DeltaGrow.grow_append`、`DeltaGrow.grow_finish`、`DeltaGrow.grow_abort` | 一条连接的执行开始、增加、结束、放弃一个响应，并保持计数 | 协议层，不涉及实现 |
| `DeltaFlowOn.flow_on` | 流式执行的每一步，都由执行末尾接上的事件对应；其中的生成事件恰为 `marks_of` | 前后状态在 IV-X 的域内，且满足 `SFol` |
| `DeltaFlowJoint.sjoint_there`、`DeltaFlowJoint.sjoint_on`、`DeltaFlowJoint.sjoint_fork` | 给定历史有联合执行；随历史延长，原有部分不变；两种后续共用前缀 | 域内 |
| `DeltaFlowJoint.sjoint_shows`、`DeltaFlowJoint.exec_runs` | 执行中写出、到达、生成的内容等于实现状态中的；执行在 `SRun` 内 | 域内；生成的部分要求响应已进入执行 |
| `DeltaFlowJoint.way_open`、`DeltaFlowJoint.way_lost` | 正在转发的响应处于已开始；上游提前关闭时处于已中止；客户端连接出错时，正文已全部转发的已生成完，否则已中止 | 域内；响应已进入执行 |
| `DeltaFlowJoint.unseen_step`、`DeltaFlowJoint.done_unseen`、`DeltaFlowJoint.lost_unseen`、`DeltaFlowJoint.flow_count` | 响应进入执行之前没有增量生成事件；此前完成的以后一次生成，此前丢失的不再出现；执行中响应的个数 | `DeltaFlowJoint.flow_count` 要求域内 |
| `DeltaFlowJoint.octet_step`、`DeltaFlowJoint.sent_after` | 给定历史中每个输出字节恰有一个生成步骤，且早于发送它的步骤 | 域内；历史开始之后产生的字节 |
| `DeltaFlowJoint.decided_one`、`DeltaFlowJoint.decision_moment`、`DeltaFlowJoint.way_fixed` | 响应的来源与决定时刻唯一；决定时头部或整条消息已经到达并检查过；转发途中不变 | 域内 |
| `DeltaFlowJoint.exec_kept` | 延长时读取规则、配置与已有事件不变 | 指执行的规则；HAProxy 自己的规则在历史中 |
| `DeltaFlowWit.joint_two_ways` | 转发到一半的同一个联合执行，延长到完成与提前关闭两种后续 | 具体执行 |

## SD 2.0 事实提取 IV-XII-F（IV991–IV1000）

见 [`iv-xii-f.md`](iv-xii-f.md)。这里只有 `DeltaFactTR` 与它的见证引用 SD 2.0。条件“域内”指 `DeltaFlowJoint.SDom`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaFact.up_view_is`、`DeltaFact.down_view_is`、`DeltaFact.going_view_is` | 从联合执行读出的事实，等于由实现状态直接算出的值 | 域内 |
| `DeltaFact.facts_free`、`DeltaFactTR.facts_iv_free` | 同一历史的任意两个联合执行给出相同的事实 | 域内 |
| `DeltaFact.start_choice` | 已开始但没有发出字节的请求依赖选择 | 域内；没有响应正在生成，连接未关闭，前面的请求已全部发出，还有下一个请求 |
| `DeltaFact.facts_kept`、`DeltaFactTR.facts_iv_kept`、`DeltaFact.done_stays` | 历史延长时原有事实保留；已完成的事实以后仍成立 | 域内；两条历史前缀相同 |
| `DeltaFact.facts_linked`、`DeltaFact.gave_asked`、`DeltaFact.going_asked` | 每个响应的上游来源、转发关联与所答复请求的位置 | 域内 |
| `DeltaFact.going_source` | 正在转发的正文就是来自上游、已经到达的字节 | 域内 |
| `DeltaFact.took_put`、`DeltaFact.read_gave` | 完整读取的消息已从同一位置发送到同一终点，且已到达 | 域内；请求不为空 |
| `DeltaFact.going_last`、`DeltaFact.going_stopped`、`DeltaFact.stop_stays` | 正在转发、已生成完、已放弃互不代替 | 域内 |
| `DeltaFact.stays_http`、`DeltaFactTR.over_there` | 两条连接始终留在 HTTP；每个最终响应的交换在 HTTP 内结束 | 域内 |
| `DeltaFirm.framed_when` | 定界决定在来源所记录的时刻作出，此后不变 | 域内 |
| `DeltaFirm.same_decision`、`DeltaFirm.firm_response` | 方法与头部相同则决定相同；域内任意历史中，完整读完的定长响应在决定所给的位置结束 | 域内；定长响应 |
| `DeltaFirm.close_no_end`、`DeltaFirm.chunks_not_firm` | 以关闭结束的响应、分块响应在读完头部时没有强承诺 | 后者是一个具体头部 |
| `DeltaFactWit.facts_two_ways`、`DeltaFactTRWit.said_two_ways` | 转发到一半、正常完成、上游提前关闭三种情形的事实 | 具体执行 |

## 具体实现没有 SD 2.0 失步 IV-XIII（IV1001–IV1015）

见 [`iv-xiii-a.md`](iv-xiii-a.md)。条件“域内”指 `DeltaFlowJoint.SDom`；都在函数模型上，带 IV-X 的可信前提。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaNoDesync.haproxy_nginx_sd2_no_desync` | 实现历史的行为不构成 `TRUnits.Desync_u` | 域内 |
| `DeltaNoDesync.iv_core`、`DeltaNoDesync.iv_core_units` | 实现事实满足 SD 2.0 的五项核心，加上单位之后也满足 | 域内；`k_stray`、`k_out` 部分是空真 |
| `DeltaNoDesync.iv_backed` | 每个行为都有对应的声明（`TRTwice.Backed` 的十一项） | 域内 |
| `DeltaNoDesync.iv_sourced`、`DeltaCore.come_sourced` | 被消费的字节都由写方发出；已到达的字节都属于写方的某条消息 | 域内 |
| `DeltaSeen.seen_is`、`DeltaSeen.seen_laid` | 从实现状态直接读出的事实，等于任意联合执行上的事实，且消息位置、读写边界、交换身份、转发来源及关闭行为满足规定的结构一致性条件 | 域内 |
| `DeltaOwn.own_read`、`DeltaOwn.own_took` | 读取的事实等于读方自己的记录 | 域内 |
| `DeltaNoDesync.deeds_octet` | 写上线的每个字节都属于一条登记的消息；请求有编号，响应有所答复的请求 | 域内 |
| `DeltaNoDesync.deeds_took`、`DeltaNoDesync.deeds_read`、`DeltaNoDesync.deeds_passing` | 读完的消息与正在转发的响应都登记为行为，逐字节登记消费 | `deeds_read` 要求域内 |
| `DeltaNoDesync.deeds_behalf` | 转发的每个请求都登记了它所代表的客户端请求 | 域内 |
| `DeltaNoDesync.deeds_passed`、`DeltaNoDesync.deeds_passed_on` | HAProxy 的第 `p` 个响应由 nginx 的第 `m` 个响应生成，回答记录中的那个客户端请求；正在转发的响应开始发送后也是如此 | 域内 |
| `DeltaNoDesync.passed_only`、`DeltaNoDesync.passed_apart` | 对同一个下游响应没有登记别的来源或请求；两个响应即使内容相同，位置与来源也各不相同 | 域内 |
| `DeltaNoDesync.way_decided`、`DeltaNoDesync.way_waiting`、`DeltaNoDesync.passed_begun` | 已决定转发、仍在缓冲、已经开始三种情形中登记了什么 | 域内 |
| `DeltaNoDesync.deeds_halfway`、`DeltaNoDesync.halfway_agrees` | 读到一半的消息登记为开头部分，逐字节登记消费；写方在同一位置为同一交换写了消息 | `halfway_agrees` 要求域内 |
| `DeltaNoDesync.deeds_all_read`、`DeltaPlaces.read_all` | 读方自己的读取位置之前，每个字节都已登记 | 域内 |
| `DeltaNoDesync.took_request`、`DeltaNoDesync.took_response`、`DeltaNoDesync.unsent_is` | 消费由读方自己的记录决定；没有来源等价于超出写方已写出的长度 | 域内 |
| `DeltaNoDesyncWit.reused_deeds`、`DeltaNoDesyncWit.early_deeds`、`DeltaNoDesyncWit.stream_deeds` | 双请求与连接复用、提前最终响应、流式转发与上游提前关闭中登记的行为 | 具体执行 |

## 任意一对实现（IV-R1–IV-R6）

见 [`iv-pair-reuse.md`](iv-pair-reuse.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaReuse.no_desync_any` | 从事实得到的行为不构成 `TRUnits.Desync_u`；陈述与证明不使用任何实现的常量 | `DeltaLaid.Laid`；读到一半的请求与响应，写方在同一起点、为同一交换至少写出了这么多 |
| `DeltaGiveUp.no_desync_up` | 登记写方放弃没写完的请求之后，结论仍成立 | 同上；写方关闭之后不再写出字节 |
| `DeltaGiveUp.up_not_read` | 被放弃的请求没有被读方当作完整请求 | 同上 |

## 任意字节的客户端 IV-XIV-B（IV1027–IV1042）

见 [`iv-xiv-b.md`](iv-xiv-b.md)。条件“域内”指 `DeltaAnySafe.Wide`；都在函数模型上，带 IV-XIII 的可信前提与 IV-O444。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaAnySafe.any_no_desync` | HAProxy 到 nginx 一跳及转发、回传归属的行为不构成 `TRUnits.Desync_u`；客户端的请求方向没有登记，不作结论 | 域内 |
| `DeltaAnyText.texts_any` | HAProxy 写给 nginx 的每条消息恰好是严格语法的一个请求 | 转发的目标与 `Host` 合乎语法 |
| `DeltaTable.table_laid` | 有序且只增不改的表满足 `Laid` 的 18 个条款 | 无关实现 |
| `DeltaAnyRefuse.sound_w`、`DeltaAnyRefuse.on_w` | 实现状态的表有序，每一步只增不改，HAProxy 拒绝的情形在内 | 单个状态的域条件 |
| `DeltaAnyAll.all_octet`、`DeltaAnyAll.all_took`、`DeltaAnyAll.all_read`、`DeltaAnyAll.all_half`、`DeltaAnyAll.all_framed` | 两个程序写出的每个字节、读完或读到一半的每条消息都有登记 | 域内 |
| `DeltaAnyAll.all_behalf`、`DeltaAnyAll.all_passed`、`DeltaAnyAll.all_sources` | 每个转发的请求与响应都登记了来源；HAProxy 的响应要么来自 nginx，要么是拒绝时自己写的 | 域内 |
| `DeltaAnyAll.all_own`、`DeltaAnyAll.own_apart` | 拒绝时的响应登记了为哪个请求生成，没有登记为 nginx 响应的转发 | 域内 |
| `DeltaAnyOld.old_wide`、`DeltaAnyOld.old_facts`、`DeltaAnyOld.old_deeds`、`DeltaAnyOld.old_took`、`DeltaAnyOld.old_unsent` | IV-XIII 的执行域包含在新执行域中，事实与行为一致，客户端自己的行为除外 | `DeltaFlowJoint.SDom` 内 |
| `DeltaAnyStage.cm_marks` | 有一个解析器实例满足全部前提 | 具体实例 |
| `DeltaAnyWit.refused_run`、`DeltaAnyWit.refused_deeds`、`DeltaAnyWit.old_never` | 一个请求转发并应答之后，下一个被拒绝：nginx 没有收到它的字节；旧域中没有这样的状态 | 具体执行 |

## 总长未知的请求 IV-XIV-D1（IV1043–IV1052）

见 [`iv-xiv-d1.md`](iv-xiv-d1.md)。前五行与实现无关；后两行是 HAProxy 读取模型上的见证，不是 HAProxy + nginx 的安全结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaPend.no_desync_g` | 没有 SD 2.0 失步，含总长未知与被放弃的请求 | `Laid_g`；请求方向部分读取的对应（`Ask`）；响应方向部分读取的对应（`Rsp`）；关闭发送方向之后不再写出请求字节（`Stop`） |
| `DeltaPend.four_places`、`DeltaPend.given_up`、`DeltaPend.closed_sends_none` | 四个位置依次不减；放弃生成之后已生成的位置不变，关闭之后已写出的位置不变 | 同上；一个时刻只有一个发送进度 |
| `DeltaPend.places_in_order`、`DeltaPend.under_not_read` | 已消费、已写出、已生成、最终确定依次不减；被放弃的请求没有被读作完整 | 同上 |
| `DeltaPend.laid_embeds`、`DeltaPend.did_embeds_h`、`DeltaPend.no_desync_before` | 原有的事实、行为与无失步结论是其中一种情形 | `Laid` |
| `DeltaPend.did_g_more`、`DeltaPendTab.asked_up` | 历史延伸时，已登记的行为与请求保持 | 事实增加；表只增不改 |
| `DeltaPendTab.table_laid_g` | 有序且只增不改的表满足 `Laid_g` | `Sound_w`、`On_w` |
| `DeltaPendWit.unknown_reached`、`DeltaPendWit.over_there`、`DeltaPendWit.cut_there` | 总长未知的状态可达，并有三种后续：两种不同的总长，以及放弃 | 具体执行 |
| `DeltaPendWit.no_length` | 在那个时刻登记任何总长，都与其中一种后续矛盾 | 同上 |

## 分块请求 IV-XIV-D2-A（IV1053–IV1062）

见 [`iv-xiv-d2.md`](iv-xiv-d2.md)。条件“域内”指 `DeltaChunkSafe.Cwide`，都在函数模型上，带 IV-XIV-B 的可信前提；分块请求是连接上的最后一个请求。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DeltaChunkOut.out_whole`、`DeltaChunkOut.no_end_before`、`DeltaChunkHead.chunk_message` | HAProxy 写出的内容写完时恰好是一个请求，写完之前任何前段都不是 | 头部记录符合语法，由 `DeltaChunkRead.chunk_good` 给出 |
| `DeltaChunkRun.read_whole` | nginx 读完时，HAProxy 已写完，全部字节已到达，内容对应 | 域内 |
| `DeltaChunkContent.follows`、`DeltaChunkContent.content_same` | 交出的内容是已读内容的前段；nginx 读完时与 HAProxy 从客户端读到的相同 | 域内 |
| `DeltaChunkSafe.c_laid`、`DeltaChunkSafe.c_places` | 事实满足 `Laid_g`；四个位置依次不减 | 域内 |
| `DeltaChunkSafe.chunk_no_desync` | HAProxy 到 nginx 一跳，以及转发与回传的归属，没有 SD 2.0 失步 | 域内；客户端的请求方向不作结论 |
| `DeltaChunkSafe.c_embeds`、`DeltaChunkSafe.c_deeds_before` | IV-XIV-B 的历史是其中一种情形，行为相同 | `DeltaAnySafe.Wide` |
| `DeltaChunkAll.c_octet`、`DeltaChunkAll.chunk_took`、`DeltaChunkAll.chunk_half`、`DeltaChunkAll.chunk_behalf` | 写出的每个字节、每次读取与转发关系都有登记的行为 | 域内 |
| `DeltaChunkWit.both_ways` | 末尾没有决定的中间状态可达，有读完与被放弃两种后续 | 具体执行 |

## 实现差分语义库 DELTA-I（DELTA01–DELTA10）

见 [`delta-i.md`](delta-i.md)。证明不依赖任何安全定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JointCorr.iv_there` | IV 的组合的每个可达状态，在两个独立模型的组合中都有对应的可达状态 | 无另外条件 |
| `JointCorr.iv_back` | 反向 | 源站只给出 IV 的响应；HAProxy 首次读取拿到客户端已发送的全部字节 |
| `JointCorr.same_view` | 对应的状态在四个方向上字节相同，读写事件、响应与请求的记录相同 | 状态对应 |
| `JointCorr.more_responses` | 源站有 IV 的 nginx 不给出的响应 | 具体响应 |
| `HapCorr.hap_there`、`HapCorr.hap_back` | HAProxy 的两个模型逐步相同 | 状态对应 |
| `NgxCorr.ngx_there`、`NgxCorr.ngx_back` | nginx 的两个模型逐步相同 | 后者限于 IV 的响应 |
| `RoleRun.haproxy_nginx`、`RoleRun.nginx_nginx` | 每一时刻，每个程序读到的都是对方所写的前面一部分 | 无另外条件；不表示双方对消息边界看法一致 |
| `NgxOrigin.origin_grows`、`HapFacts.hap_grows`、`NgxProxyFacts.px_grows` | 通信事实沿每一步只增加 | 任意状态 |
| `HapFacts.hap_paired`、`NgxProxyFacts.px_paired` | 转发给一个请求的响应，回答的是由它生成的上游请求 | 可达状态 |
| `NgxProxyFacts.px_wire`、`NgxProxyFacts.px_request` | nginx 代理每条上游连接上是依次相接的完整请求，每个由一个读完整的客户端请求生成 | 可达状态 |
| `NgxNormal.origin_normal`、`HapNormal.hap_normal`、`NgxProxyNormal.proxy_normal`、`RoleRun.normal_run` | 三个角色与 HAProxy 接 nginx 的正常通信 | 具体执行 |

## 实现差分语义库 DELTA-II-A（DELTA11–DELTA20）

见 [`delta-ii-a.md`](delta-ii-a.md)。证明不使用 SD 2.0 的定义；一致性不在前提里。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ReqAgree.request_agree` | 源站读完的请求与代理写出的同序号请求，边界、方法、目标、版本、字段与正文相同 | 两侧的函数合同；`ReqAgree.Reach` |
| `ReqAgree.request_facts` | 同一结论的通信事实写法 | 同上 |
| `RespAgree.response_agree` | 代理读到的响应与源站给出的同序号响应，边界相同，都是同一个请求的最终响应 | 同上；`RespAgree.Expecting`；数的上限 |
| `RespAgree.response_head` | 代理读到的头部就是源站给出的头部 | 同上 |
| `RespAgree.response_facts` | 边界与归属的通信事实写法 | 同上 |
| `ReqMade.made_whole` | 代理生成的上游请求是严格文法下的一条完整消息 | `ReqMade.InDomain`；数的上限 |
| `NgxReadsAs.origin_place`、`NgxReadsAs.origin_holds` | 源站对任意一串合法请求读出的边界与内容 | 源站的函数合同；数的上限 |
| `RespHead.head_read`、`RespHead.frame_len` | nginx 源站的任意响应，由代理读出的头部与正文长度 | 源站的响应域 |
| `PairRun.exchange`、`PairRun.exchange_fits` | 一次完整通信，途中三个非静止时刻，都满足上面各定理的条件 | 具体执行 |

## 实现差分语义库 DELTA-II-B（DELTA21–DELTA30）

见 [`delta-ii-b.md`](delta-ii-b.md)。执行域是 `ReuseAgree.Domain`，函数合同与 DELTA-II-A 相同。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxProxyLife.request_conserved`、`ReuseAgree.origin_conserved` | 读完整的每个请求恰好是完成、进行中、放弃之一 | 角色自己的可达状态 |
| `NgxProxyLife.attempt_conserved` | 每次上游尝试恰好是已答复、进行中、已丢弃之一；除最后一次外都已答复 | 代理的可达状态 |
| `NgxProxyLife.answered_once`、`NgxProxyLife.passed_once`、`NgxProxyLife.source_whole` | 一个请求至多一次尝试得到最终响应；每条最终响应转发一次；下游完整当且仅当上游读到结尾 | 同上 |
| `ReuseAgree.reuse_settled`、`ReuseAgree.settled_stays` | 同一连接上后面的事务出现时，前面的都已结算，并且两者分开；结算之后不再改变 | 执行域 |
| `ReuseAgree.reuse_moment`、`ReuseAgree.idle_quiet`、`ReuseAgree.done_clean` | 复用时、空闲时、用完一条响应时，连接上没有多余的字节 | 同上 |
| `ReuseAgree.stages`、`ReuseAgree.response_conserved` | 已生成、已写出、已到达、已读的位置依次不增；源站的每条响应都有去向 | 同上 |
| `PartRead.part_response`、`PartRead.part_request`、`PartRead.part_handed` | 读到一半的消息，已读部分就是对方那条消息的前面一部分 | 同上；第二条另要求源站没有拒绝请求，DELTA-III-A 去掉了它 |
| `PassOn.passed_on`、`PassOn.passed_same`、`PassOn.passed_apart` | 下游响应的完整因果链；归属不变；不同的请求不共用一条上游响应 | 同上 |
| `PassOn.own_made` | 代理自己的响应是完整的错误响应，没有上游来源 | 代理的可达状态 |
| `ReuseAgree.domain_front`、`ReuseAgree.domain_all` | 执行域对前缀封闭 | 无另外条件 |
| `PairTwo.two_exchanges`、`PairTwo.two_fit` | 同一条上游连接上 `HEAD` 之后接 `POST`，两者都完成，满足上面各定理的条件 | 具体执行 |

## 实现差分语义库 DELTA-III-A（DELTA41–DELTA50）

见 [`delta-iii-a.md`](delta-iii-a.md)。函数合同与 DELTA-II-A 相同。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxRefuse.refused_split` | 源站带拒绝的执行，是原来的执行，或原来的执行加一个最后的响应与不再读入请求的尾部 | 源站的可达状态 |
| `NgxOrigin.unmodified_text` | 304 没有长度、正文与被清掉的字段，连接的决定不变 | 源站的响应域 |
| `Refused.old_is_wide`、`Refused.joint_split` | 联合执行的同一归结，两个方向 | 无另外条件 |
| `Refused.refused_at` | 拒绝之后：恰好多一个完整的最终响应，它的编号，它回答代理的哪个请求，以及之后的请求都不会读完 | `ReqAgree.Reach`；函数合同 |
| `NgxEnds.one_end`、`NgxEnds.completed_stays`、`NgxEnds.abandoned_stays` | 源站的每个请求恰好是已读完、已放弃、仍开放之一；前两种不再改变 | 任意状态；后两条沿每一步 |
| `NgxProxyOctets.octet_class`、`NgxProxyOctets.drop_only`、`Octets.none_dropped` | 代理从服务器收到的每个字节恰好是读作消息、丢弃、仍在缓冲区之一；只有一种步骤丢弃字节；nginx 接 nginx 的执行域内不丢弃 | 前两条对任意服务器；后一条用 `ReuseAgree.Domain` |
| `RoleEnds.settled_open`、`RoleEnds.next_closes`、`RoleEnds.closed_stays` | 代理结算后，联合事务已关闭或在源站仍开放；源站处理下一个请求时已关闭；关闭后不再改变 | 无另外条件 |
| `EarlyRun.early_answer` | 代理已结算而源站没有读完；之后既可以读完，也可以放弃 | 具体执行 |
| `PartAll.goes_iff`、`PartAll.part_every` | 部分读取的结论对域内每个状态成立，不要求源站没有拒绝 | `ReuseAgree.Domain`；函数合同 |
| `NgxRefuseNormal.refused_400`、`NgxRefuseNormal.refused_head`、`NgxRefuseNormal.refused_nine`、`NgxRefuseNormal.served_nine` | 四种错误响应与 HTTP/0.9 形式的见证 | 具体执行，单个角色 |

## 实现差分语义库 DELTA-II-C（DELTA31–DELTA40）

见 [`delta-ii-c.md`](delta-ii-c.md)。执行域与函数合同与 DELTA-II-B 相同。没有安全结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Hist.run_hist`、`Hist.hist_run` | 可达状态恰好是某个历史的最后一个状态 | 无另外条件 |
| `Hist.since_some`、`Hist.since_one`、`Hist.since_same` | 出现过的事实有唯一的首次时刻，历史延长后不变 | 无另外条件 |
| `PairFacts.lasting_along`、`PairFacts.fact_kept` | 持久的事实一直成立；曾经成立的事实在更长的历史中仍然曾经成立 | 前者在执行域内 |
| `PairFacts.lined_up`、`PairFacts.octet_moments` | 上游连接上字节的五个位置依次不增；每个取用的字节，五个时刻依次不减 | 执行域 |
| `PairFacts.decided_right`、`PairFacts.decided_moment` | 定界决定与写方的边界相同，不晚于读完，不改变 | 执行域 |
| `PairFacts.away_split`、`PairFacts.in_msg_is` | 代理移走的上游字节恰好是取用与丢弃之一；取用只由消息的区间决定 | 任意状态 |
| `PairAll.put_there`、`PairAll.taken_there`、`PairAll.nothing_silent` | 生成的、源站取用的每个字节都属于一条消息；一步之后没有新事实，所列的通信状态分量就没有变化 | 依次为代理的可达状态、执行域、任意一步 |
| `PairAll.stop_seen`、`PairAll.stop_facts` | 源站中断请求之后，此前取用的字节仍是历史中的事实，属于代理的那条请求 | 执行域 |
| `PairOctets.none_lost`、`PairOctets.away_consumed` | 代理不丢弃响应的字节，移走的每个字节都属于某条响应 | 执行域 |
| `PairCause.gave_cause`、`PairCause.passed_cause`、`PairCause.all_caused` | 上游响应与下游响应的完整因果，含提前响应；没有遗漏 | 执行域 |
| `PairCause.cause_moments`、`PairCause.body_read` | 因果各环的时刻依次不减；转发的正文字节先已读到 | 同上 |
| `PairCause.answer_there`、`PairCause.gave_got`、`PairCause.passed_got` | 最终响应所回答的请求实例存在 | 同上 |
| `PairCause.start_one`、`PairCause.spans_apart`、`PairCause.request_fate` | 消息的身份固定，互不重叠；请求恰好处于三种状态之一 | 同上 |
| `PairStop.shut_for_ever`、`PairStop.broken_never_whole`、`PairStop.given_up_from` | 关闭之后不再写出；没有写完的消息不会被当作完整；下游截断的来源 | 同上 |
| `PairSD.facts_d_kept`、`PairSD.deeds_d_kept`、`PairSD.exchange_told` | 到 SD 2.0 的映射随历史延长保持；完整的交换在映射中每一环都在 | 前两条无另外条件 |
| `PairSDWit.two_told`、`PairSDWit.two_units` | 两个交换的映射结果 | 具体执行 |

## 客户端、nginx 代理与 nginx 源站没有失步 IV-XV（IV1200–IV1244）

见 [`iv-xv.md`](iv-xv.md)。都在函数模型上；条件“域内”，第一步指 `ReuseAgree.Domain`，第二步指 `ClientRun.Domain_w`；另有两个 nginx 的函数合同。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PairLined.no_desync_lined` | 满足 `Lined` 的事实给出的行为不构成 `TRUnits.Desync_u`；不使用任何实现的常量 | `PairLined.Lined` |
| `PairInst.pair_lined`、`WholeLined.whole_lined` | 两个 nginx 的事实、加上客户端之后的事实，都满足 `Lined` | 域内 |
| `PairSafe.pair_safe`、`PairSafe.pair_core`、`PairSafe.pair_backed` | 上游连接与代理内部没有失步，核心与 `Backed` 成立 | 域内；不涉及客户端 |
| `PairCover.all_shown`、`PairCover.response_asked` | 两个 nginx 的每个事实都有对应的声明与行为，或有不产生行为的依据；每条响应都有服务器读过的请求 | 域内 |
| `WireLen.request_len`、`BodyCount.length_ends` | 按长度读的请求与原文对应，nginx 算出的正文结尾就是请求原文的结尾 | 请求按长度定界；没有计数的条件 |
| `BodyCount.ip_place`、`BodyCount.hand_klog`、`NgxReadsAs.origin_hand` | 正在读的请求在哪里、是哪一个；对代理与源站都成立 | 没有拒绝；对按分块读的请求，从它开始的整个剩余字节串须在范围内（`BodyCount.Fit`），两个 nginx 的执行都满足它 |
| `BodyCount.begins_at`、`BodyCount.life_ends`、`BodyCount.life_holds` | 连接上每个请求从哪里开始、到哪里结束、内容是什么，对连接的总字节数没有上限 | `BodyCount.Fit`：按长度读的请求没有条件 |
| `FrontReads.span_in` | 代理读到的第 `j` 个请求是客户端生成的第 `j` 个，部分读取时也一样 | 域内 |
| `ClientTexts.read_whole`、`ClientTexts.read_part` | 客户端按 RFC 9112 读 nginx 的响应，恰好在结尾结束；只到一部分时知道没有完 | nginx 源站的响应域与 100 |
| `ClientRun.wrun_joint` | 去掉客户端之后，是 DELTA 的执行 | 无另外条件 |
| `ClientOwn.reads_all` | 客户端读走的第 `i` 条消息是代理写的第 `i` 条，计数等于代理的编号 | 域内 |
| `WholeSafe.whole_safe`、`WholeSafe.whole_core`、`WholeSafe.whole_backed` | 整条链路没有失步，核心与 `Backed` 成立 | 域内 |
| `WholeBefore.domain_before_included`、`WholeBefore.whole_safe_before_O13BC` | 删除两个总字节数上限之前的执行域包含于现在的执行域；旧域上的安全结论由现在的 `whole_safe` 得到 | 没有证明包含是严格的 |
| `WholeSafe.whole_right` | 客户端与代理把响应归给同一个请求；来自源站的响应，回答的是由它生成的上游请求 | 域内 |
| `WholeSafe.client_reads`、`WholeSafe.client_stays` | 客户端不拒绝、不跳过响应，不丢弃字节，不离开 HTTP | 域内 |
| `WholeSafe.whole_seen`、`WholeSafe.did_into` | 三方的每个事实都进入判断；第一步的行为都在整条链路中 | 域内 |
| `PairBound.passed_only`、`PairBound.behalf_only`、`PairBound.own_only` | 登记在一个位置上的转发、代表与自产，只能来自这个位置上的那条消息 | `Lined` 与 `PairBound.Sourced`；两个 nginx 满足（`PairBound.pair_sourced`） |
| `WholeBound.source_bound`、`WholeBound.behalf_bound`、`WholeBound.own_bound`、`WholeBound.whole_apart` | 整条链路中，每个行为绑定到编号所指的消息与客户端自己写出的请求；响应、来源、请求的位置一一对应，不比较内容 | 域内 |
| `ClientTold.octet_is` | 到达客户端的每个字节恰好处于已读走、读到一半、只是到达之一 | 域内 |
| `ClientTold.head_open`、`ClientTold.head_open_none`、`ClientTold.held_later` | 响应头部不完整时，客户端不能读出也不能拒绝，没有任何行为涉及这些字节；以后读到时从同一位置开始，归属不变 | 域内 |
| `ClientTold.step_told`、`ClientTold.quit_told` | 客户端的每一步产生哪些事实；放弃时一定有 `Quit` | 域内 |
| `WholeWit.open_whole` | 客户端只有响应前五个字节的执行 | 具体执行 |
| `WholeWit.whole_two`、`WholeWit.whole_sharp`、`PairSafe.two_sharp` | 两次交换的执行；多算一个字节的归属就构成失步 | 具体执行 |

## 实现差分语义库 DELTA-III-B（DELTA51–DELTA60）

见 [`delta-iii-b.md`](delta-iii-b.md)。函数合同与 DELTA-II-A 相同。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RefusedReads.refused_agree` | 代理读到的响应与源站给出的同序号响应一致，也包括拒绝时的错误响应 | `ReqAgree.Reach`；错误响应的长度有上限；函数合同 |
| `RefusedReads.refused_shape` | 源站从不因请求行的语法或版本拒绝代理的请求；错误响应按代理的方法定界，总有头部 | `ReuseAgree.Domain`；函数合同 |
| `RefusedRun.refused_history`、`RefusedRun.refused_run_agrees` | 源站拒绝代理写出的合法请求，代理读完错误响应并转发 | 具体执行 |
| `BothRefuse.wide_split` | 双方都可拒绝的执行，在上游连接上与代理没有拒绝的某个执行相同；或者客户端有过 HTTP/0.9 形式的请求 | 函数合同 |
| `BothRefuse.both_agree`、`BothRefuse.both_placed` | 响应的一致性与拒绝的定位在这个更大的集合上成立 | 同上；`ReqAgree.Reach` |
| `NgxProxyWide.wide_good`、`NgxProxyWide.wide_source` | 代理拒绝时，请求、上游尝试与响应来源的守恒继续成立 | 代理的可达状态 |
| `NgxProxyWide.refusal_local`、`NgxProxyWide.refused_tail` | 代理的拒绝恰好给出一个自己的响应，不接触服务器；之后不再读入请求 | 同上 |
| `NgxInst.one_state`、`NgxInst.next_state`、`NgxInst.response_started` | 请求实例的四种状态恰好一种成立；状态的先后；每个响应都属于已有的实例 | 前一条任意状态 |
| `NgxLook.refusal_looks`、`RefusedLook.open_look`、`RefusedLook.joint_look` | 拒绝那一步里解析器看到了哪里，以及它是代理哪个请求的哪一段 | 后一条在 `ReuseAgree.Domain` 内 |
| `RefusedLook.nine_ends`、`RefusedReads.origin_not_nine` | HTTP/0.9 形式的请求的终点；代理写出的请求不会被读成这种形式 | 前者无另外条件 |
| `NgxProxyVersions.proxy_refuses`、`NgxProxyVersions.proxy_nine`、`NgxProxyVersions.proxy_ten`、`NgxProxyVersions.proxy_ten_kept` | 代理的拒绝、HTTP/0.9 形式与 HTTP/1.0 的见证 | 具体执行，单个角色 |

## HTTP 标准安全性 HS-IV-E（HS165–HS170）

见 [`hs-iv-e-v1.md`](hs-iv-e-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSTrip.TripSent`、`HSTrip.trip_sent_octets`、`HSTrip.octets_trip_sent`、`HSTrip.trip_sent_iff` | 一次 `HFDuplex.Trip` 里客户端发出的字节正好是 `HSOct.OctetSender` 那个类 | 一个方向是 `Trip` 的 `t_sent`，另一个是 `HFDuplex.trip_full` |
| `HSTrip.server_says_allowed` | 形式化服务端取走的每条请求都是 HS 接收方条件允许的一次接受 | `HFServerRead.server_reads`、`Catalogue.every_profile_rfc`、`Ambiguity.allowed_accept_iff` |
| `HSTrip.ServerBacked`、`HSTrip.server_backed_compliant` | 每个答复都有一次 `ServerSays` 读作后盾的接收方满足 `HSDomain.ReaderCompliant`（反方向未证） | 上一条逐点套用 |
| `HSTrip.one_hop`、`HSTrip.trip_cut_exact` | 服务端拿到整条请求并取走它时，消费掉的字节数恰好等于客户端发出的字节数 | `HFDuplex.trip_request` |
| `HSTrip.trip_boundary` | 由这次交换造出的 SD 1.0 载体满足 `HopSI` 与 `Exclusive`，没有链式走私 | 上一条 ＋ `SDCore.boundary_no_smuggling` |
| `HSTrip.trip_no_read` | 只拿到一部分报文的服务端取不走任何请求，载体里没有接收方报文 | `HFDuplex.trip_cut_request` |
| `HSTrip.HFCompliant`、`HSTrip.hs_hf_no`、`HSTrip.hs_hf_not_yes` | 前提里只出现协议线关系的 NO 定理：每条写入是一次 `Trip` 的客户端一侧，接收方由 `ServerSays` 支撑 | 组合方式仍是 `HSMain.gexec` |
| `HSTrip.spec_server_backed`、`HSTrip.hs_hf_nonvacuous` | 域非空：RFC 读方 `be_spec lenient_req` 被 `ServerSays` 支撑；两条报文的执行里读方消息恰为 2 且无走私 | `Main.spec_accept` ＋ `HFServerRead.ServerSays` 的读构造子 |

## 实现差分语义库 DELTA-III-C（DELTA61–DELTA70）

见 [`delta-iii-c.md`](delta-iii-c.md)。函数合同与 DELTA-II-A 相同。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ChunkPass.body_agree` | 源站读完的请求与代理写出的同序号请求，边界、方法、目标、版本、字段与正文相同；客户端可以用分块正文，双方都可以拒绝 | `ChunkPass.Sent`；源站的函数合同；上游名不为空 |
| `ChunkPass.body_kept` | 源站读到的正文就是客户端那条消息的内容，没有 trailer | 同上；代理的函数合同；客户端的字节是严格文法下的一串消息；数的上限 |
| `ChunkPass.body_made`、`NgxProxyChunk.sent_content`、`NgxProxyChunk.sent_read` | 上游请求由已读完的客户端请求生成，正文是它的全部内容，长度字段正确 | 第一条为 `ChunkPass.Sent`、上游名不为空；后两条为代理的可达状态 |
| `NgxProxyChunk.unread_unsent` | 正文被拒绝或停在中途的请求，以后也不会有上游请求 | 代理的可达状态 |
| `NgxBodies.content_conserved`、`NgxBodies.absent_no_class`、`NgxBodies.not_come_no_class`、`NgxBodies.pending_behind`、`NgxBodies.one_way` | 已到达的内容恰好是已处理、等待、已丢弃之一；没有到达的位置与分块的编码不属于任何一类；同一请求只有一种取用方式 | 任一角色的可达状态 |
| `NgxBodies.completed_none_pending`、`NgxBodies.content_whole`、`NgxBodies.abandoned_stays_pending`、`NgxBodies.content_bounded` | 读完则没有等待；程序持有的就是全部内容；停止之后等待的内容不再被取用；内容不超过 1 MiB | 同上 |
| `NgxContent.content_at`、`NgxContent.reads_star`、`NgxContent.received_split` | 内容与它在连接上的位置；读取循环取到的恰好是越过的内容 | 只涉及字节 |
| `NgxWire.wire_end`、`NgxWire.grammar_end` | 逐字节解码的结束与内容，就是整段解析与文法的结束与内容 | nginx 的数的上限；后一条排除块中单独的 CR |
| `ChunkReads.places` | 角色读完的第 $n$ 个请求就是对端第 $n$ 条消息，边界与内容相同 | 对端的字节是合法请求串的前面一段；函数合同；数的上限 |
| `NgxChunk.body_old`、`NgxProxyChunk.old_is_body`、`ChunkPass.old_pair_is_body` | 原来的执行都在新的执行中，状态相同 | 无另外条件 |
| `ChunkRun.chunk_exchange`、`ChunkRun.chunk_exchange_fits` | 分块进、定长出、应答返回的完整通信，满足上面各定理的条件 | 具体执行 |
| `ChunkRun.half_proxy`、`NgxChunkNormal.chunk_normal`、`NgxChunkNormal.chunk_partial`、`NgxChunkNormal.chunk_refused`、`NgxChunkNormal.chunk_discarded` | 中途放弃、读完、部分读取、拒绝、丢弃的见证 | 具体执行，单个角色 |

## HTTP 标准安全性 HS-IV-F（HS171–HS180）

见 [`hs-iv-f-v1.md`](hs-iv-f-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSTrip.reader_compliant_server_backed`、`HSTrip.reader_compliant_iff` | `HSDomain.ReaderCompliant be ⟺ HSTrip.ServerBacked lim lv e be`，对任意限额、级别与结束状态 | `Ambiguity.allowed_accept_iff` ＋ `Mono.profile_le_lenient_req` ＋ `Mono.Req_mono` |
| `HSTrip.hf_compliant_iff` | HS-IV-E 与 HS-IV-D 的执行域逐点相同 | 上一条 ＋ `HSTrip.trip_sent_iff` |
| `HSTrip.trip_took`、`HSTrip.trip_got_boundary` | 从 `Trip` 的 `t_acts` 取出实际发生的读取；取走了请求时消费字节数恰为客户端发出的字节数，载体满足 `HopSI` 与 `Exclusive` | `HFDuplex.ServerActs` ＋ `HFServerRead.server_agree` |
| `HSTrip.TripObs`、`HSTrip.trip_obs_exists`、`HSTrip.hs_trip_exchange_no` | 没取走请求时读方观察为空；两个分支合成以 `Trip` 为直接前提的单次交换安全定理 | 上一条 ＋ `SDCore.boundary_no_smuggling` |
| `HSJoint.WriteSpan`、`HSJoint.conn_write_span` | 客户端自己的账：它发出的第 `i` 条请求占它写出那条流的 `[a, b)` | `HFClientConn.client_texts`、`HFMulti.texts_nth` |
| `HSJoint.ReadSpan`、`HSJoint.conn_span_sent` | 服务端自己的账：第 `i` 条日志记录前已消费 `a` 字节、这次读到 `b` 停下；取走请求的记录在客户端同一位置有请求 | `HFSeq.Sequence`、`HFConn.conn_requests` |
| `HSJoint.sequence_reading_det`、`HSJoint.conn_span_match` | 服务端在同一日志前缀下的余量唯一；同一位置两端的区间相等 | `HFMulti.conn_request_text` ＋ `HFOctets.req_one_cut` |
| `HSJoint.ncut`、`HSJoint.texts_ncut`、`HSJoint.texts_ncut_mono` | 切点是流自身的函数（规范读方连读 `n` 次），在 `[0, 请求数]` 上严格单调 | `Main.spec_complete` |
| `HSJoint.conn_obs`、`HSJoint.conn_write_at`、`HSJoint.conn_read_at` | 运行的 SD 1.0 观察；两端实际的区间就是这些切点 | 上面各条 |
| `HSJoint.conn_obs_si` | 该观察满足 `StructIntegrity`，读方消息 `Exclusive` | `HFConn.conn_requests` ＋ 切点严格单调 |
| `HSJoint.hs_conn_no`、`HSJoint.hs_conn_final` | `∀ c d k s, JRun c d jfresh (k, s) → ¬ ChainSmuggling (conn_obs k s) 0`，以及本轮结论的汇总 | 前提只有 `JRun`；`SDCore.boundary_no_smuggling` |
| `HSJoint.hs_conn_nonvacuous` | 非空：两条流水线 GET 的完整运行给出两条写方消息与两条读方消息，区间恰为流的两半 | `theories/HFMultiEx.v` 里那条两请求流水线的运行 ＋ `HFMulti.steady_run` |
| `HSJoint.conn_obs_refused` | 被服务端拒绝的日志记录在载体里不是读方消息 | 定义 |
| `HSTrip.hs_trip_no` | 单次交换的安全定理不再要求服务端已有完整请求 | `HFDuplex.trip_cut_request` ＋ 输入足够时的边界定理 |
| `HSJoint.Started`、`HSJoint.Written`、`HSJoint.Taken`、`HSJoint.conn_read_arrived`、`HSJoint.conn_read_written` | 已开始、已完整写出、已被取走三个位置分开；被取走的请求终点不超过已到达字节数，因而不超过已写出字节数 | `HFConn.conn_ends` 的 `Begins (s_all s) (c_out k)` |
| `HSJoint.conn_obs_out`、`HSJoint.conn_obs_out_si`、`HSJoint.hs_conn_out_no` | 只保留已完整写出请求的观察，其上同样没有链式走私 | 上一条 |
| `HSJoint.conn_started_not_written` | 三个位置互不相同：一条只走了一步 `K_start` 的运行里，请求已开始、未写出、未被取走 | 具体见证 |
| `HSJoint.hs_conn_closed` | 两条请求完成后关闭连接可达，关闭前后观察相等，关闭后仍然没有链式走私 | `HFClientConn.KStep` 的关闭构造子 ＋ `HFConn.kstep_out` |
| `HSJoint.conn_obs_response_blind`、`HSJoint.conn_obs_got_blind` | 观察里没有响应数据：两端的响应字段任意改动，hop 不变 | 定义 |

## HTTP 标准安全性 HS-IV-G（HS182–HS190）

见 [`hs-iv-g-v1.md`](hs-iv-g-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSAnswer.conn_said`、`HSAnswer.conn_reply`、`HSAnswer.conn_got` | 两端的响应记录都从运行里取出：服务端已答复记录的响应列表与字节，客户端每条响应归在哪条请求名下 | `HFServerConn.server_replies`、`server_reply`、`HFClientConn.client_owner` |
| `HSAnswer.RespDecided`、`HSAnswer.RespRead`、`HSAnswer.RespAttrib`、`HSAnswer.RespExact` | 归属的两种问法：客户端算在第 `i` 条请求名下的每条响应都是服务端为第 `i` 条记录写的；已读到最终响应的请求两边列表逐条对应 | 定义，只读 `s_said` 与 `c_got` |
| `HSAnswer.resp_attrib_octet_blind` | 归属表示里没有请求字节：两端的请求流任意改动，命题不变 | 定义 |
| `HSAnswer.resp_waiting_interim` | 还没读到最终响应的请求，名下只有临时响应 | `HFClientConn.KInv` 的 `ki_final` |
| `HSAnswer.resp_closed_no_answer` | 写侧不再打开以后，服务端不再归属任何响应 | 对 `HFServerConn.SStep` 逐构造子 |
| `HSAnswer.resp_attrib_steady` | 上游两个前提下归属成立 | `HFMulti.conn_responses` |
| `HSAnswer.conn_log_sent`、`HSAnswer.conn_done_sent` | 没有拒绝时，记录条数与已答复条数都不超过客户端发出的请求数 | `HFConn.conn_requests` ＋ `HFMulti.said_done` |
| `HSAnswer.sstep_log`、`HSAnswer.jstep_log`、`HSAnswer.no_refusal_grows`、`HSAnswer.jrun_steady` | 记录只增不减，末状态没有拒绝蕴涵整条运行都没有；于是 `HFMulti.Steady` 在这类运行上是定理 | 上一条 |
| `HSAnswer.framings_no_refusal` | `HFMulti.Framings` 只约束被拒绝的记录，无拒绝的运行自动满足 | 定义 |
| `HSAnswer.jrun_attrib`、`HSAnswer.resp_attrib_two` | 只以 `JRun` 与「这次运行没有拒绝」为前提的响应归属定理，及两条流水线 GET 的非空见证 | 以上各条 |
| `HSAnswer.framings_without_no_refusal` | 「没有拒绝」严格强于 `Framings` 所需 | 具体状态 |
| `HSAnswer.framings_can_fail`、`HSAnswer.log_length_unbounded`、`HSAnswer.two_ref_meets_steady_bound` | 约束点在拒绝路径上：记下的方法可以不一致，记录条数可以超过请求条数；后者不是 `Steady` 失效，同一状态仍满足 `s_done ≤ length (c_sent)`（状态级见证，未证可达） | 具体状态 |
| `HSAnswer.resp_stages` | 响应四个阶段分开，已读到最终响应的请求上四者都成立 | `HFMulti.received_decided`、`received_written`、`received_recorded` |
| `HSAnswer.RespSpan`、`HSAnswer.resp_group_span` | 已完成响应组的字节区间：两端账上是同一段字节，命题里带响应序号 i、前 i 组的文本与答复、第 i 条请求与记录（HS-F96） | `HFMulti.group_interval` |
| `HSAnswer.resp_closed_may_write` | 写侧关闭后仍可能送出剩余字节 | 具体状态 |
| `HSAnswer.hs_conn_both`、`HSAnswer.hs_conn_request_any` | 同一条运行两个方向并排：请求方向对所有运行成立，响应方向（本轮所证）要求没有拒绝 | `HSJoint.hs_conn_no` ＋ `HSAnswer.jrun_attrib` |

## HTTP 标准安全性 HS-IV-H（HS191–HS200）

见 [`hs-iv-h-v1.md`](hs-iv-h-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSRefuse.refused_source` | 日志里的状态码只有两个来源：语法允许的拒绝，或输入已结束而里面没有请求（那时只能是 400 或 408） | `HFServerRead.ServerSays` 逐构造子 |
| `HSRefuse.refused_prefix` | 状态码是在已到达字节的一个前缀上判定的，不是整条消息 | `HFSeq.RefusedAt` |
| `HSRefuse.refused_span` | 一条拒绝要么读过一整条消息（连接继续），要么一个字节都不消费，而那时它是最后一条、读取已停止 | `HFSeq.Sequence` 逐构造子 |
| `HSRefuse.refused_record_free` | `Sequence` 不约束记录里的方法字节；约束它的是 `HFServerConn.MayRefuse` 经 `HFDuplex.AnswersFor` | `HFSeq.Sequence` |
| `HSRefuse.conn_refused_text`、`HSRefuse.conn_refused_method` | 第 `i` 条拒绝是在客户端第 `i` 条请求开始处的字节上做的；记录的方法是那条请求的方法，否则既非 HEAD 亦非 CONNECT | `HFServerConn.log_refused_at`、`HFMulti.texts_nth`、`HFDuplex.refused_method` |
| `HSRefuse.HeadKnown`、`HSRefuse.conn_framings`、`HSRefuse.conn_framings_no_head` | `Framings` 只在「HEAD 在请求行读出前被拒绝」时可能失效；排除它即由 `JRun` 推出 | 上一条 |
| `HSRefuse.framings_head_known`、`HSRefuse.head_known_iff` | 反方向无需前提，故可达运行上 `HeadKnown` 与 `Framings` 等价——它是附加条件，不是被消掉的前提 | 布尔相等 |
| `HSRefuse.reading_count`、`HSRefuse.conn_log_reading` | 还在读取时，记录条数不超过客户端请求条数 | `HFSeq.reading_uncons`、`HFOctets.req_one_cut`、`HFSeq.passed_end` |
| `HSRefuse.conn_log_bound` | 一般情形 `length (s_log) ≤ length (c_sent) + 1` | 上一条 ＋ `HFSeq.sequence_split` |
| `HSRefuse.conn_done_log`、`HSRefuse.conn_done_bound`、`HSRefuse.conn_done_reading` | `s_done ≤ length (s_log)`，故同样的界对已决定的响应数成立 | `HFMulti.said_done`、`HFMulti.replies_length` |
| `HSRefuse.ref_run`、`HSRefuse.done_can_pass_sent`、`HSRefuse.log_can_pass_sent` | **可达运行**上 `s_done = 1 > 0 = length (c_sent)`，故 `¬ Steady`，且 `+1` 的界是紧的；同一状态里 `s_out = []`、`s_left ≠ []`，被突破的是已决定响应组数而非已写出字节 | `W_end`、`SS_incomplete`、`W_answer`、`HFConn.lift_server` |
| `HSRefuse.resp_integrity_without_steady` | 同一条见证上 `RespAttrib ∧ RespExact ∧ ¬Steady ∧ ¬NoRefusal`：全域逐执行意义下两个前提都不必要，但结论依赖空真的量化范围 | 上一条 ＋ `c_got = []`、`c_owner = 0` |
| `HSRefuse.conn_log_extra`、`HSRefuse.conn_done_cases` | 超出客户端请求的记录一定是最后一条拒绝、在下标 `length (c_sent)` 上、读取已停止；数量界只有两种情形 | 以上各条 ＋ `HFConn.conn_requests` |
| `HSRefuse.resp_attrib_head`、`HSRefuse.resp_stages_head`、`HSRefuse.resp_group_span_head` | 响应归属、四个阶段与响应组字节区间，前提里的 `Framings` 换成 `HeadKnown` | `HSAnswer` 对应三条 ＋ `HSRefuse.conn_framings` |
| `HSRefuse.hs_conn_answer` | 一条运行上两个方向并排：请求方向无条件无走私，`Framings` 由 `HeadKnown` 给出，两个计数界，无拒绝或 `Steady` 时的响应归属 | 以上各条 ＋ `HSJoint.hs_conn_no`、`HSAnswer.jrun_attrib` |

## HTTP 标准安全性 HS-IV-I（HS201–HS208）

见 [`hs-iv-i-v1.md`](hs-iv-i-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSSpan.SpanAt`、`HSSpan.span_at_bytes` | 两条流若是同一个前缀后接同一个块，则该块所占偏移上的字节相同 | 定义 ＋ `firstn`／`skipn` |
| `HSSpan.resp_span_at`、`HSSpan.resp_span_agree` | 第 `i` 个已完成响应组在服务端写出流与客户端已收入流的同一对偏移上字节完全相同 | `HSAnswer.resp_group_span`（经 `HFMulti.group_interval`） |
| `HSSpan.span_block_at` | 按偏移从一条流里取出那个块 | `firstn`／`skipn` |
| `HSSpan.grows_firstn`、`HSSpan.resp_span_fixed` | 连接继续走（含关写侧与关闭）之后仍是**同一对偏移**，组内字节不变；结论里直接给出四段字节相等与该序号上请求、响应组记录不变 | `HFMulti.interval_kept`、`completed_kept`、`gtexts_unique`、`grows_nth`、`wrote_unique` |
| `HSSpan.resp_span_kept_agree` | 同一组事实的推论形式 | 上两条 |
| `HSSpan.jrun_steady_if` | 所有从初态可达、且还能到达目标状态的中间状态都满足数量界时，`HFMulti.Steady` 成立 | 对 `HFConn.JRun` 归纳 |
| `HSSpan.jrun_steady_reading` | 同样范围内服务端都还在读取时 `Steady` 成立 | 上一条 ＋ `HSRefuse.conn_done_reading` |
| `HSSpan.hs_conn_span` | 一条运行上四件事并排：请求方向无走私、记录级归属、第 `i` 组的字节级一致、区间在后续步骤中不动 | 以上各条 ＋ `HSJoint.hs_conn_no`、`HSRefuse.resp_attrib_head` |

## HTTP 标准安全性 HS-IV-J（HS209–HS216）

见 [`hs-iv-j-v1.md`](hs-iv-j-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSParse.StrictAttrib` | 严格响应归属：客户端记在第 `i` 个请求名下的每条响应都来自服务端对第 `i` 条记录的决定，且该序号上客户端自己的请求列表里有一项（已登记，非已发出；匹配，非唯一来源） | 定义 |
| `HSParse.conn_got_request` | 客户端只会把响应记在自己请求列表已有的序号上 | `HFConn.JRun` ＋ `HFClientConn.client_owner` |
| `HSParse.strict_attrib_iff` | 可达运行上严格归属与 `HSAnswer.RespAttrib` 等价 | 上一条 |
| `HSParse.strict_attrib_no_refusal`、`HSParse.strict_attrib_head` | 没有拒绝、或 `Steady ∧ HeadKnown` 时严格归属成立 | `HSAnswer.jrun_attrib`、`HSRefuse.resp_attrib_head` |
| `HSParse.resp_span_parsed` | 第 `i` 组的那段字节是服务端为记录 `i` 决定的响应序列的文本，而该序列与客户端在该请求名下的记录逐条对应；桥是同一个 `s_said` 项，不是对区间的解析（HS-O48） | `HSSpan.resp_span_fixed` ＋ `HSAnswer.RespExact` |
| `HSParse.resp_five_stages` | 已完成的响应组上，决定、开始写、写完、字节到达两端账上、客户端记录与归属五者同时成立 | 上一条 ＋ `HSRefuse.resp_stages_head` |
| `HSParse.hs_conn_strict` | 一条运行上四件事并排：请求方向无走私（只依赖 `HFConn.JRun`）、两类运行上的严格归属（`HeadKnown` 只进 `Steady` 那一项）、客户端记账只挂自己列表已有的序号 | 以上各条 ＋ `HSJoint.hs_conn_no` |

## HTTP 标准安全性 HS-IV-K（HS217–HS224）

见 [`hs-iv-k-v1.md`](hs-iv-k-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSRead.resp_span_wrote` | 已完成响应组的区间里带着显式的 `HFDuplex.Wrote … false h` 见证与两段字节等式 | `HSAnswer.RespSpan` ＋ `HSSpan.span_block_at` |
| `HSRead.span_answers`、`HSRead.resp_span_answers` | 该组的字节后接任意字节，按 HF 客户端读取语义解析成的记录恰好是该组，且消费到区间末尾 | `HFDuplex.wrote_all` |
| `HSRead.span_records`、`HSRead.span_got_exact` | 站在区间起点的客户端有一条后继运行，记录正好多出该组本身 | `HFClientConn.answers_run` ＋ `HSRead.got_of_app`、`HSRead.got_of_pairs` |
| `HSRead.span_consumed` | 该后继运行的读取位置正是区间末尾，区间上的字节不变 | 上一条 ＋ `HSSpan.span_block_at` |
| `HSRead.answers_one`、`HSRead.span_read_back` | 同一串字节针对同一请求的两次完整解析逐条 `rsp_sim`，并停在同一字节 | `HFAssoc.answers_exchange` ＋ `Response.exchange_unique` |
| `HSRead.span_rest` | 任意完整解析读到的记录条数等于该组条数，且剩余字节恰好是该区间之后的字节（`CNext`／`CSwitched`；`CStop` 不携带剩余字节） | `HFDuplex.answers_wrote` |
| `HSRead.span_group_interim` | 100 Continue ＋ 最终响应的两条一组同样解析回两条记录 | `HFExpectEx.group_e` |
| `HSRead.sent_as_not_eq` | `HFDuplex.SentAs` 作为关系严格弱于相等（两个抽象响应；未在可达运行上造出这样一对） | 具体见证 |
| `HSRead.hs_span_read` | 一条结论里并排：区间字节、`Wrote` 见证、解析回该组、解析确定性、存在原样记下的运行，以及任意运行上只有 `SentAs` | 以上各条 ＋ `HSParse.resp_span_parsed` |

## HTTP 协议形式化 HF-I-A（HF01–HF10）

见 [`hf-i-a-v1.md`](hf-i-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFProcessing.recommended_allowed` | 遵守 SHOULD 的行为都是 MUST 级允许的行为 | 无 |
| `HFProcessing.allowed_lax` | 对缓存求值义务的严格读法包含于宽松读法 | 无 |
| `HFProcessing.exec_recommended`、`HFProcessing.exec_sound` | 参考算法的结果在两级规范关系之内 | 良构上下文；基础响应至多一个 Content-Type；前者还要求边界串合用 |
| `HFProcessing.processing_nonempty` | 总有一种允许的行为 | 良构上下文；每个可能的基础响应至多一个 Content-Type |
| `HFProcessing.allowed_not_unique`、`HFProcessing.recommended_not_unique` | 两级关系都不是函数 | 具体见证 |
| `HFConditional.prec_should_iff`、`HFConditional.hf_eval_verdict` | SHOULD 级裁决唯一，由 `eval_pre` 在 `hf_conds` 上算出 | 无 |
| `HFConditional.prec_must_char`、`HFConditional.prec_lax_char` | MUST 级与宽松读法各自多出的裁决的完整刻画 | 无 |
| `HFConditional.eval_pre_sound`、`HFConditional.cache_entries_sound` | `Conditional` 与 `CacheMore` 的入口与规范关系一致 | 源服务器；缓存上下文 |
| `HFProcessing.range_answer_allowed` | `AuditFixes.range_answer` 的结果是 MUST 级允许的 | 已准入，条件裁决已给出，边界串合用 |
| `HFProcessing.allowed_304`、`HFProcessing.allowed_412`、`HFProcessing.allowed_206`、`HFProcessing.allowed_416`、`HFProcessing.allowed_already` | 各响应的必要条件 | 无 |
| `HFProcessing.allowed_304_length` | 304 上的 Content-Length 等于所选表示的长度 | 良构上下文；基础响应是 200 |
| `HFProcessing.cache_forward_tags` | 缓存转发的 If-None-Match 中，每个标签来自客户端或同一目标的已存 200 | 良构上下文 |
| `HFProcessing.im_false_not_performed`、`HFProcessing.inm_false_only_304` | If-Match 为假时不执行方法；If-None-Match 为假的 GET、HEAD 只能得到 304 | 源服务器、已准入 |
| `HFProcessing.relay_never_evaluates`、`HFProcessing.early_answer_wins` | 中间代理不使用条件字段；重定向与早期错误优先于条件 | 相应角色 |
| `HFRegress.hf_d1`、`HFRegress.hf_d2`、`HFRegress.hf_d3`、`HFRegress.hf_d4` | 旧读法离开规范关系的四处，以及修正后的入口在同一请求上正确 | 具体见证 |

## HTTP 标准安全性 HS-IV-L A 组（HS225–HS231）

见 [`hs-iv-l-a-v1.md`](hs-iv-l-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSPipe.wrote_all_wait`、`HSPipe.span_answers_wait` | 队首请求已完成的响应组在任意等待队列尾 `os` 之前照样解析回该组，尾巴原样留下 | 对 `HFDuplex.Wrote` 归纳，同 `HFDuplex.wrote_all` |
| `HSPipe.span_records_wait`、`HSPipe.span_got_exact_wait` | 站在组首字节、队列为 `q :: os` 的客户端有一条后继运行，记录正好多出该组，队列剩下 `os` | 上一条 ＋ `HFClientConn.answers_run` |
| `HSPipe.span_end_cases` | `CKeep` 给剩余字节、`CTunnel` 给剩余字节与切换、`CClose` 给 `MClosed` | 上一条 |
| `HSPipe.group_no_refuse`、`HSPipe.group_no_skip` | 完整响应组已在输入前端时给不出 `CRefuse`，所以 `HFClientConn.KStep` 的 `K_skip` 构造子在该状态上不可达（部分字节的中间状态未覆盖，`HFMulti.no_refuse` 有一般形式） | `Response.RAllowed` ＋ `HFDuplex.rsp_octets_mono` ＋ `Response.rprofile_le_strict_floor` |
| `HSPipe.group_first`、`HSPipe.group_step_first` | 在组前端读出的响应与该组第一条 `rsp_sim`；会添记录的步骤只有 `K_interim` 与 `K_final` | `HFDuplex.front_read` ＋ 对 `HFClientConn.KStep` 的逐构造子检查 |
| `HSPipe.answers_keeps` | 后续字节到达、输入结束被获知都不推翻已有解析（`e <> EFin` 时） | `HFClientRead.client_keeps` |
| `HSPipe.answers_compose` | 一条解析派生接着另一条，序号用 `A_final` 的次数对齐 | 对 `HFAssoc.Answers` 归纳 ＋ `HFAssoc.answers_left` |

## HTTP 协议形式化 HF-I-B（HF11–HF20）

见 [`hf-i-b-v1.md`](hf-i-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFMethod.standard_safe`、`HFMethod.standard_idempotent` | 分类表中的方法在任何应用上安全、幂等 | 无 |
| `HFMethod.unsafe_exact`、`HFMethod.not_idempotent_exact` | 表外的方法在一个应用上不安全、不幂等 | 具体应用 |
| `HFMethod.idempotent_repeat` | 重复任意次与一次的效果相同 | 方法幂等 |
| `HFMethod.safe_effect` | 安全方法的回答不改变资源；副作用不受约束 | 无 |
| `HFMethod.get_200`、`HFMethod.head_like_get`、`HFMethod.put_success`、`HFMethod.delete_success`、`HFMethod.connect_success`、`HFMethod.post_exceptions` | 各方法的响应与资源状态的关系 | 见各定理 |
| `HFMethod.not_applied_same`、`HFMethod.error_may_leave_traces` | 定义上表明请求未执行的错误码保持资源不变；其他 4xx 可能留下部分变化 | 状态码在 `not_applied` 中；具体见证 |
| `HFMethod.success_done`、`HFMethod.done_as_asked`、`HFMethod.done_idempotent`、`HFMethod.unstable_put` | 成功的 PUT、DELETE 实际做了什么，与所要求的变化何时一致、何时实际幂等 | 见各定理 |
| `HFExchange.exchange_framed`、`HFExchange.exchange_required` | 所有最终响应正确分帧，并带有状态码要求的字段 | 无 |
| `HFMethod.effect_nonempty` | 总有遵守全部 SHOULD 的回答 | `AppOk` |
| `HFStatus.interpret_class`、`HFStatus.interpret_interim` | 接收方不认识的状态码不改变类别与临时性 | 后者要求认识 101 |
| `HFStatus.follow_keeps_method`、`HFStatus.follow_changes_post`、`HFStatus.follow_safe` | 重定向时方法的变化 | 见各定理 |
| `HFStatus.server_ok_replies` | `Server.server_ok` 的响应序列满足 HF 的要求 | 无 |
| `HFExchange.method_ctx_wf` | 由方法语义构造的上下文良构 | `AppOk`、`PreOk` |
| `HFExchange.processing_realized`、`HFExchange.exchange_nonempty` | HF-I-A 允许的结果都能实现；总有回答 | 副作用关系是全的；后者还要求 `AppOk`、`PreOk` |
| `HFExchange.if_match_protects`、`HFExchange.if_none_match_protects` | 条件不成立时方法不改变资源 | 请求已准入；后者见定理 |

## HTTP 标准安全性 HS-IV-L B 组（HS232）

见 [`hs-iv-l-b-v1.md`](hs-iv-l-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSTrack.wrote_front` | 一个已写出的响应组从第一条拆开：首条的字节在前，其余要么为空（首条即末条），要么本身还是一个组 | 对 `HFDuplex.Wrote` 反演 |
| `HSTrack.GroupAt` | 不变量：已记下的前缀（逐条 `rsp_sim`）＋ 仍在客户端前方、本身也是一个 `HFDuplex.Wrote` 组的后缀 | 定义 |
| `HSTrack.group_run` | 沿任意一条 `HFClientConn.KRun`，不变量始终成立；中间状态无附加前提 | `HSTrack.wrote_front` ＋ `HFDuplex.front_read` ＋ `HSPipe.group_no_skip` ＋ `HFMulti.got_of_snoc` ＋ `HFClientConn.KInv` 的 `ki_waits` |
| `HSTrack.group_run_passed` | 客户端走到下一条请求之后，该序号下的记录就是整个组，逐条 `rsp_sim`（HS-O48b-1 的单请求判定） | 上一条 |
| `HSTrack.group_run_bound`、`HSTrack.group_run_exact` | 记录数不超过组内响应数；条数相等时记录就是整个组 | `HSTrack.group_run` |

## HTTP 协议形式化 HF-I-C（HF21–HF30）

见 [`hf-i-c-v1.md`](hf-i-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFClient.retry_as_asked` | 任意次丢失的尝试之后再执行一次，所要求的变化与只执行一次相同 | 标准的幂等方法；每次丢失的尝试或者没有执行，或者完整执行 |
| `HFClient.retry_post_proxy`、`HFClient.retry_post_client`、`HFClient.no_retry_of_retry` | 代理与客户端各自能否自动重试 | 后两条是 SHOULD 级 |
| `HFClient.retry_post_doubles` | 重试的 POST 可能执行两次 | 具体见证 |
| `HFClient.client_no_content`、`HFTarget.content_no_meaning` | GET、HEAD、DELETE 的正文：不经中间方发送；不影响成功的回答 | 见各定理 |
| `HFTarget.partial_put_success`、`HFTarget.moved_keeps_put` | 部分 PUT 的成功完成了所要求的替换；跟随 PUT 的重定向会重复 PUT | 应用契约 `PartialPut`；适当的重定向 |
| `HFTarget.put_fits`、`HFTarget.put_moved_redirects`、`HFTarget.partial_put_unsupported` | PUT 成功时表示符合约束；改到别处时重定向；不支持部分 PUT 时答 400 | 见各定理 |
| `HFTarget.trace_hides` | TRACE 的回答不透露敏感字段 | SHOULD 级 |
| `HFTurn.turn_nonempty` | 客户端可以发送的请求都能完成往返 | `AppOk`、`PreOk`、副作用关系是全的 |
| `HFTurn.retried_turn` | DELETE 或稳定的 PUT 重试后资源不再变化 | 副作用不改变资源；见报告第 5 节 |

## HTTP 标准安全性 HS-IV-L C 组（HS-F107 的缺口）

见 [`hs-iv-l-c-v1.md`](hs-iv-l-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSChain.owner_mono` | 归属序号沿运行不倒退 | 逐构造子检查 ＋ `HFClientConn.KInv` 的 `ki_waits` |
| `HSChain.got_keeps` | 已经落在更早请求名下的记录此后不再被动 | 同上；添记录的两步只添在当时的 `c_owner` 上 |
| `HSChain.got_above` | 高于当前归属序号的序号上不可能已有记录 | `HFClientConn.KInv` 的 `ki_owns` |
| `HSChain.ChainAt` | 不变量：`HSTrack.GroupAt` 加上写进第一支的交接状态 | 定义 |
| `HSChain.group_hand` | 运行越过该请求时，途中存在交接状态：整组已记下、客户端站在该组之后、序号前进一格、下一条请求名下为空 | `HSTrack.wrote_front` ＋ `HFDuplex.front_read` ＋ `HSPipe.group_no_skip` |
| `HSChain.WroteSeq` | 一串请求各自的响应组按顺序写成的字节 | 定义 |
| `HSChain.wrote_seq_snoc`、`HSChain.gtexts_wrote_seq` | 一组接到序列尾部；`HFMulti.GTexts` 翻译成 `HSChain.WroteSeq`（每组各自选择收尾） | 对序列归纳 |
| `HSChain.groups_run`、`HSChain.groups_run_gtexts` | 每一条**已越过序号**的请求名下的记录就是它自己那个组，逐条 `rsp_sim`（HS-O48b-1 沿整条流水线） | `HSChain.group_hand` ＋ `HSTrack.group_run_passed` |

## HTTP 协议形式化 HF-I-D（HF31–HF40）

见 [`hf-i-d-v1.md`](hf-i-d-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFCheck.pre_from_ok`、`HFCheck.checked_turn` | 由检查得出的状态满足 `PreOk`；往返的非空性不再需要它 | `AppOk` |
| `HFProxy.relay_req_ok`、`HFProxy.relay_resp_ok` | 参考代理遵守全部 SHOULD | 代理的名字是 token；后者还要求没有正文的响应确实没有正文 |
| `HFProxy.no_second_pass`、`HFProxy.hops_bounded` | 不把转发过的请求再发给自己；带 Max-Forwards 的 TRACE、OPTIONS 转发次数有界 | 见各定理 |
| `HFProxy.interim_all_forwarded` | 1xx 全部转发 | 客户端用 HTTP/1.1；代理没有自己要求 100 |
| `HFReceive.direct_sees`、`HFRelay.relay_sees` | 客户端看到源服务器所选的最终响应 | 后者见定理中对代理的条件 |
| `HFProxy.fwd_sources`、`HFProxy.named_is_own` | 转发后的每个字段都有来源；被 Connection 点名的字段再次出现时是代理自己的 | 请求方向；响应方向见 `HFProxy.named_is_own_resp` |
| `HFRelay.relay_complete` | 源服务器的每个适当回答都能经代理送达客户端 | 请求可转发；回答可写成 HTTP/1.1，且不是 426；见报告第 5 节 |
| `HFTrip.checked_direct_nonempty`、`HFTrip.checked_relay_nonempty` | 接入前置检查的两种往返都存在 | `AppOk`、`AppWire`、副作用关系是全的；后者还要求代理能转发 |
| `HFAgent.episode_shown`、`HFAgent.episode_417` | 恢复最终失败时用户看到错误说明；417 之后去掉期待重发 | SHOULD 级 |
| `HFUri.parse_print`、`HFUri.remove_dots_idem`、`HFUri.redirect_fragment` | URI 的解析与写出互逆；去点段幂等；重定向继承片段 | 良构的 URI；以 `/` 开头的路径 |
| `HFAgent.redirect_req_ok`、`HFAgent.visited_intervenes`、`HFAgent.limit_intervenes` | 参考用户代理遵守全部 SHOULD；两种策略都会中止循环 | 无 |
| `HFAgent.recovers_same_ask`、`HFAgent.recovers_not_applied` | 恢复时方法、目标与正文不变；相应错误码的第一次请求没有执行 | 后者见定理 |
| `HFMultipart.multi_one`、`HFPartial.combined_whole` | multipart 正文只有一种分法；合并出完整长度时就是原表示 | 边界串不出现在任何部分里；各部分来自同一表示 |

## HTTP 标准安全性 HS-IV-L：HS-O44 接入与三条归属命题（HS233–HS240）

见 [`hs-iv-l-o44-v1.md`](hs-iv-l-o44-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSAttrib.log_bounds` | 请求级记录的序号落在客户端请求范围内；非请求级的只能是 `Idled`、日志最后一条、服务器已停；总数至多「请求数＋1」 | `HFMulti.conn_asked` ＋ `HFMulti.conn_log_split` |
| `HSAttrib.resp_read_entry` | 有记录的序号在服务器日志里一定有一条记录 | `HFMulti.said_done` ＋ `HFServerConn.SInv` 的 `si_done` |
| `HSAttrib.RequestAttrib` | 响应来自该序号的**请求级**记录 | 定义 |
| `HSAttrib.ExceptionAttrib` | 同上，但允许连接自己的记录作为具名例外 | 定义 |
| `HSAttrib.request_attrib_fails` | 存在可达的 `HFMulti.Steady` 状态：`StrictAttrib` 与 `ExceptionAttrib` 成立而 `RequestAttrib` **不**成立 | `HFMultiEx.idle_crosses` |
| `HSAttrib.request_attrib_no_refusal` | 服务器既无请求级拒绝也无连接级应答时，归属是请求级的 | `HSParse.strict_attrib_no_refusal` ＋ `HSAttrib.resp_read_entry` |
| `HSAttrib.exception_attrib_head`、`HSAttrib.exception_attrib_no_refusal` | 凡冻结命题成立处，带具名例外的归属都成立 | `HSParse.strict_attrib_head` ＋ `HSAttrib.log_bounds` |
| `HSAttrib.jrun_not_steady` | `JRun` 仍然推不出 `HFMulti.Steady` | `HSRefuse.done_can_pass_sent`（陈述未改） |
| `HSAttrib.idle_no_smuggling` | 在 `RequestAttrib` 失败的那条运行上，请求方向的 SD 1.0 边界安全照旧成立 | `HSJoint.hs_conn_no` |
| `HSAttrib.exception_strict_iff` | 在 `JRun` 上，例外归属与冻结归属等价 | `HSAttrib.resp_read_entry` ＋ `HSAttrib.log_bounds` |
| `HSAttrib.NoIdleRead`、`HSAttrib.request_strict_iff`、`HSAttrib.request_iff_no_idle_read` | 请求级归属 ⟺ 同序号归属 ＋「记录不落在连接自己那条记录的序号上」；在 `Steady ∧ HeadKnown` 内即 ⟺ `NoIdleRead` | 同上 |
| `HSAttrib.request_attrib_no_idled` | 只排除连接级记录（允许请求级拒绝）即可得到请求级归属 | 日志只追加 ＋ `HFMulti.conn_log_split` ＋ `HSSpan.jrun_steady_if` |
| `HSAttrib.request_attrib_fails_shut` | 服务器 `WShut`、客户端 `EFin` 之后，四项判定相同：交叉不是中间状态的假象 | `HFMultiEx.idle_shut` ＋ `HSRefuse.framings_head_known` |
| `HSAttrib.hs_attrib_three` | 三条命题并列：`StrictAttrib`、`ExceptionAttrib`、以及条件成立的 `RequestAttrib` | 以上各条 |

## HTTP 协议形式化 HF-II-A（HF41–HF50）

见 [`hf-ii-a-v1.md`](hf-ii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFResource.authority_iff`、`HFResource.http_uri_ok_iff` | 合法的 authority 与 http(s) URI 的判定 | 无 |
| `HFOrigin.origin_layers`、`HFOrigin.origin_lit_same` | 模型的 origin 等于先规范化 host 再按 §4.3.1 比较；不规范化的组件只会少认同源 | 合法的 http(s) URI |
| `HFOrigin.equivalent_iff`、`HFOrigin.equivalent_same_origin` | 等价的 URI 可以在哪些地方不同；等价则同源 | 前者要求合法的 http(s) URI |
| `HFTargetUri.target_kept` | 对方还原出的目标就是客户端所指的 URI | 不是 CONNECT；直接发给源服务器时连接的 scheme 与 URI 相同 |
| `HFRouted.direct_target`、`HFRouted.chain_target` | 直接发送与经过任意多个代理时目标不变 | 同上；代理不补全主机名；除最后一个外，每个代理都把这个目标转给另一个代理 |
| `HFRouted.relay_resource` | 源服务器操作的资源由客户端的 URI 决定 | 应用按 URI 的标识查找资源（`Names`）；一个代理 |
| `HFAuthority.https_needs_certificate`、`HFAuthority.https_not_by_address` | 没有有效证书就不是 https 的权威；HTTP/1.1 下与地址无关 | 后者不考虑替代服务 |
| `HFAuthority.route_ok`、`HFAuthority.served_secured`、`HFAuthority.other_origin_refused` | 服务器对目标的决定；https 只在合适的连接上回答；配置之外的 origin 用 421 拒绝 | 见各定理 |
| `HFAddress.writes_dec6`、`HFAuthority.ip_id_same` | IPv6 地址的每种写法解码为相同的十六个字节，给出同一 IP-ID | 合法的 IPv6 地址 |
| `HFRouted.answer_on_channel` | 在同一条通道上：服务器读到的是客户端为该 URI 发出的请求，还原出的目标就是这个 URI，处理或拒绝与路由决定一致；客户端读到的正是服务器写出的字节，其中的最终回答是权威的 | 直接往返；自动化客户端启用检查，没有另外接受的证书；连接告诉服务器的 scheme 与 URI 的相同 |
| `HFRouted.decided_on_channel`、`HFRouted.dropped_unanswered` | 拒绝时响应的状态码就是所决定的；断开时客户端读不到任何响应 | 直接往返 |
| `HFRouted.authoritative_trip` | 权威的 https 通道上，服务器接受请求 | 直接往返；权威的 https 连接；服务器了解自己的证书并为该 origin 配置 |
| `HFRole.gateway_as_proxy`、`HFRole.gateway_unsigned` | 网关与代理义务的关系 | 前者要求用户代理也可以发送该请求 |
| `HFRole.completed_rest`、`HFRole.full_name_kept` | 补全主机名不改路径与查询；完全限定的名称不变 | 无 |
| `HFRole.named_reduces`、`HFRole.named_target` | 没有补全时归结为原有的目标保持；补全时只有主机末尾多出域名 | 见各定理 |
| `HFRole.named_resource` | 补全后应用仍操作客户端所指的资源 | 假设应用把两个名称当作同一资源（`SameByName`） |
| `HFVia.via_reads`、`HFVia.via_elems_member` | 合法的 Via 成员不论空白与注释都读出同样的内容，注释内的逗号不拆分列表 | 无 |
| `HFRole.hide_ok` | 把内部主机换成假名是允许的编辑，且满足 SHOULD | 假名是合法的 received-by，也不是内部主机名 |

## HTTP 标准安全性 HS-IV-L：部分到达与记录不变量升级到 `rsp_sim`（HS243–HS245、HS248–HS250）

见 [`hs-iv-l-got-v1.md`](hs-iv-l-got-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSPartial.front_cut`、`HSPartial.no_early_read` | 一次成功的读恰好消耗掉首条响应的八位组，所以输入短于它就读不出来 | `HFDuplex.front_read` |
| `HSPartial.no_early_skip` | 同一个真前缀也不能被拒绝跳过 | `HFMulti.no_refuse`（复用，不另证） |
| `HSPartial.partial_no_record` | 部分到达时任何一步都不改 `c_got`、`c_owner` 与队首 | 以上两条 ＋ 逐构造子检查 |
| `HSGot.reads_back`、`HSGot.reads_run`、`HSGot.jreads_back` | `reads` 沿步骤、沿运行向后继承 | 逐构造子检查：产生 `MSend`／`MQuiet` 的每一步要么保留原模式，要么本就要求它 |
| `HSGot.GIR`、`HSGot.gir_prefix`、`HSGot.gir_add`、`HSGot.gir_grows` | `HFMulti.GI` 把关系抽成参数后的同一条不变量 | 原证明不看关系是什么 |
| `HSGot.steady_siminv`、`HSGot.steady_said_sim` | 已答请求名下的记录就是服务器为它写的那一串，逐条 `rsp_sim`（正文相等） | `HFMulti.read_case` ＋ `HFDuplex.front_read` ＋ `HFMulti.steady_minv`；`reads` 排除 `CClose`／`CTunnel` 收尾 |
| `HSGot.SimAttrib`、`HSGot.SimExact`、`HSGot.steady_sim_attrib` | `HSAnswer.RespAttrib`、`HSAnswer.RespExact` 的 `rsp_sim` 版本 | 同上 |
| `HSGot.sim_attrib_resp`、`HSGot.sim_exact_resp` | 两者都退回 `SentAs` 版本：这是加强，不是换命题 | `HFDuplex.sim_sent` |
| `HSGot.RequestSim`、`HSGot.request_sim`、`HSGot.request_sim_no_idled` | 请求级归属加上正文相等 | `HSAttrib.request_iff_no_idle_read`／`HSAttrib.request_attrib_no_idled` ＋ `HSGot.steady_sim_attrib` |
| `HSAttrib.asked_bound` | 请求级记录的条数不超过客户端的请求数，连接级记录不占额度 | `HFMulti.conn_log_split` |
| `HSAttrib.hs_attrib_weakest` | 三条归属命题**已证明的充分条件与等价关系**汇总（未证最弱性） | 以上各条 |
| `HSAttrib.jrun_steady_no_idled` | 没有连接级记录的可达运行是 `HFMulti.Steady` | `HFMulti.completed_kept` ＋ `HFMulti.conn_log_split` ＋ `HSSpan.jrun_steady_if` |
| `HSGot.steady_sim_head`、`HSGot.steady_said_sim_head` | 同样的结论直接以 `HeadKnown` 为前提 | `HSRefuse.conn_framings` ＋ `HFMulti.steady_run` |
| `HSGot.request_sim_jrun` | 去掉 `Steady`：`JRun ∧ HeadKnown ∧ reads ∧ NoIdled` 即可 | `HSAttrib.jrun_steady_no_idled` |

## HTTP 协议形式化 HF-II-B（HF51–HF60）

见 [`hf-ii-b-v1.md`](hf-ii-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFSyntax.recv_iff`、`HFSyntax.respaced` | 列表的合法写法都读出同样的成员；改写成规范空白后成员不变 | 成员两端没有空白，逗号只在引号内；前者还要求字段值两端没有空白 |
| `HFSyntax.quoted_reads`、`HFSyntax.params_read`、`HFSyntax.bad_white_space` | quoted-string、参数读出所写的含义；坏空白不影响含义 | 写法合法 |
| `HFField.combine_elems`、`HFField.combine_reads` | 合并多行后，列表成员及其顺序不变；字段自己的读法结果也不变 | 前一行的引号已闭合；不是 Set-Cookie；后者要求读法满足 `CombineOk` |
| `HFExact.direct_exact`、`HFExact.relay_exact` | 直接往返与经一个代理的往返中，每一跳读出的消息与写出的逐字节相同 | 往返关系 `DirectVia`、`RelayVia` 成立（HTTP/1.1，Content-Length 定界） |
| `HFField.line_takes` | HTTP/1.1 读取器对字段值的处理符合规范关系 | 无 |
| `HFField.unknown_req_forwarded`、`HFField.unknown_resp_forwarded` | 代理原样转发不认识的字段 | Connection 没有点名，配置没有屏蔽 |
| `HFField.drops_same`、`HFField.protected_kept` | 客户端丢弃或截断过大的字段后，响应含义不变；受保护的标准字段不能丢弃或截断 | 客户端的判断满足 `DropContract` |
| `HFMessage.sent_reads`、`HFMessage.one_message` | 请求的含义在读取后不变；三种写法是同一条消息 | 不是 CONNECT；连接的 scheme 与 URI 相同；后者还要求方法、字段、正文与 trailer 相同 |
| `HFMessage.forward_means` | 转发保持方法、目标与面向所有接收方的字段 | 代理不补全主机名，下一跳是源服务器；正文相同还要求代理不作变换 |
| `HFMessage.close_delimited`、`HFMessage.length_incomplete` | 以关闭连接为界的响应何时完整；不足 Content-Length 的响应不完整 | 响应可以有正文；没有 Transfer-Encoding |
| `HFVersion.client_version`、`HFVersion.server_version`、`HFVersion.later_minor` | HF 的消息使用的版本符合规则；次版本 1 及以上的处理相同 | 双方支持的版本中 1.1 最高 |
| `HFTrailer.std_not_merged`、`HFTrailer.choices_stand` | 处理 trailer 之后 header 与依据它作出的决定不变 | 标准字段定义 |
| `HFTrailer.std_permitted`、`HFTrailer.trailer_gen_ok` | 哪些标准字段可以放进 trailer；预告后的 trailer 遵守全部 SHOULD | 后者要求分帧能承载 trailer，名称合法且定义允许 |
| `HFGenerate.stamp_ok`、`HFGenerate.relay_dated` | 源服务器生成的 Date 遵守全部 SHOULD；经过有时钟的代理总有 Date | 前者要求应用没有给出 Date |
| `HFGenerate.generated_direct`、`HFGenerate.generated_relay` | 遵守 Date 与重复规则的完整往返存在 | `AppOk`、`AppWire`、副作用关系是全的；后者还要求代理能转发 |
| `HFRegress.hf_d9`、`HFRegress.hf_d10`、`HFRegress.hf_d11` | 旧定义的三处偏差与修正后的行为 | 具体见证 |

## HTTP 标准安全性 HS-IV-M：`Steady` 的实际用途（HS269–HS272）

见 [`hs-iv-m-free-v1.md`](hs-iv-m-free-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSFree.asked_has_request` | 服务器读成请求的记录，同序号上有客户端的请求 | `HFMulti.conn_asked`，只要 `HFConn.JRun` |
| `HSFree.answer_has_request` | 没有请求的记录只能是 `Idled`、是日志最后一条、服务器已停，序号恰好等于客户端的请求数 | 同上 ＋ `HSAttrib.log_bounds` ＋ `HFMulti.conn_log_split` |
| `HSFree.no_idled_has_requests` | 排除连接级记录正好就是 `Steady` 的界被用来做的事 | `HSAttrib.jrun_steady_no_idled` ＋ 上一条 |
| `HSFree.read_below_sent` | 客户端记下响应的序号都在自己的请求数之下 | `HSParse.conn_got_request` |
| `HSFree.crossing_index_not_read` | 在**当前状态**，尚无对应请求的那条记录不会被当前归属命题检查 | 上两条相夹；不是沿运行的性质（HS-F124） |
| `HSFree.client_step_free` | `HFMulti.client_step` 的结论，不带数量界 | `K_extra` 分支改用该分支自己的请求序号 |

## HTTP 协议形式化 HF-II-C（HF61–HF70）

见 [`hf-ii-c-v1.md`](hf-ii-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFMedia.media_read`、`HFMedia.media_iff` | 媒体类型的合法写法读出所写的含义；文法与含义的关系一致 | 无 |
| `HFMedia.type_agreed` | 接收方采用的类型与发送方所说的含义相同 | 发送方给出了 Content-Type 且属实 |
| `HFRepr.representation_data` | 解码得到编码前的数据 | 编码不丢失信息；字段按应用次序列出编码 |
| `HFRepr.location_saves_get`、`HFRepr.put_not_reverse` | 指向资源的内容就是 GET 会得到的内容；PUT 不改变其他资源 | 前者要求 Content-Location 属实、响应带有完整表示且资源没有再变；后者要求成功且不是 202 |
| `HFValidator.strong_same`、`HFValidator.parts_same` | 强标签相同则数据相同；不同时间取得的部分属于同一表示 | 源服务器遵守 `TagsMarked` |
| `HFValidator.lm_strong_same`、`HFValidator.same_second` | Last-Modified 相同则数据相同；一秒内修改两次时不成立 | 前者要求 `LmStrong` |
| `HFRepr.location_partial` | 200 的 Content-Location 属实，对应的 206 也属实 | 200 带有完整表示 |
| `HFValidator.lm_not_after_date` | 任何人读出的 Last-Modified 不晚于 Date | 消息符合 `OriginDate` 与 `LastModSent` |
| `HFMultipart.range_text_iff` | Content-Range 的解析恰好读出全部合法文字 | 无 |
| `HFMultipart.multi_read`、`HFMultipart.part_one`、`HFReceive.holds_one` | multipart/byteranges 正文只有一种读法，折行也在内 | 分隔行不出现在任何部分里；各部分展开后的字段合法 |
| `HFReceive.legal_read` | 每份合法的 multipart 206 都有读法 | 各部分的 Content-Range 合法，长度相符 |
| `HFReceive.gen206_only` | 客户端读出的部分就是服务器发送的部分 | 响应符合 `Gen206` |
| `HFValidator.describe_ok`、`HFValidator.rep_arrives` | 遵守全部 SHOULD 的描述存在；直接往返后数据、类型、语言与验证器不变 | 编码不丢失信息；HTTP/1.1，Content-Length 定界 |
| `HFValidator.describe_sendable` | 参考算法写出的字段都符合字段文法 | 描述本身合法（`AboutOk`） |
| `HFRegress.hf_d12`、`HFRegress.hf_d13` | 旧定义排除的 multipart 布局、折行与数字写法，以及修正后的读法 | 具体见证 |

## HTTP 标准安全性 HS-IV-M：末条响应按定界方式重做（HS260、HS261）

见 [`hs-iv-m-open-v1.md`](hs-iv-m-open-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSGot.opens`、`HSGot.reads_opens` | 客户端没有关闭自己这一侧；`reads` 蕴含它 | 定义 |
| `HSGot.opens_back`、`HSGot.opens_run` | 沿步骤、沿运行向后继承 | 逐构造子检查 |
| `HSGot.sim_client_step_open` | 末条读取对 `CKeep`、`CClose`、`CTunnel` 一视同仁地走 `HFMulti.final_case` 左支 | `HFMulti.final_case` ＋ `HFDuplex.front_read` |
| `HSGot.steady_siminv_open`、`HSGot.steady_said_sim_open` | 同样的结论，前提由 `reads` 弱化为 `opens` | 同上 |
| `HSGot.steady_sim_attrib_open`、`HSGot.steady_sim_head_open`、`HSGot.request_sim_open`、`HSGot.request_sim_jrun_open` | 归属各形式的 `opens` 版本 | 同上 |

| `HSFree.IdleUnanswered`、`HSFree.no_idled_unanswered` | 条件只管已回答的那一段；`NoIdled` 蕴含它 | 定义 |
| `HSFree.jrun_done_grows`、`HSFree.idle_unanswered_back` | `s_done` 只增；条件沿运行向后继承 | `HFMulti.sstep_grows`、`HFMulti.completed_kept` |
| `HSFree.jrun_steady_idle_unanswered` | `JRun` ＋ 该条件 ⇒ `HFMulti.Steady` | `HFMulti.conn_log_split` |
| `HSFree.strict_attrib_idle_unanswered`、`HSFree.exception_attrib_idle_unanswered`、`HSFree.sim_attrib_idle_unanswered` | 三条归属结论的新适用域 | 同上 ＋ `HeadKnown`（第三条还要 `HSGot.opens`） |
| `HSFree.idle_unanswered_weaker` | 两个条件在**状态层面**不同 | **不是**可达运行 |

| `HSGot.byclose_read_fin` | 以连接关闭定界的那一组，读到它的客户端已收到结束 | `HFClientRead.client_reads` ＋ `HFClientRead.byclose_only` |
| `HSGot.live`、`HSGot.opens_live`、`HSGot.reads_live` | 未关闭自己这一侧**或**未收到结束；比 `opens`、`reads` 都弱 | 定义 |
| `HSGot.live_back`、`HSGot.live_run`、`HSGot.jlive_back` | 沿步骤、沿运行向后继承 | 逐构造子检查 |
| `HSGot.sim_client_step_live` 及其 `steady_*_live`、`request_sim_*_live` | 同样的结论，前提弱化为 `HSGot.live` | 上三条 |
| `HSGot.steady_sim_head_unclosed` | 客户端未收到结束时的响应语义一致性，收尾方式不限 | `Steady` ＋ `HeadKnown` |
| `HSFree.client_step_free` | `HFMulti.client_step` 的结论，不带数量界 | `K_extra` 分支改用自己的请求序号 |
| `HSFree.idle_unanswered_run` | 可达运行上 `IdleUnanswered` ∧ `Steady` ∧ ¬`NoIdled` | `HSRefuse.ref_run` 的第一步 |

| `HSIdle.MInvX`、`HSIdle.minv_minvx` | 允许连接级记录越过请求数的不变量，是 `HFMulti.MInv` 的推广 | 定义 |
| `HSIdle.crossing_client`、`HSIdle.spent_client`、`HSIdle.crossing_extra` | 不动请求与记录的客户端步保留新情形；`K_extra` 让已取走部分变长 | 逐步检查 |
| `HSIdle.crossing_no_read` | 这一情形下读取步不可能发生 | owner 处没有请求 |
| `HSIdle.crossing_ahead` | 客户端登记请求且未取走该组字节时，情形退回 `HFMulti.Ahead` | `HFMulti.group_client` ＋ `HFMulti.ahead_last` ＋ `Framings`（后状态） |

| `HSIdle.blank_wrote_nil`、`HSIdle.blank_rhead_nil` | 一组写出的响应前面没有非空的空白前缀 | `Spec.pline` ＋ 状态行非空 |
| `HSIdle.unowned_blank_nil` | 遵守 `Should` 的客户端取不走那条 408 的任何字节 | `HFAssoc.Unowned` 的三支 |
| `HSIdle.client_step_x0` | 客户端每一步都保持 `HSIdle.MInvX0`，不带数量界 | `obeys (c_lv c) Should` ＋ `Framings`（后状态） |
| `HSIdle.idle_group_client`、`HSIdle.crossing0_ahead` | 那条 408 按新登记的请求读出，情形退回 `HFMulti.Ahead` | 只要 `Framings`，不需要 `JRun` |

| `HSIdle.r408b_ok`、`HSIdle.r408b_wrote` | 带正文的 408 是一组合法的写出 | `HFAssoc.octets_of` ＋ `RSer.rser_ok` |
| `HSIdle.split408`、`HSIdle.smug_octets` | 那段正文本身是一段完整的 200 响应文本 | `vm_compute` |
| `HSIdle.no_reqstart_nil` | 空输入上读不出请求起始，于是 `HFDuplex.AnswersFor` 给出的方法不是 HEAD／CONNECT | `Early.head_pre_complete` |
| `HSIdle.lax_crossing_run` | 九步可达运行：丢掉 408 的头部、在同一序号登记请求、把正文读成该请求的响应 | `HFConn.JStep` 逐步 ＋ `U_adrift` |
| `HSIdle.head_known_not_attrib` | **HS274 = NO**：`JRun ∧ HeadKnown ∧ live` 下三条归属命题同时失败，且该运行不满足 `Steady` | 上一条 ＋ `HSGot.steady_sim_attrib_live` 的逆否 |
| `HSIdle.head_known_not_exception` | **HS275 = NO**，`JRun → StrictAttrib` 也是 NO（HS277 的一半） | `HSAttrib.exception_strict_iff` ＋ `HSAttrib.request_strict_iff` |

| `HSIdle.LaterX`、`HSIdle.later_laterX`、`HSIdle.laterX_len`、`HSIdle.laterX_mono` | 前方的组链推广到末项是连接级记录的情形；`c_sent` 不能变长是真实限制 | 定义 ＋ `HFMulti.Later` 的三条性质 |
| `HSIdle.laterX_snoc_idle`、`HSIdle.ahead_snoc_idle` | 服务器回答那条 408 的一步：非流水线落到 `HSIdle.Crossing0`，流水线落到 `HSIdle.AheadI` | `HFMulti.server_step_q` 回答一步的对应物，要求那个序号上**没有**请求 |
| `HSIdle.MInvX1`、`HSIdle.minv_minvx1`、`HSIdle.minvx0_minvx1`、`HSIdle.minv_answer_idle` | 整步接回不变量，不带任何数量界 | `W_answer` 在那条记录上的结果形状 ＋ 写方已结束（显式前提） |

| `HSIdle.ChainP`、`HSIdle.AheadC`、`HSIdle.read_case_c` | 把 `HFMulti.read_case` 的链做成参数；两种链的实例都与原定义相等 | HF 的陈述一字未动 |
| `HSIdle.laterX_fill`、`HSIdle.fill_framings`、`HSIdle.aheadc_client_fill` | `K_start` 落在那条 408 的序号上时把 `LX_idle` 改写成 `LX_cons` | `HSIdle.idle_group_client`，只要 `Framings` |
| `HSIdle.MInvC`、`HSIdle.client_step_x1` | 客户端每一步都保持新不变量；`K_final` 之后下一项可能就是那条 408 | `obeys … Should` ＋ `Framings`（后状态），不带数量界 |
| `HSIdle.laterX_open`、`HSIdle.aheadc_open_ahead`、`HSIdle.minvc_open_minv` | 写方还开着时链里没有连接级记录，状态退回 `HFMulti.MInv` | `LX_idle` 要求写方已结束 |
| `HSIdle.reads1_entry`、`HSIdle.ends_idle`、`HSIdle.srun_idle_due`、`HSIdle.jrun_idle_last` | 那条记录蕴含连接已 due，并且是日志最后一条 | `R1_idle` 只在 `Reading` 下发生 ＋ `HFMulti.conn_log_split` |
| `HSIdle.server_step_shut`、`HSIdle.minvc_mono`、`HSIdle.server_step_free` | 服务器每一步都保持新不变量，**不带任何数量界** | 上两行 ＋ `HSFree.asked_has_request` |
| `HSIdle.gotinv_strict`、`HSIdle.jrun_minvc` | `GotInv` 本身就是归属；不变量沿运行成立 | `HFClientConn.KInv` 的 `ki_owns` ＋ `HFMulti.framings_back` |
| `HSIdle.strict_attrib_should`、`HSIdle.strict_attrib_head_should`、`HSIdle.exception_attrib_should` | **HS273d／HS274 收紧版 = YES**：遵守 `Should` 的客户端不需要任何数量条件；HF-R4 之后 `ExceptionAttrib` 恰好等价于日志存在条件 `HSIdle.ReadLogged`（提前响应可能在请求记录之前被读到） | 上面各条 |
| `HSIdle.final_case_c`、`HSIdle.sim_client_step_x` | `HFMulti.final_case` 的链也做成参数；`HSGot` 的语义步改吃 `MInvC` | 读取步在越过情形下由 `HSIdle.crossing_no_read` 排除 |
| `HSIdle.siminv_should`、`HSIdle.sim_attrib_should`、`HSIdle.sim_attrib_head_should` | **`HSGot.SimAttrib`、`HSGot.SimExact` 也不再需要 `Steady`** | 另加 `HSGot.live`（以关闭定界的组会被读短） |
| `HSIdle.attrib_should_joint` | **联合判定**：`JRun ∧ HeadKnown ∧ obeys (c_lv c) Should` 下 `StrictAttrib`、`ExceptionAttrib ↔ ReadLogged`、`RequestAttrib ↔ NoIdleRead ∧ ReadLogged`、`live → SimAttrib ∧ SimExact`（HF-R4 之后在 `vgroups` 上；`ReadLogged` 是已读响应所在序号有日志记录，`NoPre` 蕴含它） | 上面三行 ＋ `HSAttrib.log_bounds` |
| `HSIdle.should_not_request_attrib` | **遵守 `Should` 也得不到 `HSAttrib.RequestAttrib`**：`HFMultiEx.idle_crosses` 上 `StrictAttrib` 与 `ExceptionAttrib` 成立而 `NoIdleRead` 失败 | `HFMulti.steady_run` ＋ `HSIdle.strict_attrib_should` |

| `HSIdle.answers_pre2`、`HSIdle.refusal_pre2`、`HSIdle.may_refuse_pre2`、`HSIdle.then_drain_pre2`、`HSIdle.ends_pre2` | 两个字节上的 414 拒绝：按非 HEAD 的方法分帧，且不必关闭 | `Spec.Allowed` 的 414 支 ＋ `ST_drain` |
| `HSIdle.r414body_wrote` | 带正文的 414 是一组合法写出（不宣告关闭） | `HFAssoc.octets_of` ＋ `RSer.rser_ok` |
| `HSIdle.head_desync_run` | 十一步可达运行：HEAD 的响应没有正文，正文成了下一条响应 | `HFConn.JStep` 逐步 |
| `HSIdle.should_head_desync`、`HSIdle.strict_attrib_needs_head`、`HSIdle.framings_not_free` | **HS291 = NO**：遵守 `Should` 的客户端下 `Framings`、`HeadKnown` 与五条归属命题同时失败 | 上一条 ＋ `HSAttrib.exception_strict_iff`、`HSAttrib.request_strict_iff` |

| `HSIdle.Drifts`、`HSIdle.JRunD`、`HSIdle.should_no_drift`、`HSIdle.should_jrund` | 漂移步的足迹刻画：十个 `KStep` 构造子里只有 `K_extra` 有它，遵守 `Should` 的运行都不漂移 | 逐支检查 ＋ `HFAssoc.unowned_should` |
| `HSIdle.client_step_nodrift`、`HSIdle.jrund_minvc`、`HSIdle.strict_attrib_nodrift`、`HSIdle.sim_attrib_nodrift` | **HS292**：客户端侧的条件换成一步的禁令，结论不变 | `HSIdle.client_step_x1` 的同一段推理 ＋ `HSIdle.blank_wrote_nil` |
| `HSIdle.strict_attrib_should_again`、`HSIdle.sim_attrib_should_again` | 新条件涵盖旧条件（沿新路线重证 HS-IV-M 的两条主定理） | `HSIdle.should_jrund` |
| `HSIdle.plain_lax_run`、`HSIdle.nodrift_not_should` | 严格更弱：`Must` 级客户端的正常交换上归属成立，而旧定理的前提不成立 | `HFConn.JStep` 逐步 ＋ `HSIdle.no_drift_wait` |

## HTTP 协议形式化 HF-II-D（HF71–HF80）

见 [`hf-ii-d-v1.md`](hf-ii-d-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFAuth.challenges_read`、`HFAuth.challenges_one` | challenge 列表的合法文字读出所写的含义，且含义唯一 | 无 |
| `HFAuth.field_received`、`HFAuth.strict_less` | 各行组合后符合 RFC 严格文法的字段都被接受并读出同样的 challenge；接收方的兼容文法更宽 | 前者要求各行两端没有空白，引号已闭合 |
| `HFAuth.challenges_combined`、`HFAuth.parameters_go_on` | 合并两行或在逗号处拆开不改变合法性与含义；参数可以跨行 | 前一行的引号已闭合，各行两端没有空白；后者是具体见证 |
| `HFAuth.challenges_written`、`HFAuth.creds_written` | 每组合法的 challenge 与凭据都能写出并读回 | challenge 合法（`chal_ok`） |
| `HFAuth.twice_not_sent` | 同一参数名出现两次的 challenge 不能发送 | 无 |
| `HFAccess.auth_refused` | 凭据缺失、无效或不完整时，每个允许的回答都是带有适用 challenge 的 401，资源只有副作用 | `AuthExchange` 的 SHOULD 级 |
| `HFAccess.auth_exists`、`HFAccess.guard_answers` | 合适的拒绝存在 | `AppOk`、`GuardOk`、副作用关系是全的；后者见定理 |
| `HFAccess.guard_open`、`HFAccess.guard_not_enforced` | `guarded` 保留应用原有的全部回答，因此单独使用时不强制拒绝 | 后者是具体见证 |
| `HFAccess.info_meant`、`HFAccess.info_over_lines` | 认证信息由方案按整个区段的参数解释 | 响应符合 `InfoOk` |
| `HFAccess.challenge_applies` | 客户端读出的 challenge 中有适用于该资源的一个 | 响应是 401 或 407，符合 `Challenged` |
| `HFAccess.answer_exists`、`HFAccess.answer_sendable` | 客户端可以回应 challenge，回应仍是可发送的请求 | 客户端支持其中一种方案并有凭据；后者对 TRACE 要求凭据不属于敏感字段 |
| `HFAccess.stays_home`、`HFAccess.realms_apart` | 自动复用的凭据仅用于原有 origin，用户配置的凭据另行处理；不同 realm 是不同的保护空间 | 前者要求方案没有扩展保护空间，且这次发送不是直接回应 challenge |
| `HFAccess.proxy_stops`、`HFAccess.proxy_consumes`、`HFAccess.proxy_leaves` | 缺少代理凭据的请求不被转发；代理用掉自己的凭据；给源服务器的凭据保持不变 | 第一条是 SHOULD 级；其余见定理 |
| `HFAccess.auth_direct`、`HFAccess.auth_relay` | 第二轮中源服务器读到的凭据，是方案为它发出的一个 challenge 给出的 | 往返关系成立；后者要求两个字段没有被 Connection 点名 |
| `HFAccess.door_opens` | 完整的两轮认证存在 | 具体的应用与方案 |
| `HFRequestFields.expects_meant`、`HFRequestFields.head_not_waiting`、`HFRequestFields.head_exists` | 何时算期待 100；源服务器不会不发 100 就等待正文；总有允许的处理 | 见各定理 |
| `HFRequestFields.referer_made_ok`、`HFRequestFields.context_secure`、`HFRequestFields.referer_clean` | 参考的 Referer 遵守全部 SHOULD；带有安全页面 Referer 的请求，还原出的目标是 https；不含用户信息与片段 | 第一条要求引用页面的路径已去点段；第二条要求请求符合 `RequestContext` |
| `HFRequestFields.te_read`、`HFRequestFields.te_wants` | TE 的合法文字读出所写的含义；何时表示愿意接收 trailer | 前者要求编码的参数不名为 `q` |
| `HFRequestFields.context_request` | 一个请求同时满足本轮对请求字段的全部要求 | 具体见证 |
| `HFResponseFields.allow_405`、`HFResponseFields.allow_usable` | 405 的 Allow 列出支持的方法，不含被拒绝的方法；列出的方法在同一状态下不会因方法被拒绝 | 见各定理 |
| `HFResponseFields.location_redirects`、`HFResponseFields.location_fragment` | Location 的含义与重定向一致；片段的继承 | 见各定理 |
| `HFResponseFields.retry_read`、`HFResponseFields.retry_comes` | Retry-After 的两种写法各有唯一含义；等待总会结束 | 后者要求字段合法 |
| `HFResponseFields.err_fields`、`HFRegress.hf_d14` | 参考的错误响应符合本轮对响应字段的全部要求；旧写法的 Retry-After 没有读法 | 前者要求方法名合法 |

## HTTP 标准安全性 HS-IV-N：两项义务各自独立表述（HS303–HS308）

见 [`hs-iv-n-oblig-v1.md`](hs-iv-n-oblig-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSIdle.Keeps`、`HSIdle.keeps_nodrift`、`HSIdle.keeps_refl` | 客户端义务只看两个连接状态自己的字段，服务器的每一步自动满足 | `blank []` 为真 |
| `HSIdle.JRunK`、`HSIdle.jrunk_jrund`、`HSIdle.jrunk_jrun` | 逐步满足该义务的运行接到 HS292 的 `JRunD` 上 | `HSIdle.keeps_nodrift` |
| `HSIdle.BodyAgrees`、`HSIdle.framings_body_rule` | 服务器义务写成正文规则的一致性，与 `HFMulti.Framings` **等价** | `Response.no_body` 取 `st = 200` |
| `HSIdle.local_obligations_strict`、`local_obligations_sim`、`local_obligations_exception` | 两项义务联合推出严格归属、相似归属与 `ExceptionAttrib ⟺ ReadLogged`，前提里没有合规等级 | `HSIdle.strict_attrib_nodrift`、`sim_attrib_nodrift` |
| `HSIdle.plain_both_lax_run`、`HSIdle.local_obligations_not_should` | 两侧都在 `Must` 级的正常交换上归属成立 | `HFConn.JStep` 逐步 ＋ `HSIdle.keeps_wait` |
| `HSIdle.head_desync_keeps`、`HSIdle.keeps_not_enough` | HS291 的运行每一步都 `Keeps`，坏的是服务器的分帧依据 | `HSIdle.head_desync_run` 同一列步骤 |
| `HSIdle.body_rule_not_enough` | HS274 的运行有 `BodyAgrees`，坏的是客户端丢字节 | `HSIdle.head_known_not_attrib` ＋ `HSIdle.head_known_body_agrees` |

## HTTP 协议形式化 HF-II-E（HF81–HF90）

见 [`hf-ii-e-v1.md`](hf-ii-e-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFAccept.accept_read`、`HFAccept.prefs_read` | 偏好字段的合法文字读出所写的含义 | 无 |
| `HFAccept.accept_written`、`HFAccept.prefs_written` | 合法的偏好都能写出，遵守全部 SHOULD | 名称合法，权重不超过 1 |
| `HFAccept.rated_iff`、`HFAccept.precedence_open` | 有效权重的全部取值可以算出；两个参数不同的媒体范围可以给出不同的权重 | 后者是具体见证 |
| `HFAccept.type_weight_same` | 等同的媒体类型权重相同 | 无 |
| `HFAccept.identity_excluded`、`HFAccept.empty_wants_none` | 不编码的表示何时不可接受；空的 Accept-Encoding 只接受不编码的表示 | 见各定理 |
| `HFNegotiate.choose_ok`、`HFNegotiate.choose_best` | 参考算法满足协商关系；它选出排序最高的合用表示 | 语言匹配方案合法（`RangesOk`）；后者见定理 |
| `HFNegotiate.by_406`、`HFNegotiate.by_suits` | 在固定的权重裁决下，选择 `NoneFits` 合法，当且仅当没有合用的可用表示；有表示合用时，发送的也合用 | 选择满足 `NegotiatesBy` |
| `HFNegotiate.not_406`、`HFNegotiate.suits_if_possible` | 有表示按每种读法都合用时，不能回答 406，发送的表示至少按一种读法合用 | 选择满足 `Negotiates` |
| `HFNegotiate.conflict_open` | 同一类型有零与非零两种权重时，发送与 406 都允许，但不能出自同一个裁决 | 具体见证 |
| `HFLookup.look_ok`、`HFLookup.looks_one`、`HFLookup.lookup_sent` | Lookup 的参考算法正确；除大小写外结果唯一；合用者中优先发送找到的语言 | 最后一条见定理 |
| `HFNegotiate.wishes_combined`、`HFVary.vary_combined` | 合并多行不改变偏好与 Vary 的含义 | 合并合法（`Combines`） |
| `HFVary.match_agrees`、`HFVary.match_conservative` | 已有的 Vary 匹配是逐行比较的情形；它匹配的，更宽的一致关系都匹配 | 无 |
| `HFVary.vary_reuse` | 匹配时选择相同 | 对缓存所用的一致关系，Vary 说明了依据（`SelectedBy`）；有意省略的字段也一致 |
| `HFVary.lines_differ`、`HFVary.narrow_not_wide` | 同样的成员分两行与写一行：RFC 允许匹配，已有的匹配不匹配；对较窄关系成立的依据对较宽关系可以不成立 | 具体见证 |
| `HFNegotiated.serve_exists`、`HFNegotiated.trip_exists` | 协商服务器对 GET、HEAD 总有合法的回答；完整的直接往返存在 | `ServerOk`、`NegotiatorOk`、GET 已实现并允许、副作用关系是全的；其余见报告第 2.3 节 |
| `HFNegotiated.negotiated_200`、`HFNegotiated.negotiated_206`、`HFNegotiated.negotiated_406` | 200 与 206 的内容来自选中的表示；406 时按服务器的裁决没有表示合用 | 响应满足 `NegExchange` |
| `HFNegotiated.negotiated_reuse` | 存储的响应与新请求匹配时，服务器的选择不变 | 服务器状态不变；缓存的一致关系不宽于 Vary 所依据的关系；有意省略的字段一致 |
| `HFNegotiated.ask_request`、`HFNegotiated.ask_read` | 加上偏好的请求仍可发送，没有语言控制能力时不含 Accept-Language；服务器读出的就是客户端的偏好 | 偏好合法；前者不含 TRACE |
| `HFNegotiated.negotiated_trip` | 客户端得到选中表示的数据，并按收到的字段判断它可以合用 | 直接往返的 GET，状态码 200；编码不丢失信息；媒体类型按标准规则比较 |
| `HFNegotiated.reactive_trip` | 从清单中取一项，得到对应的表示 | 清单属实（`ListTrue`） |
| `HFNegotiated.tells_apart`、`HFNegotiated.retry_accepted` | 客户端能得知 415 的实际原因是否为编码；按 Accept-Encoding 改用编码后不会再因此被拒绝 | 响应满足 `Refuses415` |
| `HFNegotiated.ex_trips`、`HFNegotiated.ex_refused`、`HFNegotiated.ex_short_vary` | 两次成功的协商与一次 406；漏掉语言的 Vary 会造成错误的复用 | 具体见证 |

## HTTP 标准安全性 HS-IV-N：修正后执行域上的重判（HS309–HS310）

见 [`hs-iv-n-rfc-v1.md`](hs-iv-n-rfc-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSLimit.JPathD`、`HSLimit.jpathd_refusal`、`HSLimit.jpathd_head`、`HSLimit.jpathd_rfc` | 本轮两条条件绑在实际联合运行走过的服务器状态上，并接回 `JRunD`、`JRun`、`SRun` | `HFLimits.LimitsOk` ＋ 每一步的 `RefusalStep` |
| `HSLimit.step_request_start`、`HSLimit.step_request_exists`、`HSLimit.limit_refusal_method`、`HSLimit.path_limit_method` | 限额拒绝的分帧方法就是客户端在该序号上发出的请求的方法 | `HFConn.conn_split` ＋ `HFServerConn.server_log` ＋ `HFSeq.sequence_boundary`、`texts_unique` |
| `HSLimit.path_head_known`、`HSLimit.path_strict_limits` | 合成判定：客户端无漂移 ＋ 服务器侧 RFC 条件 ⟹ `Framings ∧ StrictAttrib ∧ (live → SimAttrib ∧ SimExact)` | 日志里的拒绝都是限额拒绝，`Idled` 不落在 `HEAD` 上 |
| `HSLimit.pre2_he`、`HSLimit.head_desync_excluded` | **HS309d**：HS291 的原见证被配置本身排除 | `HFLimits.he_unfixed` ＋ `short_not_ok` |
| `HSLimit.may_wait_pre2`、`refusal_408_pre2`、`ends_408`、`rfc_desync_path`、`rfc_head_desync` | **HS310a**：新执行域上重判 HS291，仍为 **NO**（408 见证，两侧 `Should`、无漂移、`RfcRefusalPath`） | `HFServerRead.MayWait` ＋ `E_waits` ＋ `HFLimits.no_limits_ok` |
| `HSLimit.rfc_not_body`、`HSLimit.rfc_not_strict` | 修正后的协议语义**本身推不出**跨端分帧一致性与严格归属 | `HSLimit.rfc_head_desync` |
| `HSLimit.JPath`、`HSLimit.jpathd_jpath`、`HSLimit.jpath_rfc` | 只保留服务器侧条件的联合路径关系，覆盖无漂移的运行 | `JPathD` 去掉无漂移那一条 |
| `HSLimit.lax_cross_path`、`HSLimit.head_known_rfc`、`idle_cross_drifts`、`rfc_body_not_enough` | **HS310b**：HS274 的服务器路径原封不动留在新域内（与运行绑在同一条 `JPath` 上），排除它的是客户端那一步漂移 | `HFLimits.RefusalEntry` 对 `Idled` 无条件成立 |
| `HSLimit.rfc_gaps` | **HS310d**：三处留口——方法未定时的拒绝、连接自身的记录、`CloseOn408`（独立策略，非现行标准的 SHOULD；只证了现有见证不满足它） | `HFLimits.he_unfixed` ＋ `RefusalEntry` 对 `Idled` 成立 |


## HTTP 协议形式化 HF-III-A（HF91–HF100）

见 [`hf-iii-a-v1.md`](hf-iii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFOctets.req_octets`、`HFOctets.rsp_octets`、`HFOctets.rsp_octets_or_close` | 消息占用输入的一个前缀，后面的字节不影响读取；以关闭定界的响应占用全部输入 | 无 |
| `HFOctets.req_one_cut`、`HFOctets.req_not_early`、`HFOctets.rsp_not_early` | 所有合法读法切在同一位置；真前缀不是完整消息 | 见各定理 |
| `HFOctets.req_kind_reads`、`HFOctets.rsp_kind_reads` | 已有的读取关系恰好按 §6.3 的次序决定正文长度 | 见各定理 |
| `HFServerRead.server_reads`、`HFServerRead.server_agree`、`HFServerRead.server_keeps` | 服务器读出的请求与占用的字节；不同服务器读法一致；更多输入到达后读法不变 | 判断满足 `ServerSays` |
| `HFServerRead.strict_settled`、`HFServerRead.no_wait` | 严格文法下完整的请求不能等待，也不能当作不完整 | 见各定理 |
| `HFServerRead.no_limit_400`、`HFServerRead.limit_met` | 没有触及长度上限时，必须回答 400 的请求只能得到 400；413、414、431 必须以触及上限为条件 | 上限由服务器配置 |
| `HFServerRead.server_allowed`、`HFClientRead.client_allowed` | 补充 RFC 义务后的读取关系蕴含已有的 `Allowed` 与 `RAllowed` | 单方向；前者限连接打开，后者不含异常结束 |
| `HFClientRead.end_keeps_error` | 已确定的错误，不因连接结束而变成不完整的响应 | chunked 解码失败除外，§8 定为不完整 |
| `HFServerRead.only_400`、`HFServerRead.faulty_closes`、`HFServerRead.suspect_closes` | 必须回答 400 的情形；长度无法确定时必须关闭；CL 与 TE 同时出现时，处理后必须关闭 | 第一条的例外是在看到错误之前已触及长度上限 |
| `HFServerRead.server_says_ok`、`HFServerRead.server_exists` | 参考读取算法在任何输入上的判断都合法 | SHOULD 级；接收策略不接受冒号前的空白，并跳过开头的空行 |
| `HFClientRead.client_reads`、`HFClientRead.client_agree`、`HFClientRead.client_allowed` | 客户端读出的响应与占用的字节；读法一致；与已有的 `RAllowed` 一致 | 判断满足 `ClientSays` |
| `HFClientRead.client_faulty`、`HFClientRead.incomplete_stops`、`HFClientRead.byclose_lost` | 长度不合法时读不出响应并须关闭；不完整之后不再读取；异常结束的正文不能当作完整 | 见各定理 |
| `HFAssoc.owner_spec`、`HFAssoc.no_owner` | 响应属于第一个没有最终响应的请求；没有未完成的请求时，字节都不是响应 | 读取满足 `Answers` |
| `HFDuplex.trip_request`、`HFDuplex.trip_cut_request` | 请求完整到达时，服务器读出的就是客户端发送的；被截断时读不出请求 | 一次交换 `Trip` |
| `HFDuplex.trip_source`、`HFDuplex.completed_source` | 接受、拒绝、等待、不回答就关闭四种情形下，客户端读出的响应都是服务器为本次请求所写的；交换完成时恰好是全部 | 见 `SentAs` |
| `HFDuplex.trip_response`、`HFDuplex.cut_by_close` | 客户端读出的是所写响应的前若干条；以关闭定界的正文被截断而连接正常关闭时，无法察觉 | 前者不含后者的情形 |
| `HFDuplex.trip_reuse`、`HFDuplex.trip_must_close`、`HFDuplex.trip_permission` | 两端都继续时，各自从对方下一条消息的开头读起；任何一方说过 `close` 时，两端都不继续；两端对是否允许复用的判断相同 | 交换已完成；以客户端实际读到的响应陈述 |
| `HFAssoc.close_is_last` | 读到带 `close` 的响应后不再读取，中间响应也一样 | — |
| `HFDuplex.trip_exists`、`HFDuplex.trip_full`、`HFDuplex.trip_completes` | 不论到达了多少，都有字节层面合法的执行；请求完整到达时有完整的交换；完整到达并被接受时，任何合法的响应序列都能送达 | 前两条为 SHOULD 级，见证是错误响应，不说明 RFC 9110 允许这样回答 |
| `HFDuplex.direct_compliant`、`HFDuplex.compliant_sees` | HF-I-D 的直接往返是完整的合规交换；客户端读到的就是应用给出的回答 | 中间响应不带 `close`；其余见定理 |
| `HFDuplexEx.hf_r1` | Host 为 `a%zz` 的请求只能被拒绝，回答 400；看到错误之前已触及长度上限时例外 | 具体字节 |

## HTTP 标准安全性 HS-IV-O：关闭语义与前提性质（HS311–HS325）

见 [`hs-iv-o-close-v1.md`](hs-iv-o-close-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSClose.JPathG`、`HSClose.jpathg_jpathd`、`HSClose.jpathg_jpath` | 条件作参数的统一联合路径关系，HS309–HS310 的两条关系都是它的双向实例 | 逐构造子对应 |
| `HSClose.jpathg_weaken`、`jpathg_both_left`、`jpathg_both_right`、`jpathg_close_refusal`、`jpathg_both_jpath` | 条件可弱化、可合并、可拆分，判定不离开所针对的运行 | 归纳 |
| `HSClose.halted_step`、`HSClose.halted_run` | **HS320**：读取停下之后日志、模式与所欠的都不再变 | `HFSeq.Reads1` 产生记录的构造子都从 `Reading` 或 `Bodying` 出发 |
| `HSClose.answer_due_closes`、`refusal_answer_closes`、`idle_answer_closes`、`close408_group_closes` | **HS314、HS315**：答复一条 due 且最后的记录必须结束连接，`Should` 级服务器还要声明 close | `W_answer` 的前提 ＋ `HFDuplex.Told` ＋ 拒绝不可能用隧道组答复 |
| `HSClose.close_stops_client`、`stopped_files_nothing`、`close_stops_filing` | **HS316**：客户端归档声明 close 的响应后不再归档任何响应 | `HFClientConn.KInv` 的 `ki_told` ＋ 归档三支都要 `reads` |
| `HSClose.idle_head_breaks` | **HS317、HS318**：`Idled` 落在 HEAD 序号上必然破坏 `HeadKnown`／`Framings`／`BodyAgrees` | `HFServerConn.log_idled` ＋ `idle_framed` |
| `HSClose.idle_head_path`、`idle_head_witness`、`idle_premise_needed` | **HS319**：HS310c 第二项前提不可删（HS-F145 的 OPEN 关闭） | 无漂移见证，服务器每一步同时满足 `RefusalStep` 与 `CloseOn408` |
| `HSClose.jpathg_add_close`、`close_policy_free_client`、`close_policy_not_strict` | **HS321、HS322（HS-F146）**：修正域 ＋ `CloseOn408`、对客户端无任何要求时，严格归属为 **NO** | 策略只约束追加 `Refused` 408 那一步，见证日志里没有这种记录 |
| `HSClose.CloseKept`、`HSClose.close_kept_stops` | **HS-F147**：跨端关闭声明保持被命名，它正好是 HS315 到 HS316 之间缺的那一步（**该性质本身未证**） | 不借以 `HFMulti.Framings` 为前提的归属定理 |
| `HSClose.prefix_not_hopeless`、`prefix_not_bad_line`、`pre2_not_hopeless`、`prefix_refusal_cases` | **HS323（模型内部，HS-F150）**：完整严格请求的前缀上，`HFServerRead.Hopeless` 与 `Spec.BadRequestLine` 那两支拒绝都不可用 | `HFOctets.ReqOctets` 在 `Spec.strict` 上的回读 |
| `HSClose.unimplemented_fixed`、`expect_other_fixed`、`refusal_open_cases` | **HS323（模型内部）**：501 与 417 自带已读出的请求行，方法已定；非限额非 408 且方法未定的拒绝只剩 411 与空 Host 的 400 | `HFLimits.method_fixed_start` |
| `HSClose.sd_two_directions` | **HS324**：同一条运行上请求方向安全而响应归属失败 | `HSLimit.rfc_head_desync` ＋ `HSJoint.hs_conn_no` |

## HTTP 标准安全性 HS-IV-P：严格响应归属的前提（HS326–HS345）

见 [`hs-iv-p-attrib-v1.md`](hs-iv-p-attrib-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSFixed.DomFree`、`DomKeep`、`DomShould`、`dom_should_keep`、`dom_keep_free`、`dom_free_run` | **HS326**：三个执行域及其包含关系，服务器路径就是这条运行自己的 | 都带修正域与 `HFLimits.CloseOn408`，差别在客户端条件与服务器等级 |
| `HSFixed.dom_should_nonvacuous`、`dom_keep_nonvacuous` | **HS327**：三档都不空 | HS319 的见证落在最窄那一档 |
| `HSFixed.dom_free_not_strict` | **HS328**：对客户端无要求时，严格归属为 **NO** | HS-IV-O 的见证 |
| `HSFixed.refusal_or_closing` | **HS329**：一条拒绝要么经 `Spec.Allowed`，要么是 §8 在连接收尾时对不完整请求的许可 | `HFServerRead.ServerSays` 的两支 |
| `HSFixed.text_req`、`text_not_hopeless`、`text_not_bad_line`、`reqline_req`、`reqstart_req`、`refusal_line` | **HS330**：联合运行里，既非限额也非 408 的 `Allowed` 拒绝必定在读出完整请求行之后做出 | 服务器输入是客户端完整严格请求的前缀或包含它；`Spec.ws_colon_at` 在起始行位置为假 |
| `HSFixed.mayrefuse_line_method`、`open_refusal_method` | **HS331**：输入里有完整请求行时，`HFDuplex.AnswersFor` 直接把分帧钉死 | 不需额外条件 |
| `HSFixed.SeenRefusalStep`、`path_refusal_method`、`path_head_known_seen`、`path_strict_seen` | **HS332**：HS310c 的前提从「每条拒绝都是限额状态」放宽成「没有 408 拒绝」 | 两个守卫：读侧仍开、确实收到字节；限额状态不需要它们 |
| `HSFixed.close_not_kept` | **HS333**：跨端关闭保持在 `DomFree` 上**不成立**——服务器声明 close，客户端在同序号归档了 200（不漂移的两档仍 OPEN） | `DomFree` 的那条运行，日志里没有任何 `Refused`，客户端漂移 |
| `HSFixed.GotDecided`、`got_decided_close_kept` | **HS334、HS335**：精确形式的归属反过来蕴涵关闭保持，故它不能作为证明归属的杠杆 | —— |
| `HSFixed.HeadKnownBut`、`head_known_but_head`、`head_known_but_none`、`head_known_but_equiv`、`but_not_enough` | **HS337–HS340**：豁免一个序号只有在那里压着 HEAD 时才真放宽，而那正是争议见证的形状——放宽有实质内容，该方向未被证伪 | 逐序号陈述的 `HeadKnown`；现有归属定理以整体 `Framings` 为前提故套不上 |
| `HSFixed.DomKeepSeen`、`dom_keep_seen_keep`、`dom_keep_seen_nonvacuous`、`dom_keep_seen_strict` | **HS341**：在 `DomKeepSeen` 上还能坏事的只剩 408 拒绝与 HEAD 序号上的连接自身记录；`DomKeep` 另有不满足守卫的拒绝一类 | 两个守卫加在服务器步骤上；`dom_keep_seen_keep` 只是单向 |
| `HSFixed.close408_stops_filing` | **HS342**：`Should` 级服务器 ＋ 关闭保持 ⟹ 客户端此后一条都不再归档 | 关闭保持是其中唯一未证的前提 |
| `HSFixed.dom_free_should_not_strict` | **HS343**：服务器遵守 §9.6 的 SHOULD 弥补不了一个漂移的客户端（不漂移时是否起作用仍 OPEN） | `HSRefuse.origin_late` 的等级就是 `Should` |
| `HSFixed.sd_rv_same_hole` | **HS344**：SD-II 的 `SOResp.InstAttribRV` 败在同一个见证上，整条读完 408 的客户端满足它；两条线的适用域并不相同 | `SOResp.inst_attrib_rv` 还要求带标签运行与 `reads`；两项转移结论列为待验证 |

## HTTP 标准安全性 HS-IV-Q（第一批）：响应头的唯一性与跨端关闭保持（HS346–HS355）

见 [`hs-iv-q-rhead-v1.md`](hs-iv-q-rhead-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSRHead.rhead_one`、`HSRHead.rhead_field_values`、`HSRHead.rhead_says_close` | **HS346、HS347**：同一串字节上的两次响应头解析，版本、状态码、原因短语与剩余输入都相同，字段相似，字段取值语义与 close 声明相同 | `Response.RHead` 的定义不含请求方法；`Response.RHead_mono` ＋ `Response.rhead_exec_complete` ＋ `SpRun.fs_sim` |
| `HSRHead.resp_head_one` | **HS347**：两次 `Response.Resp` 方法不同、profile 不同、是否到末尾不同，仍给出同一个头部（正文不在内） | 同上，经 `Rs_intro` 的头部分量 |
| `HSRHead.pline_more`、`fields_more`、`rhead_more`、`rhead_prefix_one` | **HS348、HS349**：头部不受后来字节影响；前缀上读出的头部就是任何扩展上读出的头部 | 对 `Fields` 的五个构造子逐一搬运 |
| `HSRHead.written_close_kept`、`written_close_stops` | **HS350**：服务器按 `RSer.rser` 写出的 close，就是客户端在那串字节上读出的 close，**不经任何归属定理** | `RSer.rser_ok` ＋ `RSer.rser_roundtrip` ＋ HS346 |
| `HSRHead.CloseKeptFinal`、`close_kept_final`、`close_final_stops`、`close_final_stops_filing` | **HS351、HS352（HS-F152）**：`HSClose.CloseKept` 中间响应那部分义务从未被用过，可以撤掉 | 一条带 close 的记录即足以停下客户端 |
| `HSRHead.ReadAligned`、`aligned_close_kept`、`aligned_close_final` | **HS352**：剩下的不是关于 close 的问题，而是关于字节位置的问题 | 把「记录读自该组最后一条响应的字节」单列为条件 |
| `HSRHead.HeadOctets`、`rspoctets_head`、`byclose_head`、`head_octets_close` | **HS353**：服务器放上线路的两种方式都给出「那串字节以该响应头部开头」，在其上读出的响应与它头部一致 | `HFOctets.RspOctets` 与 `HFOctets.ByClose` 两支 |
| `HSRHead.wrote_last`、`wrote_nonnil`、`last_cons_ne`、`replied_wrote`、`replies_split` | **HS354**：一组的字节以该组最后一条响应的头部字节结尾，并在已写出的文本里占一段 | 对 `HFDuplex.Wrote` 与 `HFServerConn.Replies` 归纳 |
| `HSRHead.server_last_head` | **HS355**：服务器一侧的对齐义务无条件成立，**不假设任何分帧一致性** | `HFServerConn.SInv` 的 `si_said` |
| `HSRHead.GotAtGroup`、`got_at_group_kept`、`got_at_group_stops`、`got_at_group_head` | **HS355**：客户端读取位置条件之下，完整的 `HSClose.CloseKept`、408 链条结论与状态码／字段归属都成立，全程不用 `HFMulti.Framings`（该条件本身未证） | 客户端在该序号上的记录读自该组最后一条响应的头部字节 |
| `HSRHead.wrote_single_head`、`piece_head`、`GotAtPiece`、`got_at_piece_head` | **HS-F157**：按组内位置的对应——每条记录只与它自己那一条组内响应一致，中间响应不再被要求与最终响应相同 | `SOResp.Piece` ＋ 服务器写出的三种方式 |
| `HSRHead.GotPlaced`、`got_placed_piece`、`got_placed_head` | **HS-F158**：把四项位置写全（组的起点、组内起点、两侧字节的开头、客户端读点），结论不变 | 沿用 `SOResp.InstAttribR` 的形状 |
| `HSRHead.server_last_head_sent` | **HS-F158**：该组文本已写完时，分解落在真正写出的 `s_out s` 上 | `s_left s = []` |
| `HSRHead.interim_up_not_101`、`is_final_not_101`、`interim_high`、`refusal_final`、`close_kept_final_hf` | **HS-F159**：`Response.interim` 与 `HFAssoc.is_final` 只在 101 上不同；本轮涉及的拒绝与 408 上两种判定一致 | 状态码不小于 400 |

## HTTP 标准安全性 HS-IV-Q（第二批）：客户端读取轨迹与守卫的判定（HS353、HS359–HS360）

见 [`hs-iv-q-align-v1.md`](hs-iv-q-align-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSAlign.rbody_cut`、`resp_chunk`、`skipped_chunk` | 客户端读出的每条响应都从手上字节的开头切下一段，段首是它的头部 | 对 `Response.RBody` 的五个构造子逐一处理；不限 profile，也不限是否到末尾 |
| `HSAlign.ChunkHead`、`Seg`、`ReadTrace`、`client_read_trace` | **HS353（客户端一半）**：已读过的字节 `c_all k = concat us ++ c_in k` 切成「读出的响应 ＋ 按 `HFAssoc.Unowned` 丢弃」的序列 | 对客户端运行的十个构造子归纳 |
| `HSAlign.client_read_trace_should` | `Should` 级客户端丢掉的段都是空白的 | `U_close` 被 `n <> CStop` 排除，`U_adrift` 要求不遵守 `Should` |
| `HSAlign.mayrefuse_nonempty`、`step_request_ne` | **HS359**：守卫「输入非空」是免费的——`HFServerConn.MayRefuse` 本就含 `HFServerRead.ReqBegun`，而桥接只用它得到这一件事 | `HSLimit.step_request_exists` 的证明末尾只需要与空输入矛盾 |
| `HSAlign.any_refusal_method` | **HS360**：§8 那一支只带 400 或 408，所以其他状态码上「读侧仍开」这个守卫用不上 | `HSFixed.refusal_or_closing` ＋ `HSFixed.refusal_line` |
| `HSAlign.Seen400Step`、`seen_of_seen400`、`path_refusal_method_400`、`path_head_known_400`、`path_strict_400` | **HS360**：守卫缩成一条「状态码不是 400，或读侧仍开」，HS332 的三条结论原样成立 | 比 `HSFixed.SeenRefusalStep` 弱 |
| `HSAlign.DomKeep400`、`dom_keep_seen_400`、`dom_keep_400_strict` | **HS360**：相应执行域上的 YES；HS-F151 的第三类收缩为「读侧关闭后的 400 拒绝」 | 仍要「没有 408 拒绝」与「`Idled` 不落在 HEAD 序号上」 |
| `HSAlign.CSeg`、`CTrace`、`cseg_seg`、`ctrace_readtrace`、`kstep_got`、`cseg_mono`、`client_ctrace` | **HS-F160**：每段带上标签——读出并归档（带序号与记录）、跳过、丢弃；区间仍未记 | 归档只增不减 |
| `HSAlign.close_400_cases`、`close_400_ordinary` | **HS-F162**：读侧关闭后的 400 分两支——普通拒绝（与结束状态无关，仍在读出请求行之后）与 §8 那一支（必带 `NoRequest` 与 `ReqBegun`） | `HFServerRead.ServerSays` 的两条拒绝来源 |

## HTTP 标准安全性 HS-IV-Q（第三、四批）：同一字节起点与归纳的前提位置（HS353a、HS354a、HS355a–b、HS356–HS358）

见 [`hs-iv-q-place-v1.md`](hs-iv-q-place-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSAhead.wrote_first_head`、`aheadi_read_head`、`ahead_read_head` | **HS355c**：不变量的 `HFMulti.Ahead` 那一支上两个偏移量按构造相等，所以客户端在读点上读到的就是该组下一条尚未归档的响应的头部 | 服务器已决定当前序号那一组（`c_owner k < vdone s`） |
| `HSAhead.minvc_aheadc`、`minvc_read_case`、`minvc_read_head` | **HS363**：当前序号上有已发出的请求时交叉态不成立（`HSIdle.crossing_no_read`），而归档一条响应的那一步本身就提供这样的请求；于是在 `HSIdle.MInvC` 之下，客户端读出的记录就是该组下一条尚未归档的响应（`SentAs`），字节一层上读点就是它的头部 | `HSIdle.MInvC`（其自身仍由 `HFMulti.Framings` 得到） |
| `HSAhead.read_head_or_crossing` | **HS355c（二值）**：读点上的响应就是该组下一条尚未归档的响应，**除非这条运行处在 `HSIdle.Crossing0` 交叉态**；陈述里没有任何分帧条件 | `HSIdle.MInvC` ＋ `reads k` |
| HS-F163 的限定 | 同一起点上头部语义一致**不**蕴涵后续读点一致：方法相关的正文定界差异仍可能让下一次读取的起点分开，这里不给出任何关于全部走私或全部语义失步的成因判定 | — |
| HS-F164 的限定 | `HSPlace.GotAtOffset` 里存在量化的 `w`、`pp` 尚未绑定服务器实际输出中该组的区间，`p1` 也未绑定产生该记录的消费事件；当前读点的对应已证（`HSAhead.minvc_read_case`），任意历史记录的实际区间来源未由 `GotAtOffset` 单独证明 | — |
| `HSPlace.begins_common`、`prefix_at_length` | 同一串字节的两个开头总有一个是另一个的开头；等长的前缀相同 | `app_eq_app` |
| `HSPlace.head_same_start` | **HS355a**：两次读取从同一个字节开始，就读出同一个头部——版本、状态码一致，字段语义相似，close 声明相同 | 不需读到末尾、不需同一 profile、不需方法共识，不用 `HFMulti.Framings` |
| `HSPlace.place_head` | **HS355b**：写成偏移量——客户端读点与服务器响应起点的偏移量相等时结论成立 | `HFConn.conn_ends` 的 `Begins (c_all k) (s_out s)` |
| `HSPlace.GotAtOffset`、`got_at_offset_head` | **HS353a、HS354a**：带区间的条件（组起点、组内起点、客户端读点、偏移量关系），每条记录与它自己那一条组内响应一致 | 组内位置用 `SOResp.Piece`；偏移量相等本身未证 |
| `HSPlace.got_at_offset_close`、`got_at_offset_stops` | 服务器声明的 close 就是客户端读到的 close，客户端此后不再归档 | 接 `HSClose.close_stops_client` |
| `HSMinv.FramingsAt`、`framings_at`、`IdleFramings`、`framings_idle`、`idle_framings_but` | **HS356**：逐序号的框架一致性，以及只管连接自身记录那些序号的版本 | —— |
| `HSMinv.idle_group_client_idle`、`crossing0_ahead_idle`、`fill_framings_idle`、`aheadc_client_fill_idle`、`client_step_idle` | **HS356、HS357**：归纳的客户端一侧只用到连接自身记录那些序号上的一致 | 脚本是 `HSIdle.client_step_x1` 的副本，HSIdle 未改 |
| `HSMinv.MixRun`、`mixrun_jrun`、`mixrun_minvc`、`mixrun_strict` | **HS357**：客户端步只要求弱前提、服务器步要求全局前提的运行，照样带着 `HSIdle.MInvC` 并给出严格归属 | `HSIdle.jrun_minvc` 是每步都要全局前提的特例 |
| `HSMinv.ServerNeeds`、`server_needs_of_framings`、`mix_client_but` | **HS358**：服务器一侧的用处定位在它答复的那个序号；被豁免的序号上没有连接自身记录时，客户端各步对它毫无要求 | `HFMulti.group_client` 仍取全局条件，逐序号化未做 |
### `theories/HSTimeout.v`

`jpathg_keep`、`dom_keep_408_terminal`、`dom_keep_408_log_closed`、`NoIdleHead`、`IdleHead`、`Terminal408`、`no_idle_head_iff`、`keep400_noidlehead_strict_or_timeout`、`should400_noidlehead_strict_or_timeout`、`idle_head_b`、`idle_head_b_false`、`idle_head_b_true`、`keep400_cases`、`ServerNeedsPre`、`server_needs_pre_of_framings`、`ServerStepLocal`、`server_step_local_holds_of_framings`、`LocRun`、`locrun_jrun`、`locrun_minvc`、`locrun_strict`、`aheadi_wrote`、`aheadc_wrote`、`idle_head_breaks_framings`。
### `theories/HSNeed.v`

`idle_head_minvc`、`need_not_framings`、`strict_needs_only_gotinv`、`minvc_gotinv`、`GotInvKept`、`gotinv_kept_of_minvc`、`minvc_at_idle_head`、`gotinv_server_same`、`gotinv_client_same`、`gotinv_server_quiet`。
### `theories/HSTail.v`

`GotAt`、`GotInvBut`、`gotinv_at`、`gotinv_but`、`gotinv_tail`、`gotinv_of_but`、`gotinv_of_but_quiet`、`gotinv_tail_free`、`idle_head_gotinv_split`、`idle_head_but`、`gotinv_split_roundtrip`。
### `theories/HSStrong.v`

`head_desync_mid`、`desync_sentas`、`desync_gotinv`、`desync_strict`、`desync_not_minvc`、`strict_without_minvc`、`gotinv_not_minvc`。


## HTTP 协议形式化 HF-III-B（HF101–HF110）

见 [`hf-iii-b-v1.md`](hf-iii-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFDecode.decodes_final`、`HFDecode.decoded_iff` | 部分到达的 chunked 正文解出的数据是最终数据的开头；可以解出的恰好是某个最大值的全部开头 | 无 |
| `HFGiven.req_part_final`、`HFGiven.rsp_part_final` | 头部与已交付的数据属于最终读出的消息 | 最终读法是任意合法读法 |
| `HFGiven.req_part_head`、`HFGiven.req_part_not_400` | 头部通过检查后即可开始交付；交付之后不会再因头部必须回答 400 | 无 |
| `HFGiven.req_course`、`HFGiven.rsp_course`、`HFGiven.course_free` | 结果与到达、交付的切分无关；每种交付方式都可以实现 | 无 |
| `HFSend.req_sent_ends`、`HFSend.rsp_sent_ends` | 分批写出并结束的，就是严格文法下的完整消息 | 无 |
| `HFSend.req_sent_can_end`、`HFSend.rsp_sent_can_end` | 发送的每一步都能继续写成完整消息 | 无 |
| `HFSend.req_sent_stopped`、`HFSend.rsp_sent_stopped`、`HFSend.rsp_sent_incomplete` | 提前停止时，没有接收方读出完整消息 | 以 chunked 分帧，或以 Content-Length 分帧而数据不足 |
| `HFSend.rsp_cut_told`、`HFSend.rsp_cut_recorded` | 响应没有写完而连接结束时，收到过字节的客户端记为不完整，没收到的没有响应 | 同上；连接已结束 |
| `HFSend.req_stream_can_end`、`HFSend.rsp_stream_can_end` | 遵守分帧义务的流式发送方总能结束为满足同样义务的完整消息 | 无 |
| `HFFlow.flow_bound`、`HFFlow.flow_all` | 接收方得不到尚未写出的数据；写出的数据全部到达后都可以交付 | 无 |
| `HFFlow.flow_request`、`HFFlow.flow_response` | 一次交换中，任一方交付的数据是对方同一条消息的正文开头 | 一次交换 `Trip` |
| `HFIncr.feed_once`、`HFIncr.client_feed_once` | 逐批判断的参考算法与一次性读取给出同样的结果，剩余字节也相同 | 无：任意切分，任意结束方式 |
| `HFIncr.serving_once`、`HFIncr.once_serving` | 任意合法的增量服务器与一次性读取互相对应 | 一次性到增量：判断不是等待。增量到一次性：接受时无条件；拒绝 408 时连接已结束且全部输入不含完整请求，必须回答 400 时回答的是 400 或长度上限 |
| `HFIncr.serving_given`、`HFIncr.serving_used` | 已交付的是正文的开头；消费的恰好是整条消息 | 请求已读出 |
| `HFIncr.after_head`、`HFIncr.past_resume`、`HFIncr.count_resume` | 已处理的字节可以丢弃，保留的状态足够继续读取 | 足够，不是最小；`after_head` 只分解成功的读取 |
| `HFIncr.judged_408`、`HFIncr.peer_fault_read`、`HFIncr.fault_abandon_read` | 只有超时可以回答 408；对方关闭、故障与放弃读到的相同，区别在谁停止 | 超时是外部事件 |
| `HFFlow.sent_in_trip` | 写到一半的最终响应是某个完整响应的开头 | 101 只在请求提出升级时发送；构造的是 `Wrote`，完整的 `Trip` 还要其余前提 |
### `theories/HSDrift.v`

`client_step_idle_nodrift`、`MixRunD`、`mixrund_jrun`、`mixrund_minvc`、`mixrund_strict`、`LocRunD`、`locrund_jrun`、`locrund_minvc`、`locrund_strict`、`mixrun_mixrund`。
### `theories/HSHeadTail.v`

`sentas_of_head`、`sentas_split`、`resp_body_nil`、`head_octets_reason`、`sentas_of_start`、`gotat_single_head`、`gotinv_tail_head`、`head_no_body`、`head_not_tunnel`、`gotat_head_index`。
### `theories/HSJudge.v`

`srv_lim_not_ok`、`desync_not_free`、`desync_not_keep`、`desync_not_should`、`head_desync_outside`、`drifts_km1_km2`、`km1_km2_not_nodrift`、`two_causes`、`dom_keep_jrund`、`dom_keep_framings_strict`、`dom_should_framings_strict`、`lax_head_known`、`lax_not_strict`、`lax_not_keep`、`rfc_desync_not_keep`、`rfc_desync_not_should`、`keep_client_step`、`keep_client_stays`、`keep400_disagree_408`、`keep_seen_disagree_408`、`keep_judgement`。
### `theories/HSKeepBut.v`

`gotat_fits`、`gotat_same`、`gotat_grow`、`GroupsKeep`、`groups_keep_same`、`groups_keep_append`、`gotinvbut_server`、`gotinv_server`、`gotinvbut_file`、`gotinvbut_advance`、`gotinvbut_file_advance`、`keepbut_obligations`。
### `theories/HSStart.v`

`read_starts_at_group`、`start_sentas`、`run_start_sentas`、`run_start_gotat`、`run_start_gotat_advance`、`start_obligations`。
### `theories/HSFiled.v`

`filed_once`、`filed_elsewhere`、`groups_keep_quiet`、`groups_keep_answer`、`run_file_gotinv`、`owner_advance`、`final_filing_reachable`、`run_file_advance_gotinv`、`run_file_strict`、`run_file_advance_strict`、`run_file_strict_head`。
### `theories/HSCases.v`

`HeadDecides`、`decides_head`、`refusal_no_body`、`refusal_no_tunnel`、`refusal_decides_iff`、`case_408`、`case_400`、`case_idle_head`、`decides_304`、`decides_204`、`run_file_strict_decides`、`three_classes`。
### `theories/HSInduct.v`

`gotinvbut_fresh`、`gotinvbut_same`、`ButRun`、`butrun_jrun`、`butrun_gotinvbut`、`butrun_gotinv`、`butrun_strict`、`butrun_strict_quiet`、`butrun_final_step`、`idle_head_decides`、`keep400_idle_head_strict`、`keep400_what_is_left`、`refusal_body_is_the_gap`。
### `theories/HSBody.v`

`AlignedAt`、`WroteFor`、`StartsAt`、`starts_at_split`、`wrote_for_is_method_relative`、`minvc_starts_at`、`wrote_front`、`starts_at_sentas`、`starts_at_sentas_open`、`starts_at_sentas_prefix`、`starts_at_body`、`refusal_body_closed`、`starts_at_gotat`、`minvc_gotat`、`body_obligation_discharged`、`alignment_is_what_is_left`。
### `theories/HSGroups.v`

`sstep_said_pre`、`vgroups_grow_at`、`sstep_groups_keep`、`minvc_groups_keep`、`minv_groups_keep`、`jstep_server_groups_keep`、`butrun_server_step`、`butrun_server_step_minvc`、`server_obligation_settled`、`owner_bound_not_free`、`server_step_under_bound`。


## HTTP 协议形式化 HF-III-C（HF111–HF120）

见 [`hf-iii-c-v1.md`](hf-iii-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFPersist.persists_iff`、`HFPersist.persists_origin`、`HFPersist.proxy_10_closes` | `Spec.persistent` 是 §9.3 中非代理接收方的情形；代理不与 HTTP/1.0 客户端保持连接 | 无 |
| `HFSeq.sequence_agree` | 任意两个合法的服务器读同一段字节，相同位置上的请求相同 | 无 |
| `HFSeq.sequence_sent`、`HFConn.conn_requests` | 服务器的第 i 项对应客户端发送的第 i 个请求 | 客户端按严格文法发送 |
| `HFSeq.sequence_more`、`HFSeq.sequence_last` | 之后的字节不改变已读出的消息；结束连接的请求是最后一项 | 无 |
| `HFServerConn.server_replies`、`HFServerConn.server_reply` | 写出的响应按请求的次序依次相接，每组属于相应的请求 | 无 |
| `HFServerConn.server_shut`、`HFServerConn.request_halts` | 停止之后不再接受或拒绝请求；`close` 等使服务器停止 | 无 |
| `HFServerConn.due_closes`、`HFServerConn.close_said_closes` | 对结束连接的请求给出最终响应之后，或写出带 `close` 的响应之后，只能写完并关闭 | 协议切换除外 |
| `HFServerConn.server_goes_on`、`HFServerConn.server_reads_on` | 服务器总能继续 | 见证是错误响应 |
| `HFClientConn.client_waits`、`HFClientConn.client_owner` | 等待中的恰好是没有最终响应的请求；每条响应属于已发送的请求 | 无 |
| `HFClientConn.close_sent_last`、`HFClientConn.close_sent_closes`、`HFClientConn.close_got_shut` | 客户端发送或收到 `close` 之后的义务 | 协议切换除外 |
| `HFClientConn.unasked_not_read` | 没有请求等待时到达的数据不会留给之后的请求 | 无 |
| `HFServerConn.acts_run`、`HFClientConn.answers_run`、`HFConn.trip_conn` | HF-III-A 的一次交换是连接的一种运行 | 交换之后没有其他消息的字节 |
| `HFSeq.sequence_split`、`HFSeq.sequence_texts`、`HFConn.conn_split` | 连接上的第 i 次读取是剩余字节上的单次读取，剩余字节从客户端前 i 个请求之后开始，之前的读取结果保留 | 无 |
| `HFSeq.proxy_10_reads`、`HFSeq.proxy_10_first` | 代理收到 HTTP/1.0 请求后，不论接受、拒绝还是排空，都不再读下一个 | 无 |
| `HFClientConn.ended_no_start`、`HFServerConn.ended_input` | 输入结束后客户端不再发起新请求，服务器的输入不再变化 | 无 |
| `HFServerConn.log_judged`、`HFServerConn.never_late_408` | 记录中的 408 都有超时依据 | 配置给出超时前提 `k_late` |
| `HFClientConn.unasked_dropped` | 没有请求等待时到达的数据，在发起下一个请求之前已经丢弃 | 无 |
| `HFSeq.sequence_boundary`、`HFSeq.sequence_agree_at`、`HFServerConn.log_refused_at` | 两个读取者读过相同项数后停在同一位置；实际运行中的拒绝保留当时的输入、连接状态与方法 | 无 |
### `theories/HSClient.v`

`jrun_queue`、`jrun_final_step`、`final_filing_step`、`SameStart`、`same_start_aligned`、`aligned_is_the_weak_reading`、`wrote_tail_nil`、`starts_at_gotat_advance`、`snoc_neq`、`kstep_got_owner`、`butrun_client_step`、`butrun_step`、`butrun_step_bound`、`quiet_from_fresh`、`step_obligations_named`。
### `theories/HSLocal.v`

`sstep_said_grow`、`vgroups_keep_said`、`groups_keep_pre_nil`、`sstep_said_pre_final`、`groups_keep_pre_final`、`groups_keep_owner_said`、`sstep_groups_keep_local`、`sstep_groups_keep_sharp`、`jstep_groups_keep_local`、`butrun_server_step_local`、`butrun_step_local`、`owner_bound_failure_is_not_keep_failure`、`keep_failure_needs_unfinished_early`。
### `theories/HSFramed.v`

`step_local`、`server_step_local`、`locrun_minvc_now`、`locrun_strict_now`、`locrund_minvc_now`、`locrund_strict_now`、`strict_without_interface`。
### `theories/HSIdleHead.v`

`HeadReadAt`、`HeadGroupSingle`、`head_read_group`、`head_read_gotat`、`butrun_head_file`、`butrun_head_strict`、`idle_head_run_strict`、`idle_head_obligation_named`。
### `theories/HSIdleAnswer.v`

`vgroups_tail_one`、`groups_keep_owner_said_at`、`butrun_step_local_guarded`、`head_group_single_not_necessary`、`replied_idle_group`、`head_group_single_replied`、`idle_record_408`、`idle_record_single`、`idle_index_strict`、`filed_needs_group`、`group_says_nothing_of_the_client`、`idle_head_answered`、`group_single_without_filing`。
### `theories/HSIdleFrozen.v`

`idle_head_not_idle_framings`、`kstep_sent_at`、`locrund_no_client_step_at_idle_head`、`locrund_idle_head_frozen`、`locrund_idle_head_strict`、`locrund_idle_head_is_frozen`、`idle_head_rules_out_locrund_route`、`idle_head_gap_is_the_pre_group`。
### `theories/HSIdlePre.v`

`reads1_halted_entry`、`reads1_bodying_entry`、`reads1_bodying_none`、`reads1_halted_none`、`sstep_pre_at`、`srun_pre_at`、`pre_entry_took`、`idled_no_pre`、`idled_groups_said`、`idled_index_said`、`idle_record_408_any`、`idle_head_gap_closed`。
### `theories/HSKeepStrict.v`

`sstep_groups_grow`、`sstep_respdecided`、`sstep_strict`、`srun_strict`、`kstep_strict_nofile`、`strict_lost_only_when_filing`、`jstep_strict`、`strict_run`、`strict_all_fileok`、`fileok_iff_strict`、`idle_head_keeps`、`not_fileok_cl_should`、`dom_keep_not_fileok`、`dom_keep_fileok_no`、`dom_should_fileok_no`。
### `theories/HSHccFix.v`

`hok_refl`、`hok_sym`、`hok_trans`、`hverdicts_disjoint`、`hcci_parts`、`exec_policy_rfc`、`exec_rfc_base`、`exec_policy_base`、`dom_keep_policy`、`dom_should_policy`、`exec_layers_nonempty`。
### `theories/HSProjReq.v`

`withspans_nth`、`withspans_length`、`iw_of_nth`、`iw_of_faithful`、`took_prefix_nth`、`ir_of_nth`、`ir_of_faithful`、`took_prefix_all`、`ir_of_complete`、`bodying_not_reqproj`、`proj_align`、`proj_sem`、`proj_request_side`、`reqproj_nonvacuous`。


## HTTP 协议形式化 HF-III-D（HF121–HF130）

见 [`hf-iii-d-v1.md`](hf-iii-d-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFMulti.conn_responses` | 客户端读出的每条响应都是服务器为同一位置的请求写出的；已得到最终响应的请求，读出的一组与写出的一组逐项满足 `SentAs` | `Steady`、`Framings` |
| `HFMulti.written_out`、`HFMulti.last_out` | 每个已写完的组在服务器实际输出中的位置；正在写的组已写出的是其文本的开头 | 无 |
| `HFPipe.RetryPlan`、`HFPipe.retry_once`、`HFPipe.serial_resend` | 重试按原连接中的请求位置，保留内容相同的请求；自动重试过的不再重试；逐个等待的新连接满足流水线规则 | SHOULD 级 |
| `HFMulti.conn_exchange`、`HFMulti.conn_request_text` | 每个完成的交换在两个方向上分解：服务器的读取正好取走客户端为它写出的文本，写出的组就是客户端读出的组 | `Steady`、`Framings` |
| `HFMulti.completed_kept` | 之后的任何步骤（关闭、输入结束、协议切换）都不改变已完成的交换 | 无 |
| `HFMulti.group_interval`、`HFMulti.interval_kept` | 客户端为每个完成的组消费的字节区间，与服务器为它写出的区间从同一位置开始、逐字节相同；之后客户端关闭、协议切换或服务器停止都不改变它，该组也一直是已写完的 | `Steady`、`Framings`，取区间时客户端仍在读取 |
| `HFMulti.owner_interval`、`HFMulti.final_interval` | 正在读的组只消费了已读出的 1xx；读最终响应时区分自定界（区间正好是组的文本）与以关闭定界（取走已收到的全部字节，组文本以连接结束） | 同上 |
| `HFMulti.begun_out` | 已开始写出的组在 `s_out` 中有非空的一段，紧接在之前各组的文本之后 | 无 |
| `HFPipe.RetryRun`、`HFPipe.retry_identity`、`HFPipe.retry_distinct`、`HFPipe.retry_second`、`HFMultiEx.retry_run_witness` | 两连接的重试组合：新连接的每个请求就是旧连接计划中对应位置上未回答的那个请求，不同请求来自不同位置；第二个请求等第一个不再等待；有非空见证 | 旧连接已关闭；新连接按 `Pace` 运行 |
| `HFMulti.received_decided`、`HFMulti.received_written`、`HFMulti.decided_unwritten` | 响应的已决定、已写出与已收到分开：`s_done` 计的是选定的组，不是完成的交换 | `Steady`、`Framings`；写出要求客户端仍在读取 |
| `HFMulti.server_step`、`HFMulti.client_step` | 两端的每一步都保持未读字节与已写响应的对应 | 同上 |
| `HFPipe.serial_may`、`HFPipe.safe_may`、`HFPipe.unsafe_alone` | 串行处理总是允许；安全方法可以任意次序；不安全的方法单独处理 | 无 |
| `HFPipe.serial_pace`、`HFPipe.retried_second`、`HFPipe.no_pipe_after_unsafe` | 不用流水线总是允许；重试的新连接上第二个请求等第一个的最终响应；SHOULD 级不在不幂等的请求之后继续发送 | 后两项：是否为重试、能否恢复是外部事实 |
| `HFPipe.prun_krun` | 满足节奏规则的运行是 HF-III-C 的客户端运行 | 无 |
| `HFPipe.retry_post` | 重试计划中的 POST 要求客户端知道其语义幂等或它从未被应用 | SHOULD 级 |
| `HFMultiEx.blind_head`、`HFMultiEx.blind_close_stops` | 按错误方法分帧的拒绝使后续响应错位；带 `close` 时不会 | 具体字节 |
### `theories/HSProjResp.v`

`byclose_nonempty`、`rsptext_nonempty`、`wrote_chunks`、`spans_of_nth`、`spans_of_nonempty`、`spans_of_seq`、`concat_split`、`firstn_snoc`、`resp_instance_spans`、`inst_at_tagged`、`inst_at_tagged_other`、`group_inst_count`。
### `theories/HSProjIg.v`

`inst_at_app`、`excl_app`、`nonempty_app`、`spans_of_le`、`spans_of_pos`、`slice_app`、`gtexts_ig`、`resp_span_ig`。
### `theories/HSProjIc.v`

`forall2_nth_l`、`recs_at_tagged`、`recs_at_tagged_other`、`group_records_spans`、`group_lrespi_at`。
### `theories/HSProjWf.v`

`withspans_fst_nth`、`qspan_seq`、`iw_of_seq`、`took_prefix_bound`、`ir_of_seq`、`reqproj_obswf`、`iw_of_length`、`owner_le`、`group_known`。
### `theories/HSProjNone.v`

`took_prefix_stops`、`idle_no_read`、`idle_forces_none`、`igspec_tagok`、`lrespi_fails`、`idle_record_breaks_lrespi`、`idle_record_not_hcci`。
### `theories/HSProjConn.v`

`nth_error_firstn_lt`、`respspan_gtexts`、`ic_of_snd`、`recs_at_ic_of`、`conn_projection`、`conn_projection_safe`。
### `theories/HSProjEx.v`、`theories/HSProjDiff.v`

`two_reads`、`two_headknown`、`two_nopartial`、`two_safe`、`one_done`、`one_safe`；`sent_as_same`、`idle_joint`、`idle_not_hcci`、`idle_no_smuggling`。
### `theories/HSProjFix.v`

`inst_at_some`、`refused_is_asked`、`late_took_dropped`、`pre_group_beyond`、`spans_reach_unsent`、`qspan_past_out`。
### `theories/HSQview.v`

`sqn_eq`、`nosp_sqn`、`fsim_eq`、`fs_sim_eq`、`req_sim_eq`、`qv_faithful`、`fsame_refl`、`qok_refl`、`qv_qok`、`qv_full`、`sim_not_qok`、`sim_not_qt`。
### `theories/HSProjRead.v`、`theories/HSProjMeet.v`

`recs_at_ev`、`ic_ev_recs`、`ic_ev_labels`、`ic_ev_count`、`ic_ev_spec`；`byclose_not_interim`、`piece_chunks`、`ilens_firstn`、`firstn_vgroups`、`ic_meets_group`。
### `theories/HSProjJoin.v`

`chunks_one`、`chunks_unique`、`group_spans_unique`、`ig_of`、`inst_at_ig_of_lt`、`inst_at_ig_of`、`inst_at_ig_of_ge`、`groups_data`、`ev_meets_ig`。


## HTTP 协议形式化 HF-III-E（HF131–HF140）

见 [`hf-iii-e-v1.md`](hf-iii-e-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFExpect.xrun_inv`、`HFExpect.received_decided`、`HFExpect.received_written`、`HFExpect.written_begun` | 每次运行上，收到的都是写出的开头；客户端读出的第 i 条响应就是服务器决定的第 i 条，已完整写出，消费的正好是它们的文本；决定与开始写出是两个事件 | 从初始状态的运行 |
| `HFExpect.decided_group`、`HFExpect.decided_one_group` | 决定的响应是不带 `close` 的 1xx 再接至多一条最终响应，有最终响应时是 HF-III-D 的 `Wrote` 组 | 同上 |
| `HFExpect.head_in_sent`、`HFExpect.body_in_sent`、`HFExpect.decided_head` | 头部、正文先发送后接收；收到头部之前不决定响应 | 同上 |
| `HFExpect.compliant_waits`、`HFExpect.compliant_content`、`HFExpect.compliant_held` | 等待的客户端带 100-continue；带 100-continue 的请求有内容；放弃等待之前不发送正文 | `HFExpect.CompliantXRun` |
| `HFExpect.owed_answered`、`HFExpect.other_interim_alone`、`HFExpect.due_kept` | 服务器拿到不带后续字节的头部后，只有决定了 100 或最终响应才越过头部；其他 1xx 不行；之后到达的正文不解除义务 | 请求带 100-continue、HTTP/1.1、头部之后有字节 |
| `HFExpect.first_act` | 服务器越过头部的第一步是 HF-II-D 源服务器的 `HeadAct`，最终响应由应用依据已收到的字节决定 | 每一步 |
| `HFExpect.no_1xx_old`、`HFExpect.continue_first` | 不向 HTTP/1.0 发任何 1xx（包括 101）；有 Upgrade 与 100-continue 时 101 之前有 100，也先写出 | 从初始状态的运行 |
| `HFExpect.next_kept`、`HFExpect.close_req_no_next`、`HFExpect.close_rsp_no_next`、`HFExpect.switch_no_next` | 服务器保持连接时已读完请求、写完响应，请求允许持久连接，响应没有 `close`、没有 101；反之没有下一次交换 | 同上 |
| `HFExpect.closing_kept`、`HFExpect.stop_kept`、`HFExpect.stopped_never_next` | 读到带 `close` 的最终响应后不再发送，跨步骤保持；客户端提前停止后服务器永远不进入下一次交换 | 前者 SHOULD 级 |
| `HFExpect.settle_any`、`HFExpect.planned_closes` | 任何状态都能延伸到满足完成契约 `Settled` 的状态；计划关闭的服务器在契约下已关闭 | 无 |
| `HFExpectEx.expect_timeline`、`HFExpectEx.hints_then_continue`、`HFExpectEx.early_refusal`、`HFExpectEx.compliant_e` | 一次完整的 100-continue 运行中各事件依次出现；103 不解除义务而 100 解除；只凭头部的 417；合规且满足契约的运行 | 具体字节 |
### `theories/HSHcc1.v`

`one_hx`、`one_crs`、`one_cvw`、`one_wf`、`one_cons`、`one_complete`、`one_safe`、`one_viol`、`one_gap`、`one_ill`。
### `theories/HSRview.v`

`rv_faithful`、`rv_close_last`、`rv_role`、`interim_not_tunnel`、`interim_no_body`、`rv_interim_nobody`、`rv_bnd_nobody`、`rv_bnd_close`、`rv_bnd_len`、`rv_full`、`rv_meth_qv`、`sent_rfwdc`、`sent_not_rokc`。
### `theories/HSProjSeq.v`

`map_snd_ic_ev`、`ic_ev_excl`、`ic_ev_nonempty`、`ic_ev_seq`；`gend_app`、`chained_app`、`gend_ge`、`respspan_zero`、`respspan_chain`、`firstn_s_nth`、`gs_build`；`map_fst_tagged`、`spans_of_le`、`spans_of_pos`、`nonempty_in`、`in_tagged`、`ig_of_within`、`ig_of_excl`、`ig_of_nonempty`、`ig_tags`、`ig_no_none`、`chunks_positive`；`tables_of_run`、`conn_projection_ev`、`conn_projection_ev_safe`。
### `theories/HSProjOut.v`

`ir_in_out`、`ir_table_in_out`、`iw_in_written`、`iw_in_out`、`iw_table_in_out`、`req_intervals_in_out`。
### `theories/HSQrun.v`

`run_req_eq`、`run_qview_eq`、`run_qok`、`run_qok_all`、`nosp_qn`；`fsim_nosp`、`fs_sim_nosp`、`req_sim_nosp`、`nosp_qn'`、`run_req_eq_nosp`、`run_qok_nosp`。
### `theories/HSOne.v` 与 `theories/HSOneRun.v`

`map_fst_vrow`、`map_snd_vrow`、`nth_error_vrow`、`nth_error_vtx`、`map_isp_vtx`、`map_ival_vtx`、`resp_of_vtx`、`length_vhist`、`vobs_obswf`、`vobs_compatwi`、`vobs_compatri`、`hcci_qviews`、`samereqs_nosp`、`samereqs_qn`、`wof_vobs`、`views_qfull`、`normal_wf`、`normal_complete`、`normal_cons`、`normal_safe`、`normal_safe_targets`；`run_one`、`run_one_targets`。
### `theories/HSRok.v` 与 `theories/HSVtab.v`

`sentas_kind`、`sentas_bnd_nolen`、`sentas_bnd`、`sent_rv_eq`、`sent_rokc`、`sent_rokc_nolen`；`lastsp_nth`、`vtab_nth`、`vtab_nth_inv`、`vtab_in_inv`、`vtab_spans`、`vtab_fun`、`vtab_full`、`vtab_meth`、`vtab_close`。
### `theories/HSAsm.v`

`seq_nodup`、`tag_unique`、`nth_error_repeat_some`、`one_group_spans`、`one_group_in`、`gtable_spans`、`gtable_in`、`gtable_fun`、`gtable_within`、`gtable_onto`、`gtable_meth`、`gtable_full`、`f2_at`、`vtab_ext`、`one_group_ext`、`gtable_ext`、`gtable_agree`、`lastsp_app`、`lastsp_in`、`nodup_app_disjoint`、`one_group_nonempty`、`gtable_nonempty`、`gtable_close`。
### `theories/HSSafe1.v`、`theories/HSSafe2.v` 与 `theories/HSSafe3.v`

`last_resp_lastsp`、`safe_from_tables`；`nth_error_seq`、`nth_error_map_seq`、`map_seq_map`、`length_map_seq`、`in_map_seq`、`map_fst_tagged'`、`map_fst_ig_of`；`group_data`。
### `theories/HSSafe4.v`

`conn_projection_gs`、`in_inst_at`、`in_recs_at`、`recs_at_in`、`forall2_map_same`、`f2_both`、`f2_rv`、`run_hcc1_safe`、`run_normal_safe`。


## HTTP 协议形式化 HF-III-F（HF141–HF150）

见 [`hf-iii-f-v1.md`](hf-iii-f-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFProxyRun.proxy_runs` | 联合运行在两条连接上的投影都是 HF-III-E 的运行 | 从初始状态的运行 |
| `HFProxyRun.causal_kept`、`HFProxyRun.sent_all_received`、`HFProxyRun.carried_whole` | 代理只在下游头部到齐后向上游写；不转换内容时，上游发出的内容是下游收到的内容的开头；写完上游请求时已收到全部内容 | 同上 |
| `HFProxyRun.given_source`、`HFProxyRun.continue_source` | 客户端得到的每条响应是 `FwdResp` 转发的或代理自己的；100 来自上游或代理认为下一个服务器只支持 HTTP/1.0 | 同上 |
| `HFProxyRun.proxy_fwd_mix`、`HFProxyRun.proxy_fwd_all` | 上游交换结束、响应都已处理时，转发的那些是 `FwdAll` 允许的一组，其余是代理自己的；没有本地响应时即全部 | 同上 |
| `HFProxyRun.handled_kept` | 下游有了最终响应，在那之前读到的上游临时响应都已转发或合法丢弃 | 同上 |
| `HFProxyRun.proxy_due_any`、`HFProxyRun.proxy_due_kept`、`HFProxyRun.due_proxy_due` | 代理的触发条件 `ProxyDue` 只看头部是否到齐，与正文何时到达无关，并在之后保持；源服务器的 `Due` 是它的特例 | 无；运行 |
| `HFProxyRun.proxy_due_met`、`HFProxyRun.local_head_basis`、`HFProxyRun.forwarded_head` | 欠回答 100-continue 时，代理已转发头部或只凭头部给出自己的最终响应，否则已关闭下游；未转发头部时本地最终响应只依据头部 | 同上；`proxy_due_met` 另要求下游 `Settled` 与头部单独到达 |
| `HFProxyRun.upstream_basis`、`HFExpect.origin_basis`、`HFExpect.compliant_origin_basis` | 源服务器（包括合规代理运行中的上游）的每条最终响应依据它已收到的、至少含整个头部的字节满足 `x_by` | `CompliantPRun`；`x_relay = false` |
| `HFProxyRun.local_407_auth`、`HFProxyRun.local_407` | 代理自己的 407 带有适用于该代理与请求的挑战，凭据被判为缺失；较弱地，字段非空且只有代理会给 | `LocalOk` |
| `HFProxyRun.down_next`、`HFProxyRun.up_next` | 下游继续时请求允许代理保持连接、客户端不是 HTTP/1.0；上游按服务器的条件 | 从初始状态的运行 |
| `HFProxyRun.psettle_any`、`HFProxyRun.proxy_request` | 任何运行都能延伸到满足完成契约的状态；上游写完的是 `FwdReq` 的请求文本 | 从初始状态的运行；`CompliantPRun` |
| `HFProxyRun.compliant_down`、`HFProxyRun.compliant_up` | 合规联合执行投影出下游的 `CompliantXRun` 与上游（使用后）的合规执行 | `CompliantPRun` |
| `HFProxyRunEx.stream_up`、`HFProxyRunEx.independent_e`、`HFProxyRunEx.compliant_e`、`HFProxyRunEx.local_refusal_e`、`HFProxyRunEx.forward_continue_e`、`HFProxyRunEx.local_100_open`、`HFProxyRunEx.mixed_e` | 下游未收完时上游已发正文；上游关闭而下游保持；合规且满足契约的运行；欠回答时只凭头部的本地 407；转发上游的 100；本地 100 不满足代理义务；本地 100 与转发的 200 混合 | 具体字节 |
### `theories/HSSafe5.v`

`map_snd_withspans`、`gq_qn`、`gq_target`、`ok3_bnd`、`one_normal`、`one_safe_v1`、`two_normal`、`two_safe_v1`。
### `theories/HSSafe6.v`

`rv_conn_lfull`、`seq_nil`、`seq_one`、`oidle_xobswf`、`oidle_resolves`、`oidle_strip`、`oidle_hccixr`、`idle_wf_views`、`idle_complete_views`、`idle_cons_views`、`idle_safe_views`、`r408_bnd`、`t408_pos`、`idle_hcc1_safe`、`ocross_not_hccixr`、`cross_viol`、`head408_pos`、`smug_t_pos`、`hs274_hcc1_viol`、`not_views_undet`、`undet_not_complete`、`undet_not_safe`、`idle_gap_views`、`undet_not_safe_run`。
### `theories/HSQstart.v`

`head_start_one`、`head_start_sl`、`head_start_more`、`req_head_start`、`sent_start_exists`、`sent_start_det`、`took_start_exists`、`took_start_det`、`start_agree`、`gu_head_start`、`one_sent_start`、`pq_octets`、`pq_head_start`、`pq_start_interior`、`start_views`。
### `theories/HSEnd.v`

`said_endwf_shape`、`open_said_false`、`reading_got_false`、`rclose_same`、`rclose_diff`、`normal_end_agree`、`one_end_agree`、`two_end_agree`、`idle_end_agree`、`cross_end_differ`、`cross_rclose_viol`。
### `theories/HSCover.v`

`all_took_not_idled`、`all_took_not_refused`、`all_took_ir`、`all_took_ir_covers`、`all_took_ir_len`、`tagged_tag`、`ig_of_tag_range`、`gs_tag_ok`、`covered_no_open`、`covered_iw_in_out`、`covered_projection`。

### `theories/HSFull.v`

`sim_bodies`、`full_read_from_sim`、`sim_counts`、`full_read_counts`、`sentas_not_bodies`。
### `theories/HSGap.v`

`oq_octets`、`oq_target_undet`、`oq_bnd`、`opts_idle_run`、`opts_gap_run`、`opts_gap_not_safe`。
### `theories/HSDomains.v`

`layers_order`、`should_in_policy`、`opts_rfc`、`opts_base`、`cross_base`、`cross_not_should`、`opts_gap_at`、`exec_base_safe_no`、`exec_rfc_safe_no`、`exec_base_noviol_no`、`exec_base_no_safe_universal`、`oq_target_unsupported`、`oq_not_noauth`、`gq_target_ident`。
### `theories/HSEvent.v`

`jt_more`、`attrib_v_recs`、`attrib_r_recs`、`opts_strun`、`opts_ic_ev`、`opts_cpos`、`opts_gap_ev`、`cross_trace`、`cross_ic_ev`、`cross_cpos`、`cross_recs_lax`、`cross_not_r_ev`、`cross_inst_v_ev`、`cross_end_from_read`、`cross_ig_from_spans`、`cross_viol_ev`、`exec_base_noviol_no_ev`、`cross_viol_gen`、`cross_viol_faithful`、`idle_strun`、`idle_safe_ev`。
### `theories/HSLayers.v`

`cross_path`、`cross_policy`、`cross_rfc`、`cross_drifts`、`exec_rfc_noviol_no`、`opts_path`、`opts_keep`、`opts_should`、`dom_should_safe_no`、`policy_safe_no`。
### `theories/HSShould.v`

`dom_keep_jrunk`、`dom_keep_rv`、`dom_should_rv`、`cross_not_keeps`、`dom_should_noviol_normal`、`dom_should_attributes`。

## HTTP 协议形式化 HS-O44 的定义修改

见 [`hf-o44-impl-v1.md`](hf-o44-impl-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFConn.conn_fin`、`HFConn.fin_needs_end` | 一端看到对方的 FIN 时，对方写出的字节全部已到，而且对方已结束发送 | 从初始状态的运行 |
| `HFConn.fresh_no_fin` | 新连接上的第一步不是 FIN | 无 |
| `HFConn.send_ended_stays`、`HFConn.write_ended_stays` | 结束发送之后不再写出字节 | 无 |
| `HFServerRead.idle_no_400` | 没有字节，或遵守 §2.2 SHOULD 时只有一个空行，就不会得到 400 | 无 |
| `HFSeq.sequence_idled_last` | 连接级记录 `Idled` 只能是最后一条，且之后停止读取 | 无 |
| `HFServerConn.log_idled`、`HFServerConn.idle_framed` | 连接级 408 的来源是没有请求开始且等待到期；它不按 HEAD 或 CONNECT 分帧 | 从初始状态的运行 |
| `HFServerConn.idled_closes`、`HFServerConn.idled_no_tunnel` | 连接级 408 记下后服务器停止读取；写出之后只剩关闭（`WLast`、`WShut` 或 `WGone`），不切换协议 | 同上 |
| `HFServerConn.refused_begun`、`HFServerConn.refused_idle` | 记下请求级拒绝的那一步，当前输入已开始请求：零字节或被忽略的一个空行上不能记下 | 无 |
| `HFServerConn.arrive_log`、`HFSeq.refused_at_more` | 后到的字节不改变已记下的拒绝，在一部分字节上允许的拒绝在更多字节上仍允许 | 无 |
| `HFMulti.framings_no_idled`、`HFMulti.took_no_idled`、`HFMulti.head_known_no_idled` | 没有连接级 408 的日志上，`Framings` 与 HS 的 `NoRefusal`、`HeadKnown` 的新旧定义等价 | 无 |
| `HFMulti.conn_asked`、`HFMulti.conn_log_split` | 请求级记录的位置上都有客户端的请求；日志由请求级记录接至多一条连接级记录组成 | 同上 |
| `HFMultiEx.idle_crosses`、`HFMultiEx.idle_shut` | 连接级 408 与客户端在途请求交叉，`Steady` 与 `Framings` 都成立；之后服务器关闭写方向，客户端看到 FIN | 具体见证 |
### `theories/HSBoth.v`

`ProjObs`、`DomBoth`、`dom_should_not_framings`、`dom_keep_not_framings`、`dom_should_framings_no`、`dom_keep_framings_no`、`hcci_transfer`、`normal_proj_hcci`、`normal_proj_noviol`、`normal_proj_viol_views`、`dom_both_rfc`、`dom_should_both`、`dom_both_nonvacuous`、`dom_both_safe_no`、`dom_both_no_safe_universal`、`cross_not_both`。
### `theories/HSAfter.v`

`l_after`、`oafter`、`after_run`、`after_iw`、`after_ir`、`after_ic`、`seq_two`、`after_obswf`、`after_resolves`、`after_strip`、`after_hccixr`、`after_wf`、`after_complete`、`after_cons`、`after_safe`、`after_hcc1_safe`、`after_exec_base`。
### `theories/HSPrefix.v`

`OneTail`、`hcci_snoc_none`、`resolves_unique`、`tail_prefix_match`、`tail_resolved_empty`、`tail_wf`、`tail_complete`、`tail_cons`、`tail_safe`、`tail_safe_known`、`tail_noviol`、`idle_tail_iff`、`after_tail_iff`。
### `theories/HSDomRun.v`

`refusal_took`、`refusal_idled`、`ss_after`、`after_path`、`after_exec_rfc`、`after_dom_both`、`ss_idle`、`idle_path`、`idle_exec_rfc`、`idle_dom_both`、`tag_at`、`tags_srv`、`tags_srv_tagok`、`after_ig_tags`、`after_ig_tagok`、`idle_ig_tags`、`idle_ig_tagok`、`after_responses_from_sides`、`after_views_from_sides`、`after_methods_from_client`、`after_statok`、`after_finalok`、`after_agree`、`dom_both_after`、`dom_both_idle`。
### `theories/HSResolve.v`

`recs_at_snoc`、`inst_at_none`、`prefix_tables`、`prefix_nonempty`、`resolves_of_run`、`idled_is_408`、`statok_from_server`、`lastr_nth`、`last_record_final`、`final_status`、`finalok_of_run`、`final_status_needs_range`、`dom_both_framings_no`。
### `theories/HSNeeded.v`

`lrespi_fails_q`、`inst_at_above`、`tail_breaks_plain`、`tail_breaks_plainx`、`cons_needs_resolves`、`tail_viol_without_resolves`、`low_status_tail_viol`。
### `theories/HSSplit.v`

`ic_ev_snoc`、`run_split_last_record`、`run_split_pair`、`seq_app_left`、`hcci_iw_app`、`strip_hcci`。
### `theories/HSBrief.v`

`plainly_jstep`、`plainly_run`、`run_split_before_idle`、`idle_prefix_minv`、`idle_prefix_gotinv`、`plainly_no_refusal`、`after_prefix_gotinv`、`gotinv_recorded`、`idle_prefix_records`、`noidled_back`、`brief_xinv`、`idle_prefix_invs`、`Attrib`、`framings_attrib`、`brief_attrib`、`dom_both_tail_noviol`。
### `theories/HSPath.v`

`recs_p_src`、`framings_src`、`Brief`、`noidled_jstep`、`brief_jstep`、`brief_src`、`recs_p_framings`、`recs_p_brief`、`idle_prefix_recs`。
### `theories/HSPair.v`

`split_both`、`split_both_order`、`split_both_invs`、`recs_at_snoc_other`、`inst_at_same`、`inst_at_same_below`。

## HTTP 协议形式化 HF-III-G（HF151–HF160）

见 [`hf-iii-g-v1.md`](hf-iii-g-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFSwitch.server_switch`、`HFSwitch.server_switched` | 服务器切换时，切换发生在它取到的最后一个请求上，响应组满足 `SwitchOk`，方法与状态满足 `tunnel`，101 回答的请求提出过 Upgrade | 从初始状态的运行 |
| `HFSwitch.refused_not_tunnel` | 拒绝记录本身不能以隧道分帧写出 | 同上 |
| `HFSwitch.client_switch`、`HFSwitch.sw_cases`、`HFSwitch.sw_apart` | 客户端切换时，最后读到的是它自己请求的 101 或 CONNECT 的 2xx；切换请求处于等待、成功、被拒绝三者之一 | 同上；无 |
| `HFSwitch.server_over`、`HFSwitch.client_over` | 切换或关闭之后，两端的日志、响应组、已发请求、读到的响应与 HTTP 输出都不再改变 | 无 |
| `HFSwitch.refused_no_early`、`HFSwitch.pending_needs_permit`、`HFSwitch.switched_early` | 切换被拒绝后不能发送新协议字节；等待中发送需要协议许可；切换成功后可以发送 | 无 |
| `HFSwitch.jrun_grun`、`HFSwitch.grun_jrun`、`HFSwitch.grun_ends`、`HFSwitch.grun_inv` | HF-III-C 的联合执行是宽松域中的 `GRun`；没有新协议字节的 `GRun` 是 HF-III-C 的联合执行；`GRun` 在两端投影为 `KRun`、`SRun` | 无；从初始状态的运行 |
| `HFSwitch.up_split`、`HFSwitch.up_cut`、`HFSwitch.pipelined_cut`、`HFSwitch.switch_boundary` | 服务器剩下的输入是客户端后续请求的文本接新协议字节的开头；读完全部请求时就是新协议字节的开头；还有流水线请求时它的文本在前面 | 同上；日志都是请求记录 |
| `HFSwitch.down_server` | 服务器写了新协议字节时已经切换、写完 HTTP 输出，线路上是全部响应组的文本接新协议字节 | 从初始状态的运行 |
| `HFSwitch.tunnel_blind`、`HFSwitch.tunnel_closed`、`HFSwitch.tunnel_flushed`、`HFSwitch.fail_basis`、`HFSwitch.fail_covers`、`HFSwitch.tunnel_settle_any` | 隧道中介每个方向发出的是另一侧字节的开头；关闭后不再变化；检测之后关闭时每个已结束一侧的数据已转发或尝试已失败；失败只在关闭阶段、来源一侧结束后、有未转发数据时发生，覆盖关闭时的全部待处理数据；任何运行都有满足完成契约的延伸 | 从初始状态的运行；无 |
| `HFSwitchEx.early_read_as_http`、`HFSwitchEx.strict_no_early`、`HFSwitchEx.grun_not_jrun`、`HFSwitchEx.pipelined_into`、`HFSwitchEx.decided_not_written` | 契约许可时提前的新协议字节被读成 HTTP，不许可时提前发送不可达；这一运行不是 HF-III-C 的联合执行；切换时流水线的 GET 留在新协议的输入中；已决定切换而 101 未写出 | 具体字节 |
| `HFSwitchEx.connect_e`、`HFSwitchEx.connect_refused`、`HFSwitchEx.tunnel_e`、`HFSwitchEx.tunnel_fail_e`、`HFSwitchEx.no_early_close` | CONNECT 200 形成隧道，403 不形成；隧道转发后关闭；尝试失败后关闭；未转发也未失败就关闭不是合法的一步 | 具体字节 |
### `theories/HSRange.v`

`wrote_keep_no101`、`no101_before`、`says101`、`Over`、`client_101_last`、`session_range`、`final_from_range`。
### `theories/HSStatus.v`

`any_status`、`below`、`above`。
### `theories/HSFinal.v`

`no101_group`、`finalok_of_run_lt`、`dom_both_no_range`、`DomRange`、`dom_range_both`、`dom_range_status`、`finalok_of_run_range`。
### `theories/HSOnce.v`

`jrun_srun`、`noidled_before_idle`、`idle_prefix_invs_auto`、`idle_prefix_recs_auto`、`idle_prefix_invs_norefusal`、`idle_prefix_recs_norefusal`。
### `theories/HSLow.v`

`low_path_m`、`low_path`、`low_dom_both_m`、`low_dom_both`、`low_run_m`、`low_run`、`low_dom_run`、`low_obswf`、`low_resolves`、`low_wf`、`low_viol`、`low_ig_tags`、`low_responses_from_sides`、`low_views_from_sides`、`low_methods_from_client`、`low_ic`、`low42_dom_both`、`low42_dom_run`、`dom_both_viol`。
### `theories/HSRegress.v`

`range_said_two`、`range_said_one`、`after_dom_range`、`dom_range_safe`、`opts_dom_range`、`dom_range_safe_no`、`dom_range_no_safe_universal`、`low42_not_range`、`dom_range_proper`。
### `theories/HSLayout.v`

`seg`、`skipn_prefix`、`firstn_prefix`、`seg_mid`、`spans_from`、`spans_of`、`table_of`、`nth_error_combine`、`forall2_nth`、`nth_error_map_some`、`spans_from_nth`、`concat_split`、`spans_cover`、`LayoutOk`、`layout_sound`、`r408_octets`、`after_layout`、`low_layout`、`low42_layout`、`after_ig_layout`、`low_ig_layout`、`safe_witness_layout`、`viol_witness_layout`。
### `theories/HSSeam.v`

`LPre`、`lpre_refl`、`lpre_snoc`、`lpre_len`、`lpre_trans`、`lpre_step`、`run_split_before_idle_pre`、`run_split_last_record_pre`、`split_both_pre`、`recs_at_snoc_same`、`inst_at_same_lt`、`inst_at_at_i`、`inst_at_seam`、`spans_from_start`、`spans_from_start_inj`、`nth_error_combine_rev`、`layout_span_status`、`layout_statok`、`after_statok_layout`、`low42_statok`。
### `theories/HSCond.v`

`layout_funr`、`dom_range_tail_iff`、`answers_for_nil`、`ok3_framings`、`layout_tail_iff`、`after_cond`。
### `theories/HSPre.v`

`closed_not_reads`、`told_not_reads`、`r408_says_close`、`after_not_reads`、`low_not_reads`、`l_after_pre`、`after_pre_run`、`ak7_reads`、`ak7_owner`、`as7_done`、`pre_ic`、`after_framings`、`after_gtab`、`ic_ev_snoc_rec`、`recs_keep_below`、`after_keeps_below`、`resolves_of_table`、`resolves_pre_run`、`after_got1`、`after_resolves_run`、`final_close_not_reads`、`after_cond_run`。

## HTTP 协议形式化 HF-III-H1（HF-R3、HF-R4）

见 [`hf-iii-h1-v1.md`](hf-iii-h1-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFExpectConn.bodying_next` | 从 `Bodying q` 出发的一步：仍是 `Bodying q`；或记录 `Took q`，消费整个请求，之后是 `Halted` 或（`MayGoOn` 时）`Reading`；或进入 `Halted` | 无 |
| `HFExpectConn.halted_fixed`、`HFExpectConn.early_close_halts` | `Halted` 之后不再有记录；关闭的提前最终响应进入 `Halted` | 无 |
| `HFExpectConn.epath_spath`、`HFExpectConn.proxy_free` | 合规运行是连接的运行；代理的运行都满足源服务器的 Expect 义务 | 无 |
| `HFExpectConn.can_answer` | 头部已读、前面的请求都已回答、写端空闲时，发 100 是合法的一步，运行仍合规 | HTTP/1.1，100 的文本合法 |
| `HFExpectConn.answered_current`、`HFExpectConn.owes_sent_arrival`、`HFExpectConn.owes_arrival_read` | 前面的请求都成组时，已决定的响应属于当前请求；三档时机依次蕴含 | 运行从全新连接开始 |
| `HFExpectConn.ejpath_jrun`、`HFExpectConn.ejpath_epath`、`HFExpectConn.lift_epath` | 整条连接的合规运行是 `JRun`，它的服务器步骤构成 `EPath`；客户端已写出服务器收到的字节时，服务器的合规运行提升为整条连接的合规运行 | 无 |
| `HFExpectConn.settle_any`、`HFExpectConn.settled_dropped`、`HFExpectConn.settled_answered` | 任何状态都能收束；提前回答而未记录的请求只能以关闭收束；未关闭的收束状态中每个已记录请求都有最终响应 | 完成契约，不是活性 |
| `HFMulti.received_decided`、`HFMulti.final_interval`、`HFMulti.owner_interval` | 客户端读到的组都已决定；正在读的组的字节区间，在 `vgroups`、`vdone` 上 | `Steady`、`Framings` |
| `HFLife.final_written`、`HFLife.final_written_closed`、`HFLife.final_kept`、`HFLife.final_kept_closed` | 读到自定界的最终响应之前这一组已全部写出，此后两端字节流保持 | `Steady`、`Framings`；不是以关闭定界 |
| `HFExpectConnEx.continue_then_body`、`HFExpectConnEx.early_final_read`、`HFExpectConnEx.early_final_dropped`、`HFExpectConnEx.early_close` | 先发 100 再读内容；先发最终响应再读完内容并复用连接；先发最终响应再放弃读取；关闭的提前最终响应 | 具体字节 |
| `HFExpectConnEx.waiting_breaks`、`HFExpectConnEx.waiting_proxy` | 等待内容再读的源服务器运行不合规；同一运行对代理合规 | 具体字节 |
| `HFExpectConnEx.next_not_answered`、`HFExpectConnEx.two_expect` | 前一个请求未成组的 100 不算后一个请求的回答；成组之后后一个请求有自己的 100，合规 | 具体字节 |
| `HFExpectConnEx.late_continue`、`HFExpectConnEx.decided_not_written` | 内容先到再决定 100：只到第一档；100 已决定未写出就读内容：只到第二档 | 具体字节 |
| `HFExpectConnEx.direct_take_breaks`、`HFExpectConnEx.together_ok` | 头部单独到达后一步读完整个请求不合规；头部与内容一起到达时一步读完合规 | 具体字节 |
| `HFExpectConnEx.joint_two_expect`、`HFExpectConnEx.joint_early_reuse`、`HFExpectConnEx.joint_early_dropped`、`HFExpectConnEx.joint_waiting_breaks` | 客户端不等 100 的整条连接合规运行；等待内容的服务器在任何客户端下都不合规 | 具体字节 |
### `theories/HSSides.v`

`dom_range_no_safe_faithful`、`layout_split`、`layout_server`、`server_layout_sound`、`table_span_status`、`server_span_status`、`server_statok`、`server_funr`、`after_server_layout`、`low42_server_layout`、`after_statok_server`、`low42_statok_server`、`server_layout_q`、`server_q_sound`、`server_q_statok`、`seam_tables`、`recs_grow_at`、`idled_no_inst`、`after_seam_sides`、`after_client_seen`、`low42_client_seen`、`after_sources`、`low42_sources`。
### `theories/HSNoViol.v`

`finalok_pre_run`、`finalok_pre_range`、`dom_range_noviol`、`after_path_nil`、`after_dom_range_nil`、`after_vgroups`、`after_corr`、`after_no101`、`after_dom_range_noviol`、`after_finalok_pre`、`after_noviol`。
### `theories/HSConverge.v`

`said_close_last`、`said_close_last_run`、`tail_shape_from_close`、`converge_witness`、`after_tail_shape`、`no101_earlier`、`no101_of_close`、`dom_range_noviol_closed`、`after_noviol_closed`、`strun_ext`、`dom_range_noviol_step`、`after_ext`、`after_noviol_step`（另有两状态之间的运行关系 `HSConverge.STExt`）。
### `theories/HSXObs.v`

`x1_verdicts`、`x1_safe_parts`、`x1_gap_parts`、`x1_partial_not_safe`、`qrows_length`、`qrows_nth`、`qrows_in`、`qrows_keys`、`qrows_keyed`、`states_keys`、`states_nodup`、`grouped_in`、`srv_read_rows_length`、`srv_reads_of_run`、`in_combine_seq`、`in_indexed`、`src_of_in`、`src_of_none`、`src_of_written`、`map_fst_combine_seq`、`map_snd_combine_seq`、`indexed_fst`、`indexed_snd`、`somes_map_some`、`nodup_pair0`、`wk_xdir`、`wi_xdir`、`rp_xdir`、`rk_xdir`、`keys_of_map`、`xwkeys_of`、`xrkeys_of`、`hobs_of_hq`、`hobs_of_hr`、`hobs_of_keys`、`hobs_of_wf`、`cl_writes_faithful`、`nth_error_pair`、`cl_takes_faithful`、`srv_writes_faithful`、`srv_writes_conn_key`、`srv_view_meth`。
### `theories/HSXViews.v`

`hr_not_full`、`hr_unknown`、`v1_views_not_safe`、`rsp_hv_known_full`、`rsp_hv_conn_full`、`rsp_hv_known_meth`、`rsp_hv_known_final`、`rsp_hv_conn_final`、`rsp_hv_known_ok`、`rsp_hv_conn_known_ok`、`cl_takes_as_takes_of`、`srv_writes_as_writes_of`、`takes_of_shape`、`writes_of_shape`、`xobs_wf_crit`、`qrows_spans`、`after_sent`、`after_sread`、`after_xf_wf`、`after_x1_wf`、`after_x1_not_safe`、`after_xf_br`、`after_xf_bw`、`after_cmeth`、`after_xf_res408`、`after_xf_misattr`、`bnd_srv`、`hq_full`、`after_xf_hq_bw`、`after_xf_hq_br`、`after_xf_states`、`strip_after_rsp`、`strip_after_rsp_w`、`after_xf_rqs_r`、`after_xf_rqs_w`、`lookup_all_ended`、`strip_after_br`、`after_xf_noconflict`、`after_xf_consistent`、`after_xf_rsp_r`、`after_xf_rsp_w`、`after_xf_rqs`、`after_xf_rsp`、`after_xf_keys`、`after_xf_complete`、`after_xf_safe`、`after_xf_not_viol`、`after_xf_not_gap`。
### `theories/HSXHead.v`

`head_run`、`head_cl_bnd`、`head_srv_bnd`、`head_sent`、`head_hq_bw`、`head_hq_br`、`head_br`、`head_bw`、`head_cmeth`、`head_states`、`head_xf_wf`、`head_agree_but_bnd`、`head_not_hok`、`tail_of_two`、`head_no_res408`、`head_misattr`、`head_conflict`、`head_viol`、`head_not_safe`。
### `theories/HSXLife.v`

`part_q_not_complete`、`part_r_not_complete`、`part_q_gap`、`part_r_gap`、`unread_q_not_complete`、`unread_r_not_complete`、`going_not_complete`、`switch_no_bnd`、`switch_not_full`、`switch_take_not_complete`、`switch_101_no_bnd`、`cl_takes_meth_cons`、`head_meth_cons`。
### `theories/HSXNormal.v`

`src_of_nodup`、`normal_dir_rows`、`normal_dir_writes`、`normal_dir_noconflict`、`normal_dir_no_boundary`、`normal_dir_no_overlap`、`normal_dir_taken`、`normal_dir_take_of`、`normal_dir_keys`、`normal_dir_sourced`、`normal_dir_traced`、`normal_dir_full`、`all_ended_closed`、`all_ended_no_endconflict`、`normal_no_conflict`、`normal_complete`、`normal_safe`、`normal_not_viol`、`normal_not_gap`、`one_dirq_normal`、`one_dirr_normal`、`one_obs_wf`、`one_obs_keys`、`one_obs_normal`、`one_obs_safe`。
### `theories/HSXBegun.v`

`answers_nil`、`u408`、`begun_run`、`begun_refusals`、`begun_status`、`begun_dom`、`not_genafter`、`dom_run_not_genafter`。

## HTTP 协议形式化 HS-O51 的审查

见 [`hf-o51-v1.md`](hf-o51-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFLimits.basis_fixed` | 有对象的 413、414、431，方法已确定，输入不是空白 | `limit st` |
| `HFLimits.refusal_source`、`HFLimits.rfc_limit_head` | 日志第 `i` 条拒绝：产生它的步骤与输入；限制拒绝有超限判断与协议对象，按报文还能成为的请求行的方法定界；还能成为 HEAD 时按 HEAD 定界，没有正文 | `RfcRefusalPath` |
| `HFLimits.limit_run` | 一条触发 414 限制、按 HEAD 定界、满足全部条件的运行 | 具体字节 |
| `HFLimits.late_halts` | 可选策略之下，请求级 408 是最后一条记录，之后不再读取，连接到期关闭 | `CloseOn408` |
| `HFLimits.no_limits_ok`、`HFLimits.rfc_answers`、`HFLimits.refusal_quiet` | 没有限制的配置满足 `LimitsOk`；要求的定界总是基础关系允许的；不记录拒绝的步骤不受约束 | 无 |
| `HFLimits.he_unfixed`、`HFLimits.short_not_ok` | 只收到 `HE` 时方法不确定；在那里成立的限制没有对象 | 具体字节 |

## HTTP 协议形式化 HF-III-H2 第 0 部分

见 [`hf-iii-h2-v1.md`](hf-iii-h2-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFProxy.canon_length_ok`、`HFProxy.leading_zero_length` | 规范十进制长度推出 RFC 9110 §8.6 的长度条件；`05` 是合法的长度 5，但不是规范文本 | 无 |
| `HFRoles.named_forms`、`HFRoles.authority_named` | origin-form、asterisk-form、authority-form 与没有 `//` 的 absolute-form 目标都没有 authority；有 authority 的目标不满足 `HostNamed` | 具体字节 |
| `HFRoles.host_gone_invalid`、`HFRoles.proxy_host_named_unsent` | 目标没有 authority、Connection 点名 Host 时，HF 的代理转发关系清理后的请求没有 Host，不满足 `host_ok`；没有既满足 `FwdReq` 又满足 `host_ok` 的转发（HF 定义推出的不可达性，不是 RFC 规定的） | `HostNamed` |
| `HFRoles.gateway_host` | 网关以用户代理身份发出的请求恰好有一个 Host（`GwReq` 不表达它的来源） | `GwReq` |
| `HFRoles.server_proxy`、`HFRoles.proxy_gateway_req`、`HFRoles.proxy_gateway_resp` | 网关与源服务器在服务器一端取 `k_proxy = false`；代理的转发在用户代理可发的请求上也是网关的转发 | 无 |
| `HFRoles.requests_signed`、`HFRoles.responses_signed`、`HFRoles.gateway_may_not_sign` | 中间节点给每个请求加 Via；代理给每个响应加 Via；网关的响应可以不加 | 无 |
| `HFInterleave.projections`、`HFInterleave.sent_downstream` | 两侧各自满足 Expect 路径，上游排队的请求可追溯到下游发送方 | 双连接运行 |
| `HFInterleave.read_source` | 下游读到的响应有本地依据或经转发关系追溯到上游服务器响应组 | 代理运行，两侧各有 `Steady`、`Framings` |
| `HFRelayFlow.streamed`、`HFRelayFlow.request_cut`、`HFRelayFlow.response_cut` | 不转换内容时，每个已登记消息写出的可解码正文前缀都已到达 | 两侧消息起点已给定，发送边界等价性分别要求 `ReqSent` 或 `RspSent` |
| `HFRelayFlow.resolved` | 引用的读取位置均已存在时，当前状态满足基于实际读取的转发关系 | `live` 路径，各个响应均有相应读取或本地来源 |
| `HFPositions.every_request`、`HFPositions.every_response`、`HFPositions.read_position` | 每个排队请求及被转发响应都有字节起点，读取位置可回溯到相应输入缓冲区 | 带位置检查的双连接运行 |
| `HFCut.client_boundary` | 已消费的响应恰好到服务器 HTTP 输出末尾，剩余字节来自新协议 | 请求均已接收为 Took，日志不超过发送数，客户端保留无主输入，服务器已写完且两端已切换 |
| `HFMulti.group_client_at`、`HFMulti.server_step_at` | 服务器回答一步保持联合不变量时，只需被回答的位置分帧一致 | 该位置的一致性不可省去，客户端已发送对应请求 |
| `HFH2DebtHistory.strict_history`、`HFH2DebtHistory.audit_iff` | 严格的负债历史都满足宽松读法，可执行判定与关系一致 | 活动流集合固定的区间 |
| `HFH2DebtHistory.complying_data`、`HFH2DebtHistory.negative_silent` | 判为合规的连接日志中，每个 DATA 帧都在没有负债且额度足够时发出 | 起始标记与窗口一致，日志完整 |
| `HFReviewCompose.hit_verdict`、`HFReviewCompose.raised_midway` | 缓存命中的条件结果与通用裁决一致；推送额度中途增大时可分段接续 | 条件适用；两段之间解码器与承诺历史不变 |
| `HFTunnelLink.start_bridge`、`HFTunnelLink.through` | 从匹配的切换位置接入隧道，两个方向分别给出来源 | 已建立的匹配握手、协议契约与逐跳切换条件 |
### `theories/HSXFirst.v`

`first_run`、`first_out`、`first_said`、`first_cmeth`、`first_dirq_same`、`first_dirr_same`、`first_hq_bw`、`first_hr_bw`、`first_tabs`、`first_keys`、`first_keys_r`、`first_dirq_normal`、`first_dirr_normal`、`first_xf_wf`、`first_xf_normal`、`first_xf_safe`、`first_xf_not_viol`、`first_xf_not_gap`。

## HTTP 执行语义 HF-X-I（HFX01–HFX10）

见 [`hf-x-i-v1.md`](hf-x-i-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXRun.xrun_jrun`、`HFXRun.xlift`、`HFXRun.xlift_from` | 带事件的执行与 HF 的运行互相转换，提升可以接在给定前段之后 | 无 |
| `HXRead.jtr_xrun`、`HXRead.xrun_jtr` | 转换保留逐步的状态与标签 | 无 |
| `HFXRun.xstep_jstep`、`HFXEvents.xrun_authentic`、`HFXEvents.authentic_xrun` | 每个事件所指动作的条件在发生时成立，且该步就是那条 HF 规则；由这样的事件组成的序列是执行 | 无 |
| `HFXEvents.no_false_event` | 没有把读头部记成越过字节、没有零长度的越过响应、没有「未结束」的结束事件 | 无 |
| `HFXInst.gens_layout`、`HFXInst.gens_one` | 生成的响应实例就是服务器各组，文本首尾相接为已写与待写的字节，一个位置只有一个实例 | 无 |
| `HFXInst.early_kept`、`HFXInst.answer_new` | 提前响应并入响应组前后是同一实例，回答时只生成其后的响应 | 无 |
| `HFXInst.idled_alone`、`HFXInst.dropped_not_taken`、`HFXInst.closed_unsent` | 连接自己的 408 不对应已提交的请求；被放弃的请求不会再被提交；客户端关闭后没发完的请求不会发完 | 无 |
| `HXRead.steady_begun`、`HXRead.begun_steady` | `Steady` 对执行的要求就是连接自己的 408 在同编号请求开始之后生成 | 无 |
| `HXRead.read_gen` | 读取区间等于同组同次序的生成区间 | `SteadyT`、`Framings`、`reads` |
| `HXRead.cross_apart` | 有一条执行，客户端记录的读取区间不属于任何生成的响应 | 宽松档客户端 |
| `HXTail.tail_facts` | 以客户端读取连接自己的 408 结尾的执行，给出前段、两侧事实与布局事实 | `TailRun` |
| `HXTail.tail_run_noviol_dom`、`HXTail.tail_run_noviol_own` | 在满足 `TailRun` 的执行上重新建立 HS610 的条件性结论，状态表由执行算出；后者的域直接使用执行自己的服务器路径 | `TailRun`、`DomRange`、`HCCI(strip)`、`Agree` |
| `HXEx.after_run`、`HXEx.after_run_noviol` | 上一条的条件在 HS516 的执行上全部成立，状态表与手写的相同 | 实例 |
| `HXEx.early_run` | 先写 100、再读正文、再回答的执行，全程两个实例 | 实例 |

## 代理双连接执行历史 HF-X-II（HFX11–HFX20）

见 [`hf-x-ii-v1.md`](hf-x-ii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXProxy.down_proj`、`HFXProxy.up_proj`、`HFXProxy.erase`、`HFXProxy.lift` | 联合历史在每条连接上的部分是该连接的执行；去掉代理动作得到连接的交错执行，反过来都能补上历史 | 无 |
| `HFXProxy.send_cause`、`HFXProxy.give_cause`、`HFXProxy.records_kept` | 来源记录所指的事情在它之前发生，执行继续时记录不变 | 无 |
| `HFXHops.one_origin`、`HFXHops.one_client` | 取用的响应与客户端读到的响应各对应至多一个生成实例 | 无 |
| `HFXHops.cut_off`、`HFXHops.never_answered`、`HFXHops.shut_gives` | 连接结束后，没读完的响应、没得到回答的请求保持原状；停止写出后不再给出响应 | 无 |
| `HFXHops.sent_once` | 上游的一条请求最多由下游的一条请求做成 | 无 |
| `HFXPairEx.crossed`、`HFXPairEx.wire_blind`、`HFXPairEx.no_wire_test` | 有一条严格错配的执行，与正确配对的执行在所有连接上完全相同；没有只看连接的性质与 `HFXHops.Paired` 等价 | 实例 |
| `HFXLink.interleave_history`、`HFXLink.history_aligned` | `HFInterleave.run` 的每条运行都有历史；`aligned` 由历史推出 | 后者需要 `Proper` |
| `HFXOctets.put_origin`、`HFXOctets.got_origin`、`HFXOctets.over_origin` | 写出、到达、读取的字节依次追到此前的写出事件与所属消息 | 无 |
| `HFXOctets.stopped_unwritten`、`HFXOctets.origin_kept` | 写方停止后没写完的消息永远不完整；字节的来源在执行继续时不变 | 无 |
| `HFXOctetsEx.cut_short` | 以关闭定界的响应没写完就关闭，客户端读成一条完整响应 | 实例 |
| `HXRt.exec_history`、`HXRt.exec_mispaired` | RT 的每条执行都有历史，事件表逐项同序相等；RT 的错配就是历史上的错配 | 无 |
| `HXRef.joint_history`、`HXRef.ref_pairs` | 参考代理的每条执行都有覆盖全部连接的历史，响应读自只为同一条请求服务的连接 | 参考代理 |
| `HXPair.chain` | 上下游两侧各自的归属都正确，剩下的一环是代理的选择 | 两条连接各自满足 `InOrder` |

## 中止、重置与未完成通信 HF-X-III（HFX21–HFX30）

见 [`hf-x-iii-v1.md`](hf-x-iii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXEnds.over_step`、`HFXEnds.over_run` | 已终止的动作保持终止，并且不再出现 | 无 |
| `HFXEnds.shut_over`、`HFXEnds.gone_over`、`HFXEnds.client_closed_over`、`HFXEnds.end_seen_over` | 停止写出、完全关闭、客户端关闭、看到结束各自终止哪些动作 | 无 |
| `HFXEnds.never_stays`、`HFXEnds.done_stays`、`HFXEnds.open_not_never` | 已完成、永远不会、仍可能两两互斥；「永远不会」在执行继续时不变，「已完成」在命题自身保持时不变 | 合法执行；`done_stays` 需要 `Stays` |
| `HFXEnds.unread_stays`、`HFXEnds.answerless_stays`、`HFXEnds.settled` | 未读即关闭、读后未答、部分写出与到达的事实不再改变 | 相应动作已终止 |
| `HFXEndsEx.same_client` | 请求未读就关闭与读后未答就关闭，客户端一侧状态相同 | 实例 |
| `HFXFate.up_never`、`HFXFate.down_never` | 一条连接上不可能的事，在整个代理的任意继续中仍不可能 | 无 |
| `HFXFate.kept_leave`、`HFXFate.kept_drop` | 放弃的消息只在放弃之前被用过 | `Kept` |
| `HFXEndsEx.sent_after_all` | 客户端关闭之后，代理仍可转发它的请求 | 实例 |
| `HFXStatus.unconsumed_stays`、`HFXStatus.given_up_stays` | 「从未消费」与「读过请求头后放弃正文并已回答」在执行继续时不变 | 读取已终止 |
| `HFXStatus.disposed_stays`、`HFXStatus.left_unsent` | 代理对请求的取用、转发、回答、放弃四项记录保持不变；放弃过的请求不会再被转发 | 后者需要 `Kept` |
| `HFXWhole.held_whole`、`HFXWhole.complete_arrived`、`HFXWhole.left_when` | 完整接收与实际读取事件的关系；放弃分为完整接收之前与之后两种 | 下游为 HTTP/1.1 |
| `HFXWhole.forsaken_facts`、`HFXWhole.forsaken_stays`、`HFXWhole.may_send` | 完整接收后放弃并遵守，则不会再被转发；没有放弃时仍可能转发 | `Kept`；`may_send` 另有前提 |
| `HFXWholeEx.idle_left_early`、`HFXWholeEx.whole_after_left` | 未转发、未回答且已放弃，仍不说明完整接收后才放弃 | 实例 |
| `HXRtFaithful.correct_faithful`、`HXRtFaithful.wrong_label` | `RTAbort` 的丢弃记录归属正确的条件，以及归属错误的执行 | `CorrectAbort`；后者为实例 |
| `HFXWhole.three_cover`、`HFXWhole.cover_classical` | 三种事实在可判定时穷尽；无条件穷尽等价于排中律 | 前者需要可判定性 |
| `HXRtAbort.cut_history` | `RTAbort.Run` 的每条执行都有历史，事件与通知逐项同序相等 | 无 |
| `HXRtAbort.cut_relay`、`HXRtAbort.cut_fwd`、`HXRtAbort.cut_fail`、`HXRtAbort.cut_generated` | 中止之后，回答、转发与上游生成的来源仍与记录一致 | 无 |
| `HXRtAbort.not_kept`、`HXRtAbortEx.used_after_drop` | `RTAbort` 允许使用已丢弃的响应，这样的执行有不满足 `Kept` 的历史 | 后者为实例 |
| `HXRtAbortEx.twelve_histories`、`HXRtAbortEx.untaken_unread`、`HXRtAbortEx.half_cut`、`HXRtAbortEx.early_cut` | RT 十二条中止执行结束时上游连接的状态与终止事实 | 实例 |

## HTTP/2 通信执行与流生命周期 HF-X-IV（HFX31–HFX40）

见 [`hf-x-iv-v1.md`](hf-x-iv-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXH2Wire.records`、`HFXH2Wire.read_cause`、`HFXH2Wire.read_extracts` | 读到的帧依次就是对端所说的帧，此前已生成、写出并到达；HF 的解析器在到达的字节上切出同一帧 | 无 |
| `HFXH2Wire.wire_units` | 帧级执行去掉帧与字节是流级执行 | 无 |
| `HFXH2Wire.frame_there`、`HFXH2Wire.frames_apart` | 帧在连接上的字节区间；一个字节至多属于一个帧 | 无 |
| `HFXH2Wire.cut_unread` | 发现连接结束时没有到齐的帧，此后不会在那里被读到 | 无 |
| `HFXH2Unit.opened_once` | 一条流至多打开一次 | 无 |
| `HFXH2Msg.block_source`、`HFXH2Msg.body_source` | 字段来自哪些帧的头块、按哪张压缩表解码；正文来自哪些字节区间 | 无 |
| `HFXH2Msg.kept_said`、`HFXH2Msg.delivered_said` | 保留的内容是对端所说的开头；完整读到的消息就是对端生成的同一条 | 无；执行要求读方与说方对同一帧理解相同 |
| `HFXH2Ends.over_step`、`HFXH2Ends.over_never` | 已终止的动作保持终止，并且不再出现 | 无 |
| `HFXH2Ends.fin_over`、`HFXH2Ends.reset_over`、`HFXH2Ends.bye_over`、`HFXH2Ends.stop_over` | END_STREAM、RST_STREAM、GOAWAY、停止写出各自终止哪些动作 | 无 |
| `HFXH2Ends.streams_apart`、`HFXH2Ends.goes_on` | 一条流的事不改变其他已打开的流；GOAWAY 不改变已打开的流 | 前者需要该流已打开 |
| `HFXH2Ends.never_got`、`HFXH2Ends.reset_never_got` | 没有读完就关闭或重置的流，这一端永远读不完它的消息 | 无 |
| `HFXH2Ex.interleaved`、`HFXH2Ex.table_shared` | 两条请求的帧交错；字节相同的帧含义不同 | 实例 |
| `HFXH2Ex.answered_early`、`HFXH2Ex.last_words`、`HFXH2Ex.cut_short` | 请求结束前的完整响应；GOAWAY 之后仍读完在途请求；帧中途断开 | 实例 |
| `HFXH2Front.h2_origin`、`HFXH2Front.right_delivered` | HTTP/2 客户端读到的响应能追到代理的决定与来源；代理选择正确时，它是上游为同一条流的请求读到的 | 后者需要 `Right2` |
| `HFXH2PairEx.either_run`、`HFXH2PairEx.same_frames`、`HFXH2PairEx.stream_wrong` | 有一条错配的执行，与正确配对的执行在所有连接上完全相同 | 实例 |
| `HXRefH2.closed_wire`、`HXRefH2.closed_execution` | REF 双端封闭系统的每条运行都有帧级历史，每条流的消息内容与两端程序的记录一致，两个方向的字节数相等 | REF 的两个程序；字节部分只是计数 |
| `HXRtUnits.cut_units`、`HXRtUnits.cut_never` | `RTAbort` 的 HTTP/2 一侧是流级执行；已关闭而没有读完的流永远读不完 | 无 |
| `HXRtSettled.desk_history`、`HXRtSettled.desk_unsent` | `RTSettled` 的每条执行都有遵守放弃、归属忠实的历史；放弃的请求不会转发 | 后者的继续需要 `Kept` |

## 可执行参考实现 REF

见 [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RefHFConforms.ref_conforms` | 五种执行各自满足 `ProvedConformance`，即 HF 适用义务中已证的部分 | 没有放弃连接，连接通向目标源站，HTTP/3 证书已验证，请求目标属于同一源站，HTTP/2 目标已知支持明文 HTTP/2 |
| `RefFinal.reference_conforms`、`RefFinal.assembly_conforms` | 一条陈述覆盖三种协议和全部角色：单个程序面对任意对端，带动态表的 HTTP/3 程序，以及几个程序相连的四种组合，后者都不放弃连接 | 各角色的环境条件 `EnvOK`；只含安全性质 |
| `RefFinal.flows_kept`、`RefFinal.tables_meet` | HTTP/3 双端相连时，每条流上读到的是对方写出的开头；带动态表时，两个方向的编码器与解码器在任意时刻都处在同一个联合状态，使用读方声明的容量 | 两个 REF 程序相连，任意调度、切分和中断 |
| `RefHFConforms.ref_aborts` | 放弃连接的那一步有依据，写在对端发来的内容上。HTTP/2 的依据分为三类，不都是对端违规。HTTP/3 的依据归为对端违规、本地限制或传输 | HTTP/2 或 HTTP/3 执行放弃了连接 |
| `RefH2Safe.never_stuck` | HTTP/2 程序没有内部失败，自己写出的每一帧都通过 HF 的审计 | 任意输入 |
| `RefHFConforms.http2_conforms` | HTTP/2 客户端和源站的每次执行在每个时刻都满足 `ProvedConformance`，包括已被放弃的执行 | 客户端的连接通向目标源站，该源站已知支持明文 HTTP/2，对端任意 |
| `RefH2Abort.blame_shown`、`RefH2Abort.no_false_blame` | 归咎于对端时有不依赖审计的 HF 证据，其余情形 GOAWAY 只报 INTERNAL_ERROR | 任意一次放弃 |
| `RefH2Conform.server_prompt`、`RefH2Ex.connect_beside_get` | 源站等待输入时，每条完整的请求和每个已收到头部的 CONNECT 都已开始回答；CONNECT 得到 403 而同一连接上的 GET 照常完成的一次执行 | 任意输入；后者是具体执行 |
| `RefH2Abort.runs_end`、`RefH2Abort.farewell_truthful` | HTTP/2 放弃连接时最后写出的是带错误码的 GOAWAY，它所报的流号之上没有处理过任何流 | 任意输入，对端完全不说 HTTP/2 时不发 GOAWAY |
| `RefH2Conform.mux_reports`、`RefH2Conform.mux_closes` | 客户端停止前恰好报告一次，每条请求为完整的响应、复位、未处理或不明之一，各自符合实际发生的事 | 任意输入，包括连接失败 |
| `RefH2Ex.two_streams_served` | HTTP/2 客户端与源站之间一次具体的完整执行 | 无 |
| `RefHFConforms.http2_closed`、`RefH2Closed.closed_holds` | HTTP/2 客户端与源站两个程序直接相连，双端各自合规，都不放弃连接，听到的帧是对方说出的帧的开头，每条请求和响应的来源由流号、流内序号和连接位置确定，客户端对每条请求的结论准确 | 任意调度、切分和中断，客户端部分需连接通向目标 |
| `RefH2Closed.closed_ends`、`RefH2Closed.closed_done` | 任何执行都会结束，结束时客户端报告了每条请求的正确响应 | 连接不中断，任意调度和切分 |
| `RefH2Support.support` | GET 与带任意内容的 POST 在同一连接上都得到源站的回答 | 请求通过 `RefH2Support.served_jobs` |
| `RefH2Flows.client_prompt`、`RefH2Flows.server_goes_on` | 程序等待输入时，没有发完的内容只在等窗口、有流量控制的欠账，或该流被 GOAWAY 排除 | 任意输入 |
| `RefH2Flows.content_is_no_origin` | 两个内容相同的响应各有来源；对调之后内容看不出区别，来源的结论不成立 | 具体执行 |
| `RefHFConforms.ref_lives` | 不会放弃连接 | 输入满足 `SupportedInput`，HTTP/2 要求对端是本仓库的另一个程序，HTTP/3 按对端的字节判定 |
| `RefHFConforms.http3_conforms` | HTTP/3 客户端和源站的每次执行在每个时刻都满足 `ProvedConformance`，包括已被放弃的执行，放弃时有依据和归责 | 证书已验证，客户端的连接通向目标源站，对端与传输事件任意 |
| `RefH3Verdict.given_up`、`RefH3Safe.never_stuck` | HTTP/3 放弃连接的事件、依据和类别，此后不再有动作；没有内部失败 | 任意输入 |
| `RefH3Verdict.served_origin` | HTTP/3 源站的每个响应都关联到同一次通信的请求实例、正文、写出的字节、授权决定和目标，同意提供的请求都指向本机源站 | 任意输入 |
| `RefHFConforms.http3_progress` | 源站收齐的每条请求都已得到服务定义的回答；客户端收齐全部响应时已完成并报告每个任务的响应 | 对端的消息通过 `RefH3Support.script_ok`，字节切分与交错任意 |
| `RefHFConforms.http3_closed`、`RefH3Closed.closed3_holds` | HTTP/3 客户端与源站两个程序相连，双端各自合规，都不放弃连接，也不复位任何流；每条流上读到的是对方写出的开头，每个请求和响应对应确定的任务与字段段实例，客户端对每条请求的结论准确 | 任意切分、跨流交错和中断，传输符合 `RefH3Pair.brings`，证书已验证，客户端部分需连接通向目标 |
| `RefH3Closed.closed3_bounded`、`RefH3Closed.closed3_done`、`RefH3Closed.fair_finishes` | 任何执行的步数有上限；结束时客户端报告了每条请求的正确响应 | 上限无条件；完成要求连接不中断，并且还有事件可以发生时传输不永远停住 |
| `RefHFConforms.http3_wide`、`RefH3Life.wide3_holds` | 同一封闭系统，另外允许用户取消请求、源站拒绝请求和停止接受请求：双端仍各自合规，不放弃连接；每条请求的结局有对应的原因；被拒绝或 GOAWAY 排除的请求没有得到任何回答的内容；没有人放弃的请求得到正确响应 | 证书已验证，客户端部分需连接通向目标，传输符合 `RefH3Wide.carries`；完成另要求连接不中断且传输不永远停住 |
| `RefHFConforms.http3_dynamic`、`RefH3Finish.deep3_holds` | 两个程序都使用 QPACK 动态表时，每次执行对应一次 `http3_wide` 的执行；双向的编码器、编码器流和解码器落入 HF 的历史；传输不能无限进行，停下时执行已经完成，引用表项的字段段先到时会等待，但传输模型中没有死锁 | 双方的表容量和阻塞流上限任意（小于 16384），连接不中断时才保证完成 |
| `RefHFConforms.http3_dynamic_fair`、`RefH3Fair.deep3_finishes` | 带动态表的两个程序在公平调度下必然完成，每条请求都有结局，没有人放弃的请求得到正确响应 | 用户和操作员可以不断提出要求；连接不中断，传输在还有内容可送时不永远停住 |
| `RefHFConforms.http3_dynamic_conforms`、`RefH3Any.dynamic3_holds` | 带动态表的客户端或源站的每次外部执行，在每个时刻都满足 `Dynamic3`，并对应内部控制器的一次执行，`ProvedConformance` 对后者成立：控制器听到的是从对端八位组中读出的内容，写出的是控制器的消息，放弃连接都不是内部失败 | 对端与传输事件任意；`ProvedConformance` 要求证书已验证，客户端的连接通向目标源站 |
| `RefH3Any.dynamic3_given_up` | 放弃连接发生在一个事件上，依据写在对端到此为止的八位组上，此后不再有动作 | 流结束后没有八位组到达，单个字段段和正文块短于 2^62 个八位组 |
| `RefH3Any.sections_read` | 对端把写出的字段段解码为原来的字段行，或者等待尚在途中的插入 | 动态编码的字段段要求：对端的表由本端编码器流的一段前缀重放得到，本端已知的插入数不超过对端实际应用的，字段段尚未确认并且在编码器的表中可以展开。不是任意两个合规端点解释一致的一般结论 |
| `RefH3DeepEx.overtaken` | 两个响应引用同一个动态表条目，都先于插入指令到达，等待后都得到 200 | 具体执行 |
| `RefH3Dynamic.retell_back` | 动态表层转交给控制器的 DATA 帧和重新编码的 HEADERS 帧都能读回，后续八位组不变，长度不限于本程序会写的范围 | 长度小于 2^62 |
| `RefH3Acts.connects_lawful`、`RefH3Acts.connects_refused`、`RefH3Message.tunnel_full` | HTTP/3 源站只回答 RFC 9114 §4.4 允许的 CONNECT；收完的其他 CONNECT 必定以 H3_MESSAGE_ERROR 复位该流；合法的请求头不会被误拒 | 任意输入 |
| `RefH3Conform.sound_facts` | 会话的建立、QPACK 历史、双向审计、响应的归属、GOAWAY 和连接管理针对同一个状态 | 任意输入 |
| `RefH3Origin.crossed`、`RefH3Origin.content_is_no_origin` | 一端读到的事件是另一端写出的事件的开头，每个消息头的流号、序号和八位组区间相同；内容相同不说明来源相同 | 传输按序不变地传送该流 |
| `RefH3Ex.all_served`、`RefH3Ex.table_awaited` | 两个 HTTP/3 程序之间一次完整的执行；引用动态表的请求等待表项后得到回答 | 具体执行 |
| `RefHFConforms.aborted_order` | 放弃连接之后不再有动作，此前发出的内容有序合规 | 执行放弃了连接 |
| `RefHFConforms.http1_conforms` | HTTP/1.1 源站、客户端和代理的每次执行满足 `ProvedConformance`，不会放弃连接 | 客户端的连接通向目标源站，其余无条件 |
| `RefOriginConform.origin_holds` | 源站的一次执行同时对应一个接收会话和一条服务器状态序列，拒绝路径、期待、生命期和处理次序都是后者的结论 | 任意输入 |
| `RefRelayConform.relay_holds` | 代理的一次执行对应一个两侧连接的状态，含下游会话与状态序列、每条上游连接及其生命期 | 任意输入 |
| `RefRelayConform.joint_holds` | 代理与客户端、多个上游服务器的联合执行，对每条上游连接都是一次 `HFInterleave.run` | 对端是 HF 机器的任意执行 |
| `RefClosed.closed_joint`、`RefHFConforms.closed_conforms` | 客户端、代理和各上游源站三个 REF 程序共同运行，每次执行都是 HF 机器的一次联合执行，三个角色各自合规 | 任意调度、切分和中断，客户端部分需连接通向目标 |
| `RefClosed.closed_answers` | 用户收到的每个响应是代理自己的回答，或者由源站为同一条请求写出，结论保留组编号、组内序号和两处实际写出的证据 | 任意调度、切分和中断 |
| `RefRefusals.brief_responses` | 持久连接上客户端读到的每个响应是服务器为同号请求写出的，不要求拒绝所记录的方法与 HEAD 一致 | HF 服务器机器的任意执行，其拒绝的 Content-Length 为 0 且不写空闲 408 |
| `RefEntries.trailers_dropped`、`RefClosed.closed_trailers` | 代理转发的响应满足 `relay_response` | 当且仅当输出的字段行没有违规重复；封闭系统内无条件 |
| `RefRelayConform.all_decided`、`RefOriginConform.origin_holds` | 整个执行历史中，代理转发的每条请求和每个响应都有目标、字段段、尾部和 206 的结论，源站的每个最终响应都有交换或拒绝的结论 | 任意输入 |
| `RefIncomplete.user_cut`、`RefIncomplete.relay_cut`、`RefIncomplete.desk_cut`、`RefIncomplete.relay_down_course` | 中断的消息记为不完整，不交付、不转发、不处理，并关闭连接 | 头部已收齐，请求不是 CONNECT |
| `RefWalk.walk_completed`、`RefWalk.walk_unfinished` | 每条已开始的请求都有最终响应时，实际事件序列满足 `HFPipe.MayProcess`。否则只有最后一条没有结束，此前的请求构成完整的处理次序 | 源站与代理下游的任意状态序列 |
| `RefClosing.close_decided`、`RefClosing.leaves_only` | 带 `close` 的请求得到响应后，源站不再读取，只写完响应便停止，CONNECT 不进入隧道 | 任意方法，已缓冲的后续内容任意 |
| `RefUserSend.client_exchange` | 客户端与任意服务器之间的等待、提前响应与分段发送 | 单条请求 |
| `RefRelay.relay_runs`、`RefRelay.relayed_origin` | 代理两侧是 HF 的连接执行，每个响应来自对应的上游响应，或者是代理自己的回答 | 任意输入 |
| `RefRelay.proxy_history` | 从执行的实际收发内容得到每条请求、上游连接和响应来源的历史 | 任意输入 |
| `RefH2Conform.mux_conforms`、`RefH3Conform.all_audited` | 帧、流状态、压缩、流量控制和消息检查 | 任意输入 |

## HTTP/2 独立解释与压缩状态一致性 HF-X-V（HFX41–HFX50）

见 [`hf-x-v-v1.md`](hf-x-v-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXH2Free.consistent` | 读方理解的各帧就是说方所说的前若干帧 | `SenderConforms`、`ReceiverConforms`，各自只谈一端 |
| `HFXH2Free.read_octets`、`HFXH2Free.same_cuts` | 读到的字节是写出字节的开头；两端切出的帧相同 | 后者需要两端合规 |
| `HFXH2Same.same_block`、`HFXH2Same.same_frames`、`HFXH2Same.same_prefix` | 两个独立解码器读同样的头块或帧，含义与之后的表相同 | 两者都接受；限制与容量可以不同 |
| `HFXH2Tables.same_sizes` | 两端解码器完全相同，包括允许的容量与尚欠的更新 | 两端合规，并按 `Sized` 采用容量 |
| `HFXH2Tables.next_frame` | 说方的下一帧，读方能解码，或只因自己的整数与字符串限制而拒绝 | 同上 |
| `HFXH2Accept.can_read` | 流级执行中，说方所说的下一项读方总能接受 | 说方的 GOAWAY 编号不上升 |
| `HFXH2Into.no_stream_error` | 读方能解出的下一帧，它的流状态总能接受 | 两端各自 `Behaves`，GOAWAY 编号不上升 |
| `HFXH2Into.into_wire`、`HFXH2Into.into_run` | 两端各自合规的执行，去掉拒绝后逐事件就是 `HFXH2Wire.WRun` | 两端各自 `Behaves` |
| `HFXH2Into.from_wire` | `HFXH2Wire.WRun` 的执行都是两端各自合规的执行 | 确认的容量在 32 位之内 |
| `HFXH2Refuse.conforms_own`、`HFXH2Refuse.behaves_own` | 一端是否合规只由它自己的事件决定 | 无 |
| `HFXH2Refuse.into_prefix`、`HFXH2Refuse.refused_quiet` | 拒绝前后两段分别对应；拒绝之后不再读取 | 前者需要两端各自 `Behaves` |
| `HFXH2Refuse.one_reason` | 同一时刻至多一种拒绝原因属实 | 无 |
| `HFXH2Refuse.refused_for_limits` | 属实的拒绝只可能来自读方自己的限制 | 两端 `Punctual`，GOAWAY 编号不上升 |
| `HFXH2FreeEx.skipped` | 读方漏解一个被丢弃的头块，后面的请求被读成另一条，没有错误 | 实例，读方不合规 |
| `HFXH2FreeEx.too_early`、`HFXH2FreeEx.too_late`、`HFXH2FreeEx.own_limits` | 容量提前或推迟采用、自身限制都只造成拒绝 | 实例 |
| `HFXH2FreeEx.last_goes_up` | GOAWAY 编号上升时，第二个 GOAWAY 不能被读取 | 实例 |
| `HFXHeadAt.headed_span`、`HFXHeadAt.given_up_span` | HTTP/1.1 服务器读过请求头而后放弃的请求，请求头占输入中的一段原始字节，起点是服务器停下的位置 | 后者需要 `HFXStatus.GivenUp` |

## 参考实现与 HCC-X 的对应 RS（RS01–RS10）

见 [`rs-v1.md`](rs-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RSExact.request_exact`、`RSExact.response_exact` | 严格 profile 接受的八位组，任何 profile 读出的消息都与它相同；不涉及剩余字节、连接状态与后续执行 | 无 |
| `RSTwo.closed_two` | HTTP/1.1 封闭系统的每条执行，存在与其历史对应的代理与源站状态，使两跳观察良构且没有任何一类 `TConflict` | 用户的连接从头开始 |
| `RSRelay.closed_agrees` | 每条 HTTP/1.1 连接无冲突，裁决等价于每个请求都走完 | 同上 |
| `RSConv.asked_on`、`RSConv.answered_on` | 参考代理的转发满足冻结的 `XTwo.fwd1` | 请求已读入并转发 |
| `RSTwo.replaced_so` | 登记为已替换的上游响应，确由代理的规则拒绝、由代理自己的最终响应顶替，且没有被转发 | 代理账目为 `Linked` |
| `RSVerdict.closed_safe` | HTTP/1.1 两跳观察为 `TSafe` | 每个请求得到 2xx，目标有身份且为 origin-form，代理没有多开连接 |
| `RSVerdict.stands_open` | 任一跳有交换没有走完即为 `TGap` | 同 `closed_two` |
| `RSH2.h2_agrees`、`RSH2.h2_verdict`、`RSH2.h2_fulfils` | HTTP/2 封闭系统无冲突，裁决的等价条件，完成即 `SafeHF` | 完成的结论需要目标有身份 |
| `RSH3.h3_agrees`、`RSH3.h3_verdict`、`RSH3.h3_fulfils` | HTTP/3 封闭系统，同上 | 同上 |
| `RSEx.refused_viol`、`RSEx.cut_head_apart` | 被拒绝并已答复的消息在 `XOneH13.h1obs` 下为 Viol；同一条可达执行在本投影下为 Gap | 无 |
| `RSEx.refused_read`、`RSEx.idle_unread` | 被拒绝的消息登记为读到过、内容未知的请求；没有请求来源的 408 不登记为请求 | 后者是 HF 的执行，不属于 REF |
| `RSWhole.closed_exact` | HTTP/1.1 两跳为 `TSafe` 当且仅当每个请求在每一跳上走完，否则为 `TGap`；存在性结论 | 用户的连接从头开始 |
| `RSStatus.told_safe` | 每个请求收到的最终状态码不在 `RSStatus.untold` 的 12 个之内，则为 `TSafe` | 同上，且目标有身份、为 origin-form |
| `RSFate.closed_kept`、`RSFate.joint_kept` | 用完的上游连接恰有三种结局：转发、由 502 顶替、没有最终响应而答 502 | 后者允许对端为任意 HF 机器 |
| `RSStatus.answered_how` | 服务器的最终响应对应完整读取、已拒绝或只凭请求头作答的请求 | 服务器不会空闲超时 |
| `RSStatus.answers_asked`、`RSStatus.own_answers` | 每条响应都有读到过的请求；代理自产响应属于代理读到的请求，不会与转发的混淆 | 封闭系统 |
| `RSStatusEx.near_same` | 两条可达执行，用户与代理的状态和事件全同，同为 502；前者的每组对应历史为 `TGap`，后者的每组为 `TSafe` | 对应历史满足 `stands` 与 `Kept` |
| `RSStatusEx.no_near_verdict` | 没有只依赖用户与代理所知的函数，能对每条可达执行说对裁决 | 无 |
| `RSTwoWays.two_ways` | 同一条可达执行，两组满足 `stands` 与 `Kept` 的历史，一组 `TSafe`，一组 `TGap` | 无 |
| `RSFaithful.faithful_exists` | 每条 HTTP/1.1 可达执行有忠实历史 | 用户的连接从头开始 |
| `RSFaithful.faithful_exact`、`RSFaithful.verdict_stable` | 忠实历史为 `TSafe` 当且仅当执行满足 `Settled`，否则为 `TGap`；两组忠实历史裁决相同 | 历史忠实 |
| `RSFaithful.always_decided` | 每条可达执行，要么所有忠实历史都为 `TSafe`，要么都为 `TGap` | 用户的连接从头开始 |
| `RSUnique.same_requests`、`RSUnique.same_responses`、`RSUnique.same_sources` | 两组忠实历史中，代理读完的请求、对它们的响应及每条响应的来源相同 | 同一执行 |
| `RSFacts.took_whole`、`RSFacts.same_octets` | 源站已读完请求时，它读到的是代理发送的全部八位组；代理读到的是源站要写的全部八位组 | HTTP/1.1 封闭系统；后者要求代理已读到响应 |
| `RSCommit.follows_iff` | SD-TR 的事务机能走完一个提交序列，当且仅当其中给出答复的源站都已读完请求 | 序列合乎因果、提交属于该执行；SD-TR-I，`e468f383` |
| `RSCommit.relay_needs_take` | 通过事务机的序列若转发过响应，就含有一次源站读取 | 无 |
| `RSApart.patient_verdict` | SD-TR 的观察裁决为 Safe 当且仅当双方已了结，否则为等待中的 Gap | 限定域：源站不提前答复，域内每条执行都满足 `OK`；观察为用户与代理的记录 |
| `RSApart.unseen_runs` | 源站自己的动作不改变用户与代理的状态时，前后两条执行可取同一个代理历史，`near_run` 相同 | 封闭系统可达 |
| `RSCommit.stops_aside` | 删去所有停止提交，事务机的结果与 `OK` 都不变 | 无 |
| `RSApart.hcc_exactly` | HCC-X 判 Safe 当且仅当双方已了结，并且每个请求在代理与每个源站处都读完、目标可识别 | 历史忠实 |
| `RSApart.hcc_safe_sound` | HCC-X 判 Safe 的执行，SD-TR 判 Safe | 历史忠实 |
| `RSApart.hasty_reached` | 两条可达执行：HCC-X 为 `TGap`，SD-TR 为 `¬OK`，响应交给了正确的请求 | 每组忠实历史与每个不遗漏的序列 |
| `RSApart.told_compared`、`RSApart.lost_compared` | HCC-X 分别给出 Safe 与 Gap 之处，SD-TR 都为 Safe | 无 |
| `RSBlind.blind_pair`、`RSBlind.near_no_judge` | 两条可达且已了结的执行，用户与代理的记录相同，SD-TR-I 的 `OK` 不同；没有只看这份记录的正确判定 | 源站可以提前答复 |
| `RSBlind.heard_tells` | 代理读到答复时，答复的内容说明源站是否读完了请求 | REF 源站的措辞，不是 HTTP 的要求 |
| `RSBlind.bits_enough` | 对没有读到答复的每条上游连接补一位源站事实，近端记录就足以判定 `OK` 与是否了结 | HTTP/1.1 封闭系统 |
| `RSEarly.all_octets` | 代理读到的是源站要写的全部八位组，源站没有读完请求时也成立 | 代理已读到响应 |
| `RSEarly.early_follows`、`RSEarly.early_exists` | 提前答复候选接受每条可达执行的每个历史，不遗漏的历史存在 | 历史合乎因果；候选为 `TREarly`，尚未冻结 |
| `RSEarly.early_verdict` | 在提前答复候选下，近端裁决为 Safe 当且仅当双方已了结，否则为等待中的 Gap | 观察为用户与代理的记录 |
| `RSBit.one_bit_enough`、`RSBit.one_bit_least` | 近端记录加全局一位足以判定 `OK` 与是否了结；取值恒定的补充都不够 | 源站可以提前答复 |
| `RSBit.one_unheard` | 代理没有读到响应的上游连接至多一条 | 代理历史满足 `Kept` |
| `RSBit.yes_as_good` | 任何在域内恒真的判定，裁决都与提前答复候选相同 | 域内执行全部正确 |
| `RSRight.rightful_all` | 用户收到的每条最终响应，要么由同一请求的上游响应转发而来，要么是代理自己的答复 | 无；定义不使用候选 |
| `RSRight.source_seen`、`RSRight.made_fixed` | 最终响应能区分转发与代理自己的答复，不区分自产与替换；代理自己的答复是固定的 11 条 | 无 |
| `RSRight.answered_within` | 源站作答前任意时刻读到的八位组，都是该连接上那个请求的前缀 | 每条连接一个请求 |
| `RSRight.placed_unsent` | 可达执行中 `Place` 已登记，代理却没有写出任何八位组：它是提前登记 | 无 |
| `RSRegress.regression`、`RSRegress.early_passes` | 沿规定的步骤保持成立的裁决接受 REF 的全部历史；提前答复候选通过接受与拒绝两项检验 | 每条连接一个请求；拒绝一项只覆盖一种错配，通过两项不等于候选充分 |
| `RSJudge.ground_all`、`RSJudge.shows_judge` | 每条可达执行的每个历史都有登记属实的状态，满足 `Judge`、`Right`、`BoundaryOK` | HTTP/1.1 封闭系统；作答时的读取数量与写出数量任取 |
| `RSJudge.one_begun` | 每条上游连接上，源站至多有一个已读完、已拒绝或已开始的请求 | 每条连接一个请求 |
| `RSJudge.on_stream` | 用户收到最终响应的流上，转发的内容只带本请求的标记，代理自己的答复不带标记 | 用户收到了最终响应 |
| `RSJudge.judge_again`、`RSJudge.unread_again`、`RSJudge.told_whole_again` | 提前答复、残缺请求、502，以及已选定而没有写出的 417，用 `Judge` 重新检查 | 具体可达执行 |

## 往返执行 RT

见 [`rt-i.md`](rt-i.md)、[`rt-ii.md`](rt-ii.md)、[`rt-iii-a.md`](rt-iii-a.md)、[`rt-iii-b.md`](rt-iii-b.md) 与 [`rt-iii-c.md`](rt-iii-c.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RTSys.exec_facts` | 事件都符合状态中的数据，每次转发、读取、写出和回答恰好有一个事件 | 任意执行 |
| `RTGen.source_found` | 代理读到的每条响应都有来源，即源站为同号请求写出的实例 | 任意执行 |
| `RTGen.assoc_mispaired`、`RTGen.mispaired_assoc` | 关联冲突来自错误配对；错误配对成为关联冲突 | 任意执行；后者要求响应已写给客户端 |
| `RTGen.paired_no_assoc` | 没有代理关联类冲突 | 代理把每条流自己请求的响应交还给它 |
| `RTEx.right_way_safe`、`RTEx.crossed_viol` | 正确配对判 Safe；响应互换判 Viol，而两跳各自 Safe | 具体执行 |
| `RTEx.same_octets` | 字节、连接状态和逐跳观测都相同的两次执行，裁决相反 | 具体执行 |
| `RTRightEx.no_judge_of_hops` | 只看两条连接双方状态和两跳观测的判定函数，分不出 Safe 与 Viol | 具体执行 |
| `RTRight.right_consistent` | 观测良构，没有任何一类冲突 | 任意执行的任意时刻，代理正确 |
| `RTRight.right_safe` | 观测判 Safe | 代理正确，执行结束，没有以两个斜线开头的 OPTIONS 目标 |
| `RTRight.partial_gap` | HTTP/2 连接上有未完成的消息时判 Gap | 任意执行，代理正确 |
| `RTRight.nothing_waits` | HTTP/1.1 连接上决定发送的消息都已发出、收到并读取 | 没有上游请求在等响应 |
| `RTRightEx.paired_not_right` | 响应配对正确不等于代理正确 | 具体执行 |
| `RTAbortObs.abort_consistent` | 观测良构，没有任何一类冲突 | 任意执行的任意时刻，流可被重置，上游可关闭，代理正确 |
| `RTAbortObs.unsent_disposed` | 登记为放弃的上游响应满足 HCC-X 对处置的要求 | 同上 |
| `RTAbortObs.cut_message_gap`、`RTAbortObs.unserved_gap`、`RTAbortObs.untaken_gap` | 判 Gap | 同上，且当前状态分别有未完成的消息、读到而没有转发也没有答完的请求、已写出而未被读取的请求 |
| `RTAbortEx.gateway_cannot_say` | 代理对请求记任何状态，都不能同时适用于源站读过与没有读过请求的两次关闭 | 具体执行 |
| `RTStages.stages`、`RTStages.stopped_stays` | 写出、到达、读取依次是前一阶段的开头；停止的消息不再增加 | 任意执行的任意时刻 |
| `RTStages.cut_exactly` | 消息不会再写，当且仅当写方见到流重置 | 任意执行，消息已开始、未结束 |
| `RTSettled.drop_in_time`、`RTSettled.used_once`、`RTSettled.one_fate` | 丢弃时流已重置；每条上游响应至多使用或丢弃一次，至多有一个处置 | 按 `RTSettled.desk` 的条件运行；后两条要求代理正确 |
| `RTCut.cut_gap_stays`、`RTSettled.left_gap`、`RTCut.unserved_gap_stays`、`RTCut.untaken_gap_stays` | 此后一直判 Gap | 分别有流重置、放弃动作或连接结束的事实，此后代理仍正确 |
| `RTCut.request_needs_fate`、`RTCut.untaken_needs_abort` | 观察不完整；完整就必须把写方记为 `Aborted` | 任意 HCC-X 观察，分别有没有去向的请求、写出而未读取且没有 408 的请求 |
| `RTOver.safe_exactly`、`RTOver.gap_exactly` | 判 Safe 当且仅当执行已结束且四类原因都不成立；否则判 Gap | 按 `RTSettled.desk` 的条件运行，代理正确 |
| `RTOver.over_gap_stays` | 结束后的 Gap 此后一直是 Gap | 同上，此后代理仍正确 |
| `RTOver.not_used_again` | 丢弃过的响应不再回传或替换 | 按 `RTSettled.desk` 的条件运行 |
| `RTOver.wrong_shows`、`RTOver.wrong_stays` | 错误归属的响应写完后判关联冲突，此后不消失 | 任意执行，不要求代理正确 |
| `RTOverEx.frozen_keeps`、`RTOverEx.may_change` | v0.1 满足五个条件；满足它们的版本只能在已结束且有四类原因之一的执行上把 Gap 改为 Safe | 按 `RTSettled.desk` 的条件运行，代理正确 |

## HTTP/3 独立通信执行与 QPACK 一致性 HF-X-VI（HFX51–HFX60）

见 [`hf-x-vi-v1.md`](hf-x-vi-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXH3Free.read_octets` | 每条流上读到的字节是对端写出字节的开头 | `XRun` |
| `HFXH3Free.xrun_det`、`HFXH3Free.no_more_after_fin`、`HFXH3Free.no_more_after_reset` | 执行确定；FIN 与复位之后不再写 | `XRun` |
| `HFXH3Units.same_units` | 同一串字节，两种限制切出的单元互为前缀 | 两者都切得出 |
| `HFXH3Table.built_alike`、`HFXH3Table.same_entry_either` | 同一串指令建成的两张表只差最大容量，条目一致 | 无 |
| `HFXH3Table.window_back`、`HFXH3Table.same_parse`、`HFXH3Table.same_fields` | 插入计数在窗口内时 Required Insert Count 还原正确，字段段与字段一致 | 同一方向两端最大容量相同 |
| `HFXH3Plays.units_agree` | 读方在每条流上读到的单元是写方写出的前若干个 | 写方 `Out`、读方 `In_`，限制与容量各自任意 |
| `HFXH3Plays.fields_agree`、`HFXH3Life.consistent3` | 读方交付的字段就是写方用对应 HEADERS 帧想表达的字段 | 另加两个充分条件：同一方向两端最大容量相同与 `CountWindow` |
| `HFXH3Life.wait_iff`、`HFXH3Life.wait_resolves` | 等待当且仅当插入计数不足，读到足够指令后结束 | 无 |
| `HFXH3Life.one_reason3` | 同一时刻至多一种拒绝理由属实 | 无 |
| `HFXH3Life.lanes_quiet`、`HFXH3Life.frames_keep` | 流的结束、复位、STOP_SENDING 与 GOAWAY 等非 HEADERS 帧不改变 QPACK 状态 | 无 |
| `HFXH3Life.cancel_owed`、`HFXH3Life.abandon_forgets` | 放弃一条流时欠 Stream Cancellation；之后该流无待交付字段段 | 前者需要动态表容量非零 |
| `HFXH3Ex.example_agrees`、`HFXH3Ex.waits_first` | 一条执行：读方先等待，读完指令后解出原来的字段 | 实例 |
| `HFXH3Need.capacity_matters`、`HFXH3Need.window_matters` | 最大容量不同或计数越出窗口时，同一字段块被静默读成另一字段 | 实例，表与字段块层面 |
| `HXH3Ref.ref_window`、`HXH3Ref.ref_agrees` | REF 的 QPACK 联合模型中，待处理的字段段满足局部的 `Window`，对端若解出字段就是原来的字段 | REF-X 的 `RefH3Joint.joined`，字段段在待处理集合中；不是 `XRun` 上的 `CountWindow` |

## 事务精化候选 SD-TR

见 [`sd-tr-i.md`](sd-tr-i.md)、[`sd-tr-ii.md`](sd-tr-ii.md)、[`sd-tr-iii.md`](sd-tr-iii.md)、[`sd-tr-iv.md`](sd-tr-iv.md)、[`sd-tr-v.md`](sd-tr-v.md)、[`sd-tr-v-b.md`](sd-tr-v-b.md)、[`sd-tr-v-c.md`](sd-tr-v-c.md)、[`sd-tr-v-d.md`](sd-tr-v-d.md)、[`sd-tr-v-e.md`](sd-tr-v-e.md)、[`sd2-i.md`](sd2-i.md)、[`sd2-ii.md`](sd2-ii.md)、[`sd2-iii.md`](sd2-iii.md) 与 [`sd2-iv.md`](sd2-iv.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TRMach.never_mended` | 失步的提交前缀，续上任何提交仍失步 | 无 |
| `TRRun.walk_exactly`、`TRRun.wire_exactly` | 抽象机拒绝，当且仅当响应错误归属 | 任意可达执行的任意时刻，不要求代理正确；后者要求每个状态满足 `TRRun.sourced` |
| `TRSettle.settled_iff` | 已了结，当且仅当 `RTOver.Over` 成立且客户端开始的流都已到达代理 | 任意状态 |
| `TRSettle.near_enough` | 客户端与代理的记录足以裁决每次执行 | 每个请求至多转发一次 |
| `TRObs.safe_mono`、`TRObs.viol_mono` | 证据增加时已确定的裁决不反转 | 仍有相容执行 |
| `TREx.octets_gap` | 只看八位组时裁决为 Gap，且没有判定函数 | 具体执行 |
| `TRRow.all_needs`、`TRRow.inj_needs` | 建立正确归属至少要 n 条来源记录；有单射证据时 n − 1 条 | n ≥ 2 |
| `TRSource.last_row_safe` | 正确且已了结的执行，隐藏一条来源记录后仍判 Safe（观察充分性，不是判定程序） | 代理每条响应至多取用一次，其余来源正确，执行正确且已了结 |
| `TRHcc.v01_safe_sound`、`TRHcc.v2_safe_sound` | HCC-X 判 Safe 时，所有同样观察的执行都正确且已了结 | 不要求代理正确；代理的回答都是最终响应 |
| `TRHcc.assoc_exactly` | HCC-X 关联冲突成立，当且仅当错误归属的回答已写完 | 任意执行 |
| `TRHcc.gaps_closed` | 四次执行在 HCC-X v0.1 与 v0.2 两跳层为 Gap，在 SD-TR 为 Safe | 具体执行 |
| `TRHcc.no_reading`、`TRHcc.begun_decides` | HCC-X 的执行观察不能判断 `OK`；加上已开始回答的来源后可以 | 前者为具体执行，后者为任意执行 |
| `TRHcc.row_implied` | HCC-X 要求的一条来源记录可由其他证据推出 | 具体执行，代理每条响应至多取用一次 |
| `TRV02.v02_exactly` | v0.2 两跳层判 Safe，当且仅当已了结且没有 `RTOver` 的四类原因 | 代理正确 |
| `TRV02.short_of_evidence`、`TRV02.evidence_there` | 四次旧 Gap 执行中，两次缺少证据，两次证据已足够 | 具体执行 |
| `TRV02.told_safe` | 满足 `TRV02.Told` 的 v0.2 观察判 Safe | 首轮域 |
| `TRJudge.ready_safe`、`TRJudge.ready_alone` | 只凭观察即可省略一条来源记录；代理的取用规则不能省 | 前者要求代理每条响应至多取用一次；后者为具体执行 |
| `TREarly.same_as_before` | 接受提前答复的事务机与 `TRMach` 裁决相同 | 首轮域的任意执行 |
| `TREarly.octet_one`、`TREarly.rest_unread`、`TREarly.next_waits` | 每个八位组至多属于一个请求；未读部分不能作为新请求的起点；再开始一个请求前先前的必须读完 | 被接受的任意历史，连接可复用 |
| `TREarly.only_place`、`TREarly.placed_right` | 其余事实自洽时，唯一可能的错误是回答放错交换；获准的回答回到自己的请求 | 任意历史 |
| `TRGround.led_sound`、`TRGround.right_sound` | `EOK` 保证源站开始处理的是正确的请求；再要求作答时没有读过请求结尾，响应就只由本交换的内容生成 | 连接可复用；网关的登记属实 |
| `TRGround.right_exactly` | 补一项记录后的候选 `TRGround.Judge` 与独立定义的归属正确等价 | 同上；其余事实自洽；每个交换在一条连接上至多一个请求；已开始的回答含有所选响应的内容 |
| `TRGround.ground_runs` | 源站读过请求结尾并提前作答时，`EOK` 接受，归属却不正确 | 具体执行 |
| `TRGround.false_records` | 网关把复制的内容登记为自产或替换时，事务机不能发现 | 具体执行 |
| `TRConsume.intact_right`、`TRConsume.later_apart` | 请求消费完整蕴含响应归属正确；反向不成立，作答之后的越界消费是独立的边界错误 | 前者要求 `EOK` 成立且网关的登记属实；后者为具体执行 |
| `TRConsume.sets_start`、`TRConsume.sets_short` | 只用集合包含表述时缺少起点；补上后与 `TRConsume.Intact` 等价 | 前者要求每个交换在一条连接上至多一个请求；后者为具体执行 |
| `TRConsume.rest_open`、`TRConsume.rest_sealed` | 请求有剩余时，无需任何新写入，剩余部分就可能被当作新请求；源站不再消费才能排除 | `TRGround` 系统的任意执行 |
| `TRBound.bound_exactly` | 统一的请求边界条件 `TRBound.BoundaryOK` 与独立定义的请求解释错误恰好互补 | `TRGround` 系统的任意执行，不要求登记属实 |
| `TRBound.later_misread`、`TRBound.bound_alone` | 响应归属与请求边界互不蕴含 | 具体执行 |
| `TRPlace.choice_sound`、`TRPlace.choice_strict` | 在选定时登记交付，所得判定蕴含 `Judge`；反向不成立 | 前者要求登记属实；后者为具体执行 |
| `TRReal.real_run`、`TRReal.real_bound` | `RTSys` 的每个执行都对应一次如实登记的执行，且请求边界正确 | 任意可达执行的任意时刻，不要求网关正确 |
| `TRReal.real_judge`、`TRReal.real_right` | `RTSys` 上 `Judge` 接受，当且仅当没有响应错误归属；归属正确同样如此 | 同上；后者另要求每个交换至多转发一次 |
| `TRBegun.mis_exactly`、`TRBegun.done_settled` | HCC-X 新观察的归属冲突与 `OK` 的否定等价；其了结条件蕴含 `Settled` | 首轮域；后者另要求网关的回答都是最终响应 |
| `TRVerdict.verdict_sound`、`TRVerdict.verdict_right` | HCC-X 新观察的 Safe 与 Viol 可靠；网关正确时，Safe 当且仅当已了结 | 首轮域；Viol 与后者要求响应不带三个特定字段 |
| `TRLate.joint_short` | `Judge` 与 `BoundaryOK` 合起来等价于 `EOK` 与 `Within` | 登记属实 |
| `TRLate.late_step`、`TRLate.bound_not_late` | 宣告结束后又计入内容只由一种动作产生；`BoundaryOK` 排除它 | `TRGround` 系统的任意执行 |
| `TRJoin.join_least`、`TRJoin.lossless_local` | 逐组检查所能达到的最严判定；它等于整体关系，当且仅当整体关系是各组条件的合取 | 无 |
| `TRJoin.key_lossless`、`TRJoin.key_reach` | 各组共用一个能决定结果的键时，逐组检查无损 | 各组都含键且覆盖所有字段；后者只要求在可达域上决定 |
| `TRJoin.pairs_not_enough`、`TRJoin.pairs_no_check` | 三个字段两两联合检查仍会漏掉错误，任何两两检查都不能补救 | 具体关系 |
| `TRRep.get_joint`、`TRRep.relay_exact`、`TRRep.checks_exact` | HCC-X 对编码与长度的检查恰好等于两者描述同一份表示 | 依次为：有内容且上游长度相符或没有；HEAD 沿用上游；HEAD 同编码自产并写出新长度 |
| `TRRep.length_no_judge`、`TRRep.joint_exact` | 只登记长度时没有判定器；同时登记编码与长度即可精确判定 | 前者由规则允许的具体结果得出，不是找到的执行 |
| `TRRep.old_length`、`TRRep.kept_length` | 编码相同的自产表示沿用不符的旧长度，现有检查仍通过；要求保留的长度与已有登记一致后，检查精确 | 前者为规则允许的具体结果，不是找到的执行；后者要求编码相同 |
| `TREnd.bad_stays`、`TREnd.end_stays` | 没有依据的结束宣告在任何后续中仍是错误；已有的依据不会丢失 | 任意事件序列 |
| `TREnd.marks_free`、`TREnd.end_one` | 判定不使用读方自己的读完标记；结束位置与是否最终响应唯一 | 后者要求正常结束之后不再有内容到达 |
| `TREnd.run_grounded`、`TREnd.run_no_bad` | 执行中宣告的每个结束都有依据 | HF 单条 HTTP/1.1 连接的任意执行 |
| `TREndEx.cut_short_right`、`TREndEx.early_bad` | 截断的响应分界正确而内容没有交付；关闭之前的宣告是错误，之后关闭也不能补救 | 具体执行；后者为具体历史及其任意后续 |
| `TRJoint.machine_exactly` | 联合参考机接受，当且仅当是实际历史且四个条件都成立 | 任意联合历史 |
| `TRJoint.error_stays`、`TRJoint.joint_error_stays` | 违反任一条件的历史没有合法的后续；没有合法历史的观察，增长后仍没有 | 后者要求观察逐步增长 |
| `TRJoint.conserves` | 每个如实登记的八位组执行都有联合历史，边界与归属的裁决不变 | `TRGround` 系统 |
| `TRJoint.one_look` | 存在合法历史与所有历史都合法一致 | 相同观察的历史裁决相同 |
| `TRJointEx.apart_not_joint` | 每个条件各有历史满足，却没有一条历史同时满足 | 具体观察 |
| `TRJointEx.end_not_seen`、`TRJointEx.run_ends` | HCC-X 的响应投影不能判定结束是否有依据；连接是 HF 执行时总有依据 | 前者为具体历史，不是可达执行 |
| `TRJointEx.coding_unseen`、`TRJointEx.both_seen` | 自产表示只登记长度时，合法与不合法的历史看起来相同；同时登记编码后，编码与长度的裁决相同 | 前者为具体历史，不是可达执行 |
| `TRJointEx.length_let_pass` | 沿用不符的旧长度时，登记相同的历史全都不合法，现有规则仍通过 | 具体历史，不是可达执行 |
| `TRConv.convr_told`、`TRConv.unknown_convr` | HCC-X 的响应转换冲突成立，当且仅当读者被误导或上游响应未知；后者未必有错误 | 前者要求上游响应没有请求目标；后者为具体观察 |
| `TRJointRun.walk_joint` | 两跳系统的每个执行都有联合历史，其转换都忠实 | 任意可达执行的任意时刻，不要求代理正确 |
| `TRJointHcc.safe_joint`、`TRJointHcc.viol_joint` | v0.2 判 Safe 的执行已了结且联合历史都合法；判 Viol 的执行有错误归属，其余条件都正确 | 首轮域，代理的回答都是最终响应 |
| `TRJointHcc.assoc_error` | HCC-X 关联冲突成立时，有响应内容给了别的请求 | 同上 |
| `TRMake.good_is`、`TRMake.one_verdict` | 执行的联合历史合法，当且仅当每个回答都给对了请求且转换忠实；同一执行的历史裁决相同 | 含 HEAD 与自产表示的两跳域，不要求代理正确 |
| `TRMake.right_maker`、`TRMakeEx.careful_right` | 转换策略正确的代理，所有执行的转换都忠实 | 前者对任意策略；后者为具体的编辑策略 |
| `TRMakeObs.fconf_is`、`TRMakeObs.fsafe_is` | v0.2 的冲突恰为归属错、读者被误导或长度冲突；Safe 恰为已了结且三者都没有 | 同域；后者要求请求目标都已知 |
| `TRMakeJudge.conflicts_exact_made`、`TRMakeJudge.safe_good` | v0.2 的冲突恰好是没有合法联合历史的执行；判 Safe 的执行合法 | 自产表示不改编码、不改内容、不沿用不符的旧长度；转发时长度保留或删除；写出的内容就是登记的内容；HEAD 响应没有内容 |
| `TRMakeJudge.refused_good` | 被 v0.2 拒绝的合法执行，都有一次改了内容或编码的自产 | 同域 |
| `TRMakeJudge.escapes_head` | HEAD 自产表示通过 v0.2 而不忠实，当且仅当编码与写出的不符，或沿用了不符的旧长度 | 单次转换；编码字段不是源站连接专用的 |
| `TRMakeEx.old_length_reached` | 可达执行沿用旧长度，v0.2 判 Safe，它的历史都只有转换错误 | 具体执行 |
| `TRMakeEx.errors_apart` | 归属错误与转换错误可以单独出现，也可以同时出现 | 具体执行 |
| `TRMakeEx.same_seen`、`TRMakeEx.no_final_judge` | 两个可达执行观察相同，一个合法一个不合法；没有只看最终观察的判定器 | 具体执行 |
| `TRMakeEx.recoding_refused` | 正确的重新编码可达，联合参考机接受，v0.2 判 Viol | 具体执行，HEAD 与 GET |
| `TRMakeEx.stray_passes`、`TRMakeRev.length_added` | 联合参考机的遗漏与误拒：接受与所选响应无关的自产内容；拒绝为转发内容补上正确长度 | 前者为可达执行；后者为单次转换，不是域内的执行 |
| `TRMakeRev.good'_prefix`、`TRMakeRev.revised_apart` | 修订候选仍满足错误不可修复；它接受正确的重新编码，拒绝无关内容 | 候选，尚未采用；后者为具体执行 |
| `TRMakeRev.allowed_exact`、`TRMakeRev.allowed_blind` | 编码与长度一起登记后，单次转换的规则与忠实等价；有内容时仍须内容与登记的表示相同 | 前者要求写出的内容就是登记的内容 |
| `TRMakeDark.false_violation` | 同一个合法执行，记录完整时 v0.2 判 Safe，缺少上游响应的记录时判 Viol | 具体执行 |
| `TRMakeDark.safe_kept`、`TRMakeDark.viol_split` | 把上游响应未知改判为证据不足：Safe 不变，离开 Viol 的都成为 Gap | 候选，尚未采用；上游响应不含推送的请求 |
| `TRSync.faithful_split`、`TRSync.sync_good` | 一次转换忠实，恰好是响应种类不变、告诉的内容不变、描述如实；核心加完整性等于原参考规约再加四项 | 任意历史 |
| `TRSync.substitution`、`TRSync.content_free` | 只替换操作、状态码、字段、内容或 Trailer，Desync 判定不变 | 连接上的事件、归属、所用响应与响应种类不变 |
| `TRSync.sync_prefix`、`TRSync.desync_stays` | 失步的历史没有一致的后续 | 实际历史 |
| `TRSyncMake.sync_is` | 历史一致，当且仅当每个回答都给对了请求，且响应种类不变 | 含 HEAD 与自产表示的两跳域，不要求代理正确 |
| `TRSyncMake.desync_conflict`、`TRSyncMake.safe_in_step` | 每个 Desync 都是 v0.2 的冲突；判 Safe 的执行已了结且没有 Desync | 同域；后者要求请求目标都已知 |
| `TRSyncMake.assoc_core` | v0.2 的关联冲突恰好是 Desync，上游响应未知时也成立 | 同域，代理保持响应种类 |
| `TRSyncMake.same_routes` | 请求、源站、代理都不同的两个执行，只要发送次序与归属相同，判定就相同 | 同域 |
| `TRSyncMake.final_judge` | 最终观察足以裁决是否一致 | 同域，源站只给最终响应；不是算法 |
| `TRSyncRun.conflicts_desync`、`TRSyncRun.safe_desync` | v0.2 的冲突恰好是 Desync；判 Safe 的执行已了结且没有 Desync | 首轮两跳域 |
| `TRSyncEx.same_octets_apart`、`TRSyncEx.made_or_taken` | 字节相同，归属不同：一个没有 Desync，一个是 Desync | 具体可达执行 |
| `TRSyncEx.status_roles`、`TRSyncEx.method_roles`、`TRSyncEx.length_roles` | 同一元素可以只影响内容，也可以改变结尾或状态 | 第一项为可达执行，后两项为具体字节 |
| `TRSyncEx.order_disputed` | 源站颠倒次序作答：原参考规约接受，核心定义拒绝 | 具体历史，不是可达执行 |
| `TRInteg.fit_machine`、`TRInteg.allfit_kinds` | 内容完整性层可以逐步检查；它与核心的衔接 | 转换来源的关系由外部给出 |
| `TRIntegMake.head_two`、`TRIntegMake.enough` | 同一条 HEAD 响应对一个资源正确，对另一个错误；同时登记编码、长度与授权即可裁决单次转换 | 前者为具体执行；后者要求写出的内容就是登记的内容 |
| `TRApart.boundary_alone`、`TRApart.attribution_alone`、`TRApart.link_alone`、`TRApart.state_alone`、`TRApart.switch_alone`、`TRApart.end_alone` | 原 `Sync` 的每个分量都有只违反它的历史；`Sync2` 的七个分量见 `TRSeven.seven_independent` | 具体历史，不是可达执行 |
| `TRApart.closes_free` | 响应种类不变时，最终响应之后不再有别的响应自动成立 | 实际历史 |
| `TRWhen.crossing_stays`、`TRWhen.crossing_catches` | 源站颠倒次序作答在代理读到时即可识别，不可修复；无论怎样交付，原 `Sync` 也拒绝 | 实际历史 |
| `TRWhen.sync_two`、`TRWhen.link_from_hop` | 核心定义 `TRWhen.Sync2` 与原 `TRSync.Sync` 的精确差别；单跳对应与归属合起来推出事务对应 | 实际历史 |
| `TRFacts.step_enough`、`TRFacts.step_needed` | `Sync2` 接受的历史没有列出的七类事实；没有这些事实的历史都被接受 | 五类与核心共用谓词；前者无条件，后者要求登记自洽，且已开始的回答含有所登记响应的八位组 |
| `TRWhenMake.make_two`、`TRWhenRun.run_two` | 自产表示域上 `Sync2` 与原 `Sync` 判定相同；首轮域上它等于原 `Sync` 加上不重复交付 | 任意可达执行，不要求代理正确 |
| `TRWhenEx.unseen_yet`、`TRWhenEx.unsent_apart`、`TRWhenEx.parts_and_twice` | 原 `Sync` 不识别未交付的乱序，拒绝从未写出的错误选择，接受完整的重复交付 | 具体历史，不是可达执行 |
| `TRKinds.desync_exact`、`TRKinds.integrity_sound`、`TRKinds.classes_there` | v0.2 的派生分类：失步一类恰好是 Desync，完整性一类蕴含内容错误，每个 Viol 与 Gap 都有归类 | 含 HEAD 与自产表示的两跳域，不要求代理正确；第一项要求上游响应已登记，上游记录缺失时只有可靠性 |
| `TRKinds.recoding_open`、`TRKinds.gap_undecided` | 正确的重新编码只列为证据不足；同一观察可来自一个正确和一个错误的执行 | 具体可达执行 |
| `TRSeven.seven_independent`、`TRSeven.not_implied` | `Sync2` 的每个分量都有只违反它的实际历史，不能由其余六个推出 | 具体历史，不是可达执行 |
| `TRCore.sync2_core`、`TRCore.core_sync2`、`TRCore.core_facts` | 按登记与按八位组两种核心的关系；后者恰好排除七类失步事实，并要求读入与自产回答各出自自己的请求 | 反向要求登记能衔接，且已开始的回答含有所登记响应的八位组 |
| `TRCore.hop_linked_right` | 请求边界正确、登记自洽、单跳不错配时，读入的每个八位组都是为对应请求写出的 | 实际历史 |
| `TRSeven.whole_is_less`、`TRSeven.some_again` | 整条响应的重复提交严格弱于八位组的重复；不绑定完整区间时两者等价 | 实际历史；下游的消息分界没有登记 |
| `TRSeven.own_core`、`TRSeven.unasked_kept` | 只有登记出错的历史被 `Sync2` 拒绝而被 `Core` 接受；没有请求的响应只由登记检查或 `HopRight` 拒绝 | 具体历史，不是可达执行 |
| `TRCut.core_cut`、`TRCut.system_right`、`TRCut.cut_reached` | 源站任意取长度：核心接受当且仅当已取的长度都对；每个错误的长度都可达 | 一条连接，无代理交付；对 `Core` 陈述 |
| `TRCutEnd.core_end`、`TRCutEnd.end_reached`、`TRCutEnd.sound_core` | 客户端按任意规则宣告响应结束：核心拒绝当且仅当宣告的不是一条完整的最终响应 | 一个请求，一条连接；对 `Core` 陈述 |
| `TRLevel.run_level`、`TRLevel.other_level` | HF 有序执行没有不一致的协议切换；客户端取错模式时恰好被拒绝 | 有序执行，不含提前作出最终响应 |
| `TRAgree.conflicts_desync2`、`TRAgree.make_desync` | 首轮域上 v0.2 的冲突恰好是 `Sync2` 意义下的失步；自产表示域上三种核心的失步相同 | 两个两跳域，前者要求观察完整 |
| `TRAgree.joined_once`、`TRAgree.joined_twice` | 首轮域上同一次执行既有不重复交付的历史，写出过上游八位组时也有重复的历史 | 首轮两跳域 |
| `TRDownEx.eight_lone` | 候选核心 `Core2` 的每个分量都有只违反它的实际历史 | 具体历史，不是可达执行 |
| `TRDown.one_final`、`TRDown.nothing_after`、`TRDown.interim_free` | 一个事务至多开始一条最终响应；结束后不再有内容或提交；中间响应不消耗最终响应 | 满足 `Living` 的历史 |
| `TRDown.named_enough` | 八位组归属与取材对应由 `HopRight` 与 `Sourced` 推出 | 每条消息都写明代理所用的响应 |
| `TRDownEx.same_octets_two_ways`、`TRDownEx.hint_kept`、`TRDownEx.interim_as_final`、`TRDownEx.misplaced_refused` | 内容重复与重复响应分开；先中间后最终被接受；中间响应当作最终响应、归入别的事务都被拒绝 | 具体历史，不是可达执行 |
| `TRDecide.determined_one`、`TRDecide.open_no_answer` | 执行决定核心时，一条合法历史即足够；否则不能排除不合法的历史 | 每个执行至少有一条历史 |
| `TRDecide.first_open`、`TRDecide.first_determined`、`TRDecide.made_determined` | 首轮域不能决定 `Sync2` 与 `Core`，两个域都能决定 `Core2` | 首项要求归属正确且写出过上游八位组；后两项要求下游提交按执行状态登记 |
| `TRDecide.first_desync2`、`TRDecide.made_old`、`TRDecide.silent_core2` | v0.2 的冲突恰好是没有满足 `Core2` 的历史；自产表示域上与 `Core` 只差响应种类；没有下游交付时两者相同 | 依次为首轮域、自产表示域、任意无下游交付的历史 |
| `TRDownH2.answers_open`、`TRDownH2.one_final_inst`、`TRDownH2.src_free` | HTTP/2 流上第 `j` 个响应实例是第 `j` 次提交；至多一个最终实例；生命周期不依赖登记的来源 | HTTP/2 的任意记录；不涉及归属来源 |
| `TRFree.core2_free`、`TRFree.one_response`、`TRFree.mute_core` | 去掉登记限制后，原有历史上的核心不变；原有历史对每个请求只用一条响应；不写明来源时核心是其余七项 | 依次为：代理登记自洽的历史；同前；任意历史 |
| `TRServe.serve_core`、`TRServe.commits_kept`、`TRServeStay.serve_stays` | 核心在执行上的充要条件；历史保留全部提交；违反不可修复 | 上行历史都是实际历史且不含下游写出；末项要求写明来源的消息在那条响应读入之后开始 |
| `TRReader.agree_iff`、`TRReader.second_final`、`TRReader.agree_lives` | 客户端归档与写方一致的充要条件；读到第二条最终响应时归档一致性必然不成立；全部读完且一致时每个事务按生命周期前进 | 一条连接，逐条写出；末项要求没有放弃或离开 HTTP |
| `TRReader.client_right`、`TRReader.foreign_exact` | 核心加上归档一致，客户端不会归入别的请求生成的内容；只有核心时，唯一可能的错误是写给一个请求而归到另一个 | 前者同上；后者只要求核心成立 |
| `TRServeEx.surplus_unseen`、`TRServeEx.gave_up_unseen`、`TRServeEx.order_unseen`、`TRServeEx.tale_blind` | 满足 `Core2` 而客户端归错请求的三类执行；第一类与正常执行的历史相同 | 构造的执行，上行历史是给定的 |
| `TRServeEx.each_fine`、`TRServeEx.kind_unseen` | 100 与 200 各有来源地转发被接受；不写明来源时，中间响应当作最终响应只能由客户端看出 | 同上 |
| `TRAudit.first_presumes`、`TRAudit.first_unkept`、`TRAudit.made_presumes` | 首轮域的对应关系与自产表示域的步骤规则各自预设了生命周期 | 第二项要求归属正确 |
| `TRAudit.cut_serve` | 请求边界、归属、来源、生命周期都可能出错的系统上，核心成立当且仅当都没有出错 | 接在 `TRCut` 上，源站的响应完整且为最终响应 |
| `TRStory.down_stays`、`TRStory.down_can`、`TRStory.down_settled` | `DownConsistent` 不可修复；`Down` 不成立当且仅当没有后续能使两端一致；没有打开的消息时等价于 `Agree` | 首项任意扩展历史；后两项要求逐条写出的执行 |
| `TRStory.first_wrong`、`TRStory.second_final_at` | 指出第一条归错的响应与错在哪里；此前都正确时，第二条最终响应被归到更后面的请求 | 逐条写出的执行 |
| `TRBoth.both_right`、`TRBoth.both_core`、`TRBoth.both_stays`、`TRBoth.up_silent` | `CoreD` 排除客户端的错误归属；它的六项充要条件；不可修复；上行步骤不影响 `DownConsistent` | 一条下游连接；`both_stays` 要求写明来源的消息在那条响应读入之后开始 |
| `TRLine.line_run`、`TRLine.line_happened`、`TRLine.line_boundary` | 任意读取规则的连接执行都有联合历史；边界正确的事件条件 | 规则满足 `TRLine.Orderly`；执行不含 `XcSkip`、`XcExtra` |
| `TRStoryEx.overlap_fine`、`TRStoryEx.mixed_caught`、`TRStoryEx.two_wrongs`、`TRBoth.four_ways` | 不逐条写出时可对可错，归错仍被识别；两个错误可以抵消而判定仍不成立；上下游各自对错的四种情形 | 构造的执行 |
| `TRMend.drop_verdict`、`TRMend.drop_core`、`TRMend.mend_stays`、`TRMend.new_right` | 完整写出后，放弃与关闭的判定相同；修订后的核心不可撤销，排除错误归属 | `drop_core` 要求打开的是最终响应 |
| `TREach.covered_told`、`TREach.each_stays`、`TREach.serial_each` | 每个请求的消息逐条写出时，归档的每条响应都有定论；不可撤销；整条连接逐条写出时不增加要求 | 不满足 `Covered` 时为证据不足 |
| `TRBook.book_boundary`、`TRBook.book_hop`、`TREnds.level_exact`、`TREnds.run_grounded` | 上行四项的事件条件，其中响应结束恒成立 | 前两项在 `TRLine` 有历史的执行上 |
| `TRSafe.safe_right`、`TRSafe.safe_stays`、`TRSame.safe_core` | 事件形式的核心：充分、不可撤销，单条连接上与 `CoreN` 等价 | 等价要求执行不含跳过的响应 |
| `TRPairs.whole_safe`、`TRPairs.whole_right`、`TRPairs.whole_boundary`、`TRPairs.wholly_stays` | 完整代理执行上的充要条件、端到端归属、与 `TRJoint.Boundary` 的联系、不可撤销 | 任意代理程序；后两条要求规则满足 `QABound.Solid` |
| `TRForward.forwarded`、`TRForward.cut_through`、`TRPairsEx.cross_seen` | 实际转发时上下游错误的组合；每条连接都正确而代理还错响应 | 构造的抽象执行 |
| `TRFace.face_safe`、`TRFace.face_secure`、`TRFace.face_three`、`TRFace.face_stays` | 完整代理上三种结论的充要条件、互斥与前缀性质 | 任意代理程序；读取规则满足 `QABound.Solid` |
| `TRFace.face_right`、`TRFace.face_boundary` | `Secure` 时逐个八位组的端到端归属，按编号对应；与 `TRJoint.Boundary` 的联系 | 一条下游、任意多条上游 HTTP/1.1 连接；代理如实声明响应由什么制成 |
| `TRCommon.core_common`、`TRCommon.conflict_stays`、`TRCommon.core_through` | 线上的声明互不矛盾等价于有同一套消息（只对应边界一项）；矛盾不可修复；任意多个代理上的端到端归属 | 与版本无关；末项要求来历已知 |
| `TRCommon.hops_core`、`TRCommon.core_hops` | 逐条连接的核心加两项跨连接条件，与整体核心互推 | 各条连接可以是不同版本；后者要求单条连接的事实不含制作关系 |
| `TRHop.hop_is`、`TRNumber.hop_safe`、`TRNumber.same_number` | HTTP/1.1 单条连接上统一核心的充要条件；两端计数何时相同 | 规则满足 `QABound.Solid`；后两项要求没有丢弃内容，末项另要求响应边界一致 |
| `TRStand.stand_one`、`TRAcross.safe_core`、`TRAcross.core_wires` | 代理的每个编号只对应一个位置；完整代理执行与统一核心的对接 | 见 `sd2-vi.md` 第七节 |
| `TROrigin.Origin`、`TROrigin.caused_one`、`TROrigin.old_back` | 代理自己与客户端请求是不同的来源；一条响应至多一个来源；旧编号接口的适用条件 | `old_back` 要求响应都已读完，且 `own` 不等于任何所用编号 |
| `TRActual.fair_core`、`TRFound.fair_is` | 归属正确推出没有事实失步，不要求读完；在明确的条件下两者等价 | 等价另要求上行没有丢弃内容，且满足 `TRFound.Placed` |
| `TRActual.seen_actual`、`TRActual.secure_actual` | 观察到的失步属实；`Secure` 推出没有事实失步 | 后者要求响应边界一致、没有丢弃内容，且满足 `TRAcross.Fresh` |
| `TRCause.fair_right`、`TRCause.fair_not_wrong`、`TRCause.wrong_actual` | 端到端归属的因果形式；独立定义的错误归属不出现在 `Fair` 的执行中，并且必为事实失步 | 没有丢弃内容；`wrong_actual` 另要求 `TRFound.Placed` |
| `TRObserve.blind_unsettled`、`TRObserve.blind_judge`、`TRObserve.whole_settled` | 观察相同而结论不同时必为证据不足，任何判定器都无法改变；完整执行可见时没有证据不足 | 任意执行集合与观察方式 |
| `TRActualEx.early_wrong`、`TRActualEx.early_actual`、`TRActualEx.prompt_fair` | 未读完即转发：转错是错误归属且失步，转对则安全 | 构造的执行 |
| `TRActualEx.borrowed_secure`、`TRActualEx.borrowed_wrong`、`TRActualEx.borrowed_actual` | `own` 与客户端编号相同时，错误归属的执行得到 `Secure` | 构造的执行，`own = 0` |
| `TRStreams.streams_core`、`TRStreams.early_fine`、`TRStreams.dropped_answer` | HTTP/2 执行满足统一核心，含完整响应后的重置；客户端丢弃该响应则不满足 | 单条 HTTP/2 连接；检验，不是实例 |
| `TREndsEx.three_hold`、`TREndsEx.ends_differ`、`TREndsEx.core_sees` | 请求边界、归属、协议状态都成立，而响应边界不一致 | 构造的执行，请求读取规则被替换 |
| `TRPublic.public_is`、`TRPublic.public_core` | `InStep` 等价于统一核心加来历已知；推出没有事实失步 | 完整 HTTP/1.1 代理执行；前者要求上行没有丢弃内容；读取条件见 `sd2-vi-2.md` 第五节 |
| `TRPublic.public_right`、`TRPublic.public_wrong` | 端到端归属与来源；错误归属必不满足 `InStep` | 前者要求下行没有丢弃内容，后者要求每条连接都没有；代理的来源声明属实 |
| `TRPublic.public_old` | 旧接口的 `Secure` 何时推出 `InStep` | 须同时满足 `TRAcross.Agreed`、`TRAcross.Fresh` |
| `TRStandard.ends_standard`、`TRBlindEx.blind_ends` | 标准执行满足响应边界一致的充分条件；去掉 `Framings` 后的可达反例 | HF-X 单条连接；客户端没有丢弃内容 |
| `TRCommitEx.cut_fine`、`TRCommitEx.short_claimed`、`TRCommitEx.short_left` | 截断响应按实际承诺判定：关闭定界不误报；长度未满时宣告完整被识别，放弃则不误报 | 构造的执行与事件序列 |
| `TROnePlace.held_one`、`TRLinked.linked_or_stray`、`TRLinkedEx.idle_passed` | 代理持有的请求位置唯一；事实提取的完整性；核心成立而来历缺失的可达执行 | 见 `sd2-vi-2.md` 第四节 |
| `TRTrust.source_one`、`TRTrust.source_all`、`TRTrust.unlabel_step` | 五种来源至多一种成立、并非都不成立；虚假的自产声明不能由执行发现 | 后者的程序允许任意自产 |
| `TRGate.gate_is`、`TRGate.gate_wrong` | 客户端一侧满足 `TRGate.Front_ok` 时，安全条件等价于核心加来历已知；用别的请求的响应作答必不满足核心 | 上游为 HTTP/1.1 且没有丢弃内容 |
| `TRVia2.via_is`、`TRVia2.via_core`、`TRVia2.via_wrong` | HTTP/2 下游的同样结论；第二项不要求上行没有丢弃内容 | 完整代理执行，任意流交错；条件见 `sd2-vii.md` 第三节 |
| `TRVia2.via_exact`、`TRVia2.via_unknown`、`TRVia2.via_twice` | 核心单独成立的充要条件；来源未知时不满足 `InStep2`；同一条上行响应给了两条流必不满足核心 | 上行没有丢弃内容；末项要求该响应答复某个请求 |
| `TRVia2Idle.idle2_stray` | 没有请求的响应被用作答复，核心不成立的可达 HTTP/2 执行 | 具体可达执行 |
| `TRVia2.via_right`、`TRVia2.via_right2` | 每条流上读到的响应的端到端归属；对读完的上行响应同时得到 HF-X 的归属条件 | 满足 `InStep2`；后者另要求上行没有丢弃内容；代理的来源声明属实 |
| `TRVia2.conn2_core`、`TRVia2.misfiled_out`、`TRVia2.ended_out` | HF-X 的 HTTP/2 连接执行都满足核心；读错流、提前结束都使核心不成立 | 后两项对任意事件序列 |
| `TRVia2Ex.turned_right`、`TRVia2Ex.turned_wrong`、`TRVia2Ex.frames_blind` | 帧完全相同，归属一对一错；只看连接时不能判定 | 具体可达执行 |
| `TRVia2Many.many_right`、`TRVia2Many.many_wrong`、`TRVia2Ex.early_through` | 两条流交错作答的正反执行；提前作答后重置流仍一致 | 具体可达执行 |
| `TRVia2Many.unseen`、`TRVia2Ex.cut_bare_out` | 只按流登记的事实漏掉读错流；空内容响应的提前结束也能识别 | 具体事件序列，不是 HF-X 的执行 |
| `TRBind.more_run`、`TRBind.whole_when` | 未写完的自定界响应必有后续；服务端何时受终点约束的充要条件 | HTTP/1.1，任意请求读取规则 |
| `TRBind.no_end_yet`、`TRBind.not_all`、`TRBind.settled_one` | 以关闭定界的响应在关闭前没有终点，自定界响应写完前没有终点；作答的方法唯一，只取自服务端此前的事件 | 同上 |
| `TRConn3.conn3_core`、`TRConn3.read3_said`、`TRVia3.sound_plays` | 两端读法一致时，HTTP/3 连接的事实满足核心，读方的消息是写方消息的开头；该前提由 HF-X 的两端规则推出 | 单条 HTTP/3 连接，含任意交错与重置；首项另要求得知结束后才宣告完整；末项要求动态表容量相同与计数窗口 |
| `TRConn3.short3_out`、`TRConn3.kind3_out`、`TRConn3.cuts_out` | 提前认定结束、临时与最终响应混淆使核心不成立；帧切分不同使帧的范围互相矛盾，不单独算失步 | 任意事件序列 |
| `TRConn3.early3_out`、`TRVia3Ex.hurry3_out` | 读方宣告完整的消息，发送方又继续写出或以重置放弃，必不满足核心 | HF-X 的任意 HTTP/3 连接执行，两端读法一致 |
| `HFXH3End.crun_x`、`HFXH3End.xrun_c`、`HFXH3End.end_anywhere`、`HFXH3End.done_anywhere` | 加入两个读方动作不改变 HF-X 的执行；HF-X 的每个执行都可扩展 | 任意 HTTP/3 连接执行 |
| `TRVia3.front3_ok`、`TRVia3.via3_is`、`TRVia3.via3_exact`、`TRVia3.via3_sound` | HTTP/3 满足归属定理的六条性质；安全条件与核心单独成立的充要条件 | 完整代理执行；后三项要求上行没有丢弃内容，末项另要求两端读法一致 |
| `TRVia3.via3_right`、`TRVia3.via3_wrong`、`TRVia3.via3_cause`、`TRVia3.via3_unknown`、`TRVia3.via3_twice` | 端到端归属；错误归属必为失步；核心成立时能查到的来源必正确；来源未知时不满足 `InStep3`；一条上行响应给两条流必不满足核心 | 首项要求 `InStep3` 与两端读法一致；其余要求上行没有丢弃内容 |
| `TRVia3Ex.both3_right`、`TRVia3Ex.both3_wrong`、`TRVia3Ex.blind3`、`TRVia3Idle.idle3_stray` | 两条流交错作答的正反执行，连接上的事件相同；只看连接不能判定；没有请求的响应被用作答复，核心不成立 | 具体可达执行 |
| `TRVia3Ex.short3_in_step`、`TRVia3Ex.length_cut`、`TRVia3Ex.reset3_fine`、`TRVia3Ex.late_reset3`、`TRVia3Ex.waits3` | 提前结束流时归属仍一致而内容被截断；声明的长度不符时不合规，核心仍成立；重置只影响一个方向；结束后重置仍完整；未解码时没有消息声明 | 首项为完整代理执行，其余为单条连接 |
| `TRCross.cross_is`、`TRCross.cross_right`、`TRTalk.nine_step`、`TRTalk.mixed_step` | 核心成立且来历已知，当且仅当两侧连接一致且每条响应取自为同一请求而发的请求；代理响应的跨跳因果归属；上游可混用版本 | 三个版本的任意连接；代理的三种记录为前提 |
| `TRBackKinds.pairs_is`、`TRBackKinds.pairs_exact`、`TRBackKinds.pairs_wrong`、`TRBackKinds.pairs_twice`、`TRBackKinds.pairs_right` | 九种版本组合共用的充要条件、错误识别与代理响应的跨跳因果归属 | HF-X 的完整代理执行 `HFXBack.BRun`；各条上游使用同一版本；不直接量化客户端读取的每个八位组 |
| `TRBackEx.nine_played`、`TRBackEx.nine_blind` | 九种组合各有归属正确与取错的可达执行；连接上的事件可以完全相同 | 具体可达执行，一条上游连接、两次交换 |
| `TRBackKinds.begins_place`、`TRBackKinds.shown_answers3` | 代理取用的 HTTP/3 响应，在 SD 的响应区间中有同一起点，并答复同一条流的请求 | 首项任意帧序列；末项要求两端读法一致 |
| `TRWhoseEx.ahead_astray` | 响应先于请求被给出：没有归属的依据，也不能补上，核心不成立 | 具体可达执行；HTTP/3 上游，客户端为任意版本 |
| `TRWhoseEx.step_grounds` | 一致时，代理给出响应的当时已有归属的依据 | HTTP/2 或 HTTP/3 上游的完整代理执行，响应已形成答复声明；HTTP/3 上游要求两端读法一致 |
| `TRWhose.asked_first`、`TRWhoseKinds.first1`、`TRWhoseKinds.first2` | 给出之前，代理按自己的归属规则总有一条请求记录可用；不说明这就是实际来源 | HTTP/1.1 或 HTTP/2 上游的完整代理执行 |
| `TRWhose.just_o_step`、`TRWhose.step_just_o` | 有归属的依据推出一致、核心与来历已知；以及反方向 | 首项要求归属规则与服务端实际答复相符、两侧连接各自一致、最终性成立；末项要求请求总在响应可见之前发出，且响应已形成答复声明 |
| `TRWhoseStream.stream_right`、`TRWhoseStream.stream_wrong`、`TRWhoseStream.stream1` | 只读到头部就转发，给对则有依据，互换则没有；HTTP/1.1 历史回归 | 具体可达执行 |
| `TRJustVia2.secure2_is`、`TRJustVia2.just2_all`、`TRJustVia2.secure2_filed` | `Secure2` 等于 `InStep2`；帧规则已保证消息完成的依据；排除错误归属 | HTTP/2 下游、HTTP/1.1 上游，上行没有丢弃内容；第二项对任意事件序列 |
| `TRSecure.secure_is`、`TRSecure.unjust_stays_b`、`TRSecure.secure_filed`、`TRSecure.ends_ruled`、`TRSecure.origins_ruled`、`TRSecure.nine_secure` | 九种组合的统一条件、不可修复、排除错误归属、哪些依据由执行规则保证、各有正反可达执行 | HF-X 的完整代理执行；各条上游使用同一版本 |
| `TRFin.over_core`、`TRFin.noticed_late` | 宣告时对端已结束且全部读完，则核心成立，无论是否已得知结束；先宣告或先得知，传输事件完全相同 | HTTP/3 任意连接执行；前者要求两端读法一致 |
| `TRDesync.core_is_no_desync` | 核心成立当且仅当没有按行为定义的失步 | HTTP/1.1 任意连接执行，任意满足 `Solid` 的读取规则 |
| `TRKindEx.joint_exact`、`TRKindEx.revised_exact` | 两侧 HTTP/1.1 的代理上，含请求方向承诺的核心成立当且仅当没有失步 | 任意代理程序；首项对可替换的读取规则，下游满足 `Solid`、`Moves`、`Stops`，上游满足 `Solid`；末项为 HF-X 的标准规则 |
| `TRDesyncPair.sides_exact`、`TRDesyncPair.four_exact` | 两侧连接各自等价，则整个代理执行等价；HTTP/1.1 与 HTTP/3 的四种组合 | HTTP/3 一侧同 `TRExact3.exact3`；下游为 HTTP/3 时，给出的响应都有对应请求；不含 HTTP/2 |
| `TRBreachCore.sides_told_core`、`TRFreePair.nine_core`、`TRFreePair.nine_units_core` | 任意两侧的整个代理执行，核心成立当且仅当没有失步；三个版本的九种组合，含无来源消费 | HTTP/3 一侧同 `TRExact3.exact3`；HTTP/2 一侧为 `HFXH2Free` 的任意执行，无前提；不再要求响应都有对应请求 |
| `TRKindEx.labelled_all`、`TRDesyncPair.one_labelled` | 下游为 HTTP/1.1 时，给出的响应都有对应请求 | 任意完整代理执行 |
| `TRPledge.pledged_core`、`TRPledge.pledge_wrong`、`TRPledge.pledge_right`、`TRPledge.same_events` | 加上边界承诺后核心与失步仍等价；承诺与消息不符即失步；遵守核心的规则不受影响；只看事件不能判断承诺 | HTTP/1.1 单条连接的请求方向，任意满足 `Solid` 的读取规则；末项为三种具体规则 |
| `TRMade.formal_exact`、`TRMade.sourced_exact`、`TRMadeVia.made_exact` | 来源取自生成事件时，核心成立当且仅当没有失步 | HTTP/1.1 单条连接，任意次序作答，规则满足 `TRMade.Plain_`；末项为代理的上游一侧，另需 `TRMade.Telling` |
| `TRMade.same_rule`、`TRMade.early_same`、`TRMade.source_settled` | 按次序作答时与原提取逐项相同；提前响应的读取起点就是日志中的请求起点；已确认的归属随执行延长不变 | 规则满足 `TRMade.Plain_`、`TRMade.Telling`；首项按次序作答 |
| `TRMadeVia.crossed_formal`、`TRMadeVia.crossed_behind`、`TRMadeVia.crossed_reached` | PH-42 的乱序响应：核心不成立且为归属失步，按写出次序提取则看不出；在任意代理后面核心都不成立 | 具体可达执行；中项对任意代理与任意处理方式 |
| `TRExact3.exact3` | 核心成立当且仅当没有失步 | HTTP/3 任意连接执行；同一头部只解码出一种结果，宣告完整后不再读，帧不为空 |
| `TRKindEx.turned_kind`、`TRDesyncThree.cuts_apart`、`TRExact3.recut_right` | 没有失步，核心成立；只有响应种类的检查或帧的范围出错 | 具体可达执行；修订前误判 |
| `TRKindEx.idle_astray`、`TRDesyncThree.ahead1_astray`、`TRExact3.ahead1_seen` | 归属失步，核心不成立 | 具体可达执行；修订前漏判 |
| `TRJust.core3_is`、`TRJust.just_core`、`TRJust.given_same` | 核心成立当且仅当每项过早的宣告之后没有更多内容，也没有以重置放弃；有依据则核心成立；对端以重置放弃后，核心成立推出宣告时已得知结束 | HTTP/3 任意连接执行，两端读法一致 |
| `TRJust.supports_end`、`TRJust.evidence_supports`、`TRJust.evidence_own`、`TRJust.late_same` | 得知结束等于所有相容历史都支持；依据推出最终消息确实在那里；依据只取自己的视图；有依据时，后来的解码不改变解释 | HTTP/3 任意连接执行；第二、四项要求两端读法一致 |
| `TRJust.lucky_two`、`TRJust.open_two` | 事实相同而一次有依据、一次没有；写方未结束时核心接受读方的完整声明 | 抽象的两方执行，与版本无关 |
| `TRJustVia.secure3_is`、`TRJustVia.secure3_excludes`、`TRJustVia.secure1_is`、`TRJustVia.secure1_filed` | 加强的候选的充要条件；它排除错误归属与过早宣告 | 完整代理执行，上行没有丢弃内容；首项要求 HTTP/3 两端读法一致，第二项要求在每个前缀上都一致，末项要求每条连接都没有丢弃内容 |
| `TRJustOne.just1_run`、`TRJustOne.just1_ended`、`TRJustTwo.ended2` | 标准执行总有依据；认定完整时对端确已写完或关闭 | HTTP/1.1 与 HTTP/2 单条连接；第二项要求双方按相同方法分帧且没有丢弃内容 |
| `TRJustEx.apart3`、`TRJustEx.never_told`、`TRJustEx.four_ways`、`TRJustEx.two_futures`、`TRJustEx.kept_late`、`TRJustOneEx.blind_grounds`、`TRJustOneEx.regress1` | 一致而没有依据；永远不被核心发现；四种组合；后来的解码改变恢复出的解释而不改变依据；双方有依据而失步；历史回归 | 首、三、末项为完整代理执行，其余为单条连接 |
| `TRWrong.wrong_out` | HTTP/1.1 上，错误归属必为事实失步，不再要求 `Placed` | 每条连接都没有丢弃内容 |

## 历史失步重新验证 SD-2.0-X-A

见 [`sd2-x-a.md`](sd2-x-a.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TRHistMech.other_end` | 服务端读取的请求与写出的请求起点相同、结束不同，则核心不成立 | 任意读取规则的执行 |
| `TRHistMech.length_unread`、`TRHistMech.pause`、`TRHistMech.radix`、`TRHistMech.coding_unknown` | 内容被当作下一个请求、暂停后继续、长度按八进制读取、编码名称不认识：核心不成立 | 同上 |
| `TRHistMech.over_read`、`TRHistMech.read_short` | 响应读过了下一个响应的开头，或一个响应被读作两个：核心不成立 | 任意事件序列 |
| `TRHistOut.no_reader_differs`、`TRHistOut.no_reader_waits` | 按 `Spec` 的任何宽松程度读出一个请求，得到的都是写出的那个的结束位置 | 任意读取规则的执行 |
| `TRHistOut.one_framing`、`TRHistOut.one_length` | 写出的请求不同时带编码与长度，也不带两个长度 | 同上 |
| `TRHistOut.given_whole`、`TRHistOut.answers_in_turn` | 响应同样如此；服务端按次序作答 | 同上 |
| `TRHistMech.inside`、`TRHistMech.beyond` | 服务端在报文中间结束并从那里开始读下一个请求，或越过报文的结束：核心不成立 | 任意读取规则的执行 |
| `TRHistAny.two_ends`、`TRHistAny.two_in_one` | 写出方与服务端按各自的读法得到不同的结束位置，或一个请求被读作两个：核心不成立 | 任意写出规则与读取规则的执行 |
| `TRHistAnyH2.wrong_length`、`TRHistAnyH2.wrong_coding`、`TRHistAnyH2.too_long`、`TRHistAnyH2.line_in_path` | 从 HTTP/2 帧开始，前端照抄错误的长度、编码或路径：可达，且上游连接的核心不成立 | 具体执行 |
| `TRHistPart.only_line` | 八个历史机制的执行只违反 `k_line`，删去它其余五项都成立 | 具体执行 |
| `TRHistPart.queue_answer` | 服务端把一个请求读成两个，此后客户端得到为别的请求产生的响应：`k_answer` 不成立；`k_line` 同时不成立，其余四项成立（`TRHistPart.queue_line`、`TRHistPart.queue_five`） | 具体执行 |
| `TRHistOrder.credited`、`TRHistOrder.credited_d` | 为一个请求生成的响应归给另一个请求：核心不成立，且按独立定义是归属失步 | 任意执行；响应来源取自生成事件，两端对该请求的起点一致 |
| `TRHistOrder.order_desync` | 打乱响应次序的四个执行可达，是失步，且只违反 `k_answer` | 具体执行，服务端可按任意次序作答 |
| `TRHistOrder.turn_core`、`TRHistOrder.order_fine` | 按次序交付时，无论先处理哪个请求，核心都成立，也没有失步 | 具体执行 |
| `TRHistDesync.two_ends_d`、`TRHistDesync.two_in_one_d`、`TRHistDesync.length_unread_d`、`TRHistDesync.pause_d`、`TRHistDesync.radix_d` | 历史机制使请求的边界不一致：按独立定义是失步 | 任意规则的执行 |
| `TRHistDesync.head_length_d`、`TRHistDesync.interim_open_d`、`TRHistDesync.read_past_d`、`TRHistDesync.second_inside_d` | 历史机制使响应的边界不一致：同上 | 任意事件序列 |
| `TRHistDesync.waits_fine`、`TRHistDesync.view_fine` | 单纯等待、把同样的八位组读成另一个请求：不是失步 | 具体执行 |
| `TRHistDesync.view_d` | 把服务端读到的请求换成方法相同的任何请求，是否失步不变 | 任意事件序列 |
| `TRHistRsp.unframed`、`TRHistRsp.unframed_d` | 网关原样写出的响应被客户端按其字段提前结束，余下的当作下一个响应：核心不成立，且是失步 | 任意事件序列 |
| `TRHistRsp.zero_run`、`TRHistRsp.taken_for_next` | 长度为 0 而内容是另一个响应：标准读取规则下可达，内容被算作第二个请求的响应 | 具体执行，网关不检查分帧字段 |
| `TRNeed.stray_run`、`TRNeed.stray_only`、`TRNeed.stray_desync` | 服务端主动给出的 408 被客户端当作在途请求的响应：标准规则下可达，是归属失步，且只违反 `k_stray` | 具体执行 |
| `TRNeed.out_run`、`TRNeed.out_only`、`TRNeed.out_desync` | 对 CONNECT 的 200 之后只有客户端离开 HTTP：可达，是状态失步，且只违反 `k_out` | 具体执行，服务端可把任何最终响应当作普通响应写出 |
| `TRNeed.life_always` | 单条 HTTP/1.1 连接上 `k_life` 总成立 | 任意规则的执行 |
| `TRNeed.unread_fine`、`TRNeed.open_fine` | 408 到达而尚未被当作响应、两端都离开 HTTP：核心成立，不是失步 | 具体执行 |
| `TRLife.less_order`、`TRLife.less2`、`TRLife.less3` | 六项核心与去掉 `k_life` 的五项等价 | 分别为 HTTP/1.1 的执行（任意规则与次序）、HTTP/2 的任意事件序列、HTTP/3 且客户端读到的帧不为空 |
| `TRLife.life_joined`、`TRLife.life_whole` | 各跳的 `k_life` 成立，则代理组合的整体成立 | 任意两种版本的组合 |
| `TRLife.twice_life` | 脱离执行时，其余五项推不出 `k_life` | 一组抽象事实，不来自任何执行 |
| `TRTwice.five_enough`、`TRHistMade.five_enough_u` | 去掉 `k_life` 的五项成立，就没有失步；不限制一个请求有几个最终响应 | 每个已发生的行为都有相应的声明（`TRTwice.Backed`）；没有逐个证明各协议的提取满足它 |
| `TRFive.five1`、`TRFive.five2`、`TRFive.five3` | 五项成立当且仅当没有失步，失步包括无来源的消费 | 分别为 HTTP/1.1、HTTP/2、HTTP/3 的单条连接；HTTP/1.1 要求规则满足 `TRMade.Plain_`，HTTP/3 要求 `TRExact3.exact3` 的三项前提 |
| `TRFiveVia.six_whole`、`TRFiveVia.six_nine`、`TRFiveVia.six_made` | 代理组合上，五项核心与加上 `Life` 的六项等价 | 每条连接上 `k_line` 推出 `Life`；九种版本组合（HTTP/3 一侧要求读到的帧不为空）与按任意次序作答的上游 |
| `TRFiveDomain.told_exact`、`TRFiveDomain.each_needed` | 五项核心成立当且仅当没有失步；对每一项都有一个执行，独立定义判为失步，且仅违反这一项 | 同一个执行域：HTTP/1.1 代理，上游的规则、配置与次序固定，代理怎样转交不作限制；来源取自生成事件，计入边界承诺 |
| `TRFiveDomain.proxy_in` | 对指定的客户端与服务端配置，HF 标准的 HTTP/1.1 代理执行都可嵌入上述执行域，八位组与各报文的来源不变 | 下游 `cl2`、`px`，上游 `cx`、`origin2`；没有覆盖任意配置 |
| `TRHistMade.made_alone`、`TRHistMade.made_fine` | PH-42 的四个执行在正式的来源提取上是失步，仅违反 `k_answer`；三个对照没有失步 | 具体执行 |
| `TRHistMade.all_sourced`、`TRHistMade.order_u_same` | HTTP/1.1 连接上没有无来源的单位，所以 D(e) 的修订不改变那里的判定 | 读取规则满足 `Solid`，写出的报文不为空 |
| `TRTwice.twice_calm` | 一个请求有两个最终响应、两端完全一致：`k_life` 不成立，其余五项成立，没有失步 | 一组具体的事实与行为，不来自现有的执行 |
| `TRRelock.relock_line`、`TRRelock.relock_answer`、`TRRelock.relock_stray`、`TRRelock.relock_out` | 加上服务端的边界承诺之后，四个见证仍各自仅违反一项 | 任意读取规则；后三个的执行里没有承诺 |
| `TRHistOrder.no_judge_once` | 两个执行使用同一条次序规则，事件与终态也相同，仍然一个是失步、另一个不是 | 规则为每个请求至多回答一次；判定可以是任意命题 |
| `TRHistSame.same_length`、`TRHistSame.same_pieces`、`TRHistSame.same_trailer`、`TRHistSame.same_head` | 与失步执行相同的客户端与八位组，由读法一致的服务端读取：可达，核心成立，没有失步 | 具体执行，到服务端取走请求为止 |
| `TRHistSame.settled_fine` | 服务端取走的都是请求的开头、当作整条的正是整个请求，则核心成立且没有失步 | 只写出并取走过请求的事件序列 |
| `TRHistCover.meant_split`、`TRHistCover.meant_short`、`TRHistCover.meant_pieces`、`TRHistCover.meant_long`、`TRHistCover.late_answer` | 其余六个触发报文不合规的单元的对照：可达，核心成立，没有失步，加上边界承诺后也如此 | 具体执行；前四个的服务端按写出方的方式确定结束位置，只是逻辑上的对照 |
| `TRHistCover.cover_core`、`TRHistCover.cover_calm` | 在 `Like` 规定的事件结构、分段长度及服务端请求边界不变时，替换请求内容不改变 `Core (Wire t)` 与 `Desync (deeds1 t)` 的判定 | HTTP/1.1 单条连接，满足 `Like` 的两个事件序列；不包括带边界承诺的 `deeds_` |
| `TRHistOrder.source_kept` | 每个写出的响应都保留一条来源事实，包括请求正文读完之前给出的响应 | 任意规则与任意次序的执行 |
| `TRHistOrder.same_seen`、`TRHistOrder.no_judge` | 两端事件与终态相同的两个执行，一个是归属失步，另一个不是；只看这些的判定不可能对全部执行正确 | 具体执行；判定可以是任意命题 |
| `TRHistView.view_sound` | 把服务端读到的请求换成方法相同的任何请求，核心成立与否不变 | 任意事件序列 |
| `TRHistEx.view_core` | 服务端把同样的八位组读成另一个 GET 请求并作答，核心成立 | 具体执行，任意的另一个请求 |
| `TRHistEx.waits_core` | 服务端读到长度并等待内容，而报文已经结束，核心成立；单纯等待不算失步 | 具体执行 |
| `TRHistH2.h2_zero` | HTTP/2 客户端、合规降级、忽略长度的后端：可达，且上游连接的核心不成立 | 具体执行 |

## HTTP/3 两端合规推出 QPACK 解释一致 HF-X-VII（HFX61–HFX70）

见 [`hf-x-vii-v1.md`](hf-x-vii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXH3Joint.jinv_run` | 一个 QPACK 方向的联合不变式 `JInv` 在执行的每一步保持 | `XRun`，写方 `Out`、读方 `In_` 容量相同，另一方向两端合规，`Final` |
| `HFXH3Joint.count_window` | `CountWindow` 成立 | 同上 |
| `HFXH3Joint.consistent_independent` | `Consistent3` 成立，不再以 `CountWindow` 为前提 | 同上 |
| `HFXH3JointEx.final_needed` | 读方放弃流后再读时，满足 `consistent_settled` 其余全部前提的执行交付另一个字段 | 实例 |
| `HFXH3Cap.capacity_agrees` | 写方采用的最大容量等于读方在 SETTINGS 中宣告的值 | 另一方向两端合规 |
| `HFXH3Cap.consistent_settled`、`HFXH3Cap.consistent_both` | 容量各自由执行中的 SETTINGS 绑定时，一个方向或两个方向都解释一致 | `Announces`、`Adopts`、`Final` |
| `HFXH3Cap.remembered_agrees` | 0-RTT 中，服务器履行 §3.2.3 的义务时，记住的非零容量等于宣告的容量 | 显式前提 `Remembered` |

## 语义适用性审查 QA

见 [`qa-i.md`](qa-i.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `QAFrame.takes_whole`、`QAFrame.never_misframed` | 服务端取走的每个请求恰好是客户端同一序号的请求的全部八位组 | HF-X 任意 HTTP/1.1 连接执行，任意配置 |
| `QAFrame.no_cover`、`QAFrame.no_program` | 读错边界的执行没有保留这一事实的 HF-X 历史，换代理程序也没有 | 同上 |
| `QAFinal.final_once` | 每个请求至多生成一条最终响应 | HF-X 任意 HTTP/1.1 连接执行 |
| `QAStage.body_atomic` | 读完头部之后，读取位置只随取走整个请求而改变 | 同上 |
| `QAStage.arrival_no_take` | 把已到达的内容当作部分读取会误判协议允许的执行 | 具体执行 |
| `QASound.safe_sound`、`QASound.safe_prefixes` | 观察判为 Safe 时，此刻与此前都没有错误交付 | 两跳 HTTP/1.1，任意代理程序、任意交错 |
| `QABlind.no_judge` | 没有关于两跳观察的判定等价于错误交付 | 具体执行 |
| `QABlind.viol_early`、`QABlind.viol_undone` | `Viol` 可以早于任何写出，也可以在后续执行中不再成立 | 具体执行，HCC-X v0.1 |
| `QASync.six_settled` | `Sync2` 的六项由执行决定，其中五项恒成立（`QASync.five_free`） | SD-TR 首轮两跳域 |
| `QARead.run_std` | 读取规则取标准值时，参数化执行与 HF-X 的执行相同，不多也不少 | HTTP/1.1 单条连接，任意配置 |
| `QARead.every_rule` | 对最宽的规则成立，等价于对每个规则成立 | 同上 |
| `QAKeep.octet_origin`、`QAKeep.span_once`、`QAKeep.gens_key`、`QAKeep.one_final` | 八位组来源唯一且先写后到，不被读两次；响应实例唯一；每个条目至多一条最终响应 | 任意读取规则 |
| `QADiffer.off_shown`、`QADiffer.cut_shown` | 长度取错时有边界读错的执行，HF-X 没有这条执行 | 抽象规则 |
| `QADiffer.framed_core`、`QADiffer.framed_core2` | 边界没有读错，当且仅当 SD-TR 的 `Core`（或不含代理提交的 `Core2`）成立 | `TRCut` 的系统，执行与历史走到同一处 |
| `QAPair.qa_pair_std` | 两侧取标准规则时，代理的参数化执行与 `HFXProxy.PRun` 相同 | 两跳 HTTP/1.1，任意代理程序、任意交错 |
| `QAPair.qa_pair_down`、`QAPair.qa_pair_up` | 每条连接的投影是它自己规则下的合法执行 | 任意两个请求读取规则 |
| `QAPair.traced` | 给出的响应可以追溯到上游的请求与它的来源登记 | 同上 |
| `QABound.look_enough` | 观察相同，则边界事实的成立与否相同，前缀也包括在内 | 同上 |
| `QABound.cuts_std` | HF-X 的代理执行中，每条连接的请求边界都正确 | 两跳 HTTP/1.1 |
| `QATold.boundary_events`、`QATold.boundary_all` | 对应的历史满足 `Boundary`，当且仅当每条连接的请求边界都正确 | 规则取走非空内容（`QABound.Solid`） |
| `QAPairEx.both_sides` | 下游、上游、双方的长度偏差都有组合执行，各自只影响所在的连接 | 抽象规则，具体代理程序 |
| `QAPairEx.read_otherwise` | 边界与八位组来源都正确，读到的请求仍可以不同 | 具体执行，抽象规则 |
| `QARefuse.framed_cutting` | SD 的边界条件等价于 QA 的边界条件加上“拒绝都放在请求起点且不越界” | `Solid` 且 `TRLine.Orderly` 的规则 |
| `QARefuse.turned_std`、`QARefuse.refused_twice` | 标准规则下拒绝总是放对；放宽规则后两种记法的结论可以不同 | HF-X 任意执行；具体执行，抽象规则 |
| `QARecv.recv_hf`、`QARecv.any_end` | 响应读取规则取标准值时与 HF-X 相同；HF 能读出响应的地方，换一个规则可以在已到达内容的任何别处结束，`TREnd.BadEnd` 成立 | HTTP/1.1 单条连接；抽象规则 |
| `QAPace.pace_octets`、`QAPace.any_hand` | 服务端停在请求中间时，越过的内容是客户端写出的那个请求的开头；其中任何已到达的位置都可达 | HF-X 任意执行加进度步骤 |
| `DeltaPart.part_run` | 一串已完成且保持连接的往返，加上下一个请求的任意开头，有 HF-X 代理执行与读取进度，观察恰好如此 | 不涉及实现；两侧角色愿意保持连接 |
| `DeltaAwait.await_cover` | IV-X 的这类状态有一条 HF-X 加差分的执行，两跳观察与它的完全相等 | `HccTwoFirst.Env2`；前面的往返都已完成（`DeltaCover.Rested`），连接仍打开（`DeltaAwait.Open`），客户端恰好多开始一个请求 |
| `DeltaLead.lead` | 写出、到达、取走、是否过了头部、位置这五个计数只要不倒退，一条带进度的执行就能延伸到后一组计数 | 不涉及实现；请求都能保持连接 |
| `DeltaLead.own_down` | 只含请求方向事件的 HF-X 执行满足 SD-2.0 的三个单连接条件 | 同上 |
| `DeltaBack.straight_back` | 满足差分条款 `Straight` 的代理执行满足 SD-2.0 的归还条件 `TRPairs.GivenBack` | HF-X 代理执行，任意代理程序 |
| `DeltaFollow.follow_on`、`DeltaFollow.follow_shows` | 实现继续运行时，同一条执行延伸到后一状态；写出、到达、已读请求与正在读的位置都等于 HAProxy 自己的计数 | `HccTwoFirst.Env2`，客户端只写所给的请求；不要求静止 |
| `DeltaFollow.hap_cuts`、`DeltaFollow.hap_keeps` | HAProxy 读走的每一段，内容等于客户端某个请求的内容（不说序号相同），正在读的一段是某个请求的开头；已读的分界以后不变 | 同上 |
## SD-2.1-A：HTTP/3 响应的来源与使用

见 [`sd2-1-a.md`](sd2-1-a.md)。

- `TRMade3.plus_exact`：增强提取下，五项核心成立当且仅当没有冻结定义的失步。
- `TRMade3.desync_is`、`TRMade3.sound_verdict`：该失步由连接上的失步与 `TRMade3.Astray` 组成；两端读法一致时只剩后者。
- `TRMade3.facts_keep`、`TRMade3Ex.frozen_facts_lose`：增强提取保留 `Astray`，冻结提取不保留。
- `TRMade3.same_rule`、`TRMade3.own_fine`：新旧提取判定相同的充分条件。
- `TRMade3.start_enough`、`TRMade3Ex.parts_start`：按消息起点登记来源何时足够，以及不够的见证。
- `TRMade3.settled_enough`、`TRMade3Ex.early_open`：来源须有证据时，核心成立何时能说明没有错用。

## HF-X 收尾与接口冻结 HF-X-VIII（HFX71–HFX80）

见 [`hf-x-viii-v1.md`](hf-x-viii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXH3Static.static_consistent` | 容量为 0 的写方与任意容量的合规读方解释一致 | `XRun`、`Out`（容量 0）、`In_` |
| `HFXH3Static.before_instructions`、`HFXH3Static.static_phase` | 写方第一条指令之前等同容量 0，这段执行解释一致 | 两端各自合规 |
| `HFXH3Static.static_lifts` | 容量为 0 的写方也扮演任意容量的 `Out` | 无 |
| `HFXConform.h2_both` | HTTP/2 两个方向都解释一致 | 两端 `H2Conforms` |
| `HFXConform.h3_both`、`HFXConform.h3_origin` | HTTP/3 两个方向都解释一致；交付的字段写在交付之前 | 两端 `H3Conforms`（弱于 RFC 对阻塞流的要求，合规请用 `HFXBudget.H3Budgeted`） |
| `HFXConform.agree_without_delivery` | 解释一致而尚未交付任何字段的执行前缀 | 实例；不涉及最终交付 |
## SD-2.1-B1：HTTP/2 响应的来源与使用

见 [`sd2-1-b1.md`](sd2-1-b1.md)。

- `TRSpots.spots_core`、`TRSpots.spots_desync`：任意连接的事实加上逐八位组的来源与使用之后，冻结核心与冻结失步定义仍等价；与协议版本无关。
- `TRMade2.plus_exact`、`TRMade2.sound_verdict`：HTTP/2 的任意执行；两端的帧一致时只剩 `TRMade2.Astray`。
- `TRMade2.lift_run`、`TRMade2.either_way`：每条连接都能配上任意来源；只换来源登记，归属就可以由对变错。
- `TRMade2.uncrossed`、`TRMade2.strict_exact`：流身份与来源、使用的关系；把流当作归属声明是可选的加强性质，仍是同样的五项核心。
- `TRTurn2.behaves_turn`、`TRMade2Ex.conform_quiet`：按规则运行的服务器不会在读到请求之前作答；两端按规则运行时，SD 2.0 总判为没有失步。
- `TRMade2.same_rule`、`TRMade2.own_fine`：新旧提取判定相同的充分条件。

## 对称的上游执行语义与接收方结束事件 HF-X-IX（HFX81–HFX92）

见 [`hf-x-ix-v1.md`](hf-x-ix-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXBack.down_part`、`HFXBack.up_part`、`HFXBack.erase_b`、`HFXBack.lift_b` | 每条连接上的部分是该连接的执行；去掉代理动作得到连接的交错执行，反过来都能补上历史 | 无 |
| `HFXBack.sends_asked`、`HFXBack.gives_put` | 来源记录与上游开始的请求、下游生成的响应逐项同序相同 | 无 |
| `HFXBack.send_once`、`HFXBack.one_source`、`HFXBack.made_of_one` | 上游一个位置只有一条记录、一个来源 | `Once`；三个实例由 `HFXBackH1.h1_once`、`HFXBackH2.h2_once`、`HFXBackH3.h3_once` 给出 |
| `HFXBack.hold_before`、`HFXBack.pick_before`、`HFXBack.send_before`、`HFXBack.give_before`、`HFXBack.records_stay` | 记录所指的事情在它之前发生；执行继续时记录只增加 | 无 |
| `HFXBack.down_alone`、`HFXBack.up_alone`、`HFXBack.up_goes` | 任一侧可以单独继续，另一侧不变 | 无 |
| `HFXBackH1.into_b`、`HFXBackH1.out_of_b`、`HFXBackH1.there_and_back`、`HFXBackH1.back_and_there` | HTTP/1.1 上游的合并执行与 `HFXProxy.PRun` 一一对应 | 无 |
| `HFXBackH2.shown2_said`、`HFXBackH2.shown2_asked` | 看到的响应是对端在同一条流上所说消息的开头，标为完整时就是整条；那条流上开始过请求 | 无；`WRun` 要求读方与说方对同一帧理解相同 |
| `HFXBackH3.shown3_said` | 看到的响应从对端所写响应的同一位置开始，内容是它的开头 | 响应方向 `Consistent3`，对端写出的单元非空 |
| `HFXBackEx.h2_whole`、`HFXBackEx.h3_whole`、`HFXBackEx.h3_wrong`、`HFXBackEx.any_wires` | 正确与错配的执行在两侧连接上的事件相同 | 实例 |
| `HFXBackEx.h2_reset`、`HFXBackEx.reset_never`、`HFXBackEx.client_gone` | 上游或下游的流单独被重置，另一侧照常继续 | 实例 |
| `HFXH3End.crun_x`、`HFXH3End.xrun_c`、`HFXH3End.end_anywhere`、`HFXH3End.done_anywhere` | 加入得知结束与宣告完整两个事件，对 `XRun` 双向保守；条件成立时可在任何时刻插入 | 无 |
| `HFXH3End.end_grounds` | 得知结束之后，对端已结束且全部字节已读完，一直成立 | 无 |
| `HFXBackH3Done.whole_declared`、`HFXBackH3Done.prompted_shown` | 完整的最终响应都经代理宣告；先得知结束再宣告时，看到的响应与按传输事实判断的一致 | 后者需要 `Prompted` |
| `HFXBackH3Done.too_soon`、`HFXBackH3Done.cut_short` | 服务器尚未结束流，代理就把响应当作完整的取用；之后服务器可以再写出正文 | 实例，代理不满足 `Prompted` |
| `HFXBackH3Done.all_shown`、`HFXBackH3Done.all_most`、`HFXBackH3Done.some_left` | 看到的内容覆盖全部已解码位置是更强的性质；只采用一部分时，看到的是覆盖全部时的开头；两者有区别 | `all_most` 需要同一字段段没有两种解码结果；`some_left` 为实例 |
| `HFXBackH3Done.all_faithful` | 采用的值有依据、位置全部覆盖时，每个实际解码结果都被如实反映 | 同一位置没有互相矛盾的解码结果 |
| `HXBackSpan.shown_span`、`HXBackSpan.shown_claim`、`HXBackSpan.declared_claim` | 代理取用的 HTTP/3 响应对应 SD-TR 中起点相同的响应区间与声明，宣告完整的对应完整声明 | 无 |
| `HXBackSpan.span_shown`、`HXBackSpan.content_first` | 反过来，SD-TR 的区间要么是一条响应，要么由正文帧开始；后一种情形可以发生 | 后者为实例 |
| `HFXBackEx.unasked`、`HFXBackEx.misplaced` | HTTP/3 服务器可以在没有请求的流上写响应；读方切帧错误时响应的位置可以不对 | 实例，说明上面两条的条件 |
### `theories/HSDOne.v`

`events`、`std_run`、`one_shape`、`Src1`、`Desync1`、`one_core`、`one_sourced`、`one_asked`、`desync1_is`、`run_core`、`rfc_core`、`both_core`、`keep_core`、`should_core`。
## SD-2.1-B2：响应来源跨代理的保持

见 [`sd2-1-b2.md`](sd2-1-b2.md)。

- `TRMade1.plus_exact`、`TRMade1.desync_is`、`TRMade1.either_way`：HTTP/1.1 上逐八位组的来源与使用；只换来源登记，归属就可以由对变错。
- `TRRelay.relay_exact`、`TRRelay.relay_is`：代理两侧的核心与失步等价；失步是某条连接自己的失步，或取材错误。
- `TRRelay.chain_right`、`TRRelay.chain_there`：没有失步时，已有的来源与取材记录指向正确的客户端请求，并且不取自已知没有来源的内容；不推出来源存在。
- `TRRelay.detour_seen`：两个错误不会相互抵消。
- `TRRelay.lent_same`：带授权的失步就是未授权取材的失步。
- `TRRelay.starts_enough`、`TRPassEx.tail_lost`：按响应起点判断何时足够，以及不够的见证。
- `TRPass.lift_pair`、`TRPass.turns_right`：HF 的代理执行可配任意来源；实现方要证明的义务。
- `TRPassEx.no_wire_judge`：只看各条连接的任何判定都不能代替来源记录。

## HF-X 补充：可替换的请求写出规则（G1，HFX93–HFX98）

见 [`hf-x-g1.md`](hf-x-g1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HXWrite.write_std`、`HXWrite.write_hf` | 取合规规则时与 `QARecv.RRun` 相同；三条规则都取标准值时与 `HFXRun.XRun` 相同 | 无 |
| `HXWrite.write_back`、`HXWrite.write_back_hf` | 一条执行属于原来的执行，当且仅当其中开始的每个请求都写得合规 | 无 |
| `HXWrite.write_more`、`HXWrite.write_any` | 规则放宽，执行只增不减 | 无 |
| `HXWrite.begun_ruled`、`HXWrite.writes`、`HXWrite.write_arrives`、`HXWrite.writes_one` | 开始的请求都满足规则；规则允许的都写得出，任意开头都可以已到达 | 后三条要求请求不声明关闭，并满足持久连接的要求 |
| `HXWrite.write_octets`、`HXWrite.write_lies`、`HXWrite.write_one`、`HXWrite.write_overs`、`HXWrite.write_nums` | 任意规则下仍成立的八位组、消息布局、处理次序与编号 | 无 |
| `HXWrite.written_std`、`HXWrite.written_hf`、`HXWrite.written_back`、`HXWrite.written_sent`、`HXWrite.written_send` | 任意前端的代理上，同样的对应、来源与可达性 | 无；`written_send` 要求上游连接空闲 |
| `HXWriteEx.take_apart` | 服务器读到的结束位置与写出方不同，则 `TRCommon.Core` 不成立 | 任意三条规则 |
| `HXWriteEx.beyond`、`HXWriteEx.any_take`、`HXWriteEx.one_for_two` | 不合规写法可达且原来写不出；两端的结束位置可以任意组合；一个请求被标准的服务器读成两个 | 请求不声明关闭，并满足持久连接的要求 |
### `theories/HSDIdle.v`

`rfc_path`、`stray_xrun`、`stray_jrun`、`stray_both`、`stray_rfc`、`stray_desync1`、`stray_not_core`、`idle_verdict`。
## SD-2.1-C：三种版本统一接口与九种代理组合

见 [`sd2-1-c.md`](sd2-1-c.md)。

- `TRLink.link_exact`、`TRLinks.nine_exact`：任意两种连接之间的代理执行，以及三种版本的九种组合，核心成立当且仅当没有失步。
- `TRLink.link_source`、`TRLink.no_record_no_word`：记录齐全时来源存在且正确；没有记录时什么也不能判出。
- `TRLink.link_all`：各条连接的执行按任何次序交织，都包括在内。
- `TRLink.desync_stays`、`TRLink.link_settled`：前缀保持。
- `TRLinkNine.nine_seen`、`TRLinkNine.nine_unseen`：每种组合上的七种执行；只看连接的判定不能代替来源记录。
- `TRLinkOld.old_kept`、`TRLinkOld.new_only`、`TRLinkOld.nine_old`：与 SD 2.0 的差别只在来源与使用；裁决相同的条件。
- `TRLinkHist.past_stands`、`TRLinkHist.foreign`、`TRLinkHist.controls_stand`、`TRLinkHist.view_stands`、`TRLinkFree.past_linked`：历史失步与对照。
- `TRLinkNeed.each_needed_on`、`TRLinkNeed.none_spared_on`：五项核心缺一不可。
- `TRLinkDuty.duties_exact`、`TRLinkDuty.spans_enough`、`TRLinkDuty.lent_is_on`：实现方的义务；来源可按区间登记；授权是输入。

## HF-X 补充：响应写出、边界承诺与最终性（G3、G5、G6，HFX99–HFX108、HFX118–HFX119）

见 [`hf-x-g356.md`](hf-x-g356.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HXReply.gstep_std`、`HXReply.reply_std`、`HXReply.reply_hf` | 响应写出与最终性规则取标准值时与 `HXWrite.WRun` 相同；五条规则都取标准值时与 `HFXRun.XRun` 相同 | 无 |
| `HXReply.reply_more`、`HXReply.reply_gany` | 规则放宽，执行只增不减 | 无 |
| `HXReply.reply_any` | 规则允许的任何响应都可以给出，并可只写出任意前缀 | 轮到服务器回答，且没有未写完的内容 |
| `HXReply.reply_octets`、`HXReply.reply_lies`、`HXReply.reply_one`、`HXReply.reply_before`、`HXReply.reply_overs`、`HXReply.reply_nums`、`HXReply.reply_keys` | 任意规则下仍成立的八位组、消息布局、处理次序与编号 | 无 |
| `HXReply.finals_in_turn`、`HXReply.dones_in_turn` | 每个请求在客户端至多结束一次，在服务器至多结算一次，并按请求次序 | 无 |
| `HXReply.final_by_status` | 标准规则下，客户端的判断由状态码与升级请求决定 | 最终性规则取标准值 |
| `HXPledge.hrun_strip`、`HXPledge.strip_lift`、`HXPledge.head_any`、`HXPledge.hrun_hf`、`HXPledge.hf_hrun` | 加入“客户端读到响应头部”的事件与服务器对提前响应的认定，对原执行双向保守 | 反方向要求规则对每个响应至少允许一种认定 |
| `HXPledge.exec_hf`、`HXPledge.head_matters` | 规则、配置与事件一起保存的执行；头部规则影响读取方的承诺 | 无 |
| `HXFinal.final_given`、`HXFinal.final_kept`、`HXFinal.final_or_done` | 服务器认定为最终的响应确已给出，认定保留 | 无 |
| `HXFinal.final_pre`、`HXFinal.final_vdone`、`HXFinal.settled_final` | 服务器的最终响应与原有 `pre_final`、`vdone` 一致；已结算的必有最终响应 | 提前响应的认定取标准值；后两条还要求响应写出取标准值 |
| `HXFinalEx.early_agreed` | 提前给出最终响应时，双方认定一致，而服务器尚未结算 | 全部标准规则的实例 |
| `HXFinalEx.each_says`、`HXFinalEx.client_alone`、`HXFinalEx.server_alone` | 同一响应、相同边界，双方对最终性的认定可以不同 | 放宽的规则，响应非空 |
| `HXPledge.sender_kept`、`HXPledge.sender_one`、`HXPledge.sender_alone` | 发送方的承诺保留、唯一，其他消息不占用这段位置 | 无 |
| `HXPledge.pledged_kept`、`HXPledge.pledged_one`、`HXPledge.pledged_binds` | 读取方的承诺形成后保留、唯一，并约束以后的取走 | 无 |
| `HXPledge.server_settled`、`HXPledge.client_settled` | 读取规则已确定长度时，以后只能在该处结束 | 规则在当前状态确定长度 |
| `HXPledgeEx.two_pledges`、`HXPledgeEx.two_pledges_back` | 两方承诺的边界可以不同 | 实例，请求不声明关闭并满足持久连接的要求 |
### `theories/HSXPipe.v`

`two_run`、`two_out`、`two_said`、`two_cmeth`、`two_dirq_same`、`two_dirr_same`、`two_hq_bw`、`two_hr_bw`、`two_tabs`、`two_keys`、`two_keys_r`、`two_dirq_normal`、`two_dirr_normal`、`two_sp_q`、`two_sp_qr`、`two_sp_r`、`two_sp_rr`、`two_xf_wf`、`two_xf_normal`、`two_xf_safe`、`two_xf_not_viol`、`two_xf_not_gap`、`two_jrun`、`two_srv_reads`、`two_read_spans`、`two_buffers`。
### `theories/HSDTwo.v`

`h2_core`、`h2_unsourced_written`。

## HF-X 补充：QPACK 阻塞流上限与 SETTINGS 绑定（HS-F333，HFX109–HFX112）

见 [`hf-x-f333.md`](hf-x-f333.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXBudget.budgeted_conforms` | 加强条件推出 `HFXConform.H3Conforms` | 无 |
| `HFXBudget.budgeted_both`、`HFXBudget.limits_agree` | 两个方向都解释一致；两端所用的容量与阻塞流上限相同 | 两端 `H3Budgeted` 与 `XRun` |
| `HFXBudget.omitted_is_zero` | SETTINGS 没有写标识 7 时，宣告的上限是 0 | 无 |
| `HFXBudget.writer_bounded`、`HFXBudget.reader_bounded` | 可能阻塞与实际阻塞的流数始终不超过上限 | 一端按规则编码或解码 |
| `HFXBudget.no_budget_no_block`、`HFXBudget.no_allowance_no_wait` | 上限为 0 时，字段段不引用动态表条目 | 还没有读到反馈，或还没有读到编码器指令 |
| `HFXBudgetEx.good_client_budgeted`、`HFXBudgetEx.good_server_budgeted` | 有使用动态表的执行满足加强条件 | 实例 |
| `HFXBudgetEx.old_condition_is_weaker` | 有执行满足 `H3Conforms`，而取任何数都不满足加强条件 | 实例 |
| `HFXBudgetEx.early_static_needed` | 两条事件相同、只有次序不同的执行：其余义务以同样的数都成立，只有 `EarlyStatic` 在一条中成立、在另一条中不成立（HFX129） | 实例 |
### `theories/HSDIdle2.v`

`fine_u`、`why_len`、`late2_text`、`idle2_run`、`idle2_xrun`、`idle2_jrun`、`idle2_no_refusal`、`idle2_both`、`idle2_rfc`、`idle2_desync`、`idle2_desync1`、`idle2_not_core`、`idle2_unread`、`idle2_fields`、`idle2_verdict`。

## HF-X 补充：响应为谁生成、按什么次序写出、归给谁（G4，HFX113–HFX117）

见 [`hf-x-g4.md`](hf-x-g4.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HXOrder.order_std`、`HXOrder.std_order` | 取标准次序时与 `HXPledge.HRun` 双向相同 | 次序规则取 `in_order` |
| `HXOrder.plain_run`、`HXOrder.order_more` | 去掉来源后是放宽响应内容条件的 `HRun` 执行；规则放宽，执行只增不减 | 无 |
| `HXOrder.made_once`、`HXOrder.source_once`、`HXOrder.source_some`、`HXOrder.source_stays` | 写出的每个响应恰有一个来源，执行延长时不变 | 无 |
| `HXOrder.source_asked`、`HXOrder.idle_no_source` | 来源标记与日志项一致，包括协议切换；不涉及请求的日志项不作为来源 | 后一条排除提前响应 |
| `HXOrder.made_before`、`HXOrder.one_place` | 写出之前已为已取走的请求生成；一个八位组只属于一个响应 | 无 |
| `HXOrder.in_order_turn`、`HXOrder.once_each` | 标准次序下来源就是写出的次序；`each_once` 下每个请求至多回答一次 | 相应的次序规则 |
| `HXOrderEx.straight_story`、`HXOrderEx.ahead_story`、`HXOrderEx.crossed_story`、`HXOrderEx.crossed_half_story`、`HXOrderEx.alike_story`、`HXOrderEx.cuts_agree` | 对照执行中每条响应的来源与归属；两端的请求边界一致 | 实例 |
| `HXOrder.final_for_some`、`HXOrder.in_order_final` | 服务器给出的最终响应是为哪个请求；标准次序下与 `HXFinal.Server_final` 相同 | 后一条要求次序规则取 `in_order` |
| `HXOrder.as_exec_runs` | 完整保存的执行 `HXOrder.oexec` 去掉来源后是 `HXPledge.exec` 的执行 | 无 |
| `HXOrderEx.idle_switch_run`、`HXOrderEx.idle_switch_source` | 用协议切换回答空闲超时的执行，其响应没有请求来源 | 放宽的规则 |
| `HXOrderEx.crossed_final` | 客户端已结束第一个请求，而服务器只为第二个请求给出过最终响应 | 实例 |
| `HXOrderEx.no_look`、`HXOrderEx.only_free` | 连接上的事件不能确定来源；错序执行在标准次序下不可达 | 实例 |
### `theories/HSDInterp.v`

`stepok_snoc`、`stepok_less`、`trace_path`、`trace_exec`、`trace_both`、`path_trace`、`exec_trace`、`both_trace`、`xstep_log`、`xrun_refusal`、`client_local`、`cview_client`、`admit_lax`、`admit_mono`、`admit_level`、`safe_down`、`counter_up`、`safe_counter`、`stray_server_at`、`stray_client_at`、`stray_admit`、`stray_counter`、`unread_admit`、`unread_no_desync1`、`unread_server`、`decided_strict`、`normal_run`、`normal_admit`、`all_inhabited`、`all_arrived`、`first_all`、`first_zero`、`zero_idled`、`idled_zero`、`zadmit_mono`、`zadmit_any`、`admit_zero`、`zsafe_strict`、`zall_inhabited`、`stray_zero`、`stray_zadmit`、`stray_zcounter`。

## HF-X 补充：响应增量生成语义（G9，HFX120–HFX128、HFX132–HFX134）

见 [`hf-x-g9.md`](hf-x-g9.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HXGrow.grow_embed`、`HXGrow.grow_hf`、`HXGrow.answer_in_steps` | 原有执行可嵌入；一次给出的响应等于开始、任意切分地增加、结束 | 最后一条要求响应文本是头部加正文 |
| `HXGrow.grow_whole`、`HXGrow.grow_hf_back` | 对应到规则与终态相同的原执行，标准规则下是 `HFXRun.XRun` | 没有未完成或已中止的响应 |
| `HXGrow.grow_back` | 对每一个能完成它的正文，都有一条对应的原执行 | 无 |
| `HXGrow.grow_written`、`HXGrow.written_generated` | 写出的内容是已生成内容的前缀 | 无 |
| `HXGrowStd.any_length`、`HXGrowStd.any_close` | 一种正文能完成响应，则任何等长的正文（以关闭结束时任何正文）也能 | 响应写出规则取标准值，没有 `Transfer-Encoding`；后者还要求没有 `Content-Length` |
| `HXGrowFact.open_from`、`HXGrowFact.finish_from`、`HXGrowFact.goes_on` | 只追加，已生成的部分不变 | 无 |
| `HXGrowFact.start_once`、`HXGrowFact.end_once`、`HXGrowFact.not_both`、`HXGrowFact.fate` | 响应编号唯一；仍在生成、已中止、已结束三者之一 | 无 |
| `HXGrowFact.all_futures`、`HXGrowFact.two_futures` | 同一条执行可以继续到每一种能完成响应的正文，并全部写出 | 响应仍在生成 |
| `HXGrowFact.whole_fixed` | 一次给出全文的执行中，下一个八位组在一切后续中相同 | 有内容待写 |
| `HXGrowFact.stopped_stays`、`HXGrowFact.never_whole`、`HXGrowFact.cut_stays` | 中止后不再生成；定长响应中止后永远写不满；提前关闭后不再生成也不再写出 | 无 |
| `HXGrowFact.frame_kept`、`HXGrowFact.frame_finish`、`HXGrowFact.frame_sender` | 发送方在正文生成之前就确定结束位置，与 `HXPledge.Sender_pledge` 对应 | 无正文或定长，已写出至少一个八位组 |
| `HXGrowFact.ipledged_kept`、`HXGrowFact.ipledged_one`、`HXGrowFact.iserver_settled`、`HXGrowFact.iclient_settled` | 读取方的承诺保留、唯一；读取规则已确定长度时只能在该处结束 | 后两条要求规则在当前状态确定长度 |
| `HXGrowFact.open_not_final`、`HXGrowFact.final_whole`、`HXGrowFact.grown_vdone` | 未完成的响应没有给出最终响应；其余情形与 `HXFinal.Server_final`、`vdone` 一致 | 后两条要求没有未完成或已中止的响应；最后一条要求标准规则 |
| `HXGrowEx.open_to_all`、`HXGrowEx.or_given_up`、`HXGrowEx.not_at_once` | 同一条写到一半的执行，可以以任何两个字节结束，也可以中止；一次给出全文的执行不能 | 全部标准规则的实例 |
| `HXGrowEx.close_alike` | 以关闭结束的响应，结束与中止在连接上相同 | 任意规则 |
| `HXGrowFrame.agree_one`、`HXGrowFrame.length_not_close`、`HXGrowFrame.length_agrees` | 与响应字段一致的定界标签至多一个；有 `Content-Length` 时不是以关闭结束 | 后两条要求没有 `Transfer-Encoding`；最后一条还要求该方法与状态码下有正文 |
| `HXGrowFrame.right_label`、`HXGrowFrame.right_steps` | 标准规则允许的响应都有一致的标签；一次给出的响应可以用它逐步生成 | 响应规则取标准值；响应不是分块编码 |
| `HXGrowFrame.right_octets`、`HXGrowFrame.finish_octets`、`HXGrowFrame.no_false_close` | 标签一致时，它就是八位组实际结束的方式 | 前两条要求响应规则取标准值；后两条要求执行属于 `SRun` |
| `HXGrowFrame.seen_length`、`HXGrowFrame.seen_close`、`HXGrowFrame.finish_unseen` | 已生成、已写出、对端已看到结束三者的关系 | 无 |
| `HXGrowFrameEx.closing_run`、`HXGrowFrameEx.closing_only`、`HXGrowFrameEx.mislabelled` | 定长响应发送后关闭，标签仍是定长；误标的执行不属于 `SRun` | 全部标准规则的实例 |
### `theories/HSDClose.v`

`closed_run`、`idle2_open`、`closed_shut`、`closed_end`、`closed_no_refusal`、`closed_trace`、`closed_both`、`closed_rfc`、`closed_desync`、`closed_desync1`、`closed_not_core`、`closed_answers`、`closed_zero`、`closed_not_client`、`closed_zadmit`、`closed_zcounter`、`closed_verdict`。

## HF-X 补充：读取方承诺的对应（HF-F336、HF-F340，HFX130–HFX131）

见 [`hf-x-f336.md`](hf-x-f336.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HXPledgeTR.pledge_tr` | HF 的读取方承诺推出 SD-TR 的 `Held_here` | 请求方向；其余四条规则取标准值；服务器规则满足 `QABound.Solid` |
| `HXPledgeTR.tr_pledge`、`HXPledgeTR.pledge_iff`、`HXPledgeTR.pledge_hf` | 反方向与等价 | 同上，且服务器正在读请求正文 |
| `HXPledgeTR.firm_iff`、`HXPledgeTR.firm_tr` | 对一切客户端成立的承诺与 SD-TR 核心条件使用的 `TRPledge.Pledged` 等价；一旦形成，就进入 SD-TR 的登记 | 第一条同上；第二条不要求正在读正文 |
| `HXPledgeTR.not_firm` | 只对这一个客户端成立的承诺，不足以推出 `TRPledge.Pledged` | 任意头部规则下的一条具体执行 |
| `HXPledgeTR.sender_iff`、`HXPledgeTR.reader_sent` | 写出方的承诺等于 SD-TR 登记的边界加上已写出至少一个八位组；读取方已形成承诺时后者成立 | 请求方向；其余四条规则取标准值；第二条还要求 `QABound.Solid` |
| `HXOrderPledge.opledged_kept`、`HXOrderPledge.opledged_one` | 次序可替换的执行中，承诺保留且唯一 | 无 |
| `HXOrderPledge.order_agrees`、`HXOrderPledge.order_from_plain` | 与放宽规则下的承诺结束位置相同；后者在消息仍能取走时推出前者 | 无 |
| `HXOrderPledge.order_pledge_std` | 与相同规则下的 `HXPledge.Reader_pledge` 等价 | 标准次序 |
## HF-X 补充：HTTP/3 响应为哪个请求生成（G10，HFX135–HFX139）

见 [`hf-x-g10.md`](hf-x-g10.md)。

| 定理 | 内容 | 附加条件 |
| --- | --- | --- |
| `HXMade3.under_run`、`HXMade3.any_labels` | 去掉来源后是 `HFXH3End.CRun` 的执行；反过来，每条这样的执行可以配任意来源 | 来源是请求流的编号或无 |
| `HXMade3.resourced`、`HXMade3.wire_blind`、`HXMade3.no_wire_source` | 连接事件逐项相同时来源可以任意，不能由连接事件确定 | 后一条要求帧非空 |
| `HXMade3.every_source`、`HXMade3.one_source`、`HXMade3.source_stays`、`HXMade3.made_before` | 请求流上写出的每个消息帧恰有一个来源，保留，且写出前已确定 | 唯一性要求帧非空 |
| `HXMade3.own_heard` | 响应写在自己请求的流上，且生成时已读到该请求，则写出前已读到该流的请求；逆命题不成立 | `Own_stream`、`Grounded` |
| `HXMade3.unread_not_own` | 该流什么都没读到时，写在其上的响应不是为该流的请求生成的 | `Grounded` |
| `HXMade3Ex.ahead_all`、`HXMade3Ex.both_all` | 同一连接事件下三种来源都可达 | 实例 |
| `HXMade3Put.placed` | 响应可以在指定的位置生成 | 服务器那时仍在运行；每一帧属于已生成的响应 |
| `HXMade3Put.grounded_run`、`HXMade3Put.grounded_iff`、`HXMade3Put.grounded_lanes` | 满足 `Grounded` 的执行存在，当且仅当每一帧写出之前已读到其响应所为的请求 | 无 |
| `HXMade3Put.grounded_blind`、`HXMade3Put.grounded_no_wire_source` | 要求 `Grounded` 时，连接事件仍不能确定来源 | 帧非空 |
## HTTP/3 直连早答

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYDirect3.from_frame` | 从帧恢复决定和本地输入 | 带策略的连接执行 |
| `HFYLocal.suffix_independent` | 两次决定的全部分量相等 | 同环境、策略、目标和本地历史 |
| `HYDirect3.independent_wrong` | 独立早答仍可错源 | 两个已解码请求 |
| `HYInterpret.interpretation`、`HYInterpret.zero_interpretation` | 修订 408 保留原解释矩阵，区分只收到和已使用 | HSD 两等级，含零输入三种解释 |
| `HYUse.at_decision` | SD 2.1-A 的 Right 等价于生成时的策略来源与当时已经开始的请求相符 | 直连执行，按生成序号索引 |
| `HYUse.use_contrast` | 错源响应被使用和未使用的判定不同 | 流 0，偏移 8，实际 WTake |
| `HYStream3.same_extraction` | 生成来源不同，冻结观察相同 | 固定双流次序 |
## H1 与 H2 的增量发送和决定

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HFYUpload.fixed_fork`、`HFYUpload.chunk_fork` | 同一前缀续接不同正文或取消 | 单发送槽位 |
| `HFYHead.head_independent` | H1 早答与操作不变 | 同策略、环境、序号和请求头 |
| `HFYWire2.suffix2` | H2 决定不变 | 同策略、环境、流及已解码消息前缀 |
## 空闲 408

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYIdle.recover_idle`、`HYIdle.before_answer` | 从本次连接重算两次输入 | 第二项中间无 Take 或 Pass |
| `HYIdle.initial_blank` | 从连接开始的全空行输入只能为空 | 联合严格发送 |
| `HY408Audit.changed` | 原见证被字段检查排除，修订后两方宽松时通过 | 单个 GET 和固定媒体契约 |
### `theories/HSDZero.v`

`head_crlf`、`req_crlf`、`octets_crlf`、`octets_split`、`texts_rest`、`texts_no_crlf`、`blank_crlf_head`、`take_parts`、`take_at_boundary`、`idled_nothing`、`idled_zero_wait`、`idled_taken`、`zero_idled_iff`、`admit_idled_iff`、`safe_idled_iff`。
## HTTP/1.1 接收

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HFYConsume.balance` | 四队列字节串守恒 | 有序接收路径 |
| `HFYConsume.closed` | 关闭后无新提交 | 终止式关闭 |
### `theories/HSDLate.v`

`late_run`、`late_xrun`、`late_no_refusal`、`late_trace`、`late_desync`、`late_desync1`、`late_answers`、`late_zrule`、`late_zrule_at`、`late_admit_at`、`late_not_admit`、`at_counter`、`at_weaker`。
### `theories/HSDUnasked.v`

`nonempty_len`、`removelast_snoc_len`、`ent_snoc`、`ent_snoc_any`、`take_none`、`spos_take`、`removelast_snoc_ge`、`got_mono`、`bi_fresh`、`bi_server`、`enter_client`、`run_bi`、`told_in`、`back_snoc`、`rest_some`、`unasked_idled`、`idled_not_tunnel`、`switch_not_idled`、`idled_no_back`、`idled_no_unasked`、`idled_no_da_none`、`znone_no_unasked`、`admitz_no_unasked`。
## HTTP/3 接收完成

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYBasis3.immutable` | 后续事件不改变声明时证据 | 流 0 的声明 |
| `HYReceive3.back_projection` | 用核验位恢复旧观察 | 静态表逐段处理 |
| `HYBlocked3.log_paths` | 插入后仍须解码，取消无法完成 | 单动态段 |
### `theories/HSDBound.v`

`begun_snoc`、`run_texts`、`req_empty`、`passed_empty`、`seq_cut`、`req_self`、`passed_self`、`reads_self_reading`、`at_mode`、`len_concat`、`skipn_cons_nth`、`boundary_here`、`in_removelast`、`skipn_same`、`run_boundary`。
## 关停与设置

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYBye.separation` | 在途 GOAWAY 可违反发送单调性 | H2 单元执行 |
| `HYSettings.restore` | 恢复完成域预算 | 默认起点和终局义务 |
### `theories/HSXTile.v`

`rend_snoc`、`chain_snoc`、`chain_sum`、`tiles_first`、`tiles_cons`、`tiles_consec`、`jlab_none_eq`、`recs_chain`、`recs_tiles`、`first_tiles`、`two_tiles`、`two_reads_consecutive`。

### `theories/HSXMixed.v`

`nf_octets`、`mix_run`、`mix_out`、`mix_said`、`mix_cmeth`、`mix_lengths`、`mix_dirq_same`、`mix_dirr_same`、`mix_hq_bw`、`mix_hr_bw`、`mix_tabs`、`mix_keys`、`mix_keys_r`、`mix_dirq_normal`、`mix_dirr_normal`、`mix_xf_wf`、`mix_xf_normal`、`mix_xf_safe`、`mix_xf_not_viol`、`mix_rows`、`mix_jrun`、`mix_srv_reads`、`mix_buffers`、`mix_tiles`。
### `theories/HSDHead.v`

`head8_run`、`head8_xrun`、`head8_refusal`、`head8_trace`、`g8_framed`、`head8_desync`、`head8_desync1`、`head8_no_idle`、`firstn_some`、`head8_zrule`、`head8_idled`、`head8_strict`、`head8_admitz`、`head8_admit`、`s2_counter`、`all_counter`、`no_cell_safe`、`head8c_run`、`head8c_xrun`、`head8c_refusal`、`head8c_close408`、`head8c_says_close`、`head8c_trace`、`gc_framed`、`head8c_desync`、`head8c_desync1`、`head8c_zrule`、`head8c_idled`、`head8c_strict`、`head8c_admitz`、`head8c_admit`、`close_counter`、`common_counter`、`common_close`。
### `theories/HSDHead2.v`

`hu_split`、`why9_len`、`t9_text`、`head9_run`、`head9_xrun`、`head9_refusal`、`head9_close408`、`head9_trace`、`g9_framed`、`head9_desync`、`head9_desync1`、`head9_not_core`、`head9_zrule`、`head9_idled`、`head9_strict`、`head9_admitz`、`head9_admit`、`head9_fields`、`head9_end`、`head9_verdict`、`s2_counter9`。
### `theories/HSDSent.v`

`head8w_run`、`head8w_xrun`、`head8w_refusal`、`head8w_trace`、`head8w_desync`、`head8w_desync1`、`head8w_no_idle`、`head8w_zrule`、`head8w_idled`、`head8w_strict`、`head8w_admitz`、`head8w_admit`、`s2_counter`、`all_counter`、`no_cell_safe`、`head8w_sent`、`head8w_common`、`head8w_strict_sent`、`head8w_both_counts`。
## 端点与中继的执行证据

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYJoint.direct1_input` | 读取归属、唯一生成来源及延伸保持 | G4 双端子域 |
| `HYJoint.direct2_input` | 从同一执行恢复请求、决定与交付 | 流 1，第 8 步前缀 |
| `HYJoint.direct3_input` | 逐次恢复本地决定，核对双端消息 | 双流子域中的生成事件 |
## HTTP/1.1 与 HTTP/2 应用交接

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYHandoff.local_one` | 从生成前缀恢复请求头和策略结果 | XRun 同步调用 |
| `HYHandoff.local_two` | 从生成前缀恢复解码字段段和决定 | WRun 单初始字段段 |
| `HYHandoff.fork_one` | 两种续接共享决定，固定策略排除换源 | 首个 POST 和固定环境 |
## HF-Y 联合执行

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYGroups.unique` | 每个响应组的首次生成及决定唯一 | 同一策略、环境、流与组号 |
| `HYArchive.recover` | 恢复按序请求和未完成前缀 | 四队列接收执行 |
| `HYSequence.rebuild_all` | 保留双向区间与实际归属 | 按序完成且重建满足旧步骤 |
| `HYRelease.safe` | 声明有据并满足 Prompted | 单响应本地检查路径 |
| `HYSignals.safe_retry` | 明确拒绝下保持未处理与新尝试身份 | 已送达的保证、处理记录与连接执行 |
| `HYResume.bound` | 同字段块在新连接重发 | 拒绝后选择重发 |
| `HYBlank.all_idle` | 任意联合空闲标记前没有未读输入 | 严格 H1 客户端 |
| `HY408Joint.timed` | 生成和读取分开判断 | 修订七步执行 |
| `HYGzip.separation` | 有效 gzip 加分块仍超出严格发送域 | 单个存储块 |
| `HYRoles.direct` | 三种双端检查子域均可达 | 固定配置 |
| `HYRoles.intermediaries` | 代理与跨版网关的双连接证据 | 固定程序与配置 |
| `HYRows.audit` | 两流两端日志满足 completed_set | 同一静态压缩通信 |
### `theories/HSDH1.v`

`h1_base`、`not_sem_by`、`head8_not_h1`、`head8c_not_h1`、`head8w_not_h1`、`stray_sem`、`stray_wire`、`stray_h1`、`h1_lax_counter`、`r408z_wrote`、`head8z_run`、`head8z_xrun`、`head8z_refusal`、`head8z_trace`、`head8z_sem`、`head8z_wire`、`head8z_h1`、`head8z_not_framings`、`head8z_fine`、`head8z_admit`、`h1_not_framings`、`h1_domain`、`head_octets_empty`、`head_close_none`、`framings_sem`、`tk_text`、`rk_wrote`、`head8k_run`、`head8k_xrun`、`head8k_refusal`、`head8k_trace`、`head8k_sem`、`gk_framed`、`head8k_desync`、`head8k_desync1`、`head8k_admit`、`head8k_not_wire`、`sem_counter`、`head_octets_wire`、`wire_keeps_head`、`hcl_octets`、`hte_octets`、`wire_keeps_fields`、`framings_wire`、`framings_h1`、`head_known_h1`、`sem_not_wire`。
### `theories/HSDPledge.v`

`pledge_core`、`pledges_add_none`、`desync1_iff`、`core_desync1`。
### `theories/HSDEnds.v`

`framings_g`、`framed_back`、`cut_client_at`、`framings_front`、`asked_text`、`closes_last`、`offered`、`next_read`、`ends_answered`。
### `theories/HSDWire.v`

`line_nil`、`chunked_nil`、`body_nil_tr`、`wire_as_head`。
### `theories/HSDEndsH.v`

`framings_h`、`head_close_no`、`framings_front`、`asked_text`、`closes_last`、`offered`、`next_read`、`ends_h`。
### `theories/HSDH1Frame.v`

`wrote_one_not_101`、`refusal_not_101`、`h1_framings`、`h1_ends`。
### `theories/HSXJoin.v`

`schain_sum`、`stiles_first`、`stiles_cons`、`stiles_fin`、`recs_schain`、`recs_sfin`、`recs_slen`、`recs_stiles`、`spans_from_stiles`、`tilings_agree`、`forall_from_nth`、`nth_error_lt`、`nth_firstn_some`、`replies_len`、`replied_nonempty`、`replies_texts`、`srv_texts_tile`、`settled_of_done`、`settled_attrib`、`first_settled`、`two_settled`。
### `theories/HSDStraight.v`

`ser_prefix`、`ser_last`、`idle_no_tunnel`、`bodying_sent`、`gens_sent`、`row_le`、`after_count`、`extra_none`、`s2_straight`、`h1_straight`、`h1_s2_ends`。
### `theories/HSDHop.v`

`ni_with`、`nth_out`、`nth_removelast`、`len_removelast`、`reads_not_body`、`reads_rest`、`reads_idle`、`reads_from`、`next_at`、`run_ni`、`back_new`、`run_back`、`s2_hop`。
### `theories/HSDOut.v`

`wrote_fin`、`marks_fin`、`tunnel_head`、`resp_tunnel`、`octets_tunnel`、`close_tunnel`、`bodying_method`、`give_tunnel`、`s2_out`。
### `theories/HSDVerdict.v`

`s2_h1_core`、`s2_h1_safe`、`s2_h1_cells`、`s2_h1_run`。
### `theories/HSDLateH1.v`

`late_h1`、`at_h1_counter`。
### `theories/HSXPin.v`

`gtexts_texts`、`gtexts_pin`、`firstn_snoc_nth`、`run_gspans`、`nth_error_det`、`spans_from_len`、`spans_from_slen`、`recs_match`、`forall2_nth`、`sentas_body_full`、`exchange_fields`、`two_match`。
### `theories/HSXSem.v`

`sim_body`、`sim_trailers`、`step_group_first`、`step_body_pinned`、`group_front`、`run_step_pinned`、`begins_le`、`delivered_front`、`delivered_step_pinned`。
### `theories/HSXIdx.v`

`jstep_got`、`jlab_rec`、`recs_keys`、`nth_error_seq_start`、`got_keys_seq`、`recs_indexed`、`match_bytes`、`first_match`、`mix_match`、`recs_full`、`fs_sim_not_fsame`。
### `theories/HSXConv.v`

`filed_strun`、`filed_of_order`、`got_keys_filed`、`recs_indexed_filed`、`said_index`、`said_group`、`fs_sim_not_fkeep_list`、`fsim_values`、`fs_sim_elems`、`filed_at_last`、`normal_match`、`first_filed`、`first_normal`、`fs_sim_norm`、`fsame_same`、`fs_sim_fsame_norm`、`rsp_sim_fsame`。
### `theories/HSH2Origin.v`

`h2_stream_origin`、`h2_stream_front`。
### `theories/HSH2Pair.v`

`inst_unique`、`inst_pair_unique`、`wire_req_inst`、`wire_rsp_inst`、`wire_exchange`、`h2_exchange`。
### `theories/HSH2One.v`

`one_goes`、`one_exchange`、`one_asks`、`smallb_sized`、`one_small`、`one_normal`。
### `theories/HSH2Two.v`

`two_goes`、`two_exchange`、`two_asks`、`two_small`、`two_normal`。
### `theories/HSH2Proj.v`

`open1_any`、`open3_any`、`head_any`、`one_audit`、`one_reads`、`one_writes`、`one_record`、`one_life`、`one_x1safe`、`one_safehf`、`two_reads_writes`、`two_safehf`、`one_chrono`、`two_chrono_order`、`two_audit`、`two_chrono_reads_writes`、`two_safehf_chrono`、`two_same_streams`、`flat_map_in`、`h2obs_same`、`one_covered`、`two_covered`、`covers_not_circular`。
### `theories/HSH2Weave.v`

`weave_stream`、`weave_events`、`woven_goes`、`woven_exchange`、`woven_asks`、`alone_goes`、`woven_alone`、`shared_state_matters`。
### `theories/HSH2Src.v`

`resp_origin`、`req_origin`、`lost_undelivered`、`one_after`、`early_no_request`、`early_not_after`、`early_answered_without_after`、`again_goes`、`interim_not_fin`、`parts_head`、`inst_kind`、`final_before_end`、`again_answers`、`again_no_exchange`、`exchange_answers`、`aid_reads_the_record`、`aid_not_free`、`aid_unique`、`aid_keeps_keys`。
### `theories/HSH2Both.v`

`events_app`、`both_front`、`half_app`、`obs_from_app`、`says_app`、`hears_app`、`half_local_from`、`half_remote_from`、`combine_filter`、`chrono_sreq`、`chrono_srsp`、`e1_general`、`e2_general`、`e1_read_all`、`e2_read_all`、`normal_front`、`one_e1_general`、`two_e1_general`、`two_e2_general`。
### `theories/HSH2Stop.v`

`heard_units`、`kept_heard`、`heard_said`、`residue_cases`、`obs_all`、`obs_wire`、`half_all`、`wire_sreq`、`wire_srsp`、`wire_e1`、`wire_e2`、`reset_said`、`drain_said`、`gives_up_residue`、`drop_needs_reset`、`rst_said`、`dropped_was_reset`、`abort_is_recorded`。
### `theories/HSH2Cond.v`

`Faithful`、`map_in`、`srv_is_ideal`、`obs_is_ideal`、`attribution_forced`、`aid_keeps`、`faithful_counts`、`one_faithful`、`two_faithful`、`two_forced`。
### `theories/HSH2Line.v`

`obs_from_events`、`verdict_from_events`、`what_the_protocol_gives`、`frames_do_not_fix_origin`。
### `theories/HSH2Bound.v`

`ProxyRun`、`story_runs`、`origin_not_from_conns`、`origin_hidden_from_a_served_client`、`chrono_no_reset`、`gives_up_states`、`gives_up_obs_differ`、`gives_up_open`、`no_reset_same_obs`、`sent_rst`、`heard_rst`、`reset_is_client_sent`、`sent_vs_heard`、`gives_up_not_faithful`。
### `theories/HSH2Core.v`

`sub_next`、`sub_phase_at`、`sub_phase`、`sub_phase_app`、`sub_phase_tale`、`step_open`、`step_close`、`ready_msg`、`ready_open`、`closed_b`、`subs_of`、`said_subs`、`subs_nil`、`subs_cons`、`subs_to`、`ends_cons`、`subs_front`、`living_parts`、`other_stream`、`said_living`、`phase_ends`、`subs_shape`、`no_tunnel`、`final_before_end_subs`、`reset_after_done_allowed`、`early_is_a_run`、`nothing_after_final`、`nothing_after_final_here`、`early_final_then_reset`。
### `theories/HSH2Cut.v`

`one_final_part`、`at_most_one_final`、`said_items`、`nothing_after_whole`、`nothing_follows_an_end`、`ends_split`、`said_units_more`、`subs_front_run`、`cut_on_a_run`。

### `theories/HSH2Layer.v`

`pairs_of`、`in_combine_map`、`hears_event`、`kept_when_none`、`read_pairs`、`no_silent_drop`、`layers_and_their_gaps`、`gives_up_drop_forces_reset`、`lost_has_unread`、`gaps_are_different`。
### `theories/HSH2Face.v`

`h2_protocol_facts`、`h2_observation_facts`。
### `theories/HSH3Dom.v`

`ident_self`、`ident_forced`、`index_forced`、`request_client_bidi`、`request_numbered`、`request_index_inj`、`number_is_request`、`request_not_uni`、`uni_direction`、`stream_kinds`、`read_is_prefix`、`request_directions`、`units_carried`、`both_are_runs`、`reading_not_carried`、`writer_and_reader_differ`、`right_is_read`、`wrong_not_read`。
### `theories/HSH3Inst.v`

`frames_carried`、`dir_named_by_stream`、`request_and_response_differ`、`exchange_on_one_stream`、`exchange_is_on_a_request_stream`、`closed_after_fin`、`closed_after_reset`、`frames_closed_after_fin`、`frames_closed_after_reset`、`bare_is_a_run`、`bare_has_no_instance`。
### `theories/HSH3One.v`

`one_is_a_run`、`one_units`、`request_from_the_clients_record`、`response_from_the_servers_record`、`nothing_left_unread`、`one_request_events`、`one_response_events`、`one_exchange`、`blocks_do_not_parse`、`no_acknowledgement_owed`、`one_both_ended`、`one_exchange_on_the_records`、`one_request_carried_whole`。
### `theories/HSH3Two.v`

`q2_valid`、`exch2`、`two_is_a_run`、`two_units`、`blocks_parse`、`no_blocking_and_no_acknowledgement`、`requests_differ`、`responses_differ`、`request_fields_differ`、`answered_in_reverse`、`read_per_stream`、`two_request_events`、`two_response_events`、`two_exchanges`、`two_requests_reverse_order`。
### `theories/HSBlind.v`

`xrun_jrun`、`head_known_framings`、`head_known_ends`、`body_agrees_ends`、`head_known_core`、`blind_without_head_known`、`blind_at_hs291`、`blind_fails_hs291`、`hs291_conditions`、`hs291_from_blind`、`four_facts_not_enough`、`core_not_from_four`、`head_known_is_enough`、`short_head_known`、`short_ends`。
### `theories/HSH3Same.v`

`both_is_a_run`、`units_prefix`、`fields_as_declared`、`said_at`、`delivered_frame_was_said`、`delivered_frame_in_record`、`delivery_unique`、`both_directions`、`ex_ids`、`ex_is_both`、`ex_fields_agree`。
### `theories/HSH3Fit.v`

`fit_is_a_run`、`request_block_decodes`、`response_block_decodes`、`fit_writes_client`、`fit_reads_server`、`fit_writes_server`、`fit_reads_client`、`in_range_small`、`fit_ids`、`fit_no_abandon`、`fit_final`、`fit_one_control_client`、`fit_one_control_server`、`fit_settings_sent`、`fit_settings_applied`、`fit_announces_client`、`fit_announces_server`、`fit_adopts_client`、`fit_adopts_server`、`fit_says_both_client`、`fit_says_both_server`、`fit_takes_both_client`、`fit_takes_both_server`、`fit_early_writes_server`、`fit_early_writes_client`、`fit_early_server`、`fit_early_client`、`fit_client_conforms`、`fit_server_conforms`、`fit_pair_run`、`fit_consistent_both`、`fit_window`、`fit_origin_server`、`fit_origin_client`、`fit_is_a_pair`、`fit_consistent`、`fit_request_origin`、`fit_response_origin`、`fit_units`、`fit_records`、`fit_both_ended`、`fit_request_events`、`fit_response_events`、`fit_exchange`、`fit_blocks_then_delivers`、`fit_acknowledges`、`fit_compliant_exchange`。
### `theories/HSH3Once.v`

`parse_stream`、`split_snoc`、`take_src_split`、`take_subset`、`nodup_snoc`、`nodup_map_filter`、`heard_len_mono`、`heard_quiet`、`heard_read_at`、`bound_step`、`below_step`、`fresh_step`、`src_inv`、`delivered_once`、`queue_below_next`、`begun_above_queue`、`deliver_dequeues`、`delivered_not_requeued`、`gone_step`、`stays_gone`、`abandoned_not_delivered`、`fit_delivered_once`。
### `theories/HSH3Byte.v`

`octets_nil`、`octets_cons`、`octets_firstn_mono`、`slice_middle`、`octets_snoc_one`、`octets_mid`、`firstn_at`、`octets_split`、`nth_slice`、`slice_prefix`、`place_bytes`、`place_bytes_state`、`heard_read_in`、`heard_say_in`、`heard_dec_in`、`heard_nonempty`、`span_nonempty`、`spans_disjoint`、`places_apart`、`place_once`、`fit_client_spans`、`fit_server_span`、`fit_request_bytes`、`fit_response_bytes`、`fit_places_apart`。
### `theories/HSH3Mix.v`

`second_request_decodes`、`second_response_decodes`、`mix_is_a_run`、`mix_writes_client`、`mix_reads_server`、`mix_writes_server`、`mix_reads_client`、`mix_ids`、`mix_no_abandon`、`mix_final`、`mix_one_control_client`、`mix_one_control_server`、`mix_says_both_client`、`mix_says_both_server`、`mix_takes_both_client`、`mix_takes_both_server`、`mix_early_writes_server`、`mix_early_writes_client`、`mix_early_server`、`mix_early_client`、`mix_client_conforms`、`mix_server_conforms`、`mix_is_a_pair`、`mix_upto4_prefix`、`mix_blocked_vs_static`、`mix_requests_differ`、`mix_responses_differ`、`mix_delivery_order`、`mix_answers_in_reverse`、`mix_blocked_does_not_block`、`mix_consistent`、`mix_second_request_origin`、`mix_first_request_origin`。
### `theories/HSH3Src.v`

`queued_frame`、`delivered_frame`、`heard_is_said`、`delivery_source`、`fit_request_source`、`mix_second_source`。
### `theories/HSH3Cut.v`

`check_cons`、`check_app`、`final_from_check`、`cut_is_a_run`、`cut_writes_client`、`cut_reads_server`、`cut_writes_server`、`cut_reads_client`、`cut_ids`、`cut_final`、`cut_one_control_client`、`cut_one_control_server`、`cut_says_both_client`、`cut_says_both_server`、`cut_takes_both_client`、`cut_takes_both_server`、`cut_early_writes_server`、`cut_early_writes_client`、`cut_early_server`、`cut_early_client`、`cut_client_conforms`、`cut_server_conforms`、`cut_is_a_pair`、`cut_no_instruction_read`、`cut_waiting_when_abandoned`、`cut_at`、`cut_abandon_at`、`cut_after_abandon`、`cut_zero_never_delivered`、`cut_cancel_sent`、`cut_stops_stream0`、`cut_no_more_reads`、`cut_stream4_whole`、`cut_zero_unanswered`。
### `theories/HSH3Fin.v`

`fin_upto4`、`fin_zero_ends`、`fin_order`、`fin_records`、`a4_layout`、`a4_valid`、`fin_events`、`fin_exchange_zero`、`fin_exchange_four`、`fin_four_complete_early`、`mix_completes_in_reverse`。
### `theories/HSH3Blk.v`

`wait_iff`、`step_allowance`、`step_table`、`in_bound`、`blocked_within_budget`、`table_steady`、`table_needs_instruction`、`delivery_needs_table`、`queued_waits`、`xstep_stop`、`xstop_mono`、`cut_no_read_ever`、`fit_blocked_state`、`fit_unblocked_state`、`mix_blocked_state`、`cut_blocked_state`、`cut_abandon_clears`、`mix_three_orders`。
### `theories/HSH3Msg.v`

`heads_app`、`datas_app`、`ended_stays`、`content_pieces`、`await_content`、`one_instance_per_direction`、`fit_instances`、`mix_instances`、`mix_instances_are_the_writers`、`cut_zero_no_instance`、`reader_instances`。
### `theories/HSH3Read.v`、`theories/HSH3Hold.v`

`HSH3Read.dlv_of_sound`、`HSH3Read.read_evs_sound`、`HSH3Read.reads_as_sound`、`HSH3Read.reader_part_not_whole`、`HSH3Read.reader_none_not_part`、`HSH3Read.reader_none_not_whole`、`HSH3Read.fit_reader_streams`、`HSH3Read.fit_reader_whole`、`HSH3Read.fit_delivery_after_data`、`HSH3Read.mix_reader_streams`、`HSH3Read.cut_reader_zero_none`、`HSH3Read.cut_reader_four`、`HSH3Read.split_cases`、`HSH3Read.split_unique`、`HSH3Read.one_instance_unique`；`HSH3Hold.ended_quiet`、`HSH3Hold.ended_pieces`、`HSH3Hold.content_to_ended`、`HSH3Hold.await_ended`、`HSH3Hold.read_heads_ge`、`HSH3Hold.head_positions_rise`、`HSH3Hold.read_evs_heads`、`HSH3Hold.read_heads_are_heads`、`HSH3Hold.fit_reader_message`、`HSH3Hold.cut_zero_writer_whole_reader_none`。
### `theories/HSH3Live.v`、`theories/HSH3Part.v`

`HSH3Live.read_complete_is`、`HSH3Live.fin_not_read`、`HSH3Live.has_message_is`、`HSH3Live.ended_breaks_old`、`HSH3Live.ended_has_message`、`HSH3Live.life_cases`、`HSH3Live.life_apart`、`HSH3Live.life_none_iff`、`HSH3Live.pending_erases`、`HSH3Live.later_pending_erases`、`HSH3Live.upto_is_reads_as`、`HSH3Live.dlv_mono`、`HSH3Live.read_upto_grows`、`HSH3Live.instance_never_erased`；`HSH3Part.par_is_a_run`、`HSH3Part.par_stage_a`、`HSH3Part.par_stage_b`、`HSH3Part.par_stage_c`、`HSH3Part.par_old_whole_at_b`、`HSH3Part.par_b_and_c_differ`、`HSH3Part.cut_life_none`、`HSH3Part.par_final`、`HSH3Part.par_client_conforms`、`HSH3Part.par_server_conforms`、`HSH3Part.par_is_a_pair`、`HSH3Part.par_upto_stages`。
### `theories/HSH3Core.v`

`HSH3Core.said_says`、`HSH3Core.in_two`、`HSH3Core.one_way_in`、`HSH3Core.acts_run`、`HSH3Core.prompted_acts`、`HSH3Core.lift_xs`、`HSH3Core.lift_prompted`、`HSH3Core.lift_done_then`、`HSH3Core.lift_ends`、`HSH3Core.one_way_pair`、`HSH3Core.full_frames_of`、`HSH3Core.can_end_is_read_complete`、`HSH3Core.fit_is_a_connection`、`HSH3Core.fit_core_iff`、`HSH3Core.part_is_a_connection`、`HSH3Core.part_core_iff`、`HSH3Core.stage_b_no_end_notice`、`HSH3Core.stage_c_end_notice`、`HSH3Core.declare_needs_only_life`、`HSH3Core.early_done_run`、`HSH3Core.early_done_not_prompted`、`HSH3Core.stage_b_early_done`、`HSH3Core.cut_zero_early_done`、`HSH3Core.out_says_nonempty`、`HSH3Core.full_frames_from_fit`、`HSH3Core.domain_gives_full_frames`、`HSH3Core.mix_is_a_connection`、`HSH3Core.mix_core_iff`、`HSH3Core.cut_is_a_connection`、`HSH3Core.cut_core_iff`、`HSH3Core.cut_zero_no_declaration`。
### `theories/HSH3Keep.v`

`HSH3Keep.pend_is_a_run`、`HSH3Keep.pend_before`、`HSH3Keep.pend_loses`、`HSH3Keep.old_reading_not_monotone`、`HSH3Keep.has_message_upto_is`、`HSH3Keep.life2_cases`、`HSH3Keep.life2_apart`、`HSH3Keep.upto_agrees`、`HSH3Keep.pend_keeps`、`HSH3Keep.pend_upto`、`HSH3Keep.upto_formed`、`HSH3Keep.formed_mono`、`HSH3Keep.pend2_is_a_run`、`HSH3Keep.pend2_breaks`、`HSH3Keep.pend2_formed`、`HSH3Keep.formed_without_current`、`HSH3Keep.upto_is_shape`、`HSH3Keep.accepted_is_more`、`HSH3Keep.pend3_is_a_run`、`HSH3Keep.pend3_upto`、`HSH3Keep.pend3_has_shape`、`HSH3Keep.pend3_malformed`、`HSH3Keep.fin_flag_event`、`HSH3Keep.read_complete_gives_ended`、`HSH3Keep.legality_gives_shape`、`HSH3Keep.shape_without_legality`。
### `theories/HSH3Safe.v`

`HSH3Safe.sound3_from_fit`、`HSH3Safe.no_unsourced`、`HSH3Safe.verdict_from_domain`、`HSH3Safe.fit_verdict`、`HSH3Safe.part_verdict`、`HSH3Safe.mix_verdict`、`HSH3Safe.cut_verdict`、`HSH3Safe.par_split`、`HSH3Safe.part_early_run`、`HSH3Safe.part_early_not_prompted`、`HSH3Safe.part_early_not_done_then`。
### `theories/HSH3Why.v`

`HSH3Why.answers_same_stream`、`HSH3Why.answers_request_first`、`HSH3Why.asked_by_needs_one_unit`、`HSH3Why.answers_from_any_request`、`HSH3Why.asked_by_without_done`、`HSH3Why.stray_from_any_unread`、`HSH3Why.fit_answers`、`HSH3Why.part_answers`、`HSH3Why.mix_answers_zero`、`HSH3Why.mix_answers_four`、`HSH3Why.cut_no_answer_zero`、`HSH3Why.cut_answers_four`。
### `theories/HSH3Early.v`

`HSH3Early.decodes_dlv`、`HSH3Early.declare_short_desync`、`HSH3Early.part_early_put`、`HSH3Early.part_early_got`、`HSH3Early.part_early_message`、`HSH3Early.part_early_desync`、`HSH3Early.part_early_desync3`、`HSH3Early.part_early_full_frames`、`HSH3Early.part_early_not_core`、`HSH3Early.part_early_verdict`、`HSH3Early.cut_zero_no_span`、`HSH3Early.cut_no_stray_zero`、`HSH3Early.one_way_from_fit`。
### `theories/HSH3Made.v`

`HSH3Made.ahead_is_a_run`、`HSH3Made.ahead_split`、`HSH3Made.ahead_starts`、`HSH3Made.ahead_unread`、`HSH3Made.ahead_stray`、`HSH3Made.any_source_over`、`HSH3Made.read_then_answers`、`HSH3Made.unread_then_stray`、`HSH3Made.grounded_not_from_wire`、`HSH3Made.no_desync_from_domain`、`HSH3Made.ahead_not_in_domain`、`HSH3Made.fit_split`、`HSH3Made.mix_split`、`HSH3Made.mix_other_request`。
<!-- END entry theorems-lines -->

# 附录 A：早期主定理的完整陈述

下面的 `coq` 代码块是 HTTP/1.1 主规范、配对与 H2/H3 等早期结论的完整陈述，由 `scripts/check-readme-theorems.py` 与源码逐条比对。

```coq
(* ws_colon p = false：字段名与冒号之间有空白时拒绝而不是去掉空白
   （RFC 9112 §5.1 的 MUST）；关掉这个决策点的 profile 不在 Allowed 内 *)
Theorem spec_sound : forall p x, ws_colon p = false -> Allowed x (spec p x).
Theorem spec_complete : forall p x r rest close,
  Req p x r rest close ->
  exists r' close', spec p x = OAccept r' rest close' /\ req_sim r r'.
Theorem spec_prefix_accept : forall p x y r rest close,
  spec p x = OAccept r rest close -> spec p (x ++ y) = OAccept r (rest ++ y) close.
Theorem spec_prefix_reject : forall p x y s,
  spec p x = OReject s -> spec p (x ++ y) = OReject s.

(* 接受分支上，Allowed 恰好是所有 profile 的并 *)
Theorem allowed_accept_iff : forall x r rest close,
  Allowed x (OAccept r rest close) <->
  exists p, RfcProfile p /\ ws_colon p = false /\ Req p x r rest close.

(* 同一输入上，任何两个 profile 接受时切出的边界相同；请求只在字段值的
   SP 串长度上可能不同（obs-fold 换成几个 SP 由接收方选，RFC 9112 §5.2）。
   结论不含 c1 = c2：两个 profile 对「这条请求之后是否关连接」可以不同，
   连接生命周期一致不由这条定理给出（见 Stream.v 的前缀定理） *)
Theorem req_unique : forall p q x r1 rest1 c1 r2 rest2 c2,
  Req p x r1 rest1 c1 -> Req q x r2 rest2 c2 -> req_sim r1 r2 /\ rest1 = rest2.

(* 拒绝的状态码只能是 RFC 为该情形给出的那些；403 之类不在其中 *)
Theorem reject_403_not_allowed : ~ Allowed [LF] (OReject 403).
(* 拒绝分支上 Allowed 仍严格更宽：上限类状态码 413、414、431 在任何输入上都被允许
   （实现自定上限，有意过度近似，Profile 里没有上限字段），但没有 profile 会产生；
   所以与 profile 并集相等的结论只对接受分支成立 *)
Theorem allowed_reject_not_complete :
  Allowed [LF] (OReject 431) /\ ~ exists p, RfcProfile p /\ spec p [LF] = OReject 431.
```

```coq
(* 一条连接上，任何两个 profile 切出的请求序列可比：其中一个是另一个的前缀 *)
Theorem stream_comparable : forall p q x,
  comparable (fst (stream p x)) (fst (stream q x)).
Theorem agree_all : forall p q, Agree p q.

(* 响应方向：可执行层留在 RFC 关系内，且任何两个 profile 对同一响应的切分相同 *)
(* ro 是读者角色（用户代理或代理），rfloor ro 是 RFC 要求该角色至少接受的下界；
   p 必须不比它更严 *)
Theorem spec_resp_sound : forall ro p eof m x,
  rprofile_le (rfloor ro) p -> RAllowed ro eof m x (spec_resp p eof m x).
(* 经 RFC 代理转发后，任何后端都恰好读出一个请求，方法、目标、内容与前端一致 *)
Theorem no_smuggling_through_proxy : forall p q x r rest c ps y,
  Req p x r rest c -> ser_ok (fwd ps r) = true ->
  exists f' c', spec q (ser (fwd ps r) ++ y) = OAccept f' y c' /\
    req_method f' = req_method r /\ req_target f' = req_target r /\ req_body f' = req_body r.
Theorem resp_unique : forall p q eof m x r1 rest1 c1 r2 rest2 c2,
  Resp p eof m x r1 rest1 c1 -> Resp q eof m x r2 rest2 c2 -> rsp_sim r1 r2 /\ rest1 = rest2.
```

```coq
(* 组合（前端 nginx、后端 HAProxy，以及反过来）：前端在一条后端连接上
   转发的请求序列 ws，后端切出的请求序列是它的前缀，逐位置方法、目标、
   内容一致——后端不可能看到一条前端没有转发过的请求 *)
Theorem pair_ngx_hap : forall fuel ws, Forall ngx_front ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Theorem pair_hap_ngx : forall lim fuel ws, Forall hap_front ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
(* 两端写出的字节都是通用发送器的输出；严格接收方原样读回并停在同一字节 *)
Theorem ngx_fwd_is_qser : forall hostv buffering part m t fs chunked body,
  ngx_fwd_ok hostv m t fs = true ->
  (chunked && negb buffering = true -> concat (part body) = body) ->
  qw_ok (ngx_fwd hostv buffering part m t fs chunked body) /\ ...
Theorem qser_roundtrip : forall hx m t fs fr body y, hx_ok hx ->
  qser_ok m t fs = true -> qfr_ok fs fr body ->
  Req strict (qser hx m t fs fr body ++ y) (mkRequest m t (1,1) fs body (qtr fr)) y
      (negb (persistent 1 fs)).
```

```coq
(* 不选偏差时，带偏差的 chunked 就是 RFC 的 chunked *)
Theorem xchunked_rfc_iff : forall p x d x',
  XChunked rfc_dev p x d x' <-> exists tr, Chunked p x d tr x'.
(* nginx chunk 解析器的函数模型恰好是带 nginx 偏差的 XChunked *)
Theorem ngx_refines : forall lim p x b r, bare_cr_chunk p = false ->
  ngx_chunked lim x = NDone b r <-> XChunked (nginx_dev lim) p x b r.
(* 两条偏差都被用到：nginx 接受、任何 RFC profile 都不接受 *)
Theorem ext_skip_needed : forall lim,
  ngx_chunked lim w_ext = NDone [] [] /\ forall p d tr x', ~ Chunked p w_ext d tr x'.
Theorem trailer_skip_needed : forall lim,
  ngx_chunked lim w_tr = NDone [] [] /\ forall p d tr x', ~ Chunked p w_tr d tr x'.
(* nginx 与 trailer 要求 CRLF、不替换裸 CR 的 RFC 接收方都接受时，边界相同 *)
Theorem nginx_rfc_agree : forall lim p x b r d tr x',
  ngx_chunked lim x = NDone b r -> Chunked p x d tr x' -> bare_lf p PTrailer = false ->
  bare_cr_chunk p = false -> bare_cr_trailer p = false ->
  b = d /\ r = x'.

(* 字段节：nginx 的函数模型恰好是带 nginx 偏差的 XFields *)
Theorem ngx_headers_refines : forall p x fs r, bare_lf p PFields = true ->
  ctl_ok p PFields = true -> nul_sp p PFields = false ->
  ngx_headers x = HDone fs r <-> XFields nginx_hdev p PFields x fs r.
(* 两边都读完字段节时停在同一个字节，字段只差被忽略的名字和 HTAB *)
Theorem nginx_fields_agree : forall p x fs x' fsn r,
  unfold_obs_fold p PFields = false -> consume_ws_lines p = false ->
  bare_cr p PFields = false -> nul_sp p PFields = false -> ws_colon p = false ->
  Fields p PFields None true x fs x' -> ngx_headers x = HDone fsn r ->
  r = x' /\ map (fun f => (fst f, trim (snd f))) fsn = nview fs.

(* 请求行：nginx 的函数模型恰好接受偏差文法 NgxRL 描述的行 *)
Theorem ngx_reqline_refines : forall x rl x',
  ngx_reqline x = LDone rl x' <-> NgxRL x rl x'.

(* HAProxy 3.5.0：字段节、chunked 的函数模型恰好是 hap_profile 下的 RFC 关系
   （加上逐字段索引、chunk 上限与 trailer 过滤这些只会拒绝的限制） *)
Theorem hap_headers_refines : forall tlr s x s' fs r first,
  hap_headers tlr s x = HDone s' fs r <->
  exists fs0, Fields hap_profile (hpos tlr) None first x fs0 r /\ index_all tlr s fs0 = Some (s', fs).
Theorem hap_chunked_refines : forall x b tr r, hap_chunked x = CDone b tr r <-> HapChunked x b tr r.
(* HAProxy 与任何 profile 都接受同一请求时，方法、target、body 和边界都相同 *)
Theorem hap_req_agree : forall q x m u v fs b tr r c rq r' c',
  hap_req x = RAccept m u v fs b tr r c -> Req q x rq r' c' ->
  req_method rq = m /\ req_target rq = u /\ req_body rq = b /\ r' = r.

(* Node.js 26.15.0 / llhttp 9.5.0：字段节恰好是 node_profile 下的 RFC 关系；
   与任何 profile 都接受时读法相同，唯一例外是升级提前退出（D18） *)
Theorem ll_headers_refines : forall tlr s x s' fs r first,
  ll_headers s x = HDone s' fs r <->
  Fields node_profile (lpos tlr) None first x fs r /\ lindex_all s fs = Some s'.
Theorem node_req_agree : forall q x m u v fs s b tr r e rq r' c',
  ll_req x = LAccept m u v fs s b tr r e -> Req q x rq r' c' ->
  req_method rq = m /\ req_target rq = u /\ v = Some (s_HTTP, fst (req_version rq), snd (req_version rq)) /\
  req_fields rq = fs /\
  (e <> MUpgrade \/ m = s_CONNECT -> req_body rq = b /\ req_trailers rq = tr /\ r' = r).

(* Pingora 0.9.1（默认配置，CONNECT 关闭）与任何 profile 都接受同一请求时，
   方法、字段、body 和边界都相同；没有发生 URI 转义时 target 也相同 *)
Theorem pg_default_agree : forall q x m u v fs b r c escd rq r' c',
  pg_req pg_default x = PAccept m u v fs b r c escd -> Req q x rq r' c' ->
  req_method rq = m /\ req_fields rq = fs /\ req_body rq = b /\ r' = r /\
  (escd = false -> req_target rq = u).
```

```coq
(* 组合（Refine.v）：前端只写 F 里的请求、F ⊆ W、后端对写出类 W 忠实，
   则后端按位置读出的（方法, target, 内容）序列是前端转发序列的前缀。
   n 个前端、m 个后端只需 n + m 个证明 *)
Theorem compose (F W : qwrite -> Prop) be :
  (forall w, F w -> W w) -> gamma W be -> NoSmuggle F be.

(* 一个实例：nginx 在前，任何落在 Envoy 后端类里的后端在后 *)
Theorem pair_ngx_env be fuel ws :
  envoy_be be -> Forall NgxTomcat.ngx_front_vis ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).

(* WAF（Waf.v）：内容完整检查、后端忠实时，后端执行的请求按位置
   就是规则检查并放行的请求 *)
Theorem waf_no_bypass (F P : qwrite -> Prop) be c rules fuel iws :
  (forall w, F w -> P w) -> faithful_on P be -> full c ->
  Forall (waf_front F c rules) iws ->
  exists k, k <= length iws /\
    be_stream be fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
```

```coq
(* HTTP/3 请求流（H3Msg.v）：流结束后读法必有结论，不会停在等待；
   同一流上的第二个请求（第二个头部节解码后带伪头字段）是错误。
   这里的解码器 dec 只有「解出」「失败」两种回答；能回答「阻塞」的
   QPACK 解码器见 h3_outcome_q 与 h3_q_ended_outcomes *)
Theorem h3_outcome_progress reject dec p x :
  h3_outcome reject dec p true x <> OWait.
Theorem h3_second_request_is_error reject dec p x fs h :
  h3_frames reject x = HOk fs ->
  nth_error (headers_payloads fs) 1 = Some h ->
  (forall tr, dec h = Some tr -> existsb (fun f => is_pseudo (fst f)) tr = true) ->
  h3_outcome reject dec p true x = OFrameErr H3_FRAME_UNEXPECTED
  \/ h3_outcome reject dec p true x = ODecodeErr
  \/ h3_outcome reject dec p true x = OMalformed.

(* gRPC 客户端（Grpc.v）：读出状态，说明这条流是所选 H2 profile p 下
   H2Resp.accept_resp 接受的完整响应，或是带映射码的 RST_STREAM。
   这不直接等于「符合 RFC 9113」：后者还取决于 p 是否符合 RFC、以及
   accept_resp 是否忠实于 RFC（规范层，见 docs/assurance.md） *)
Theorem grpc_status_is_h2_valid p lim evs g :
  grpc_client p lim evs = GStatus g ->
  (exists hs data tr r, h2_resp_stream p evs = HrOk hs data tr
     /\ H2Resp.accept_resp p post_m hs data (trl tr) = Some r
     /\ grpc_read_resp lim hs data tr = Some g)
  \/ (exists e n, h2_resp_stream p evs = HrReset e /\ rst_to_grpc e = Some n
      /\ g = mkGResp n [] []).
```

```coq
(* QPACK 连接级调度（Qpack.v）：任意事件序列上，每个流已交付的字段节
   接着它仍在等待的字段节，恰好是这个流的到达顺序 *)
Theorem qsch_run_stream_order promised ins evs st k :
  qsch_run promised (qsc0 ins) evs = Some st ->
  of_stream k (arrivals evs) = of_stream k (qs_done st) ++ of_stream k (qs_pend st).

(* H3 请求流结束后：要么已决定，要么在等 QPACK 编码器流 *)
Theorem h3_q_ended_outcomes reject dq p x :
  h3_outcome_q reject dq p true x = OBlocked
  \/ (h3_outcome_q reject dq p true x <> OWait /\ h3_outcome_q reject dq p true x <> OBlocked).

(* H3 与具体 QPACK 连接（QpackH3.v）：dec_later 不再是假设。连接在任意
   事件之后，H3 看到的解码器保留之前每个不是「阻塞」的回答，所以已决定
   的请求流结论不变；字段节都已到达、插入到位后，结束的流必已决定 *)
Theorem qc_dec_later qpf sget promised sid c evs c' :
  qc_run qpf sget promised c evs = Some c' ->
  dec_later (dq_conn sid c) (dq_conn sid c').
Theorem h3_qpack_final_stable reject mp qpf sget promised sid c evs c' ended x :
  qc_run qpf sget promised c evs = Some c' ->
  h3_outcome_q reject (dq_conn sid c) mp ended x <> OBlocked ->
  h3_outcome_q reject (dq_conn sid c') mp ended x = h3_outcome_q reject (dq_conn sid c) mp ended x.

(* 重新解码则不同：同一字节在更晚的表上要么同样结果，要么 QdErr *)
Theorem qdec_sec_later_or_err qpf sget t t' s :
  tbl_later t t' -> qdec_sec qpf sget t s <> QdBlocked ->
  qdec_sec qpf sget t' s = qdec_sec qpf sget t s \/ qdec_sec qpf sget t' s = QdErr.

(* 统一的观察结果理论（Observe.v）：四层都是「行为良好的读者」——
   已决定的结果终局稳定、不等其他流的结果不随环境变、流结束后不等本流 *)
Theorem all_layers_well_behaved p mp lim reject qmp qpf sget promised sid :
  WellBehaved (h1_reader p) /\ WellBehaved (h2r_reader mp) /\ WellBehaved (grpc_reader mp lim)
  /\ WellBehaved (h3q_reader reject qmp qpf sget promised sid).

(* 通用组合理论的规范层（CompSpec.v）：边界一致不推出语义一致，
   语义一致也不推出边界一致；只看字节的字段节绑定不保持身份 *)
Theorem boundary_not_semantic :
  ~ (forall r s : list L, Boundary _ _ _ _ _ _ r s -> Semantic _ _ _ _ _ _ W all r s).
Theorem semantic_not_boundary :
  exists r s : list L, Semantic _ _ _ _ _ _ W all r s /\ ~ Boundary _ _ _ _ _ _ r s.
Theorem content_binding_not_injective {T} (bind : list nat -> T) :
  exists s1 s2, s1 <> s2 /\ bind (sec_bytes s1) = bind (sec_bytes s2)
    /\ well_named (fun s => s = s1 \/ s = s2)
    /\ ~ IdPreserving (fun s => s = s1 \/ s = s2) (fun s => bind (sec_bytes s)).

(* 阶段二：一致性在 Compatible 条件下传递（跨协议，四种请求类型） *)
Theorem safe_trans {X Y Z U} (R1 : Y -> X -> Prop) (phi : Y -> Z) (R2 : U -> Z -> Prop) (R3 : U -> X -> Prop)
    (sentA : list X) (recvB : list Y) (sentB : list Z) (recvC : list U) :
  Safe R1 recvB sentA -> Relay phi recvB sentB -> Safe R2 recvC sentB ->
  Compatible R1 phi R2 R3 -> Safe R3 recvC sentA.

(* 稳定不推出一致 *)
Theorem well_behaved_not_agree :
  exists stop1 stop2, WellBehaved (cut_reader stop1) /\ WellBehaved (cut_reader stop2) /\
    ~ Agree (cut_reader stop1) (cut_reader stop2) (fun e => e) (fun x => x) (fun a b => a = b).

(* 轨迹不变量：任意交错下的每个时刻，后端已提交的是前端已提交的前缀；
   后端的稳定性取自 Observe 的 WellBehaved *)
Theorem trace_safe_wb {A W Q Q'} (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) P
    (mr : mreader Q' A) s :
  mr_suffix mr -> Observe.WellBehaved (mr_reader mr) -> faithful_tr wbytes view R P mr ->
  Reach A W Q' wbytes P mr s -> prefix_by R (s_got A W Q' s) (map view (s_fwd A W Q' s)).

(* 身份不是内容：同一连接上携带完全相同内容的两个请求，生成器给出不同身份 *)
Theorem same_content_distinct_ids (o : nat) (ct : nat) :
  exists a b, Gen nat nat nat nat nat [] [a; b] /\
    lr_org a = lr_org b /\ lr_end a = lr_end b /\ lr_content a = lr_content b /\
    lr_auth a = lr_auth b /\ lr_fields a = lr_fields b /\ lr_id a <> lr_id b.

(* 多路复用连接降级到 HTTP/1.1：HTTP/3 每个流至多一个请求，
   所以按转发位置命名的请求单射地对应流号，身份保持 *)
Theorem h3_downgrade_id reject ended sids fr :
  NoDup sids ->
  let r := mux_recv _ (H3Wire.h3_requests reject ended) sids fr in
  IdPreserving (fun i => i < length r) (fun i => nth i (map fst r) 0).

(* 条件进度（第五轮复审 5.2）：之后的事件不带流 k 的新字段节、Insert
   Count 达到流 k 等待的每个 RIC，则流 k 不再有等待的字段节 *)
Theorem qsch_run_clear promised ins evs1 st1 evs2 st2 k :
  qsch_run promised (qsc0 ins) evs1 = Some st1 ->
  qsch_run promised st1 evs2 = Some st2 ->
  of_stream k (arrivals evs2) = [] ->
  (forall x, In x (of_stream k (qs_pend st1)) -> qp_ric x <= qs_ins st2) ->
  of_stream k (qs_pend st2) = [].
```

这些定理的前提里，「前端写出的请求属于 F」「真实后端落在 `envoy_be`、`gamma W` 里」正是 `docs/assurance.md` 列为未验证假设的部分。

`req_unique` 的含义：在已形式化的片段里，RFC 没有留下分帧歧义。两个 RFC 内 profile 的分歧一定是「一方接受、一方拒绝」，不会是同一段字节被切成不同的请求。要构造走私，必须用到 RFC 之外的偏差。`stream_comparable` 把这条提升到整条连接：一方的请求序列总是另一方的前缀，提前停止的那一方是安全的。

`Allowed x o` 的含义：

- `OAccept`：存在某种 RFC 允许的宽松选择，使输入切出这条请求。
- `OReject`：输入的任何延长都不是严格合法的请求，状态码是 400；请求行的主版本号不是 1 时可回 505，Transfer-Encoding 列了 chunked 以外的编码序列时可回 501。另外几支：头部有 Transfer-Encoding、没有 Content-Length 时允许 411（RFC 9112 §6.3）；请求行无效时允许 301（§3.2）；host 为空时 400；方法不是 GET/HEAD 时 501；Expect 含 100-continue 以外的成员时 417；还没有完整请求时 408；与输入无关的上限 413/414/431（见已知近似第 8 条）。
- `ONeedMore`：输入中还没有完整的严格合法请求；头部收齐后头部必须有效；当前未结束的行（请求行、到第一个冒号的字段名、chunk-size 行）还有补全能符合该行的文法（`Viable.viable`），chunk 数据之后不是 CR 以外的字节（`HeadDead`、`BodyDead`）；已到达的请求行和完整字段行没有显示主版本不是 1、target 无效、第二个或无效 Host、Connection 含 CTL（`HeadEarlyBad`）。
