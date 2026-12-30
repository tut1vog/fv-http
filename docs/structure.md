# 仓库结构

已有文件的用途索引。新增目录、模块入口或重要依赖变化时更新相应说明。目录内的常规增删可直接查 Git 文件树。

本文是参考手册，不适合通读。总览先读 [`architecture.md`](architecture.md)（研究线之间的关系）与 [`theory-guide.md`](theory-guide.md)（核心概念与阅读路径）；核心定理见 [`theorems.md`](theorems.md)，已知局限见 [`limitations.md`](limitations.md)。

## 目录概览

| 目录 | 内容 |
| --- | --- |
| `theories/` | RFC 与执行语义、SD、协议安全、参考语义及共用证明。按问题查找请从[研究目标](research-goals.md#研究重点)进入。 |
| `implementations/` | 各实现的模型、合同和代码层验证，组织原则见 [`implementations/README.md`](../implementations/README.md) |
| `implementations/nginx/` | nginx 的纯模型（`model/`）、VST 证明（`proofs/`，来源记录见 [`docs/nginx-port.md`](nginx-port.md)）、桥接与实现精化（`bridge/`，`Impl*.v`） |
| `implementations/haproxy/`、`implementations/curl/` | HAProxy、curl 的 VST / Clight 代码证明 |
| `common/compcert/` | CompCert 3.18 的整数库副本（nginx 纯模型在 Rocq 9.3 下用） |
| `extraction/`、`tests/` | 抽取的可执行解析器与回归语料 |
| `validation/`、`diff/`、`garden/` | 规约验证、独立用例对照与早期差分实测工具（不进证明） |
| `implementations/delta/` | [具体实现的差分语义](delta-i.md) |
| `implementations/lifecycle/`、`implementations/pair/` | 连接生命周期、组合执行和安全定理 |
| `ref/`、`experiments/` | 参考实现和独立实现实验 |
| `evidence/`、`registry/` | 回归与评价输入、证明资产和前提登记 |
| `scripts/` | 构建、生成、回归和 CI 检查 |
| `docs/history.md` | 已退役成果的锁定提交、接替者与历史复核入口 |
| `docs/` | 研究目标、设计裁决、证明范围与核验说明。六份入口文档的生成方式见[片段说明](entry/README.md)。 |

## 逐文件说明

| 文件 | 内容 |
| --- | --- |
| `theories/Bytes.v` | 字节串与辅助函数（行切分、trim、分割） |
| `theories/Abnf.v` | L0：ABNF 深嵌入 `rule`、语义 `matches`、判定过程 `matchb` 及其可靠性与完备性 |
| `theories/Viable.v` | 可延展前缀判定 `viable`（`viable_spec`：某个词以它开头当且仅当为真），用于行内死前缀 |
| `theories/Grammar.v` | RFC 5234 / 9110 / 9112 的 ABNF 规则转写 |
| `theories/Spec.v` | `Pos`（报文位置）、`Profile`（24 个按位置索引的决策点）、`Req p`（L1–L3 关系）、`Allowed`（RFC 层非确定关系，等待分支在头部收齐后要求头部有效：`HeadEnded`、`HeadValid`）、`te_http10_closes` |
| `theories/Exec.v` | 可执行层 `spec p`（固定 Profile 的确定性解析器） |
| `theories/Mono.v` | `Req` 对 Profile 单调 |
| `theories/Sound.v` / `Complete.v` | 可执行层相对 `Req p` 的可靠性与完备性 |
| `theories/Prefix.v` | 前缀单调性 |
| `theories/SpRun.v` | SP 串等价 `sq`、`req_sim`：obs-fold 换成几个 SP 由接收方选，语义读字段值的每一处都与 SP 串长度无关 |
| `theories/Facts.v` | 用计算判定的文法事实（字节类、`conn_noctl_of` 等） |
| `theories/Early.v` | 头部收齐前的语义检查（`Exec.early`）：可执行层不在 `HeadEarlyBad` 的输入上等待（`exec_wait_not_early`） |
| `theories/Dead.v` | 行内死前缀的一致与活性（V6 续）：补全死前缀后解析器在行尾给出同一个 400，与输入切分无关；等待时输入既非 `HeadDead` 也非 `BodyDead`（`exec_wait_not_dead`） |
| `theories/Wait.v` | 等待的活性：可执行层只在头部未收齐、或头部已通过全部检查后读内容时等待（`exec_wait_head`），`spec_sound` 的等待分支由此成立 |
| `theories/Catalogue.v` | 决策点目录 `Point`、`RfcChoice`，与 `Profile` 记录互转 |
| `theories/Ambiguity.v` | 接受分支的完备性、边界唯一性、拒绝分支的宽松性反例 |
| `theories/Stream.v` | 一条连接上的请求序列 `stream`、`Agree`，以及跨 profile 的前缀一致性 |
| `theories/Deviation.v` | 偏差层：chunk 行与 trailer 节的 `ChunkDev`、`XChunked`（curl 式「读到 LF」「数据后 CR 串」由 `XChunkedL` 读），字段节的 `HeaderDev`、`XFields`（含保留坏名字、剥单独 CR、折行保留空白） |
| `theories/NgxChunked.v` | nginx 1.31.10 `ngx_http_parse_chunked` 的函数模型及其精化、偏差必要性、与 RFC 接收方的分帧一致 |
| `theories/NgxHeaders.v` | nginx 1.31.10 `ngx_http_parse_header_line` 的函数模型及其精化、四条偏差的必要性、与 RFC 接收方的字段节一致 |
| `theories/NgxReqLine.v` | nginx 1.31.10 `ngx_http_parse_request_line` 的函数模型、与偏差文法 `NgxRL` 的精化、四条偏差的必要性 |
| `theories/NgxReq.v` | nginx 1.31.10 整条请求的组合（请求行、头部行、chunked 与 `ngx_http_request.c` 里的检查）；`ngx_req_agree` 分帧一致，偏差见证 |
| `theories/NgxLength.v` | nginx 的 `Content-Length` 读数 `NgxReq.atoof`：成功时每个字节都是数字，数值不小于已读部分（`atoof_ok`）；供联合模型 `RespHead.v` 使用 |
| `theories/NgxConn.v` | nginx 的客户端连接保持 `ngx_keep` 与 RFC 9112 §9.3 `persistent` 的对照（`ngx_keep_no_conn`、`ngx_keep_close_one`）；多行 Connection、子串匹配的偏差在 `NgxReq.v` |
| `theories/NgxResp.v`、`theories/NgxRespAgree.v` | nginx 作反向代理读上游响应的函数模型（状态行、HTTP/0.9 回退、长度判定）与五条偏差；`ngx_resp_agree`：与 RFC 客户端读出同一状态码和内容并停在同一字节 |
| `theories/NgxFwd.v` | nginx 写回客户端的响应（默认 proxy 配置）与 RFC 的对照，不拆分定理 |
| `theories/NgxCache.v` | nginx `proxy_cache` 作为 RFC 9111 缓存的实例 `ngx_cfg`，`ngx_store_sound` 与有效期偏差 |
| `theories/NgxH2.v`、`theories/NgxH3.v` | nginx 的 HTTP/2、HTTP/3 接收方（头部节与 DATA 帧的流状态视图）对照 RFC 9113/9114 模型，偏差只来自源码转写 |
| `implementations/nginx/bridge/Bridge*.v` | nginx 的函数模型与 nginx 纯模型（`implementations/nginx/model`，VST 证明在 `implementations/nginx/proofs`）等价：请求行（含交给 `ngx_http_validate_host` 的主机）、chunked、头部行、`validate_host`，以及写出器 `ngx_http_proxy_create_request`（`create_request_bridge`，默认配置），所以 fv-http 的 nginx 定理说的就是 C 代码；见 `docs/nginx-bridge.md` |
| `implementations/nginx/bridge/Impl*.v` | 实现精化（IR01–IR08）：nginx HTTP/1.1 路径的实现层连接状态机（`c->buffer`、`recv()` 任意分片、判定、写上游、关闭），请求判定 `c_req` 由 VST 证明所用的纯模型组合而成（`c_req_refines`），单步模拟到 `ChainTrace.JStep`（`csim`、`creach_jreach`），写出字节即 `qw_bytes_sp`（`cwrite_bridge`），`ChainSecure1` 传递到实现（`impl_chain_secure`，非空见证 `impl_sat`）；可信基逐项见 `docs/impl-refinement.md` |
| `implementations/nginx/bridge/ImplScope.v`、`ImplRaw.v` | 假设消解与输入域（AD）：`AllFwdable` 拆成部署前提 `HostCfg` 与请求条件 `TargetFieldsOk`（`ok_of_split`），method 条件与长度界由 nginx 判定和连接推出（`c_req_method_token`、`conn_body_le`、`impl_chain_secure_scoped`），nginx 接受而超出范围的见证（`c_req_accepts_bad_target`、`c_req_accepts_ctl_value`）；客户端发任意字节（截断、分片、提前关闭）时 hop 2 不走私（`impl_raw_secure`、`raw_closed_frozen`）；输入域分类见 `docs/input-domains.md` |
| `implementations/nginx/bridge/ReqLineUri.v`、`ImplTarget.v` | IR2-T4：nginx 转发的 target 由 C 代码算出：`uri_start .. uri_end` 与 `empty_path_in_uri` 等于模型 target 的 `uri_of`、`em_of`（`reqline_uri`、`c_uri_bridge`）；absolute-form 请求 nginx 只转发 path（`c_req_abs_target`），与原样转发的 `Pair.ngx_fwd` 不同，`impl_chain_secure_scoped` 因此只覆盖 origin-form，`impl_raw_secure` 按实际转发的请求陈述 |
| `implementations/nginx/bridge/HeaderLowcase.v`、`ParseResume.v` | IR2-T6、T7：调用方填的 `lowcase_key` 在每个保留字段上就是小写名字，取自 VST 模型的 `lowcase_header`、`lowcase_index`（`parse_lowkey`、`hcaller_lowcase`）；头部行与 chunked 在 `NGX_AGAIN` 后从保存的状态续读，与一次读完相同（`parse_two_calls`、`chunked_two_calls`） |
| `implementations/nginx/bridge/ImplTiles.v` | AD2：每个已提交请求是 nginx 在客户端字节一个连续区间上的判定（`WireSlice`），各次提交消费的区间按序首尾相接、不重叠（`Tiles`，`ngx_req_suffix`、`tiles_accept`，接入 `ImplScope.buf_inv` 与 `ImplRaw.impl_raw_secure`）；主定理的写出步用 C 模型算出的 `lowcase_key`（`HeaderLowcase.c_keys_bridge`、`ImplConn.cwrite_k_bridge`）；头部行与 chunked 的任意次续读（`ParseResume.parse_calls`、`chunked_calls`）；任意字节连接上不依赖 `RawScope` 的来源保证与严格推进（`ImplRaw.raw_tiles`、`raw_progress`，`ImplTiles.tiles_count`）；组合与依赖审计见 `docs/assurance-closure.md`、`scripts/impl-deps.py`（源码）与 `scripts/impl-deps-term.py`（证明项） |
| `implementations/nginx/bridge/ImplPool.v` | 连接池（CP）：任意多个客户端与上游连接，上游连接按租用（`LIdle`、`LBusy`、`LGone`）在客户端之间复用（`keepalive`）；每个上游连接上后端读到的请求逐条是其上转发请求的像（`pool_secure`），第 k 条来自唯一一个客户端在它自己字节的一个连续区间上的提交（`pool_isolation`），不会混合或错归两个客户端的字节；转发记录、租用唯一、关闭后冻结（`pool_log`、`pool_lease_one`、`pool_gone_frozen`）；单连接模型 `ImplRaw` 是一客户端一连接的特例（`raw_embeds`）；两个客户端复用同一连接的非空见证（`Witness.pool_sat`）；见 `docs/connection-pool.md` |
| `implementations/nginx/bridge/ImplRRCorr.v` | ES139：ImplRR 的交付作为 ES-V-E 的事件对应（`rr_corr_owner`、`rr_corr_partial`）；ES159：RFC 写方写出的交换被满足 `ExchangeRefines` 的读方读回（`rr_written`）；ES169：交换读方对停止的判定与 RFC 读方一致（`rr_conn_class`） |
| `implementations/nginx/bridge/ImplRR.v`、`ImplRRWit.v` | 请求与响应关联（RR）：请求实例 id 与其客户端、提交序号、字节区间（`rr_instance`）；每个上游连接的等待队列（`rr_queue`）；响应按 RFC 9112 §9.2 交给最早等待的请求、交给发出它的客户端、不重复（`rr_owner`、`rr_unique`）；只读请求发出后到达的字节（`rr_read`）；一次交换止于最终响应（`rr_exchange_shape`）；归还须已有最终响应且无未读字节，停用的连接冻结（`rr_dead_frozen`）；后端合规时客户端收到的是对它自己请求的回答（`rr_e2e`）；两客户端复用一个连接各得其答的见证（`rr_sat`），以及把临时响应当最终响应时响应交给别的客户端的反例（`naive_leak`）。RRC：四个下标显式绑定的端到端定理（`rr_e2e_indexed`）；交换剩余是输入后缀且严格消费（`exchange_suffix`）；响应区间铺满连接字节（`rr_resp_tiles`）并与请求实例合并（`rr_instance_resp`）；FIN 与关闭后的冻结（`rr_fin_frozen`、`rr_bclosed_frozen`）与投递上界（`rr_deliver_bound`）；读者契约 `ExchangeRefines` 及端到端定理对满足契约的读者成立，`rfc` 满足而 `naive` 不满足（`naive_not_refines`）；见 `docs/request-response.md`。RC：响应输入域 `ResponseDomain`、受限合同 `ExchangeRefinesOn`、`refines_on`、`ciy_dom`，`ciy_read`、`ci_reach` 与端到端定理只假设受限合同；见 `docs/response-contract.md` |
| `implementations/nginx/bridge/ImplSD.v`、`ImplSDWit.v` | 主线与请求走私定义的对接（INT）：把每个上游连接投影为 SD 的偏移配置，请求方向取 nginx 的写出终点与后端的读取记录，响应方向取后端的回答终点与 nginx 读出的交换终点；精确读者下读取记录即写出终点（`exact_runrec`）；请求方向满足 `SDSpec.SmugglingFree`，不违反 K3、K5、`Desync`（`pool_sd_k3`、`pool_sd_free`、`pool_sd_k5`），消息 `j` 恰是为第 `j` 条记录写出的字节（`pool_sd_instance`）；后端只写回答且读者满足 `ExchangeRefinesOn ResponseDomain`（RC）时响应方向同样成立（`rr_sd_k3_resp`、`rr_sd_free_resp`、`rr_sd_k5_resp`）；两个方向与 `rr_e2e_indexed` 绑定到同一个 `j`（`int_secure`）；`rr_sat` 满足全部前提（`int_sat`），违约读者在响应方向违反 K3（`naive_resp_k3`）；见 `docs/integration.md` |
| `implementations/nginx/bridge/ImplEA.v`、`ImplEAWit.v` | 端到端可信保证（EA）：消息终点作为独立观察，任何 `MsgFaithful` 的 `me` 都等于消费记录（`exact_me_ce`、`pool_sd_me`）；观察充分性 `Sufficient`，偏移观察能判定 K1、K3、K5，不能判定 K4 与归属（`off_not_sufficient_k4`、`off_not_sufficient_owner`）；统一安全谓词 `IntSafe`（`int_safe`）；实现覆盖 `CoveredRR`、前向模拟 `FSim`、安全性传递 `impl_secure`；部署假设 `Deploy`、环境 `Env`；`ImplRaw` 的请求方向 `raw_req_safe`；非空实例 `ea_sat`；见 `docs/end-to-end-assurance.md` |
| `implementations/nginx/bridge/ImplEA2.v`、`ImplEA2Wit.v` | 性质保持精化（EA2）：退化关系 `Rel x s := s = rinit` 满足前向模拟与覆盖而结论空真（`degenerate_*`）；与实现、模型无关的安全观察 `RObs`/`SafeObs`，实现观察 `oi` 与模型观察 `om`；观察保持契约 `ObsPreserved`；通用传递定理 `ea2_transfer`（步覆盖 ∧ 观察保持 ∧ 模型安全 ∧ 部署假设传递 ⟹ 实现自身安全）；RR 观察充分性 `rr_obs_sufficient`；`ImplRaw` → 池的实例 `raw_impl_secure`；`ImplRaw` 自己的非空运行 `ea2_sat`；见 `docs/end-to-end-assurance.md` 第 5 节 |
| `implementations/nginx/bridge/ImplEA3.v` | 行为精化与双向传递（EA3）：步覆盖与覆盖等价且严格弱于前向模拟（`stepcov_iff_covered`、`stepcov_not_fsim`）；带模型步的前向模拟 `FSimStd` 与传递定理 `ea3_transfer`；`ImplRaw` 到池的前向模拟 `raw_fsim_std` 与全部写出字节 `OutputExact`（`raw_impl_secure_exact`）；双向观察 `BObs`、`BSafe`，`IntSafe` 的分解 `int_safe_decomp`；双向传递 `rr_transfer`；见 `docs/end-to-end-assurance.md` 第 6 节 |
| `implementations/nginx/bridge/ImplBi.v`、`ImplEA3Wit.v` | 单客户端单连接的双向实现模型（EA3-09），状态独立于 RR 模型：`BStep`、关系 `BEmb`、前向模拟 `bi_fsim`、观察保持 `bi_obs_preserved`、实现自身双向安全 `bi_impl_secure`；九步非空运行 `ea3_sat` |
| `implementations/nginx/bridge/BridgeConn.v` | IC04：`ngx_http_process_connection` 的连接类型。fv-http 的 `NgxReq.handle` 在 Connection 行上的结果等于 nginx 纯模型 `SpecConnType.conn_type`（`conn_bridge`、`handle_conn_bridge`）；请求方向的字段值不含 NUL（`ngx_headers_nonul`）；处理链 `c_handle_all` 的 Connection 分支直接取 C 模型，`ImplDecide.t_handle` 用它（`c_handle_all_eq`），从而进入主定理 |
| `implementations/nginx/bridge/BridgeStatusLine.v` | IC08：`ngx_http_parse_status_line`。`NgxResp.srun` 与纯模型 `SpecStatusLine.parse` 在一次整段调用上结果相同（`status_bridge`、`status_bridge_rc`） |
| `implementations/nginx/bridge/ImplNgxResp.v` | IC08：上游响应读者的合同。读到 RFC 读不出的字节的读者不满足全称合同 `ExchangeRefines`（`no_resp_not_refines`）；`ngx_not_refines_*` 是条件性反驳：nginx 的单响应模型在四个见证上读出响应（已证），若完整交换读者也在见证上返回 `Ok` 则不满足全称合同；C 的状态行在 RFC 状态行上给出相同版本、状态码与行尾（`c_status_agree`） |
| `implementations/nginx/bridge/ImplRC.v` | RC：响应读者合同收窄到 `ResponseDomain`。可达读取在域内（`reach_dom`）；`XSuffix` 与语义精化分离（`on_not_suffix`）；域非空（`dom_nonempty`）、受限合同加域上 adequate 时读出每个回答并使读取步可执行（`adequate_on_reads`、`reach_read_enabled`），永不成功的读者被 adequacy 排除（`never_on_vacuous`）；NgxResp 的四个见证在域外（`ngx_witnesses_outside`、`ngx_witnesses_on`）；部署前提逐条写出的 `bi_impl_secure_exact_on`；见 `docs/response-contract.md` |
| `implementations/nginx/bridge/ImplRI.v` | RI：nginx 响应读者的实现精化。完整交换读者 `ngx_exchange`（基于 `NgxResp.ngx_resp`，原因短语从状态行观察）；域内单个最终响应两边一致（`ngx_exchange_rser`、`spec_exchange_rser`），状态行接到 C（`c_status_rser`）；三处偏离的见证与 `ngx_not_refines_on`；受限读者 `ngx_guarded` 满足受限合同（`guarded_refines_on`）与覆盖性合同（`guarded_adequate`、`cover_excludes_refuse`）；端到端 `guarded_xsafe`；见 `docs/response-implementation.md` |
| `implementations/nginx/bridge/ImplSR.v` | SR：安全相关精化。合同分解为边界、内容、连接（`refines_on_iff`）；`XSafe` 不观察连接状态（`xsafe_cnorm`）；单向连接条件的 `SafeRefinesOn` 足以得到 `XSafe`（`safe_xsafe`）；出错关闭步 `BStepE` 与 `err_xsafe`；子域上的可执行性（`reach_read_enabled_on`、`guarded_read_enabled`）；放宽的 nginx 读者 `ngx_relaxed` 与 `relaxed_xsafe`；见 `docs/safety-refinement.md` |
| `implementations/nginx/bridge/ImplSRWit.v` | SR08：边界与内容的必要性见证（`short_unsafe`、`drop_unsafe`） |
| `implementations/nginx/bridge/ImplSR2.v` | SR2：边界与内容合同 `BoundaryContentOn` 足以推出 `XSafe`（`bc_xsafe`、`bc_xsafe_err`），严格弱于 `SafeRefinesOn`（`bc_not_safe`）；只拒绝 1xx 与 CONNECT 的 nginx 读者 `ngx_min` 与 `min_xsafe`；充分、不可删除、必要的区分与可达读取 `ReachRead`；`ImplRR`、`ImplSD`、`ImplEA` 的节现在假设 `BoundaryContentOn`（`_bc` 定理），原定理保留为实例；见 `docs/minimal-contract.md` |
| `implementations/nginx/bridge/ImplSR3.v` | SR3：读者安全的刻画。RR 模型中 `RRSafeIn ⟺ ObservableBoundaryContentOn (EnabledRead ..)`（`safety_characterization`）；长度边界与字节边界（`obs_bc_iff`、`xpad_not_bc`、`byte_boundary_unnecessary`）；使能读取 `EnabledRead`；只看观察的运行等价 `rrstep_obs`；必要性 `obs_necessary` 不依赖任何读者合同；`ImplRR`、`ImplSD`、`ImplEA` 的节现在只假设使能读取处的合同 `ReadContractOn`（`_rc` 定理）；见 `docs/safety-characterization.md` |
| `implementations/nginx/bridge/CallerLine.v` | CC02–CC05：请求行调用方的纯层状态机（读取、AGAIN、清空、搬移），任意分片下等于整条流上的一次解析（`line_caller`）。CPJ 起状态机本身在 `implementations/nginx/model/SpecLineCaller.v`（VST 单元 `ngx_http_process_request_line-proof` 证明合同 `Run` 由它模拟），本文件只留两个包装；见 `docs/caller-composition.md` |
| `implementations/nginx/bridge/CallerHeader.v` | CC06：头部调用方的纯层状态机（读取、AGAIN、清空、按 `header_name_start` 搬移、逐行收下字段），头部结束时等于整条流上的 `hcaller`（`header_caller`）。CPJ 起状态机本身在 `implementations/nginx/model/SpecHeaderCaller.v`；见 `docs/caller-composition.md` |
| `implementations/nginx/bridge/CallerBody.v` | CC07：请求体调用方（chunked：读取、AGAIN、OK、分段取数据、复用缓冲区；定长），NGX_DONE 时等于 `BridgeChunked.caller`（`body_caller_bc`、`length_caller`）。CPJ08 起状态机本身在 `implementations/nginx/model/SpecBodyCaller.v`；见 `docs/caller-composition.md` |
| `implementations/nginx/bridge/CallerCompose.v` | CC08、CC09：三个调用方与 `c_req` 的三次调用对应（`callers_c_req`），`c_req` 与 nginx 模型接受的请求的字段与正文就是调用方的结果（`callers_accept`、`callers_model`）；CPJ08 的统一请求体关系 `BodyRun`（无正文、定长、chunked）与 `body_c_req` |
| `implementations/nginx/bridge/HeaderReads.v` | IC05：`ngx_http_process_request_headers` 的循环跨读取。一行跨多次读取 `line`，循环 `hreads`；任意切分下等于一次读完的 `hcaller`（`hreads_eq`），再由 `headers_bridge` 等于 `NgxHeaders.ngx_headers`（`hreads_bridge`） |
| `implementations/nginx/bridge/ImplLimits.v` | IC07：实现上限。带上限的 nginx（`LStep`：只提交 `within` 上限的请求，超限或超时就关闭）的每一步都是 `ImplRaw` 的步（`lstep_raw`、`lreach_raw`）；`impl_raw_secure` 对任意上限值成立，且转发的每个请求都在上限内（`lim_impl_raw_secure`、`lim_within`） |
| `implementations/nginx/bridge/ImplExact.v` | IC09：双向结论加上完整写出与全局请求 id。`XObs`（`BObs` 加连接上请求的全局 id）、`XSafe`（`BSafe`、`OutExact`、`IdsExact`、id 不重复）；模型满足它（`rr_model_xsafe`），传递定理 `xr_transfer`，`ImplBi` 实例 `bi_impl_secure_exact` |
| `implementations/nginx/model/` | nginx C 函数的纯函数模型（`Spec*.v`），全仓库唯一一份；`implementations/nginx/proofs/` 的 VST 证明说明 C 代码计算它们，`implementations/nginx/bridge/` 把它们接到 fv-http 的 nginx 模型（见 `implementations/nginx/README.md`） |
| `implementations/nginx/proofs/`、`clight/`、`difftest/`、`tools/`、`units.tsv` | 14 个 VST 证明单元（2026-12-19 从 fv-nginx `6cc6359` 移植）：合同与证明、生成 Clight 的 C、手写副本的差分测试、构建与审计工具、逐文件来源；见 `docs/nginx-port.md` |
| `implementations/nginx/model/SpecHeaderCaller.v` | CPJ06–CPJ07：头部调用方的纯层状态机 `HStep` 与观察等价 `obs`（保留的解析器字段不改变可观察结果），来自 fv-nginx `ngx_http_process_request_headers-proof` 第 6 版；同一 VST 单元（`implementations/nginx/proofs/`）证明合同 `chain` 由它模拟（`PrhProj.run_headers_sinv`） |
| `implementations/nginx/model/SpecBodyCaller.v` | CPJ08：请求体调用方的纯层状态机 `KStep`（chunked）与 `LStep`（定长），来自 fv-nginx `ngx_http_request_body_chunked_filter-proof` 第 2 版；同一 VST 单元证明过滤器合同由它模拟（`RbProj.kfinal_proj`、`ostep_proj`） |
| `implementations/nginx/model/SpecLineCaller.v` | CPJ：请求行调用方的纯层状态机与 `line_caller`，来自 fv-nginx `ngx_http_process_request_line-proof` 第 2 版；同一 VST 单元证明合同 `Run` 由它模拟（`run_headers_stream`） |
| `docs/impl-closure.md`、`docs/impl-closure-map.tsv`、`scripts/check-impl-closure.py` | IC：固定版本与配置、C 函数到主定理的对应表（脚本检查）、调用方审计、上限映射、实现级 Assurance Matrix |
| `docs/response-contract.md` | RC：响应读者合同收窄到 `ResponseDomain`，RC01–RC10 的定理、各层前提与依赖审计 |
| `implementations/nginx/bridge/ImplContractEA.v` | 解析器契约到 EA3（BK08–BK10）：单连接状态机 `cstep`，契约推出 `FSimStd`（`contract_fsim`），观察保持与模型安全 `SafeConn`，传递定理 `contract_impl_secure`，独立实现的集成实例 `indep_impl_secure`；见 `docs/impl-evidence.md` 第 17 节 |
| `implementations/nginx/bridge/ImplLifecycle.v` | 连接生命周期（BL07–BL10）：接受、等待、拒绝、EOF、关闭的状态机 `lstep`，单向状态关系与 `contract_life_fsim`，生命周期安全 `SafeLife`（`indep_life_secure`），拒绝不被精化 `refusal_one_way`，服务请求的可达性 `service_reachable` 与非空见证 `nonvacuous`，集成基线 `indep_baseline`；BM 起含关闭断言 `read_close`、`life_status`；见 `docs/impl-evidence.md` 第 18、19 节 |
| `implementations/nginx/bridge/ExtLifecycle.v` | Profile v2 的扩展生命周期安全（BU07–BU10）：到任意良构参考解析器的模拟型精化给出 EA3 前向模拟 `sim_life_fsim`，`SafeLifeM`，总定理 `ext_life_secure`，无类别时恢复 v1（`safelife_ext_empty`、`ext_life_v1`），实例 `zp_life_secure`、`zp_beyond_v1`、`fam_life_ext`；见 `docs/impl-evidence.md` 第 27 节 |
| `implementations/nginx/bridge/ExtInstance.v` | BV10：与参考解析器不同、残差非空的实现 `zq` 经 `ext_life_secure` 得到扩展生命周期安全（`zq_life_secure`、`zq_core_closed`）；见 `docs/impl-evidence.md` 第 28 节 |
| `implementations/nginx/bridge/ExtSelect.v` | BW09–BW10：选择算法认证的每个参考给出扩展生命周期安全（`verdict_unique_life`、`verdict_many_life`），多消息可达实例 `ib_two_requests`；见 `docs/impl-evidence.md` 第 29 节 |
| `implementations/nginx/bridge/ProfileV2Life.v` | BX01：Profile v2 基线经 EA3 的部分 `V2Lifecycle`（`v2_lifecycle_baseline`）；见 `docs/profile-research-summary.md` 第 2 节 |
| `implementations/nginx/bridge/ImplFamily.v` | 独立实现族的总定理（BM10）：`fam_total`、`fam_family`、`fam_close`；见 `docs/impl-evidence.md` 第 19 节 |
| `theories/ReqFwdSp.v` | 字段行写成「name: value」的转发请求 `qser_sp`（nginx 真正写出的形式）：严格读者读回 `qser_sp_roundtrip`，nginx、HAProxy、RFC 后端把冒号后的 SP 当 OWS 读掉 `faithful_sp_ngx`/`hap`/`spec`，配对 `pair_ngx_ngx_sp`、`pair_ngx_hap_sp`、`pair_ngx_rfc_sp` |
| `theories/HapReqLine.v` | HAProxy 3.5.0 `h1_headers_to_hdr_list` 请求行部分的函数模型 `hap_reqline`、与 `HapRL` 的精化、与 RFC `ReqLine`/`Head` 的对齐，以及 HAProxy 的 RFC profile `hap_profile` |
| `theories/HapHeaders.v` | HAProxy 3.5.0 字段节状态机与逐字段索引（Transfer-Encoding、Content-Length、Connection、Upgrade、Host、带 `_` 的名字）的函数模型；`hap_headers_refines`：模型恰好是 `Fields hap_profile` 再经 `index_all` |
| `theories/HapTrusted.v` | HAProxy 3.5.0 trusted 加固集合下的字段节函数模型 `hap_headers_t`（obs-fold 改写成空格、保留 CTL 与带 `_` 的名字、CL 前导零裁掉、相同的重复 CL 合并）；`hap_trusted_conservative`、`hap_trusted_fields`：untrusted 接受的字段节 trusted 以同样的标志与停止位置接受；各项放宽各有见证，`trusted_fold_htab` 说明 HTAB 开头的折行不是 RFC 的 obs-fold 读法 |
| `theories/HapChunked.v` | HAProxy 3.5.0 chunked 解析（chunk-size 上限 2^52、严格的 chunk-ext、trailer 过滤）的函数模型；chunk-ext 自动机与 RFC 文法等价，`hap_chunked_refines`，与任意 profile 的分帧一致 |
| `theories/HapReq.v` | HAProxy 3.5.0 整条请求的组合（URI/Host 检查、CL/TE 决策、版本、CONNECT 无内容、mux_h1 的 422/413/websocket 检查）；`hap_req_agree` 分帧一致，五条偏差的见证；所有见证都在编译出的 haproxy 3.5.0 上复现过 |
| `theories/HapConn.v` | HAProxy 的客户端连接保持：`hap_keep_rfc`、`hap_req_close`，两行 Connection 的见证 |
| `theories/HapResp.v` | HAProxy 作反向代理读服务器响应的函数模型（untrusted 加固集合）、与每个 RFC 响应 profile 的分帧一致、三条偏差 |
| `theories/HapFwd.v` | HAProxy `mux_h1` 写回客户端的响应与 RFC 的对照 |
| `theories/HapCache.v` | HAProxy cache 作为 RFC 9111 缓存的实例 `hap_cfg`，`hap_store_sound` 与偏差 |
| `implementations/haproxy/` | VST 证明（Rocq 9.1.1、VST 2.17、CompCert clightgen）：HAProxy 3.5.0 的 `http_char_classes` 表、`hex2i`、`h1_parse_chunk_ext` 和 chunk-size 行解析、`http_parse_cont_len_header` 的 C 代码计算 `model/` 中的函数；经 `Verif/Bridge.v` 接到 `HapChunked.v`、规范关系 `CLine` 与 `HapHeaders.cl_parse`；去 goto 改写由差分测试支撑，可信基见其 README；`model/` 与 `bridge/` 在根目录的 dune 构建里，其余不在 |
| `implementations/haproxy/h1/` | `h1_headers_to_hdr_list` 在 CompCert Clight 小步语义上的证明（不去 goto，**进行中**）：请求行与头部的各个标签、`http_msg_complete_header`（`step_complete`）、`http_msg_last_lf` 整块（URI 形式、scheme 与 authority、authority 与 Host 的一致性、补 Host、最后的 TE/CL 规则；`step_lastlf`，`LastLf.v` 等）、头部段的组合（`HdRun.v` 的 `hdrs_ok`），以及请求行 → 头部段 → `last_lf` 的整体组合 `rq_hdrs_ok`（`H1Run.v`：从任一请求行标签出发走到三台机器组合给出的出口，出口处的标志与 `hdr[]` 表由模型给出）已证；被调函数的契约落实、函数入口与收尾（包成 `Callstate`/`Returnstate` 的函数规范）、与 `HapReqLine.v`/`HapHeaders.v` 模型的对应还没做，见 `implementations/haproxy/README.md` |
| `theories/Llhttp.v` | llhttp 9.5.0（Node.js 26.15.0 的 HTTP 解析器）请求方向的函数模型：按 llparse 状态图逐状态转写的请求行、字段节（含 Content-Length / Transfer-Encoding / Connection / Upgrade 自动机）、chunked、一条消息 `ll_req` 与一条连接 `ll_stream`，Node.js 默认配置（不开 lenient 标志） |
| `theories/LlhttpHeaders.v` | Node.js 的 RFC profile `node_profile`；`ll_headers_refines`：llhttp 的字段节状态机恰好是 `Fields node_profile` 再经逐字段的 `lindex_all`（头部与 trailer 都成立） |
| `theories/LlhttpReq.v` | `ll_reqline_back`（llhttp 读完的请求行的形状）、`ll_chunked_agree`、`node_req_agree`：llhttp 与任何 profile 都接受时方法、target、版本、字段节相同，除升级提前退出外内容与边界也相同 |
| `theories/LlhttpResp.v` | Node.js 客户端方向（llhttp 读响应）：状态行 `ll_status`、Node 回调与 `after_headers_complete` 的分帧 `ll_resp`、1xx 交换 `ll_resps`；`node_resp_agree`、`node_exchange_agree`：llhttp 与任何 response profile 都接受时读法相同（CONNECT 非 2xx、Transfer-Encoding 非纯 token 列表、意外 101 除外，各有见证） |
| `theories/NodeReq.v` | Node.js 的十八条偏差（D1–D18）写成定理，带见证；Node.js 读循环 `node_feed`（同一串字节分几次读决定 Upgrade 之后的字节是否被丢掉）；所有见证都在 Node.js 26.15.0 上复现过（`validation/node/`） |
| `theories/TomcatProfile.v` | Apache Tomcat 11.0.30 的 profile `tomcat_profile`（只有定义，没有定理；依据与实测见 `docs/tomcat-profile.md`），抽取后可用 `fvh_server PORT tomcat` 运行 |
| `theories/NgxTomcat.v` | nginx 与 Tomcat 的配对（Tomcat 一侧是 profile 模型 `tomcat_profile` 加请求行偏差 D1/D2，不是代码级证明）：`xreq_write`（nginx 写出的请求上 D1、D2 不触发）、Tomcat 后端类 `tomcat_be`（含限制、懒读体后关闭）、`pair_ngx_tomcat`（默认、keep-alive、任意不碰分帧头的 `proxy_set_header`）、`pair_ngx_ws_tomcat`（WebSocket 隧道）、`pair_ngx_tomcat_abort`，见证 `ngx_set_cl_smuggles`；Tomcat 上的应用在前 `pair_tomcat_ngx`；relaxed 配置与 RFC 之外的 target：target 不透明引理 `xreq_write_vis`、`pair_ngx_tomcat_relaxed`；见 `docs/pair-nginx-tomcat.md` |
| `theories/NgxNgx.v` | nginx 串联 nginx 的细化：解析器不往后看 `ngx_req_ext`、截断请求不被接受 `ngx_req_cut`、nginx 读循环上的前缀定理 `ngx_rd_prefix`（任意读切分、提前回应后关闭、末尾截断、隧道）；配置与偏差合在一个前端类 `ngx_front_x`（默认、keep-alive、WebSocket、非分帧 `proxy_set_header`、字段值 CTL、不透明 target），`pair_ngx_ngx_x`、`pair_ngx_ngx_reads`、`pair_ngx_ws_ngx`；见证 `ngx_ngx_set_cl_smuggles`、`ngx_ngx_set_te_smuggles`、`ngx_ngx_uri_var_smuggles`（`$uri` 进 `proxy_pass`）、`ngx_ngx_ka_101_smuggles`；见 `docs/pair-nginx-nginx.md` |
| `theories/CurlProfile.v` | curl 8.24.0（libcurl 的 HTTP/1.1 客户端）的**响应** profile `curl_rprofile`，抽取后可用 `fvh_resp curl` 读响应；依据、定理与实测见 `docs/curl-profile.md` |
| `theories/CurlCore.v`、`theories/CurlResp.v` | curl 8.24.0 读响应的函数模型 `curl_resp`：状态行（含 `HTTP/` 回退成 200）、行收集与折行、`Curl_verify_header`、Content-Length / Transfer-Encoding / Connection 的处理、逐字节的 chunked 解码器、1xx 循环、字段节中途关闭时的处理 |
| `theories/CurlRespDev.v` | curl 的十三条偏差（C1–C10、C12–C14）、四条限制和说明 N6 都写成关于模型的定理，带见证；大多数对所有 `RProfile` 全称量化（curl 接受、每个 profile 都拒绝），C5、C9、C13 是两边都接受但切法不同 |
| `theories/CurlRespAgree.v`、`theories/CurlChunkAgree.v` | `curl_sl_agree`：curl 与 RFC 收方都接受的状态行读出相同的状态码和版本；`curl_chunked_agree`：两边都接受的 chunked 内容读出相同的数据并停在同一字节 |
| `theories/CurlRespFull.v` | `curl_resp_agree`：curl 与 RFC 收方都接受的整个响应读出相同的状态码和内容并停在同一字节；`curl_exchange_agree`：含 1xx 的整次交换；前提分别排除 C5、C7、C9、C13 |
| `theories/PingoraChunked.v` | Pingora 0.9.1 的 chunked 读取（httparse 1.10.1 `parse_chunk_size` 加 Pingora 的数据与 trailer 读取）的函数模型；`pg_chunked_agree` 与任意 profile 分帧一致，五条偏差与一条与 LF 结束读者的切分分歧 |
| `theories/PingoraReq.v` | Pingora 0.9.1 读请求的函数模型（httparse 请求行与字段节、URI 转义重解析、authority/TE/CL 校验、只读第一行 Connection）；`pg_req_agree` 分帧一致（字段节归约到 HAProxy 已证的 `XFields`），`esc_default_ok`，七条偏差，`pingora_profile`；见 `docs/pingora-profile.md` |
| `theories/PingoraResp.v` | Pingora 0.9.1 读上游响应的函数模型（状态行、1xx/101/204/304/HEAD、TE 只看最后一个元素、Content-Length、读到关闭、连接复用）；六条偏差的见证 |
| `theories/PingoraRespAgree.v` | `pg_resp_agree`：Pingora 与任何响应 profile 都接受的最终响应读出相同的状态码、字段节、内容和停止位置（前提排除 S1–S4） |
| `theories/PingoraFwd.v` | Pingora 0.9.1 的上游请求写出器 `pg_fwd`（是 `qser` 的实例）、Pingora 与 Node.js 作后端的 `faithful` 证明，以及 Pingora、nginx、HAProxy、Node.js 两两组合的配对定理；见 `docs/forwarding-models.md` |
| `theories/Browser.v` | 浏览器作 HTTP/1.1 客户端（client-side desync）：网页能让浏览器发什么 `fetch_allowed`（Fetch 标准、Chromium 禁用字段/方法表）、浏览器写出的请求 `br_write`（页面碰不到分帧，`br_write_framing`、`br_write_ok`）、Chromium 与 Firefox 的连接复用策略 `chrome_reuse`/`firefox_reuse`（从源码读出，没有规范）；浏览器与任何 RFC profile、nginx、HAProxy、Node.js、Tomcat 后端类、提前回应后关闭的服务器的配对定理 `pair_browser_*`，`BodyDev` 服务器的安全条件 `pair_browser_xspec`、`browser_get_only_safe`，见证 `csd_smuggles`、`csd_hijack`、`cors_options_smuggles`；见 `docs/browser-client.md` |
| `theories/NgxNode.v` | nginx 与 Node.js 的配对：D18 的精确范围 `node_req_agree_te`、llhttp 不往后看 `ll_req_indep`、Node 读循环上的前缀定理 `node_reads_prefix`，nginx→Node 默认与 WebSocket 配置的定理、无 `upgrade` 监听器时的读切分走私见证 `ngx_ws_split_smuggles`，Node→nginx `pair_node_ngx`；见 `docs/pair-nginx-node.md` |
| `theories/HapFwdPos.v` | HAProxy 把重新生成的 Content-Length 写在原分帧字段位置的转发模型与配对定理 |
| `theories/NgxUri.v` | nginx 1.31.10 的 URI 规范化 `ngx_norm`、`ngx_escape_uri`、`proxy_pass` 写给上游的 target，带 URI 部分时的配对定理，以及 nginx 路由路径与上游路径不同的三个见证 |
| `theories/EnvoyProfile.v` | Envoy 1.40.2（QUICHE BalsaFrame）的 H1 profile `envoy_profile`（依据与实测见 `docs/envoy-profile.md`），抽取后可用 `fvh_server PORT envoy` 运行 |
| `theories/EnvoyReq.v` | Envoy 作接收方（profile 模型 `envoy_profile` 加 D1–D7，不是代码级证明）：读法 `EnvReq`，中间件写法上偏差不触发 `env_write`，Envoy 后端类 `envoy_be` 与 `envoy_faithful`，体读法的限制 `env_body_te_cl` 等，七条偏差的见证 `env_d1_witness` … `env_d7_witness`；见 `docs/pair-envoy.md` |
| `theories/EnvoyPair.v` | Envoy 写给上游的请求 `env_fwd`（读源码写出）与 `env_fwd_is_qser`；Envoy 在前 `pair_env_rfc`/`ngx`/`hap`/`tomcat`/`env`，在后 `pair_ngx_env`、`pair_hap_env`、`pair_pg_env`；WebSocket 与通用升级 `pair_ngx_ws_env`、`pair_env_ws_rfc`、`pair_env_ws_env`；提前回应 `pair_env_abort`、`env_drops_expect`；路由 `env_reads_hosts`、`env_pool_first_routing`；走私见证 `env_set_cl_smuggles`、`env_generic_upgrade_smuggles`；见 `docs/pair-envoy.md` |
| `theories/GoProfile.v` | Go 1.27.5 net/http 服务器的 H1 profile `go_profile`（读源码得出，**未实测**；覆盖 Caddy、Traefik 等用标准库的程序），见 `docs/go-profile.md` |
| `theories/GoReq.v` | Go 作接收方（profile 模型加 G1–G9，不是代码级证明）：读法 `GoReq`，中间件写法上偏差不触发 `go_write`，Go 后端类 `go_be` 与 `go_faithful`，限制 `go_body_te_other`，九条偏差的见证 `go_d1_witness` … `go_d9_witness` |
| `theories/GoPair.v` | `httputil.ReverseProxy` 写给上游的请求 `go_fwd`（读源码写出）与 `go_fwd_is_qser`、`go_front_ok`；Go 在前 `pair_go_rfc`/`ngx`/`hap`/`tomcat`/`env`/`go`，在后 `pair_ngx_go`、`pair_hap_go`、`pair_pg_go`、`pair_env_go`；升级 `pair_go_ws_rfc`、`pair_go_ws_go`、`pair_ngx_ws_go`；走私见证 `go_raw_te_smuggles`；见 `docs/pair-go.md` |
| `theories/GoResp.v` | Go 的响应方向：读上游响应的模型 `GResp`、读者类 `go_rd` 与 `go_rfaithful`，Go 服务器写响应 `go_rw`、`go_writes_ok`；响应配对 `rpair_go_ngx`/`hap`/`tomcat`/`env`/`go`、`rpair_ngx_go`、`rpair_hap_go`、`rpair_pg_go`；偏差见证 `go_r1` |
| `theories/ApacheProfile.v` | Apache httpd 2.4.72 的 H1 profile `apache_profile`（依据与实测见 `docs/apache-profile.md`） |
| `theories/ApacheReq.v` | httpd 作接收方（profile 模型 `apache_profile` 加 A1–A6，不是代码级证明）：读法 `ApReq`，中间件写法上偏差不触发 `ap_write`，httpd 后端类 `apache_be` 与 `apache_faithful`，体读法的限制 `ap_body_cl_dup`、`ap_body_te_semi`、`ap_te_cl_closes`，六条偏差的见证 `ap_a1_witness` … `ap_a6_witness`；见 `docs/pair-apache.md` |
| `theories/ApachePair.v` | mod_proxy_http 写给上游的请求 `ap_fwd` 与 `ap_fwd_is_qser`；httpd 在前 `pair_ap_rfc`/`ngx`/`hap`/`tomcat`/`env`/`ap`，在后 `pair_ngx_ap`、`pair_hap_ap`、`pair_pg_ap`、`pair_env_ap`；WebSocket `pair_ngx_ws_ap`、`pair_ap_ws_rfc`、`pair_ap_ws_ap`；CVE-2023-25690 式 CRLF target 的走私见证 `ap_crlf_target_smuggles` 与 2.4.72 的检查 `ap_canon_refuses`；见 `docs/pair-apache.md` |
| `theories/ApacheResp.v` | 响应方向：httpd 的写法 `ap_rw`（`ap_writes_tc`：是 Tomcat 写法的特例）、httpd 读法类 `ap_rd` 与 `rfaithful_ap`；`rpair_ap_ngx`/`hap`/`tomcat`/`ap`、`rpair_ngx_ap`、`rpair_hap_ap`、`rpair_pg_ap`；见 `docs/pair-apache.md` |
| `theories/NgxH2Pair.v` | HTTP/2、HTTP/3 客户端经 nginx 到后端：nginx 的降级就是 `NgxH2.ngx_h2_section`（`NgxH3.ngx3_section`）的结果再经 `Pair.ngx_fwd`（`ngx_v2_fwd`）；H2/H3 新增的偏差（字段值两端空白）放进写出类 `qw_ok_ws`，往返定理 `qser_roundtrip_ws`，nginx、HAProxy、RFC、Tomcat 在其上 faithful；`ngx_h2_front_ws`、`ngx_h3_front_ws`；配对 `pair_h2_ngx_ngx`/`hap`/`rfc`/`tomcat`（及 `h3`）、`pair_v2_ngx_env`/`node`/`pg`，中途失败 `pair_v2_ngx_abort_ngx`/`rfc`，响应方向 `rpair_v2_ngx_*`；通用翻译器接实现后端 `trans_pair_h2`、`trans_pair_h2_chunked`；见 `docs/pair-h2-nginx.md` |
| `theories/NgxH2Witness.v` | H2 输入的计算见证：`proxy_set_header Content-Length 0`（`h2_set_cl_smuggles`）、`$uri` 进 `proxy_pass`（`h2_uri_var_smuggles`），不检查渲染的翻译器的两条见证经 nginx 没有输入（`ngx_refuses_unchecked_witnesses`），两端空白在覆盖内（`edge_ws_covered`） |
| `theories/HapH2.v`、`theories/EnvoyH2.v` | HAProxy 3.5.0、Envoy 1.40.2（nghttp2 1.66.0 / QUICHE）的 HTTP/2、HTTP/3 接收方：读取器返回 H1 一侧要写的方法、target、字段与 Content-Length（HAProxy 任意加固配置，Envoy 任意 `headers_with_underscores_action`）；与 RFC 9113/9114 模型对照的偏差见证（值两端空白、Host 与 `:authority`、target 改写、坏名字丢弃等）；见 `docs/pair-h2-hap-envoy.md` |
| `theories/HapEnvH2Pair.v` | HTTP/2、HTTP/3 客户端经 HAProxy 或 Envoy 到后端：降级就是 `Pair.hap_fwd_req`、`EnvoyPair.env_fwd`（`env_fwd_dev`）；写出在 `qw_ok_ws` 里（`hap_v2_front_ws`、`env_v2_front_ws`，前提 target 是路径、恰一个合法 Host）；配对 `pair_h2_hap_*`/`pair_h3_hap_*`、`pair_h2_env_*`/`pair_h3_env_*`（nginx、HAProxy、RFC、Tomcat 后端），中途失败 `pair_v2_hap_abort_rfc`、`pair_v2_env_abort_rfc`；见 `docs/pair-h2-hap-envoy.md` |
| `theories/Waf.v` | WAF 作为检查器：ModSecurity v3（libmodsecurity 3.0.18 + ModSecurity-nginx 1.0.5）与 Coraza 3.8.1 检查宿主解析好的请求；内容上限与超限动作 `waf_cfg`/`waf_body`（两者在边界差一个字节，`coraza_rejects_at_limit`）；`waf_no_bypass`：任意前端类、忠实后端、内容完整检查时，后端执行的请求按位置就是规则检查并放行的请求；ModSecurity 在 nginx 里的实例 `msn_no_bypass_*`（nginx、HAProxy、RFC、CL.0、httpd 后端，H2/H3 客户端），ModSecurity v2 在 httpd 里的实例 `msa_no_bypass_*`，Coraza 在 Go `net/http` 里的实例 `coraza_no_bypass_*`，进程内 `inproc_no_bypass`；bypass 见证 `partial_bypass`（ProcessPartial，无需解析分歧）、`msn_set_cl_bypass`、`msn_cl0_bypass`、`msn_uri_var_bypass`、`msn_ws_101_bypass`；见 `docs/waf.md` |
| `implementations/curl/proofs/verif_strnum.v` | 用 VST 2.17 证明 curl 的 C 函数 `str_num_base`（`implementations/curl/c/curl.c`，原样拷出）计算的就是模型里的 `CurlCore.str_num_base`；Content-Length 和 chunk-size 都经它读数。构建：`nix develop .#vst`、`implementations/curl/setup.sh`、`make -C vst`，CI 不跑 |
| `implementations/curl/proofs/verif_strparse.v` | 同一文件里的调用方：`curlx_str_number`、`curlx_str_hex`、`curlx_str_passblanks`、`curlx_str_numblanks`、`curlx_str_single`、`curlx_str_newline`，各自满足以模型写出的规格 |
| `implementations/curl/proofs/verif_clength.v` | `http_header_c` 里读 Content-Length 值的循环（原样拷出，C7 的处理在这里）返回成功当且仅当模型的 `CurlCore.cl_loop` 给出结果，且 `k->size`、关闭位与模型一致 |
| `implementations/curl/proofs/verif_verify_header.v` | 用 VST 证明 curl 的 `Curl_verify_header`（函数体原样拷出）在任何 `headerline` 下返回 0 当且仅当模型的 `CurlCore.verify_header` 为真，否则返回 8 |
| `implementations/curl/proofs/verif_chunk.v` | chunk 解码器 `httpchunk_readwrite`（原样拷出）从任意状态、任意输入走到 `CurlCore.chunk_run` 的状态，交给下游的数据和 trailer 行与模型相同，含 17 位 chunk-size 上限和 4096 字节 trailer 上限；`chunk_steps.v` 是逐字节的对齐引理 |
| `theories/Response.v` | 响应方向：status-line、`Resp p eof m`（按请求方法与状态码定长度，含读到连接关闭）、响应 profile `RProfile`（status-line 宽松空白等）、`RAllowed`、可执行层 `spec_resp` 及其可靠性、完备性、单调性、边界唯一性；`Exchange`（1xx 临时响应后接最终响应） |
| `theories/RWait.v` | 响应方向的等待分支（V6）：`Content-Length: zz`、死状态行 `HTTP/1.1 2x`、死 chunk 行都不许等（`rwait_*_not_allowed`） |
| `theories/RRole.v` | 响应接收者角色（用户代理、代理）的见证：`rstrict` 对两种角色都不合规（`ua_must_unfold`、`proxy_must_strip`） |
| `theories/RStream.v` | 一条连接上的响应流：按未完成请求的顺序逐个读交换，遇到关闭、隧道、无效或不完整即停，多余数据不当作响应；跨 profile 前缀一致（`rstream_comparable`） |
| `theories/H1Ser.v` | 发送方：请求序列化 `ser`、可序列化条件 `ser_ok`、往返定理 `ser_roundtrip`；中间方转发 `fwd`（去逐跳字段、按 Content-Length 重新分帧、加 Via、版本改为 1.1）与 `no_smuggling_through_proxy` |
| `theories/RSer.v` | 响应方向的发送方：响应序列化 `rser`、可序列化条件 `rser_ok`（状态码三位、无 TE、1xx/204/CONNECT 2xx 不带 Content-Length、HEAD/304 不带内容、其余以 Content-Length 分帧）、往返定理 `rser_roundtrip`；中间方转发响应 `rfwd` 与 `no_response_splitting_through_proxy` |
| `theories/FwdSer.v` | 代理写回的通用响应写出器：chunked 重编码、读到关闭定界、保留上游 Content-Length 与版本 |
| `theories/Proxy.v` | 代理转发前的改写：absolute-form 时用目标的 authority 重写 Host（`host_rewrite`、`proxy_host_agrees`），TRACE/OPTIONS 的 Max-Forwards 为 0 时自己回答、否则减一且从不生成（`mf_step`、`mf_chain_ends`） |
| `theories/Server.v` | 服务器回什么：`server_ok`（若干 1xx 后一个最终响应；不给 HTTP/1.0 客户端发 1xx；101 只在请求带 Upgrade 时发且只切换到客户端提供的协议；426 带 Upgrade；带 Upgrade 就在 Connection 里列出 upgrade；Expect: 100-continue 加 Upgrade 时先 100 再 101；205 不带内容），`server_exchange_roundtrip`：任何客户端 profile 都把这些响应原样读回 |
| `theories/ClientReq.v` | 客户端的单个请求：`client_ok`（Host 等于目标的 authority；TE 不含 chunked 且在 Connection 里列出 TE；TRACE 不带内容；100-continue 只用于有内容的请求） |
| `theories/Client.v` | 客户端的一条连接（重新导出 `ClientReq.v`）：`pipeline_roundtrip`：只有最后一个请求可以结束持久连接的流水线，被任何服务器 profile 按顺序原样读回；`fwd_end_to_end`：转发不改目标、内容和端到端字段的值与顺序 |
| `theories/LastHop.v` | 最后一跳：absolute-form 转成 origin-form（`origin_target`，OPTIONS 且路径为空时用 "*"，`options_star`）；给 HTTP/1.0 客户端的响应加 Connection: close（`rfwd_client`、`no_persistence_with_http10`）；转发 101 时保留 Upgrade 并加 Connection: upgrade（`rfwd_up_keeps_upgrade`） |
| `theories/Conditional.v` | 验证器与条件请求：三种 HTTP-date 格式（rfc850 两位年份按 50 年规则，`rfc850_year_window`）、实体标签列表（引号内可含逗号和反斜杠）与强/弱比较、按 RFC 9110 §13.2.2 顺序求值的 `eval_pre`（304/412/是否执行 Range），各条“必须忽略”规则都证成了“去掉该字段结果不变”的定理 |
| `theories/Range.v` | Range 请求：解析 ranges-specifier（单位不区分大小写，数字不设上限），`range_decision` 给出 200/206/416，`partial_ranges_in_bounds`、`unsatisfiable_iff`、`partial_order`（按请求顺序返回）、`partial_body_exact`（每段恰是表示的对应字节），Content-Range 的生成与解析及其往返定理 |
| `theories/Cache.v` | HTTP 缓存（RFC 9111）：Cache-Control 解析（未知指令忽略 `unknown_directive_ignored`）、新鲜度寿命（s-maxage > max-age > Expires > 启发式）、`current_age`、`may_store`（no-store、private、Authorization、206 需 Range 支持）、`reuse` 给出 服务/验证/转发/504（no-cache、must-revalidate、Vary、max-stale、无时钟、不安全方法直写）、Age 字段生成、304 字段更新、不安全方法的失效 |
| `theories/CacheMore.v` | 缓存（续）：多份存储响应按 Date 选最新（`select_most_recent`）、验证请求带上 ETag/Last-Modified、缓存内只求值 If-None-Match/If-Modified-Since（缺 Last-Modified 用 Date）、转发 If-None-Match 时不加部分响应的标签、304 只更新验证器匹配的存储响应、HEAD 更新或失效、不完整响应只回答完全覆盖的范围（`from_piece_exact`）、指令的发送语法、代理透传 Cache-Control |
| `theories/HFContext.v` | HF02：请求处理上下文 `ctx`（角色、所选表示、基础响应、Range 支持等）、良构条件 `wf`、方法分类 `selects`，以及源服务器与缓存两种推出的上下文 `origin_ctx`、`cache_ctx`（[`hf-i-a-v1.md`](hf-i-a-v1.md)） |
| `theories/HFConditional.v` | HF03–HF05：准入 `Admit`、各条件的命题、§13.2.2 的关系 `Prec`；与 `Conditional.eval_pre` 的双向对应 `prec_should_iff`、`prec_must_char`、`prec_lax_char`；各公开入口与关系一致 `eval_pre_sound`、`cache_entries_sound` |
| `theories/HFProcessing.v` | HF06–HF09：Range 读法 `Reading`、响应内容 `Gen206`/`Gen304`/`Gen416`、规范关系 `Processing`（SHOULD、MUST 与宽松读法）、参考算法 `exec` 及其可靠性、各响应的适用条件 |
| `theories/HFRegress.v` | HF-F02：旧定义各处偏差的旧读法、见证，以及修正后的入口在同一请求上正确 `hf_d1`–`hf_d14`；旧读法只作历史与回归用 |
| `theories/HFStatus.v` | HF16–HF19：状态码的类与未知状态码的解释 `interpret`、分帧约束 `Framed`、临时响应 `InterimOk`、连接模式 `mode_after`、重定向 `RedirectOk`/`Follows`、错误状态的适用情形 `Holds` 与义务 `ErrorOk`（[`hf-i-b-v1.md`](hf-i-b-v1.md)） |
| `theories/HFMethod.v` | HF12–HF15：抽象应用 `app`、请求所要求的变化 `Asked`、`Safe` 与 `Idempotent`、各方法的回答 `Answers`、含副作用的方法语义 `MethodSem`、非空性 `effect_nonempty` |
| `theories/HFExchange.v` | HF20：由方法语义构造 HF-I-A 的上下文 `method_ctx`，合并后的关系 `Exchange`，条件保护状态 `if_match_protects` |
| `theories/HFTarget.v` | HF22、HF26–HF29：源服务器一侧的正文无含义、PUT 的约束与重定向、部分 PUT、OPTIONS、TRACE（[`hf-i-c-v1.md`](hf-i-c-v1.md)） |
| `theories/HFClient.v` | HF21–HF25：客户端可以发送的请求 `ClientReq`、安全方法与触发者 `MayPerform`、资源所有者的义务 `OwnerOk`、自动重试 `MayRetry`/`History` 与 `retry_as_asked` |
| `theories/HFTurn.v` | HF30：请求生成、读取与 `Exchange` 合并成一次往返 `Turn`，`turn_nonempty`、`retried_turn` |
| `theories/HFCheck.v` | HF31：执行方法之前的检查 `Check`、`PreFrom`，`pre_from_ok`、`checked_turn`（[`hf-i-d-v1.md`](hf-i-d-v1.md)） |
| `theories/HFProxy.v` | HF32–HF34：代理转发请求 `FwdReq`、响应 `FwdResp`/`FwdAll`，参考算法 `relay_req`、`relay_resp` |
| `theories/HFReceive.v` | HF35：服务器写出 `Writes`、客户端读取 `Sees`、直接往返 `Direct`；206 的读取 `Holds206` |
| `theories/HFUri.v` | HF36：URI-reference 的解析 `parse_ref`、`resolve` 与重定向目标 `redirect_to` |
| `theories/HFAgent.v` | HF37、HF38：自动重定向 `Redirects`、循环 `Intervenes`、错误说明 `Explains`/`Tells`、允许的恢复 `Recovers` |
| `theories/HFRelay.v` | HF39：经一个代理的完整往返 `Relay`，`relay_sees`、`relay_complete` |
| `theories/HFTrip.v` | HF31、HF39：接入前置检查的完整往返 `CheckedDirect`、`CheckedRelay` 及其非空性，处理保持回答可发送 `exec_wire` |
| `theories/HFPartial.v` | HF35、HF40：客户端的验证器与范围请求 `RangeAsk`、部分响应的合并 `Combined` |
| `theories/HFResource.v` | HF41–HF43：scheme、authority 的结构与判定 `authority_iff`、合法的 http(s) URI `HttpUri`、与 `Spec`、`ClientReq`、`LastHop` 的对应（[`hf-ii-a-v1.md`](hf-ii-a-v1.md)） |
| `theories/HFPercent.v` | HF44：百分号编码的规范化 `pnorm`，幂等与相等的刻画 |
| `theories/HFOrigin.v` | HF44、HF45：路径规范化、`origin_of`、标识 `ident_of`、`Equivalent` 与 `equivalent_iff`、规范写法 `canonical` |
| `theories/HFTargetUri.v` | HF46：还原目标 URI `target_of`、客户端的写法 `Sends`、一跳保持目标 `target_kept` |
| `theories/HFAddress.v` | HF47：IPv4、IPv6 地址的文字与字节 `dec4`、`dec6`、`Writes6`，不同写法解码相同 |
| `theories/HFVia.v` | HF49：Via 的文法 `ViaMember`、读取 `via_proto`/`via_rcv`/`via_comment`、按注释拆分列表 `via_elems` |
| `theories/HFAuthority.v` | HF47：外部事实 `world`、`Authoritative`、证书处理 `CertStep`、服务器的决定 `RouteOk` 与 `route` |
| `theories/HFRole.v` | HF48、HF49：共同义务 `Inter`、网关 `GwReq`、隧道 `Tunnel`、下一跳 `NextHop`、主机名补全 `FwdNamed` 与代理链 `NamedHops`、Via 的端口与隐藏 |
| `theories/HFRouted.v` | HF50：目标经任意多个代理保持不变 `chain_target`，到达同一资源 `relay_resource`，通道上的往返 `TripOn` 与权威的回答 `answer_on_channel` |
| `theories/HFSyntax.v` | HF54：quoted-string、列表 `Send`/`Recv`、参数 `Params`、可选与坏空白的含义与读法（[`hf-ii-b-v1.md`](hf-ii-b-v1.md)） |
| `theories/HFField.v` | HF51–HF53、HF55、HF56：字段定义 `std`、`Takes`、多行组合 `Combines`、未知字段 `Ignores`、限制 `ServerLimit`、客户端取舍的契约 `DropContract`、`CleanRefs`、`OptScope` |
| `theories/HFExact.v` | HF57：消息逐字节读回 `read_exact`、`sees_exact`，直接与经代理的往返 `direct_exact`、`relay_exact` |
| `theories/HFMessage.v` | HF57：抽象消息 `message`、含义相同 `Means`、三种写法 `one_message`、完整性 `complete` |
| `theories/HFVersion.v` | HF57：版本的选择 `ClientVersion`、`ServerVersion` 与未知次版本的读法 `ReadAs` |
| `theories/HFTrailer.v` | HF58：trailer 的生成 `TrailerGen` 与使用 `TrailerUse` |
| `theories/HFGenerate.v` | HF59、HF60：Date 的义务 `OriginDate`、完整往返 `generated_direct` 与 `generated_relay` |
| `theories/HFMedia.v` | HF62–HF64：媒体类型 `MediaText`、等同 `SameMedia`、字符集、`CtypeSent` 与 `TypeTaken`（[`hf-ii-c-v1.md`](hf-ii-c-v1.md)） |
| `theories/HFMultipart.v` | HF70：multipart 正文 `MultiBody`、一个部分 `PartText` 及其唯一读法 |
| `theories/HFRepr.v` | HF61、HF65–HF68：内容编码 `Applied`/`decode`、语言 `Audience`、Content-Location、Content-Length 的含义 |
| `theories/HFValidator.v` | HF61、HF69：强弱标签 `TagsMarked`、Last-Modified `LmStrong`、整个表示的往返 `rep_arrives` |
| `theories/HFAuth.v` | HF76、HF79：challenge、credentials 与 auth-param 的文字和唯一读法，`Challenges`、`Creds`、`AuthInfo`，含义相同 `SameChal`（[`hf-ii-d-v1.md`](hf-ii-d-v1.md)） |
| `theories/HFAccess.v` | HF77–HF80：受保护的应用 `guarded`、`Challenged` 与认证入口 `AuthExchange`，客户端的回应 `Answered`，凭据的去向 `SentAuth`，代理 `ProxyStep`，两轮往返 `auth_direct`、`auth_relay` |
| `theories/HFRequestFields.v` | HF71–HF73：Expect 与 100-continue `HeadAct`、From、Referer `RefererOk`、User-Agent、TE，一个请求上的全部义务 `RequestContext` |
| `theories/HFResponseFields.v` | HF74、HF75：Allow `AllowTrue`、Location、Retry-After、Server，一个响应上的全部义务 `ResponseContext` |
| `theories/HFAccept.v` | HF82–HF87：权重与优先级 `Rated`，Accept、Accept-Charset、Accept-Encoding、Accept-Language 的文字、唯一读法与有效权重，语言匹配方案 `scheme_of_ranges`（[`hf-ii-e-v1.md`](hf-ii-e-v1.md)） |
| `theories/HFLookup.v` | HF87：RFC 4647 的 Lookup：`truncations`、关系 `Looks` 与参考算法 `look`，按权重得出的优先列表 `Priority`，用它排序的服务器 `choose_lookup` |
| `theories/HFVary.v` | HF88：字段何时一致 `field_eq`，选择的依据 `Basis`、`SelectedBy`，匹配 `Matches`，Vary 的义务 `VarySent`，交给缓存的结论 `vary_reuse` |
| `theories/HFNegotiate.v` | HF81、HF89：偏好 `wishes`、合用 `MayFit` 与 `MustFit`、一次协商的裁决 `judge`、协商关系 `Negotiates` 与参考算法 `choose` |
| `theories/HFNegotiated.v` | HF81、HF89、HF90：协商服务器 `negotiated` 与入口 `NegExchange`、往返 `negotiated_trip`、`trip_exists`，响应式协商 `reactive_trip`，415 `Refuses415` |
| `theories/HFOctets.v` | HF91、HF93、HF95、HF97、HF98：一条消息占用的字节 `ReqOctets`、`RspOctets`、`ByClose`，分帧决策 `req_kind`、`rsp_kind`（[`hf-iii-a-v1.md`](hf-iii-a-v1.md)） |
| `theories/HFWaits.v` | HF95、HF96：chunked 正文何时不必再等 `ChunksOver` |
| `theories/HFServerRead.v` | HF92–HF94、HF96、HF97：连接方向的状态 `ending`，服务器的判断 `ServerSays` 与之后的连接 `ServerThen`，400 的义务 `Only400` |
| `theories/HFClientRead.v` | HF92–HF94、HF96、HF98：客户端的判断 `ClientSays`、之后的连接 `ClientThen`、报告 `ClientTells` |
| `theories/HFAssoc.v` | HF99：响应与请求的关联 `Answers`、`owner_spec`，无主的数据 `Unowned` |
| `theories/HFDuplex.v` | HF96、HF100：双向单次交换 `Trip`，响应的任意严格写法 `Wrote`，响应来源 `trip_source`，连接复用 `trip_reuse`、`trip_must_close`，存在性 `trip_exists`、`trip_full`、`trip_completes`，合规交换 `Compliant` 与 `direct_compliant` |
| `theories/HFDuplexEx.v` | HF91–HF100、HF-R1：具体字节上的回归用例 |
| `theories/HFDecode.v` | HF101、HF102：部分到达的 chunked 正文 `Decodes`、`decoded`，分块写出的 `Chunks`（[`hf-iii-b-v1.md`](hf-iii-b-v1.md)） |
| `theories/HFGiven.v` | HF103–HF106：部分到达的请求与响应 `ReqPart`、`RspPart`，分批到达与分批交付 `Course` |
| `theories/HFSend.v` | HF107、HF108：分批发送 `ReqSent`、`RspSent`，结束 `Ends`，提前停止，分帧方式的规则 `ReqFraming`、`RspFraming` |
| `theories/HFFlow.v` | HF109、HF110：已写出与已交付的关系，在双向交换 `Trip` 中的结论 `flow_request`、`flow_response` |
| `theories/HFIncr.v` | HF101、HF109、HF110：分批读取 `feed`、`Serving`，与一次性读取的等价 `feed_once`、`client_feed_once`、`serving_once`，需要保留的状态 `after_head`、`past_resume` |
| `theories/HFFlowEx.v` | HF101–HF110：具体字节上的回归用例 |
| `theories/HFPersist.v` | HF111、HF112：RFC 9112 §9.3 的持久判断 `Persists`，与 `Spec.persistent` 的关系（[`hf-iii-c-v1.md`](hf-iii-c-v1.md)） |
| `theories/HFSeq.v` | HF113、HF114：一条字节流读作一串消息 `Sequence`，`sequence_agree`、`sequence_sent` |
| `theories/HFServerConn.v` | HF115、HF116：服务器一侧的连接 `sconn`、`SStep`，次序 `server_replies`，关闭 `server_shut`、`due_closes` |
| `theories/HFClientConn.v` | HF117、HF118：客户端一侧的连接 `cconn`、`KStep`，等待中的请求 `client_waits`，关闭 `close_sent_last`、`close_got_shut` |
| `theories/HFConn.v` | HF119：两端组成的连接 `JStep`，请求的逐条对应 `conn_requests`，一次交换的嵌入 `trip_conn` |
| `theories/HFConnEx.v` | HF111–HF119：具体字节上的回归用例 |
| `theories/HFMulti.v` | HF121–HF124：两端的响应逐条关联 `conn_responses`，不变式 `MInv`（[`hf-iii-d-v1.md`](hf-iii-d-v1.md)） |
| `theories/HFPipe.v` | HF125–HF128：并行处理 `MayProcess`，流水线节奏 `Pace`、`PStep`，重试 `RetryPlan` |
| `theories/HFMultiEx.v` | HF121–HF128：具体字节上的回归用例与见证 `blind_head` |
| `theories/HFXRun.v` | HFX02、HFX07：HTTP/1.1 双端执行的事件 `xev` 与带事件的执行 `XRun`，擦除、提升、前缀（[`hf-x-i-v1.md`](hf-x-i-v1.md)） |
| `theories/HFXEvents.v` | HFX02：执行中每个事件都确实发生 `xrun_authentic`，旧定义允许的三类错误标签及其排除 |
| `theories/HFXInst.v` | HFX03–HFX06：请求与响应的实例记录、提前响应的身份、连接级事件 |
| `theories/HXRead.v` | HFX08：HF-X 执行与 `JTr`、`STRun`、`JPathG`、响应区间的关系，反例执行 `cross_apart` |
| `theories/HXTail.v` | HFX09：在满足 `TailRun` 的执行上重新建立 HS610 的条件性结论 `tail_facts`、`tail_run_noviol_own` |
| `theories/HXEx.v` | HFX09：HS516 的执行与一条提前响应的执行 |
| `theories/HFXOctets.v` | HFX-F04：消息的生成、写出、到达、读取四个阶段，字节来源 `put_origin`、`got_origin`、`over_origin`（[`hf-x-ii-v1.md`](hf-x-ii-v1.md)） |
| `theories/HFXOctetsEx.v` | HFX-F04：没写完就关闭、却被读成完整响应的执行 `cut_short` |
| `theories/HFXProxy.v` | HFX12–HFX16、HFX18：代理与各条连接的联合执行 `PRun`，投影、擦除、提升，来源记录 |
| `theories/HFXHops.v` | HFX13–HFX17：`GeneratedFor`、`SelectedByProxy`、`DeliveredAs`、`SentFor`，中止与关闭 |
| `theories/HFXLink.v` | HFX11、HFX18：`HFInterleave.run` 与联合历史的双向联系 |
| `theories/HFXPairEx.v` | HFX14–HFX17：配对正确与错配、只凭请求头转发、响应中途断开的执行 |
| `theories/HXRt.v` | HFX19：`RTSys.Exec` 的联合历史 `exec_history` 与事件对应 |
| `theories/HXRef.v` | HFX20：`RefRelayJoint.Joint` 的联合历史 `joint_history` 与配对定理 `ref_pairs` |
| `theories/HXPair.v` | HFX20：两条连接各自有序时的选取链 `chain` |
| `theories/RSLedger.v` | RS02：每一端的账本 `book`、并排的观察 `observed`，`Linked` 推出无冲突（[`rs-v1.md`](rs-v1.md)） |
| `theories/RSRows.v` | RS02、RS04、RS05：HTTP/2、HTTP/3 共用的交换表 `Tabled` |
| `theories/RSH2.v` | RS04：HTTP/2 封闭系统的账与裁决 |
| `theories/RSH3.v` | RS05：HTTP/3 封闭系统的账与裁决 |
| `theories/RSExact.v` | RS03：严格读取的唯一性 `request_exact`、`response_exact` |
| `theories/RSReads.v` | RS03：HTTP/1.1 两端读到的消息完全相同 |
| `theories/RSOrigin.v` | RS03：REF 源站的第一条答复及其长度 |
| `theories/RSH1.v` | RS03：一条 HTTP/1.1 连接的账与裁决 |
| `theories/RSRelay.v` | RS03：HTTP/1.1 封闭系统的每条连接 |
| `theories/RSConv.v` | RS03：参考代理的转发满足 `XTwo.fwd1` |
| `theories/RSHops.v` | RS03：多条单交换连接合成一跳 |
| `theories/RSTwo.v` | RS03：代理与它的两跳，`closed_two` |
| `theories/RSVerdict.v` | RS07、RS08：两跳何时为 `TSafe`、何时为 `TGap` |
| `theories/RSEx.v` | RS06–RS09：具体执行、归属检查、被拒绝的消息、Gap 的原因 |
| `theories/RSFate.v` | RS15、RS16：代理对每条上游响应的处置 `Kept`（[`rs-ii-v1.md`](rs-ii-v1.md)） |
| `theories/RSWhole.v` | RS12、RS19：HTTP/1.1 两跳 `TSafe`、`TGap` 的精确判据，不提状态码 |
| `theories/RSStatus.v` | RS11、RS13、RS14、RS16–RS18：哪些状态码说明请求已完整读取，每条答复属于哪条请求 |
| `theories/RSStatusEx.v` | RS20、RS29：同一个 502 的两种裁决与不可区分性 `no_near_verdict`，只凭请求头的 417 |
| `theories/RSSeat.v` | RS23、RS24：源站程序读到的请求登记在它背后的机器上（[`rs-iii-v1.md`](rs-iii-v1.md)） |
| `theories/RSFaithful.v` | RS23、RS24、RS28、RS30：忠实历史及其存在，只看执行的判据 `Settled`，裁决稳定 |
| `theories/RSUnique.v` | RS25–RS27：同一执行的两组忠实历史有相同的请求、响应、来源与关闭 |
| `theories/RSTwoWays.v` | RS21、RS22、RS28：只满足 `stands` 与 `Kept` 的两组历史，同一执行，两种裁决 |
| `theories/RSFacts.v` | RS31、RS32：源站程序读到与答复的八位组，代理读到的八位组（[`rs-iv-v1.md`](rs-iv-v1.md)） |
| `theories/RSCommit.v` | RS32、RS37、RS38：REF 执行作为 SD-TR 事务机的提交序列，能走完的充分必要条件 |
| `theories/RSApart.v` | RS33–RS36、RS38、RS39：413、400、417、502 见证，HCC-X 与 SD-TR 的裁决比较 |
| `theories/RSBlind.v` | RS41–RS48、RS50：用户与代理的记录不足以判定 SD-TR-I 的 `OK`，以及补哪些源站事实就足够 |
| `theories/RSEarly.v` | RS49：REF 的可达执行都被 SD-TR 的提前答复候选接受，近端记录随之足够 |
| `theories/RSBit.v` | RS51–RS53：近端记录之外只需全局一位，没有收到响应的上游连接至多一条，全正确域的证明边界 |
| `theories/RSRight.v` | RS54–RS58：不依赖候选的响应归属事实，自产、替换、开始、读完、交付的登记与实际动作的核对 |
| `theories/RSRegress.v` | RS59：检验候选裁决的接口，接受 REF 的全部历史并拒绝错配 |
| `theories/RSGround.v` | TR33（REF 一侧）：从 REF 的历史构造登记属实的 SD-TR 执行，满足 `Judge` 与请求边界 |
| `theories/RSJudge.v` | TR33、TR34（REF 一侧）：全部可达执行的 `Judge` 与 `BoundaryOK`，提前答复、残缺请求、502 的重新检查 |
| `theories/HFXEnds.v` | HFX22、HFX25–HFX28：动作的终止 `Over`，`Never` 与 `Open`，`Unread`、`Answerless`、`settled`（[`hf-x-iii-v1.md`](hf-x-iii-v1.md)） |
| `theories/HFXEndsEx.v` | HFX25–HFX29：未读即关闭、读后未答、两者不可区分、单侧丢失、提前回答后关闭等执行 |
| `theories/HFXFate.v` | HFX22、HFX28：终止事实推广到整个代理；放弃的记录 `LRun` 与 `Kept` |
| `theories/HFXStatus.v` | HFX30：供裁决使用的执行事实 `Unconsumed`、`GivenUp`，代理对请求的处置 `Held`、`Sent`、`Replied`、`Left`、`Idle` |
| `theories/HFXStatusEx.v` | HFX30：上述谓词的具体执行 |
| `theories/HFXWhole.v` | HFX-F07 至 F09：完整接收 `Complete`、`Forsaken`，请求归属忠实性 `Faithful`，三种事实能否穷尽 |
| `theories/HFXWholeEx.v` | HFX-F07：只取用请求头就放弃、完整接收后放弃、仍可能转发的执行 |
| `theories/HXRtAbort.v` | HFX23、HFX24：`RTAbort.Run` 的联合历史 `cut_history` 与来源对应 |
| `theories/HXRtAbortEx.v` | HFX29：RT 十二条中止执行的历史与上游连接的状态 |
| `theories/HXRtFaithful.v` | HFX-F08：`RTAbort` 丢弃记录的请求归属何时正确，归属错误的执行 `wrong_label` |
| `theories/HFXH2Unit.v` | HFX32、HFX36、HFX37：HTTP/2 流级执行 `URun`，两端各自的流状态，读到的就是说过的（[`hf-x-iv-v1.md`](hf-x-iv-v1.md)） |
| `theories/HFXH2Ends.v` | HFX36、HFX37：流级动作的终止 `OverU`，END_STREAM、RST_STREAM、GOAWAY 与连接结束的区别，`NeverU`、`OpenU` |
| `theories/HFXH2Wire.v` | HFX32、HFX33：HTTP/2 帧与字节级执行 `WRun`，帧的生成、写出、到达、读取 |
| `theories/HFXH2Msg.v` | HFX34、HFX35：消息的帧与字节来源，`Generated`、`Delivered`、`delivered_said` |
| `theories/HFXH2Front.v` | HFX40：HTTP/2 下游接口 `h2_front`，`DeliveredAs2`、`h2_origin` |
| `theories/HFXH2Ex.v` | HFX33–HFX37：帧交错、共享压缩表、单流重置、提前响应、GOAWAY、帧中途断开的执行 |
| `theories/HFXH2PairEx.v` | HFX40：H2→H1 的正确配对与错配，所有连接相同 |
| `theories/HFXH2Same.v` | HFX44、HFX46、HFX47：两个独立解码器读同样的帧，含义与压缩表相同（[`hf-x-v-v1.md`](hf-x-v-v1.md)） |
| `theories/HFXH2Free.v` | HFX41–HFX43：两端各自解释的执行 `IRun`，`SenderConforms`、`ReceiverConforms`，解释一致 `consistent` |
| `theories/HFXH2Tables.v` | HFX45、HFX46、HFX48：SETTINGS 容量与确认历史 `Sized`，两端解码器相同，下一帧能否接受 |
| `theories/HFXH2Accept.v` | HFX48：两端流状态有时差时，下一项总能接受 `can_read` |
| `theories/HFXH2Into.v` | HFX49：各自合规的一端 `Behaves`，与 `WRun` 的双向关系 |
| `theories/HFXH2Refuse.v` | HFX-F11–F14：合规只依赖自己的事件，拒绝前后的对应，属实的拒绝原因 `Justified` |
| `theories/HFXH2FreeEx.v` | 漏解头块的静默读错；容量不同步、自身限制与 GOAWAY 编号上升造成的拒绝 |
| `theories/HFXHeadAt.v` | HTTP/1.1 放弃的请求，请求头占服务器输入的哪一段原始字节 |
| `theories/HFXH3Free.v` | HFX52–HFX54：两端独立的 HTTP/3 执行 `XRun`，按 QUIC 流的原始字节与传输契约（[`hf-x-vi-v1.md`](hf-x-vi-v1.md)） |
| `theories/HFXH3Units.v` | HFX53：每条流上的单元怎么切，两种限制切出的单元相同 |
| `theories/HFXH3Table.v` | HFX55：同一串指令建成的两张动态表，Required Insert Count 的窗口，字段段与字段一致 |
| `theories/HFXH3Plays.v` | HFX54–HFX56：写方 `Out` 与读方 `In_`，`units_agree`、`fields_agree` |
| `theories/HFXH3Life.v` | HFX57、HFX58：等待、属实的拒绝、流的结束、Stream Cancellation 义务，目标命题 `consistent3` |
| `theories/HFXH3Ex.v` | HFX57：读方先等待、后解出原字段的一条执行 |
| `theories/HFXH3Need.v` | HFX60：最大容量不同、计数越出窗口时静默读错的表级见证 |
| `theories/HXH3Ref.v` | HFX59：REF 的 QPACK 联合不变式推出待处理字段段的局部 `Window` 与字段一致（适配层） |
| `theories/HFXH3Joint.v` | HFX63–HFX68：一个 QPACK 方向的联合不变式，由两端合规与读方的 `Final` 推出 `CountWindow` 与解释一致 |
| `theories/HFXH3JointEx.v` | HFX67：读方放弃流之后再读的完整执行，两端合规而交付另一个字段 |
| `theories/HFXH3Cap.v` | HFX62、HFX69：由 SETTINGS 推出同一方向的容量一致；单向与双向的一致性定理；0-RTT 的服务器义务 |
| `theories/HFXH3Static.v` | HFX73–HFX75：静态表阶段的解释一致；第一条指令之前等同容量 0；容量 0 可提升为任意容量 |
| `theories/HFXConform.v` | HFX72、HFX76、HFX77：HTTP/2 与 HTTP/3 统一的独立端点合规谓词与双向一致；HTTP/3 消息来源；解释一致不等于交付 |
| `theories/HFXBack.v` | HFX81–HFX83：代理的上游接口 `back` 与任意上下游的合并执行 `BRun`；投影、来源记录、两侧独立 |
| `theories/HFXBackH1.v` | HFX84：HTTP/1.1 上游，与 `HFXProxy.PRun` 的双向对应 |
| `theories/HFXBackH2.v` | HFX85：HTTP/2 上游；看到的响应是对端所说消息的开头 |
| `theories/HFXBackH3.v` | HFX86：HTTP/3 上游，字段须已解码；在解释一致时看到的响应是对端所写响应的开头 |
| `theories/HFXBackEx.v` | HFX87–HFX89：HTTP/2、HTTP/3 上游的正确与错配执行，流重置，HTTP/3 实例边界的见证 |
| `theories/HFXH3End.v` | HFX90：HF-X 与 SD 共用的接收方事件 `CEnd`、`CDone`，对 `XRun` 双向保守 |
| `theories/HFXBackH3Done.v` | HFX91：以代理的宣告为完整依据的 HTTP/3 上游；提前宣告的见证 |
| `theories/HXBackSpan.v` | HFX92：代理取用的 HTTP/3 响应与 SD-TR 响应区间、声明的对应（适配层） |
| `theories/HXMade3.v` | HFX135–HFX138（G10）：HTTP/3 响应为哪个请求生成；对 `CRun` 双向保守；连接上的事件不能确定来源；读取与来源分开 |
| `theories/HXMade3Put.v` | HFX140–HFX142（G10）：可指定生成位置；满足 `Grounded` 的执行何时存在；满足 `Grounded` 时连接事件仍不能确定来源 |
| `theories/HXMade3Ex.v` | HFX139（G10）：同一连接事件下，响应为本流请求、另一请求生成或没有来源 |
| `theories/HFYLocal.v` | 单连接本地决定及后缀独立性 |
| `theories/HFYConsume.v` | 接收队列、区间与复用 |
| `theories/HFYUpload.v` | HTTP/1.1 增量请求发送和严格请求重建 |
| `theories/HFYHead.v` | H1 头部决定及 H2 状态码投影 |
| `theories/HFYWire2.v` | HTTP/2 实际生成位置和早答续接 |
| `theories/HYBasis3.v` | H3 本地声明依据和终点 |
| `theories/HYBlocked3.v` | 已收 FIN 后的解码和取消 |
| `theories/HYReceive3.v` | 读取、核验与交付及旧域对应 |
| `theories/HYBye.v` | GOAWAY 发送和读取 |
| `theories/HYLane.v` | H3 请求流创建与发送 |
| `theories/HYRetry.v` | 拒绝与重试实例 |
| `theories/HYSettings.v` | 设置前缀与记忆预算 |
| `theories/HYSend.v` | H1 客户端严格字节与 HS 发送域 |
| `theories/HYChunk.v` | 分块响应、尾部与提前终止 |
| `theories/HYOrder.v` | 分块写出到 G4 和 G9 的对应 |
| `theories/HYBoundary.v` | 实际完成与同前缀后缀唯一性 |
| `theories/HYIdleStep.v` | 任意空闲标记到生成之间的未读输入恢复与零消费 Pass 对照 |
| `theories/HYGroups.v` | H2 生成时刻、双 103 和最终响应各帧 |
| `theories/HYArchive.v` | 从接收队列恢复有序提交和边界 |
| `theories/HYComplete.v` | H1 双向读取、分次写出与合并写出的共同观察 |
| `theories/HYSequence.v` | 有限组列重建为 G4 和 G9 的充分条件 |
| `theories/HYRelease.v` | H3 编码器插入指令与阻塞后完整交付 |
| `theories/HYSignals.v` | H2、H3 复位和关停的连接投影 |
| `theories/HYResume.v` | 0-RTT 被拒绝和新连接上相同字段块的重发 |
| `theories/HYRows.v` | 从双流提取两端 QPACK 日志与事务集合 |
| `theories/HYRoles.v` | 角色检查、发送窗口和跨连接凭证有效期 |
| `theories/HYBlank.v` | 任意联合空闲切点的空行排除 |
| `theories/HY408Joint.v` | 空闲 408 的生成、使用及关闭义务 |
| `theories/HYGzip.v` | 有效 gzip 与组合传输编码的严格发送对照 |
| `theories/HYHandoff.v` | 直连同步回调、先收响应再写正文与生成策略绑定 |
| `theories/HYJoint.v` | 按角色与版本索引双端检查、代理和网关见证 |
| `theories/HYDirect3.v` | HTTP/3 生成与 G10、QPACK、消息检查的桥接 |
| `implementations/delta/HYFork.v` | IV949 的部分接收与区间保持 |
| `theories/HYInterpret.v` | HSD-II、III-A 的 408 解释组合与修订执行 |
| `implementations/models/joint/EarlyRun.v` | 早答后首个关闭或丢弃动作及接收重放 |
| `theories/HYUse.v` | SD 2.1-A 实际使用与本地生成时刻的对应 |
| `theories/HYStream3.v` | 双流生成来源与冻结 SD 观察的对照 |
| `theories/HYIdle.v` | 记录空闲与生成响应的历史恢复 |
| `theories/HYTimeout.v` | 修订的 GET、408 及字段契约 |
| `theories/HY408Run.v` | 空闲响应的联合执行、间隔到达和本地解释 |
| `theories/HY408Audit.v` | 408 解释准入与冻结使用判定 |
| `theories/HXGrow.v` | HFX120–HFX122（G9）：响应逐步生成的执行 `IRun`；原执行可嵌入；与原执行的对应；写出不超过已生成 |
| `theories/HXGrowStd.v` | HFX123（G9）：HF 的响应规则下，已开始的响应可以接任何等长的正文，或在以关闭结束时接任何正文 |
| `theories/HXGrowFact.v` | HFX124–HFX127（G9）：只追加、身份唯一、三种结局、同一执行的不同未来、边界承诺与最终性 |
| `theories/HXGrowEx.v` | HFX128（G9）：标准规则下写到一半的响应，可以接任何余下正文或中止 |
| `theories/HXGrowFrame.v` | HFX132–HFX133（G9，HF-F341、HF-F343）：定界标签与方法、状态码、响应字段一致；标签正确的执行 `SRun`；已生成、已写出、对端已看到结束 |
| `theories/HXGrowFrameEx.v` | HFX134（G9）：定长响应发送后关闭连接，标签仍是定长；误标为以关闭结束的执行 |
| `theories/HXReply.v` | HFX99–HFX103（G3、G6）：响应写出规则与最终性规则可替换；取标准值时与 `HXWrite.WRun`、`XRun` 双向相同；`Client_final`，以及表示结算的 `Server_done` |
| `theories/HXOrder.v` | HFX113–HFX116（G4）：响应的生成与写出分开；回答次序可替换，取标准值时与 `HXReply.GRun` 双向相同；来源、写出位置、客户端归属三个独立事实 |
| `theories/HXOrderEx.v` | HFX117（G4）：顺序、并发而顺序交付、错序、内容相同而错序的执行；连接上的事件不能确定来源 |
| `theories/HXPledge.v` | HFX104–HFX107（G5）：发送方与读取方的边界承诺；客户端读到响应头部的事件 `HHead`；`exec` 把规则、配置与事件一起保存 |
| `theories/HXPledgeEx.v` | HFX108：两方承诺的边界可以不同 |
| `theories/HXPledgeTR.v` | HFX131（HF-F336）：请求方向的读取方承诺与 SD-TR 的 `TRPledge.Held_here` 等价，对一切客户端成立的加强版与 `TRPledge.Pledged` 等价；写出方承诺与 SD-TR 登记的边界的差别 |
| `theories/HXOrderPledge.v` | HFX130（HF-F340）：回答次序可替换的执行中的读取方承诺，与放宽规则、标准次序下的承诺的关系 |
| `theories/HXFinal.v` | HFX118（G6）：服务器给出最终响应的事实 `Server_final`，与结算分开；标准规则下与 `pre_final`、`vdone` 一致 |
| `theories/HXFinalEx.v` | HFX119：提前给出最终响应而双方一致的执行；双方对同一响应的最终性认定不同的执行 |
| `theories/HXWrite.v` | HFX93–HFX97（G1）：可替换的请求写出规则；取合规规则时与 `QARecv.RRun`、`XRun` 双向相同；任意规则下的一般性质；代理的联合执行 |
| `theories/HXWriteEx.v` | HFX98（G1）：两端结束位置不同则 SD 核心条件不成立；不合规写法可达；一个请求被读成两个 |
| `theories/HFXBudget.v` | HFX109–HFX111：HTTP/3 合规的加强条件 `H3Budgeted`，阻塞流上限取自 SETTINGS；推出 `H3Conforms`；两端上限相同 |
| `theories/HFXBudgetEx.v` | HFX112：满足加强条件的执行；满足 `H3Conforms` 而不满足加强条件的执行。HFX129：只有次序不同、只违反 `EarlyStatic` 的执行 |
| `theories/HXRefH2.v` | HFX38：`RefH2Pair.closed` 的帧级历史 `closed_wire`、`closed_execution` |
| `theories/HXRtUnits.v` | HFX39：`RTAbort.Run` 的 HTTP/2 一侧的流级执行 `cut_units` |
| `theories/HXRtSettled.v` | HFX39：`RTSettled` 的历史 `desk_history`，遵守放弃且归属忠实 |
| `scripts/hf-bundle.py`、`experiments/hf-viii/` | [HF-VIII 规约包、独立实现预实验及复验](../experiments/hf-viii/README.md) |
| `scripts/hf-trace.py`、`evidence/hf/`、`docs/hf-trace.md` | [HF 来源清单、勘误与声明映射](hf-trace.md) |
| `theories/HFCacheStorage.v` | 缓存 no-store 的介质和清理义务及 must-understand 的例外 |
| `theories/HFWebTarget.v` | HTTP/2、HTTP/3 请求路径与 authority，转换到 HTTP/1.1 的条件 |
| `theories/HFGoaway.v` | HTTP/3 GOAWAY 双端位置、编号及单调性 |
| `theories/HFProxyExpect.v`、`theories/HFProxyExpectEx.v` | [持久连接上代理的 Expect 义务与实际发送](hf-iii-h2-v1.md#9-持久连接上代理的-expect-义务) |
| `theories/HFRenegotiate.v`、`theories/HFRenegotiateEx.v` | [逐跳协商与自有 Upgrade 字段](hf-iii-h2-v1.md#101-逐跳-upgrade) |
| `theories/HFSwitchPath.v`、`theories/HFSwitchJoin.v`、`theories/HFSwitchJoinEx.v` | [两条空连接到 CONNECT 或 Upgrade](hf-iii-h2-v1.md#102-从两条空连接到原样中继) |
| `theories/HFJoinedRelay.v`、`theories/HFJoinedRelayEx.v` | [保持切换来源的双向中继](hf-iii-h2-v1.md#102-从两条空连接到原样中继) |
| `theories/HFH2*.v`、`docs/hf-h2.md` | [HTTP/2 帧、字段、消息、推送和隧道](hf-h2.md) |
| `theories/HFH3*.v`、`docs/hf-h3.md` | [HTTP/3 字段、消息、帧序列和生命周期](hf-h3.md) |
| `theories/HFCacheRange*.v`、`docs/hf-cache-range.md` | [缓存片段、更新与失效](hf-cache-range.md) |
| `theories/HFDirectTunnel*.v` | [直接 CONNECT 到传输端点](hf-iii-h2-v1.md#103-不经过上游-http-的-connect) |
| `theories/HFTranslate*.v`、`theories/HFLengthPolicy.v` | [跨协议目标、字段与内容](hf-translation.md) |
| `theories/HFHpack*.v`、`theories/HFQpack*.v` | [HPACK](hf-hpack.md) 与 [QPACK](hf-qpack.md) |
| `theories/HFH2State*.v`、`theories/HFH2Envelope*.v` | [HTTP/2 流状态](hf-h2-state.md)与[帧约束](hf-h2-envelope.md) |
| `theories/HFCacheValidate*.v` | [缓存再验证](hf-cache-validate.md) |
| `theories/HFConformance.v`、`theories/HFRegistry.v`、`theories/HFErrata.v` | [通用合规与勘误](hf-conformance.md) |
| `theories/HFH1Coverage*.v`、`theories/HFH3Session*.v` | [HTTP/1.1](hf-h1-coverage.md)和[HTTP/3 会话](hf-h3-session.md) |
| `theories/HFCachePolicy*.v` | [缓存策略](hf-cache-policy.md) |
| `theories/HFFieldPolicy*.v`、`theories/HFRequestPolicy*.v`、`theories/HFResponsePolicy*.v` | [字段](hf-field-policy.md)、[请求](hf-request-policy.md)和[响应](hf-response-policy.md) |
| `theories/HFH3Transition*.v` | [HTTP/3 转换](hf-h3-transition.md) |
| `theories/HFIngress*.v`、`theories/HFH1Detail*.v` | [HTTP/1.1 请求入口](hf-ingress.md)与[封装和传输](hf-h1-detail.md) |
| `theories/HFH2Detail*.v` | [HTTP/2 字节见证](hf-h2-detail.md) |
| `theories/HFExtension.v`、`theories/HFPrivacy.v` | [扩展与部署约束](hf-conformance.md) |
| `theories/HFCacheAge*.v`、`docs/hf-cache-age.md` | [缓存年龄与新鲜度](hf-cache-age.md) |
| `theories/HFInterleave.v` | HTTP/1.1 中间节点两条持久连接的交错与来源追溯（[HF-III-H2](hf-iii-h2-v1.md)） |
| `theories/HFInterleaveEx.v` | Expect 请求头先于正文转发的双连接见证 |
| `theories/HFRelayFlow.v` | HF-R5 双向正文前缀、流式响应与实际读取的衔接（[HF-III-H2](hf-iii-h2-v1.md)） |
| `theories/HFRelayFlowEx.v` | HF-R5 提前响应、按字节转发、改变分块及负例 |
| `theories/HFPositions.v` | 请求、响应的线上起点与读取游标（[集成报告](hf-iii-h2-v1.md#8-消息定位与切换)） |
| `theories/HFPositionsEx.v` | 按位置检查的请求头见证和流水线第二条消息的位置（[集成报告](hf-iii-h2-v1.md#8-消息定位与切换)） |
| `theories/HFCut.v` | 客户端切换响应的消费边界（[集成报告](hf-iii-h2-v1.md#8-消息定位与切换)） |
| `theories/HFCutEx.v` | CONNECT 共同到达和 Upgrade 流的示例（[集成报告](hf-iii-h2-v1.md#8-消息定位与切换)） |
| `theories/HFTunnelLink.v` | 双连接向隧道交接与双向字节来源（[集成报告](hf-iii-h2-v1.md#8-消息定位与切换)） |
| `theories/HFTunnelLinkEx.v` | 两条建立后的 CONNECT 连接双向中继（[集成报告](hf-iii-h2-v1.md#8-消息定位与切换)） |
| `scripts/check-hf.sh`、`scripts/hf-imports.py` | HF 的检查：无公理、报告中的定理数、整个导入闭包只含 RFC 层 |
| `theories/CacheKey.v` | 缓存键与源站读法：`KeySound`（同键的两个请求转发给源站的目标与 Host 相同），nginx 默认 `proxy_cache_key` 的 `ngx_default_key_sound`、HAProxy `sha1_hosturi` 的 `hap_key_sound`；见证：nginx 默认键不含客户端 Host（`ngx_key_dev_target_uri`）、配 `proxy_set_header Host $host` 时同键异 Host（`ngx_key_host_poison`）、用 `$uri` 做键（`ngx_uri_key_poison`），HAProxy 的 absolute-form 与 origin-form 同键（`hap_key_abs_collide`）、http 与 https 同键（`hap_key_dev_scheme`） |
| `theories/NgxCacheUse.v` | nginx 1.31.10 何时用存下的响应：键、Vary 变体（`ngx_http_file_cache_vary`）、`valid_sec`、`proxy_cache_revalidate` 的验证请求；`ngx_use_sound`：nginx 提供的，`Cache.reuse` 也提供；偏差：Vary 里逗号后的制表符藏住后一个名字（`ngx_vary_dev_tab`）、`Vary: a, *` 照存照用、空字段与缺字段相配、请求的 no-cache 与 only-if-cached、超过 128 字节的 ETag 验证时不发送（`ngx_reval_dev_long_etag`） |
| `theories/HapCacheUse.v` | HAProxy 3.5.0 何时用存下的响应：请求侧不查缓存的条件、键、过期、`process-vary on` 的二级键（Accept-Encoding 位图、Referer、Origin）；`hap_use_sound`、`hap_store_pv_sound`；偏差：按可接受编码而非字段值匹配 Accept-Encoding（`hap_vary_dev_ae`）、only-if-cached 未命中时转发 |
| `theories/Origin.v` | 生成侧规则：IMF-fixdate 生成且能被解析器原样读回（`imf_render_roundtrip`）、Date 的生成与补全、Last-Modified 不晚于 Date、弱 ETag 标记与 ETag 往返、客户端 If-Range 规则、304 只带规定字段、206 单段带 Content-Range 而 multipart/byteranges 每段带 Content-Range 且头部不带、无效 Content-Range 不重组、请求中的 Content-Range |
| `theories/AuditFixes.v` | 第三次需求审计（`validation/results/requirements-audit-3.md`）补上的两条：缓存不存 CONNECT 的 2xx 和 101，所以缓存里的内容不来自隧道（`tunnel_not_stored`）；416 带 `Content-Range: bytes */len` 且能原样读回（`range_416_content_range`） |
| `theories/Sender.v` | 其余发送方与中间方规则：同名字段合并成一行（Set-Cookie 除外）且保留全部值、Connection 列出全部连接专用字段且只列这些、隧道关闭时先转发已关闭一侧的数据、源服务器对 100-continue 立即回应、URI 规范化幂等、客户端请求的范围升序且合并（不能读 multipart 时只请求一个范围） |
| `theories/SenderRules.v` | 发送方的连接规则（`client_nonpersistent_close`、`serve_nothing_after_close`）、request-target 形式、列表与 quoted-pair 的生成、Host 放第一个 |
| `theories/Client206.v` | 客户端处理 206：目标 URI 没有 authority 时 Host 为空、按每段自己的 Content-Range 读出范围、强验证器相同且相接的两段合并后仍是同一表示的片段（`combine_true`）、合并结果覆盖全部时按带长度的 200 处理、合并时用新响应的字段（Content-Range 除外） |
| `theories/Kettle.v` | James Kettle 的 desync 工作在本规范里的见证：CL.0/0.CL 载荷上 RFC 侧读法唯一（`cl0_needs_a_deviation`、`zero_cl_second_request`），被当作内容的字节本身是一条请求，nginx 的读法相同；映射与缺口见 `docs/kettle-mapping.md` |
| `theories/ReqFwd.v` | 请求方向的通用发送器 `qser`（Content-Length 或 chunked 分帧）、往返定理 `qser_roundtrip`，后端侧的 `faithful`（后端要么拒绝、要么恰好读出那一条请求并停在边界）与连接级的 `be_stream_prefix` |
| `theories/Pair.v` | nginx `ngx_http_proxy_create_request` 与 HAProxy `h1_make_reqline`/`h1_make_headers`/`h1_make_eoh` 的请求方向转发模型，各自证明写出的字节就是一个 `qser`；四条配对定理（两种顺序、同实现自组合、任意 RFC 后端），以及两条边条件失效的见证；缺口清单见 `docs/pair-nginx-haproxy.md` |
| `theories/RPair.v` | 响应方向的配对：后端写出的响应 `rwrite`（`oser` 加所回答的方法，`rw_ok`）、前端读者 `rfaithful`、一条连接 `rd_stream`；`rd_stream_prefix`：前端读到的是后端写出序列的前缀；`exchange_pair_of`：接上请求方向的配对定理，前端读到的第 i 个响应就是后端对第 i 个转发请求的回答；任何 RFC 响应 profile 都忠实（`rfaithful_spec`）；见 `docs/pair-response.md` |
| `theories/Refine.v` | 配对定理的统一框架：观察 `obs`（按位置的方法、target、内容，不含字段）、系统性质 `NoSmuggle`、写出类的具体化 `gamma`、组合定理 `compose`（`F ⊆ W` 且后端在 `gamma W` 里 ⇒ 不走私），`be_stream_prefix*` 都是它的实例；精化律 `nosmuggle_front_refine`（前端模型须过近似）、`gamma_accept_subset`（后端接受集合可过近似、读法须精确）、`gamma_antitone`、`nosmuggle_refine_both`；欠近似前端不可靠的见证 `under_approx_front_unsound`；见 `docs/assurance.md` |
| `theories/ProfileSets.v` | profile 的四个集合：请求接收方不变量 `RfcReqProfile`（`ws_colon = false`），`allowed_accept_req_iff`、`rfc_req_top`，`raw_not_rfc_req`（P_RFC_req ⊊ P_raw 的见证），`real_req_rfc`（各实现 profile 都在 P_RFC_req 里）、`real_accept_allowed`；固定 profile、对全部输入成立的 `hap_one_profile_all_inputs`、`node_one_profile_all_inputs`；见 `docs/assurance.md` |
| `theories/NonVacuous.v` | 配对定理不是空真：前端类有具体实例（`ngx_front_w0`、`hap_front_w0`、`ap_front_w0`），可执行后端在 nginx、HAProxy、httpd 后读出全部转发请求（`live_*`，`ngx_hap_chain_nonvacuous`），`go_be`、`envoy_be`、`apache_be` 含会接受的后端（`*_be_accepts`）；见 `docs/assurance.md` 第 0.4 节 |
| `theories/RPairImpl.v` | nginx、HAProxy、Pingora、Node（llhttp 客户端）的响应读者忠实性（`rfaithful_ngx`、`rfaithful_hap`、`rfaithful_pg`、`rfaithful_node`）；nginx、HAProxy 写回客户端的响应是 `rw_ok`（`NgxW.ngx_writes_ok`、`HapW.hap_fwd_rw`） |
| `theories/RespWriters.v` | Node.js 26.15.0 `ServerResponse` 与 Tomcat 11.0.30 `prepareResponse` 的响应写出器模型（`node_writes_ok`、`tc_writes_ok`）；见证：Node 应用写错 Content-Length 时 RFC 客户端、nginx、HAProxy、Node 把注入的字节读成下一个请求的回答（`node_cl_poison`），Pingora 不复用有残留字节的连接（`node_cl_pg_stops`），Tomcat 截断超长写入（`tc_cl_truncates`） |
| `theories/RPairs.v` | 双向配对定理：nginx/HAProxy 四种组合、Pingora → nginx/HAProxy/Node、nginx/HAProxy → Node、Node → nginx、nginx → Tomcat（`rpair_*`） |
| `theories/ReqFwdDev.v` | 带偏差的请求发送器：字段值可带 CTL、target 可为任意不含分隔符的 `/…`；nginx 与 HAProxy 作为后端仍原样读回（`ngx_dev_write`、`hap_dev_write`，target 当作不透明的词），配对定理推广为 `pair_dev_*`，`Pair` 里两条「未覆盖」见证改为有定理 |
| `theories/BodyDev.v` | 内容分帧的偏差词汇 `BodyDev`（CL.0：按方法、路径或无条件不读 Content-Length 内容）与带偏差的 `XReq`；CL.0 后端下配对定理成立的条件（`pair_ngx_xspec`）及其必要性（`cl0_backend_smuggles`：nginx 在前时后端读出未转发的 `GET /evil`），0.CL 两跳分歧 `zero_cl_hops_disagree` |
| `theories/ConnState.v` | 连接状态：按位置取 profile/后端的 `cstream`、`be_cstream`（任意 profile 排程不分歧 `cstream_comparable`；按位置变化的 CL.0 偏差 `position_decides_cl0`）；停顿与超时 `tstream`（RFC 接收方只读前缀 `tstream_rfc_prefix`，超时后复用连接的偏差 `pause_desync`）；first-request routing `route_first_ok`、`first_request_routing` |
| `theories/Expect.v` | HTTP/1.1 早响应与 Expect：后端早答后关闭（`pair_ngx_eclose`）或读完内容都不分歧，早答后接着读是 CL.0（`early_skip_smuggles`）；前端停发内容后关闭连接则安全（`abort_then_close`），复用连接则把下一条请求读成内容（`abort_then_reuse_desyncs`） |
| `theories/ExpectResp.v` | Expect: 100-continue 的响应方向：前端把每条转发的请求与它的最终响应配对（`resp_pair`、`early_final_pairs`），把 100 当最终响应的前端被毒化（`naive_100_poisons`） |
| `theories/ExpectTiming.v` | 任意时序下的 Expect: 100-continue：每条请求给出客户端动作与服务器动作，`expect_timing_safe`；早答后复用连接的失步 `expect_abort_reuse_desyncs`、`expect_skip_smuggles`（Kettle 2025 的 Expect 类） |
| `theories/TwoHop.v` | 两跳的字段节与连接上的第一条请求（Kettle 类 2、9）：后端看不到前端没写的字段 `two_hop_no_hv`，nginx 只看字母数字和 `-` 的名字（`hap_ngx_vh` 见证 V-H），`pair_hosts`：后端读到的第 i 条 Host 就是前端写的；只校验第一条请求的绕过 `first_request_validation_bypass` 与逐条校验的 `validation_each_safe`、`routing_first_safe` |
| `theories/TwoHopHap.v` | 两跳的字段节，后端换成 HAProxy 的请求模型 `HapReq.hap_req`（`implementations/haproxy/h1` 证明所针对的模型）：任何写出在 `qw_ok_ctl` 里的前端（nginx、HAProxy、浏览器、Pingora、target 合规的 Envoy）之后，HAProxy 读到的字段表就是写出的字段表经 `index_all`（`ffaithful_hap`），不会自己补 Host；`two_hop_hap_no_hv`：没有 H-V；`two_hop_hap_values`：除 Content-Length、Connection、Upgrade 与带 `_` 的名字外，HAProxy 按顺序看到写出的值（含 Host、Transfer-Encoding）；唯一的 V-H 是 `_` 过滤（`hap_vh`） |
| `theories/Tunnel.v` | 隧道（Upgrade/101）：前端恰在看到 101 时切换则后端读到转发请求的前缀且隧道字节一致（`tunnel_agree`）；前端只看 Upgrade 请求头就切换、后端拒绝时，后端把隧道字节读成请求（`ws_smuggle`） |
| `theories/Reads.v` | 以「读」为单位的接收方：缓冲读取与拼接后的 `stream` 完全相同、与切分无关（`rd_stream_concat`、`rd_split_invariant`）；丢弃同一次读剩余字节的偏差使结果依赖切分（`rd_drop_split_matters`） |
| `theories/H2Wire.v`、`theories/H2Msg.v` | HTTP/2 线格式（帧、字段块、一条流的报文）与报文层（字段列表何时是合法请求）；边界由长度前缀决定，决策点只决定接受与否；HEADERS 带 PRIORITY 标志时先去 padding 再去 5 个优先级字节（`strip_headers`、`demo_prio_*`）；http(s) 请求的空 `:path` 在与 profile 无关的一层就被拒绝（`accepted_http_path_nonempty`） |
| `theories/H2Frame.v`、`H2State.v`、`H2Flow.v`、`H2Settings.v` | HTTP/2 帧层全集与错误分级、流状态机与 RST_STREAM/GOAWAY、流控窗口、SETTINGS 与 PING（H2-S1–S4）；CONTINUATION 不引起状态转移（接收 `continuation_no_transition`，发送 `send_step_cont`；旧发送表 `send_step_core`，ES221），stream 0 上的 SETTINGS/PING/WINDOW_UPDATE/GOAWAY 是连接级帧（`stream0_connection_frames`）；流控分接收与发送两个方向，DATA 只动接收窗口、WINDOW_UPDATE 只动发送窗口（`data_moves_only_receive`、`window_update_moves_only_send`），新流取当前的初始窗口（`new_stream_uses_current_initial`） |
| `theories/H2Resp.v`、`H2Push.v` | HTTP/2 响应方向（带请求方法：HEAD 与 CONNECT 2xx 的无内容规则）、中间响应（1xx 不能结束流、不支持 101、「终响应头」与「完整响应」分开）、CONNECT、cookie 拼接（H2-S5）与服务器推送的接收规则（H2-S6） |
| `theories/H2Send.v`、`H2Enc.v` | HTTP/2 发送方：帧级规则与连接前导（H2-S7a）、报文级规则与 HPACK 编码器（H2-S7b） |
| `theories/H2Errata.v` | RFC 9113 对 idle 流上 DATA 的两条 MUST 只在 §5.4 下一致，按 §5.4 读而不是近似 |
| `theories/Hpack.v`、`theories/HpackTables.v` | HPACK（RFC 7541）解码及其正确性（编码器在 `H2Enc.v`）；连接级压缩状态 `pipeline_st`（任意起始状态下 profile 无关 `pipeline_st_profile_free`）；动态表大小更新出现在字段之后是解码错误（`update_after_field_is_error`），Huffman 填充总是校验（不再是决策点，HPACK 剩两个决策点）；表与测试向量由 `scripts/gen-hpack.py` 从 RFC 生成 |
| `theories/H2Trans.v`、`theories/H2Stream.v` | 降级翻译层：H2 请求重新序列化给 H1 后端并交给 `stream` 读（算例）；渐进转发与候选见证 2 |
| `theories/H3Wire.v`、`H3Frame.v`、`H3Stream2.v` | HTTP/3 线格式与两处跨版本不对称、帧层全集（H3-S1）、流层（H3-S2）；两个入口对截断的读法一致：流正常结束时最后一帧不完整，`H3Wire.h3_front` 给 `NTrunc`（H3_FRAME_ERROR），与 `H3Frame.h3_scan` 相同，除非已完整的帧已经构成无效的帧序列，那时先到的 H3_FRAME_UNEXPECTED 保留（`h3_front_truncation_agrees`、`h3_front_trunc_iff_scan`），流结束后不再等待（`h3_front_ended_decides`）；帧层错误在流继续增长或结束后保持不变（`h3_front_err_app`，修订前后面跟半个帧时会退回「仍在等待」，`h3_front_remembers_sequence_error`） |
| `theories/H3Msg.v`、`H3Settings.v`、`H3Cancel.v`、`H3Push.v`、`H3Send.v` | HTTP/3 报文语义（H3-S3）、SETTINGS（H3-S4）、取消与错误码（H3-S5）、服务器推送（H3-S6）、发送方与 QPACK 编码器（H3-S8）；请求流的完整结果 `h3_outcome` 区分等待、帧层连接错误、H3_REQUEST_INCOMPLETE、字段节解码失败、畸形报文与接受，`h3_read` 是它在接受上的投影（`h3_read_is_projection`）；流结束后必有结论（`h3_outcome_progress`，对不会阻塞的解码器），同一流上的第二个请求是错误而不只是不被接受（`h3_second_request_is_error`）；解码器可以回答「阻塞」时用 `h3_outcome_q`，多一个结果 `OBlocked`（等编码器流，区别于等请求流字节的 `OWait`），流结束后要么已决定、要么因本流某个字段节阻塞而等编码器流（`h3_q_ended_outcomes`、`h3_q_blocked_why`），已决定的结果不随编码器流推进而改变（`h3_q_final_stable`），没有字段节阻塞时必已决定（`h3_q_unblocked_decides`）；后两条的前提 `dec_later` 对具体 QPACK 连接的证明在 `QpackH3.v` |
| `theories/Observe.v` | 跨协议统一的观察结果理论：一个读者（输入是一条流到目前为止的字节或事件、是否已结束，环境是它依赖的其他流）的结果分三态：已决定、等本流输入、等其他流；四条性质 `WellBehaved`：已决定的结果随输入增长、环境推进都不变（`Stable`），不在等其他流的结果不随环境推进改变（`OtherStable`），流结束后不再等本流输入（`EndProgress`），观察相同则状态相同；由此得到决定不会撤回（`decided_persists`）、同一条流的两个前缀上的决定相同（`decided_unique`）、结束时的结果就是任何更早的决定（`end_is_earlier_decision`）、结束后等其他流的状态一旦结束就已决定（`end_other_then_decided`）；四个实例：HTTP/1.1 请求、HTTP/2 响应流、gRPC 调用、HTTP/3 请求流经 QPACK 解码器连接（`all_layers_well_behaved`），HTTP/3 的等待其他流在插入到位后消解（`h3q_other_resolves`） |
| `theories/CompSpec.v` | 请求走私通用组合理论的规范层（阶段一，见 [`docs/composition.md`](composition.md)）：跳上的逻辑请求 `lreq`（身份、来源、边界、内容、权威、字段节）、合法改写 `rewrites`、七个保持性质 `Cardinality`/`Boundary`/`Order`/`Content`/`Authority`/`Field`/`Identity` 及 `Semantic`、`Full`；蕴含（`identity_order` 等）与不蕴含的见证：边界一致不推出语义一致（`boundary_not_semantic`）、语义一致不推出边界一致（`semantic_not_boundary`）、顺序弱于身份（`order_not_identity`）、计数弱于顺序（`cardinality_not_order`）；跨协议请求身份 `rid` 与 `IdPreserving`，只看字节的字段节绑定不保持身份（`content_binding_not_injective`）；接受与提交、结局 `fate`、在提交点陈述（`committed_ignores_provisional`）、量化范围 `scope` |
| `theories/CompAgree.v` | 组合理论阶段二，Agreement：两个读者（可跨协议，经输入翻译）的一致性 `Agree`；`WellBehaved` 推不出一致（`well_behaved_not_agree`）；结束输入上的一致推出任意时刻的一致（`agree_from_end`）；报文读者（`CompStream.v`）是 Observe 读者，`WellBehaved` 当且仅当前缀稳定（`mr_well_behaved`、`stable_of_well_behaved`） |
| `theories/CompStream.v` | 组合理论：报文读者 `mreader`、连接上的请求序列 `mstream`、边界一致提升为序列前缀可比 `mstream_comparable`（不依赖 Observe，`Stream.stream_fuel_comparable` 现在是它的实例） |
| `theories/CompRefine.v` | 组合理论阶段二，Refinement：对任意载体的忠实接收方 `faithful_mr` 与通用配对定理 `hop_safe`；前缀序传递 `prefix_by_trans`；后端精化 `mstream_refine`、`hop_refine_back`，前端精化 `hop_refine_front`；反方向的反例 `over_accept_unsound`、`under_approx_sender_unsound` |
| `theories/CompCompose.v` | 组合理论阶段二，Composition：`Safe(A,B) ∧ Relay ∧ Safe(B,C) ∧ Compatible → Safe(A,C)`（`safe_trans`，跨协议）、任意多跳 `chain_safe`；前提必要性 `relay_rewrite_breaks`、`tolerance_breaks`、`reorder_breaks`；读者在输入翻译下组合封闭 `precompose_well_behaved`、`agree_precompose` |
| `theories/CompTrace.v` | 组合理论阶段二，Trace Safety：前端写出/中止、交付、后端读取任意交错的系统；任意时刻 `B_t ⪯ F_t`（`trace_prefix`）与边界不变量（`trace_boundary`），稳定性取自 Observe（`trace_safe_wb`）；中止后复用连接的走私见证 `abort_reuse_breaks` |
| `theories/CompInst.v` | 组合理论阶段三：已有 HTTP 定理作为实例。`ReqFwd.be_stream_prefix`、`ReqFwdDev.be_stream_prefix_on`、`Expect.be_stream_prefix_close`、`TwoHop.fbe_stream_prefix`、`Stream.stream_fuel_comparable` 的连接级归纳已改为通用定理（`pair_step_is_hop_safe`），阶段三时 178 条配对定理中 144 条经由这一步；新结论：任意时刻任意交错下的不走私 `h1_trace_safe`（任意 RFC profile）、`ngx_trace_safe`，后端读者保留解析器的等待、拒绝与关闭标志，增量读取等于整段解析的前缀（`h1_trace_batch` 对 `Stream.stream_fuel`、`ngx_trace_batch`），两跳链路 `h1_chain`、`h1_chain_ngx_hap`（中继保序是前提）；统计见 `docs/composition.md` 第 3 节 |
| `theories/CompIdent.v` | 请求身份唯一性：`UniqueIds` 是独立性质（`identity_allows_duplicates`：`[r,r]` 满足 Identity、Order、Semantic、Full），由跨协议的身份生成器证明（HTTP/1.1 连接内序号、HTTP/2/3 开流时递增流号、QPACK 流内序号、gRPC 流内编号），开流与提交分开：可达状态已分配与已提交身份都唯一（`allocated_unique`、`generated_ids_unique`、`commit_once`），流号不可复用（`stream_reuse_refused`），已开的流可乱序提交（`commit_any_order`、`out_of_order_commit_reachable`），内容相同的请求身份不同（`same_content_distinct_ids`），身份决定来源（`origin_functional`），Identity 保持唯一性（`identity_preserves_unique`） |
| `theories/CompObs.v` | 观察等价与允许改写分离：`ObsEq K`（维度 K 上投影相等）是等价关系并随维度弱化（`obs_equivalence`、`obs_weaken`、`obsby_trans`）；允许改写有方向，不自反、不对称、不传递（`rewrite_not_refl`、`rewrite_directed`、`rewrite_not_trans`）；不允许改写时 `Full`、`Semantic` 即 `ObsBy`（`full_none_obs`、`semantic_none_obs`） |
| `theories/CompSched.v` | 其余配对定理的通用形式：带状态与隧道的读者 `sched_safe`（WebSocket/升级隧道 `Tunnel.tunnel_agree`、提前关闭 `NgxTomcat.tunnel_agree_close`、按位置换 profile `ConnState.be_cstream_prefix_on`、响应方向 `RPair.rd_stream_prefix`），中止写出后关闭 `abort_safe`（`EnvoyPair.abort_then_close_on`、`Expect.abort_then_close`），读切分循环 `rloop_safe`（`NgxNgx.ngx_rd_prefix`）；接入后 179 条配对定理中 175 条传递依赖通用定理，例外是 Node.js 读循环（结果依赖读的切分），见 `docs/composition.md` 第 4 节 |
| `theories/CompMux.v` | 多路复用连接上按流号的 Identity：逐流一致 `MuxAgree` 对任意帧交错成立（`mux_safe`），按位置的一致对正确接收方也不成立（`mux_positional_fails`），沿链路组合（`mux_trans`）；降级到 HTTP/1.1 时按位置命名保持身份当且仅当无流出现两次（`one_per_stream_id`），每流至多一个请求时成立（`rq_one_per_stream`，HTTP/3 实例 `h3_downgrade_id`），一流两个请求时不成立（`two_per_stream_breaks`） |
| `theories/InstH1.v` | 协议实例化 I01：HTTP/1.1 跳的完整逻辑请求（身份、来源、边界、方法/target/版本/内容、Host、头部与 trailer 字段），对任意 RFC profile 是 `Full` 前缀（`h1_full`、`h1_full_parts`、`h1_read_end`；前后端来源记录独立时：`h1_full_indep`、`h1_identity_origin`），任意交错下是 `Semantic` 前缀（`h1_trace_semantic`）；见 `docs/composition.md` 第 9 节 |
| `theories/InstIdent.v` | 协议实例化 I02：`H2State.conn_recv` 的运行与 HTTP/3 请求流（RFC 9000 §3.2 隐式开流）都是 `CompIdent.Gen` 的运行（`h2_reach_gen`、`h3_reach_gen`）；开流、传输层结束（远端半关闭、Size Known/Data Recvd）与请求提交（字段块完整、未重置、解码已决定）分开，store-and-forward 与 early-forwarding 两档（`h2_committed_opened_ended`、`h2_continuation_delays_commit`、`h3_committed_complete`）；HTTP/3 提交绑定到当时的 QPACK 状态并要求请求被接受（`h3x_commit_accepted`、`h3_header_decided_not_accepted`）；`commit_any_order_gen` |
| `theories/InstQpack.v` | 协议实例化 I03：QPACK 表相关的前缀解析 `qsec_of_raw`，带执行历史的解码器运行 `HRun`，到达/解码/当前三张表（`dq_conn_sound_arrival`、`three_tables_differ`） |
| `theories/InstGrpc.v` | 协议实例化 I04：gRPC 的 HTTP 请求、调用、消息三种身份（`grpc_ids_distinct`、`grpc_msgs_gen`、`grpc_msgs_rechunk`、潜在消息域 `grpc_proxy_msg_id_space` 与观测域 `grpc_proxy_obs_msg_ids`、字节偏移边界 `grpc_msg_ends_body`） |
| `theories/Legacy.v` | 迁移 E02：旧配对定理的结论形状 `LegacyShape` 等价于 `ObsBy K_old`（`legacy_shape_obsby`），`Full` 推出旧结论（`full_legacy`、`h1_full_legacy`），四条 RFC 配对升到 `Full`（`rfc_pair_full`），反方向反例（`legacy_not_full_*`），旧读者不看关闭标志（`legacy_reads_past_close`、`legacy_to_view`） |
| `theories/ProfileRefine.v` | 迁移 E03：带观察映射的语义精化 `RefinesBy`、安全保持 `safety_preservation`；五类 Profile 的实例：RFC 选择 `rfc_choice_agree`、更严格 `stricter_refines`/`profile_update_keeps`、兼容扩展不是精化 `extension_not_refinement`、实现偏差与未知行为（`docs/profile-refinement.md`） |
| `theories/CrossId.v` | 迁移 E04：跨层身份；`h2_downgrade_id`、`h3x_downgrade_id` 在协议运行上重证降级映射单射与定义域完整（取代 `CompMux.h3_downgrade_id`），`h3x_h1_identity` 把 H3X 提交、QPACK 接受、降级写出顺序（前提 `DowngradeOrder`）与 H1 `Full` 接起来；`goodmap_compose` |
| `theories/H3Live.v` | 评审 R06：带字节与字段节对应的 HTTP/3 提交见证 `h3x_live_corresp`（具体 QPACK 前缀解析器 `qprefix_parse`，`ArrivalCorrespondence` 对到达表成立）；收尾 S01、S03：在 RFC 9204 静态表上的提交见证 `h3x_live_rfc` 与解码错误见证 `h3x_error_rfc` |
| `theories/TraceRefine.v` | U5：轨迹精化。`RefinesClose`（接受时同剩余、请求按 `S` 相关、抽象关闭则具体也关闭）推出改标意义下 `Traces(具体) ⊆ Traces(抽象)`（`trace_refines`）与轨迹安全保持（`trace_safety_preservation`）；只比较忘掉关闭标志的读者不够（`close_matters`）；`profile_le p q` 时带关闭标志的 `p` 精化不关闭的 `q`（`profile_trace_refines`、`h1_profile_trace_safe`）；两个都带关闭标志的 profile 之间 `profile_trace_refines_close`、`h1_profile_trace_safe_close` |
| `theories/SecTight.v` | W01、W03、W04：`Inv` 的准确含义与可达见证 `reach_two_unread`；nginx 实际关闭读者上的第 1 跳 `Full`（`ngx_full_close`）与 `chain_security_close`；三方独立来源记录下端到端 `Semantic` 的充要条件（`ngx_chain_semantic_indep`、`ngx_chain_identity_origin`），每跳一致充分不必要（`ngx_chain_origin_hops`、`ngx_chain_hop_origin_not_needed`） |
| `theories/ChainTrace.v` | W02：两跳与 nginx 合成一个执行系统（联合步 `JStep`），每个可达联合状态满足联合不变式与端到端 `R_chain` 前缀（`chain_trace_safe`）及端到端 `Semantic`（`chain_trace_semantic`） |
| `theories/ChainBatch.v` | W05：联合轨迹与批处理链的对应。nginx 的写出恰为其提交前缀经 `fwd_of` 的像（`chain_fwd`），两个接收方的提交都是批处理链 `chain_batch` 在当前线上字节上的前缀（`chain_trace_batch`，每跳复用 `trace_batch`） |
| `theories/ChainRun.v` | W06：可执行联合步 `jstep_fn` 与其可靠性 `jrun_sound`；非空见证 `chain_run_witness`（三个写出，nginx 改写并转发两个后关闭，后端正常提交两个）与 `chain_run_safe` |
| `theories/HapTrace.v` | W07：HAProxy 模型的前缀稳定性 `hap_req_app`、`hap_full_stable`（由模型自身的精化定理得出），单跳轨迹安全 `hap_trace_safe`，前端 → nginx → HAProxy 联合执行的实例 `ngx_hap_chain_trace`、`ngx_hap_chain_semantic`、`ngx_hap_chain_batch` |
| `theories/HapPolicy.v` | HAProxy 作中间件：显式转发策略关系 `HapPolicy`（不得改动：方法、target、内容、Host、`hap_req_hidden` 以外的字段；声明的改写：版本改为 HTTP/1.1、重新生成分帧（chunked 带原 trailer，或 Content-Length 等于内容长度）、删去 `hap_removed` 中的逐跳字段），`hap_fwd_policy`；带连接生命周期的中继 `hap_relay_close` 与 `hap_relay_close_policy`、`hap_relay_close_count`、`hap_reads_close_mr`、`hap_relay_close_after_close`；批处理链 前端 → HAProxy → 后端 的 `hap_mid_chain_gen`、`hap_mid_chain_semantic`（在 `W_h1` 上：HAProxy 不改写 Host，不需要声明 authority 改写），RFC 后端 `hap_rfc_mid_semantic` 与 HAProxy 后端 `hap_hap_mid_semantic`；见证 `hap_policy_witness`（Host、Keep-Alive 原样转发，Proxy-Connection 删去） |
| `theories/MidChain.v` | `ChainTrace` 联合系统对中间件参数化：读者 `mr1`、写出 `fwd`、检查 `ok`、策略 `Pol`；`MStep`、`MReach`、`mreach_parts`、`mid_trace_safe`（两跳各自 `Inv`，中间件写出是其提交的 `Pol` 像，后端提交是前端写出的 `R_mid` 前缀）、`mid_trace_semantic`，可执行联合步 `mjstep_fn` 与 `mjrun_sound` |
| `theories/HapChain.v` | HAProxy 接入联合轨迹：`hap_mid_trace`，前端 → HAProxy → RFC 后端 `hap_rfc_mid_trace`、`hap_rfc_mid_trace_semantic`，HAProxy → HAProxy `hap_hap_mid_trace_semantic`；非空见证 `hap_chain_run_witness`（三个写出，HAProxy 读入两个、Host 不变地转发，读到 `Connection: close` 后停读，后端提交两个）与 `hap_chain_run_safe` |
| `theories/SecLattice.v` | W08：五条安全性质之间的蕴含与独立。Origin 蕴含 Order（`origin_order`），Request 与 Origin 恰为 `Semantic`（`request_origin_semantic`），Boundary、Request、Origin 在单对列表上相互独立（`indep_request`、`indep_origin`、`indep_boundary`），列表语义不足以保证生命周期（`indep_conn`）；`four_suffice` 不含 Connection，五条的最小充分集见 `SecObs.v` |
| `theories/SD*.v` | 请求走私定义分支（SD01–SD176，v1.0 后转入维护；清单 `docs/smuggling-core-v1.md`，总结 `docs/smuggling-theory-summary.md`），候选定义、对照、外部证据归约；正式定义 `SDSpec.SmugglingFree`（K3，`docs/smuggling-k3-spec.md`），与主线的关系见 `docs/smuggling-assurance.md`；检查 `scripts/check-sd.sh` |
| `theories/SDGeneric.v`、`SDGenericH1.v` | 协议无关的结构完整性 `StructIntegrity`（载体单元上的锚点与足迹，不要求连续区间）；H1 实例在良构域上等价于 `SDSpec.SmugglingFree`（`h1_conservative`）；见 `docs/smuggling-generic-v8.md` |
| `theories/SDGenericWF.v`、`SDGenericH2.v` | 通用规范下的良构层（`CarrierWF`、三种身份唯一性）；HTTP/2 实例：写方足迹取帧标签，读方足迹取读方状态变化，nginx H2 链满足 `StructIntegrity`（`h2_chain_si`）；见 `docs/smuggling-h2-v9.md` |
| `theories/SDGenericH2T.v`、`SDGenericH3.v` | 带实际提交时刻的 H2 执行（`h2_chain_si_timed`、执行级见证）；HTTP/3 实例：读方来源标签与 nginx 缓冲同步，nginx H3 链满足 `StructIntegrity`（`h3_chain_si`）；见 `docs/smuggling-h3-v10.md` |
| `theories/SDObsPos.v`、`SDObsInst.v` | 观察语义充分性：执行位置 `ReachP`、通用规范 `ObsAdequate`；H2/H3 全部前端提交唯一、H3 写方非空版本与 `CarrierWF`、H2 DATA 帧覆盖、H3 标签恰为提交前全部单元（`h3_obs_adequate`）；见 `docs/smuggling-obs-v11.md` |
| `theories/SDObsJoint.v`、`SDObsH1.v`、`SDObsH23.v` | 统一观察保证：一次执行的状态历史 `ReachH` 同时给出输入位置、执行位置与来源（`h2_joint`、`h3_joint`）；日志追加性 `fixed_at`；H1 `ObsAdequate` 实例；H2 DATA 充分性与 HPACK 头部非局部见证；观察定义与观察保持的区分；见 `docs/smuggling-obs-v12.md` |
| `theories/SDTrans.v`、`SDTransInst.v` | 跨协议转换规范：异构载体的两跳、转换身份 `TransSource`/`TransInj`、策略、端到端来源与唯一性（`e2e_origin`、`e2e_exclusive`）及不组合反例、语义保持与共享状态、生命周期；见 `docs/smuggling-trans-v13.md` |
| `theories/SDTransChain.v`、`SDTransH23.v` | 转换实例化：同一执行导出的 H1 后跳、语义全性、写者级唯一性、生命周期迹；H2/H3 → H1 综合定理 `h2_h1_translation`、`h3_h1_translation`；见 `docs/smuggling-trans-v14.md` |
| `theories/SDTransRun.v`、`SDTransMulti.v` | 由可达性导出后端记录的 H2/H3 综合定理及非空实例；有限多跳组合：桥接关系 `Own`、复合来源 `Path`/`srcN`、复合语义 `RelN`、全局轨迹投影与 `chain_e2e`；见 `docs/smuggling-trans-v15.md` |
| `theories/SDTransStrong.v` | 提交事件的唯一性与覆盖契约（`CommitCover`）、`GlobalCoherence` 不足的反例、强化定理 `chain_e2e_strong`；见 `docs/smuggling-trans-v16.md` |
| `theories/SDTransJoint.v` | 前端、HTTP/1.1 中间节点、后端的联合执行 `KStep` 及其轨迹 `ktrace`；由执行推出 `BridgeSafe`、`MidSafe`、生命周期与 `CommitOnce`；`lift` |
| `theories/SDTransJointH.v` | H2/H3 → H1 → H1 综合定理 `h2_joint_e2e`、`h3_joint_e2e` 及两个非空联合实例 |
| `theories/JointRun.v` | 两个联合实例的计算部分（第 2 跳的投递与两次读取，`vm_compute`），供 `SDTransJointH` 使用 |
| `theories/ESAsync.v` | ES02–ES04：异步 FIFO 转发的状态 `ast` 与迁移 `AStep`（前端提交、入队、出队写入、后端执行分开），队列守恒 `es_qinv`、`es_conserve_all`、`es_source_map`，可排空性 `es_drainable`；见 `docs/execution-semantics-v1.md` |
| `theories/ESSim.v` | ES05–ES07：模拟关系 `SimR`、异步执行到同步 `KStep` 执行的前向模拟 `es_sim`、反向嵌入 `es_embed`、排空时同步可达 `es_drained` |
| `theories/ESSeg.v`、`ESCore.v` | ES08：第 2 跳状态与事件性质的迁移、未排空时的段定理 `es_seg`；H2/H3 链在每个异步状态上的 `ChainBoundary` 与 ¬`ChainSmuggling`（`es_h2_boundary`、`es_h3_boundary`），排空时的 `ChainIntegrityFull` |
| `theories/ESWitness.v` | ES09：nginx H2 链的两个请求经异步队列、交错写出与投递、RFC 后端读取直至排空的可达实例 `es_witness` |
| `theories/ESBlocks.v` | ES12：分层计数块的一般理论（`blk`、`LRun`、`blk_in`、`blk_nodup`、`blk_before`、`blk_fifo`），以及轨迹中事件先后与唯一性的引理 |
| `theories/ESTrace.v` | ES12–ES17：带历史的异步运行 `ARunH`、异步全局轨迹 `atrace`/`gtrace`；前端投影 `es_front_proj`、后端投影 `es_back_proj`；三态 `es_status`、唯一 `es_unique`、因果 `es_causal`、FIFO `es_fifo`；`AsyncIntegrity` 与 `es_async_integrity`；见 `docs/execution-semantics-v2.md` |
| `theories/ESChainAsync.v` | ES18：H2/H3 链的 `ChainIntegrityFull` 与 ¬`ChainSmuggling` 绑定到同一次异步执行的历史（`es_h2_async`、`es_h3_async`），不要求排空 |
| `theories/ESSync.v` | ES19：嵌入的同步执行上 `gtrace = ktrace`（`es_sync_trace`）、排空时两轨迹为置换（`es_drained_perm`）、同步轨迹的立即写出性质 `kt_immediate` |
| `theories/ESWitness2.v` | ES20：带历史的见证（未入队、已入队未写出、交错后排空），其轨迹不是任何同步执行的轨迹；`es_h2_async` 前提在 SD140 H2 执行上的实例 |
| `theories/ESPrefix.v` | ES22：异步轨迹的前缀稳定性 `es_trace_prefix`，终态标签 `h_cm` 不改写较早事件（`es_h2_prefix`、`es_h3_prefix`）；真实 H2/H3 前端上的未排空异步实例（`es_h2_interleaved`、`es_h3_interleaved`）；见 `docs/execution-semantics-v3.md` |
| `theories/ESAbort.v` | ES23–ES27：部分写入后中止 `XA`、关闭后取消 `XK` 的扩展执行 `XRunH`；请求级与字节级守恒 `es_xinv`、`es_xbytes`，五态 `es_xstatus`，关闭后冻结 `es_closed_frozen`、后端只收完整请求 `es_x_received`、清理终止 `es_cleanup`；保守扩展 `es_x_embed`、`es_x_restrict`，`es_x_not_sync` |
| `theories/ESAbortChain.v` | ES28：扩展状态（含关闭与部分写入）上的段定理 `es_x_seg`、H2/H3 链 `ChainBoundary` 与 ¬`ChainSmuggling`（`es_h2_xboundary`、`es_h3_xboundary`）；ES29 链上推论 `es_h2_xintegrity`、`es_h3_xintegrity` |
| `theories/ESAbortTrace.v` | ES29：带显式终态（写出 `GFin`、中止 `GAbort`、取消 `GCancel`）的轨迹 `xtrace` 与 `XIntegrity`、`es_x_integrity`，清理后全部结束 `es_x_resolved`，前缀稳定 `es_xtrace_prefix` |
| `theories/ESWitness3.v` | ES30：计数前端上三种终态与「已关闭、队列未处理」的实例 `es_witness3`；真实 H2/H3 前端上部分写入后中止的关闭状态满足 ES28/ES29（`es_h2_xnonvacuous`、`es_h3_xnonvacuous`） |
| `theories/ESClose.v` | ES32：干净关闭 `YStep`（`YZ`、`YC`、`YK`），守恒 `es_yinv`，写端关闭后冻结 `es_wclosed_frozen`；ES34：请求完成状态 `rst` 与刻画 `es_rst_spec`；ES35：只前进 `es_rst_adv`、蕴含 `es_rst_impl`；见 `docs/execution-semantics-v4.md` |
| `theories/ESCloseTrace.v` | ES33：连接事件 `ctrace`、`es_ctrace`；ES36–ES38 通用部分：`es_xintegrity_gen`、写出投影 `es_wtrace_filter`、来源 `es_abort_unsourced`、`es_x_sourced`；清理路径 `es_y_cleanup` 与不强制 `es_y_idle`；ES39：`es_ytrace_prefix`、`es_xtrace_gtrace` |
| `theories/ESCloseChain.v` | ES36–ES38 在 H2/H3 链上：关闭执行上的原 `ChainIntegrityFull`（写出投影）、`CommitCover`、`GlobalCoherence`（`es_h2_yfull`、`es_h3_yfull`）；ES28 带干净关闭（`es_h2_yboundary`、`es_h3_yboundary`） |
| `theories/ESWitness4.v` | ES40：干净关闭、已写未投递、已投递未消费、读端关闭的实例 `es_witness4`，部分写入后关闭 `es_witness4_abort`；真实 H2/H3 前端上的两种关闭状态（`es_h2_ynonvacuous`、`es_h3_ynonvacuous`） |
| `theories/ESRetry.v` | ES42–ES48：逻辑请求、尝试、后端提交三种身份与显式重试授权 `RetryPolicy`、`Authorized`；来源与唯一性 `es_r_inv`；每尝试至多一次 `es_attempt_amo`；`SafeRetry` 下每逻辑请求至多一次 `es_safe_logical_amo`；尝试生命周期 `es_att_step`；逻辑请求状态 `lstat_of`、`es_lstat_spec`、`es_lmulti_iff`；禁用重试 `es_noretry`；见 `docs/execution-semantics-v5.md` |
| `theories/ESRetryEmbed.v` | ES48：ES-III-B 的可达状态读成身份模型后满足全部不变式，尝试 i 即逻辑请求 i（`es_y_retry_embed`） |
| `theories/ESRetryWitness.v` | ES49–ES50：重复提交、无重试的边界失败、未授权单次提交、安全重试、同内容不同身份的实例；蕴含与非蕴含汇总 `es_retry_independent` |
| `theories/ESRetrySim.v` | ES55–ES56 的工具：身份模型的有限路径 `RStarN`、无重试历史 `NoRetryH`；只改状态与读端的同步路径 `es_sync`；见 `docs/execution-semantics-v6.md` |
| `theories/ESRetryExec.v` | ES56：ES-III-B 的每个执行对应一个无重试的身份模型执行（`es_y_rrun`、`es_y_rrun_auth`）；像的必要形状 `es_y_image_shape` |
| `theories/ESRetryConc.v` | ES52–ES59：具体重试执行模型（每次尝试一条新连接，`ZStep`、`ZRun`）与抽象映射 `abs`；不变式 `es_zinv`；到身份模型的模拟 `es_z_rrun`、`es_z_auth`；尝试层性质 `es_z_attempt_level`；`BoundaryOK` 与 SD 边界 `es_z_boundaryok`、`es_z_sd_boundary`、`es58_both`；`SafeRetry` 迁移 `es_z_safe`、`es_z_noretry`；可实现性 `es_z_one_queued` |
| `theories/ESRetryWitness2.v` | ES56、ES58–ES60：非像的抽象执行 `w_not_image_y`、`w_not_image_z`；具体实例 `i_noretry`、`i_safe`、`i_dup`；`BoundaryOK` 与 SD 边界互不蕴含 `i_bok_not_sd`、`i_sd_not_bok`；前端不可观察 `i_unobservable`；汇总 `es_retry_instances` |
| `theories/ESObs.v` | ES61–ES68：观察层级 `lvl`（O0–O3）；逐事件观察 `oev_of` 与观察历史 `ohist`；投影 `ohist_proj`、`obseq_mono`；历史决定视图 `es_recon`；观察策略的可靠性 `Sound` 与授权 `ZOAuth`、`es_obs_logical`；O3 精确 `es_o3_exact`；保守策略 `KS` 的可靠性 `ks_sound`、最大性 `ks_maximal`、单调 `ks_mono`；下界 `kd_sound`；见 `docs/execution-semantics-v7.md` |
| `theories/ESObsDec.v` | ES71–ES80：可观察、可判定、可执行的区分（`Decidable`、`Executable`、`ExecOn`）；可执行策略 `KDb`、`KDb2` 及反射；O0/O1 的执行变换 `es_surgery` 与完备性 `es_kd_complete01`、`es_ks_o0_o1`；O2 的早关闭标志、`kd2_sound`、执行变换 `es_surgery2`、完备性 `es_kd2_complete`；O3 `es_exec_o3`；AMO 可靠与 `SafeRetry` 可靠的比较 `es_amo_iff`、`es_amo_ks`；见 `docs/execution-semantics-v8.md` |
| `theories/ESObsDecWitness.v` | ES76、ES79：朴素 `KD O2` 不完备 `kd_o2_incomplete`；`AccAll` 不能无条件删除 `kd2_needs_acc`；从不接受的读方下两种最大性不同 `amo_not_safe` |
| `theories/ESReach.v` | ES81–ES90：执行的观察 `ObserveExec`；`ExactRep`；正方向 `exec_exactrep`、`exec_h1rep`、`exec_evsafe`；固定读方 `umr` 与两种写方 `PAny`、`PLp`，执行构造 `run_exec`；合同层 `contract_layer`、`ulp_uniform`；`H1Rep` 层 `h1rep_layer`；交换图与迁移 `es_da_safety`、`da_to_es`、`es_to_da`、`es_to_da_h1` |
| `theories/ESReachWitness.v` | ES85–ES89 的反例：无合同时离开 `H1Rep`（`any_empty`、`any_out_of_range`）；`ExactRep ⊊ H1Rep`（`exact_strict`）；`refexact_not_exact`；`h1rep_unsafe`；`obs_not_injective`；RFC 参考模型 `rfc_exactrep`、`rfc_strict`；`empty_write_not_h1rep` |
| `theories/ESPool.v` | ES91–ES100：有限连接池 `PStep`（逻辑连接、槽位、代次，分配、释放、关闭、回收，逐连接 `CompTrace`）；不变量 `es_pinv`；投影 `es_proj_exec`、`pstep_frame`；身份 `es_ids`、`slot_determines`、`gen_inj`；组合定理 `compose_provenance`、`compose_amo`；`es_pool_local`、`es_pool_sd`、`es_pool_safe`；单连接退化 `single_embed` |
| `theories/ESPoolWitness.v` | ES99–ES100：组合前提的必要性 `w_assign`、`w_isolation`、`w_local`，生命周期不必要 `w_lifecycle`；两条连接交错的可达运行 `two_conns` |
| `theories/ESRes.v` | ES101–ES109：有限槽位资源模型 `QStep`（槽位代次计数器、回收、内部清除 `QWipe`，运行态不含 ghost）；对应关系 `Sim`、`SlotRel`、`LogRel`；模拟 `res_sim_step`、`res_refines`；所有者与生命周期 `res_owner`、`res_lifecycle`；代次隔离 `res_gen_isolation`、`res_gen_log`、`res_log_prefix`；运行态性质 `RProv`、`RAMO`、`RIds` 与 `res_safe`、`res_ids`、`res_sd`；`LogOK` 拆分 `logok_split`、`compose_provenance_sound`、`compose_amo_unique`；系统级载体 `es_pool_system` |
| `theories/ESResWitness.v` | ES109–ES110：`LogOK` 各部分的反例 `w_sound`、`w_unique`、`w_complete`；逐连接 SD 推不出来源 `w_sd_not_prov`；容量 1 两代 `cap1_generations`、两槽交错 `two_slots`、实例安全 `lp_res_safe`；不清状态的复用 `w_stale` |
| `theories/ESShare.v` | ES111–ES119：客户端共享的持久连接 `XStep`（提交、逐客户端 FIFO 派发、与连接池相同的连接步骤）；身份 `cidx`、`Origin`；到连接池的多步模拟 `share_fwdsim`、`share_pool`；共享不变量 `share_inv`；`share_ids`、`cidx_inj`、`share_prov`、`share_amo`、`share_client_unique`、`share_proj`、`share_lifecycle`；连接池日志顺序 `pool_logmono`；`share_client_order`；单客户端退化 `share_single` |
| `theories/ESShareWitness.v` | ES118–ES120：两个客户端共享一条持久连接 `shared_persistent`；同一客户端跨连接完成反序 `cross_conn_inversion` |
| `theories/ESUnify.v` | ES121–ES129、INV19：共享客户端与有限槽位的统一模型 `UStep`；到资源模型的模拟 `unify_res`，到共享模型的模拟 `unify_share`（提升 `pother_lift`、`share_dispatch`）；两条路径 `unify_paths` 与观察相容 `unify_obs`、`unify_obs_full`；联合迁移的安全 `unify_safe`、身份链 `unify_ids`；`unify_sd`、`unify_gen_isolation`、`unify_lifecycle`、`unify_dispatch`、`unify_client_order`；分类不变量族 `unify_classes` |
| `theories/ESUnifyWitness.v` | ES129–ES130：一个槽位、两个客户端、两个代次 `unify_multi_gen`；跨槽位反序 `unify_cross_slot` |
| `theories/ESResp.v` | ES131–ES139、INV29：统一模型上的响应方向 `VStep`（逐槽位等待队列 `rside`、交付记录 `dlv`、派发记录）；不变量 `vinv_step`；`resp_owner`、`resp_src`、`resp_commit`、`resp_final_unique`、`resp_exchange_shape`、`resp_order`；同槽位跨代次提交顺序 `unify_gen_order`；到统一模型的观察模拟 `resp_proj` |
| `theories/ESGen.v` | ES141–ES149、INV39：后端生成步骤 `FStep`（`FGen` 按读到的提交生成响应），`GeneratedFor`、`Delivered`、`Origin`；到响应模型的观察模拟 `gen_proj`；不变量 `ginv`；`gen_src`、`gen_queue`、`gen_e2e`、`gen_e2e_full`、`gen_owned` |
| `theories/ESBytes.v` | ES152–ES159、INV49：响应字节层 `BStep`（后端写、分次刷出、关闭，前端按派发记录里的请求上下文解析），分帧合同 `RdOnline`；不变量 `binv`；`bread_enabled`、`bread_exact`、`bytes_owned`、`bytes_e2e`、`bytes_e2e_full`；观察模拟 `bytes_proj`、`bytes_resp_proj`；停止读取 `stop_no_read` |
| `theories/ESBytesRFC.v` | ES151、ES154、ES155：RFC 实例（写方 `rser`、读方 `spec_resp`），`resp_app`、`rfc_online`；交换映射 `written_exchange`、`written_spec_exchange`；`rfc_tunnel_stops`、`head_ctx_matters` |
| `theories/ESBytesWitness.v` | ES160：RFC 字节下的完整运行 `bytes_full_run`，不完整前缀读不出 `w_partial` |
| `theories/ESTerm.v` | ES162–ES164：读取上下文 `ReadCtx`，读方停止与下一状态 `reader_stop_next`、`reader_keep_next`；`Drained`、`drained_run`；EOF 合同 `RdEof`、`bread_cls_eof`、`bread_written_cls`、`cls_last` |
| `theories/ESLife.v` | ES165–ES168：字节层请求生命周期 `blstat`、`blife_adv`、`bterm_not_completed`；关闭与回收 `quiet_req`、`quiet_bytes`、`term_causes`；重开隔离 `reopen_isolates`；`done_e2e`、`final_unique`、`stop_residual` |
| `theories/ESTermRFC.v` | ES163、ES164、ES169：RFC 读方的 EOF 合同 `rfc_eof`、停止范围 `rfc_stop_scope`；IP 桥接 `hcx_of_ieq`；完整 HTTP 实例 `ht_hcx`、`ht_done_e2e` |
| `theories/ESTermWitness.v` | ES170：完整 HTTP 字节运行 `ht_run_head`、`ht_run_close`、`ht_run_eof`、`ht_run_interim` |
| `theories/ESJoint.v` | ES171–ES178：字节层执行的双向投影 `joint_trace`、身份映射 `JId`、六状态投影 `jstat`、归属 `joint_owner`、排队与派发 `dispatched_partition`、关闭 `close_bidir`、异常终止 `wipe_bidir`、`stop_bidir`、跨代隔离 `reopen_bidir`；提前 EOF 的有限延长 `drained_never_done` 与无限空执行 `idle_forever` |
| `theories/ESJointWitness.v` | ES179：完整 HTTP 运行 `jt_run_normal`、`jt_run_stopped`、`jt_run_eof` |
| `theories/ESJointMain.v` | ES180、INV70：总定理 `es180_joint` 与完整 HTTP 实例 `ht_joint_main`；见 `docs/execution-semantics-v18.md` |
| `theories/ESMux.v` | ES181–ES185、ES187：多路复用抽象模型 `mstep`、流身份 `key`、生命周期 `lstep`、共享轨迹 `run`、单流投影 `proj`、交换性 `local_commute` |
| `theories/ESMuxRFC.v` | ES182：抽象流状态与 RFC 9113 第 5.1 节（`H2State`）的对应 `rfc_view`、`rfc_sim` |
| `theories/ESMuxWitness.v` | ES189：`mx_reverse`、`mx_generation`、`sid_not_identity`；交换性前提的反例 `start_start_order`、`final_enables_start`、`close_disables` |
| `theories/ESMuxMain.v` | ES190、INV80：总定理 `es190_mux`；见 `docs/execution-semantics-v19.md` |
| `theories/ESMuxTerm.v` | ES191–ES196、ES198：终止模型 `tst`、`tstep`（本地与远端重置、GOAWAY、断开、在途帧），连接状态 `cstate`，`goaway_bound`、`drain_no_start`、`late_no_delivery`；见 `docs/execution-semantics-v20.md` |
| `theories/ESMuxTermWitness.v` | ES199：`tw_resets`、`tw_goaway2`、`tw_goaway_rejects`、`tw_drop`、`tw_contradiction` 等 |
| `theories/ESMuxTermMain.v` | ES200、INV90：总定理 `es200` |
| `theories/ESFlow.v` | ES201–ES206：流量控制模型 `fstate`、`fstep`（DATA、WINDOW_UPDATE、SETTINGS、在途队列），`fstep_base`、`frun_base`、`send_windows`、`send_nonpos`、`send_negative`、`recv_late`；见 `docs/execution-semantics-v21.md` |
| `theories/ESFlowMain.v` | ES207、ES208、ES210、INV92–INV98、INV100：三种交换性 `Enab`、`StateComm`、`ObsComm`，`send_send_enab_iff`、`send_send_comm`、`send_send_slots`，记账 `conn_accounting`、`str_accounting`，总定理 `es210`、`es210_es200` |
| `theories/ESFlowWitness.v` | ES205、ES206、ES209：`fw_race`、`fw_state_not_obs`、`fw_obs_not_state`、`fw_negative`、`fw_late` |
| `theories/ESFrame.v` | ES211–ES218：抽象帧 `xframe`、编码 `xwire`、三种长度 `plen`、`fclen`、`clen`、`len3`，逐流帧自动机 `sauto`、`sfold`，帧模型 `xstate`、`xsend`、`xrecv`、`xstep`、`xrun`，对应 `cont_xwire`、`sauto_h2state`、`sauto_h2state_all`、`h2state_cont_gap`、`xrun_flow`；见 `docs/execution-semantics-v22.md` |
| `theories/ESFrameMain.v` | ES220、INV102–INV108、INV110：`own_unique`、`block_exclusive`、`block_order`、`body_order`、`len_stream`、`len_inflight`、`no_send_after_end`、`deliver_complete`，总定理 `es220`、`es220_es200` |
| `theories/ESFrameWitness.v` | ES219：`fx_multi`、`fx_split`、`fx_malformed`、`fx_decode_error` |
| `theories/ESMsg.v` | ES222–ES226、ES227（部分）：响应合法性 `RespValid`、`StatusSec`、`StatusVal`、`FieldOK`、`CLOK`、`NoContent`，判定 `resp_check` 与 `resp_check_iff`，投影 `to_rmsg`、`valid_project`；见 `docs/execution-semantics-v23.md` |
| `theories/ESMsgFrame.v` | ES227、ES229、INV118：单流帧语义 `lscan`、`ldec`、`mfold`、`reasm`，`on_block_mblock`、`rnext_lscan`，重新分帧 `Refr` 与 `framing_invariance`，`EncOK`、`canon`、`realize` |
| `theories/ESMsgMain.v` | ES228、ES230、INV115、INV120：`vdel`、`vdel_iff`、`es228_step`、`levels`、`body_len`，总定理 `es230` |
| `theories/ESMsgWitness.v` | ES-VI-D2 的实例：`mw_refr`、`mw_complete_invalid`、`mw_messages` |
| `theories/ESReq.v` | ES232–ES237（部分）：请求首部 `req_head`、`hmeth`、`accept_head`，请求消息 `req_of`、`ReqValid`，`req_sem`、`req_framing_invariance`、`realize_req`；见 `docs/execution-semantics-v24.md` |
| `theories/ESBi.v` | ES231–ES235：双向状态 `bstate`、请求方向 `qconn`、`qstr`，步骤 `qsend`、`qrecv`、`qupd`、`qarr`、`bxstep`、`bstep`、`brun`，方法 `qmeth`、守卫 `bx_ok`，`qsend_shape`、`qrecv_shape`、`qdel_iff` |
| `theories/ESBiMain.v` | ES238–ES240、INV125–INV130：`RequestMethod`、`rm_unique`、`shared_identity`、`rm_run`、`meth_isolation`、`bresp_sound`、`bqdel_sound`、五个阶段、`late_isolation`、`reopen_isolation`、`brun_proj`，总定理 `es240`、`es240_es230` |
| `theories/ESBiWitness.v` | ES-VI-D3 的实例：`bw_early`、`bw_early_es240`、`bw_gate`、`bw_reopen` |
| `theories/ESXJoint.v` | ES241、ES242、ES246、ES247：联合状态 `xst`、事件 `xev`、步骤 `XStep`（`XS2`、`XS2d`、`XS1`）、`XReach`；交付序列 `dels`、`dels_once`；提交序列 `tsub`；投影 `x_proj2`、`x_proj1`，提升 `x_lift2`、`x_lift1`；见 `docs/execution-semantics-v25.md` |
| `theories/ESXMain.v` | ES243、ES250、INV131–INV140：来源链 `x_chain`、单射 `x_inj`、保持 `x_preserve`、顺序 `x_order`、联合不变量 `XInv`、`x_inv`、总定理 `es250` |
| `theories/ESXHttp.v` | ES244、ES245、ES248：完整 HTTP 实例 `fwdx`、`lctxx`、`hx_hcx`、`hx_es250`，`hx_accept`、`hx_down`、`hx_write`、`hx_ip`、`fwd_view`、`view_obs` |
| `theories/ESXWitness.v` | ES249：`xw_run`（两流乱序完成、顺序派发、两个后端连接）、`xw_chain` |
| `theories/ESBridge.v` | ES252–ES254（B3、B4）：`full_view`、`same_boundary`、`common_class`、`view_of_full`、`view_transfer`、`view_loses`；`ngx_section_fields`、`dec_agree`、`dec_obs`、`dec_sep`；见 `docs/execution-semantics-v26.md` |
| `theories/ESBridgeRun.v` | ES251、ES255、ES256（B1）：抽象帧 `absf`、纪律 `dok`、接收状态 `rst`/`rrun`、不变量 `RInv`、`b1_msg`、`b1_run`、`b1_log`、`b1_hpack`、流号分离 `sid_sep`；见 `docs/execution-semantics-v26.md` |
| `theories/ESBridgeIP.v` | ES257–ES260（B2）：`b2_foot`、`b2_commit`、`b2_unique`、`b2_pos`、`b2_iso`；联合结论 `Concl`、`es260`、`es259`、`es260_nonempty`；见 `docs/execution-semantics-v26.md` 与 `docs/inv-v15.md` |
| `theories/ESBridgeSim.v` | ES262–ES265、ES266 的核心：重命名 `ren`/`ren_inj`、翻译 `bevs`、具体状态机引理 `cr_idle`/`cr_live`/`cr_other`、模拟关系 `Inv`/`DInv`、`kind_post`、`sim_step`、`sim_run`、`sim_bevs`、`inv_life`、`inv_win`；见 `docs/execution-semantics-v27.md` 与 `docs/inv-v16.md` |
| `theories/ESBridgeJoint.v` | ES261、ES266–ES270：`BridgeScope`、`bscope_iff`、`es266`、`es266_prefix`、ES250 联合状态 `jst`、`es267`、`es268`、`es269`、`es262_rename`、边界 `bound_rst`/`bound_win`/`bound_lim`、`es270`；见 `docs/execution-semantics-v27.md` 与 `docs/inv-v16.md` |
| `theories/ESStream.v` | ES271–ES278、ES280：流式联合状态 `sst`、事件 `sev`、`sstep`、翻译合同 `Mono`/`PrefixC`/`CompleteC`/`FinC`、`hdet_contract`、不变量 `SInv`、`sinv_step`、`step_mono`、`cstream_step`、`progress`、`cstream_src`、`facts_order`、`disp_unique`、`commit_full`、`finish`、`obs_equiv`、`fb_no_early`、`es280`；见 `docs/execution-semantics-v28.md` 与 `docs/inv-v17.md` |
| `theories/ESStreamH2.v` | ES273、ES274、ES277、ES279：HTTP/2 → HTTP/1.1 实例 `hv`/`fin`、`fin_accept`、`accept_head`、`hdet_verbatim`、`verbatim_contract`、分离 `base_not_prefixc`/`merge_not_prefixc`、`es279`、`es280_h2`、`inv170`、边界 `stream_outruns`；见 `docs/execution-semantics-v28.md` 与 `docs/inv-v17.md` |
| `theories/ESStreamLife.v` | ES281–ES288、ES290、INV171–INV180：可实现性 `Realizable`、增量验证合同 `IVSound`/`IVFin`、扣留 `LimC`、读取器合同 `Faith`/`Stab`；生命周期状态 `lr`/`ls`、事件 `lev`、`kill`、`lstep`；不变量 `LRI`/`BTile`/`LInv`、`linv_step`、`read_next`、`read_inv`；`backend_commit_sound`、`abort_shape`、`abort_frozen`、`no_reattribution`、`reuse_boundary`、`closed_frozen`、`stream_frozen`（INV187）；`AbortSafe`、`Concl290`、`es290`；投影 `pr`/`PRel`/`proj_step`/`inv180`；见 `docs/execution-semantics-v29.md` |
| `theories/ESStreamLifeH2.v` | ES282、ES284、ES289、ES290：HTTP/2 → HTTP/1.1 实例（`qwrite` 翻译、`iv2`、`lim2`、后端 `bp2` = RFC 参考读取器）；声明长度 `clv`（与 `cl_ok` 同一读法）、`clv_eq`、`ivfin2`（INV188）；合同 `hdet2`、`contract2`、`fin2_ok`、`iv2_sound`、`lim2_ok`、`faith2`、`stab2`；`es290_h2`、`inv180_h2`；执行 `es289_normal`/`es289_cancel`/`es289_close`；分离 `no_withhold_commit`、`no_close_misattribution` |
| `theories/ESStreamResp.v` | ES291–ES298、ES300、INV181–INV187、INV189、INV190：联合状态 `rst`、事件 `rev`、守卫 `rguard`、`rstep`/`rrun`；投影 `levs`、`proj_rrun`；不变量 `RInv`、`rinv_step`；归属 `Deliv`、`deliv_owner`、`deliv_step`；`resp_no_request`、`rl_keeps`、`early_frozen`、`early_no_reuse`、`reuse_both`、`closed_both`；观察 `ReqObs`/`RespObs`/`LifeObs`/`GenObs`、`RespC`、`es298`；完整缓冲子集 `fbrun`、`fb_early_validated`；`resp_needs_commit`、`Concl300`、`es300`、`inv190` |
| `theories/ESStreamRespH2.v` | ES292、ES297–ES300：响应侧的 HTTP 实例（`rf2` 回显正文、`ef2` 对 POST 提前回答 413）；`respc2`、`efc2`、`es300_h2`、`es298_h2`；执行 `es299_normal`/`es299_reuse`/`es299_early`/`es299_cancel`、`es292_separate`；边界 `es299_boundary`、`fb_early_validated_h2`；分离 `sep_life`、`sep_resp`、`sep_early` |
| `theories/ESXRoute.v` | ES301–ES305、ES307、ES308、ES310、INV191–INV195、INV197–INV200：转发状态 `xrs`、事件 `xrev`、`XRStep`、`XRR`；路由 `route`、可投递性 `elig`；`route_chain`、`route_iff`、`route_final_unique`、`route_interim`；不变量 `XRInv`、`xrinv_step`；终止稳定 `xstep_term`、`term_no_delivery`；`fwd_three`、`fwd_final_once`、`fwd_isolation`；主定理 `Concl310`、`es310`；`xr_lift` |
| `theories/ESStreamRoute.v` | ES306、INV196、INV197（流式）：带流号记录的流式状态 `srs`、事件 `sev`、`sstep`/`srun`；不变量 `SRInv`、`srinv_step`；`early_route`、`final_route`、`fwd_keeps`、`abort_drop` |
| `theories/ESStreamRouteH2.v` | ES309（流式）：HTTP 实例上提前响应的投递与中止后的丢弃、重新打开的代上的最终响应 `es309_stream` |
| `theories/ESXRouteWitness.v` | ES309（跨协议）：两流乱序响应、流 1 重置后其响应路由但不投递 `xr_run_h1`、`xr_run` |
| `theories/ESRespConv.v` | ES311–ES317、INV202–INV207：转换 `cv_info`、`cv_final`、`cv_seq`；保持关系 `RespPreserved`（`Kept`、`NormBody`、`BlockOf`）；`cv_preserved`、`cv_valid`、`cv_status`、`cv_head`、`cv_none`、`cv_info_101`；分帧 `cv_frames`、`cv_realize`、`cv_frames_body` |
| `theories/ESXResp.v` | ES318、ES320、INV201、INV208–INV210：带实际发送的转发状态 `yrs`（编码器状态类型 `Ex`，按槽位与代索引）、`YStep`（`YSJ`、`YSDrop`、`YSNone`、`YSSend`）、`YR`；不变量 `YInv`（`SentLog`、`LogPlan`）、`yinv_step`、`yinv_reach`；`DelivOK`、`deliv_source`；`Concl320`、`es320`；提升 `y_lift2`、`y_lift1` |
| `theories/ESRespSrc.v` | 共享响应来源接口 `RespSource`；完整缓冲实例 `fb_source`，流式实例 `st_source`；ES-VI-F 桥接义务 |
| `theories/ESXRespWitness.v` | ES319：转换实例 `cvx_normal`、`cvx_info`、`cvx_nobody`、`cvx_none`、`cvx_frames`；ES240 层收发 `h2_send`；联合模型完整执行 `yr_run`、`yr_deliv` |
| `theories/ESXSync.v` | ES321–ES328、ES330、INV211–INV220：在途帧重放 `rpc`、规范事件 `cev`、`pev`；契约 `Sy`；同步不变式 `CSync`、`csync_init`、`csync_recv`、`csync_lift`、`csync_sends`、`csync_step2`；计划 `itx`、`planx`；`YSync`、`ysync_reach`；`fold_items`；`Deliv330`、`es330`；`Concl330`、`es330_main`；ES340 所用的 `deliv_plan`（验证交付 ⇒ 计划折叠完成） |
| `theories/ESXSyncWitness.v` | ES329：一项动态表的有状态编解码 `henc`、`hdec`（`hsy_init`、`hsy_step`、`hdec_stateful`）；ES240 帧层的多流交错、重开与旧状态失步 `hw_frames`；联合模型实例 `hyr_run`、`hyr_sync` |
| `theories/ESXStream.v` | ES331–ES338、ES340、INV221–INV230：联合状态 `zst`、步骤 `zstep`、守卫 `zguard`、可达 `ZR`；前端事实 `lstep_facts`、`sstep_rfact`；保持关系 `Kept`、`bstep_kept`；计划 `zplan`；不变量 `ZCore`、`ZInv`、`zinv_step`、`zinv_reach`；`es332`–`es334`；交付 `Deliv340`、`FinalSrc`、`EarlySrc`、`es335`、`es336`；`es337`；`es338_abort`、`es338_send`、`es338_fresh`；主定理 `Concl340`、`es340` |
| `theories/ESXStreamWitness.v` | ES339：真实帧上的提前响应 `zw_early`、`zw_early_es336`；两流交错 `zw_multi`、`zw_multi_es335`；重置中止 `zw_abort`；守卫边界 `zw_guards` |
| `theories/ESE2E.v` | ES341–ES347、ES350、INV231–INV240：七项性质 `Safe7`、`DelivSafe`、`EndToEndSafe`；`deliv_bidir`、`es343`–`es345`；完整缓冲的关系 `orig_b`、`reqi_b`、`ans_b`、`commit_b` 与 `es342_buffered`、`es350_buffered`、`es347_once_buffered`、`es347_send_buffered`；流式的关系 `orig_s`、`reqi_s`、`ans_s`、`commit_s` 与 `es342_streaming`、`es350_streaming`、`es347_once_streaming`、`es347_abort_streaming`；合同记录 `E2EContracts`、`es350`、`es346` |
| `theories/ESE2EBody.v` | INV235：`bstep_done`、`brun_done`、`lstep_qfact`、`sstep_qfact`、`VBody`、`body_reach`、`inv235_body`、`es345_body` |
| `theories/ESE2EBridge.v` | ES348：ES270 的同一组见证上的 IP、SD、ES 衔接 `es348`、`SafeJ` |
| `theories/ESE2EWitness.v` | ES349：一个实例上的全部合同 `contracts`，五个场景 `es349`（含重开 `zw_reopen`），正常交付上的完整正文 `es349_body`，交付事件计数 `es_f01_witness` |
| `theories/ESE2EOnce.v` | ES-F01：`xstep_fin`、`bstep_fin`、`brun_fin`、`bstep_deliv_fin`；执行历史 `Tr`、计数 `dcount`、`tr_once`；`es_f01_streaming`、`es_f01_buffered` |
| `theories/ESFinal.v` | ES-F03：ES v1.0 与 INV v1.0 的统一入口 `es_final`、`es_final_body`、`inv_final` |
| `theories/ESGenWitness.v` | ES150：中间与最终响应由后端生成并交付给发出请求的客户端，另一请求未完成 `gen_full_run` |
| `theories/ESRespWitness.v` | ES140：两个客户端、中间响应、释放早于最终响应、未完成请求 `resp_multi`；跨槽位交付反序 `resp_cross_slot` |
| `theories/INVCore.v` | INV02–INV08：带标签迁移系统、`Reach`、`Star`；`Invariant`、`IndInv`、`RelPreserved`；归纳、加强、合取、弱化、辅助与相对归纳；历史扩展系统 `HStep`、`hist_iff`、`event_iff`；前向模拟 `FwdSim`、`FwdSimStar` 与迁移定理；两个反例（玩具系统） |
| `theories/P3Core.v` | P302–P305、P309（抽象部分）：有状态 Profile 接口 `SP`（状态、初始状态集合、迁移关系，任意输入与输出事件）；`INVCore` 实例 `Step`、`CStep`、`Live`；有限轨迹 `Run`、`Obs`、`Obs1` 与外部输入轨迹 `SRun`、`SObs`；无状态对象 `of_rel`、`Stateless`、`HistIndep`、`ResidualClosed`、`Decomp` 与 `stateless_iff`；两阶段对象 `phase`、`phase_strict`；`first_obs_collapse`；一项动态表 `table_strict` |
| `theories/P3Embed.v` | P306–P309：HTTP/1.1 实例（`hcont`、`HP3`）；嵌入 `of_parser`、`iota1`、`iota2`；v2 的连接观察 `Conn` 与 `of_parser_obs`；单次读取、接受语言保持；单射 `obseq_reader`；契约提升 `TLe`、`ext_contract_conn`；严格性见证 `keep1`、`p3_strict` |
| `theories/P3Baseline.v`、`scripts/check-p3.sh` | P310：`P3Stateless`、`P3Conservative`、`P3Strict` 与汇总 `p3_i_baseline`；历史无关非必要的实例 `hi_witness`。检查脚本：无 `Admitted` 与公理、`P3Core` 只依赖 `INVCore`、全部结论闭合、文档引用存在 |
| `docs/p3-v1.md` | P3-I 阶段报告（P301–P310）：v2 表达能力审计、无状态与依赖历史的区分、最小接口、观察域、保守嵌入、严格性、待证义务 |
| `theories/P3Refine.v` | P3-F01、P311–P317、P319：观察包含 `ObsLe`；前缀观察 `PRun`、`PObs`、`PObsLe` 与可延伸性 `Extendable`；运行系统 `RunInit`、`RunStep` 与保持事件的模拟 `VisSim`（`INVEvent.ObsFwdSim` 的实例）；带内部步骤的模拟 `ISim`；确定性 `Det` 与 `TrLe`；反例 `fwdsim_not_obsLe`、`obsLe_not_pobsLe`、`obsLe_not_vissim`、`internal_diverge` |
| `theories/P3RefineH.v` | P318、P320：嵌入读取器的 `ObsLe` 是逐点相等；`ObsLeBy TLe` 预序与契约；`contract_not_obsLe`；嵌入上模拟、前缀与完整包含一致；统一入口 `p3_iia_baseline` |
| `docs/p3-v2.md` | P3-II-A 阶段报告（P3-F01、P311–P320）：行为精化、普通前向模拟不足、保持事件的模拟、前缀与完整观察、内部停顿、包含与模拟的关系、嵌入上的保持范围、假设审计 |
| `theories/P3Inc.v` | P322–P328、P330：增量语义（`ist`、`icfg`、`iev`、`IStep`、`IInit`）；视图 `view`；增量运行与观察 `IRun`、`IObs`、`IPRun`、`IPObs`；字节核算 `ISuffix`、`Accounted`、`accounted_inv`；增量契约 `IStable`；`inc_complete`、`inc_sound`、`inc_iff`、`seg_indep`；反例 `onebyte`、`seg_dep`；`istable_necessary`；`wait_only`、`irun_terminal`、`ended_incomplete`；汇总 `p3_iib_baseline` |
| `implementations/nginx/bridge/P3LifeBridge.v` | P329：P3 增量语义与 `ImplLifecycle.lstep` 的对应 `inc_to_life`、`life_to_inc`、`life_ended_iff`，`L_eof` 的差别 `life_eof_early`，汇总 `p3_life_baseline`；由 `scripts/check-p3.sh` 检查 |
| `implementations/nginx/bridge/P3PCNgx.v` | P3-128：nginx 事件分类 `nio`，`ngx_impl_p3`、`ngx_impl_p3_iff`（`PCEvidNginx.ngx_impl_profile` 的 P3 读法）、`ngx_contract_p3`、`ngx_impl_vobs`、`ngx_impl_safe`；由 `scripts/check-p3.sh` 检查 |
| `implementations/nginx/bridge/P3NgxChain.v` | P3-IV-B：`IStep` 具名实例 `ngx_conn_p3`、两条路径 `ngx_conn_p3_b`、`ngx_conn_p3_iff`，非空顺序见证 `ngx_conn_p3_witness`，链级实例 `ngx_any_backend_p3`、`conn_backend_p3`、`conn_backend_conforms`、`conn_hap_p3`，`n16_close`；由 `scripts/check-p3.sh` 检查 |
| `implementations/nginx/bridge/P3NgxRfc.v` | P3-IV-B-FINAL（P3-142–P3-144）：RFC 参考后端的自反证据 `bref_evidence`，具名链级符合性 `ngx_rfc_conforms`、`ngx_rfc_p3`，联合执行 `pexec`、`prun_ex`、`joint_witness`、`joint_witness_chain`；由 `scripts/check-p3.sh` 检查 |
| `docs/p3-v3.md` | P3-II-B 阶段报告（P321–P330）：已有增量语义审计、增量事件与观察、字节核算、完整与增量观察的包含方向、分段一致性的条件与反例、等待与终止、与 `lstep` 的对应、保守扩展汇总 |
| `theories/P3Stable.v` | P3-F02、P333–P336（与 PES-F02 共用）：`OutputDet`、`NextDet`、`Total`、`FutureDet`、`GraphOf`；未来观察 `FutLe`、`PFutLe`、`FutEq`；三档稳定性 `OStable`、`SStable`、`FStable`、`PFStable`；`fstable_inc_iff`、`pfstable_inc_psound`；反例 `stuck`、`fork`、`twins`、`twoout`、`drift`、`early_read` |
| `theories/P3Contract.v` | P332、P337–P340：有状态实现契约 `SImplContract`；视图上的 `VTLe` 与 `tle_inc_lift`；`sle_tle`（`StructOrder.SLe` 与 `ObsLeBy TLe`）；嵌入上的保守性 `fstable_embedded`、`contract_scontract`、`ext_contract_scontract`；汇总 `p3_iic_baseline` |
| `docs/p3-v4.md` | P3-II-C 阶段报告（P3-F02、P331–P340）：P3 与 PES 契约审计、四种确定性、三档稳定性、增量观察保持、有状态实现契约与增量精化、`SLe` 对应、嵌入保守性 |
| `theories/P3PContract.v` | P3-F03：前缀序 `PTLe`、`PVTLe`；`SImplContract` 不足以给出增量前缀精化的反例 `spin`、`scontract_not_prefix`；加可延伸性 `scontract_prefix`；前缀契约 `SImplPContract`、`spcontract_inc`、`spcontract_not_scontract`；汇总 `p3_prefix_baseline`、`p3_iiia_baseline` |
| `theories/P3Compose.v` | P342–P349：串行组合 `seqv`、`seq`，接口条件 `Ready`；投影与重建 `seq_sobs`；共享状态反例 `shared_breaks`；隐藏 `hide`、`hide_loses`；精化组合 `seq_mono`、`seq_mono_by`（`Resp`）、`stepsim_seq`、`fseq_mono`；反例 `resp_needed`、`fwdsim_product`；同余、结合律与单位；汇总 `p3_compose_baseline` |
| `docs/p3-v5.md` | P3-III-A 阶段报告（P3-F03、P341–P350）：前缀精化的三种可能、已有组合机制审计、串行组合与状态封装、精化组合性、等价同余、结合律与单位 |
| `docs/p3-v6.md` | P3-III-B（P351–P360）：实现契约与系统 Profile：契约与证据等级审计，适用范围，三种满足关系，组件实现契约，系统分解合同与接口合同，系统精化定理，前缀与完整观察，实例与独立性，系统 Profile 契约汇总 |
| `docs/p3-v7.md` | P3-F06 与 P3-III-C1（P361–P370）：状态投影与状态所有权，已有编解码器与翻译器的审计，编码器、解码器、HPACK 解码器的 P3 对象，同步与消息保持，完整缓冲翻译器的语义对应，`system_refines` 的实例与不适用情形，合同清单与证据边界 |
| `docs/p3-v8.md` | P3-III-C1-B（P371–P380）：联合状态不变量与组件组合：审计，`JointInv` 接口，联合不变量下的轨迹精化与系统精化，特例，编解码器同步实例，前提的必要性，适用范围 |
| `docs/p3-v9.md` | P3-III-D1（A01–A10）：异步带缓冲组合中的联合不变量：同步假设的审计，带缓冲组合 `aseq`，`AJointInv` 接口与同步特例，联合不变量下的轨迹精化与系统精化，编解码器经缓冲区组合，前提的必要性，适用范围 |
| `docs/p3-v10.md` | P3-III-C2-A（P381–P390）：流式翻译与增量验证组件：ES 流式对象审计，翻译器的事件与新增输出，累计输出不变量，可靠性与存在性，部分与完整观察，增量验证器与最终验证器，流水线上的联合不变量，HTTP 实例与反例，适用域 |
| `docs/p3-v11.md` | P3-III-C2-B（P391–P400）：响应方向组件：ES 响应对象审计（含 `kp`），以请求上下文为参数的读取器，写出方，字节核算与生命周期，写出方与读取器的联合不变量，`RdOnline` 与 `c_ef` 的推导，RFC 实例，适用域与待证义务 |
| `docs/p3-v12.md` | P3-F07 编号规则（P3-101 起，P400 = P3-100）与 P3-III-D2（P3-101–P3-110）：同步与异步分解的差异，异步分解 `ADecomp`，隐藏与可见观察，异步系统精化，轨迹与 `KBy` 在带缓冲组合下的保持，同步特例与非空实例，适用域与待证义务 |
| `docs/p3-v13.md` | P3-F08 与 P3-III-D3（P3-111–P3-120）：`VObs` 的顺序信息损失，事件观察接口审计，顺序观察 `OObs` 与观察层次，反向恢复条件，保序条件与顺序合同，异步系统精化到顺序观察的迁移，前缀封闭安全性质，适用域与待证义务 |
| `docs/p3-v14.md` | P3-IV-A（P3-121–P3-130）：PC 实现证据接入 Profile 3.0：PC 证据接口审计，适配 `lsp`，可达对应，环境域上的顺序包含，`ConformsOn` 与顺序包含的等价，`Evidence` 入口，有限前缀范围，合成与 nginx 实例，证据等级与待证义务 |
| `docs/p3-v15.md` | P3-IV-B（P3-F09、P3-131–P3-140）：PC 基线更新，nginx 组件层具名实例与见证，链级事件分类与投影，系统级顺序包含，PES 链级入口，证据等级、适用范围与 N16–N18 的安排 |
| `docs/p3-v16.md` | P3-IV-B-FINAL（P3-F10、P3-141–P3-145）：两种非空见证的区分，`conn_backend_conforms` 与 `pes140_impl` 的接口表，RFC 参考后端实例，`IStep` 与参考后端的联合执行见证，证据等级与适用范围 |
| `theories/P3PreFreeze.v` | P3-155：统一入口 `P3Stages`（全部阶段基线）、`P3Matrix`（关系矩阵的十二项）、`P3PreFreeze`，定理 `p3_stages`、`p3_matrix`、`p3_prefreeze`；由 `scripts/check-p3.sh` 检查 |
| `theories/P3Final.v` | P3-158：冻结入口 `P3Compat`（v1/v2 兼容性）、`P3Final`，定理 `p3_compat`、`p3_final`；由 `scripts/check-p3.sh` 检查 |
| `docs/p3-final.md` | P3-FINAL（P3-F11、P3-156–P3-160）：Profile 3.0 正式冻结；冻结清单的三个问题与修正，依赖分类与外部依赖的版本管理，冻结清单与变更规则，统一入口与公理审计，开放义务的最终归属，冻结记录 |
| `docs/p3-v17.md`、`docs/profile-v3-coverage.md` | P3-IV-C（P3-146–P3-155）：冻结前审计，核心定义与稳定接口，嵌入与严格性按观察域的汇总，关系蕴含矩阵（PROVED / CONDITIONAL / DISPROVED / OPEN / NOT_COMPARABLE），组合条件，组件范围，PC→P3 实例与证据等级，P3-O1–P3-O45 最终状态，MT 接口说明，入口文档复核；覆盖表 |
| `theories/P3Audit.v` | P3-F04 辅助引理：`sobsLeBy_eq_iff`、`resp_eq`、`seq_mono_by_eq`、`sobsle_not_stepsim`，汇总 `p3_audit_baseline` |
| `theories/P3System.v` | P3-III-B（P351–P360）：适用范围 `Scoped`，三种关系，参数化组件契约 `Refines`，系统分解合同 `SDecomp`、接口合同 `IContract`，系统精化 `system_refines`，终态版本与前缀关系，非空实例 `sys_inst` 与独立性，汇总 `p3_system_baseline` |
| `theories/P3Own.v` | P3-F06：状态独立 `Indep`、联合单射 `JointInj`、严格所有权 `StrictOwn` 与行为分解的关系，有限模型，汇总 `p3_own_baseline` |
| `theories/P3Codec.v` | P3-III-C1（P361–P370）：`EncP`、`DecP`、`SyncOn`、编解码组合的轨迹等价 `codec_eq`，HPACK 解码器 `hpack_sp`，完整缓冲翻译器 `TransP` 与语义对应 `trans_sem`，`trans_system`，`codec_not_product`，汇总 `p3_codec_baseline` |
| `theories/P3Joint.v` | P3-III-C1-B（P371–P380）：联合不变量 `JointInv`、参考对应 `JConf`，`jinv_indinv`（INV 归纳不变量），`joint_system_refines`，`system_refines_joint`，编解码器参考 `AbsEnc`/`AbsDec` 与 `codec_joint`，`jinit_needed`、`jpres_needed`，汇总 `p3_joint_baseline` |
| `theories/P3Async.v` | P3-III-D1（A01–A10）：异步带缓冲组合 `aseq`、`seq_aseq`，异步联合不变量 `AJointInv`、参考对应 `AConf`，`ajinv_indinv`、`ajinv_sync`，`aseq_stepsim`、`async_joint_refines`，带缓冲恒等 `AId`、`Replay`、`async_codec`，`async_desync`、`sync_not_async`、`ajinit_needed`，汇总 `p3_async_baseline` |
| `theories/P3Stream.v` | P3-III-C2-A（P381–P390）：事件 `tin` 与裁决 `vd`，参考部分翻译器 `TrRef`，`TSound`/`TProg`/`TFullSound`/`TFullProg`，`stream_mono`、`stream_prefix_legal`，参考验证器 `VRef`、`iv_sound`、`fin_of_validator`，流水线 `Pipe`、`pipe_jinv`、`pipe_safe`，`HDetTr` 与 `h2_stream`，反例 `mono_needs_prog`、`prog_not_inherited`、`ivfin_needs_existence`、`confkeep_not_finc`，汇总 `p3_stream_baseline` |
| `theories/P3Resp.v` | P3-III-C2-B（P391–P400）：输入 `rin`、输出 `rout`、状态 `rst`，读取器 `RdP`、写出方 `WrP`、系统参考 `QR`，核算 `rd_account`，生命周期 `stop_silent`、`eof_persist`，联合不变量 `resp_ajinv` 与 `resp_system`，参考读取器 `RdRef`、`online_of_ref`、`online_of_components`，提前响应 `ERef`、`ef_of_component`，反例 `ref_needs_real`、`stable_not_necessary`、`ef_needs_real`，RFC 实例 `rfc_system`、`rfc_reads`，汇总 `p3_resp_baseline` |
| `theories/P3ADec.v` | P3-III-D2（P3-101–P3-110）：隐藏 `HStep`/`hide`、可见观察 `VObs`，异步分解 `ADecomp`、`adec_stepsim`、`adec_inv`、`adec_obsfwdsim`，系统精化 `async_system_refines`、`async_system_trace`、`async_system_kinds`，调度 `ASched` 与 `aseq_trace_mono`、`aseq_by`，同步特例 `sdec_adec`，反例 `sync_not_aseq`、`ainit_needed`、`aseq_resp_needed`，实例 `cut_inst`，汇总 `p3_adec_baseline` |
| `theories/P3Ord.v` | P3-F08、P3-III-D3（P3-111–P3-120）：`ev1`/`oev`、顺序观察 `OObs`/`OObsLe`、投影 `oobsle_vobsle`、`OClosed`，INV 桥 `obsfwd_oobs`，顺序合同 `OHStep`/`ohide`、`OrdDec`，系统定理 `async_system_oobs`、`async_system_otrace`，安全迁移 `SafeO`、`safeo_transfer`，FIFO 实例 `FF`、`cut_fifo`，反例 `vobs_loses_order`、`hide_not_ordered`、`oobs_not_sobs`，汇总 `p3_ord_baseline` |
| `theories/P3PC.v` | P3-IV-A（P3-121–P3-130）：适配 `evio`/`lsp`，可达对应 `lsp_reach`，`oobs_fintrace`，环境域 `OObsOn`/`OObsLeOn`，`conforms_oobs`、`conforms_iff_oobs`、`oobson_prefix`，入口 `evidence_oobs`、`evidence_safe`，合成实例 `q_evidence`、`q_inst`，汇总 `p3_pc_baseline` |
| `theories/P3Chain.v` | P3-IV-B（P3-135–P3-139）：联合事件分类 `jio`、`jclass`，`fwd_not_commit`、`commit_only_read2`，前端投影 `front_conforms`，投影保持 `oobsleon_proj`、`sys_front`，系统级 `evid_sys_oobs`、`agree_iff`，PES 入口 `chain_entry`，见证 `jprof_witness`，汇总 `p3_chain_baseline` |
| `docs/p3-composition-audit.md` | P3-F04：精化关系组合性矩阵、三个组合定理的准确前提、组合证明义务、四个反例的范围、能支持与不能支持的系统级声明 |
| `docs/p3-f001-review.md` | P3-R01–R07：F001 专项审查的 P3 部分：v1、v2、P3 对象比较，覆盖层次，稳定性与契约前提，责任边界，证据地位，F001-G1–G4 评价，入口文档声明审计 |
| `docs/f001-joint-review.md` | P3-F05：F001 联合审查归档：两份独立报告（P3、PES）的分层汇总、结论差异的解释、已证与未证的区分、实现证据缺口、冻结版本影响、后续义务归属 |
| `theories/INVPool.v` | INV09、INV11：`PStep`、`QStep` 接入框架（`preach_iff`、`qreach_iff`、`pinv_ind`、`pool_log_event`、`res_log_event`、`res_fwdsim`）；经模拟迁移的资源池不变量 `res_ids_inv`、`res_life_inv`、`res_prov_inv`（桥接 `prov_bridge`）、`res_amo_inv` |
| `theories/INVCompose.v` | INV12–INV18：类别 `kind`、带类别的性质族 `AllK`；蕴含、相对蕴含、依赖 `DependsOn`；同步归纳 `simultaneous_inv`；模拟复合 `fwdsim_compose`、`fwdsim_star_compose`；多投影 `joint_transfer`、`joint_bridge`；观察相容 `Compatible`、`compatible_via`、`common_transfer`；反例 `reach_implies_strict`、`post_cycle_unsound`、`proj_incompatible`；只依赖 Stdlib 与 `INVCore` |
| `theories/INVInterval.v` | INV41–INV48：位置与区间 `IvAt`、`Tiling`、`segs`，唯一、覆盖、顺序 `tiling_owned` 与反例，到 `SDGeneric` 的适配 `tiling_si` 与三种包含关系的区分 `member_owns`、`foot_not_owns`、`owns_not_member`；因果组合 `causal_comp`；任意链与多层终态的至多一次 `amo_chain`、`amo_chain_terminal`；观察模拟复合 `obsfwdsim_compose` |
| `theories/INVOblig.v` | INV52–INV57：义务状态 `lst`、`ladv`、`lclass`、`ostat`；`oblig_partition`、`term_not_done`、`ostat_ext`、`ostat_revived`；链上传播 `chain_term`、`chain_term_many`；有限前缀 `final_amo_safety`、`settled_not_safety`、`next_decides`；只依赖 `INVCore`、`INVEvent`、`INVChain` |
| `theories/INVLife.v` | INV58–INV59：`ESClose`/`ESAbort` 的完成状态 `rst_life`、`close_life`、`abort_life`；字节层生命周期 `bytes_life_star`、`bytes_term_unique` |
| `theories/INVJoint.v` | INV61：两阶段义务的六状态 `jst`、顺序 `jadv`、分类 `jclass`、`jpartition`；只依赖 `INVCore` 与 `INVOblig` |
| `theories/JDDomain.v` | JD11、JD14、JD15：研究域 D1 的执行 `exec`、`Legal`，目标 `QCross`、`QEnd` 与判定 `qcrossb_spec`、`qendb_spec`，`cross_end`、`end_split`、`cross_not_end`、`declared_hidden`；见 `docs/jd-ii-a-v1.md` |
| `theories/JDCarrier.v` | JD14、JD17、JD18：SD 1.0 载体 `sd_hop` 与 `cross_sd`、`end_hop`、`sd_verdict_not_end`；带缓冲后端的运行 `run_exec`，`trace_insufficient`、`trace_run`、`reader_trace_sufficient`、`faithful_free` |
| `theories/JDProfile.v` | JD12、JD13、JD16–JD18：Profile v3 连接观察到 D1 的映射 `conn_exec`、`conn_legal`，`reader_insufficient`、`split_insufficient`、`split_sufficient`、`split_decider`、`view_insufficient`、`ordered_insufficient` |
| `theories/JDLift.v` | JD21–JD28：系统级层次 `BehEq`、`PropEq`、`Catches`、`Grounded`，`propeq_iff`、`levels_strict`、`weakest`、`pointwise_not_needed`、`two_sided`、`covered_dec`、`finite_not_decidable`、`can_search`；见 `docs/jd-ii-b-v1.md` |
| `theories/JDSystem.v` | JD19：系统级提升 `can_lift`、`over_spurious`、`over_right_iff`、`can_listed`、`can_lpo` |
| `theories/JCOrder.v` | JDC01、JDC04–JDC06、JDC08：候选 `Cand`、`Right`；信息序 `InfoEq`、`InfoLt`、`InfoInc`，性质序 `PropLe`，`info_prop`、`prop_all_info`、`prop_not_info`、`domain_flips`；答案编码 `answer_least`，两侧观察 `Local`、`local_rect`；见 `docs/jd-c-v1.md` |
| `theories/JCLocal.v` | JDC07、JDC08、JDC10：T₁ 的观察 `t1_obs` 与 `t1_exact`；D1 上两侧观察的下界 `writer_bound`、`reader_bound`、`t1_least`、`no_finite_side`；`length_matters`、`cross_needs_less`、`answers_not_local` |
| `theories/JCBound.v` | JDC10：T₂ 的上下界 `Fits` 与三值判定 `Says`、`judge`，`t2_sound`、`t2_best`、`open_forced`、`upper_never_yes`；两侧抽象按键组合 `join_exact`、`join_spurious`；JD-F15：系统类上的最强性 `best_in`、`best_nonempty`、`empty_lo_gap`、`class_matters`，非空系统的判定 `judge_ne` |
| `theories/JCCompare.v` | JDC02、JDC09：T₀ 与 T₁ 在同一接口上的比较 `info_inc`、`targets_strict`、`info_lt`、`targets_eq`，T₀ 的判定 `t0_cross`、`t0_not_end` |
| `theories/JCComp.v` | JDC13–JDC18：合成组件语言 `rdesc`、`rspec`、`sys`，T₁ 观察的推导 `t1_derived`，组合充分性 `comp_writer_bound`、`comp_reader_bound`、`keyed_comp`、`comp_gap`，单侧事实 `answer_not_rect`，T₂ 与观察 `insufficient_unsound`、`merged_open` |
| `theories/JCReady.v` | JDC23、JDC27、JDC28：T₁ 组件描述的忠实性 `MarksFaithful`、`faithful_enough`、`faithful_needed`；证据给出可能系统族时的上下界 `lo_of`、`hi_of`、`epist_sound`、`union_lo_unsound`、`epist_gap`，JDC-F05 的 `gap_ne_yes`、`family_finer` |
| `theories/JCNgx.v` | CO-08：流式读者作为 T₁ 的读方 `desc_of`、`desc_valid`、`desc_cuts`；nginx 请求解析的后缀性质 `ngx_req_sfx`，切分一致 `ngx_cuts`，判定忠实 `ngx_t1`，`ngx_close_same`；长度字段与组合键 `ngx_needs_field` |
| `theories/JCIndep.v` | JD-C-IV：读方描述的表达边界 `rdesc_not_universal`；`Simulates`、`sim_faithful`、`faithful_not_sim`；描述 nginx 的下界 `faithful_reads_field`；写方 `ngx_writer` 与系统结论 `fwd_safe`；候选无关的事实接口 `ReaderFact`、`WriterFact`、`t1_adapt` |
| `theories/JCLen.v` | CO-10：按 RFC 9112 写成、不导入任何实现模型的长度字段读方 `len_read`、`len_body`、`len_valid`；正常请求类 `Normal`；`len_normal`，流上的切分 `stream_run`、`len_run`；见 `docs/jd-c-co10-v1.md` |
| `theories/JCLenNgx.v` | CO-10：nginx 解析模型接受每条正常请求 `ngx_normal`（经由 `ngx_from`、`ngx_rl_eol`）；与 `len_read` 的记录一致 `len_agrees`、判定一致 `len_t1`；`normal_safe`、`split_end`、`len_spec`；类外的不一致 `len_not_faithful`、`len_no_chunked` |
| `theories/JCLf.v` | CO-11：单独 LF 的三种 RFC 读法 `lfmode`，参数化读方 `lf_read`、`lf_valid`、`lf_normal`；每行任意行尾的正常请求 `LNormal`，与 nginx 模型一致 `ngx_lnormal`、`lf_agrees`、`lf_t1`；见证 `lf_modes`、`lf_not_faithful`、`lf_pair`；见 `docs/jd-c-co11-v1.md` |
| `theories/JCContract.v` | JD-C-V：起止观察的不可表示 `marks_not_universal`；候选逐维度比较 `verdict_of`、`Completes`，`verdict_stable`、`insufficient_open`、`insufficient_not_defect`；JDC-FINAL：`insufficient_one_sided`、`one_sided_example`、`equal_iff`、`revision_unprotected`；见 `docs/jd-c-v-v1.md`、`docs/jdc-contract-v1.md`、`docs/jdc-final-v1.md` |
| `theories/JCAdmit.v` | TD-F08：联合观察的分解 `joint_split`、`rest_ext`、`flags_ext`；见 `docs/jdc-closure-v1.md` |
| `theories/TDAudit.v` | TD04、TD05：核对候选形状中哪些由目标决定；对方不能区分的商 `writer_ctx`、`reader_ctx`、`comp_ctx`；可靠合同 `Sound` 的限制 `no_finite_contracts`、`no_exact_contract` |
| `theories/TDContext.v` | TD12–TD17、TD-F01：上下文等价 `Eqv`，单调性 `eqv_mono`，商 `quot_least`、`finite_rep`、`ctx_dec_wlem`；合成语言 `dsl_not_coarsest`、`dsl_dec`；受限读方类 `WithLen`、`Stream` 与 `stream_merges`、`probes_bytes`、`keyed_ctx`；`cuts_not_bytes` |
| `theories/TDJoint.v` | TD18、TD19：联合观察 `joint` 与 `joint_spec`、`joint_ext`；与 T₁、答案的比较 `joint_below_t1`、`joint_above`、`joint_not_local`；续算 `answers_not_ext`、`t1_not_ext`、`ext_lower` |
| `theories/TDLayer.v` | TD21–TD26、TD28：由两侧描述推出联合观察 `Derives`（TD-F10：`Computes`、`dsl_computes`）及其下界 `derives_answers`、`derives_bounds`；键不必完整 `key_not_needed`；不跳过字节的读方 `Tight` 与第一处分歧 `walk_end`、`walk_safe`、`agree_end`；只看首部的读方 `HeadRead`、`head_forgets`、`head_not_cross`；联合观察中的多余部分 `joint_not_least`、`red_updates`、`padding_passes` |
| `theories/TDContract.v` | TD27、TD29：以报文集合为参数的合同 `Writes`、`Reads`；`contract_sound`、`contract_all`、`contract_exact`；覆盖 `covered_iff`、`stream_covered` 与损失 `early_stop_lost`、`order_lost`；`contract_joint`；合成语言中的实例 |
| `theories/TDAlpha.v` | TD34–TD37：TD-α，以 RFC 语法为参数的报文语言合同。`RfcMsg`、`GenMsg`、`rfc_code`、`rfc_reads`；第一处分歧 `diverge` 与归责 `blame_reader`、`blame_writer`；判定 `verdict_sound`、`open_safe`；TD-F11 `count_open` |
| `theories/TDAlphaDef.v` | TD41–TD49：TD-α 的系统级定义。带状态的读方 `hdesc`、`fix_input`、系统 `Sys`；合同 `WritesAll`、`HReads`、`ReadsAll`、`InScope` 与提升 `lift`、`lift_can`、`hreads_not_needed`；证据 `evid`、判定 `decide`，`decide_sound`、`decide_stable`、`decide_final`、`refuted_safe_w`；执行结局 `explain`、`guaranteed_no_part`、`refuse_all`、`diverge_not_cross`；语言 `guar_rect`、`lang_tradeoff`、`cross_lang_unsafe`、`gen_strict`、`rfc_empty_line` |
| `theories/LRCorr.v` | LR05、LR06、LR08、LR09：与已有理论的对应。充分性与完备性 `suff_forward`、`suff_backward`；右同余 `nerode_coarsest`；编码与服务 `serves_iff_code`、`stream_iff_prefix`、`rfc_served`；确定答案 `strong_iff`；Profile 的 Galois 连接 `v1_moore`、`v3_galois` |
| `theories/LRServe.v` | LR-F01、LR-F03、LR-F04、LR11–LR19：完备壳与划分域 `shell_not_part`、`agree_iff`；服务分层 `full_iff`、`full_iff_code`、`stream_full_iff_prefix`；解码延迟及分离 `WDelay`、`BDelay`、`persist_prefix`；与在线解码器的对应 `stream_online`；带状态与多语言的合同 `hfull_reads`、`hfull_reached`、`hfull_not_reached`、`conj_not_mixed` |
| `theories/LRBaseline.v` | LR23–LR26：固定基准一致 `Base` 与任意两方一致 `Pair` 的条件与反例 `two_base`、`base_pair`、`two_split`、`two_top`、`silent`；`base_pair_euclid`、`euclid_exact`；`req_unique` 等价于 `lenient` 在 `same1` 下读数唯一 `req_top`，合规子域上的 `req_top_rfc`；报文头终点与分帧投影一致 `req_framing`，投影的适用域 `framing_faithful`；verilith-http 报文头文法的转写 `vh_head` 与两个方向的见证 `lf_not_vh`、`vh_not_rfc` |
| `theories/LRAbs.v` | LR31–LR40：抽象解释的应用。可续算的最粗观察 `obs`、`obs_exact`、`obs_coarsest`、`normv_step`，`obsc_exact`，`no_coarsest_both`；局部完备 `local_iff`、`local_propeq`、`grounded_not_local`、`obs_no_alarm`、`control_no_alarm`、`answers_alarm`；有界搜索 `bounded_decides`、`fits_decides`、`sd_adequate`、`sd_decides_all`；合同的极大性 `writes_maximal`、`rfc_maximal`；`parted_tuple`；见 `docs/lr-v4.md` |
| `theories/LRHet.v` | LR41–LR48：异构理论族。不交并 `union_universal`、`union_sound`、`covered_decides`、`parts_complete`；标签 `oracle_family`、`encodes_iff`、`pattern_not_single`；公共抽象 `keeps_split`、`stages_coarsest`、`lost_forever`、`common_nerode`、`no_common`；联合评价 `each_joint_iff`、`tuple_exact`、`red_images`、`http_correlation`、`glue_iff`、`realizable_iff`；归约 `joint_search` |
| `theories/LRComp.v` | LR51–LR59：互补性与语义整合。状态 `status_spec`；增益 `gain_iff`、`gain_or_top`、`sides_complete`、`contract_probe`；冗余 `redundant_iff`、`remove_ask`、`prune`、`http_redundancy`；解释 `levels`、`pairwise_not_all`、`http_interface`；抽象 `switch_iff`、`nerode_stages`、`partial_coarsest`；D1 的比较 `d1_no_gain`、`d1_gain`、`d1_one_number`、`three_abilities`、`no_coarsest_four`、`coarsest_enabled`；TD-α 到执行 `guar_exec`；见 `docs/lr-v6.md` |
| `theories/LRExpl.v` | LR61–LR69：保持解释能力的抽象。`some_abduction`、`every_abduction`；`same_explanations`、`some_exact`、`every_exact`、`fake_strong`；`levels_free`；事实依据 `why_iff`；词汇 `forget_exact`、`forget_late`、`insep_iff`；`drop_iff`、`drop_safe`、`compress`、`core_with_local`；D1 上的 `http_joint_explains`、`http_late_fact`；见 `docs/lr-v7.md` |
| `theories/LRSigma.v` | LR-IV-A 的应用：TD-Σ v0.1 的成员。已有见证在成员内的实例 `brw_pair`、`time_pair`、`h2_pair`、`dev_pair`；必要的参数 `forgets_loses`；`mpair_is_mdev`、`sd_outside`、`constant_members`；只读 `TSCand`；见 `docs/lr-v8.md` |
| `theories/SCPair.v`、`theories/SCHS.v`、`theories/SCL2.v` | SC-I：`SD_pair` 与 SD 1.0、HS 冻结协议域、四项 TD-L2 主张的对应；见 `docs/sc-i-v1.md` |
| `theories/SCCount.v`、`theories/SCSub.v` | SC-II：计数界与 `NoExcess`，可构造子域与关闭感知观察；见 `docs/sc-ii-v1.md` |
| `theories/SCChar.v` | SC21–SC24：SD 1.0 在 π 上的终点刻画 `sd10_aligned`、来源族 `SrcBy`、`three_dims`、`Exact`；见 `docs/sc-iii-v1.md` |
| `theories/SCDev.v` | SC25、SC26：合规 MDEV 逆向不成立 `mdev_reverse_fails`、补充条件 `sd10_content`、等价刻画 `mdev_pair_iff` |
| `theories/SCRead.v` | SC27、SC28：任意消息读方上的关闭感知观察与计数界，HO-2、HO-4，MH2、MBRW、MTIME、MSD 的实例 |
| `theories/SCInt.v` | SC29：`RequestIntegrity`、`CommitSemIntegrity` 在 PAIR 执行上的分解 `ri_pair_iff` |
| `theories/SCCore.v` | SC22、SC29、SC30：`RequestIntegrity` 推出单射来源与计数界 `ri_srcby`，任意读方上的分解 `rim_iff`，MH2 实例 `sdh2_ri` |
| `theories/TDAlphaMulti.v` | TD51–TD59：固定语言族 `L_alpha` 上的 TD-α。统一保证 `GuarF`、`guarF_sound`；证据转换 `conv_states`；联合判定 `decideF`、`decideF_one`、`decideF_stable`；矩形 `guarF_rect`、`guarF_mono`、`guarF_redundant`、`alpha_irredundant`、`alpha_not_rect`、`finite_langs_incomplete`；命题 C `guarF_dec_wlem`；分层 `sys_inhabited`、`refuser_degenerate`；接口 `tri`、`iface_consistent`、`same_record`、`parted_record` |
| `theories/TDAlphaEntry.v` | TD-F30–F35、TD71–TD73：TD-α v1.0 的判定入口（读方合同 `ReadsAllR`）。证据良构 `WellFormed`、`wf_no_conflict`、`derive_only_unknown`、`decideAlpha_iff_wf`、`migrate`；证据 `AlphaEvidence`，推导 `d_gen_r`、`d_rfc_w`，判定 `decideAlpha`、报告 `reportAlpha`；`decideAlpha_guar`、`decideAlpha_iff`、`decideAlpha_stable`、`decideAlpha_final`、`derived_needed`、`one_refuted`；TD-F40 的评价资格入口 `submitAlpha`、`consistent_iff`、`submit_eligible`、`submit_ineligible`、`conflict_writers`、`conflict_readers` |
| `theories/TDAlphaReach.v` | TD61–TD67：可达历史 `Visits`、合同 `HReadsR`、`ReachOn`；`reach_exact`、`reach_on_exact`、`reach_strict`、`reach_env_reuse`、`reach_writer`、`reach_exec`；结局恢复 `finished_record`、`stop_position`；归责 `blame_reader_reach`、`blame_writer_reach`；`t1_same`；`NoRefusalOrDivergence`、`CompleteRead`、`through_not_complete`；TD71–TD72：v1.0 的合同 `ReadsAllR`、保证 `GuarR`，`guarR_sound`、`readsAll_R`、`readsR_mono`、`alpha_irredundant_R`、`alpha_incomplete_R`、`guarR_dec_wlem` |
| `theories/TDBeta.v` | TD38、TD39：TD-β，两种切分的关系表 `table`，`table_cross`、`table_end`、`tab_order`；来源问题 `origin`、`joint_no_origin`；复用边界 `no_compose`、`aligned_safe`、`hub`、`compat_not_trans` |
| `theories/INVJLife.v` | INV61–INV69：字节层联合模型上的联合不变量 `JInv`、`jinv`，逐类事件 `jsubmit`、`jdispatch`、`jdispatch_stopped`、`jgen`、`jread`、`jclose`、`jwipe`、`jstop`，`jno_revival`、`jprefix`；见 `docs/inv-v7.md` |
| `theories/INVMux.v` | INV71–INV79、ES186、ES188：多流联合不变量 `MInv`、`minv`，身份 `key_unique`、`owner_unique`、`start_fresh`，单流投影 `run_local`，归属 `delivery_owner`、`final_iff`、`final_count`，代际 `fx_current`、`old_terminal`，`start_commute`；见 `docs/inv-v8.md` |
| `theories/INVMuxTerm.v` | INV81–INV89、ES197：联合不变量 `TInv`、`tinv`、`tinv_run`，归属 `rst_owned`、`goaway_owned`，`gaway_mono`；处理证据 `evid`、合同 `Honest`、`evid_unproc_sound`、`evid_possible_open`、`done_stays`；见 `docs/inv-v9.md` |
| `theories/INVFlow.v` | INV91、INV99：流量控制联合不变量 `FInv`、`SlotOK`，逐事件保持 `finv_send`、`finv_recv`、`finv_set`、`finv_uarr`、`finv_ft`，`finv`、`finv_run`；见 `docs/inv-v10.md` |
| `theories/INVFrame.v` | INV101、INV109：帧层联合不变量 `XInv`、`SlotX`、`StrOK`，逐事件保持 `xinv_lift`、`xinv_send`、`xinv_recv`，`xinv_step`、`xinv_run`、`xinv_reach`；见 `docs/inv-v11.md` |
| `theories/INVMsg.v` | INV111、INV114、INV117、INV119：消息语义联合不变量 `MsgInv`、`Phase`，`rout_mstep`、`msginv_run`、`xrecv_keeps_head`、`malformed_no_delivery`；见 `docs/inv-v12.md` |
| `theories/INVBi.v` | INV121–INV124：双向联合不变量 `BInv`、`QRec`、`QConnOK`、`QStrOK`、`QSlot`，`binv_step`、`binv_run`、`binv_reach`；见 `docs/inv-v13.md` |
| `theories/INVX.v` | INV137：单连接上的派发顺序 `SentOrd`、`sentord_init`、`sentord_step`、`sent_order`；见 `docs/inv-v14.md` |
| `theories/INVChain.v` | INV31–INV38：来源关系 `HasSrc`、`Complete`、`Causal` 与反例；两段对应复合 `Comp`、`owned_comp`、`amo_comp`、`order_comp`、反例 `amo_comp_fails`；有限链 `CReach`、`owned_chain`；终止唯一 `TermUnique`、`term_snoc`；观察投影 `owned_map`、`partial_trace_transfer` |
| `theories/INVEvent.v` | INV22–INV27：事件对应 `Owned`、`AtMostOnce`、`PartialMatch`，义务 `Open`、`Terminated`，扩展下的稳定 `partial_snoc`、`owned_unstable`；观察模拟 `ObsFwdSim`、迹迁移 `trace_transfer`、反例 `state_sim_not_trace`；`inv_map` |
| `theories/INVRetry.v` | INV28：`RStep`、`ZStep` 接入框架（`rauth_reach`、`safe_ind`、`safe_logical_amo_inv`、`zinv_ind`、`z_safe_inv`） |
| `theories/ESObsWitness.v` | ES64、ES66、ES69–ES70：完整历史不可区分 `h_unobservable`；O2 及以下无精确策略 `no_exact_below_o3`；严格包含 `o1_o2_strict`、`o2_o3_strict`；`KD O2` 授权的执行 `i_kd_run` |
| `theories/SDSemPolicy.v` | 独立于转发函数的端到端策略 `Preserve`、精化与组合、函数图反例、读方桥接、`CommitSemIntegrity` 与 `commit_integrity`；见 `docs/smuggling-sem-v17.md` |
| `theories/SDSemJoint.v` | H2/H3 → H1 → H1 最终提交的策略完整性定理及两个非空实例 |
| `theories/SDAudit.v` | 定义充分性审计：解码唯一性、最低保留字段 `Kreq`、原始与归一相等、`HopSpec` 授权改写接口、独立性反例、请求完整性与走私（边界违反）的包含关系；见 `docs/smuggling-audit-v18.md` |
| `theories/HISem.v` | R3 消息语义完整性的候选规约：固定的策略与授权、视图对应、决定的保持（严格与有效两版）、检查的门控，与 `RequestIntegrity`、`Preserve` 的关系；见 [`docs/sd-ii-b-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-b-v1.md) |
| `theories/HIResp.v` | R7 响应归属完整性的候选规约（HTTP/1.1 连接）与等价刻画；见 [`docs/sd-ii-b-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-b-v1.md) |
| `theories/HIHttp.v` | R3 作用于 HTTP 请求：固定的规范化策略 `hnf`，两跳上 RFC 解析器读出的请求满足 R3，删除逐跳字段与改写 Host 的授权，改写后重新检查；见 [`docs/sd-ii-c-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-c-v1.md) |
| `theories/HIRespHttp.v` | 响应方向：HTTP/1.1 读取模型上的响应视图前缀 `ResponseViewPrefix` 与 R7 的关系，给定按序响应构造下与请求方向配对定理的组合；见 [`docs/sd-ii-c-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-c-v1.md) |
| `theories/HIAdmit.v` | 策略的可接纳性（授权的依据：RFC 要求、RFC 允许、部署声明）与角色表，写方与读方之间的 Wire 一跳；识别目标的决定使用规范目标语义的候选要求 `R3canon`、`CanonInterp`，PH-13、PH-14 的见证；见 [`docs/sd-ii-c-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-c-v1.md) 第 9 节 |
| `theories/HITarget.v` | `hnf` 的目标语义替换接口 `tsem`，对任意目标语义成立的两跳定理，临时实现的覆盖范围；见 [`docs/sd-ii-c-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-c-v1.md) 第 1 节 |
| `theories/H1Joint.v` | HTTP/1.1 请求响应联合执行：事件的字节区间、请求与响应的来源、由事件推出的实际归属与客户端队列的归属，字节级的请求与响应 R1，R7 的组成部分及其反例，第一版联合安全性质 `H1Integrity` 及其在合规执行域上的等价定理；见 [`docs/sd-ii-d-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-d-v1.md) |
| `theories/H1Exact.v` | SDII-F17：`H1Joint.R1Exact` 与 SD 1.0（`HopSI ∧ Exclusive`）在区间上的比较：前者蕴含后者，逆向不成立；相继读取上等价于 SD 1.0 加上最后一次读取完整，复用 `SCChar.aligned_iff`；见 [`docs/sd-ii-d-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-d-v1.md) 第 3 节 |
| `theories/SSOrigin.v` | SD-II-E：从后端处理职责定义的独立来源保证（`OriginSafe`、`UniqueSafe`、`IsoSafe`），SD 1.0 三种违反读法各自不违反它们的见证，读取器条件 `ConsHonest` 下 SD 1.0 违反推出 `IsoSafe` 违反的可靠性定理，以及 `R1Exact` 过强的见证；见 [`docs/sd-ii-e-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-e-v1.md) |
| `theories/SFOrigin.v` | SD-II-F：由字节的产生与消费定义的事件来源 `srcs` 与来源保证 `OriginEv`；内容一致推不出来源一致的见证，`ConsHonest` 下的正面结论，回答后关闭被判为来源混合的正常对照；见 [`docs/sd-ii-f-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-f-v1.md) |
| `theories/Overlap.v` | 两个字节区间是否重叠的布尔判断 `ovl`，供 `SFDiscard.v` 与实现生命周期文件使用 |
| `theories/SFDiscard.v` | SD-II-F（SD256）：HS 执行上的消费、处理与放弃字节（`o_account`）、处理来源 `ProcOrigin`、HS-IV-C2 见证的两种观察比较；见 [`docs/sd-ii-f-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-f-v1.md) |
| `theories/SFAuth.v` | SD-II-F：有效授权保证 `AuthSafe`（策略对后端执行的请求的要求，由祖先上的检查满足）；`Gated` 推出它的条件，以及满足它而违反 R6 的运行；见 [`docs/sd-ii-f-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-f-v1.md) |
| `theories/SGSem.v` | SD-II-G：检查输入保持 `DecPreserve` 与基于最终处理对象的授权保证 `AuthOK`；`R3sem` 违反而 `DecPreserve` 成立、`DecPreserve` 违反而 `AuthOK` 成立的见证，固定身份守卫（`Pinned`）下的条件性结论，`R3dec_live` 与 `SFAuth.AuthSafe` 的关系；见 [`docs/sd-ii-g-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-g-v1.md) |
| `theories/SHAuth.v` | SD-II-H：哪个组件的授权使最终处理合法；独立、累积、委托授权（`AuthInd`、`AuthCum`、`AuthDel`），`backed_nontrivial` 的重新评价，`p_renews` 与逐对委托，旧决定失效即违规的条件，联合运行上 `AuthSafe` 推出累积授权；见 [`docs/sd-ii-h-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-h-v1.md) |
| `theories/SIChk.v` | SD-II-I：检查义务 `CheckDuty` 与授权结果的分离，`AuthChk2`，来源良构 `SrcWF`，R6 候选 `R6c` 及联合运行 `u0` 上的正常对照；见 [`docs/sd-ii-i-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-i-v1.md) |
| `theories/SJJoint.v` | SD-II-J：HTTP/1.1 联合候选 `SH1`（`R1o`、`R3s`、`R6c`、`R7j` 与对象绑定 `Bind`），四项成立而对象不一致的见证，联合运行上的绑定与 `u0` 上的成立性；见 [`docs/sd-ii-j-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-j-v1.md) |
| `theories/SKHist.v` | SD-II-K：历史对照用的联合运行 `u2`（流水线、只检查首个请求、普通漏检），分类器 `PosDep`，Desync 核心候选 `DCore` 与 `sh1_split`、`core_h1`；见 [`docs/sd-ii-k-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-k-v1.md) |
| `theories/SLHist.v` | SD-II-L：历史事实谓词 `StartInside`、`TwoInOne`、`OneOverTwo`、`Inversion`，一般性蕴含 `ph01_core`、`ph09_core`、`ph40_core`、`ph42_core`（PH-42 的历史前提为条件性），非空见证与联合运行对照；见 [`docs/sd-ii-l-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-l-v1.md) |
| `theories/SMCore.v` | SD-II-M：提交来源 `R1p`、按位置的归属 `R7p`、语义一致 `R3keep` 与 `r3sem_char`、命题 A 的执行 `early_legit`、`gw_misdeclared`、`u2_unauth`，命题 B 的 `r1p_violation`、`r7p_violation`，候选 `DCore02`、`DCore02t`（`R1t`）、执行域 `Dom02` 与 `dom02_any`、`dom02_h1`，历史对应回归；见 [`docs/sd-ii-m-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-m-v1.md) |
| `theories/SNTarget.v` | SD-II-N：请求目标的资源身份 `tid`（RFC 9110 §4.2.3、RFC 3986 §6），`R3keep` 违反可靠性与保证两个方向的具体消息反例，`keep_target_scheme`，首轮目标子句 `R3t`；按组成部分授权的修订候选 `R3tc`（`SourceExists`、`NonTargetKept`、`TargetIntegrity`，HF 目标身份 `hident`、身份可确定 `IdentT`、协议合规 `Compliant`、`TargetJudged`）、转发一致性 `fwd_ok`、辅助规约 `R3tdecl`；见 [`docs/sd-ii-n-v1.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-n-v1.md) |
| `theories/SNField.v` | SD-II-N 第二轮：字段含义 `FKeep`（HF 的列表成员与逐字节读法）、按角色要保持的字段 `covered`、`e2e`，候选 `R3h`（`MethodKept`、`FieldIntegrity`、`ContentIntegrity` 与第一轮的目标完整性），对照 `fwd_misjudged`、`combine_misjudged`、`quote_missed`、`wire_te`，决定联系 `content_decision`、`field_decision`，给 HS 的 `fwdreq_keeps`；见 [`docs/sd-ii-n-v2.md`](https://github.com/tut1vog/fv-http/blob/bf9a5d390552383c15e1d8270bc85e50ffab5d3d/docs/sd-ii-n-v2.md) |
| `theories/SNSource.v` | SD-II-N 第三轮：良构记录 `WFrec`（`Contig`、`Within`），`R1p` 在良构记录上的刻画 `r1p_boundary`、`boundary_r1p`（`StartInside` 或 `Straddles`），不良构记录 `empty_spurious` 等，读方决定 `cl_of` 与候选 `R1d`，末次读 `next_partial`、`cut_open`、`cut_close`、`r1p_prefix`、`drain_counted`，响应归属 `r7p_of_parts`、`r7p_parts`、`orphan_order`、`refuse_counted`、`r7p_prefix`、`interim_ok`、`interim_misread`，历史回归 `r1d_hist` |
| `theories/SNConn.v` | SD-II-N 第三轮评审整改：HF 拒绝与消费 `refuse_unconsumed`、`no_span_for`、`drain_prefix`、`refuse_two_ways`、`answer_by_entry`，读方状态 `entry_from_reading`、`passing_no_entry`，继续读 `halt_anywhere`、`StartAt`、`partial_unsafe`、`unsafe_not_yet`，`illformed_boundary`，`final_differs_ok` |
| `theories/SOEvent.v` | SD-II-O 第一轮：从 HF 服务器运行读出的事件表示 `TRun`、`lab`（`trun_srun`、`srun_trun`），处理记录 `procs`（`procs_log`）、消费区间 `cons`、消息区间 `mspans`/`msgs`（`minv_run`、`msgs_wf`、`msgs_records`）、响应 `answers`（`answers_seq`、`answer_after`），各条目的消费 `took_span`、`refused_span`、`pass_span`、`idled_span`，边界候选 `R1e`（`r1e_embed`、`r1e_hist`） |
| `theories/SOCtl.v` | SD-II-O 第一轮四类正式对照：`ctl_pipeline`、`pipeline_attrib`、`ctl_drain`、`ctl_early`、`ctl_idle`，408 交叉的判断 `idle_judged` |
| `theories/SOWrite.v` | SD-II-O 第二轮写方记录：`WSpans`、`client_wspans`、`wspans_unique`，已登记、已决定、已写出（`decided_written`），完整良构 `wfrec_run`，`JR1e` |
| `theories/SORead.v` | SD-II-O 第二轮响应实例来源：带标签的整条连接运行 `STRun`、响应记录 `recs`，`inst_source`、`inst_entry`，`InstSrc`、`owner_swap`，归属候选 `InstAttrib`；移植到 `vgroups` 后的提前组来源 `inst_early` 与候选 `InstAttribV` |
| `theories/SOHist.v` | SD-II-O 第二轮产生者与归属编号的错配：`GSpans`、`groups_disjoint`、`misattributed_inst`、`producer_mismatch_inst`、`crossed_place`（不是 PH-42 读取顺序的表示） |
| `theories/SOResp.v` | SD-II-O 第二轮第二部分：组内单条响应 `Piece`、按单条响应的候选 `InstAttribR`、`attrib_r_v`；宽松客户端运行上组级成立而单条不成立（`lax_inst_v`、`lax_not_r`）；对照 `pipe_r`、`swap_not_r`；HF 定理 `inst_attrib_r`（不变式 `recs_p`，切分 `wrote_piece`）；加强候选 `InstAttribRV`（`rv_v`、`rv_r`、`inst_attrib_rv`、`body_agrees_rv`），组内序号 `recs_at`，对照 `dup_not_rv`、`eswap_not_rv`、`expect_rv`、`idle408_rv`，`last_read_final`、`rv_one_over_two` |
| `theories/SONs.v` | SD-II-O 第三轮：`XInv` 在 `JRunK` 上成立（`jrunk_xinvn`，步骤引理 `client_xstepC`、`server_xstepC`）；带标签运行 `KTRun`、`recs_pK`、`inst_pieceK`；组来源 `group_src`；主要保证 `local_obligations_rv`：`KTRun ∧ BodyAgrees ∧ reads ⇒ InstAttribRV`，`jrunk_rv` 为存在性推论 |
| `theories/SOFour.v` | SD-II-O-FINAL：不预设 `Keeps` 的带标签运行 `JTr`；`jtr_rv`（每步 `Keeps` 时的保证）、`rv_violation_keeps`、`rv_violation_drift`（RV 违反 ⇒ ¬¬ 存在漂移步骤） |
| `theories/RCCore.v` | SD-II-RC-A：统一执行 `UTr`（`utr_jtr`、`utr_trun`、`utr_jrun`、`jrun_utr`）；安全观察 `alpha`；观察 `obs` 与观察层谓词 `ODCore`、`OViol`、`OJudged`；两组件策略 `polc`；条款 `CReq`、`CSem`、`CResp`；`DCore03`、`Viol03`、`Safe03`、`Gap03`；接口 `creq_iff`、`cresp_guarantee`、`cresp_violation_drift`、`reqviol_jr1e` |
| `theories/RCWit.v` | SD-II-RC-A 见证：`rc_normal`（两个流水线 GET，`Safe03`）、`rc_violation`（HS274 的运行，只有 `CResp` 失败） |
| `theories/RCReg.v` | SD-II-RC-A/B 判定回归（F126–F129）：目标未知与目标、字段违反；未完成组的记录；缺少或冲突的区间证据（`reg_conflict`） |
| `theories/RCB.v` | SD-II-RC-B：历史单元在 DCore v0.3 观察上构成 `OViol`（`ph01_03`、`ph09_03`、`boundary_03`、`method_differs_03`、`content_differs_03`、`wire_field_differs_03`）；`RespScope` 内的组内与跨组排除 `ph40_03`、`cross_group_03`；正常对照 `steady_utr`、`steady_no_resp_viol`、`no_took_sem`；请求来源对照 `req_start_inside`、`req_two_in_one`、`req_aligned` |
| `theories/QHist.v` | SD-II-Q-I：请求事件谓词在 DCore v0.3 观察上非空（`start_inside_inhabited`、`straddles_inhabited`），`Straddles` 成员经 `RCB.boundary_03` 构成违反（`req_straddles`） |
| `theories/QHist2.v` | SD-II-Q-II：内容、方法与跨组响应谓词在 DCore v0.3 观察上非空（`content_inhabited`、`method_inhabited`、`cross_group_inhabited`），跨组成员构成违反（`resp_cross`） |
| `theories/RHcc.v` | SD-II-R：单连接的通信一致性候选 `HCC`（逻辑通信历史与写方、读方观察相容）、三种裁决（`verdicts_disjoint`、`unknown_not_safe`）、与三条局部性质的等价 `hcc_local`、请求事件谓词推出违反（`hcc_no_start_inside`、`hcc_no_straddles`、`hcc_no_two_in_one`）；其他组件的划分 `HCCx`（`parse_start_inside`、`parse_two_in_one`）；`one_message_differs` |
| `theories/RHccEx.v` | SD-II-R：`HCC` 的见证：九个代表性现象（`v_start_inside`、`v_host`、`v_content`、`v_cross`、`v_close`、`v_order` 等）、HF 流水线运行 `pipe_safe`、正常行为（`n_close`、`n_408`、`n_continue`、`n_reject`、`n_early`、`n_rewrite`）、过弱检查（`g_nospans`、`v_invented_req`、`v_invented_resp`）；交叉评审第四节（`v_parse_ph03`、`v_parse_ph07`、`n_parse_agree`、`v_role`、`n_role`、`v_cross_partial`） |
| `theories/RHccI.v` | SD-II-R 第二次评审整改：按响应实例的候选 `HCCI`、观察良构 `ObsWF` 与四种裁决（`iverdicts_disjoint`）、局部等价 `hcci_local`、违反化为响应冲突 `resp_conflict`、带组件观察的统一判定 `HCCIx`（`hccix_irrelevant`、`hccix_mono`、`xparse_start_inside`） |
| `theories/RHccIEx.v` | `HCCI` 的对照：F152 的四种记录（`v_dup`、`v_rev`、`v_overlap`、`v_merged`）与第一版的接受（`old_accepts`）；PH-40（`n_100_final`、`v_100_close_cross`）；`empty_ill`；PH-03、07 的统一判定（`ph03_x`、`ph07_x`）；SD-II-N 与 HF 的合法改写（`n_norm`、`n_fwd`）；PH-13 的原始字段（`v_host_raw`） |
| `theories/RHop2.v` | SD-II-R 第二轮：两跳共同历史 `HCC2`、转发关联 `FwdC`、与逐跳 `HCCI` 加 `FwdC` 的等价 `hcc2_local`、端到端保证 `E2E` 与 `hcc2_e2e`、违反的传递（`hop2_up_viol`、`hop2_cs_viol`） |
| `theories/RHop2Ex.v` | `HCC2` 的见证：正常转发与 HF 转发（`n2_pipe`、`n2_fwd_hf`）、缓存命中与提前终止（`n2_cache`、`n2_early`）、逐跳一致而联合不一致（`v2_swap`）、未记录的回传（`n2_swap_unrecorded`）、F-026（`f026`）、PH-13 与 PH-40 的传递（`ph13_2`、`ph40_2`） |
| `theories/RHop3.v` | SD-II-R 第三轮：带代理记录与完整性声明的两跳观察 `hop3`、统一的四种裁决与互斥（`verdicts3_disjoint`）、端到端保证 `e2e3` 与 `e2e3_proc`、单连接特例 `single_verdicts`、请求边界定理在 `HCCI` 上的迁移（`hcci_no_start_inside`、`hcci_no_straddles`、`hcci_no_two_in_one`）及到统一裁决的一步（`single_start_inside_viol`、`single_two_in_one_viol`） |
| `theories/RHop3Ex.v` | 统一裁决的见证：本地响应、正常转发、错配、未知来源、部分记录冲突、转发记录缺失（`t_local`、`t_pipe`、`t_swap`、`t_unknown`、`t_partial`、`t_unfwd`）、重试、共享获取、重新验证、提前作答（`t_retry`、`t_shared`、`t_reval`、`t_early_fwd`）、F-026（`t_f026`）、历史回归（`v_si_i`、`v_tio_i`、`v_role_i`、`v_cross_i`）、两个已知缺陷（`coarse_safe`、`t_drop_1xx`） |
| `theories/RHop4.v` | SD-II-R 第四轮：逐实例回传的两跳观察 `hop4`、引用有效性（`WF4`）、`Cons4`、`Complete4` 与四种裁决、逐实例端到端保证（`e2e4`、`e2e4_proc`）、单连接特例 `single4_verdicts`、固定核心观察 `cview` 与 `core_safe_full` |
| `theories/RHop4Ex.v` | `RHop4` 的见证：100 的回传与合法省略（`t_relay_100`、`t_own_100`）、合并与错归（`t_merge`、`t_next`）、非法省略（`t_omit_not_own`、`t_omit_final`）、执行前缀（`t_pending`）、来源缺失（`t_src_missing`、`t_partial_relay`）、不完整记录中的冲突（`t_merge_partial`、`t_next_partial`）、悬空引用（`t_dangle_conn`、`t_dangle_req`、`t_dangle_fo`、`t_fo_fq`）、解释粒度（`t_coarse`）、PH-13 与 PH-54（`ph13_c`、`ph54_c`）、正常代理行为（`t_local4`、`t_shared4`、`t_retry4`） |
| `theories/RResolve.v` | 连接级 408 终止在途请求（R-III-7）：`Resolves0`、`HCCIR`、四种裁决（`rverdicts_disjoint`）、没有连接级响应时裁决不变（`hccir_no_conn`）、回归对照（`idle_safe`、`v_lax`、`v_200`、`g_status`、`i_status`、`v_not_ended`、`n_pipe`、`v_pipe`、`v_span`、`v_read`） |
| `theories/RCore5.v` | SD-II-R 第五轮：核心观察中的目标身份 `tview`（SD-II-N 的类别与 `HFOrigin.ident_of` 身份）、`cview5`、`cok5`；scheme 与查询分开目标（`scheme_kept`、`query_kept`），两种请求形式同一目标（`forms_agree`） |
| `theories/RHop5.v` | SD-II-R 第五轮：408 例外并入两跳候选，`hop5`、逐跳 `HCCIxR`、回传来源 `Proc` 或连接级实例（`relay_source`、`ConnInst`）、四种裁决、第四轮是特例（`lift_verdicts`） |
| `theories/RHop5Ex.v` | `RHop5` 的见证：上游空闲 408 终止代理的在途请求（`t_up408`）、普通响应仍要求 `Proc`（`v_up_plain`）、第四轮裁决的保持（`lift_relay_100`、`lift_merge`） |
| `theories/RResp5.v` | SD-II-R 第五轮：响应观察，`rhop`、逐连接响应视图、`ConnWF`（方法绑定）、`Agree`、`RelayV`、四种裁决、与第五轮的关系（`viol5_violv`、`safev_safe5`、`bare_cons`）、具体视图 `rview` |
| `theories/RResp5Ex.v` | `RResp5` 的见证：视图一致（`s_views`）、无视图（`g_bare`）、读到关闭的 100（`v_bnd`）、中间响应变最终（`v_role`）、逐跳改写成帧（`v_reframe_ok`）、方法矛盾（`i_meth`） |
| `theories/RField5.v` | SD-II-R 第五轮：请求视图的字段值、内容与 Trailer，复用 `SNField.FKeep` 与 `SNField.e2e`（`qview`、`qok`、`qfwd`、`fwd_conflict`），对照：合法合并、引号内空格、固定逐跳名单的误判、只比名字的漏判 |
| `theories/RPrefix5.v` | SD-II-R 第五轮：客户端记录的执行前缀（`hcci_cprefix`、`cprefix_viol`，以及去掉顺序条件后的反例 `unordered_prefix`）、提前响应（`early_ok`、`early_desync`）、本地回答、共享获取、重试与重新验证在第五轮保持安全 |
| `theories/RHist5.v` | SD-II-R 第五轮：PH-01、PH-09、PH-23 从 SD-II-L 的历史事件表示到统一裁决（`Rep`、`ph23_viol5`、`ph23_violv`、`ph01_viol5`），非空实例，F-026 后果单独陈述（`ph23_consequence`） |
| `theories/RFreeze5.v` | SD-II-R 第五轮：整合候选上的 408 竞态与 HS274（`idle5`、`hs274_5`、`idle5_no_end`），没有连接级响应时不一致的客户端一跳即违反（`client_violv`），PH-39（`ph39_5`） |
| `theories/RInteg5.v` | SD-II-R 第五轮：所有层在同一具体观察上（`qview` 请求、HF 端到端转发、408 例外与终止、响应视图）：正常回传（`i_safe`）、改端到端字段（`i_value`）、改状态码（`i_status`） |
| `theories/HCCv1.v` | SD-II-R-FINAL：HCC v1 的唯一正式入口（`Observation`、`WF`、`Complete`、`Consistent`、`Safe`、`Viol`、`Gap`、`Ill`，`verdicts_disjoint`）；状态码绑定（`StatWF`）、连接级完整（`ConnLevelFull`）、代理自加 Expect（`fwd1`、`ExpectTie`）、域外与不可确定目标（`unsupported`、`undetermined`）；PH-23、PH-01（`ph23`、`ph01`） |
| `theories/HCCv1Ex.v` | SD-II-R-FINAL：`HCCv1` 上的关键回归：流水线、字段处理、自加 Expect、`idle_crosses` 安全，HS274、PH-24、PH-39、PH-23、PH-01 违反，状态码缺失、矛盾与不一致，目标不可确定 |
| `theories/SHist1.v` | SD-II-S 第一轮：冻结的 HCC v1 上的历史事实谓词与推导：PH-24 内容起点分歧（`RoleSplit`、`ph24`）、PH-13 目标选择（`TargetSplit`、`ph13`）、PH-39 响应超读（`OverRead`、`ph39`，`over_not_hccixr`）、PH-40 中间响应冲突（`InterimToClose`、`InterimOver`、`ph40_conflict`）、F-026 回传错位（`Misrelay`、`f026`），对照（`controls`） |
| `theories/SHist1Ex.v` | SD-II-S 第一轮：上述事实在良构 HCC v1 观察上的非空实例，针对性正常对照（`c24`、`c13`、`c39`、`c40`、`c026`），F-026 的上游失步表示（`f026_upstream`） |
| `theories/SHist2.v` | SD-II-S 第二轮：HCC v1 上的边界形状（`ReadInside`、`ReadOver`，`read_inside`、`read_over`）、PH-05/PH-18 内容当作下一个请求（`BodyAsNext`、`body_next`、`body_next_client`）、PH-19/PH-33 提前截断（`EarlyCut`、`early_cut`）、PH-03/PH-07 组件划分（`ComponentSplit`、`component_split`）、PH-10 字段列表（`FieldSplit`、`field_split`）、PH-54（`ph54`），对照（`controls2`） |
| `theories/SHist2Ex.v` | SD-II-S 第二轮：带组件的单跳观察（`ex`、`wf_ex`、`consistent_ex`），各单元的非空实例与针对性对照，PH-10 的第二个见证（`ph10b_inhabited`），固定目标身份接受空主机（`empty_host`、`empty_host_https`） |
| `theories/SHist3.v` | SD-II-S 第三轮：完成或进行中的读取从写出内部开始、越过写出起点（`StartsInside`、`Crosses`，`starts_inside`、`crosses`），响应记录越过响应实例（`CrossRecord`、`cross_record`，PH-39 的 `OverReadNext`、`ph39_next`），对照（`controls3`） |
| `theories/SHist3Ex.v` | SD-II-S 第三轮：PH-22、PH-05/PH-19 未读完、PH-33（Varnish）、PH-39、PH-40 跨组的非空实例，针对性对照（`cpart`、`c33`、`c39x`），PH-54 历史请求（`ph54_hist_inhabited`、`raw_undetermined`、`ph54_raw`），PH-14 路径混淆（`ph14_inhabited`） |
| `theories/SFinal.v` | SD-II-S-FINAL：未知目标的实际裁决（同一身份两种类别 `class_split`；两视图不同必然两方读法不同 `needs_parse_split`；只比较已确定身份的分析用比较 `tok_u` 保留全部目标事实 `target_split_not_tok_u`） |
| `theories/XStream.v` | SD-II-T-I：多路复用连接上的响应归属（按关联键比较来源与归属，不比较次序：`cons_perm`、`misattributed_viol`；H1、H2、H3 对照实例 `h2_reverse_safe`、`h2_swapped_viol`、`h1_reverse_viol` 等） |
| `theories/XH1.v` | SD-II-T-I：HF 的 HTTP/1.1 客户端连接（`c_got` 按序号归属）导出归属观察，`second_unanswered` 判 Gap |
| `theories/XH2.v` | SD-II-T-I：HF 的 HTTP/2 真实执行（双流两种完成次序、103 中间响应、提前响应、取消）及其归属裁决 |
| `theories/XH3.v` | SD-II-T-I：HF 的 HTTP/3 请求流 0、4 的 `exchange` 及其归属裁决 |
| `theories/XH3J.v` | SD-II-T-I（F202）：同一 HTTP/3 连接的两个事务，两个端点的 QPACK 日志（`HFH3Audit.completed_set`，`two_rows`）及其观察 |
| `theories/XInst.v` | SD-II-T-I（F200）：带响应实例身份的历史，HCC-X0 的实例表达缺口 `x0_instance_gap`、`misattributed_ambiguous` |
| `theories/XCand.v` | SD-II-T-I：初步候选 HCC-X0（每条消息的方法、目标、内容视图；目标只在两方身份都已确定时比较） |
| `theories/XRun.v` | SD-II-T-I：由 HF 消息计算视图，HCC-X0 在 H1、H2、H3 的 HF 实例上的裁决 |
| `theories/XOne.v` | SD-II-T-II：HCC-X1，结构化实例身份，写方实例、读方交付证据与位置、归属、内容视图分开，两侧记录完整性；每侧每方向的生命周期；观察来源；四类裁决 `Safe`、`Viol`、`Gap`、`Ill` 与 `PrefixOK`、`SafeHF`；`Dup`、`Orphan`、`ExtraFinal`；记录真实时的含义 `misattr_means`、`unwritten_means`、`consistent_history` |
| `theories/XOneView.v` | SD-II-T-II：HCC-X1 的消息视图（角色、方法或状态码、带 scheme 的目标、字段与尾部字段、内容），H1、H2、H3 的实例划分 |
| `theories/XOneDec.v` | SD-II-T-II：HCC-X1 良构、完整性与可计算冲突事实的判定过程，`safe_run`、`safe_check`、`prefix_run`、`noconf_run` |
| `theories/XOneEx.v` | SD-II-T-II：T24 归属矩阵，F215 记录完整性矩阵，F216 重复与孤立响应矩阵，`x0_collapse` |
| `theories/XOneH2.v` | SD-II-T-II：HF 的 HTTP/2 执行上的 HCC-X1 裁决，服务器记录为可独立变化的输入，补全假设下的理想记录 `ideal`，`label_decides`，F217 生命周期对照 |
| `theories/XOneH13.v` | SD-II-T-II：HF 的 HTTP/1.1（两侧独立记录）与 HTTP/3（两个接收端日志）执行上的 HCC-X1 裁决 |
| `theories/XOneSem.v` | SD-II-T-II：HCC-X1 上的消息语义最小回归（角色、状态码、方法、目标、字段、内容、只有中间响应） |
| `theories/XOneH1B.v` | SD-II-T-III-A：HCC-X1 的 H1 实例，H1 字节区间作为实例来源与边界证据，`srcof`、`srcpre`，H1 专门条款 `Boundary`、`Overlap`、`CompConflict`，连接级 408 的消解 `Res408`，视图为 `view1` 分量加定界证据，四类裁决 `HSafe`、`HViol`、`HGap`、`HIll` |
| `theories/XOneH1Hist.v` | SD-II-T-III-A：HCC v1 观察到 HCC-X1 观察的翻译 `alpha`；HCC v1 历史推导所用每个谓词在 HCC-X1 上给出违反（14 项严格、工作集合 20 项逐项回归） |
| `theories/XOneH1Ex.v` | SD-II-T-III-A：正常流水线、提前响应、正常关闭、两种连接级 408、HS274、正文不同、边界形状与 PH-54 已知/未知目标的对照；HF 连接记录的抽取 `h1b_of`，`two_done` 与 `idle_crosses` 上的裁决 |
| `theories/XTwo.v` | SD-II-T-III-B：两跳观测 `two`，代理的转发关联、自发请求与逐实例响应来源，跨版本转换关系 `fwd1` 与有条件的 `Expect` 转换，三类端到端冲突与四类裁决 |
| `theories/XTwoHF.v` | SD-II-T-III-B：HF 降级转换与 HTTP/1.1 接收器上的两跳裁决：PH-19（HTTP/2、HTTP/3）、内容起点不同的 CONNECT 情形、PH-23/F-026 的完整链 |
| `theories/XTwoEx.v` | SD-II-T-III-B：六类组合的构造观测，两跳 Safe 而端到端 Viol 的对照，流生命周期，IV740 的混合响应来源与 `Expect` |
| `theories/XFinal.v` | SD-II-T-FINAL：冻结的 HCC-X v0.1 的锚点定理（别处已证定理的重述），带前提的 Gap 与 Viol 推论，共享上游获取的当前裁决（F235） |
| `theories/RTSys.v` | RT-I：H2 客户端、代理、H1 源站组成的系统，动作与事件，两跳各是 HF 机器的运行，事件符合数据 |
| `theories/RTObs.v` | RT-I：由执行的事件与终态算出 HCC-X v0.1 的两跳观测 |
| `theories/RTEx.v` | RT-I：七次具体执行及其裁决，字节相同而裁决相反的一对执行 |
| `theories/RTGen.v` | RT-I：对任意执行的结论，关联冲突与错误配对的对应 |
| `theories/RTConv.v` | RT-II：REF 的请求与响应转换保持 HCC-X 要求的语义，一处不一致的见证 |
| `theories/RTProxy.v` | RT-II：正确代理与执行结束的定义，由执行的事件与状态给出 |
| `theories/RTWay.v` | RT-II：正确代理的 HTTP/2 连接，两端的帧、窗口和回答在任意执行中相符 |
| `theories/RTHops.v` | RT-II：两跳各自良构、无冲突，HTTP/1.1 一跳的完整性 |
| `theories/RTRight.v` | RT-II：主定理，正确代理的执行任意时刻无冲突，目标有身份时结束后判 Safe |
| `theories/RTRightEx.v` | RT-II：四个实例，不满足前提的反例，逐跳观测不能判定 |
| `theories/RTAbort.v` | RT-III-A：带流重置、在途帧与上游关闭的执行系统及其不变量 |
| `theories/RTAbortObs.v` | RT-III-A：中止时的观测，正确代理的任意执行良构且无冲突，三类已证明的 Gap 充分原因 |
| `theories/RTAbortEx.v` | RT-III-A：十二次合法中止的裁决，关闭时代理不能知道的事实，一个错误配对的反例 |
| `theories/RTStages.v` | RT-III-B：每条消息已生成、写出、到达、读取的部分，是否还会继续，源站关闭后的事实 |
| `theories/RTSettled.v` | RT-III-B：放弃响应与请求的动作条件，丢弃的时刻，每条响应至多一个处置 |
| `theories/RTCut.v` | RT-III-B：永久的 Gap，HCC-X v0.1 对任意观察的三条限制，未完成消息的候选记录 |
| `theories/RTCutEx.v` | RT-III-B：可以恢复的 Gap，丢弃时刻与唯一性的反例，四条 Gap 见证的归因 |
| `theories/RTOver.v` | RT-III-C：已结束的执行，判 Safe 与判 Gap 的充要条件，四类原因的穷尽，结束后的 Gap 永久，错误归属不消失 |
| `theories/RTOverEx.v` | RT-III-C：各次执行按原因分类，四类原因的边界见证，对后续版本的五个条件 |
| `docs/rt-i.md`、`docs/rt-ii.md`、`docs/rt-iii-a.md`、`docs/rt-iii-b.md`、`docs/rt-iii-c.md`、`docs/entry/rt.md` | RT-I、RT-II、RT-III-A、RT-III-B、RT-III-C 报告；往返执行 RT 的入口文档片段 |
| `theories/TRObs.v` | SD-TR-I：由相容执行定义的四种裁决，互斥、单调、观察充分与不可判定的条件 |
| `theories/TRRow.v` | SD-TR-I：来源记录数量的有限定理，n 与 n − 1 |
| `theories/TRMach.v` | SD-TR-I：提交事件与抽象事务机，`OK` 与失步不可修复 |
| `theories/TRRun.v` | SD-TR-I：RT 两个系统的提交投影，独立的错误归属，与抽象机拒绝的双向定理 |
| `theories/TRSettle.v` | SD-TR-I：`Settled` 及其与 `RTOver.Over` 的关系，客户端与代理的记录足以裁决 |
| `theories/TRSource.v` | SD-TR-I：响应至多取用一次的代理，最后一条来源记录可以推出 |
| `theories/TREx.v` | SD-TR-I：具体执行的裁决，同八位组的 Gap，合法终止，隐藏来源记录的正反见证 |
| `theories/TRHcc.v` | SD-TR-I：与 HCC-X v0.1、v0.2 两跳层的对照 |
| `theories/TREarly.v` | SD-TR 扩展候选：区分已开始读取、已读完、已作答的事务机，接受提前答复，允许复用连接，与首轮等价 |
| `theories/TRGround.v` | 独立于事务机的归属事实：八位组携带来源的小系统；`EOK` 过宽的见证，补记源站读取范围后与归属正确等价 |
| `theories/TRConsume.v` | 请求消费的来源完整性：起点正确且不越过结尾；与响应归属的关系；集合包含缺少什么；剩余部分何时算已处置 |
| `theories/TRJudge.v` | SD-TR-II：只凭观察判断省略一条来源记录是否安全，代理取用规则不可省 |
| `theories/TRV02.v` | SD-TR-II：与正式 v0.2 两跳层的等价，其完成性与 `Settled` 的差别，Gap 的四种成因，旧观察已经够用的条件 |
| `theories/TRBound.v` | SD-TR-IV：`EndCorrect` 与 `BoundaryOK`；独立定义的请求解释错误 `Misread`，两者等价；与响应归属的双向分离 |
| `theories/TRPlace.v` | SD-TR-IV：回答的选定、写出、收到；提前登记 `Place` 对 `Judge` 的影响 |
| `theories/TRReal.v` | SD-TR-IV：`RTSys` 的每个执行都对应一次如实登记的执行；其上 `Judge` 与没有错误归属等价，`BoundaryOK` 成立 |
| `theories/TRLate.v` | SD-TR-V：归属与边界的联合规约；宣告结束之后又计入内容（`Late`） |
| `theories/TRJoin.v` | SD-TR-V：逐组检查何时等于整体检查；三个字段两两检查仍不够的反例 |
| `theories/TRRep.v` | SD-TR-V：HEAD 响应的编码与长度须出自同一份表示；与 HCC-X 现有规则对照 |
| `theories/TREnd.v` | SD-TR-V：响应结束按宣告时刻的已有事实判定（`EndAt`、`BadEnd`），接入 HF 的连接执行 |
| `theories/TREndEx.v` | SD-TR-V：响应结束的回归：截断、中止、提前宣告、异常断开、1xx、HEAD |
| `theories/TRConv.v` | SD-TR-V：响应转换冲突的独立解释：读者从响应中得到不同的回答；上游响应未知的情形 |
| `theories/TRJoint.v` | SD-TR-V：联合历史、四个条件与联合参考机；前缀一致性；对原边界与归属规约的保守性 |
| `theories/TRJointEx.v` | SD-TR-V：联合历史的正反例：各条件分别有依据而没有共同依据、结束时刻、编码登记、旧长度、乱序响应 |
| `docs/sd-tr-ii.md` | SD-TR-II 报告：与 HCC-X v0.2 及新观察的交叉验证 |
| `docs/sd-tr-iii.md` | SD-TR-III 报告：响应归属的充分性，请求消费的统一候选，冻结前的三项检查 |
| `docs/sd-tr-iv.md` | SD-TR-IV 报告：请求边界的充分性，候选在 `RTSys` 上的成立，`Judge` 的使用限制 |
| `docs/sd-tr-v.md` | SD-TR-V-A 报告：事务级联合精化，哪些联合约束必要、冗余或缺证据 |
| `docs/sd-tr-v-e.md` | SD-TR-V-E 报告：Desync 核心的必要性、充分性与生效时刻，候选 `Sync2`，v0.2 的派生冲突分类 |
| `docs/sd2-i.md` | SD-2.0-I 报告：`Sync2` 的独立充分性、必要性、适用域与剩余缺口 |
| `docs/sd2-ii.md` | SD-2.0-II 报告：下游提交、事务生命周期、候选核心 `Core2`、执行对核心的决定性与裁决 |
| `docs/sd2-iii.md` | SD-2.0-III 报告：两个对应关系的审计、记录下游提交的执行语义、客户端归档、`Core2` 的三类反例与冻结条件 |
| `docs/sd2-iv.md` | SD-2.0-IV 报告：扩展历史、前缀安全的 `DownConsistent`、`Serial` 的性质、任意读取规则的历史、上下游组合与冻结条件 |
| `docs/sd2-definition.md` | SD 2.0 的定义：Desync、Core、Known、Justified、Integrity、Conform 的边界与相互关系 |
| `docs/sd2-scope.md` | SD 2.0 的适用范围、可信前提、事实提取的忠实性与证明强度 |
| `docs/sd2-freeze.md` | SD 2.0 冻结报告：冻结的内容、提交、定理入口、执行域、验收结果与已知限制 |
| `docs/sd2-1-release.md` | SD 2.1 发布记录：版本管理、锁定的内容、定理入口、执行域、来源的三层保证与已知限制 |
| `docs/hs-domain-audit-v1.md`、`docs/entry/hsdomain.md` | HS 执行域完整性审计 HSD-I：最终目标与三种执行域、可接受限制的标准、HTTP/1.1、HTTP/2、HTTP/3 执行域的限制与 RFC 依据、覆盖缺口与需要 HF 扩展的语义；审计的入口文档片段 |
| `docs/hs-domain-ii-v1.md`、`theories/HSDOne.v`、`theories/HSDTwo.v`、`theories/HSDIdle.v` | HSD-II：HTTP/1.1 与 HTTP/2 接入冻结 SD 2.0，HTTP/1.1 空闲 408 的单连接判定 |
| `docs/hs-domain-f05-v1.md`、`theories/HSDIdle2.v`、`theories/HSDClose.v` | HSD-F05、F09：满足 Date、Content-Type、User-Agent 与 4xx 说明义务的空闲 408 见证，以及它完成 RFC 9112 §9.6 关闭的延伸 |
| `docs/hs-domain-iii-a-v1.md`、`theories/HSDInterp.v` | HSD-III-A：空闲 408 的多解释语义（服务器与客户端两个解释参数、轨迹域、准入表与全域表） |
| `docs/hs-domain-iii-b-v1.md`、`theories/HSDZero.v`、`theories/HSDLate.v`、`theories/HSDUnasked.v`、`theories/HSDBound.v`、`theories/HSDHead.v`、`theories/HSDHead2.v`、`theories/HSDSent.v` | HSD-III-B 第一部分：零到达与 `Idled` 等价、决定后到达的字节、S₂ 下无请求而作整类排除、`BoundaryB`、方法未知时的拒绝使 S₂ 两层为 NO（`HSDHead2` 补齐 F05 字段与 F09 关闭，`HSDSent` 是两个请求都已完整发送的版本） |
| `docs/hs-domain-iii-b2-v1.md`、`theories/HSDPledge.v`、`theories/HSDH1.v`、`theories/HSDEnds.v`、`theories/HSDWire.v`、`theories/HSDEndsH.v`、`theories/HSDH1Frame.v`、`theories/HSDStraight.v`、`theories/HSDHop.v`、`theories/HSDOut.v`、`theories/HSDVerdict.v`、`theories/HSDLateH1.v` | HSD-III-B 第二部分（评审通过）：H₁ 的两项义务、成帧接口的放宽与 `Ends_`、`Straight_`、`HopB`、`Out_`、边界承诺，完整 RFC 合规域上 S₂ 各格 YES；作答时判定配 H₁ 与宽松客户端 NO（F18） |
| `docs/hs-domain-iii-b3-v1.md`、`theories/HSDStrict.v`、`theories/HSDWireSem.v` | HSD-III-B 第三部分：H₁ 下 S₀、S₁ 配严格客户端 NO，整张表；HF 运行上 H₁-wire 推出 H₁-sem |
| `docs/hs-domain-iv-a-v1.md`、`theories/HSDSd21.v` | HSD-IV-A（评审通过）：HTTP/1.1 的 S₂ + H₁ 迁到 SD 2.1，SD 2.1 失步 ⇔ Astray，加上两项来源前提后为有条件的 YES |
| `docs/qa-i.md` | QA-I 报告：现有语义能力审计，QA01–QA10 与 QA-F01–F08，Q1–Q6 的正式裁决与剩余义务 |
| `docs/qa-ii-a.md` | QA-II-A 报告：请求读取规则的局部替换，QA11–QA20，保守性、边界偏差、结构不变量与裁决 |
| `docs/qa-ii-b.md` | QA-II-B 报告：组合执行与边界事实传递，QA21–QA30，保守性、投影、边界观察、与 `Boundary` 的对应与裁决建议 |
| `docs/qa-iii.md` | QA-III 报告：SD 所需的语义接口，QA31–QA40；拒绝请求、响应读取规则、读取进度、SD 的引用、遗留缺口 |
| `docs/sd-tr-i.md`、`docs/entry/sdtr.md` | SD-TR-I 报告与入口文档片段 |
| `theories/UHist1.v` | SD-II-U-I：从有限历史事实推出 HCC-X 违反的一般定理，16 项条件性对应的违反推论与安全历史见证，候选缺陷 U-I-D1，042 见证的角色分歧 |
| `theories/UHist1F.v` | SD-II-U-I 评审整改（F238–F242）：允许未完成读取的越界与内部起点推导，保留原始机制事实的安全历史见证与补充记录，U-I-D1 的完整扩展见证 |
| `theories/UHist2.v` | SD-II-U-II：Kettle 24 项复核所需的新结果，PH-11、PH-12 保留事实的安全历史（补充记录 `policyobs`）；F244–F249：PH-32 的补录事实推论，PH-25、PH-26、PH-28 的对照与推论 |
| `theories/UMech.v` | SD-II-U-III：Kettle 七项的 L3 机制模型（HF 降级与读取语义上的判定定理、机制事实与对照） |
| `theories/UErr.v` | SD-II-V：独立通信错误、忠实观察条件，以及 HCC-X 冲突在忠实观察下推出独立错误的定理 |
| `theories/UClose.v` | SD-II-V：完成性限制的下一版候选，只登记不应用：V-C1 合法放弃的请求（`HSafeA`）与 V-C7 完整发出而未消费的请求（O-RT-5，`HSafeU`），含对 v0.1 的保守性定理与回归 |
| `theories/UErr2.v` | SD-II-V-3：代理的真实行为与两跳记录的忠实条件；ConvQ、DupRelay、两跳 Orphan 推出独立错误，Dangling、Unrelayed 在忠实观察上不成立（记录检查） |
| `theories/UErr3.v` | SD-II-V-4：HTTP/1.1 边界类条款的独立意义：Boundary、CompConflict 推出分界错误，Overlap 是读方自身的事实 |
| `theories/UCand.v` | SD-II-V-4：下一版候选 V-C2（部分记录已确定的同起点边界冲突）与 V-C6（代理放弃的请求，O-RT-4），只登记不应用 |
| `theories/UViewC.v` | SD-II-V-4：下一版候选 V-C8（F256–F259：终止性连接级 408 按实际字节区间比较，不比较定界方法），放松冲突比较，只登记不应用 |
| `theories/UFaith.v` | SD-II-V F264：PH-29、PH-30 在忠实观察上的违反依据（B 跳写方记录为代理生成的消息），仅凭 Changed 判 Viol 并推出 EAlter，不依赖 Dangling |
| `theories/UFaith2.v` | SD-II-V：PH-02、21、25、26、28 的忠实性复查，在实际字节区间或忠实记录上重建违反，并推出 EFrame 或 EAlter |
| `theories/UCand2.v` | SD-II-V F265、F266：Changed 分为语义差异与定界差异；Dangling、Unrelayed 改为记录检查的候选 V-C9 |
| `theories/UFaith3.v` | SD-II-V-6：L1、L2 十四项的忠实性复核，在写方记录恰为实际生成划分的前提下推出 EFrame、EPartFrame 或视图错误 |
| `theories/UV02.v` | SD-II-VI：HCC-X v0.2 整合候选，一跳（V-C8、V-C2、V-C1、V-C7）与两跳（V-C9、V-C6），保守性与回归 |
| `theories/UHfx.v` | SD-II-VI-2：HF-X 运行到 HCC-X 一跳观察的投影；V-C7 由 `HFXStatus.Unconsumed` 推出，V-C1 除部分读取外由 `HFXStatus.GivenUp` 推出；写方阶段与 `WrittenWhole` 一致（RS-P6） |
| `theories/UHfx2.v` | SD-II-VI-2：HF-X 中间方执行到 HCC-X 两跳观察的投影；V-C6 由 `HFXWhole.Forsaken` 推出 |
| `theories/UV02R.v` | SD-II-VI-5：冻结的 21 项违反证明在 v0.2 下的回归 |
| `theories/UTarget.v` | SD-II-VI-3：O-RT-2，origin-form 目标的整服务器判断修正（候选 V-C10） |
| `theories/UConvR.v` | SD-II-VI-3：O-RT-1，响应转换改用响应侧重建字段表（候选 V-C4） |
| `theories/UV02T.v` | SD-II-VI：F285–F287，承载 v0.2 单跳语义与 V-C4 的两跳判定器及两跳回归 |
| `theories/UHead.v` | SD-II F260：HS 的 HEAD 真实执行上 v0.1 判 Viol、V-C8 与 v0.2 候选判 Safe |
| `theories/UHfxHead.v` | SD-II-VI-2：V-C1 的部分读取与合法放弃，由 HF-X 的 `GivenUp` 与 `HFXHeadAt.given_up_span` 推出 |
| `theories/UBegun.v` | SD-II-VI：V-16 第一步，RT-III 执行上已开始交付的响应及其来源表 |
| `theories/UTargetId.v` | SD-II-VI：F290，V-C10 接受的目标身份的 authority、path 与区分性 |
| `theories/UConvR2.v` | SD-II-VI：F292、F293，响应重建字段的约束（Date、代理认证字段）与对照 |
| `theories/UObsD.v` | SD-II-VI：V-16、V-17，以 desk 为参数的观察：切面观察、已开始交付响应、客户端开始的流的到达与结束、放弃列表 |
| `theories/TRBegun.v` | SD-TR（TR13–TR16）：desk 观察上的归属冲突与了结，`mis_exactly`、`done_settled`、21 次执行的回归 |
| `theories/TRVerdict.v` | SD-TR：SD-TR-I 共同域上 desk 判定的完整形式，`valid_any`、`conflict_any`、`verdict_sound`、`verdict_right`、21 次执行的完整判定 |
| `theories/UConvR3.v` | SD-II-VI：F296 至 F298，带方法与状态、三值、以执行证据为据的 Content-Length 判定 |
| `theories/UObsC.v` | SD-II-VI：F299，Content-Length 判定接入两跳判定，Unknown 为 Gap，证据取自生成日志 |
| `theories/UDomain.v` | SD-II-VI：按执行域给出的 Safe、Viol、Gap、Ill，Gap 域上观察不可判定 OK |
| `theories/UV02U.v` | SD-II-VI：F301，第二跳的未消费请求从观察导出，V-C7 进入两跳判定 |
| `theories/UFinal.v` | SD-II-VI：v0.2 最终判定在 `J21u` 下不变，并写明执行域 |
| `theories/UConvR4.v` | SD-II-VI：候选 V-C13，响应中的请求专用字段允许去掉（登记，未应用） |
| `theories/UConsume.v` | SD-II-VI：SD-TR-III 的 `Intact` 在 HTTP/1.1 观察上的对应条件（起点、不越界、封闭） |
| `theories/UTargetRT.v` | SD-II-VI：F302，在视图上识别 V-C10 的身份（`vfull2`），且只接受 V-C10 做出的身份 |
| `theories/UTargetRT2.v` | SD-II-VI：F302，候选第一跳协议下 RT 的第二层定理，`two_slashes` 判 Safe |
| `theories/UFinalI.v` | SD-II-VI：F311，v0.2 统一最终判定接口（归属、了结、长度、消费、目标身份、封闭） |
| `theories/UObsCE.v` | SD-II-VI：F309，长度证据取自代理自己生成的表示，判定接受的改写长度即该表示的长度 |
| `theories/UBoundOK.v` | SD-II-VI：SD-TR-IV 的 `BoundaryOK` 在 HTTP/1.1 观察上的对应条件（候选） |
| `theories/UFinalR.v` | SD-II-VI：F312，最终接口上的回归（两跳历史单元、SD-TR 的 Viol 对照） |
| `theories/TRBoundHcc.v` | SD-TR 与 SD-II：`BoundaryOK` 与 HCC-X 观察上的 `HBoundOK` 的对应 |
| `theories/UFinalB.v` | SD-II-VI：F312，错误宣告结束、起点错误与误读在最终接口上判违反 |
| `theories/UFinalS.v` | SD-II-VI：F316，SD-TR 的 Safe 对照在最终接口上为 Safe |
| `theories/UConvR5.v` | SD-II-VI：F313，V-C13 进入两跳判定器（`J21r`）及三个字段的回归 |
| `theories/UFinalK.v` | SD-II-VI：F314，最终冲突四类各自推出什么 |
| `theories/UFinalRS.v` | SD-II-VI：F316，REF 执行在最终判定器上没有边界冲突；其余三类缺两跳投影 |
| `theories/TRLate.v` | SD-TR-V：TR35、TR36，联合简化与读方多读标志 `Late` |
| `theories/TRLateHcc.v` | SD-TR-V：TR37、TR38，一位标志下 `BoundaryOK` 的观察充要条件与必要性 |
| `theories/TRJointRun.v` | SD-TR-V：两跳系统的每个执行都有联合历史；历史只陈述发生了什么，转换都忠实是单独的定理 |
| `theories/TRMake.v` | SD-TR-V：含 HEAD 与代理自产表示的最小两跳执行域；`Realizes` 只记事实，正确性由归属与转换两项决定 |
| `theories/TRMakeObs.v` | SD-TR-V：该执行域在 HCC-X v0.2 上的观察；v0.2 的冲突与 Safe 恰好是什么 |
| `theories/TRMakeJudge.v` | SD-TR-V：v0.2 与联合参考机的对照：误拒只有重新编码，漏掉的是编码不符与旧长度 |
| `theories/TRMakeEx.v` | SD-TR-V：可达见证：沿用旧长度、观察不可区分、合法重新编码被拒；会编辑字段的代理与其正确策略 |
| `theories/TRMakeRev.v` | SD-TR-V：两项修订候选（尚未采用）：表示须由所选响应生成；编码与长度一起登记 |
| `theories/TRMakeDark.v` | SD-TR-V：上游响应未知时 v0.2 误报 Viol；把两种原因分开的候选，Safe 不变 |
| `theories/TRSync.v` | SD-TR-V：Desync 核心定义 `Sync` 与独立的内容完整性 `Integrity`；原转换义务的分类；内容替换不变性 |
| `theories/TRSyncMake.v` | SD-TR-V：含自产表示的域上核心恰好是什么；v0.2 不漏 Desync；最终观察足以裁决核心 |
| `theories/TRSyncRun.v` | SD-TR-V：首轮两跳域上核心、原参考规约与 v0.2 的冲突一致 |
| `theories/TRSyncEx.v` | SD-TR-V：见证：字节相同而归属不同；状态、方法、长度的两种作用；V-C 见证的重新归类 |
| `theories/TRInteg.v` | SD-TR-V：内容完整性层：转换来源与授权、描述是否如实；错误、未知与正确三分 |
| `theories/TRIntegMake.v` | SD-TR-V：内容完整性层在自产表示域上与 v0.2 的对照；单次转换需要登记什么 |
| `theories/TRApart.v` | SD-TR-V：核心五个分量各有只违反它的历史；`Closes` 由响应种类不变推出 |
| `theories/TRWhen.v` | SD-TR-V：各项义务的生效时刻；单跳事务对应错误 `Crossing`；核心定义 `Sync2`（SD 2.0 候选）与原 `Sync` 的精确差别 |
| `theories/TRFacts.v` | SD-TR-V：列出的七类失步事实 `OutOfStep` 与 `Sync2` 互补；两类有独立语义对应 |
| `theories/TRWhenMake.v` | SD-TR-V：含自产表示的域上候选与 `Sync` 判定相同 |
| `theories/TRWhenRun.v` | SD-TR-V：首轮两跳域上候选等于 `Sync` 加上不重复交付 |
| `theories/TRWhenEx.v` | SD-TR-V：见证：未交付的乱序、未写出的错误选择、重复交付、只有登记出错 |
| `theories/TROnce.v` | SD-2.0-I：重复写出的八位组可以略去，其余不变 |
| `theories/TRCore.v` | SD-2.0-I：按八位组来源判断的核心候选 `Core`、`HopRight`，与 `Sync2` 及七类失步事实的关系 |
| `theories/TRSeven.v` | SD-2.0-I：`Sync2` 七个分量各自必要的见证；登记、重复交付、无请求响应、先中间后最终的见证 |
| `theories/TRCut.v` | SD-2.0-I：源站可取任意长度的系统，请求边界的充要判定 |
| `theories/TRCutEnd.v` | SD-2.0-I：客户端可按任意规则宣告响应结束的系统，响应结束的充要判定 |
| `theories/TRLevel.v` | SD-2.0-I：HF 有序执行没有不一致的协议切换 |
| `theories/TRAgree.v` | SD-2.0-I：两个执行域上两种核心与 v0.2 冲突的对应；首轮域不决定重复交付 |
| `theories/TRDown.v` | SD-2.0-II：代理对下游的提交、事务生命周期、消息来源与候选核心 `Core2` |
| `theories/TRDownEx.v` | SD-2.0-II：`Core2` 各分量的独立见证；内容重复与重复响应、中间响应的各种情形 |
| `theories/TRDecide.v` | SD-2.0-II：执行能否决定核心；`Core2` 在两个执行域与小系统上的结论 |
| `theories/TRDownH2.v` | SD-2.0-II：HTTP/2 一个流的响应实例与下游提交的对接 |
| `theories/TRFree.v` | SD-2.0-III：不受登记限制的历史，中间与最终响应可以各有来源 |
| `theories/TRServe.v` | SD-2.0-III：记录下游提交、写出与客户端归档的执行语义，核心在其上的充要条件 |
| `theories/TRServeStay.v` | SD-2.0-III：新执行语义上，核心的违反不可修复 |
| `theories/TRReader.v` | SD-2.0-III：客户端按八位组归档，与写方提交一致的充要条件 |
| `theories/TRServeEx.v` | SD-2.0-III：见证：重复提交、多出的内容、放弃后继续、次序颠倒、中间响应当作最终响应 |
| `theories/TRAudit.v` | SD-2.0-III：两个对应关系预设的安全前提；接在 `TRCut` 上的联合系统 |
| `theories/TRStory.v` | SD-2.0-IV：扩展历史；`DownConsistent`，不可修复，与 `Agree` 的对应，加强后的充分性 |
| `theories/TRStoryEx.v` | SD-2.0-IV：见证：反例与对照、先读后登记、不逐条写出、两个错误互相抵消 |
| `theories/TRLine.v` | SD-2.0-IV：从任意读取规则的连接执行构造联合历史；请求边界的事件条件 |
| `theories/TRBoth.v` | SD-2.0-IV：`Core2` 与 `DownConsistent` 合用；上下游同时出错的组合性质 |
| `theories/TRMend.v` | SD-2.0-V：完整写出后放弃按关闭理解；修订后的核心 `CoreN` |
| `theories/TREach.v` | SD-2.0-V：不逐条写出时，按请求给出的证据条件 `Covered` 与 `Each` |
| `theories/TREnds.v` | SD-2.0-V：任意请求读取规则下，响应结束总有依据；协议切换的事件条件 |
| `theories/TRBook.v` | SD-2.0-V：只由连接事件得到的账目：跳过、多余内容与零字节拒绝；边界与归属的事件条件 |
| `theories/TRSafe.v` | SD-2.0-V：事件形式的核心 `SafeE`：充分性与不可撤销 |
| `theories/TRSame.v` | SD-2.0-V：单条连接上 `SafeE` 与 `CoreN` 等价 |
| `theories/TRPairs.v` | SD-2.0-V：任意代理组合执行的叙述，`SafeE` 在其上的充要条件与端到端结论 |
| `theories/TRForward.v` | SD-2.0-V：实际转发上行八位组时，上下游错误的组合 |
| `theories/TRMendEx.v` | SD-2.0-V：见证：放弃的六种情形、消息交错、零字节拒绝 |
| `theories/TRSurplusEx.v` | SD-2.0-V：见证：含多余响应内容的执行 |
| `theories/TRPairsEx.v` | SD-2.0-V：见证：完整代理还对与还错响应 |
| `theories/TRWhole.v` | SD 2.0 的 HTTP/1.1 实例：三种结论 `Secure`、`Desync`、`Unsettled`；证据条件；逐个八位组的端到端归属 |
| `theories/TRWholeEx.v` | SD 2.0 的 HTTP/1.1 实例：见证：过早转发、下行读取偏差 |
| `theories/TRFace.v` | SD 2.0 的 HTTP/1.1 实例：旧公开接口，主要定理的完整陈述与固定的正反执行 |
| `theories/TRCommon.v` | SD-2.0-VI：不含任何 HTTP 版本概念的统一核心；线上声明与同一套消息的等价；端到端归属；逐条连接的组合 |
| `theories/TRHop.v` | SD-2.0-VI：一条 HTTP/1.1 连接上统一核心的充要条件 |
| `theories/TRNumber.v` | SD-2.0-VI：HTTP/1.1 的编号只是得到归属的方法；与 `SafeE` 的连接条件对照 |
| `theories/TRStand.v` | SD-2.0-VI：代理的请求编号与请求所在位置的对应 |
| `theories/TRAcross.v` | SD-2.0-VI：完整 HTTP/1.1 代理执行与统一核心的对接 |
| `theories/TRStreams.v` | SD-2.0-VI：以 HTTP/2 执行检验统一核心，含提前响应后的重置 |
| `theories/TREndsEx.v` | SD-2.0-VI：见证：请求边界正确而两端的响应边界不一致 |
| `theories/TROrigin.v` | SD-2.0-VI：来源身份 `Origin`，响应的归属、实例与读取完成性分开，旧编号接口的适用条件 |
| `theories/TRActual.v` | SD-2.0-VI：事实失步 `ActualDesync`；不要求读完的安全条件 `Fair` |
| `theories/TRFound.v` | SD-2.0-VI：`Fair` 与没有事实失步等价的条件 |
| `theories/TRCause.v` | SD-2.0-VI：错误归属的独立定义；端到端归属的因果形式 |
| `theories/TRCheck.v` | SD-2.0-VI：`Fair` 的可计算充分检查 |
| `theories/TRObserve.v` | SD-2.0-VI：实际失步、可检测失步与证据不足的关系 |
| `theories/TRActualEx.v` | SD-2.0-VI：见证：未读完即转发的转错与转对，`own` 未隔离时的错误 `Secure`，只看连接时不可区分 |
| `theories/TROnePlace.v` | SD-2.0-VI 整改：代理持有的请求位置唯一 |
| `theories/TRLinked.v` | SD-2.0-VI 整改：`InStep` 与“核心成立且来历已知”等价；转交的响应或有请求或登记为没有请求 |
| `theories/TRLinkedEx.v` | SD-2.0-VI 整改：见证：源站自行发出的响应被转交，修订后的核心不成立 |
| `theories/TRStandard.v` | SD-2.0-VI 整改：标准执行满足响应边界一致的充分条件 |
| `theories/TRCommitEx.v` | SD-2.0-VI 整改：回归：截断、长度未满与 HEAD 的响应终点，按实际承诺判定 |
| `theories/TRBlindEx.v` | SD-2.0-VI 整改：见证：标准执行中响应边界不一致 |
| `theories/TRTrust.v` | SD-2.0-VI 整改：响应的五种来源；代理来源声明的可信边界 |
| `theories/TRPublic.v` | SD-2.0-VI 整改：HTTP/1.1 实例以来源身份陈述的公开接口 |
| `theories/TRPublicEx.v` | SD-2.0-VI 整改：公开接口固定的正反执行 |
| `theories/TRGate.v` | SD-2.0-VII：与客户端 HTTP 版本无关的代理归属定理 |
| `theories/TRVia2.v` | SD-2.0-VII：HTTP/2 下游的事实映射、充要条件与端到端归属 |
| `theories/TRVia2Ex.v` | SD-2.0-VII：帧相同而归属不同的执行、提前响应、读错流与提前结束 |
| `theories/TRVia2Many.v` | SD-2.0-VII：两条流交错作答的正反执行 |
| `theories/TRVia2Idle.v` | SD-2.0-VII：没有请求的响应被用作答复的可达执行 |
| `theories/TRConn3.v` | SD-2.0-VIII：一条 HTTP/3 连接的事实映射、消息切分与核心 |
| `theories/TRVia3.v` | SD-2.0-VIII：HTTP/3 下游的六条性质、充要条件与端到端归属 |
| `theories/TRVia3Ex.v` | SD-2.0-VIII：正反执行、提前结束、重置与独立错误 |
| `theories/TRVia3Idle.v` | SD-2.0-VIII：没有请求的响应被用作答复的可达执行 |
| `theories/TRJust.v` | SD2-F34 至 F37：作出完整性承诺时的依据，HTTP/3 与版本无关部分 |
| `theories/TRJustOne.v` | SD2-F36：HTTP/1.1 完整性判断的依据 |
| `theories/TRJustTwo.v` | SD2-F36：HTTP/2 完整性判断的依据 |
| `theories/TRJustVia.v` | SD2-F37：加强的正向安全候选 `Secure3` 与 `Secure1` |
| `theories/TRJustEx.v` | SD2-F34、F35：一致但没有依据的可达执行，后来的解码，四种组合 |
| `theories/TRJustOneEx.v` | SD2-F37：HTTP/1.1 历史回归与双方有依据的失步 |
| `theories/TRCross.v` | SD-2.0-IX：与两侧版本无关的代理归属定理；对连接与代理记录的要求 |
| `theories/TRTalk.v` | SD-2.0-IX：三个 HTTP 版本的连接各自满足要求；九种组合的一般定理 |
| `theories/TRCrossH1.v` | SD-2.0-IX：现有 HTTP/1.1 上游执行是一个特例，原结论等价 |
| `theories/TRNine.v` | SD-2.0-IX：两次交换的任意两条连接，按记录判定 |
| `theories/TRNineEx.v` | SD-2.0-IX：三个版本的可达连接执行与九种组合的正反对照 |
| `theories/TRBack.v` | SD-2.0-IX：两侧都经接口的代理执行给出组合定理所需的记录 |
| `theories/TRBackKinds.v` | SD-2.0-IX：三个版本在下游与上游各自满足要求；手中响应答复哪个请求 |
| `theories/TRBackPlay.v` | SD-2.0-IX：由任意两条连接构造代理执行 |
| `theories/TRBackEx.v` | SD-2.0-IX：九种组合在 HF-X 中的正反执行 |
| `theories/TRBackH1.v` | SD-2.0-IX：两侧都是 HTTP/1.1 时与原公开接口等价 |
| `theories/TRHistMech.v` | SD-2.0-X-A：历史机制的谓词，不引用核心；机制成立则核心不成立 |
| `theories/TRHistOut.v` | SD-2.0-X-A：任何读取规则下都写不出的历史机制 |
| `theories/TRHistEx.v` | SD-2.0-X-A：历史机制的可达执行；视图差异与等待时核心成立 |
| `theories/TRHistH2.v` | SD-2.0-X-A：HTTP/2 前端与忽略长度的后端 |
| `theories/TRHistView.v` | SD-2.0-X-A：只改变服务端读到的请求内容，两端的声明与核心都不变 |
| `theories/TRHistPart.v` | SD-2.0-X-A：代表性历史执行各违反核心的哪几项 |
| `theories/TRHistAny.v` | SD-2.0-X-A：触发报文不合规的历史机制；任意写出规则下核心不成立 |
| `theories/TRHistAnyEx.v` | SD-2.0-X-A：这些机制的可达执行 |
| `theories/TRHistAnyH2.v` | SD-2.0-X-A：其中从 HTTP/2 帧开始的四个 |
| `theories/TRHistDesync.v` | SD-2.0-X-A：各历史机制在独立的失步定义下是不是失步，不引用核心 |
| `theories/TRHistRsp.v` | SD-2.0-X-A：网关不按响应自己的分帧字段转发（PH-43）的机制与可达执行 |
| `theories/TRNeed.v` | SD-2.0-X-A：没有历史见证的分量在单条连接上的独立必要性：`k_stray`、`k_out` 必要，`k_life` 在单条 HTTP/1.1 连接上总成立；相应的正常执行 |
| `theories/TRLife.v` | SD-2.0-X-A：`Life` 在 HTTP/1.1、HTTP/2、HTTP/3 与代理组合上由五项核心推出；脱离执行时不能推出 |
| `theories/TRTwice.v` | SD-2.0-X-A：同一请求有两次最终响应时，五项核心已足以排除失步，`Life` 不对应任何失步 |
| `theories/TRHistMade.v` | SD-2.0-X-A：PH-42 在正式的来源提取上重新锁定；HTTP/1.1 连接上没有无来源的消费 |
| `theories/TRFive.v` | SD-2.0-X-A：五项核心在 HTTP/1.1、HTTP/2、HTTP/3 连接上与没有失步等价，也与加上 `Life` 的六项等价 |
| `theories/TRFiveVia.v` | SD-2.0-X-A：五项与六项在九种代理组合上等价 |
| `theories/TRFiveDomain.v` | SD-2.0-X-A：五项核心在同一个代理执行域上与失步等价，且每一项都不可去掉 |
| `theories/TRRelock.v` | SD-2.0-X-A：在带边界承诺的提取上，四个必要性见证仍各自仅违反一项 |
| `theories/TRHistSame.v` | SD-2.0-X-A：同样的不合规报文由读法一致的服务端读取：核心成立，没有失步 |
| `theories/TRHistCover.v` | SD-2.0-X-A：其余六个不合规报文单元的对照；请求换成同长度、同方法的另一个，核心与失步的判断不变 |
| `theories/TRHistOrder.v` | SD-2.0-X-A：响应为别的请求生成；仅违反 `k_answer` 的失步执行与对照 |
| `theories/TRHistLock.v` | SD-2.0-X-A：登记所用定理、机制定义与核心条件的固定类型（冻结） |
| `theories/TRWhose.v` | SD2-F38：归属的依据；不可修复；与一致、来历已知的关系 |
| `theories/TRWhoseKinds.v` | SD2-F38：三个版本的归属规则；响应可见之前请求是否必已发出 |
| `theories/TRWhoseEx.v` | SD2-F38：响应先于请求被给出的可达执行；一致时给出响应已有依据 |
| `theories/TRWhoseStream.v` | SD2-F39：未读完就转发的归属依据；跨流与 HTTP/1.1 历史回归 |
| `theories/TRJustVia2.v` | SD2-F40：HTTP/2 下游的 `Secure2` |
| `theories/TRSecure.v` | SD2-F41：九种组合的统一安全条件与正反可达执行 |
| `theories/TRFin.v` | SD2-F45：先宣告完整、后得知结束的 HTTP/3 执行；旧的事实提取为何误判 |
| `theories/TRDesync.v` | SD-2.0-X：按行为定义的独立失步 `D(e)`；HTTP/1.1 连接上与核心等价 |
| `theories/TRPledge.v` | SD-2.0-X：读取方已形成的边界承诺；加上它后核心与失步仍等价，只看事件不能判断 |
| `theories/TRDesyncVia.v` | SD-2.0-X：经过代理的失步与核心，不限定版本 |
| `theories/TRKindEx.v` | SD-2.0-X：两侧都是 HTTP/1.1 的代理，修订核心与承诺同时采用时与失步等价；由临时响应制成最终响应、空闲 408 两条执行 |
| `theories/TRDesyncThree.v` | SD-2.0-X：HTTP/3 连接上的行为与失步；帧切分不同、响应先于请求两条执行 |
| `theories/TRExact3.v` | SD-2.0-X：HTTP/3 连接上核心成立当且仅当没有失步 |
| `theories/TRDesyncPair.v` | SD-2.0-X：两侧各为 HTTP/1.1 或 HTTP/3 的代理，核心与失步等价 |
| `theories/TRShape.v` | SD-2.0-X：响应来源作为参数时，HTTP/1.1 连接的核心与失步等价，含边界承诺 |
| `theories/TRMade.v` | SD-2.0-X：来源取自生成事件；任意次序作答时核心与失步等价，按次序时新旧提取相同，来源随执行延长不变 |
| `theories/TRMadeVia.v` | SD-2.0-X：代理后面任意次序作答的服务端；PH-42 出现在代理后面 |
| `theories/TRBreach.v` | SD2-F52：核心的具体违反；HTTP/1.1 单条连接上与具体失步互相构造 |
| `theories/TRBreach3.v` | SD2-F52：HTTP/3 单条连接上具体违反与具体失步互相构造 |
| `theories/TRBreachVia.v` | SD2-F52：经过代理时具体违反与具体失步互相构造 |
| `theories/TRBreachPair.v` | SD2-F52：两侧各为 HTTP/1.1 或 HTTP/3 的代理执行 |
| `theories/TRWay3.v` | SD2-F53：HTTP/3 三项前提逐项移除的反例与更基础的推导；核心与失步都不反映的执行 |
| `theories/TRFreeTwo.v` | SD2-F46：HTTP/2 连接上两端各自认定帧与归流时，核心与失步等价 |
| `theories/TRFreeRun.v` | SD2-F46：HF-X 的 HTTP/2 单条连接执行；归流错误、部分内容归错、帧切分不同的见证 |
| `theories/TRUnits.v` | SD2-F54：无来源消费作为报文实例失步；由 `k_stray` 识别，不增加核心条件 |
| `theories/TRUnits1.v` | SD2-F54：HTTP/1.1 连接上客户端读到的内容都有来源 |
| `theories/TRUnits2.v` | SD2-F54：HTTP/2 上的无来源消费；不可修复；归流错误不属于这一类 |
| `theories/TRUnits3.v` | SD2-F54：HTTP/3 上的无来源消费；不可修复；内容读错而单位相同时判定不变 |
| `theories/TRMade3.v` | SD-2.1-A：HTTP/3 上带生成来源与客户端使用的执行；增强提取与冻结核心、冻结失步定义的等价；新旧提取一致的充分条件 |
| `theories/TRMade3Ex.v` | SD-2.1-A：来源与使用的十条执行及其裁决，冻结提取的漏判与误判见证 |
| `theories/TRSpots.v` | SD-2.1-B：把逐八位组的来源与使用附加到任意连接的事实上，冻结核心与冻结失步定义的等价（与协议版本无关） |
| `theories/TRMade2.v` | SD-2.1-B：HTTP/2 上带生成来源与客户端使用的执行；与冻结核心、冻结失步定义的等价；同一连接的两种归属；流身份与来源、使用的关系；新旧提取一致的充分条件 |
| `theories/TRTurn2.v` | SD-2.1-B：HTTP/2 上按规则运行的服务器，不会在读到请求之前作答 |
| `theories/TRMade2Ex.v` | SD-2.1-B：HTTP/2 上来源与使用的十条执行及其裁决，两条真实帧格式的双流连接 |
| `theories/TRMade1.v` | SD-2.1-B：HTTP/1.1 上逐八位组的生成来源与客户端使用；与冻结核心、冻结失步定义的等价；新旧提取一致的充分条件 |
| `theories/TRRelay.v` | SD-2.1-B：代理逐八位组的取材，与协议版本无关；核心与失步等价、来源链、授权复用、按响应起点判断何时足够 |
| `theories/TRSides.v` | SD-2.1-B：HTTP/1.1、HTTP/2、HTTP/3 的带来源执行，作为代理的任一侧 |
| `theories/TRPass.v` | SD-2.1-B：HF 的 HTTP/1.1 代理执行加上来源与取材；实现方要证明的义务 |
| `theories/TRPassEx.v` | SD-2.1-B：每条连接事件相同的六种代理执行及其裁决 |
| `theories/TRLink.v` | SD-2.1-C：任意两种连接之间带来源与取材的代理执行；核心与失步等价、来源完整性、前缀保持 |
| `theories/TRLinks.v` | SD-2.1-C：HTTP/1.1、HTTP/2、HTTP/3 作为 `TRLink` 的连接，九种组合 |
| `theories/TRLinkEx.v` | SD-2.1-C：七种代理执行及其裁决，对任意两种连接构造 |
| `theories/TRLinkNine.v` | SD-2.1-C：三种版本的样本连接，九种组合上的七种执行 |
| `theories/TRLinkOld.v` | SD-2.1-C：与冻结的 SD 2.0 裁决相同的条件 |
| `theories/TRLinkOldEx.v` | SD-2.1-C：九种组合上满足该条件的执行（SD21-F06） |
| `theories/TRLinkHist.v` | SD-2.1-C：历史失步与对照加上来源之后的裁决 |
| `theories/TRLinkFree.v` | SD-2.1-C：采用其他规则的 HTTP/1.1 作为代理的一侧 |
| `theories/TRLinkNeed.v` | SD-2.1-C：五项核心各自的必要性，带逐八位组来源 |
| `theories/TRLinkDuty.v` | SD-2.1-C：实现方的义务，按区间登记来源，授权作为输入 |
| `theories/TRUnitsPair.v` | SD2-F54：经过代理时的无来源消费；HTTP/1.1 与 HTTP/3 的四种组合；代理自己的请求为见证 |
| `theories/TRBreachCore.v` | 任意两侧的代理执行：核心成立当且仅当没有失步，不要求响应都有对应请求 |
| `theories/TRFreeSide.v` | SD2-F46：两端各自认定帧与归流的 HTTP/2，作为代理的下游与上游 |
| `theories/TRFreePair.v` | SD2-F46：HTTP/1.1、HTTP/2、HTTP/3 的九种组合，含无来源消费 |
| `theories/TRFreeOver.v` | SD2-F46：代理把上游响应读在另一条流上并交给客户端的完整执行 |
| `theories/TRPrefix.v` | SD-2.0-X：执行继续时事实原样保留，违反与失步一经出现就保持，九种组合 |
| `theories/TRMoved.v` | SD-2.0-X：消息声明不超出已写出或已读入的八位组，响应来源对应当时读到的内容 |
| `theories/TRAhead3.v` | SD2-F53：响应先于请求时，仅生成或到达不算失步，首次使用时核心与 D 同时识别 |
| `theories/TRCrossOnly.v` | SD-2.0-X：只违反 `k_cross` 的可达代理执行，以及连接事件相同的正确对照 |
| `theories/TRSettled.v` | SD2-F29：服务端作答时的方法，只取自它自己此前的事件 |
| `theories/TRBind.v` | SD2-F28、F29：服务端何时受后续内容与终点的约束 |
| `theories/TRBindEx.v` | SD2-F29：空内容、以关闭定界的响应，以及 HEAD 与零长度响应的登记时机 |
| `theories/TRWrong.v` | SD-2.0-VII：HTTP/1.1 上错误归属必为事实失步，不要求 `Placed` |
| `theories/QAFrame.v` | QA-I：HF-X 的连接上两端对请求边界的看法必然相同；读错边界的执行没有对应的 HF-X 历史 |
| `theories/QAFinal.v` | QA-I：每个请求至多生成一条最终响应，是 HF-X 执行的定理 |
| `theories/QAStage.v` | QA-I：到达、读头、正文读取与作答各在哪一层丢失；已到达不能当作已消费 |
| `theories/QACross.v` | QA-I：代理取错响应的几次执行，写出零个、一个或全部八位组 |
| `theories/QABlind.v` | QA-I：两跳观察不区分写出了多少；没有判定能等价于错误交付；`Viol` 过早且可撤销 |
| `theories/QASound.v` | QA-I：独立陈述的错误交付 `Misdelivered`；观察判为 Safe 时，任意执行此刻与此前都没有错误交付 |
| `theories/QASync.v` | QA-I：首轮两跳域上 `Sync2` 的六项由执行决定，其中五项恒成立 |
| `theories/QARead.v` | QA-II-A：以请求读取规则为参数的连接执行；取 HF 的规则时与 HF-X 的执行双向相同 |
| `theories/QAKeep.v` | QA-II-A：对任意读取规则成立的性质：八位组来源、因果次序、消息身份、至多一条最终响应 |
| `theories/QADiffer.v` | QA-II-A：长度取错的抽象规则，出现 HF-X 没有的边界偏差；与 `TRCut` 对照 |
| `theories/QAPair.v` | QA-II-B：上下游各以一个读取规则为参数的代理执行；取标准规则时与 `HFXProxy.PRun` 相同；局部投影与来源登记 |
| `theories/QABound.v` | QA-II-B：只用事件与区间陈述的请求边界事实；观察的充分性；错误不会消失 |
| `theories/QATold.v` | QA-II-B：边界事实与 SD-2.0 的 `Boundary` 等价，任意多条连接，不经过 `TRCut` |
| `theories/QAPairEx.v` | QA-II-B：下游、上游与双方偏差的组合执行；观察不包含什么 |
| `theories/QARefuse.v` | QA-III：拒绝请求的两种记法何时结论相同；标准规则下总是相同，放宽规则后的反例 |
| `theories/QARecv.v` | QA-III：响应的读取规则作为参数；标准时与原执行相同，读错响应结束时 `TREnd.BadEnd` 成立 |
| `theories/QAPace.v` | QA-III：服务端在一个请求中间检查与消费到哪里；擦去后就是原执行 |
| `theories/TRKinds.v` | SD-TR-V：由 HCC-X v0.2 派生的三类冲突（失步、完整性、证据不足）及其可靠性 |
| `theories/TRJointHcc.v` | SD-TR-V：两跳域上 HCC-X v0.2 的 Safe、Viol 与联合参考机一致；`Assoc` 的独立解释 |
| `theories/TRConsumeHcc.v` | SD-TR（收入 SD-II）：`Intact` 与 HCC-X 观察上 `HIntact` 一致，`brc` 不是封闭依据，RT 上源站关闭即封闭 |
| `theories/SOEarly.v` | SD-II-O 第二轮 O-O1-6：提前响应的独立事件 `EvEarly` 在 HF 见证上的检查（`early_event`、`early_close_event`），`R1_drop` 仍为 `EvQuiet`（`drop_quiet`） |
| `theories/SDConsolidate.v` | 核心定义收敛：H1 读方排他与 K3 ⇔ `BoundaryViolation`、只有内容失败的严格包含反例、`Exclusive` 的可导出性与三个层次的最小集合、原始/规范化/语义三级字段等价；见 `docs/smuggling-core-v19.md` |
| `theories/SDChainInt.v` | `HopSpec` 授权改写接入 H2/H3 联合执行（`chain_spec`、`EConf`）、链级完整性 `ChainIntegrity3` 及其与局部、端到端条件的关系；见 `docs/smuggling-core-v19.md` |
| `theories/SDCore.v` | 任意有限链上的走私 `ChainSmuggling` 与 `ChainBoundary`、与 K3 和组合定理的关系、链级完整性加生命周期 `ChainIntegrityFull` 及两者互不蕴含的反例；见 `docs/smuggling-core-v1.md` |
| `theories/SDCoreJoint.v` | H2/H3 联合执行的统一定理：同一运行上 `ChainIntegrityFull` 与无链级走私，及两个非空实例 |
| `scripts/sd-core.py` | 检查 `docs/smuggling-core-v1.md` 的 v1.0 稳定接口（全部冻结、指纹一致）和核心定理清单（由 `check-sd.sh` 调用） |
| `theories/DADefs.v` | 请求走私定义的独立替代定义（DA02–DA06）：来源真实性、授权唯一性、逐单元授权、事件匹配、资源消费，只用共享载体，不用 SD 定义；见 `docs/da-independence-v1.md` |
| `theories/DACompare.v` | 替代定义与 SD v1.0 的比较（DA07–DA09）：双向蕴含、精确前提（必要与充分）、区分反例、良构 H1 上的一致性 |
| `scripts/check-da.sh` | DA 分支检查：结论闭合，替代定义的闭包不含 SD 定义（`scripts/da-indep.py`） |
| `theories/PFTrace.v`、`PFLogic.v` | 证明与证伪（PF01–PF03）：抽象系统与轨迹语义、`Safe` 与 `Violation` 及其互斥；非构造原则（LEM、DNE、MP、LPO 等）的定义，只作显式前提；见 `docs/pf-v1.md` |
| `theories/PFDual.v` | PF04：安全与违反的逻辑对偶，每个方向所需的原则（逐实例条件与全称校准：DNE、LEM、MP、LPO、WLEM） |
| `theories/PFProof.v` | PF05：证明失败、不可证明、语义为假、否定可证明的区分与重合条件 |
| `theories/PFDecide.v` | PF06–PF08：判定器的可靠性、完备性、与语义真值的等价；有限轨迹与有界观察上的可判定性，全族判定器的代价（LPO/WLPO） |
| `theories/PFVerdict.v` | PF09：三值验证结果，Unknown 不蕴含不安全 |
| `theories/PFOblig.v` | PF11：世界框架、证明路线、证明义务、部分证明状态与障碍标签；见 `docs/pf-v2.md` |
| `theories/PFRoute.v` | PF12–PF17：分解可靠性、充分与必要条件、部分证明、剩余义务、替代路线，四类障碍的语义刻画 |
| `theories/PFInfo.v` | PF18–PF19：部分证明的信息偏序与单调性，压缩为三值结果的信息丢失 |
| `theories/PFCons.v` | PF21–PF29：证据状态的可满足性与一致性、空真蕴含、非空保证、有效性桥、证据合并与联合一致、保持一致的信息增长、条件性保证；三级保证（Safe、¬Safe、Violation）；见 `docs/pf-v3.md` |
| `theories/PFExpress.v` | PF-F03：精确表达与单向性质保持的区别；见 `docs/pf-v5.md` 第 6 节 |
| `theories/ProfileAssure.v` | PF41–PF49：Profile 理论与 PF 的连接模块（接受语言与解析层的系统、`Upper` 与覆盖、观察一致性、合同证据、候选集合的三个条件、证据合并与单调性、保证边界）；PF 文件不依赖它；见 `docs/pf-v5.md` |
| `theories/PFAssure.v` | PF51–PF59：证明保证的统一表示（主张、证据方式、假设种类与剩余义务、范围与非空、依赖、串联与并联组合、证据偏序与工程等级、可信基四层、单调性、报告）；只依赖 Stdlib；见 `docs/pf-v6.md` |
| `theories/AssureMatrix.v` | PF60：连接模块，把 `docs/assurance.md` 的四层、S/M/I/V/C/R 矩阵和三条已有配对定理写成 `PFAssure` 的主张与报告，不修改原定理；PF 文件不依赖它；见 `docs/pf-v6.md` 第 8 节 |
| `theories/PFCert.v` | PF-F06、PF61–PF62：派生历史与证书（`DerivedOK` 由有效历史推出）、三种事实来源、规范充分性；只依赖 Stdlib 与 `PFAssure`；见 `docs/pf-v7.md` |
| `theories/AssureAudit.v` | PF63–PF70：连接模块，用 `PFAssure`、`PFCert` 审计规约核心、Profile、函数模型、C 层证明、组合、SD 六类语义层的代表定理，与 assurance 等级对照，综合摘要；不修改原定理；见 `docs/pf-v7.md` |
| `theories/PFEvidence.v` | PF71–PF74：证据状态（Established / Assumed / Supported / Open）、精化强度、三值非空状态、整合后的报告；只依赖 PF 文件；见 `docs/pf-v8.md` |
| `theories/PFUnify.v` | PF75、PF76、PF80：统一安全保证定理（复用 PFCert、PFTransfer）、部分保证定理（连到 PF-II 的路线）、五维可信基与分离；见 `docs/pf-v8.md` |
| `theories/PFClosure.v` | PF79：研究问题的闭合，每个问题一条推论，只组合已有定理；见 `docs/pf-v8.md` 第 9 节 |
| `theories/PFTransfer.v` | PF31–PF39：具体与抽象语义、观察映射、覆盖与欠近似、性质保持、安全与违反的迁移、假设迁移、条件性保证与非空性的迁移、多层组合；见 `docs/pf-v4.md` |
| `theories/ILCore.v` | IL01–IL06、IL08–IL10：接收者族、Weak/Strong/Persistent 三层互操作语言、兼容性与包含、最大与极大、唯一性、空真边界、族反单调性与 Galois 连接、接入 `Refine.compose` 与实例；见 `docs/il-v1.md` |
| `theories/ILWitness.v` | IL07：抽象接收者上的严格性与空真见证（三层严格、后缀量化、接受不等于一致、Weak 不是可用性、非良构族、极大非最大）；见 `docs/il-v1.md` |
| `theories/ILCode.v` | IL11–IL20 抽象部分：码性质（一致、非空、前缀、唯一可解码）、解码器的三层语义、实现的必要条件、唯一可解码的两条证明、层分离与前提必要性见证、三个层次的可实现性构造与刻画；不依赖 HTTP；见 `docs/il-v2.md` |
| `theories/ILByte.v` | IL11–IL17 的 HTTP 实例：接收者即解码器，Persistent IL 的前缀码与唯一可解码、Strong/Weak 的 HTTP 见证、写出器写出的码性质；见 `docs/il-v2.md` |
| `theories/ILOnline.v` | IL21–IL30：在线解码器（NeedMore/Commit/Reject）、按块与逐字节执行、分块不变性与输出单调性、零前瞻的在线可实现性、由码表与有限前缀码构造在线解码器、在线到离线的桥接与刻画；只依赖 `ILCode`；见 `docs/il-v3.md` |
| `theories/ILFinite.v` | IL31–IL40：在线解码器给出精确码表、任意语言的在线刻画、可达状态与有限状态、有限构造的缓存不变式与上界、状态上界与 `Fin.t` 载体的解码器、即时拒绝、识别/帧/观察/存储的分离见证、资源刻画汇总；只依赖 `ILCode`、`ILOnline`；见 `docs/il-v4.md` |
| `theories/ILResidual.v` | IL41–IL50：活前缀、带观察的剩余与剩余等价、转移同余、同状态 ⇒ 剩余等价、任意正确解码器的状态下界、剩余表构造与最小性、IL39 的重推与 `{00, 10}` 状态压缩实例、有限状态可实现性的必要与充分条件；只依赖 `ILCode`、`ILOnline`、`ILFinite`；见 `docs/il-v5.md` |
| `theories/ILCompute.v` | IL51–IL60：有限字母表（含字节）、首次提交前可达状态的缩短、由有限状态解码器构造剩余表、有限字母表上有限状态 ⇔ 剩余表、离线下闭与离线/在线分离、即时拒绝模型与刻画、可实现性层次汇总；只依赖 `ILCode` 到 `ILResidual`；见 `docs/il-v6.md` |
| `theories/ILProfile.v` | IL61–IL70：`be_spec` 在 profile 序上的接受单调性、三层的传播方向、Persistent/Strong 归约到 `strict`、Weak 归约到 `lenient` 及反例、后缀稳定性与量化消除、`ilp_dec` 判定；导入 `Spec`、`Mono`、`Main`、`Prefix`、`ReqFwd`、`ILCore`；见 `docs/il-v7.md` |
| `theories/ILSender.v` | IL71–IL80：语言投影、观测等价与三层 IL 的不变性、发送方饱和 `Sat`、对象层严格性（块长写出器、字段切分）与局部写出条件、投影桥、`Sat qw_ok ⊊ ILp fam_spec` 的字节层见证、规范 Content-Length 与 chunked 片段上的精确刻画 |
| `theories/ILSyntax.v` | IL81–IL90：声明式观察请求语言 `ObsReq` 与 strict 接受的桥、`ILp fam_spec` 的声明式充要条件、可表示语言的区分、独立发送方字节语法 `SendBO`（含块长一致性）、可靠性与构造性重建、`Sat qw_ok` 的刻画、声明式层的包含证明 |
| `theories/ILRecv.v` | IL91–IL100：独立接收语法（语法树 `rtree`、合法性 `RValid`）、可靠性与完备性 `RecvBO = ObsReq`、无歧义、规范性子句与 `SendBO = RecvBO ∩ Canonical`、缺口的七类穷尽独立分解与逐类见证、`recv_closure` |
| `theories/ILDecode.v` | IL101–IL110：树检查器的完备性、语法树恢复 `decode_tree` 及其可靠性与完备性、接收与发送语言（含 `qw_ok`）的精确码表、码性质、在线可实现性、`decode_closure` |
| `theories/ILResource.v` | IL111–IL120：边界与完整观察两种资源模型、规范写出族 `wl`、分帧状态下界与无界不可有限状态、完整观察的 `256ⁿ` 状态与 `8n` 比特下界、五个 HTTP 语言中的迁移、`resource_closure` |
| `theories/ILDecide.v` | IL151–IL160：构造逻辑审计、写出的头部总会结束、等待分类、Content-Length 等待可延伸、`dom_len` 上的精确判定、组合、正负证书、`ilw_dec_cert` 判定定理、`decide_closure` |
| `theories/ILExec.v` | IL161–IL170：IL 与 ES 的接口审计、`pkeep`/`pclose` 投影、写出与观察桥、Strong ⇒ `AccAll`、ES 合同 ⇔ Persistent 兼容 + 稳定、忠实 ⇔ Weak + `CloseOK`、`CompTrace` 与 O2 重试结论的保持、关闭语义、假设审计、`exec_closure` |
| `theories/ILSD.v` | IL171–IL180：三种边界、`me_rem`、Persistent + 稳定 ⇒ `MsgFaithful`/`MsgStable`、执行级 `ProvFree` 与无 `BoundaryViolation`、三层比较、RFC 实例、`e2e_recv`、完整性边界、`sd_closure` |
| `theories/ILConsolidate.v` | IL-F01：IL v1.0 统一入口，28 条主定理陈述（每条以已有结论为证明），主定理 `il_e2e_recv`、`il_e2e_send` |
| `theories/ILPending.v` | IL141–IL150：`ONeedMore` 与 `More`、fuel 充分性、以 `Req` 定义的接受语言与语义等待、等待的完备性、`conn_doomed` 与 `LiveP lenient` 的否定、写出上的判定归约、`conn_b` 与 `ilw_b` 判定桥、`pending_closure` |
| `theories/ILWeak.v` | IL131–IL140：抽象三值解码器与四个性质、前缀闭包、可延伸/不可延伸/注定失败、Weak 的刻画（`ilw_pers_or_doomed`、`ilw_cases`）、以不可延伸性判定为参数的 `ilw_b`、四个抽象分离、`weak_closure` |
| `theories/ILRepr.v` | IL121–IL130：`qwrite` 的有限表示 `frep`、`Repr ⇔ FRepr`、表示上界、`repr_b` 判定、`ILp fam_spec` 的精确码表与在线实现（不可有限状态）、`x_inc` 的可表示性、可表示语言中的可达性分类、`repr_closure` |
| `scripts/check-pf.sh` | PF 分支检查：结论闭合、不引入经典库、只依赖 PF 文件、`docs/pf-v1.md` 到 `docs/pf-v8.md` 引用的名字存在；也检查连接模块 `ProfileAssure.v`、`AssureMatrix.v`、`AssureAudit.v` |
| `scripts/check-il.sh` | IL 分支检查：结论闭合（不依赖公理与外延性）、SD v1.0 冻结不变、`docs/il-v1.md` 到 `docs/il-v19.md` 与 IL 总结引用的名字存在、IL v1.0 冻结不变（`il-freeze.py`） |
| `scripts/check-inv.sh` | INV 分支检查：结论闭合、`INVCore` 只依赖 Stdlib、`INVCompose`、`INVEvent` 只依赖 `INVCore`、`INVChain` 只依赖 `INVCore` 与 `INVEvent`、`INVInterval` 只依赖 `INVCore`、`INVEvent`、`INVChain` 与 `SDGeneric`、节假设不出现不变量或模拟、`INVOblig` 只依赖 `INVCore`、`INVEvent`、`INVChain`、`INVJoint` 只依赖 `INVCore` 与 `INVOblig`、`docs/inv-v1.md` 到 `docs/inv-v24.md` 与 `docs/inv-final.md` 引用的名字存在、INV v1.0 冻结不变（`es-freeze.py --set inv`） |
| `scripts/check-es.sh` | ES 分支检查：`theories/ES*.v` 无 `Admitted` 与公理、每条结论 `Print Assumptions` 闭合、SD v1.0 冻结不变、ES v1.0 冻结不变（`es-freeze.py`）、`docs/execution-semantics-v1.md` 到 `-v35.md` 与 `docs/es-final.md` 引用的名字存在 |
| `scripts/es-freeze.py`、`docs/es-v1-freeze.txt`、`docs/inv-v1-freeze.txt`、`docs/es-final.md`、`docs/inv-final.md` | ES-F08、INV-F05（ES v1.0、INV v1.0 — Frozen）：核心定义（`Print`）与主要定理陈述（`Check`，不含证明）沿 ES、INV 定义传递展开后的文本及其 SHA-256（`--write` 生成，`--check` 由 `check-es.sh`、`check-inv.sh` 运行）；最终总结、审计与开放问题登记 |
| `theories/IPIntent.v` | 意图保持（IP02–IP04）：解释 `Sem`、观察者 `Observer`、观察到的意义 `Seen`、跨消息空间的意图等价 `IEq` 与包含 `ISub`；见 `docs/ip-v1.md` |
| `theories/IPPreserve.v` | IP05–IP06：精确、可靠、完备三种保持，函数与部分函数（显式拒绝）版本，带守卫的 `IPAccept`，退化情形，恒等转换 |
| `theories/IPCompose.v` | IP07：顺序组合，中间解释一致与值域条件，及其必要性反例 |
| `theories/IPRefine.v` | IP08：观察者精化与保持的单调性、逆命题反例、精化序即保持序、交观察者、退化观察者的刻画 |
| `theories/IPRelate.v` | IP09：意图等价与原始相等、规范化相等、字段语义的蕴含条件与反例 |
| `theories/IPBridge.v` | IP01、IP09：SD 策略作为观察者；`EPol` 是 IP 可靠性；`CommitSemIntegrity` = 边界部分 ∧ IP 内容保持，边界部分不是 IP 性质。依赖 SD 的两个 IP 桥接文件之一 |
| `theories/IPInstance.v` | IP10：小型跨协议模型上各核心定义的成立与不成立实例 |
| `theories/IPJoint.v` | IP11–IP13：联合观察及其投影、联合保持 ⇔ 交观察者保持、联合推出逐项、独立性、去相关化、关联丢失定理；见 `docs/ip-v2.md` |
| `theories/IPRect.v` | IP14–IP16：矩形闭包、矩形极大性、两侧矩形下的提升、单侧矩形（单向包含）与单侧细/无歧义（精确提升）；运行例 `sshape` |
| `theories/IPLift.v` | IP17–IP18：条件格与严格性、提升 ⇔ 细的充要条件及其转换形式、独立性必要的反例 |
| `theories/IPFamily.v` | IP19：有限观察者族、族矩形下的提升、三比特奇偶例（两两保持不推出整体保持） |
| `theories/IPInstance2.v` | IP20：关系读法（R ⊆ A×B 被投影唯一决定 ⇔ 细）、退化情形、非空实例汇总 |
| `theories/IPFLift.v` | IP21–IP27：有限族提升 `FLifts`、整体与两两独立、「至多一个维度有歧义」的三种形式、两两细 ⇒ 族提升、必要性、充要条件 `flifts_iff`、二元退化；见 `docs/ip-v3.md` |
| `theories/IPFDep.v` | IP28：非独立观察者的边界：分裂独立 = 整体独立、XOR 族（两两独立不够）、重复与冗余成员 |
| `theories/IPInstance3.v` | IP29：三比特族上的实例、奇偶不两两细、空族与单元素族等退化情形、非空实例汇总 |
| `theories/IPAsym.v` | IP31–IP34：四种非对称提升（源侧/目标侧、可靠/完备）、族去关联 `fdec`、族矩形 ⇒ 可靠性提升、整体独立下的必要性与充要条件、二元一致；见 `docs/ip-v4.md` |
| `theories/IPRelRect.v` | IP35–IP36：相对矩形闭包 `FRelRect` 与带约束的 `FRelRectV`、可靠性提升 ⇔ 相对矩形（无前提）、与族矩形、细、精确提升的关系 |
| `theories/IPDual.v` | IP37–IP38：目标侧完备 ⇔ 相对矩形、源侧完备 ⇔ 无逃逸及其退化定理、精确提升与可靠/完备提升的关系 |
| `theories/IPInstance4.v` | IP39–IP40：XOR、重复成员、空解释、空族、奇偶、钉住例、约束 V 的严格分离实例；总表与非空实例 |
| `theories/IPSat.v` | IP41：约束 V 的饱和 `SatV`；相对闭包与可靠性提升只依赖 V 的联合饱和；见 `docs/ip-v5.md` |
| `theories/IPAuth.v` | IP42–IP46：受保护族与可改写族、授权关系（`AFixes`、`AResp`）、授权可靠/完备/精确及转换形式、`APres`、恒等与退化授权、受保护维度保持 |
| `theories/IPAuthJoint.v` | IP47：逐字段与联合授权、关联丢失反例、逐字段授权提升 ⇔ 族矩形 |
| `theories/IPAuthComp.v` | IP48：授权的关系复合、单一策略与传递性、中间消息的两种读法 |
| `theories/IPAuthBridge.v` | IP49：SD 的 `Conforms`、`seq`、`EConf` 的 IP 表述；依赖 SD 的两个 IP 桥接文件之一 |
| `theories/IPInstance5.v` | IP50：授权保证的严格分离、授权精确的关系可以一对多与多对一（执行层面见 `IPSeqAuth.v`）、退化情形、非空实例 |
| `theories/IPSeq.v` | IP52–IP55：出现位置、序列解释 `SemAt`、归属关系、来源存在/唯一/排他/覆盖与保序、独立性、构造性计数定理；见 `docs/ip-v6.md` |
| `theories/IPSeqAuth.v` | IP56–IP57：沿实际归属的授权内容、共享见证与分离见证、内容授权与消息数量互不蕴含（一次执行） |
| `theories/IPSeqCount.v` | IP58：来源函数、四个来源性质 ⇔ 位置双射（互逆有界函数）、m = n |
| `theories/IPSeqOrder.v` | IP59：身份保持 `IdPres`、双射且保序 ⇒ 恒等、内容序列相等与身份保持的分离（重复内容、重排、丢弃、重复输出） |
| `theories/IPSeqBridge.v` | IP60：诱导关系、关系层 = 逐对性质、数量/双射/身份不可由关系表达、`CommitSemIntegrity` 形状的抽象镜像 |
| `theories/IPInstance6.v` | IP60：IP50 关系的执行实现、退化情形、非空实例 |
| `theories/IPOrigin3.v` | IP62、IP66：三元归属（源位置、中间标识、最终位置）与二元投影；双重唯一 = 投影唯一 ∧ 写方唯一；投影损失；共享见证存在性；见 `docs/ip-v7.md` |
| `theories/IPSeqCSI.v` | IP63、IP67、IP68：内容作为部分映射；`SeqCSIPlus`（`CommitSemIntegrity` 的抽象对应）、`SeqRI`；二元化与列表形式 |
| `theories/IPSeqIntent.v` | IP69：带身份的意图解释、带身份诱导关系、身份部分由归属给出的授权；`SeqRI` = 授权可靠性 ∧ 部分单射；唯一与排他不是保持性质 |
| `theories/IPSDBridge.v` | IP61–IP69 桥接：由 SD 构造 `Origin3`；`E2EOrigin`、`E2EExclusive`、`CommitSemIntegrity`、`RequestIntegrity` 与 IP 归属性质的正式对应（只导入 SD，不修改） |
| `theories/IPInstance7.v` | IP70 桥接：小跳 `Hdup`、`H0u`；投影损失、`Exclusive` 不可表达、各前提与合取项的最小性反例、非空实例 |
| `theories/IPAttrComp.v` | IP72、IP73、IP79：二元归属复合 `acomp`；结合律与有界恒等律；逐性质封闭条件与反例；复合对每段的反推；见 `docs/ip-v8.md` |
| `theories/IPPathN.v` | IP74、IP80：n 重复合 `acompN`、位置路径、三元路径 `Path3`、端到端三元归属 `E3`；n 跳封闭；三层唯一与路径投影损失 |
| `theories/IPSeqRIComp.v` | IP76、IP78–IP80：`mcomp` 与实际中间见证 `PairsInVia`；`SeqRI` 组合与中间内容一致性条件；`ListRI`；带身份意图形式的组合；局部与全局；n 跳 |
| `theories/IPMultiBridge.v` | IP75、IP77–IP79 桥接：`SDTransMulti.Path`、`srcN`、`E2EOriginR`、`E2EExclusiveR` 与 IP 多跳归属的对应；逐跳 `RequestIntegrity` 的组合；`HopSpec` 的三个层次（只导入 SD，不修改） |
| `theories/IPInstance8.v` | IP80 桥接：SDTransMulti 三跳模型上的非空组合；中间跳非 `WellAnchored` 的写方丢失；`srcN` 需要忠实属主函数 |
| `theories/IPLinear.v` | IP82–IP84、IP86：资源敏感（单射见证）的授权可靠性 `LinearSound`、意图形式 `IdLSound`；与 `IdASound`、`OExcl`、`OUnique`、`DstIn` 的精确关系与陷阱；子归属刻画；完备、精确与 `Bij`、`IdPres`；见 `docs/ip-v9.md` |
| `theories/IPLinearComp.v` | IP87：线性可靠、完备、精确的顺序组合；中间一致性条件；逆命题反例；n 段 |
| `theories/IPMultiset.v` | IP88：计数定义的多重集包含；= 忘掉归属的线性可靠；置换 = 全关系上的精确；多重集不表达消息身份 |
| `theories/IPLinearBridge.v` | IP85、IP89 桥接：`RequestIntegrity ⇔ LinearSound`（`WellAnchored`、长度）；不要 `WellAnchored` 时 ⇔ 锚点匹配 ∧ 双重唯一 ∧ `LinearSound`；锚点与写方出现作资源 |
| `theories/IPInstance9.v` | IP90 桥接：SD 上的陷阱、`ri_linear` 前提极小性、三分解各部分的必要性、写方出现的反例、非空实例 |
| `theories/IPH23Bridge.v` | IP92–IP98 桥接：`RequestIntegrity`/`ChainIntegrity3` ⇒ 实际归属上的 `LinearSound`（不需 `WellAnchored`）；`ChainIntegrity3` 的精确分解；复合来源映射的归属 = 两段归属的复合；主线 H2/H3→H1 联合执行的两个实例、计数、排他、单一见证；见 `docs/ip-v10.md` |
| `theories/IPH23Instance.v` | IP99–IP100 桥接：主线 SD140 两个具体执行上的非空单射匹配；通用桥接两个条件的反例 |
| `theories/IPFieldObs.v` | IP101–IP103、IP105、IP109 桥接：请求各分量的投影观察者；`Preserve k` = 方法、目标、正文与保留名字规范化值的观察者之交（按名字索引，不假设有限）；`Preserve` 看不到的分量的见证；`req_sim` = 有序投影的核；见 `docs/ip-v11.md` |
| `theories/IPFieldAudit.v` | IP104–IP107、IP110 桥接：`ngx_spec` 逐项保证、`mid_spec`/`sim_spec` 的刻画、三个规约的 `AFixes` 判定、具体 nginx 组合策略下的最终保证（复用 `SDChainInt.chain_final_auth`）、成帧缺口、两个下游规约的必要性 |
| `theories/IPFieldChain.v` | IP108 桥接：H2/H3→H1 联合执行上共享来源与解码见证的联合字段保证，两个非空实例 |
| `theories/IPXComp.v` | IP111–IP115、IP112 桥接：`chain_spec` 与 `chain_conforms` 的依赖审计；逐跳 `Conforms` 的精确组合 `XEConf` 与 `PairsInVia` 的连接；对 `chain_spec` 的保守性与严格性；成帧不变量 `FrameOK` 及其前提的反例；见 `docs/ip-v12.md` |
| `theories/IPXJoint.v` | IP115–IP117 桥接：主线 H2/H3 联合执行在相同前提下满足精确策略；共享见证上的字段保证加精确组合与成帧一致性 |
| `theories/IPXUnify.v` | IP118–IP119 桥接：各类保证的关系；IP 与主线 `ChainIntegrity3` 的统一定理与两个非空实例 |
| `scripts/check-ip.sh` | IP 分支检查：结论闭合、不引入经典库与外延库、除桥接白名单（`IPBridge.v`、`IPAuthBridge.v`、`IPSDBridge.v`、`IPInstance7.v`、`IPMultiBridge.v`、`IPInstance8.v`、`IPLinearBridge.v`、`IPInstance9.v`、`IPH23Bridge.v`、`IPH23Instance.v`、`IPFieldObs.v`、`IPFieldAudit.v`、`IPFieldChain.v`、`IPXComp.v`、`IPXJoint.v`、`IPXUnify.v`）外只依赖 IP 文件、`docs/ip-v1.md` 到 `docs/ip-v12.md` 引用的名字存在；IP v1.0 冻结检查（调用 `scripts/ip-freeze.py`）；`docs/intent-preservation-summary.md` 引用的 `theories/` 中名字（含 SD 与主线）存在 |
| `theories/PSDefs.v` | PS03、PS07、PS09：与协议无关的读方之间的四种差异（接受差异、边界歧义、语义差异、流解析差异）、共同接受唯一性及其判据与必要性、单请求唯一 / 流可比 / 完整一致的强弱与反例；见 `docs/ps-v1.md` |
| `theories/PSH1.v` | PS07、PS08、PS10：HTTP/1.1 实例（每个 profile 在 `lenient` 之下）、非空性见证、条件分帧定理 `ps1_conditional_framing` 与覆盖前提的非平凡性 |
| `scripts/check-ps.sh` | PS 分支检查：`theories/PS*.v` 无 `Admitted` 与公理，每条结论 `Print Assumptions` 闭合；PS-II 与 PS-III 冻结不变（`ps-freeze.py`、`ps-freeze.py --set iii`）；报告中的 `ps-count` 计数与源码一致 |
| `scripts/ps-freeze.py`、`docs/ps-ii-freeze.txt`、`docs/ps-ii.md` | PS-II-F05（PS-II — Frozen）：62 个核心定义（`Print`）与 95 条核心定理陈述（`Check`，不含证明）沿 PS 定义传递展开后的 SHA-256（`--write` 生成，`--check` 由 `check-ps.sh` 运行） |
| `docs/ps-iii-freeze.txt`、`docs/ps-iii.md` | PS-III-F07（PS-III — Frozen）：63 个核心定义与 95 条核心定理陈述（`ps-freeze.py --set iii`）沿 PS 定义传递展开后的 210 段文本及其 SHA-256；PS-III 总结（六个问题、系统组合总矩阵、核心定理与依赖图、K03/K09/K17/K18 组合评价、证据与假设审计、开放问题 PS-Open-01–18） |
| `docs/ps-iv-freeze.txt`、`docs/ps-iv.md` | PS-IV-FINAL-10（PS-IV — Frozen）：43 个核心定义与 81 条核心定理陈述（`ps-freeze.py --set iv`）沿 PS 定义传递展开后的 149 段文本及其 SHA-256；PS-IV 总结（核心定理与依赖图、`PROVED`/`REFUTED_IN_MODEL` 审计、共同观察信息损失、五维保证矩阵、K13–K15 最终评价、开放问题 PS-Open-19–25） |
| `docs/ps-final.md` | PS-FINAL（PS — Closed）：PS 分支闭合文档；五个最终问题、PS-I 到 PS-V 总结、K01–K20 最终评价冻结、否定性结论审计、保证矩阵、PS-Open-01–25 归属、跨分支一致性；其 `ps-count` 标记的 21 个文件即 PS 的全部，由 `scripts/check-ps.sh` 检查 |
| `docs/ps-v1.md` | PS-I 阶段报告：Kettle *HTTP/1.1 Must Die* 的主张整理与分类、`req_unique` 与 `stream_comparable` 审计、模型覆盖审计、条件分帧定理 |
| `theories/PSConform.v` | PS11–PS14、PS16–PS19：义务强度、符合性级别与角色；规范、模型、实现三层行为集合的迁移；三类保证的定义、关系与反例 |
| `theories/PSH1Conform.v` | PS13–PS20 的 fv-http 实例：`RfcReader`（符合 `Allowed`）、RFC 符合 ⇒ 覆盖、内在分帧定理、nginx/HAProxy 不被覆盖、Expect/100-continue 的按角色与强度的义务表 |
| `theories/PSAdequacy.v` | PS21–PS25：RFC 要求的触发、例外与履行（`nreq`）；SHOULD 的合理理由语义（`SysConfJ`）；翻译关系（`TRel`）、不可表达（`Unrep`）与必然像、可能像；各关系下的迁移方向与反例 |
| `theories/PSRealize.v` | PS31–PS38、PS-F07：可实现集合 `rsys`（PF 的 `Sys`）、受限观察 `Img`/`ObsEqW`、`BoxW`/`DiaW`、可表达性充要条件 `expressible_iff`、空观察类、观察精化 `Finer` 与迁移、受限保证与见证、`AdmRobust` |
| `theories/PSH1Realize.v` | PS39：PS-II-B 关于 #82 与 Expect 的结论在可实现集合 `W` 上的改写 |
| `theories/PSCompose.v` | PS42–PS48：与协议无关的组合词汇 `PrefixR`、`Integ`、`Keeps`、`PolicyPres`、`Outputs`；单跳充分与必要条件（含受限 `KeepsOn`）、多跳组合、防御合同的组合与反例 |
| `theories/PSH1Compose.v` | PS46：`Refine.NoSmuggle`、`Refine.compose`、`TwoHop.pair_hosts`、`validation_each_safe` 在组合词汇下的实例 |
| `theories/PSH1Chain.v` | PS51–PS59：HTTP 中继（读方 + 写方）、义务 `RwOk`/`RwPres`、两跳与有限链组合定理、RFC/nginx/HAProxy 认证中继、非空实例 |
| `theories/PSH1Field.v` | PS62–PS69：字段观察与投影、四类字段合同、字段感知中继与义务、多跳字段组合与策略保持、Host 转发与改写中继、非空参考链 |
| `theories/PSH1Defense.v` | PS72–PS79：保持 `Preserve` 与建立 `Establish`、保证来源（继承、建立）与非空条件；四类字段合同下的继承与建立；Host 转发、规范化、配置三种模型；末端 nginx 读方的 Host 策略定理；混合认证中继链与非空实例 |
| `theories/PSWlp.v` | PS82–PS89：关系上的最弱自由前置条件 `WLP`、`Enabled`、`WP`；与 `Preserve` 的等价、最弱性与唯一性（复用 `ILCore.greatest`）、单调性、复合与有限链、非空与进展；四类字段合同与 Host 链的 `WLP`；与 `KeepsOn`、`Establish`、`Inherits`、`PSAdequacy.Box` 的连接 |
| `theories/PSStream.v` | PS91–PS99：消息流前置条件 `StreamPre` 与 `PolicyPres`；流级最弱条件与唯一性；逐消息可分解的充要条件；完整交付与前缀交付；Host 链实例；三种表达类 |
| `theories/PSCross.v` | PS102–PS110：跨协议性质分类、证据层 S1–S6 与判定；读方族上的共同接受一致、跨读方一致、全称性质与非空；共同观察（`PSH1Chain.view`）与协议专有观察；HTTP/1.1、HTTP/2、HTTP/3 的连接与翻译后观察；观察适切性见证；非空实例；无协议顺序见证 |
| `theories/PSFrame.v` | PS112–PS119：只拒绝的读方族与共同接受一致；HTTP/1.1 读法在 `lenient` 之下；HTTP/2 帧、单元、单流消息、帧扫描的一致；消耗字节与声明长度；HTTP/3 帧的一致与结束标志无关；帧层到消息层的组合一致；非空实例 |
| `theories/PSSplit.v` | PS-F28、PS-F29：HTTP/3 原始字节切分的辅助关系；精确字节分解；切分唯一；字节边界一致；编码宽度不能由帧恢复 |
| `theories/PSIdent.v` | PS123–PS129：至少一次、完整接收、身份级恰好一次提交及其与 `MSafe` 的独立性；HTTP/1.1、HTTP/2、HTTP/3 身份连接；可达执行上的身份；非空实例 |
| `theories/PSTrans.v` | PS132–PS140：翻译保证形式 `TGuar`、`TReal` 与逐项评价；HTTP/2、HTTP/3 到 HTTP/1.1 的边界与内容；目标转换；Host 字段；后端连接上的位置身份与源映射；翻译跳与下游的组合；非空实例 |
| `theories/PSClaims.v` | PS-F33、PS143：HTTP/3 翻译保证的独立非空实例；帧层一致不推出内容一致（解码器是独立前提） |
| `theories/PESH1.v` | PES09：单跳 HTTP/1.1 统一定理。实现读取器 `impl_mr`；Profile 契约 `PContract`（v1）、`PContractExt`（v2）；写出语言相容条件 `CompatB`、`ReadSound`、`ReadSoundOn`；由 Profile 推出的 `faithful_tr`、`NoDiscard`、`accept_stable` 与流式的 `Faith`、`Stab`；`pes09_h1`、`pes09_ext`；非空实例 `pes09_spec`；边界见证 `contract_not_compat`、`pes_vacuous` |
| `theories/PESContracts.v` | PES06：`ESE2E.E2EContracts` 中后端读取器的四项合同由 Profile 前提给出，其余 12 项不变（`pes06_contracts`），并由此得到 `ESFinal.es_final`（`pes06_es_final`） |
| `theories/PESWriter.v`、`docs/pes-v2.md` | PES-II-A（PES11–PES20）：写出方语言投影 `WLang`、双组件执行 `ExecFB`、写出方契约 `WContract`；相容的组件推导、`oeq` 闭合、缩小语言与接收方精化下的保持；双组件统一定理 `pes18`、`pes18_rfc`；Pingora 前端实例与相容独立性见证；阶段报告 |
| `theories/PESObs.v`、`docs/pes-v6.md` | PES-III-B（PES51–PES60）：双端执行的外部观察 `xo`、`ohist`；投影保留的信息 `pes54`；系统契约 `SysC` 下的可观察保证 `Guar`、`Causal`（`pes55`）；非唯一性见证与确定写出方的可辨识性（`pes56_nonunique`、`pes56_ident`）；系统契约到 ES 读取器合同的迁移 `pes58`；统一入口 `pes59`；阶段报告 |
| `theories/PESCodec.v`、`theories/PESCross.v`、`theories/PESTrans.v`、`theories/PESMigrate.v`、`docs/pes-v7.md` | PES-III-C1（PES61–PES70）：ES 编解码字段与 P3-III-C1 `SyncOn` 的等价 `pes61_sy_seq`；Profile 到 ES 编解码参数的投影 `ProjEnc`、`ProjDec` 及其边界；由编码器、解码器组件合同推出 `c_sy_init`、`c_sy_step`（`pes63`、`pes64`）及适用域反例 `pes64_domain`；精化下的保持 `pes68_echo_lost`；`c_info`、`c_ctx`、`c_hv` 的归属与推导（`pes65_info`、`pes67_ctx`、`pes67_hv`）；完整缓冲翻译器与 ES 路径的对应 `pes66` 及差异 `pes66_gap`；统一合同迁移 `pes69_final`；阶段报告 |
| `theories/PESDomain.v`、`theories/PESJointInv.v`、`docs/pes-v8.md` | PES-III-C1-B（PES71–PES80）：受限域合同的迁移 `pes73`、`pes75_not_global`；归纳不变量下的可达标签合同 `pes74`；ES 响应成帧的受限域版本 `canon_rpc_on`、`pes74_pframes`、`pes74_components`；合成验证 `pes79`；观察层复合 `pes77`；编解码联合不变量 `pes78_jinv` 与其边界 `pes78_not_field`；阶段报告 |
| `theories/PESStream.v`、`theories/PESStreamMigrate.v`、`docs/pes-v9.md` | PES-III-C2-A（PES81–PES90）：流式字段由 P3-III-C2-A 组件推出 `pes83`、`pes85`、`pes86`；`c_prefix` 的合法域受限推导 `pes84` 与严格性 `pes88_prefix_strict`；`c_lim` 的独立性 `pes87`；扩展的合同入口 `pes89`、`pes89_final`；阶段报告与更新的来源矩阵（PES90） |
| `theories/PESResp.v`、`theories/PESEntry.v`、`docs/pes-v10.md` | PES-III-C2-B（PES91–PES100）：响应合同由 P3-III-C2-B 组件推出 `pes93`–`pes96`；`PrefixC` 使用位置审计；合法请求类型实例 `RL`、`prefixc_RL`；全称入口 `pes99`、`pes99_final` 与合法域入口 `pes99_legal`、`pes99_legal_final`；阶段报告与来源矩阵（PES100） |
| `theories/PESExec.v`、`theories/PESExecEntry.v`、`docs/pes-v11.md` | PES-III-D1（PES101–PES110）：遗忘映射与各层单步模拟 `lstep_sim`–`zstep_sim`；可达状态对应 `zr_sim`；`SafeS` 迁移 `safes_rel`、`pes107`；原实例上的合法域入口 `pes109`、`pes109_components`；阶段报告与矩阵（PES110） |
| `theories/PESSys.v`、`theories/PESSysEntry.v`、`docs/pes-v12.md` | PES-F11、PES-III-D2（PES111–PES120）：双层合同矩阵；双端执行作为 P3 系统 `JSys` 与顺序观察 `pes113`；到 `aseq W Vview` 的顺序观察包含 `pes112`；`Guar`、`Causal`、归属的迁移 `pes115`–`pes117`；对应合同 `pes118`；统一定理 `pes119`–`pes119_state` 与合成实例 `pes119_instance` |
| `theories/PESCorr.v`、`theories/PESCorrEntry.v`、`docs/pes-v13.md` | PES-IV-A（PES121–PES130）：由局部义务构造系统对应；初始对应 `crel_init`；左步、右步到有限双端运行 `crel_left`、`crel_right`、`pes124`；`StateCorr`、`OrdCorr` 的构造 `pes125_state`、`pes125`；经观察包含的充分条件 `pes126_ord`、`pes126_obs`；关闭的观察范围 `pes127_close`；不枚举的合成实例 `pes128_instance`；接入统一定理 `pes129`–`pes129_state` 与 P3-IV-A 终态域连接 `pes130_on` |
| `theories/PESChain.v`、`theories/PESChainInst.v`、`docs/pes-v14.md` | PES-F12、PES-IV-B（PES131–PES140）：PC 链的 PES 投影 `CSys` 与输入、提交对应；链在接受域上包含于缓冲组合 `chain_aseq`；接入 `pes130_on` 的 `pes138`；轨迹与 PC 符合性形式 `pes140_trace`、`pes140_impl`；RFC 后端实例 `pes139_rfc` 与 `ChainRun` 上的非空实例 `pes139` |
| `implementations/nginx/bridge/PESNgxChain.v`、`implementations/nginx/bridge/PESNgxRfc.v`、`docs/pes-v15.md` | PES-F13、PES-IV-B-FINAL（PES141–PES145）：nginx 实现模型与有证据的后端组合的 PES 可观察安全定理 `pes143`、`pes143_any`（符合性前提由 `P3NgxChain.conn_backend_conforms` 给出）；P3 联合执行见证上的实例 `pes144`；`KA_s` 的参考模型性质 `ka_b_iff`、`ka_model`（在 `theories/PESChainInst.v`） |
| `theories/PESRel.v`、`implementations/nginx/bridge/PESFinal.v`、`scripts/pes-freeze.py`、`scripts/pes-deps.py`、`scripts/check-pes-frozen.sh`、`scripts/pes-audit.sh`、`docs/pes-v16.md`、`docs/pes-coverage.md`、`docs/pes-deps.txt` | PES-IV-C（PES146–PES155）：性质关系矩阵的蕴含与反例；统一基线入口（PES-FINAL 中改名为 `PESFinal`）；`pes143`、`pes144` 的实际证明依赖记录；统一审计；覆盖审计与 PES-O1–O50 归属 |
| `docs/pes-final.md`、`docs/pes-v1-frozen.txt` | PES-F14、PES156–PES160（PES-FINAL）：PES 1.0 正式冻结；PES-O50 按 PC 新证据拆为四项；冻结清单含外部依赖边界（由其他冻结线管理、固定、PC 实例），删除、新增、重复与改动都使检查失败；最终性质关系矩阵；冻结后的逻辑区别与研究分工 |
| `theories/PESJointInstance.v`、`docs/pes-f001-review.md`、`scripts/check-pes-review.py` | PES-F04、PES-R01–R07：两端都有状态的 PES48 合成实例（历史依赖写出方 `wh`、双端执行 `jh`、`pesf04`）；F001 跨层语义充分性审查报告及其字段检查 |
| `theories/PESJoint.v`、`docs/pes-v5.md` | PES-III-A（PES41–PES50）：有状态写出方与双端单连接执行。写出方运行 `WRun`、可达状态上的写出方契约 `WSContract`、写出方语言 `WOut`、无状态影子 `WRel` 与差距见证 `ws2`；双端执行 `JExec`（记录写出方状态、输入与输出历史）、写出历史不变量 `Hist`、`WHist`；投影 `pes47`、双端 SD 安全与归属 `pes48`；无状态特例 `pes49_fb`、`pes49_18`、`pes49_28`；阶段报告 |
| `theories/PESInc.v`、`docs/pes-v4.md` | PES-II-C（PES31–PES40，PES-F02）：有状态 ES 执行与 `P3Inc` 增量语义的对应。交付块 `dch`、对应关系 `Corr`、不变量 `BInv`；单步模拟 `sim_step`；正向投影 `pes37`、反向模拟 `pes38`、同一执行上的统一定理 `pes39`、`pes39_complete`；稳定性差距见证 `pipe`、`pesf02_gap`；阶段报告 |
| `theories/PESState.v`、`docs/pes-v3.md` | PES-II-B（PES21–PES30）：有状态读取方合同 `SContract`（归纳不变量形式，`LocalC`、`Graph`）与可达状态 `SLive`；有状态执行 `SStep`、`SExec` 及其到 `CompTrace.Step` 的逐步投影；可达状态上的忠实性与稳定性；单跳 SD 安全 `pes28`（消费记录上的 `SDSafeSt`）与双组件版本 `pes29_writer`；无状态特例与 PES09 的等价；见证 `two_req`、`pes21_not_h1`、`cross_state_unstable`；阶段报告 |
| `docs/pes-v1.md`、`scripts/check-pes.sh` | PES-I 阶段报告（PES01–PES10）：Profile、ES、SD 接口审计，已有桥接盘点，类型对应，`E2EContracts` 16 项合同分类，执行到 SD 观察的映射，定理状态审计，统一定理，P3 所需的表达能力清单；`theories/PES*.v` 的每条结论没有 `Admitted`、不依赖公理 |
| `theories/PSH1Adequacy.v` | PS26–PS29 的 fv-http 实例：审计注记 `xctx`；#82 不可表达、`ob82` 是强化翻译；按原文 #82 重新评价 Expect；`ob100` 的翻译；`Allowed` 与 MUST 级符合的桥梁 |
| `theories/MTUniverse.v` | MT01：研究域 `Universe`（实现与定义域、环境、组合上下文、执行轨迹、共同观察、独立标准）；合法组合 `LegalI`、`IObs`、`ISafe`、`IViol`、`IReach`；`NonEmpty`、`CritNonTrivial`；受限子域 `restrict`。不依赖 FvHttp 的任何模块 |
| `theories/MTSemantics.v` | MT02：Profile 空间 `ProfileSpace`（自己的轨迹类型与执行关系、到共同观察的映射）；`LegalP`、`PObs`、`PSafe`、`PReach`；组件对应 `Corr` 与组合对应 `ObsLeIP`、`ObsLePI`、`ObsEqv`；`legal_lift`、`lift_total` |
| `theories/MTObservation.v` | MT03：安全定义 `SecDef`（SD 观察、`alpha`、`SDsafe`）与判决 `SDverdict`；`alpha_blind_traces`；`Retains`、`Discards`；`crit_factors_iff`（复用 `PSRealize.expressible_iff`）；`oracle` |
| `theories/MTContext.v` | MT04：`CompOver`、`CompUnder`、`CompExact`、`SecRel`、`SecEq`、`MonoEq`；`exact_iff`、`over_safe`、`under_viol`（复用 PF 迁移）、`secrel_substitution`、`secrel_mono`；分离实例 `over_not_under`、`under_not_over`、`mono_not_ctx` |
| `theories/MTCriterion.v` | MT05：轨迹层标准的表示 `Represented`、`trace_crit_factors`、`hidden_not_represented`；`AgreesOn`、`ext_cannot_separate`；`CritNonTrivialOn` |
| `theories/MTExpressiveness.v` | MT06、MT-F02：`Overapprox`、`Expressive`、`FunctionalExpressive`、`EffectiveExpressive`（`ImplEnc`、`ProfDec`）及强弱关系 `effective_functional`、`functional_expressive`；`expressive_sig`、`expressive_functional_classical`（排中律与 `ChoiceFor` 为前提）；`over_not_expressive`、`profile_not_property` |
| `theories/MTAdequacy.v` | MT07：`SafetySound`、`SafetyComplete`、`Adequate`；`adequate_iff`、`adequate_traces`、`adequate_const`；违反方向与逻辑原则 `sound_contra`、`contra_sound_stable`、`contra_dne`；系统层 `adequate_system`、`not_safe_viol`、`finite_not_safe_viol`；`adequate_transfer` |
| `theories/MTDecision.v` | MT08：表示 `Pres`、`PresSound`、`PresComplete`、`ValidDec`；`Decidable`、`LogicalDec`、`BoundedDec`、`Enum`；`decidable_uniform`、`bounded_cutoff`、`enum_decidable`、`count_not_finite` |
| `theories/MTCentral.v` | MT10：`Admissible`、`CentralQuestion`、`CQFor`；`central_decompose`、`central_system`、`impl_decision`、`central_nontrivial`、`id_expressive_adequate` |
| `theories/MTNonVacuity.v` | MT09：NV1–NV7 的见证 `nv1_expressive`、`nv2_central`、`nv3_central`、`nv4_trivial`、`nv5_true`、`nv5_false`、`nv6_oracle`、`nv6_blocked`、`nv7_central`；`restrict_central`、`nontrivial_excludes`、`toy_restricted_safe` |
| `theories/MTToy.v` | MT10：合成实例（研究域无限，每个输入一条执行）`toyU`、`toyP`、`toy_sd`、`toy_pres`、`toy_D` 与 `toy_central`、`toy_nontrivial`、`toy_decider_both`；MT-F02 的 `toy_functional`、`toy_effective`、`lossy_not_effective`（合成模型） |
| `theories/MTBridge.v` | MT：SD v1.0 作为 `SecDef`（`sd_v10`）相对 DA 标准的充分性 `sd_v10_dtoken_adequate`、`sd_v10_dauth_adequate`、`dauth_cover_needed`、`sd_v10_readings_sound`、`sd_v10_readings_complete`；P3 作为一元 Profile 空间 `p3U`、`p3_obsle_over`、`p3_obseq_secrel`、`p3_obsle_not_under` |
| `theories/MTSemanticStrength.v` | MT-F01：NV6b 依赖类型代码 `SigCode`、`sigpres`、`sigD`；`sigpres_complete_iff`；`cq_iff_logical`、`lem_central`、`central_all_iff_lem`；`SemanticCQ` |
| `theories/MTEffective.v` | MT-F03、MT-F05、MT-F06：原始输入表示 `RawRep`、有效终极命题 `EffectiveCQ`、`RawDecidable` 与双向构造 `effective_iff_raw`、固定候选 `EffectiveCQFor`；`effective_semantic`、`effective_raw_decider`、`effective_decides_all`；谓词研究域 `unat`、`unat_semantic_iff`、`unat_effective_decider`、`unat_decider_effective` |
| `theories/MTToyEffective.v` | MT-F03：合成实例的原始表示 `toy_raw`、Profile 代码、转换 `toy_tr`、判定过程 `toy_eD`、`toy_effective_cq`、可运行的 `toy_raw_decider`（合成模型） |
| `theories/MTEquivalence.v` | MT11–MT13：实现与 Profile 上下文等价 `ICE`、`PCE`（等价关系、`ice_lift`、`pce_lift`）；饱和 `saturate`、`saturate_secrel`；`seceq_ice`、`seceq_pce` |
| `theories/MTCharacterization.v` | MT14–MT17、MT-F07（`ClassSep`、`EqPres`、`QuotCorr`、`quot_corr`、`eqpres_needs_onto`）：`secrel_reflects`、`class_separation`、`secrel_preserves`；`expressive_from_reps`；`Directed`、`directed_seceq`、`directed_expressive`、反例 `punit_not_expressive`、`union_not_secrel`、`pointwise_not_global`；`PSecRel`、`secrel_compose`、`expressive_compose` |
| `theories/MTMinimal.v` | MT18–MT19：`Pairwise`、`class_family`、`class_bound`、`count_not_sufficient`；观测粗化 `coarsen`、`coarsen_secrel`、`coarsen_expressive` |
| `theories/MTRepresentation.v` | MT20：`representation`、`representation_on`、`secrel_sub`；合成实例 `toy_buf_ice`、`toy_reps_expressive`；观测细化 `toy_fine`、`fine_not_expressive`、`refinement_tradeoff` |
| `theories/MTHttp.v` | MT21–MT29、MT-F08、MT-F09：HTTP/1.1 后端研究域 `H1`（组件 `HComp`、上下文 `CAlone`/`CFront`、端口事件观察）、Profile v3 后端空间 `P3B`、`p3_alone`；`SimTo`、`simto_over`、`simto_safe`、`evidence_then_sim`、`h1s_overapprox`；`stutter_ice`（静默自循环）、`ice_alone`；`h1_not_total`、`h1_simto_not_total`；观察见证 `cdlv_witness`、`h1_not_overapprox`、`h1_not_expressive`；`alone_iff`；`HasInit`、`HasExec`、`dom_not_init`、`init_not_exec`、`silent_move_visible`；`rev_alone_under`、`exact_alone` |
| `theories/MTHttpHap.v` | MT25–MT26、MT30：HAProxy 分阶段连接 `hapC`；`hap_simto`、`hap_over`、`hap_safe`、`hap_p3`、`hap_alone_read`、`hap_has_exec` |
| `theories/MTPortTrace.v` | MT31–MT35：端口运行 `VRun`、静默闭包 `Silent`、弱可见步 `WStep`、`fintrace_vrun`；`Par` 的投影 `par_project`、重建 `par_reconstruct`、`par_fintrace`；组合性 `par_trace_mono`、`par_trace_eq`；同步读内部事件的反例 `raw_sync_breaks` |
| `theories/MTHttpCompose.v` | MT33–MT37、MT39–MT40：`front_iff`、`pfront_iff`；`ice_iff_traceeq`；`over_ctx`、`rev_ctx`、`traceeqp_ctx`、`rev_under`；`traceeqp_secrel`、`seceq_iff_traceeqp`、可表示子域 `H1X`、`h1x_expressive`；`ExactOn`、`exacton_front`、`exacton_wider`、`exacton_not_wider`、`EqOn`、`EqOn2`、`eqon2_not_sym`；MT-F11 `H1W`、`h1w_expressive_iff`、`h1w_sub_h1x`、`h1x_maximal` |
| `theories/MTHttpBuf.v` | MT38：缓冲式后端 `BBStep`、`bufC`；`buf_sim`、`buf_rev_sim`、`buf_traceeq`、`buf_ctx`、`buf_seceq`、`buf_repr`、`buf_hap_exec` |
| `theories/MTSufficiency.v` | MT41–MT45：`ObsSufficient`、`obs_sufficient_iff`、`canonical_witness`、`witness_unique`、`reach_matters`；`refine_sufficient`、`factor_sufficient`、`coarsen_breaks`；`SDCorrect`、`AlphaKeeps`、`SDMatches`、`sd_correct_iff`、`stage1_blocks`、`stage2_blocks`、`three_failures` |
| `theories/MTHttpCrit.v` | MT47、MT49、MT50：执行层 `HRun`、`hbeta`、`hbeta_img`、`hobs_img`；独立基准 `CommitOK`、`CommitObs`、`buf_commit_sufficient`、`buf_commit_hobs`、`commit_nonvacuous`、`hidden_insufficient`、`buf_sd_reduces` |
| `theories/MTSDCarrier.v` | MT51–MT54、MT57：`SDsafe`、`sdsafe_nbv`、`nbv_iff`；锁步执行 `buf_exec`、记录 `rf`、`rm`、`pos`；执行级载体 `alphaX`、`alphaX_h1hop`；`writes_obs`、`hbeta_got`、`rec_len`；观察级载体 `alphaO`、`carrier_factor`、`contract_sdsafe`、`faithful_commit`、`noclose_chain`；见证 `reader_hidden`、`mrb_not_faithful`、`alphaO_needs_contract`、`no_obs_decider` |
| `theories/MTBaseline.v` | MT-F13–MT-F15、MT55、MT56、MT59：基准 `Rq_count`、`Rq_view`、`Rq_sem`、`Rq_hap`、`CountIntegrity`、`CommitCorrespondence`、`SemanticIntegrity`、`baseline_chain`、`count_iff`、`count_not_view`、`view_not_sem`；`HasCommit`、`GoodCommit`、`BadRun`、`faithful_no_bad`、`spec_sem_all`、`hap_sem_all`、`spec_good_commit`、`hap_good_commit`、`hap_exec_commit`、`fixed_nontrivial`；`sd_count`、`sdsafe_count`、`count_transport`、`classification`、`view_not_on_carrier`；`wf_transfer`；`h1_instance`；MT-F17：`sem_hap_incomparable`；MT-F22：`count_not_sdsafe` |
| `theories/MTPropExpr.v` | MT-F16、MT-F18、MT61–MT67：`EqA`、`EqQ`、`suff_iff_incl`、`incl_ia`、`chain_incl`、`strict_ia`、`strict_aq`、`fail_ia`、`fail_aq`、`kernel_suff`、`refine_rel`；`FamilySufficient`、`EachSufficient`、`UniformSufficient`、`BoolUniform`、`family_iff_each`、`uniform_canonical`、`uniform_iff_family`、`bool_uniform_dec`、`bool_uniform_lem`、`conj_of_family`、`conj_not_family`；`Separates`、`KeepsBehaviour`、`ThroughBehaviour`、`fam_full`、`full_fam`、`fam_iff_full`、`KSufficient`、`fameq_coarsest`、`all_kernels_iff`、`kernel_of_alpha`、`prop_weaker`；`carrier_to_property`、`property_not_carrier`；`PerModel`、`UniformModels`、`uniform_per_model`、`uniform_iff_union`、`per_model_not_uniform`；MT-F19：`StrictCoarser`、`through_incl`、`strict_iff_nsep`、`LosesBehaviour`、`FunCoarser`、`fun_nsep`、`fun_strict`、`fsig`、`fsig_sufficient`、`finite_witness`、`finite_fun_coarser`、`nontrivial_coarser`；MT-F20：`EffectiveUniform`、`eff_bool`、`bool_unif`、`bool_eff_retract`、`bool_eff_iff` |
| `theories/MTSemAdequacy.v` | MT72、MT74–MT79：`Sound`、`Complete`、`Faithful`、`faithful_iff`、`viol_from_sound`、`adequate_pointwise`；`Exhaustive`、`exhaustive_not_complete`、`complete_not_exhaustive`、`SampleAgree`、`sample_not_faithful`；`StageSound`、`StageComplete`、`compose_sound`、`compose_complete`、`compose_faithful`、`one_way_stage`；`faithful_suff`、`not_suff_no_faithful`、`faithful_reencode`、`faithful_refine`；`faithful_unique`、`faithful_excl`、`sound_weaken`、`complete_strengthen`、`between`；`faithful_sub`、`faithful_union`、`sub_not_sup`、`vacuous_faithful`、`Discriminating`、`vacuous_equiv`；MT-F23、MT-F24：`sample_cover_faithful`、`faithful_sample`、`strictly_stronger`、`strictly_weaker`、`equiv_faithful` |
| `theories/MTSDAssess.v` | MT71–MT77 的 SD 实例：`sd_internal`、`sd_dtoken_faithful`、`sd_dauth_faithful`、`dtoken_dauth_agree`、`sd_count_sound`、`sd_count_not_complete`、`sd_sem_neither`、`no_count_view_faithful` |
| `theories/MTSystem.v` | MT81–MT87：`SafeS`、`SubS`、`TrEq`、`safe_pf`、`safe_anti`、`safe_form`、`nonempty_not_safe`；`SysEq`、`cl`、`syseq_iff_closure`、`traces_syseq`、`all_props_iff_traces`、`syseq_not_traces`；`image`、`SysSuff`、`obs_syssuff`、`syssuff_obs`、`syssuff_not_obs`；`transfer_one_way`、`transfer_all_iff`、`exact_all_iff`、`no_converse_spurious`、`no_converse_verdict`、`preserve_without_inclusion`；`single_trivial`、`PerModelSys`、`UniformSys`、`ImageRespects`、`uniform_per_sys`、`uniform_sys_iff`、`uniform_from_traces`、`per_not_uniform`；`ctx`、`safe_ctx`、`syseq_ctx`、`traces_ctx`、`syseq_not_ctx`；`cover_safe`、`repr_safe`、`repr_needs_suff`；MT-F27、MT-F28：`cl_extensive`、`cl_monotone`、`safe_cl`、`cl_idempotent`、`separates_iff_closed`、`excl`、`proper_family_separates`、`reverse_without_exact` |
| `theories/MTEffPres.v` | MT92–MT97、MT99：`next`、`search`、`unpack`、`pack`、`code_of`、`code_surj`；`LogDec`、`SumDec`、`BoolDec`、`sum_bool`、`bool_sum`、`bool_log`、`log_pointwise`、`UniqueChoice`、`log_uniform_uc`、`post_dec`；`EPres`、`Canonical`、`Encoder`、`CodeDec`、`DomDec`、`enc_decides`、`dom_decides_code`、`code_log`、`cover_encoder`、`Translation`、`transport_code`、`prop_translation`、`search_translation`；`uniform_all_lem`、`Halts`、`LPO`、`uniform_halt_lpo`、`instance_not_decider`；`rawrep_pres`、`decidable_booldec`；`unary`、`repeated`、`repeated_not_canonical`、`even_dec`、`even_unary`、`even_unary_runs`、`halt_sem`；MT-F30–MT-F33：`post_dec_data`、`halts_logdec_lpo`、`trans_id`、`trans_comp`、`PTranslation`、`trans_ptrans`、`transport_prop`、`transport_both`、`Div3`、`div3_dec`、`div3_runs` |
| `theories/MTFinite.v` | MT101–MT108：`Listed`、`Listing`、`ExactListing`、`BoundedLength`、`TS`、`run`、`traces`、`reach`、分离结果、`bounded_listed`、`listed_bounded`、`enum_bounded`、`enum_cutoff`、`data_bound`、`uniform_bound_lpo`、`exact_of_listing`、`forallb_same`、`listed_image`、`parity_sufficient`、`verdict_abstraction`、`image_listing_lpo`、`walk`、`layer`、`reach_layer`、`reach_dec`、`history_not_state`、`three_safe`；MT-F34–MT-F36：`listed_exact`、`listing_of_exact`、`par`、`one_component_infinite`、`finite_obs_insufficient`、`bounded_infinite_alphabet`、`ObsRep`、`obs_rep_sufficient`、`obs_rep_pointwise`、`obs_rep_safety`、`obs_listing_not_decision` |
| `theories/MTComput.v` | MT114–MT119：`Model`、`Outputs`、`LogicalDecidable`、`ConstructivelyDecidable`、`Computable`、`computable_data`、`computable_logical`、`modM`、`allM`、`div3_computable`、`mod_not_computable`、`all_computable`、`Composes`、`preserve`、`reduction_not_enough`、`Enumerates`、`Diag`、`diagonal`、`lem_not_computable`、`lpo_forms`、`mp_search`、`principle_relations`；MT-F39–MT-F40：`decides_data`、`div3_decides`、`div3_decides_runs`、`parM`、`par_composes`、`reduction_must_compute`、`composition_must_hold` |
| `theories/MTRelDec.v` | MT122–MT129：`KerSufficient`、`ker_iff_factor`、`AbsDec`、`abs_from_rep`、`image_dec`、`rep_not_needed`、`NegClosed`、`no_total_abstract`、`modnM`、`modn_no_total_abstract`、`effective_refine`、`refinement_not_effective`、`finite_uniform`、`each_not_uniform`、`pointwise_not_universal`、`DecidesOn`、`ComputableOn`、`PreComposes`、`on_transfer`、`legal_domain_matters`、`domain_matters`、`even_transferred`；MT-F42–MT-F45：`modn_domain_total`、`modn_image_total`、`Rep`、`MathRep`、`RepData`、`ComputableRep`、`no_computable_rep`、`refine_preserves`、`semantic_refinement_not_enough`、`finite_uniform_data`、`finite_uniform_runs`；MT-F46：`refine_computable`、`refine_correct` |
| `theories/MTSynth.v` | MT132–MT137：`decidable_absdec`、`obsrep_absdec`、`object_dec`、`system_dec`、`all_even_dec`、`all_even_runs`、`TotalOn`、`decides_totalon`、`totalon_decideson`、`totalon_not_total`、`partM`、`decideson_not_totalon`、`empty_domain_vacuous`、`single_instance_computable`、`NonTrivial`、`single_not_nontrivial`、`equivalent_representations` |
| `theories/MTJoint.v` | MT142–MT149：`Context`、`WellPosed`、`Candidate`、`Linked`、`ExpressiveAt`、`Expressive`、`Adequate`、`Decides_dom`、`Verdict`、`Weak`、`Strong`、`Explanatory`、`Joint`、`JointIn`、`separate_not_joint`、`trivial_joint`、`faithful_strong`、`linked_iff_transfer`、`impl_guarantee`、`impl_exact`、`impl_no_converse` |
| `theories/MTAdmit.v` | MT-F49–MT-F53、MT152–MT158：`ResearchGoal`、`Correct`、`HasDecider`、`ModelDecider`、`decider_levels`、`correct_not_computable`、`Result`、`EvalSound`、`StrongE`、`unknown_not_contrary`、`Preserving`、`preserving_exact_verdict`、`preserving_not_exact`、`ReqImage`、`merged_loses_completeness`、`ReadDerived`、`AdmMath`、`strong_derived`、`oracle_passes`、`copy_joint` |
| `theories/MTEval.v` | MT-F60、MT-F62、MT-F63、MT162–MT167：`set_alpha`、`set_sem` 等字段替换、`dep_*` 依赖定理、`strong_failure_is_evidence`、`settled_not_strong_fault`、`ReadCorr`、`strong_shared`、`strong_not_settled`、`settled_strong_unknown`、`settled_not_strong`、`strongE_not_strong`、`strongE_not_settled`、`joint_not_preserving`、`joint_model_without_impl_code`、`jointin_mono`、`admission_changes_joint`、`JointBase`、`JointExists`、`JointModel`、`joint_exists_iff`、`diag_exists_not_model` |
| `theories/MTFinInst.v` | MT104、MT109 的闭合实例：`toy_size`、`toy_enum`、`toy_bounded`、`toy_cutoff`、`toy_bounded_runs` |
| `theories/MTHttpEff.v` | MT-F10、MT-F12：`cantor_retract`、`h1_no_rawrep`、`cfam`、`h1_no_class_code`；有效子研究域 `H1E`、`h1e_rawrep`、`h1e_legal_embed`、`h1e_obs_embed`、`h1e_exact`；`IndexedL`、`rawrep_indexed`、`H1I`、`indexed_not_raw`、闭合族 `crf`、`cff`、`h1c_rawrep`、`h1c_decodes`、`P3BE`、`h1e_expressive` |
| `theories/IVHapPES.v` | IV05–IV08：`view_hap`、`BackReader`、`hap_reader`；接受条件 `ka_fwd`、`pesh_ok`；HAProxy 解析器作参考读取器 `racc_hap`、`sysc_hap_false`、`ka_h_not_all`；链的性质传递 `chain_pes`、`chain_impl_pes` |
| `implementations/nginx/bridge/IVNgxHap.v` | IV04、IV08、IV09：nginx `IStep` 与 HAProxy `IStepH` 组合的 PES 性质传递 `nh_pes_cond`、`nh_pes`（关闭 PES-O50-4）、联合见证 `nh_pes_witness` |
| `implementations/nginx/bridge/IVNgxClose.v` | IV13–IV18：nginx 连接保持决策的状态表示 `StateRep`、关闭关系 `CloseK`、关闭合同 `closek_contract`、`local_contracts_k` |
| `implementations/nginx/bridge/IVNgxCloseConn.v`、`implementations/nginx/bridge/IVNgxClosePES.v` | IV18：连接级证据与 `nh_pes` 换用已证的关闭合同 |
| `implementations/nginx/model/SpecKeepalive.v`、`implementations/nginx/proofs/ngx_http_handler-proof/`、`implementations/nginx/clight/ngx_http_handler-proof/` | IV12、IV16、IV20：`ngx_http_handler` 的函数模型、Clight 执行证明与见证、源码切取脚本 |
| `implementations/nginx/e2e/KeepLink.v` | IV15、IV17、IV18：一体化内核中合并 Clight 证明与连接模型 |
| `implementations/nginx/bridge/IVNgxSemCall.v`、`implementations/nginx/bridge/IVNgxSemRun.v`、`implementations/nginx/bridge/IVNgxSemObs.v` | IV71–IV77：独立的 nginx 实现语义：调用合同 `Calls`、联合运行的函数 `sem_fun`、结局 `result`、观察 `obs`、从字节流开始的 `WRun` |
| `implementations/nginx/e2e/SemKeep.v`、`implementations/nginx/e2e/SemHand.v`、`implementations/nginx/e2e/SemTarget.v`、`implementations/nginx/e2e/SemHost.v`、`implementations/nginx/e2e/SemPrh.v`、`implementations/nginx/e2e/SemLink.v` | IV72：从 VST 合同读出的调用关系，以及取程序关系的独立语义，不加载参考解析器 |
| `implementations/nginx/bridge/IVNgxCaller.v`、`implementations/nginx/bridge/IVNgxCallerRun.v`、`implementations/nginx/e2e/SemCaller.v` | IV82–IV90、IV-F20–IV-F22：nginx 处理一个请求的调用者 `CStep`，逐步定义，不引用 `JRun` 与 `WRun`；它保持什么；到 `WRun` 的精化；从请求行与头部循环的 VST 合同推出它的步骤 |
| `implementations/nginx/layers.tsv`、`scripts/check-iv-layers.py`、`implementations/nginx/tools/build-semantics.sh` | IV-F13、IV-F14、IV79：三层划分、依赖检查、不含候选的独立构建 |
| `implementations/nginx/iv-baseline.tsv` | IV-F27：nginx 实现语义的版本基线（前两层与所用模型的代码哈希），由 `scripts/check-iv-layers.py` 检查；`algorithm` 是哈希算法的版本（IV-F28） |
| `implementations/haproxy/model/` | IV95–IV98：HAProxy 的独立实现语义，不加载 fv-http：`HapOct`（字节类）、`HapClen` 与 `HapChunk`（两个证明接口 `ClenRet`、`SizeRet`）、`HapState`（请求状态 `hapreq`、阶段调用 `HStage`）、`HapObs`（运行的观察）、`HapWit`（见证） |
| `implementations/haproxy/bridge/` | IV92、IV93：候选适配：`HapCandFns`（两个函数与手写模型相同）、`IVHapCand`（`cand_ok`、`run_hap_req`、`cand_witness`）；IV295–IV306：`HeadSpec`（头部读法的陈述，两套工具链共用）、`HapNext`（从一个请求到下一个的 C 函数模型）、`HapMode`（何时继续读取）；IV311–IV313：`HapStream`（一个流的连接模式历史）；IV363–IV376：`HapHtx`（最小 HTX 消息与转发决定 D）、`HapEmit`（写给后端连接的字节 W）；IV395–IV402：`HapBack`（一条后端连接的状态与步骤）；IV696：`HeadStop`（等待的头部调用没有越过空行的陈述） |
| `implementations/haproxy/layers.tsv`、`implementations/haproxy/iv-baseline.tsv`、`implementations/haproxy/tools/build-semantics.sh` | IV93、IV94、IV99：HAProxy 的三层划分、版本基线、不含候选的独立构建 |
| `scripts/test_check_iv_layers.py` | IV-F28：基线哈希的回归测试：字符串字面量内的改动必须被发现，算法版本与语义版本分开 |
| `docs/iv-hap-v1.md` | IV-III-A 报告：HAProxy 的材料清点、依赖审计、接口、覆盖矩阵、缺失合同与优先级 |
| `docs/iv-hap-v2.md` | IV-III-B1 报告：头部标签机的审计、投影、`StagesOk`、与 C 证明的连接、更新后的覆盖矩阵 |
| `docs/iv-hap-v3.md` | IV-III-B2 报告：正文函数的审计、环形缓冲区、合同与三种结束、接到请求的运行、更新后的覆盖矩阵 |
| `docs/iv-hap-v4.md` | IV-III-C1 报告：头部解析的等待与恢复、增量语义、C 内存中的字段、与一次调用的关系、见证、更新后的覆盖矩阵 |
| `docs/iv-hap-v5.md` | IV-III-C2 报告：调用者 `h1_process_demux` 的语义、阶段之间的交接、五种结束、到请求的精化、见证、更新后的覆盖矩阵 |
| `docs/iv-hap-final.md` | IV-III-FINAL 报告：HAProxy 的适用范围、证明链、C 合同接口、剩余可信前提、非空性、对外接口与版本基线 |
| `docs/iv-iv.md` | IV-IV 报告：nginx 与 HAProxy 实现语义的接口对照、同时引用的例子、能力矩阵与重新打开的条件 |
| `docs/iv-v-a.md` | IV-V-A 报告：接受的请求严格消费输入（两个实现），nginx 接受的结果与字节到达方式无关；给使用者的引用清单与剩余限制 |
| `docs/iv-v-b.md` | IV-V-B 报告：nginx 写方语义 S0，组装、发送尝试与实际写出的区分，连接前提 MI3-P1，证据分级与引用清单 |
| `docs/iv-vi-a.md` | IV-VI-A 报告：nginx 与 HAProxy 的单请求消息符合 HF，映射、总定理、方向、见证、剩余前提与引用清单 |
| `implementations/conformance/`、`scripts/check-iv-hf.sh` | IV181–IV190：实现语义与 HF 之间的单独一层。`NgxHF`、`HapHF` 是映射与定理，`HapHFConn` 是 HAProxy 的连接标志与 HF 的持久条件（IV314–IV319、IV327），`NgxHFWitness`、`HapHFWitness` 是见证；脚本检查公理、没有别的文件加载这一层、nginx 的陈述不提参考解析器 |
| `docs/iv-vi-b.md` | IV-VI-B 报告：请求处理与连接生命周期，事件审计、字节归属、MI-4 的表达范围、与 `SFDiscard` 的条件性对应、见证与引用清单 |
| `docs/iv-vi-c.md` | IV-VI-C 报告：同一连接上的两个请求，复用条件与缺失的合同、内容与来源的条件性定理、见证与引用清单 |
| `docs/iv-vi-d1.md` | IV-VI-D1 报告：nginx 后续请求的入口，非零缓冲区偏移的精化、字段审计、剩余合同与成本 |
| `docs/iv-vi-d2.md` | IV-VI-D2 报告：nginx 请求初始化的 C 证明，分配合同、字段的赋值路径、接回 `ReuseIn`、IV-O204-1 的剩余部分 |
| `docs/iv-vi-d3.md` | IV-VI-D3 报告：nginx 跨请求缓冲区交接的 C 证明，两条路径的覆盖表、外部函数的写入位置合同、接回 `ReuseInit`、IV-O204-1 的剩余部分 |
| `docs/iv-vi-d4.md` | IV-VI-D4 报告：请求正文结束后剩余字节的连续性，两类正文路径的 C 证明、可信前提变化表、各正文路径的覆盖表、IV-O204-1 的剩余部分 |
| `implementations/nginx/model/SpecRequestInit.v`、`implementations/nginx/proofs/ngx_http_create_request-proof/`、`implementations/nginx/clight/ngx_http_create_request-proof/` | IV221–IV227：新请求的初始字段、`ngx_http_create_request` 的 Clight 证明与见证、源码切取脚本。`RunTo.v`（执行到返回的规则）、`ReqMem.v`（区域与分配合同）、`ClightExec.v`（可靠的 Clight 解释器）可用于其他函数 |
| `implementations/nginx/model/SpecHandoff.v` 与同一单元的 `Cells.v`、`KeepRun.v`、`Handoff.v`、`HandWit.v` | IV231–IV238：缓冲区交接的记录、`ngx_http_set_keepalive` 的 Clight 证明与两条路径的见证。`Cells.v`（在互不相交的区域清单上推进执行）可用于其他函数 |
| `implementations/nginx/model/SpecBodyEnd.v` 与同一单元的 `Walk.v`、`BodyRun.v`、`CopyRun.v`、`BodyEnd.v`、`BodyModel.v`、`BodyWit.v` | IV241–IV249：未读字节的统一表示、`ngx_http_discard_request_body` 与 `ngx_http_copy_pipelined_header` 的 Clight 证明、到 `ngx_http_set_keepalive` 入口的对应与见证。`Walk.v` 是逐句推进执行的公用策略 |
| `docs/iv-vi-d5.md` | IV-VI-D5 报告：解析器出口与下一请求入口的对应，内存与字段对应表、前提差异、组合见证、尚未连接的前提 |
| `docs/iv-vi-d.md` | IV-VI-D 总报告与 IV-VI-D6：双请求主定理的适用范围与量化方向、共享记录、见证的分层证据、冻结的可信前提、向 HF 连接语义迁移的需求 |
| `docs/iv-vi-e.md` | IV-VI-E 报告：双请求执行与 HF 服务器运行的对应、继续读取的条件、HF 义务的状态表与已知偏差 |
| `docs/iv-vi-f.md` | IV-VI-F 报告：HS 请求方向安全性质的两层转移、由实现构造的观察、见证与适用边界、证明链的覆盖范围 |
| `docs/iv-vii-a.md` | IV-VII-A、IV-VII-B 报告：HAProxy 头部读法与连接复用的前提分解、缺失的函数合同、任意多个请求、继续读取的条件、代理角色的范围与组合接口 |
| `docs/iv-vii-c.md` | IV-VII-C 报告：HAProxy 的连接复用推出 HF 的持久连接条件、任意请求序列的 HF 服务器运行、代理角色、与 nginx 的对照、HS 安全性质迁移所需的条件 |
| `docs/iv-vii-d.md` | IV-VII-D 报告：HS 请求安全性质迁移到 HAProxy 的任意请求序列、可复用的客户端接口、不经过 HF 的直接证明、与 nginx 的汇总 |
| `docs/iv-vii-final.md` | IV-VII-FINAL 报告：HAProxy 连接级结论的冻结接口、执行域、可信前提，与 nginx 的对照，HAProxy 到 nginx 组合的最小语义与工作量评估 |
| `docs/iv-viii-a.md` | IV-VIII-A 报告：HAProxy 的转发决定 D 与写出 W 的函数模型，输出的合法性、对应与前缀性质，`ser` 的表达范围限制，新增可信前提与关口评估 |
| `docs/iv-viii-b1.md` | IV-VIII-B1 报告：nginx 双请求定理对 `ser` 的依赖清点与推广，HAProxy 输出到 nginx 输入的接口定理、见证与剩余前提 |
| `docs/iv-viii-b2.md` | IV-VIII-B2 报告：HAProxy 后端连接的函数模型，排列 R 的定理，来源对应、结束方式、见证、新增可信前提与组合前验收 |
| `docs/iv-viii-c.md` | IV-VIII-C 报告：两个客户端请求经过 HAProxy 到 nginx 的端到端对应，执行域、来源绑定的调度规则、内容、边界与来源三组定理、见证、前提审查与关口 |
| `docs/iv-ix-a.md` | IV-IX-A 报告：HAProxy 到 nginx 的连接作为 HF 连接运行，任意文本的读取、输出持久的推导、两跳并列、见证、可信前提与关口 |
| `docs/iv-ix-b.md` | IV-IX-B 报告：HAProxy 转发的请求与 HF 代理义务 `FwdReq` 的 18 项逐项核对，状态表、差异与反例、交还 HF 的问题、可信前提与关口 |
| `docs/iv-ix-final.md` | IV-IX-FINAL 总报告：HAProxy 到 nginx 请求方向（IV-VIII、IV-IX）的冻结接口、执行域、被定理取代的假设、可信前提、可以与不能引用的说法、闭合状态 |
| `docs/iv-x-a.md` | IV-X-A 报告：HAProxy 的执行记录与 SD-II 转发关联 `FwdC` 前三项的对应，六个关口问题，IV-O390 的责任划分，移交 SD-II 的内容 |
| `docs/iv-x-b.md` | IV-X-B 报告：HAProxy 到 nginx 同一次执行上的两跳请求一致性与转发一致性，未完成读取的证据缺口，SD-II-R-III 适配，`FwdCorr` 的粒度，完整 `HCC` 的剩余证据 |
| `docs/iv-x-c1.md` | IV-X-C1 报告：HAProxy 响应的归属与回传，新增前提的责任表，规则关闭后的反例，有条件的完整 `HCC2` 与 SD-II-R-IV 适配，IV590 关口 |
| `docs/iv-x-c2.md` | IV-X-C2 报告：nginx 响应生成与请求的对应，HAProxy 响应输出的函数模型，从 nginx 的响应到客户端读回，内容相同与不同的见证，前提审计 |
| `docs/iv-x-c2-hcc.md` | IV-X-C2 与 HCC v1 的对接：四份请求视图与四份响应视图，判定的充要条件，前提清单与最终关口 |
| `implementations/haproxy/h1/bridge/` | IV295–IV299：标签机的头部阶段与参考读法逐阶段比较，见证与 CONNECT 反例，标签机上的两个请求；IV696：`MachStop` 证明仍在等待的头部调用没有越过第一个空行；与 `h1/` 一起构建 |
| `implementations/delta/` 中 IV-XIV 的文件（IV1016 起） | `DeltaLaidEdge` 是满足 `Laid` 的最少事实，说明提取的完整性须另外证明；`DeltaTable` 由两张表的条件得到 `Laid`；`DeltaAnyRead`、`DeltaAnyText`、`DeltaAnyLog`、`DeltaAnySpans` 是客户端写任意字节时 HAProxy 读到什么、写给 nginx 什么，`DeltaAnyState`、`DeltaAnyTab` 是每个时刻的表，`DeltaAnyOn` 说明表只增不改，`DeltaAnyHalf` 是只读到一部分的消息，`DeltaAnyRefuse` 加入 HAProxy 的拒绝；`DeltaAnySafe` 是任意字节的客户端下的总定理，`DeltaAnyAll` 说明提取没有遗漏，`DeltaAnyOld` 是与 IV-XIII 执行域的关系；`DeltaAnyStage` 是满足全部前提的解析器实例，`DeltaAnyRun`、`DeltaAnyWit` 是请求被拒绝的见证。`DeltaPend` 是总长未知的请求的事实与无失步定理，`DeltaPendTab` 由两张表得到它的条件，`DeltaPendWit` 是可达见证。`DeltaChunkOut`、`DeltaChunkMsg`、`DeltaChunkHead` 是 HAProxy 写出的分块请求，`DeltaChunkRead` 是它读到的头部，`DeltaChunkNgx` 是 nginx 对写出内容的读取；`DeltaChunkRun` 把两者接到 IV-XIV-B 的运行上并给出表，`DeltaChunkContent` 是内容的对应，`DeltaChunkSafe` 是总定理与旧域的嵌入，`DeltaChunkAll` 说明提取没有遗漏，`DeltaChunkWitNgx`、`DeltaChunkWit` 是见证。这几个文件中 `DeltaAnySafe`、`DeltaAnyAll`、`DeltaAnyOld`、`DeltaAnyWit`、`DeltaPend`、`DeltaPendWit`、`DeltaChunkSafe`、`DeltaChunkAll`、`DeltaChunkWit` 也引用 SD 2.0 的失步。IV-XIV-D2-B：`DeltaSeqHap`、`DeltaSeqNgx` 是一条连接上任意多个请求时两个程序的步骤；`DeltaSeqMsg`、`DeltaSeqPut`、`DeltaSeqNow` 是写出的文本；`DeltaSeqJoint` 是联合执行与消息的排列；`DeltaSeqHead`、`DeltaSeqRead`、`DeltaSeqAns` 是响应的归属；`DeltaSeqCut`、`DeltaSeqTab`、`DeltaSeqHalf` 是事实提取；`DeltaSeqSafe`、`DeltaSeqAll`、`DeltaSeqWide` 是没有失步、已建模的行为提取没有遗漏与扩大后的执行域；`DeltaSeqWitHap`、`DeltaSeqWitNgx`、`DeltaSeqWit` 是见证；`DeltaChunkCut` 说明截断在停止发送时登记 |
| `implementations/nginx/model/SpecNextBuf.v`、`implementations/nginx/model/SpecJoin.v`、`implementations/nginx/model/SpecJoinWit.v` 与 `ngx_http_create_request-proof` 的 `NextBuf.v` | IV252–IV254、IV259：下一请求所在的整个缓冲区、任意起点的请求行、头部出口的记录 `ExitRep`、见证用的字节；`ngx_http_set_keepalive` 返回后缓冲区不变的证明 |
| `implementations/nginx/e2e/SemEntry.v` | IV255、IV257：由请求行与头部循环的 VST 合同，从任意起点到空行的调用者运行与内存对应 |
| `implementations/nginx/proofs/ngx_http_process_request_line-proof/Verif_process_line_new.v` | IV228、IV253：由新请求的记录、`ngx_http_set_keepalive` 返回的缓冲区得到请求行循环的不变式 |
| `implementations/lifecycle/`、`scripts/check-iv-life.sh` | IV191–IV930：请求在两个调用者中的生命周期，与同一连接上的两个请求。`NgxLife`、`HapLife` 只陈述已有事件，`NgxReuse`、`HapReuse` 写明复用条件，`NgxEntry` 证明从缓冲区中间开始的请求对应单请求的运行，`NgxInit` 由 `ngx_http_create_request` 的合同得到初始字段，`NgxHand` 由 `ngx_http_set_keepalive` 的合同得到剩余字节，`NgxBody` 由正文结束时的两份合同得到 `NgxHand.Left`，`NgxExit` 由头部出口的记录得到 `NgxBody.InPlace`，`NgxTwo` 汇总双请求执行与它的对应条件，`LifeHS`、`ConnHS`、`NgxTwoHS` 映射到 HS 与 `SFDiscard`，`NgxTwoHS` 含双请求主定理，`NgxTwoHF` 把双请求执行对应到 HF 的服务器运行，`NgxTwoSafe` 把 HS 的安全性质转移到双请求执行，`HapMany` 是 HAProxy 一条连接上的任意多个请求，`HapServer` 把它对应到 HF 的服务器运行，`ConnSafe` 是与实现无关的客户端与联合运行接口，`HapSafe` 把 HS 的安全性质转移到它，`HapOutput` 证明 HAProxy 写给服务器的字节是哪一个请求，`HapForward` 把它与客户端请求对应，`HapNgx` 把这些字节原样作为 nginx 的输入，`HapBackConn` 证明多个请求在一条后端连接上的排列，`HapOrigin` 把后端消息绑定到客户端请求的序号，`HapToNgx` 证明两个请求从客户端到 nginx 的端到端对应，`HapKeep` 证明被复用的后端连接上前面的请求都持久，`NgxTextHF` 把 nginx 到 HF 的对应推广到任意合法文本，`HapToNgxHF` 给出第二跳的 HF 连接运行，`HapOptions` 给出输出的连接选项，`HapLength` 证明长度字段的文本，`HapRules` 逐项核对 HF 的代理转发义务，`HapToNgxRules` 把它接到两跳的运行，`HapToNgxFinal` 把请求方向的结论合成一条陈述，`HapFwdRec` 从附着步骤提取转发记录，`HapFwdObs` 给出两份写方记录，`HapFwdC` 把它们对应到 SD-II 的 `FwdC`，`HapFwdRules` 划分调度规则的责任，`ReqProj` 是 SD-II 判断的请求投影，`HapReads`、`NgxReads` 给出两个读方的读取记录，`HapReqC` 证明两跳的请求一致性，`HapReqHop3` 适配 SD-II-R-III，`HapFwdKeeps` 审查转发对应关系保留的信息，`HapRelay` 从流的状态推出响应的归属与回传，`HapRespSrc` 对接服务器生成的响应，`HapRelayRules` 是相同内容响应的见证与各条规则的反例，`HapRespObs` 给出 SD-II 的响应观察并合成 `HCC2`，`HapRespHop4` 适配 SD-II-R-IV，`NgxRespGen` 是 nginx 响应生成的控制模型，`RespText`、`NgxRespText` 给出响应文本与它的读法，`NgxServed` 由它们推出服务器接口，`HapRespOut` 是 HAProxy 的响应输出，`NgxToClient` 把 nginx 的响应接到客户端的读取，`HccMap`、`HccView`、`HccConn` 给出 HCC v1 的观察映射、请求视图与连接上的响应视图，`HccLife` 用它们判定双向执行，`CloseRules`、`NgxClose`、`HapClose` 是两个程序决定连接关闭的控制状态，`HccClose` 由它们推出关闭的次序并给出判定，`NgxJoint` 是 nginx 一次执行中的请求与响应，`HapPtr` 是 HAProxy 的流对象与指针，`HccJoint` 由它们得到不含编号对应的判定，`HeadEnd` 找到头部区的末尾，`HapPartial`、`NgxPartial` 给出两个程序读到请求的哪里，`HapStops` 证明参考头部阶段满足所需的前提，`HccPartial` 由它们得到不需要选择未完成读取的判定，`RespEvents`、`RespCut` 是响应事件的清单与文本切分，`NgxInterim`、`HapInterim` 是含 `100 Continue` 的两个程序模型，`HccExpand`、`HccMerge` 给出多事件的 HCC v1 观察，`HccInterim` 由它们判定含信息性响应的执行，`HapFeed` 是请求尚未到齐就开始转发的 HAProxy 模型，`HapFeedOut`、`HapFeedSrc` 给出写出的内容与来源，`HccFeed` 是客户端、HAProxy 与 nginx 的时序并接到判定，`NgxLate` 是 nginx 在头部之后读取正文的步骤，`NgxLateRun` 是正文晚到之后的连接复用并对应到先前的执行，`NgxLateNext` 证明请求边界与剩余字节的交接，`HccLate` 把它们接到三方时序与判定，`NgxEarly` 加入早于正文的最终响应，`NgxFate` 加入决定连接去向的字段与正文字节的记录，`NgxEarlyNext` 给出其后的请求边界，`HccLess` 是关于较少信息的 HCC v1 记录的事实，`HccEarly` 接到三方时序与判定，`HapNums`、`NgxPlace`、`HapWire` 给出未完成请求的编号、位置与连接文本，`HccWhose` 由它们得到端到端归属，`WireLen`、`BodyCount` 说明按长度读的请求不需要计数的条件，也不需要连接总字节数的上限，`NgxOctets`、`HccOctets` 给出正文字节在连接上的位置与状态，`HccXLess` 是关于 HCC-X v0.1 的事实，`HccXSeen` 从执行提取 HCC-X v0.1 的观察，`HccXRun` 在一次执行上判定它，`NgxSpans`、`HapSpans` 给出两个程序中每个请求与每条消息占据的区间，`HccXLook` 只从列表推出判定，`HccXSafe` 由它们得到任意执行的判定，`HapTaken` 给出 HAProxy 读取客户端请求的位置，`HapReason` 给出回传响应的原因短语的来源，`HccClient` 是客户端的接收与解析，`HccTwoLook` 只从列表推出第一跳的判定，`HccTwoSeen` 从执行提取两跳观察与转发记录，`HccTwoFirst` 是第一跳的定理，`HccTwoSafe` 得到整链的判定，`HccTwoFinal` 是 IV-X 的统一引用入口，`RplyLook`、`NgxShut`、`RplyPlus`（IV-XII-B）给出响应读到哪里、nginx 何时停止写出，以及加上读取进度与关闭时刻的运行，`RplyPart`、`RplyStream`、`RplyCli`（IV-XII-D）给出响应的一部分、随到随转发的运行，以及客户端对不完整响应能判断什么，`LifeWit`、`ConnWit`、`ExitWit`、`TwoWit`、`HFWit`、`SafeWit`、`HapServerWit`、`HapSafeWit`、`HapForwardWit`、`HapNgxWit`、`HapBackWit`、`HapToNgxWit`、`HapToNgxHFWit`、`HapRulesWit`、`HapReqWit`、`HapRespWit`、`NgxRespGenWit`、`NgxToClientWit`、`HccLifeWit`、`HccCloseWit`、`HccJointWit`、`HapPartialWit`、`NgxPartialWit`、`HccPartialWit`、`HccInterimWit`、`HccFeedWit`、`HccLateWit`、`HccEarlyWit`、`HccEarlyTwo`、`HccEarlyRun`、`HccPlainRun`、`HccXSafeWit`、`HccTwoWit` 是见证，`HapFwdHops` 含与 nginx 同一次执行的对接和见证；脚本检查公理、加载关系与没有另立步骤关系 |
| `implementations/delta/`、`scripts/check-iv-xi.sh` | IV931–IV940：语义差分试点。`DeltaExact`、`DeltaHop`、`DeltaHopSafe`、`DeltaTwo`、`DeltaPath`、`DeltaSerial`、`DeltaObs`、`DeltaPict`、`DeltaRows`、`DeltaPart`、`DeltaLead`、`DeltaBack` 是协议层，不加载任何实现：前四个给出单跳与两跳的安全定理，中间五个把一串往返构造成 HF-X 执行并算出它的观察，`DeltaPart`（QA-IV）在后面接上下一个请求的一部分，`DeltaLead`（QA-IV）让一条带进度的执行随递增的计数延伸，`DeltaBack`（QA-IV）给出 SD-2.0 的归还条件；`DeltaSem` 是差分的规则与执行；`DeltaText`、`DeltaEvs`、`DeltaLife`、`DeltaCover` 把 IV-X 的静止状态整理成往返；`DeltaFinal` 是主定理；`DeltaAwait`（QA-IV）是下一个请求只到了一部分时的对应；`DeltaOnward`、`DeltaFollow`（QA-IV）是客户端到 HAProxy 的请求方向：任意可达状态的对应，沿实现的执行延伸；`DeltaClauses` 是被替换的条款与覆盖的界线；`DeltaWit`、`DeltaChain` 是负向对照。IV941–IV950（IV-XII-A）：`DeltaDuo`、`DeltaEnds`、`DeltaEndsEx`、`DeltaMute` 是协议层，依次为含响应的可延伸执行、五类消息终点及其例子、HF-X 不能跟随的延伸；`DeltaNgx`、`DeltaTexts`、`DeltaWhose` 是实现一侧的事实（nginx 的读写进度、消息列表只增不改、响应的来源）；`DeltaUp`、`DeltaDown` 是两条连接各自的对应，`DeltaBoth` 把两者合在一次运行上；`DeltaForkEx`、`DeltaBothWit` 是具体例子。IV951–IV960（IV-XII-B）：`DeltaPast` 是给定历史中响应的来源，`DeltaReply` 把 `RplyPlus` 的读取位置与关闭对应到 HF-X，`DeltaReplyWit` 是两个程序实际移动的见证。IV961–IV970（IV-XII-C）：`DeltaShut`、`DeltaSide` 是协议层，让执行在关闭之后继续延伸；`DeltaSent` 区分生成与实际发送；`DeltaJoint` 是给定历史的联合执行，`DeltaJointWit` 是它的见证与负向对照。IV971–IV980（IV-XII-D）：`DeltaStream` 说明 HF-X 能承载流式转发的哪些部分，`DeltaStreamJoint` 让联合执行随流式执行延伸，`DeltaStreamWit` 是流式完成与上游提前关闭的见证。IV981–IV990（IV-XII-E）：`DeltaGrow` 是协议层，让含未完成响应的执行沿计数延伸；`DeltaOpen` 说明开始转发时的状态，`DeltaFlow`、`DeltaFlowOn` 把流式执行的每一步对应到增量生成的事件；`DeltaFlowJoint` 是给定流式历史的联合执行、唯一生成步骤与决定时刻，`DeltaFlowWit` 是两种后续的见证。IV991–IV1000（IV-XII-F）：`DeltaFact` 提取实现历史的事实，`DeltaFirm` 说明定界决定的时刻与强承诺，`DeltaFactTR` 映射到 SD 2.0，`DeltaFactWit`、`DeltaFactTRWit` 是三种情形的回归。IV1001–IV1010（IV-XIII-A）：`DeltaLaid` 是事实在线上的次序，`DeltaSeen` 从实现状态直接读出事实并证明没有遗漏，`DeltaOwn` 说明读取的事实等于读方自己的记录；`DeltaCore` 证明 SD 2.0 的五项核心与行为有依据，`DeltaNoDesync` 是没有失步的总定理，`DeltaNoDesyncWit` 是回归见证。IV1011–IV1015（IV-XIII-FINAL）：`DeltaPartial` 是读方只读到一部分的消息，`DeltaPlaces` 按编号给出消息的位置并证明读取位置之前没有遗漏，`DeltaHalf` 把部分读取加入核心与行为。IV-R1–IV-R6：`DeltaReuse` 是对任意一对实现的定理。`DeltaGiveUp` 加入写方放弃没写完的请求。只有 `DeltaFactTR`、`DeltaFactTRWit`、`DeltaCore`、`DeltaHalf`、`DeltaReuse`、`DeltaGiveUp`、`DeltaNoDesync`、`DeltaNoDesyncWit` 引用 SD 2.0 的核心与失步。脚本检查公理、加载关系，对应证明没有用到 IV-X 的安全结论，IV-XII-A 的主定理没有用到 SD-2.0 的任何常量 |
| `implementations/models/`、`scripts/check-delta-i.sh` | DELTA-I：不提对端的角色模型。`common/`（`MsgText` 是响应文本，`Facts` 是通信事实，`Compose` 是端口与组合）；`nginx/`（`NgxSide` 是客户端一侧，两个角色共用，`NgxFacts` 是它的事实，`NgxOrigin` 是源站，`NgxNormal` 是见证，`NgxRefuse` 是源站的拒绝与错误响应，`NgxRefuseNormal` 是它的见证，`NgxEnds` 是请求在源站的结束状态，`NgxOctets` 是来自客户端的字节的分类，`NgxInst` 是请求实例的状态，`NgxUri` 是目标被拒绝的条件，`NgxLook` 是拒绝当步看过的位置；DELTA-III-C：`NgxContent` 是正文字节与内容位置，`NgxChunk` 是分块正文的步骤与源站，`NgxBodies` 是两个角色共用的内容守恒，`NgxChunkNormal` 是见证）；`nginx-proxy/`（`NgxProxy` 是代理的部分模型，`NgxProxyFacts` 是事实与上游连接的结构，`NgxProxyLife` 是请求与上游尝试的守恒，`NgxProxyOctets` 是来自服务器的字节的分类，`NgxProxyNormal` 是见证，`NgxProxyWide` 是也会拒绝客户端、也接受 HTTP/0.9 形式的代理，`NgxProxyVersions` 是它的见证，`NgxProxyChunk` 是接受分块正文的代理与上游请求的来源）；`haproxy/`（`HapProxy`、`HapFacts`、`HapNormal` 同样）；`joint/`（`HapCorr`、`NgxCorr`、`JointCorr` 是与 IV 组合的双向对应，`RoleRun` 是两种组合与见证；DELTA-II-A：`NgxReadsAs` 是源站对任意合法请求串的读取，`PxReads`、`ReqMade` 是代理读到的请求与由它写出的请求，`ReqAgree` 是请求方向的一致性，`RespHead` 是代理读出的响应头部，`RespAgree` 是响应方向的一致性，`PairRun` 是完整通信与非静止时刻的见证；DELTA-II-B：`ReuseAgree` 是连接复用时的结算与分隔、执行域，`PartRead` 是读到一半的消息，`PassOn` 是写给客户端的响应的来源，`PairTwo` 是同一连接上两个事务的见证；DELTA-III-A：`Octets` 说联合域内代理不丢弃响应的字节，`PartAll` 去掉部分读取的前提，`RoleEnds` 是事务在两个角色上的结束，`EarlyRun` 是源站提前回答的见证，`Refused` 是源站会拒绝请求时的联合执行；DELTA-III-B：`LineRead` 是源站怎样读代理写的请求行，`RefusedReads` 是双方对错误响应的一致解释，`RefusedLong`、`RefusedRun` 是联合拒绝的见证，`BothRefuse` 是双方都可拒绝的执行，`RefusedLook` 是被拒绝的请求看到了哪里、HTTP/0.9 形式的终点；DELTA-III-C：`NgxWire` 把逐字节的解码接到整段解析与文法，`ChunkReads` 说每个角色读完的第 n 个请求就是第 n 条消息，`ChunkPass` 是从客户端到源站的正文保持与请求对应，`ChunkRun` 是见证；DELTA-II-C：`common/` 的 `Hist` 是带时刻的历史，`CommFacts` 是通信事实接口；`ReadEnd` 是读方的定界决定，`PairFacts` 从联合状态读出事实并证明保持与时刻，`PairCause` 是消息身份与因果，`PairStop` 是截断与关闭，`PairOctets` 把取用与丢弃的事实接到字节分类上，`PairAll` 证明状态中的字节与各条记录都有事实，`PairSD` 是到 SD 2.0 的映射，`PairSDWit` 是它的见证，只有后两个引用 SD 2.0）。脚本检查每个角色实际加载的文件与用到的常量，以及公理 |
| `implementations/pair/`、`scripts/check-iv-pair.sh` | IV-XV（IV1200–IV1244）：客户端、nginx 代理、nginx 源站没有 SD 2.0 失步。`PairLined` 是与实现无关的通用定理；`PairPlace`、`PairInst`、`PairCover`、`PairSafe` 是上游连接与代理内部；`FrontReads`、`ClientTexts`、`ClientRun`、`GoodText`、`ClientOwn` 是客户端自己的执行；`WholeLined`、`WholeSafe` 是整条链路，`WholeBefore` 证明 DELTA-O13-B、O13-C 之前的执行域包含于现在的执行域；`PairBound`、`WholeBound` 把转发与自产响应绑定到各自的位置；`ClientTold` 说明到达客户端的每个字节处于什么状态、客户端的每一步产生什么事实；`WholeWit` 是见证。见 [`iv-xv.md`](iv-xv.md)。IV-XVI（IV1245–IV1261）把它迁移到 SD 2.1：`ConnSide` 是一条连接的事实、来源与使用，`ConnRun` 是连接的种类，满足 `TRLink.Lawful`；`ConnDrawn` 是代理每一步从上游缓冲区取走的八位组；`FrontEnd` 说明代理确定的结尾就是客户端请求的结尾；`WholeConn` 是客户端连接与上游连接；`LinkRun` 把各条连接合成 `TRLink.JRun`，不提实现；`WholeLinks` 是在 `ConnSide.conn_side` 接口上没有 SD 2.1 失步的结论；`JobNo` 用处理程序的启动次数核对编号；`LinkWit` 是正常执行与错误登记的见证。见 [`iv-xvi.md`](iv-xvi.md)。IV-XVII（IV1262–IV1267）是源站可以拒绝请求时的 SD 2.0 判定：`RefusedFacts` 是事实怎样变化，`RefusedLined` 是条件与结论，`RefusedWit` 是 DELTA 的拒绝见证。见 [`iv-xvii.md`](iv-xvii.md) |
| `docs/delta-i.md` | DELTA-I：独立的实现差分语义库：范围、资产盘点、R/D/E/G/U 差分清单、三个角色模型、与 IV 的对应、义务与验收 |
| `docs/delta-ii-a.md` | DELTA-II-A：nginx 接 nginx 的消息对应：执行域、前提与结论、见证、两个方向的一致性定理、没有覆盖的部分与验收 |
| `docs/delta-ii-b.md` | DELTA-II-B：nginx 接 nginx 的连续事务：生命周期的源码审计、同一上游连接上两个事务的见证、守恒与隔离与下游因果三条一般定理、非正常终止、验收与交接 |
| `docs/delta-ii-c.md` | DELTA-II-C：nginx 接 nginx 的通信事实：接口、带时刻的历史、字节与定界的时刻、因果、中止与关闭、到 SD 2.0 的映射、IV 交接表 |
| `docs/delta-iii-a.md` | DELTA-III-A：解除默认配置建模的人为限制（第一批）：长期目标、限制的四种来源与 32 项清单、模型扩展、角色各自的生命周期、协议版本审计、下一批 |
| `docs/delta-iii-b.md` | DELTA-III-B：拒绝与错误响应的语义：拒绝规则的依据登记、请求实例的状态、代理的拒绝、HTTP/0.9 与 1.0、联合拒绝的见证、对错误响应的一致解释、构建与配置的分开记录、义务状态 |
| `docs/delta-iii-c.md` | DELTA-III-C：分块的请求正文：资产审计、消息字节与内容字节、两个角色的正文生命周期与守恒、上游请求的生成、请求方向的联合对应、见证、IV 交接 |
| `implementations/haproxy/h1/theories/MachExt.v`、`MachRun.v`、`MachSim.v`、`MachStage.v`、`MachObs.v`、`MachWit.v` | IV102–IV109：标签机的结果只由消费的字节决定；读成头部与 trailer 阶段（`mach_ok`、`mach_total`、`body_head`）；运行的定理与见证 |
| `docs/iv-mi3-assessment.md` | MI3-E01–E04：写方组件语义（MI-3）的可行性评估，不含新证明 |
| `docs/iv-v8.md` | IV-II-C2-A 报告：独立语义的接口、覆盖范围与可信前提 |
| `implementations/nginx/pc-source/keepalive-writes.tsv`、`scripts/check-keepalive-writes.py` | IV11：连接保持相关字段的全部直接赋值，与源码双向比较 |
| `implementations/nginx/model/SpecHeadersIn.v` | IV22、IV23、IV26：nginx 头部处理函数表、单次调用与查表的程序关系、`Lines`、`dispatch_static` |
| `implementations/nginx/bridge/IVNgxHand.v`、`implementations/nginx/bridge/IVNgxHandPES.v` | IV24–IV30：单次调用、分派与列表组合的对应定理，`HandP`、`hand_contract`、`local_contracts_h`；`nh_pes_h` |
| `implementations/nginx/e2e/HandLink.v` | IV24、IV25、IV28、IV29：一体化内核中三个处理函数的合同（读法在 `SemHand.v`）与连接模型合并，得到 `hand_contract_c` 与连接级证据 |
| `implementations/nginx/model/SpecTarget.v` | IV32–IV34：请求行解析函数的指针标出的原始 target（`TargetP`），与输入历史、分隔符、调用方缓冲区的关系 |
| `implementations/nginx/model/SpecUpstream.v` | IV171–IV177：nginx 写给上游的字节，组装 `Assembles`、连接前提 `Sends`、分段 `w1`、发送机器 `UStep`；与 C 合同的连接在 `Verif_pcr_writer.v`；见 `docs/iv-v-b.md` |
| `implementations/nginx/bridge/IVNgxTarget.v`、`implementations/nginx/bridge/IVNgxTargetConn.v`、`implementations/nginx/bridge/IVNgxTargetPES.v` | IV33、IV35–IV40：`target_contract`、URI 与 target 的关系、`local_contracts_t`；连接级证据；`nh_pes_t` |
| `implementations/nginx/model/SpecHostCheck.v` | IV42：请求行 Host 检查的程序侧关系 `HostP`，被调函数的合同 `HostCheck`，指针的位置 `host_seg` |
| `implementations/nginx/model/SpecProcessHost.v`、`implementations/nginx/proofs/ngx_http_process_host-proof/`、`implementations/nginx/clight/ngx_http_process_host-proof/` | IV45、IV46：`ngx_http_process_host` 的六种结局、VST 合同与证明、C 副本 |
| `scripts/check-host-copy.py` | IV45、IV55、IV56：三个头部处理函数的 C 副本与 nginx 源码逐词比较 |
| `implementations/nginx/bridge/IVNgxHost.v`、`implementations/nginx/bridge/IVNgxHostConn.v`、`implementations/nginx/bridge/IVNgxHostPES.v` | IV44、IV47–IV49：`host_contract`、两处 Host 的组合、`local_contracts_s`；连接级证据；`nh_pes_s` |
| `implementations/nginx/e2e/HostLink.v` | IV43–IV49：一体化内核中两处 Host 检查（读法在 `SemHost.v`）与连接模型合并，得到 `host_line_of` 与连接级证据 |
| `implementations/nginx/model/SpecPrhCall.v` | IV52、IV54：`process_request_header` 的调用关系 `PrhP`，输入的对应 `Rep`、环境条件 `Env`、精化 `prh_contract` |
| `implementations/nginx/bridge/IVNgxPrh.v`、`implementations/nginx/bridge/IVNgxPrhConn.v`、`implementations/nginx/bridge/IVNgxPrhPES.v` | IV53、IV58、IV59：处理函数结果到调用输入（`handed_over`）、接口 `PrhOf`、`local_contracts_p`；连接级证据；`nh_pes_p` |
| `implementations/nginx/proofs/ngx_http_process_connection-proof/Verif_ua.v`、`implementations/nginx/proofs/ngx_http_process_unique_header_line-proof/Verif_proxy.v` | IV55、IV56：User-Agent 与 Proxy-Connection 处理函数的函数体证明 |
| `implementations/nginx/e2e/PrhLink.v` | IV53–IV60：一体化内核中其余三个函数（读法在 `SemPrh.v`）与连接模型合并，得到 `local_contracts_all` 与连接级证据 |
| `implementations/nginx/bridge/IVNgxObs.v`、`implementations/nginx/bridge/IVNgxObsConn.v` | IV-F12：连接模型只依赖头部整理结果的三个分量 |
| `implementations/nginx/bridge/IVNgxAgent.v` | IV-F11：头部调用者保存的值不以空格结尾，不含 NUL |
| `implementations/nginx/bridge/IVNgxReqState.v`、`implementations/nginx/bridge/IVNgxState.v` | IV62–IV70：共享请求状态与五个阶段 `JRun`；联合精化与联合存在性，以单次调用的合同为前提 |
| `implementations/nginx/e2e/StateMem.v`、`implementations/nginx/e2e/StateMem2.v`、`implementations/nginx/e2e/StateCs.v` | IV61、IV65：六个处理函数在同一块共享内存上的合同；三个单元的结构体一致 |
| `implementations/nginx/e2e/StateLine.v`、`implementations/nginx/e2e/StateLink.v` | IV63、IV64、IV66–IV70：请求行到共享状态的交接；取程序关系的联合精化与联合存在性 |
| `implementations/nginx/e2e/TargetLink.v` | IV38–IV40：一体化内核中从 VST 合同的后置条件读出的 target（`SemTarget.v`）与参考读者合并，得到 `c_target_of` 与连接级证据 |
| `implementations/nginx/pc-source/headers-in-table.tsv`、`scripts/check-headers-in-table.py` | IV22：处理函数表，与模型和源码双向比较 |
| `docs/pc-cross-build.tsv`、`scripts/check-cross-build.py` | IV-F03：需要两个构建的结论，共享接口的一致性检查 |
| `docs/pc-layers.tsv` | IV-F04：分层结论的数据，由 `scripts/pc-report.py` 写入报告 |
| `docs/iv-v3.md` | IV-II-B1 报告 |
| `docs/iv-v4.md` | IV-II-B2 报告 |
| `docs/iv-v5.md` | IV-II-B3 报告 |
| `docs/iv-v2.md`、`docs/iv-reference-reader.md` | IV-II-A 报告；参考读取器替换的逻辑边界（IV-F02） |
| `docs/iv-xv.md`、`docs/iv-xvi.md`、`docs/iv-xvii.md`、`docs/entry/ivpair.md` | IV-XV 报告、IV-XVI 报告（迁移到 SD 2.1）、IV-XVII 报告（源站拒绝之后的判定）与入口文档片段 |
| `scripts/check-iv.sh`、`docs/iv-v1.md`、`docs/entry/iv.md` | 具体实现验证 IV：公理审计、IV-I 基线报告、入口文档片段 |
| `scripts/check-mt.sh`、`scripts/mt-indep.py` | MT 检查：无 `Admitted` 与公理、`MTUniverse` 不依赖 FvHttp、基础文件只依赖 Stdlib/PF/PS/MT、全部结论闭合、文档引用存在；独立性审计（基础文件不含候选定义，`MTToy` 与 SD v1.0/DA 的标准与 SD 互不引用） |
| `scripts/mt-freeze.py`、`docs/mt-v1-freeze.txt`、`docs/mt-final.md` | MT181、MT189（MT v1.0）：核心定义（`Print`）与 `docs/mt-final.md` 第 11 节所列定理的陈述（`Check`，不含证明）沿 MT 定义传递展开后的文本与 SHA-256；并核对陈述中含经典或选择原则的结果清单。`check-mt.sh` 运行 `--check` |
| `docs/mt-v1.md`、`docs/mt-v2.md`、`docs/mt-v3.md`、`docs/mt-v4.md`、`docs/mt-v5.md` | MT-I 阶段报告（MT01–MT10）；MT-I 复审修正与 MT-II-A 报告（MT-F01–MT-F04、MT11–MT20）；MT-II-B 报告（MT-F05–MT-F07、MT21–MT30）；MT-II-B 复审修正与 MT-II-C 报告（MT-F08–MT-F10、MT31–MT40）；MT-II 收尾与 MT-III-A 报告（MT-F11、MT-F12、MT41–MT50） |
| `docs/ps-v2.md` | PS-II-A 阶段报告：规范符合性与安全保证归属，PS-I 各结论的重新归属 |
| `scripts/ip-freeze.py`、`docs/ip-v1-freeze.txt`、`docs/intent-preservation-summary.md` | IP-VI-B（IP v1.0 — Frozen）：54 个 `theories/IP*.v` 的字节 SHA-256、每个文件的结论数、1139 条结论名单（`--write` 生成，默认检查；任何改动或新增 IP 文件都失败）；IP 分支总结（核心结论、定理地图、信息损失表、假设审计、开放问题登记） |
| `scripts/il-freeze.py`、`docs/il-v1-freeze.txt`、`docs/interoperability-language-summary.md` | IL-F05（IL v1.0 — Frozen）：28 个核心定义（`Print`）与 `theories/ILConsolidate.v` 的主定理陈述（`Check`，不含证明）沿 IL 定义传递展开后的 SHA-256（`--write` 生成，`--check` 由 `check-il.sh` 运行）；证明、辅助引理、新增实例与文件不受影响 |
| `scripts/da-indep.py` | 打印 `DADefs` 每个定义的完整闭包，检查禁止清单，生成共享载体列表；检查 `DAEvent` 的定义不用任何 FvHttp 定义 |
| `theories/DALogic.v` | DA11–DA12：`PairCover` 与 `MaxAt` 在可判定起点下等价；正面安全性质 `NoBV` 与违反性质的构造性关系，H1 上可判定；见 `docs/da-carrier-v1.md` |
| `theories/DAEvent.v` | DA14：不含锚点、足迹的抽象事件历史与安全性 `EvSafe`，一般历史与顺序流可达历史 `SeqHist` |
| `theories/DAAbs.v` | DA15–DA18：事件历史到 SD 载体的抽象 `alpha`，保持与反射（各自前提的必要性），信息损失 |
| `theories/DAMinimal.v` | DA19：载体极小性，起点、足迹、接收重数必要，编号与顺序冗余 |
| `theories/DAH1.v` | DA21–DA27：H1 可表示事件历史 `H1Rep`、H1 配置与事件历史的双向映射与往返、两条到 SD 载体路径的一致、`EvSafe` 与 K3、NoBV 的等价；见 `docs/da-h1-v1.md` |
| `theories/DAH1Min.v` | DA28–DA29：H1 上起点可由足迹恢复，两个极小充分字段选择 |
| `theories/DAMuxEvent.v` | DA33–DA35：多路复用事件表示（流令牌、无序单元，不用任何仓库定义）、令牌原则与单元原则的比较；DA46–DA47 的骨架与诚实性分解（`obs_exact`）；见 `docs/da-mux-v1.md`、`docs/da-h2obs-v1.md` |
| `theories/DAMux.v` | DA32、DA36–DA39：到 SD 载体的参数化抽象 `beta`、保持与反射、`EvSafe` 是位置身份的特例、信息损失 |
| `theories/DAMuxH23.v` | DA36：H2、H3 的 SD 载体是 `beta` 的像；在已有完整性定理下只剩「同一流不提交两次」 |
| `theories/DAH2Obs.v` | DA43–DA49：H2 观察充分性：独立贡献关系 `Assigned`、与观察足迹的比较、判定一致的确切条件（`Honest`）、实际提交时刻、相对最小表示；见 `docs/da-h2obs-v1.md` |
| `theories/DAH3Obs.v` | DA52–DA59：H3 身份有效性（出现、产生、提交）、`h3_w` 与 `h3_wn` 下判定的关系、独立字节归属 `Attr3` 与来源标签在实际提交时刻相等、流身份恢复、相对最小表示；见 `docs/da-h3obs-v1.md` |
| `theories/DAExternal.v` | DA66–DA67、DA74–DA75：文献读法 `Hidden`、`Overread`、`DupRead`（不用 SD 谓词）与 `BoundaryViolation` 的关系（穷尽、可单独出现、不互斥），¬`HopSI` 与 ¬`Exclusive` 分别对应的读法；见 `docs/da-external-v1.md`、`docs/da-external-v2.md` |
| `theories/SecObs.v` | X01：链的统一观察对象 `cobs`（第 1 跳、第 2 跳、生命周期分开）上的五个谓词；最小充分集 {Boundary, Request, Origin, Connection}（`five_from_four`），四条各自不可去掉（`obs_indep_*`）；链模型的观察满足全部五条（`chain_obs_secure`，`ConnO` 对任意位置的关闭成立）；联合执行中关闭后提交与写出不再变化（`trace_closed_frozen`） |
| `theories/ChainOrigin.v` | X03：联合轨迹中的三方独立来源记录。端到端 `Semantic` 当且仅当后端与前端记录一致（`chain_trace_semantic_iff`），每跳一致充分不必要（`chain_trace_origin_hops`、`chain_trace_hop_origin_not_needed`），可达状态上的不一致见证（`chain_trace_origin_mismatch`） |
| `theories/ChainRelay.v` | X02：联合轨迹与 V 系列批处理中继的对应。nginx 的写出是 `ngx_relay_close` 的前缀（`chain_trace_relay`），后端提交是其上批处理流的前缀（`chain_trace_relay_back`、`chain_trace_hop2`），RFC 后端的端到端关系由 `ngx_e2e_chain` 原样得出（`ngx_rfc_chain_trace_e2e`） |
| `theories/H2Chain.v` | X04–X07、Y01–Y03：HTTP/2 客户端 → nginx → HTTP/1.1 后端作为一个执行系统。放宽写出类上的 RFC 忠实性 `spec_full_exact_ws`，nginx 实际字节上的版本 `spec_full_exact_ws_sp`；每条流的输入由本次运行的帧给出（`in_frame`、`in_run`，HPACK 按连接状态解码），`hreach_inputs`、`h2_commit_input_bound`、`h2_commit_fields_exact`、`h2_commit_body_exact`；nginx 的实际 H2 翻译 `h2tr`；跨协议关系 `R_h2`；`h2_chain_corresp`（及 `qw_bytes_sp` 实例 `h2_chain_corresp_sp`）：每个后端提交有且仅有一个前端流，且不同提交对应不同流；target 条件只要求本次运行的写出（`rt_ok`） |
| `theories/H2Run.v` | X08、Y01：HTTP/2 联合系统的可执行步与一次具体运行 `chain_h2_witness`（帧载荷带 HPACK 编码的字段块与 DATA；两个并发流，完成顺序与打开顺序相反，后端按 3、1 提交）；`chain_h2_witness_bound`：后端请求的内容与方法、target 来自本次运行的帧 |
| `theories/H3Chain.v` | X09、Y02：HTTP/3 的对应结论，复用 `H3XF`、`ngx_h3_fwd` 与 QPACK 状态：`h3_chain_safe`、`h3_chain_corresp`、`h3_chain_corresp_sp`；`h3_hrt_global_false`：原来的全称 target 前提在 `reject := fun _ => false` 这类配置下不可满足，现改为 `rt_ok` |
| `theories/H3Run.v` | Y04：HTTP/3 联合系统的可执行步 `j3run_sound` 与一次具体运行 `chain_h3_witness`（两条流，流 4 先于流 0 提交，内容来自本次运行的 DATA 帧），`chain_h3_witness_corresp` 实例化全部前提 |
| `theories/SFChain.v` | Y05：store-and-forward 的跨协议定理 `h2_chain_store_forward`、`h3_chain_store_forward`：提交时请求已完整到达并被接受，后端提交的就是那时到达的内容；Z06：`h2_commit_final`、`h3_commit_final`，提交时记录的内容在之后每个状态不变 |
| `theories/CrossOrigin.v` | Y06：跨协议的独立来源记录，经 nginx 的提交列表比较（`OriginAgree`）：`h2_origin_corresp`、`h3_origin_corresp`、`h2_origin_iff`；按位置比较在具体运行上失败（`h2_origin_positional_fails`、`h3_origin_positional_fails`） |
| `theories/XSpec.v` | Y07：三种前端共用的安全陈述 `XSecure` 与实例 `h1_xsecure`、`h2_xsecure`、`h3_xsecure` |
| `theories/H2Accept.v` | Z01：HTTP/2 的 nginx 接受（`H2ImplementationAccepted`）与 RFC 消息层接受（`H2RFCMessageAccepted`）分开定义，差异由兼容条件 `H2Compat` 列出：`h2_impl_rfc`、`h2_commit_accepted`；nginx 提交而 RFC 拒绝的可达运行 `h2_dev_commit` |
| `theories/H3Bound.v` | Z02、Z05：HTTP/3 字段节由本次运行的 HEADERS 字节读出（`QSectionBound`、`J3ReachB`）：`qpack_section_input_bound`、`h3_commit_fields_bound`；RFC 9204 静态表、RFC 初始表上的运行 `h3_chain_witness_bound` |
| `theories/ChainSecure.v` | Z03：组合规格 `ChainSecure`（XSecure、来源、边界、生命周期、提交被接受）在同一执行上的 H1/H2/H3 实例：`h1_chain_secure`、`h2_chain_secure`、`h3_chain_secure`；R02：`h3_chain_secure_bound`（`J3ReachB` 运行同时给出 `ChainSecure3` 与字段节绑定 `FieldsBound3`）；R03：H1 生命周期含后端关闭后状态冻结 |
| `theories/Sat.v` | Z07：最终定理前提的非平凡满足者：`h1_final_sat`、`h2_final_sat`、`h2_final_strict_sat`、`h3_final_sat`、`chain_secure_sat`；R03：`h2_origin_fires_sat`，两个不同来源、经提交列表一致的记录上来源条件实际生效 |
| `theories/H2Glue.v` | R01：联合输入模型 `in_run` 对帧拼装 `H2Wire.glue` 的独立单元语义 `u_run` 的精化：`in_run_glue`（全部接受时 HPACK 状态与各流首部节、内容、尾部节相同）、`in_run_ok_blk`、`in_run_ok_hst`（任意接受标志下 HPACK 状态相同）、`hreach_glue`；`glue_split_witness`：字段块拆在被拒 HEADERS 与 CONTINUATION 上，Z06 的读法失败 |
| `theories/StreamTrace.v` | F1：提前转发的单跳轨迹 `TStep`（待发字节是某个合法写出的前缀，`TDone` 完成，`TAbort` 中止并关闭）；`stream_safe`、`stream_no_pending_commit`：后端请求是已完成写出的前缀，待发字节不产生请求 |
| `theories/H2Early.v` | F3、F4：nginx 关闭请求缓冲时的 HTTP/2 → HTTP/1.1 联合系统 `EStep`；`ereach_treach`：第二跳是提前转发轨迹；`early_corresp`：后端每个请求属于一个已完成、已结束的流，满足 `R_h2`，不同请求对应不同的流 |
| `theories/H2EarlyRun.v` | F6：可执行步 `erun_sound`；`early_run_witness`：流未结束时线上已有未完成请求的字节，结束后后端得到 "hi"；`early_reset_witness`：请求体中途重置，之后任何后端事件都不产生请求 |
| `theories/H3Early.v` | F5：HTTP/3 的提前转发。`h3_done_app`、`view_app`、`front_view`：流的完整帧只增长，首部块不变、DATA 只增长；联合系统 `QStep`；`qreach_treach`、`early3_corresp`：后端每个请求属于一个已完成、已结束的流，经开始时的 QPACK 状态满足 `H3Req` 与 `R_h2` |
| `theories/H3EarlyRun.v` | F5：可执行步 `qrun_sound`；`early3_run_witness`、`early3_reset_witness`（同 HTTP/2 的两个运行） |
| `theories/Security.v` | 五条安全性质在 前端 → nginx → 后端 链上的陈述 `BoundaryI`、`RequestI`、`OriginI`、`OrderI`、`ConnI` 与证明：通用的 `chain_security`，实例 `ngx_rfc_security`、`ngx_hap_security`，轨迹部分 `ngx_rfc_connection_traces`；性质、前提、反例与外部假设的对照见 `docs/security-properties.md` |
| `theories/ClosePolicy.v` | V07：实现关闭策略的条件精化。附加关闭策略的读者 `with_close`；`close_policy_refines`：精化当且仅当抽象策略关闭蕴含具体策略关闭（条件精确），`close_policy_safe` 传递轨迹安全；nginx 实例 `ngx_close_refines`、`ngx_close_trace_safe`（任意 `early`）、`ngx_close_policy_matters` |
| `theories/HapFull.v` | V06 / U3（HAProxy）：HAProxy 后端的完整观察。`hap_req_agree_full` 加上版本与字段；`hap_full`、`hap_full_sp`：`qw_ok` 写出下（含 nginx 的「name: value」字节）HAProxy 读到 `Full` 前缀，字段名限于 `keep_hap`（`N_hap`）；`hap_drops_us` |
| `theories/ScopeCompose.v` | V06：不同实现观察范围的组合。任意后端的链 `ngx_chain_gen`，端到端范围是各跳范围的交（`ngx_chain_semantic`）；nginx → HAProxy 实例 `ngx_hap_e2e`，nginx 的转发范围含于 HAProxy 的（`ngx_scope_in_hap`），两者范围不同（`scope_strict`） |
| `theories/NgxPolicy.v` | V04：nginx 的字段级转发策略 `NgxPolicy`：未授权维度（方法、target、内容、`ngx_req_hidden` 之外的字段）保持，允许的修改（HTTP/1.1、Host、分帧、逐跳字段、trailer）按声明进行（`ngx_fwd_policy`）；中继的写出按位置是转发读入的策略像、数目相同（`ngx_relay_close_policy`），读入在关闭后停止（`ngx_reads_close_mr`、`ngx_relay_close_after_close`） |
| `theories/NgxE2E.v` | V05：前端 → nginx → RFC 后端的多跳组合 `R_e2e = req_sim ∘ NgxPolicy ∘ R_ngx`（`ngx_e2e_chain`）；共同观察范围 `N_e2e` 上在改写 `W_e2e hostv` 下的端到端 `Semantic`（`ngx_e2e_semantic`），连同两跳各自的 `Full`（`ngx_e2e`）；见证 `ngx_policy_rewrites` |
| `theories/RelayClose.v` | V01：带关闭标志的 nginx 中继 `ngx_relay_close`（提前关闭策略 `early` 为参数），写出是 `ngx_relay` 的前缀（`ngx_relay_close_prefix`），视图是 nginx 关闭读者所读的前缀（`ngx_relay_close_mr`），链定理 `ngx_hap_chain_relay_close`、`ngx_rfc_chain_relay_close`，见证 `ngx_relay_close_stops` |
| `theories/TraceFull.v` | V02：与 `req_sim` 相容的观察去掉存在量词（`profile_trace_safe_compat`）；完整请求语义上的 profile 轨迹安全 `h1_full_trace_safe_close`、`h1_profile_trace_semantic` |
| `theories/SpFull.v` | V03（U4）：nginx 真实写出的「name: value」字节上的 `Full`（`h1_full_sp`）与带关闭标志的轨迹版本 `h1_full_sp_trace_safe_close` |
| `theories/NgxFull.v` | U3（nginx）：nginx 后端的完整观察。`ngx_req_agree_full` 在 `ngx_req_agree` 上加版本与字段的一致；`ngx_full`：`qw_ok` 写出下 nginx 读到 `Full` 前缀（字段限于 nginx 保留的名字）；`ngx_drops_fields`：含下划线的字段名与 trailer 被丢弃 |
| `theories/Middle.v` | U2：中间件的读入 → 写出。通用读写系统在任意交错下每个时刻满足 `Relay`（`relay_reach`）；nginx 的读入转发循环 `ngx_relay` 满足 `Relay`、写出都在 `ngx_front` 中（`ngx_relay_relay`、`ngx_relay_front`、`ngx_relay_steps`）；无 `Relay` 前提的链 `ngx_hap_chain_relay`、`ngx_rfc_chain_relay`；分块函数丢内容的反例 `ngx_relay_part_needed` |
| `theories/CloseExec.v` | U5 加强：可执行语义的关闭标志是所接受请求的函数 `close_of`（`spec_close_canon`），带关闭标志的完备性 `spec_complete_close`，两个 profile 都接受时关闭标志相同 `spec_close_agree`，`profile_le` 下关闭标志相等的精化 `stricter_refines_close` |
| `theories/QpackStatic.v` | 生成文件（`scripts/gen-qpack-static.py`）：RFC 9204 附录 A 的 QPACK 静态表，99 项，nghttp3 与 ls-qpack 两份转写逐项一致才输出 |
| `theories/LegacyBridge.v` | 评审 R05：由 `scripts/check-legacy.sh --update` 生成，147 条旧形状配对定理各一个内核检查的 `ObsBy K_old` 桥接实例 |
| `theories/DownOrder.v` | U1：降级写出顺序 = 流提交顺序；带写出的运行 `H3XF`、`H2ReachF`（提交即转发），提交日志与写出逐项对应（`h3xf_log`），`h3xf_downgrade_order`、`h2f_downgrade_order` 证明 `DowngradeOrder`，`h3xf_h1_identity`、`h2f_h1_identity` 去掉该前提；nginx 的 H3 翻译写出都在 `ngx_h3_front` 里（`ngx_h3_downgrade`）；`downgrade_order_not_free`；独立调度 `QSched`：FIFO 保序（`qsched_fifo_order`），任取不保序（`qsched_pool_breaks`） |
| `theories/E2E.v` | 迁移 E05：抽象组件模型上的端到端定理 `e2e_system`（逐跳安全、中继与传递、身份唯一、临时事件 ⇒ 端到端前缀与身份对应），前提必要性 `e2e_relay_needed`、`e2e_trans_needed`，H1 两跳实例 `h1_chain_full`；`IdCorr` 由两端唯一性直接推出（`idcorr_of_unique`），加强版本 `e2e_safe_mapped`、`e2e_system_life`、`h1_chain_mapped` 用逐跳身份映射与任意位置的临时事件，`e2e_swap` 说明它严格更强；可信基分类见 `docs/trusted-base.md` |
| `theories/QpackH3.v` | HTTP/3 与具体 QPACK 连接的组合（第五轮复审 5.1、5.2）：动态表只向前走（`tbl_later`：插入、设置容量、确认），条目在绝对索引上内容不变（`do_insert_later`、`do_set_capacity_later`）；对同一字段节在更晚的表上**重新解码**，结果不变或变成 QdErr，只在引用的条目被逐出时才变（`qdec_sec_later`、`qdec_sec_later_or_err`、`qdec_sec_changes_only_by_eviction`），且这种变化在可达的表上确实发生，所以按重新解码理解时 `dec_later` 不成立（`redecode_breaks_dec_later`）；解码器连接 `qconn`（表、`Qpack.qsch_step` 调度、到达时记录的字段节、交付时解码一次并保存的结果），其调度就是 `qsch_run`（`qc_run_sched`），保存的结果是交付时的具体解码、不是阻塞，与现在重新解码的关系同上（`qc_stored_vs_redecode`）；H3 看到的解码器 `dq_conn` 按（流号, 序号）认出字段节、不看字节（`dq_conn_by_name`；只看字节的解码器在可达状态上必然对某个流给错答案，`bytes_binding_conflates`），在任意两个状态之间满足 `dec_later`；字节与登记字段节的内容对应 `SectionCorrespondence` 成立时，取到的结果就是该字段节的解码（`dq_conn_sound`、`h3_header_sound`）（`qc_dec_later`），所以请求流的结论一旦决定就不再改变（`h3_qpack_final_stable`）；条件进度：每个可达状态里，一个流等待的第一个字段节都被它自己的 RIC 卡住（`qsch_run_head`），所以等待字段节的 RIC 都已达到时该流队列为空（`qsch_stream_clear`），之后的事件不带该流新字段节、Insert Count 达到它等待的全部 RIC 时该流队列为空（`qsch_run_clear`），这样的事件总存在（有限次插入，`qsch_inserts_clear`）；提升到 H3：流已结束、字段节都已到达连接、插入到位后，`h3_outcome_q` 既不是 OWait 也不是 OBlocked（`h3_qpack_decides`） |
| `theories/Qpack.v` | QPACK（RFC 9204，H3-S7），复用 HPACK 的整数、条目大小与淘汰顺序；Required Insert Count 的阻塞（对 Insert Count）与合法性（对实际引用）分开判定；动态引用只在 `[已驱逐, RIC)` 窗口内有效，支持 post-base 引用（`field_ref_verdict`、`encoder_ref_verdict`、`post_base_reference_ok`、`evicted_entry_rejected`）；驱逐不能删掉最后一条未确认的条目（`kept_new_fits`）；连接上的阻塞流由模型从历史算出：等待中的字段节表、按流计数（同一流只算一次）、Insert Count 增长后按流内顺序放行（`block_section`、`unblock`、`same_stream_counts_once`、`one_stream_too_many`、`unblock_released`）；新到字段节是立即解码还是排队也由模型决定（`qsch_step`），对任意事件序列，已交付与等待中的字段节按流恰好是到达顺序、合起来是到达序列的排列，已交付的都已达到 RIC，阻塞流数不超过承诺（`qsch_run_stream_order`、`qsch_run_permutation`、`qsch_run_delivered_reached`、`qsch_run_within_promise`）；Required Insert Count 的解码逐行按 §4.5.1.1 的伪代码（`insert_count_rfc_example`）；静态表是参数 |
| `theories/Grpc.v` | gRPC over HTTP/2 的消息层：5 字节长度前缀的消息序列（流式读取与 DATA 切分无关 `feed_concat`，消息长度上限只拒绝 `gdecode_limit_irrelevant`）、请求头约束与 metadata（`grpc_read_req`）、响应与 Trailers-Only（`grpc_read_resp`：`grpc-status` 优先于 HTTP 状态，两条路径都查 Content-Type 与压缩一致性；文法另有 `grpc_resp_conforms`）；`grpc_client` 是两层读法的组合：先由 `h2_resp_stream` 按 HTTP/2 客户端读整条响应流（每个头部节经 `H2Resp.resp_headers` 与字段检查，完整响应经 `H2Resp.accept_resp`），再由 `grpc_of_h2` 读 gRPC 状态（`grpc_client_factors`）；读出状态就说明响应被 HTTP/2 层接受或是带映射码的复位（`grpc_status_is_h2_valid`），trailer 里的伪头字段、响应里的请求伪头字段、Content-Length 不符都判畸形（`client_rejects_pseudo_in_trailers`、`client_rejects_request_pseudo`、`ex_cl_mismatch_rejected`）；跳过 1xx、101 判畸形（`interim_skipped`、`client_rejects_101`），结束前的 RST_STREAM 经 `rst_to_grpc` 映射成状态，STREAM_CLOSED 没有状态（`stream_closed_has_no_status`、`client_is_read_resp`）；流尚未结束是另一个结果 `GPending`，与「已结束且无状态」的 `GNoStatus` 分开，除 `GPending` 外的结果都是终局（`grpc_pending_iff`、`grpc_no_status_iff`、`grpc_final_is_final`），`grpc_message_text` 对 `grpc-message` 做百分号解码；整条栈只决定接受与否 `grpc_server_profile_free`（新连接）、`grpc_server_st_profile_free`（任意 HPACK 状态）；见 `docs/grpc.md` |
| `theories/NgxGrpc.v` | nginx 1.31.10 `grpc_pass` 的转发模型（请求与响应两个方向）；`ngx_grpc_agree`：RFC 接收方读成 gRPC 调用、nginx 也接受的请求，后端读出同一路径、content-type 与消息，metadata 恰好少了 `ngx_passes` 不放行的；`ngx_grpc_resp_agree`；见证 `ngx_drops_underscore_meta`、`ngx_drops_expect_meta`、`ngx_te_substring`、`ngx_cl0_drops_status`，都在编译出的 nginx 上复现过（`validation/nginx-grpc`） |
| `theories/EarlyResponse.v` | 请求未收完时先回应（RFC 9113 §8.1.1、RFC 9114 §4.1.2）：`early_final_response_is_allowed` |
| `theories/PushCache.v` | 推送的响应何时可以存进缓存（RFC 9113 §8.4、RFC 9114 §4.6） |
| `theories/Translate.v` | 中间方在 HTTP/1.1 与 HTTP/2、HTTP/3 之间转换请求时必须构造什么，逐条证明 |
| `theories/Locality.v` | 降级反例能用哪些决策点：`TAgree`、`rfc_slice`，`slice_needs_body_framing` |
| `theories/Downgrade.v` | H2、H3 与翻译层（T）的决策点目录，降级查询的形状（`TransAgree`、`RouteAgree`） |
| `theories/DowngradeAgree.v` | 降级的正面定理：`BfClFromData` 下任何 H1 后端恰好读出翻译后的请求（`from_data_reads_one`），H2、H3 连接级的 `trans_agree_h2`、`trans_agree_h3`，候选见证 3 被否定（`witness3_refuted`），响应方向的翻译 `up_translate` |
| `theories/DowngradeChunked.v` | 降级翻译成 chunked（`BfChunked`）的一般定理：渲染合格时任何 H1 后端恰好读出翻译的请求（`chunked_reads_one`），检查渲染的翻译器对两种分帧都成立（`tagree_clean`），连接级 `trans_agree_h2_chunked`、`trans_agree_h3_chunked`，两种分帧混用（`mixed_stream_clean`） |
| `theories/DowngradeUnchecked.v` | 不检查渲染的翻译器（`BfClFromData`）：后端不把方法读成 CONNECT 时不会改切边界（`unchecked_boundary`）；后端严格解析请求行或前端按字节类检查伪头部时方法不变（`unchecked_no_resplit`）；两条走私见证：`:method` 含 HTAB 加宽松请求行（RFC 内部，`ex_method_ws_smuggles`），带 `:path` 的 CONNECT（RFC 9113 §8.5 畸形，`ex_connect_path_smuggles`） |
| `theories/H2Connect.v` | RFC 9113 §8.5 CONNECT 与 RFC 8441 / RFC 9220 扩展 CONNECT：前端请求分类器 `classify`（普通请求、CONNECT、扩展 CONNECT，`:protocol` 需要 SETTINGS_ENABLE_CONNECT_PROTOCOL），带 `:path` 的 CONNECT 被拒绝（`connect_path_rejected`）；CONNECT 降级后任何后端恰好读出 CONNECT、隧道从紧接着的字节开始（`connect_reads_one`）；扩展 CONNECT 降级成 RFC 6455 握手并接到 `Tunnel.tunnel_agree`（`ext_tunnel_agree`），只在后端回 101 时报告隧道（`ext_status_tunnel_iff`、`ext_passthrough_200_smuggles`）；设置值的规则（`ecp_enabled_stays`） |
| `theories/H2ClosedSignal.v` | RFC 9113 §5.1 closed 状态的第二个 MAY：以「对端已收到关闭」为输入，只会把接受改成连接错误、不改流状态（`recv_sig_only_rejects`）；`recv_step_closed_by` 另以「流是否由本端的 RST_STREAM 关闭」为输入：不是时 closed 流上的 DATA 是 STREAM_CLOSED（`data_on_peer_closed_stream_is_an_error`），是时保持 §5.1 的最小处理读法 |
| `theories/H3Abort.v` | RFC 9114 §4.1.1、§7.2.3：取消请求时中止哪些方向、CANCEL_PUSH 时怎样中止推送，作为 HTTP/3 层向 QUIC 发出的请求 |
| `theories/Schema.v` | profile schema 与语义的连接：限制层（`Limit`、`limit_keeps_agreement`，nginx、HAProxy、Tomcat、Envoy、Node、Pingora、curl 的取值）、请求行偏差词汇（`LeadDev`、`ReqLineDev`）及其见证（`reqline_dev_semantics`）、可观测性标注 |
| `theories/XReqLine.v` | 请求行偏差的语义：`XLead`、`XReqLine`、`XHead`、`XReq`；不选偏差时等于 `Req`（`xreq_rfc_iff`），每个条目一条见证 |
| `theories/Candidates.v`、`H1Infer.v`、`InferResult.v`、`ProfileEquiv.v`、`ClassCount.v`、`BehaviourOrder.v`、`Approximation.v`、`BestApprox.v`、`AcceptFilter.v`、`MeetClosure.v`、`ProfileClosure.v`、`ConstrainedSilence.v`、`ProfileV1.v`、`ImplContract.v`、`ContractEvidence.v`、`IndepParser.v`、`IndepService.v`、`IndepFamily.v`、`UpperEvidence.v`、`ObsEvidence.v`、`BlindCompare.v`、`Expressiveness.v`、`CoreResidual.v`、`ResidualDomain.v`、`StreamRealize.v`、`ExtContract.v`、`StructOrder.v`、`StructSelect.v`、`ProfileV2.v`、`DeployDomain.v` 等 | 闭源实现的 profile 推断：候选集合、观察等价、计数、行为偏序与格、上下近似、`meet` 是交集与伽罗瓦连接、语言闭包、结构化空间上的不可辨识性、Profile v1、v2 冻结基线、实现契约与独立证据（`docs/profile-inference.md`、`docs/profile-v1.md`、`docs/impl-evidence.md`；总览 `docs/profile-research-summary.md`） |
| `scripts/check-ev.py`、`scripts/test_check_ev.py`、`Makefile` | EV 证据文件的一致性检查（引用完整、事实基准独立、版本规则、`UNKNOWN` 保留、创新类别与证据等级、无条件实现保证、冻结、逐条冻结与新版本、独立性分级、修复保证各层证据与组合、非空性、定理范围登记、N0–N4 等级的最低证据、汇总表）及其变异测试；`make check-ev`，CI build 作业 |
| `scripts/build.sh` | 编译全部证明与抽取：按机器内存限制 nginx 桥接的并行数，`pr-check.py` 与 CI 用它 |
| `scripts/land.py`、`scripts/test_land.py` | 合入 main 的候选提交：依次合并各 PR 并生成入口文档，由 `.github/workflows/land.yml` 检查后推成 main（[`ci.md`](ci.md) 第 11 节） |
| `scripts/check-base.sh` | `.github/workflows/checks.yml` 的各项检查与哪个提交比较 |
| `scripts/verified-base.py`、`scripts/test_verified_base.py` | 增量检查的基准：main 上最近一个通过全部检查的提交（[`ci.md`](ci.md) 第 8 节） |
| `scripts/test_ar_collect.py` | 证据重采集分片内核复查的合并规则：漏查的库、失败的分片、公理归属 |
| `scripts/line_scope.py`、`scripts/test_line_scope.py` | 增量检查：一次改动能否影响某条研究线的脚本，从脚本文本读出它的输入（[`ci.md`](ci.md) 第 8 节） |
| `scripts/pr-check.py`、`scripts/test_pr_check.py` | 全部检查，按组：GitHub 在 PR 上、合入前和手动全量运行中跑，也可在本地跑（[`ci.md`](ci.md) 第 11 节） |
| `evidence/ev/` | EV 的数据：来源 `sources.json`、事实基准 `facts.json`、对照 `controls.json`、被评价主张 `claims.json`、评价结果 `results.json`（按轮次，含四维独立性）、冻结哈希 `freeze.json`；EV-II 增加事实 `facts-2.json`、被引用定理范围 `theorems.json`、修复保证 `remediation.json`；EV-III 增加外部知识基准 `facts-3.json` 与贡献登记 `contributions.json`；EV-IV 增加先例源码事实 `facts-4.json` 与实现保证 `implementation.json`；EV-V 增加工程组事实 `facts-5.json`、对照 `comparison.json`、实现保证 v5 记录 `implementation-2.json` 与证明项依赖 `term-deps.json`；EV-VI 增加陈述核对 `statements-6.json`、分维对照 `comparison-2.json`，以及最终评价 `final-6.json`（范围、复核、否定分类、效度、可复现、对外主张、闭合） |
| `evidence/eval/`、`scripts/check-eval.py`、`scripts/test_check_eval.py` | EVAL 的数据与检查：评分规则与 Schema（v1 `rubric.json`、`schema.json`，v2 `rubric-2.json`、`schema-2.json`，v3 `rubric-3.json`、`schema-3.json`，v4 `rubric-4.json`、`schema-4.json`，都冻结）、被评价对象的基线 `baseline.json`、冻结清单 `freeze.json`（文件散列、协议与基准版本的合并提交）；检查冻结项锚定到历史提交且不得原地更新、协议先于基准、事实不含 fv-http 用语、外部判断五维各有事实依据、评价轮次（`round-<n>/`：评价对象、定理审计、对应、评分范围；v4 起主张级对应、严格蕴含规则 S1–S8、证据强度、独立维度与表示、嵌入定理登记）自洽、分母与可靠性由脚本计算、定理陈述散列；`make check-eval`，CI 的 asset-registry 任务以 `--require-history --base` 运行 |
| `scripts/check-indep.py` | 独立实现 `IndepParser.indep` 的证明项依赖审计（BK04，CI audit 作业） |
| `scripts/check-profile-v1.py`、`scripts/test_check_profile_v1.py`、`docs/profile-v1-freeze.txt` | Profile v1 的语义与接口冻结清单、检查及其回归测试（CI build 作业） |
| `scripts/check-profile-v2.py`、`scripts/test_check_profile_v2.py`、`docs/profile-v2-freeze.txt` | Profile v2 的定义与基线命题冻结清单、检查及其回归测试（CI build 作业，BX01） |
| `scripts/check-p3-freeze.py`、`scripts/test_check_p3_freeze.py`、`docs/p3-v3-frozen.txt` | Profile 3.0 冻结清单（P3-FINAL）：Rocq 打印的核心定义、陈述、P3 内部依赖闭包与一层外部依赖（标明归属与覆盖），任何变化、增删或重复都失败；由 `scripts/check-p3.sh` 调用；回归测试在 CI 中运行（取代 P3-IV-C 的 `check-p3-candidate.py`） |
| `scripts/check-profile-research.sh` | Profile 研究分支的回归审计入口（BX09）：冻结、独立性、依赖、README、公理、空真检查一次跑全 |
| `theories/Main.v` | 主定理 |
| `extraction/` | 抽取到 OCaml |
| `tests/run.ml` | 回归语料（抽取出的解析器） |
| `docs/research-goals.md` | 三个核心命题、五个模块、验收方式与历史基线 |
| `docs/semantic-delta.md` | 语义差分：以标准语义为基准的架构、各研究线对 Profile 的依赖核对、HAProxy 与 nginx 的实例、三个命题的现状 |
| `docs/iv-xi.md` | 差分试点 IV-XI：启动条件、任务 IV931–IV940、IV931 的冻结内容与修订、对应表、差分规则、主定理、负向对照、证明收益与裁决 |
| `docs/iv-xii-a.md` | 独立于安全定义的执行语义 IV-XII-A：四个问题的回答、审计、执行域、差分清单、复用的规则、五类终点、实例来源、延伸定理、缺口与下一阶段建议 |
| `docs/iv-xii-b.md` | 响应执行语义 IV-XII-B：六个新字段与两个方向的投影、六个位置、关闭的三个时刻、给定历史中的来源、见证、缺口与裁决 |
| `docs/iv-xii-c.md` | 联合执行 IV-XII-C：执行域、目标版本源码核对、共同先后、来源与实际发送、关闭后的延伸、见证、缺口与后续优先级 |
| `docs/iv-xii-d.md` | 响应流式转发 IV-XII-D：范围与源码依据、逐字节来源、决定的时刻、事实的保持、末尾与中止、与原模型的关系、见证、交给 HF 的接口缺口 |
| `docs/iv-xiv-a.md` | 默认配置覆盖审计 IV-XIV-A：目标版本与三层配置、当前执行域的 50 项限制及分类、任意输入、版本与定界、生命周期、并发与连接池、模型对应、SD 2.0 适用性、义务与复用、待裁决事项 |
| `docs/iv-xiv-b.md` | 任意字节的客户端 IV-XIV-B：两条结论、执行域与留下的限制、扩展的四项验收、完整性、没有安全内容的部分、可信前提 |
| `docs/iv-xiv-d1.md` | 总长未知的请求 IV-XIV-D1：对预知总长的依赖、事实与四种位置、中止、推广的条款、嵌入、可达见证与验收 |
| `docs/iv-xiv-d2.md` | 分块请求 IV-XIV-D2-A：两个程序的处理、写出模型、三种字节、放弃的两个时刻、事实提取与完整性、见证、`no_desync_g` 的全部前提、SD 2.0 的适用域与来源前提、`lg_took` 的剩余义务、D1 的裁决 |
| `docs/iv-xiv-d2b.md` | 分块请求之后的连接 IV-XIV-D2-B：与原有生命周期的对应、请求的排列与交接、响应归属与提前响应、截断的登记时刻、部分读取位置的来源、见证、执行域的并集与未完成的义务 |
| `docs/architecture.md` | 理论架构：研究线之间的关系图，逐条标出已证、概念与待证 |
| `docs/theory-guide.md` | 理论导读：要回答的问题、核心概念与定义位置、按主题的阅读路径、文档层次 |
| `docs/ev-protocol.md`、`docs/ev-protocol-v2.md`、`docs/ev-protocol-v3.md`、`docs/ev-protocol-v4.md`、`docs/ev-protocol-v5.md`、`docs/ev-protocol-v6.md`、`docs/ev-v1.md`、`docs/ev-v2.md`、`docs/ev-v3.md`、`docs/ev-v4.md`、`docs/ev-v5.md`、`docs/ev-v6.md`、`docs/ev-limitations.md` | 独立评价 EV：冻结的研究协议（v1 到 v6）、EV-I 阶段报告（历史案例上的事实符合程度与知识增量）、EV-II 阶段报告（修复保证 R1–R4）、EV-III 阶段报告（安全原则关系与知识增量）、EV-IV 阶段报告（nginx 实现保证矩阵与 R3 分维）、EV-V 阶段报告（回顾性对照与增量知识矩阵）、EV-VI 最终评价（陈述核对、分维评分、对外主张与 EV v1.0 闭合）、局限 |
| `docs/eval-protocol.md` | EVAL（现有理论对公开走私研究的解释能力）的冻结协议：来源选取与逐节穷举、评价单位与去重键、L0–L5 的必要证据、独立性检查 IC1–IC8、未达到的原因代码、指标与分母、冻结次序 |
| `docs/eval-protocol-v2.md` | EVAL 协议 v2（EVAL-F01–F04）：外部判断拆为边界、数目、归属、连接、后果五维；读取状态三分，证据可靠性与充分性分开；未达到原因的判定次序；条件推导覆盖率；冻结锚定到历史提交、不得原地更新 |
| `docs/eval-protocol-v3.md` | EVAL 协议 v3（EVAL-II）：评价轮次目录 `evidence/eval/round-<n>/`；评价对象绑定基准、理论基线与定理清单；定理审计（陈述复核、普遍性四类、前提种类与状态、可满足性、定理侧结论泄漏）；现象—定理对应（严格蕴含、条件蕴含、部分对应、仅相关，带 IC1、IC2）；评分范围与 `NOT_ASSESSED`；L1、L2 指标的分层统计；轮次冻结 |
| `docs/eval-protocol-v4.md` | EVAL 协议 v4（EVAL-F05–F08 与 EVAL-III）：主张级对应与严格蕴含规则 S1–S8；连续等级与独立维度两套指标；未达到的证据强度（没有类别、清单内没有定理、已知范围内没有定理、尚未找到表示、声明不覆盖、已证不可表达）；Profile 3.0 语义空间（以 P3 冻结清单界定）与组件、组合、观察三维的表示判据；嵌入定理审查 |
| `docs/eval-protocol-v5.md` | EVAL 协议 v5（EVAL-IV）：SD v1.0 的判定对象（一跳）与观察范围、载体构造与对象来源（由组件推出或按来源写出）；外部五维与 SD 性质的语义对应（边界对 ¬HopSI 只在分歧处字节被读出时成立，数目、归属、连接、后果没有对应）；可比较性条件 K1–K4 与证据等级 G1、G2、E；一致率与可比较率同时公布；检索清单 |
| `docs/eval-protocol-v6.md` | EVAL 协议 v6（EVAL-F13–F16）：SD 形式对象的四个证据状态（载体可用、对象实例化、对应现象、判定成立）与组件角色齐全；边界性质一致与完整 SD 判定一致分开（后者需要 `Exclusive` 的依据）；哪些否定判断能检验误报（数目相同不能）；E 级按 K2 分三层 |
| `docs/eval-protocol-v7.md` | EVAL 协议 v7（EVAL-V，EVAL41–EVAL50）：三种证据等级（联合表示、条件推导、独立解释）；联合表示的四个部分与缺失类别（检索失败不升级为不可表达）；前提与组件设定的依据类 I/S/O/none；条件推导的蕴含式；结果泄漏、前提独立与来源特化；可满足性三类；L4、L5 的独立与连续两套统计；21 条一般主张 |
| `docs/eval-protocol-v8.md` | EVAL 协议 v8（EVAL-VI，EVAL51–EVAL60，与 EVAL-F17–F20）：第一阶段候选 T0 的综合评价；JointRepresentation 与 JudgedRepresentation 分开；I 类依据的四种范围与量词；推导拆分（接受、推出、未覆盖）；字节检查状态；跨轮次一致性；最终能力矩阵；原因五类；依赖三种状态；敏感性口径；EQ1–EQ6；第二阶段比较基线的两层（候选无关层引用 JD-I） |
| `docs/eval-v2.md` | EVAL-II 报告：评价对象、定理审计（陈述更正、普遍性、前提依据、可满足性、结论泄漏）、现象—定理对应、L1、L2 判定与分层、已经建立的结论及其适用边界、局限；汇总块由 `scripts/check-eval.py --write-summary` 生成；数据在 `evidence/eval/round-2/` |
| `docs/eval-v2b.md` | EVAL-II 更正轮次报告（EVAL-F05–F08）：PH-09 的主张级复核与严格蕴含的撤回、规则 S1–S8 的机器检查与审计更正、两套指标、证据强度；汇总块脚本生成；数据在 `evidence/eval/round-2b/` |
| `docs/eval-v3.md` | EVAL-III 报告（EVAL21–EVAL30）：语义空间、嵌入与组合项审查、46 个现象的组件、组合、观察判定、双轨统计、结论与证据边界、局限；汇总块脚本生成；数据在 `evidence/eval/round-3/` |
| `docs/eval-v4.md` | EVAL-IV 报告（EVAL31–EVAL40）：SD 判定对象、单向语义对应、边界与数目判断的审计、归属连接后果维、四个对照、一致率与可比较率（汇总块脚本生成）、结论与使问题可回答所需的工作、局限；数据在 `evidence/eval/round-4/` |
| `docs/eval-v4b.md` | EVAL-IV 更正轮次报告（EVAL-F13–F16）：对象的四个证据状态（PH-05、PH-18 只达到载体可用）、边界性质一致与完整判定一致、更正 `eval-v4.md` 第 9 节（数目相同不能检验误报；撤回依赖已排除样本的解释）、E 级三层；数据在 `evidence/eval/round-4b/` |
| `docs/eval-v5.md` | EVAL-V 报告（EVAL41–EVAL50）：三种证据等级、联合表示、前提与组件设定的依据、条件推导的蕴含式、循环与可满足性、L4 与 L5 的两套统计、21 条一般主张、结论与证据边界（汇总块脚本生成）；数据在 `evidence/eval/round-5/` |
| `docs/eval-final.md` | EVAL-FINAL（EVAL-VI，EVAL51–EVAL60）：第一阶段候选 T0 = (Profile v3, SD v1.0) 的最终报告；研究负责人的裁决与三个命题、EQ1–EQ6、表示与判定分开（EVAL-F17）、I 类依据范围（F18）、推导拆分（F19）、字节检查状态（F20）、原因归类、依赖综合、敏感性分析、第二阶段比较基线两层与 JD-I 的对应、冻结与复现；汇总块是脚本生成的最终能力矩阵；数据在 `evidence/eval/round-6/` |
| `docs/eval-v1.md`、`docs/entry/eval.md` | EVAL-I 报告：交叉评审后的修正（EVAL-F01–F04）、历史研究基准的规模与构成、读取状态与证据可靠性、五维外部判断、全文取得后的更正、已有成果索引、验收问题自查、局限与研究负责人的决定；汇总块由 `scripts/check-eval.py --write-summary` 生成；EVAL 研究线的入口文档片段 |
| `docs/phase-2.md` | 第二阶段（解释充分性）的目标、职责划分、JD-II 至 JD-VI 的入口条件、与候选无关的评价程序、向 EVAL 提出的材料要求、待研究负责人决定的事项 |
| `docs/eb-v1.md` | EB-I 报告（EB01–EB10）：独立评价基准的契约，既有要求的追踪与冲突，统计单元，候选无关的事实层，证据标准，独立性，封存与生命周期，证据上限 |
| `evidence/eb/round-1/` | EB-I 的登记：要求追踪 `requirements.json`、契约 `benchmark-contract.json`、事实层格式 `evidence-schema.json`、角色与独立性 `roles.json`、生命周期 `lifecycle.json`、合成材料与缺陷 `fixtures/` |
| `scripts/check-eb.py`、`scripts/test_check_eb.py` | EB 的契约与基准版本的检查（`--bundle` 检查一个版本，`--private` 供保管者在仓库之外使用）及其测试（`make check-eb`） |
| `docs/eb-ii-a-v1.md` | EB-II-A 报告（EB11–EB20）：开发材料试编码，证据充分性，未定案原因，来源独立性敏感度，契约修订建议 |
| `evidence/eb/round-2/` | EB-II-A 的登记：先于编码提交的选材规则 `selection.json`、字段映射 `mapping.json`、试编码 `trial-main.json` 与 `trial-controls.json`、约定与原因判断 `review.json`、结果 `results.json` |
| `scripts/eb_pilot.py`、`scripts/test_eb_pilot.py` | EB-II-A 的抽样、检查与统计（`--write` 重写结果）及其测试（`make check-eb`） |
| `docs/eb-ii-b-v1.md`、`docs/eb-coding-guide.md` | EB-II-B 报告（EB21–EB30）：充分与不充分两种主张的复核责任，确定程度，未决原因，条件解释，区间，双编码设计与冻结前审查；可单独交给独立编码者的编码指南 |
| `evidence/eb/round-3/` | EB-II-B 的登记：复核规范 `protocol.json`、合成模型 `models.json`、覆盖在试编码之上的附加层 `layer-main.json` 与 `layer-controls.json`、结果 `results.json`；生成这些文件的脚本在 `evidence/eb-runs/round-3-generators/`（揭盲后原样公开） |
| `docs/eb-ii-c1-v1.md` | EB-II-C1 报告（EB31–EB40）：第三版证据格式，双编码实验预登记，统计分析计划，原文登记，全流程演练，方法契约冻结候选 |
| `docs/eb-ii-c2-v1.md` | EB-II-C2 报告（EB41 起，按批次补充）：两名编码者共同使用的可读材料，受影响的条目，编码前的接触，`eb-method/1.1`，第一份编码与 EB-II-B 的比较，第二份编码、揭盲与稳定性统计，EB-F20–F24 与 EB-II-FINAL |
| `evidence/eb/round-4/` | EB-II-C1 的登记：编码规则 `contract.json`、第三版格式 `evidence-schema.json`、迁移的试编码 `trial-main.json` 与 `trial-controls.json`、实验与分析计划 `experiment.json`、来源文本 `texts.json`、要求对照 `conformance.json`、合成缺陷 `models.json`、演练 `rehearsal.json`、冻结清单 `freeze.json` |
| `evidence/eb-runs/` | EB-II-C2 的开发性重复编码：保管者的运行登记与各编码者的承诺 `dev-run-1.json`；揭盲后公开的盐、随机数、两份编码、切分、工作记录与格式检查在 `dev-run-1/`，登记分析 `analysis.json`，事后分析 `posthoc.py` 与 `posthoc.json`，EB-F21 修正后的重算 `analysis-eb-f21.json`，逐项分歧与争议 `disagreements.json`；第一编码者的工作脚本 `dev-run-1/first-tools/`（揭盲后公开） |
| `scripts/eb_bundle.py`、`scripts/eb_freeze.py`、`scripts/test_eb_freeze.py` | 第三版格式的检查、与旧版的转换、文本核对；登记的分析、演练与冻结清单的检查（`--write` 重写演练结果与散列），及其测试（`make check-eb`） |
| `scripts/eb_protocol.py`、`scripts/test_eb_protocol.py` | EB-II-B 的检查与统计（`--write` 重写结果，`package` 导出盲化材料包，`mapping` 供保管者使用，`agreement` 比较两份编码）及其测试（`make check-eb`） |
| `docs/jd-ii-a-v1.md` | JD-II-A 报告（JD11–JD20）：研究域 D1，Profile v3 的九个观察接口，两个目标的定义与 SD 对应，充分性判据，执行级与系统级，充分性矩阵与剩余义务 |
| `docs/jd-eb-decisions-v1.md` | EB 交给 JD 的五项问题（CF-02、CF-03、RV-2、RV-3、RV-5，OQ-10 至 OQ-14）：登记、可选裁决与影响，以及研究负责人 2026-12-23 的裁决（第 0 节：ET-VERDICT 与 ET-EXPLAIN，四类解释证据，同源证据，中途放弃与未取走，条件解释）；覆盖率阈值 OQ-01 的等待条件 |
| `docs/jd-c1-eval-v1.md`、`evidence/jd/c1-eval/` | TD-Σ-L2-C1 第一轮独立评价（TDL2-54 至 TDL2-58）的报告与登记：预登记 `preregistration.json`；抽样之后补充样本、单位与结果 |
| `scripts/jd_c1.py`、`scripts/test_jd_c1.py` | 上述评价的抽样框、抽样、登记检查与统计（`make check-jd`）及其测试 |
| `docs/jd-ii-b-v1.md` | JD-II-B 报告（JD21–JD30）：系统级研究对象、层次、最弱条件、近似方向、有限与有效有限、判定的逻辑边界、映射回 T₀、系统级能力矩阵 |
| `evidence/jd/round-3/system.json` | JD-II-B 的登记：层次、关系、系统级矩阵、T₀ 映射与剩余义务 RS-01 至 RS-04；`scripts/check-jd.py` 核对 |
| `evidence/jd/round-2/sufficiency.json` | JD-II-A 的登记：研究域、目标、接口、矩阵（五个取值）与剩余义务 RO-01 至 RO-07；`scripts/check-jd.py` 核对 |
| `docs/td-v1.md` | TD-I 报告（TD01–TD10）：设计章程，研究要求的继承，现有候选解构，基本假设与已有限制的审查，设计空间，非循环性要求，否定条件，下一阶段问题 |
| `docs/td-ii-a-v1.md` | TD-II-A 报告（TD-F01–F04、TD11–TD20）：上下文等价的层次与单调性，商的四个层面，受限读方类，联合观察与非循环性条件，必须保留的信息按来源划分 |
| `docs/td-ii-b-v1.md` | TD-II-B 报告（TD-F05–F09、TD21–TD30）：四个层次，描述的忠实性，只看首部的读方，键的必要性，组件替换与证明复用，联合观察的审查材料，参数化合同，三种结构的对照 |
| `evidence/td/layers.json` | TD-II-B 的登记：层次 LY-1 至 LY-4，忠实性，证明复用的对象，联合观察的四层审查，覆盖损失 |
| `evidence/td/contexts.json` | TD-II-A 的登记：固定条件，层次，读方类 RC-1 至 RC-6，综合矩阵，剩余义务 TO-01 至 TO-08 |
| `docs/td-updates-v1.md`、`evidence/td/updates.json` | TD-α v1.0 冻结之后的登记更新 TU-01 至 TU-06：来源、裁决、前后状态、范围与依据；冻结清单不变 |
| `evidence/td/assumptions.json`、`evidence/td/constraints.json`、`evidence/td/design-space.json` | TD-I 的登记：基本假设 TA-01 至 TA-15，限制 TC-01 至 TC-43 及其前提，方向、问题 TQ-1 至 TQ-6 与接口建议 TI-01 至 TI-04；`scripts/check-td.py` 检查 |
| `evidence/td/candidate-template.md` | TD08：不依赖具体架构的候选提交模板 |
| `scripts/check-td.py`、`scripts/test_check_td.py` | TD 登记表、模板与报告的一致性检查及其测试（`make check-td`） |
| `docs/lr-v1.md` | LR-I 报告（LR01–LR10）：研究范围，核心命题与新颖性，充分性、抽象解释、语义等价、合同、编码、不完全信息六方面的对照，四份清单与下一阶段建议 |
| `docs/lr-v2.md` | LR-II-A 报告（LR11–LR20，含整改 LR-F01–F10）：完备壳与划分，GRS 2000 的条件，服务分层，解码延迟，流式与部分消费，合同，既有 HTTP 形式化工作，综合定位 |
| `docs/lr-v3.md` | LR-II-B 报告（LR21–LR30）：与已有 HTTP 形式化工作的逻辑关系；外部定理的完整陈述、共同词汇、两种量词结构、结论强度、可信基、LC-31 的重评与允许的表述 |
| `docs/lr-v4.md` | LR-III-A 报告（LR31–LR40）：抽象解释的词汇、对象类型、完备性、可续算的最粗观察、可判定的范围、适用性矩阵、四个必答问题、给 TD 与 JD 的建议 |
| `docs/lr-v5.md` | LR-III-B 报告（LR41–LR50）：异构理论族的研究对象、不交并、标签与选择、联合评价、公共抽象、可判定的范围、适用性矩阵、五个必答问题、给 TD 与 JD 的建议 |
| `docs/lr-v6.md` | LR-III-C 报告（LR51–LR60）：不完整理论的统一语义、互补与严格增益、五种冗余、联合解释的层次、渐进公共抽象、D1 资产的适用性、给 TD 与 JD 的建议 |
| `docs/lr-v7.md` | LR-IV-A 报告（LR61–LR70）：解释对象、Weak 与 Strong 和溯因、保持的层次与条件、事实依据、词汇与替代、八步压缩检查、给 TD、JD、EB 的建议 |
| `docs/lr-v8.md` | LR-IV-A 的应用：逐个成员的复用、必要区分与抽象，三条接入的见证，给 TD 的建议 |
| `evidence/lr/round-1/` | LR-I 的登记：范围 `scope.json`、命题 `claims.json`、文献 `bibliography.json`、检索 `search-log.json`、对应关系 `correspondence.json`、新颖性 `novelty.json` |
| `evidence/lr/round-2/` | LR-II-A 的登记：文献 `bibliography.json`、检索 `search-log.json`、语义 `semantics.json`、对应 `correspondence.json`、蕴涵 `implications.json`、新颖性 `novelty.json`、决策 `decisions.json` |
| `evidence/lr/round-3/` | LR-II-B 的登记：外部定理、语义对应、蕴涵、可信基、新颖性、决策 |
| `evidence/lr/round-4/` | LR-III-A 的登记：文献与每篇的三个问题 `bibliography.json`、术语、对象类型、完备性、对应 `correspondence.json`、适用性 `applicability.json`、决策与建议 `decisions.json` |
| `evidence/lr/round-5/` | LR-III-B 的登记：文献 `bibliography.json`、研究对象与标签来源 `theory-objects.json`、组合 `combination.json`、公共抽象 `common-abstraction.json`、性质保持 `preservation.json`、适用性与决策 |
| `evidence/lr/round-6/` | LR-III-C 的登记：文献 `bibliography.json`、状态 `partial-theories.json`、互补 `complementarity.json`、冗余 `redundancy.json`、联合解释 `joint-explanation.json`、分步保持 `preservation.json`、D1 资产 `applicability.json`、决策与建议 `decisions.json` |
| `evidence/lr/round-7/` | LR-IV-A 的登记：文献 `bibliography.json`、解释对象 `explanation.json`、事实依据 `provenance.json`、保持层次与检查步骤 `preservation.json`、解释冗余 `redundancy.json`、D1 上的观察 `applicability.json`、决策与建议 `decisions.json` |
| `evidence/lr/round-8/` | LR-IV-A 应用的登记：沿用的文献 `bibliography.json`、成员与对应关系 `sigma.json`、回答与建议 `decisions.json` |
| `scripts/check_lr.py`、`scripts/test_check_lr.py` | LR 登记与报告的一致性检查及其测试（`make check-lr`） |
| `docs/jd-c-v1.md` | JD-C-I 报告（JDC01–JDC10）：候选理论的组成、共同接口、三层比较关系、复杂度维度与退化情形、T₀、T₁、T₂、剩余义务 CO-01 至 CO-05 |
| `docs/jd-c-ii-v1.md` | JD-C-II 报告（JD-F15、JDC11–JDC20）：T₂ 最强性的适用范围，候选的五层接口，机制事实的准入，合成组件语言，执行与组合的信息差距，独立性审计，可推导性矩阵，剩余义务 CO-06、CO-07 |
| `docs/jd-c-iii-v1.md` | JD-C-III 报告（JDC21–JDC30）：评价接口 `jdc-if/1`，证据等级，表示忠实性，IV 成果的适用性，参数来源审计，组合证据要求，保守判断，与 EVAL-FINAL 对齐，解释能力准入矩阵，CO-08 |
| `docs/jd-c-co08-v1.md` | CO-08 报告：T₁ 读方语言的扩充，nginx 模型接入 T₁，从 C 程序到 T₁ 的链条与卡住的一层，组合键的 nginx 实例，CO-09 |
| `docs/jd-c-iv-v1.md` | JD-C-IV 报告（JDC31–JDC40）：复杂度分解，四类描述与依赖度量，独立描述的要求，非退化准则，写方证据，候选无关的事实接口，完整语义对照，知识表示，五个问题，CO-10 |
| `docs/jd-c-co10-v1.md` | CO-10 报告：不依赖 nginx 解析器的长度字段读方，正常请求类，与 nginx 模型的一致，规模对照，五个问题的更新 |
| `docs/jd-c-co11-v1.md` | CO-11 报告（已停止）：单独 LF 的三种 RFC 读法作为读方参数，与 nginx 模型的一致，模型内见证 |
| `docs/jd-c-v-v1.md` | JD-C-V 报告（JDC-F10–F14、JDC41–JDC50）：评审修订，研究域与限制来源，表达限制，准入对象，比较规则，解释接口，试登记，K1–K10 |
| `docs/jdc-contract-v1.md` | 候选评价契约 `jdc-contract/1.2`（现行，2026-12-23 按 OQ-10 至 OQ-14 修订第 4 节；1.1 见 `docs/jdc-contract-v1.1.md`）：新候选最少要给出的十个字段、抽象层次、研究域、复杂度、解释接口（含系统级候选）、独立性及适用条件、比较关系与适用范围、证据变化分类、决策规则、TD 模板对应 |
| `docs/jdc-contract-v1.1.md` | 候选评价契约 `jdc-contract/1.1` 的原文，历史版本，冻结；按它登记的提交与比较仍标为 1.1 |
| `docs/jdc-closure-v1.md` | JDC 闭合登记：冻结状态，首次正式比较的入口条件 FE-1 至 FE-4，联合观察的准入判定（TD-F08），CO-06 更新 |
| `docs/jdc-et-verdict-0.4.md` | ET-VERDICT 预审（AD-02）：TD-Σ 的 EF-D1 执行判定子候选 ET-VERDICT-0.4 有条件准入；两次合成运行、内核层定义闭包与五类独立性；数据在 `evidence/jd/prereview/` |
| `docs/jdc-final-v1.md` | JDC-FINAL 报告（JDC-F15–F20）：契约的最后一轮修订与冻结，CO-06 部分解决，JDC 进入等待候选提交 |
| `evidence/jd/candidates/registry.json`、`scripts/check-jdc.py`、`scripts/test_check_jdc.py` | 候选适配层的登记：各候选的适配字段、目标与七项性质的状态、两两比较、退化情形、义务；核对脚本，`--measure` 重新测量定义规模；`make check-jdc` |
| `docs/jd-v1.md` | JD-I 报告（JD01–JD10）：解释对象、事实与结论、解释层次、解释集合的量词与非空性、不足原因的四个轴、独立标准、基准有效性、决策准则、19 项要求、验收问题的回答 |
| `evidence/jd/round-1/` | JD-I 的登记：基线 `baseline.json`、要求 `requirements.json`、标准 `standards.json`、状态 `states.json`、决策准则 `decision-rules.json`、未解决问题 `open-questions.json`、基准审计 `benchmark-audit.json`、编码试点 `encoding-pilot*.json`、合成演练 `rehearsal/` |
| `scripts/jd_eval.py`、`scripts/test_jd_eval.py`、`scripts/check-jd.py`、`scripts/test_check_jd.py` | 评价程序（`export`、`score`、`rehearse`；输入校验与拒绝原因）、状态穷举、演练与拒绝的测试、登记、文档数字与 JD-II-A 矩阵的核对；`make check-jd` |
| `docs/theorems.md` | 核心定理索引（按研究线，`scripts/check-readme-theorems.py` 核对名字），附录 A 是早期主定理的完整陈述 |
| `docs/limitations.md` | 已知局限的统一入口：范围、可信基、外部义务、代码层证明的未接部分、各研究线模型的范围 |
| `docs/roadmap.md` | 路线图：已完成的阶段、提高证据强度与扩大覆盖的方向、非目标 |
| `docs/assurance.md` | 可信等级：可信基四层、定义保证与证明的区别、审计清单、前提可满足、规范修订后的适用范围（第 0 节），框架与精化方向，各实现的证据，L1–L4 等级与多维证据矩阵，提升等级的路线 |
| `docs/traceability.md` | RFC 条款追溯表与已知近似 |
| `docs/rfc-requirements.md` | RFC 9112/9110/9111 逐条条款基线与状态（由 `scripts/rfc-reqs/build.sh` 生成） |
| `docs/rfc-coverage.md` | H1/H2/H3 七份 RFC（9110、9111、9112、9113、7541、9114、9204）按章节汇总的形式化覆盖度与总体判断 |
| `docs/h2-h3-design.md`、`docs/h2-requirements.md`、`docs/h3-requirements.md` | HTTP/2、HTTP/3 部分的设计与 RFC 9113/7541、9114/9204 逐条条款基线 |
| `docs/profile-design.md` | 实现 profile 的设计稿（决策点目录、偏差、分帧一致查询） |
| `docs/tomcat-profile.md` | Apache Tomcat 11.0.30 的 H1 profile：读源码 + 实测得出，**没有证明**；偏差、限制与 schema 表达不了的地方 |
| `docs/nginx-bridge.md` | nginx 的函数模型与 VST 证明的连接：四条桥接定理、借此找到并改掉的两处模型错误（请求行主机漏了端口、chunk-size 读到一半的大小检查）、核对过的可疑点和还没接上的部分 |
| `docs/node-profile.md` | Node.js 26.15.0 `http` 模块（llhttp 9.5.0）的 H1 服务器 profile：函数模型与精化证明、分帧一致定理及其唯一例外、十八条偏差（标明证明/读源码/实测）、限制、schema 缺口与配置 |
| `docs/curl-profile.md` | curl 8.24.0 的 H1 客户端 profile（响应解析与请求序列化）：函数模型、偏差定理、状态行与 chunked 的一致性定理、实测；十三条偏差及其分类（哪些真正改变边界）、与 nginx/HAProxy 服务器侧偏差的对照、schema 缺口 |
| `docs/pingora-profile.md` | Pingora 0.9.1 的 H1 profile（反向代理）：函数模型 + 证明，请求方向的分帧一致定理，请求、chunked、上游响应三个方向的偏差（逐条标注读源码/实测），实测程序在 `diff/pingora/` |
| `docs/pair-nginx-haproxy.md` | nginx + HAProxy 组合的无走私试点：已证的配对定理、七条前提、以及还缺什么 |
| `docs/pair-nginx-nginx.md` | nginx 串联 nginx：按配置、读切分、提前回应、隧道细化后的结论，以及四条证不出处的见证 |
| `docs/envoy-profile.md` | Envoy 1.40.2 的 H1 profile（代理，请求接收 + 响应转发两方向）：读源码 + 实测得出，**没有证明**；七条偏差、限制表、与 RFC 层 `no_response_splitting` 的对应、schema 缺口 |
| `docs/pair-envoy.md` | Envoy 在组合里：Envoy 的读法与写法模型、Envoy 在前/在后的无走私定理、升级与隧道、提前回应与 Expect、按 Host 路由，以及两个配置下的走私见证 |
| `docs/go-profile.md` | Go 1.27.5 net/http 的 H1 profile（服务器读请求、Transport 读响应、服务器写响应）：读源码得出，**没有证明也没有实测**；九条请求偏差、限制、响应方向的读写模型 |
| `docs/pair-go.md` | Go（ReverseProxy、Caddy、Traefik）在组合里：写法模型、请求与响应两个方向的配对定理、Director 写小写分帧键的走私见证 |
| `docs/apache-profile.md` | Apache httpd 2.4.72 的 H1 profile：读源码 + 对编译出的 httpd 实测（服务器与 mod_proxy_http 两种角色），**没有证明**；六条偏差 A1–A6、限制表、schema 缺口 |
| `docs/pair-apache.md` | httpd 在组合里：读法与 mod_proxy_http 写法模型、httpd 在前/在后的无走私定理（请求与响应两个方向）、WebSocket、CRLF target 见证与 2.4.72 的检查 |
| `docs/modeling-gaps.md` | 建模缺口总清单：H1/H2/H3、转发与代理改写、连接状态、缓存、各实现 profile 与实现证明还缺什么，每条给出影响的定理或攻击和仓库出处，按优先级排序 |
| `docs/kettle-mapping.md` | 把 PortSwigger（James Kettle）2019–2025 的 desync 工作逐类映射到决策点、偏差与定理：哪些已被覆盖、哪些要扩展模型 |
| `docs/validation.md` | 规约验证报告：规约是否如实表达 RFC（ABNF 等价判定、RFC 示例、按文法生成、独立评审、Proven-Commons 对照、需求表审计、第四轮的 H2/H3/gRPC/QPACK 独立用例对照）及待处理缺陷 |
| `validation/xcheck/` | 独立来源用例的驱动（`XcheckDump.v` 抽取模型函数，`xcheck.ml` 逐帧串起各层，驱动不属于规约）与用例脚本；结果在 `validation/results/xcheck-*.txt` |
| `validation/` | 上述验证的工具与原始结果（不属于规约，不进证明） |
| `docs/nginx-port.md` | nginx 代码层证明从 fv-nginx 移植到 `implementations/nginx/`：范围与传递闭包、目录对应、证明强度的保持与改动披露、对照审计、构建隔离 |
