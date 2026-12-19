# 五条安全性质（端到端链）

本文按评审建议的五条安全性质，整理 V01–V07 之后的端到端证明。链是：前端写出 `ws`（每个都在 `qw_ok` 中）→ nginx（读入、按声明策略转发、带关闭生命周期，`NgxE2E.ngx_hop2`）→ 后端读 nginx 真实写出的「name: value」字节。后端是任意在这些字节上按关系 `Rb` 忠实、且 `Rb` 保持 `ScopeCompose.BackSem Rb Nb` 所列维度的读者；RFC 各 profile 与 HAProxy 是实例。

定理在 `theories/Security.v`：通用的 `chain_security`，实例 `ngx_rfc_security`、`ngx_hap_security`，轨迹部分 `ngx_rfc_connection_traces`。所有结论都是模型内的结论，观察范围与改写都写明；不是对真实部署的无条件安全结论。

## 1. 各性质的陈述与依据

| 性质 | Rocq 定义 | 内容 | 观察范围与改写 | 来源定理 |
| --- | --- | --- | --- | --- |
| Boundary Integrity | `Security.BoundaryI` | 每一跳上，接收方第 i 个请求的结束位置等于发送方第 i 个写出的结束位置（`CompSpec.Boundary`），偏移按该跳自己的载体计 | 第 1 跳：nginx 读 `qw_bytes`；第 2 跳：后端读 `qw_bytes_sp` | `NgxFull.ngx_full`（`W_ngx`/`N_ngx`），`Security.hop2_boundary`（任意忠实后端，由 `InstH1.hop_safe_ends`） |
| Request Integrity | `Security.RequestI` | 端到端：内容（方法、target、版本、body）相等；Authority 为声明的 `hostv`；范围内每个头部字段按 SP 串与 OWS 相等 | `NgxE2E.W_e2e hostv`，`ScopeCompose.N_chain Nb`（`N_ngx` ∩ nginx 保留的名字 ∩ 后端的 `Nb`） | `ScopeCompose.ngx_chain_semantic` |
| Origin Integrity | `Security.OriginI` | 后端第 i 个请求就是前端第 i 个，来源相同（`Identity`） | 两端按位置从同一来源表 `orgs` 取来源 | 同上 |
| Order Integrity | `Security.OrderI` | 后端请求按前端顺序出现，不多出请求（`Order`、`Cardinality`） | — | `CompSpec.identity_order`、`identity_cardinality` |
| Connection Integrity | `Security.ConnI`，`Security.ngx_rfc_connection_traces` | nginx 在它关闭的请求之后不再读入、不再转发，写出数等于转发读入数；轨迹系统每个可达状态上满足 `CompTrace.Inv`：**接收方未关闭时**，已消费位置是已提交请求的结束位置；中止写入留下的尾部 `s_tail` 为空或是某个写出的真前缀。`Inv` 对已交付未消费的字节 `avail` 没有这种约束，`avail` 可以含多个完整请求（`SecTight.reach_two_unread`、`h1_sp_two_unread`） | 第 1 跳：任意提前关闭策略 `early`；第 2 跳：带关闭标志的任意 RFC profile | `NgxPolicy.ngx_reads_close_mr`、`ngx_relay_close_count`、`ngx_relay_close_after_close`，`RelayClose.ngx_relay_close_mr`，`ClosePolicy.ngx_close_trace_safe`，`SpFull.h1_full_sp_trace_safe_close` |

## 1.1 W01–W08 与 X01–X03 的加强（第五、六轮评审）

- **W01**（`theories/SecTight.v`）：上表 Connection Integrity 一行原先写成「未消费字节是某个写出的真前缀」，超出了 `Inv` 的实际内容，已改正。回归见证 `reach_two_unread`：前端写完两个请求并全部交付、后端尚未读取的状态可达，`Inv` 成立，`s_tail` 为空，`avail` 含两个完整请求；`h1_sp_two_unread` 是它在第 2 跳 RFC 后端上的实例。
- **W04**：第 1 跳的 Boundary 改用 nginx 实际中继所用的关闭读者 `ngx_close_mr lim early`（关闭标志 `c || early m t`）：`ngx_full_close`（`Full`，`W_ngx`/`N_ngx`，含结束偏移），`ngx_read_close_prefix`（它是 `NgxFull.ngx_read` 的前缀，结束偏移在内），`ngx_reads_close_at`（转发的读入是它的前缀），`chain_security_close`（五条性质用同一个连接生命周期）。
- **W03**：三方独立来源记录 `orgsF`（前端）、`orgsM`（nginx）、`orgsB`（后端）。端到端 `Semantic` 成立的充要条件是后端与前端的记录在后端接受的位置上一致（`ngx_chain_semantic_indep` 充分，`ngx_chain_identity_origin` 必要）；每跳一致（`orgsB = orgsM`、`orgsM = orgsF`）是充分条件（`ngx_chain_origin_hops`），不是必要条件：nginx 的记录与前端不一致时第 1 跳 `Identity` 不成立，端到端仍成立（`ngx_chain_hop_origin_not_needed`）；记录不一致时端到端 `Identity` 不成立（`ngx_chain_origin_mismatch`，活的单请求链）。
- **W02**（`theories/ChainTrace.v`）：两跳与中间的 nginx 合成一个系统，联合状态是两个 `CompTrace` 状态，联合步 `JStep` 包括前端写入、nginx 在第 1 跳提交时同一步在第 2 跳写出（store-and-forward）、策略检查不过时不转发并关闭、第 2 跳的交付与读取。`chain_trace_safe`：每个可达联合状态满足两跳各自的 `Inv`、nginx 的写出按位置是其提交的 `NgxPolicy` 像（关闭客户端连接前是全部提交）`Mid`，并且后端的提交是前端写出的 `R_chain` 前缀；`chain_trace_semantic` 给出每个可达联合状态上的端到端 `Semantic`（`W_e2e hostv`/`N_chain Nb`）。
- **W05**（`theories/ChainBatch.v`）：联合轨迹与批处理的对应。每个可达联合状态上，nginx 的写出恰是其提交前缀经 `fwd_of` 的像，前缀之外至多一个未通过检查、随后关闭（`chain_fwd`）；两个接收方的提交都是批处理链 `chain_batch` 在当前线上字节上的前缀（`chain_trace_batch`，每跳复用 `CompTrace.trace_batch`）。
- **W06**（`theories/ChainRun.v`）：联合系统的非空见证。可执行联合步 `jstep_fn` 可靠（`jrun_sound`）；一次具体运行 `chain_run_witness`：三个写出，nginx 改写 Host 并转发前两个，读到 `Connection: close` 后关闭，第三个未读；后端正常提交两个，`chain_run_safe` 说明上面的定理在该状态上有实际内容。
- **W07**（`theories/HapTrace.v`）：HAProxy 后端的轨迹实例。`hap_full_stable` 由 HAProxy 模型的精化定理得出；`ngx_hap_chain_trace`、`ngx_hap_chain_semantic`、`ngx_hap_chain_batch` 是联合执行在 HAProxy 上的实例。
- **W08**（`theories/SecLattice.v`）：性质之间的关系。Origin ⇒ Order（`origin_order`）；Request ∧ Origin ⇔ 端到端 `Semantic`（`request_origin_semantic`）；`four_suffice` 只说明 Order 冗余，不含 Connection。独立性（单对列表上）：`indep_request`、`indep_origin`（同时说明 Order 推不出 Origin）、`indep_boundary`；`indep_conn`：关闭后仍忠实转发的列表满足其余四条而违反生命周期 `CloseL`，所以 Connection 只能陈述在中继上。
- **X01**（`theories/SecObs.v`）：更正 W08。五条性质陈述在同一个观察对象 `cobs` 上（第 1 跳、第 2 跳、生命周期 `o_close` 分开）。最小充分集是 {Boundary, Request, Origin, Connection}（`five_from_four`），四条各自不可去掉（`obs_indep_boundary`、`obs_indep_request`、`obs_indep_origin`、`obs_indep_conn`），链模型的观察满足全部五条（`chain_obs_secure`）；`trace_closed_frozen` 是联合执行中的生命周期。
- **X03**（`theories/ChainOrigin.v`）：独立来源记录进入联合轨迹，充要条件 `chain_trace_semantic_iff`，每跳一致不必要（`chain_trace_hop_origin_not_needed`，可达状态上）。
- **X04–X09**（`theories/H2Chain.v`、`H2Run.v`、`H3Chain.v`）：跨协议。HTTP/2、HTTP/3 → nginx → HTTP/1.1 后端作为一个执行系统，每个后端提交有且仅有一个前端流，与该流上被接受的请求按 `R_h2` 相关，不同提交对应不同流（`h2_chain_corresp`、`h3_chain_corresp`）；HTTP/2 的具体运行 `chain_h2_witness`。
- **Y01–Y08**（`H2Chain.v`、`H2Run.v`、`H3Chain.v`、`H3Run.v`、`SFChain.v`、`CrossOrigin.v`、`XSpec.v`）：输入绑定与假设消减。HTTP/2 流的内容由本次运行的帧给出（HPACK 按连接状态解码），后端请求的方法、target、内容与之精确对应（`h2_commit_fields_exact`、`h2_commit_body_exact`）；HTTP/3 原来的全称 target 前提在 `reject := fun _ => false` 这类配置下不可满足（`h3_hrt_global_false`），改为本次运行写出上的 `rt_ok`；HTTP/3 的具体运行 `chain_h3_witness`；跨协议结论在 nginx 实际字节 `qw_bytes_sp` 上成立；store-and-forward 专门定理 `h2_chain_store_forward`、`h3_chain_store_forward`；跨协议来源记录 `h2_origin_corresp`、`h3_origin_corresp`；三种前端统一的 `XSecure`（`h1_xsecure`、`h2_xsecure`、`h3_xsecure`）。
- **Z01–Z08**（`H2Accept.v`、`H3Bound.v`、`ChainSecure.v`、`Sat.v`、`SFChain.v`）：HTTP/2 提交与消息层接受衔接，nginx 与 RFC 的接受分开定义，差异由 `H2Compat` 显式列出，且存在 nginx 提交而所有 RFC profile 拒绝的可达运行（`h2_dev_commit`）；HTTP/3 字段节可限定为从 HEADERS 字节读出（`h3_commit_fields_bound`）；组合规格 `ChainSecure` 的三个实例；提交时与最终状态一致（`h2_commit_final`、`h3_commit_final`）；最终定理的前提都有非平凡满足者（`Sat`）；基线与依赖图（`trusted-base.md` 第 8 节）。
- **X02**（`theories/ChainRelay.v`）：联合轨迹的写出与提交是 V 系列中继 `ngx_relay_close` 及其后端批处理流的前缀（`chain_trace_relay`、`chain_trace_hop2`）。

端到端只有 `Semantic`（Request、Origin、Order），没有 `Full`：两跳的结束位置在两条不同的载体上，不可比较，Boundary 按跳给出。

## 2. 去掉前提时的反例（都在模型中）

| 性质 | 前提 | 去掉后 | 反例定理 |
| --- | --- | --- | --- |
| Boundary | 后端按 RFC 读 Content-Length 等分帧（后端在类内） | 前后端分帧不一致即走私 | `BodyDev.cl0_backend_smuggles` 等偏差见证 |
| Request | 只在声明的范围与改写下比较 | Host 被改写、逐跳字段被去掉、含「_」的字段与 trailer 被丢弃 | `NgxE2E.ngx_policy_rewrites`、`NgxFull.ngx_drops_fields`、`HapFull.hap_drops_us`、`ScopeCompose.scope_strict` |
| Request | 分块函数 `part` 拼回内容 | 视图上的 `Relay` 仍成立，后端读到前端没发过的内容 | `Middle.ngx_relay_part_needed` |
| Origin | 两端来源记录一致 | 来源记录不一致时 `Identity` 不成立 | `InstH1.h1_origin_mismatch` |
| Order | 每跳是单连接、不重排 | 工作者池式调度不保序 | `DownOrder.qsched_pool_breaks`；`CompSpec.order_not_identity` |
| Connection | 中继保留关闭标志 | 不保留时在 `Connection: close` 之后仍转发 | `RelayClose.ngx_relay_close_stops` |
| Connection | 具体实现至少在抽象实现关闭处关闭 | 关闭策略间没有无条件精化 | `ClosePolicy.ngx_close_policy_matters`（条件是精确的：`ClosePolicy.close_policy_refines`），`TraceRefine.close_matters` |

## 3. 外部假设（不由 Rocq 内核保证）

- nginx、HAProxy 的代码与模型 `ngx_req`、`ngx_fwd`、`hap_req`、中继循环的对应（X7 及各 profile 文档）；
- nginx 的实际提前关闭策略（`early` 是参数）；
- nginx 写出 `qw_bytes_sp`（`implementations/nginx/proofs/` 的 VST 证明，A1）；
- 转发方式是 store-and-forward：nginx 读完整个请求才转发。early-forwarding（边读边转发）不在模型中。

见 [`trusted-base.md`](trusted-base.md) 与 [`assurance-e2e.md`](assurance-e2e.md) E21。
