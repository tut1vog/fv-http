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
| Connection Integrity | `Security.ConnI`，`Security.ngx_rfc_connection_traces` | nginx 在它关闭的请求之后不再读入、不再转发，写出数等于转发读入数；轨迹系统每个可达状态上，已消费位置是已提交请求的结束位置，未消费字节是某个写出的真前缀（`CompTrace.Inv`） | 第 1 跳：任意提前关闭策略 `early`；第 2 跳：带关闭标志的任意 RFC profile | `NgxPolicy.ngx_reads_close_mr`、`ngx_relay_close_count`、`ngx_relay_close_after_close`，`RelayClose.ngx_relay_close_mr`，`ClosePolicy.ngx_close_trace_safe`，`SpFull.h1_full_sp_trace_safe_close` |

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
- nginx 写出 `qw_bytes_sp`（fv-nginx 的证明，A1）；
- 转发方式是 store-and-forward：nginx 读完整个请求才转发。early-forwarding（边读边转发）不在模型中。

见 [`trusted-base.md`](trusted-base.md) 与 [`assurance-e2e.md`](assurance-e2e.md) E21。
