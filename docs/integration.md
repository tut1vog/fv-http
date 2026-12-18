# 主线与请求走私定义的对接（INT）

`bridge/theories/ImplSD.v` 把连接池与请求/响应模型（`ImplPool`、`ImplRR`）投影到 SD 分支的形式化定义上，并在投影上证明 SD 的安全性质。`bridge/theories/ImplSDWit.v` 是具体运行上的见证。全部无公理（`scripts/check-assumptions.sh` 的「INT integration」一块）。

要回答的问题是：主线已经证明的性质（`pool_isolation`、`rr_e2e_indexed` 等），放到 SD 的请求走私定义下，究竟意味着什么。答案写成定理，而不是两个定义直觉上的相似。

## INT01：两边的对象

SD（`theories/SD*.v`）把单跳 H1 上的请求走私定义为一个偏移配置上的性质：

| SD 对象 | 含义 | 主线中的来源（请求方向，连接 `u`） | 主线中的来源（响应方向，连接 `u`） |
| --- | --- | --- | --- |
| 写入方 | 写出请求的一方 | nginx | 后端 |
| `cs` | 写入方每条请求的结束偏移 | `req_cs`：nginx 在 `u` 上各次写出的结束偏移（`SDH1.ends` 作用于 `up_ws`，即 `u_fq` 的转发写出） | `rends`：后端各个完整回答的结束偏移（`r_ans` 的 `W` 前缀长度） |
| 读取方 | 读出消息的一方 | 后端（`spec_full_mr prof`） | nginx（读者 `xr`） |
| `ce` | 读取方每次消费的结束偏移 | 后端在 `u` 上的读取记录 `es`（`SDH1.RunRec` 作用于 `betau (p_up p u)`） | `resp_ce`：nginx 在 `u` 上读出的各次交换的 `e_t` |
| `me` | 读取方每条消息的结束偏移 | 同 `ce`（读者精确，见 INT02） | 同 `ce` |
| `hs`、`gs` | 头部结束偏移 | 主线不建模 | 主线不建模 |
| 消息与请求的身份 | — | `p_log` 中 `u` 上的第 `j` 项、`u_got` 的第 `j` 项 | `r_ev` 中 `u` 上的第 `j` 个事件、`r_ans` 的第 `j` 项 |

SD 的核心定义是 K3 `SDControls.MsgViolation cs ce me`：存在消息 `j`，它不从某条请求的起点开始，或越过了那条请求的终点。在 `UWF`、`DWF`、`InRange` 下（`mclean_iff`），不违反 K3 等价于：对每条消息 `m`，存在请求 `r`，`start(m) = start(r)` 且 `end(m) ≤ end(r)`。

## INT02–INT04：请求方向

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| INT02 | `exact_runrec` | 读者精确（`faithful_exact`：接受时剩余字节恰为写出之后的字节）时，执行记录的第 `j` 项就是第 `j` 次写出的结束偏移，关闭的接收方的最后一项也不例外。所以消费终点就是消息终点，`ce = me` 不丢信息（对照 SD 的 O9：对丢弃余量的读者，两者在最后一项上不同） |
| INT02 | `exact_k3`、`exact_record_unique` | 精确读者的任何执行，其配置 (`ends`, `es`, `es`) 不违反 K3；记录是状态的函数 |
| INT02、INT04 | `pool_sd_k3` | 在 `pool_secure` 的适用范围内（`HostCfg`、`Bound`、`Scope`、`concat (part b) = b`，后端读者 `spec_full_mr prof`），每个上游连接恰有一条后端记录；它的项数等于后端读到的请求数；第 `j` 项等于 nginx 第 `j` 次写出的结束偏移；配置 (`req_cs`, `es`, `es`) 不违反 K3 |
| INT03、INT04 | `pool_sd_instance` | 配置中的消息 `j` 恰是一次完整写出：它在 `u_out` 中的字节等于 nginx 为 `u` 上第 `j` 条记录 `(i, u, q)` 写出的 `qw_bytes_sp (fw (fwq q))`；`q` 是客户端 `i` 的提交，`FromWire`（来自 `i` 自己字节的一个连续区间）；后端把它读成 `a`，`req_sim a (fw q)` |
| — | `pool_sd_free` | 同一结论用 `SDSpec.SmugglingFree`（SD55，K3 的正面形式）陈述：`not_violation_free` 证明不违反 K3 即 `SmugglingFree`，不需要 `UWF`、`DWF` 前提 |
| — | `pool_sd_k5` | 同一配置也不违反 K5 `Swallowed`（没有请求的起点被吞掉），没有 K1 `Desync`，因此 `ProvFree P_h1`（`SDCarrier.h1_no_desync_provfree`） |

## INT05：响应方向

SD 的定义只针对请求方向（SD43 的范围）。它的结构与方向无关：一个写入方按顺序写出若干单元，一个读取方按顺序读出若干单元。INT05 把同样的结构用在响应方向上，写入方是后端，单元是一个完整回答（若干临时响应加一个最终响应），读取方是 nginx，单元是一次交换。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| INT05 | `ce_reach` | 不变式：每个回答至少含一个响应；后端只写回答时（`r_bad = false`），`u` 上第 `j` 个事件恰占 `[|W(ans[0..j))|, |W(ans[0..j]))|)`，即第 `j` 个回答的字节 |
| INT05 | `rr_sd_k3_resp` | 对满足 `ExchangeRefines` 的读者，后端只写回答时，配置 (`rends`, `resp_ce`, `resp_ce`) 的每一项与回答终点相同，不违反 K3 |
| INT05 | `rr_sd_free_resp` | 响应方向的 `SmugglingFree` |
| INT05 | `rr_sd_k5_resp` | 同一配置也不违反 K5，没有 `Desync` |

## INT06：连接生命周期

| 层 | SD | 主线 | 对应 |
| --- | --- | --- | --- |
| 读取方关闭 | `s_bclosed`；关闭读的最后一项可能丢弃余量（`SDMsg.exec_discard`） | 后端 `u_bclosed`（`rr_bclosed_frozen`：此后它读到的请求冻结） | 后端读者精确，没有丢弃（`exact_runrec` 对关闭的接收方同样成立） |
| 写入方关闭 | `s_fclosed`，`EAbort` 的半截写出 | nginx 的 `PUpClose`、`RUpClose`（`r_dead`） | 主线的写出都是完整的 `qw_bytes_sp`；半截写出不在池模型内 |
| 响应写入方关闭 | — | `r_fin`（`rr_fin_frozen`） | 关闭后 `rends` 与 `r_in` 冻结；在延迟观察模型 `RRLate` 中晚到的请求得不到响应（`rrlate_fin_no_delivery`） |
| 复用 | SD 是单个连接上的一串消息，复用就是同一配置的延续 | `RAccept`、`RRelease` 的前提：`r_pend = []`、`r_pos = |r_in|`、`r_dead = false`、`r_fin = false` | 复用不切断配置：投影按连接 `u` 取，跨越多次租用 |

## INT07：组合定理

`int_secure`：在 `pool_secure` 的适用范围内，读者满足 `ExchangeRefines xr rp` 时，对每个上游连接 `u`：

1. 请求方向：后端记录 `es` 唯一，(`req_cs`, `es`, `es`) 不违反 K3；
2. 后端只写回答时，响应方向 (`rends`, `resp_ce`, `resp_ce`) 不违反 K3；
3. 并且 `u` 上交给客户端的每个响应 `e`，都有同一个 `j` 使得：
   - `e` 是响应配置的消息 `j`，`prev resp_ce j = e_s e`、`nth j resp_ce = e_t e`，它读到的字节 `r_in[e_s, e_t)` 恰是后端第 `j` 个回答 `ans` 的字节；
   - 请求配置的消息 `j` 恰是 nginx 为 `u` 上第 `j` 条记录 `(e_cl e, u, q)` 写出的字节，`q` 来自 `e` 自己的客户端的字节（`FromWire`）；
   - 后端把消息 `j` 读成 `a`，`server_ok a ans`，`e` 的响应逐个 `rsp_sim` 于 `ans`。

所以，在这些前提下，主线的端到端性质蕴含：两个方向上的 SD 结构核心（K3）都不被违反，并且两个方向的第 `j` 条消息属于同一个请求实例。

```
实现精化 ∧ 部署假设（HostCfg、Bound、Scope、part、后端读者、ExchangeRefines、r_bad = false）
  ⟹ RR 安全（rr_e2e_indexed）
  ⟹ SD 安全：请求方向 ¬K3 ∧ ¬K5 ∧ ¬Desync，响应方向 ¬K3 ∧ ¬K5 ∧ ¬Desync，二者按 j 对齐
```

## INT08：投影的充分性

一个投影可能因为丢掉了关键信息而让结论过于容易成立。逐项核对：

| 信息 | 投影是否保留 | 后果 |
| --- | --- | --- |
| 请求结束偏移 `cs` | 保留，取自 nginx 实际写出的字节（`pool_secure` 证明 `u_out` 就是这些写出的拼接） | — |
| 后端消费偏移 `ce` | 保留，取自后端执行的记录 `RunRec`，不是由结论构造的；记录唯一 | — |
| 消息偏移 `me` | 用 `ce` 代替 | 只对精确读者正确。`exact_runrec` 证明两者相等；对丢弃余量的读者（SD 的 O9）这一代替不成立，投影会把丢弃的字节算进消息 |
| 头部结束 `hs`、`gs` | **不保留** | K4 `RefViolation` 与 `HeadOnly` 不能在投影上判定。按 v6 的分层，K3 是结构核心，K4 是语法一致性，所以对接到 K3 是有意义的；但「主线蕴含 K4 不违反」没有证明 |
| 字段内容 | 不在 K3 配置里 | 由 `req_sim`、`rsp_sim`（`pool_sd_instance`、`int_secure` 的第 3 项）另行保证 |
| 第一跳（客户端 → nginx） | **没有投影** | 写入方是客户端，任意字节，没有「写入意图」（SD 的 A1），所以没有 `cs`。主线对第一跳给出的是消费的连续性与来源（`Tiles`、`FromWire`），不是 K3 |
| 响应方向 | 结构类比 | SD 的定义和评估都只针对请求方向；响应方向的 K3 是同一结构的实例，不是 SD 已评估过的判据 |
| 后端写入任意字节（`RJunk`） | 前提 `r_bad = false` 排除 | 后端写了非回答字节时，响应配置的 `cs` 没有定义，K3 结论不成立；归属与区间（`rr_owner`、`rr_resp_tiles`）仍然成立 |

投影不是空的：`ImplSDWit.naive_resp_k3` 在违反读者契约的运行上算出响应配置 (`[63]`, `[25; 63]`, `[25; 63]`)，第 1 条消息从回答中间开始，违反 K3；同一运行的请求方向不违反（`naive_req_clean`）。投影恰好在读者违约的那一侧看到问题。

## INT09：见证

| 定理 | 内容 |
| --- | --- |
| `ImplSDWit.int_sat` | `rr_sat` 的末状态满足 `int_secure` 的全部前提；后端读了两条请求，请求配置不违反 K3；响应配置为 (`[63; 101]`, `[63; 101]`, `[63; 101]`)，每次交换就是一个完整回答 |
| `ImplSDWit.naive_resp_k3` | 违约读者 `naive`：后端只写了回答，响应配置违反 K3 |
| `ImplSDWit.naive_req_clean` | 同一运行的请求方向不违反 K3 |
| `ImplRRWit.never_vacuous` | 永不成功的读者满足 `ExchangeRefines`，但不是 `ExchangeComplete` |
| `ImplRRWit.rfc_complete` | RFC 读者既满足契约，又完整 |

## INT 前置维护项（RRC 评审）

| 项 | 处理 |
| --- | --- |
| P1：`RespTile` 的剩余 `x'` 是自由的 | 新增 `RespTileS` 与 `rr_resp_tiles_strong`：存在 `d`，`e_t ≤ d ≤ |w|`，读者在 `w[e_s, d)` 上读出这次交换，并把 `w[e_t, d)` 作为未读字节返回。剩余字节现在绑定到连接上实际存在的字节 |
| P1：`ExchangeRefines` 可以空成立 | 契约分三层：`ExchangeRefines`（安全：成功时与 RFC 读者一致）、`ExchangeAdequate xr rp D`（在声明的输入域 `D` 上，RFC 读者成功时 `xr` 也成功，边界与连接状态相同）、`ExchangeComplete`（`D` 为全体）。`refines_complete_agree`：既精化又完整的读者与 RFC 读者接受同样的交换。`never_vacuous` 说明第一层单独不保证可用性。端到端定理只需要第一层 |
| P2：FIN 的延迟观察 | 新增延迟观察模型 `RRLate`：在 `RRStep` 之外允许 `r_fin = true` 时仍发送请求、归还连接（`LAccept`、`LRelease`）。`rrlate_fin_no_delivery`：后端关闭且字节已读完的连接上，此后不再有投递；`rrlate_accept_unanswered`：晚到的请求得不到任何响应，也就得不到别人的。只用到读者的后缀性质 `XSuffix`。`RRLate` 中其余 RR 定理（`rr_e2e` 等）尚未重新证明 |
| 文档：`n13` | 更正：`n13` 时后端只写了 100，`naive` 把它当作完整交换，`spec_exchange` 还在等最终响应 |

## INT10：结论的三类

| 类别 | 结论 |
| --- | --- |
| 已证明（无公理） | `exact_runrec`、`exact_k3`；`pool_sd_k3`、`pool_sd_free`、`pool_sd_instance`、`pool_sd_k5`；`ce_reach`、`rr_sd_k3_resp`、`rr_sd_free_resp`、`rr_sd_k5_resp`；`not_violation_free`；`int_secure`；见证 `int_sat`、`naive_resp_k3`、`naive_req_clean`；前置项 `rr_resp_tiles_strong`、`refines_complete_agree`、`rrlate_fin_no_delivery`、`rrlate_accept_unanswered`、`never_vacuous`、`rfc_complete` |
| 条件成立 | 以上定理在这些前提下成立：`HostCfg`、`Bound`、`Scope`、`concat (part b) = b`、后端读者 `spec_full_mr prof`（精确、稳定）、nginx 读者满足 `ExchangeRefines`、响应方向 `r_bad = false`。真实 nginx 的上游响应解析器是否满足 `ExchangeRefines` 未证明（`NgxResp.ngx_resp_dev_1xx` 显示它在 1xx 上与 RFC 读者不同） |
| 尚未覆盖 | K4、`HeadOnly`（投影没有头部边界）；第一跳的 SD 配置（没有写入意图）；`RRLate` 下的 `rr_e2e`；响应方向 K3 作为走私判据的评估；SD 的 O22（独立复核）、O23、O24 |

可信基没有新增假设：`ImplSD.v`、`ImplSDWit.v` 只用到已有的模型与定理。新增定理已加入 `scripts/check-assumptions.sh`；`int_secure` 加入 `scripts/impl-deps.py`、`scripts/impl-deps-term.py` 的根，它在证明项中用到的精化引理与其他根相同。
