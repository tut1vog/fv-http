# ES-V-H：终止与未完成的交换（ES161–ES170）

ES-V-G（[`execution-semantics-v16.md`](execution-semantics-v16.md)）把响应换成了字节，但只讲了“读得出”的情形。本轮讲“读不完”的情形：请求方向关闭、后端关闭（EOF）、前端停止读取、回收与重开、协议切换与隧道，以及它们对已经派发、尚未完成的请求意味着什么。核心是每个请求的生命周期（等待、部分、完成、终止）：它们互斥且完备，只按一个方向推进，终止的请求永远不会变成完成（Terminated ⇏ Completed）。

同时修正 ES-V-G 中合同与文档不一致的三处（第 11 节）：`RdOnline` 没有 EOF 条件；`stop_after` 不是“读方返回停止 ⇒ 下一状态停止”；`tiling_si` 的三种包含关系没有区分。

新文件：`theories/ESTerm.v`（ES162–ES164）、`theories/ESLife.v`（ES165–ES168）、`theories/ESTermRFC.v`（ES163、ES164 的 RFC 部分与 ES169）、`theories/ESTermWitness.v`（ES170）；`implementations/nginx/bridge/ImplRRCorr.v` 增加 `rr_conn_class`。SD、DA 与 ES01–ES160 的定义没有改动（`ESBytes.v` 只改了两段注释，`INVInterval.v` 只增加了三个定理）。生命周期状态用 INV-VI 的通用定义（[`inv-v6.md`](inv-v6.md)）。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES161 审计 | 请求方向关闭、响应 EOF、停止读取、回收、重开、协议切换各自对未完成请求的作用，见第 1 节 | — |
| ES162 结束方式 | 一次读取以“继续”或“停止”结束；以关闭定界的响应以后端关闭结束；读方返回空时前端等待，后端已关闭且线上无字节时（`Drained`），在任何不重开该槽位的有限延长中都不再读取（无限执行的结论见 v18 第 10 节） | `ESTerm.ReadCtx`、`ESTerm.Drained`、`ESTerm.drained_run` |
| ES163 EOF 合同 | 独立的读方合同 `RdEof`：以关闭定界的响应只在连接关闭后被接受；`RdOnline` 推不出它；在模型中，以关闭定界的响应只在后端关闭后读出、读走全部剩余字节，并且是该连接上最后一个写入；RFC 读方满足 `RdEof` | `ESTerm.RdEof`、`ESTermRFC.online_not_eof`、`ESTerm.bread_cls_eof`、`ESTerm.bread_written_cls`、`ESTerm.cls_last`、`ESTermRFC.rfc_eof`、`ESTermRFC.rfc_cd_eof`、`ESTermRFC.rfc_cd_waits` |
| ES164 停止信号 | 读方在当前槽位字节与 EOF 标志上对所有可用上下文都返回停止，则下一状态停止；返回继续则不停止；下一状态的停止标志恰好是读方的回答；可达状态上上下文唯一。HTTP 中“停止”恰好是关闭（CClose）或隧道（CTunnel），隧道恰好是 101 或对 CONNECT 的 2xx | `ESTerm.reader_stop_next`、`ESTerm.reader_keep_next`、`ESTerm.stop_iff`、`ESTerm.readctx_unique`、`ESTerm.reader_stop_next_reach`、`ESTermRFC.rfc_conn_class`、`ESTermRFC.rfc_stop_scope`、`ESTermRFC.rfc_connect_stops` |
| ES165 生命周期 | 每个已派发请求处于未派发、等待、部分、完成、终止之一；每一步只按 `INVOblig.ladv` 的方向推进；完成与终止是终态；终止的请求在任何后续运行中都不会完成 | `ESLife.blstat`、`ESLife.blstat_spec`、`ESLife.blife_adv`、`ESLife.blife_run`、`ESLife.bterm_not_completed`、`ESLife.bterm_forever`、`ESLife.bdone_forever` |
| ES166 双向关闭 | 请求方向的关闭与回收、后端关闭、刷出、写入不改变任何请求的状态；活着的请求只被“使槽位停止的读取”或“清除槽位”终止；已有交付、解析结果与派发记录永不改变 | `ESLife.quiet_req`、`ESLife.quiet_bytes`、`ESLife.term_causes`、`ESLife.assoc_stable` |
| ES167 重开隔离 | 重新打开槽位后，该槽位以前连接上的请求全部是完成或终止；新连接没有字节、没有停止标志，代次高于该槽位以前的所有派发记录 | `ESLife.reopen_isolates` |
| ES168 结论迁移 | 完成的请求有一个最终响应：从字节解析、为它生成、交给它的客户端，且只为它；每个请求至多一个最终响应；停止后线上残留字节仍是已生成未读响应的 tiling，并且在重新打开前不会被读 | `ESLife.done_e2e`、`ESLife.final_unique`、`ESLife.stop_residual` |
| ES169 条件对应 | `Hcx` 可由 IP 的意图等价（请求上下文观察者）推出；完整 HTTP 实例（请求用 RFC 序列化与解析，响应用 `rser` 与 `spec_resp`）中 `Hcx` 成立，`done_e2e` 的所有前提都已证；ImplRR 的交换读方在 `ExchangeRefines` 下与 RFC 读方对隧道的判定一致 | `ESTermRFC.hcx_of_ieq`、`ESTermRFC.ht_hcx`、`ESTermRFC.ht_hcx_ip`、`ESTermRFC.ht_done_e2e`、`ESTermRFC.exchange_conn_class`、`ImplRRCorr.rr_conn_class` |
| ES170 实例 | 完整 HTTP 字节运行：HEAD 加 GET 流水线都完成；“Connection: close”后流水线中的第二个请求终止；后端未回答就关闭，请求停在等待，重开前不再读取；两个中间响应后停止，请求终止而未完成 | `ESTermWitness.ht_run_head`、`ESTermWitness.ht_run_close`、`ESTermWitness.ht_run_eof`、`ESTermWitness.ht_run_interim` |

## 1. ES161：审计

| 事件 | 模型中的位置 | 对已派发、未完成请求的作用 |
| --- | --- | --- |
| 请求方向关闭 | `ESUnify` 的 `UEClose`（连接不再接受派发）；`ESClose` 的干净关闭 | 已派发的请求仍可读到响应：状态不变（`ESLife.quiet_req`）。`ESClose` 中关闭后队列中未写出的请求被取消（`ESClose.es_rst_adv`） |
| 回收 | `UEReclaim`（连接保持在槽位中，代次不变） | 状态不变（`ESLife.quiet_req`） |
| 清除 | `UEWipe`（槽位不再有连接） | 该连接上所有未完成请求终止（`ESLife.term_causes`） |
| 重开 | `UEOpen`（槽位为空时打开新连接，代次加一）；字节层清空该槽位的字节、上下文与停止标志 | 旧连接上的请求已经是完成或终止（`ESLife.reopen_isolates`） |
| 响应 EOF | `ESBytes` 的 `BClose`（后端缓冲为空时关闭） | 状态不变（`ESLife.quiet_bytes`）；如果线上也没有字节，任何不重开该槽位的有限延长中都不再读取（`ESTerm.drained_run`；v18 补充了“不会完成”与一条一直等待的无限执行） |
| 停止读取 | `BRead` 时读方返回“不再按 HTTP 读” | 该槽位上其余未完成请求终止（`ESLife.term_causes`）；残留字节不再被读（`ESLife.stop_residual`） |
| 协议切换与隧道 | 写方合同 `ESBytesRFC.rwok` 排除 101 与对 CONNECT 的 2xx；读方遇到时返回 CTunnel | 同“停止读取”；隧道之后的字节没有建模 |
| 中止（请求方向写到一半） | `ESAbort` 的 `XA` | 在 `ESClose` 的完成状态中是终止（见 [`inv-v6.md`](inv-v6.md) INV58） |

已有成果的缺口：`ESAbort`/`ESClose` 只覆盖请求方向（写出、交付、后端提交）；`ESBytes` 有停止与 EOF，但没有请求级的状态，也没有“终止”这一概念；`ESResp.Completed` 与 `ESResp.Unfinished` 只区分完成与否。本轮补上请求级生命周期，并把各终止原因接进去。

## 2. ES162：读取的结束方式

| 结束方式 | 读方结果 | 模型中 | HTTP 中 |
| --- | --- | --- | --- |
| 正常结束，连接继续 | 返回响应，`kp = true` | 下一状态不停止（`ESTerm.reader_keep_next`） | CKeep |
| 正常结束后关闭 | 返回响应，`kp = false` | 下一状态停止（`ESTerm.reader_stop_next`） | CClose：`Connection: close`、HTTP/1.0 无 keep-alive |
| 以关闭定界 | 只在 EOF 时返回，读走全部字节，`kp = false` | `ESTerm.bread_cls_eof`、`ESTerm.bread_written_cls` | RFC 9112 §6.3 第 7 项（`ESTermRFC.rcd`）：`ESTermRFC.rfc_cd_eof` |
| 协议切换 | 返回响应，`kp = false` | 停止 | 101（`ESTermRFC.rfc_stop_scope`） |
| 隧道 | 返回响应，`kp = false` | 停止 | 对 CONNECT 的 2xx（`ESTermRFC.rfc_connect_stops`） |
| 不完整，连接未关闭 | 返回空 | 前端等待更多字节 | `ESBytesWitness.w_partial`；以关闭定界的响应在关闭前也是这样（`ESTermRFC.rfc_cd_waits`） |
| 提前 EOF | 后端已关闭、线上无字节 | `Drained`：在槽位重新打开前不会再有读取（`ESTerm.drained_run`），请求停在等待或部分 | `ESTermWitness.ht_run_eof` |

模型里后端只能在缓冲为空时关闭（`BClose` 的守卫），写入是整个响应，所以“响应写到一半时 EOF”不出现；提前 EOF 的形式是“后端在为某个请求写出最终响应之前关闭”。

## 3. ES163：EOF 合同

`RdOnline`（ES154）说：在一个合格写入的前缀后接后续写入时，读方要么等待，要么返回所写响应并停在它的结尾。它不涉及 EOF 标志：一个在连接未关闭时就接受以关闭定界的响应的读方也满足它（`ESTermRFC.online_not_eof`）。所以 v16 文档里“只在后端关闭后读出”的说法没有证明（第 11 节）。

本轮把它作为独立合同：

```
RdEof := forall cx eof w x rest kp, rd cx eof w = Some (x, rest, kp) -> cls cx x = true -> eof = true
```

结论：

- `ESTerm.bread_cls_eof`（只用 `RdEof`）：读出的响应若以关闭定界，读取时后端已经关闭。
- `ESTerm.bread_written_cls`（`RdEof`、`RdOnline`、`cls` 尊重 `eqv`，可达状态）：后端写的是以关闭定界的响应时，读取时后端已关闭，读完后线上没有剩余字节，后端缓冲也为空。
- `ESTerm.cls_last`：以关闭定界的响应是该连接上最后一个写入，之后没有 `BGen`。这一条来自 `BGen` 的守卫，不来自读方合同。
- RFC：`ESTermRFC.rfc_cd_eof` 证明 RFC 读方接受第 7 项的响应时必有 EOF、剩余为空、连接关闭；`ESTermRFC.rfc_eof` 是 `RdEof` 的 RFC 实例（`cls := rcd`），`ESTermRFC.rfc_online_cd` 说明换成这个 `cls` 后 `RdOnline` 仍成立。写方合同 `rwok` 仍排除这种响应，所以 RFC 实例的后端不写它；读方一侧现在是证明了的。

## 4. ES164：读方停止信号与下一状态

`ESTerm.ReadCtx b k cx`：前端在槽位 `k` 上可能使用的上下文（队首请求经派发记录找到的请求的上下文）。

- `ESTerm.reader_stop_next`：一步 `BRead k` 中，若对每个 `ReadCtx` 上下文，读方在当前线上字节与 EOF 标志上都返回 `kp = false`，则下一状态 `b_stop k = true`。这是“读方返回停止 ⇒ 下一状态停止”。
- `ESTerm.reader_keep_next`：返回 `kp = true` 则下一状态不停止。
- `ESTerm.stop_iff`：下一状态的停止标志恰好是该步读方的回答。
- `ESTerm.readctx_unique`：可达状态上 `ReadCtx` 唯一，等于读位置那个响应写入时的上下文；所以 `ESTerm.reader_stop_next_reach` 只需要一个上下文。

适用范围由读方决定。HTTP 中（`ESTermRFC.rfc_stop_scope`）：`kp = false` 当且仅当连接结果是 CClose 或 CTunnel；CTunnel 当且仅当状态码 101（协议切换）或对 CONNECT 的 2xx（隧道）；CClose 包括 `Connection: close`、HTTP/1.0 无 keep-alive 与以关闭定界的内容。停止之后槽位在重新打开前不再被读（`ESBytes.stop_no_read`、`ESBytes.stop_persist`），这三种情形在模型中的作用相同；隧道或切换后的字节没有建模。

## 5. ES165：请求的生命周期

请求由派发位置 `p` 标识，派发记录 `(k, g, j, p)`：槽位、代次、连接内序号。`ESLife.blstat b p` 取 `INVOblig.lclass` 的四个观察：

- 已派发：派发记录中有第 `p` 项；
- 完成：有一个交给客户端的最终响应对应 `p`（`ESResp.Completed`）；
- 结束（不再活着）：槽位 `k` 上没有代次为 `g` 的连接（被清除或重开），或前端已停止读取该槽位；
- 已开始：有一个交给客户端的响应对应 `p`。

由此五个状态：未派发、完成（LDone）、终止（LTerm：未完成且不再活着）、部分（LPart：活着、有中间响应、无最终响应）、等待（LWait：活着、无交付）。`blstat` 是函数，所以互斥且完备；`ESLife.blstat_spec` 用 `ESResp.Completed`、派发记录与停止标志刻画每个状态。

`ESLife.blife_adv`：可达状态上每一步都有 `ladv (blstat b p) (blstat b' p)`：未派发可以到任何状态；等待到部分、完成、终止；部分到完成、终止；完成与终止不变。证明拆成 `INVOblig.lclass_adv` 的四个条件：派发记录、完成、已开始单调（`ESLife.sent_prefix`）；不活着且未完成的请求不会变为活着（`ESLife.blive_back`：新连接的代次大于该槽位已有派发记录的代次，停止标志只由重开清除），也不会完成（`ESLife.done_dead`：新交付只来自活着的槽位，派发位置唯一决定派发记录）。

Terminated ⇏ Completed 有两层：静态的 `ESLife.bterm_not_completed`（终止状态下没有最终交付），动态的 `ESLife.bterm_forever`（从终止状态出发的任何运行中都保持终止、永不完成）。

## 6. ES166：请求与响应两个方向的关闭

- `ESLife.quiet_req`：请求方向事件中，除了打开、派发与清除，其余事件（提交、释放、后端事件、请求方向关闭、回收）不改变任何请求的状态。
- `ESLife.quiet_bytes`：后端关闭、刷出、写入不改变任何请求的状态。
- `ESLife.term_causes`：等待或部分的请求变为终止，只能是“读取该槽位并使其停止”或“清除该槽位”。
- `ESLife.assoc_stable`：沿任何运行，交付列表、解析结果列表与派发记录都只在末尾追加，已建立的对应不变。

“完成的关联保持稳定”由 `ESLife.bdone_forever` 与 `ESLife.assoc_stable` 合起来给出：完成的请求一直完成，它的最终交付、解析结果与派发记录不变。

## 7. ES167：回收与重开

`ESLife.reopen_isolates`：一步重开槽位 `k` 后，(1) 派发记录中槽位 `k` 的每个请求都是完成或终止，此后保持（`ESLife.blife_run`）；(2) 槽位 `k` 的线上字节、后端缓冲、幽灵上下文为空，停止与 EOF 标志为假；(3) 新连接的代次 `g0` 大于该槽位所有派发记录的代次。旧代次的请求不会再得到交付（一个交付对应的派发记录的代次是读取时槽位上连接的代次），新连接的字节从空开始，历史记录与当前代次的归属互不干扰。

## 8. ES168：迁移

- `ESLife.done_e2e`（`RdOnline`、`Hcx`）：完成的请求 `p` 有交付 `m`：最终响应、对应 `p`、为 `p` 生成（`ESGen.GeneratedFor`）、交给 `p` 的客户端（`ESGen.Origin`）、前端解析结果与生成响应满足 `eqv`，并且满足这两点的派发位置只有 `p`。这是 `bytes_e2e`、`bytes_queue` 在生命周期上的形式。
- `ESLife.final_unique`：每个请求至多一个最终交付（终态唯一）；与 `ESLife.bterm_forever` 合起来，终止的请求一个也没有。
- `ESLife.stop_residual`（还需要合格写入非空）：停止后槽位字节流仍是 tiling（ES158），沿任何不重开该槽位的运行，都没有对它的读取，停止标志保持。

## 9. ES169：条件对应

三类证明分开：

| 层次 | 内容 | 本轮 |
| --- | --- | --- |
| 模型证明 | 参数化的写方、读方与合同（`RdOnline`、`RdEof`、`Hcx`、写方合同） | ES162–ES168 全部在这一层 |
| 协议参考实例 | 合同由 RFC 参考语义证明 | 响应：`rfc_online`、`rfc_eof`、`rfc_stop_scope`；请求：`CompInst.spec_view_faithful`；上下文：`ESTermRFC.ht_hcx` |
| 实现证明 | 实现的读方满足参考读方的合同 | ImplRR：`ImplRRCorr.rr_written`、`ImplRRCorr.rr_conn_class`，在 `ExchangeRefines` 之下 |

请求上下文（`Hcx`）。IP 分支目前没有 HTTP 请求上下文保持的定理。`ESTermRFC.hcx_of_ieq` 给出 IP 需要提供的形式：若后端提交与转发请求的读方关系是请求上下文观察者（`IPIntent.obs_ker`）下的意图等价（`IPIntent.IEq`），且提交可解释，则上下文相同，即 `Hcx`。`Hcx` 仍作为 ES 的正式跨分支义务保留；在完整 HTTP 实例中它直接成立（`ESTermRFC.ht_hcx`：读方关系是相等，上下文是方法），也可经 IP 的形式推出（`ESTermRFC.ht_hcx_ip`）。

完整 HTTP 双向实例：请求是 `ReqFwd.qwrite`，由 RFC 序列化写出、由 RFC 解析器（`CompInst.spec_view_mr`）提交；响应由 `RSer.rser` 写、`Response.spec_resp` 按请求方法读。`ESTermRFC.ht_done_e2e` 是 `ESLife.done_e2e` 在这个实例上的形式，所有前提都已证明。

响应关闭语义：`ESTermRFC.rfc_conn_class`（单个响应）与 `ESTermRFC.exchange_conn_class`（整段交换：连接结果是最终响应的）把停止的范围落到状态码与方法上。

ImplRR：`ImplRRCorr.rr_conn_class`：满足 `ExchangeRefines` 的交换读方返回隧道，当且仅当它读出的最终响应是 101 或对 CONNECT 的 2xx，与 RFC 读方一致。ImplRR 的 `rr_bclosed_frozen`（后端请求方向关闭后不再读请求）对应本模型的 `ESBytes.stop_persist`；ImplRR 仍是流水线深度 1、整段交付，与本模型只在这两点上对应。

## 10. ES170：实例与联合审计

`ESTermWitness` 的四个运行都用完整 HTTP 实例（请求与响应都是真实 HTTP/1.1 字节，在模型中计算，不运行任何实现）：

| 运行 | 过程 | 结果 |
| --- | --- | --- |
| `ht_run_head` | HEAD 与 GET 流水线到一个槽位；HEAD 的响应带 `Content-Length: 5` 而没有内容，GET 的响应随后 | 两个请求都完成；两个解析结果分别与 `rhead`、`r200` 相关；线上无剩余 |
| `ht_run_close` | 两个 GET；第一个的响应带 `Connection: close`，后端也回答了第二个 | 第一个完成，第二个终止；槽位停止；第二个响应的字节留在线上 |
| `ht_run_eof` | 一个 GET 被后端提交后，后端未回答就关闭 | 槽位 `Drained`，请求等待且未完成；重开前不再读 |
| `ht_run_interim` | 一个 GET；先读 `100 Continue`（部分），再读带 `Connection: close` 的 100 | 停止后请求终止：两个中间响应、没有最终响应，未完成 |

联合审计（INV-VI 对照见 [`inv-v6.md`](inv-v6.md) 第 6 节）：

| 性质 | 类别 | 结论 |
| --- | --- | --- |
| 每个请求至多一个最终响应 | 安全 | `ESLife.final_unique` |
| 完成的请求不回到等待，终止的请求不完成 | 安全（状态单调） | `ESLife.blife_adv`、`ESLife.bterm_forever` |
| 每个请求最终得到响应或被显式终止 | 活性 | 没有证明：`ht_run_eof` 只说明有限执行可以停在等待（v18 第 10 节补充了一条一直等待的无限执行 `ESJoint.idle_forever`）；只有有限前缀表示（`INVOblig.settle_extend`） |

可信基：

| 前提 | 在实例中 |
| --- | --- |
| `RdOnline` | RFC 读方已证 |
| `RdEof` | RFC 读方已证（`cls := rcd`）；ES-V-G 的 RFC 实例 `cls` 恒假，平凡成立 |
| `Hcx` | 完整 HTTP 实例已证；一般情况下是跨分支义务（IP 形式见 `hcx_of_ieq`） |
| 写方合同 `wok`、后端生成合同 | 模型前提（`BGen` 与 `FGen` 的守卫） |
| 请求读方 `faithful_tr`、`accept_stable` | 完整 HTTP 实例中由 RFC 解析器证明 |

所有新结论在全局上下文中闭合（`scripts/check-es.sh`）。

## 11. 对 ES-V-G 的修正

1. EOF。v16 第 0 节 ES154 一行与第 1 节审计表说“以关闭定界的响应只能最后一个，并且只在后端关闭后读出”，这是 `RdOnline` 推不出的（`ESTermRFC.online_not_eof`）。“只能最后一个”来自 `BGen` 的守卫（`ESTerm.cls_last`）；“只在后端关闭后读出”需要独立的 `ESTerm.RdEof`（`ESTerm.bread_cls_eof`、`ESTerm.bread_written_cls`）。v16 已改。
2. 停止的方向。`ESBytes.stop_after` 说的是“下一状态不停止，或读方对某个上下文返回停止”，不是“读方返回停止 ⇒ 下一状态停止”。后者是 `ESTerm.reader_stop_next`（以及 `stop_iff`、`reader_stop_next_reach`）；`ESBytes.v` 的注释已改。
3. `tiling_si` 的三种包含关系：区间作为列表元素的包含、字节足迹的集合包含、锚点一致且足迹包含（SD 的 `Owns`），见 [`inv-v5.md`](inv-v5.md) 第 2 节的修正与 `INVInterval.member_owns`、`INVInterval.foot_not_owns`、`INVInterval.owns_not_member`。

## 12. 限制

- v17 初稿中“请求永远等待”的说法超出了证明：`ht_run_eof` 与 `drained_run` 只覆盖有限延长。已改为有限延长的表述；无限执行见 v18 第 10 节。

- 生命周期是派发之后的；提交但未派发的请求是“未派发”，其取消属于 `ESClose`（请求方向）。
- 提前 EOF 只有“后端在写出最终响应之前关闭”一种形式：写入是整个响应，后端只在缓冲为空时关闭，响应写到一半时断开没有建模。
- RFC 实例的写方仍不写以关闭定界与分块编码的响应；`RdEof` 的 RFC 证明只在读方一侧。
- 隧道与协议切换之后的字节没有建模；停止之后的残留字节被丢弃（重开时清空）。
- 没有“每个请求最终完成或终止”的活性；没有重试、多路复用、复杂恢复。
- `Hcx` 的 IP 形式是桥接定理，IP 分支还没有 HTTP 请求上下文保持的实例；完整 HTTP 实例中它直接成立。
- 只在模型中证明，没有在任何实现上运行。
