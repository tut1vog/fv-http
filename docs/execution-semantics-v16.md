# ES-V-G：响应字节流与 Exchange 精化（ES151–ES160）

ES-V-F（[`execution-semantics-v15.md`](execution-semantics-v15.md)）里的响应是抽象值 `Rsp` 加一个 `fin` 标志，前端拿到的就是后端生成的那个值。本轮把这一段换成字节：后端写字节，前端用自己的解析器从字节里读出响应，读到哪个响应、在哪里结束都由字节决定。然后证明字节层执行模拟到 ES-V-F，`gen_queue`、`gen_e2e`、`gen_e2e_full` 迁移到字节层，并且前端解析出的响应与后端生成的响应一致（到 `rsp_sim` 为止）。

新文件：`theories/ESBytes.v`（ES152–ES159 的通用部分）、`theories/ESBytesRFC.v`（ES151 审计、ES154 与 ES155 的 RFC 实例）、`theories/ESBytesWitness.v`（ES160）；`implementations/nginx/bridge/ImplRRCorr.v` 增加 `rr_written`。ES01–ES150、SD、DA 的定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES151 审计 | 已有的响应分帧、Exchange、读方合同与 ESGen 抽象响应的差距，见第 1 节 | — |
| ES152 字节状态 | 每个槽位：后端未刷出的字节、线上未读字节、后端是否关闭、前端是否停止读取；前端交付的解析结果。幽灵：后端写每个响应用的上下文、是否写过以关闭定界的响应。前端不读幽灵字段 | `ESBytes.bstate`、`ESBytes.BStep` |
| ES153 参数化写方与读方 | 写方 `ser cx x`、读方 `rd cx eof bytes`（返回响应、剩余字节、是否继续按 HTTP 读）；上下文 `cx` 是请求决定响应分帧的信息（HTTP 中是方法）。后端从自己的提交取上下文（`qctx`），前端从自己派发的请求取（`lctx`），经自己的派发记录找到。没有正确上下文时分帧会错：HEAD 的响应按 GET 读会吞掉下一个响应的五个字节 | `ESBytes.BStep`、`ESBytesRFC.head_ctx_matters` |
| ES154 分帧合同 | `RdOnline`：在一个合格写入（`wok`）后接后续写入的任意前缀上，读方要么等待或拒绝，要么返回所写的响应（到 `eqv`）并恰好停在它的结尾。它没有 EOF 条件，推不出“以关闭定界的响应只在后端关闭后读出”（`ESTermRFC.online_not_eof`）；这一性质由 ES-V-H 的独立合同 `ESTerm.RdEof` 给出，“只能最后一个”来自 `BGen` 的守卫（`ESTerm.cls_last`），见 v17 第 11 节。RFC 实例满足 `RdOnline`；`Hcx`：后端对一个提交的上下文等于前端对相关请求（`R`）的上下文 | `ESBytes.RdOnline`、`ESBytesRFC.rfc_online`、`ESBytesRFC.resp_app` |
| ES155 Exchange 映射 | 先写若干中间响应再写一个最终响应，恰好是 RFC 的 `Exchange`，任何客户端 profile 的 `spec_exchange` 都读回这些响应并停在结尾；`rfin` 给出 ESGen 的中间与最终划分；ImplRR 的读方合同下同样成立 | `ESBytesRFC.written_exchange`、`ESBytesRFC.written_spec_exchange`、`ESBytesRFC.exchange_fin`、`ImplRRCorr.rr_written` |
| ES156 增量交付 | 后端可以把任意多个字节刷到线上（`BFlush`），包括把一个响应切开；前端能执行的读取（只看自己的守卫）一定是 ESGen 的一次读取；前端按解析结果的 `fin` 更新队列，与抽象模型一致 | `ESBytes.bread_enabled`、`ESBytes.bread_fin` |
| ES157 观察模拟 | 字节层到 ESGen 的 `INVEvent.ObsFwdSim`；与 `ESGen.gen_proj` 经 `INVInterval.obsfwdsim_compose` 复合，到 ES-V-E | `ESBytes.bytes_proj`、`ESBytes.bytes_resp_proj` |
| ES158 读取来源 | 字节不变量：一个槽位上未读的字节恰好是已生成未读响应的写入；一次读取恰好消耗读位置上那个响应的写入，并返回它；槽位字节流中每个位置恰好属于一个已生成响应；未读字节从读位置那个响应的区间起点开始 | `ESBytes.binv`、`ESBytes.bread_exact`、`ESBytes.bytes_unread`、`ESBytes.bytes_tiling`、`ESBytes.bytes_owned` |
| ES159 结论迁移 | `gen_queue`、`gen_e2e`、`gen_e2e_full` 在字节层成立，并且交付的解析结果与生成的响应相关；端到端链上后端写响应用的上下文等于前端读它用的上下文 | `ESBytes.bytes_queue`、`ESBytes.bytes_e2e`、`ESBytes.bytes_e2e_full`、`ESBytes.bytes_dl` |
| ES160 实例 | RFC 响应语义（`rser` 写，`spec_resp` 读）下的完整运行：中间响应 100 与最终响应 200，后端分两次刷出且把 200 切开，前端在不完整的字节上读不出任何东西，补齐后读出；另一请求未完成 | `ESBytesWitness.bytes_full_run`、`ESBytesWitness.w_partial` |

## 1. ES151：已有成果与 ESGen 抽象响应的差距

| 已有成果 | 覆盖 | 与 ESGen 的差距 |
| --- | --- | --- |
| `Response.Resp`、`Response.spec_resp` | 一个响应的 RFC 关系与可执行读方；上下文是方法与是否已关闭 | 只读一个响应，没有执行 |
| `Response.Exchange`、`Response.spec_exchange` | 中间响应后接一个最终响应；101 是否当作中间响应取决于请求是否提出 Upgrade | 交换整体读出，没有逐个响应的事件 |
| `RSer.rser`、`RSer.rser_roundtrip` | 写一个响应，严格读方读回它并停在结尾，后面接什么都一样 | 只对完整写入 |
| `RPair.rd_stream_prefix` | 一条连接上多个最终响应的读出是所写响应的前缀 | 只有最终响应，只对完整写入，没有交付身份 |
| `ImplRR`（nginx 响应路径） | 按交换读出，交给持有连接的客户端 | 流水线深度 1，整段交换交付 |

缺的是：一个读方在任意前缀上的行为（增量到达时不能提前读出、不能读错边界），以及读出的响应与生成身份的联系。`ESBytesRFC.resp_app` 补上前者：连接未关闭时，前缀上的解析在追加字节后仍是同一个解析；与 `Response.resp_unique` 合起来得到 `ESBytesRFC.rfc_online`。后者由 ES158 的字节不变量给出，不是假设。

需要逐项审计的响应类别：

| 类别 | 本轮处理 |
| --- | --- |
| 1xx 中间响应 | 在范围内；`rfin` 为假，不推进请求序号（ESGen 的合同），`ESBytesRFC.exchange_fin` |
| 101 Switching Protocols | 写方合同 `rwok` 排除；若后端仍写了，RFC 读方返回不再按 HTTP 读（`ESBytesRFC.rfc_tunnel_stops`），前端停止读取该槽位（“读方返回停止 ⇒ 下一状态停止”是 ES-V-H 的 `ESTerm.reader_stop_next`；本轮的 `ESBytes.stop_after` 只是反方向），直到重新打开（`ESBytes.stop_no_read`、`ESBytes.stop_persist`） |
| HEAD 的响应 | 在范围内；读方用前端派发记录里的方法，HEAD 的响应不读内容（`ESBytesRFC.head_ctx_matters`） |
| CONNECT 的成功响应 | 与 101 相同，写方合同排除，读方遇到即停止 |
| 无消息体的响应（204、304、1xx） | 在范围内，由 `rser_ok` 的分帧条件约束 |
| 以关闭定界的响应 | 通用层支持（`cls`，只能最后一个由 `BGen` 的守卫保证）；“后端关闭后才可读出”需要独立的 EOF 合同，ES-V-H 补上（`ESTerm.bread_cls_eof`）；RFC 实例的写方 `rser` 只用 Content-Length 分帧，不产生这种响应 |
| “Connection: close” 的响应 | 在范围内；读方读出后停止读取该槽位（`ESBytesRFC.rfc_close_stops`） |
| 未完成的交换 | 允许：未刷出、未读完的字节留在状态里；`w_partial` 是读不出东西的不完整前缀 |

## 2. ES152–ES156：模型

`ESBytes.BStep` 的事件：

- `BReq e`：请求方向的事件，原样执行 ESGen；打开槽位时清空该槽位的字节状态。
- `BGen k x`：执行 ESGen 的生成步骤（其守卫是 ES-V-F 的后端合同），并用所回答提交的上下文写出 `ser cx x`，要求写方合同 `wok cx x`、未写过以关闭定界的响应、后端未关闭。
- `BFlush k n`：把未刷出的前 `n` 个字节移到线上。
- `BClose k`：未刷出的字节为空时，后端关闭。
- `BRead k`：前端的守卫只用前端自己的信息：槽位有连接、队首是 `(j, cl)`、派发记录里有 `(k, 代次, j, p)`、第 `p` 次派发的请求是 `r`、未停止读取、`rd (lctx r) eof 线上字节` 返回响应。读出的响应进入 `b_dl`，剩余字节留在线上，读方说不再按 HTTP 读时停止读取。它同时是 ESGen 的一次读取；`ESBytes.bread_enabled` 证明前端守卫成立时这一步总是存在，所以这个条件不额外限制前端。

## 3. ES157–ES158：不变量与读取来源

`ESBytes.BInv`：对每个有连接的槽位，

1. 幽灵上下文与已生成响应一一对应；
2. 线上未读字节接上未刷出字节，恰好是读位置之后所有已生成响应的写入的拼接；
3. 每个已生成响应满足写方合同，以关闭定界的只能是最后一个，并且它的上下文是某个同（槽位，代次）、序号为它所回答请求的后端提交的上下文；
4. 后端关闭后没有未刷出字节；

以及前端交付的解析结果与 ESGen 交付的生成响应逐个满足 `eqv`。

读取一步的证明：前端用派发记录找到的请求 `r`，队首序号 `j` 等于读位置上响应所回答的序号（ESGen 的 `SlotG`），该序号的后端提交来源唯一（ES-V-E 的不变量），来源请求与转发请求相关（`USafe`），所以 `Hcx` 给出前端上下文等于后端写这个响应时的上下文。然后分帧合同给出读出的响应与所写响应相关，剩余字节正是后面的写入。字节与生成身份一致是这样推出来的，不是假设。

## 4. ES159：迁移

`ESBytes.bytes_freach` 把字节层可达状态投影到 ESGen 可达状态，ES-V-F 的结论直接成立；`ESBytes.bytes_dl` 再补上前端解析结果与生成响应的关系。`ESBytes.bytes_e2e_full` 给出完整链：客户端提交、派发、后端提交（读到的请求与转发的请求相关）、生成、读取位置、交付，以及前端读出的响应与生成响应相关、读写双方上下文一致。

与 ImplRR 的条件对应：ImplRR 用整段交换的读方 `xr`，读方合同是 `ImplRR.ExchangeRefines`。`ImplRRCorr.rr_written` 证明在这个合同下，后端用 `rser` 写的中间响应加最终响应，被 `xr` 读回（到 `rsp_sim`）并停在结尾。ImplRR 仍是流水线深度 1、整段交付，与本模型的逐响应读取只在这一点上对应。

## 5. ES160：实例、可信基与依赖

`ESBytesWitness.bytes_full_run`：请求方向是 `CompTrace` 的长度前缀载体（所有请求的方法都是 GET），响应方向是真实的 HTTP/1.1 字节。两个客户端提交，两次派发到同一槽位，后端提交客户端 0 的请求，写 `100 Continue` 和带两字节内容的 `200 OK`；第一次刷出 30 字节（100 响应加 200 响应的前 5 字节），前端读出 100；剩下 5 字节读不出任何东西（`ESBytesWitness.w_partial`）；第二次刷出后读出 200。两次交付都给客户端 0，与生成的响应 `rsp_sim`，第一个是中间响应、第二个是最终响应，客户端 1 的请求仍在等待，线上和后端缓冲都为空。

可信基：

| 前提 | 性质 | 在实例中 |
| --- | --- | --- |
| 读方合同 `RdOnline` | 分帧完整性 | RFC 读方已证（`ESBytesRFC.rfc_online`） |
| `fin` 尊重 `eqv`、合格写入非空 | 技术条件 | 已证（`ESBytesRFC.rfc_fin`、`ESBytesRFC.rfc_ne`） |
| 写方合同 `wok` | 后端写的每个响应满足 `rser_ok` 且不是协议切换 | `BGen` 的守卫，模型前提 |
| 后端生成合同 | ES-V-F 的 `FGen` 守卫 | 模型前提 |
| 上下文一致 `Hcx` | 与转发请求相关的提交，方法相同 | 实例中所有方法都是 GET，平凡成立；一般情况下是请求方向的前提 |
| 请求读方合同 `faithful_tr`、`accept_stable` | 与 ES-V-F 相同 | 长度前缀载体已证 |

所有新结论在全局上下文中闭合（`scripts/check-es.sh`）。

三类正确性分开：内容正确性（解析结果与生成响应 `rsp_sim`，`bytes_dl`）、边界完整性（每次读取恰好消耗一个写入，`bread_exact`；每个字节位置唯一归属，`bytes_owned`）、客户端归属（`bytes_e2e`）。

## 6. 限制

- RFC 实例的写方只用 Content-Length 分帧，不写分块编码与以关闭定界的响应；通用层支持以关闭定界，但没有 RFC 实例（ES-V-H 证明了 RFC 读方一侧的 EOF 合同 `ESTermRFC.rfc_eof`，写方仍不写）。
- 101 与 CONNECT 的 2xx 由写方合同排除；读方遇到时停止读取是证明了的，隧道之后的字节语义没有建模。
- `Hcx` 是前提：一般的请求方向模型需要证明转发保持方法（ES-V-H 在完整 HTTP 实例中证明了它，并给出 IP 形式 `ESTermRFC.hcx_of_ieq`）。
- 读方合同只说读出时正确，不说一定读出；`ESBytesRFC.rfc_read_written` 证明 RFC 读方在完整写入上确实读出，但模型没有“每个响应最终被读出”的活性。
- 字节状态按（槽位，代次）保存，重新打开槽位时丢弃；没有 HTTP/2、重试、故障恢复。
- 只在模型中证明，没有在任何实现上运行。

## 7. 勘误（ES-V-H 中修正）

- ES154 与第 1 节审计表原先写“以关闭定界的响应只在后端关闭后读出”是 `RdOnline` 的内容，这不对：`RdOnline` 没有 EOF 条件。见 [`execution-semantics-v17.md`](execution-semantics-v17.md) 第 3、11 节。
- `ESBytes.stop_after` 的方向是“下一状态不停止，或读方对某个上下文返回停止”，不是“读方返回停止 ⇒ 下一状态停止”；后者是 `ESTerm.reader_stop_next`。
- INV49 用到的 `INVInterval.tiling_si` 的三种包含关系的区分见 [`inv-v5.md`](inv-v5.md) 第 2 节。

