# ES-VI-D3：请求方向帧语义与双向执行（ES231–ES240）

ES-VI-D2（[`execution-semantics-v23.md`](execution-semantics-v23.md)）证明了响应方向的帧重组与消息语义，但响应校验需要的请求方法 `meth` 由环境给出。本轮补上请求方向，并把两个方向放进同一条执行：
- 客户端发送请求帧（HEADERS、CONTINUATION、DATA、尾部字段），服务端按帧重组、解码、组装请求消息，用已有的 `H2Msg.accept` 判定请求是否合法（ES231–ES235）；
- 请求消息的分帧不变性与可实现性（ES236、ES237）；
- 请求方法不再是外部参数：它是同一条执行中、同一个流上经过验证的请求首部计算出的值，响应校验只使用这个值（ES238、ES239）；
- 总定理 ES240：任意有限执行上，每个经过验证的响应 `(x, r)` 都有唯一的提交 `g` 与方法 `m`，使 `RequestMethod(x, g, m)` 且 `RespValid(p, m, r)`。

两个方向的关系：
- 共享：流身份（连接槽位、代次、Stream ID 组成的键）、提交编号、核心流的生命周期（开流、进入响应阶段、重置、连接关闭与重开）；
- 各自独立：字段块状态（`CExpect` 的独占）、HPACK 解码器状态、连接窗口与流窗口、在途帧队列、消息阶段。

响应不必等请求完成。请求首部验证通过后（方法已知），服务端就可以进入响应阶段并发送、交付响应，同时请求体仍在传输（INV128）。

新文件：
- `theories/ESReq.v`：请求消息、`ReqValid`、`accept_head`、ES236、ES237；
- `theories/ESBi.v`：双向状态与步骤，ES231–ES235；
- `theories/INVBi.v`：双向联合不变量 `BInv` 与保持性，见 [`inv-v13.md`](inv-v13.md)；
- `theories/ESBiMain.v`：ES238–ES240，INV125–INV130；
- `theories/ESBiWitness.v`：实例。

ES01–ES230 与 INV01–INV120 的定义没有改动。响应方向直接复用 `ESFrame` 的 `xstep`，双向执行在其外加一层守卫与请求方向的状态。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES231 请求方向的帧 | 客户端在连接槽位 `k` 上发送一帧：槽位存活、连接没有错误、流记录存在、连接级字段块自动机 `cont_step` 与发送端帧自动机 `sauto` 接受、核心流已开且未重置、帧长度不超过连接窗口与流窗口；结果只改变该连接的请求方向状态与该流的记录。字段块未完成时，同一连接上除该流的 CONTINUATION 外不能发送任何帧 | `ESBi.qsend`、`ESBi.qsend_shape`、`ESBi.qsend_interleave` |
| ES232 HEADERS/CONTINUATION 重组 | 服务端按发送顺序接收：HEADERS 打开字段块，CONTINUATION 延长，END_HEADERS 完成；完成的字段块是 HEADERS 的片段，或已累积的片段加最后一个 CONTINUATION 的片段，属于同一个流。字段块交给请求方向自己的解码器；解码失败是连接错误 | `ESBi.qnext`、`ESBi.qnext_block`、`ESBi.qrecv_shape`、`ESBi.qnext_rnext` |
| ES233 DATA、填充与尾部字段 | DATA 的内容进入消息体，填充只计入流量控制长度；字段块之后的第二个字段块是尾部字段；消息阶段按 ES-VI-D2 的 `mev` 推进（请求没有信息性响应，`nf` 恒假） | `ESBi.qrout_data`、`ESBi.qrout`、`ESReq.mev_info`、`ESReq.mfold_info` |
| ES234 流量控制与发送端终态 | 请求方向有自己的连接窗口与流窗口：发送扣减发送端窗口，接收扣减服务端窗口，超出服务端窗口是连接错误；WINDOW_UPDATE 先在途再到达。发送端到达 `SPEnd`（或字段块带 END_STREAM 未完成）后不能再发 DATA 或 HEADERS；核心流已重置时不能发送任何帧 | `ESBi.qsend_after_end`、`ESBi.qsend_reset`、`ESBi.qupd`、`ESBi.qarr`、`INVBi.QConnOK`、`INVBi.QRec` |
| ES235 接入 `H2Msg.accept` | 请求在完成重组的那一步交付，恰当 `H2Msg.accept` 接受组装出的首部、消息体与尾部字段；交付的请求满足 `ReqValid`，消息体是该流所有 DATA 内容的拼接。首部单独由 `req_head` 判定（`accept` 的首部部分），`accept` 接受时 `req_head` 接受且方法、scheme、authority、path、字段相同 | `ESBi.qdel_iff`、`ESReq.req_head`、`ESReq.accept_head`、`ESReq.ReqValid`、`ESBiMain.bqdel_sound` |
| ES236 分帧不变性 | 请求帧序列的重新分帧（片段拆分、DATA 拆分、填充变化）不改变请求语义 `req_sem`（重组、解码器最终状态与 `H2Msg.accept` 的结果）、发送端判定与内容长度 | `ESReq.req_sem`、`ESReq.req_framing_invariance` |
| ES237 可实现性 | 在编码器满足 HPACK 合同时，每个 `ReqValid` 的请求都由其规范分帧实现，发送端自动机到达 `SPEnd`；任何重新分帧也实现同一个请求 | `ESReq.realize_req`、`ESReq.realize_req_refr` |
| ES238 提交、流身份与请求的映射 | `RequestMethod p s x g m`：核心中键为 `x` 的流来自提交 `g`，请求记录 `x` 的提交也是 `g`，首部已处理且 `req_head` 接受、方法为 `m`。对固定 `x`，`g` 与 `m` 都唯一；请求记录、响应记录与核心流共享同一个键与提交 | `ESBiMain.RequestMethod`、`ESBiMain.rm_iff`、`ESBiMain.rm_unique`、`ESBiMain.shared_identity` |
| ES239 方法提取进入响应校验 | 响应方向的 `MEnd`（进入响应阶段）与 `XSend`（发送响应帧）只在该流的方法已知时可执行；响应校验使用的方法就是 `qmeth_at` 的值，它是 `RequestMethod` 的方法。每个结构交付的响应都有已知方法，`bresp` 交付恰当它对这个方法合法 | `ESBi.bx_ok`、`ESBiMain.meth_rm`、`ESBiMain.bresp_sound`、`ESBiMain.delivered_has_method` |
| ES240 总定理 | 从初态出发的任意有限执行：`BInv`；响应方向是一条 `ESFrame` 执行；每个经过验证的响应交付对某个唯一的 `g`、`m` 满足 `RequestMethod` 与 `RespValid`，并与 ES230 中取 `meth := bmeth s` 的 `vdel` 一致；每个交付的请求满足 `ReqValid`，方法是其 `RequestMethod`；同一个流上交付的请求与响应方法一致，不论先后 | `ESBiMain.es240`、`ESBiMain.es240_es230` |

INV121–INV130 见 [`inv-v13.md`](inv-v13.md)。

## 1. 外部 `meth` 的消除

ES-VI-D2 的 `vdel p meth l` 以函数 `meth : key -> bytes` 为参数。本轮没有引入新的映射合同，`meth` 由执行状态计算：

```
qmeth y := match qph y with RHead => None | _ => hmeth p (mhead (qacc y)) end
```

其中 `hmeth p fs` 是 `req_head p fs`（`H2Msg.project` 加上 `H2Msg.accept` 对首部的检查）的方法。所以方法只来自：
- 同一条执行中，
- 该流上客户端发送、服务端按序接收并用请求方向的解码器解码的第一个字段块，
- 并且这个字段块已通过 `H2Msg` 的首部检查。

没有其他来源：状态中没有存放方法的字段，响应方向也不能修改请求记录。

用户要求的形式：

> VerifiedResponse(x, r) ⇒ ∃ g m. RequestMethod(x, g, m) ∧ RespValid(p, m, r)，m 唯一

对应 ES240 的第三项。`VerifiedResponse` 是标签 `bresp l = Some (x, m, r)`，它只在响应方向的结构交付 `xdel` 发生、并且 `RespValid p m r` 时产生，其中 `m = qmeth_at` 的值（`bresp_sound`）。唯一性来自 `rm_unique`：同一个状态里键 `x` 只有一个请求记录（`binv_nodup`），它的提交与已处理首部都是确定的。

与 ES230 的关系：`bmeth s x` 是状态 `s` 中 `x` 的方法（未知时为空）。`es240_es230` 证明双向执行的响应方向是 `ESFrame` 执行，满足 `MsgInv`，并且 `vdel p (bmeth s)` 交付的都满足 `RespValid`。所以 ES230 的 `meth` 被实例化为执行本身算出的方法，不再是假设。

方法在首部验证后不变（`rm_step`、`rm_run`），所以执行末状态的 `bmeth s` 与响应交付时刻的方法相同。

## 2. 请求方向的状态

每条连接（槽位）一个 `qconn`：

| 字段 | 含义 |
| --- | --- |
| `qwq` | 在途的请求帧 |
| `qso` / `qro` | 发送端与接收端的连接级字段块状态（`CExpect sid` 时只能发该流的 CONTINUATION） |
| `qdst` | 请求方向的 HPACK 解码器状态 |
| `qcw` / `qsw` | 客户端与服务端看到的连接窗口 |
| `qup`、`qsn`、`qrn`、`qgv`、`qap` | 在途 WINDOW_UPDATE、已发送与已接收的流量控制长度、已给出与已到达的窗口增量 |
| `qerr` | 连接错误（解码失败或越过服务端窗口） |

每个流一个 `qstr`：键 `qkey`、提交 `qsub`、发送端帧自动机状态 `qsp`、已发送与已接收的帧、消息阶段 `qph`、组装中的消息 `qacc`、已处理的事件 `qevs`、流窗口。

响应方向的状态仍是 `ESFrame` 的 `xstate`，有自己的解码器与窗口。两个方向的解码器、字段块状态、窗口没有共享字段，`bstep` 的每一步只改变一个方向的这些部分（`bq_no_resp`：请求方向的步骤不改变 `bx`）。

## 3. 共享的身份与生命周期

| 事件 | 响应方向 | 请求方向 |
| --- | --- | --- |
| `MStart g k` | 核心为提交 `g` 开流 | 新增请求记录：同一个键、同一个提交（`qnew`） |
| `MEnd k sid` | 进入响应阶段 | 需要该流方法已知（`bx_ok`） |
| `XSend` | 发送响应帧 | 需要该流方法已知（`bx_ok`） |
| 核心重置 | 流进入 `SRst` | 不能再发送请求帧（`qsend_reset`）；之后到达的帧仍更新解码器与窗口，消息标为 `RBad`，不交付、不改变方法（`late_isolation`） |
| 连接关闭（`TDrop`） | 槽位不再存活 | 请求方向的所有步骤不可执行（`dead_slot`） |
| 重开（`MOpen`） | 新代次 | 请求方向的连接状态重置为初值；旧记录保留但键的代次都小于新代次（`reopen_isolation`） |

## 4. 五个阶段

| 阶段 | 定义 |
| --- | --- |
| 首部已验证 | `HeadVerified`：方法已知 |
| 请求体在传输 | `BodyInTransit`：方法已知，消息阶段为 `RBody` |
| 请求完成 | `ReqComplete`：消息阶段为 `RDone`，`req_of` 接受 |
| 响应已开始 | `RespStarted`：响应方向已发送帧 |
| 响应完成 | `RespComplete`：响应方向消息阶段为 `RDone` |

已证的蕴含只有两条：响应已开始 ⇒ 首部已验证（`resp_needs_head`），请求完成 ⇒ 首部已验证（`complete_has_head`）。响应开始与完成都不要求请求完成：`bw_early` 中响应在请求体只到一半时完成并被交付，之后请求才完成并交付，两者的方法都是 POST。

## 5. 实例（`ESBiWitness`）

| 实例 | 内容 |
| --- | --- |
| `bw_early` | POST 请求：首部、第一个 DATA 到达后服务端进入响应阶段，发送并交付完整响应；此时请求阶段是 `RBody`，没有请求交付。继续发送带填充的 DATA 与尾部字段后请求完成并交付；请求与响应方向的解码器状态不同（2 与 1） |
| `bw_early_es240` | 同一条执行通过 ES240：`BInv` 成立，响应对 POST 合法，POST 是该流唯一的 `RequestMethod` |
| `bw_gate` | 首部未到时 `MEnd` 不可执行；首部帧发送但未到达时也不可执行；缺少 `:path` 的首部到达后阶段为 `RBody` 但方法未知，`MEnd` 仍不可执行；合法首部到达后可执行 |
| `bw_reopen` | 连接关闭、重开，同一个 Stream ID 用于新的提交：新流是 GET，旧流仍是 POST，两个请求各自交付，提交编号分别是 0 与 1 |

## 6. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **方法必须来自同一流已验证的首部**（`RequestMethod`、`bw_gate`）。实现若在首部字段块完成或通过检查之前就决定响应的处理方式（例如按第一个 HEADERS 片段推测方法），或者从别的流、别的代次取方法，就与模型不一致。HEAD 与 GET 的响应体规则不同，取错方法直接改变响应体长度的解释。
- **两个方向的 HPACK 与字段块状态独立**（`bw_early` 中解码器状态分别为 2 与 1）。实现若在两个方向之间共享动态表或 CONTINUATION 独占状态，会把一个方向的字段块错误地拼到另一个方向。
- **提前响应**（`bw_early`、`resp_needs_head`）。响应可以在请求体到达之前完成。中间层若假设“响应完成时请求已完成”，可能在请求体仍在传输时复用或释放流的上下文；在跨协议映射中，HTTP/1.1 侧若在请求体未发完时就把连接交给下一个请求，后续字节的归属会出现歧义。
- **重置之后的帧**（`late_isolation`）。重置后到达的请求帧仍需要解码以保持 HPACK 同步，但不能交付，也不能改变任何流的方法。实现若跳过对这些帧的解码，会让解码器失步；若交付它们，会产生不属于任何活动请求的消息。
- **重开之后的同一 Stream ID**（`bw_reopen`、`reopen_isolation`）。新连接上的流与旧连接上 Stream ID 相同的流，提交与方法都不同；以 Stream ID 而不是（连接，代次，Stream ID）作为键的实现可能混淆两者。

## 7. 外部合同与剩余假设

| 假设 | 内容 |
| --- | --- |
| 请求方法 | 已消除：由执行状态计算，没有映射合同 |
| 解码器 | 两个方向各有一个确定性抽象解码器；`EncOK` 只在 ES237 中使用 |
| 请求校验 | 复用 `H2Msg.accept`（包括它的字节类近似） |
| 重置后的帧 | 以核心流的 `SRst` 判定“迟到”，这是对 RFC 9113 第 5.1 节“关闭后短时间内仍可能收到帧”的近似 |
| SETTINGS | 请求方向的初始窗口是固定参数 `W`，没有 SETTINGS 改变窗口 |

## 8. 限制

- 只有有限前缀上的安全性质，没有“请求最终被交付”或“响应最终开始”这类活性；
- 请求方向没有 SETTINGS 帧、优先级、PUSH_PROMISE 与帧大小限制；
- 解码失败与越过窗口只置连接错误标志，之后该连接的请求方向停止，没有 GOAWAY 的错误码；
- 可实现性（ES237）在单流语义上一般成立，在完整双向模型上只有实例；
- 后端如何根据请求生成响应仍是环境给出的（响应内容不受请求内容约束，只有方法约束响应合法性）；
- 只在模型中证明，没有在任何实现上运行。

## 9. 后续

| 阶段 | 方向 |
| --- | --- |
| ES-VI-E | HTTP/2 → HTTP/1.1 跨协议映射：以 `RequestMethod` 与 `ReqValid` 作为输入，证明身份与语义保持 |
| ES-VI-F | 跨协议端到端联合证明与基于处理证据的重试 |
