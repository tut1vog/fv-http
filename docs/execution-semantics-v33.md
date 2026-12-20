# ES-VI-F1：字段块编解码同步与交付语义保持（ES321–ES330）

ES-VI-E3-B（[`execution-semantics-v32.md`](execution-semantics-v32.md)）证明了代理发出的帧携带转换后的响应，客户端的验证交付回答一个转发并发送的最终响应；但交付消息的字段块是客户端解码器的输出，与代理编码器的输入之间没有联系，只有正文、路由、来源、方法与合法性有保证。这是 ES-VI-F 的第一个桥接义务（F1）。本轮把它消除：在联合执行中证明代理的字段块编码器与客户端的解码器始终同步，并由此证明客户端实际重组并验证交付的消息 `M` 恰是转发到这个流的全部 HTTP/1.1 响应的转换。

本轮的原则：
1. **不假设两端状态相等。** 编码器状态（类型 `Ex`）与解码器状态（类型 `D`）由一个关系 `Sy` 联系；不变量说的是“从解码器当前状态重放连接上仍在传输中的帧，结束状态与编码器状态相关”：`Replay(D_recv, Q_pending) ~ E_send`。两端状态在有帧在途时一般不同（ES329 给出实例）。
2. **连接重开必须检查。** ES-VI-E3-B 中 `YSJ` 保留 `yen`，编码器状态按槽位索引，连接重开后旧状态会被新一代沿用。本轮把编码器状态改为按（槽位，代）索引（`yen : nat -> nat -> Ex`），新一代从初始状态开始；不需要额外的重置事件。
3. **抽象编解码契约，至少一个真正有状态的实例。** `Sy`、`sy_init`、`sy_step` 是契约；`ESXSyncWitness` 给出一个一项动态表的编解码（引用上一个字段块），同样的字节在不同状态下解成不同字段块。
4. **交付的是实际重组的消息。** ES330 的 `M` 是 ES240 的 `bresp` 交出的消息，即客户端解码、折叠、验证之后交付的消息。

模型改动：`ESXResp` 增加编码器状态类型 `Ex`（此前与解码器状态类型相同），`yen` 改为按（槽位，代）索引，`YSSend` 用 `updf` 只更新目标流所在（槽位，代）的编码器状态。`ESXRespWitness` 相应调整，结论不变。ES01–ES320 的其余定义、INV01–INV210、IP v1.0 没有改动。

新文件：
- `theories/ESXSync.v`：重放、同步不变式、保持定理、交付语义保持（ES321–ES328、ES330，INV211–INV220）；
- `theories/ESXSyncWitness.v`：有状态编解码、ES240 帧层的多流与重开实例、联合模型实例（ES329）。

不变量见 [`inv-v22.md`](inv-v22.md)。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES321 同一连接代内的编解码同步关系 | 契约：`Sy en0 d0`；`Sy e d` 时解码器把 `enc e fs` 的输出解回 `fs`，结束状态与编码器的下一状态相关。重放 `rpc`：从解码器状态依次处理队列中的帧，HEADERS（完整字段块）解码，DATA 不改变状态 | `ESXSync.rpc`、`ESXSync.canon_rpc`（契约见 `ESXSync` 的 `Sy`、`sy_init`、`sy_step`） |
| ES322 编码器状态、在途字段块与解码器状态的关系 | 每个活的连接（槽位 k，代 g）：`rpc (rdec xc) (wq xc)` 成功，结束状态与 `en k g` 满足 `Sy` | `ESXSync.CSync`（`cs_conn`） |
| ES323 初始同步 | 初始状态：没有在途帧，解码器为 `d0`，编码器为 `en0` | `ESXSync.csync_init` |
| ES324 发送保持同步 | 代理按规范分帧发出一个转发响应的帧：编码器状态前进，帧追加到队列，重放多出的事件恰是这个响应的计划事件 | `ESXSync.canon_rpc`、`ESXSync.pframes_rpc`、`ESXSync.csync_sends` |
| ES325 接收与解码保持同步 | 客户端收一帧：解码器沿重放前进，帧所属的流折叠重放给出的事件；解码器拒绝时连接重置为初始解码器且没有在途帧 | `ESXSync.xrecv_eff`、`ESXSync.csync_recv` |
| ES326 多流交错共享解码器状态 | 一个连接上的所有流共享一个解码器；每个流的“已折叠事件 + 在途事件”只看自己流号的事件，其他流的帧只改变共享的解码器状态 | `ESXSync.CSync`（`cs_conn`）、`ESXSync.sid_other`、`ESXSync.csync_recv` |
| ES327 重置、关闭、重开下的隔离 | 提升的事件（打开、关闭、丢弃、开始、重置、GOAWAY）保持不变量；新一代从初始解码器开始，编码器状态（按槽位与代索引）也是初始状态，没有流、没有计划 | `ESXSync.csync_lift`、`ESXSync.csync_step2`、`ESXSync.CSync`（`cs_fresh`） |
| ES328 交付的字段块等于转换结果 | 流的计划是转发到它的响应的事件，依次拼接；若客户端对计划的折叠完整结束，则计划是若干信息响应接一个最终响应，消息就是它们的 `cv_seq` | `ESXSync.planx`、`ESXSync.mfold_cev`、`ESXSync.fold_items` |
| ES329 实例 | 一项动态表的编解码满足契约，同样的字节在不同状态下解成不同字段块。帧层：流 3 的 200 以字面量发出，流 1 相同的字段块以引用发出，与 DATA 交错；在途时编码器持有字段块而解码器为空，重放结束于编码器状态；两个响应都被交付。连接丢弃并重开：从新一代初始编码器状态分帧的响应在 (0, 2, 1) 上交付；从旧一代状态分帧的响应是新解码器无法解析的引用，被拒绝，连接重置。联合模型：`ESXRespWitness` 的执行换成这个编解码，INV220 成立，流 3 的交付满足 ES330 | `ESXSyncWitness.hsy_init`、`ESXSyncWitness.hsy_step`、`ESXSyncWitness.hdec_stateful`、`ESXSyncWitness.hw_frames`、`ESXSyncWitness.hyr_run`、`ESXSyncWitness.hyr_sync` |
| ES330 完整缓冲路径的响应语义保持 | 客户端在流 x 上验证交付的消息 M（它实际重组的消息）：存在唯一的最终转发项 d 及原始请求 q，d 由 x 的请求拥有（`Owner`，ES310 的身份链），方法是 q 的方法，`cv_seq (method q) ins (rof d) = Some M`，`RespPreserved (method q) ins (rof d) M`，其中 ins 是转发到 x 的信息响应，按顺序 | `ESXSync.Deliv330`、`ESXSync.insx`、`ESXSync.es330` |

## 1. 同步关系

对每个活的连接（槽位 k，代 g = `sgen sl`）：

- **连接**：`rpc dec (rdec xc) (wq xc) = Some (dend, EV)` 且 `Sy (en k g) dend`。`EV` 是在途帧的事件，每个带流号。
- **流**：对这个连接上不是 `RBad` 的流 y，存在已折叠事件 `Eg`，`mfold info s0 Eg = (rp y, racc y)`，并且 `Eg ++ (EV 中 y 的事件) = plan y`。
- **新一代**：没有流的（槽位，代）的编码器状态是 `en0`。
- **计划**：有计划的流已经存在。

计划 `planx J rt x` 只由联合状态计算：转发项 `yrt` 中目标为 x 的已发送项，按位置找到交出的响应 `vdl` 与原始请求 `xmap`，每项给出 `pev`（最终响应：转换消息的规范事件 `cev`；信息响应：一个字段块）。没有幽灵状态。

## 2. 证明结构

- `ysync_reach`（INV219）：对 `YR` 归纳。`YJ` 一步：不是发送的 ES240 步骤由 `csync_step2`（接收 `csync_recv`、提升 `csync_lift`、请求方向的步骤不碰响应连接）保持，计划不变（`itx_from_ext`）；`YSDrop`、`YSNone`：计划不变（`planx_none`）；`YSSend`：`csync_sends`，计划多出这个响应的事件（`planx_some`）。
- `es330`：由 `deliv_source` 得到唯一最终项 n、d、q；由 `bresp_sound`、`xstep_del`、`xrecv_key` 得到交付的连接与帧；`cs_conn` 给出交付前的重放；`xrecv_eff` 与 `es228_step` 说交付后流的状态为 `(RDone, M)` 且队列中不再有这个流的帧（`rpc_nosid`）；于是 `mfold s0 (planx x) = (RDone, M)`；`fold_items` 给出信息项与唯一最终项及 `M` 的形状；最终项就是 n（`DelivOK` 的唯一性）；`cv_preserved` 给出保持关系。

## 3. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **字段块压缩状态按连接共享，按代隔离**（`cs_fresh`、`hw_frames`）。连接重开后若编码器沿用旧状态（按槽位或按对端索引而不是按连接实例），引用型字段块（如 HPACK 动态表索引）在新连接上无法解析或解成别的字段。检查连接重建、连接池复用时动态表的归属。
- **解码器拒绝必须重置整条连接**（`csync_recv`）。一个流的字段块解码失败之后，若实现只重置这个流而继续使用已经不同步的解码器，后续其他流的字段块会被解成别的字段：跨流的头部错乱。
- **在途帧期间两端状态本来就不同**（`hw_frames` 中编码器持有字段块、解码器为空）。比较两端动态表的检查只能在队列为空时做；实现若在有帧在途时根据对端状态“修正”本端，会破坏同步。
- **丢弃一个响应不能跳过它的字段块**（`csync_sends`、`YSDrop`）。模型中丢弃发生在编码之前；若实现先编码（更新了动态表）再因流已重置而不发送，编码器状态前进而解码器不知道，后续引用错位。

## 4. 证明状态与剩余义务

| 义务 | 状态 | 说明 |
| --- | --- | --- |
| F1 编解码同步 | 已证（本轮） | `ysync_reach`、`es330` |
| 交付的字段块等于转换结果 | 已证（本轮） | `es330`：整个消息（信息字段块、字段、正文、trailers） |
| F2 流式路径连到 HTTP/2 帧 | 桥接义务（ES-VI-F2） | `ESRespSrc.st_source` 仍未连到帧 |
| 用 CONTINUATION 分片的字段块 | 不在重放范围内 | 代理按规范分帧（每块一个 HEADERS）；`rpc` 对其他形状返回 `None` |
| 完整 HPACK | 开放问题 | 契约是抽象的；实例是一项动态表 |
| 转发 ⇒ 最终交付、公平性 | 开放问题 | 只有安全性 |

## 5. 限制

- 接收端的信息响应判定假设为 `info_st`（`Hinfo`）；
- 重放只接受规范分帧，与 `canon` 的输出一致；
- 跨协议部分仍建立在 ES250 的完整缓冲联合模型上；流式路径的联合留给 ES-VI-F2；
- 只有安全性。
