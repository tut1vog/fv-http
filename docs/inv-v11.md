# INV-XI：帧层联合不变量（INV101–INV110）

INV-X（[`inv-v10.md`](inv-v10.md)）在流量控制模型上建立了 `FInv`。本轮在 ES-VI-D1 的帧模型（[`execution-semantics-v22.md`](execution-semantics-v22.md)，`theories/ESFrame.v`）上建立帧层不变量 `XInv`，证明它在初态成立、在三类事件下保持、在任意有限执行上成立，并接入 ES220，复用 ES210 的不变量。

新文件：`theories/INVFrame.v`；命名结论在 `theories/ESFrameMain.v`。INV01–INV100 的定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV101 定义 | `XInv` 有四项：<br>1. 流量控制部分满足 `FInv`；<br>2. 每个槽位一条帧层记录；<br>3. 流记录的键恰是流窗口表的键，顺序相同；<br>4. 每个槽位满足 `SlotX`。<br>`SlotX` 包括：在途 DATA 队列是帧队列的投影；帧队列从接收端的字段块状态出发通过连续性检查，结果是发送端的字段块状态；每个在途帧属于当前连接上的一个流；关闭的槽位是初始记录；当前连接上每个流满足 `StrOK` | `INVFrame.XInv`、`INVFrame.SlotX`、`INVFrame.StrOK`、`INVFrame.xinv_init` |
| INV102 帧与流的唯一归属 | 每个在途帧恰好属于一个流记录，键由连接、代次与帧的流号决定 | `ESFrameMain.own_unique` |
| INV103 未完成字段块的连接级独占 | 同一连接上至多一个流处于 `SPBlk`；发送端的字段块状态与在途帧一致；接收端收到的每一帧都通过连续性检查 | `ESFrameMain.block_exclusive`、`ESFrameMain.wire_contig`、`ESFrameMain.recv_contig` |
| INV104 字段块重组保持片段顺序 | 交给解码器的字节串是一个完成字段块的片段按发送顺序拼接；这个字段块是已收帧的后缀，已收帧是已发帧的前缀 | `ESFrameMain.block_order`、`ESFrameMain.CompBlk` |
| INV105 消息体保持字节顺序与归属 | 未畸形的流上，消息体等于已收 DATA 内容按顺序的拼接；已收帧是已发帧的前缀；每个已发帧的流号是该流的流号 | `ESFrameMain.body_order`、`INVFrame.StrOK` |
| INV106 流量控制长度与消息体长度 | 每个流：已收帧的 `fclen` 之和 = 消息体长度 + 填充之和；每个连接：在途 DATA 总量 = 帧队列的 `fclen` 之和，连接级记账用帧长度表达 | `ESFrame.len3`、`ESFrameMain.len_stream`、`ESFrameMain.len_inflight` |
| INV107 END_STREAM 之后没有消息数据 | 已发 END_STREAM 后，该流之后的帧只能是 CONTINUATION；DATA 与 HEADERS 不可发送 | `ESFrameMain.end_only_cont`、`ESFrameMain.no_send_after_end` |
| INV108 不完整消息不作为完整消息交付 | 交付时接收端已收到所有已发帧，两端都在 `SPEnd`，没有该流的在途帧或未完成字段块，消息体是全部 DATA 内容 | `ESFrameMain.deliver_complete` |
| INV109 任意有限执行 | `XInv` 在每类事件下保持，沿任意有限执行保持，在每个可达状态成立 | `INVFrame.xinv_step`、`INVFrame.xinv_run`、`INVFrame.xinv_reach` |
| INV110 接入 ES220 并复用 ES210 | ES220 的第一项是 `XInv`；流量控制部分是 ES-VI-C 的一条执行，ES210 的不变量与 ES200 的结论对它成立 | `ESFrameMain.es220`、`ESFrameMain.es220_es200` |

## 1. 不变量的形状

`XInv` 是直接的归纳不变量，按事件分三种情况证明保持：

| 事件 | 引理 |
| --- | --- |
| `XLift` | `INVFrame.xinv_lift` |
| `XSend` | `INVFrame.xinv_send` |
| `XRecv` | `INVFrame.xinv_recv` |

`FInv` 部分复用 INV-X 的 `finv_step` 与 `finv_run`。

`StrOK` 是每个流的局部条件：
- 已收帧是已发帧的前缀（`fifo`）；
- 已发帧都属于该流；
- 发送端状态是 `sfold` 作用于已发帧；
- 发送端处于 `SPBlk` 当且仅当连接的发送端字段块状态指向该流；
- 接收端的未完成字段块是已收帧的一个后缀，且是一个打开的字段块（`OpenBlk`）；
- 未畸形时，消息体是已收 DATA 内容的拼接。

证明中用到的关键事实：
- 帧层步骤与流量控制步骤对槽位、键与在途 DATA 的影响相同（`INVFrame.Same`、`ft_same`、`send_same`、`recv_same`）；
- 发送一帧时连续性检查的结果与 `sauto` 的结果一致（`cstep_expect`、`blk_step`）；
- 接收一帧时，帧是该流已发而未收的第一帧（`sauto_head`、`sfold_split`）；
- 连接重开或断开后，帧层记录回到初始值，新代次上没有流记录（`slotx_fresh`、`slotx_dead`）。

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `xinv_lift` | `INVFlow.finv_step`、`ESFrame.lift_ok` |
| `xinv_send`、`xinv_recv` | `INVFlow.finv_run`、`ESFrame.cont_xwire`、`ESFrame.rout`、`ESFrame.rnext` |
| `len_inflight` | `ESFlowMain.conn_accounting`、`SlotX` 的投影 |
| `es220_es200` | `ESFrame.xrun_flow`、`ESFlowMain.es210_es200` |

## 3. 限制

- 只有安全性；没有活性（例如“打开的字段块最终会完成”）。
- 只有服务端到客户端方向的帧。
- 解码器是抽象函数；动态表的内容不在不变量中。
- 只在抽象模型上，没有在任何实现上运行。
