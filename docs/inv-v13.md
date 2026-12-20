# INV-XIII：双向执行联合不变量（INV121–INV130）

INV-XII（[`inv-v12.md`](inv-v12.md)）在响应方向的消息语义上建立了 `MsgInv`。本轮在 ES-VI-D3（[`execution-semantics-v24.md`](execution-semantics-v24.md)）的双向执行上建立 `BInv`，证明它在初态成立、在每类事件下保持、在任意有限执行上成立，并接入 ES240，同时保持 ES230 的结论。

新文件：`theories/INVBi.v`；其余命名结论在 `theories/ESBi.v`、`theories/ESBiMain.v`、`theories/ESBiWitness.v`。INV01–INV120 的定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV121 双向联合不变量 | `BInv` 有七项：<br>1. 响应方向的 `XInv`；<br>2. 请求记录与响应记录的键列表相同；<br>3. 每个请求记录的键与提交来自核心中的一个流；<br>4. 响应方向已发送帧的流方法已知；<br>5. 每个请求记录满足 `QRec`（窗口记账、消息组装、消息体、无信息性响应）；<br>6. 没有错误的连接满足 `QConnOK`（连接窗口与在途记账）；<br>7. 存活槽位上的连接满足 `QSlot`（字段块状态、在途帧与更新的归属、每个流的 `QStrOK`）。<br>初态成立，每步保持 | `INVBi.BInv`、`INVBi.binv_init`、`INVBi.binv_step`、`INVBi.binv_run`、`INVBi.binv_reach` |
| INV122 字段块归属唯一 | 请求方向的连接级字段块状态是在途帧序列的扫描结果；流的发送端处于字段块中，当且仅当连接的字段块状态属于这个流，所以每条连接至多一个流有未完成的请求字段块。字段块未完成时其他帧不能发送 | `INVBi.QStrOK`、`INVBi.QSlot`、`ESBi.qsend_interleave`、`ESBi.qnext_block` |
| INV123 正文字节顺序 | 未畸形的请求：组装状态是已处理事件的 `mfold`，消息体是已接收 DATA 内容按到达顺序的拼接；已发送帧 = 已接收帧 + 在途中属于该流的帧，顺序保持 | `INVBi.QRec`、`INVBi.QStrOK`、`ESBiMain.bqdel_sound` |
| INV124 正文长度与资源记账一致 | 流窗口：客户端窗口 + 已发送帧的流量控制长度 = 初值 + 已到达的增量；服务端同理。连接窗口与在途长度、在途更新同样记账。流量控制长度 = 内容长度 + 填充 | `INVBi.QRec`、`INVBi.QConnOK`、`ESBi.qrout_data`、`ESReq.req_framing_invariance` |
| INV125 方法稳定 | 方法一旦已知，之后的每一步与任意有限执行都保持同一个提交与方法 | `ESBiMain.rm_step`、`ESBiMain.rm_run`、`INVBi.qmsg_meth` |
| INV126 共享流与提交身份 | 请求记录、响应记录、核心流共享同一个键；请求记录的提交就是核心流的提交，核心中同键的流提交唯一 | `ESBiMain.shared_identity`、`INVBi.BInv` |
| INV127 流之间的方法隔离 | 一步改变某个流的方法，只能是该流从未知变为已知，并且这一步恰是接收该流首部字段块的那一步 | `ESBiMain.meth_isolation`、`ESBi.qhd_meth` |
| INV128 提前响应 | 响应已开始只要求首部已验证；同一个流交付的请求与响应方法一致，不论先后。实例中响应在请求体传输期间完成并交付 | `ESBiMain.resp_needs_head`、`ESBiMain.complete_has_head`、`ESBiMain.es240`、`ESBiWitness.bw_early` |
| INV129 重置、关闭与重开的隔离 | 核心已重置的流不能发送请求帧，之后到达的帧不交付、不改变任何方法；关闭的槽位上请求方向的步骤都不可执行；重开后请求方向的连接状态重置，旧记录的代次小于新代次 | `ESBi.qsend_reset`、`ESBiMain.late_isolation`、`ESBiMain.dead_slot`、`ESBiMain.reopen_isolation`、`ESBiWitness.bw_reopen` |
| INV130 接入 ES240 / 复用 ES230 | ES240 的第一项是 `BInv`，其中包含 `XInv`；双向执行的响应方向是一条 `ESFrame` 执行，ES230 取 `meth := bmeth s` 时的全部结论成立 | `ESBiMain.es240`、`ESBiMain.brun_proj`、`ESBiMain.es240_es230` |

## 1. 保持性的证明结构

`binv_step` 按事件分五类：

| 事件 | 变化 | 理由 |
| --- | --- | --- |
| 响应方向 `BX e` | `xstep` 改变 `bx`；`MStart` 新增请求记录，`MOpen` / `TDrop` 重置请求方向的连接状态 | `XInv` 由 `INVFrame.xinv_step`；新记录满足 `QRec` 与 `QStrOK`（`qrec_new`、`qnew_fresh`）；守卫 `bx_ok` 给出第 4 项 |
| 发送请求帧 `BQSend` | 一个连接、一个流记录 | `qconn_snd`、`qrec_snd`、`qslot_send` |
| 接收请求帧 `BQRecv` | 一个连接、一个流记录；或连接错误 | `qconn_rcv`、`qrec_rcv`、`qslot_recv`；连接错误时第 6、7 项不再要求 |
| 发送窗口更新 `BQUpd` | 一个连接、一个流记录 | `qconn_upd`、`qrec_upd`、`qslot_upd_conn`、`qslot_upd_str` |
| 窗口更新到达 `BQArr` | 一个连接、一个流记录 | `qconn_arr`、`qrec_arr`、`qslot_arr_conn`、`qslot_arr_str` |

请求方向的步骤不改变 `bx`（`ESBiMain.bq_no_resp`），所以第 1、2、3 项与第 4 项中响应方向的部分直接保持；第 4 项中方法部分由 `qmeth_snd`、`qmeth_upd`、`qmeth_arr` 与 `qmsg_meth` 保持（方法已知后不变）。

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `binv_step` | `INVFrame.xinv_step`、`INVBi.binv_bx`、`INVBi.binv_qset` |
| `shared_identity` | `bi_keys`、`bi_sub`、`INVFrame.xinv_nodup`、`key_unique` |
| `rm_run` | `bstep_core`、`bstep_rec` |
| `bresp_sound` | `bx_ok`、`ESMsgMain.es228_step`（经 `delivered_has_method`） |
| `es240` | `binv_reach`、`brun_label`、`brun_proj`、`bresp_sound`、`bqdel_sound`、`rm_run`、`rm_unique` |
| `es240_es230` | `brun_proj`、`ESMsgMain.es230` |

## 3. 限制

- 只有安全性，没有活性；
- 连接错误之后不再要求该连接的记账性质（连接视为失效）；
- 迟到帧以核心流的 `SRst` 判定，是近似；
- 只在抽象模型上，没有在任何实现上运行。
