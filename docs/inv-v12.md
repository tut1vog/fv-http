# INV-XII：消息语义联合不变量（INV111–INV120）

INV-XI（[`inv-v11.md`](inv-v11.md)）在帧模型上建立了 `XInv`。本轮在 ES-VI-D2（[`execution-semantics-v23.md`](execution-semantics-v23.md)）的消息语义上建立 `MsgInv`，证明它在初态成立、在每类事件下保持、在任意有限执行上成立，并接入 ES230，保持 ES220 的全部结论。

新文件：`theories/INVMsg.v`；其余命名结论在 `theories/ESMsg.v`、`theories/ESMsgFrame.v`、`theories/ESMsgMain.v`。INV01–INV110 的定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV111 定义 | `MsgInv` 是 `XInv` 加上每个流的消息阶段条件 `Phase`：<br>1. `RHead`：只有被分类为信息性的字段块，没有最终响应头、消息体与尾部字段；<br>2. `RBody`：最终响应头不被分类为信息性，没有尾部字段；<br>3. `RDone`：同上，尾部字段不含伪首部；<br>4. `RBad`：无条件 | `INVMsg.MsgInv`、`INVMsg.Phase`、`INVMsg.msginv_init` |
| INV112 字段块完成后字段顺序保持 | 字段块的片段按发送顺序拼接后交给解码器；解码出的字段列表原样放进消息；合法消息的响应投影保持 `:status` 之后的字段顺序 | `ESFrameMain.block_order`、`ESMsgFrame.on_block_mblock`、`ESMsg.valid_project` |
| INV113 伪首部唯一性与位置 | 合法消息的头部恰有一个伪首部 `:status`，在第一位；尾部字段没有伪首部 | `ESMsg.valid_pseudo`、`ESMsg.status_sec_iff` |
| INV114 临时响应与最终响应的阶段一致性 | 每个可达状态中每个流满足 `Phase` | `INVMsg.phase_consistency`、`INVMsg.phase_step` |
| INV115 正文累积长度与内容投影一致 | 未畸形的流：消息体长度 = 已收 DATA 内容长度之和；交付的响应体是所有 DATA 内容的拼接 | `ESMsgMain.body_len`、`ESMsgMain.es228_step` |
| INV116 特殊响应的正文约束 | 合法消息中，1xx、204、304 或 HEAD 的响应没有内容 | `ESMsg.valid_no_content`、`ESMsgWitness.mw_messages` |
| INV117 尾部字段不改变已确定的消息身份 | 最终响应头到达之后，接收任何帧都不改变流的键、信息性响应与最终响应头，消息体只增长 | `INVMsg.rout_keeps_head`、`INVMsg.xrecv_keeps_head` |
| INV118 不同合法分帧保持消息内容 | 重新分帧（片段拆分、DATA 拆分、填充变化）不改变重组结果、解码器最终状态、发送端判定与内容长度 | `ESMsgFrame.framing_invariance`、`ESMsgFrame.Refr`、`ESMsgWitness.mw_refr` |
| INV119 语义检查失败不产生合法交付 | 发现畸形的一步不交付；结构完整但不满足 `RespValid` 的消息不被 `vdel` 交付 | `INVMsg.malformed_no_delivery`、`ESMsgMain.invalid_not_delivered`、`ESMsgWitness.mw_complete_invalid` |
| INV120 接入 ES230 | ES230 的第一项是 `MsgInv`，其中包含 `XInv`；ES220 的结论原样保留 | `ESMsgMain.es230`、`ESMsgMain.es230_es220`、`INVMsg.msginv_run` |

## 1. 不变量的形状

`MsgInv = XInv ∧ PhaseAll`。`XInv` 部分直接复用 INV-XI 的 `xinv_step`。`PhaseAll` 只依赖每个流的消息阶段与已组装的消息，保持性按流记录的变化方式证明：

| 变化 | 来源 | 理由 |
| --- | --- | --- |
| 新增流记录 | 开流（`xnew`） | 初始记录满足 `RHead` 的条件 |
| 发送帧 | `xsend` 只改变发送端字段 | 消息阶段与消息不变 |
| 接收帧 | `xrecv` 用 `rout` 的结果替换 | `rout_mstep`：不变、标为畸形，或 `mblock` / `mdata` 的一步；两者都保持 `Phase`（`phase_mblock`、`phase_mdata`） |
| 连接错误 | 解码失败 | 流记录不变 |

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `msginv_step` | `INVFrame.xinv_step`、`phase_step` |
| `xrecv_keeps_head` | `INVFrame.xinv_nodup`、`INVFrame.in_xset`、`rout_keeps_head` |
| `es228_step` | `ESFrameMain.deliver_complete`、`ESMsg.valid_project`、`ESMsg.resp_check_iff` |
| `es230` | `ESFrameMain.es220`、`msginv_reach`、`xrun_label` |

## 3. 限制

- 只有安全性；没有“完整消息最终被交付”这类活性；
- 消息合法性的请求方法来自环境；
- 分帧不变性是单流陈述（见 v23 第 5 节的前提）；
- 只在抽象模型上，没有在任何实现上运行。
