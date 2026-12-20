# ES-VI-D2：响应消息语义与重组正确性（ES221–ES230）

ES-VI-D1（[`execution-semantics-v22.md`](execution-semantics-v22.md)）把帧组装成消息 `xmsg`，但没有回答组装出的东西是不是一个合法的 HTTP 响应。本轮回答这个问题，并做三件事：
- 修正 `H2State` 中 CONTINUATION 的中间状态，这是上一轮发现的模型差异（ES221）；
- 给出不依赖帧语义的响应消息合法性判据，并证明它与已有的响应层判定 `H2Resp.accept_resp` 等价（ES222–ES226）；
- 证明帧重组与消息语义的对应：投影（ES227）、可靠性（ES228）、分帧不变性（INV118）、可实现性（ES229），汇总为 ES230。

方向仍是服务端到客户端（响应）。请求方法作为环境给出的上下文 `meth` 进入判定；请求方向的帧语义是 ES-VI-D3。HPACK 仍是抽象解码器合同。

新文件：
- `theories/ESMsg.v`：ES222–ES226，ES227 的投影；
- `theories/ESMsgFrame.v`：单流帧语义、INV118、ES229；
- `theories/INVMsg.v`：INV111、INV114、INV117、INV119，见 [`inv-v12.md`](inv-v12.md)；
- `theories/ESMsgMain.v`：ES228、ES230、INV115、INV120；
- `theories/ESMsgWitness.v`：实例。

修改：`theories/H2State.v`（ES221）、`theories/ESFrame.v`（`h2state_cont_gap` 改为陈述旧表，新增 `sauto_h2state_all`）。ES01–ES220 与 INV01–INV110 的其他定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES221 CONTINUATION 中间状态 | `H2State.send_step` 对 CONTINUATION 与 `recv_step` 一致：不改变流状态，只在 idle 流上禁止；其他帧与旧表 `send_step_core` 完全相同。修正前旧表在 HEADERS 带 END_STREAM、不带 END_HEADERS 之后禁止 CONTINUATION，修正后允许。`sauto` 的每一步（HEADERS、CONTINUATION、DATA）都是修正后 `send_step` 的一步 | `H2State.send_step_noncont`、`H2State.send_step_cont`、`H2State.send_core_cont_gap`、`ESFrame.sauto_h2state_all`、`ESFrame.h2state_cont_gap` |
| ES222 响应消息与独立判据 | `RespValid p m x`：信息性响应、最终响应头、消息体、尾部字段各自的条件，只用列表形状、`Forall` 与算术陈述，不涉及帧自动机与接收函数；可执行判定 `resp_check` 由 `H2Resp.accept_resp` 与 `H2Resp.split_status` 构成，两者等价 | `ESMsg.RespValid`、`ESMsg.resp_check`、`ESMsg.resp_check_iff` |
| ES223 `:status` | 恰好一个，在第一位，之后只有普通字段；值是三位数字。最终响应不是 1xx；信息性响应是 1xx 且不是 101 | `ESMsg.StatusSec`、`ESMsg.status_sec_iff`、`ESMsg.StatusVal`、`ESMsg.status_code_iff`、`ESMsg.InterimOK` |
| ES224 普通字段与尾部字段 | 复用 `H2Msg` 的通用字段检查（名字、值、连接专用字段、TE）；尾部字段不含伪首部 | `ESMsg.FieldOK`、`ESMsg.field_checks_iff`、`ESMsg.no_pseudo_iff` |
| ES225 Content-Length | 没有，或恰好一个、值为十进制数且等于消息体长度 | `ESMsg.CLOK`、`ESMsg.DecVal`、`ESMsg.decimal_iff`、`ESMsg.cl_consistent_iff` |
| ES226 请求方法上下文 | 1xx、204、304 与 HEAD 的响应没有内容；所有无内容的响应（含对 CONNECT 的 2xx）不检查 Content-Length | `ESMsg.NoContent`、`ESMsg.no_content_iff`、`ESMsg.content_ok_iff`、`ESMsg.cl_resp_iff` |
| ES227 帧重组到响应消息的投影 | 单流帧语义分三步：分帧 `lscan`、解码 `ldec`、消息组装 `mfold`；`ESFrame` 接收端的消息更新是 `mblock` / `mdata` 的一步。合法消息投影为响应 `rmsg`，字段保持解码顺序 | `ESMsgFrame.reasm`、`ESMsgFrame.on_block_mblock`、`ESMsgFrame.on_data_mdata`、`ESMsgFrame.rnext_lscan`、`ESMsg.to_rmsg`、`ESMsg.valid_project` |
| ES228 可靠性 | 经过验证的交付 `vdel` 恰是结构交付中满足 `RespValid` 的那些；它们同时是完整消息、两端流已终止、没有在途帧与未完成字段块，投影的响应体是该流 DATA 内容的拼接 | `ESMsgMain.vdel_iff`、`ESMsgMain.es228_step`、`ESMsgMain.levels` |
| ES229 可实现性 | 在编码器满足 HPACK 合同（解码器是它的逆）时，每个合法响应都是其规范分帧的重组结果，发送端自动机接受该分帧并到达 `SPEnd`；它的任何重新分帧也是 | `ESMsgFrame.EncOK`、`ESMsgFrame.canon`、`ESMsgFrame.realize`、`ESMsgFrame.realize_refr` |
| ES230 总定理 | 从初态出发的任意有限执行：`MsgInv`；ES220 的全部结论；迹中每个经过验证的交付都满足 ES228 | `ESMsgMain.es230`、`ESMsgMain.es230_es220` |

INV111–INV120 见 [`inv-v12.md`](inv-v12.md)。

## 1. ES221：模型修正

上一轮的 `h2state_cont_gap` 指出：HEADERS 带 END_STREAM、不带 END_HEADERS 时，旧的 `H2State.send_step` 在该帧上就进入半关闭或关闭，然后把补全字段块所需的 CONTINUATION 当作关闭流上的帧拒绝。RFC 9113 第 5.1 节说 CONTINUATION 不引起状态转移，第 8.1 节要求补全字段块。

修正方式：
- 旧表保留为 `send_step_core`；
- `send_step` 对 CONTINUATION 先判断：idle 流上禁止，其他状态不变；其他帧交给旧表（`send_step_noncont`）。这与接收方向的 `recv_step`（`H2State.continuation_no_transition`）对称。

依赖旧状态机的证明：
- `H2State` 自身的 `closed_is_terminal_send`、`priority_always_allowed` 与示例照常成立；
- `ESMuxRFC`、`EarlyResponse` 只在 HEADERS、DATA、RST_STREAM 上调用 `send_step`，由 `send_step_noncont` 不受影响；
- 全量构建通过，没有其他证明需要修改。

修正后的对应是完整的（`sauto_h2state_all`）：发送端帧自动机的每一步，包括 CONTINUATION，都是 `send_step` 的一步。`ESFrame.h2state_cont_gap` 现在同时陈述旧表的拒绝与新表的接受。

## 2. 消息合法性（ES222–ES226）

`RespValid p m x` 有三项：

| 项 | 条件 |
| --- | --- |
| 信息性响应 | 每个都是 `:status` 段，状态码为 1xx 且不是 101，普通字段满足 `FieldOK` |
| 最终响应 | `:status` 段，状态码不是 1xx；普通字段满足 `FieldOK`；不是无内容响应时 `CLOK`；1xx、204、304 或 HEAD 时消息体为空 |
| 尾部字段 | 不含伪首部，满足 `FieldOK` |

这个定义不引用 `sauto`、`rout`、`on_block`，也不引用 `H2Resp` 的判定函数，所以 ES228 不是循环论证。与已有判定的关系由 `resp_check_iff` 证明：`resp_check` 用 `H2Resp.accept_resp`（`:status`、字段、Content-Length、方法上下文）与 `H2Resp.split_status`（信息性响应）实现。

## 3. 单流帧语义与对应（ES227）

| 步骤 | 函数 | 说明 |
| --- | --- | --- |
| 分帧 | `lscan` | HEADERS 打开字段块，CONTINUATION 延长，END_HEADERS 完成；去掉填充；结果是完整字段块（原始字节、END_STREAM）与 DATA 内容的序列 |
| 解码 | `ldec` | 抽象解码器按顺序作用于字段块，状态在块之间传递 |
| 组装 | `mfold` | 每个事件一步：字段块是 `mblock`，DATA 是 `mdata` |

与 `ESFrame` 的对应：
- `on_block_mblock`、`on_data_mdata`：接收端的消息更新就是 `mblock`、`mdata`；
- `rnext_lscan`：通过连续性检查的帧上，接收端的字段块状态更新是 `lscan` 的一步；
- `INVMsg.rout_mstep`：接收函数 `rout` 对消息的每次修改，要么不改，要么标为畸形，要么是 `mblock` / `mdata` 的一步。

## 4. 四个层次

| 层次 | 含义 | 模型 |
| --- | --- | --- |
| Frame complete | 帧序列结构完整 | `ssp = SPEnd`，`got = sent` |
| Message complete | 消息重组结束 | `rp = RDone` |
| Message valid | 消息满足协议语义 | `RespValid` |
| Delivered | 交给应用层 | `vdel` |

关系：
- Delivered ⇒ 结构交付 `xdel` ∧ Message valid（`vdel_iff`）；
- 结构交付 ⇒ Message complete ∧ Frame complete（`levels`，来自 `ESFrameMain.deliver_complete`）；
- Message complete ⇏ Message valid：`mw_complete_invalid` 中两个消息结构完整、被 `xdel` 交付，但一个没有 `:status`，一个 Content-Length 与消息体不符，`vdel` 都不交付；
- Frame complete ⇏ Message complete：`ESFrameWitness.fx_malformed`。

旧模型的交付 `xdel` 与经过验证的交付 `vdel` 的关系：`vdel` 是 `xdel` 按 `RespValid` 过滤的结果，`invalid_not_delivered` 说明过滤掉的恰是不合法的消息。应用层应只看到 `vdel`；RFC 9113 第 8.1.1 节要求客户端不接受畸形响应。

## 5. 分帧不变性（INV118）

重新分帧关系 `Refr` 由以下单步在任意上下文中生成，并对称、自反、传递闭合：
- 把 HEADERS 的片段拆成 HEADERS + CONTINUATION（`RfHead`）；
- 把 CONTINUATION 的片段拆成两个 CONTINUATION（`RfCont`）；
- 把 DATA 拆成两个 DATA，第一个不带 END_STREAM（`RfData`）；
- 改变 HEADERS 或 DATA 的填充（`RfPadH`、`RfPadD`）。

`framing_invariance`：`Refr F G` 时，
- 重组结果相同，包括解码器的最终状态（`reasm` 相同）；
- 发送端自动机的结果相同（`sfold` 相同）；
- 内容长度之和相同；
- 两者的流量控制长度各自等于内容长度加填充。

所以允许不同的只有填充（因而流量控制消耗）与帧数。`ESMsgWitness.mw_refr` 在完整的 `ESFrame` 模型中实例化：一个响应用两种分帧发送（一个 HEADERS + 一个 DATA；带填充的 HEADERS + CONTINUATION + 带填充的 DATA + DATA），两次执行交付同一个消息，都通过语义检查，解码器状态相同，连接窗口相差填充的长度；两种分帧满足 `Refr`。

前提：解码结果由字段块的原始字节与解码器状态决定（`dec` 是函数）。单流语义把解码器状态在本流的字段块之间传递；在多流连接上，解码器状态还受其他流字段块的影响，`framing_invariance` 是在相同的解码器起始状态下的陈述。

## 6. 可实现性（ES229）

`EncOK`：对任意状态与字段列表，解码器对编码结果返回同一字段列表和编码器的新状态。这是 HPACK 编码器与解码器保持动态表同步的合同。

`canon`：每个信息性响应一个 HEADERS 帧，最终响应一个 HEADERS 帧，消息体一个 DATA 帧，尾部字段一个 HEADERS 帧，END_STREAM 放在最后一帧。

`realize`：合法消息的规范分帧被重组为 `(RDone, x)`，发送端自动机到达 `SPEnd`，所有帧属于同一个流。`realize_refr`：规范分帧的任何重新分帧也实现同一个消息。

范围：可实现性在单流语义上对所有合法消息成立；在完整的 `ESFrame` 模型上只有实例（`mw_refr`）。一般的“任意可达状态下都能把合法消息发出去并交付”还需要窗口与并发条件，没有证明。

## 7. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **结构完整不等于合法**（`mw_complete_invalid`）。帧层完成的消息仍可能缺 `:status` 或 Content-Length 不符。把“流结束”当作“响应可以转发”的代理，会把畸形响应转发给下游；在跨协议映射（ES-VI-E）中，这类消息被翻译成 HTTP/1.1 时 Content-Length 的歧义会直接影响下游的报文边界。
- **方法上下文**（`mw_messages`）。同一个状态与字段，作为 HEAD 的响应合法，作为 GET 的响应不合法。没有把请求方法传给响应校验的实现，会在 HEAD 与 GET 之间混淆消息体长度。
- **分帧不改变语义**（`framing_invariance`）。只要解码器同步，分片、拆分 DATA、填充都不应改变结果；实现若对不同分帧给出不同结果（例如只在第一个 DATA 帧上检查 Content-Length，或把填充计入内容），就与模型不一致，是值得检查的位置。
- **ES221 的修正**。实现若按旧表拒绝 END_STREAM 之后的 CONTINUATION，会把一个合法响应当作协议错误；若反过来在 CONTINUATION 之后才认为流结束而在此之前接受 DATA，就违反 `send_after_end`。

## 8. 外部合同与剩余假设

| 假设 | 内容 |
| --- | --- |
| 请求方法 | `meth` 由环境给出；ES-VI-D3 用请求方向的帧语义给出它 |
| 解码器 | `dec` 是确定性函数；`EncOK` 只在可实现性中使用 |
| 信息性响应分类 | 帧层的 `info` 是参数；可靠性对任意 `info` 成立，可实现性使用按状态码分类的 `info_st` |
| 字段语法 | 复用 `H2Msg` 的字节类近似（见该文件的说明） |
| 状态码范围 | 与 `H2Resp.status_code` 一致：任意三位数字 |

## 9. 限制

- 可实现性在完整模型上只有实例；
- 分帧不变性是单流陈述，多流时以相同的解码器起始状态为前提；
- 没有请求方向的帧与消息；没有 CONNECT 隧道的数据语义；
- 只有有限前缀上的安全性质；
- 只在模型中证明，没有在任何实现上运行。

## 10. 后续

| 阶段 | 方向 |
| --- | --- |
| ES-VI-D3 | 请求方向帧语义，接入已有 `H2Msg`，用请求方法替代 `meth` |
| ES-VI-E | HTTP/2 → HTTP/1.1 跨协议映射 |
| ES-VI-F | 跨协议端到端联合证明 |
