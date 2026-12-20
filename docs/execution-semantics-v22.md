# ES-VI-D1：帧、字段块重组与消息组装（ES211–ES220）

ES-VI-C（[`execution-semantics-v21.md`](execution-semantics-v21.md)）把 DATA 当作一个长度，把响应头当作一次原子交付。本轮在它下面加入帧层：
- HEADERS、CONTINUATION、DATA 三种帧，带 END_STREAM、END_HEADERS、PADDED 标志与填充；
- 连接级的“未完成字段块”状态，以及 RFC 9113 第 6.10 节的连续性约束；
- 发送端与接收端分开的逐流帧级生命周期；
- 抽象的 HPACK 解码器（显式合同，连接级解码器状态）；
- 由帧组装出的 HTTP 消息：信息性响应、最终响应头、响应体、尾部字段。

方向与 ES-VI-C 相同：服务端发送，客户端接收。本轮只做帧语义与重组（D1）；HTTP 消息语义与 `H2Msg` 的完整对应留给 D2。

新文件：
- `theories/ESFrame.v`：ES211–ES218 的定义与单步结论；
- `theories/INVFrame.v`：INV101、INV109，见 [`inv-v11.md`](inv-v11.md)；
- `theories/ESFrameMain.v`：INV102–INV108、ES220、INV110；
- `theories/ESFrameWitness.v`：ES219 的实例。

`ESFlow.v` 新增 `send_negative`（见第 7 节）。ES01–ES210 与 INV01–INV100 的定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES211 抽象帧 | 帧 `xframe` 是流号加一种帧体：HEADERS（片段、END_HEADERS、END_STREAM、可选填充）、CONTINUATION（片段、END_HEADERS）、DATA（内容、END_STREAM、可选填充）。`xwire` 把它编码为 `H2Wire.frame`；标志位与载荷在编码后可还原：DATA 去掉填充得到内容，HEADERS 与 CONTINUATION 去掉填充得到字段块片段 | `ESFrame.xframe`、`ESFrame.xwire`、`ESFrame.flag_bits`、`ESFrame.strip_xwire`、`ESFrame.strip_headers_xwire` |
| ES211 三种长度 | 帧载荷长度 `plen`、受流量控制的长度 `fclen`（DATA 等于 `plen`，其他帧为 0）、消息内容长度 `clen`（DATA 的内容字节数）。`fclen = clen + fpad`，`fpad` 是填充长度字节加填充 | `ESFrame.plen`、`ESFrame.fclen`、`ESFrame.clen`、`ESFrame.len3`、`ESFrame.len3_data` |
| ES212 两端分开的生命周期 | 每个流记录发送端已发帧 `sent` 与接收端已收帧 `got`；两端各自按同一个帧自动机 `sauto` 推进（SP0、字段块未完成 `SPBlk es`、终态 `SPEnd`）。发送端的状态是 `sfold` 作用于 `sent`，不依赖接收端看到了什么 | `ESFrame.sauto`、`ESFrame.sfold`、`ESFrame.xstr`、`INVFrame.StrOK` |
| ES212 发送端终态 | 发送端发过带 END_STREAM 的帧后，这个流上的 DATA 与 HEADERS 都不可发送，即使接收端还没有收到最后一帧；之后只可能有补全字段块的 CONTINUATION | `ESFrame.send_after_end`、`ESFrameMain.no_send_after_end`、`ESFrameMain.end_only_cont` |
| ES213 HEADERS + CONTINUATION 重组 | 接收端在连接上维护当前打开的字段块（流号、END_STREAM、已收片段）；END_HEADERS 到达时把片段按顺序拼接交给解码器 | `ESFrame.rnext`、`ESFrame.xrecv`、`ESFrameMain.block_order` |
| ES214 连接级连续性 | 发送端的未完成字段块是连接级状态 `H2Frame.cont_state`；字段块打开时，只能发送同一流的 CONTINUATION，其他流的任何帧、本流的 DATA 都不可发送。帧层的连续性检查与 `H2Frame.cont_step` 一致 | `ESFrame.cont_xwire`、`ESFrame.send_contig`、`ESFrame.send_interleave` |
| ES215 DATA 累积与填充 | DATA 的内容按到达顺序追加到消息体；填充只计入流量控制，不进入消息体；DATA 在 ES-VI-C 中以 `fclen` 扣减两层窗口 | `ESFrame.toflow`、`ESFrame.recv_data_flow`、`ESFrameMain.body_order`、`ESFrameMain.len_stream` |
| ES216 END_HEADERS 与 END_STREAM | END_HEADERS 结束字段块，END_STREAM 结束流，两者独立。HEADERS 可以带 END_STREAM 而不带 END_HEADERS：流在字段块补全后才结束，发送端在此期间处于 `SPBlk true`，不能发送 DATA | `ESFrame.sauto`、`ESFrame.h2state_cont_gap`、`ESFrameWitness.fx_split` |
| ES217 字段与消息体的顺序 | 接收端的消息阶段：`RHead` 接受任意多个信息性字段块（不能带 END_STREAM）和一个最终响应头；`RBody` 接受 DATA 和一个尾部字段块（必须带 END_STREAM，不能含伪首部）；`RDone` 表示消息完成。其他顺序是畸形消息：本地重置该流（`TRstLocal`），进入 `RBad`，不交付 | `ESFrame.on_block`、`ESFrame.on_data`、`ESFrame.rph`、`ESFrame.xmsg` |
| ES218 重置与关闭时的不完整消息 | 本地重置后到达的帧不交付；字段块仍送入解码器以保持连接级解码器状态；解码失败是连接错误，连接回到初始状态 | `ESFrame.recv_late_frame`、`ESFrame.rout`、`ESFrameWitness.fx_decode_error` |
| ES219 实例 | 多流交错、填充与尾部字段（`fx_multi`）；HEADERS 带 END_STREAM 不带 END_HEADERS（`fx_split`）；DATA 先于 HEADERS 的畸形消息（`fx_malformed`）；字段块解码失败（`fx_decode_error`） | `ESFrameWitness.fx_multi`、`ESFrameWitness.fx_split`、`ESFrameWitness.fx_malformed`、`ESFrameWitness.fx_decode_error` |
| ES220 总定理 | 从初态出发的任意有限执行：<br>1. 终态满足 `XInv`；<br>2. 流量控制部分是 ES-VI-C 的一条执行；<br>3. 基础部分是 ES-VI-B 的一条执行；<br>4. ES210 的记账等式与窗口界成立 | `ESFrameMain.es220`、`ESFrameMain.es220_es200`、`ESFrame.xrun_flow` |

## 1. 模型

`xstate` 有三个分量：
- `fl`：ES-VI-C 的 `fstate`，消息片段类型取 `piece`（字段块或消息体）；
- `xcs`：逐槽位的帧层连接记录 `xconn`：
  - 在途帧队列 `wq`（所有帧，先进先出）；
  - 发送端的未完成字段块 `sopen`；
  - 接收端的未完成字段块 `ropen`；
  - 接收端的解码器状态 `rdec`；
- `xss`：逐流记录 `xstr`：发送端自动机状态 `ssp`、已发帧 `sent`、已收帧 `got`、消息阶段 `rp`、已组装的消息 `racc`。

ES-VI-C 的在途 DATA 队列是帧队列中 DATA 帧的投影（`toflow`）。

| 事件 | 含义 | 对 ES-VI-C |
| --- | --- | --- |
| `XLift e` | ES-VI-C 的非帧事件：WINDOW_UPDATE、SETTINGS、连接与流的建立、远端重置、GOAWAY 等 | 一步 `fstep` |
| `XSend k f` | 服务端在连接 k 上发送帧 f | DATA 是一步 `FSend`；其他帧不变 |
| `XRecv k` | 客户端收到连接 k 上最早的帧 | DATA 是 `FRecv`；交付的字段块是 `MResp`；畸形是 `TRstLocal` |

`XLift` 不允许直接发送或接收 DATA，也不允许绕过帧层交付响应头。服务端发出 RST_STREAM 或 GOAWAY 前，要求相关流没有在途帧，且连接上没有未完成的字段块（不能在字段块中间插入其他帧）。连接打开或断开时，帧层记录回到初始值。

每一步的流量控制部分是 ES-VI-C 的一段执行（`ESFrame.xstep_flow`），所以任意执行的流量控制部分是 ES-VI-C 的一条执行（`ESFrame.xrun_flow`）。

## 2. 三种长度（ES211、ES215、INV106）

| 长度 | 定义 | 用途 |
| --- | --- | --- |
| `plen` | 帧载荷的字节数，含填充长度字节与填充 | 帧头的 Length 字段 |
| `fclen` | DATA 帧为 `plen`，其他帧为 0 | 扣减流量控制窗口 |
| `clen` | DATA 帧内容的字节数 | 计入消息体长度 |

关系：
- 每一帧：`fclen = clen + fpad`（`len3`）；DATA 帧：`plen = fclen`（`len3_data`）。
- 每个流：已收帧的 `fclen` 之和 = 消息体长度 + 已收帧的 `fpad` 之和（`len_stream`）。
- 每个连接：ES-VI-C 的在途 DATA 总量 = 帧队列中 `fclen` 之和；发送方连接窗口 + 在途帧的 `fclen` 之和 + 在途连接 WINDOW_UPDATE = 接收方连接窗口（`len_inflight`）。

## 3. 三种完成

| 完成 | 含义 | 模型 |
| --- | --- | --- |
| 字段块完成 | 一个 HEADERS 加若干 CONTINUATION，最后一帧带 END_HEADERS，中间的帧都属于同一流 | `ESFrameMain.CompBlk` |
| 单向流完成 | 带 END_STREAM 的帧已经发出（发送端）或收到（接收端），且最后的字段块已完成 | `sfold` 的结果为 `SPEnd` |
| HTTP 消息完成 | 最终响应头已收到，且消息以带 END_STREAM 的最终响应头、DATA 或尾部字段结束；消息被交付 | `rp = RDone`，标签 `xdel` |

蕴含关系：
- 消息完成 ⇒ 接收端流完成 ⇒ 发送端流完成：交付时 `got = sent`、`ssp = SPEnd`，帧队列中没有该流的帧，连接上没有该流的未完成字段块，消息体等于所有 DATA 内容的拼接（`deliver_complete`）。
- 每个交付给解码器的字节串都来自一个完成的字段块，片段按发送顺序拼接（`block_order`）。
- 流完成 ⇏ 消息完成：`fx_malformed` 中接收端流已完成，消息是畸形的，没有交付。
- 字段块完成 ⇏ 流完成：`fx_multi` 中流 1 的响应头完成后流仍在发送 DATA 与尾部字段；`fx_split` 中信息性字段块完成，流尚未结束。
- 发送端流完成 ⇏ 接收端流完成：`fx_split` 中发送端已到 `SPEnd`，接收端仍在 `SP0`。

## 4. HPACK 合同

解码器是参数 `dec : D -> bytes -> option (D * list field)`：
- 输入当前解码器状态与一个完整字段块，返回新状态与字段列表，或失败；
- 解码器状态 `rdec` 是连接级的，每个字段块（包括已重置流上的晚到字段块）都按到达顺序送入解码器一次；
- 失败是连接错误（RFC 9113 第 4.3 节）：该连接上的 ES-VI-B 状态经 `TDrop` 断开，帧层记录回到初始值。

第二个参数 `info : list field -> bool` 判断字段块是否是信息性响应（1xx）。本轮不解释字段的含义；`H2Msg.is_pseudo` 只用于检查尾部字段不含伪首部。

## 5. 与已有模型的对应

| 已有模型 | 对应 |
| --- | --- |
| `H2Wire` | `xwire` 生成 `H2Wire.frame`；`strip_xwire` 与 `strip_headers_xwire` 说明 `H2Wire` 的去填充函数还原内容与片段 |
| `H2Frame` | 发送端的连续性状态就是 `H2Frame.cont_state`；`cont_xwire` 说明 `H2Frame.cont_step` 在编码后的帧上与 `cstep` 相同 |
| `H2State` | `sauto_h2state`：对 HEADERS 与 DATA，`sauto` 的每一步是 `H2State.send_step` 的一步；`h2state_closed_forbids`：两者在终态都拒绝 DATA 与 HEADERS |
| `H2Msg` | `is_pseudo` 用于尾部字段检查 |
| `ESFlow` | DATA 的发送与接收是 `FSend` 与 `FRecv`；`xrun_flow` |
| `ESMuxTerm` | 本地重置（`why_of = RLocal`）后的帧不交付；字段块交付经 `TCore MResp`；ES200 的结论经 `es220_es200` 迁移 |

发现（`h2state_cont_gap`）：`H2State.send_step` 在 HEADERS 带 END_STREAM、不带 END_HEADERS 时直接进入半关闭，之后拒绝补全字段块的 CONTINUATION。RFC 9113 第 8.1 节允许这种帧序列，字段块完成前流并未结束。ESFrame 用 `SPBlk true` 表示这个中间状态。ES-VI-D2 的 ES221 已修正 `H2State.send_step`，旧表保留为 `H2State.send_step_core`，见 [`execution-semantics-v23.md`](execution-semantics-v23.md) 第 1 节。

## 6. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **END_STREAM 与 END_HEADERS 分开**（`fx_split`、`h2state_cont_gap`）。把“收到 END_STREAM”当作“流已结束”的实现，会在 CONTINUATION 到达前关闭流，丢弃或错误归属后续的字段块片段；反过来，若在 `SPBlk true` 期间接受 DATA，消息体会出现在一个已声明结束的流上。
- **字段块的连接级独占**（`block_exclusive`、`send_interleave`、`recv_contig`）。字段块打开期间，任何其他流的帧都打断连续性。按流而不是按连接记录“未完成字段块”的实现，可能把两个流的片段拼进一个字段块。
- **解码器状态是连接级的**（`fx_malformed`、`recv_late_frame`）。已重置流或畸形消息上的字段块仍要送入解码器；跳过解码的实现会让后续字段块按错误的动态表解码。
- **填充不属于消息体**（`len_stream`、`fx_multi`）。DATA 的帧长度、流量控制长度与内容长度不同；用帧长度计算消息体长度，或用内容长度扣减窗口，都会造成两端视图不一致。
- **晚到帧的交付**（`recv_late_frame`、`deliver_complete`）。本地重置后的帧不交付；只有完整消息才交付。把不完整消息作为完整消息转发，是跨协议映射（ES-VI-E）中需要重点检查的位置。

## 7. 对上一轮两个问题的处理

1. **负窗口的措辞。** `FSend` 要求 0 ≤ n ≤ 发送方流窗口：
   - 流窗口为 0 时，至多发送空 DATA，这是一个必要条件（`ESFlow.send_nonpos`）；
   - 流窗口严格为负时，连空 DATA 也不能发送（`ESFlow.send_negative`，RFC 9113 第 6.9.2 节）。
   
   [`execution-semantics-v21.md`](execution-semantics-v21.md)、[`inv-v10.md`](inv-v10.md) 与 [`theorems.md`](theorems.md) 的措辞已相应修改。
2. **发送端的终态。** 发送端的状态由 `sent` 决定，不再依赖接收端可见的状态。最后一帧发出后、接收端收到前，这个流上不能再发送 DATA 或 HEADERS（`send_after_end`、`no_send_after_end`）。

## 8. 外部合同与剩余假设

| 假设 | 内容 |
| --- | --- |
| 单向 | 只有服务端发送帧；请求的 HEADERS、DATA 与客户端字段块不建模 |
| 解码器 | `dec` 是任意确定性函数；动态表与大小限制不在模型中 |
| 字段分类 | `info` 由环境给出，不检查 `:status` 的取值 |
| 帧种类 | 只有 HEADERS、CONTINUATION、DATA；PRIORITY、PUSH_PROMISE 与扩展帧不建模；优先级字段不出现 |
| 帧大小 | 不检查 SETTINGS_MAX_FRAME_SIZE |
| 连接错误 | 只有解码失败作为连接错误；协议错误在发送端不可执行 |

## 9. 限制

- 消息语义（content-length 与消息体长度的一致性、伪首部规则、字段名规则）只检查了尾部字段的伪首部；完整对应是 D2。
- 没有请求方向的帧，没有 PUSH_PROMISE。
- 只有有限前缀上的安全性质。
- 只在模型中证明，没有在任何实现上运行。

## 10. 后续

| 阶段 | 方向 |
| --- | --- |
| ES-VI-D2 | 帧组装出的消息与 `H2Msg` 消息语义的对应；content-length 与消息体长度；伪首部 |
| ES-VI-E | HTTP/2 → HTTP/1.1 跨协议映射 |
| ES-VI-F | 跨协议端到端联合证明 |
