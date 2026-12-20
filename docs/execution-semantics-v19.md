# ES-VI-A：多路复用执行的基础语义（ES181–ES190）

ES-V 在 HTTP/1.1 上建立了顺序与归属：一条连接上的请求按 FIFO 派发、按顺序读回响应。HTTP/2 改变了这个前提：多个请求同时在一条连接上，各自是一个流，事件可以交错，完成可以乱序。本轮回答的问题是：多个请求共享连接、交错执行、乱序完成时，每个响应仍然唯一属于原来的请求。

本轮先建立抽象流模型，不展开帧解析、HPACK 与协议转换。抽象模型与 RFC 9113 第 5.1 节流状态机的对应关系单独给出（第 3 节），完整的 HTTP/2 RFC 实例是 ES-VI-D。

新文件：`theories/ESMux.v`（ES181–ES185、ES187）、`theories/ESMuxRFC.v`（ES182 的协议对应）、`theories/ESMuxWitness.v`（ES189 与反例）、`theories/ESMuxMain.v`（ES190）。不变量在 INV-VIII（[`inv-v8.md`](inv-v8.md)，`theories/INVMux.v`），身份唯一（ES186）与单流投影的合法性（ES188）用到它，也放在那里。SD、DA 与 ES01–ES180 的定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES181 身份 | 提交 `g` 是提交列表 `msubs` 中的第 `g` 个（客户端，请求），与 HTTP/1.1 模型（`ESUnify`、`ESJoint`）中的原始提交身份相同，留给 ES-VI-E 的跨协议映射；连接在槽位 `k` 上，有代次 `sgen`；流的身份是键（槽位，代次，Stream ID），Stream ID 为奇数且递增（`2 * snext + 1`，RFC 9113 第 5.1.1 节对客户端的要求） | `ESMux.key`、`ESMux.mst`、`ESMux.strm`、`ESMux.slot` |
| ES182 流生命周期 | 五个状态：打开（请求未发完）、半关闭（请求发完、未收到响应）、部分（收到中间响应）、完成、重置；合法迁移 `lstep`，完成与重置是终态。抽象状态与 RFC 9113 客户端一侧的状态对应，每个抽象迁移都是一个 RFC 迁移 | `ESMux.sst`、`ESMux.lstep`、`ESMux.terminal_no_step`、`ESMuxRFC.rfc_view`、`ESMuxRFC.rfc_create`、`ESMuxRFC.rfc_sim`、`ESMuxRFC.rfc_terminal` |
| ES183 事件 | 连接级：打开连接 `MOpen`、关闭连接 `MClose`、开流 `MStart`（分配 Stream ID，受并发上限 `lim` 约束）；流级：请求结束 `MEnd`、响应 `MResp`、重置 `MReset`；客户端：提交 `MSubmit`。`mstep` 是函数，每步给出下一状态与一个标签 | `ESMux.mev`、`ESMux.mstep`、`ESMux.lbl` |
| ES184 共享轨迹 | `run` 对整个连接池给出一条标签序列；每个标签记录事件、它对每个流的影响（创建、动作、关闭连接引起的重置）以及响应的交付（客户端，提交，响应，是否最终） | `ESMux.run`、`ESMux.run_star`、`ESMux.run_reach`、`ESMux.run_app` |
| ES185 单流投影 | `proj x ls`：标签序列中对流 `x` 的影响，按轨迹顺序；投影对拼接分配，同一个流的两个影响在投影中保持顺序 | `ESMux.proj`、`ESMux.proj_app`、`ESMux.proj_order` |
| ES186 身份唯一 | 可达状态中流键唯一，每个提交至多一个流；开流使用新键与没有流的提交 | `INVMux.key_unique`、`INVMux.owner_unique`、`INVMux.start_fresh` |
| ES187 交换性（前提显式） | 不同流上的两个流级事件可以交换：两种顺序都可执行，到达同一状态，产生相同的两个标签。开流与一个不结束流的流级事件也可以交换（需要不变量）。前提是必要的：两次开流不能交换（Stream ID 换了所有者），最终响应可以让被并发上限挡住的开流变得可执行，关闭连接使流级事件不可执行 | `ESMux.local_commute`、`INVMux.start_commute`、`ESMuxWitness.start_start_order`、`ESMuxWitness.final_enables_start`、`ESMuxWitness.close_disables` |
| ES188 单流投影保序 | 任意有限执行中，每个流的投影是一条合法的生命周期运行（先创建，之后每步是 `lstep`），终点是该流的当前状态 | `INVMux.LRun`、`INVMux.run_local`、`INVMux.step_local` |
| ES189 实例 | 两个客户端在同一连接上各开一个流，后提交的请求先完成：完成顺序与提交顺序相反，两个响应都交给发出请求的客户端；关闭连接时仍打开的流被重置，重开后 Stream ID 1 被另一个提交复用，两个流的键与所有者不同 | `ESMuxWitness.mx_reverse`、`ESMuxWitness.mx_generation`、`ESMuxWitness.sid_not_identity` |
| ES190 总定理 | 从初态出发的任意有限交错执行：终态满足 `MInv`；每个流的投影是合法生命周期运行；每个提交完成时恰好收到一个最终响应，否则没有；轨迹中每个交付（无论位置与其他流的顺序）交给发出其所有者的客户端，在当时某个存活连接的当前代次上，并且（流键，所有者）此后一直在流表中；任意两个时刻之间每个提交的状态按 `INVJoint.jadv` 推进 | `ESMuxMain.es190_mux` |

## 1. 模型（ES181–ES184）

状态 `mst` 有三个分量：提交列表 `msubs`（只追加），槽位列表 `mslots`（每个槽位一个代次、是否存活、下一个 Stream ID 计数），流表 `mstr`（每个流的键、所有者提交、状态）。

连接级共享状态是槽位中的 `snext` 与该连接上活跃流的数目 `nactive`（不是存储的计数，而是由流表算出）。`MStart g k` 要求槽位存活、`g` 已提交且没有流、`nactive < lim`；它读写 `snext`，并使 `nactive` 加一。流级事件只读槽位（代次、是否存活），只写自己的流。`MClose` 把该连接上所有未结束的流置为重置，并把槽位标记为不存活；`MOpen` 只能在不存活的槽位上执行，代次加一，`snext` 归零。

响应事件 `MResp k sid r fin` 由环境给出：模型不包含后端，响应内容与请求之间没有生成关系。交付的目标是由流表查出的所有者 `g` 的客户端。所以本轮的归属结论回答的是“交错与乱序之下，查表得到的所有者是否唯一、是否就是开流时的提交”，而不是“后端为哪个请求生成了这个响应”；后者在 HTTP/1.1 中由 `ESGen` 建模，HTTP/2 中留给 ES-VI-D 到 ES-VI-F。

## 2. 交换性（ES187）

`ESMux.local_commute`：设 `e1`、`e2` 是流级事件（`MEnd`、`MResp`、`MReset`），命名的（槽位，Stream ID）不同；若先 `e1` 后 `e2` 可执行，则先 `e2` 后 `e1` 也可执行，终态相同，两个标签相同。不需要不变量：两个流级事件读的槽位信息不被对方修改，写的流表项不同，交付的客户端来自不变的提交列表。

`INVMux.start_commute`：在 `MInv` 下，若先一个不结束流的流级事件（`MEnd` 或中间响应）后 `MStart` 可执行，则反过来也可执行并到达同一状态与相同标签。需要不变量，因为新流的键必须不是那个事件所在的流（`start_fresh`）。

不预设所有不同流的事件都可交换，以下都在 `ESMuxWitness` 中证明：

- `start_start_order`：同一连接上两次 `MStart` 交换后 Stream ID 1 的所有者不同，终态不同；
- `final_enables_start`：并发上限为 1 时，第二个流的 `MStart` 不可执行，第一个流的最终响应之后变得可执行；即结束流的事件改变了连接级共享状态，与开流不独立；
- `close_disables`：`MClose` 之后同一流的响应不可执行。

## 3. 抽象模型与 RFC 9113（ES182 的协议对应）

`ESMuxRFC.rfc_view` 把抽象状态映射到 `H2State` 中 RFC 9113 第 5.1 节客户端一侧的状态：打开 → open，半关闭与部分 → half-closed (local)，完成与重置 → closed。

- `rfc_create`：开流是在 idle 流上发送不带 END_STREAM 的 HEADERS，Stream ID 为奇数；
- `rfc_sim`：每个合法的抽象迁移都是视图上的一个 RFC 迁移，所用的帧由 `frame_of` 给出：请求结束是客户端发送带 END_STREAM 的 DATA；中间响应是收到不带 END_STREAM 的 HEADERS；最终响应是收到带 END_STREAM 的 HEADERS；重置是收到 RST_STREAM；对任意接收方 profile 成立；
- `rfc_terminal`：抽象终态恰是 RFC closed。

这是状态的对应，不是实例。抽象模型不是从帧推出的：一个响应是一个事件（没有 DATA 帧、尾部字段），没有服务端发起的流、PUSH_PROMISE、GOAWAY、流量控制窗口与 SETTINGS 变化，Stream ID 没有 2^31−1 的上限。

## 4. 单流投影（ES185、ES188）

`proj x ls` 只看标签的影响列表 `lfx`，所以关闭连接引起的重置也出现在被重置的流的投影中。`INVMux.step_local` 对每一步给出：该步对流 `x` 的影响是合法的（创建只发生在不存在的键上，动作只发生在 `lstep` 有定义的状态上），并且流 `x` 的新状态恰是旧状态加上这个影响。`run_local` 把它推广到任意有限执行。所以一个流的状态只由它自己的投影决定，与其他流事件的交错方式无关。

## 5. ES189 的实例

`mx_reverse`：客户端 7 提交请求 70（提交 0），客户端 8 提交请求 80（提交 1）；同一连接（槽位 0，代次 1）上开流 1 与 3；两个请求都结束后，流 1 收到中间响应，然后流 3 先收到最终响应，流 1 后收到最终响应。交付序列是（7，0，中间）、（8，1，最终）、（7，0，最终），两个提交都完成，两个流的投影分别是创建、结束、中间、最终与创建、结束、最终。

`mx_generation`：流 1（提交 0）打开后连接被关闭，流 1 被重置；重开后代次为 2，提交 1 又得到 Stream ID 1；提交 0 终止，提交 1 完成，唯一的交付给客户端 8。`sid_not_identity`：在这个可达状态中，两个流有相同的槽位与 Stream ID、不同的代次与不同的所有者。

## 6. 给安全专家的线索

以下都只是模型中的结论，没有在任何实现上运行：

- Stream ID 不是流的身份（`sid_not_identity`）。连接重建后同一个 Stream ID 会再次出现；任何只按（连接位置，Stream ID）索引请求状态的组件，都需要额外证据说明旧连接的状态已经完全清除。模型中身份是（槽位，代次，Stream ID），并且旧代次上的流都在终态（`INVMux.old_terminal`）。
- 流之间不完全独立（`final_enables_start`）。一个流的结束改变了另一个流能否开始，所以“每个流单独正确”不足以推出交错执行正确；需要把连接级共享状态（并发计数、Stream ID 分配）放进不变量。
- 连接级事件决定流的结局（`mx_generation`、`close_disables`）。关闭连接使仍打开的流终止而没有响应；它们的结局在投影中表现为一次重置，而不是缺少响应。

## 7. 外部合同与剩余假设

本轮的抽象模型没有外部合同：所有结论只用模型本身的可达性证明。剩余假设是建模选择：

| 假设 | 内容 |
| --- | --- |
| 调度任意 | 哪个提交何时开流、在哪个槽位开流由环境决定；没有公平性 |
| 响应由环境给出 | 没有后端，响应内容与请求无关；只建模归属 |
| 请求一次发完 | 请求方向只有一个结束事件，没有请求体的分帧 |
| 并发上限固定 | `lim` 是常数，没有 SETTINGS 变化 |
| 观察可信 | 交付与重置按可信建模 |

## 8. 限制

- 只有抽象流模型；与 RFC 9113 的关系只到状态对应（第 3 节），没有帧语义、HPACK、消息重组、流量控制、GOAWAY、服务端推送与优先级。
- 只有客户端一侧：没有服务端发起的流，客户端不能主动重置（重置事件不区分方向）。
- 与 HTTP/1.1 联合模型（ES180）之间还没有映射；提交身份 `g` 的形状相同，映射是 ES-VI-E。
- 只有有限前缀上的安全性质，没有活性与公平性。
- 只在模型中证明，没有在任何实现上运行。

## 9. 后续

| 阶段 | 方向 |
| --- | --- |
| ES-VI-B | 流重置（双向）、连接关闭与 GOAWAY（最后处理的 Stream ID） |
| ES-VI-C | 共享状态、流量控制与事件独立性的精确刻画 |
| ES-VI-D | HTTP/2 帧语义与消息重组，接到 `H2State`、`H2Msg` |
| ES-VI-E | HTTP/2 → HTTP/1.1 的身份与语义保持 |
| ES-VI-F | 跨协议端到端联合证明 |
