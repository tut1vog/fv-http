# HF-M1-H2 流状态、流量窗口和错误处理

[条目映射](../evidence/hf/h2-state-links.tsv)覆盖 [RFC 9113 §5](https://www.rfc-editor.org/rfc/rfc9113.html#section-5) 的关键词位置，并与[消息和连接控制](hf-h2.md)共用流状态、帧片段、SETTINGS 和推送定义。四个模块有 77 条证明与示例，已逐一编译。仍需审查跨节作用域和完整连接组合。

## 逐端流视图

[HFH2State](../theories/HFH2State.v) 使用两个独立的 book 表示两端视图。每次 transition 只改变一端。在途帧尚未送达时，两个视图可以不同。调用者先在连接上处理连续字段块，再把已完成的 HEADERS 或承诺事件交给流状态机。PUSH_PROMISE 的父流单独进入 HFH2Push 的约束。Reserve 作用于被承诺的编号。

客户端只能开正奇数流，服务器只能预留正偶数流。两类编号各自严格增加，上限为 2147483647。write 对同一发起方较小的空闲编号隐式关闭，保留其他发起方编号和已有活动流。重复使用与倒退的分配请求不符合 identifier。收到异常新编号对应连接级 PROTOCOL_ERROR。区分新分配与已关闭流上的迟到帧，需要连接历史和帧类型。

| 本端状态 | 本端操作与对端输入 |
|---|---|
| Idle | 客户端 HEADERS 开流，服务器承诺另一条流时保留编号。PRIORITY 不占号 |
| ReservedLocal | 可发送 HEADERS 进入 HalfRemote。可接收 WINDOW_UPDATE。两端均可复位 |
| ReservedRemote | 收到 HEADERS 后进入 HalfLocal。可发送 WINDOW_UPDATE。两端均可复位 |
| Open | 发出结束标记进入 HalfLocal，收到则进入 HalfRemote |
| HalfLocal | 只发送 WINDOW_UPDATE、PRIORITY 或 RST_STREAM。接收对端结束标记后关闭 |
| HalfRemote | 接收端只允许 WINDOW_UPDATE、PRIORITY 或 RST_STREAM。发出本端结束标记后关闭 |
| Closed | 普通发送只剩 PRIORITY。迟到帧另按关闭原因、在途可能性和对端是否已获知关闭进行判断 |

PRIORITY 在各状态都不推进流。HEADERS 可附带 END_STREAM，先开流再结束本方向。进入 Open 或任一半关闭状态才计入该发起方的并发限额。预留不计入，因而并发上限零仍可预留。在超过上限时，接收方可报流级 PROTOCOL_ERROR 或 REFUSED_STREAM，后者还要满足未处理保证。上限下降不强制终止已经存在的流。见 [§5.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-5.1)。

[HFH2StateEx](../theories/HFH2StateEx.v) 用 3 号请求和 2 号推送构造可达见证，验证跳过 1 号、两个发起方的计数、预留和激活的差别、提前响应以及编号耗尽。history 的每一步显式输入当前并发限制，调用者需从适用的 SETTINGS 快照提供这一值。

## 迟到帧与错误作用域

[HFH2StateErrors](../theories/HFH2StateErrors.v) 将状态导致的错误与错误报告分开。空闲流与预留流上禁止的普通输入属于连接级 PROTOCOL_ERROR，HalfRemote 上额外的消息帧属于流级 STREAM_CLOSED。帧种类另有专门规则时需同时检查。例如，关联流上的 PUSH_PROMISE 由推送规则处理。

- 本端从开放或本端半关闭状态复位流后，仍可能收到已发出或排队的帧。此时先处理压缩表、推送预留和连接窗口，再丢弃消息内容。late 分支要求为实际收到的 Payload、Fields 和对应 operation 提供匹配证据。仅凭计时推断对端已看到关闭需要偏离建议的理由。有效迟到 WINDOW_UPDATE 不能仅因流已关闭而触发错误。
- [§5.4](https://www.rfc-editor.org/rfc/rfc9113.html#section-5.4) 允许流错误升级为连接错误，禁止降低连接错误作用域。report 用同一帧的候选错误和实际报告检查覆盖关系。协议允许使用通用错误码。连接出错时通常先发 GOAWAY 再关闭底层连接。流复位不能触发复位回送，超过往返时间仍有迟到帧时允许再次复位。一般的 Closed 发送规则不用于这种异常处置。
- [§5.5](https://www.rfc-editor.org/rfc/rfc9113.html#section-5.5) 的未知帧在普通位置丢弃，打断尚未完成的字段块则触发连接级 PROTOCOL_ERROR。改变既有状态或布局的扩展必须事先协商，基于设置的协商初始值要禁用扩展。

## 流量控制

[HFH2StateFlow](../theories/HFH2StateFlow.v) 的 windows 是单跳、单向发送额度。连接和新流起始值都是 65535，后续新流要使用当前设置。发送 DATA 时，按包括填充在内的载荷长度扣减两个额度，九字节帧头不计。不同流共用连接额度。接收方即使只报告流错误，也须计入此次连接消耗。无连接错误时不能借丢弃消息绕过计数。

[WINDOW_UPDATE](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.9) 载荷固定四字节，最高位忽略。长度错误属于连接级 FRAME_SIZE_ERROR。零增量为 PROTOCOL_ERROR，累加超过 2147483647 为 FLOW_CONTROL_ERROR，流号零时按连接处理，其他流号按流处理。缩减初始窗口必须容纳在途数据，允许继续处理或对受影响流复位。读取策略还须满足缓冲数据可用时及时处理的外部调度条件。

仍需接通两个端点的包络、可达状态和确认队列，将实际调度时刻、复位前后在途状态、帧引起的最小处理效果、窗口账和报告顺序合在一条执行上。当前模型不能仅凭某个关系缺少见证就断言 RFC 禁止该实现。
