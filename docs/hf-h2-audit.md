# HTTP/2 流状态与消息关联复核

本次对照 RFC 9113 XML、勘误及 `evidence/hf` 的状态、消息与控制信号映射。以下结论只涉及协议规约。新增三个审查模块，并将激活检查接入流状态转换。需要同时检查流状态和完整交换时使用 `HFH2AuditSession.session_exchange`。

## 1. 保留流直接结束时漏掉的并发检查

RFC 9113 `section-5.1-4` 要求把 END_STREAM 当作独立事件。按 `section-5.1.2-1` 至 `section-5.1.2-4`，保留流不计入并发，打开和两种半关闭状态都计入。限额属于发起方的对端。降低限额后可让已有流完成。

原转换关系（现名 `HFH2State.endpoint_step`）对 HEADERS 和 END_STREAM 一次写入最终状态。`space` 只在从非活跃进入活跃状态时检查。以客户端收到已保留的推送流首部为例，同时携带 END_STREAM 时，实际顺序为 ReservedRemote → HalfLocal → Closed。只比较首尾会漏掉 HalfLocal。

- `HFH2AuditEx.instant_close` 复用 `HFH2StateEx.first` 和 `zero_reservation` 可达的状态。零并发时，旧关系接受这一步。修订后的 `HFH2State.transition` 排除所有后继，并在打开阶段给出 PROTOCOL_ERROR 和 REFUSED_STREAM 两种允许的流错误。
- `HFH2State.activation` 在原转换之外检查不带 FIN 的同一 HEADERS 产生的中间状态。`opening_limit` 适用于两个方向。`slot_available` 证明有一个空位时仍可立即结束。保留操作本身不消耗名额，已有活跃流的后续帧也不会被当成新流。

相关原映射见 `h2-state-links.tsv` 的 `section-5.1.2-3`。其中 `no_over_limit` 的前提要求最终状态活跃，不能直接覆盖上述情形。

## 2. 同一时间序列上的请求与响应

RFC 9113 `section-5.1.1`、`section-8.1-1` 要求普通请求使用未用过的客户端流，响应复用该流。`HFH2Message.exchange` 独立检查两方向的消息投影及非零、未使用条件，没有流发起方和交错顺序。`HFH2AuditEx.isolated_even` 证明合法 GET 与 200 的字段及内容投影可在流 2 上满足该局部关系。组合关系排除这一结果，推送流仍可用作推送。

`session_exchange` 从空流表开始重放前缀，再从同一流表重放请求首部开始的事件。首部、DATA 和管理操作沿用共同的流编号和方向。方向投影由事件导出，消息检查复用 `exchange`。其中 `request_identifier` 证明新流号同属客户端、未使用且大于既有同方流号。`associated` 和 `client_only` 将请求方法、响应、客户端奇数流号关联起来。`no_idle_reply` 排除在客户端尚未打开或保留的流上直接收到响应。

## 3. 半关闭、重置和连接排空

| 场景 | RFC 9113 pn | 新增约束或证明 |
|---|---|---|
| 一方已结束发送 | `section-5.1-7.10.1`、`section-5.1-7.12.2` | `no_local_after_fin`、`no_remote_after_fin` 限制已结束方向的消息帧。管理帧仍走原状态机。 |
| RST_STREAM | `section-6.4-5`、`section-5.1-7.14.5` | `no_reopen_after_reset`、`no_frame_after_reset` 证明关闭持久且不能投递后续消息帧。 |
| 本地重置前已在途 | `section-5.1-7.14.5` | `InFlight` 记录最小处理，`discarded` 排除其消息投影。`crossed_data` 验证连接窗口计费，`reset_promise` 验证压缩状态处理和实际保留新流。 |
| 收到 GOAWAY | `section-6.8-2`、`section-6.8-3`、`section-6.8-17` | `stop_open` 禁止之后再开客户端流，`decreases` 证明上界不增，`cannot_finish_above_last` 排除上界以上已成功完成的普通交换。 |

`finish_existing` 重放客户端在流 3 发出带 FIN 的 GET、收到最后流号为 3 的 GOAWAY、继续收到 200 首部和最后两字节 DATA 的过程。该交换仍可完成。`cancelled_request` 则在相同请求后改用本地重置，迟到的 DATA 只走最小处理。

## 适用边界与验证

该模型观察客户端一侧已解码的有限事件，固定两方向的有效 SETTINGS 快照，按流发起方选择对端限额。假定帧格式、字段块连续性、推送请求语义和在途事实由对应层提供。最小处理的解码及计费使用 `effects` 见证。它不重放整个 SETTINGS 协商、服务端发送 GOAWAY 后的压缩与窗口处理、提前响应后中止请求或 CONNECT 隧道。完整交换只约束所选流，其他流可处于未完成状态。

审查阶段在独立临时目录用 Rocq 9.3 重新编译相关 H2 依赖及 `HFH2Audit.v`、`HFH2AuditSession.v`、`HFH2AuditEx.v`，均通过。激活检查前移后，直接使用 `transition` 即可检查中间状态。单独的 `exchange` 仍是消息投影，需使用 `session_exchange` 才能同时获得流状态和收发顺序保证。
