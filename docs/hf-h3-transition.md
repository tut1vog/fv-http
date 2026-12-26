# HTTP/2 与 HTTP/3 的转换边界

[HFH3Transition](../theories/HFH3Transition.v) 给出 [RFC 9114 附录 A](https://www.rfc-editor.org/rfc/rfc9114.html#appendix-A) 的协议差异及错误对应关系。[HFH3TransitionEx](../theories/HFH3TransitionEx.v) 重放 QPACK 的例子，[HFH3TransitionPolicy](../theories/HFH3TransitionPolicy.v) 区分实现选项和注册事实。这三个模块有 45 条定理、引理和例子。附录的对应建议不对所有中间人强加统一的故障传播策略。

## 传输和帧

tcp_order 要求同一方向完整字节序列按发送次序到达。quic_order 逐个流号投影，每个投影保持次序。across_streams 证明不同流可以交换到达顺序，same_stream 证明同一流不能任意交换不同字节。模型输入仅含完整交付部分。重传、部分交付、重置、传输保护和身份认证由传输层提供。操作流量计费时 HTTP/2 只计 DATA 负载，HTTP/3 各流的全部帧头和负载均消耗 QUIC 流量额度。计费以实际字节数为准，变长整数不一定最短编码。

| HTTP/2 元素 | HTTP/3 边界 |
| --- | --- |
| DATA、HEADERS | 先解出有效内容和字段。舍去 HTTP/2 填充和优先级区，重组 CONTINUATION，再由目标端压缩层编码 |
| RST_STREAM、PING、WINDOW_UPDATE | 流终止、探测和流量控制由 QUIC 提供。类型 3 在 HTTP/3 表示 CANCEL_PUSH |
| PUSH_PROMISE | 用 Push ID 关联承诺与推送流，另受 MAX_PUSH_ID 限制 |
| GOAWAY | 截止值语义和编号空间发生变化，不携带错误码 |
| SETTINGS | 控制流首帧发送一次。标识 2 至 5 禁用，1 对应 QPACK 容量，6 对应字段区大小建议 |
| 新扩展 | 单独注册。依赖标记位的扩展要在负载中安排位置，还须考虑目标 ID 编码和跨流次序 |

这些差异只是跨协议转换必须考虑的条件。尚未给出完整代理的流号分配、背压和两端同步执行证明。复用和观测模型也只说明设置、反应时间、特性及连接相同可能形成关联，不声称可以唯一识别使用者。

## 错误对应

logical 的输入是 HTTP/2 错误码、已判定的具体原因和未处理证据。counterpart_of 给出逻辑对应，reverse 使用同一关系反向核对。disjoint 证明基础 HTTP/2 错误码与对应的 HTTP/3 或 QPACK 线上码不同。

- 流量控制、已关闭流和传输安全等问题交给 QUIC。HTTP/3 没有 SETTINGS 确认超时的对应错误。未知扩展需单独定义。
- PROTOCOL_ERROR 可对应通用协议错误，已知更具体原因时应选相应的错误。压缩错误需定位在字段区、编码器流或解码器流，不能只凭数字确定。
- indication 记录独立的下游动作。中间人可以在本地处理，适当时返回 502 等 HTTP 状态，或在接收端具有相同含义时转换错误。映射传播可把流错误提升为连接错误。这种提升会影响其他流。
- refusal_two_hops 要求转换 REFUSED_STREAM 为 H3_REQUEST_REJECTED 时，除了上游未处理，本端也不得已经处理或部分处理。先前尝试、其他副本和本地应用是否执行必须由调用者核实。cancellation_reverse 展示从 H3_REQUEST_CANCELLED 回到 HTTP/2 CANCEL 的一个选择。

## QPACK 复核

按 [RFC 9204 附录 B](https://www.rfc-editor.org/rfc/rfc9204.html#appendix-B) 逐项核对编码、字段、动态表和反馈。complete_order 保留解码器每个动作，包括不改变初始表的第一个字段区。complete_encoder 与 complete_decoder 给出各自历史的可达性，both_sides 在这条历史上应用已证明的不变量。

| 步骤 | 接收和反馈 | 表大小 | 编码器已知插入数 |
| --- | --- | --- | --- |
| B.1 | 流 0 用静态名称和字面量值，无确认 | 0 | 0 |
| B.2 | 设置容量 220，插入两条后交付流 4 并确认 | 106 | 2 |
| B.3 | 插入自定义字段，收到增量 1 | 160 | 3 |
| B.4 | 复制绝对索引 0，流 8 先于复制指令到达，取消后解除引用 | 217 | 3 |
| B.5 | 用动态名称插入，驱逐最旧条目，保留绝对索引 1 至 4 | 215 | 3 |

[§7](https://www.rfc-editor.org/rfc/rfc9204.html#section-7) 的来源隔离是可选实现策略。private_separation 证明采用该策略后不同主体无法共同引用私有索引。static_context 只证明静态解码与动态表无关。accounting 以外部给定的每流成本为参数，计算动态表和阻塞流的合计界。未发送队列及编码器跟踪的未确认引用须另设预算。没有从表容量推导整个进程的内存界，也没有从隔离推导完整保密性。注册项与 [§8](https://www.rfc-editor.org/rfc/rfc9204.html#section-8) 的默认值、发起方和线上错误码分别核对。

[节索引](../evidence/hf/h3-transition-links.tsv) 未给 RFC 9114 §2.1 的章节导航、§10 的安全讨论总引及 RFC 9204 §1.2 的制图约定添加协议声明。位置关联、示例可达和协议整体的实现充分性需要分别验收。
