# HTTP/2 章节索引与跨层见证

[章节表](../evidence/hf/h2-detail-links.tsv)覆盖 RFC 9113 的 94 个技术和说明章节。正文前的状态、版权、目录和文末致谢、贡献者、作者地址没有协议约束，不给这些位置绑定定理。引言、组织说明、历史背景、例子和变更清单的链接是理解协议的入口，不能当作新增的协议义务。

## 能实际检查的双向报文

[HFH2DetailStack.from_preface](../theories/HFH2DetailStack.v) 给出 [§§2–4](https://www.rfc-editor.org/rfc/rfc9113.html#section-2) 与 [§8.8](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.8) 的一个可达例子。先决条件是传输端已选择 HTTP/2。两端都发送空 SETTINGS，读到对端 SETTINGS 后发 ACK，收到 ACK 后本例开始请求。协议也允许更早发请求。客户端流 1 发送 GET 后本地半关闭，接收 204 后关闭该流。这里的关闭指流，不要求连接同时关闭。

两个方向使用不同的 HPACK 初始表。以下十六进制字节分别位于各自的 SETTINGS ACK 之后。

| 方向 | 帧头 | HPACK 块 |
| --- | --- | --- |
| 请求 | 00 00 06 01 05 00 00 00 01 | 82 87 01 01 61 84 |
| 响应 | 00 00 01 01 05 00 00 00 01 | 89 |

HFH2DetailWire 将这些输入实际交给帧提取器、HFHpack.decode 和消息关系检查。请求逐项为 GET、https、authority 为 a、路径为斜线。索引 0 的反例触发连接级压缩错误。HFH2DetailExamples 另给出 POST、分片头块、数据结束与信息响应例子。from_preface 验证一个具体时序，各方向输入分别列出。这里没有给任意网络交错、并发流、推送和设置变更组合给出统一的全程正确性证明。

## 状态、码点与外部边界

* HFH2DetailFlow 记录一个连接每方向各一份压缩上下文，同方向的不同流共享表。上限变化与低水位的处理由 HFH2ControlSync 和 HFHpack.required_shrink 约束。代理再编码需保留禁止索引标记，不能只依赖投影后的字段对。
* [流量控制](https://www.rfc-editor.org/rfc/rfc9113.html#section-5.2) 的 RoomForFlight 使用每秒字节数和同单位延迟，两个窗口都足够才满足这个性能条件。replenish 示范接收方可以补回最大窗口，发送方仍受窗口约束。SETTINGS_MAX_CONCURRENT_STREAMS 不限制已关闭 CONNECT 流遗留的 TCP 资源。独立的资源预算由本端决定。
* 接收端可以解析已弃用的优先级提示，也可以采用上下文或其他信号。观测记录与 IndependentTime 将隐私和处理时间建议写成可检查的性质。HTTP/2 不保证消除这些差异。
* [错误码](https://www.rfc-editor.org/rfc/rfc9113.html#section-7) 在 RST_STREAM 和 GOAWAY 共用无符号 32 位空间。HFH2DetailCodes.number 与 registry 往返，indicates 记录各码对应的事件。未知或本端不支持的编号保持不解释或按 INTERNAL_ERROR 处理。CANCEL 不构成未处理证明。错误作用域与可选上升参见 [流状态](hf-h2-state.md)。
* [登记变更](https://www.rfc-editor.org/rfc/rfc9113.html#section-11) 将 HTTP2-Settings 字段和 h2c 升级令牌标为废弃。TLS 的 ALPN 标识为 h2，明文建连需预先知道支持情况。其余变更分别见[消息和控制](hf-h2.md)、[帧和 TLS](hf-h2-envelope.md)及 HFWebTarget 的 Host 与 authority 比较。

五个 HFH2Detail 模块及其依赖经 Rocq 检查。有限见证支持后续跨层测试，独立实现验收仍需使用不同输入和错误分支验证。
