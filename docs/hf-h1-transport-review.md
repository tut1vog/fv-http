# HTTP/1.1 的传输边界与 MIME 网关

[HFH1Channel](../theories/HFH1Channel.v) 对应 [RFC 9112 §§9.6–9.8](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.6)。客户端仅关闭 TCP 写端时，服务器的接收端不再有新字节。peer_fin 保留待答请求和本地写能力。fin_never_completes 证明相同缓冲区在正常结束和开放状态下，成功读取请求的结论完全一致。结束信号仍影响等待、截断和错误报告。

initiated 表示普通 HTTP over TLS 成功建连后的事件投影。客户端连接选定端口并发起握手。握手完成后，HTTP 字节只用 AppData 收发。对直接 HTTPS，first_request 还要求连接位置及 MaySend 许可。握手本身、地址解析、证书及告警验证由外部传输和信任环境提供。模型没有引入提前数据扩展，也没有规定 TLS 控制记录的数量。普通发送方向和接收方向的字节串仍应分别满足 HTTP 规约。

after_alert 证明收到有效的对端关闭告警后不再向 HTTP 交付任何字节。after_loss 在未收到有效告警就中断时，将依赖关闭定界的响应限制为不完整或拒绝。这里检查接收投影，实际关闭操作另须满足 HFH1CoverageLifecycle 的 ClientShutdown 或 ServerShutdown。外部传输层仍须提供可写性。不能从投影中出现写事件推断损坏的连接能继续使用。

[HFH1MimeDate](../theories/HFH1MimeDate.v) 补充[附录 B](https://www.rfc-editor.org/rfc/rfc9112.html#appendix-B)。跨协议接收时优先使用 incoming_at。外部协议提供源日期到 UTC 民用时间的转换和 MIME 传输解码。保留旧日期时以完整接收时刻检查读回值。改写日期时生成 IMF-fixdate。旧 incoming 仅以年份解释日期，在五十年边界不能独立决定转发。exporting 将导出转换与 MIME 声明相连，外部严格环境提供符合性判断与可行性条件。即使未声明 MIME-Version，在可行时也要满足目标 MIME 要求。
