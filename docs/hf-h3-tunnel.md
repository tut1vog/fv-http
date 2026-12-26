# HTTP/3 CONNECT 成功后的帧处理

本文记录 [跨版本复核](hf-review-translation.md) 第 2 项的修复。适用于 RFC 9114 §4.1、§4.4 的经典 CONNECT。

[HFH3Frames](../theories/HFH3Frames.v) 通过已保存的初始字段段和方向识别阶段。Reply 的请求方法为 CONNECT 且最终字段段有唯一、语法正确的 2xx 状态码时，switched 为真。switch_valid 证明满足 response_control 的 2xx 会触发这一判断。扫描负责事件次序，完整握手仍要求对解码后的字段、请求和响应分别做语义校验。实现发现头部自身无效时须处理该错误，不能仅凭扫描阶段建立隧道。

| 后续事件 | 普通响应或失败的 CONNECT | 成功的 CONNECT |
|---|---|---|
| DATA | 按消息数据处理，尾部之后禁止 | 作为隧道字节 |
| HEADERS | 可进入尾部检查 | H3_FRAME_UNEXPECTED |
| 已独立校验的 PUSH_PROMISE | 在请求流响应方向可忽略其对消息组装的影响 | H3_FRAME_UNEXPECTED |
| 未识别帧 | 忽略 | 忽略 |
| 已识别扩展 | 依该扩展对当前普通 HTTP 位置的许可 | 须明确允许用于隧道 |

Extension 的两个布尔值来自扩展规约、协商状态和帧位置。受识别但未获许可的扩展不得归为 Unknown。所有 H3_FRAME_UNEXPECTED 均为连接错误。promise_anywhere、second_response 和 no_extra_reply 的普通消息结论增加了未切换前提。

[HFH3Lifecycle](../theories/HFH3Lifecycle.v) 的 as_tunnel 直接投影原始事件。switched_scan 和 projected_bytes 给出 DATA 片段、次序与拼接字节，tunnel_failure 证明切换后扫描失败与投影失败等价。tunnel_handling 把检测结果接到 tunnel_frame_rule。exchange_tunnel 排除在已接受的完整交换中包含非法响应后缀。

握手前缀用 handshake 校验同一 QUIC 请求流上的请求和成功响应。connected_exchange 将其与双向事件、TCP 两个方向的字节连接。请求方向切换后的 DATA 独立于 CONNECT 的 HTTP 请求内容。connected_reply 证明在响应前缀后追加实际隧道输入仍满足 exchange。after_connect 从同一已建立阶段分别检查两个方向，both_directions 证明任一方向上的违规都会触发隧道帧规则。传输层仍需提供实际事件所属流、握手前后分界与终止事件，QPACK 和推送标识符检查仍由相应层负责。

[HFH3TunnelEx](../theories/HFH3TunnelEx.v) 包含完整握手及双向传输见证，比较普通响应、失败 CONNECT、成功前后的 PUSH_PROMISE、成功后的 HEADERS、未知帧与两种扩展许可。
