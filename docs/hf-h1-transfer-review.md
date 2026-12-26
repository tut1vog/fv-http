# HTTP/1.1 传输编码建议与发送约束

[HFH1TransferReview](../theories/HFH1TransferReview.v) 补充 [RFC 9112 第 7 节](https://www.rfc-editor.org/rfc/rfc9112.html#section-7) 的四项审查。下表中的建议由 `Should` 层启用。`Must` 层仍保留强制约束，并允许偏离这些建议。

| 条款 | 证明 | 适用范围 |
| --- | --- | --- |
| §7 | `transfer_name_listed` | `NamesListed` 要求 Transfer-Encoding 每个条目的规范化名称在给定注册表中。接收未登记的名称并不自动构成语法错误。 |
| §7.1.1 | `chunked_measure`、`request_measure`、`over_limit` | 已分帧的分块请求按全部块扩展的总字节数检查服务限额。超限时应选择服务认为适当的 4xx。 |
| §7.3 | `avoids_program_name` | `NewCoding` 复用原有注册条件，建议未来的编码名称避开程序名。名称分类和登记情况由外部提供。 |
| §7.4 第 2 段 | `te_excludes_chunked` | 对所有层级的 `HFClient.ClientReq`，TE 的编码名称不得含 chunked。证明由 `client_ok` 导出，比较前提取名称并转为小写，带参数也不能绕过。 |

## 扩展长度的边界

`Measured` 记录每个大小行中十六进制数之后的扩展，包括空白、分号和参数。普通块只累加扩展长度，按块大小跨过数据和 CRLF。零块的扩展也计入，尾部字段和后续消息均排除。`measurement_exact` 证明计算值与该关系的累计值一致。`request_measure` 从原有请求解析取得首部后的输入，并保留请求体、尾部字段及未消费字节。

例如，大小行为 `1;a` 和 `00;b` 时，扩展各占两个字节，总长为四。限额为四时无需因扩展长度而拒绝，限额为三时触发建议。`at_or_below` 不限制其他原因产生的响应。`extension_advice_optional` 和 `advice_optional` 保留偏离建议的选择。

`ExtensionPolicy` 是可叠加的服务约束。限额是否合理、哪个 4xx 适用由服务决定。证明针对成功分帧的请求，不保证在收到超限前缀时立即中断读取，也不改变原有解析器对畸形或未完成输入的处理。

[HFH1CodingRegistry](../theories/HFH1CodingRegistry.v) 将登记项与外部 IETF Review 的批准和用途认定绑定。registered 约束新名称。announced 在 Transfer-Encoding 和 TE 中按小写名称核对登记，排除 trailers 协商标记。implicit_chunked 同时证明发送的 TE 不列出 chunked，而接收能力判断始终包括它。

## 发送结束与接收前缀

[HFH1TransferEnd](../theories/HFH1TransferEnd.v) 把预知长度、实际内容、发送编码项和终止动作联系起来。压缩及扩展变换按条目顺序消费完整参数，最终分块可携带空或非空尾部；最后一项不是分块时必须关闭。HEAD 或 GET 的 304 所描述的变换来自所选表示对应的无条件 GET，禁止发送编码字段的状态优先。请求同时携带两种定界字段时，定界优先级和建议报错并存。

`complete_line_limit` 将建议级限额应用到已收到的完整大小行。示例分别在尚未收到正长块数据和零块后的空行时计算扩展量。它不规定收到行内第几个字节时必须停止读取。`decoded_all` 证明完整文法判定成立时，增量解码的最大前缀恰是全部数据，不能用该前缀单独判断结束。
