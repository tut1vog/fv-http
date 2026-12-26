# 跨版本经典 CONNECT

[HFTranslateTunnel](../theories/HFTranslateTunnel.v) 组合了三个版本的消息边界、目标地址和盲转发。下游和上游的流号相互独立。适用范围是同一目标的两跳经典 CONNECT，代理在已归属的两次握手之间转发。重定向、扩展 CONNECT、协议升级、身份和私有路由需要各自的许可。

## 哪些字节属于请求

| 接收协议 | 定界入口 | 特殊处理 |
| --- | --- | --- |
| H1 | HFIngressSwitch.complete | 依 [RFC 9112 §6.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3) 先读完请求，再核对传输解码后内容为空。成功响应的长度例外不能套到请求。 |
| H2 | HFH2Message.request_end、HFH2Tunnel.established | [RFC 9113 §8.5](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.5) 的请求首部已足以进入握手。流仍可继续传送 DATA。 |
| H3 | HFH3Message.request_size、HFH3Lifecycle.handshake | [RFC 9114 §4.4](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.4) 把 DATA 归给隧道。已切换的流收到未经许可的已知帧需按连接错误处理。 |

[RFC 9110 §9.3.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.6) 规定 CONNECT 请求没有内容。H2 与 H3 的普通长度比较仅适用于有相应内容语义的消息，见 [RFC 9113 §8.1.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.1.1) 及 [RFC 9114 §4.1.2](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1.2)。incoming 给出接收方一种成功解释长度的条件。nonzero_not_body 证明非零十进制值可以通过这一层，隧道 DATA 无需凑足或服从该值。应用仍可拒绝请求。发送端另按 ua_length 和 response_length 检查。成功响应禁发长度和传输编码，客户端须忽略收到的这些字段。转发时还须执行字段检查，不能转发已知错误的长度。

## 如何组合

ready 将目标与该跳的握手绑定。routed 将上游的成功作为下游建立连接的依据。same_target 要求最后一跳实际存在外部连接且目标端口有效。pending 展示暂存的实现选择，未成功时不向目标交付。它不授予客户端提前发送的许可，也没有规定唯一的缓冲上限、超时或 FIN 时刻。

relay 将两个方向四条输入输出投影到同一 TRun。transparent 证明每次已发送的字节均是来源字节的有序前缀。after_detection 在检测到关闭后要求排空对应未交付字节或记录发送失败。单方向 FIN 与检测到整个连接关闭是分开的观察。H2 流管理、H3 重置和真实传输层的关闭义务仍需单独满足。

[九种配对见证](../theories/HFTranslateTunnelEx.v)固定一个合法目标，允许双向任意字节，覆盖三种下游和三种上游的组合。见证证明握手和数据边界可组合。字段转发、流调度、外部接通和来源映射仍需额外证据。[独立实现实验](../experiments/hf-viii/handoff/README.md)单独测试了这些行为的有限子集。
