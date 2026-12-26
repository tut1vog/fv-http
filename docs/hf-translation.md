# HF-M1 跨版本转换

本批覆盖普通 HTTP(S) 消息在 HTTP/1.1、HTTP/2、HTTP/3 之间转换时的目标、字段和内容。将一个版本已验证的输入转换成候选输出后，仍要按目标版本重新检查。以下定理分别说明可保留的语义和所需条件，未把某个实现的策略当成唯一选择。

## 请求目标

[HFTranslateTarget](../theories/HFTranslateTarget.v) 使用 HFTargetUri.target_of 从来源连接和请求恢复 URI。绝对形式自带的 authority 优先于 Host。按目标 URI 生成控制字段，去掉用户信息和片段。本组定理使用不含用户信息的输入。空路径补斜线，保留查询部分，整台服务器的 OPTIONS 与针对根资源的 OPTIONS 加以区分。

- 转往 HTTP/2 时，普通 HTTP(S) 请求的 :authority 由恢复后的目标提供。转往 HTTP/3 时，来自 HTTP/1.1 的方法特有形式要求省略 :authority，整台服务器的 OPTIONS 由 Host 提供必需的信息。见 [RFC 9113 §8.3.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.3.1) 和 [RFC 9114 §4.3.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.3.1)。
- 返回 HTTP/1.1 时，towards_origin 在已有字段已移除 Host 的前提下生成唯一 Host。made_origin 证明输出满足 Sends。one_roundtrip 假定发往源站的连接提供正确方案，从接收端重新解析出等价目标，且整台服务器的 OPTIONS 与普通 OPTIONS 之别保留。
- projected 描述一组保留原目标的字段约束。改变请求目标、经典和扩展 CONNECT、非 HTTP(S) 方案要分别处理。直接生成的 HTTP/3 请求与来自 HTTP/1.1 的转换也须区分。

## 字段和长度

[HFTranslateFields](../theories/HFTranslateFields.v) 分开处理保留字段和本跳生成字段。converted 删除逐跳字段、Connection 点名字段、旧长度和调用者指定的本地字段，剩下的名称转为小写。ordered_values 保证每个保留名称的值序列及重复次数不变。h2_removed 和 h3_removed 接入两种版本的清理要求。实际通过代理时还须补充自己的 Via、处理代理身份验证和剩余字段，不能把投影当成完整消息。见 [RFC 9110 §7.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.6)、[RFC 9113 §8.2.2](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.2.2) 和 [RFC 9114 §4.2](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.2)。

[HFLengthPolicy](../theories/HFLengthPolicy.v) 按 [RFC 9110 §8.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.6) 和 [RFC 9112 §6.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.2) 分开描述以下判断。

1. 方法语义是否赋予正文意义、是否预期正文、内容大小在发送头部时是否已知，均为调用者提供的事实。偏离建议要有适用理由。发送 Transfer-Encoding 与发送长度字段互斥。
2. 1xx、204、CONNECT 成功时禁止发送长度。HEAD 和 304 的长度若给出，须对应假设的 GET 或无条件 200 响应。该假设值由应用提供。禁止发送的情形优先。
3. convert 给出有上界实现的一种语义。超过上界单独报告，no_wrap 证明返回的实际数值没有截断。实现仍需采用逐位有界检查或任意精度算术。
4. 已知错误的长度不能继续转发。相同数值的重复列表可拒绝，也可用一个十进制值替换。wrong 只记录发送当时已知的事实。流式处理还需核对发现错误之后是否停止继续转发。

## 数据与消息边界

[HFTranslateContent](../theories/HFTranslateContent.v) 证明两种多路协议对有效长度的数值解释一致。payload_bytes 从 HTTP/2 事件中按序拼接 DATA，排除所有字段块。check_agrees 以拼接后字节相同为前提，允许两侧任意重新分段。response_agrees 单列无内容和隧道的适用边界。

h2_as_h3 和 h2_reply_as_h3 要求目标端通过字段及尾字段检查。原长度要么缺省，要么具备合法数值解释。HTTP/2 的 check_length 在没有可解释值时不能单独用来证明可转发。反方向 chunks 给出一种以空 DATA 和 END_STREAM 收尾的构造，chunks_bytes 证明不会多出内容字节。export_agrees 证明拆行 Cookie 输出给 HTTP/1.1 或应用时的合并结果相同。参见 [RFC 9113 §8](https://www.rfc-editor.org/rfc/rfc9113.html#section-8) 和 [RFC 9114 §4](https://www.rfc-editor.org/rfc/rfc9114.html#section-4)。

[HFTranslateEx](../theories/HFTranslateEx.v) 中 direct_route 连接 HTTPS 目标、HTTP/2 控制字段和 HTTP/1.1 解析。to_three 与 back_to_two 分别核对两个方向，h1_answer 将相同的内容重新序列化为 HTTP/1.1，严格解析时任意后继字节都原样保留。其余例子覆盖查询、OPTIONS、逐跳删除与同值重复长度。各例均为消息投影，未证明三条具有同时序和路由配置的完整连接端到端等价。

## 尚待组合

多路到单路的调度、字段分组合并的逐字段许可、错误和中止的跨版本传播、流式长度核对、CONNECT 隧道及压缩状态仍需同一运行上的组合证明。仅凭其中任一定理不能判定整个转换合规。
