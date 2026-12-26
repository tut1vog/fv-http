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

## 多路响应回到同一 HTTP/1.1 连接

[HFTranslateQueue](../theories/HFTranslateQueue.v) 对应 [RFC 9112 §9.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.2)。队列依下游请求顺序登记，每项分别绑定方法和由协议、连接代次及流号组成的键。bind 表示分配，不决定上游请求的实际发送顺序。arrive 可按任意顺序记录已完成的上游结果。release 只消耗队首。失败后可以停在未完成状态，产生本地响应则另需错误策略，不能跳过失败项而用下一个结果顶替。

* unique_channels 和 one_result 分别证明流不会被跨请求复用以及每条流至多有一个终局记录。provenance 对输出逐项给出同一键的失败和本地决策，或通过 HTTP/2 或 HTTP/3 消息判断的原始状态码与内容。
* ordered_read 证明完整串行化的响应可以按各自的方法逐条解析，任意后缀均保留。[两个请求的见证](../theories/HFTranslateQueueEx.v)中 HTTP/3 流 0 的 xy 先到，HTTP/2 流 1 的 ab 后到。前一时刻不能交付队首。两者均到达后，下游依次读到 ab 和 xy。
* 此投影只约束身份转发的普通、可持续定界的最终响应。terminal 需要外部运行提供流与结果的关联。它没有把上游所有帧、重试、本地响应策略和下游全部请求的目标校验封装成一次连接运行。

## 不可索引标记

[HFTranslateMarks](../theories/HFTranslateMarks.v) 在过滤逐跳字段并转为小写时保留每次出现的独立标记。covers 要求保留部分逐项对应，不能用空映射略过保密义务。same_projection 与 complete 核对字段投影，to_hpack 与 to_qpack 核对目的端的编码形式，can_copy 给出全字面量 QPACK 的可行构造。即使名称和值完全相同，把两个出现位置的标记交换也可能违规。此处只处理一对一复制。合并、拆分和重新生成的字段还须单独检查。

## 尚待组合

仍需把字段分组许可、错误和中止、流式长度核对、隧道、压缩状态及各跳生命周期绑定到同一运行。仅凭其中任一定理不能判定整个转换合规。

## 尾部字段

[HFTranslateTrailers](../theories/HFTranslateTrailers.v) 分开处理下游意愿、原字段转发授权和新字段生成。Connection 指定的名字从两个区段移除，保留字段保持同名顺序。未知字段不得无依据地合并到首部。授权、字段定义和目标协议校验需由调用方提供。完整响应还受 [204](https://www.rfc-editor.org/rfc/rfc9110.html#section-15.3.5) 与 [304](https://www.rfc-editor.org/rfc/rfc9110.html#section-15.4.5) 约束。HFH2Message.trailer_free 和 HFH3Message.valid_end 排除这两个状态下的尾部区段，包括空尾部。零长度 DATA 的内容长度为零，不能据此推断允许发送尾部。

[经典 CONNECT](hf-translate-tunnel.md)将三种握手的请求边界和隧道数据接到同一转发关系。

## 已知尾部列表的重写与保留

[HFTrailerRelay](../theories/HFTrailerRelay.v)补充 HFTranslateTrailers.transfer 的逐行复制规则。实现可以先用 ClearHop 清除本跳指定的字段，再按 TrailerUse 保留、丢弃或依定义合并。relay 另检查本跳实际生成的头部和尾部。一般头部改写和目标协议的完整分帧仍需各自的约束。definitions 要求许可发送且可重复的尾部字段有列表定义。spelling 要求新值满足调用方提供的字段文法。列表重写还要保持有序成员，不能凭空添加字段。normalize_token_line 处理令牌列表允许的空成员和空白。

转发响应时用 relay_response，req 取代理向上游发出的请求。willing 要求下游都愿意接收。accepted 分开描述完整保留和应用处理。promised_members 证明有承诺时不可合并的字段保留全部成员。no_silent_loss 排除一边声明 TE trailers 一边过滤仍有成员的该类字段。没有这项承诺时仍允许丢弃，明确具备合并定义的字段仍可依定义合并。参见[独立复验](../experiments/hf-viii/streams/assessment.md#trailer-fields)。

## 上游关闭与应答槽位

[HFDrainQueue](../theories/HFDrainQueue.v) 保留通知对应的版本和连接。HTTP/2 的 Last 是仍可能处理的最后一个流号，HTTP/3 的 First 是排除的第一个请求流号。同一数值不能直接跨版本复用。assigned 只描述复验采用的连续编号。一般的 excludes 以实际 key 为准，允许跳过流号或使用多条上游连接。

truthful 把对端通知与实际处理及应用分派关联。not_handled 排除界外请求的处理，isolated 保证另一连接上的同号流不受影响。收窄边界时 refusal_persists 保留此前的排除结论。对未重试的 HTTP/1.1 下游队列，consistent 要求完成的源站响应有处理事实。excluded_release 证明界外请求一旦从该队列释放，只能使用经过定界检查的本地失败响应。它不要求立即释放、不指定状态码，也不禁止其他策略另建连接重试。参见[在途请求复验](../experiments/hf-viii/streams/assessment.md#orderly-drain)。
