# HTTP/1.1 消息、封装和协议边界

[章节索引](../evidence/hf/h1-detail-links.tsv)覆盖 RFC 9112 的 70 个实质性章节。配合[收发约束](hf-h1-coverage.md)和[请求流入口](hf-ingress.md)阅读。首部材料、目录、关键词解释、致谢、索引与作者信息不改变协议行为。

## 消息语法和读取

按照字节读取。严格消息由一行起始行、零或多行字段、一个空行及按定界规则识别的消息体组成。起始行、字段行和空行均以 CR LF 终止。消息体语法允许任意字节串，不能据此确定读多少字节。

[HFH1DetailEnvelope](../theories/HFH1DetailEnvelope.v) 的 start 使用请求行或状态行语法。请求行依次是区分大小写的方法 token、空格、请求目标、空格和版本。版本由大写 HTTP、斜杠、主版本的一位十进制数、句点和次版本的一位十进制数组成。状态行使用版本、空格、三位十进制状态码、空格和可省略的原因短语。短语为空也保留前面的空格。字段行的名称是大小写无关 token，紧跟冒号和可带两侧空白的字段值。解析去掉首尾空格和水平制表符。宽松接收的选项与生成语法分开。不得将宽松接受解释为允许重新生成同样的非规范消息。

[HFH1Detail](../theories/HFH1Detail.v) 中 FramedRequest 对所有方法使用 Body。framed_core 是可执行的成功解析入口。运行预算取输入长度加一即可使用 core_complete。若某 Profile 接受，解析结果有相同未读后缀与 req_sim 等价请求。core_sound 给出反向保证。等价允许处理旧式折行时空格数量不同。request_one_cut 限于同时被这些语法配置接受的输入。它不保证任意实现和任意版本转换都同意边界，也没有对拒绝原因作唯一性要求。

请求编码、传输完成与请求内容分别判断。CONNECT 没有请求内容，最终 chunked 仍可能消耗终结字节。必须在分帧、移除传输编码后判断方法语义。NoConnectContent 只适用于数据已经完全解码的请求。其余情况使用 decoded_method 并提供真实的传输解码关系。chunked_consumes 说明旧 CONNECT 特例无法消费非空的分块定界。普通方法用 other_method 转换到原有 Req。连接级兼容条件见 HFIngress.common。

## 解码和字段处理

[HFH1DetailTransfer](../theories/HFH1DetailTransfer.v) 的 dechunk 用 Chunked 读取正长度块、零长度终结块和尾部。允许不同的十六进制字面拼写、扩展及任意分段到达。以解块后的数据长度作为内部计数，保留前面的编码及原有顺序。旧 Content-Length 和 Transfer-Encoding 从普通字段中移出。若还存在传输编码，继续按相反顺序解码。转发时根据目标消息重新选择定界，不能把内部计数与 Transfer-Encoding 一起作为输出长度。

尾部字段按 HFTrailer.TrailerUse 处理。可以独立保留、按已知且明确定义的方式合并或丢弃。order_preserved 证明分开保留的同名尾部值是原来值序列的子序列。roundtrip 覆盖任意块列表、符合生成要求的尾部和任意后缀。

传输编码名称忽略大小写。表内的 compress 指 UNIX compress，deflate 指 zlib 封装的 deflate，gzip 使用 GZIP 格式。x-compress 和 x-gzip 是弃用别名。trailers 保留给 TE 协商。编码规范、解码器和扩展参数含义属于显式外部输入。永久字段包含保留的 Close、MIME-Version 和 Transfer-Encoding。HTTP/1.1 的 ALPN 标识精确为小写 http/1.1 的八个字节。

## 消息作为数据

- message/http 封装单个请求或响应，受 MIME 对该类消息的行长及编码限制。编码限 7bit、8bit、binary。允许为满足行长限制使用旧式字段折行，消费时将每处折行替换为至少一个空格。consume_tail 先依据实际头部决定分帧种类，只有分块尾部会额外执行字段展开。块内数据及普通内容不做折行替换。
- application/http 使用二进制格式，封装一条或多条同方向消息，不能混合请求和响应。sequence 逐条验证边界，只有最后一条响应可依赖封装结束定界。响应需要相应请求方法来判断长度。邮件传输时要使用适用于目标邮件系统的传输编码。
- 两种类型都可指定 version 与 msgtype，后者取 request 或 response。缺省时由起始行确定。显式声明必须与消息一致。参数解析使用通用媒体类型规则。封装中的实际 MIME 行长、编码可行性、Content-Transfer-Encoding 与外层媒体参数解释需由相应规范和传输环境提供。

[HFH1DetailMime](../theories/HFH1DetailMime.v) 覆盖严格 MIME 网关。HTTP 自身不具备完整 MIME 约束。声明 MIME-Version 时只出现一次并意味着对应版本的完整符合性。导出到 MIME 前先移去 HTTP 传输编码。Content-Encoding 可以解码或通过合适的媒体类型变化表达。对文本在识别字符集并恢复换行后，通常转成 CR LF。canonical 对采用 CR 和 LF 字节表示换行的文本给出算法，normalizes 及 idempotent 证明结果规范且再次转换不变。字节发生改变时不能假定原内容校验仍成立。

目标协议要求安全传输，适当的编码能提高可靠性时宜转换并加标识。反向进入 HTTP 时移除 MIME 的 Content-Transfer-Encoding，并按该编码恢复数据。必要时把原日期改写成表示同一时刻的 HTTP 日期。通过 HTTP 携带的 MHTML 本身仍遵循 MHTML 的行长、折行和规范化规则。传输时不能把内容里的 MIME 字段当作 HTTP 消息头部。

## 连接与保护

[HFH1DetailTransport](../theories/HFH1DetailTransport.v) 描述每个 HTTP 连接对应一个底层连接和一个对端。传输分段可以变化，两方向的数据按序交付。成功交付保留全部字节，失败可能只收到前缀。客户端配置、目标 URI 和代理选择决定实际连接方式。建立和调度具体传输通道由外部实现提供。连接上限是按对端配置的策略，协议不指定固定数字。关闭后恢复使用 HFClient.MayRetry、History 及流水线恢复规则，不能假设未答复的请求都没有执行过。

HTTP 字节定界能发现一部分截断，不能单独提供保密性、内容完整性或对端认证。HTTPS 把这些责任交给已配置并经验证的连接。TLS 结束时须另检完整性，尤其是依赖关闭定界的消息。对敏感信息提示内容残缺、过期或损坏属于应用策略。生成字段行时 field_without_breaks 证明语法内不会出现原始回车换行。用于边界一致性的结论仅适用于相应读取关系及前提。

采用按名称区分虚拟主机的服务器宜禁用 HTTP/0.9。HTTP/1.0 的 Keep-Alive 是兼容机制。客户端宜避免 Proxy-Connection，经过代理时不宜使用旧式 keep-alive 协商。直接使用时监测挂起并在出现问题后停止协商。以上建议与 HTTP/1.1 的持久连接、代理接收旧客户端请求时的强制约束分别检查。

[可编译示例](../theories/HFH1DetailEx.v)从真实序列化的请求出发，检查一次读取、两条请求的同向封装、单条 MIME 封装、空分块内容及双向传输分段。没有用这些局部见证替代独立实现、拒绝路径或并发转发的整体验证。
