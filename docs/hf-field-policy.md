# HTTP 字段、路由和表示的约束

[追溯表](../evidence/hf/field-policy-links.tsv)补入 RFC 9110 §§5–8 的 106 个关键词位置和 67 个章节位置。列表文法、Upgrade、Content-Length 的既有位置见同期其他追溯表。章节链接是阅读入口，关键词链接表示具体条款的形式化归属。以下定义在相应使用场景叠加，Must 保留不遵守建议的选择，Should 检查建议。

## 接收、归并与时间

* [§5](https://www.rfc-editor.org/rfc/rfc9110.html#section-5) 先定位字段边界，再按 HFField.Takes 去掉两端空白并处理危险控制字节。HFFieldPolicySyntax.SafeTake 限定其他控制字节的保留仅适用于安全上下文。上下文的消费者需证明后续解析不会将它们重新解释为协议分隔符。obs-text 保持不透明。字段名低写后比较。未知头字段默认转发，连接指定或明确配置的例外除外。未识别的头或尾字段建议不参与其他接收方的决策。
* 同名值按接收顺序处理。JoinValues 使用逗号与任选 OWS 归并，调用方还要证明字段定义允许该语义。Set-Cookie 保持逐行。重复生成限制按头与尾的总出现次数检查。超限时服务器回答 4xx，客户端只有在不影响所需语义时才能截断或丢弃。应用请求前必须收齐整个头段。
* SpaceSent 区分 OWS、RWS 与历史兼容的 BWS。SpaceRead 要求解释前删除 BWS，发送时禁止生成。转义对取反斜线后的字节。建议只转义引号字符串中的双引号和反斜线，或注释中的括号和反斜线。
* [§5.6.7](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.7) 发送用 IMF-fixdate，接收另接受 RFC 850 和 asctime。HFFieldPolicyDate.ReadDate 传入完整当前时间，在第 50 个未来年份内再比较月、日、时、分、秒。Conditional.http_date_civil 只有年份参数，无法单独判定这个边界。需要此精度的实现应使用 ReadDate。MissingDate 对有时钟的接收者要求记录接收时间，在缓存或转发前补写 Date。InvalidDate 保留替换无效值的选择。
* [§6](https://www.rfc-editor.org/rfc/rfc9110.html#section-6) 的消息对象由 HFMessage 定义。解析、解释和缓存响应均保留对应请求信息。HFFieldPolicyMeaning.ResponseMeaning 按次序判定 HEAD、204、304、GET 的特定状态和 Content-Location。只在允许有内容的场景使用表示识别结果，先遵守其他状态及 CONNECT 的专门规则。指向其他 URI 的声明需要独立验证。尾字段的许可、预告和归并按 HFTrailer 检查。

## 路由、转发与表示

* [§7](https://www.rfc-editor.org/rfc/rfc9110.html#section-7) 的本地缓存、代理或直达由配置选择。可信网关是源站连接检查的例外。代理的接收步骤先解释 Connection，再按该列表去掉头和尾中的同名字段及 Connection 自身，随后新生成本跳所需字段。HFFieldPolicyRoute.both_sections 证明中间结果中两处都没有原值。Max-Forwards 对 TRACE 和 OPTIONS 在零时就地作答，正值转发时减一并取本地上限。
* 代理双向增加 Via，HTTP 网关在入站请求增加 Via，转发响应时可选。保留收到的协议版本。合并成员时要求协议相同，建议只合并同组织已使用化名的成员。防火墙门户默认建议隐藏内部主机和端口。完全限定主机名不变，路径和查询仅在协议需要时改写。响应 no-transform 禁止内容变换。安全或隐私需要等条件影响受保护字段修改建议。
* [§8](https://www.rfc-editor.org/rfc/rfc9110.html#section-8) 的媒体类型、字符集、语言与编码顺序由 HFMedia、HFMultipart、HFRepr 定义。HFFieldPolicyMeaning.StandardCodings 依赖外部 Unix compress、RFC 1950 的 zlib 封装、RFC 1951 的 DEFLATE 流和 RFC 1952 的 gzip 格式关系。deflate 对应带 zlib 封装的数据。具体编解码器应给出 lossless 证据。语言标签文法依赖 RFC 5646。代理的传输编码变化独立于表示内容编码。
* Content-Location 可辅助处理请求和记录来源，不能直接当表示元数据存储或改变请求含义。TagSections 同时检查头和尾的 ETag。强标签不同是同一资源不同编码字节表示的要求。Last-Modified 的元数据取样尽量靠近生成 Date 的时刻，发送值受消息生成时刻限制。请求中的时间验证器按 DeducedStrong 判断证据是否足够，缓存条目至少差一秒且要有时钟可信依据。HFValidator 的历史证明依赖给定时钟模型。

验证入口为五个 HFFieldPolicy 模块及 scripts/hf-trace.py。字段注册表、应用语义、可信代理、证书覆盖、可用时钟和外部格式关系由实现环境提供。上述局部验证尚不能替代独立实现实验。
