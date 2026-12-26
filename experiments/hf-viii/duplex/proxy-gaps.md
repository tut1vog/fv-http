# C 盲测代理实现记录

初版只据指定 theories 目录中的 Coq 规约，复核时以补发包同名文件覆盖原定义，用 Python 3 的字节串和内存状态实现。未使用 HTTP 库、仓库实现、外部文档或现成测试。以下是实现和解释，未做形式化精化证明。

## 采用的行为

- `down` 接收客户端字节，`up` 接收源站字节。返回列表中的方向表示发往哪端。一个事件代表一次可交给传输层的写入，消息可能分多次写。结束后调用返回空列表。一个对象只服务一对连接。没有可用的重连、时钟、认证策略、缓存或 TLS。
- 按 `Spec.host_ok/effective_authority`、`LastHop.origin_target`、`HFProxy.forward_host/next_target` 处理路由。HTTP/1.1 必须恰有一个语法有效的 Host，即使目标为绝对 URI。绝对目标的 authority 决定实际 Host，空路径补斜线，查询串及转义字节不改动。也接收 origin-form。第一个目标绑定上游，域名忽略大小写、端口以十进制比较，缺省取 80。只支持普通 ASCII 域名，未实现 IP 字面量、用户信息、完整 reg-name、域名解析或自指检测。假设代理不是目标。
- 按 `HFVersion.ReadAs/later_minor`、`HFProxy.ViaOk`，接收 HTTP/1.1 至 1.9，发出 1.1，追加实际接收版本和假名 p。另兼容有限 1.0 输入，绝对目标可无 Host，拒绝带传输编码的正文，1.0 客户端不转发临时响应，保守关闭，见 `HFPersist.kept_req_proxy`、`HFProxy.FA_dropped`。不协商其他主版本。
- 按 `HFProxy.HopOk/HopAuth/FwdReq/FwdResp` 删除 Connection、提名的字段、已知逐跳字段、代理认证相关字段，重新生成 Host、定界、Via 和本跳关闭信号。保留普通字段的顺序和重复值，包括 Authorization、Set-Cookie 和未提名的 Date。取 px_clock 为 None。无 Date 时不补。无转换，丢弃两侧 trailers（`HFProxy.no_trailers_ok`），把 Trailer 声明列为配置过滤项，以免预告不会再发的字段。
- `HFIngressExpect.allowed/paid`、`HFProxy.FwdAll` 允许立即转发头部。收到完整请求头就送上游，包括 Expect。无需等 100 即可转发客户端送来的正文，不自行生成 100。100、103 等按队首先后转发，不消费请求。其他期望返回 417。终答头到达时若对应上传未完，停止上行，完整转发终答并告知关闭，绝不把未读正文当下个请求。见 `HFIngressExpect.final_once`、`HFH1CoverageLifecycle.CloseHint/ReuseAfterBody`。
- 按 `HFClientConn.KStep`、`HFPipe.Pace`、`HFH1CoverageLifecycle.PipelineInbound/RelayRecovery`，GET/HEAD 可流水转发，已发 POST 的终答前缓冲后续请求。只有已上送的请求能认领响应，同一批上游字节先按原队列全部处理，再解锁后续请求。无主数据报错关闭，不自动重试。后继请求本地出错时等在先请求完成后才发该错误。Connection: close 所在请求之后的输入不再处理。
- `Spec.Framing/InvalidCL/TeNotFinal` 和 `Grammar.chunk_ext` 指导定界。相同数值的多个长度归一，矛盾值、请求混合定界或非末位 chunked 拒绝。仅实现单一 chunked，未知前置编码选择 501。上传按原非零块大小重写十六进制长度，去掉扩展，验证块分隔和尾字段后才写终止块。响应缓冲到完整再去块、重建 Content-Length。依据 `Response.RBody/no_body`、`RSer.no_cl`、`HFStatus.Framed`，HEAD、1xx、204、304 不取正文，HEAD/304 可保留单个合法长度，205 不许非空正文。只有 fin 能完成关闭定界响应，lost 不可，见 `HFClientRead.finished`。
- `HFH1CoverageSyntax.StripColon/OnFold`、`Response.strict_px` 要求处理响应字段冒号前的空白，故删除它。请求同类情况返回 400。拒绝折行和裸 LF。依据 `HFIngressResponse.disposition`，不可恢复的上游长度错误返回 502 并关闭。按 `HFStatus.Required/ErrorFields` 检查 303、401、405 的必备字段，不能保留时返回 502。拒绝 101 和无法在本跳提供必备字段的 407、426。

## 规约接口和未决问题

1. 补发的 `HFProxy.Own/HopOk` 已解除初版关于分块上传的疑问。新字段值必须等于本跳生成值。若 px_own 对 Transfer-Encoding 为真且 px_gen 为单项 chunked，允许以 Connection 提名，也允许省略提名，见 `HFH1DuplexPolicy.reframe/local_chunked/streamed`。本代理保留初版的显式提名，删除来路的逐跳选项后自行生成 `Transfer-Encoding: chunked` 和 `Connection: Transfer-Encoding`。这是允许的选择。补发的 `HFClientStream.outgoing/delivered` 提供了流式发送判据，不必以 `H1Ser.ser_ok` 为唯一出口。另一个字段 `TE` 仍受 `HFH1DuplexPolicy.te_control` 与 `HFClientStream.checks` 约束，若自行生成就要在 Connection 中提名 TE，且不能列出 chunked。本代理删除入站 TE，不另发 TE。
2. 补发的 `HFH1DuplexPolicy.relayed` 联合 `FwdResp` 和 `HFRenegotiate.outcome`。`cannot_strip` 明确排除删掉 Upgrade 后继续转发 426。按 `required_downstream` 和 `HFRenegotiate.header/required_advertised`，若源站提名 Upgrade，转发 426 的代理要为下游自行生成合法的非空 Upgrade，以 Connection 提名，且协议顺序符合本跳偏好。此代理没有本跳升级能力，维持本地 502 和双关闭。502 是代理的失败处置，不属于 relayed，补发定理未指定唯一的失败状态码。407 同样选择本地失败。这里只做字段存在性和部分非空检查，不做完整认证、重定向、方法或表示语义验证。
3. `HFClientRead.ClientTells` 区分 Part 和 BadGateway。实现对未完成的上游响应报告 error，尚有请求等待时选择本地 502，绝不交付残缺正文。对已经交付完整响应后关闭时尚未解决的请求采用通知错误后关闭。两条连接的关闭联动、客户端 fin 后允许发完已收请求的响应、客户端 lost 直接中止，均为本实现的传输策略。没有超时、半关闭写端、背压或事件写入失败反馈。
4. `HFIngressDecision.may_wait/refusal`、`Spec.HeadEarlyBad` 是前缀上的谓词。程序按行、头和块检查，不保证对每个不可延拓的前缀最早拒绝。限制每头、每尾段及行约 64 KiB，十进制有效长度最多 20 位，块长最多 16 位十六进制。超限按一般格式错误处理，未细分 413/414/431。响应体、流水队列和待发输入无总容量限制。没有对所有宽松解析选项、带引号的复杂传输编码列表、非法 Via 成员、恶意提名关键字段、超大数字等证明一致性。
5. 选择拒绝两侧混合定界，虽 `HFH1CoverageTransfer.MixedRequest` 也提供关闭并按编码读取的路径。无正文响应优先于长度字段。只在必须解释正文时解析传输编码，HEAD 等若带非普通编码会丢弃该元数据，未证明满足 `HFProxy.fr_coding`。代理仅在两端普通 HTTP/1.x 范围工作。

## 自测

使用独立内存输入，未落盘测试文件。按每次 1 到 159 字节切分，验证绝对目标和查询串、提名过滤、重复长度、Expect 和连续 103/100、POST 后解锁 HEAD/GET、逐字节分块及引号扩展、二进制正文、尾段丢弃、响应字段冒号空白、多个 Set-Cookie、提前终答停止上传。另测 1.0 和 1.1 至 1.9 的 Via、426/407、缺失必备字段、异常长度、混合定界、截断块、fin/lost 区别、无主后缀、错误响应排队和客户端半关闭。均通过。

初版写完后，评价方告知 426 剥离 Upgrade 和 1.2 拒绝两个现象。仅根据上述包内定义修正并用自写样例复验，未读取评价代码或其他实现。

### 补充复核 HTTP/1.0 的传输编码

评价方指出 HEAD 对应的 1.0 响应带 Transfer-Encoding 时，原实现只关闭，未明确标记故障。`HFH1Receive.old_transfer/after_response/client_fault` 和 `HFH1CoverageTransfer.Faulty10` 同时要求标记和关闭。条件只取决于版本与字段存在性，和 `Response.no_body` 独立。故把检查移到两向头部解析完成时，在无正文分支、逐跳清理和具体编码识别之前执行。用 error 事件标记故障，停止复用、关闭两端并丢弃后缀。上游故障按本代理策略生成本地 502（HEAD 不发正文），不再转发原状态。502 是本实现的处置选择，Faulty10 本身只规定标记和关闭。对请求也按 `HFH1Receive.after_request` 检查。

自测 GET 和 HEAD、100/101/103/199/200/204/304、chunked/空值/gzip、逐字节与整批输入，共 84 组。每组包含 keep-alive 及流水线后缀，均观察到故障事件、502 和双关闭，之后无输出。另验证 1.0 请求带传输编码被拒，1.0 普通定长响应和 1.1 HEAD 带 chunked 后续接 GET 的正常行为均通过。


### 补发后独立复验

组合三种来路字段（无 TE，TE: trailers 且提名 TE，TE: gzip 且同时提名 TE 和 Transfer-Encoding）及整批、逐字节两种输入。六组分块 POST 均在正文前转发 Expect 头，只生成一次本跳分块定界与对应提名，无 TE 或长度字段。收到 100 后上传一块带扩展的数据，去除扩展后正确结束。随后收到带 Connection: Upgrade 和 Upgrade: HTTP/3.0 的 426，均输出错误、本地 502 和双关闭。补发后无须修改代理代码。
