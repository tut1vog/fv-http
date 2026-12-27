# HF 维护记录

HF 于 2026-12-26 闭合，之后只做定向维护，条件见[最终批准](hf-acceptance.md#最终批准)。本文件按编号记录每次维护核对了什么、改了什么。

## HF-MAINT-01：异常分帧的处置写入角色入口清单

[角色入口清单](hf-role-entry.md) 1.1 节原来没有列出异常分帧消息处理完之后的处置义务，只有[角色处理路径](hf-role-composition.md)写到。只按清单组合入口的实现者会漏掉 RFC 9112 §6.1 的要求：带 Transfer-Encoding 的 HTTP/1.0 消息处理完就要关闭连接，没有正文的响应也不例外。

清单现在列出 `HFH1Receive.after_request`、`HFH1Receive.after_response`、`HFH1Receive.record_end` 和 `HFH1DuplexPolicy.processed`，并说明 `HFClientRead.MayKeep` 与 `HFClientConn.KRun` 单独使用时为什么不够。

## HF-MAINT-02：REF 独立审查与 HF-M2 的对应

可执行参考实现分支 `ref/http11` 的三份审查记录（`ref/AUDIT-READ.md`、`ref/AUDIT-SEND.md`、`ref/AUDIT-MUX.md`，提交 `c070198a`）把一部分问题归因于 HF。该分支从 `d8b56b34` 分出，早于 PR #725，审查对照的是旧定义。下面逐项对照最终的 HF-M2。

结论：**没有发现 HF-M2 缺失或错误表达 RFC 的强制义务**，不需要重开 HF。有四处是角色入口清单没有指明已有的定义，已在本次补入，表中标为“清单补充”。

### 归因于 HF 的问题

| 审查编号 | 审查指出的问题 | HF-M2 中的对应 | 分类 |
| --- | --- | --- | --- |
| READ-04 | 无正文的 HTTP/1.0 响应带 Transfer-Encoding 时仍可复用连接 | `HFH1Receive.after_response`、`HFH1DuplexPolicy.processed`、`HFH1DuplexPolicy.fault_blocks_reuse` | 已处理，清单补充 |
| READ-05 | CONNECT 请求的边界取决于方法 | `HFH1Detail.FramedRequest` 对所有方法使用同一个 `Body`，判定入口为 `HFIngressDecision.decision`。旧特例只在 `HFIngress.compatible` 的范围内与它等价 | 已处理 |
| REF-HF-01 | 发出 100 之后正文出错，似乎无法再回答 | `HFServerConn.SStep` 的 `W_early` 可以再次使用，审查复验时已撤回 | 已处理 |
| REF-HF-02 | 读到一半的请求似乎要预知后面的正文 | 只要求存在一个补全作见证，审查判为无缺陷 | 不是缺陷 |
| SEND C2 | CONNECT 的 Host 没有与目标关联 | `HFH1CoverageWire.HostFrom` 要求 Host 等于原 URI 权威部分去掉 userinfo，`HFH1SyntaxReview.tunnel_valid` 给出带端口的目标 | 已处理，清单补充 |
| SEND C5 | 没有内容时仍可发送 Content-Length | `HFLengthPolicy.ua_length`，这是 SHOULD NOT | 已处理，清单补充 |
| SEND S6 | OPTIONS 的成功响应在建议级必须带 Allow | `HFMethod.Answers` 的 `A_options` 只在 `Should` 级对非星号目标有此要求。RFC 9110 §9.3.7 以 Allow 作为应发送字段的例子，HF 取较强的读法，`Must` 级不受影响 | 建议级的解释选择 |
| SEND S7 | `HFStatus.Explained` 只检查正文非空 | `HFAgent.Explains` 要求解释能读出错误情形与是否暂时。上传是否过大是应用事实，由外部提供 | 已处理 |
| SEND B4 | 切换协议时没有要求新协议能履行原请求 | `HFRenegotiate.accepted` 包含 `HFRenegotiate.continuation` | 已处理，清单补充 |
| SEND B5 | CONNECT 成功时没有要求目的端已经连通 | `HFDirectTunnel.success` 与 `HFDirectTunnel.connected` | 已处理 |
| MUX-02 | `:80` 这样的空主机能通过语法检查 | HTTP/1.1 由 `HFTargetUri.target_of` 按没有给出权威处理，HTTP/2 与 HTTP/3 的 `HFWebTarget.web_authority` 要求主机非空，URI 一侧由 `HFResource.HttpUri` 排除 | 已处理 |

### 审查归因于实现的问题

这些问题在旧基线上就有对应的规约，审查也没有要求修改 HF。列出 HF-M2 的入口，供 REF 迁移时直接使用。

| 审查编号 | 内容 | 使用的入口 |
| --- | --- | --- |
| READ-03、SEND S2、MUX-01 | 明文连接上的 https 目标 | `HFTargetUri.target_of`、`HFFieldPolicyRoute.OriginAdmission` |
| READ-06 | 不支持的传输编码 | `HFH1TransferEnd.unfamiliar` |
| SEND C1、C3、C4、C6、C7 | 直连目标形式、TRACE 与 OPTIONS 的内容、空的 Expect、流水线节奏、内容支持依据 | `HFTargetUri.Sends`、`HFClientStream.duties`、`HFPipe.Pace` |
| SEND S1、B1、B2 | 分块的版本前提与尾部字段 | `HFSend.RspFraming`、`HFClientStream.outgoing`、`HFTrailer.TrailerGen` |
| SEND S3、S4、S5、B3 | 条件请求、Date、方法语义、内容编码 | `HFExchange.Exchange`、`HFGenerate.OriginDate`、`HFRepr.EncodingSent` |
| MUX-03、MUX-04、MUX-05 | 代理的 Expect、下游复用、时钟 | `HFProxyRun.ProxyDue`、`HFPersist.proxy_10_closes`、`HFGenerate.OriginDate` |

### 实现策略与协议要求的区别

`ref/http11` 新增的 `HFEndpointRead` 比 HF-M2 更保守，不能当作所有实现的义务：

- 它只放行没有长度字段，或长度写成单个 `0` 的 CONNECT 请求。HF-M2 接受任何数值为零的合法写法，长度非零时按普通规则读取内容。
- 它把其他带分帧字段的 CONNECT 请求一律拒绝并关闭。拒绝是允许的选择，不是要求。
- 它的 `Suspect` 除了带 Transfer-Encoding 的 HTTP/1.0 响应，还包括同时带 Transfer-Encoding 与 Content-Length 的响应，两种情况都要求关闭或切换。前一种是 RFC 9112 §6.1 对收到方的强制要求，后一种在 RFC 里只对服务器收到的请求强制关闭连接，对响应只说应当按错误处理。

## HF-MAINT-03：状态码范围由哪个入口检查

HS 的评审意见 HS-F235 问：`Response.status_code` 允许低于 100 的三位数，HF 是否遗漏了状态码范围。审查结论是**没有遗漏，定义不改**。

- **语法和接收一侧有意放宽。** RFC 9112 §4 的语法就是三位数字。RFC 9110 §15 建议客户端把 100 至 599 以外的状态码按 5xx 处理，`HFStatus.recv_class` 与此一致。
- **发送一侧由角色入口限定。** `HFIngressTransaction.session` 要求普通最终响应在 200 至 599 之间，`HFReceive.exchange_final` 对源站证明了同样的范围。依据是 RFC 9110 §15：范围以外的值无效，每个请求只有一个最终响应，它的状态码属于 1xx 以外的类别。
- **连接层单独使用时不查范围。** `HFServerConn.SRun` 接受 042 和 700 这样的最终响应。只用连接层定义执行域的研究，需要把范围写成显式前提。清单 1.5 节已补入这一条。
