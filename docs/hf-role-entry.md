# HF 最终角色入口清单

本文件规定判定一个实现合规时必须使用的规约入口，对应验收意见 HF-F116。四个角色各回答四个问题：必须组合哪些入口，哪些定义只供局部证明或回归，哪些参数由实现选择，哪些条件由外部环境提供。各入口之间怎样按处理顺序衔接，见[角色处理路径](hf-role-composition.md)。外部依赖的逐项接入要求，见[通用契约](hf-contract-common.md)和[传输契约](hf-contract-transport.md)。

读法约定如下。

- 写成 `模块.名字` 的都是 `theories/` 中的声明。`scripts/hf-entries.py` 从本文件取出全部名字交给 Rocq 核对，`scripts/check-hf.sh` 每次运行都会执行。
- 每个角色先满足第 1 节的公共部分，再满足自己一节。一个部件同时承担几个角色时，各节都适用。代理和网关在上游一侧是客户端，在下游一侧是服务器。带缓存的部件另加第 1.4 节。
- “必须组合”指判定合规时都要检查。没有把它们合成一个统一谓词，单独满足其中一条不能推出整体合规。
- 这些入口的参数须取自同一次执行。连接、流、请求和时刻的对应关系由调用方绑定，规约不会发现张冠李戴的输入。
- 标为“仅局部”的定义没有错误，只是少查了一部分条件，或者固定了某种实现选择。不能把它们单独当作合规判定，也不能因为实现不满足它们就判定违规。

## 1. 各角色共用的逐跳部分

### 1.1 HTTP/1.1

| 用途 | 必须使用的入口 |
| --- | --- |
| 接收请求时的边界与处理 | `HFIngressDecision.decision`、`HFIngressTransaction.session` |
| 长度限制与拒绝 | `HFLimits.RfcRefusalPath` |
| 接收响应与不可恢复的分帧错误 | `HFClientRead.ClientSays`、`HFIngressResponse.fatal_header` |
| 异常分帧消息处理完之后的处置 | 收到请求用 `HFH1Receive.after_request`，收到响应用 `HFH1Receive.after_response`，与客户端连接的衔接用 `HFH1DuplexPolicy.processed` |
| 接收中断或解码失败时的记录与关闭 | `HFH1Receive.record_end` |
| 连接执行 | 客户端一侧 `HFClientConn.KRun`，服务器一侧 `HFServerConn.SRun` |
| 关闭与请求停止 | `HFH1Lifetime.client_lifetime`、`HFH1Lifetime.server_lifetime` |
| 流水线与重试 | `HFPipe.MayProcess`、`HFPipe.Pace`、`HFPipe.RetryPlan` |
| Expect 与提前响应 | 客户端 `HFClientStream.exchange`，服务器 `HFExpectConn.EPath` |

处置一行不能省略。HTTP/1.0 消息带 Transfer-Encoding 时，按 RFC 9112 §6.1 一律视为分帧错误，处理完就关闭连接，HEAD 的响应以及 204、304 这类没有正文的响应也不例外。只看消息边界会漏掉这一条，因为无正文响应的边界不依赖分帧字段。`HFH1DuplexPolicy.fault_blocks_reuse` 证明满足处置条件后，同一连接不会再发出请求。

### 1.2 HTTP/2

| 用途 | 必须使用的入口 |
| --- | --- |
| 建连与前言 | `HFH2StartCompletion.start`、`HFH2EnvelopeTLS.basic`、`HFH2EnvelopeTLS.origin_reuse` |
| 帧序列与流状态 | `HFH2Frames.step`、`HFH2AuditSession.run`、`HFH2AuditSession.session_exchange`，后两项核对客户端一侧观察到的、设置未变的区间，设置变化处要分段 |
| 推送 | 服务器 `HFH2Push.send_promise`，客户端 `HFH2Push.receive_slot`、`HFH2Push.receive`、`HFH2Push.delivery` |
| 发送方流量控制 | **`HFH2DebtHistory.sender_complies`**，这是默认的严格判定，说明见第 6 节 |
| 压缩 | `HFHpackAudit.run`、`HFH2Compression.transition`、`HFHpackLimits.accepts` |
| 字段与消息 | 生成用 `HFH2Fields.send`，接收用 `HFH2Fields.valid` |
| 己方发出 GOAWAY | `HFH2Push.truthful` |
| 早期数据 | 用户代理 `HFH2Early.initiate`，转发者 `HFH2Early.via` |

### 1.3 HTTP/3

| 用途 | 必须使用的入口 |
| --- | --- |
| 选择与复用连接 | `HFH3Session.request_on`、`HFH3Session.established` |
| 控制流与设置 | `HFH3Control.transition`、`HFH3Resumption.compliant`、`HFH3BaseResume.base_ok` |
| 请求与响应 | `HFH3Audit.completed_set`、`HFH3RequestPath.finished_message` |
| 推送 | `HFH3PushChecked.reply`、`HFH3PushChecked.fulfilled`、`HFH3Audit.matched_push` |
| 压缩 | `HFQpackTransit.history`、`HFH3Audit.observed`、`HFH3Audit.trace` |
| 取消、复位与停止 | `HFH3SignalPolicy.immediate`、`HFH3SignalPolicy.reactive`、`HFH3SignalPolicy.resumed` |
| 己方发出 GOAWAY | `HFGoaway.send`、`HFGoaway.history`、`HFH3Session.advance_notice` |
| 早期数据 | `HFH3SessionEarly.early`、`HFH3SessionEarly.permitted`、`HFH3SessionEarly.restart` |

HTTP/2 和 HTTP/3 的连接维持建议共用 `HFMultiplexPolicy.client_advice` 与 `HFMultiplexPolicy.server_advice`。

### 1.4 承担缓存职责时

| 用途 | 必须使用的入口 |
| --- | --- |
| 能否存储、实际怎样保存 | `HFCachePolicyStore.admission`、`HFCacheStorage.storage`、`HFCacheMutation.received` |
| 选择条目与许可复用 | `HFCacheValidate.select`、`HFCachePolicyUse.permission_to_use` |
| 交付 | 未经重新验证的直接复用 `HFCacheReceiptServe.served`，凭 304 取得许可的交付 `HFCacheAudit.serve` |
| 对命中条目计算条件 | `HFCacheAdmission.local_hit` |
| 重新验证与更新 | `HFCacheReceiptGenerate.generating`、`HFCacheValidateUpdate.validation` |
| 写操作后的失效与事件归属 | `HFCacheRangeInvalidation.event`、`HFCacheStatusDelivery.run` |
| 各副本的保留与访问 | `HFCacheDuties.retention` |

### 1.5 共用部分的四项说明

**仅局部或回归使用**

- `HFServerRead.limits` 允许任意输入上的拒绝，是有意的过度近似，判定合规要加 `HFLimits.RfcRefusalPath`。
- `HFClientRead.MayKeep` 对没有正文的响应不检查分帧字段，`HFClientConn.KRun` 因此允许带 Transfer-Encoding 的 HTTP/1.0 响应之后继续复用。判定能否复用要加上 `HFH1DuplexPolicy.processed`。
- `HFServerConn.SRun` 单独使用时不检查状态码范围：它只要求三位数字，并且区分中间响应与最终响应，因此 042、700 这样的最终响应也能通过。RFC 9110 §15 规定 100 至 599 以外的状态码无效。普通最终响应在 200 至 599 之间，由 `HFIngressTransaction.session` 检查，源站的 `HFExchange.Exchange` 也保证这一点。
- `HFIngress` 之前的读取关系 `HFServerRead.ServerSays` 对成帧的 CONNECT 请求没有给出版本相关的边界，判定用 `HFIngressDecision.decision`。`HFIngressDecisionLegacy` 只证明两者何时一致。
- `HFH2FlowHistory.history` 是 RFC 9113 §6.9 的宽松读法，用于核对余额。`HFH2SendAudit.after_reduction` 只覆盖一次缩窗之后没有新 SETTINGS 的区间。`HFH2ControlSettings.allowed_data` 只看单个时刻。
- `HFH2EnvelopeTLS.early_request` 带有一个任意命题，判定早期数据要用上表中的入口。
- `HFQpackDecode.decoder_step` 不证明输入来自哪个流，`HFQpackTransit.synchronized` 只描述没有在途字节的时刻，`HFHpack.plain` 会丢掉禁止索引标记。
- `HFInterimSeries.event3` 和 `HFH3FrameUse.push_frame` 不核对推送额度与承诺历史。
- `HFH3CancelWire.hear` 是传输处理之后的视图，不能据此省略应发的复位。
- `HFCacheValidateRequest.evaluation` 没有适用性检查，301 这样的命中不能直接用它得出 304。
- 名字以 `Ex` 结尾的模块、`HFRegress`、`HFReviewCompose` 以及各种参考算法（如 `HFProcessing.exec`）是例子、回归和存在性证明，实现不必与其逐字节一致。

**合法的实现选择**　参数 `lv` 取 `Must` 时只查强制条款，取 `Should` 时连同建议一起查。偏离建议须有记录在案的理由，参数中的 `why`、`reason` 等命题就是这个理由。字节怎样分批到达和写出、资源上限的数值、是否支持持久连接与流水线、是否索引压缩字段、补充窗口的时机与大小、能否处理某个扩展，都由实现决定。

**外部环境提供**　传输层交付有序且完整的字节、正常结束与异常中断的区别、连接与流的身份。TLS 交付协商结果、对端证书和早期数据的准确范围。可信的时钟、名称解析、证书验证和各种内容编码的算法也在模型之外。

## 2. 客户端

**1. 必须组合的入口**

- 请求内容：`HFClientStream.outgoing` 检查角色条件与分帧，它包含的 `HFClientStream.duties` 复用 `HFClient.ClientReq` 中除固定写法以外的条件。HTTP/2 和 HTTP/3 用 `HFH2Fields.send` 与 `HFH3Fields.request_control` 生成控制数据，再按 `HFTranslateTarget.projected` 对应同一目标。
- 目标与权威：`HFTargetUri.Sends` 检查 CONNECT 以外的请求的目标形式与 Host，CONNECT 的目标用 `HFFieldPolicyRoute.ProperTarget` 与 `HFTargetUri.form_rule`，它的 Host 用 `HFH1CoverageWire.HostFrom` 按原 URI 的权威部分核对，`HFRequestFields.TargetSaid` 的 CONNECT 分支不检查 Host。`HFAuthority.MaySend` 检查能否在这条通道上发送。把响应当作权威回答使用时，才须满足 `HFAuthority.AuthoritativeAnswer`，经普通代理得到的 http 响应可以使用，但不能据此称为权威。
- 重试与自动动作：`HFClient.MayRetry`、`HFClient.MayPerform`，加上 `HFPipe.RetryPlan`。协议保证请求未被处理时，不受幂等性限制，改用 `HFH2Push.unprocessed_retry` 或 `HFH3Shutdown.retry` 判断。
- 认证：`HFAccess.SentAuth` 检查凭据是否只用于所属的保护空间。
- 响应：按版本使用第 1 节的接收入口。206 用 `HFReceive.Holds206`，尾部怎样并入头部由 `HFTrailer.TrailerUse` 限定。

**2. 仅局部或回归使用**　`HFClient.ClientReq` 固定了定长正文的序列化方式，合法的分块上传不满足它，判定时用 `HFClientStream.outgoing`。这两个入口都不检查没有内容时是否宜发 Content-Length，这条建议见 `HFLengthPolicy.ua_length`。`HFClient.Tries` 只描述一串尝试的后果。`HFTurn.Turn` 和 `HFReceive.Direct` 是往返的存在性与正确性证明，不是逐步判定。

**3. 合法的实现选择**　正文定长还是分块、分块大小、等待 100 的时限、是否流水线、并发流数量、是否接受推送、是否自动跟随重定向、连接关闭与重试的时机，以及记录 `HFClient.client` 中关于对端能力的判断。

**4. 外部环境提供**　`HFAuthority.world` 中的地址、解析结果与证书关系，用户的确认，对端支持分块或早期数据的依据，方法与状态码登记表，应用提供的正文与凭据。

## 3. 服务器（源站）

**1. 必须组合的入口**

- 接收检查：Host 的数量与语法用 `Spec.host_ok`，目标与方法的对应用 `HFFieldPolicyRoute.ProperTarget`，再由 `HFTargetUri.target_of` 还原目标。`HFFieldPolicyRoute.OriginAdmission` 判断是否可以为这个目标提供服务，依据是可信网关，或方案要求与证书覆盖范围。这些检查通过后才执行方法。
- 处理与响应：方法、条件、范围和状态由 `HFExchange.Exchange` 一并约束，其中的条件处理另加 `HFCacheAdmission.registered_processing` 的方法登记限制。日期比较需要完整时刻时改用 `HFRegisteredDate.processing`，它已含同样的登记限制。
- 内容协商与表示：`HFNegotiate.Negotiates`、`HFRepr.EncodingSent`。日期由 `HFGenerate.OriginDate` 约束，强弱标签由 `HFValidator.TagsMarked` 约束。有时钟且能确定修改时间的源站，另用 `HFOriginInstant.exchange` 核对 Last-Modified 与条件比较使用同一时刻，没有修改时间的动态资源不适用。尾部由 `HFTrailer.TrailerGen` 约束。
- 认证：`HFAccess.Challenged` 与 `HFAccess.AuthExchange`。
- 分帧与归属：HTTP/1.1 用 `HFStatus.Framed` 和 `HFServerConn.SRun`，每个响应归属一条请求记录。HTTP/2 和 HTTP/3 的响应归属由流给出。
- 切换与 CONNECT：`HFSwitch.SwitchedOn`、`HFIngressSwitch` 模块，直接连接目标时用 `HFDirectTunnel.connected`。选择 Upgrade 时另用 `HFRenegotiate.accepted`，它要求新协议能够履行原请求。
- 关停与取消：发出的 GOAWAY 按第 1 节检查，HTTP/3 主动取消用 `HFH3SignalPolicy.origin_action`。

**2. 仅局部或回归使用**　`HFProcessing.Processing` 单独使用时不查方法登记，非空性由参考算法 `HFProcessing.exec` 证明，不要求实现与它一致。`HFMulti.Steady` 与 `HFMulti.Framings` 是证明响应对应关系的前提，不是服务器的义务。`HFTrip.CheckedDirect` 只用于往返证明。

**3. 合法的实现选择**　`HFMethod.app` 中的业务行为、支持哪些方法与媒体类型、允许忽略的 Range 与偏好字段、`HFServerConn.scfg` 中的持久连接、资源限制与 408 选项、并行处理安全方法的程度、错误响应的内容、通知后宽限的时长。

**4. 外部环境提供**　请求实际到达的通道与目标、当前表示及其修改时间、资源状态与已完成变更的真实性、凭据判断 `HFAccess.guard`、时钟、处理历史的完整记录。

## 4. 代理

**1. 必须组合的入口**

- 下游按第 3 节的接收、限制、Expect 和连接部分检查，上游按第 2 节的发送与接收部分检查。
- 转发内容：请求用 `HFProxy.FwdReq`，响应用 `HFProxy.FwdResp`，两者由 `HFRoles.Duty` 按方向选定。它们包含 `HFProxy.HopOk`、`HFProxy.LoopOk`、`HFProxy.ViaOk` 和 `HFProxy.MfOk`。
- 条件字段用 `HFRelayScope.conditions` 单独检查。`HFProxy.FwdReq` 与 `HFProcessing.FwdKeeps` 要求字段行与原行逐行相等，**比 RFC 更严**：RFC 9110 §5.3 允许按序合并同名的列表字段。实现若把几行 `If-None-Match` 合并成一行，不满足逐行相等不算违规，应改用 `HFRelayScope.preserved` 证明含义不变，其他允许合并的字段同理，合并后的行与原行满足 `HFField.Combines` 即可，不要求逐行相等，Set-Cookie 不得合并。`HFProxy.FwdReq` 另外只覆盖没有其他传输编码的请求，能解码其他注册编码的代理须先按 `HFH1TransferEnd.transforms` 还原。
- 逐跳清理与尾部：`HFFieldPolicyRoute.Removed` 同时清理头部与尾部，保留的尾部用 `HFTrailerRelay.relay_response`。206 清理后用 `HFRelayPartial.envelope` 复查。
- 执行次序：两条连接的交错用 `HFInterleave.run`，边收边发用 `HFRelayFlow.stream`。`HFInterleave.run` 对每条请求和响应使用 `HFRoles.Duty`，因此继承前述逐行相等的限制，合并字段行的实现须在接入前按 `HFField.Combines` 换回等价的分行写法。
- 跨版本：HTTP/2 到 HTTP/1.1 的目标用 `HFTranslateIngress.checked_forward`，字段用 `HFTranslateFields.converted`，禁止索引标记用 `HFTranslateMarks.covers`。响应队列用 `HFTranslateQueue.run` 加 `HFTranslateLedger.audited`。
- 隧道：HTTP/1.1 两侧用 `HFTunnelLink.joined`，跨版本用 `HFTranslateTunnel.relay`。
- 收到上游 GOAWAY 之后的排队请求：`HFDrainHistory.audited`。

**2. 仅局部或回归使用**　`HFProxyRun.CompliantPRun` 描述一次交换，它要求客户端的请求满足 `HFClient.ClientReq`（因而是定长正文、没有尾部），并假定下一跳是源站，合法的分块上传或多级代理都不满足。`HFRole.Inter` 是代理与网关的公共部分，少了代理的目标与内容保持条件。`HFTranslateIngress.forward` 会漏掉 Host 中的 userinfo。`HFTranslateQueue.run` 单独使用时不把结果绑定到原请求。`HFInterleave.associated` 是来源定理的前提，不是代理的义务。`HFRelay.Relay` 与 `HFTrip.CheckedRelay` 只用于往返证明。

**3. 合法的实现选择**　`HFProxy.proxy` 中的假名、是否变换内容、额外删除的字段，`HFProxyRun.pcfg` 中由本地生成的响应，选用哪条上游连接、是否复用、缓冲多少、是否重试、上游失败时返回哪一种 5xx、是否接受推送、是否缓存。

**4. 外部环境提供**　代理是由客户端选定的这一事实、下一跳的选择与能力、两侧通道的身份、对自身假名与 Max-Forwards 的识别、各上游流与请求的绑定记录。下游断开与上游结果的先后按本地观察记录。

## 5. 网关（反向代理）

**1. 必须组合的入口**

- 下游按第 3 节检查，网关对外就是源站。上游按第 2 节检查，网关对内是用户代理。
- 转发内容：请求用 `HFRole.GwReq`，响应用 `HFRole.GwResp`，由 `HFRoles.Duty` 选定。`HFRole.GwReq` 等于公共义务 `HFRole.Inter` 加上 `HFClient.ClientReq`，不要求保持原目标。向上游分块发送时，`HFClient.ClientReq` 的定长写法不适用，改为分别检查 `HFRole.Inter` 与 `HFClientStream.outgoing`。
- 路由：先按入站目标决定是否提供服务，再决定出站 Host。固定后端的情形用 `HFGatewayHost.routed`，改写同源的不同拼写用 `HFGatewayProjection.gateway`。
- 早期数据：`HFH3SessionEarly.gateway` 与 `HFH2Early.via`，源站不理解 Early-Data 时，握手完成前一律不得转发。既不等待也不返回 425 须有理由。
- 条件字段、逐跳清理、跨版本、隧道、执行次序与关停使用第 4 节的同名入口，不包括其中针对代理的 `HFProxy.FwdReq` 与 `HFProxy.FwdResp`。

**2. 仅局部或回归使用**　`HFProxy.FwdReq` 是代理的义务，网关不必满足。`HFProxyRun.CompliantPRun` 按代理改写请求，网关不能用它判定，也不能用它的失败判定网关违规。`HFGatewayHost.routed` 只覆盖 origin-form 的固定路由，不满足它的其他路由要按 `HFRole.GwReq` 判断。

**3. 合法的实现选择**　路由规则、出站的 Host 与路径、对内使用的版本与连接池、是否终止 TLS 与认证、第 4 节列出的缓冲、重试和错误响应选择。HTTP/1.1 上传内容写成定长还是分块也由实现选择。

**4. 外部环境提供**　网关有权代表哪些源站、可信的路由配置、后端的能力与身份、后端是否理解早期数据、第 4 节列出的绑定记录。

## 6. HTTP/2 负窗口的判定口径

RFC 9113 §6.9.2 要求 SETTINGS 使流窗口变为负数后，发送方在窗口恢复为正之前不发送新的流量控制帧。§6.9.1 又允许窗口不足时发送长度为零并带 END_STREAM 的 DATA。HF 按验收意见 HF-F115 取前一条的严格读法作为默认判定。

| 流窗口的来历 | 空的终结 DATA | 对应定理 |
| --- | --- | --- |
| 从未为负，现在为零 | 允许 | `HFH2DebtHistory.zero_never_owed` |
| 曾经为负，恰好恢复到零 | 禁止 | `HFH2DebtHistory.zero_after_debt` |
| 曾经为负，已恢复为正 | 允许 | `HFH2DebtHistory.positive_after_debt` |

- `HFH2DebtHistory.sender_complies` 读一条连接一个发送方向上交错的开流、结束、SETTINGS、WINDOW_UPDATE 和 DATA，自行记录每个流是否仍有未还清的负债。`HFH2DebtHistory.strict` 是同一判定在活动流固定的区间上的关系形式。
- 宽松读法保留为 `HFH2FlowHistory.history`，它把 §6.9.1 的例外也用于负窗口。严格历史都满足宽松读法（`HFH2DebtHistory.strict_history`），反过来不成立（`HFH2DebtHistory.readings_differ`）。按宽松读法发送的实现会被默认判定拒绝，接收方不能仅凭这一点判定连接出错。
- §6.9.2 只提到用 WINDOW_UPDATE 等待恢复。HF 把 SETTINGS 增大初始窗口、使该流窗口变为正数也算作还清（`HFH2DebtHistory.settings_repay`），因为此时对端没有义务再发 WINDOW_UPDATE，坚持等待可能永远停住。愿意继续等待的实现同样合规。这是有依据的协议解释，RFC 没有明文规定这一例外，已在[最终批准](hf-acceptance.md#最终批准)中确定为默认解释。SETTINGS 不能恢复连接级窗口的额度。
- 判定只说明已经发生的发送是否合规，不证明每种调度最终都能发完。

## 7. 清单没有声称的内容

清单不证明任何具体程序合规，也不构成覆盖全部协议的统一谓词。组合后的可满足性由各模块的例子和[独立实现实验](../experiments/hf-viii/streams/README.md)给出经验证据，没有一条定理断言四个角色的全部入口能同时满足。扩展引入的新义务由扩展定义给出，用 `HFH2StartCompletion.permitted` 和 `HFH3ExtensionUse.active` 检查其启用条件。
