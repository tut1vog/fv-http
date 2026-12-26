# HTTP 协议形式化 HF-III-H2：代理联合执行（第 0 至 3 部分）

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。HF-III-H2 的范围由 #690 复审第五节给出：

- 代理双连接；
- 请求与响应的流式转发（HF-R5）；
- Expect 与提前响应接入代理执行；
- 响应来源；
- CONNECT、Upgrade 与隧道（HF-R7）；
- 跨阶段组合。

本文件先记录第 0 部分（H2-0）。它处理 IV-IX-B 评审第三节交给 HF 的三项：fq_length、fq_host_gone、代理与网关的角色区分。第 1 部分（第 6 节）把持久连接和按消息分派的义务接在一起。这里的 H2 是 HF-III-H 的子阶段，协议仍是 HTTP/1.1。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCacheAdmission HFCacheAge HFCacheAgeEx HFCacheAgeFresh HFCacheAgeServe HFCacheAudit HFCacheCompletion HFCacheDuties HFCacheInstant HFCacheInstantGenerate HFCacheInstantUpdate HFCacheMutation HFCachePolicy HFCachePolicyEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyWire HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheRangeUnion HFCacheReceipt HFCacheReceiptDecision HFCacheReceiptGenerate HFCacheReceiptServe HFCacheReview HFCacheStatusDelivery HFCacheStorage HFCacheValidate HFCacheValidateDate HFCacheValidateEx HFCacheValidateRequest HFCacheValidateUpdate HFCheck HFClient HFClientConn HFClientRead HFClientStream HFConditional HFConditionalDate HFConditionalDateEx HFConditionalInstant HFConformance HFConn HFConnEx HFContext HFCoreAudit HFCoreCompletion HFCut HFCutEx HFDecode HFDeployment HFDesigner HFDirectTunnel HFDirectTunnelEx HFDrainHistory HFDrainQueue HFDuplex HFDuplexEx HFEndAudit HFEndCompletion HFErrata HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFExtension HFExternal HFExternalChecks HFField HFFieldPolicyDate HFFieldPolicyMeaning HFFieldPolicyRepresentation HFFieldPolicyRoute HFFieldPolicySyntax HFFlow HFFlowEx HFGatewayHost HFGatewayProjection HFGenerate HFGiven HFGoaway HFH1Channel HFH1CloseAudit HFH1CodingRegistry HFH1CoverageLifecycle HFH1CoverageSyntax HFH1CoverageTransfer HFH1CoverageWire HFH1Detail HFH1DetailEnvelope HFH1DetailEx HFH1DetailMime HFH1DetailTransfer HFH1DetailTransport HFH1DuplexPolicy HFH1FieldTiming HFH1Lifetime HFH1MimeDate HFH1PersistenceReview HFH1PersistenceReviewEx HFH1Receive HFH1Recovery HFH1Routing HFH1Sections HFH1SyntaxReview HFH1TransferEnd HFH1TransferReview HFH1TransferUse HFH2Audit HFH2AuditEx HFH2AuditSession HFH2Compression HFH2Control HFH2ControlSettings HFH2ControlSync HFH2ControlUse HFH2Credit HFH2DebtHistory HFH2DetailCodes HFH2DetailExamples HFH2DetailFlow HFH2DetailStack HFH2DetailWire HFH2Early HFH2Effects HFH2Envelope HFH2EnvelopeSignals HFH2EnvelopeTLS HFH2Examples HFH2Fields HFH2FlowHistory HFH2FrameCompletion HFH2Frames HFH2Hop HFH2Message HFH2MessageCompletion HFH2Push HFH2Recovery HFH2SendAudit HFH2StartCompletion HFH2State HFH2StateErrors HFH2StateEx HFH2StateFlow HFH2Tunnel HFH3Adapt HFH3Audit HFH3AuditControl HFH3BaseResume HFH3CancelWire HFH3Control HFH3ControlEx HFH3ControlSettings HFH3ControlWire HFH3Delivery HFH3Examples HFH3ExtensionUse HFH3Fields HFH3FrameUse HFH3Frames HFH3Lifecycle HFH3Message HFH3PushChecked HFH3PushOrder HFH3RequestPath HFH3Resumption HFH3Session HFH3SessionEarly HFH3SessionPolicy HFH3Shutdown HFH3SignalPolicy HFH3StopDelivery HFH3Transition HFH3TransitionEx HFH3TransitionPolicy HFH3Transport HFH3TunnelEx HFHpack HFHpackAudit HFHpackControl HFHpackEx HFHpackFold HFHpackLimits HFHpackReplay HFHpackTable HFHpackWire HFIncr HFIngress HFIngressChecked HFIngressCheckedEx HFIngressDecision HFIngressDecisionEx HFIngressDecisionLegacy HFIngressDecisionRun HFIngressEx HFIngressExpect HFIngressExpectEx HFIngressJoint HFIngressJointEx HFIngressLines HFIngressLinesEx HFIngressResponse HFIngressReuse HFIngressReuseEx HFIngressReview HFIngressReviewEx HFIngressRun HFIngressSwitch HFIngressSwitchEx HFIngressTotal HFIngressTransaction HFIngressTransactionEx HFInterimSeries HFInterleave HFInterleaveEx HFJoinedRelay HFJoinedRelayEx HFLengthPolicy HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMethodsAudit HFMethodsCompletion HFMulti HFMultiEx HFMultipart HFMultiplexPolicy HFNegotiate HFNegotiated HFOctets HFOrigin HFOriginInstant HFPartial HFPercent HFPersist HFPipe HFPositions HFPositionsEx HFPrivacy HFProcessing HFProcessingDate HFProcessingDateEx HFProxy HFProxyExpect HFProxyExpectEx HFProxyRun HFProxyRunEx HFQpackAudit HFQpackBridge HFQpackCompletion HFQpackDecode HFQpackEx HFQpackInput HFQpackSection HFQpackState HFQpackTable HFQpackTransit HFQpackWire HFReceive HFRegisteredDate HFRegistry HFRegress HFRelay HFRelayConflict HFRelayFlow HFRelayFlowEx HFRelayPartial HFRelayScope HFRenegotiate HFRenegotiateEx HFRepr HFRequestFields HFRequestPolicy HFRequestPolicyFields HFResource HFResponseFields HFResponsePolicy HFResponsePolicyEx HFResponsePolicyRange HFResponsePolicyStatus HFReviewCompose HFRole HFRoles HFRouted HFSend HFSeq HFServerConn HFServerInterim HFServerRead HFStatus HFSwitch HFSwitchEx HFSwitchJoin HFSwitchJoinEx HFSwitchPath HFSyntax HFTarget HFTargetUri HFTrailer HFTrailerRelay HFTranslateContent HFTranslateEx HFTranslateFields HFTranslateIngress HFTranslateLedger HFTranslateLength HFTranslateMarks HFTranslateQueue HFTranslateQueueEx HFTranslateTarget HFTranslateTrailers HFTranslateTunnel HFTranslateTunnelEx HFTrip HFTunnelLink HFTunnelLinkEx HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits HFWebTarget = 6159 -->共 6159 条，全部不含公理。

| 文件 | 内容 |
| --- | --- |
| `theories/HFProxy.v` | `fq_length` 改为 RFC 9110 §8.6 的形式；新增 `canon_length`、`canon_length_ok`、`leading_zero_length` |
| `theories/HFRoles.v`（新） | 端角色 `endpt`、中间组件种类 `ikind`、消息方向 `mdir`；按种类与方向分派的义务 `Duty`；Via 的两种强度；Host 被 Connection 点名时的四段陈述 |
| `theories/HFGenerate.v`、`theories/SNField.v` | 拆开 `fq_length` 的两处证明随之调整，陈述不变 |

## 0.1 首次评审（12-26 02:24）的整改

本轮有两组编号相同的评审意见，分开登记：

- HS-O51 终审（#709）的 F108、F109，在这里登记为 **HF-F112**、**HF-F113**；
- #712 评审的 F108 到 F111，保留原编号。

| 编号 | 来源 | 问题 | 整改 |
| --- | --- | --- | --- |
| HF-F108 | #712 | `HostNamed` 不等价于 origin-form | 注释与报告改为「目标没有 authority」。第 2 节逐一交代四种目标形式，复用 `HFTargetUri.form_of`。新增回归 `HFRoles.named_forms`（origin-form 与 asterisk-form 都没有 authority，但形式不同；authority-form 与没有 `//` 的 absolute-form 也没有）与 `HFRoles.authority_named`。原定理保留 |
| HF-F109 | #712 | 输入违规的依据，在代码注释、报告与给 IV 的交接中说法不一 | 三处统一为：仍发送 Host 的发送方不因点名而违反 RFC 9112 §3.2；§7.6.1 是否直接禁止，登记为解释决定；中间节点的清理义务成立；IV 的 `MODEL-DIFFERENCE` 不变 |
| HF-F110 | #712 | 「代理只能自己回应」不能从现有定理推出 | `host_gone_invalid`、`proxy_host_named_unsent` 保留，改述为 HF 转发关系与合法输出不兼容；「自己回应」改为模型的保守处置。原字段被清理、独立目标信息可用、重新生成合法 Host 三个概念分开；独立重建登记为部分覆盖 |
| HF-F111 | #712 | 网关 Host 缺少非空见证 | `HFRole.GwReq` 不限定来源。后续由 HFGatewayHost.two_hosts 给出固定反向网关见证。`endpt` 尚未接入 `Duty`，一并登记 |
| HF-F112 | #709 终审 F108 | 431 的规范来源 | `hf-o51-v1.md` 补 RFC 6585 §5（已核对原文：431 表示服务器因请求头字段过大而不愿处理，可用于字段总体过大，也可用于单个字段过大）。`Basis431` 保留为必要条件 |
| HF-F113 | #709 终审 F109 | PR 描述的充分性表述 | 已在 #709 的 PR 描述中改正，旧名称一并替换；报告第 6 节原本就是正确的表述 |

## 1. fq_length（移交一）

RFC 9110 §8.6 规定 Content-Length 的语法是 `1*DIGIT`，值是内容的十进制长度，没有禁止前导零。原 `fq_length` 要求转发的长度文本等于规范十进制表示 `dec`，这比 RFC 强。

新的要求是：要么没有 Content-Length，要么恰好一个值 `v`，满足 `matches content_length v` 且 `decimal_value v = length (req_body q')`。原来的要求保留为 `canon_length`，即 HF 自己的发送器写出的更强性质：

- `canon_length_ok`：前者推出后者；
- `leading_zero_length`：`05` 是合法的长度 5，但不是规范文本。

这是一次放宽，原来满足 `FwdReq` 的转发仍然满足。

## 2. fq_host_gone（移交二）

`HostNamed q` 的意思是：`HFProxy.forward_host` 返回 `None`，并且 Connection 点名了 Host。它不等于 origin-form。按 `HFTargetUri.form_of` 的四种形式（`HFRoles.named_forms`）：

| 形式 | 目标有没有 authority | 能否 `HostNamed` |
| --- | --- | --- |
| origin-form（`/`） | 没有 | 能 |
| asterisk-form（`OPTIONS *`） | 没有 | 能 |
| authority-form（CONNECT `a.example:80`） | `uri_authority` 只认 `//`，所以没有 | 能。CONNECT 经代理是隧道（HF-III-G），不是 `FwdReq` 的转发，这里只登记，不讨论 |
| absolute-form，没有 `//`（`urn:x`） | 没有 | 不能，重新生成空值 |
| absolute-form，有 authority（`http://a/`） | 有 | 不能（`HFRoles.authority_named`） |

RFC 9112 §3.2.2 要求发往代理的普通请求用 absolute-form，CONNECT 与服务器级 OPTIONS 各有例外。所以在代理一侧，`HostNamed` 的常见情形恰好是目标里没有可用于生成 Host 的 authority 的那几种。原来的较一般的定理全部保留，适用于上表中所有「能」的行。

分四段陈述：

1. **输入方是否违规：不作判定。**
   - 发送方仍然发送了 Host，就满足了 RFC 9112 §3.2 的要求（每个 HTTP/1.1 请求都有 Host）。只凭 Host 被 Connection 点名，不能判定它违反 §3.2。
   - RFC 9110 §7.6.1 说发送方 MUST NOT 把「面向内容所有接收者的字段」列为连接选项，原文的例子是 Cache-Control。Host 是不是这种字段，登记为解释决定：依据是 Host 承载目标 URI 的 authority，对整条链都有意义；不确定之处是 §7.6.1 说的是「内容」的接收者，而 Host 描述的是请求目标。HF 不把它写成定理。
   - IV 的 `MODEL-DIFFERENCE` 分类保持不变。
2. **中间节点的清理：成立。** 中间节点移除 Connection 点名的字段（§7.6.1）。代理转发的请求里没有来自客户端的 Host（`fq_host_gone`）。
3. **HF 的转发关系与合法输出不兼容。** 剩下的请求没有 Host，不满足 `host_ok`（`host_gone_invalid`）。所以没有一个既满足 `FwdReq` 又满足 `host_ok` 的转发（`proxy_host_named_unsent`）。这个不可达性来自 HF 当前的定义：`fq_host_gone` 本身就要求输出没有 Host。它不是 RFC 规定的不可达性。HF 没有证明 RFC 排除了所有独立重建 Host 的方式，也没有证明代理必须发送本地响应。「代理自己回应」只是当前 HF 模型的保守处置。
4. **独立的目标来源。** 这里有三个分开的概念：
   - 原字段被清理（第 2 段）；
   - 不来自这个字段的目标信息是否可用；
   - 用它重新生成合法的 Host。

   RFC 9112 §3.2.2 规定，代理收到 absolute-form 请求时，忽略收到的 Host，按请求目标生成新的 Host。CONNECT 的 authority-form 也直接给出隧道端点。对 origin-form，固定反向网关先检查原请求寻址，再按配置生成出站 Host。[HFGatewayHost.two_hosts](../theories/HFGatewayHost.v) 给出两个不同输入和同一个合法 GwReq 输出，补上 HF-F111 的来源见证。这个见证不允许任意正向代理改变请求目的地。

[后续复核](hf-h1-syntax-review.md)修订了 FwdReq 的绝对形式分支。没有 authority 的绝对形式同样必须替换原 Host。

## 3. 代理与网关（移交三）

三个概念分开表达：

- `endpt`：一方在连接上是客户端还是服务器（两端分别是 `HFClientConn`、`HFServerConn`）；
- `ikind`：一方在链路中是源服务器、代理还是网关（RFC 9110 §3.7）；
- `mdir`：消息是请求还是响应。

`HFServerConn.k_proxy` 只表示第二项在服务器一端的取值，即这个服务器是不是代理（`ServerOf`、`is_proxy`）。它决定 RFC 9112 §9.3、RFC 9110 §10.1.1 给「代理」的规则。网关对它的客户端是源服务器（§3.7），所以服务器一端取 `k_proxy = false`（`server_proxy`）。

`Duty k d` 按种类与方向分派：

| 种类 | 请求 | 响应 |
| --- | --- | --- |
| 代理 | `HFProxy.FwdReq` | `HFProxy.FwdResp` |
| 网关 | `HFRole.GwReq`（中间节点的共同义务，并且向下一跳是用户代理） | `HFRole.GwResp` |
| 源服务器 | 不转发 | 不转发 |

Via 的强度（§7.6.3）：

- 每个中间节点都给请求加 Via（`requests_signed`）；
- 代理给每个响应加 Via（`responses_signed`）；
- 网关可以不加（`gateway_may_not_sign`）。

代理能做的转发，网关在请求是用户代理可以发出的请求时也能做（`proxy_gateway_req`、`proxy_gateway_resp`）。网关的义务在 HF-II-A 已有（`HFRole`），本部分没有新的网关语义，只是把它与代理在同一个入口下分开。

## 4. 影响说明

| 范围 | 变化 | 影响 | 处理 |
| --- | --- | --- | --- |
| `HFProxy.fq_length` | 放宽 | 构造 `FwdReq` 的证明在这一项给出数字串与数值；拆开它的证明多一个存在量词 | `HFProxy`、`HFGenerate`、`SNField` 已改，陈述不变；`HFProxy` 的 93 个反向依赖已编译 |
| IV（`implementations/lifecycle/HapRules.v`、`HapLength.v`） | `HapRules.forward_iff` 的证明有两处要由 `rule_length` 的规范十进制推出放宽后的条件 | 陈述不变；IV 定理数目不变（760） | 两处各加一次 `HFProxy.canon_length_ok`；`HapLength` 的注释改为 `canon_length`。IV 文档中「`fq_length` 的十进制文本强于 RFC」一项（`docs/iv-ix-b.md`、`docs/iv-ix-final.md`）由 IV 更新 |
| `fq_host_gone`、`k_proxy` | 定义不变 | 无 | 新的陈述在 `HFRoles` |

## 5. 合法性、充分性、可组合性

1. **合法性。** `fq_length` 回到 RFC 9110 §8.6 的文字。Host 的四段陈述中，清理义务对应 RFC 9110 §7.6.1，Host 的存在义务对应 RFC 9112 §3.2，absolute-form 的 Host 重建对应 RFC 9112 §3.2.2；§7.6.1 是否直接禁止点名 Host，是登记的解释决定，不是定理。从 HF 定义推出的不可达性（第 2 节第 3 段）与 RFC 规定的不可达性分开陈述。Via 的两种强度对应 §7.6.3。
2. **充分性。** `fq_length` 的放宽不排除任何原有转发。角色区分只把已有的 `FwdReq`、`FwdResp`、`GwReq`、`GwResp` 放到同一个入口，没有给出新的网关行为。没有证明网关的义务是完整的：例如网关对 Host 的改写自由，仍按 `HFRole.GwReq` 的用户代理义务处理，`GwReq` 也不表达 Host 的来源。Host 的独立重建没有形式化，是部分覆盖。`endpt` 在第 0 部分只有类型定义，没有参与 `Duty`，双连接执行时必须接入。
3. **可组合性。** `Duty` 是 H2 代理联合执行的入口：下游一端的服务器配置由 `ServerOf` 决定，转发的每条消息由 `Duty` 决定。双连接的接入见第 6 节。

## 6. 双连接执行

### 6.1 运行与证据

`HFInterleave.v` 的 `run p a b` 描述一对持久连接的有限前缀。下游连接为 `a`，中间节点是服务器，上游连接为 `b`，中间节点是客户端。`roles` 把配置与代理或网关的身份对齐。`forward` 根据方向检查两个端点，再调用 `HFRoles.Duty`。每一步只推进一条连接，另一条保持原状。两侧可以使用不同的提前决策契约和 Expect 时间条件。

| 对应问题 | 形式化证据 | 边界 |
| --- | --- | --- |
| RFC 9110 §3.7、§10.1.1，两侧的角色和提前响应 | `projections` 将双连接运行投影为两条 `EJPath`，`connections` 给出两条 `JRun` | `proxy_free` 只解除源服务器的特定义务，尚未表达代理必须及时回答或转发的义务 |
| RFC 9112 §9.2、§9.3，多个请求与连接复用 | `route j` 是上游请求 j 对应的下游序号。由 `sent_downstream` 得到下游客户端在该序号排队的请求及其方法、目标和版本 | `K_start` 是排队。实际写出由 `K_write` 单独表示。允许序号不同，尚未验证重试许可 |
| RFC 9110 §7.6.3、§15.2，转发与临时响应 | `origin i h` 在下游第 i 组第 h 个响应上记录本地生成或上游请求序号与读取位置。`proxy_source` 要求已经读到属于该请求的响应，转发须满足 `FwdResp` | 保留 `vgroups` 中尚未并入日志的提前响应。没有证明所有应当转发的 1xx 已按序转发 |
| RFC 9112 §9.2，客户端实际读取的响应来源 | `read_source` 在两侧分别使用 `conn_responses`，沿下游 `SentAs`、`FwdResp`、上游 `SentAs` 回溯，或给出本地契约 | 两条连接分别要求 `Steady` 与 `Framings`。`SentAs` 允许正文前缀。结论只保证存在来源，未证明唯一性 |

`route` 与 `origin` 是整条运行共用的见证，不能在后续步骤更换。每步都检查 `aligned`。请求进入日志后用 `Took` 中的实际请求检查义务。在此之前可使用同一序号曾出现的 `Bodying` 状态。即使随后放弃正文，`historical` 也能把曾经读到的头部追溯至仍在发送记录中的请求。头部阶段的请求值可以携带预选的正文，不能由此推断正文已经到达。

### 6.2 可达性与未覆盖项

`HFInterleaveEx.expect_relay` 使用 HF-III-F 的两份 POST 文本。客户端只写出带 Expect 的 absolute-form 请求头，代理读头、改为 origin-form、加 Via，再向上游写头。两侧的正文 xy 仍完整留在各自的发送队列中。此时下游既没有请求日志条目也没有本地 100。这是运行前缀，能继续的义务仍需单独证明。

第 1 部分的 `run` 覆盖具有完整上游读取证据的响应转发。它不覆盖先转发响应头、后读完正文的执行，也未阻止请求正文提前写出。第 7 节引入独立的流式关系，保留 `run` 供整条读取的研究使用。`local_ok` 由使用者提供，在每个后继状态上重新检查，本阶段没有给出通用的本地应答规则。还需处理代理 Expect 的时序、重试与响应顺序、HF-R7 的 CONNECT 和 Upgrade 接续。以上限制均不能作为 RFC 排除其他行为的依据。

### 6.3 本地检查

在临时副本中将既有依赖的 Rocq 9.3 语法 `Abbreviation` 换为 9.1.1 可解析的 `Notation`。两个新增模块与工作树逐字一致。`scripts/check-hf.sh` 在该副本中通过，82 个 HF 模块共 2678 条结果，新增 15 条。仓库固定的 9.3 工具链尚待复验。

## 7. 双向流式转发

### 7.1 内容与时序

[RFC 9110 §7.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.6) 允许增量处理或转发，也允许缓冲。发送方无法要求对端每收到一段就向下一跳写出。`HFRelayFlow` 因此只在写出时检查可用内容，不设最小写出量或最大缓冲时间。

| 方向 | 输入 | 输出 | 解码依据 |
| --- | --- | --- | --- |
| 请求 | 下游服务器的 `s_all` | 上游客户端的 `c_out` | `ReqPart` |
| 响应 | 上游客户端的 `c_all` | 下游服务器的 `s_out` | `RspPart`，带对应请求的方法 |

每个 `span` 指定两侧消息在连接字节流中的起点。两个起点可以不同。`copied` 要求输出能解码的每个正文前缀都可以从输入解码出来。这里沿用 [RFC 9112 §6.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3) 的消息定界和 [§7.1](https://www.rfc-editor.org/rfc/rfc9112.html#section-7.1) 的分块解码。重写头部、改变分块大小都可能改变线上字节数。只比较长度也不能防止字节被换成别的值。

- `request_cut`、`response_cut` 证明，在 `ReqSent`、`RspSent` 给出的发送边界上，检查全部前缀等价于检查已经发出的完整正文片段。`request_completion`、`response_completion` 给出输入最终成功解析时的正文前缀结论。
- `stream` 每步只推进一条连接。`on_write` 检查本步输出变化的各个 `span`，`kept` 从输入增长和契约单调性推出每个可达状态都满足契约。`streamed` 将其应用到保持内容的转发。`both_paths` 保留两条连接各自的 Expect 历史。
- [RFC 9110 §7.7](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.7) 的内容转换另用契约 C 描述。定理 `kept` 需要该契约在输入增长时保持成立，且允许空输入空输出。转换的许可仍由消息层检查。本阶段没有给出所有转换的契约。

### 7.2 读完之前的来源

第 6 节的 `aligned` 要求上游响应已经进入 `c_got`。新关系 `live` 还允许使用 `pending`。此时请求必须是当前等待队列的首项，预留的位置必须恰好等于已有读取数，响应头已能从 `c_in` 解析，候选响应满足转发义务。候选响应的正文属于数学见证。它不能证明正文已经到达，写出的字节仍受独立的内容约束。

`actual_read` 证明一旦指定位置有了读取记录，就只能用实际记录解释该位置。`resolved` 将结论推广到所有引用均已兑现的状态，此时得到 `aligned`。较早的状态可能仍不满足 `aligned`，因此不能由此推出整段历史属于第 6 节的 `run`。

### 7.3 具体运行

`HFRelayFlowEx` 使用两个 POST 请求头。下游的目标为 absolute-form，上游为 origin-form 并增加 Via。响应含三个正文字节 abc，下游响应也增加 Via。

| 见证 | 观察 |
| --- | --- |
| `request_waits`、`request_progress` | 请求头已到时，旧关系可写出 x，加入正文约束后不能。收到 x 后即可写出，y 仍在发送队列，请求尚未进入日志 |
| `before_complete` | 上游只发出响应头和 a，代理已向下游发出改写后的响应头和 a。上游读取记录仍为空，完整读取模型无法容纳此状态 |
| `second_waits`、`changed_octet` | 单侧步骤和候选来源允许写出 ab，正文约束拒绝。等长替换为 b 也被拒绝 |
| `read_rest`、`finish_relay` | 上游继续写出 bc，代理读到完整响应，再写出剩余字节。当前状态满足 `aligned` |
| `resegment` | 五字节块只收到前三字节 hel 时，就可以把这三个字节重分为独立的块。该见证只验证正文规则 |

### 7.4 尚未覆盖

1. 两条具体运行各自登记一个方向的 `span`，起点均为零。一般定理接受任意列表，包括空列表。仍需从多请求运行、临时响应和实际发送边界构造全部对应区间，并证明无遗漏、无错配。仅有 `stream` 不能推出完整的代理合规性。
2. `pending` 要求响应头与候选字段相等。尚未覆盖不同字段表示之间的等价关系、途中改变计划和所有允许的转换。接收方完整解析前，候选正文与实际到达正文不一定一致。
3. [RFC 9112 §8](https://www.rfc-editor.org/rfc/rfc9112.html#section-8) 的中断和未完成消息处理仍需与已写出的前缀、关闭和缓存义务联合验证。前缀证据不能用于证明消息已经完成。
4. 代理 Expect 的及时处理、重试许可、1xx 顺序及隧道接续仍须单独验收。HF-R5 保持部分覆盖。

### 7.5 本地检查

沿用第 6.3 节的临时兼容副本，`scripts/check-hf.sh` 通过。84 个 HF 模块共 2721 条结果，本部分新增 43 条。两个流式转发模块与工作树逐字一致。Rocq 9.3 原生构建仍待验证。

## 8. 消息定位与切换

### 8.1 HF-R5 多消息定位

第 7 节的按列表检查保留作局部定理。`HFPositions.chain` 给出按运行定位的入口，无须选择消息列表。每一步都需要 `indexed`，其中包含 `live`。内容不变时取 `identity_flow`，转换时必须另外给出对应契约。

| 位置 | 推导 | RFC 依据与边界 |
| --- | --- | --- |
| 请求 | `request_index` 按发送方的 `Texts` 切开实际已写与待写串。`request_unique` 证明给定序号的位置唯一。`every_request` 对上游每个排队请求给出两个起点 | RFC 9112 §9.2、§9.3.2。用 route 对应序号，不要求两个序号相等 |
| 下游响应 | `response_index` 先定位响应组，再按组内序号切开 1xx 和最终响应。提前响应直接取 s_pre 中先前各响应的文本长度。`every_response` 给每个 Relayed 项提供位置证据 | RFC 9110 §15.2。位置存在性不蕴含所有必须转发的 1xx 都已转发 |
| 上游读取 | `records` 只在读取记录实际增长时绑定位置，`read_position` 重建前一步的输入后缀。`pending_content` 表明尚未读完的响应必须从当前输入取正文 | RFC 9112 §6.3、§9.2。跳过的响应可能移动输入游标，不能用读取记录数代替字节位置 |

对照用例包含双端请求头的可达运行、首字节尚未到达时的排除，以及两个流水线请求和响应中第二条的非零偏移。位置定理从 `chain` 提取每个转发项的契约证据。它们不把契约本身当成从任意 HTTP 运行得到的结论。

### 8.2 HF-R6 客户端切换边界

`HFCut.client_boundary` 处理 RFC 9110 §7.8、§9.3.6、§15.2.2 以及 RFC 9112 §6.3。服务器已决定切换且 HTTP 输出队列已空，客户端已切换。服务器日志全部为收到的请求，条数不超过客户端发送数。客户端具有 `retained` 读取历史，即不在无待答请求时丢弃非空输入。`K_skip` 仍在步关系中，由严格发送文本排除对当前有效响应的拒绝。

在这些条件下，客户端收到的字节恰为服务器 HTTP 输出接客户端缓冲区。剩余缓冲区是新协议输出的前缀。最后一次读取与服务器最后一组的最后一条响应满足 `rsp_sim`，序号为服务器最后一项。证明用 `matching` 从实际请求文本建立对应，以 `wire` 描述后续响应。临时响应保持序号，最终响应递增，切换响应之后的数据不再解析为 HTTP。`crossed_cut` 允许 CONNECT 响应和任意后缀一起到达。`upgrade_wire` 只验证含流水线请求的 101 序列。拒绝项、空闲响应和无主输入丢弃的完整分类仍待处理。

### 8.3 HF-R7 隧道接续

`HFTunnelLink.joined` 以两条连接的中间节点已切换为前提。下游最后响应引用上游触发切换的实际读取。新协议的兼容性由外部契约说明。双方输入尚未结束时，`start_bridge` 将两个缓冲区交给隧道，保留已到达的剩余字节。每次变化都校验两个输入、两个输出及两个结束信号。`through` 组合逐跳边界和盲转发，得到两端的前缀关系。`shut_bytes` 表明关闭后隧道的四条字节流不再变化。

`relay_both` 对任意两个方向的数据构造两条已建立 CONNECT 连接的转发，`relay_origins` 验证来源。这个见证始于两次已建立的握手。尚未构造从同一个代理的完整 `chain` 到 `joined` 的见证。现有 `HFProxy` 处理逐跳字段时丢弃 Upgrade，仍须独立形式化逐跳重新协商、直接开通原始连接以及切换前发送新协议数据的处理。不能把这几类行为判为 RFC 禁止。

### 8.4 回归

在临时前缀构建 Rocq 9.3.0 和 Stdlib 9.2.0，使用 OCaml 4.14.2 与 dune 3.23.1。直接对工作树运行 `scripts/check-hf.sh` 通过。90 个 HF 模块共 2776 条结果，新增 55 条。此前两部分均已在原始语法上复验。此构建未复现 Nix 的全部依赖版本。

## 9. 持久连接上代理的 Expect 义务

[HFProxyExpect](../theories/HFProxyExpect.v)核对 [RFC 9110 §10.1.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-10.1.1) 第 17 至 19 段。核对单位是从识别完整请求头开始的一段运行。原有服务器 ExpectStep 对代理放行，不能据此断言代理已经作出处理。

- 在合法定界的前提下，due 检查代理角色、Bodying、版本、期望和内容指示。长度为零不触发。分块消息即使最终没有数据也有分块定界。头后有剩余字节仍可触发，代理不能套用源服务器已经收到正文时的例外。
- interval 从已有 chain 继续，沿用相同路由表、读位置和内容契约。extends_chain 证明终点仍然满足这些约束。
- handled 有两条路径。final_now 核对同一未完成请求的提前最终响应已写完，状态依据接口只接收方法、目标和字段。是否及时由调度环境按本次区间判定。forward_now 从上游实际输出中的对应消息起点校验完整请求行和头字段。transmitted 排除没有写入进展的执行，mapped_header 找到相应的下游位置及内容契约。
- 相信下一跳只支持 HTTP/1.0 时可立即生成本地 100。belief 来自配置或以往交互。permission_only 证明只出现临时响应时，仍然需要上游的发送证据。

[HFProxyExpectEx](../theories/HFProxyExpectEx.v) 的 handled_pair 从读头后的状态继续，将改写后的请求头发送给下一跳。两个正文仍在各自队列。queued_only_fails 排除只排队的同一示例。

仍须在整条执行中逐次提取触发区间，检查本地响应的实际生成点、连接中断和最终响应在读完请求后才完成写入的情形。当前区间见证没有建立全运行的及时性或活性。未找到这种见证不能据此判定所有其他运行非法。

## 10. 一次完整切换与双向中继

### 10.1 逐跳 Upgrade

第 8 节中的“丢弃 Upgrade”只适用于具体构造器。重新核对 [HFProxy](../theories/HFProxy.v) 后，关系 HopOk 还允许生成本跳自己的选项。只要上一跳 Connection 指名了 Upgrade，代理发往下一跳的同名字段就必须来自自身配置并由自己的 Connection 指名。即使值碰巧相同，证明仍须给出生成依据。两个方向分别由 [upstream_own 和 downstream_own](../theories/HFRenegotiate.v) 核对。

按 [RFC 9110 §7.8](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.8)，请求的偏好顺序和 101 的协议层顺序各自独立。接收者可忽略邀请，也可以选择非首选协议。426 必须列出可接受的协议。普通响应可为未来的请求做广告。HTTP/1.0 的邀请在服务器侧没有可选项。101 前按需先给出 100，且切换不能使原请求失去处理机会。same_request 说明新协议仍然要在原传输上回答原请求。名称比较建议、协议层次、可处理语义、传输身份和新协议的应答关系分别作为接口参数。客户端开始发送其他协议字节的条件由 EarlyOk 约束。

[双跳例子](../theories/HFRenegotiateEx.v)中，客户端依次提出 y 和 x-early，代理只提出 x-early，两跳分别切换。two_hops 同时给出请求和响应的转发证据，wire_pair 检验四份文本。这里用的 x-early 是明确给定的测试协议，不能从本例推断任意新协议都能处理 GET。

### 10.2 从两条空连接到原样中继

1. [HFSwitchPath](../theories/HFSwitchPath.v) 把一条连接展开为排队、写出、到达、解析、选择切换、写响应、收到响应、读取响应八步。ready 分别列明每个实例的定界、持久性和切换前提。
2. [HFSwitchJoin](../theories/HFSwitchJoin.v) 在下游解析后推进上游直到响应已经读出，再推进下游。每一步保留 chain 的角色、顺序、来源和字节位置检查。whole 对本例整次写出的策略检查两份完整序列化文本。该见证不限制其他代理分段、流式或提前写出。
3. [HFSwitchJoinEx](../theories/HFSwitchJoinEx.v) 的 connect_join 用两级代理的 CONNECT 和 200 完成同一代理的 joined。upgrade_join 采用上一小节的两次 101。分别检查目标相同及协议栈相同。两者由 start_bridge 附着到各自的切换状态。
4. [HFJoinedRelay](../theories/HFJoinedRelay.v) 用 continues 保留实际入口。anchored 把任何后续状态追溯至指定的 joined，origin_bytes 从 TRun 得到两个方向的前缀约束。[HFJoinedRelayEx](../theories/HFJoinedRelayEx.v) 的 connect_transfer 和 upgrade_transfer 允许任意两段字节，构造它们经代理送达两端的运行。对 Upgrade，此结论仅指传输层能搬运给定字节，新协议能否接受它们取决于其自身契约。

至此，第 8 节中缺失的同一代理联合见证已有两个实例。尚未由此证明任意中断、任意流水线深度、所有切换时机下都能完成转发。隧道关闭的尝试义务见 [RFC 9110 §9.3.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.6) 对应的 HFSwitch.tunnel_flushed。单个成功例子不能排除连接失败。

### 10.3 不经过上游 HTTP 的 CONNECT

[HFDirectTunnel](../theories/HFDirectTunnel.v) 用外部连接器的 handle 表示直接连到目标的传输。opened 在完成读取请求、尚未写出成功响应的 a4 状态见证接通，allows 约束此后同一句柄的输入、输出、结束和关闭观察。端口有效性沿用 Spec 对 TCP 的判断。是否支持 CONNECT、代理的已知端口或安全目标策略与可辩护的例外分别建模。源站可以选择支持。ignore_lengths 对任意已解析字段证明 2xx 后的字节在正文判定中全部留给隧道。

[HFDirectTunnelEx.echo_path](../theories/HFDirectTunnelEx.v) 以接受后原样返回数据的传输契约为例，对任意字节串构造下游送入、转发、收到回送、交付客户端的全过程。没有第二条 HTTP 握手。实际连接器的建立、传输与错误由外部提供。这里只给出直接成功和关闭的一部分行为，未验证所有异常路径。
