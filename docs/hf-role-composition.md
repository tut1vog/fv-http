# 从角色约束到完整处理路径

每个角色最终必须使用哪些入口，以[最终角色入口清单](hf-role-entry.md)为准。本文说明这些入口怎样衔接。

下列入口按处理顺序组合。带有实现策略参数的证明只约束选定的路径。例如客户端可以通过不同的调度实现关闭义务，判断依据是所有已结束连接上的事件顺序。若用这些路径做合规证明，应同时检查输入事件是否包含所有实际动作。

## HTTP/1.1

1. [目标与路由](../theories/HFH1Routing.v)先区分直接请求和代理形式。绝对形式可直接到达源站。即使没有成功构造目标，重复、非法或要求但缺少的 Host 仍触发错误。无 authority 的绝对目标不得继承旧 Host。使用配置回退时须满足上下文一致性。
2. [字段使用时序](../theories/HFH1FieldTiming.v)从起始行后扫描，折行修复结果须先于使用或转发。拒绝和替换路径分别处理请求和上游响应。[消息分段](../theories/HFH1Sections.v)连接首部边界、分块、声明长度和余量。分块尚未收全与文法已不可能成立要分开。注册的变换必须在声明的运输条件下保留表示。
3. [关闭复核](hf-h1-close-audit.md)提供具体状态机上的可执行步骤。[生命周期](../theories/HFH1Lifetime.v)对完成的连接另加约束。客户端观察到关闭信号即停止发送请求，读完对应响应后关闭。服务端发完相应响应后启动关闭。传输已经丢失时进入恢复路径。仅证明存在一条会关闭的执行不足以核验所有调度。
4. 连接池的 `linked` 同时核对标识与运行状态。新建、复用、单步推进和退出分别用 `acquired`、`linked_step` 和 `disconnected`。调用方必须保留实际请求位置，恢复时检查未完成位置和重试资格。报告失败是一项可行结果，规约没有承诺重连成功。

5. [客户端流式发送](../theories/HFClientStream.v)的 `fixed` 分离旧的定长序列化限制和请求角色条件。`outgoing` 在 HTTP/1.1 上复用角色条件和分帧规则，`plan` 给出可交给 Expect 状态机的分段，`exchange` 保留等待、释放与超时约束。分块必须已知下一跳支持，长度已知时使用单一分块编码偏离推荐路径。该定义只解决发送与等待的组合，尾部许可、其他传输编码及字段级约束仍须另查。

## HTTP/2 与 HTTP/3

- HTTP/2 从[建连](hf-h2-start-completion.md)进入[帧与设置](hf-h2-frame-completion.md)，再检查[状态副作用](hf-h2-effects.md)与[消息](hf-h2-message-completion.md)。两端各自维持方向状态。
- HTTP/3 的[推送与来源](../theories/HFH3PushOrder.v)对替代目的地仍使用原始源的权威性。通过[帧处理](../theories/HFH3FrameUse.v)核验完整映像和续读。扩展定义必须提供完整的字段分区，不能把含长度的已知子结构当成任意字节串。未知帧不满足要求已知帧的位置。
- [请求与隧道](../theories/HFH3RequestPath.v)分别处理普通 FIN、复位、隧道开放和 TCP 失败。畸形普通字段禁止处理代理转发。[关闭](../theories/HFH3Shutdown.v)区分请求取消、GOAWAY 截止、整连接终止和传输包顺序。
- [扩展与错误](../theories/HFH3ExtensionUse.v)只允许本连接内已完成的协商改变既有语义。双向设置是可选协商方式。非零概率示例使用有重复票的有限选择。建议传递大小和版本回退与本地限额、自动重试资格分开核对。
- [帧适配](../theories/HFH3Adapt.v)描述保留字段顺序的映像，转发仍需经过逐跳改写。输入的 HPACK 上下文与输出的 QPACK 上下文相互独立，后者的未到达指令由编码器流重放。GOAWAY 的截止值按下一跳已处理的位置另算，不能直接照抄另一版本的编号。

## 公共语义和外部边界

[核心](hf-core-completion.md)、[方法和条件](hf-methods-completion.md)、[范围和状态](hf-end-completion.md)按角色分别复核。[缓存组合](hf-cache-completion.md)与[缓存动作](hf-cache-duties.md)还要求对每次交付和副本操作检查授权。[QPACK](hf-qpack-completion.md)补充反馈及错误处置。

[扩展设计](../theories/HFDesigner.v)区分设计者、登记专家和接收者。文档证据针对具体条款。已注册本身不能证明内容满足条款。实现者不因普通字段未登记而自行拒收。[部署策略](../theories/HFDeployment.v)给出可选的保护措施和有界乘加检查，采样范围、测得的分配量、保密性、用户界面可达性由部署核实。

[外部接口](../theories/HFExternal.v)连接下列输入。

- 字段定义为每个引用指定语法位置和片段许可。字段作者负责标全 URI 槽位，`generated` 按实际产生的字节逐一检查。
- 服务身份验证器负责证书解析、信任锚、链验证、IDNA 和 [RFC 6125 §6](https://www.rfc-editor.org/rfc/rfc6125.html#section-6) 的 DNS 匹配，输出带类型的标识。HTTP 层从请求源构造参考身份。二进制 IP 地址不得由 DNS 名代替。证书失败时还要执行 HFAuthority 对各类客户端的处置要求。
- [RFC 1951](https://www.rfc-editor.org/rfc/rfc1951.html) 块解码器提供精确消费边界和符号序列。[RFC 1952](https://www.rfc-editor.org/rfc/rfc1952.html) 成员的可选字段、标识、头校验、LZ77 回溯复制、数据校验和长度由 `header`、`members` 和 `format` 联合约束。此处未验证具体外部库。

## 双向实验后补充的约束

[双向收发](../theories/HFH1DuplexPolicy.v)联合核对 HTTP/1.0 错误分帧、转发 426 的必备控制信息和分块上传。即使 HEAD 等响应没有正文，HTTP/1.0 带 Transfer-Encoding 也必须按分帧故障处理，处理后不能再发送请求。处理代理若保留 426，须提供自身的 Upgrade 和连接选项。无法支持升级时的本地错误不能冒充同状态转发。

[HFProxy](../theories/HFProxy.v) 中的 Own 现在区分本跳重新选择的消息分帧与供连接控制的字段。Transfer-Encoding 作为本跳新生成的分帧字段可以不另列同名连接选项，仍须验证来自本跳配置。TE 和 Upgrade 必须声明连接选项。两个角色的独立选择及此次解释见[双向实验](../experiments/hf-viii/duplex/README.md)。

### 独立抽查后的组合要求

* 源站按方法注册信息使用 [registered_processing](../theories/HFCacheAdmission.v)。缓存本地命中时先以 local_hit 绑定同一候选表示和无条件状态，再判断是否求值。对会直接返回 301 或 404 的请求，通配条件不能单独产生 304。参见[条件处理边界](hf-independent-common.md)。
* 转发队列在接收和发出时都验证最终状态为 200 至 599。解析出三位数不足以许可发送。[HTTP/2 复核](hf-independent-h2.md)另列缩窗后对空终结帧的处理条件。默认合规判定使用 [HFH2DebtHistory](../theories/HFH2DebtHistory.v) 的 sender_complies，after_reduction 只适用于一次缩窗后没有新设置的区间。
* HTTP/3 使用推送前，依次用 [reply 和 fulfilled](../theories/HFH3PushChecked.v) 关联解码字段、额度、承诺历史和推送流。须提供同一连接上的真实历史。对先到的推送流、冲突和取消，见[推送抽查](hf-independent-h3.md)。接受早期数据后须同时检查[普通设置和 QPACK 容量](hf-h3.md)。

[HTTP/2 流量历史](../theories/HFH2FlowHistory.v)的 history 描述一跳、一个发送方向、活动流集合固定期间的成功事件。成员变化时结束区间，保留连接余额和仍然活动的流余额，新流使用当时的初始值。先做帧、流状态、设置有效性和错误处理，再核算成功步骤。balances 将任意交错的窗口增量、设置变化和 DATA 消费归并为连接及单流的净变化。blocked 排除负债时的非空 DATA。它采用宽松读法，允许负窗口下的空终结帧，因此只用于核算余额。合规判定改用 HFH2DebtHistory 的严格历史，strict_history 证明严格历史都满足这里的 history。[四条发送路径复验](../experiments/hf-viii/streams/assessment.md#flow-control-follow-up)采用了不同的补额策略。

### 目标来源与字段清理

* HTTP/1.1 先校验 Host 数量及语法，再按原目标形式确定来源。绝对形式的 authority 优先。连接选项点名的首部和尾部均须移除。对 origin-form 被点名的 Host，[HFRoles](../theories/HFRoles.v) 给出普通 FwdReq 的限制。[HFGatewayHost](../theories/HFGatewayHost.v) 的 routed 另给出固定反向网关策略。先按入站目标和接受条件决定是否提供服务，再由路由配置给出下游 Host。cleanup 核对两个字段区段清理后的空值和新请求的独立来源。
* 对同源不同拼写，[HFGatewayProjection](../theories/HFGatewayProjection.v) 同时核对原目标、替换后的 URI、来源等价、路径、查询和星号形式约束。variant 给出 A:443 到 a 的 HTTPS 示例。这条路径仅处理控制数据，不能跳过原字段校验。H3 的方法专用目标禁止生成 :authority，星号请求使用普通 Host，见 HFTranslateTarget.h3_asterisk。
* [HFTranslateIngress](../theories/HFTranslateIngress.v) 的 checked_forward 用于 HTTP/2 到 HTTP/1.1 的原目标转发。原字段列表先满足接收约束和两种来源的 HTTP(S) 语法。只运行 forward 会遗漏 Host 中的 userinfo。仅有一个 Host 且无 :authority 时，view 在目标计算中补出控制数据。不得回写收到的压缩块或把这个接收例外用于直接生成请求。双值冲突时，非源站按方案归一化。继续处理需有偏离理由，即使继续也优先使用 :authority。wire 核对 HTTP/1.1 序列化，其他字段、消息体、逐跳和路由许可仍分开核对。

## 集成复审后的选择与事件次序

### 条件转发和范围

1. 用原始字段和原始 Connection 选项判断入站条件，保留接收顺序。[HFFieldPolicyRoute.Removed](../theories/HFFieldPolicyRoute.v) 对头部和尾部做同一次逐跳清理。无缓存处理权限的转发者不求值。若转发，用 [HFRelayScope.conditions](../theories/HFRelayScope.v) 对照原始和出站条件，不能只检查清理后的字段。允许逐行传送，也允许按序合并可组合的标签列表。即使是本跳新生成的连接选项也不能把条件变成逐跳字段。其他字段仍适用 HFRepr.OptScopeWith。
2. 当入站 Connection 指定实际存在的条件时，no_conflicting_option 排除静默删除及重新标作连接选项两条路径。若同时使用 HFProcessing.FwdKeeps 和 HFProxy.FwdReq，注意其精确行相等前提仅适用于保留原行的策略。合并行时应在规范化前后证明 preserved，并对其他字段单独检查转发条件。
3. 先按状态判断能否出现内容和尾部区段，再处理具体字段。204、304 即使第二个字段区段为空，仍须检查该区段本身是否允许。不能先过滤尾部再判消息合法性。对 206 用 [HFReceive.Holds206](../theories/HFReceive.v) 检查位置，清理后若失去必要的 Content-Range 或多段封装，见 [HFRelayPartial](../theories/HFRelayPartial.v)。
4. 缓存扩充客户端的 If-None-Match 列表后，用 HFCacheValidateUpdate.union_reuses_update 检查只命中新增标签的 304。此时返回更新元数据的完整 200，不能因原请求带 Range 再次截取。客户端原无列表时，缓存自行验证是另一条路径。

### 缓存和连接终止

1. 每个缓存使用自己收到的状态事件。[HFCacheStatusDelivery.run](../theories/HFCacheStatusDelivery.v) 的 route 由请求发出时的连接、流或响应槽绑定决定。不能因下游取消而将随后收到的成功写入状态配给另一请求。每次插入或成功验证都须结束本段失效投影，再用 HFCacheMutation.received 核对完整消息与插入。对存活的旧变体，验证事实须发生于最后一次失效后。
2. 处理 QUIC 停止事件时先确定同流的角色、方向、已处理历史及发送状态。使用 [HFH3SignalPolicy.immediate](../theories/HFH3SignalPolicy.v) 或 resumed。自愿取消、回应 STOP 和服务器取消分别用 client_signal、reactive 和 origin_action。出站采用原始码检查复制建议，入站只将 received 解释后的证据交给重试决策。传输层不自动提供处理历史。
3. [HFDrainHistory.audited](../theories/HFDrainHistory.v) 采用同一连接上最新通知在前的完整序列。count 取收到首条通知时已绑定的全局槽位数，不能事后取队列末尾。核对每个上游键和终局的来源。不同连接允许重复使用同一数值的流号。局部失败的状态码、是否重试及选用另一条连接均需另证其合法性。
