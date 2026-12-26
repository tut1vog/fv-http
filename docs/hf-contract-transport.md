# HF-L3 传输、压缩与跨版本接口审计

适用于客户端、服务器及代理的每一跳。下列限定名对应 `theories/模块名.v`。外部事实由实施方绑定到实际连接，HTTP 结论由规约推导。验收项是对适配器的测试要求，尚未对实际网络栈执行。

## 1. TCP 与 H1

* 平台交付每条连接生命周期的 `HFH1DetailTransport.binding`（`http_id, transport_id, peer : nat`），每方向的 `sent received : list bytes` 和 `completed : bool`。按应用层字节记录，TLS 控制记录不计入。两个方向分别满足 `delivery`，即 `concat sent = concat received ++ rest`，完成时 `rest = []`。按连接核对 `duplex`。H2 的 TCP 适配也需此保证。
* 实施方给出连接上限 `limit : nat -> nat`、对端标识及实际建连、半关闭、断开事件。HTTP 按 `HFH1DetailTransport.can_open` 检查连接池，按 `HFH1Lifetime.client_lifetime`、`server_lifetime`、`recover` 处理关闭与重试。读方向结束不推出写方向关闭。明文正常 FIN 与异常丢失分开记录。
* HTTPS 交付握手完成、应用数据、经验证的关闭通知及传输丢失。按 `HFH1Channel.https` 核对目标、首发授权和事件次序，按 `HFH1Channel.step` 将 PeerAlert 映为 EFin、TransportLost 映为 ELost。仅收到 TCP EOF 不能替代 TLS 关闭通知。平台还须兑现 `HFH1DetailTransport.protected_hop` 的机密性、完整性和认证。
* 外部变换 `HFH1TransferEnd.transforms` 的 `codec : bytes -> bytes -> bytes -> Prop` 依次取编码条目、输入、输出。对注册的每种变换给出参数、合法字节对和错误行为。注册资料见 `HFH1CodingRegistry.authority`。HTTP 检查条目顺序、chunked 使用次数及位置、块边界、尾部和关闭定界。不能把 `terminated` 的 `closed` 当作平台自报的消息完整性。
* 验收时拆分、合并同一字节序列，分别注入正常关闭、无通知截断、读半关闭后回复。核对 `HFH1DetailTransport.in_order`、`HFH1CoverageLifecycle.tls_end` 与实际解析余量。缺口在于 `established` 只约束同时存活的相同 HTTP 标识映向相同传输和对端，未排除不同标识误用同一底层连接。`delivery false` 也允许空余量，不能据此判断截断位置。

## 2. TLS 与 H2

* TLS 提供 `HFH2EnvelopeTLS.handshake` 中的版本、ALPN 报价及结果、SNI 支持与发送事实、替代信号，另给套件编号、能力、握手后消息、对端证书和地址。域名目标来自请求，偏离建议的理由来自本地决策记录。证书依据可接 `HFExternal.interface`。HTTP 按 `basic`、`tls12`、`suite_choice`、`post_receive` 和 `origin_reuse` 分别检查适用条件。
* `HFH2Control.negotiated` 要求 TLS 报价含 h2、排除 h2c 且选中 h2。明文 `Clear known` 需有目标支持 H2 的先验依据。按 `HFH2StartCompletion.start` 核对 URI 方案，另按 `HFH2Control.read_preface`、`HFH2FrameCompletion.established`、`HFH2Envelope.extract` 和 `HFH2AuditSession.run` 检查启动、分帧和流状态。TCP 到达顺序不替代 SETTINGS、ACK、窗口和错误范围判断。
* 验收时用同一 ALPN 成功记录配不合格版本、错误目标和缺失前言分别重放。`start` 单独不检查证书、TLS 能力及前言。部署必须用同一连接的完整证据联查。另测半帧断开和窗口缩小后的 DATA，不能把传输可写当作 HTTP 流量额度。
* 仅用 HFH2EnvelopeTLS.early_request 会留下任意命题 follows_8470。[HFH2Early](../theories/HFH2Early.v) 的 initiate 和 via 分别用于用户代理与转发者。输入是连接前言之后的完整帧序列和实际落入早期数据的前缀长度。annotated 检查每帧边界，按流标记 HEADERS、CONTINUATION 和 DATA，再按原连接次序解压。控制帧不单独标记请求。TLS 拒绝与 HTTP 425 必须分开处理。网关还须结合 HFH3SessionEarly.gateway 和 proxy_response 核对源站支持、等待和转交义务。参见 [RFC 8470 §§3–6](https://www.rfc-editor.org/rfc/rfc8470.html#section-3)。

## 3. QUIC 与 H3

* QUIC 提供连接标识、版本、TLS 版本、ALPN、对端身份、每个流的编号、方向、额度、有序去重字节、FIN、RESET_STREAM、STOP_SENDING、确认和连接关闭事件及相应错误码。完整方向投影 `list (nat * byte)` 满足 `HFH3Transition.transport_services`，即三项安全保证及每流收发序列相同。不同流可交错。中断时保留已交付前缀和独立结束原因。
* HTTP 按 `HFH3AuditControl.handshake`、`HFH3Session.discovery`、`request_on` 检查版本、报价中的 h3 和目标资格。按 `HFH3Transport.identifiers` 检查编号小于 2^62 与模 4 分类，再由 `first_uni` 读首整数定类型。两端控制流首帧见 `HFH3Session.established`，关键流关闭见 `HFH3Audit.peer_end`。按 `HFH3RequestPath.finished_message` 要求普通完整消息有 NormalFin 和合法事件序列。
* 逐请求提供 `pieces : list HFH3SessionEarly.level`、握手完成时点、拒绝与重启记录。只要含 ZeroRTT 就按 `HFH3SessionEarly.early` 处理。HTTP 负责 `permitted`、`restart`、`forward`、`gateway`、`retry_425`。核对混合保护级别请求、拒绝后重启和 425 重试，重试不得再次使用早期数据。
* 恢复时关联同一会话保存的参数、当前 SETTINGS 原始键值对和实际接受结果。`HFH3ControlSettings.compatible` 要求所有旧配置允许的动作在新配置仍合法。`HFH3Resumption.compliant` 合并设置安装、兼容性与 QPACK 容量检查。测试记住非零容量后更改或遗漏容量，分别记录各层诊断。
* [HFH3BaseResume.base_ok](../theories/HFH3BaseResume.v) 将 1、6、7 三个基本设置接入兼容性检查。all_limits 核对表容量、阻塞流上限和声明的字段段限额。按禁止降低限额的解释核对设置 6，同时允许发送方有理由地超过建议值。扩展按 combined 加入额外行为，不能以空域消除基本检查。扩展本身的输入完整性仍需单独证明。关闭早期数据只能覆盖禁用配置。另须用实际事件验证 RESET 后不得补成正常 FIN，跨流换序可接受而同流换序不可接受。`quic_order` 仅描述完整投影，无法独自验证中断轨迹。

## 4. 压缩状态归属

* 实施方提供内存与整数界限、敏感字段和共享主体策略。外部库若执行压缩，须能对同一输入重建每步状态、输出及失败。动态表、引用、阻塞状态与解压结果均由 HTTP 线上的历史决定。
* H2 每连接每方向从 `HFHpackAudit.start` 的对应上下文开始。记录完整字段块、SETTINGS 和 ACK。按 `HFH2Compression.transition` 在收到 ACK 时更新确认上界，按 `HFHpackLimits.accepts` 限制索引、名称、值和表大小的整数值与编码字节数。验收时交错双向块，缩表至零后重用旧索引，核对 `HFH2Compression.invariant` 并检查失效引用被拒。
* H3 按 `HFQpackBridge.from_peer` 初始化编码器，按 `from_local` 初始化解码器，参数 1 和 7 缺省均为零。按 `HFQpackTransit.history` 保留在途编码指令字节，按 `HFH3Audit.observed`、`trace` 核对来源。按 `HFH3Delivery.consume` 检查同流顺序、引用可用性和反馈。测试指令分片、两条相同阻塞段、队首取消与迟到插入。
* 缺口在于裸 `HFQpackDecode.decoder_step` 不能证明输入来自指定流，`HFQpackTransit.synchronized` 要求在途字节已空。不能要求任意时刻两张表相等。跨跳按 `HFTranslateMarks.covers` 核对清理后每次出现的字段与禁止索引标记，包含同名同值而标记不同的重复项。

## 5. 扩展与代理适配

* 扩展提供者交付版本、编号、语法、默认值、双方能力信号和语义影响。实施方提供按连接及本地处理时点记录的原始协商事件。H2 的 `HFH2StartCompletion.permitted` 对改变核心的操作要求理由与同连接同扩展更早的肯定信号。H3 的 `HFH3ExtensionUse.active` 使用 `settings_signal` 时，`observed : nat -> side -> nat -> nat -> option bool` 按连接、端、扩展、时点查询，两端均须 Some true。
* 测试跨连接复用信号、单边开启、使用后才同意和未知帧占据首个 SETTINGS 位置。核对 `HFH3SessionPolicy.unknown_not_settings`。缺口在于历史信号的存在无法单独证明当前仍有效，信号提取、撤销及语义变化分类须与具体扩展和实际状态相符。
* H1 下游到 H2/H3 上游按 `HFTranslateQueue.key` 记录版本、连接、流号及对应槽位的方法。`terminal : key -> result -> Prop` 必须来自该流终局，`local : slot -> Response.response -> Prop` 必须符合本地失败响应规则。按 `routed`、`verified`、`run` 核对路由、结果和队首释放。测试乱序完成、不同连接同号流、伪造失败和信息响应。
* 单独使用 run 没有绑定原始请求和实际字段。[HFTranslateLedger.audited](../theories/HFTranslateLedger.v) 逐个核对下游请求与出站目标、接收流上的实际响应和选择保留的字段值。owner 绑定下游序号，no_substitution 排除正文、所选字段或本地回复替换。调用者须提供完整记录和字段保留策略。信息响应、尾部、允许的改写和本地错误选择依据仍须另查。`HFH3Adapt.headers` 的 `bind : nat -> nat -> Prop` 也需来自实际承诺与 push ID 分配。`HFH3Adapt.goaway` 未从入站通知推导出站界限，须另查目标跳处理历史，不能照抄编号。
* CONNECT 的外部输入 `connected : bytes -> Prop` 绑定目标 authority 与已建立的直连，转发时递归核对上游成功握手。按 `HFTranslateTunnel.ready`、`routed`、`relay` 检查双腿，按 `pending` 测试拒绝和接受前零交付。仅凭目标字符串无法区分同目标并发连接，须由连接和流日志证明归属，另核对双向关闭。

## 6. HTTP/3 取消的交付边界

外部 QUIC 依赖为 [RFC 9000 §3.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-3.1) 的发送状态和 [§3.5](https://www.rfc-editor.org/rfc/rfc9000.html#section-3.5) 的停止请求。每个连接、流和方向分别交付错误码、FIN、确认和丢失事件。适配器须明确 RESET 是由传输自动产生还是由调用方产生。

* 先按 `HFH3StopDelivery.on_stop` 检查实际状态、输出者和输出，再取 `HFH3CancelWire.hear` 的应用视图。Ready 和 Send 必须产生一次 RESET。若由适配器负责，可直接使用 adapter_must_emit。已发 FIN 但尚未确认的数据可延后处理，出现丢失时核对 deferred_loss。即使应用不再读取，QUIC 仍负责统计在途数据的流量控制消耗。
* 按 `HFH3CancelWire.server_signal` 和 client_signal 核对实际数值。Other 267 仍是拒绝码。使用 trusted_rejection 时须提供同一请求的完整处理历史以及所有相关信号的来源。代理一旦将请求交给可能采取行动的组件，不能把上游的拒绝直接用作自己未处理的证据。
* [独立复验](../experiments/hf-viii/streams/assessment.md#quic-cancellation)核对适配器负责输出的路径。传输自动回复路径必须另行核对自动事件，避免在 HTTP 层重复发送。
