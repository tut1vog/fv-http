<!-- HTTP 协议形式化 HF：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1295 -->
- **HTTP 协议形式化 HF 的最终目标。** 开发者无需查阅原始 HTTP RFC，仅依据形式化规约及明确声明的外部依赖，即可独立实现合规的客户端、服务器及代理。规范追溯、语义完整性与实现充分性（HF-L1 至 HF-L3）都是最终验收要求，可执行规约（HF-L4）可选。项目负责人已于 2026-12-26 批准 HF-M2，HF 闭合并转入维护模式，见[验收记录](hf-acceptance.md#最终批准)。目标见 [`hf-goals.md`](hf-goals.md)。

<!-- entry results-main 1300 -->
- **HTTP 协议形式化 HF-I-A（HF01–HF10）。** HF 把 HTTP 核心协议的规范性语义写成 Rocq 定义，独立于请求走私研究。第一轮把 RFC 9110 的条件请求、范围请求与 200、206、304、412、416 的生成规则合成一个规范关系 `HFProcessing.Processing`，分 MUST 与 SHOULD 两级（另有对缓存义务的宽松读法），保留 RFC 允许的多种行为。由已有定义组合成的参考算法在两级上都可靠（`HFProcessing.exec_recommended`、`HFProcessing.exec_sound`）；上下文良构、基础响应至多一个 Content-Type 时关系非空，且关系不是函数。`Conditional.eval_pre` 的裁决与独立写出的 §13.2.2 双向对应。过程中发现旧定义有四处与 RFC 不符，已在原模块修正。规范关系对 RFC 文字的忠实性由逐条追溯和评审支持，不是定理。见 [`hf-i-a-v1.md`](hf-i-a-v1.md)。

<!-- entry results-main 1310 -->
- **HTTP 协议形式化 HF-I-B（HF11–HF20）。** 请求方法（RFC 9110 §9）与状态码（§15）的规范语义。应用的状态是抽象的，方法语义是关系 `HFMethod.MethodSem`；请求所要求的变化与副作用分开，Safe 与 Idempotent 只约束前者。每个标准错误状态有适用情形与响应义务。两部分接入 HF-I-A 后，不带条件的响应不再是自由参数，合并后的关系 `HFExchange.Exchange` 同时给出响应与资源状态；If-Match 不成立时资源不变（`HFExchange.if_match_protects`）；任何路径给出的最终响应都满足分帧约束（`HFExchange.exchange_framed`）。4xx 本身不表示资源不变，只有定义上表明请求未被执行的状态码才有这一结论。见 [`hf-i-b-v1.md`](hf-i-b-v1.md)。

<!-- entry results-main 1320 -->
- **HTTP 协议形式化 HF-I-C（HF21–HF30）。** 请求一侧：客户端可以发送的请求 `HFClient.ClientReq`，客户端与代理各自的自动重试规则，以及 PUT、OPTIONS、TRACE 的其余义务。在所要求的变化这一层，幂等请求的丢失尝试不论没有执行还是完整执行，再执行一次都与只执行一次相同（`HFClient.retry_as_asked`）。请求生成、读取与回答合并为一次往返 `HFTurn.Turn`，客户端可以发送的请求都有遵守全部 SHOULD 的回答（`HFTurn.turn_nonempty`，前提见报告）。见 [`hf-i-c-v1.md`](hf-i-c-v1.md)。

<!-- entry results-main 1330 -->
- **HTTP 协议形式化 HF-I-D（HF31–HF40）。** 中间代理与客户端的响应处理，HF-I 至此收尾。代理转发是关系 `HFProxy.FwdReq` 与 `HFProxy.FwdResp`；客户端经一个代理与源服务器完成往返时，看到的就是源服务器所选的最终响应（`HFRelay.relay_sees`），存在可转发的请求和适当的源服务器回答时，这次往返可以完成（`HFRelay.relay_complete`）。执行方法之前的检查写成关系，针对源服务器实际收到的请求，并接入完整往返；适当回答的存在性由应用数据的合法性推出（`HFTrip.checked_direct_nonempty`、`HFTrip.checked_relay_nonempty`，其余前提见报告）。另有 URI-reference 的解析、自动重定向与循环、错误响应的恢复、范围请求与部分响应的合并。过程中修正旧定义的两处偏差。见 [`hf-i-d-v1.md`](hf-i-d-v1.md)。

<!-- entry results-main 1340 -->
- **HTTP 协议形式化 HF-II-A（HF41–HF50）。** 资源、URI 与目标确定（RFC 9110 §4、§7）。http 与 https URI 的合法性、规范化、等价与 origin 有统一定义，两个 URI 何时等价有完整刻画（`HFOrigin.equivalent_iff`）。客户端所指的 URI 就是源服务器还原出的 URI，直接发送或经过任意多个不补全主机名的代理都成立（`HFRouted.direct_target`、`HFRouted.chain_target`）。谁有权回答写成关系 `HFAuthority.Authoritative`，名称解析与证书验证是外部事实；客户端检查证书时，它在实际使用的通道上读到的回答就是权威的（`HFRouted.answer_on_channel`）。另有网关、隧道与拦截代理的区别、下一跳的选择和主机名补全。过程中修正旧定义的两处偏差。见 [`hf-ii-a-v1.md`](hf-ii-a-v1.md)。

<!-- entry results-main 1350 -->
- **HTTP 协议形式化 HF-II-B（HF51–HF60）。** 字段系统与通用消息语义（RFC 9110 §5、§6）。列表、quoted-string 与参数按含义与文字的关系定义，读取算法对文法允许的每种写法都正确（`HFSyntax.recv_iff`、`HFSyntax.params_read`）；合并多行字段保持通用列表的读取结果（`HFField.combine_elems`）。抽象消息不依赖协议版本，一个请求的三种写法是同一条消息（`HFMessage.one_message`）；发送方写出的消息在每一跳都逐字节读回（`HFExact.direct_exact`、`HFExact.relay_exact`）。按标准字段定义，trailer 不能改变 header，已作出的决定因此不变（`HFTrailer.choices_stand`）。源服务器生成的 Date 与字段重复规则接入直接往返与经一个代理的往返（`HFGenerate.generated_direct`、`HFGenerate.generated_relay`）。过程中修正旧定义的三处偏差。见 [`hf-ii-b-v1.md`](hf-ii-b-v1.md)。

<!-- entry results-main 1360 -->
- **HTTP 协议形式化 HF-II-C（HF61–HF70）。** 表示语义（RFC 9110 §8）。媒体类型的每种合法写法都读出同一含义（`HFMedia.media_read`）；按列出的次序逆向解码得到原来的数据（`HFRepr.representation_data`）。源服务器遵守强弱标签的规则时，两次 GET 的强标签相同则内容相同（`HFValidator.strong_same`）；Last-Modified 在 RFC 给出的条件下也是强验证器（`HFValidator.lm_strong_same`）。multipart/byteranges 的各种合法布局都被接受，并且只有一种读法（`HFReceive.holds_one`）。直接往返中，客户端解码后得到原来的数据，类型、语言与验证器不变（`HFValidator.rep_arrives`）。过程中修正旧定义的两处偏差。见 [`hf-ii-c-v1.md`](hf-ii-c-v1.md)。

<!-- entry results-main 1370 -->
- **HTTP 协议形式化 HF-II-D（HF71–HF80）。** 请求与响应的上下文字段（RFC 9110 §10）和认证框架（§11）。challenge 列表的两层逗号不产生歧义，每份合法的字段值恰有一种读法，参数跨行也在内（`HFAuth.challenges_read`、`HFAuth.field_received`）。执行认证检查的服务器对缺少有效凭据的请求，在 SHOULD 级只能回答带有适用 challenge 的 401，且方法没有执行（`HFAccess.auth_refused`）；这样的回答总是存在（`HFAccess.auth_exists`，前提见报告）。客户端按收到的 challenge 重发请求后，直接或经一个代理，源服务器读到的就是认证方案为该 challenge 给出的凭据（`HFAccess.auth_direct`、`HFAccess.auth_relay`）；方案没有扩展保护空间时，自动复用的凭据仅用于原有 origin（`HFAccess.stays_home`）。认证算法与凭据真伪是外部契约。一个请求可以同时满足本轮对请求字段的全部要求（`HFRequestFields.context_request`）。过程中修正旧定义的一处偏差。见 [`hf-ii-d-v1.md`](hf-ii-d-v1.md)。

<!-- entry results-main 1380 -->
- **HTTP 协议形式化 HF-II-E（HF81–HF90）。** 内容协商（RFC 9110 §12）。服务器怎样选择表示是关系 `HFNegotiate.Negotiates`，允许忽略字段、回答 406 或把选择交给客户端；参考算法在 SHOULD 级满足它（`HFNegotiate.choose_ok`）。四个偏好字段的每份合法文字恰有一种读法（`HFAccept.accept_read`、`HFAccept.prefs_read`）。RFC 对权重留有余地时，服务器在一次协商中使用同一个裁决，按固定的裁决，选择「没有合用的表示」合法，当且仅当没有合用的可用表示（`HFNegotiate.by_406`；服务器仍可忽略偏好，不必回答 406）。在直接往返中，服务器认为合用的表示，客户端按收到的字段判断也可以合用（`HFNegotiated.negotiated_trip`）；这样的往返总是存在（`HFNegotiated.trip_exists`，前提见报告）。Vary 说明选择的依据：请求与存储的响应在所列字段上一致时，服务器作出同样的选择（`HFVary.vary_reuse`、`HFNegotiated.negotiated_reuse`），供后续的缓存阶段直接引用。见 [`hf-ii-e-v1.md`](hf-ii-e-v1.md)。

<!-- entry results-main 1390 -->

- **HTTP 协议形式化 HF-III-A（HF91–HF100）。** HTTP/1.1 的消息分帧与一次交换的双向字节执行（RFC 9112），是里程碑 HF-M1-H1 的第一阶段。一条消息恰好占用输入的一个前缀，不同接收方在同一位置切开（`HFOctets.req_octets`、`HFServerRead.server_agree`、`HFClientRead.client_agree`）；接收方何时可以接受、拒绝或等待，出错后连接怎样处理，由 `HFServerRead.ServerSays` 与 `HFClientRead.ClientSays` 等关系规定。响应属于第一个还没有最终响应的请求（`HFAssoc.owner_spec`）。连接在任意字节处中断时，客户端读出的总是服务器为这个请求所写响应的前若干条；服务器等待或不回答就关闭时，客户端读不出响应（`HFDuplex.trip_source`）。以关闭定界的正文被截断时无法察觉（`HFDuplex.cut_by_close`）。字节层面合法的执行总是存在（`HFDuplex.trip_exists`）；HF-I-D 的直接往返在列明的条件下是完整的合规交换（`HFDuplex.direct_compliant`）。见 [`hf-iii-a-v1.md`](hf-iii-a-v1.md)。

<!-- entry results-main 1400 -->

- **HTTP 协议形式化 HF-III-B（HF101–HF110）。** 增量读取与流式传输（RFC 9112 §6–§8）。头部收齐并通过检查之后，接收方可以交付已到达的正文；不论字节怎样切分、之后到达什么，交付的总是最终正文的开头（`HFGiven.req_course`、`HFGiven.rsp_course`）。发送方可以在不知道长度时分批发送，每一步都能继续写成完整的合法消息（`HFSend.rsp_sent_can_end`）；提前停止时，以 chunked 或 Content-Length 分帧的消息不会被当作完整（`HFSend.rsp_sent_stopped`）。在一次交换中，任一方交付的数据都属于对方发送的同一条消息（`HFFlow.flow_request`、`HFFlow.flow_response`）。逐批判断的参考算法与拿到全部输入后的一次性读取总是给出同样的结果（`HFIncr.feed_once`、`HFIncr.client_feed_once`）；任意合法的服务器读出请求时也是如此，提前拒绝时有两个明确的条件（`HFIncr.serving_once`）。见 [`hf-iii-b-v1.md`](hf-iii-b-v1.md)。

<!-- entry results-main 1410 -->

- **HTTP 协议形式化 HF-III-C（HF111–HF120）。** 持久连接与连接的生命周期（RFC 9112 §9）。一条字节流读作一串消息，任意两个合法的服务器对相同位置上的请求与边界没有分歧，即使其中一个拒绝了请求（`HFSeq.sequence_agree`）；服务器接受的第 i 个请求就是客户端发送的第 i 个（`HFConn.conn_requests`）。任何一端说过 `close` 之后，两端都不再处理或发送新的请求（`HFServerConn.request_halts`、`HFServerConn.close_said_closes`、`HFClientConn.client_shut`）。响应按请求的次序写出，但不要求先回答再读取（`HFServerConn.server_replies`）。见 [`hf-iii-c-v1.md`](hf-iii-c-v1.md)。

<!-- entry results-main 1420 -->

- **HTTP 协议形式化 HF-III-D（HF121–HF130）。** 多个请求与响应的关联（RFC 9112 §9.3.1、§9.3.2）。在两端组成的连接上，客户端读出的第 i 组响应就是服务器为第 i 个请求写出的那一组，逐条对应，包括 1xx（`HFMulti.conn_responses`）；前提是服务器不在客户端发送请求之前写出响应，并且拒绝时按客户端请求的方法分帧。服务器只对安全方法并行处理（`HFPipe.MayProcess`）；客户端的流水线节奏与重试规则（`HFPipe.Pace`、`HFPipe.RetryPlan`）。模型内见证：服务器在读到 HEAD 之前拒绝、响应带正文且不写 `close` 时，客户端把正文读作下一个请求的响应（`HFMultiEx.blind_head`）。见 [`hf-iii-d-v1.md`](hf-iii-d-v1.md)。

<!-- entry results-main 1430 -->

- **HTTP 协议形式化 HF-III-E（HF131–HF140）。** Expect 与提前响应（RFC 9110 §10.1.1、§15.2，RFC 9112 §9.3、§9.5）。一次交换两端的定时执行（`HFExpect.XStep`）：头部与正文的发送和接收、1xx 与最终响应的决定、写出和读取、任何一方的停止与关闭，都是同一次运行中分开的事件（`HFExpectEx.expect_timeline`）。等待 100 的客户端在得到 100 或最终响应、或者放弃等待之前不发送正文（`HFExpect.compliant_held`）；服务器拿到不带后续字节的头部后欠一个回答，只有 100 或最终响应能解除，103 之类的其他 1xx 与之后到达的正文都不能（`HFExpect.owed_answered`、`HFExpect.due_kept`）；客户端读出的响应就是服务器决定的，且组成 HF-III-D 的一组（`HFExpect.received_decided`、`HFExpect.decided_one_group`）；提前响应之后要保持连接，服务器必须读完整个请求，且请求与响应都允许持久连接（`HFExpect.next_kept`）。进展义务写成完成契约（`HFExpect.Settled`），任何前缀都能满足它（`HFExpect.settle_any`）。见 [`hf-iii-e-v1.md`](hf-iii-e-v1.md)。

<!-- entry results-main 1440 -->

- **HTTP 协议形式化 HF-III-F（HF141–HF150）。** 代理在两条独立连接上的执行（RFC 9110 §7.6、§10.1.1、§15.2，RFC 9112 §9.3）。下游与上游各是一次 HF-III-E 交换（`HFProxyRun.proxy_runs`），代理按 HF-I-D 的 `FwdReq` 改写请求，下游请求未收完就可以开始上游发送，但不发出未收到的内容（`HFProxyRun.causal_kept`、`HFProxyRunEx.stream_up`）；客户端得到的响应是转发的或代理自己的（`HFProxyRun.given_source`），完整时转发的部分正是 `FwdAll` 允许的一组（`HFProxyRun.proxy_fwd_mix`），下游给出最终响应前读到的上游临时响应都已处理，之后关闭也不解除（`HFProxyRun.handled_kept`）；代理的 Expect 义务与源服务器分开：收到完整头部即触发，正文是否随头部提前到达不影响（`HFProxyRun.ProxyDue`、`HFProxyRun.proxy_due_any`、`HFProxyRunEx.early_body_e`），由转发头部或只凭头部给出自己的最终响应满足，自己的 100 不解除义务（`HFProxyRun.ProxyMet`、`HFProxyRunEx.local_100_open`），「立即」的等待限制只部分覆盖；代理自己的 407 带有适用于它和当前请求的挑战（`HFProxyRun.local_407_auth`，接入 `HFAccess.Challenged`）；入口 `HFProxyRun.CompliantPRun` 继承两侧的合规条件并能投影出来（`HFProxyRun.compliant_down`、`HFProxyRun.compliant_up`），上游是源服务器，其最终响应满足源服务器的决定依据（`HFProxyRun.upstream_basis`、`HFExpect.origin_basis`）；两条连接各自关闭与复用，下游不与 HTTP/1.0 客户端保持连接（`HFProxyRun.down_next`、`HFProxyRunEx.independent_e`）。见 [`hf-iii-f-v1.md`](hf-iii-f-v1.md)。

<!-- entry results-main 1450 -->

- **HTTP 协议形式化 HS-O44 的定义修改。** 按 HS-O44 的评审裁决修改 HF 的连接语义（RFC 9112 §2.2、§8、§9.5，RFC 9110 §15.5.9，RFC 9293 §3.6）。正常 FIN 现在蕴涵对端已结束发送、其字节已全部到达，半关闭保留（`HFConn.conn_fin`、`HFConn.fresh_no_fin`）；零字节或被忽略的空行不是不完整请求，空闲连接上不会得到 400（`HFServerRead.idle_no_400`）；空闲连接上的 408 是连接级记录 `HFSeq.entry` 的 `Idled`，有独立来源，写出后只剩关闭、不切换协议，与请求级记录分开计数（`HFServerConn.log_idled`、`HFServerConn.idled_closes`、`HFMulti.conn_log_split`）；请求级拒绝要求作出时的输入已开始请求（`HFServerConn.refused_begun`）。它与客户端在途请求的竞争仍可达（`HFMultiEx.idle_crosses`），`Steady` 仍然推不出（`HSRefuse.done_can_pass_sent`）。见 [`hf-o44-impl-v1.md`](hf-o44-impl-v1.md)。

<!-- entry results-main 1460 -->

- **HTTP 协议形式化 HF-III-G（HF151–HF160）。** 协议切换与隧道（RFC 9110 §7.8、§9.3.6、§15.2.2，RFC 9112 §6.1、§6.3、§9）。服务器的切换步骤要求响应组满足 `HFDuplex.SwitchOk`：组内响应都不带 CL 与 TE；101 的 Upgrade 合乎协议标识语法，只切换到请求列出的协议（协议名不区分大小写，版本逐字节比较）；带 Connection: upgrade；HTTP/1.0 不切换；100-continue 先发 100。服务器只在取到的最后一个请求上切换，客户端只在读到自己请求的这类回答时切换（`HFSwitch.server_switch`、`HFSwitch.client_switch`）；切换或关闭之后两端都不再处理 HTTP（`HFSwitch.server_over`、`HFSwitch.client_over`）。联合执行 `HFSwitch.GStep` 以新协议的契约 `HFSwitch.proto` 为参数，在两个方向各加一条新协议字节流；客户端在切换成功后，或切换等待中且协议许可时，才发送新协议字节，切换被拒绝后不再发送（`HFSwitch.refused_no_early`、`HFSwitch.pending_needs_permit`）。HF-III-C 的联合执行是它的一部分，没有新协议字节时它就是 HF-III-C 的联合执行（`HFSwitch.jrun_grun`、`HFSwitch.grun_jrun`），一般情形两端对应的连接结论不能直接搬过来（`HFSwitchEx.grun_not_jrun`）。服务器切换后剩下的输入是客户端为新协议写的字节，或者以流水线请求的文本开头（`HFSwitch.switch_boundary`）；切换后的输出是全部响应组的文本接新协议字节（`HFSwitch.down_server`）。在一个声明了外部契约、许可提前发送的抽象协议下，两条见证说明双方可以把同一段字节交给不同的协议（`HFSwitchEx.pipelined_into`、`HFSwitchEx.early_read_as_http`）。CONNECT 的 200 形成隧道，403 不形成（`HFSwitchEx.connect_e`、`HFSwitchEx.connect_refused`）。隧道中介盲转发两侧的字节（`HFSwitch.tunnel_blind`），关闭时区分检测、尝试的成功与失败、关闭与丢弃（`HFSwitch.tunnel_flushed`、`HFSwitch.tunnel_settle_any`）。见 [`hf-iii-g-v1.md`](hf-iii-g-v1.md)。

<!-- entry results-main 1470 -->

- **HTTP 协议形式化 HF-III-H1（HF-R3、HF-R4）。** 持久连接上每一次交换的 Expect、提前响应、请求消费与放弃（RFC 9110 §10.1.1、§15.2，RFC 9112 §9.3、§9.6）。服务器可以先读请求的头部（`HFSeq.Reads1` 的 `R1_head`），之后读完内容才记录这个请求（`R1_rest`），也可以停止读取（`R1_drop`）；在读内容之前可以决定并写出 1xx 或最终响应（`HFServerConn.SStep` 的 `W_early`），它们和之后的响应合成这个请求的一个响应组。客户端可能在请求被记录之前，甚至在一个永远不会被记录的请求上读到响应，所以连接层的字节区间与生命周期改为在 `HFServerConn.vgroups`、`vdone` 上陈述；不用新步骤的运行就是原来的运行。源服务器读内容这一步的 100-continue 义务是运行上的谓词 `HFExpectConn.EPath`（不是 Expect 的完整合规定义）：请求的头部曾经单独出现在输入中（`HFExpectConn.HeadAlone`，不论用哪条读法），读它的内容之前必须已经为这个请求（`HFExpectConn.AnsweredNow`，前一个请求的 100 不算）决定 100 或最终响应；时机分三档（`HFExpectConn.elevel`：内容消费前、内容到达前、并已写出），后两档需要调度假定，只有第一档时对「不得等待」是部分覆盖；提前最终响应只依赖请求头（`HFExpectConn.EarlyDec`，外部关系）。这一义务不会让服务器卡住（`HFExpectConn.can_answer`），代理不受约束（`HFExpectConn.proxy_free`），等待内容的服务器不合规（`HFExpectConnEx.waiting_breaks`）；整条连接的合规运行 `HFExpectConn.EJPath` 是 `JRun`，它的服务器步骤构成 `EPath`（`HFExpectConn.ejpath_epath`）；完成契约 `HFExpectConn.ConnSettled` 要求提前回答而未记录的请求以关闭收束（`HFExpectConn.settled_dropped`）。下一个请求只在读完整个请求、且请求允许连接继续时开始读；关闭的提前最终响应与停止读取之后不再有记录（`HFExpectConn.bodying_next`、`HFExpectConn.halted_fixed`）。读到自定界的最终响应时，不论之后关闭还是切换，这一组已经全部写出，字节区间此后保持（`HFLife.final_written`、`HFLife.final_written_closed`、`HFLife.final_kept`、`HFLife.final_kept_closed`）。见 [`hf-iii-h1-v1.md`](hf-iii-h1-v1.md)。

<!-- entry results-main 1480 -->

- **HTTP 协议形式化 HS-O51 的审查（请求限制与提前拒绝）。** 按 HS291 交叉评审交给 HF 的审查项，依据 RFC 9112 §3、§6.3，RFC 9110 §5.4、§9.3.2、§15.5.14、§15.5.15，RFC 6585 §5 独立裁决。任意的 `HFServerRead.limits` 是过度近似：超限判断是服务器的外部契约（`HFLimits.LimitExceeded`），但 414、431、413 的协议对象必须已经出现，分别是请求目标已开始、字段行已开始、请求行已完整（`HFLimits.LimitBasis`）。`HFDuplex.AnswersFor` 原来把请求行未完整等同于方法未知，排除了对目标很长的 HEAD 按 HEAD 定界的 414，现已放宽为允许按已确定的方法定界（`HFDuplex.MethodFixed`），原有运行全部保留。基础关系之外，给出拒绝与限制的条件集合 `HFLimits.RfcRefusalPath`（不是完整的 RFC 合规服务器执行域）：日志第 `i` 条拒绝可以追到产生它的步骤与输入（`HFLimits.refusal_source`），限制拒绝按报文的方法定界，HEAD 没有正文（`HFLimits.rfc_limit_head`），有一条实际触发 414 的运行（`HFLimits.limit_run`），HS291 的配置不在其中（`HFLimits.short_not_ok`）。RFC 9110 没有要求请求级 408 关闭，关闭是可选策略 `HFLimits.CloseOn408`。方法未确定时拒绝正文的义务属于联合运行，由 HS 的 `HeadKnown` 承载。见 [`hf-o51-v1.md`](hf-o51-v1.md)。

<!-- entry results-main 1490 -->

- **HTTP 协议形式化 HF-III-H2 第 0 部分（IV478 的三项移交）。** 代理转发的长度条件 `HFProxy.FwdReq` 的 `fq_length` 回到 RFC 9110 §8.6：长度文本合乎 `1*DIGIT`、数值等于正文长度，前导零允许（`HFProxy.leading_zero_length`），原来的规范十进制要求保留为发送器的更强性质 `HFProxy.canon_length`。目标没有 authority、Connection 点名 Host 时（不只是 origin-form，见 `HFRoles.named_forms`）分四段陈述：发送方是否违规不作判定，§7.6.1 是否直接禁止登记为解释决定；中间节点的清理义务成立；清理后 HF 的转发关系与合法输出不兼容（`HFRoles.host_gone_invalid`、`HFRoles.proxy_host_named_unsent`），这是 HF 定义推出的不可达性，不是 RFC 规定的，「代理自己回应」只是模型的保守处置；网关以用户代理身份有自己的 Host（`HFRoles.gateway_host`），但 Host 的独立来源没有形式化。端角色、代理或网关、消息方向分为三个概念（`HFRoles.endpt`、`HFRoles.ikind`、`HFRoles.mdir`），转发义务按后两者分派（`HFRoles.Duty`），Via 的强度按 RFC 9110 §7.6.3 区分（`HFRoles.responses_signed`、`HFRoles.gateway_may_not_sign`）。见 [`hf-iii-h2-v1.md`](hf-iii-h2-v1.md)。
- **HTTP/1.1 代理双连接。** `HFInterleaveEx.expect_relay` 展示了代理在两端都没有写出正文时转发请求头。两侧分别满足 `Steady` 和 `Framings` 时，`HFInterleave.read_source` 将下游读到的响应追溯到本地契约或上游服务器的响应组。见[第 6 节](hf-iii-h2-v1.md#6-双连接执行)。
- **HTTP/1.1 流式转发。** 在已知请求和响应起点时，`HFRelayFlow.streamed` 约束不改变内容的转发。`HFRelayFlowEx.before_complete` 给出先转发首字节的运行，`HFRelayFlowEx.finish_relay` 给出后续完整转发与来源核对。见[第 7 节](hf-iii-h2-v1.md#7-双向流式转发)。
- **HF 消息层与缓存。** [HTTP/2](hf-h2.md) 和 [HTTP/3](hf-h3.md) 各自核对字段、数据帧与正常消息边界。[HTTP/1.1 逐跳切换](hf-iii-h2-v1.md#10-一次完整切换与双向中继)给出 CONNECT 和 Upgrade 的代理联合见证。[缓存更新](hf-cache-range.md)覆盖片段与失效。
- **HF 版本转换。** [请求目标、字段和消息内容](hf-translation.md)连接三个版本的消息约束。另见[直接 CONNECT](hf-iii-h2-v1.md#103-不经过上游-http-的-connect)和[缓存年龄](hf-cache-age.md)。
- **HF 字段压缩、连接与缓存。** [HPACK](hf-hpack.md) 和 [QPACK](hf-qpack.md) 处理字段块。另见 HTTP/2 的[流状态](hf-h2-state.md)与[帧约束](hf-h2-envelope.md)、[缓存再验证](hf-cache-validate.md)。
- **HF 通用合规。** [发送与接收、扩展登记和勘误](hf-conformance.md)连接到 [HTTP/1.1](hf-h1-coverage.md)、[HTTP/3 会话](hf-h3-session.md)与[缓存策略](hf-cache-policy.md)。
- **HF 消息语义。** 对照[字段](hf-field-policy.md)、[请求](hf-request-policy.md)、[响应](hf-response-policy.md)、[跨协议响应顺序](hf-translation.md#多路响应回到同一-http11-连接)与[HTTP/3 转换](hf-h3-transition.md)。
- **HTTP/1.1 接收入口。** [方法无关的定界和连续输入](hf-ingress.md)限定早期 CONNECT 证明的适用范围。另见 [HTTP/1.1 封装](hf-h1-detail.md)与 [HTTP/2 从前言到响应的见证](hf-h2-detail.md)。
- **HF 来源核对。** [七份 RFC 的位置索引和勘误](hf-trace.md)核对 1305 个关键词位置、742 个章节入口与 36 条勘误的声明。索引不能替代逐项语义审查及独立实现验证。
- **HTTP/1.1 消息起点与协议切换。** `HFPositions.every_request` 和 `HFPositions.every_response` 从运行证据定位转发消息。`HFCut.client_boundary` 在保留无主输入等条件下给出客户端的切换位置。`HFTunnelLink.through` 把逐跳切换边界与隧道盲转发相接。见[第 8 节](hf-iii-h2-v1.md#8-消息定位与切换)。
- **HF 最终角色入口。** [入口清单](hf-role-entry.md)对客户端、服务器、代理和网关分别说明合规判定要组合哪些规约、哪些定义只供局部证明、哪些参数由实现选择、哪些条件由外部提供。补写接口的[定向独立复核](hf-final-review.md)以定理连接到原有角色关系。
- **HTTP/2 负窗口的默认判定。** `HFH2DebtHistory.sender_complies` 在交错的 SETTINGS、WINDOW_UPDATE 与 DATA 上按 RFC 9113 §6.9.2 的严格读法判断发送方。从未负债的零窗口允许空的终结 DATA，负债后恰好回到零仍然禁止，恢复为正后重新允许。宽松读法由 `HFH2FlowHistory.history` 保留。

<!-- entry results-proved 1500 -->
- HF01–HF10（HF-I-A）：RFC 9110 §13–§15 请求处理的规范关系；条件裁决与 `eval_pre` 的双向对应（`HFConditional.prec_should_iff`、`HFConditional.prec_must_char`）；参考算法的可靠性与关系的非空性；各响应的适用条件；旧定义四处偏差的修正与回归。全部不含公理，导入闭包只含 RFC 层。

<!-- entry results-proved 1510 -->
- HF11–HF20（HF-I-B）：方法分类表的准确性；各方法成功响应的必要条件；HEAD 与 GET 的对应；状态码的类、分帧、重定向与错误义务；方法语义与 HF-I-A 关系的合并及其非空性（前提见报告第 6 节）。全部不含公理。

<!-- entry results-proved 1520 -->
- HF21–HF30（HF-I-C）：客户端请求关系及其非空性；GET、DELETE 的成功与正文无关；PUT 的约束、部分 PUT 与重定向；OPTIONS、TRACE；重试规则与重试的无害性；双向往返。全部不含公理。

<!-- entry results-proved 1530 -->
- HF31–HF40（HF-I-D）：执行方法之前的检查；代理转发请求与响应的参考算法可靠；URI 解析与 RFC 3986 的全部例子；直接往返与经一个代理的往返，及其非空性；重定向循环的检测；部分响应的合并得到原表示。全部不含公理。

<!-- entry results-proved 1540 -->
- HF41–HF50（HF-II-A）：URI 与 authority 的解析、规范化的幂等、等价的刻画；目标还原与 `Spec.effective_authority` 的一致性；https 的权威性离不开证书；错投请求的拒绝；目标在代理链上保持不变，补全主机名时只有主机变长；往返与通道的对应。全部不含公理。

<!-- entry results-proved 1550 -->
- HF51–HF60（HF-II-B）：字段值通用文法的读写；多行合并保持通用列表的读取结果；消息逐字节读回；扩展字段的忽略与转发；抽象消息在客户端、服务器与代理之间保持；版本的选择；trailer 的生成与使用；Date 的义务与完整往返。全部不含公理。

<!-- entry results-proved 1560 -->
- HF61–HF70（HF-II-C）：媒体类型的读写与等同；内容编码的次序与解码；Content-Location 在两个方向上的作用；Content-Length 的含义；强弱验证器的义务与用途；multipart/byteranges 的唯一读法；整个表示的直接往返。全部不含公理。

<!-- entry results-proved 1570 -->
- HF71–HF80（HF-II-D）：challenge、credentials 与 auth-param 的读写；401、407 与两类凭据字段的义务；代理消费或转交凭据；两轮认证的往返；Expect 的合法处理；From、Referer、User-Agent、TE、Allow、Location、Retry-After、Server 的生成与读取。全部不含公理。

<!-- entry results-proved 1580 -->
- HF81–HF90（HF-II-E）：权重、Accept、Accept-Charset、Accept-Encoding、Accept-Language 的读写与有效权重；协商关系与参考算法；RFC 4647 的 Lookup；Vary 的生成与选择依据；200、206、300、304、406 与协商的组合；从偏好到所得表示的直接往返；响应式协商；415 与 Accept-Encoding。全部不含公理。

<!-- entry results-proved 1590 -->

- HF91–HF100（HF-III-A）：请求与响应占用的字节；分帧决策与读取关系一致；服务器与客户端的接受、拒绝、等待与不完整，以及之后的连接；400 与关闭的义务；响应与请求的关联；双向单次交换的存在性，与 HF-I-D 直接往返的联系；HF-R1 的复核。全部不含公理。

<!-- entry results-proved 1600 -->

- HF101–HF110（HF-III-B）：chunked、Content-Length 与关闭定界的正文部分到达时可以交付的数据，及其最大值；分批到达与分批交付；分批发送、结束与提前停止；发送方选择分帧方式的规则；与双向交换 `Trip` 的组合。全部不含公理。

<!-- entry results-proved 1610 -->

- HF111–HF120（HF-III-C）：§9.3 的持久判断；一串消息的读取，出错后继续或停止；服务器与客户端各自的连接状态与关闭义务；两端组成的连接；HF-III-A 的一次交换是其中的运行。全部不含公理。

<!-- entry results-proved 1620 -->

- HF121–HF130（HF-III-D）：两端逐条的响应关联；安全方法的并行处理；流水线的发送节奏与重试。全部不含公理。

<!-- entry results-proved 1630 -->

- HF131–HF140（HF-III-E）：Expect 与 100 (Continue) 的时序；提前的最终响应；双方停止与关闭。全部不含公理。

<!-- entry results-proved 1640 -->

- HF141–HF150（HF-III-F）：代理在两条连接上的联合执行；请求正文流式转发；响应转发与本地响应的混合；代理自己的 Expect 义务与 407 认证挑战；继承两侧合规条件的入口；两条连接各自结束。全部不含公理。

<!-- entry results-proved 1650 -->

- HS-O44 的定义修改：FIN 的双端对应与半关闭；空闲连接与已开始请求的区分；连接级 408 的来源、关闭与计数；HF-III-C 到 HF-III-F 的复核。全部不含公理。

<!-- entry results-proved 1660 -->

- HF151–HF160（HF-III-G）：协议切换的合法条件；两端切换的条件、三种切换状态与不可逆性；以新协议契约为参数的联合执行，与 HF-III-C 联合执行的关系；新协议字节的发送资格与切换点的字节边界；协议归属的两条见证；CONNECT 的隧道与拒绝；隧道中介的盲转发与关闭。全部不含公理。

<!-- entry results-proved 1670 -->

- HF-R3、HF-R4（HF-III-H1）：请求先读头部再读内容；提前响应与响应组的合并；客户端可读组 `vgroups` 上的联合不变量与字节区间；源服务器在连接运行上读内容这一步的 Expect 义务（回答绑定当前请求、按字节触发、三档时机、提前决定的外部契约）、不阻塞与角色差异；整条连接的合规运行与完成契约；上一次交换的结束状态与下一次的开始；读完即关闭、读完即切换时的区间保持；具体字节上的见证与反向回归。全部不含公理。

<!-- entry results-proved 1680 -->

- HS-O51 的审查：超限的外部契约与协议对象的必要条件；方法已确定时的定界；按日志序号的拒绝来源；条件集合中限制拒绝的定界与 HEAD 无正文；实际触发 414 的运行；请求级 408 关闭的可选策略；HS291 配置的回归。全部不含公理。

<!-- entry results-proved 1690 -->

- HF-III-H2 第 0 部分：代理转发长度条件回到 RFC 9110 §8.6；Connection 点名 Host 时的四段陈述与四种目标形式的区分；端角色、代理或网关、消息方向的区分与义务分派；Via 的两种强度。全部不含公理。
- HF-III-H2 第 1 部分：双连接运行的两侧投影、跨请求序号的来源追溯和正文前转发 Expect 请求头的见证。
- HF-III-H2 第 2 部分：双向正文前缀约束、流式响应来源与完整读取的衔接。具体运行覆盖提前写出、等待后续字节、完成转发和改变分块。
- HF-III-H2 第 3 部分：多消息转发位置、已记录读取的游标、切换响应与新协议数据共同到达、两跳隧道来源和关闭后的字节稳定性。

<!-- entry roadmap-done 2100 -->
| HTTP 协议形式化 HF-I-A（HF01–HF10） | RFC 9110 §13–§15 的请求处理与响应决策：处理上下文、条件求值准入与顺序、2xx 例外、Range 适用性、统一规范关系、参考算法的可靠性与非空性、逐条追溯；`scripts/check-hf.sh`。后续：HF-II（RFC 9110 其余语义）至 HF-VIII（组合、覆盖审计、独立实现实验与冻结），终止条件见 [`hf-goals.md`](hf-goals.md) | [`hf-i-a-v1.md`](hf-i-a-v1.md) |

<!-- entry roadmap-done 2110 -->
| HTTP 协议形式化 HF-I-B（HF11–HF20） | RFC 9110 §9 与 §15：方法分类、各方法的状态变化与回答、状态码的适用情形与义务、重定向、模式切换接口、与 HF-I-A 的合并、逐条追溯 | [`hf-i-b-v1.md`](hf-i-b-v1.md) |

<!-- entry roadmap-done 2120 -->
| HTTP 协议形式化 HF-I-C（HF21–HF30） | RFC 9110 §9 的请求一侧：请求生成、正文限制、安全方法、自动重试、PUT 约束与部分 PUT、OPTIONS、TRACE、双向合并、逐条追溯 | [`hf-i-c-v1.md`](hf-i-c-v1.md) |

<!-- entry roadmap-done 2130 -->
| HTTP 协议形式化 HF-I-D（HF31–HF40） | 请求处理前置检查、代理转发、Max-Forwards、客户端接收、URI 解析、自动重定向、错误响应、单代理完整往返、HF-I 的逐项归属 | [`hf-i-d-v1.md`](hf-i-d-v1.md) |

<!-- entry roadmap-done 2140 -->
| HTTP 协议形式化 HF-II-A（HF41–HF50） | RFC 9110 §4、§7：URI、规范化、origin、目标确定、权威性、中间组件角色、消息路由、逐条追溯 | [`hf-ii-a-v1.md`](hf-ii-a-v1.md) |

<!-- entry roadmap-done 2150 -->
| HTTP 协议形式化 HF-II-B（HF51–HF60） | RFC 9110 §5、§6：字段定义、通用文法、多行组合、扩展、限制、抽象消息、版本、trailer、Date、消息生成、逐条追溯 | [`hf-ii-b-v1.md`](hf-ii-b-v1.md) |

<!-- entry roadmap-done 2160 -->
| HTTP 协议形式化 HF-II-C（HF61–HF70） | RFC 9110 §8：表示、媒体类型、字符集、内容编码、语言、位置、长度、验证器、multipart、逐条追溯 | [`hf-ii-c-v1.md`](hf-ii-c-v1.md) |

<!-- entry roadmap-done 2170 -->
| HTTP 协议形式化 HF-II-D（HF71–HF80） | RFC 9110 §10、§11：Expect、From、Referer、User-Agent、TE、Allow、Location、Retry-After、Server、认证文法与各角色的认证义务、逐条追溯 | [`hf-ii-d-v1.md`](hf-ii-d-v1.md) |

<!-- entry roadmap-done 2180 -->
| HTTP 协议形式化 HF-II-E（HF81–HF90） | RFC 9110 §12：主动与响应式协商、权重、四个偏好字段、Vary、协商后的各种响应、完整往返、逐条追溯 | [`hf-ii-e-v1.md`](hf-ii-e-v1.md) |

<!-- entry roadmap-done 2190 -->
| HTTP 协议形式化 HF-III-A（HF91–HF100） | RFC 9112 的消息分帧、错误处理、不完整消息、响应关联与双向单次交换 | [`hf-iii-a-v1.md`](hf-iii-a-v1.md) |

<!-- entry roadmap-done 2200 -->
| HTTP 协议形式化 HF-III-B（HF101–HF110） | RFC 9112 §6–§8：增量解码、部分到达的消息、分批交付、分批发送、分帧方式的选择 | [`hf-iii-b-v1.md`](hf-iii-b-v1.md) |

<!-- entry roadmap-done 2210 -->
| HTTP 协议形式化 HF-III-C（HF111–HF120） | RFC 9112 §9：持久判断、一串消息的读取、两端的连接状态、关闭义务 | [`hf-iii-c-v1.md`](hf-iii-c-v1.md) |

<!-- entry roadmap-done 2220 -->
| HTTP 协议形式化 HF-III-D（HF121–HF130） | RFC 9112 §9.3.1、§9.3.2：响应的逐条关联、并行处理、流水线节奏、重试。后续：HF-III-E（Expect 与提前响应） | [`hf-iii-d-v1.md`](hf-iii-d-v1.md) |

<!-- entry roadmap-done 2230 -->
| HTTP 协议形式化 HF-III-E（HF131–HF140） | RFC 9110 §10.1.1、§15.2，RFC 9112 §9.3、§9.5：一次交换两端的定时执行、Expect 与 100、提前响应、停止与关闭。后续：HF-III-F（代理执行与合法改写） | [`hf-iii-e-v1.md`](hf-iii-e-v1.md) |

<!-- entry roadmap-done 2240 -->
| HTTP 协议形式化 HF-III-F（HF141–HF150） | RFC 9110 §7.6、§10.1.1、§15.2，RFC 9112 §9.3：代理的两条连接、合法改写、请求正文流式转发、响应转发与本地响应、独立关闭与复用。后续：HF-III-G（协议切换与隧道） | [`hf-iii-f-v1.md`](hf-iii-f-v1.md) |
<!-- entry roadmap-done 2250 -->
| HTTP 协议形式化 HS-O44 的定义修改 | RFC 9112 §2.2、§8、§9.5，RFC 9110 §15.5.9，RFC 9293 §3.6：FIN 的双端对应、空闲连接与不完整请求、连接级 408 | [`hf-o44-impl-v1.md`](hf-o44-impl-v1.md) |

<!-- entry roadmap-done 2260 -->
| HTTP 协议形式化 HF-III-G（HF151–HF160） | RFC 9110 §7.8、§9.3.6、§15.2.2，RFC 9112 §6.1、§6.3：101 与 CONNECT 的合法条件、两端切换与不可逆性、新协议字节的边界、隧道中介。后续：HF-III-H（多请求连接、Expect、提前响应、代理联合执行与响应流式转发） | [`hf-iii-g-v1.md`](hf-iii-g-v1.md) |
<!-- entry roadmap-done 2270 -->
| HTTP 协议形式化 HF-III-H1（HF-R3、HF-R4） | RFC 9110 §10.1.1、§15.2，RFC 9112 §9.3、§9.6：请求先读头部再读内容、提前响应、请求的消费与放弃、连接运行上的 Expect 义务、与连接复用条件一致。后续：HF-III-H2（HF-R5、HF-R7：代理联合执行与流式转发）、HF-III-H3（HF-R2、HF-R6） | [`hf-iii-h1-v1.md`](hf-iii-h1-v1.md) |
<!-- entry roadmap-done 2280 -->
| HTTP 协议形式化 HS-O51 的审查 | RFC 9112 §3、§6.3，RFC 9110 §5.4、§9.3.2、§15.5.14、§15.5.15，RFC 6585 §5：请求限制的协议对象、方法已确定时的定界、拒绝的来源、拒绝与限制的条件集合 | [`hf-o51-v1.md`](hf-o51-v1.md) |
<!-- entry roadmap-done 2290 -->
| HTTP 协议形式化 HF-III-H2 第 0 部分 | RFC 9110 §3.7、§7.6.1、§7.6.3、§8.6，RFC 9112 §3.2：代理转发的长度条件、Host 被点名为连接选项、代理与网关的角色区分。后续：第 1 部分见下行 | [`hf-iii-h2-v1.md`](hf-iii-h2-v1.md) |
| HTTP 协议形式化 HF-III-H2 第 1 部分 | 持久连接交错、请求头转发和有条件的响应追溯。流式转发见第 2 部分，后续仍需代理 Expect 时序和隧道接续 | [第 6 节](hf-iii-h2-v1.md#6-双连接执行) |
| HTTP 协议形式化 HF-III-H2 第 2 部分 | 双向正文流式转发和已读来源核对。剩余工作包括消息区间的覆盖、转换契约与中断处理 | [第 7 节](hf-iii-h2-v1.md#7-双向流式转发) |
| HTTP 协议形式化 HF-III-H2 第 3 部分 | 消息定位与客户端切换边界。已建立隧道接续接口，仍需端到端角色见证和中断覆盖 | [第 8 节](hf-iii-h2-v1.md#8-消息定位与切换) |
| HTTP 协议形式化 HF 最终整改（HF-F114–HF-F117） | 补写接口的定向复核、负窗口严格判定、四个角色的入口清单、实验输入固定归档。HF-M2 已批准，HF 闭合 | [`hf-final-review.md`](hf-final-review.md)、[`hf-role-entry.md`](hf-role-entry.md) |
<!-- entry theorems-lines 3700 -->

## HTTP 协议形式化 HF-I-A（HF01–HF10）

见 [`hf-i-a-v1.md`](hf-i-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFProcessing.recommended_allowed` | 遵守 SHOULD 的行为都是 MUST 级允许的行为 | 无 |
| `HFProcessing.allowed_lax` | 对缓存求值义务的严格读法包含于宽松读法 | 无 |
| `HFProcessing.exec_recommended`、`HFProcessing.exec_sound` | 参考算法的结果在两级规范关系之内 | 良构上下文；基础响应至多一个 Content-Type；前者还要求边界串合用 |
| `HFProcessing.processing_nonempty` | 总有一种允许的行为 | 良构上下文；每个可能的基础响应至多一个 Content-Type |
| `HFProcessing.allowed_not_unique`、`HFProcessing.recommended_not_unique` | 两级关系都不是函数 | 具体见证 |
| `HFConditional.prec_should_iff`、`HFConditional.hf_eval_verdict` | SHOULD 级裁决唯一，由 `eval_pre` 在 `hf_conds` 上算出 | 无 |
| `HFConditional.prec_must_char`、`HFConditional.prec_lax_char` | MUST 级与宽松读法各自多出的裁决的完整刻画 | 无 |
| `HFConditional.eval_pre_sound`、`HFConditional.cache_entries_sound` | `Conditional` 与 `CacheMore` 的入口与规范关系一致 | 源服务器；缓存上下文 |
| `HFProcessing.range_answer_allowed` | `AuditFixes.range_answer` 的结果是 MUST 级允许的 | 已准入，条件裁决已给出，边界串合用 |
| `HFProcessing.allowed_304`、`HFProcessing.allowed_412`、`HFProcessing.allowed_206`、`HFProcessing.allowed_416`、`HFProcessing.allowed_already` | 各响应的必要条件 | 无 |
| `HFProcessing.allowed_304_length` | 304 上的 Content-Length 等于所选表示的长度 | 良构上下文；基础响应是 200 |
| `HFProcessing.cache_forward_tags` | 缓存转发的 If-None-Match 中，每个标签来自客户端或同一目标的已存 200 | 良构上下文 |
| `HFProcessing.im_false_not_performed`、`HFProcessing.inm_false_only_304` | If-Match 为假时不执行方法；If-None-Match 为假的 GET、HEAD 只能得到 304 | 源服务器、已准入 |
| `HFProcessing.relay_never_evaluates`、`HFProcessing.early_answer_wins` | 中间代理不使用条件字段；重定向与早期错误优先于条件 | 相应角色 |
| `HFRegress.hf_d1`、`HFRegress.hf_d2`、`HFRegress.hf_d3`、`HFRegress.hf_d4` | 旧读法离开规范关系的四处，以及修正后的入口在同一请求上正确 | 具体见证 |

<!-- entry theorems-lines 3710 -->

## HTTP 协议形式化 HF-I-B（HF11–HF20）

见 [`hf-i-b-v1.md`](hf-i-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFMethod.standard_safe`、`HFMethod.standard_idempotent` | 分类表中的方法在任何应用上安全、幂等 | 无 |
| `HFMethod.unsafe_exact`、`HFMethod.not_idempotent_exact` | 表外的方法在一个应用上不安全、不幂等 | 具体应用 |
| `HFMethod.idempotent_repeat` | 重复任意次与一次的效果相同 | 方法幂等 |
| `HFMethod.safe_effect` | 安全方法的回答不改变资源；副作用不受约束 | 无 |
| `HFMethod.get_200`、`HFMethod.head_like_get`、`HFMethod.put_success`、`HFMethod.delete_success`、`HFMethod.connect_success`、`HFMethod.post_exceptions` | 各方法的响应与资源状态的关系 | 见各定理 |
| `HFMethod.not_applied_same`、`HFMethod.error_may_leave_traces` | 定义上表明请求未执行的错误码保持资源不变；其他 4xx 可能留下部分变化 | 状态码在 `not_applied` 中；具体见证 |
| `HFMethod.success_done`、`HFMethod.done_as_asked`、`HFMethod.done_idempotent`、`HFMethod.unstable_put` | 成功的 PUT、DELETE 实际做了什么，与所要求的变化何时一致、何时实际幂等 | 见各定理 |
| `HFExchange.exchange_framed`、`HFExchange.exchange_required` | 所有最终响应正确分帧，并带有状态码要求的字段 | 无 |
| `HFMethod.effect_nonempty` | 总有遵守全部 SHOULD 的回答 | `AppOk` |
| `HFStatus.interpret_class`、`HFStatus.interpret_interim` | 接收方不认识的状态码不改变类别与临时性 | 后者要求认识 101 |
| `HFStatus.follow_keeps_method`、`HFStatus.follow_changes_post`、`HFStatus.follow_safe` | 重定向时方法的变化 | 见各定理 |
| `HFStatus.server_ok_replies` | `Server.server_ok` 的响应序列满足 HF 的要求 | 无 |
| `HFExchange.method_ctx_wf` | 由方法语义构造的上下文良构 | `AppOk`、`PreOk` |
| `HFExchange.processing_realized`、`HFExchange.exchange_nonempty` | HF-I-A 允许的结果都能实现；总有回答 | 副作用关系是全的；后者还要求 `AppOk`、`PreOk` |
| `HFExchange.if_match_protects`、`HFExchange.if_none_match_protects` | 条件不成立时方法不改变资源 | 请求已准入；后者见定理 |

<!-- entry theorems-lines 3720 -->

## HTTP 协议形式化 HF-I-C（HF21–HF30）

见 [`hf-i-c-v1.md`](hf-i-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFClient.retry_as_asked` | 任意次丢失的尝试之后再执行一次，所要求的变化与只执行一次相同 | 标准的幂等方法；每次丢失的尝试或者没有执行，或者完整执行 |
| `HFClient.retry_post_proxy`、`HFClient.retry_post_client`、`HFClient.no_retry_of_retry` | 代理与客户端各自能否自动重试 | 后两条是 SHOULD 级 |
| `HFClient.retry_post_doubles` | 重试的 POST 可能执行两次 | 具体见证 |
| `HFClient.client_no_content`、`HFTarget.content_no_meaning` | GET、HEAD、DELETE 的正文：不经中间方发送；不影响成功的回答 | 见各定理 |
| `HFTarget.partial_put_success`、`HFTarget.moved_keeps_put` | 部分 PUT 的成功完成了所要求的替换；跟随 PUT 的重定向会重复 PUT | 应用契约 `PartialPut`；适当的重定向 |
| `HFTarget.put_fits`、`HFTarget.put_moved_redirects`、`HFTarget.partial_put_unsupported` | PUT 成功时表示符合约束；改到别处时重定向；不支持部分 PUT 时答 400 | 见各定理 |
| `HFTarget.trace_hides` | TRACE 的回答不透露敏感字段 | SHOULD 级 |
| `HFTurn.turn_nonempty` | 客户端可以发送的请求都能完成往返 | `AppOk`、`PreOk`、副作用关系是全的 |
| `HFTurn.retried_turn` | DELETE 或稳定的 PUT 重试后资源不再变化 | 副作用不改变资源；见报告第 5 节 |

<!-- entry theorems-lines 3730 -->

## HTTP 协议形式化 HF-I-D（HF31–HF40）

见 [`hf-i-d-v1.md`](hf-i-d-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFCheck.pre_from_ok`、`HFCheck.checked_turn` | 由检查得出的状态满足 `PreOk`；往返的非空性不再需要它 | `AppOk` |
| `HFProxy.relay_req_ok`、`HFProxy.relay_resp_ok` | 参考代理遵守全部 SHOULD | 代理的名字是 token；后者还要求没有正文的响应确实没有正文 |
| `HFProxy.no_second_pass`、`HFProxy.hops_bounded` | 不把转发过的请求再发给自己；带 Max-Forwards 的 TRACE、OPTIONS 转发次数有界 | 见各定理 |
| `HFProxy.interim_all_forwarded` | 1xx 全部转发 | 客户端用 HTTP/1.1；代理没有自己要求 100 |
| `HFReceive.direct_sees`、`HFRelay.relay_sees` | 客户端看到源服务器所选的最终响应 | 后者见定理中对代理的条件 |
| `HFProxy.fwd_sources`、`HFProxy.named_is_own` | 转发后的每个字段都有来源；被 Connection 点名的字段再次出现时是代理自己的 | 请求方向；响应方向见 `HFProxy.named_is_own_resp` |
| `HFRelay.relay_complete` | 源服务器的每个适当回答都能经代理送达客户端 | 请求可转发；回答可写成 HTTP/1.1，且不是 426；见报告第 5 节 |
| `HFTrip.checked_direct_nonempty`、`HFTrip.checked_relay_nonempty` | 接入前置检查的两种往返都存在 | `AppOk`、`AppWire`、副作用关系是全的；后者还要求代理能转发 |
| `HFAgent.episode_shown`、`HFAgent.episode_417` | 恢复最终失败时用户看到错误说明；417 之后去掉期待重发 | SHOULD 级 |
| `HFUri.parse_print`、`HFUri.remove_dots_idem`、`HFUri.redirect_fragment` | URI 的解析与写出互逆；去点段幂等；重定向继承片段 | 良构的 URI；以 `/` 开头的路径 |
| `HFAgent.redirect_req_ok`、`HFAgent.visited_intervenes`、`HFAgent.limit_intervenes` | 参考用户代理遵守全部 SHOULD；两种策略都会中止循环 | 无 |
| `HFAgent.recovers_same_ask`、`HFAgent.recovers_not_applied` | 恢复时方法、目标与正文不变；相应错误码的第一次请求没有执行 | 后者见定理 |
| `HFMultipart.multi_one`、`HFPartial.combined_whole` | multipart 正文只有一种分法；合并出完整长度时就是原表示 | 边界串不出现在任何部分里；各部分来自同一表示 |

<!-- entry theorems-lines 3740 -->

## HTTP 协议形式化 HF-II-A（HF41–HF50）

见 [`hf-ii-a-v1.md`](hf-ii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFResource.authority_iff`、`HFResource.http_uri_ok_iff` | 合法的 authority 与 http(s) URI 的判定 | 无 |
| `HFOrigin.origin_layers`、`HFOrigin.origin_lit_same` | 模型的 origin 等于先规范化 host 再按 §4.3.1 比较；不规范化的组件只会少认同源 | 合法的 http(s) URI |
| `HFOrigin.equivalent_iff`、`HFOrigin.equivalent_same_origin` | 等价的 URI 可以在哪些地方不同；等价则同源 | 前者要求合法的 http(s) URI |
| `HFTargetUri.target_kept` | 对方还原出的目标就是客户端所指的 URI | 不是 CONNECT；直接发给源服务器时连接的 scheme 与 URI 相同 |
| `HFRouted.direct_target`、`HFRouted.chain_target` | 直接发送与经过任意多个代理时目标不变 | 同上；代理不补全主机名；除最后一个外，每个代理都把这个目标转给另一个代理 |
| `HFRouted.relay_resource` | 源服务器操作的资源由客户端的 URI 决定 | 应用按 URI 的标识查找资源（`Names`）；一个代理 |
| `HFAuthority.https_needs_certificate`、`HFAuthority.https_not_by_address` | 没有有效证书就不是 https 的权威；HTTP/1.1 下与地址无关 | 后者不考虑替代服务 |
| `HFAuthority.route_ok`、`HFAuthority.served_secured`、`HFAuthority.other_origin_refused` | 服务器对目标的决定；https 只在合适的连接上回答；配置之外的 origin 用 421 拒绝 | 见各定理 |
| `HFAddress.writes_dec6`、`HFAuthority.ip_id_same` | IPv6 地址的每种写法解码为相同的十六个字节，给出同一 IP-ID | 合法的 IPv6 地址 |
| `HFRouted.answer_on_channel` | 在同一条通道上：服务器读到的是客户端为该 URI 发出的请求，还原出的目标就是这个 URI，处理或拒绝与路由决定一致；客户端读到的正是服务器写出的字节，其中的最终回答是权威的 | 直接往返；自动化客户端启用检查，没有另外接受的证书；连接告诉服务器的 scheme 与 URI 的相同 |
| `HFRouted.decided_on_channel`、`HFRouted.dropped_unanswered` | 拒绝时响应的状态码就是所决定的；断开时客户端读不到任何响应 | 直接往返 |
| `HFRouted.authoritative_trip` | 权威的 https 通道上，服务器接受请求 | 直接往返；权威的 https 连接；服务器了解自己的证书并为该 origin 配置 |
| `HFRole.gateway_as_proxy`、`HFRole.gateway_unsigned` | 网关与代理义务的关系 | 前者要求用户代理也可以发送该请求 |
| `HFRole.completed_rest`、`HFRole.full_name_kept` | 补全主机名不改路径与查询；完全限定的名称不变 | 无 |
| `HFRole.named_reduces`、`HFRole.named_target` | 没有补全时归结为原有的目标保持；补全时只有主机末尾多出域名 | 见各定理 |
| `HFRole.named_resource` | 补全后应用仍操作客户端所指的资源 | 假设应用把两个名称当作同一资源（`SameByName`） |
| `HFVia.via_reads`、`HFVia.via_elems_member` | 合法的 Via 成员不论空白与注释都读出同样的内容，注释内的逗号不拆分列表 | 无 |
| `HFRole.hide_ok` | 把内部主机换成假名是允许的编辑，且满足 SHOULD | 假名是合法的 received-by，也不是内部主机名 |

<!-- entry theorems-lines 3750 -->

## HTTP 协议形式化 HF-II-B（HF51–HF60）

见 [`hf-ii-b-v1.md`](hf-ii-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFSyntax.recv_iff`、`HFSyntax.respaced` | 列表的合法写法都读出同样的成员；改写成规范空白后成员不变 | 成员两端没有空白，逗号只在引号内；前者还要求字段值两端没有空白 |
| `HFSyntax.quoted_reads`、`HFSyntax.params_read`、`HFSyntax.bad_white_space` | quoted-string、参数读出所写的含义；坏空白不影响含义 | 写法合法 |
| `HFField.combine_elems`、`HFField.combine_reads` | 合并多行后，列表成员及其顺序不变；字段自己的读法结果也不变 | 前一行的引号已闭合；不是 Set-Cookie；后者要求读法满足 `CombineOk` |
| `HFExact.direct_exact`、`HFExact.relay_exact` | 直接往返与经一个代理的往返中，每一跳读出的消息与写出的逐字节相同 | 往返关系 `DirectVia`、`RelayVia` 成立（HTTP/1.1，Content-Length 定界） |
| `HFField.line_takes` | HTTP/1.1 读取器对字段值的处理符合规范关系 | 无 |
| `HFField.unknown_req_forwarded`、`HFField.unknown_resp_forwarded` | 代理原样转发不认识的字段 | Connection 没有点名，配置没有屏蔽 |
| `HFField.drops_same`、`HFField.protected_kept` | 客户端丢弃或截断过大的字段后，响应含义不变；受保护的标准字段不能丢弃或截断 | 客户端的判断满足 `DropContract` |
| `HFMessage.sent_reads`、`HFMessage.one_message` | 请求的含义在读取后不变；三种写法是同一条消息 | 不是 CONNECT；连接的 scheme 与 URI 相同；后者还要求方法、字段、正文与 trailer 相同 |
| `HFMessage.forward_means` | 转发保持方法、目标与面向所有接收方的字段 | 代理不补全主机名，下一跳是源服务器；正文相同还要求代理不作变换 |
| `HFMessage.close_delimited`、`HFMessage.length_incomplete` | 以关闭连接为界的响应何时完整；不足 Content-Length 的响应不完整 | 响应可以有正文；没有 Transfer-Encoding |
| `HFVersion.client_version`、`HFVersion.server_version`、`HFVersion.later_minor` | HF 的消息使用的版本符合规则；次版本 1 及以上的处理相同 | 双方支持的版本中 1.1 最高 |
| `HFTrailer.std_not_merged`、`HFTrailer.choices_stand` | 处理 trailer 之后 header 与依据它作出的决定不变 | 标准字段定义 |
| `HFTrailer.std_permitted`、`HFTrailer.trailer_gen_ok` | 哪些标准字段可以放进 trailer；预告后的 trailer 遵守全部 SHOULD | 后者要求分帧能承载 trailer，名称合法且定义允许 |
| `HFGenerate.stamp_ok`、`HFGenerate.relay_dated` | 源服务器生成的 Date 遵守全部 SHOULD；经过有时钟的代理总有 Date | 前者要求应用没有给出 Date |
| `HFGenerate.generated_direct`、`HFGenerate.generated_relay` | 遵守 Date 与重复规则的完整往返存在 | `AppOk`、`AppWire`、副作用关系是全的；后者还要求代理能转发 |
| `HFRegress.hf_d9`、`HFRegress.hf_d10`、`HFRegress.hf_d11` | 旧定义的三处偏差与修正后的行为 | 具体见证 |

<!-- entry theorems-lines 3760 -->

## HTTP 协议形式化 HF-II-C（HF61–HF70）

见 [`hf-ii-c-v1.md`](hf-ii-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFMedia.media_read`、`HFMedia.media_iff` | 媒体类型的合法写法读出所写的含义；文法与含义的关系一致 | 无 |
| `HFMedia.type_agreed` | 接收方采用的类型与发送方所说的含义相同 | 发送方给出了 Content-Type 且属实 |
| `HFRepr.representation_data` | 解码得到编码前的数据 | 编码不丢失信息；字段按应用次序列出编码 |
| `HFRepr.location_saves_get`、`HFRepr.put_not_reverse` | 指向资源的内容就是 GET 会得到的内容；PUT 不改变其他资源 | 前者要求 Content-Location 属实、响应带有完整表示且资源没有再变；后者要求成功且不是 202 |
| `HFValidator.strong_same`、`HFValidator.parts_same` | 强标签相同则数据相同；不同时间取得的部分属于同一表示 | 源服务器遵守 `TagsMarked` |
| `HFValidator.lm_strong_same`、`HFValidator.same_second` | Last-Modified 相同则数据相同；一秒内修改两次时不成立 | 前者要求 `LmStrong` |
| `HFRepr.location_partial` | 200 的 Content-Location 属实，对应的 206 也属实 | 200 带有完整表示 |
| `HFValidator.lm_not_after_date` | 任何人读出的 Last-Modified 不晚于 Date | 消息符合 `OriginDate` 与 `LastModSent` |
| `HFMultipart.range_text_iff` | Content-Range 的解析恰好读出全部合法文字 | 无 |
| `HFMultipart.multi_read`、`HFMultipart.part_one`、`HFReceive.holds_one` | multipart/byteranges 正文只有一种读法，折行也在内 | 分隔行不出现在任何部分里；各部分展开后的字段合法 |
| `HFReceive.legal_read` | 每份合法的 multipart 206 都有读法 | 各部分的 Content-Range 合法，长度相符 |
| `HFReceive.gen206_only` | 客户端读出的部分就是服务器发送的部分 | 响应符合 `Gen206` |
| `HFValidator.describe_ok`、`HFValidator.rep_arrives` | 遵守全部 SHOULD 的描述存在；直接往返后数据、类型、语言与验证器不变 | 编码不丢失信息；HTTP/1.1，Content-Length 定界 |
| `HFValidator.describe_sendable` | 参考算法写出的字段都符合字段文法 | 描述本身合法（`AboutOk`） |
| `HFRegress.hf_d12`、`HFRegress.hf_d13` | 旧定义排除的 multipart 布局、折行与数字写法，以及修正后的读法 | 具体见证 |

<!-- entry theorems-lines 3770 -->

## HTTP 协议形式化 HF-II-D（HF71–HF80）

见 [`hf-ii-d-v1.md`](hf-ii-d-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFAuth.challenges_read`、`HFAuth.challenges_one` | challenge 列表的合法文字读出所写的含义，且含义唯一 | 无 |
| `HFAuth.field_received`、`HFAuth.strict_less` | 各行组合后符合 RFC 严格文法的字段都被接受并读出同样的 challenge；接收方的兼容文法更宽 | 前者要求各行两端没有空白，引号已闭合 |
| `HFAuth.challenges_combined`、`HFAuth.parameters_go_on` | 合并两行或在逗号处拆开不改变合法性与含义；参数可以跨行 | 前一行的引号已闭合，各行两端没有空白；后者是具体见证 |
| `HFAuth.challenges_written`、`HFAuth.creds_written` | 每组合法的 challenge 与凭据都能写出并读回 | challenge 合法（`chal_ok`） |
| `HFAuth.twice_not_sent` | 同一参数名出现两次的 challenge 不能发送 | 无 |
| `HFAccess.auth_refused` | 凭据缺失、无效或不完整时，每个允许的回答都是带有适用 challenge 的 401，资源只有副作用 | `AuthExchange` 的 SHOULD 级 |
| `HFAccess.auth_exists`、`HFAccess.guard_answers` | 合适的拒绝存在 | `AppOk`、`GuardOk`、副作用关系是全的；后者见定理 |
| `HFAccess.guard_open`、`HFAccess.guard_not_enforced` | `guarded` 保留应用原有的全部回答，因此单独使用时不强制拒绝 | 后者是具体见证 |
| `HFAccess.info_meant`、`HFAccess.info_over_lines` | 认证信息由方案按整个区段的参数解释 | 响应符合 `InfoOk` |
| `HFAccess.challenge_applies` | 客户端读出的 challenge 中有适用于该资源的一个 | 响应是 401 或 407，符合 `Challenged` |
| `HFAccess.answer_exists`、`HFAccess.answer_sendable` | 客户端可以回应 challenge，回应仍是可发送的请求 | 客户端支持其中一种方案并有凭据；后者对 TRACE 要求凭据不属于敏感字段 |
| `HFAccess.stays_home`、`HFAccess.realms_apart` | 自动复用的凭据仅用于原有 origin，用户配置的凭据另行处理；不同 realm 是不同的保护空间 | 前者要求方案没有扩展保护空间，且这次发送不是直接回应 challenge |
| `HFAccess.proxy_stops`、`HFAccess.proxy_consumes`、`HFAccess.proxy_leaves` | 缺少代理凭据的请求不被转发；代理用掉自己的凭据；给源服务器的凭据保持不变 | 第一条是 SHOULD 级；其余见定理 |
| `HFAccess.auth_direct`、`HFAccess.auth_relay` | 第二轮中源服务器读到的凭据，是方案为它发出的一个 challenge 给出的 | 往返关系成立；后者要求两个字段没有被 Connection 点名 |
| `HFAccess.door_opens` | 完整的两轮认证存在 | 具体的应用与方案 |
| `HFRequestFields.expects_meant`、`HFRequestFields.head_not_waiting`、`HFRequestFields.head_exists` | 何时算期待 100；源服务器不会不发 100 就等待正文；总有允许的处理 | 见各定理 |
| `HFRequestFields.referer_made_ok`、`HFRequestFields.context_secure`、`HFRequestFields.referer_clean` | 参考的 Referer 遵守全部 SHOULD；带有安全页面 Referer 的请求，还原出的目标是 https；不含用户信息与片段 | 第一条要求引用页面的路径已去点段；第二条要求请求符合 `RequestContext` |
| `HFRequestFields.te_read`、`HFRequestFields.te_wants` | TE 的合法文字读出所写的含义；何时表示愿意接收 trailer | 前者要求编码的参数不名为 `q` |
| `HFRequestFields.context_request` | 一个请求同时满足本轮对请求字段的全部要求 | 具体见证 |
| `HFResponseFields.allow_405`、`HFResponseFields.allow_usable` | 405 的 Allow 列出支持的方法，不含被拒绝的方法；列出的方法在同一状态下不会因方法被拒绝 | 见各定理 |
| `HFResponseFields.location_redirects`、`HFResponseFields.location_fragment` | Location 的含义与重定向一致；片段的继承 | 见各定理 |
| `HFResponseFields.retry_read`、`HFResponseFields.retry_comes` | Retry-After 的两种写法各有唯一含义；等待总会结束 | 后者要求字段合法 |
| `HFResponseFields.err_fields`、`HFRegress.hf_d14` | 参考的错误响应符合本轮对响应字段的全部要求；旧写法的 Retry-After 没有读法 | 前者要求方法名合法 |

<!-- entry theorems-lines 3780 -->

## HTTP 协议形式化 HF-II-E（HF81–HF90）

见 [`hf-ii-e-v1.md`](hf-ii-e-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFAccept.accept_read`、`HFAccept.prefs_read` | 偏好字段的合法文字读出所写的含义 | 无 |
| `HFAccept.accept_written`、`HFAccept.prefs_written` | 合法的偏好都能写出，遵守全部 SHOULD | 名称合法，权重不超过 1 |
| `HFAccept.rated_iff`、`HFAccept.precedence_open` | 有效权重的全部取值可以算出；两个参数不同的媒体范围可以给出不同的权重 | 后者是具体见证 |
| `HFAccept.type_weight_same` | 等同的媒体类型权重相同 | 无 |
| `HFAccept.identity_excluded`、`HFAccept.empty_wants_none` | 不编码的表示何时不可接受；空的 Accept-Encoding 只接受不编码的表示 | 见各定理 |
| `HFNegotiate.choose_ok`、`HFNegotiate.choose_best` | 参考算法满足协商关系；它选出排序最高的合用表示 | 语言匹配方案合法（`RangesOk`）；后者见定理 |
| `HFNegotiate.by_406`、`HFNegotiate.by_suits` | 在固定的权重裁决下，选择 `NoneFits` 合法，当且仅当没有合用的可用表示；有表示合用时，发送的也合用 | 选择满足 `NegotiatesBy` |
| `HFNegotiate.not_406`、`HFNegotiate.suits_if_possible` | 有表示按每种读法都合用时，不能回答 406，发送的表示至少按一种读法合用 | 选择满足 `Negotiates` |
| `HFNegotiate.conflict_open` | 同一类型有零与非零两种权重时，发送与 406 都允许，但不能出自同一个裁决 | 具体见证 |
| `HFLookup.look_ok`、`HFLookup.looks_one`、`HFLookup.lookup_sent` | Lookup 的参考算法正确；除大小写外结果唯一；合用者中优先发送找到的语言 | 最后一条见定理 |
| `HFNegotiate.wishes_combined`、`HFVary.vary_combined` | 合并多行不改变偏好与 Vary 的含义 | 合并合法（`Combines`） |
| `HFVary.match_agrees`、`HFVary.match_conservative` | 已有的 Vary 匹配是逐行比较的情形；它匹配的，更宽的一致关系都匹配 | 无 |
| `HFVary.vary_reuse` | 匹配时选择相同 | 对缓存所用的一致关系，Vary 说明了依据（`SelectedBy`）；有意省略的字段也一致 |
| `HFVary.lines_differ`、`HFVary.narrow_not_wide` | 同样的成员分两行与写一行：RFC 允许匹配，已有的匹配不匹配；对较窄关系成立的依据对较宽关系可以不成立 | 具体见证 |
| `HFNegotiated.serve_exists`、`HFNegotiated.trip_exists` | 协商服务器对 GET、HEAD 总有合法的回答；完整的直接往返存在 | `ServerOk`、`NegotiatorOk`、GET 已实现并允许、副作用关系是全的；其余见报告第 2.3 节 |
| `HFNegotiated.negotiated_200`、`HFNegotiated.negotiated_206`、`HFNegotiated.negotiated_406` | 200 与 206 的内容来自选中的表示；406 时按服务器的裁决没有表示合用 | 响应满足 `NegExchange` |
| `HFNegotiated.negotiated_reuse` | 存储的响应与新请求匹配时，服务器的选择不变 | 服务器状态不变；缓存的一致关系不宽于 Vary 所依据的关系；有意省略的字段一致 |
| `HFNegotiated.ask_request`、`HFNegotiated.ask_read` | 加上偏好的请求仍可发送，没有语言控制能力时不含 Accept-Language；服务器读出的就是客户端的偏好 | 偏好合法；前者不含 TRACE |
| `HFNegotiated.negotiated_trip` | 客户端得到选中表示的数据，并按收到的字段判断它可以合用 | 直接往返的 GET，状态码 200；编码不丢失信息；媒体类型按标准规则比较 |
| `HFNegotiated.reactive_trip` | 从清单中取一项，得到对应的表示 | 清单属实（`ListTrue`） |
| `HFNegotiated.tells_apart`、`HFNegotiated.retry_accepted` | 客户端能得知 415 的实际原因是否为编码；按 Accept-Encoding 改用编码后不会再因此被拒绝 | 响应满足 `Refuses415` |
| `HFNegotiated.ex_trips`、`HFNegotiated.ex_refused`、`HFNegotiated.ex_short_vary` | 两次成功的协商与一次 406；漏掉语言的 Vary 会造成错误的复用 | 具体见证 |

<!-- entry theorems-lines 3790 -->


## HTTP 协议形式化 HF-III-A（HF91–HF100）

见 [`hf-iii-a-v1.md`](hf-iii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFOctets.req_octets`、`HFOctets.rsp_octets`、`HFOctets.rsp_octets_or_close` | 消息占用输入的一个前缀，后面的字节不影响读取；以关闭定界的响应占用全部输入 | 无 |
| `HFOctets.req_one_cut`、`HFOctets.req_not_early`、`HFOctets.rsp_not_early` | 所有合法读法切在同一位置；真前缀不是完整消息 | 见各定理 |
| `HFOctets.req_kind_reads`、`HFOctets.rsp_kind_reads` | 已有的读取关系恰好按 §6.3 的次序决定正文长度 | 见各定理 |
| `HFServerRead.server_reads`、`HFServerRead.server_agree`、`HFServerRead.server_keeps` | 服务器读出的请求与占用的字节；不同服务器读法一致；更多输入到达后读法不变 | 判断满足 `ServerSays` |
| `HFServerRead.strict_settled`、`HFServerRead.no_wait` | 严格文法下完整的请求不能等待，也不能当作不完整 | 见各定理 |
| `HFServerRead.no_limit_400`、`HFServerRead.limit_met` | 没有触及长度上限时，必须回答 400 的请求只能得到 400；413、414、431 必须以触及上限为条件 | 上限由服务器配置 |
| `HFServerRead.server_allowed`、`HFClientRead.client_allowed` | 补充 RFC 义务后的读取关系蕴含已有的 `Allowed` 与 `RAllowed` | 单方向；前者限连接打开，后者不含异常结束 |
| `HFClientRead.end_keeps_error` | 已确定的错误，不因连接结束而变成不完整的响应 | chunked 解码失败除外，§8 定为不完整 |
| `HFServerRead.only_400`、`HFServerRead.faulty_closes`、`HFServerRead.suspect_closes` | 必须回答 400 的情形；长度无法确定时必须关闭；CL 与 TE 同时出现时，处理后必须关闭 | 第一条的例外是在看到错误之前已触及长度上限 |
| `HFServerRead.server_says_ok`、`HFServerRead.server_exists` | 参考读取算法在任何输入上的判断都合法 | SHOULD 级；接收策略不接受冒号前的空白，并跳过开头的空行 |
| `HFClientRead.client_reads`、`HFClientRead.client_agree`、`HFClientRead.client_allowed` | 客户端读出的响应与占用的字节；读法一致；与已有的 `RAllowed` 一致 | 判断满足 `ClientSays` |
| `HFClientRead.client_faulty`、`HFClientRead.incomplete_stops`、`HFClientRead.byclose_lost` | 长度不合法时读不出响应并须关闭；不完整之后不再读取；异常结束的正文不能当作完整 | 见各定理 |
| `HFAssoc.owner_spec`、`HFAssoc.no_owner` | 响应属于第一个没有最终响应的请求；没有未完成的请求时，字节都不是响应 | 读取满足 `Answers` |
| `HFDuplex.trip_request`、`HFDuplex.trip_cut_request` | 请求完整到达时，服务器读出的就是客户端发送的；被截断时读不出请求 | 一次交换 `Trip` |
| `HFDuplex.trip_source`、`HFDuplex.completed_source` | 接受、拒绝、等待、不回答就关闭四种情形下，客户端读出的响应都是服务器为本次请求所写的；交换完成时恰好是全部 | 见 `SentAs` |
| `HFDuplex.trip_response`、`HFDuplex.cut_by_close` | 客户端读出的是所写响应的前若干条；以关闭定界的正文被截断而连接正常关闭时，无法察觉 | 前者不含后者的情形 |
| `HFDuplex.trip_reuse`、`HFDuplex.trip_must_close`、`HFDuplex.trip_permission` | 两端都继续时，各自从对方下一条消息的开头读起；任何一方说过 `close` 时，两端都不继续；两端对是否允许复用的判断相同 | 交换已完成；以客户端实际读到的响应陈述 |
| `HFAssoc.close_is_last` | 读到带 `close` 的响应后不再读取，中间响应也一样 | — |
| `HFDuplex.trip_exists`、`HFDuplex.trip_full`、`HFDuplex.trip_completes` | 不论到达了多少，都有字节层面合法的执行；请求完整到达时有完整的交换；完整到达并被接受时，任何合法的响应序列都能送达 | 前两条为 SHOULD 级，见证是错误响应，不说明 RFC 9110 允许这样回答 |
| `HFDuplex.direct_compliant`、`HFDuplex.compliant_sees` | HF-I-D 的直接往返是完整的合规交换；客户端读到的就是应用给出的回答 | 中间响应不带 `close`；其余见定理 |
| `HFDuplexEx.hf_r1` | Host 为 `a%zz` 的请求只能被拒绝，回答 400；看到错误之前已触及长度上限时例外 | 具体字节 |

<!-- entry theorems-lines 3800 -->


## HTTP 协议形式化 HF-III-B（HF101–HF110）

见 [`hf-iii-b-v1.md`](hf-iii-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFDecode.decodes_final`、`HFDecode.decoded_iff` | 部分到达的 chunked 正文解出的数据是最终数据的开头；可以解出的恰好是某个最大值的全部开头 | 无 |
| `HFGiven.req_part_final`、`HFGiven.rsp_part_final` | 头部与已交付的数据属于最终读出的消息 | 最终读法是任意合法读法 |
| `HFGiven.req_part_head`、`HFGiven.req_part_not_400` | 头部通过检查后即可开始交付；交付之后不会再因头部必须回答 400 | 无 |
| `HFGiven.req_course`、`HFGiven.rsp_course`、`HFGiven.course_free` | 结果与到达、交付的切分无关；每种交付方式都可以实现 | 无 |
| `HFSend.req_sent_ends`、`HFSend.rsp_sent_ends` | 分批写出并结束的，就是严格文法下的完整消息 | 无 |
| `HFSend.req_sent_can_end`、`HFSend.rsp_sent_can_end` | 发送的每一步都能继续写成完整消息 | 无 |
| `HFSend.req_sent_stopped`、`HFSend.rsp_sent_stopped`、`HFSend.rsp_sent_incomplete` | 提前停止时，没有接收方读出完整消息 | 以 chunked 分帧，或以 Content-Length 分帧而数据不足 |
| `HFSend.rsp_cut_told`、`HFSend.rsp_cut_recorded` | 响应没有写完而连接结束时，收到过字节的客户端记为不完整，没收到的没有响应 | 同上；连接已结束 |
| `HFSend.req_stream_can_end`、`HFSend.rsp_stream_can_end` | 遵守分帧义务的流式发送方总能结束为满足同样义务的完整消息 | 无 |
| `HFFlow.flow_bound`、`HFFlow.flow_all` | 接收方得不到尚未写出的数据；写出的数据全部到达后都可以交付 | 无 |
| `HFFlow.flow_request`、`HFFlow.flow_response` | 一次交换中，任一方交付的数据是对方同一条消息的正文开头 | 一次交换 `Trip` |
| `HFIncr.feed_once`、`HFIncr.client_feed_once` | 逐批判断的参考算法与一次性读取给出同样的结果，剩余字节也相同 | 无：任意切分，任意结束方式 |
| `HFIncr.serving_once`、`HFIncr.once_serving` | 任意合法的增量服务器与一次性读取互相对应 | 一次性到增量：判断不是等待。增量到一次性：接受时无条件；拒绝 408 时连接已结束且全部输入不含完整请求，必须回答 400 时回答的是 400 或长度上限 |
| `HFIncr.serving_given`、`HFIncr.serving_used` | 已交付的是正文的开头；消费的恰好是整条消息 | 请求已读出 |
| `HFIncr.after_head`、`HFIncr.past_resume`、`HFIncr.count_resume` | 已处理的字节可以丢弃，保留的状态足够继续读取 | 足够，不是最小；`after_head` 只分解成功的读取 |
| `HFIncr.judged_408`、`HFIncr.peer_fault_read`、`HFIncr.fault_abandon_read` | 只有超时可以回答 408；对方关闭、故障与放弃读到的相同，区别在谁停止 | 超时是外部事件 |
| `HFFlow.sent_in_trip` | 写到一半的最终响应是某个完整响应的开头 | 101 只在请求提出升级时发送；构造的是 `Wrote`，完整的 `Trip` 还要其余前提 |

<!-- entry theorems-lines 3810 -->


## HTTP 协议形式化 HF-III-C（HF111–HF120）

见 [`hf-iii-c-v1.md`](hf-iii-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFPersist.persists_iff`、`HFPersist.persists_origin`、`HFPersist.proxy_10_closes` | `Spec.persistent` 是 §9.3 中非代理接收方的情形；代理不与 HTTP/1.0 客户端保持连接 | 无 |
| `HFSeq.sequence_agree` | 任意两个合法的服务器读同一段字节，相同位置上的请求相同 | 无 |
| `HFSeq.sequence_sent`、`HFConn.conn_requests` | 服务器的第 i 项对应客户端发送的第 i 个请求 | 客户端按严格文法发送 |
| `HFSeq.sequence_more`、`HFSeq.sequence_last` | 之后的字节不改变已读出的消息；结束连接的请求是最后一项 | 无 |
| `HFServerConn.server_replies`、`HFServerConn.server_reply` | 写出的响应按请求的次序依次相接，每组属于相应的请求 | 无 |
| `HFServerConn.server_shut`、`HFServerConn.request_halts` | 停止之后不再接受或拒绝请求；`close` 等使服务器停止 | 无 |
| `HFServerConn.due_closes`、`HFServerConn.close_said_closes` | 对结束连接的请求给出最终响应之后，或写出带 `close` 的响应之后，只能写完并关闭 | 协议切换除外 |
| `HFServerConn.server_goes_on`、`HFServerConn.server_reads_on` | 服务器总能继续 | 见证是错误响应 |
| `HFClientConn.client_waits`、`HFClientConn.client_owner` | 等待中的恰好是没有最终响应的请求；每条响应属于已发送的请求 | 无 |
| `HFClientConn.close_sent_last`、`HFClientConn.close_sent_closes`、`HFClientConn.close_got_shut` | 客户端发送或收到 `close` 之后的义务 | 协议切换除外 |
| `HFClientConn.unasked_not_read` | 没有请求等待时到达的数据不会留给之后的请求 | 无 |
| `HFServerConn.acts_run`、`HFClientConn.answers_run`、`HFConn.trip_conn` | HF-III-A 的一次交换是连接的一种运行 | 交换之后没有其他消息的字节 |
| `HFSeq.sequence_split`、`HFSeq.sequence_texts`、`HFConn.conn_split` | 连接上的第 i 次读取是剩余字节上的单次读取，剩余字节从客户端前 i 个请求之后开始，之前的读取结果保留 | 无 |
| `HFSeq.proxy_10_reads`、`HFSeq.proxy_10_first` | 代理收到 HTTP/1.0 请求后，不论接受、拒绝还是排空，都不再读下一个 | 无 |
| `HFClientConn.ended_no_start`、`HFServerConn.ended_input` | 输入结束后客户端不再发起新请求，服务器的输入不再变化 | 无 |
| `HFServerConn.log_judged`、`HFServerConn.never_late_408` | 记录中的 408 都有超时依据 | 配置给出超时前提 `k_late` |
| `HFClientConn.unasked_dropped` | 没有请求等待时到达的数据，在发起下一个请求之前已经丢弃 | 无 |
| `HFSeq.sequence_boundary`、`HFSeq.sequence_agree_at`、`HFServerConn.log_refused_at` | 两个读取者读过相同项数后停在同一位置；实际运行中的拒绝保留当时的输入、连接状态与方法 | 无 |

<!-- entry theorems-lines 3820 -->


## HTTP 协议形式化 HF-III-D（HF121–HF130）

见 [`hf-iii-d-v1.md`](hf-iii-d-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFMulti.conn_responses` | 客户端读出的每条响应都是服务器为同一位置的请求写出的；已得到最终响应的请求，读出的一组与写出的一组逐项满足 `SentAs` | `Steady`、`Framings` |
| `HFMulti.written_out`、`HFMulti.last_out` | 每个已写完的组在服务器实际输出中的位置；正在写的组已写出的是其文本的开头 | 无 |
| `HFPipe.RetryPlan`、`HFPipe.retry_once`、`HFPipe.serial_resend` | 重试按原连接中的请求位置，保留内容相同的请求；自动重试过的不再重试；逐个等待的新连接满足流水线规则 | SHOULD 级 |
| `HFMulti.conn_exchange`、`HFMulti.conn_request_text` | 每个完成的交换在两个方向上分解：服务器的读取正好取走客户端为它写出的文本，写出的组就是客户端读出的组 | `Steady`、`Framings` |
| `HFMulti.completed_kept` | 之后的任何步骤（关闭、输入结束、协议切换）都不改变已完成的交换 | 无 |
| `HFMulti.group_interval`、`HFMulti.interval_kept` | 客户端为每个完成的组消费的字节区间，与服务器为它写出的区间从同一位置开始、逐字节相同；之后客户端关闭、协议切换或服务器停止都不改变它，该组也一直是已写完的 | `Steady`、`Framings`，取区间时客户端仍在读取 |
| `HFMulti.owner_interval`、`HFMulti.final_interval` | 正在读的组只消费了已读出的 1xx；读最终响应时区分自定界（区间正好是组的文本）与以关闭定界（取走已收到的全部字节，组文本以连接结束） | 同上 |
| `HFMulti.begun_out` | 已开始写出的组在 `s_out` 中有非空的一段，紧接在之前各组的文本之后 | 无 |
| `HFPipe.RetryRun`、`HFPipe.retry_identity`、`HFPipe.retry_distinct`、`HFPipe.retry_second`、`HFMultiEx.retry_run_witness` | 两连接的重试组合：新连接的每个请求就是旧连接计划中对应位置上未回答的那个请求，不同请求来自不同位置；第二个请求等第一个不再等待；有非空见证 | 旧连接已关闭；新连接按 `Pace` 运行 |
| `HFMulti.received_decided`、`HFMulti.received_written`、`HFMulti.decided_unwritten` | 响应的已决定、已写出与已收到分开：`s_done` 计的是选定的组，不是完成的交换 | `Steady`、`Framings`；写出要求客户端仍在读取 |
| `HFMulti.server_step`、`HFMulti.client_step` | 两端的每一步都保持未读字节与已写响应的对应 | 同上 |
| `HFPipe.serial_may`、`HFPipe.safe_may`、`HFPipe.unsafe_alone` | 串行处理总是允许；安全方法可以任意次序；不安全的方法单独处理 | 无 |
| `HFPipe.serial_pace`、`HFPipe.retried_second`、`HFPipe.no_pipe_after_unsafe` | 不用流水线总是允许；重试的新连接上第二个请求等第一个的最终响应；SHOULD 级不在不幂等的请求之后继续发送 | 后两项：是否为重试、能否恢复是外部事实 |
| `HFPipe.prun_krun` | 满足节奏规则的运行是 HF-III-C 的客户端运行 | 无 |
| `HFPipe.retry_post` | 重试计划中的 POST 要求客户端知道其语义幂等或它从未被应用 | SHOULD 级 |
| `HFMultiEx.blind_head`、`HFMultiEx.blind_close_stops` | 按错误方法分帧的拒绝使后续响应错位；带 `close` 时不会 | 具体字节 |

<!-- entry theorems-lines 3830 -->


## HTTP 协议形式化 HF-III-E（HF131–HF140）

见 [`hf-iii-e-v1.md`](hf-iii-e-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFExpect.xrun_inv`、`HFExpect.received_decided`、`HFExpect.received_written`、`HFExpect.written_begun` | 每次运行上，收到的都是写出的开头；客户端读出的第 i 条响应就是服务器决定的第 i 条，已完整写出，消费的正好是它们的文本；决定与开始写出是两个事件 | 从初始状态的运行 |
| `HFExpect.decided_group`、`HFExpect.decided_one_group` | 决定的响应是不带 `close` 的 1xx 再接至多一条最终响应，有最终响应时是 HF-III-D 的 `Wrote` 组 | 同上 |
| `HFExpect.head_in_sent`、`HFExpect.body_in_sent`、`HFExpect.decided_head` | 头部、正文先发送后接收；收到头部之前不决定响应 | 同上 |
| `HFExpect.compliant_waits`、`HFExpect.compliant_content`、`HFExpect.compliant_held` | 等待的客户端带 100-continue；带 100-continue 的请求有内容；放弃等待之前不发送正文 | `HFExpect.CompliantXRun` |
| `HFExpect.owed_answered`、`HFExpect.other_interim_alone`、`HFExpect.due_kept` | 服务器拿到不带后续字节的头部后，只有决定了 100 或最终响应才越过头部；其他 1xx 不行；之后到达的正文不解除义务 | 请求带 100-continue、HTTP/1.1、头部之后有字节 |
| `HFExpect.first_act` | 服务器越过头部的第一步是 HF-II-D 源服务器的 `HeadAct`，最终响应由应用依据已收到的字节决定 | 每一步 |
| `HFExpect.no_1xx_old`、`HFExpect.continue_first` | 不向 HTTP/1.0 发任何 1xx（包括 101）；有 Upgrade 与 100-continue 时 101 之前有 100，也先写出 | 从初始状态的运行 |
| `HFExpect.next_kept`、`HFExpect.close_req_no_next`、`HFExpect.close_rsp_no_next`、`HFExpect.switch_no_next` | 服务器保持连接时已读完请求、写完响应，请求允许持久连接，响应没有 `close`、没有 101；反之没有下一次交换 | 同上 |
| `HFExpect.closing_kept`、`HFExpect.stop_kept`、`HFExpect.stopped_never_next` | 读到带 `close` 的最终响应后不再发送，跨步骤保持；客户端提前停止后服务器永远不进入下一次交换 | 前者 SHOULD 级 |
| `HFExpect.settle_any`、`HFExpect.planned_closes` | 任何状态都能延伸到满足完成契约 `Settled` 的状态；计划关闭的服务器在契约下已关闭 | 无 |
| `HFExpectEx.expect_timeline`、`HFExpectEx.hints_then_continue`、`HFExpectEx.early_refusal`、`HFExpectEx.compliant_e` | 一次完整的 100-continue 运行中各事件依次出现；103 不解除义务而 100 解除；只凭头部的 417；合规且满足契约的运行 | 具体字节 |

<!-- entry theorems-lines 3840 -->


## HTTP 协议形式化 HF-III-F（HF141–HF150）

见 [`hf-iii-f-v1.md`](hf-iii-f-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFProxyRun.proxy_runs` | 联合运行在两条连接上的投影都是 HF-III-E 的运行 | 从初始状态的运行 |
| `HFProxyRun.causal_kept`、`HFProxyRun.sent_all_received`、`HFProxyRun.carried_whole` | 代理只在下游头部到齐后向上游写；不转换内容时，上游发出的内容是下游收到的内容的开头；写完上游请求时已收到全部内容 | 同上 |
| `HFProxyRun.given_source`、`HFProxyRun.continue_source` | 客户端得到的每条响应是 `FwdResp` 转发的或代理自己的；100 来自上游或代理认为下一个服务器只支持 HTTP/1.0 | 同上 |
| `HFProxyRun.proxy_fwd_mix`、`HFProxyRun.proxy_fwd_all` | 上游交换结束、响应都已处理时，转发的那些是 `FwdAll` 允许的一组，其余是代理自己的；没有本地响应时即全部 | 同上 |
| `HFProxyRun.handled_kept` | 下游有了最终响应，在那之前读到的上游临时响应都已转发或合法丢弃 | 同上 |
| `HFProxyRun.proxy_due_any`、`HFProxyRun.proxy_due_kept`、`HFProxyRun.due_proxy_due` | 代理的触发条件 `ProxyDue` 只看头部是否到齐，与正文何时到达无关，并在之后保持；源服务器的 `Due` 是它的特例 | 无；运行 |
| `HFProxyRun.proxy_due_met`、`HFProxyRun.local_head_basis`、`HFProxyRun.forwarded_head` | 欠回答 100-continue 时，代理已转发头部或只凭头部给出自己的最终响应，否则已关闭下游；未转发头部时本地最终响应只依据头部 | 同上；`proxy_due_met` 另要求下游 `Settled` 与头部单独到达 |
| `HFProxyRun.upstream_basis`、`HFExpect.origin_basis`、`HFExpect.compliant_origin_basis` | 源服务器（包括合规代理运行中的上游）的每条最终响应依据它已收到的、至少含整个头部的字节满足 `x_by` | `CompliantPRun`；`x_relay = false` |
| `HFProxyRun.local_407_auth`、`HFProxyRun.local_407` | 代理自己的 407 带有适用于该代理与请求的挑战，凭据被判为缺失；较弱地，字段非空且只有代理会给 | `LocalOk` |
| `HFProxyRun.down_next`、`HFProxyRun.up_next` | 下游继续时请求允许代理保持连接、客户端不是 HTTP/1.0；上游按服务器的条件 | 从初始状态的运行 |
| `HFProxyRun.psettle_any`、`HFProxyRun.proxy_request` | 任何运行都能延伸到满足完成契约的状态；上游写完的是 `FwdReq` 的请求文本 | 从初始状态的运行；`CompliantPRun` |
| `HFProxyRun.compliant_down`、`HFProxyRun.compliant_up` | 合规联合执行投影出下游的 `CompliantXRun` 与上游（使用后）的合规执行 | `CompliantPRun` |
| `HFProxyRunEx.stream_up`、`HFProxyRunEx.independent_e`、`HFProxyRunEx.compliant_e`、`HFProxyRunEx.local_refusal_e`、`HFProxyRunEx.forward_continue_e`、`HFProxyRunEx.local_100_open`、`HFProxyRunEx.mixed_e` | 下游未收完时上游已发正文；上游关闭而下游保持；合规且满足契约的运行；欠回答时只凭头部的本地 407；转发上游的 100；本地 100 不满足代理义务；本地 100 与转发的 200 混合 | 具体字节 |

<!-- entry theorems-lines 3850 -->

## HTTP 协议形式化 HS-O44 的定义修改

见 [`hf-o44-impl-v1.md`](hf-o44-impl-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFConn.conn_fin`、`HFConn.fin_needs_end` | 一端看到对方的 FIN 时，对方写出的字节全部已到，而且对方已结束发送 | 从初始状态的运行 |
| `HFConn.fresh_no_fin` | 新连接上的第一步不是 FIN | 无 |
| `HFConn.send_ended_stays`、`HFConn.write_ended_stays` | 结束发送之后不再写出字节 | 无 |
| `HFServerRead.idle_no_400` | 没有字节，或遵守 §2.2 SHOULD 时只有一个空行，就不会得到 400 | 无 |
| `HFSeq.sequence_idled_last` | 连接级记录 `Idled` 只能是最后一条，且之后停止读取 | 无 |
| `HFServerConn.log_idled`、`HFServerConn.idle_framed` | 连接级 408 的来源是没有请求开始且等待到期；它不按 HEAD 或 CONNECT 分帧 | 从初始状态的运行 |
| `HFServerConn.idled_closes`、`HFServerConn.idled_no_tunnel` | 连接级 408 记下后服务器停止读取；写出之后只剩关闭（`WLast`、`WShut` 或 `WGone`），不切换协议 | 同上 |
| `HFServerConn.refused_begun`、`HFServerConn.refused_idle` | 记下请求级拒绝的那一步，当前输入已开始请求：零字节或被忽略的一个空行上不能记下 | 无 |
| `HFServerConn.arrive_log`、`HFSeq.refused_at_more` | 后到的字节不改变已记下的拒绝，在一部分字节上允许的拒绝在更多字节上仍允许 | 无 |
| `HFMulti.framings_no_idled`、`HFMulti.took_no_idled`、`HFMulti.head_known_no_idled` | 没有连接级 408 的日志上，`Framings` 与 HS 的 `NoRefusal`、`HeadKnown` 的新旧定义等价 | 无 |
| `HFMulti.conn_asked`、`HFMulti.conn_log_split` | 请求级记录的位置上都有客户端的请求；日志由请求级记录接至多一条连接级记录组成 | 同上 |
| `HFMultiEx.idle_crosses`、`HFMultiEx.idle_shut` | 连接级 408 与客户端在途请求交叉，`Steady` 与 `Framings` 都成立；之后服务器关闭写方向，客户端看到 FIN | 具体见证 |

<!-- entry theorems-lines 3860 -->

## HTTP 协议形式化 HF-III-G（HF151–HF160）

见 [`hf-iii-g-v1.md`](hf-iii-g-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFSwitch.server_switch`、`HFSwitch.server_switched` | 服务器切换时，切换发生在它取到的最后一个请求上，响应组满足 `SwitchOk`，方法与状态满足 `tunnel`，101 回答的请求提出过 Upgrade | 从初始状态的运行 |
| `HFSwitch.refused_not_tunnel` | 拒绝记录本身不能以隧道分帧写出 | 同上 |
| `HFSwitch.client_switch`、`HFSwitch.sw_cases`、`HFSwitch.sw_apart` | 客户端切换时，最后读到的是它自己请求的 101 或 CONNECT 的 2xx；切换请求处于等待、成功、被拒绝三者之一 | 同上；无 |
| `HFSwitch.server_over`、`HFSwitch.client_over` | 切换或关闭之后，两端的日志、响应组、已发请求、读到的响应与 HTTP 输出都不再改变 | 无 |
| `HFSwitch.refused_no_early`、`HFSwitch.pending_needs_permit`、`HFSwitch.switched_early` | 切换被拒绝后不能发送新协议字节；等待中发送需要协议许可；切换成功后可以发送 | 无 |
| `HFSwitch.jrun_grun`、`HFSwitch.grun_jrun`、`HFSwitch.grun_ends`、`HFSwitch.grun_inv` | HF-III-C 的联合执行是宽松域中的 `GRun`；没有新协议字节的 `GRun` 是 HF-III-C 的联合执行；`GRun` 在两端投影为 `KRun`、`SRun` | 无；从初始状态的运行 |
| `HFSwitch.up_split`、`HFSwitch.up_cut`、`HFSwitch.pipelined_cut`、`HFSwitch.switch_boundary` | 服务器剩下的输入是客户端后续请求的文本接新协议字节的开头；读完全部请求时就是新协议字节的开头；还有流水线请求时它的文本在前面 | 同上；日志都是请求记录 |
| `HFSwitch.down_server` | 服务器写了新协议字节时已经切换、写完 HTTP 输出，线路上是全部响应组的文本接新协议字节 | 从初始状态的运行 |
| `HFSwitch.tunnel_blind`、`HFSwitch.tunnel_closed`、`HFSwitch.tunnel_flushed`、`HFSwitch.fail_basis`、`HFSwitch.fail_covers`、`HFSwitch.tunnel_settle_any` | 隧道中介每个方向发出的是另一侧字节的开头；关闭后不再变化；检测之后关闭时每个已结束一侧的数据已转发或尝试已失败；失败只在关闭阶段、来源一侧结束后、有未转发数据时发生，覆盖关闭时的全部待处理数据；任何运行都有满足完成契约的延伸 | 从初始状态的运行；无 |
| `HFSwitchEx.early_read_as_http`、`HFSwitchEx.strict_no_early`、`HFSwitchEx.grun_not_jrun`、`HFSwitchEx.pipelined_into`、`HFSwitchEx.decided_not_written` | 契约许可时提前的新协议字节被读成 HTTP，不许可时提前发送不可达；这一运行不是 HF-III-C 的联合执行；切换时流水线的 GET 留在新协议的输入中；已决定切换而 101 未写出 | 具体字节 |
| `HFSwitchEx.connect_e`、`HFSwitchEx.connect_refused`、`HFSwitchEx.tunnel_e`、`HFSwitchEx.tunnel_fail_e`、`HFSwitchEx.no_early_close` | CONNECT 200 形成隧道，403 不形成；隧道转发后关闭；尝试失败后关闭；未转发也未失败就关闭不是合法的一步 | 具体字节 |

<!-- entry theorems-lines 3870 -->

## HTTP 协议形式化 HF-III-H1（HF-R3、HF-R4）

见 [`hf-iii-h1-v1.md`](hf-iii-h1-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFExpectConn.bodying_next` | 从 `Bodying q` 出发的一步：仍是 `Bodying q`；或记录 `Took q`，消费整个请求，之后是 `Halted` 或（`MayGoOn` 时）`Reading`；或进入 `Halted` | 无 |
| `HFExpectConn.halted_fixed`、`HFExpectConn.early_close_halts` | `Halted` 之后不再有记录；关闭的提前最终响应进入 `Halted` | 无 |
| `HFExpectConn.epath_spath`、`HFExpectConn.proxy_free` | 合规运行是连接的运行；代理的运行都满足源服务器的 Expect 义务 | 无 |
| `HFExpectConn.can_answer` | 头部已读、前面的请求都已回答、写端空闲时，发 100 是合法的一步，运行仍合规 | HTTP/1.1，100 的文本合法 |
| `HFExpectConn.answered_current`、`HFExpectConn.owes_sent_arrival`、`HFExpectConn.owes_arrival_read` | 前面的请求都成组时，已决定的响应属于当前请求；三档时机依次蕴含 | 运行从全新连接开始 |
| `HFExpectConn.ejpath_jrun`、`HFExpectConn.ejpath_epath`、`HFExpectConn.lift_epath` | 整条连接的合规运行是 `JRun`，它的服务器步骤构成 `EPath`；客户端已写出服务器收到的字节时，服务器的合规运行提升为整条连接的合规运行 | 无 |
| `HFExpectConn.settle_any`、`HFExpectConn.settled_dropped`、`HFExpectConn.settled_answered` | 任何状态都能收束；提前回答而未记录的请求只能以关闭收束；未关闭的收束状态中每个已记录请求都有最终响应 | 完成契约，不是活性 |
| `HFMulti.received_decided`、`HFMulti.final_interval`、`HFMulti.owner_interval` | 客户端读到的组都已决定；正在读的组的字节区间，在 `vgroups`、`vdone` 上 | `Steady`、`Framings` |
| `HFLife.final_written`、`HFLife.final_written_closed`、`HFLife.final_kept`、`HFLife.final_kept_closed` | 读到自定界的最终响应之前这一组已全部写出，此后两端字节流保持 | `Steady`、`Framings`；不是以关闭定界 |
| `HFExpectConnEx.continue_then_body`、`HFExpectConnEx.early_final_read`、`HFExpectConnEx.early_final_dropped`、`HFExpectConnEx.early_close` | 先发 100 再读内容；先发最终响应再读完内容并复用连接；先发最终响应再放弃读取；关闭的提前最终响应 | 具体字节 |
| `HFExpectConnEx.waiting_breaks`、`HFExpectConnEx.waiting_proxy` | 等待内容再读的源服务器运行不合规；同一运行对代理合规 | 具体字节 |
| `HFExpectConnEx.next_not_answered`、`HFExpectConnEx.two_expect` | 前一个请求未成组的 100 不算后一个请求的回答；成组之后后一个请求有自己的 100，合规 | 具体字节 |
| `HFExpectConnEx.late_continue`、`HFExpectConnEx.decided_not_written` | 内容先到再决定 100：只到第一档；100 已决定未写出就读内容：只到第二档 | 具体字节 |
| `HFExpectConnEx.direct_take_breaks`、`HFExpectConnEx.together_ok` | 头部单独到达后一步读完整个请求不合规；头部与内容一起到达时一步读完合规 | 具体字节 |
| `HFExpectConnEx.joint_two_expect`、`HFExpectConnEx.joint_early_reuse`、`HFExpectConnEx.joint_early_dropped`、`HFExpectConnEx.joint_waiting_breaks` | 客户端不等 100 的整条连接合规运行；等待内容的服务器在任何客户端下都不合规 | 具体字节 |

<!-- entry theorems-lines 3880 -->

## HTTP 协议形式化 HS-O51 的审查

见 [`hf-o51-v1.md`](hf-o51-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFLimits.basis_fixed` | 有对象的 413、414、431，方法已确定，输入不是空白 | `limit st` |
| `HFLimits.refusal_source`、`HFLimits.rfc_limit_head` | 日志第 `i` 条拒绝：产生它的步骤与输入；限制拒绝有超限判断与协议对象，按报文还能成为的请求行的方法定界；还能成为 HEAD 时按 HEAD 定界，没有正文 | `RfcRefusalPath` |
| `HFLimits.limit_run` | 一条触发 414 限制、按 HEAD 定界、满足全部条件的运行 | 具体字节 |
| `HFLimits.late_halts` | 可选策略之下，请求级 408 是最后一条记录，之后不再读取，连接到期关闭 | `CloseOn408` |
| `HFLimits.no_limits_ok`、`HFLimits.rfc_answers`、`HFLimits.refusal_quiet` | 没有限制的配置满足 `LimitsOk`；要求的定界总是基础关系允许的；不记录拒绝的步骤不受约束 | 无 |
| `HFLimits.he_unfixed`、`HFLimits.short_not_ok` | 只收到 `HE` 时方法不确定；在那里成立的限制没有对象 | 具体字节 |

<!-- entry theorems-lines 3890 -->

## HTTP 协议形式化 HF-III-H2 第 0 部分

见 [`hf-iii-h2-v1.md`](hf-iii-h2-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFProxy.canon_length_ok`、`HFProxy.leading_zero_length` | 规范十进制长度推出 RFC 9110 §8.6 的长度条件；`05` 是合法的长度 5，但不是规范文本 | 无 |
| `HFRoles.named_forms`、`HFRoles.authority_named` | origin-form、asterisk-form、authority-form 与没有 `//` 的 absolute-form 目标都没有 authority；有 authority 的目标不满足 `HostNamed` | 具体字节 |
| `HFRoles.host_gone_invalid`、`HFRoles.proxy_host_named_unsent` | 目标没有 authority、Connection 点名 Host 时，HF 的代理转发关系清理后的请求没有 Host，不满足 `host_ok`；没有既满足 `FwdReq` 又满足 `host_ok` 的转发（HF 定义推出的不可达性，不是 RFC 规定的） | `HostNamed` |
| `HFRoles.gateway_host` | 网关以用户代理身份发出的请求恰好有一个 Host（`GwReq` 不表达它的来源） | `GwReq` |
| `HFRoles.server_proxy`、`HFRoles.proxy_gateway_req`、`HFRoles.proxy_gateway_resp` | 网关与源服务器在服务器一端取 `k_proxy = false`；代理的转发在用户代理可发的请求上也是网关的转发 | 无 |
| `HFRoles.requests_signed`、`HFRoles.responses_signed`、`HFRoles.gateway_may_not_sign` | 中间节点给每个请求加 Via；代理给每个响应加 Via；网关的响应可以不加 | 无 |
| `HFInterleave.projections`、`HFInterleave.sent_downstream` | 两侧各自满足 Expect 路径，上游排队的请求可追溯到下游发送方 | 双连接运行 |
| `HFInterleave.read_source` | 下游读到的响应有本地依据或经转发关系追溯到上游服务器响应组 | 代理运行，两侧各有 `Steady`、`Framings` |
| `HFRelayFlow.streamed`、`HFRelayFlow.request_cut`、`HFRelayFlow.response_cut` | 不转换内容时，每个已登记消息写出的可解码正文前缀都已到达 | 两侧消息起点已给定，发送边界等价性分别要求 `ReqSent` 或 `RspSent` |
| `HFRelayFlow.resolved` | 引用的读取位置均已存在时，当前状态满足基于实际读取的转发关系 | `live` 路径，各个响应均有相应读取或本地来源 |
| `HFPositions.every_request`、`HFPositions.every_response`、`HFPositions.read_position` | 每个排队请求及被转发响应都有字节起点，读取位置可回溯到相应输入缓冲区 | 带位置检查的双连接运行 |
| `HFCut.client_boundary` | 已消费的响应恰好到服务器 HTTP 输出末尾，剩余字节来自新协议 | 请求均已接收为 Took，日志不超过发送数，客户端保留无主输入，服务器已写完且两端已切换 |
| `HFMulti.group_client_at`、`HFMulti.server_step_at` | 服务器回答一步保持联合不变量时，只需被回答的位置分帧一致 | 该位置的一致性不可省去，客户端已发送对应请求 |
| `HFH2DebtHistory.strict_history`、`HFH2DebtHistory.audit_iff` | 严格的负债历史都满足宽松读法，可执行判定与关系一致 | 活动流集合固定的区间 |
| `HFH2DebtHistory.complying_data`、`HFH2DebtHistory.negative_silent` | 判为合规的连接日志中，每个 DATA 帧都在没有负债且额度足够时发出 | 起始标记与窗口一致，日志完整 |
| `HFReviewCompose.hit_verdict`、`HFReviewCompose.raised_midway` | 缓存命中的条件结果与通用裁决一致；推送额度中途增大时可分段接续 | 条件适用；两段之间解码器与承诺历史不变 |
| `HFTunnelLink.start_bridge`、`HFTunnelLink.through` | 从匹配的切换位置接入隧道，两个方向分别给出来源 | 已建立的匹配握手、协议契约与逐跳切换条件 |

<!-- entry limitations-scope 3600 -->
- **HTTP 协议形式化（HF-I-A）**：只覆盖 RFC 9110 §13、§14 与 §15 中 200、206、304、412、416 的服务器侧义务。bytes 以外的范围单位不能产生 206；multipart 正文的其他布局见 HF-II-C；缓存只处理存储的 200。转发时只有完整的 200 可以提供验证器。规范关系对 RFC 文字的忠实性与完整性没有证明，依据是逐条追溯。RFC 有几处文字冲突，所作的解释列为 HF-Q1 到 HF-Q7。见 [`hf-i-a-v1.md`](hf-i-a-v1.md)。

<!-- entry limitations-scope 3610 -->
- **HTTP 协议形式化（HF-I-B）**：只构造源服务器的上下文，缓存与代理的状态变化未建模。Expect 的时机、代理转发 1xx 未覆盖；响应正文只检查是否存在。是否拒绝请求的多数理由由应用给出。解释决定列为 HF-Q8 到 HF-Q12。见 [`hf-i-b-v1.md`](hf-i-b-v1.md)。

<!-- entry limitations-scope 3620 -->
- **HTTP 协议形式化（HF-I-C）**：往返只覆盖客户端与服务器直接连接、用 Content-Length 定界的 HTTP/1.1 请求。重试定理不考虑其他用户代理的并发修改。请求是否确实没有执行、服务器是否声明过支持正文、哪些字段敏感，都是外部事实。解释决定列为 HF-Q13 到 HF-Q16。见 [`hf-i-c-v1.md`](hf-i-c-v1.md)。

<!-- entry limitations-scope 3630 -->
- **HTTP 协议形式化（HF-I-D）**：一次一个请求、至多一个代理、HTTP/1.1 且用 Content-Length 定界。连接复用、流水线、流式正文、Expect 的时机归 HF-III，带缓存的代理归 HF-IV。代理不转发 trailer 与 Upgrade。错误说明与选项清单的格式、用户是否同意、下一跳是不是代理，都是外部事实。解释决定列为 HF-Q17 到 HF-Q22。见 [`hf-i-d-v1.md`](hf-i-d-v1.md)。

<!-- entry limitations-scope 3640 -->
- **HTTP 协议形式化（HF-II-A）**：名称解析、证书验证、可信网关、完全限定名称的判断都是外部事实，不实现 DNS 或 TLS。Alt-Svc 与 ORIGIN frame 只有接口。多个代理的结论只针对请求方向的目标，完整往返仍是一个代理；通道与往返的对应只覆盖直接往返。代理补全主机名后是否仍是同一资源是外部条件。IPvFuture 没有解码。旧模块 `Proxy` 的 `host_rewrite` 只对 http(s) 且不带 userinfo 的目标符合 RFC 9112 §3.2.2，依赖它的旧定理（如 `Proxy.proxy_host_agrees`）在此范围之外不代表 RFC 代理的行为（HF-D7）。网关只覆盖 HTTP 到 HTTP。解释决定列为 HF-Q23 到 HF-Q28。见 [`hf-ii-a-v1.md`](hf-ii-a-v1.md)。

<!-- entry limitations-scope 3650 -->
- **HTTP 协议形式化（HF-II-B）**：往返仍用 Content-Length 定界，因此往返中没有 trailer；trailer 与 chunked 的组合归 HF-III。HTTP/2 与 HTTP/3 只比较所传送的各部分，没有覆盖编码。长度限制只规定状态码范围。客户端丢弃字段时所依据的响应含义由契约约束，没有证明它与完整的响应含义一致。多行合并只对通用列表无条件成立，有专用文法的字段须另行证明。版本、trailer 与字段中 URI 的规则是对单条消息的要求，没有并入往返关系。表示字段的文法见 HF-II-C，其余字段归以后的 HF-II 阶段。解释决定列为 HF-Q29 到 HF-Q36。见 [`hf-ii-b-v1.md`](hf-ii-b-v1.md)。

<!-- entry limitations-scope 3660 -->
- **HTTP 协议形式化（HF-II-C）**：内容编码的算法、媒体类型与字符集的登记表都是外部参数。强标签的结论以源服务器遵守 `TagsMarked` 为前提，这一点无法从协议中检查。表示的往返定理只覆盖直接往返。multipart 只覆盖 byteranges 类型，各部分字段中的 MIME 注释没有覆盖。发送类型、编码与验证器的规则没有并入 `Exchange`。内容协商见 HF-II-E。解释决定列为 HF-Q37 到 HF-Q41。见 [`hf-ii-c-v1.md`](hf-ii-c-v1.md)。

<!-- entry limitations-scope 3670 -->
- **HTTP 协议形式化（HF-II-D）**：认证算法、凭据的真伪、各方案对参数的要求都是外部契约。From 的 mailbox 文法是参数。User-Agent 与 Server 是否含有广告或过细的信息由发送方判断。`HeadAct` 只规定读完 header 之后可以做什么，100 与正文的先后、等待多久、提前回答后是否关闭连接归 HF-III。认证的往返定理覆盖直接连接与一个代理；代理自己的 407 只写成一步，没有接入完整往返。`RequestContext` 与 `ResponseContext` 尚未并入往返关系。TE 的唯一读法以传输编码没有名为 `q` 的参数为前提。解释决定列为 HF-Q42 到 HF-Q45。见 [`hf-ii-d-v1.md`](hf-ii-d-v1.md)。

<!-- entry limitations-scope 3680 -->
- **HTTP 协议形式化（HF-II-E）**：服务器有哪些表示、考虑哪些字段、怎样排序，都是应用的选择；语言范围的过滤方案是参数，给出基本过滤，查找另有完整的关系，没有扩展过滤。协商的往返只覆盖直接连接的 GET 与 HEAD。清单的格式是外部事实。Vary 只说明选择的依据；已有的 `Cache.vary_match` 是保守匹配，RFC 9111 §4.1 的完整匹配与缓存的存储、复用、验证归 HF-IV；有意不列入 Vary 的字段，缓存无从得知。`Refuses415` 没有并入 `Exchange`。实现语义接受而 HF 读不出的一类输入登记为覆盖差异 HF-R1，已在 HF-III-A 复核：HF 的定义一致，不需要修改。解释决定列为 HF-Q46 到 HF-Q52。见 [`hf-ii-e-v1.md`](hf-ii-e-v1.md)。

<!-- entry limitations-scope 3690 -->

- **HTTP 协议形式化（HF-III-A）**：`Trip` 是一次交换，输入是已到达的字节。增量读取与流式交付归 HF-III-B，多次交换归 HF-III-C、HF-III-D，提前响应与 100 (Continue) 的时序归 HF-III-E，代理归 HF-III-F。以关闭定界的正文被截断而连接正常关闭时，客户端无法察觉，这是协议本身的限制。`Spec.Allowed` 与 `RAllowed` 在少数情形比 RFC 宽松，没有改动，由 `ServerSays` 与 `ClientSays` 补上，两者不等价。字节执行可以实现，不等于完整协议交换可以实现，后者是 `Compliant`。解释决定列为 HF-Q53 到 HF-Q56。见 [`hf-iii-a-v1.md`](hf-iii-a-v1.md)。

<!-- entry limitations-scope 3700 -->

- **HTTP 协议形式化（HF-III-B）**：没有描述缓冲区、超时与两个方向上字节的先后；提前响应归 HF-III-E，中间组件的流式转发归 HF-III-F。已交付的数据可能属于一条最终被拒绝或不完整的消息，应用必须能够放弃。chunked 以外的传输编码没有增量解码。增量与一次性读取的等价限于一条消息。解释决定列为 HF-Q57、HF-Q58。见 [`hf-iii-b-v1.md`](hf-iii-b-v1.md)。

<!-- entry limitations-scope 3710 -->

- **HTTP 协议形式化（HF-III-C）**：连接的结束方式是自由的，不描述 TCP 重置造成的丢失；超时等运行策略不在内。响应方向的逐条对应与流水线规则已由 HF-III-D 补上。解释决定列为 HF-Q59 到 HF-Q61。见 [`hf-iii-c-v1.md`](hf-iii-c-v1.md)。

<!-- entry limitations-scope 3720 -->

- **HTTP 协议形式化（HF-III-D）**：响应关联的定理要求每一步服务器选定的响应组数不超过客户端登记的请求数（空闲连接上的 408 是连接级记录 `HFSeq.entry` 的 `Idled`，单独计数，见 HS-O44 的定义修改），并且拒绝时按客户端请求的方法分帧（HF-Q62）；逐组消费区间在客户端仍在读取时取得，之后由 `interval_kept` 保持；并行处理只描述次序约束，没有证明交错处理等价于某个串行次序；中间组件的流水线归 HF-III-F。见 [`hf-iii-d-v1.md`](hf-iii-d-v1.md)。

<!-- entry limitations-scope 3730 -->

- **HTTP 协议形式化（HF-III-E）**：定时执行描述连接上的一次交换；服务器读内容这一步的 Expect 义务已由 HF-III-H1 嵌入连接运行（`HFExpectConn.EPath`、`HFExpectConn.EJPath`，HF-R4），客户端的等待义务仍只在单次交换上；服务器的响应都自定界；没有时间量，进展义务（不无限等待、100 之后的最终响应、读取错误响应、关闭）是完成契约 `HFExpect.Settled`，不是每次运行的定理；应用的决定关系 `x_by` 不受约束；代理的 Expect 处理与 1xx 转发归 HF-III-F；HF-R3 已在 HF-III-H1 完成。见 [`hf-iii-e-v1.md`](hf-iii-e-v1.md)。

<!-- entry limitations-scope 3740 -->

- **HTTP 协议形式化（HF-III-F）**：一个代理，两条连接各一次交换；响应整条转发，不流式（HF-R5）；连接池与上游连接的选择是实现自由，没有表示；CONNECT 与 101 归 HF-III-G；代理收到 100-continue 后的「立即」只部分覆盖：触发条件与决定依据已表达，等待限制没有表达；转换内容的代理的内容对应与流式因果性没有形式化，登记为外部转换契约；`x_by` 与 `p_local` 是外部决定关系；HF-Q73 待针对性终审，其余解释决定已正式批准。见 [`hf-iii-f-v1.md`](hf-iii-f-v1.md)。

<!-- entry limitations-scope 3750 -->

- **HTTP 协议形式化（HS-O44 的定义修改）**：多个空行是否算请求开始，由服务器在规范允许的范围内决定，四类输入（空、空闲、不完整、无效）不互斥；空闲连接上的 408 之后关闭是建模选择，不是 RFC 的要求；连接级 408 的客户端归属由 HS 判定。见 [`hf-o44-impl-v1.md`](hf-o44-impl-v1.md)。

<!-- entry limitations-scope 3760 -->

- **HTTP 协议形式化（HF-III-G）**：原阶段未证明下行切换点的客户端一侧（HF-R6）；隧道中介是独立的两侧模型，没有接入代理执行（HF-R7），两项都是 HF-M1 的必做事项；两端对应的连接结论（`conn_asked` 等、HS 基于 `JRun` 的结论）只在没有新协议字节时继承；上行边界要求日志都是请求记录；新协议本身由外部契约代表，层次顺序只部分覆盖；两条见证只在抽象协议的契约下合规，不是对具体协议的合规结论，也未判定为请求走私；HF-Q79 待定向终审。见 [`hf-iii-g-v1.md`](hf-iii-g-v1.md)。

<!-- entry limitations-scope 3770 -->

- **HTTP 协议形式化（HF-III-H1）**：`HFExpectConn.EPath` 只是源服务器读内容这一步的 Expect 义务，不是 Expect 的完整合规定义；不表达读了一部分内容的状态；没有时间量，「不得等待」按调度假定分三档，不加假定只证内容消费前已决定，是部分覆盖；提前决定的关系是外部假设；完成契约不证活性；停止读取并关闭而不响应不受 Expect 义务约束；客户端的等待义务只在 HF-III-E 的单次交换上；HS 的日志归属结论在出现提前响应时需要 `NoPre`；中介的 100-continue 处理没有接入连接运行（HF-R7）。见 [`hf-iii-h1-v1.md`](hf-iii-h1-v1.md)。

<!-- entry limitations-scope 3780 -->

- **HTTP 协议形式化（HS-O51 的审查）**：基础关系仍允许没有协议对象的限制，是明确的过度近似，条件集合 `HFLimits.RfcRefusalPath` 排除它；它不是完整的 RFC 合规服务器执行域（不含完整 Expect、提前响应的决定依据、代理转发、关闭与生命周期契约）；超限判断是外部契约，`LimitBasis` 只是必要条件，没有证明它是最弱的；方法未确定时拒绝的正文义务不在服务器一侧，要在联合运行上对照客户端的请求判断（HS 的 `HeadKnown` 比 RFC 9110 §9.3.2 稍强）；431 只看头部字段；请求行至少支持 8000 字节是单独的配置条件 `HFLimits.LineSupport`；请求级 408 的关闭不是 RFC 9110 的义务，只作为可选策略。见 [`hf-o51-v1.md`](hf-o51-v1.md)。

<!-- entry limitations-scope 3790 -->

- **HTTP 协议形式化（HF-III-H2 第 0 部分）**：Connection 点名 Host 时，「没有既满足 `HFProxy.FwdReq` 又合法的转发」是 HF 定义推出的不可达性，不是 RFC 规定的；HF 没有证明 RFC 排除了独立重建 Host 的所有方式，「代理自己回应」只是模型的保守处置；Host 的独立来源（代理的配置、网关的目标选择）没有形式化，`HFRole.GwReq` 不表达网关请求中 Host 的来源，因此没有网关为这类请求生成合法请求的见证；RFC 9110 §7.6.1 是否直接禁止把 Host 点名为连接选项，登记为解释决定；`HFInterleave.run` 已接入角色与转发义务，多消息偏移与隧道接续见第 3 部分，仍缺本地响应策略的通用实例化。见 [`hf-iii-h2-v1.md`](hf-iii-h2-v1.md)。
- **HF-R5** 的证明按给定消息和起点成立。第 2 部分的接口不能单独推出所有消息均已对应，第 3 部分提供按日志定位的接口，也没有证明可为任意未完成的上游响应选出合规的完整响应计划。
- **HF-R6、HF-R7** 已覆盖保留无主输入的客户端切换，以及两跳盲转发。拒绝日志、切换前发送的新协议数据和完整代理握手的可达性仍需独立检查。
- **HTTP/2 负窗口判定**：只判断已经发生的发送是否合规，不证明每种调度最终都能发完。SETTINGS 增大初始窗口使流窗口变为正数，也算还清负债，RFC 文字只提到 WINDOW_UPDATE，这是解释决定。见[入口清单第 6 节](hf-role-entry.md#6-http2-负窗口的判定口径)。
- **HF 角色入口清单**：没有把各入口合成一个统一谓词，也没有定理断言某个角色的全部入口可以同时满足。`HFProxy.FwdReq` 与 `HFProcessing.FwdKeeps` 的逐行相等比 RFC 严，合并字段行时按 `HFRelayScope.preserved` 或 `HFField.Combines` 判断。

<!-- entry architecture-graph 2700 -->
    HF["HTTP 协议形式化 HF<br/>AllowedProcessing、Exchange（RFC 9110 §4–§15）"]

<!-- entry architecture-relations 7200 -->
| RFC 层的条件、范围、生成函数 ⇄ HF 规范关系（HF-I-A） | 已证：参考算法可靠（`HFProcessing.exec_sound`）；条件裁决双向对应（`HFConditional.prec_should_iff`）；`Conditional`、`CacheMore` 的入口一致（`HFConditional.eval_pre_sound`、`HFConditional.cache_entries_sound`） | `theories/HFConditional.v`、`theories/HFProcessing.v` | 存储的 206（HF-IV） |
| HF 方法与状态码语义 → HF 规范关系（HF-I-B） | 已证：由方法语义构造的上下文良构（`HFExchange.method_ctx_wf`）；允许的结果都能实现（`HFExchange.processing_realized`） | `theories/HFStatus.v`、`theories/HFMethod.v`、`theories/HFExchange.v` | 缓存与代理的状态变化 |
| HF 请求生成 → HF 规范关系（HF-I-C） | 已证：可以发送的请求都能被读懂并得到允许的回答（`HFTurn.turn_nonempty`）；幂等请求的重试与执行一次相同（`HFClient.retry_as_asked`） | `theories/HFClient.v`、`theories/HFTarget.v`、`theories/HFTurn.v` | 经代理转发的往返见下一行 |
| HF 转发与接收 → HF 规范关系（HF-I-D） | 已证：直接往返与经一个代理的往返都把源服务器的回答送到客户端（`HFReceive.direct_sees`、`HFRelay.relay_sees`）；转发保留条件字段（`HFProxy.fwd_keeps_conditions`） | `theories/HFProxy.v`、`theories/HFReceive.v`、`theories/HFRelay.v`、`theories/HFTrip.v` | 连接复用与流式传输（HF-III） |
| HF 目标确定 ⇄ `Spec` 的 authority，→ HF 往返（HF-II-A） | 已证：与 `Spec.effective_authority` 一致（`HFTargetUri.effective_agrees`）；目标在直接往返与代理链上不变（`HFRouted.direct_target`、`HFRouted.chain_target`） | `theories/HFResource.v`、`theories/HFOrigin.v`、`theories/HFTargetUri.v`、`theories/HFRouted.v` | http(s) 以外的 scheme：`Spec` 退回 Host，见 HF-D7 |

<!-- entry architecture-relations 7210 -->
| HF 字段与消息语义 → HF 往返（HF-II-B） | 已证：HTTP/1.1 读取器符合字段值的规范关系（`HFField.line_takes`）；请求的含义在读取与转发后保持（`HFMessage.sent_reads`、`HFMessage.forward_means`）；Date 与重复规则接入完整往返（`HFGenerate.generated_relay`） | `theories/HFSyntax.v`、`theories/HFField.v`、`theories/HFMessage.v`、`theories/HFExact.v`、`theories/HFVersion.v`、`theories/HFTrailer.v`、`theories/HFGenerate.v` | trailer 与 chunked 的组合（HF-III） |

<!-- entry architecture-relations 7220 -->
| HF 表示语义 → HF 处理与往返（HF-II-C） | 已证：206 的生成与读取使用同一个 multipart 关系（`HFReceive.gen206_read`、`HFReceive.gen206_only`）；合并部分响应的前提由强标签的规则推出（`HFValidator.parts_same`）；表示在直接往返中保持（`HFValidator.rep_arrives`） | `theories/HFMedia.v`、`theories/HFMultipart.v`、`theories/HFRepr.v`、`theories/HFValidator.v` | 内容协商见 HF-II-E |

<!-- entry architecture-relations 7230 -->
| HF 上下文字段与认证 → HF 处理与往返（HF-II-D） | 已证：任何抽象应用可以加上认证检查并保持已有的回答（`HFAccess.guard_open`），并由 `AuthExchange` 强制拒绝（`HFAccess.auth_refused`）；凭据经直接往返与一个代理送达（`HFAccess.auth_direct`、`HFAccess.auth_relay`）；重定向时凭据不沿用（`HFAccess.redirect_creds`） | `theories/HFAuth.v`、`theories/HFAccess.v`、`theories/HFRequestFields.v`、`theories/HFResponseFields.v` | Expect 的时序（HF-III） |

<!-- entry architecture-relations 7240 -->
| HF 内容协商 → HF 处理、表示与往返（HF-II-E） | 已证：由任意抽象应用构造出协商的应用（`HFNegotiated.not_negotiated`、`HFNegotiated.serve_exists`）；所得表示在客户端看来也可以合用（`HFNegotiated.negotiated_trip`）；`Cache.vary_match` 是 Vary 匹配的保守情形（`HFVary.match_conservative`、`HFVary.vary_reuse`） | `theories/HFAccept.v`、`theories/HFLookup.v`、`theories/HFVary.v`、`theories/HFNegotiate.v`、`theories/HFNegotiated.v` | 缓存的存储与复用（HF-IV） |

<!-- entry architecture-relations 7250 -->
| HF 双向字节执行 → 读取定义与 HF 往返（HF-III-A） | 已证：已有读取关系的分帧与消费位置（`HFOctets.req_octets`、`HFOctets.rsp_octets`）；参考算法满足接收方的关系（`HFServerRead.server_says_ok`、`HFClientRead.client_says_ok`）；HF-I-D 的直接往返是合规的双向交换（`HFDuplex.direct_compliant`） | `theories/HFOctets.v`、`theories/HFWaits.v`、`theories/HFServerRead.v`、`theories/HFClientRead.v`、`theories/HFAssoc.v`、`theories/HFDuplex.v` | 增量读取、持久连接、提前响应与代理（HF-III-B 至 HF-III-G）；HS 对这些定义的引用 |

<!-- entry architecture-relations 7260 -->
| HF 增量读取与分批发送 → HF 双向字节执行（HF-III-B） | 已证：部分到达时交付的数据属于最终读出的消息（`HFGiven.req_part_final`、`HFGiven.rsp_part_final`）；在交换中成立（`HFFlow.flow_request`、`HFFlow.flow_response`）；中途中断的发送包含在已有的交换中（`HFFlow.sent_in_trip`）；增量读取与一次性读取对应（`HFIncr.serving_once`） | `theories/HFDecode.v`、`theories/HFGiven.v`、`theories/HFSend.v`、`theories/HFFlow.v`、`theories/HFIncr.v` | 提前响应（HF-III-E）与中间组件的流式转发（HF-III-F） |

<!-- entry architecture-relations 7270 -->
| HF 连接 → HF 双向字节执行（HF-III-C） | 已证：一次交换是连接的运行（`HFConn.trip_conn`）；请求方向逐条对应（`HFConn.conn_requests`）；逐条应用参考算法是合法的读法（`HFSeq.sequence_exists`） | `theories/HFPersist.v`、`theories/HFSeq.v`、`theories/HFServerConn.v`、`theories/HFClientConn.v`、`theories/HFConn.v` | 响应方向见下一行 |

<!-- entry architecture-relations 7280 -->
| HF 多请求 → HF 连接（HF-III-D） | 已证：响应方向逐条对应（`HFMulti.conn_responses`）；满足流水线规则的运行是连接的运行（`HFPipe.prun_krun`） | `theories/HFMulti.v`、`theories/HFPipe.v` | 空闲连接上的 408；在读到方法之前的拒绝 |

<!-- entry architecture-relations 7290 -->
| HF 定时交换 → HF 多请求（HF-III-E） | 已证：决定的响应组是 HF-III-D 的 `Wrote` 组（`HFExpect.decided_one_group`）；客户端读出的就是决定的响应（`HFExpect.received_decided`）；写完的请求是 HF-III-A 的 `ReqOctets`（`HFExpect.sent_request`）；继续使用连接的条件是 HF-III-C 的 `ReqPersists` 与 `CKeep`（`HFExpect.next_kept`）；服务器第一步是 HF-II-D 的 `HeadAct`（`HFExpect.first_act`） | `theories/HFExpect.v` | 没有嵌入连接级步骤（HF-R4） |

<!-- entry architecture-relations 7300 -->
| HF 代理执行 → HF 定时交换与代理改写（HF-III-F） | 已证：两条连接都是 HF-III-E 的运行（`HFProxyRun.proxy_runs`）；转发的响应是 HF-I-D 的 `FwdAll`（`HFProxyRun.proxy_fwd_all`）；下游复用的条件是 HF-III-C 的 `ReqPersists true`（`HFProxyRun.down_next`）；本地错误响应满足 HF-I-C 的 `ErrorOk`，本地 407 满足 HF-II-B 的 `HFAccess.Challenged`（`HFProxyRun.local_407_auth`）；入口继承 HF-III-E 的 `ClientReq`、`WaitOk`（`HFProxyRun.compliant_down`） | `theories/HFProxyRun.v` | 响应不流式（HF-R5）；没有嵌入连接级步骤（HF-R4） |

<!-- entry architecture-relations 7310 -->
| HF 连接语义的修改 → HF-III-C 到 HF-III-F（HS-O44） | 已证：FIN 蕴涵对端结束发送（`HFConn.conn_fin`）；空闲连接上没有 400（`HFServerRead.idle_no_400`）；连接级 408 的来源与关闭（`HFServerConn.log_idled`、`HFServerConn.idled_closes`）；请求级与连接级记录分开计数（`HFMulti.conn_log_split`）；`trip_conn` 与 `acts_run` 继承新的前提 | `theories/HFServerRead.v`、`theories/HFSeq.v`、`theories/HFServerConn.v`、`theories/HFConn.v`、`theories/HFMulti.v` | 连接级 408 的客户端归属归 HS |

<!-- entry architecture-relations 7320 -->
| HF 协议切换与隧道 → HF 连接（HF-III-G） | 已证：HF-III-C 的联合执行是 `GRun` 的一部分，没有新协议字节时反之亦然（`HFSwitch.jrun_grun`、`HFSwitch.grun_jrun`），一般情形只投影为两端的运行（`HFSwitch.grun_ends`，反例 `HFSwitchEx.grun_not_jrun`）；服务器的上行边界由 HF-III-C 的 `Sequence` 得到（`HFSwitch.up_split`），下行由 HF-III-D 的 `Replies` 得到（`HFSwitch.down_server`）；`W_switch`、`acts_run`、`trip_conn` 继承 `SwitchOk` | `theories/HFSwitch.v` | 客户端一侧的下行边界（HF-R6）；隧道没有接入代理执行（HF-R7）；两端对应结论的推广 |
<!-- entry architecture-relations 7330 -->
| HF Expect 与提前响应 → HF 连接（HF-III-H1） | 已证：HF-III-E 的服务器义务在连接运行上继承为 `HFExpectConn.ExpectStep`（同一个 `Answered`、`Owed`，回答绑定到当前请求，触发看字节），`x_by` 继承为 `HFExpectConn.EarlyDec`，`Settled` 继承为 `HFExpectConn.ConnSettled`；联合合规运行 `HFExpectConn.EJPath` 投影到 `JRun`（`HFExpectConn.ejpath_jrun`）；不用新步骤的运行就是原来的运行（`HFServerConn.vgroups_nopre`、`vdone_nopre`）；HF-III-D 的 `MInv`、`Ahead` 定义不变，在 `vgroups` 上重新证明 | `theories/HFSeq.v`、`theories/HFServerConn.v`、`theories/HFMulti.v`、`theories/HFLife.v`、`theories/HFExpectConn.v` | 客户端等待义务不在连接上；「不得等待」按调度假定分档；HS 日志归属需要 `NoPre` |
<!-- entry architecture-relations 7340 -->
| HF 请求限制与提前拒绝 → HF 连接（HS-O51） | 已证：条件集合 `HFLimits.RefusalPath` 是 `SStep` 的运行（`HFLimits.keep_srun`），HF-III-C 到 HF-III-H1 关于 `SRun` 的结论全部继承；`HFDuplex.AnswersFor` 的放宽保持 `HFDuplex.refused_method`、`HFServerConn.idle_framed` 的陈述 | `theories/HFLimits.v` | 方法未确定时拒绝的正文义务属于联合运行 |
<!-- entry architecture-relations 7350 -->
| HF 角色 → HF 代理与网关（HF-III-H2 第 0 部分） | 已证：`HFRoles.Duty` 在代理上就是 `HFProxy.FwdReq`、`FwdResp`，在网关上就是 `HFRole.GwReq`、`GwResp`；`HFServerConn.scfg` 的字段 `k_proxy` 是 `HFRoles.ServerOf` 在服务器一端的取值（`HFRoles.server_proxy`）；`fq_length` 的放宽保持原有转发 | `theories/HFRoles.v`、`theories/HFProxy.v` | 网关义务没有新增内容 |
| HF 持久连接 → HF 代理双连接 | 两侧保留各自的 Expect 历史，按序号见证关联请求和响应 | `theories/HFInterleave.v`、`theories/HFInterleaveEx.v` | `Steady` 与 `Framings` 是读取来源定理的附加前提 |
| HF 增量接收 → HF 双连接 | `ReqPart` 和 `RspPart` 按解码后的内容检查写出。响应可在上游完整读取前开始转发 | `theories/HFRelayFlow.v`、`theories/HFRelayFlowEx.v` | 使用者指定消息起点与转换契约 |
| HF 双连接 → HF 隧道 | 用请求日志和实际读取确定切换位置。两跳传递分别验证 | `theories/HFPositions.v`、`theories/HFCut.v`、`theories/HFTunnelLink.v` | 兼容性由新协议契约提供 |
<!-- entry guide-paths 8600 -->

### HTTP 协议形式化 HF

<!-- entry guide-paths 8605 -->

先读 [`hf-goals.md`](hf-goals.md)：最终目标与验收标准。

<!-- entry guide-paths 8610 -->

1. [`hf-i-a-v1.md`](hf-i-a-v1.md)：HF-I-A 报告。第 0 节是结论，第 2 节说明上下文每个字段的来源，第 3 节列出对 RFC 的解释决定，第 6 节是旧定义的偏差与修正，第 7 节是逐条追溯。定义从 `theories/HFContext.v` 的 `ctx` 读起，再读 `theories/HFConditional.v` 的 `Prec` 与 `theories/HFProcessing.v` 的 `Processing`，最后读 `exec` 与 `exec_recommended`。
2. [`hf-i-b-v1.md`](hf-i-b-v1.md)：HF-I-B 报告。先读 `theories/HFMethod.v` 的 `app`、`Asked` 与 `Answers`，再读 `theories/HFStatus.v` 的 `Holds` 与 `ErrorOk`，最后读 `theories/HFExchange.v` 的 `Exchange`。
3. [`hf-i-c-v1.md`](hf-i-c-v1.md)：HF-I-C 报告。先读 `theories/HFClient.v` 的 `ClientReq` 与 `MayRetry`，再读 `theories/HFMethod.v` 的 `rules` 与 `PutAsks`，最后读 `theories/HFTurn.v` 的 `Turn`。
4. [`hf-i-d-v1.md`](hf-i-d-v1.md)：HF-I-D 报告，第 7 节是 HF-I 的逐项归属。先读 `theories/HFProxy.v` 的 `FwdReq` 与 `FwdResp`，再读 `theories/HFReceive.v` 的 `Direct` 与 `theories/HFRelay.v` 的 `Relay`，最后读 `theories/HFAgent.v` 的 `Redirects` 与 `Recovers`。
5. [`hf-ii-a-v1.md`](hf-ii-a-v1.md)：HF-II-A 报告。先读 `theories/HFOrigin.v` 的 `ident_of` 与 `Equivalent`，再读 `theories/HFTargetUri.v` 的 `target_of` 与 `Sends`，然后读 `theories/HFAuthority.v` 的 `Authoritative` 与 `RouteOk`，最后读 `theories/HFRouted.v`。
6. [`hf-ii-b-v1.md`](hf-ii-b-v1.md)：HF-II-B 报告。先读 `theories/HFField.v` 的 `std`、`Takes` 与 `Combines`，再读 `theories/HFMessage.v` 的 `message` 与 `Means`，然后读 `theories/HFTrailer.v` 的 `TrailerGen` 与 `TrailerUse`，最后读 `theories/HFGenerate.v` 的 `generated_relay`。
7. [`hf-ii-c-v1.md`](hf-ii-c-v1.md)：HF-II-C 报告。先读 `theories/HFMedia.v` 的 `MediaText` 与 `SameMedia`，再读 `theories/HFRepr.v` 的 `Applied` 与 `ContentFor`，然后读 `theories/HFMultipart.v` 的 `MultiBody` 与 `PartText`，最后读 `theories/HFValidator.v` 的 `TagsMarked` 与 `rep_arrives`。
8. [`hf-ii-d-v1.md`](hf-ii-d-v1.md)：HF-II-D 报告，第 2 节回答合法性、充分性与可组合性三问。先读 `theories/HFAuth.v` 的 `Group` 与 `Challenges`，再读 `theories/HFAccess.v` 的 `guard`、`Challenged`、`AuthExchange` 与 `Answered`，然后读 `theories/HFRequestFields.v` 的 `RequestContext`，最后读 `theories/HFResponseFields.v` 的 `ResponseContext`。
9. [`hf-ii-e-v1.md`](hf-ii-e-v1.md)：HF-II-E 报告，第 4 节说明与缓存的交接。先读 `theories/HFAccept.v` 的 `Rated` 与 `AcceptField`，再读 `theories/HFNegotiate.v` 的 `judge` 与 `Negotiates`，然后读 `theories/HFVary.v` 的 `SelectedBy`，最后读 `theories/HFNegotiated.v` 的 `negotiated`、`NegExchange` 与 `negotiated_trip`。
10. [`hf-iii-a-v1.md`](hf-iii-a-v1.md)：HF-III-A 报告，第 0 节回答六个问题，第 10 节是 HS 的恢复条件。先读 `theories/HFOctets.v` 的 `ReqOctets` 与 `RspOctets`，再读 `theories/HFServerRead.v` 的 `ServerSays` 与 `ServerThen`，然后读 `theories/HFClientRead.v` 的 `ClientSays` 与 `theories/HFAssoc.v` 的 `Answers`，最后读 `theories/HFDuplex.v` 的 `Trip` 与 `Compliant`。
11. [`hf-iii-b-v1.md`](hf-iii-b-v1.md)：HF-III-B 报告，第 0 节回答五个问题。先读 `theories/HFDecode.v` 的 `Decodes`，再读 `theories/HFGiven.v` 的 `Gives`、`ReqPart` 与 `Course`，然后读 `theories/HFIncr.v` 的 `feed` 与 `Serving`，最后读 `theories/HFSend.v` 与 `theories/HFFlow.v`。
12. [`hf-iii-c-v1.md`](hf-iii-c-v1.md)：HF-III-C 报告。先读 `theories/HFPersist.v` 的 `Persists`，再读 `theories/HFSeq.v` 的 `Sequence`，然后读 `theories/HFServerConn.v` 的 `SStep` 与 `theories/HFClientConn.v` 的 `KStep`，最后读 `theories/HFConn.v` 的 `conn_requests`。
13. [`hf-iii-d-v1.md`](hf-iii-d-v1.md)：HF-III-D 报告。先读 `theories/HFMulti.v` 的 `MInv` 与 `conn_responses`，再读 `theories/HFPipe.v`，第 3 节是模型内见证。
14. [`hf-iii-e-v1.md`](hf-iii-e-v1.md)：HF-III-E 报告。先读 `theories/HFExpect.v` 的 `xst`、事件谓词、`Due` 与 `XStep`，再读 `XInv` 与各定理、`Settled` 与 `CompliantXRun`，最后读 `theories/HFExpectEx.v` 的 `expect_timeline` 与 `hints_then_continue`；第 9 节是首次评审的整改对照。
15. [`hf-iii-f-v1.md`](hf-iii-f-v1.md)：HF-III-F 报告。先读 `theories/HFProxyRun.v` 的 `pst` 与 `PStep`，再读 `PInv`、`PDuty`、`ProxyMet` 与各定理，最后读 `theories/HFProxyRunEx.v` 的 `stream_up`、`proxy_run_e` 与带 100-continue 的三条运行。
16. [`hf-o44-impl-v1.md`](hf-o44-impl-v1.md)：HS-O44 定义修改的报告。先读第 1 节的定义变化，再读 `theories/HFConn.v` 的 `FinFrom`、`theories/HFServerRead.v` 的 `ReqBegun` 与 `theories/HFSeq.v` 的 `Idled`，最后读第 6 节的见证变化。
17. [`hf-iii-g-v1.md`](hf-iii-g-v1.md)：HF-III-G 报告。先读 `theories/HFDuplex.v` 的 `SwitchOk` 与 `theories/HFServerConn.v` 的 `W_switch`，再读 `theories/HFSwitch.v` 的 `server_switch`、`client_switch`、`server_over`，然后读 `proto`、`EarlyOk`、`GStep`、`grun_jrun` 与第 4 节的边界，最后读 `theories/HFSwitchEx.v` 的见证与第 5 节的 `TStep`；第 9 节是首次评审的整改对照。
18. [`hf-iii-h1-v1.md`](hf-iii-h1-v1.md)：HF-III-H1 报告。先读 `theories/HFSeq.v` 的 `R1_head`、`R1_rest`、`R1_drop` 与 `theories/HFServerConn.v` 的 `W_early`、`vgroups`、`vdone`，再读 `theories/HFMulti.v` 的 `Decided`、`Written` 与 `theories/HFLife.v`，然后读 `theories/HFExpectConn.v` 的 `HeadAlone`、`AnsweredNow`、`Owes`、`ExpectStep`、`EPath`、`EJPath`、`ConnSettled`、`bodying_next`，最后读 `theories/HFExpectConnEx.v` 的见证；第 0.1 节是首次评审的整改；第 5 节是给 HS、SD-II、IV 的兼容清单。
19. [`hf-o51-v1.md`](hf-o51-v1.md)：HS-O51 审查报告。先读第 0 节的结论与逐项裁决，再读 `theories/HFDuplex.v` 的 `MethodFixed` 与 `AnswersFor`，然后读 `theories/HFLimits.v` 的 `LimitExceeded`、`LimitBasis`、`RefusalEntry`、`RfcRefusalPath` 与 `refusal_source`，最后读第 4 节 #706 的回归材料。
20. [`hf-iii-h2-v1.md`](hf-iii-h2-v1.md)：HF-III-H2 第 0 部分的报告。先读第 1 节与 `theories/HFProxy.v` 的 `fq_length`、`canon_length`，再读 `theories/HFRoles.v` 的 `ikind`、`ServerOf`、`Duty`，最后读第 2 节 Host 的四段陈述。
21. [双连接执行](hf-iii-h2-v1.md#6-双连接执行)：从 `HFInterleaveEx.expect_relay` 的两个 POST 请求头开始，依次读 `HFInterleave.run`、`HFInterleave.sent_downstream` 和 `HFInterleave.read_source`。
22. [双向流式转发](hf-iii-h2-v1.md#7-双向流式转发)：先对照 `HFRelayFlowEx.before_complete` 和 `HFRelayFlowEx.second_waits`，再读 `HFRelayFlow.copied`、`HFRelayFlow.stream` 与 `HFRelayFlow.resolved`。
23. [消息定位与切换](hf-iii-h2-v1.md#8-消息定位与切换)：先读 `HFPositions.chain` 和 `HFCutEx.crossed_cut`，再读 `HFTunnelLink.joined`、`HFTunnelLink.bridge` 与 `HFTunnelLinkEx.relay_both`。
24. [最终角色入口清单](hf-role-entry.md)：实现者先读第 1 节的公共部分，再读自己角色一节。负窗口的判定从 `HFH2DebtHistory.sender_complies` 与 `HFH2DebtHistory.after_reduction_iff` 读起。
