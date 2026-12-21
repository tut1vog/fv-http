<!-- 执行语义 ES：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry readme-results 300 -->
- **执行语义（ES）。** 把 SD 的一对一立即转发扩展为异步 FIFO、部分写入与连接关闭、顺序重试，证明链级安全结论迁移到这些执行上（`ESChainAsync.es_h2_async`、`ESAbortChain.es_h2_xboundary`、`ESRetryConc.es_z_safe`）。其中证明了重复提交不是走私：每条连接都边界完整时，任意重试仍可重复提交（`ESRetryWitness2.i_dup`）。对只能看到观察历史的前端，按观察层级（只看自己、交付反馈、关闭信息、提交确认）给出了最大可靠重试策略的可执行精确判定（`ESObsDec.es_exec_o01`、`ESObsDec.es_exec_o2`、`ESObsDec.es_exec_o3`），并证明在读方接受完整请求时，相对于逻辑至多一次的最大策略与它一致（`ESObsDec.es_amo_ks`）。DA 的 H1 历史类的反向可达性（O-a′）按层级回答：满足读方合同的执行恰好产生“第 j 条消息就是第 j 次写入”的历史（`ESReach.contract_layer`），它严格小于 `H1Rep`；一个不满足合同的固定读方能产生每个 `H1Rep` 历史（`ESReach.h1rep_layer`）；DA 的结论在前者上与执行双向一致（`ESReach.da_to_es`、`ESReach.es_to_da`）。在有限连接池中（多条连接交错、一条连接按 FIFO 承载多个请求），逐连接的边界安全不足以推出连接池安全；加上连接隔离与可靠的提交记录后，每个后端提交都有全局来源（`ESRes.compose_provenance_sound`），加上分配完整性与不重复的提交记录后，没有请求被提交两次（`ESRes.compose_amo_unique`），并且这些前提在模型的每个可达状态上都已证明（`ESPool.es_pool_safe`）；逐连接 SD 边界安全只约束位置，推不出来源（`ESResWitness.w_sd_not_prov`）。只保存 `N` 个槽位、按代次复用槽位的资源模型精化到这个逻辑连接池（`ESRes.res_sim_step`），全局来源、至多一次与逐连接 SD 安全通过精化迁移到只用运行态陈述的性质上（`ESRes.res_safe`、`ESRes.res_sd`）；复用槽位而不清除旧状态会破坏来源（`ESResWitness.w_stale`）。多个客户端共享持久连接时（每个客户端内 FIFO 派发、客户端之间任意交错），每个后端提交恰有一个来源，属于唯一的客户端，并与该客户端自己的请求相关（`ESShare.share_prov`、`ESShare.share_amo`）；同一客户端在同一连接上的请求按客户端顺序完成，跨连接则不保证（`ESShare.share_client_order`、`ESShareWitness.cross_conn_inversion`）。客户端共享与有限槽位复用同时存在时，统一模型分别被共享模型和资源模型模拟，两条到连接池的路径在共同观察上一致（`ESUnify.unify_obs_full`），来源、至多一次与运行时身份由两边已有结论联合迁移而来，没有对统一模型重新做归纳（`ESUnify.unify_safe`）。在这个统一模型上加入响应方向（逐槽位、逐代次的等待队列，中间响应与最终响应），交给客户端的响应恰好对应一个请求，并且那个请求就是该客户端发出的（`ESResp.resp_owner`），其中交付目标与对应关系来自不同的执行记录；一个请求至多一个最终响应（`ESResp.resp_final_unique`），同一（槽位，代次）上按请求顺序交付（`ESResp.resp_order`），跨槽位则不保证（`ESRespWitness.resp_cross_slot`）。再给响应加上独立于前端队列的后端生成来源：后端在（槽位，代次）上按自己读到的提交生成响应，每个交付的响应恰有一个生成它的请求，并且这个请求由交付目标客户端发出（`ESGen.gen_e2e`），生成来源与前端队列给出的对应一致（`ESGen.gen_queue`）；后端按提交生成响应是模型中的合同，不是从实现推出的。最后把响应换成字节：后端用 RFC 写方写出字节（可以分多次刷出、把一个响应切开），前端用 RFC 参考读方 `spec_resp` 按自己派发的请求方法解析，在不完整的前缀上读不出东西（`ESBytesRFC.rfc_online`）；一次读取恰好消耗一个已生成响应的写入并读回它，字节流中每个位置唯一属于一个响应（`ESBytes.bread_exact`、`ESBytes.bytes_owned`），端到端归属在字节层成立（`ESBytes.bytes_e2e`）；协议切换（101）或“Connection: close”之后前端不再按 HTTP 读该连接（`ESBytesRFC.rfc_tunnel_stops`、`ESBytes.stop_no_read`）。ES-V-H 处理读不完的交换：每个已派发请求处于等待、部分、完成、终止之一，只按一个方向推进，终止的请求永远不会完成（`ESLife.blife_adv`、`ESLife.bterm_not_completed`）；读方返回停止时下一状态停止，HTTP 中停止恰好是关闭或隧道（`ESTerm.reader_stop_next`、`ESTermRFC.rfc_stop_scope`）；以关闭定界的响应需要独立的 EOF 合同 `RdEof`，分帧合同推不出它（`ESTermRFC.online_not_eof`），在该合同下它只在后端关闭后读出且是连接上最后一个写入（`ESTerm.cls_last`）；完成的请求有唯一的最终响应，并在请求与响应都用 RFC 序列化与解析的完整 HTTP 实例中无额外前提地成立（`ESLife.done_e2e`、`ESTermRFC.ht_done_e2e`）。ES-V-I 把两个方向闭合在同一条执行上：字节层的一条执行同时投影为请求方向与响应方向的历史（`ESJoint.joint_trace`），每个提交经派发位置对应唯一的（槽位，代次，序号），提交、后端提交、生成与交付都指向同一个身份（`ESJoint.JId`、`ESJoint.id_generated`）；提交的状态分为未提交、排队、等待、部分、完成、终止，排队与派发互斥，正常关闭不改变状态，清除槽位或读方停止使该槽位的请求进入终态，重开后旧请求保持终态（`ESJoint.dispatched_partition`、`ESJoint.wipe_bidir`、`ESJoint.reopen_bidir`）；总定理在外部合同下对任意有限执行前缀给出联合不变量、完成请求的端到端交付与状态单调，完整 HTTP 实例中合同全部已证（`ESJointMain.es180_joint`、`ESJointMain.ht_joint_main`）。一个提示线索：读方停止之后前端仍可把排队的请求派发到同一连接，这个请求从排队直接终止（`ESJointWitness.jt_run_stopped`、`INVJLife.jdispatch_stopped`）。提前 EOF 只证明了“任何不重开的有限延长中不完成”与“存在一条一直等待的无限执行”（`ESJoint.drained_never_done`、`ESJoint.idle_forever`），没有无限执行上的活性结论。HTTP/1.1 部分到此暂时闭合。ES-VI-A 开始 HTTP/2：多个请求共享一条连接、交错执行、乱序完成的抽象流模型中，流的身份是（连接槽位，代次，Stream ID），提交保留 HTTP/1.1 模型中的原始身份；任意有限交错执行中每个流的投影是合法生命周期运行，每个交付交给发出其所有者的客户端，每个提交完成时恰好收到一个最终响应（`ESMuxMain.es190_mux`）；不同流上的流级事件可以交换（`ESMux.local_commute`），但开流与结束流的事件之间经连接级共享状态相互影响，不能一概交换（`ESMuxWitness.final_enables_start`）；后提交的请求可以先完成（`ESMuxWitness.mx_reverse`）；Stream ID 不是流的身份，连接重建后会被另一个请求复用（`ESMuxWitness.sid_not_identity`）。抽象流状态与 RFC 9113 第 5.1 节的状态机对应（`ESMuxRFC.rfc_sim`），完整的 HTTP/2 帧语义实例留给后续阶段。ES-VI-B 加入终止语义：客户端与服务端各自发起的流重置、GOAWAY 与 Last-Stream-ID、连接的正常、排空、关闭三种状态，以及本地重置后仍在途的帧（到达、连接级更新、应用层交付分开，在途帧没有交付，`ESMuxTerm.late_no_delivery`）；执行状态与处理证据分开，证据分为确定未处理、可能已处理、响应完成，重置本身不推出未处理（`INVMuxTerm.evid_rst_possible`），关于服务端实际行为的结论只在显式的协议遵守合同 `Honest` 下成立（`INVMuxTerm.evid_unproc_sound`、`INVMuxTerm.evid_possible_open`、`INVMuxTerm.unproc_needs_contract`）；GOAWAY 的界只能下降，界低于已完成的流时没有任何合同成立（`ESMuxTermWitness.tw_contradiction`）；总定理见 `ESMuxTermMain.es200`。ES-VI-C 加入流量控制：发送方与接收方各自的连接级与流级窗口（取值于整数，流窗口可为负）、DATA、WINDOW_UPDATE、SETTINGS_INITIAL_WINDOW_SIZE 与双向在途队列；两端窗口之差恰是在途部分（`ESFlowMain.conn_accounting`、`ESFlowMain.str_accounting`），接收方连接窗口从不为负（`ESFlowMain.rcw_nonneg`），重置后在途的 DATA 照常消耗窗口而不交付（`ESFlowMain.recv_accounting`）；可执行性、状态等价、观察等价三种交换性分开定义，后两者互不蕴含（`ESFlowWitness.fw_state_not_obs`、`ESFlowWitness.fw_obs_not_state`），同一连接上不同流的两个 DATA 两种顺序都可执行当且仅当连接窗口覆盖两者（`ESFlowMain.send_send_enab_iff`），共享窗口的竞争使两个各自可执行的事件不可交换（`ESFlowWitness.fw_race`）；资源模型的执行投影到 ES200（`ESFlowMain.es210_es200`）。ES-VI-D1 在流量控制下面加入帧层：HEADERS、CONTINUATION、DATA 三种帧及其标志与填充，帧载荷长度、流量控制长度与消息内容长度分开（`ESFrame.len3`、`ESFrameMain.len_stream`）；发送端与接收端各自的帧级生命周期，发送端发出 END_STREAM 后即使接收端还没收到也不能再发 DATA 或 HEADERS（`ESFrameMain.no_send_after_end`）；未完成字段块是连接级状态，字段块打开时只能发送同一流的 CONTINUATION（`ESFrame.send_interleave`、`ESFrameMain.block_exclusive`）；交给抽象 HPACK 解码器的字节串是一个完成字段块按发送顺序的拼接（`ESFrameMain.block_order`），只有完整消息被交付（`ESFrameMain.deliver_complete`）；HEADERS 带 END_STREAM 而不带 END_HEADERS 时旧的 `H2State` 拒绝随后的 CONTINUATION，帧模型允许它（`ESFrame.h2state_cont_gap`、`ESFrameWitness.fx_split`）；帧模型的执行投影到 ES210 与 ES200（`ESFrameMain.es220`、`ESFrameMain.es220_es200`）。ES-VI-D2 修正了这一差异，修正后发送端帧自动机的每一步都是 `H2State.send_step` 的一步（`ESFrame.sauto_h2state_all`）；给出不涉及帧语义的响应消息合法性 `ESMsg.RespValid`（`:status`、字段、尾部字段、Content-Length、请求方法上下文），并证明它与已有响应层判定等价（`ESMsg.resp_check_iff`）；结构上完整的消息可以不合法（`ESMsgWitness.mw_complete_invalid`），经过验证的交付恰是其中合法的那些（`ESMsgMain.vdel_iff`）；片段拆分、DATA 拆分与填充变化不改变重组出的消息与解码器状态（`ESMsgFrame.framing_invariance`），合法响应在解码器同步的合同下都可由帧序列实现（`ESMsgFrame.realize`）；总定理见 `ESMsgMain.es230`。ES-VI-D3 加入请求方向的帧语义：客户端的 HEADERS、CONTINUATION、DATA 与尾部字段按序重组，用请求方向自己的解码器与窗口，交给已有的 `H2Msg.accept`（`ESBi.qdel_iff`、`ESReq.accept_head`）；两个方向共享流身份与生命周期。响应校验的请求方法不再由环境给出：每个经过验证的响应 `(x, r)` 都有唯一的提交 `g` 与方法 `m`，满足 `ESBiMain.RequestMethod`（`m` 来自同一执行中同一流已验证的请求首部）与 `RespValid`（`ESBiMain.es240`、`ESBiMain.rm_unique`）；响应只要求请求首部已验证，可以在请求体传输期间完成（`ESBiMain.resp_needs_head`、`ESBiWitness.bw_early`）。ES-VI-E1 把 HTTP/2 前端（ES240）与 HTTP/1.1 后端（ES180）放进同一条联合执行（完整缓冲）：HTTP/2 一侧交付请求的那一步，代理在同一步把降级结果作为新的 HTTP/1.1 提交；从 HTTP/2 提交、流键、HTTP/1.1 提交、派发位置到后端连接位置的身份链由执行推出，没有假设跨协议归属函数，每一环都是单射（`ESXMain.x_chain`、`ESXMain.x_inj`）；方法与消息体保持，后端提交在 IP 的方法、目标与正文观察量上与派发的请求一致（`ESXMain.x_preserve`、`ESXHttp.hx_ip`）；不要求两侧全局顺序一致，也没有跨后端连接的全局 FIFO，只有同一后端连接上派发顺序等于写出顺序（`ESXMain.x_order`）；联合执行投影为 ES240 与 ES180 的执行，总定理见 `ESXMain.es250`，完整 HTTP 实例见 `ESXHttp.hx_es250`，乱序完成、顺序派发、多后端连接的实例见 `ESXWitness.xw_run`。与 IP 链定理之间的四项桥接义务列在 [`docs/execution-semantics-v25.md`](docs/execution-semantics-v25.md) 第 6 节。ES-VI-E1-B 处理这四项义务，只做单向精化，也不假设两种来源见证相同。完整请求读方与三元视图读方的消费边界相同，视图是完整请求的投影，投影会丢失字段（`ESBridge.same_boundary`、`ESBridge.view_loses`）。在共同域上，nginx 的请求解码与 ES 的 `H2Msg.accept` 加降级在方法、目标、正文上一致，但两种解码器在两个方向上都有分歧（`ESBridge.dec_agree`、`ESBridge.dec_sep`）。IP 所用的字节级 HTTP/2 执行（线上帧、HPACK）在“每帧被接受、字段块连续”的范围内精化到 ES 的请求接收语义，HPACK 状态与每个流的输入都对应（`ESBridgeRun.b1_run`、`ESBridgeRun.b1_prefix`）。ES 的流号与客户端的流号一般只差一个重命名（`ESBridgeRun.sid_sep`）。IP 的字节位置足迹恰是 ES 接收方路由到该流的帧（`ESBridgeIP.b2_foot`）。在 `IPXUnify.ipu_h2` 的同一组见证上，每个后端最终提交的 IP 来源与 ES 对该流请求的判断一致（`ESBridgeIP.es260`）。这一结论在 IP 的具体实例上非空（`ESBridgeIP.es260_nonempty`）。ES-VI-E1-C 在一个只由帧日志与配置数决定的适用范围 `BridgeScope` 内（每帧被接受、字段块连续、没有 RST_STREAM、DATA 总量不超过 ES 窗口、并发上限不超过 ES 槽位上限；`ESBridgeJoint.bscope_iff`）补上了到完整 `ESBi.bstep` 的模拟：具体执行的每个可达状态都由 ES240 的一条运行模拟，流号经单射重命名，ES 发送方自动机与窗口的可行性由具体状态机推出（`ESBridgeJoint.es266`、`ESBridgeSim.kind_post`）。ES240 的交付提升为 ES250 的联合执行，其 `xmap` 恰是具体流的完整消息（`ESBridgeJoint.es267`），IP 的每个提交经同一具体流号对应到 `xmap` 中的同一请求（`ESBridgeJoint.es268`），总定理 `ESBridgeJoint.es270`。三个边界实例说明范围中的 RST、窗口、并发条件不能去掉（`ESBridgeJoint.bound_rst` 等），剩余义务见 [`docs/execution-semantics-v27.md`](docs/execution-semantics-v27.md) 第 6 节。ES-VI-E2-A 进入流式转发：接收、翻译、写入与提交可以重叠，五个执行事实（开始接收、首部验证、开始写入、完整验证、后端提交）分开建模。翻译的前缀合同 p ≼ q ⇒ T_partial(p) ≼ T_full(q) 是独立前提，首部决定的翻译满足它（`ESStream.hdet_contract`），content-length 原样复制的 HTTP/2 → HTTP/1.1 翻译是实例（`ESStreamH2.verbatim_contract`），而 ES250 所用的按数据计算 content-length 的翻译不满足（`ESStreamH2.base_not_prefixc`）。在合同下，每条有限执行上写入只延长、来源确定，正常完成时写入等于完整缓冲的翻译（`ESStream.es280`）；请求未完成即已写入的非空实例见 `ESStreamH2.es279`，写入超前于最终验证的边界见证见 `ESStreamH2.stream_outruns`，见 [`docs/execution-semantics-v28.md`](docs/execution-semantics-v28.md)。ES-VI-E2-B 处理请求最终没有合法完成的情况：前缀保持、前缀可实现性（由增量验证维持）与中止安全三条性质分开，后端用自己的读取器读连接字节并提交，状态中没有把后端提交与前端合法连起来的规定。在保守策略（最终验证前扣留、部分写入后关闭连接、重开进入新一代）与六条合同下，后端的每个提交都是一个通过前端验证、合法且完整写入的请求，区间恰是它的字节（`ESStreamLife.backend_commit_sound`）；中止的请求输出留在原处、记录不再改变，是所在连接代的最后一个，字节是合法翻译的真前缀或完整翻译（`ESStreamLife.abort_shape`、`ESStreamLife.abort_frozen`）；关闭的代不再改变（`ESStreamLife.closed_frozen`）；主定理 `ESStreamLife.es290`，HTTP/2 → HTTP/1.1 实例以 RFC 参考读取器为后端，合同全部已证（`ESStreamLifeH2.es290_h2`）。去掉扣留，后端会提交一个从未通过前端验证的请求（`ESStreamLifeH2.no_withhold_commit`）；去掉关闭，后端会把被中止请求与下一个请求的字节拼成一个请求（`ESStreamLifeH2.no_close_misattribution`），见 [`docs/execution-semantics-v29.md`](docs/execution-semantics-v29.md)。ES-VI-E2-C 在这个保守策略之上加入响应侧，作为流式执行阶段的收口：前端最终验证、请求字节写完、后端解析提交、后端最终响应、前端投递五个事件分开建模，定义中不预设次序；必要的次序是定理（最终响应需要同一位置的后端提交，`ESStreamResp.resp_needs_commit`），其余次序可以交错（`ESStreamRespH2.es292_separate`）。后端可以在提交之前根据未读字节提前回答并停止读取那一代；提前回答过的代此后冻结、永不复用，请求只能中止、连接只能关闭（`ESStreamResp.early_frozen`、`ESStreamResp.early_no_reuse`）。每个投递的响应属于唯一的请求：最终响应属于已验证、合法、完整写入并被后端提交的请求，提前响应属于写过字节而未被提交的请求（`ESStreamResp.deliv_owner`）。观察等价分请求、响应、生命周期三层，各有条件：在后端响应只经由请求依赖提交消息的条件下，请求层与投递数相同则已投递的最终响应相同（`ESStreamResp.es298`），提前响应与生命周期不由前两层决定（`ESStreamRespH2.sep_early`、`ESStreamRespH2.sep_life`）。流式与完整缓冲的一般等价不成立，界线是提前响应时请求是否已通过最终验证：完整缓冲下总是（`ESStreamResp.fb_early_validated`），流式下可以不是（`ESStreamRespH2.es299_boundary`）。主定理 `ESStreamResp.es300`，每条执行的请求侧仍满足 ES290；HTTP 实例 `ESStreamRespH2.es300_h2`，并补证了实例的 `IVFin`（`ESStreamLifeH2.ivfin2`）。见 [`docs/execution-semantics-v30.md`](docs/execution-semantics-v30.md)。ES-VI-E3-A 把 ES250 的身份链反过来读：后端连接交出的每个 HTTP/1.1 响应只按代理自己的记录（它回答的提交 → `xmap`）回到 HTTP/2 原始流，没有路由合同；两个响应去同一个流当且仅当来自同一个后端位置（`ESXRoute.route_iff`），每个流至多一个最终响应、之前的都是信息响应（`ESXRoute.route_final_unique`、`ESXRoute.route_interim`）；归属、可投递性与投递分开，重置或关闭的流此后不再投递，但归属不转移（`ESXRoute.term_no_delivery`、`ESXRoute.fwd_three`）；流式模型中的提前响应按开始时记下的流路由，不产生任何提交事实（`ESStreamRoute.early_route`、`ESStreamRoute.fwd_keeps`）。ES-VI-E3-B 让转发真正发送：路由后的响应按原始请求的方法转换（`ESRespConv.cv_seq`，保持关系 `ESRespConv.RespPreserved` 独立定义：状态码、保留字段、正文、trailers、信息与最终之分），按 ES230 规范分帧，用 ES240 的发送步骤发到目标流；客户端的每个验证交付都回答路由到这个流的唯一已发送最终响应，带 ES310 的完整身份链，正文逐字节等于转换后正文（`ESXResp.deliv_source`、`ESXResp.es320`）；字段块编码器与解码器在执行中保持同步，客户端实际交付的整个消息就是转发响应序列的转换（`ESXSync.es330`）；不声称转发的响应最终被交付。ES-VI-F2 把流式前端接到 HTTP/2 帧执行：前端请求与 ES240 的流一一对应，前端验证的首部给出的方法就是同一流上验证的方法，前端取到的正文是该流已收 DATA 的前缀（`ESXStream.es332`、`ESXStream.es333`、`ESXStream.es334`）；流式路径的响应复用 ES330 的编解码同步发到原始流，正常响应带来源请求的前端最终验证与后端提交，提前响应只带方法、语义与同步，来源请求在任何连接代上都没有后端提交（`ESXStream.es335`、`ESXStream.es336`、`ESXStream.es340`）；真实帧上的提前响应实例见 `ESXStreamWitness.zw_early`。ES-VI-F3 用同一个谓词 `ESE2E.EndToEndSafe` 陈述两条路径的端到端结论：对路径状态上客户端可能做出的每个验证交付，原始请求唯一、请求与响应语义保持、回答经转发记录归属于该原始请求、每个流至多一个回答、编解码同步与代隔离、提前响应的来源请求没有后端提交而最终响应的有，七项性质共用同一个原始请求与回答；在一个合同记录下两条路径的每个可达状态都满足它（`ESE2E.es350`），合同在一个实例上同时成立，五个场景（完整缓冲与流式的正常交付、提前响应、重置、重开）都非空（`ESE2EWitness.es349`）；流式正常路径上前端正文等于流已收的全部 DATA，除非流的请求已变坏（`ESE2EBody.es345_body`）；在 ES270 的同一组见证上 IP、SD 与 ES 的结论衔接（`ESE2EBridge.es348`）。见 [`docs/execution-semantics-v35.md`](docs/execution-semantics-v35.md)。最终一轮（ES-F01–ES-F08）在执行历史上证明两条路径的每条执行在每个流上至多一次验证的最终交付（`ESE2EOnce.es_f01_buffered`、`ESE2EOnce.es_f01_streaming`），给出统一入口 `ESFinal.es_final`，审计全部合同、守卫与范围，并以 `scripts/es-freeze.py` 冻结 ES v1.0 的核心定义与主要陈述；研究问题的最终回答与四个层次（模型内部、协议参考实例、实现对应、真实部署）见 [`docs/es-final.md`](docs/es-final.md)。主定理 `ESXRoute.es310`，实例 `ESXRouteWitness.xr_run`、`ESStreamRouteH2.es309_stream`。见 [`docs/execution-semantics-v31.md`](docs/execution-semantics-v31.md)。

<!-- entry readme-proved 700 -->
  - ES01–ES350、ES-F01–ES-F08（ES v1.0，已冻结）；

<!-- entry roadmap-done 1000 -->
| 执行语义 ES（ES01–ES350、ES-F01–ES-F08，v1.0 已冻结） | ES-I 到 ES-IV-D、ES-R-I、ES-V-A 到 ES-V-I、ES-VI-A 到 ES-VI-E3-B、ES-VI-F1、ES-VI-F2、ES-VI-F3、ES-FINAL 完成：异步、中止关闭、重试，观察能力与最大可靠重试策略的可执行精确刻画；HTTP/1.1 历史的反向可达性（O-a′）按层级解决；有限连接池的组合定理；有限槽位资源模型到逻辑连接池的精化与安全性质迁移；多客户端共享持久连接的逐客户端来源与顺序；共享客户端与有限资源池的统一模型，两条精化路径观察一致，安全性质由已有模型联合迁移；统一模型上的请求响应对应：交付目标与请求来源一致、最终响应唯一、同一（槽位，代次）上按请求顺序交付，ImplRR 是其特例；独立于前端队列的后端生成来源，交付的响应恰有一个由交付目标发出的生成来源请求；响应字节流：RFC 写方与参考读方的在线分帧，读取恰好消耗一个写入，端到端归属在字节层成立；终止与未完成的交换：请求级生命周期，终止不蕴含完成，读方停止与下一状态、独立的 EOF 合同，完整 HTTP 双向实例；双向联合闭合：同一条执行上的身份映射、六状态投影、关闭、异常终止与跨代隔离，总定理 ES180；HTTP/1.1 部分暂时闭合；多路复用抽象流模型：连接代次 + Stream ID 的身份、流生命周期与 RFC 9113 状态对应、共享轨迹与单流投影、带显式前提的交换性、乱序完成的实例，总定理 ES190；终止语义：本地与远端重置、GOAWAY 与排空、在途帧不交付，执行状态与处理证据分开，证据可靠性依赖显式合同，总定理 ES200；流量控制：双层窗口、在途记账、负窗口，三种交换性与资源充足条件，总定理 ES210；帧与消息重组：三种长度、两端分开的帧级生命周期、连接级字段块独占、片段与消息体顺序、只交付完整消息，总定理 ES220；响应消息语义：`H2State` 的 CONTINUATION 修正、独立的响应合法性、经过验证的交付、分帧不变性与可实现性，总定理 ES230；请求方向帧语义与双向执行：两方向独立的解码器、字段块与窗口，共享身份与生命周期，请求方法由已验证的请求首部计算并唯一（外部 `meth` 消除），提前响应，总定理 ES240；HTTP/2 到 HTTP/1.1 跨协议联合执行（完整缓冲）：身份链由执行推出且逐环单射，方法与消息体保持，后端提交与 IP 观察量一致，无跨后端连接的全局 FIFO，总定理 ES250；与 IP 的语义桥接（单向）：读方投影与相同边界、共同域上解码一致及分离、字节级执行精化到 ES 请求接收语义、足迹等于路由、在 `ipu_h2` 同一组见证上来源与请求一致，总定理 ES260；完整执行桥接：在只由帧日志与配置决定的 `BridgeScope` 内，字节级执行由 ES240 的完整 `ESBi.bstep` 模拟（流号单射重命名、生命周期、发送方自动机、窗口），交付日志即 ES250 的 `xmap`，IP 提交经具体流号对应到 `xmap`，三个边界实例，总定理 ES270；流式转发与前缀语义：五个执行事实分开，前缀翻译合同独立定义，首部决定的翻译满足、按数据计算 content-length 与并入尾部段的翻译不满足，写入只延长且来源确定，正常完成时与完整缓冲等价，请求未完成即写入的实例与写入超前于最终验证的边界，总定理 ES280；部分写入、中止与连接生命周期：前缀保持、前缀可实现性与中止安全分开，后端用独立读取器提交，保守策略（扣留、部分写入后关闭、新连接代）下后端提交 ⇒ 前端合法，扣留与关闭各自必要，总定理 ES290；流式请求与后端响应的联合生命周期：五个事件分开、必要次序与可交错次序，提前响应及其后的冻结、取消与关闭，三层观察等价各有条件，流式与完整缓冲的一般等价不成立及其界线，实例 `IVFin`，总定理 ES300；HTTP/1.1 响应 → HTTP/2 原始流的身份与路由：路由只读代理记录、由前向身份链推出，同流 ⇔ 同后端位置，每流至多一个最终响应，归属、可投递性与投递分开，终止的流不再投递，多后端连接隔离，提前响应不产生提交事实，总定理 ES310；跨协议响应转换、分帧与实际交付：独立定义的保持关系（状态码、保留字段、正文、trailers、方法上下文、信息与最终之分），复用 ES230 规范分帧与 ES240 收发步骤，验证交付 ⇒ 路由与来源正确，两条路径共用响应来源接口，总定理 ES320；字段块编解码同步与交付语义保持：编码器与解码器状态由关系 `Sy` 联系而不假设相等，在途帧的重放与编码器状态相关，多流共享解码器，编码器状态按（槽位，代）隔离、连接重开从初始状态开始，客户端实际重组并验证交付的消息恰是转发到该流的响应序列的转换并满足保持关系，一项动态表的有状态实例，总定理 ES330；流式执行接入 HTTP/2 帧执行：前端请求与 ES240 流一一对应，首部方法等于同一流上验证的方法，正文是已收 DATA 的前缀，流式响应复用编解码同步发送，正常响应带前端最终验证与后端提交，提前响应只带方法、语义与同步且来源请求没有后端提交，中止的流不再收到帧，真实帧上的提前响应实例，总定理 ES340；双向跨协议端到端：两条路径共用的七项性质谓词 `EndToEndSafe`，模型约束与推出性质分开审计，流式正常路径的完整正文相等，统一合同记录在一个实例上可满足、五个场景非空，IP、SD 与 ES 在同一组见证上衔接，总定理 ES350；最终审计与冻结：执行历史上每流至多一次验证的最终交付，统一入口 `ESFinal.es_final`，合同、守卫与范围审计，三类执行的保证差异，开放问题登记，ES v1.0 冻结清单 | [`execution-semantics-v8.md`](execution-semantics-v8.md) 到 [`execution-semantics-v35.md`](execution-semantics-v35.md)、[`es-final.md`](es-final.md) |

<!-- entry roadmap-coverage 1000 -->
| 执行语义 ES-R 的余项 | RFC 参考模型可达历史的精确刻画；正方向前提（不写空请求）与 O2 完备性前提 `AccAll` 的最弱形式 | O-a′ 余项（[`execution-semantics-v9.md`](execution-semantics-v9.md) 第 9 节） |

<!-- entry roadmap-coverage 1100 -->
| 执行语义 ES-VI-E3 到 ES-F（下一阶段） | ES-VI-B（流重置、GOAWAY、处理证据）、ES-VI-C（流量控制、共享资源与事件独立性）、ES-VI-D1（帧与消息重组）、ES-VI-D2（响应消息语义与重组正确性）、ES-VI-D3（请求方向帧语义与双向执行，外部 `meth` 已消除）、ES-VI-E1（HTTP/2 → HTTP/1.1 完整缓冲的联合执行、身份与语义保持）、ES-VI-E1-B（与 IP 的语义桥接，B3 与 B4 带分离）与 ES-VI-E1-C（`BridgeScope` 内到完整 `ESBi.bstep` 与 ES250 `xmap` 的模拟，B1、B2 在范围内闭合）与 ES-VI-E2-A（流式转发与前缀语义，正常完成路径）、ES-VI-E2-B（部分写入、中止与连接生命周期，保守策略下的中止安全，后端提交由独立读取器产生）、ES-VI-E2-C（流式请求与后端响应的联合生命周期，提前响应，三层条件观察等价，与完整缓冲的形式边界）已完成，流式执行阶段闭合；ES-VI-E3-A（HTTP/1.1 响应 → HTTP/2 原始流的身份与路由，正常响应与提前响应分开，归属、可投递性与投递分开）与 ES-VI-E3-B（响应转换、规范分帧、ES240 层实际发送与验证交付，验证交付 ⇒ 路由与来源正确）已完成；此后不再增加协议功能。ES-VI-F1（字段块编解码同步与交付语义保持，ES321–ES330）、ES-VI-F2（流式执行接入 HTTP/2 帧执行，ES331–ES340）与 ES-VI-F3（双向跨协议端到端，ES341–ES350）已完成，ES 的证明阶段结束；ES-F / INV-F（最终审计与冻结）已完成，ES v1.0 与 INV v1.0 冻结（[`es-final.md`](es-final.md)、[`inv-final.md`](inv-final.md)），此后的问题统一登记为开放问题。已登记的开放问题：后端响应内容由环境给出；完整双向模型没有一般的可实现性证明；反方向精化、RST/GOAWAY 生命周期、响应方向事件与多连接的桥接（[`execution-semantics-v27.md`](execution-semantics-v27.md) 第 6 节）；分块编码的流式输出、与 ES250 的逐步对应（[`execution-semantics-v28.md`](execution-semantics-v28.md) 第 6 节）；自动重试与恢复（[`execution-semantics-v29.md`](execution-semantics-v29.md) 第 6 节）；活性、同一代上的流水线、提交之后的提前响应（[`execution-semantics-v30.md`](execution-semantics-v30.md) 第 5 节）；流式模型的流号与 HTTP/2 帧层的连接（[`execution-semantics-v31.md`](execution-semantics-v31.md) 第 4 节）；最终交付（[`execution-semantics-v32.md`](execution-semantics-v32.md) 第 5 节）；自动重试、完整 HPACK、CONTINUATION 分片的字段块、活性与公平性（[`execution-semantics-v33.md`](execution-semantics-v33.md) 第 4 节）；流式路径上的信息响应、前端首部验证与 ES240 验证一致的前提 `HvC`（[`execution-semantics-v34.md`](execution-semantics-v34.md) 第 4 节）；一般活性、自动重试、完整 HPACK、更宽的适用域、流式正常路径上“请求变坏”分支的排除（[`execution-semantics-v35.md`](execution-semantics-v35.md) 第 7 节） | O10 |

<!-- entry roadmap-coverage 1200 -->
| 执行语义 HTTP/1.1 暂缓项（开放问题，见 [`execution-semantics-v18.md`](execution-semantics-v18.md) 第 11 节） | 分块编码与以关闭定界响应的写方；响应写到一半时断开；中止关闭与字节层联合模型的组合；联合模型中的重试；无限执行上的活性与公平性 | O10 |

<!-- entry roadmap-coverage 1300 -->
| 执行语义 ES-VII | 响应的活性（每个请求最终得到最终响应）与从实现推出后端生成合同；资源模型的反向模拟与有界缓冲；中止与重试进入连接池；并发与多路复用；实现调度精化 | O10 |

<!-- entry roadmap-coverage 1500 -->
| 执行语义（之后） | 加入后端响应；同一连接上的重试；连接池；不可信或延迟的观察信息 | O4、O10 |

<!-- entry limitations-obligations 800 -->
| O10 | 执行模型覆盖现实调度 | ES 扩展到异步 FIFO、中止关闭、顺序重试；第 5 节所列仍未覆盖 |

<!-- entry limitations-scope 700 -->
| ES | 连接池到 ES-VI-F3（ES v1.0 已冻结，最终的范围与开放问题登记见 [`es-final.md`](es-final.md) 第 7 节）：ES-VI-E1 的 HTTP/2 → HTTP/1.1 联合执行只有完整缓冲（请求在 HTTP/2 一侧交付后才提交）；ES-VI-E2-A 的流式模型只覆盖正常完成路径，正文是任意字节块（未与 HTTP/2 帧和流量控制相连），前缀合同只对首部决定的翻译证明（`t_base`、`t_merge` 不满足，分块编码的流式输出未建模），写入时不检查可完成性（`stream_outruns`），一条后端连接一次只承载一个未提交请求，与 ES250 只有完成后的条件对应；ES-VI-E2-B 的中止安全只在保守策略（扣留、部分写入后关闭、新连接代）下证明，“后端提交 ⇒ 前端合法”依赖六条合同（`Mono`、`PrefixC`、`FinC`、`IVSound`、`LimC`、读取器的 `Faith` 与 `Stab`），扣留与关闭各自必要（`no_withhold_commit`、`no_close_misattribution`），`IVFin`（合法请求不被增量验证误拒）只在 HTTP 实例上证明（`ivfin2`），实例只有 content-length 分帧的 `qwrite`，没有自动重试、恢复与连接池迁移，只有安全性没有活性；ES-VI-E2-C 的响应侧建在同一保守策略上，后端响应函数 `rf`、`ef` 是模型参数，响应只是值（没有字节序列化），一代上一次只有一个未回答的请求（投递之前不复用），提前响应只在提交之前，流式与完整缓冲的一般等价不成立（界线见 `fb_early_validated` 与 `es299_boundary`），提前响应不由请求层观察决定（`sep_early`），仍没有活性；ES-VI-E3-A 的 HTTP/1.1 响应 → HTTP/2 流的反向路由在 ES250 的完整缓冲联合模型上证明（一个后端连接上的响应按派发顺序交出，没有提前响应），提前响应只在流式模型中路由，那里的流号是前端开始请求时记下的标识、可投递性是“未中止”，未与 HTTP/2 帧层的流状态相连，转发记录只说明是否投递，丢弃之后对后端连接的处理未建模；ES-VI-E3-B 的响应转换、分帧与实际发送原先只在完整缓冲路径上，流式路径已由 ES-VI-F2 接到 HTTP/2 帧（`ESXStream.es340`）：前端首部验证与 ES240 验证的方法一致是显式前提 `HvC`（HTTP 实例中已证），正文对应在正常响应路径上由 ES-VI-F3 加强为完整相等（`ESE2EBody.es345_body`），但保留“流的请求变坏”分支（模型不约束客户端在 END_STREAM 之后不再发送），提前响应路径只到“已收 DATA 的前缀”，流式路径上没有信息响应，每个前端请求只对应一个流，只证明“验证交付 ⇒ 路由与来源正确”，不证明转发的响应最终被交付（需要窗口、调度与活性），交付的整个消息等于转换结果已由 ES-VI-F1 在执行层证明（`ESXSync.es330`），前提是接收端的信息响应判定为 `info_st`，重放只接受规范分帧（CONTINUATION 分片的字段块不在范围内），编解码契约是抽象的，有状态实例只是一项动态表（完整 HPACK 未建模），没有翻译或不可投递的响应只丢弃，代理对客户端的替代回答（例如 502）未建模；ES-VI-F3 的端到端总定理 `ESE2E.es350` 只是有限执行上的安全性，两条路径共用谓词 `EndToEndSafe`，但 `orig`、`reqi`、`ans`、`commit` 按路径定义，不能统一的性质（完整缓冲的信息响应与完整正文、流式的提前响应与正文前缀）保留为分路径推论，守卫 `zguard` 与发送条件是模型约束而不是从执行推出的性质，与 IP 的衔接只在 ES270 的 `BridgeScope` 与一条前端连接内（`ESE2EBridge.es348`），响应方向仍是 ES330 的模型，所有结论是模型结论而不是实现结论；无重试时才有“至多派发一次”，与 IP 链定理之间的四项桥接义务 B1–B4 由 ES-VI-E1-B 部分消除：B1 只证明单向精化；ES-VI-E1-C 在 `BridgeScope`（每帧被接受、字段块连续、没有 RST_STREAM、未填充 DATA 总量不超过 ES 初始窗口、具体并发上限不超过 ES 槽位上限）内给出到完整 `ESBi.bstep` 与 ES250 `xmap` 的模拟，范围外有边界实例（`bound_rst`：宽松配置下 END_STREAM 与 RST 之后的 DATA 仍被具体连接接受），模拟只覆盖请求方向的 `MOpen`、`MSubmit`、`MStart`、`BQSend`、`BQRecv`（WINDOW_UPDATE、`BQUpd`、`BQArr`、`MEnd`、响应、RST/GOAWAY 生命周期未桥接），窗口按未填充长度计算，不声称具体提交与 ES 交付的先后，提交时 ES 消息尚不完整的提交没有 ES 对应，反方向（每个 ES 抽象执行都有字节级实现）未证明，流号由 `MStart` 重新分配（`sid_sep` 给出形式化分离），只覆盖一条前端连接；B2 只在作用域 `Scope`（每帧都被接受、整串能粘合）内成立；B3 只在两边都接受、来源为 `TfOrigin` 与 `RVerbatim` 的共同定义域上成立（`dec_sep` 给出分离）；B4 只在读方层：视图读方是完整读方的投影，但会丢失字节差异（`view_loses`），nginx 的 ws 类写方不在 ES180 的 `qw_ok` 类中；ES260 把 IP 的 `ipu_h2` 与 ES 请求接收语义放在同一组见证上，ES270 在 SD140 参数与 `BridgeScope` 下再合取完整 ES240 模拟与 ES250 结论；登记的开放问题：后端响应内容由环境给出（只约束方法与归属，不约束内容与请求的语义对应），完整双向模型没有一般的可实现性证明（只有实例）；多路复用的帧层（ES-VI-D1）的响应方向与 ES-VI-D3 的请求方向只有 HEADERS、CONTINUATION、DATA 与 WINDOW_UPDATE，HPACK 只是两个方向各自的抽象解码器合同（动态表不在模型中）；响应校验的请求方法已由 ES-VI-D3 从同一执行中已验证的请求首部计算（不再是外部参数），但请求方向没有 SETTINGS（初始窗口是固定参数），解码失败与越过窗口只置连接错误标志，重置后的迟到帧以核心流的 `SRst` 近似判定，请求的可实现性只在单流语义上一般成立；合法响应的可实现性只在单流语义上一般成立、在完整模型上只有实例，分帧不变性是单流陈述（多流时以相同的解码器起始状态为前提），没有 PUSH_PROMISE、优先级与帧大小限制，没有服务端推送，没有后端生成关系（响应来自环境，只证明响应归属，不证明响应内容与请求的语义对应），与 HTTP/1.1 联合模型之间没有映射；ES-VI-B 的终止语义中 GOAWAY 只来自服务端、没有错误码；ES-VI-C 的流量控制只有服务端发送 DATA（没有请求体、服务端 WINDOW_UPDATE），开流时两端原子地建立流窗口，越界更新不可执行而不是连接错误，一般的交换定理只覆盖 DATA 与 DATA，观察等价按流投影而不含跨流全局顺序；处理证据的可靠性依赖协议遵守合同 `Honest`（对端不可信时确定未处理不可靠），没有自动重试；响应字节层只有 RFC 写方 `rser`（Content-Length 分帧或无内容）与参考读方 `spec_resp` 的实例，分块编码与以关闭定界的响应只在通用层（RFC 读方满足 EOF 合同 `RdEof`，写方实例不写它们）；101 与 CONNECT 的 2xx 由写方合同排除，读方遇到时停止读取，隧道之后的字节没有建模；请求与响应上下文一致（`Hcx`，方法相同）在通用层是跨分支前提，可由 IP 的意图等价推出，在完整 HTTP 实例中已证，IP 分支还没有 HTTP 请求上下文保持的实例；派发之前的状态（未提交、排队）只在 ES-V-I 的联合状态 `ESJoint.jstat` 中；提前 EOF 只有“后端在写出最终响应前关闭”一种形式，只证明了任何不重开的有限延长中不完成与存在一条一直等待的无限执行，没有“每条无限执行中都等待”；HTTP/1.1 部分暂时闭合，暂缓的分块编码与以关闭定界的写方、响应写到一半时断开、中止关闭与字节层联合模型的组合、联合模型中的重试、无限执行活性登记为开放问题；后端按读到的提交生成响应是模型中的合同（生成步骤的守卫），没有从实现推出，也不约束后端为每个请求写恰好一个最终响应，没有“每个请求最终得到响应”的活性（终止与完成分开，只有有限前缀上的安全性质）；与 ImplRR 的对应只到唯一归属与至多一次（ImplRR 是流水线深度 1、整段交换交付）；两条路径到连接池的一致只覆盖请求序列、计数与后端提交的请求及其派发来源（不含连接下标与退休连接状态），调度器抽象（无连接亲和、优先级）；连接池中无中止、重试、HTTP/2、响应失败恢复与应用层权限；按槽位保存状态的资源模型只证明了到逻辑连接池的前向模拟，是有限连接资源的精化而不是有界内存实现的精化（请求列表、提交日志、活动连接的历史与在途队列仍增长），清除不要求后端已处理完已交付数据，清除之后的后端不再推进，清除后队列中的请求不再得到响应，跨连接（跨槽位）没有顺序保证；一条连接只承载一次尝试，同一连接上的重试没有建模；重试的具体实例用 `nat` 载体；`BoundaryOK` 与 SD 语义层的对应只是解释；观察信息（交付反馈、关闭、提交确认）按可信建模；O2 的精确判定与两种最大性的一致需要读方接受每个完整请求（`AccAll`）；反向可达性 O-a′ 按层级已证：合同层可达的是 `ExactRep`（严格小于 `H1Rep`），RFC 参考模型可达集合的精确刻画与正方向“不写空请求”前提的最弱形式仍开放；`AccAll` 不能无条件删除，是否最弱待研究 | [`execution-semantics-v35.md`](execution-semantics-v35.md) 第 5、7、8 节、[`execution-semantics-v34.md`](execution-semantics-v34.md) 第 4、5 节、[`execution-semantics-v33.md`](execution-semantics-v33.md) 第 4、5 节、[`execution-semantics-v32.md`](execution-semantics-v32.md) 第 5、7 节、[`execution-semantics-v31.md`](execution-semantics-v31.md) 第 4、6 节、[`execution-semantics-v30.md`](execution-semantics-v30.md) 第 5、7 节、[`execution-semantics-v29.md`](execution-semantics-v29.md) 第 6、8 节、[`execution-semantics-v28.md`](execution-semantics-v28.md) 第 6、8 节、[`execution-semantics-v27.md`](execution-semantics-v27.md) 第 6、8 节、[`execution-semantics-v26.md`](execution-semantics-v26.md) 第 6、8 节、[`execution-semantics-v25.md`](execution-semantics-v25.md) 第 6、8、9 节、[`execution-semantics-v24.md`](execution-semantics-v24.md) 第 7、8 节、[`execution-semantics-v23.md`](execution-semantics-v23.md) 第 8、9 节、[`execution-semantics-v22.md`](execution-semantics-v22.md) 第 8、9 节、[`execution-semantics-v21.md`](execution-semantics-v21.md) 第 6、7 节、[`execution-semantics-v20.md`](execution-semantics-v20.md) 第 7、8 节、[`execution-semantics-v19.md`](execution-semantics-v19.md) 第 7、8 节、[`execution-semantics-v18.md`](execution-semantics-v18.md) 第 10–12 节、[`execution-semantics-v17.md`](execution-semantics-v17.md) 第 12 节、[`execution-semantics-v16.md`](execution-semantics-v16.md) 第 6、7 节、[`execution-semantics-v15.md`](execution-semantics-v15.md) 第 8 节、[`execution-semantics-v14.md`](execution-semantics-v14.md) 第 8 节、[`execution-semantics-v13.md`](execution-semantics-v13.md) 第 8 节、[`execution-semantics-v12.md`](execution-semantics-v12.md) 第 7 节、[`execution-semantics-v11.md`](execution-semantics-v11.md) 第 9 节、[`execution-semantics-v10.md`](execution-semantics-v10.md) 第 7 节、[`execution-semantics-v9.md`](execution-semantics-v9.md) 第 9、10 节、[`execution-semantics-v8.md`](execution-semantics-v8.md) 第 9 节、[`execution-semantics-v6.md`](execution-semantics-v6.md) 第 11 节，以及 v1–v7 各自的限制一节 |

<!-- entry architecture-graph 1000 -->
    G["执行语义 ES<br/>异步、中止关闭、重试"] -->|已证：es_* 迁移定理| F

<!-- entry architecture-relations 1900 -->
| 执行语义 → 组合 | 已证 | `ESSim.es_sim`、`ESChainAsync.es_h2_async`、`ESAbortChain.es_h2_xboundary`、`ESCloseChain.es_h2_yfull`、`ESRetryConc.es_z_safe` | 异步 FIFO、部分写入与关闭、重试在各自模型内迁移 SD 的链级结论 |

<!-- entry architecture-relations 2000 -->
| 观察历史 → 重试决定 | 已证 | `ESObs.ks_maximal`、`ESObsDec.es_exec_o01`、`ESObsDec.es_exec_o2`、`ESObsDec.es_exec_o3`、`ESObsDec.es_amo_ks` | 每个观察层级上，最大的可靠重试策略有可执行的精确判定；O2 需要读方接受完整请求（`ESObsDec.AccAll`），这个前提不能无条件删除（`ESObsDecWitness.kd2_needs_acc`），它是否为最弱必要条件仍待研究 |

<!-- entry architecture-relations 2100 -->
| DA 历史 → 执行（反向可达） | 已证（按层级） | `ESReach.contract_layer`、`ESReach.h1rep_layer`、`ESReach.es_da_safety`、`ESReachWitness.exact_strict` | 满足读方合同的实例（并集）恰好产生 `ExactRep` 历史，严格小于 `H1Rep`；单个固定合同实例只到达其子集；`H1Rep` 由一个固定的无合同读方的良构执行产生；RFC 参考模型可达集合的精确刻画仍开放 |

<!-- entry architecture-relations 2200 -->
| 单连接 → 连接池 | 已证（有限连接池，无中止、重试、多路复用） | `ESPool.es_pool_safe`、`ESRes.compose_provenance_sound`、`ESRes.compose_amo_unique`、`ESPoolWitness.w_assign` | 逐连接按位置的请求语义前缀（`LocalBoundary`）加连接隔离与可靠的提交记录推出全局来源；分配完整性加不重复的提交记录推出至多一次；只有逐连接安全不够，逐连接 SD 边界安全也推不出来源 |

<!-- entry architecture-relations 2300 -->
| 逻辑连接池 → 有限资源池 | 已证（前向模拟，槽位复用，无持久连接复用与跨客户端共享） | `ESRes.res_sim_step`、`ESRes.res_refines`、`ESRes.res_safe`、`ESResWitness.w_stale` | 只保存 `N` 个槽位、按代次复用的资源模型被逻辑连接池模拟（清除是内部步骤），ghost 历史不参与调度；全局来源、至多一次与逐连接 SD 安全迁移到运行态性质；复用而不清除旧状态会破坏来源 |

<!-- entry architecture-relations 2400 -->
| 连接池 → 客户端共享的持久连接 | 已证（请求方向，无响应、重试、多路复用；与资源池的组合见下一行） | `ESShare.share_fwdsim`、`ESShare.share_prov`、`ESShare.share_amo`、`ESShare.share_client_order` | 客户端共享模型被连接池多步模拟；每个提交有唯一来源与唯一客户端；同一客户端同一连接上按客户端顺序完成，跨连接不保证 |

<!-- entry architecture-relations 2500 -->
| 客户端共享 + 有限资源池 → 统一模型 | 已证（请求方向，无响应、重试、多路复用、迁移） | `ESUnify.unify_share`、`ESUnify.unify_res`、`ESUnify.unify_obs_full`、`ESUnify.unify_safe`、`ESUnify.unify_client_order` | 统一模型分别被共享模型与资源模型模拟；经两者到连接池的复合模拟在共同观察上相容；来源、至多一次、身份由两边联合迁移，没有对统一模型重新归纳 |

<!-- entry architecture-relations 2600 -->
| 统一模型 → 请求响应对应 | 已证（逐槽位逐代次的等待队列，中间与最终响应；无 HTTP/2、重试、失败恢复） | `ESResp.resp_owner`、`ESResp.resp_commit`、`ESResp.resp_order`、`ESResp.resp_proj`、`ImplRRCorr.rr_corr_partial` | 交付目标与对应关系来自不同记录，两者一致是不变量的结论；请求方向结论经隐藏响应步骤的观察模拟保持；ImplRR 是流水线深度 1 的特例 |

<!-- entry architecture-relations 2700 -->
| 请求响应对应 → 端到端生成来源 | 已证（后端按提交生成响应，生成身份不由交付身份定义；无应用语义、重试、HTTP/2） | `ESGen.gen_e2e`、`ESGen.gen_queue`、`ESGen.gen_owned`、`ESGenWitness.gen_full_run` | 后端合同是模型前提；生成来源与前端队列对应一致是不变量的结论；隐藏生成步骤后观察模拟到响应模型 |

<!-- entry architecture-relations 2800 -->
| 端到端生成来源 → 响应字节流 | 已证（RFC 写方与参考读方，增量刷出与读取；写方合同排除协议切换与隧道，实例不写分块与以关闭定界的响应） | `ESBytes.bytes_e2e`、`ESBytes.bread_exact`、`ESBytes.bytes_owned`、`ESBytesRFC.rfc_online`、`ESBytesWitness.bytes_full_run` | 读方分帧合同对 RFC 读方已证；读取结果与生成身份一致是字节不变量的结论；前端用自己派发记录里的请求方法解析；字节层观察模拟到生成模型 |

<!-- entry architecture-relations 2900 -->
| 响应字节流 → 终止与未完成的交换 | 已证（请求级生命周期，派发之后；提前 EOF 只有整响应粒度；无重试、多路复用、复杂恢复；没有活性） | `ESLife.blife_adv`、`ESLife.bterm_not_completed`、`ESTerm.reader_stop_next`、`ESTerm.cls_last`、`ESLife.done_e2e`、`ESTermRFC.ht_done_e2e` | 生命周期是 `INVOblig.lclass` 的实例；EOF 合同 `RdEof` 独立于分帧合同；上下文一致 `Hcx` 是跨分支义务，可由 IP 意图等价推出（`ESTermRFC.hcx_of_ieq`），完整 HTTP 实例中已证 |

<!-- entry architecture-relations 3000 -->
| 终止与未完成 → 双向联合闭合（HTTP/1.1） | 已证（同一条字节层执行；任意有限前缀上的安全性质；提前 EOF 只到有限延长与一条无限执行的存在；没有活性与公平性） | `ESJoint.joint_trace`、`ESJoint.JId`、`ESJoint.jstat_spec`、`ESJoint.wipe_bidir`、`ESJoint.reopen_bidir`、`ESJointMain.es180_joint`、`ESJointMain.ht_joint_main` | 复用 `ESBytes.bytes_proj`、`ESGen.gen_proj`、`ESResp.resp_proj` 与 `ESLife` 的生命周期，没有新的平行模型；联合不变量是 INV-VII 的 `INVJLife.JInv`；外部合同汇总见 `docs/execution-semantics-v18.md` 第 10 节 |

<!-- entry architecture-relations 3100 -->
| 联合闭合 → 多路复用（HTTP/2，抽象流模型） | 已证（连接代次 + Stream ID 的身份、流生命周期、共享轨迹与单流投影、带显式前提的交换性；没有帧、流量控制、GOAWAY；没有后端生成关系） | `ESMux.local_commute`、`INVMux.run_local`、`INVMux.final_iff`、`ESMuxMain.es190_mux`、`ESMuxRFC.rfc_sim` | 提交状态复用 `INVJoint.jst`/`jadv`；与 RFC 9113 只到状态对应（`H2State`）；见 `docs/execution-semantics-v19.md` |

<!-- entry architecture-relations 3200 -->
| 多路复用 → 终止与处理证据（RST_STREAM、GOAWAY） | 已证（本地与远端重置、GOAWAY 与 Last-Stream-ID、连接正常/排空/关闭、在途帧不交付；执行状态与处理证据分开，证据可靠性依赖显式合同 `Honest`；没有自动重试、没有帧语义） | `ESMuxTerm.late_no_delivery`、`INVMuxTerm.rst_owned`、`INVMuxTerm.goaway_owned`、`INVMuxTerm.evid_unproc_sound`、`INVMuxTerm.evid_possible_open`、`ESMuxTermMain.es200` |

<!-- entry architecture-relations 3300 -->
| 终止 → 流量控制与共享资源（WINDOW_UPDATE、SETTINGS） | 已证（发送方与接收方的双层窗口、在途记账守恒、负窗口、重置后在途 DATA 消耗窗口；三种交换性分开，资源充足是不同流 DATA 交换的充要条件；投影到 ES200；帧层见下一行；没有客户端 DATA） | `INVFlow.finv_run`、`ESFlowMain.conn_accounting`、`ESFlowMain.send_send_enab_iff`、`ESFlowMain.es210`、`ESFlowMain.es210_es200` |

<!-- entry architecture-relations 3400 -->
| 流量控制 → 帧与消息重组（HEADERS、CONTINUATION、DATA、HPACK 接口） | 已证（三种长度、发送端与接收端分开的帧级生命周期、连接级字段块独占与连续性、片段与消息体顺序、只交付完整消息；投影到 ES210 与 ES200；HPACK 只有抽象解码器合同，没有请求方向的帧；消息语义对应见下一行） | `INVFrame.xinv_run`、`ESFrameMain.block_order`、`ESFrameMain.deliver_complete`、`ESFrameMain.es220`、`ESFrameMain.es220_es200` |

<!-- entry architecture-relations 3500 -->
| 帧与消息重组 → 响应消息语义 | 已证（`H2State` 的 CONTINUATION 中间状态已修正；独立的响应合法性判据与已有响应层判定等价；经过验证的交付可靠；分帧不变性；合法响应的可实现性在单流语义上成立；请求方法见下一行） | `ESMsg.resp_check_iff`、`ESMsgMain.vdel_iff`、`ESMsgFrame.framing_invariance`、`ESMsgFrame.realize`、`ESMsgMain.es230` |

<!-- entry architecture-relations 3600 -->
| 响应消息语义 → 请求方向与双向执行 | 已证（请求方向的帧、重组、流量控制与 `H2Msg.accept`；两方向解码器、字段块状态与窗口独立，共享流身份与生命周期；请求方法由同一执行中已验证的请求首部计算，唯一，不再是外部参数；响应只要求首部已验证；只有安全性，请求方向没有 SETTINGS） | `ESBi.qdel_iff`、`ESReq.req_framing_invariance`、`ESReq.realize_req`、`ESBiMain.rm_unique`、`ESBiMain.bresp_sound`、`INVBi.binv_reach`、`ESBiMain.es240`、`ESBiMain.es240_es230` | 响应方向复用 `ESFrame.xstep`；见 `docs/execution-semantics-v24.md`、`docs/inv-v13.md` |

<!-- entry architecture-relations 3700 -->
| 双向执行 → HTTP/2 到 HTTP/1.1 跨协议联合执行 | 已证（完整缓冲：HTTP/2 一侧交付请求的同一步提交其降级；身份链 HTTP/2 提交 → 流键 → HTTP/1.1 提交 → 派发位置 → 后端连接位置由执行推出且逐环单射；方法、消息体保持，后端提交与 IP 观察量一致；两侧全局顺序不要求一致，无跨后端连接的全局 FIFO；与 IP 链定理之间有四项桥接义务；没有流式转发与响应方向映射） | `ESXMain.x_chain`、`ESXMain.x_inj`、`ESXMain.x_preserve`、`ESXMain.x_order`、`ESXMain.x_inv`、`ESXMain.es250`、`ESXHttp.hx_es250`、`ESXHttp.hx_ip`、`ESXWitness.xw_run` | 两侧复用 `ESBi.bstep` 与 `ESBytes.BStep`；见 `docs/execution-semantics-v25.md`、`docs/inv-v14.md` |

<!-- entry architecture-relations 3800 -->
| 跨协议联合执行 → 与 IP 的语义桥接 | 已证（单向，范围为每帧被接受、字段块连续）：完整请求读方与视图读方边界相同，视图会丢失字段；nginx 解码与 `accept`+降级在共同域上一致，两个方向都有分离；字节级执行精化到 ES 请求接收语义，HPACK 与流输入对应；IP 足迹等于 ES 路由；在 `ipu_h2` 的同一组见证上来源与请求判断一致；没有到完整 `ESBi.bstep` 的模拟，流号是重命名 | `ESBridge.same_boundary`、`ESBridge.dec_agree`、`ESBridge.dec_sep`、`ESBridgeRun.b1_run`、`ESBridgeRun.sid_sep`、`ESBridgeIP.b2_foot`、`ESBridgeIP.es260`、`ESBridgeIP.es260_nonempty` | IP v1.0 不变；见 `docs/execution-semantics-v26.md`、`docs/inv-v15.md` |

<!-- entry architecture-relations 3900 -->
| 与 IP 的语义桥接 → 完整执行桥接 | 已证（单向，范围 `BridgeScope` 只由帧日志与配置决定：每帧被接受、字段块连续、无 RST_STREAM、DATA 总量不超过 ES 窗口、并发上限不超过 ES 槽位）：字节级执行由 ES240 的完整 `ESBi.bstep` 模拟，流号单射重命名，生命周期、发送方自动机与窗口可行性由具体状态机推出；交付日志即 ES250 的 `xmap`；IP 提交经具体流号对应到 `xmap`；三个边界实例说明范围条件不可去；没有反向精化、RST/GOAWAY 与响应方向 | `ESBridgeJoint.bscope_iff`、`ESBridgeSim.kind_post`、`ESBridgeJoint.es266`、`ESBridgeJoint.es267`、`ESBridgeJoint.es268`、`ESBridgeJoint.es270`、`ESBridgeJoint.bound_rst` | IP v1.0 不变；见 `docs/execution-semantics-v27.md`、`docs/inv-v16.md` |

<!-- entry architecture-relations 4000 -->
| 完整缓冲 → 流式转发与前缀语义 | 已证（正常完成路径）：五个执行事实分开；前缀翻译合同是独立前提，首部决定的翻译满足，content-length 原样复制的 `serialize` 是实例，`t_base`（ES250 所用）与 `t_merge` 不满足；写入 ≼ 翻译 ≼ 已接收前缀的翻译，连接字节只延长、来源确定；正常完成时与完整缓冲观察等价；写入可超前于最终验证（边界）；没有中止、提前响应，与 ES250 只有条件对应 | `ESStream.es280`、`ESStream.hdet_contract`、`ESStream.cstream_src`、`ESStream.obs_equiv`、`ESStreamH2.verbatim_contract`、`ESStreamH2.base_not_prefixc`、`ESStreamH2.es279`、`ESStreamH2.stream_outruns` | 见 `docs/execution-semantics-v28.md`、`docs/inv-v17.md` |

<!-- entry architecture-relations 4100 -->
| 流式转发 → 部分写入、中止与连接生命周期 | 已证（保守策略，条件性）：前缀保持、前缀可实现性（增量验证维持）与中止安全分开；后端用独立读取器提交，状态中没有“后端提交 ⇒ 前端合法”，它是六条合同下的定理；中止的请求输出冻结、是所在连接代的最后一个，字节是合法翻译的真前缀或完整翻译；关闭的代不再改变，新请求只进入当前代；扣留与关闭各自必要；正常路径投影回 ES280 | `ESStreamLife.es290`、`ESStreamLife.backend_commit_sound`、`ESStreamLife.abort_shape`、`ESStreamLife.closed_frozen`、`ESStreamLife.inv180`、`ESStreamLifeH2.es290_h2`、`ESStreamLifeH2.no_withhold_commit`、`ESStreamLifeH2.no_close_misattribution` | 见 `docs/execution-semantics-v29.md`、`docs/inv-v18.md`；没有重试、恢复、提前响应与活性 |

<!-- entry architecture-relations 4200 -->
| 流式请求 → 后端响应的联合生命周期 | 已证（保守策略，条件性）：五个事件分开，必要次序是定理，其余可交错；提前响应在提交之前、回答后那一代冻结且不复用；每个投递的响应属于唯一的请求；三层观察等价各有条件；流式与完整缓冲的一般等价不成立，界线是提前响应时请求是否已通过最终验证；请求侧仍满足 ES290；实例 `IVFin` 已证 | `ESStreamResp.es300`、`ESStreamResp.deliv_owner`、`ESStreamResp.early_frozen`、`ESStreamResp.es298`、`ESStreamResp.fb_early_validated`、`ESStreamResp.inv190`、`ESStreamRespH2.es300_h2`、`ESStreamRespH2.es299_boundary`、`ESStreamLifeH2.ivfin2` | 见 `docs/execution-semantics-v30.md`、`docs/inv-v19.md`；没有活性、流水线与响应的 HTTP/2 映射 |

<!-- entry architecture-relations 4300 -->
| HTTP/1.1 响应 → HTTP/2 原始流的身份与路由 | 已证（完整缓冲联合模型上的正常响应；流式模型上的提前响应）：路由只读代理记录，由前向身份链推出；同流 ⇔ 同客户端 ⇔ 同后端位置；每流至多一个最终响应，信息响应先行；归属、可投递性、投递分开，终止的流不再投递；多后端连接互相隔离、同连接有序；提前响应不产生提交事实 | `ESXRoute.es310`、`ESXRoute.route_chain`、`ESXRoute.route_iff`、`ESXRoute.route_final_unique`、`ESXRoute.term_no_delivery`、`ESXRoute.fwd_isolation`、`ESStreamRoute.early_route`、`ESXRouteWitness.xr_run`、`ESStreamRouteH2.es309_stream` | 见 `docs/execution-semantics-v31.md`、`docs/inv-v20.md`；响应转换与实际发送见下一行；流式模型的流号未与帧层相连 |

<!-- entry architecture-relations 4400 -->
| 跨协议响应转换、分帧与实际交付 | 已证（完整缓冲联合模型）：转换按原始请求的方法，保持关系独立定义；规范分帧复用 ES230；用 ES240 的发送步骤发到目标流；验证交付 ⇒ 路由、来源、方法、正文正确；两条路径共用响应来源接口 | `ESXResp.es320`、`ESXResp.deliv_source`、`ESRespConv.cv_preserved`、`ESRespConv.cv_realize`、`ESRespSrc.fb_source`、`ESRespSrc.st_source`、`ESXRespWitness.yr_deliv` | 见 `docs/execution-semantics-v32.md`、`docs/inv-v21.md`；交付的整个消息等于转换结果见下一行（ES-VI-F1）；流式路径接到帧见再下一行（ES-VI-F2）；不证最终交付 |

<!-- entry architecture-relations 4450 -->
| 字段块编解码同步与交付语义保持 | 已证（完整缓冲联合模型）：编码器（按槽位与代）与解码器（按连接）状态由关系 `Sy` 联系，在途帧的重放结束于与编码器相关的状态；发送、接收、多流交错、重置与重开保持同步；验证交付的消息是转发响应序列的 `cv_seq`，满足 `RespPreserved` | `ESXSync.es330_main`、`ESXSync.es330`、`ESXSync.ysync_reach`、`ESXSync.CSync`、`ESXSync.fold_items`、`ESXSyncWitness.hw_frames`、`ESXSyncWitness.hyr_sync` | 见 `docs/execution-semantics-v33.md`、`docs/inv-v22.md`；接收端信息响应判定为 `info_st`；只接受规范分帧；完整 HPACK 未建模 |

<!-- entry architecture-relations 4460 -->
| 流式执行 → HTTP/2 帧执行 | 已证（联合模型）：ES306 的流式前端与 ES240 的双向执行在同一条执行上，前端步骤受守卫 `zguard` 约束；前端请求 ↔ 流键 ↔ 提交一一对应，首部方法等于同一流上验证的方法，正文是已收 DATA 的前缀；流式响应按 ES330 的编解码同步发送；正常响应与提前响应的保证分开，提前响应不产生后端提交 | `ESXStream.es340`、`ESXStream.es335`、`ESXStream.es336`、`ESXStream.es338_abort`、`ESXStream.zinv_reach`、`ESXStreamWitness.zw_early`、`ESXStreamWitness.zw_multi` | 见 `docs/execution-semantics-v34.md`、`docs/inv-v23.md`；`HvC` 是显式前提；流式路径没有信息响应；只有安全性 |

<!-- entry architecture-relations 4470 -->

| 双向跨协议端到端 | 已证（有限执行上的安全性）：完整缓冲与流式两条路径共用谓词 `EndToEndSafe`（原始请求唯一、请求完整、响应完整、归属、至多一次、生命周期隔离、提前响应可靠）；一个合同记录下两条路径的每个可达状态都满足它；合同在一个实例上同时成立；流式正常路径正文完整相等（带“请求变坏”分支）；IP、SD 与 ES 在 ES270 的同一组见证上衔接 | `ESE2E.es350`、`ESE2E.es346`、`ESE2EBody.es345_body`、`ESE2EBridge.es348`、`ESE2EWitness.es349` | 见 `docs/execution-semantics-v35.md`、`docs/inv-v24.md`；守卫与发送条件是模型约束；IP 衔接只在 `BridgeScope` 内；只有安全性 |

<!-- entry architecture-relations 4480 -->

| ES v1.0 冻结 | 已证并冻结：统一入口 `ESFinal.es_final`（ES350 加执行历史上的至多一次交付）与 `ESFinal.inv_final`；核心定义与主要陈述由 `scripts/es-freeze.py` 冻结 | `ESFinal.es_final`、`ESFinal.inv_final`、`ESE2EOnce.es_f01_buffered`、`ESE2EOnce.es_f01_streaming` | 见 `docs/es-final.md`、`docs/inv-final.md`；四个层次中只有模型内部与协议参考实例已建立 |

<!-- entry architecture-relations 4500 -->
| 执行模型 → 统一不变量框架 INV | 已证（`PStep`、`QStep`、`RStep`、`ZStep`、共享模型、统一模型、响应模型已接入） | `INVPool.pinv_ind`、`INVPool.res_fwdsim`、`INVPool.res_ids_inv`、`ESShare.share_inv`、`INVRetry.safe_logical_amo_inv`、`INVEvent.trace_transfer` | 已有的初态与一步引理成为框架的局部义务；资源池性质经模拟迁移；INV-II 的模拟复合、多投影联合迁移与观察相容用于统一模型（`docs/inv-v2.md`）；INV-III 的事件对应与观察迹迁移用于响应模型（`docs/inv-v3.md`）；INV-IV 的多段对应复合用于生成来源（`docs/inv-v4.md`）；INV-V 的区间来源与模拟复合用于响应字节流（`docs/inv-v5.md`）；INV-VI 的义务状态用于 `ESClose`、`ESAbort` 与字节层生命周期（`docs/inv-v6.md`）；INV-VII 的两阶段义务与联合不变量 `JInv` 用于字节层联合执行，是 ES180 的第一项（`docs/inv-v7.md`）；INV-VIII 的多流联合不变量 `MInv` 用于多路复用模型，是 ES190 的第一项（`docs/inv-v8.md`）；其余 ES 模型的接入成本见 `docs/inv-v1.md` 第 7 节 |

<!-- entry architecture-relations 4600 -->
| 执行语义 → 现实调度 | 待证（外部义务 O10） | `docs/execution-semantics-v6.md` 第 11 节、`docs/execution-semantics-v8.md` 第 9 节 | 无连接池、同一连接上的重试、响应驱动的调度；观察信息按可信建模 |

<!-- entry guide-concepts 1500 -->
| 异步执行 | `ESTrace.ARunH` | 前一跳提交与后一跳写出之间有 FIFO 队列的执行 |

<!-- entry guide-concepts 1600 -->
| 重试授权 | `ESRetry.RetryPolicy`、`ESRetry.SafeRetry` | 显式的重试策略；`SafeRetry` 只在先前每次尝试都已死亡时重试 |

<!-- entry guide-concepts 1700 -->
| 观察策略 | `ESObs.OPol`、`ESObs.KS`、`ESObsDec.Executable` | 只读前端观察历史的重试策略；`KS` 是给定观察层级下最大的可靠策略；可执行指有 `bool` 程序反映它 |

<!-- entry guide-concepts 1800 -->
| 连接池 | `ESPool.PStep`、`ESPool.GlobalProvenance`、`ESPool.GlobalAMO` | 多条连接交错、一条连接按 FIFO 承载多个请求；全局来源指每个后端提交都对应唯一的全局请求 |

<!-- entry guide-concepts 1900 -->
| 客户端共享 | `ESShare.XStep`、`ESShare.Origin`、`ESShare.cidx` | 多个客户端的请求按各自顺序派发到共享的持久连接；提交经派发位置、提交下标追溯到（客户端，客户端内序号） |

<!-- entry guide-concepts 2400 -->
| 统一模型 | `ESUnify.UStep`、`ESUnify.RS`、`ESUnify.aR` | 客户端共享与有限槽位同时存在；分别被共享模型与资源模型模拟，性质由两边迁移 |

<!-- entry guide-concepts 2500 -->
| 资源池与代次 | `ESRes.QStep`、`ESRes.Sim`、`ESRes.RProv` | 只保存 `N` 个槽位，槽位按代次复用；逻辑连接池作为 ghost 历史，只在证明中出现；运行态性质用（槽位，代次，序号）和连接记下的归属请求陈述 |

<!-- entry guide-concepts 2600 -->
| 可达历史层级 | `ESReach.ObserveExec`、`ESReach.ExactRep`、`ESReach.HContract` | 执行产生的 DA 历史；`ExactRep` 是第 j 条消息恰为第 j 次写入的历史，恰好是满足合同的执行能产生的历史 |

<!-- entry guide-paths 900 -->
4. ES 三十五个阶段：[`execution-semantics-v1.md`](execution-semantics-v1.md) 到 [`execution-semantics-v35.md`](execution-semantics-v35.md)。每篇第 0 节是结论摘要；v7、v8 是可观察性与最大可靠重试策略；v9 是 DA 历史的反向可达性；v10 是连接池；v11 是有限资源池的精化；v12 是客户端共享的持久连接；v13 是共享客户端与有限资源池的统一；v14 是请求与响应的对应；v15 是响应的后端生成来源与端到端对应；v16 是响应字节流与 Exchange 精化；v17 是终止与未完成的交换（请求生命周期、EOF 合同、读方停止），第 11 节修正 v16；v18 是双向执行的联合闭合（ES180），第 10 节汇总外部合同并收紧“永久等待”的说法，第 11 节是开放问题登记；v19 是 HTTP/2 多路复用的抽象流模型（ES-VI-A），第 2 节是交换性的前提，第 6 节是给安全专家的线索。v20 是流重置、GOAWAY 与处理证据（执行状态与证据分开，证据可靠性依赖显式合同）；v21 是流量控制、共享资源与三种交换性；v22 是帧、字段块重组与消息组装（三种长度、三种完成、HPACK 合同），第 7 节处理负窗口措辞与发送端终态；v23 是响应消息语义与重组正确性（`H2State` 修正、独立合法性判据、四个层次、分帧不变性、可实现性）；v24 是请求方向帧语义与双向执行（第 1 节说明外部 `meth` 如何消除，第 4 节是五个阶段与提前响应）；v25 是 HTTP/2 到 HTTP/1.1 的跨协议联合执行（第 3 节是由执行推出的身份链，第 6 节是与 IP 链定理之间的桥接义务）；v26 是 ES 与 IP 的桥接（字节级执行到 ES 请求接收语义的单向精化、结构来源与字节位置来源、解码一致与降级、完整读方到视图读方的投影，第 6 节是 B1–B4 的状态表）；v27 是完整执行桥接（第 1 节是 `BridgeScope` 的审计，第 5 节是边界实例，第 6 节是剩余义务）；v28 是流式转发与前缀语义（第 1 节是五个执行事实，第 2 节是前缀合同的适用条件，第 3 节是可隐藏的步骤与必须保持的观察，第 5 节是写入超前于最终验证的边界）；v29 是部分写入、中止与连接生命周期（第 1 节是三条性质及其蕴含与反例，第 2 节是后端提交的独立语义及其前提，第 3 节是保守策略，第 4 节是与 `ESAbort` 的对应）；v30 是流式请求与后端响应的联合生命周期（第 1 节是五个事件的次序表，第 2 节是三层观察等价及其条件，第 3 节是流式与完整缓冲的边界，第 4 节是 `IVFin`）；v31 是 HTTP/1.1 响应到 HTTP/2 原始流的身份与路由（第 1 节是归属、可投递性与投递的对照表，第 2 节是正常响应与提前响应的对照表，第 5 节是给安全专家的线索）；v32 是跨协议响应转换、分帧与实际交付（第 1 节是五层对照，第 2 节是保留、丢弃与规范化的对照表，第 3 节是两条路径的接口对照，第 6 节是给安全专家的线索）；v33 是字段块编解码同步与交付语义保持（第 1 节是同步关系，第 3 节是给安全专家的线索，第 4 节是剩余义务）；v34 是流式执行接入 HTTP/2 帧执行（第 1 节是联合步骤的守卫表，第 3 节是给安全专家的线索，第 4 节是剩余义务）；v35 是双向跨协议端到端定理（第 1 节是七项性质在两条路径上的含义，第 2 节是模型约束与推出性质的审计，第 4 节是联合合同可满足的五个场景，第 5 节是适用范围，第 6 节是给安全专家的线索，第 7 节是开放问题）。最终总结 [`es-final.md`](es-final.md) 开头回答研究问题并区分四个层次，第 1 节是统一入口与核心依赖图，第 3 节是 ES01–ES350 的阶段总表，第 4、5 节是合同与守卫审计，第 6 节是三类执行的保证差异，第 7 节是开放问题，第 8 节是冻结方式。

<!-- entry theorems-lines 700 -->

## 7. 执行语义 ES（ES01–ES350、ES-F01–ES-F08）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ESSim.es_sim` | 异步 FIFO 执行被同步执行模拟（不假设模拟关系） | — |
| `ESCore.es_h2_boundary` | 未排空的异步状态上 `ChainBoundary` 与 ¬`ChainSmuggling` 成立 | SD 联合执行的前提 |
| `ESTrace.es_async_integrity` | 有限未完成执行的生命周期完整性 | — |
| `ESChainAsync.es_h2_async`、`ESChainAsync.es_h3_async` | `ChainIntegrityFull` 与 ¬`ChainSmuggling` 绑定到同一次异步执行的历史 | 同上 |
| `ESAbort.es_x_received` | 部分写入后中止：后端只收到完整写出的请求 | — |
| `ESAbortChain.es_h2_xboundary`、`ESAbortChain.es_h2_xintegrity` | 部分写入、关闭下的边界安全与显式终态完整性 | 语句中没有新增前提 |
| `ESCloseChain.es_h2_yfull` | 关闭执行上 `CommitCover`，写出投影上 `ChainIntegrityFull` | 含中止的完整轨迹上原定义不成立，定理如实说明 |
| `ESRetry.es_attempt_amo`、`ESRetry.es_safe_logical_amo` | 每尝试至多一次总成立；每逻辑请求至多一次在 `SafeRetry` 下成立 | 重试授权 |
| `ESRetryConc.es_z_sd_boundary` | 具体重试执行的每条连接满足 SD 边界完整性 | 读方合同（`faithful_tr`、`MsgFaithful`） |
| `ESRetryConc.es_z_safe` | `SafeRetry` 授权的具体执行每逻辑请求至多一次 | 同上 |
| `ESRetryWitness2.i_dup` | 每条连接都边界完整时，任意重试仍可重复提交：重复提交不是走私 | 具体实例 |
| `ESRetryWitness2.i_unobservable` | `SafeRetry` 不能由前端可观察的部分判定 | 具体实例 |
| `ESObs.ks_sound`、`ESObs.ks_maximal` | 观察层级上的保守策略 `KS` 可靠，并包含每个可靠的观察策略 | — |
| `ESObsWitness.no_exact_below_o3` | O2 及以下没有观察策略与 `SafeRetry` 处处一致 | 具体实例 |
| `ESObsDec.es_ks_o0_o1` | 在每个可达历史上 `KS O0 = KS O1`：交付反馈不扩大可靠重试的范围 | 读方合同 |
| `ESObsDec.es_exec_o01`、`ESObsDec.es_exec_o2`、`ESObsDec.es_exec_o3` | 每个观察层级上 `KS` 在可达决定点上由 `bool` 程序精确实现 | O0/O1：读方合同；O2：再加 `AccAll`；O3：无 |
| `ESObsDecWitness.kd_o2_incomplete`、`ESObsDecWitness.kd2_needs_acc` | 只读最终交付数的 `KD O2` 不完备；无条件删除 `AccAll` 时 O2 的完备性不成立（是否最弱待研究） | 具体实例 |
| `ESObsDec.es_amo_iff`、`ESObsDec.es_amo_ks` | 读方接受完整请求时，AMO 可靠的策略在其授权执行上只在 `SafeRetry` 允许时重试，并包含于 `KS` | 读方合同、`AccAll`、`HP` |
| `ESObsDecWitness.amo_not_safe` | 读方从不接受时，任意策略都 AMO 可靠，`KS` 不是 AMO 意义下最大的 | 具体实例 |
| `ESReach.exec_exactrep`、`ESReach.exec_h1rep`、`ESReach.exec_evsafe` | 每次执行的观察历史中第 j 条消息恰好是第 j 次写入（`ExactRep`），因而在 `H1Rep` 中且 `EvSafe` | 读方合同、`MsgFaithful`、不写空请求；不需要头部合同 |
| `ESReach.contract_layer`、`ESReach.ulp_uniform` | 满足合同的实例（并集）产生的历史恰好是 `ExactRep`，单个固定合同实例只到达其子集；一个固定的满足合同的实例到达全部 `ExactRep` 历史 | 无（实例与合同都是定理） |
| `ESReach.h1rep_layer` | `H1Rep` 恰好是一个固定的无合同读方、配置良构的执行产生的历史 | 无 |
| `ESReachWitness.exact_strict`、`ESReachWitness.refexact_not_exact`、`ESReachWitness.rfc_strict` | `ExactRep ⊊ H1Rep`（截断、跨写入、跳过写入）；逐条 `RefExact` 不蕴含合同可达；RFC 参考模型可达的历史严格在 `ExactRep` 之内 | 具体实例 |
| `ESPool.es_pinv`、`ESPool.es_proj_exec`、`ESPool.es_ids` | 连接池每个可达状态上：分配单射、连接隔离、生命周期合法、提交记录准确；每条连接的投影是合法单连接执行 | 无 |
| `ESPool.compose_provenance`、`ESPool.compose_amo` | `LocalBoundary ∧ Isolation ∧ LogOK ⇒ GlobalProvenance`；`AssignIntegrity ∧ LogOK ⇒ GlobalAMO`（`LocalBoundary` 是按位置的请求语义前缀，不是 SD 边界完整性；`LogOK` 充分但不是各自最弱，见 `ESRes` 一行） | 无（任意状态） |
| `ESPool.es_pool_safe`、`ESPool.es_pool_sd` | 连接池每个可达状态有全局来源与至多一次；每条连接 `SmugglingFree` | 读方合同（`es_pool_sd` 再加 `MsgFaithful`、不写空请求） |
| `ESPoolWitness.w_assign`、`ESPoolWitness.w_isolation`、`ESPoolWitness.w_local`、`ESPoolWitness.w_lifecycle` | 逐连接安全推不出连接池安全；组合定理的三个前提各自必要，生命周期完整性不必要 | 具体实例 |
| `ESRes.compose_provenance_sound`、`ESRes.compose_amo_unique`、`ESRes.logok_split` | `LogOK` 拆成可靠、完整、不重复；全局来源只用可靠，至多一次只用不重复 | 无（任意状态） |
| `ESResWitness.w_sound`、`ESResWitness.w_unique`、`ESResWitness.w_complete` | 去掉可靠则来源不成立，去掉不重复则至多一次不成立，去掉完整两者仍成立 | 具体实例 |
| `ESResWitness.w_sd_not_prov`、`ESRes.es_pool_system` | 逐连接 `SmugglingFree` 加隔离、分配单射、准确日志仍推不出全局来源（可达反例）；读方合同下 SD、`LocalBoundary`、来源与至多一次在每个可达状态上同时成立 | 反例：只满足 `MsgFaithful` 的读方；定理：读方合同、`MsgFaithful`、不写空请求 |
| `ESRes.res_sim_step`、`ESRes.res_refines` | 只保存 `N` 个槽位的资源模型的每一步由逻辑连接池模拟（清除为零步），对任意对应的 ghost 状态成立 | 无 |
| `ESRes.res_owner`、`ESRes.res_lifecycle`、`ESRes.res_gen_isolation`、`ESRes.res_gen_log`、`ESRes.res_ids` | 槽位中的连接有唯一逻辑所有者；代次小于计数器；槽位状态是从初态开始的执行；当前代的日志恰好是它自己的提交；（槽位，代次，序号）唯一确定提交 | 无 |
| `ESRes.res_safe`、`ESRes.res_sd` | 每个可达资源状态满足运行态上的来源 `RProv`、至多一次 `RAMO`、身份 `RIds`；槽位中的连接 `SmugglingFree` | 读方合同（`res_sd` 再加 `MsgFaithful`、不写空请求） |
| `ESResWitness.cap1_generations`、`ESResWitness.two_slots`、`ESResWitness.w_stale` | 容量 1 的两代连续运行；两槽交错运行；复用槽位不清除旧状态的管理器到达违反 `RProv` 的状态 | 具体实例 |
| `ESPool.single_embed`、`ESPoolWitness.two_conns` | 单连接执行是一条连接的连接池运行；两条连接交错、提交顺序与请求顺序相反的可达运行 | 无中止 |
| `ESReach.da_to_es`、`ESReach.es_to_da`、`ESReachWitness.h1rep_unsafe` | 历史性质在 DA 与执行之间恰好在 `ExactRep` 上双向迁移；不安全的 `H1Rep` 历史只由不满足合同的读方产生 | 读方合同（`da_to_es`） |

| `ESShare.share_fwdsim`、`ESShare.share_pool`、`ESShare.share_single` | 客户端共享模型被连接池多步模拟，可达状态的像可达；单客户端时派发顺序等于提交顺序 | 无 |
| `ESShare.share_inv`、`ESShare.share_ids`、`ESShare.cidx_inj` | 派发唯一、有来源、每个客户端内 FIFO、连接内按派发顺序；（客户端，客户端内序号）唯一确定提交 | 无（相对 `PInv` 归纳） |
| `ESShare.share_prov`、`ESShare.share_origin_fun`、`ESShare.share_client_unique`、`ESShare.share_amo` | 每个后端提交恰有一个来源，属于唯一客户端，读到的请求与该客户端自己的请求相关；一个来源只对应一个提交 | `share_prov`：读方合同 |
| `ESShare.share_lifecycle`、`ESShare.share_proj` | 持久连接的存活、占用、在途、等待；每个已分配请求已提交或在途；投影合法 | 无 |
| `ESShare.pool_logmono`、`ESShare.share_client_order`、`ESShareWitness.cross_conn_inversion` | 同一连接上提交按连接内顺序记录；同一客户端同一连接上按客户端顺序完成；跨连接可以反序 | 无；反例为具体实例 |
| `ESShareWitness.shared_persistent` | 一条连接先后承载两个客户端的请求，后提交的客户端先完成，来源各归其主 | 具体实例 |
| `ESUnify.unify_res`、`ESUnify.unify_share`、`ESUnify.unify_paths` | 共享客户端加有限槽位的统一模型被资源模型（函数 `aR`）和共享模型（关系 `RS`）多步模拟；两条复合路径到连接池 | 无 |
| `ESUnify.unify_obs`、`ESUnify.unify_obs_full` | 两条路径在请求序列、计数、后端提交的请求上相容；再加每条提交归属的派发来源（后端请求提交的来源归属，不是响应归属） | `unify_obs_full`：读方合同 |
| `ESUnify.unify_safe`、`ESUnify.unify_ids`、`ESUnify.unify_classes` | 每条提交有派发来源与客户端、读到的请求相关；没有提交被回答两次；（槽位，代次，序号）唯一；完整身份链；分类不变量族 | 读方合同 |
| `ESUnify.unify_sd`、`ESUnify.unify_gen_isolation`、`ESUnify.unify_lifecycle`、`ESUnify.unify_dispatch` | 槽位中的连接 `SmugglingFree`、是合法执行、生命周期合法；派发每客户端 FIFO 且不重复 | `unify_sd`：读方合同、`MsgFaithful`、不写空请求 |
| `ESUnify.unify_client_order`、`ESUnifyWitness.unify_cross_slot` | 同一客户端在同一（槽位，代次）上按客户端顺序提交；不同槽位可以反序 | 无；反例为具体实例 |
| `ESUnifyWitness.unify_multi_gen` | 一个槽位、两个客户端、两个代次的运行 | 具体实例 |
| `ESResp.resp_owner` | 交给客户端 c 的响应恰对应一个请求，且该请求由 c 发出（`DeliveredTo d c ⇒ ∃! p, Corresponds d p ∧ ReqOrigin p c`） | 无 |
| `ESResp.resp_src`、`ESResp.resp_commit` | 响应对应的请求是同一（槽位，代次，序号）上后端提交的来源；该提交读到的请求与交付目标的请求相关 | 读方合同 |
| `ESResp.resp_final_unique`、`ESResp.resp_exchange_shape`、`ESResp.resp_order` | 一个请求至多一个最终响应；最终响应之后没有同一请求的交付；同一（槽位，代次）上按请求顺序交付 | 无 |
| `ESResp.unify_gen_order` | 同一槽位上后代次的提交在前代次之后 | 无 |
| `ESResp.resp_proj`、`ESResp.resp_unify_reach`、`ESResp.resp_trace`、`ESResp.resp_release_not_final` | 隐藏响应步骤的观察模拟到统一模型，请求方向结论保持；释放连接不完成响应 | 无 |
| `ESRespWitness.resp_multi`、`ESRespWitness.resp_cross_slot` | 两个客户端、中间响应、释放早于最终响应、未完成请求；跨槽位交付反序 | 具体实例 |
| `ESGen.gen_proj`、`ESGen.ginv` | 加入后端生成步骤的模型观察模拟到响应模型；生成记录与读位置的不变量 | 无 |
| `ESGen.gen_src`、`ESGen.gen_queue` | 每个交付的响应恰有一个生成它的请求（后端记录给出）；生成来源与前端队列给出的对应一致 | 读方合同、报文合同 |
| `ESGen.gen_e2e`、`ESGen.gen_e2e_full`、`ESGen.gen_owned` | 交给客户端 c 的响应恰有一个生成来源请求，且该请求由 c 发出（`Delivered e c ⇒ ∃! p, GeneratedFor e p ∧ Origin p c`）；经 INV-IV 的复合得到 | 读方合同、报文合同 |
| `ESGenWitness.gen_full_run` | 中间与最终响应都由后端生成并交付给发出请求的客户端，另一请求未完成 | 具体实例 |
| `ESBytes.bytes_proj`、`ESBytes.bytes_resp_proj`、`ESBytes.bread_enabled` | 字节层执行观察模拟到生成模型与响应模型；前端能执行的读取总是生成模型的读取 | 无 |
| `ESBytes.binv`、`ESBytes.bread_exact`、`ESBytes.bread_fin` | 未读字节恰是已生成未读响应的写入；一次读取恰好消耗读位置上响应的写入并读回它（到 `eqv`），按解析结果更新队列与抽象模型一致 | 读方分帧合同、上下文一致、请求读方合同 |
| `ESBytes.bytes_unread`、`ESBytes.bytes_tiling`、`ESBytes.bytes_owned` | 槽位字节流按响应切成首尾相接的区间，每个位置唯一属于一个已生成响应；未读字节从读位置那个响应的区间起点开始 | 同上；合格写入非空 |
| `ESBytes.bytes_queue`、`ESBytes.bytes_e2e`、`ESBytes.bytes_e2e_full` | 生成来源与队列一致、端到端唯一归属、完整链在字节层成立，交付的解析结果与生成响应相关 | 同上 |
| `ESBytes.stop_no_read`、`ESBytes.stop_persist` | 读方说不再按 HTTP 读之后，该槽位不再读取，直到重新打开 | 无 |
| `ESBytesRFC.rfc_online`、`ESBytesRFC.resp_app`、`ESBytesRFC.rfc_read_written` | RFC 写方 `rser` 与参考读方 `spec_resp` 满足在线分帧合同：任意前缀上要么等待，要么读出所写响应并停在结尾；完整写入一定读出 | 写方合同 `rwok` |
| `ESBytesRFC.written_exchange`、`ESBytesRFC.written_spec_exchange`、`ESBytesRFC.exchange_fin`、`ImplRRCorr.rr_written` | 依次写出的中间响应与最终响应恰是 RFC `Exchange`，各客户端 profile 与 ImplRR 的交换读方都读回它们 | 写方合同；ImplRR：`ExchangeRefines` |
| `ESBytesRFC.rfc_tunnel_stops`、`ESBytesRFC.rfc_close_stops`、`ESBytesRFC.head_ctx_matters` | 101 与 “Connection: close” 之后读方停止；HEAD 的响应按 GET 读会吞掉下一个响应的字节 | 具体实例 |
| `ESBytesWitness.bytes_full_run`、`ESBytesWitness.w_partial` | RFC 字节下的完整运行：100 与 200，分两次刷出，切开的响应在补齐前读不出 | 具体实例 |
| `ImplRRCorr.rr_corr_owner`、`ImplRRCorr.rr_corr_partial` | nginx 响应路径（ImplRR）的交付满足同一对应：唯一归属、部分匹配 | ImplRR 的可达性 |
| `ESTerm.reader_stop_next`、`ESTerm.reader_keep_next`、`ESTerm.stop_iff`、`ESTerm.readctx_unique`、`ESTerm.reader_stop_next_reach` | 读方返回停止则下一状态停止，返回继续则不停止；可达状态上读取上下文唯一 | 无；`reach` 版本：读方合同、上下文一致 |
| `ESTerm.RdEof`、`ESTermRFC.online_not_eof`、`ESTerm.bread_cls_eof`、`ESTerm.bread_written_cls`、`ESTerm.cls_last` | 独立的 EOF 合同；分帧合同 `RdOnline` 推不出它；以关闭定界的响应只在后端关闭后读出、读走全部剩余字节、是连接上最后一个写入 | `RdEof`、读方合同、上下文一致 |
| `ESTermRFC.rfc_eof`、`ESTermRFC.rfc_cd_eof`、`ESTermRFC.rfc_cd_waits`、`ESTermRFC.rfc_conn_class`、`ESTermRFC.rfc_stop_scope`、`ESTermRFC.rfc_connect_stops` | RFC 读方满足 `RdEof`，以关闭定界的响应在关闭前等待；停止恰好是关闭或隧道，隧道恰好是 101 或对 CONNECT 的 2xx | 无 |
| `ESTerm.Drained`、`ESTerm.drained_run` | 后端已关闭且线上无字节时，在槽位重新打开前不再读取 | 无 |
| `ESLife.blstat_spec`、`ESLife.blife_adv`、`ESLife.blife_run`、`ESLife.bterm_not_completed`、`ESLife.bterm_forever`、`ESLife.bdone_forever` | 请求生命周期（未派发、等待、部分、完成、终止）互斥完备，按 `INVOblig.ladv` 推进；终止的请求永不完成 | 无 |
| `ESLife.quiet_req`、`ESLife.quiet_bytes`、`ESLife.term_causes`、`ESLife.assoc_stable`、`ESLife.reopen_isolates` | 关闭、回收、EOF、刷出、写入不改变请求状态；只有停止读取与清除槽位终止请求；交付与派发记录不变；重开后旧连接上的请求都在终态 | 无 |
| `ESLife.done_e2e`、`ESLife.final_unique`、`ESLife.stop_residual` | 完成的请求恰有一个最终响应，从字节解析、为它生成、交给它的客户端；停止后的残留字节仍是 tiling，重开前不读 | 读方合同、上下文一致 `Hcx` |
| `ESTermRFC.hcx_of_ieq`、`ESTermRFC.ht_hcx`、`ESTermRFC.ht_hcx_ip`、`ESTermRFC.ht_done_e2e`、`ESTermRFC.exchange_conn_class`、`ImplRRCorr.rr_conn_class` | `Hcx` 由 IP 意图等价推出；完整 HTTP 实例中 `Hcx` 成立，`done_e2e` 无额外前提；ImplRR 交换读方对停止的判定与 RFC 读方一致 | ImplRR：`ExchangeRefines` |
| `ESTermWitness.ht_run_head`、`ESTermWitness.ht_run_close`、`ESTermWitness.ht_run_eof`、`ESTermWitness.ht_run_interim` | 完整 HTTP 字节运行：HEAD 加 GET 都完成；Connection: close 后第二个请求终止；提前 EOF 后请求在这条有限执行的终点仍在等待；两个中间响应后停止，请求终止而未完成 | 具体实例 |
| `ESJoint.joint_trace`、`ESJoint.joint_req_resp` | 一条字节层执行同时投影为请求方向与响应方向的历史，终点是同一状态的两个分量；请求方向的历史恰是响应方向历史中的请求事件 | 无 |
| `ESJoint.JId`、`ESJoint.id_exists`、`ESJoint.id_sub_unique`、`ESJoint.id_key_unique`、`ESJoint.id_commit`、`ESJoint.id_delivery`、`ESJoint.id_generated` | 提交 ↔ 派发位置 ↔（槽位，代次，序号）双向单射；后端提交、交付、生成的响应各自指向唯一的派发位置 | `id_generated`：`faithful_tr`、`accept_stable` |
| `ESJoint.jstat`、`ESJoint.jstat_req`、`ESJoint.jstat_resp`、`ESJoint.jstat_spec` | 提交的六状态投影：未提交与排队只看请求方向，派发后看派发位置的 `ESLife.blstat` | 无 |
| `ESJoint.joint_owner`、`ESJoint.joint_final_unique`、`ESJoint.queued_excl`、`ESJoint.dispatched_partition` | 每个交付恰属于一个已派发、由收件客户端发出的提交；至多一个最终响应；排队的提交没有派发、后端提交与交付；派发的提交恰处于等待、部分、完成、终止之一 | 无 |
| `ESJoint.jstat_adv`、`ESJoint.jstat_run`、`ESJoint.terminal_stays` | 每一步、每条运行中提交的状态按 `INVJoint.jadv` 推进；终态保持 | 无 |
| `ESJoint.quiet_close`、`ESJoint.close_bidir`、`ESJoint.wipe_bidir`、`ESJoint.stop_bidir`、`ESJoint.reopen_bidir` | 正常关闭不改变状态，关闭后重开前不再派发到该槽位；清除槽位恰好终止该槽位的未完成请求；读方停止使该槽位请求全部进入终态；重开后旧请求保持终态，新交付不属于旧请求 | 无 |
| `ESJoint.drained_never_done`、`ESJoint.idle_forever`、`ESJoint.idle_reach` | 后端关闭且线上无字节时，派发到该槽位而未完成的请求在任何不重开的有限延长中不完成；从任何状态都有一条无限执行（空刷出），所有状态不变 | 空输入不读出响应 |
| `ESJointWitness.jt_run_normal`、`ESJointWitness.jt_run_stopped`、`ESJointWitness.jt_run_eof` | 完整 HTTP：流水线中的完成、排队与未提交；读方停止后派发的请求从排队直接终止；提前 EOF 后请求在有限延长中不完成，并存在一条一直等待的无限执行 | 具体实例 |
| `ESJointMain.es180_joint`、`ESJointMain.ht_joint_main` | 每个可达状态满足 `INVJLife.JInv`；完成的提交的最终响应从字节解析、为它生成、交给发出它的客户端；每个后端提交有唯一身份；任何延续中状态单调；完整 HTTP 实例中合同全部已证 | `faithful_tr`、`accept_stable`、`RdOnline`、`Hcx`；HTTP 实例：无 |
| `ESMux.mstep`、`ESMux.run`、`ESMux.run_reach`、`ESMux.proj`、`ESMux.proj_app`、`ESMux.proj_order` | 多路复用抽象模型：流身份（槽位，代次，Stream ID），连接级与流级事件，整个连接池的一条标签轨迹，单流投影按轨迹顺序 | 无 |
| `ESMux.lstep`、`ESMux.terminal_no_step`、`ESMuxRFC.rfc_create`、`ESMuxRFC.rfc_sim`、`ESMuxRFC.rfc_terminal` | 流生命周期的合法迁移，终态无迁移；每个抽象迁移是 RFC 9113 第 5.1 节客户端状态机的一个迁移 | 无 |
| `ESMux.local_commute`、`INVMux.start_commute` | 不同流的流级事件可交换（同一终态、相同标签）；开流与不结束流的事件可交换 | `start_commute`：`MInv` |
| `ESMuxWitness.start_start_order`、`ESMuxWitness.final_enables_start`、`ESMuxWitness.close_disables` | 交换性的前提是必要的：两次开流交换后所有者不同；最终响应使被并发上限挡住的开流可执行；关闭连接使流级事件不可执行 | 具体实例 |
| `ESMuxWitness.mx_reverse`、`ESMuxWitness.mx_generation`、`ESMuxWitness.sid_not_identity` | 后提交的请求先完成且两个交付都给发出请求的客户端；关闭重置打开的流，重开后 Stream ID 被复用；可达状态中两个流同槽位同 Stream ID 而所有者不同 | 具体实例 |
| `ESMuxMain.es190_mux` | 任意有限交错执行：`MInv`、单流投影合法、最终响应恰在完成时交付一次、每个交付给所有者的客户端且在当前代次、提交状态按 `jadv` 推进 | 初态 |
| `ESMuxTerm.tstep`、`ESMuxTerm.tstep_core`、`ESMuxTerm.trun_core`、`ESMuxTerm.treach_core` | 终止模型：本地与远端重置、GOAWAY、断开、在途帧；核心只经 `ESMux` 步改变，ES190 的结论直接用于核心 | 无 |
| `ESMuxTerm.goaway_bound`、`ESMuxTerm.goaway_drains`、`ESMuxTerm.drain_no_start` | 后一个 GOAWAY 的界不超过前一个；GOAWAY 后连接排空；排空中不开新流 | 无 |
| `ESMuxTerm.late_no_delivery`、`ESMuxTerm.late_local` | 在途帧只更新连接级计数，核心、原因与 GOAWAY 记录不变，没有交付；只在本地重置后出现 | 无 |
| `ESMuxTermWitness.tw_resets`、`ESMuxTermWitness.tw_no_late_remote`、`ESMuxTermWitness.tw_goaway2`、`ESMuxTermWitness.tw_goaway_rejects`、`ESMuxTermWitness.tw_drop`、`ESMuxTermWitness.tw_drop_open`、`ESMuxTermWitness.tw_contradiction`、`ESMuxTermWitness.tw_unproc_needs_contract` | 多流重置（本地重置为可能已处理、拒绝为确定未处理、第三个流完成）；远端重置后无在途帧；连续 GOAWAY 界下降、界内流完成；上升的界与排空中开流被拒绝；无 GOAWAY 断开为可能已处理且两种可能都满足合同；界低于已完成流时没有合同成立；没有合同时确定未处理不可靠 | 具体实例 |
| `ESMuxTermMain.es200` | 任意有限执行：`TInv`；核心上 ES190 的全部结论；在途到达无核心标签；`Honest` 下证据可靠；`EDone` 从任一前缀保持；GOAWAY 界单调；排空中不开新流 | 初态 |
| `ESFlow.fstep`、`ESFlow.fstep_base`、`ESFlow.frun_base` | 流量控制模型：双层窗口、DATA、WINDOW_UPDATE、SETTINGS、双向在途队列；每步对基础状态至多一步 ES-VI-B，任意执行的基础部分是 ES-VI-B 的执行 | 无 |
| `ESFlow.send_windows`、`ESFlow.send_nonpos`、`ESFlow.send_negative`、`ESFlow.recv_late` | DATA 需要两级窗口；发送方流窗口 ≤ 0 时不能发非空 DATA，严格为负时任何 DATA 都不可发送；本地重置后到达的 DATA 扣减接收方窗口而不交付 | 无 |
| `ESFlowMain.Enab`、`ESFlowMain.StateComm`、`ESFlowMain.ObsComm`、`ESFlowMain.state_enab`、`ESFlowMain.obs_enab` | 三种交换性：可执行性、资源与生命周期状态等价、逐流观察等价；后两者蕴含前者 | 无 |
| `ESFlowMain.send_send_enab_iff`、`ESFlowMain.send_send_comm`、`ESFlowMain.send_send_slots` | 同一连接上不同流的两个 DATA 两种顺序都可执行当且仅当连接窗口覆盖两者，此时状态等价、在途帧逐流相同、观察等价；不同连接上的两帧交换后终态相同 | 各自窗口足够 |
| `ESFlowWitness.fw_race`、`ESFlowWitness.fw_state_not_obs`、`ESFlowWitness.fw_obs_not_state`、`ESFlowWitness.fw_negative`、`ESFlowWitness.fw_late` | 共享窗口竞争使两个各自可执行的 DATA 不可交换；状态等价不蕴含观察等价，反之亦然；负窗口阻止发送并由 WINDOW_UPDATE 恢复；重置后在途 DATA 消耗连接窗口、不交付，WINDOW_UPDATE 归还 | 具体实例 |
| `ESFlowMain.es210`、`ESFlowMain.es210_es200` | 任意有限执行：`FInv`；基础部分是 ES-VI-B 的执行且 ES200 成立；接收方连接窗口非负；记账等式；窗口上界 | 初态 |
| `ESFrame.xframe`、`ESFrame.xwire`、`ESFrame.strip_xwire`、`ESFrame.strip_headers_xwire`、`ESFrame.cont_xwire` | 抽象帧（HEADERS、CONTINUATION、DATA，标志与填充）编码为 `H2Wire` 帧，去填充还原内容与片段；连续性检查与 `H2Frame.cont_step` 一致 | 无 |
| `ESFrame.len3`、`ESFrame.len3_data` | 帧载荷长度、流量控制长度、消息内容长度分开：流量控制长度 = 内容长度 + 填充 | 无 |
| `ESFrame.sauto`、`ESFrame.sauto_h2state`、`ESFrame.h2state_closed_forbids`、`ESFrame.h2state_cont_gap` | 逐流帧自动机与 `H2State.send_step` 对应；旧表 `H2State.send_step_core` 拒绝 END_STREAM 无 END_HEADERS 的 HEADERS 之后的 CONTINUATION，帧模型与修正后的 `send_step` 允许 | 无 |
| `ESFrame.send_contig`、`ESFrame.send_interleave`、`ESFrame.send_after_end` | 发送端的未完成字段块是连接级状态；字段块打开时只能发同一流的 CONTINUATION；发送端发出 END_STREAM 后不能再发 DATA 或 HEADERS | 无 |
| `ESFrame.xrun_flow`、`ESFrame.recv_data_flow`、`ESFrame.recv_late_frame` | 帧模型的执行投影到 ES-VI-C；DATA 的接收是 `FRecv`；本地重置后的帧不交付，字段块仍送入解码器 | 无 |
| `ESFrameWitness.fx_multi`、`ESFrameWitness.fx_split`、`ESFrameWitness.fx_malformed`、`ESFrameWitness.fx_decode_error` | 多流交错、字段块拆分、填充与尾部字段；END_STREAM 无 END_HEADERS 期间不能发 DATA，发送端已终止而接收端未见；DATA 先于 HEADERS 的畸形消息不交付；解码失败断开连接 | 具体实例 |
| `ESFrameMain.es220`、`ESFrameMain.es220_es200` | 任意有限执行：`XInv`；流量控制部分是 ES-VI-C 的执行，ES210 的记账与窗口界成立；基础部分是 ES-VI-B 的执行且 ES200 成立 | 初态 |
| `H2State.send_step_noncont`、`H2State.send_step_cont`、`H2State.send_core_cont_gap`、`ESFrame.sauto_h2state_all` | ES221：CONTINUATION 不改变流状态（只在 idle 流上禁止），其他帧与旧表相同；发送端帧自动机的每一步都是修正后 `send_step` 的一步 | 无 |
| `ESMsg.RespValid`、`ESMsg.resp_check_iff`、`ESMsg.status_sec_iff`、`ESMsg.status_code_iff`、`ESMsg.cl_consistent_iff`、`ESMsg.no_content_iff` | 独立的响应合法性判据（`:status`、字段、尾部字段、Content-Length、请求方法上下文）与 `H2Resp.accept_resp` 构成的判定等价 | 无 |
| `ESMsg.valid_project`、`ESMsg.valid_pseudo`、`ESMsg.valid_no_content` | 合法消息投影为响应，字段保持顺序；恰一个 `:status` 在首位；无内容的响应没有消息体 | `RespValid` |
| `ESMsgFrame.reasm`、`ESMsgFrame.on_block_mblock`、`ESMsgFrame.on_data_mdata`、`ESMsgFrame.rnext_lscan` | 单流帧语义（分帧、解码、组装）；`ESFrame` 接收端的每次消息更新是它的一步 | 无 |
| `ESMsgFrame.framing_invariance` | 重新分帧（片段拆分、DATA 拆分、填充）不改变重组结果、解码器状态、发送端判定与内容长度 | `Refr` |
| `ESMsgFrame.realize`、`ESMsgFrame.realize_refr` | 合法响应是其规范分帧及任何重新分帧的重组结果 | `EncOK` |
| `ESMsgMain.vdel_iff`、`ESMsgMain.invalid_not_delivered`、`ESMsgMain.es228_step`、`ESMsgMain.levels` | 经过验证的交付恰是合法的结构交付；它们是完整消息、两端已终止、响应体是 DATA 内容 | `XInv` |
| `ESMsgWitness.mw_refr`、`ESMsgWitness.mw_complete_invalid`、`ESMsgWitness.mw_messages` | 两种分帧交付同一消息；结构完整但不合法的消息不被验证交付；方法上下文、信息性响应与 `:status` 的实例 | 具体实例 |
| `ESMsgMain.es230`、`ESMsgMain.es230_es220` | 任意有限执行：`MsgInv`；ES220 的全部结论；每个经过验证的交付满足 ES228 | 初态 |
| `ESBi.qsend_shape`、`ESBi.qsend_interleave`、`ESBi.qsend_after_end`、`ESBi.qsend_reset` | 请求方向的发送：槽位、字段块与帧自动机、窗口、核心流状态的守卫；字段块未完成时不能交错；发送端终态与重置后不能发送 | 无 |
| `ESBi.qrecv_shape`、`ESBi.qnext_block`、`ESBi.qrout_data`、`ESBi.qdel_iff` | 请求方向的接收：按序重组字段块，DATA 内容与填充，解码失败与越过窗口是连接错误；请求在重组完成且 `H2Msg.accept` 接受时交付 | 无 |
| `ESReq.accept_head`、`ESReq.req_framing_invariance`、`ESReq.realize_req`、`ESReq.realize_req_refr` | `accept` 接受时首部检查接受且方法相同；请求的分帧不变性；合法请求可由规范分帧及其重新分帧实现 | `Refr`；`EncOK` |
| `ESBiMain.RequestMethod`、`ESBiMain.rm_unique`、`ESBiMain.shared_identity`、`ESBiMain.meth_rm` | 提交、流身份与请求方法的映射，方法来自同一流已验证的请求首部；对固定流提交与方法唯一 | `BInv` |
| `ESBiMain.bresp_sound`、`ESBiMain.delivered_has_method`、`ESBiMain.bqdel_sound` | 响应交付使用该流的请求方法且合法；请求交付满足 `ReqValid` | `BInv` |
| `ESBiMain.resp_needs_head`、`ESBiMain.late_isolation`、`ESBiMain.dead_slot`、`ESBiMain.reopen_isolation` | 响应开始只要求首部已验证；重置后、关闭后与重开后的隔离 | `BInv` |
| `ESBiMain.es240`、`ESBiMain.es240_es230` | 任意有限执行：`BInv`；响应方向是 `ESFrame` 执行；每个经过验证的响应有唯一的 `RequestMethod` 且合法；请求合法；同流请求与响应方法一致；ES230 取 `meth := bmeth s` 成立 | 初态 |
| `ESBiWitness.bw_early`、`ESBiWitness.bw_early_es240`、`ESBiWitness.bw_gate`、`ESBiWitness.bw_reopen` | 提前响应、方法门控、重开后同一 Stream ID 的隔离 | 具体实例 |
| `ESXJoint.XStep`、`ESXJoint.XReach`、`ESXJoint.xsubmit`、`ESXJoint.dels_once` | ES241–ES242：联合状态（HTTP/2 前端、HTTP/1.1 侧、翻译记录）与三类联合步骤；HTTP/2 交付请求的同一步以新客户端编号提交其降级；同一 ES240 执行中每个流键至多交付一次 | 无 |
| `ESXJoint.x_proj2`、`ESXJoint.x_proj1`、`ESXJoint.x_lift2`、`ESXJoint.x_lift1` | ES246–ES247：联合执行投影为 ES240 执行（翻译记录 = 交付序列）与 ES180 可达状态（提交序列 = 翻译记录的降级）；两侧执行可以提升为联合执行 | 无 |
| `ESXMain.x_chain`、`ESXMain.x_inj` | ES243：每个派发的来源链（翻译记录、`ReqValid`、`RequestMethod`、`JId`）；派发位置、HTTP/1.1 提交、流键、HTTP/2 提交、后端位置两两对应 | ES180 合同 |
| `ESXMain.x_preserve`、`ESXMain.x_order` | 方法与消息体保持，后端提交与写出视图一致并位于写出位置；同一后端连接上派发顺序等于写出顺序 | ES180 合同 |
| `ESXMain.es250` | 任意有限联合执行：`XInv`；ES240 的响应结论；ES180 的完成响应归属；来源链与保持；单连接顺序 | ES180 合同 |
| `ESXHttp.hx_es250`、`ESXHttp.hx_accept`、`ESXHttp.hx_down`、`ESXHttp.hx_write`、`ESXHttp.hx_ip` | 完整 HTTP 实例（nginx `fwd_of`、RFC 解析与响应读写）：ES244 派发的请求是 `H2Msg.accept` 接受的请求的降级；ES245 写出是 `fwd_of` 并满足 nginx 策略；ES248 后端提交与派发请求在 IP 观察量上一致，`Hcx` 由 IP 意图等价消去 | 无 |
| `ESXWitness.xw_run`、`ESXWitness.xw_chain` | ES249：两个流乱序完成、派发顺序不同于提交顺序、两个后端连接各自提交；经 `hx_es250` 读出来源流与方法 | 具体实例 |
| `ESBridge.full_view`、`ESBridge.same_boundary`、`ESBridge.view_of_full`、`ESBridge.view_transfer`、`ESBridge.common_class` | ES252–ES253（B4）：视图读方是完整读方的投影，两者边界、剩余字节、关闭标志相同；ES 写类上完整读方的视图就是写的视图（`qw_bytes` 与 `qw_bytes_sp`）；ES 写类包含于 IP 写类 | 无 |
| `ESBridge.view_loses` | 视图相同、完整提交的字段不同 | 具体实例 |
| `ESBridge.ngx_split`、`ESBridge.ngx_rfc_pseudos`、`ESBridge.dec_agree`、`ESBridge.dec_obs` | ES254（B3）：nginx 与 RFC 都接受时伪首部相同；nginx 解码与 `h1_req t q` 的方法、正文相同，origin-form 原样路径下目标相同 | 两者都接受 |
| `ESBridge.dec_sep` | 解码器在两个方向上不同，保留的字段也可不同 | 具体实例 |
| `ESBridgeRun.hq_iff`、`ESBridgeRun.absf`、`ESBridgeRun.rstep` | ES251、ES255：HPACK 是 ES 解码接口的实例；线上帧的抽象与 ES 的单连接接收方 | 无 |
| `ESBridgeRun.b1_run`、`ESBridgeRun.b1_prefix`、`ESBridgeRun.b1_log`、`ESBridgeRun.b1_msg` | ES256（B1）：字节级联合执行的每个前缀精化到 ES 请求接收语义，HPACK 状态、流输入与完整消息对应 | `Scope`（每帧被接受，`glue` 组装） |
| `ESBridgeRun.sid_sep` | 具体连接接受 ID 为 3 的第一个流，ES 核心按 1、3、5… 编号 | 具体实例 |
| `ESBridgeIP.b2_foot`、`ESBridgeIP.b2_commit`、`ESBridgeIP.b2_unique`、`ESBridgeIP.b2_pos` | ES257（B2）：IP 足迹等于 ES 路由；提交、写、日志同位置；提交不重复 | `Scope` |
| `ESBridgeIP.es260`、`ESBridgeIP.es259` | ES258–ES260：在 `ipu_h2` 的同一组见证上，IP 结论原样成立，加上 B1、B2 与逐提交的来源与请求一致；IP 具体实例上成立 | `ipu_h2` 的前提、`Scope` |
| `ESBridgeIP.es260_nonempty` | SD140 执行在范围内，ES 交付两个请求，与 IP 解码一致 | 具体实例 |
| `ESBridgeJoint.BridgeScope`、`ESBridgeJoint.bscope_iff` | ES261：适用范围等价于帧日志与配置数上的布尔判定，不含 ES 状态与模拟结论 | 无 |
| `ESBridgeSim.ren_inj`、`ESBridgeJoint.es262_rename` | ES262：流号重命名在已打开的流上单射；第一个流 3 以 (0, 1, 1) 交付 | 无 / 具体实例 |
| `ESBridgeSim.cr_idle`、`ESBridgeSim.cr_live`、`ESBridgeSim.kind_post`、`ESBridgeSim.sim_step` | ES263–ES265：具体状态机的接受推出 ES 核心启动、发送方自动机与窗口检查可行，后状态仍满足 `Inv` | `rsum ≤ W`、`limit ≤ lim` |
| `ESBridgeJoint.es266`、`ESBridgeJoint.es266_prefix` | ES266：`H2Chain` 的每个可达状态（及其每个前缀）由 ES240 从 `bi0` 的一条 `ESBi.brun` 运行模拟，满足 `RInv`、`Inv`、`DInv` | `BridgeScope` |
| `ESBridgeJoint.es267`、`ESBridgeJoint.es268` | ES267–ES268：ES250 联合状态可达，`xmap` 等于交付日志、键不重复、每项是具体流的完整消息；IP 的每个提交经同一具体流号对应到 `xmap` 中的同一请求 | `BridgeScope`；ES268 的最后一项要求该前缀上消息完整 |
| `ESBridgeJoint.es269` | ES269：SD140 执行在 `BridgeScope` 内，ES250 联合状态的 `xmap` 与视图已计算 | 具体实例 |
| `ESBridgeJoint.bound_rst`、`ESBridgeJoint.bound_win`、`ESBridgeJoint.bound_lim` | 边界：具体执行与 E1-B 接收方都接受、ES240 无运行的帧序列，分别对应 RST、窗口、并发条件 | 具体实例 |
| `ESBridgeJoint.es270` | ES270：在 SD140 参数上合取 IP 与 E1-B（`ESBridgeIP.Concl`）、ES266、ES267、ES268 与 ES250 的 `XInv` | `ipu_h2` 的前提、`BridgeScope` |
| `ESStream.facts_order` | ES272：提交 ⇒ 完整 ⇒ 首部已验证 ⇒ 已开始；开始写入 ⇒ 首部已验证 | 不变量 |
| `ESStreamH2.fin_accept`、`ESStreamH2.accept_head` | ES273：首部验证后再最终验证等于整条消息上的 `accept`；被接受的消息都通过首部验证 | 无 |
| `ESStream.hdet_contract`、`ESStreamH2.verbatim_contract` | ES277：首部决定的翻译满足 `Mono`、`PrefixC`、`CompleteC`；content-length 原样复制且尾部段不并入时 `serialize` 是实例 | `BfClVerbatim`、非 `TrMergeIfSafe` |
| `ESStreamH2.base_not_prefixc`、`ESStreamH2.merge_not_prefixc` | 分离：`t_base`、`t_merge` 下满足 `PrefixC` 的部分翻译在完成前到不了首部块末尾 | 具体实例 |
| `ESStream.cstream_step`、`ESStream.cstream_run` | ES277：每步、每条执行只延长每条后端连接的字节 | 不变量 |
| `ESStream.commit_full`、`ESStream.finish`、`ESStream.cstream_done`、`ESStream.obs_equiv` | ES278：已提交写入 = 完整翻译；完整请求总能完成；全部提交时连接字节等于完整缓冲输出 | `CompleteC` |
| `ESStreamH2.es279` | ES279：请求未完成时已写首部与一个正文字节，晚开始的请求先提交，最终写入 = `serialize t_verbatim q1` | 具体实例 |
| `ESStreamH2.stream_outruns` | 边界：首部声明长度 2、写出三个正文字节，任何被接受请求的翻译都不以连接字节为前缀，请求永不完成 | 具体实例 |
| `ESStream.es280`、`ESStreamH2.es280_h2` | ES280：流式请求方向主定理 | 翻译合同、`FinC` |
| `ESStreamLife.pp_pr` | ES281：前缀保持与前缀可实现性合起来，部分翻译是某个合法请求完整翻译的前缀 | `PrefixC`、`FinC` |
| `ESStreamLifeH2.iv2_sound` | ES282：补齐声明长度后跑最终验证的增量验证可靠（`IVSound`） | 无 |
| `ESStreamLife.backend_commit_sound` | ES284、INV175：后端的每个提交是这一代第 n 个请求，通过前端验证、合法、完整写入，区间恰是它的字节 | 保守策略、六条合同 |
| `ESStreamLife.abort_shape`、`ESStreamLife.abort_frozen` | ES286：中止的请求未写且离开连接，或是所在代最后一个，代上字节 = 此前请求 ++ 它的已写字节；此后记录不变 | 保守策略、合同 |
| `ESStreamLife.reuse_boundary` | ES287：连接代只在所有请求都已前端提交时接受新请求 | 不变量 |
| `ESStreamLife.closed_frozen` | ES288：关闭的代保持关闭，字节不变 | 不变量 |
| `ESStreamLifeH2.es289_normal`、`ESStreamLifeH2.es289_cancel`、`ESStreamLifeH2.es289_close` | ES289：正常完成；写入前取消后复用；部分写入后关闭，下一请求在新一代 | 具体实例 |
| `ESStreamLifeH2.no_withhold_commit`、`ESStreamLifeH2.no_close_misattribution` | 分离：不扣留时后端提交未经前端验证的请求；不关闭时后端把两个请求的字节拼成一个 | 具体实例 |
| `ESStreamLife.es290`、`ESStreamLifeH2.es290_h2` | ES290：部分写入、中止与连接生命周期主定理；实例合同全部已证 | 保守策略、六条合同 |
| `ESStreamResp.rst`、`ESStreamResp.rstep` | ES291：请求侧状态加每一代的最终响应、提前响应、停止标记、投递数 | 定义 |
| `ESStreamResp.resp_needs_commit`、`ESStreamRespH2.es292_separate` | ES292：最终响应需要同一位置的后端提交（它需要验证与完整写入）；五个事件两两可分离，投递可先于前端提交记录 | 不变量；具体实例 |
| `ESStreamResp.early_frozen`、`ESStreamResp.stopped_rl` | ES293、ES294：提前响应之后那一代的成员、后端提交与字节在任意执行中不变 | 保守策略、合同、`EfC` |
| `ESStreamResp.early_no_reuse`、`ESStreamResp.closed_both` | ES295：提前回答过的代不复用；关闭的代两侧冻结 | 不变量 |
| `ESStreamResp.proj_rrun` | ES296：每条执行去掉响应事件是 E2-B 的执行 | 无 |
| `ESStreamResp.req_obs_sound`、`ESStreamRespH2.sep_life`、`ESStreamRespH2.sep_resp`、`ESStreamRespH2.sep_early` | ES297：请求层观察对应后端提交的消息；三层观察互相独立 | 不变量；具体实例 |
| `ESStreamResp.resp_equiv`、`ESStreamResp.es298`、`ESStreamRespH2.es298_h2` | ES298：请求层相等（加投递数相等）⇒ 已投递的最终响应相等 | `RespC` |
| `ESStreamResp.fb_early_validated`、`ESStreamRespH2.es299_boundary` | 边界：完整缓冲下提前响应只回答已验证的请求；流式下可回答未验证的请求 | 同上；具体实例 |
| `ESStreamRespH2.es299_normal`、`ESStreamRespH2.es299_reuse`、`ESStreamRespH2.es299_early`、`ESStreamRespH2.es299_cancel` | ES299：正常响应、投递后复用、提前响应、提前响应后取消并在新一代回答 | 具体实例 |
| `ESStreamResp.es300`、`ESStreamRespH2.es300_h2` | ES300：流式请求与后端响应的联合生命周期主定理；实例合同全部已证 | 保守策略、六条合同、`EfC` |
| `ESXRoute.xrs`、`ESXRoute.XRStep` | ES301：ES250 的联合状态加转发记录；`XRFwd` 按 `route` 转发下一个交出的 HTTP/1.1 响应 | 定义 |
| `ESXRoute.route_chain` | ES302、ES303：响应的后端位置是其唯一所有者提交的派发位置，路由到 `xmap` 中该提交的流 | ES250 的前提 |
| `ESXRoute.route_iff` | ES303：两个响应同流 ⇔ 同客户端 ⇔ 同后端位置 | 同上 |
| `ESXRoute.route_final_unique` | ES304：每个流至多一个最终响应 | 同上 |
| `ESXRoute.route_interim` | ES305：同流上较早的响应是信息响应，同位置同客户端 | 同上 |
| `ESStreamRoute.early_route`、`ESStreamRoute.final_route` | ES306：提前响应路由到开始时记下的流，位置上没有后端提交；最终响应对应已验证并被提交的请求 | E2-C 的前提 |
| `ESXRoute.fwd_three`、`ESXRoute.term_no_delivery`、`ESStreamRoute.abort_drop` | ES307：归属、可投递性、投递分开；终止的流（中止的请求）此后不再投递 | 同上 |
| `ESXRoute.fwd_isolation` | ES308：不同后端位置去不同的流，同连接同代按序 | ES250 的前提 |
| `ESXRouteWitness.xr_run`、`ESStreamRouteH2.es309_stream` | ES309：多流乱序响应与流重置；提前响应、中止与重新打开的代 | 实例 |
| `ESXRoute.es310` | ES310：跨协议响应路由主定理 | ES250 的前提 |
| `ESRespConv.cv_info`、`ESRespConv.cv_final`、`ESRespConv.cv_seq` | ES311：HTTP/1.1 → HTTP/2 响应转换（部分函数，按原始方法） | 定义 |
| `ESRespConv.cv_status` | ES312：`:status` 是 HTTP/1.1 状态码 | 无 |
| `ESRespConv.kept_up` | ES313：保留字段与 hop-by-hop 丢弃 | 无 |
| `ESRespConv.norm_cvb`、`ESRespConv.cv_frames_body` | ES314：正文原样或按无内容规则为空；DATA 拼接即正文 | 无 |
| `ESRespConv.cv_head`、`ESRespConv.cv_none` | ES315：HEAD 无正文；101、CONNECT 的 2xx 无翻译 | 无 |
| `ESRespConv.cv_preserved`、`ESRespConv.cv_valid` | ES316：转换满足独立定义的 `RespPreserved`，结果合法 | 无 |
| `ESRespConv.cv_realize` | ES317：规范分帧重组回转换结果 | 编码与解码状态一致 |
| `ESXResp.deliv_source` | ES318：验证交付回答路由到该流的唯一已发送最终响应，身份链、方法、正文确定 | ES250 的前提 |
| `ESXRespWitness.yr_deliv`、`ESXRespWitness.h2_send`、`ESXRespWitness.cvx_normal` | ES319：转换、ES240 层收发、联合模型完整执行（发送、丢弃、交付） | 实例 |
| `ESXResp.es320` | ES320：跨协议响应转换与交付主定理 | ES250 的前提 |
| `ESXSync.rpc`、`ESXSync.canon_rpc` | ES321：编解码契约 `Sy`，在途帧的重放 | 契约 `sy_init`、`sy_step` |
| `ESXSync.CSync` | ES322：重放在途帧结束于与编码器状态相关的状态（不假设两端状态相等） | 同上 |
| `ESXSync.csync_init` | ES323：初始同步 | 同上 |
| `ESXSync.pframes_rpc`、`ESXSync.csync_sends` | ES324：发送保持同步 | 同上 |
| `ESXSync.csync_recv` | ES325、ES326：接收与解码保持同步；多流共享解码器，解码失败重置连接 | 同上 |
| `ESXSync.csync_lift`、`ESXSync.csync_step2` | ES327：重置、关闭、重开下的隔离，新一代从初始状态开始 | 同上 |
| `ESXSync.fold_items` | ES328：对计划的完整折叠就是转发响应序列的转换 | 接收端信息判定为 `info_st` |
| `ESXSyncWitness.hsy_step`、`ESXSyncWitness.hw_frames`、`ESXSyncWitness.hyr_sync` | ES329：一项动态表的有状态编解码；多流交错、连接重开、旧状态失步；联合模型实例 | 实例 |
| `ESXSync.es330`、`ESXSync.es330_main` | ES330：验证交付的消息是转发响应序列的转换并满足 `RespPreserved`；`Concl330` 加强 ES320 | ES250 的前提、契约、`info_st` |
| `ESXStream.zst`、`ESXStream.zstep`、`ESXStream.zguard`、`ESXStream.ZR` | ES331：流式前端与 ES240 双向执行的联合状态与步骤，前端步骤受守卫约束 | 定义 |
| `ESXStream.es332` | ES332：前端请求 ↔ 流键单射，流键是 ES240 的流并带原始提交 | ES300 的合同、ES330 的契约 |
| `ESXStream.es333` | ES333：前端验证的首部方法等于同一流上验证的方法，是该流的 `RequestMethod` | 同上、`HvC` |
| `ESXStream.es334`、`ESXStream.sstep_rfact` | ES334：前端正文是该流已收 DATA 的前缀 | 同上 |
| `ESXStream.es335`、`ESXStream.FinalSrc` | ES335：正常响应按已验证方法转换并满足 `RespPreserved`，来源请求经前端最终验证并被后端提交 | 同上、`info_st` |
| `ESXStream.es336`、`ESXStream.EarlySrc` | ES336：提前响应的转换与保持，来源请求唯一且在任何连接代上没有后端提交，不声称前端验证 | 同上 |
| `ESXStream.es337`、`ESXStream.zplan_some` | ES337：每个可达状态上编解码同步 `CSync` 成立 | 同上 |
| `ESXStream.es338_abort`、`ESXStream.es338_send`、`ESXStream.es338_fresh` | ES338：中止的流不再收到帧；只发往可投递、当前代、未中止的流；没有流的编码器为初始状态 | 同上 |
| `ESXStreamWitness.zw_early`、`ESXStreamWitness.zw_multi`、`ESXStreamWitness.zw_abort`、`ESXStreamWitness.zw_guards` | ES339：真实帧上的提前响应、两流交错、重置中止与守卫边界 | 实例 |
| `ESXStream.es340`、`ESXStream.es340_deliv`、`ESXStream.Deliv340` | ES340：联合不变量、前端的 ES300 结论与验证交付的分路保证 | 同上 |
| `ESE2E.Safe7`、`ESE2E.DelivSafe`、`ESE2E.EndToEndSafe` | ES341：两条路径共用的端到端谓词，七项性质共用同一个原始请求与回答 | 定义 |
| `ESE2E.es342_buffered`、`ESE2E.es342_streaming` | ES342：身份链，每一环单射；流式请求至多在一个后端位置 | 各路径的前提 |
| `ESE2E.es343`、`ESE2E.deliv_bidir` | ES343：正常响应的正向与反向对应，来源请求有后端提交 | 无 |
| `ESE2E.es344` | ES344：提前响应的对应，来源请求没有后端提交 | 无 |
| `ESE2E.es345`、`ESE2EBody.es345_body`、`ESE2EBody.inv235_body` | ES345：请求与响应语义保持；流式正常路径上正文完整相等，除非流的请求已变坏 | 各路径的前提 |
| `ESE2E.es346` | ES346：两条路径的共同保证（`EndToEndSafe`）与差异 | `E2EContracts` |
| `ESE2E.es347_once_buffered`、`ESE2E.es347_once_streaming`、`ESE2E.es347_abort_streaming`、`ESE2E.es347_send_buffered` | ES347：沿执行的至多一次、中止后不再发送、只发往可投递的当前代流 | 各路径的前提 |
| `ESE2EBridge.es348` | ES348：ES270 的同一组见证上 IP 结论、`xmap` 归属、IP 提交归属与每个延续上的 `EndToEndSafe` | ES270 的前提、`BridgeScope` |
| `ESE2EWitness.contracts`、`ESE2EWitness.es349`、`ESE2EWitness.es349_body` | ES349：一个实例上全部合同成立，五个场景非空，正常交付上完整正文相等 | 实例 |
| `ESE2E.es350_buffered`、`ESE2E.es350_streaming`、`ESE2E.es350` | ES350：一个合同记录下两条路径的每个可达状态满足 `EndToEndSafe` | `E2EContracts` |
| `ESE2EOnce.es_f01_buffered`、`ESE2EOnce.es_f01_streaming`、`ESE2EOnce.tr_once` | ES-F01：两条路径的任意执行在每个流上至多一次验证的最终交付 | 无 |
| `ESE2EWitness.es_f01_witness` | ES-F01：实例中交付计数达到一 | 实例 |
| `ESFinal.es_final`、`ESFinal.es_final_body` | ES-F03：ES v1.0 统一入口（ES350、ES-F01、正常路径完整正文） | `E2EContracts` |
