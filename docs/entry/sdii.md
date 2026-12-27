<!-- HTTP 语义完整性 SD-II：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1270 -->
- **HTTP 语义完整性 SD-II-A（SD201–SD210）：历史覆盖审查。** SD-II 要找一个在明确研究域内推出「没有语义失步」的安全性质；第一阶段只问需要保证什么。逐项审查 EVAL 冻结基准的 54 个单元（PH-46 响应头注入复审后重新纳入，PH-45、47、48 维持排除），研究范围内 47 个现象。分两层报告 SD 1.0 的覆盖。定义层面：15 个现象的违反事实推出 SD 违例，2 个（响应方向）部分推出，2 个已有反例，28 个未决。综合状态还要求忠实表示与充分证据：`COVERED` 为 0，17 个分帧类现象为 `CONDITIONAL`，这不表示 SD 1.0 识别不了经典请求走私。14 个 `GAP` 的安全违反都已确认，被违反的性质都在 SD 1.0 的定义范围之外（12 个请求语义，PH-11 请求上下文，PH-42 响应归属）；其中「SD 1.0 成立而违反发生」已逐案例确认的是 PH-11（`TwoHop.first_request_validation_bypass` 的执行）与 PH-42（`HIResp.r7_swapped`，限于抽象执行层），其余 12 个是候选。14 个未决。没有发现 SD 1.0 在请求边界上的缺陷。七个初始维度压缩为三个保留、一个候选：R1 边界（含单跳字节来源）、R3 端到端语义（协议转换作为它与 R1 的义务）、R7 响应归属，候选 R6 请求上下文独立性；端到端来源仍开放，生命周期暂列原因维度，保留成为安全义务的可能。没有提交、没有违反 SD 1.0、合法终止是三个不同的命题，分开登记。SC-III 的「最后一次读取可以提前结束」在已登记的材料中对应合法关闭，本轮不升级为安全要求。`RequestIntegrity` 对 R3 部分适用（取决于内容观察与策略，PAIR 实例不含头字段），不表达 R6、R7。HS 评审移交的两项观察局限（`HSObs.keep_yes_observation_artifact`、#619 的 `HSObl.hs_abnormal_end`）已登记，要求区分合法终止。没有新增定理，没有修改任何冻结数据。见 [`sd-ii-a-v1.md`](sd-ii-a-v1.md)。

<!-- entry results-main 1272 -->
- **HTTP 语义完整性 SD-II-B（SD211–SD220）：R3 与 R7 的候选规约。** 规范化函数、每个组件的步骤与授权、检查条件都固定在策略中，一个策略对它的全部执行负责（`HISem.Safe`）；各有解释的两个执行可以没有共同的策略（`HISem.policy_not_per_case`）。R3（消息语义完整性）要求视图对应、决定用组件自己的视图、决定保持有效；它不蕴含步骤守住授权（`HISem.r3_not_authorized`），所以候选性质是加上授权的 `HISem.R3plus`，未授权的方面因此在后续视图上不变（`HISem.r3plus_keeps`）。决定的保持有两个候选：严格版要求永久有效，有效版容许改写之后由有权的组件重新检查（`HISem.recheck_live_not_strict`），两者都不容许改写后不再检查（`HISem.sem_int_not_dec`）。`RequestIntegrity` 推不出决定的保持（`HISem.ri_not_r3`）。R7（响应归属）在客户端正确识别最终响应时等价于响应按请求次序发出（`HIResp.r7_iff_emits`），限一条 HTTP/1.1 连接。都是候选，不是冻结定义。见 [`sd-ii-b-v1.md`](sd-ii-b-v1.md)。

<!-- entry results-main 1274 -->
- **HTTP 语义完整性 SD-II-C（SD221–SD230）：R3 与 R7 作用于 HTTP 消息。** 固定的 HTTP 语义策略 `HIHttp.hnf` 给出方法、authority、路径、查询、逐字段名的值与内容的规范形式；目标部分是临时实现，只覆盖百分号编码的规范化（`%3F` 与 `?` 不等同，`HIHttp.pct_q_differs`），点路径段、默认端口、空路径、查询与 scheme 没有处理（`HITarget.coverage`），HF 的目标语义经接口 `HITarget.tsem` 替换，两跳定理对任意目标语义成立（`HITarget.twohop_r3sem_t`）。给定语义观察下的决定保持：前端写出满足 `qw_ok_ctl`、后端用任一 RFC 解析配置读取、恒等步骤时，后端读到的每个请求在这些方面都与前端写出的一致，只由这些方面决定、在写出视图上成立的条件在后端仍成立（`HIHttp.twohop_r3sem`、`HIHttp.twohop_front_safe`；检查记录是构造的，不说明实际访问控制）。授权要有依据：`HIAdmit.Admissible` 区分 RFC 要求、RFC 允许与部署声明，`Framed` 的步骤可以没有依据（`HIAdmit.framed_not_admissible`），同一字节的写方与读方之间没有任何授权（`HIAdmit.wire_differs`）。现有 R3 识别不了按第一个 Host 定键的决定（`HIAdmit.ph13_r3plus`），要加上识别目标的决定只读规范目标的候选要求（`HIAdmit.ph13_canon`）。响应方向证明的是视图前缀 `HIRespHttp.ResponseViewPrefix`，不是字节级 R1（`HIRespHttp.view_not_bytes`），`HIRespHttp.joint_r7` 的归属由构造给定。重新评价后，PH-10、24、29、30 不再依赖抽象参数，PH-13 至 PH-16 改为条件性判断。都是候选，不是冻结定义。见 [`sd-ii-c-v1.md`](sd-ii-c-v1.md)。

<!-- entry results-main 1276 -->
- **HTTP 语义完整性 SD-II-D（SD231–SD240）：HTTP/1.1 请求响应联合安全性质。** 一条连接上请求与响应的联合执行 `H1Joint.jexec` 记录各事件在两条字节流中的区间；实际归属由事件推出（响应的写出 → 产生它的读取 → 那次读取的请求），客户端归属由它的待响应队列算出。请求与响应方向的字节级 R1 都已证明（`H1Joint.req_spans`、`H1Joint.resp_spans`）：读出的区间恰好是前 $k$ 个写出的区间。R7 由 R1req、R1resp、后端按读取次序回答、前端识别最终响应推出（`H1Joint.r7_of_parts`），每一项都可单独不成立（`j_swapped`、`j_interim_as_final`、`j_extra_read`、`j_after_switch`）。第一版联合安全性质 `H1Joint.H1Integrity`（可接纳的策略、R1req、R1resp、$R3^+_{\mathrm{live}}$、R6、R7）：在合规执行域的每次运行上，传输层的条款都成立（`H1Joint.h1_transport`），`H1Integrity` 成立当且仅当前端的检查在它自己的视图上作出并覆盖后端读到的每个前端请求（`H1Joint.h1_integrity`；前端写出而后端未读到的请求不在其中），否则不成立（`H1Joint.h1_integrity_fails`）。中间响应与协议切换只在事件层。都是候选，不是冻结定义。见 [`sd-ii-d-v1.md`](sd-ii-d-v1.md)。

<!-- entry results-main 1278 -->
- **HTTP 语义完整性 SD-II-E（SD241–SD250）：SD 1.0 违反的独立安全意义。** 在内容观察层面定义独立保证 `SSOrigin.IsoSafe`（后端读出的请求观察序列是发出序列的前缀；不含请求身份与来源事件）。对任意后端，SD 1.0 违反的三种读法（`Hidden`、`Overread`、`DupRead`）各有一个不违反该保证的执行（`SSOrigin.hidden_safe`、`SSOrigin.overread_safe`、`SSOrigin.dupread_safe`）；在只约束读取器的条件 `ConsHonest` 下，SD 1.0 违反单向推出 `IsoSafe` 违反（`SSOrigin.cons_violation`），该条件有违反 SD 1.0 的非平凡实例（`SSOrigin.cons_nontrivial`）；`R1Exact` 不是该保证的必要条件（`SSOrigin.early_stop`）。SD250 已裁决：保留 SD 1.0 冻结定义，限制其安全解释，拆分组成性质。见 [`sd-ii-e-v1.md`](sd-ii-e-v1.md)。

<!-- entry results-main 1280 -->
- **HTTP 语义完整性 SD-II-F（SD251–SD260）：请求来源与处理授权。** 以字节的产生与消费定义读取的事件来源 `SFOrigin.OriginEv`：内容一致推不出来源一致（`SFOrigin.content_not_origin`），`ConsHonest` 下可以（`SFOrigin.cons_origin`）；事件来源推出 SD 1.0，对任意后端成立（`SFOrigin.origin_sd10`），所以每个 SD 1.0 违反都是事件来源违反，反方向不成立（`SFOrigin.sd10_not_origin`）；证明不用内容条件，单一来源加来源单射（`SFOrigin.ConsumptionOrigin`）恰好等价于 SD 1.0 加上没有空读取（`SFOrigin.consumption_iff`）。回答后关闭被判为来源混合（`SFOrigin.close_not_origin`）；PAIR 模型没有丢弃事件，处理与放弃改在 HS 的执行事件上陈述：被消费而未提交的字节都由显式的放弃事件计入（`SFDiscard.o_account`），被放弃的字节此后不进入任何提交区间（`SFDiscard.abandoned_stays`），HS-IV-C2 的见证上 `kpi` 判 SD 1.0 违反而已提交请求的来源成立（`SFDiscard.o_bad_compare`）。有效授权保证 `SFAuth.AuthSafe` 成立而 R6 不成立的运行（`SFAuth.auth_not_gated`）：当前 R6 会把满足授权要求的行为判为违反；只读路径的非平凡守卫下同样如此（`SFAuth.auth_control`）。SD260 已裁决：全局 `Gated` 不再作为通用安全要求的候选。见 [`sd-ii-f-v1.md`](sd-ii-f-v1.md)。

<!-- entry results-main 1282 -->
- **HTTP 语义完整性 SD-II-G（SD261–SD275，第二轮整改稿）：R3 违反的可靠性与决定有效性。** 全面语义一致性不是已建模检查的输入保持（`SGSem.DecPreserve`）的必要条件（`SGSem.sem_not_needed`），这不等于证明它对 HTTP 安全不必要。`DecPreserve` 比决定有效性强：检查输入改变而结果不变、基于最终处理对象的授权保证（`SGSem.AuthOK`）仍成立的 HTTP 视图见证（`SGSem.http_pct_kept`、`SGSem.rewrite_kept`）；固定身份守卫（`SGSem.Pinned`）下 `R3int` 使 `DecPreserve` 与 `R3dec_live` 等价（`SGSem.pinned_live_dec`），推出授权失效还需 `R3int`、守卫接受全部被授权对象、检查记录、有效被处理对象与相应授权义务等全部前提（`SGSem.pinned_auth_violation`）。`R3dec_live` 配合覆盖与守卫可靠推出 `AuthOK`（`SGSem.live_backed`、`SGSem.backed_auth`），在联合运行上推出 `SFAuth.AuthSafe`（`SGSem.live_authsafe`）；反方向不成立：覆盖完整、守卫可靠、`AuthOK` 成立而旧决定失效（`SGSem.backed_nontrivial`，视图见证）。见 [`sd-ii-g-v1.md`](sd-ii-g-v1.md)。

<!-- entry results-main 1284 -->
- **HTTP 语义完整性 SD-II-H（SD276–SD285，首轮整改稿）：哪个组件的授权使最终处理合法。** 继承 `SGSem.backed_nontrivial` 的否定结果（旧决定失效不推出最终授权失效）。策略给出组件的责任、限制与委托，区分独立授权 `SHAuth.AuthInd`、累积授权 `SHAuth.AuthCum` 与委托授权 `SHAuth.AuthDel`：同一执行在独立授权下合法、在累积授权下不合法、有委托时合法（`SHAuth.backed_three`）。把委托读作重新检查资格时 `R3dec_live` 推出委托授权（`SHAuth.live_deleg`），但 `p_renews` 不能表达逐对委托（`SHAuth.renews_coarser`）；累积授权下限制完备时旧决定失效即违规（`SHAuth.lost_cum_violation`）。责任为空时累积与委托授权平凡成立，需要责任覆盖 `SHAuth.RespCover`（`SHAuth.resp_empty`）；重新检查只在逐对委托下被授予时，`R3dec_live` 推出逐对委托授权且替代者实际检查（`SHAuth.live_deleg_pair`）。恒等传输的联合运行上 `R3int` 推出 `R3dec_live`（`SHAuth.h1_live`），正常对照 `SHAuth.auth_control_live`。见 [`sd-ii-h-v1.md`](sd-ii-h-v1.md)。

<!-- entry results-main 1286 -->
- **HTTP 语义完整性 SD-II-I（SD286–SD295，闭合）：授权结果与检查义务，R6 候选 v0.1。** 检查义务 `SIChk.CheckDuty`（策略指定的强制检查在每个被处理对象的路上都执行过）独立于授权结果：授权结果成立而强制检查未执行（`SIChk.result_without_checks`），遗漏强制检查即违反义务（`SIChk.duty_violation`）。联合运行 `u0` 上只要求前端检查时义务成立、要求后端重复时不成立（`SIChk.u0_one_check`、`SIChk.u0_no_repeat`）。R6 候选 v0.1 `SIChk.R6c`（责任覆盖 ∧ 路径内检查义务 ∧ 委托授权）在 `u0` 上成立（`SIChk.u0_r6c`）。原 R6 的全局 `Gated` 在一般执行上只单向推出检查义务（`SIChk.gated_duty`），在联合运行上与前端强制的义务等价（`SIChk.hx_gated_duty`）。必经检查 `SIChk.ThroughDuty` 与路径内检查分离（`SIChk.duty_not_through`）；三项违反事实各自推出对应组成部分不成立（`SIChk.missing_duty`、`SIChk.noresp_cover`、`SIChk.unauth_del`）。见 [`sd-ii-i-v1.md`](sd-ii-i-v1.md)。

<!-- entry results-main 1288 -->
- **HTTP 语义完整性 SD-II-J（SD296–SD305，闭合）：HTTP/1.1 联合安全候选 v0.1。** 联合候选 `SJJoint.SH1` 把 R1（`SJJoint.R1o`）、R3（`SJJoint.R3s`）、R6（`SIChk.R6c`）、R7（`H1Joint.R7j`）放在同一对事件层与视图层执行上，并要求对象绑定 `SJJoint.Bind`。四项都成立、两层形状一致而对象不一致时，被授权的对象与被归属响应的请求不同（`SJJoint.split_binding`，抽象见证）；一般执行上绑定只约束序号、来源与处理状态，不约束内容。联合运行上绑定对每次运行成立（`SJJoint.h1_bind`），两端视图就是运行中的写出与读取（`SJJoint.h1_views`），归给请求的响应是后端对同一被处理视图的回答（`SJJoint.h1_resp_view`），`SH1` 只可能因 `R3int` 或 `R6c` 失效（`SJJoint.sh1_h1`，两组件、一跳、恒等传输、按次序回答的执行域）；`u0` 满足 `SH1`（`SJJoint.sh1_u0`）。见 [`sd-ii-j-v1.md`](sd-ii-j-v1.md)。

<!-- entry results-main 1290 -->
- **HTTP 语义完整性 SD-II-K（SD306–SD320，闭合）：历史安全语义对应。** 在冻结的 47 个现象上，定义层面 SD 1.0 推出违反 15 个，`SJJoint.SH1` 推出 21 个（新增 PH-10、PH-24、PH-29、PH-30、PH-40、PH-42；其中 4 项有形式化见证，没有一项达到历史蕴含），Kettle 主论文来源的 24 个中分别为 11 个与 16 个。SH1 也把与语义失步无关的普通授权错误判为违反（`SJJoint.sh1_unchecked`、`SKHist.u2_unchecked`）。评审批准拆分：Desync 核心候选 `SKHist.DCore`（DCore v0.1 candidate，`SKHist.sh1_split`）保留全部 21 项直接覆盖，排除这两个对照（`SKHist.controls_core`），违反可靠性尚未独立成立；PH-11 单列为连接上下文安全。见 [`sd-ii-k-v1.md`](sd-ii-k-v1.md)。

<!-- entry results-main 1292 -->
- **HTTP 语义完整性 SD-II-L（SD321–SD330，闭合）：历史安全事实与 `DCore` 的严格对应。** 审查 SD-II-K 的四个形式化见证：都只证明结构相似，PH-40 的见证 `H1Joint.j_interim_as_final` 与来源报告的现象不对应，撤回为证据。建立了四类一般性数学蕴含：报文位置或响应次序的事件谓词，任何满足它的执行都违反 `DCore`（`SLHist.ph01_core`、`SLHist.ph09_core`、`SLHist.ph40_core`、`SLHist.ph42_core`），每类都有成员，任何联合运行都不满足它（`SLHist.ph01_not_h1` 等）。对应 5 个历史单元：PH-01、PH-09、PH-23、PH-40 在明确声明的历史事实表示下得到限定在边界层面的历史对应，PH-42 的逆序前提没有冻结证据支持，为条件性；直接使用 Kettle 历史事实的 2 个（PH-01、PH-23）。历史资料到数学表示的忠实性是经过审查的外部依据；没有完整证明任何历史漏洞的全部安全后果；PH-40 的敏感响应字段（CL-063）登记为未决需求 `ResponseSemanticProcessing`。见 [`sd-ii-l-v1.md`](sd-ii-l-v1.md)。

<!-- entry results-main 1294 -->
- **HTTP 语义完整性 SD-II-M（SD331–SD340，闭合）：`DCore` 违反的独立安全意义。** 逐条款审查命题 A（合法执行是否违反）与命题 B（违反是否推出独立事实）。五个条款都存在过度约束风险，已有抽象分离见证或策略、表示层面的论证，合法协议执行上的普遍误判尚未完整建立：`Authorized` 只涉及策略（`SMCore.unauth_core`、`SMCore.u2_unauth`），`Bind` 在忠实观察下按构造成立（`SMCore.bindp_faithful`），按 RFC 条款应当允许的提前响应后关闭的抽象记录违反 `R1o` 与 `R7j`（`SMCore.early_legit`），`R3sem` 分解为语义一致 `SMCore.R3keep` 与按声明改变（`SMCore.r3sem_char`）。DCore v0.2 主要候选是收紧形式 `SMCore.DCore02t`（结构性质 `SMCore.DCore02` 作为中间工具） 用 `SMCore.R1t`（读取非空，末次部分读取只在关闭时允许，`SMCore.early_close`）与按位置的归属 `SMCore.R7p`，执行域 `SMCore.Dom02` = `HIAdmit.Admissible` ∧ `Bindp`，不排除任何事件记录（`SMCore.dom02_any`、`SMCore.facts_in_dom`），联合运行满足它（`SMCore.dom02_h1`、`SMCore.core02t_h1`）。四项限定历史对应与 PH-42 的条件性对应全部保持（`SMCore.ph01_02t` 等），其余 16 项逐项登记。见 [`sd-ii-m-v1.md`](sd-ii-m-v1.md)。

<!-- entry results-main 1296 -->
- **HTTP 语义完整性 SD-II-N 第一轮（SD344–SD347，请求目标，第二次整改稿）：`R3keep` 的独立安全语义。** 两个方向都不成立：四种 URI 等价的改变违反 `R3keep`（`SNTarget.r3keep_not_violation`），`http` 改为 `https` 满足 `R3keep` 与 `R3sem` 而指向另一资源（`SNTarget.r3keep_not_guarantee`）。修订候选 `SNTarget.R3tc` = `SourceExists` ∧ `NonTargetKept` ∧ `TargetIntegrity`，目标身份复用 HF 的 `target_of`、`ident_of`（`SNTarget.hident`；身份可确定 `SNTarget.IdentT` 与协议合规 `SNTarget.Compliant` 分开，未判断的跳由 `SNTarget.TargetJudged` 标出），按方案、权威、路径、查询分别授权（`SNTarget.gT`）：首轮 `R3t` 授权过宽（`SNTarget.tgranted_too_wide`），`R3tc` 改正五个对照（`SNTarget.r3tc_fixes`），无授权组成部分沿链保持（`SNTarget.r3tc_chain`）。代理转发的一致性按方向由 `SNTarget.fwd_ok` 表达（`SNTarget.fwd_cases`）。`R3keep` 与 `R3tc` 互不蕴含（`SNTarget.keep_tc_apart`）。`R3tc` 是请求目标主候选，`R3t` 淘汰，`R3tdecl` 保留为辅助规约。历史覆盖基线不变。见 [`sd-ii-n-v1.md`](sd-ii-n-v1.md)。

<!-- entry results-main 1297 -->
- **HTTP 语义完整性 SD-II-N 第二轮（字段与消息内容）：`R3keep` 非目标部分的独立安全语义。** 字段含义取自 HF（列表字段按成员，其他字段逐字节，`SNField.FKeep`），内容取 HF 的 `ms_content`。`hnf` 两头都错：接收方合并两行违反 `R3keep` 而含义不变（`SNField.combine_misjudged`），引号字符串内空白改变满足 `R3keep` 而值已改变（`SNField.quote_missed`）；HF 自己的合法代理转发对一切 Proxy 可接纳策略都违反 `R3keep`（`SNField.fwd_misjudged`）。候选 `SNField.R3h` 按角色区分要保持的字段，线路一跳上包括分帧字段（`SNField.wire_te`），与 `R3keep` 互不蕴含（`SNField.keep_h_apart`）。评审整改：只比较列表成员会把 Accept-Encoding 的缺失与空值看成相同，而 RFC 9110 §12.5.3 给两者不同含义（`SNField.ae_missed`），修订后的 `FKeep` 对这类字段另外比较是否存在，正常的多行合并仍被接受（`SNField.ae_combine`）。`SNField.content_decision`、`SNField.field_decision` 只是观察可区分性；对预先定义的内容编码协商决定，`R3h` 保持它（`SNField.ae_hop`），字段差异不一定改变它（`SNField.ae_dup`），没有证明安全授权失效。代理重新生成的字段在代理一跳上不比较（`SNField.regen_unchecked`）。给 HS：`SNField.fwdreq_keeps`、`SNField.ae_hop`。见 [`sd-ii-n-v2.md`](sd-ii-n-v2.md)。

<!-- entry results-main 1298 -->
- **HTTP 语义完整性 SD-II-N 第三轮（消息来源、提前终止与响应归属）：`R1p`、`R1t`、`R7p` 能否区分正常中断与真正的失步。** 在良构记录（`SNSource.WFrec`：顺序读写、无空消息、不读未写出的字节）上，`R1p` 的违反恰好是读起点落在写内部（`SLHist.StartInside`）或读跨过写的起点（`SNSource.Straddles`）（`SNSource.r1p_boundary`、`SNSource.boundary_r1p`）；其余违反是记录良构问题（`SNSource.empty_spurious` 等）。这是消息边界完整性的违反，尚不是安全授权失效。读方处在 `Reading` 只是允许继续读，随时可以停下（`SNConn.halt_anywhere`）：只有后续读确实从写内部开始，失步才已发生，`R1p` 准确描述这一点；读方站在写方消息内部只是一个位置事实，与已发生的失步不同（`SNConn.unsafe_not_yet`），是否存在 HF 允许的失步延续没有证明；`SNSource.R1d` 归档为实验候选。HF 的拒绝可以不消费字节（`SNConn.refuse_unconsumed`；从 `HFServerConn.sfresh` 出发的连接运行见 `SNConn.srun_refuse_unconsumed`，拒绝、等待、排出见 `SNConn.srun_refuse_wait_drain`），“每个条目一个非空消费区间”表示不了它（`SNConn.no_span_for`），响应按日志条目归属（`SNConn.answer_by_entry`），所以处理记录与消费区间需要分开表示；用户已批准在 SD-II-O 中修改 DCore 的底层事件表示。HF 的 `HFSeq.entry` 中的 Idled 条目不处理请求而产生 408，`R7p` 的修订须容纳它（义务 O-N3-5）。在 `WF` 下，两侧 `R1p`、`H1Joint.ServerOrder` 与 `H1Joint.ClientFinal` 推出 `R7p`（`SNSource.r7p_of_parts`），反之不然（`SNConn.final_differs_ok`）；把临时响应当作最终响应导致错误交付（`SNSource.interim_misread`）。见 [`sd-ii-n-v3.md`](sd-ii-n-v3.md)。

<!-- entry results-main 1299 -->
- **HTTP 语义完整性 SD-II-O 第一轮（HF 正式执行上的事件表示）：处理记录与消费区间分开，直接取自 HF 的运行。** 服务器连接的每一步按前后状态打上事件标签（`SOEvent.lab`），带标签的运行与 HF 的运行等价（`SOEvent.trun_srun`、`SOEvent.srun_trun`）；处理记录就是日志（`SOEvent.procs_log`）。`Took` 消费请求自己的字节（`SOEvent.took_span`），`Refused` 不消费或当场越过整条消息（`SOEvent.refused_span`），排出不作记录且总在拒绝之后（`SOEvent.pass_span`），Idled 条目不消费（`SOEvent.idled_span`）。每条记录恰好一个消息区间，读方记录良构在 HF 的每次运行上是定理（`SOEvent.minv_run`、`SOEvent.msgs_wf`）。边界候选 `SOEvent.R1e` 在流水线、拒绝后排出、提前响应后关闭、空闲 408 四类正式对照上都不误判（`SOCtl.pipeline_joint`、`SOCtl.ctl_drain`、`SOCtl.ctl_early`、`SOCtl.ctl_idle`；流水线与空闲是整条连接的运行，另两条是服务器连接的运行）。四项历史边界事实经嵌入在数学上保持，不需要额外前提（`SOEvent.r1e_hist`）。响应按日志顺序（`SOEvent.answers_seq`）。在当前候选下，408 交叉不违反 `R1e` 与中间归属候选 `ExceptionAttrib`，违反来源种类性质 `RequestAttrib`（`SOCtl.idle_judged`）；请求级 408 不是连接级例外（`SOCtl.ctl_408_request`、`SOCtl.kind_not_status`）。`ExceptionAttrib` 只按同编号的值比较，看不出实例交换，`R7p` 能看出（`SOCtl.exception_values`、`SOCtl.swap_r7p`）。见 [`sd-ii-o-v1.md`](sd-ii-o-v1.md)。


<!-- entry results-main 1299 -->
- **HTTP 语义完整性 SD-II-O 第二轮第一部分（写方记录与响应实例来源）：一个请求拿到的是为它产生的那个响应实例，不只是一个与它相等的值。** 写方区间取自客户端的正式发送记录，存在且唯一，每个区间是对应请求的字节（`SOWrite.client_wspans`、`SOWrite.wspans_unique`、`SOWrite.wspans_octets`）；已登记、已决定、已写出三者分开（`SOWrite.decided_written`、`SOWrite.registered_unwritten`、`SOWrite.written_undelivered`）；任意整条连接运行上完整的 `SNSource.WFrec` 是 HF 的定理（`SOWrite.wfrec_run`）。整条连接的带标签运行给出客户端按时间顺序的每条响应记录与它解析的字节（`SORead.STRun`、`SORead.recs`）；记在请求 i 名下、第 i 组已完整的每条响应，都解析自服务器为第 i 条日志条目写出的那组文本内部（`SORead.inst_source`、`SORead.inst_entry`）。读取顺序正常、只交换所记请求的错配，值匹配看不出，按来源的候选 `SORead.InstAttrib`（响应组起点绑定为前面各组的文本之后）看得出，HF 排除它（`SORead.owner_swap`、`SORead.swap_values`、`SORead.inst_attrib`）；候选本身的三条回归是 `SORead.pipeline_inst`、`SORead.swap_not_inst`、`SORead.idle_inst`。移植到 HF #690 之后，客户端可读的组是 `HFServerConn.vgroups`：记在提前组名下的响应，来源是客户端在该位置发送的请求与服务器提前写出的响应，不要求日志条目，请求尚无、之后才有或永远没有 `Took` 都覆盖（`SORead.inst_early`）；两种来源合为候选 `SORead.InstAttribV`（`SORead.inst_attrib_v`）；`W_early` 在事件标签中是独立的 `EvEarly`，不再是 `EvQuiet`（`SOEvent.lab_early`、`SOEarly.early_event`、`SOEarly.early_close_event`）。产生者与所记请求编号错配时 `SORead.InstSrc` 不成立（`SOHist.misattributed_inst`、`SOHist.producer_mismatch_inst`），这是结构定理，没有表示 PH-42 的读取顺序，PH-42 维持条件性对应。见 [`sd-ii-o-v2.md`](sd-ii-o-v2.md)。

<!-- entry results-main 1299 -->
- **HTTP 语义完整性 SD-II-O 第二轮第二部分第一批（组内单条响应的来源）：响应组的来源正确，不等于组内每条响应的来源正确。** 在 HS 的宽松客户端交叉运行上，服务器唯一的组是连接自己的 408，它的内容是一条 200 的文本；客户端把这条 200 记在自己的请求下，记录的字节在第 0 组文本之内，组级候选 `SORead.InstAttribV` 成立（`SOResp.lax_inst_v`）。按单条响应的候选 `SOResp.InstAttribR` 要求记录恰好是组内某一条响应的文本（`SOResp.Piece`），在这条运行上不成立（`SOResp.lax_not_r`），并蕴含组级包含（`SOResp.attrib_r_v`）；它是 HF 的定理：每条客户端仍在读取的带标签运行上，完整组下的每条记录恰好是该组一条响应的文本（`SOResp.inst_attrib_r`、`SOResp.recs_p`、`SOResp.wrote_piece`）；实例交换不满足它（`SOResp.swap_not_r`）。第二批（#713 首轮评审）：加强候选 `SOResp.InstAttribRV` 让每个完整组的文本、来源和组内每条记录共享同一组见证，并绑定到客户端在该位置登记的请求；它蕴含完整的 `InstAttribV`（`SOResp.rv_v`）和 `InstAttribR`（`SOResp.rv_r`），并在相同范围内是 HF 的定理（`SOResp.inst_attrib_rv`）。组内第 $n$ 条记录是第 $n$ 条响应的文本，记录数等于组长（`SOResp.recs_at`、`SOResp.inst_piece`、`SOResp.piece_det`、`SOResp.piece_order`）；重复记录与组内交换满足 `InstAttribR` 而不满足加强候选（`SOResp.dup_not_rv`、`SOResp.eswap_not_rv`），先 100 后最终响应通过（`SOResp.expect_rv`）。`SOResp.last_read_final` 保留请求、位置与区间，是关于最终响应的结论；第一批称它为 PH-40 位置形式的说法已撤回，PH-40 的事实基础仍是 `SLHist.OneOverTwo`，在加强候选的同一组见证下，组内一条记录不能覆盖两条响应的文本（`SOResp.rv_one_over_two`，第三批按 F116 去掉了空见证），跨组与历史谓词的对应未建立。O-O2-3：`SOResp.body_agrees_rv` 用 HS #711 的 `HSIdle.BodyAgrees` 替代 `Framings`；Idled 组的方法转换已由 `HSIdle.idle_group_client` 接入（`SOResp.idle_wrote_body`、`SOResp.crossing0_wrote_body`）；去掉 `Steady` 还缺已消费字节的分解、非 `Steady` 运行的记录与已回答组区间的 `Steady` 依赖。成立的协议定理范围是 `STRun ∧ BodyAgrees ∧ reads`，只约束完整组。见 [`sd-ii-o-v3.md`](sd-ii-o-v3.md)。
- **HTTP 语义完整性 SD-II-O 第三轮（O-O2-3）：响应归属不需要 `Steady`。** 主要安全保证 `SONs.local_obligations_rv`：对每条带标签运行 `SONs.KTRun`（每步客户端不丢弃无主输入，`HSIdle.Keeps`），若服务器分帧与登记请求在 `no_body` 上一致（`HSIdle.BodyAgrees`，显式前提，HS #714 说明它不能普遍推出）且客户端仍在读取，则其记录在完整组上满足 `SOResp.InstAttribRV`，不需要 `Steady`；`SONs.jrunk_rv` 是无标签执行上的存在性推论。依据：已消费字节的分解在 `JRunK` 上成立（`SONs.jrunk_xinv`），组来源取自服务器的写出记录（`SONs.group_src`）。HS274 同时违反 `Steady` 与 `Keeps`：旧证明用 `Steady` 排除它，新证明用 `Keeps` 排除它。两项前提目前只有充分性证明，对 RV 的必要性与“RV 违反必伴随 `Keeps` 违反”尚未证明。见 [`sd-ii-o-v4.md`](sd-ii-o-v4.md)。
- **HTTP 语义完整性 SD-II-O-FINAL：DCore v0.3 候选条款。** 对同一条 HF 联合运行 `(k, s)`，候选为请求来源 `SOWrite.JR1e`、消息语义 `R3h`（经执行到观察的映射 α）与响应归属 `SOResp.InstAttribRV` 的合取，三者取自同一次运行的服务器事件轨迹与联合标签；执行域只要求 HF 联合运行，`Keeps`、`BodyAgrees` 定位为协议义务，只出现在 `SONs.local_obligations_rv` 等协议定理中，`reads` 与完整组是观察限制。未完成组、以关闭结束的组和客户端关闭后的状态不作判断（O-O2-1 边界）。`SOFour.rv_violation_drift`：在不预设 `Keeps` 的带标签运行 `SOFour.JTr` 上，RV 违反时不可能所有客户端步骤都不漂移。没有阻塞 RC 的遗留项。见 [`sd-ii-o-final.md`](sd-ii-o-final.md)。
- **SD-II-RC-A：DCore v0.3 的 Rocq 定义。** `RCCore.DCore03 cx P u = CReq ∧ CSem ∧ CResp` 作用于一条统一执行 `RCCore.UTr`（每步标明动作的一端），最终状态、服务器轨迹、联合标签与安全观察 α 都是同一个 `u` 的函数（`RCCore.utr_jtr`、`RCCore.utr_trun`、`RCCore.utr_jrun`、`RCCore.jrun_utr`）。谓词先在观察 `RCCore.obs` 上定义；违反 `RCCore.Viol03` 是任何已确定的条款失败（目标按消息判断，完整组的失败不受未完成组影响），完全可判断还要求区间证据唯一、所有目标身份可确定、未完成组没有记录，否则记为缺口 `RCCore.Gap03`；策略由 `RCCore.polc` 固定为两组件（F125–F128，回归在 `theories/RCReg.v`）。正常见证 `RCWit.rc_normal`（两个流水线 GET，全部可判断且成立）与违反见证 `RCWit.rc_violation`（HS274 的运行，只有响应归属失败，客户端不遵守 `Should`）都在 HF 联合运行上。观察层形式 `RCCore.ODCore` 供实现与历史事实直接评价；`RCCore.dcore_obs` 只是 HF 投影一致性，外部事实的忠实对应需另行建立。见 [`sd-ii-rc-a.md`](sd-ii-rc-a.md)。
- **SD-II-RC-B：DCore v0.3 的回归与冻结。** 历史回归的目标改为 $F_h \Rightarrow$ `RCCore.OViol`。外部区间证据须唯一并与登记请求一一对应（`RCCore.SpansOK`，F129）；证据缺失或冲突时，请求来源和依赖来源的语义条款不产生违反，也不能判为安全，响应归属的确定违反仍然有效（`RCCore.no_spans_no_req`、`RCReg.reg_conflict`）。21 个单元逐项迁移：PH-01、PH-09/23 的事件谓词直接构成 `OViol`（`RCB.ph01_03`、`RCB.ph09_03`），16 个定义层面单元由 `RCB.boundary_03` 与 `RCB.method_differs_03`、`RCB.content_differs_03`、`RCB.wire_field_differs_03` 覆盖。PH-40 的严格对应撤回：它的历史事实是读到连接关闭，落在 `RespScope` 之外，登记为缺口；`RCB.ph40_03` 只是 `RespScope` 内组内覆盖的排除（F131）。PH-42 的旧条件性证据保留，`OViol` 形式未迁移（F132）。v0.3 的统计是严格 3、条件性 0、定义层面 16（v0.2 为 4、1、16）。跨组响应边界已由 `CResp` 覆盖，不增加第四条款（`RCB.cross_group_03`）；请求条款相对其他条款的独立性未建立（F133）。steady 且分帧一致的正常运行不产生响应违反（`RCB.steady_no_resp_viol`）。DCore v0.3 由此冻结，下一阶段是 SD-II-P-I。见 [`sd-ii-rc-b.md`](sd-ii-rc-b.md)。
- **SD-II-P-I：冻结的 DCore v0.3 对 Kettle 24 个现象的评价。** 锚点是冻结提交 `1915812`（#722），不修改任何定义，统计 $F_h \Rightarrow$ `RCCore.OViol`，来源事实逐来源区分。严格 2 项（PH-01 `RCB.ph01_03`；PH-23 `RCB.ph09_03`，只在降级后的后端连接上）。定义层面 14 项：请求边界 `RCB.boundary_03`，降级后端连接上的方法、内容、字段差异，以及 PH-39。PH-39 只依据 Kettle 2021 的 F-033，由 `RCB.cross_group_03` 推出，带三项观察假设；Kettle 2025 的 F-098 没有确认已完成的记录。未解释 8 项：PH-40 的 Kettle 2025 事实 F-100 属于响应字段处理语义，CRLF2026 的 F-119 属于关闭定界观察；PH-27 是协议转换步骤；PH-02 证据未决；PH-12、PH-25、PH-26、PH-28 后果未定；PH-11 是连接上下文授权，按范围裁决不纳入核心。每类违反都给出了反方向的已知结论（`SNSource.r1p_boundary`、`SNField.content_decision`、`SNField.field_decision`、`SOResp.rv_one_over_two`）。覆盖数量与 v0.1 相同（16），组成与证据基础不同。见 [`sd-ii-p-i.md`](sd-ii-p-i.md)。
- **SD-II-P-II：冻结的 DCore v0.3 对其余 23 个现象的评价。** 锚点仍是 `1915812`，定义修改暂停。严格 1 项（PH-09，CRLF2026，`RCB.ph09_03`），定义层面 3 项（PH-04、PH-07、PH-18，`RCB.boundary_03`），PH-42 未迁移。缺口 8 项：规范化 PH-13 至 PH-16（两方字节与视图相同，`CSem` 成立）；应用解释 PH-17、PH-53（冻结的策略固定为 `HIHttp.hnf`，v0.1 的外部参数位置不存在）；单连接之外的 PH-31、PH-38。证据未决 7 项，后果未定 3 项。47 项累计：严格 3、定义层面 17、未迁移 1、缺口 10、证据未决 8、后果未定 7、核心范围外 1。v0.1 推出 21 项，v0.3 推出 20 项。见 [`sd-ii-p-ii.md`](sd-ii-p-ii.md)。
- **SD-II-P-III：冻结候选 DCore v0.3 的 47 项汇总评价。** 三版本逐项比较：推出违反的单元 SD 1.0 为 15 项，v0.2 为 21 项，v0.3 为 20 项。v0.3 相对 SD 1.0 新增 PH-10、PH-24、PH-29、PH-30、PH-39，没有丢失，新增全在 Kettle 子集（其余来源仍是 4/23）。相对 v0.2 失去 PH-40（证据要求更严格、观察范围）与 PH-42（未迁移），新增 PH-39。17 个只到定义层面的单元中，8 项（PH-03、04、05、07、18，以及限后端连接的 PH-19、20、21）已有直接适用的一般定理 `RCB.ph01_03`，只缺事实表示的审查；其余受历史材料或事实谓词限制。五类未解释语义（目标规范化、响应生命周期、响应字段处理、协议转换与多跳、应用解释与连接上下文）给出了是否属于核心与是否值得修改候选的建议，没有实施。见 [`sd-ii-p-iii.md`](sd-ii-p-iii.md)。
- **SD-II-Q-I：请求边界单元的严格历史对应。** 冻结的 DCore v0.3 不变，逐项审查 PH-03、04、05、07、18、19、20、21、06 的 $F_h \Rightarrow P_h$，第二步复用 `RCB.ph01_03`（`StartInside`）与 `RCB.boundary_03`（`Straddles`）。`SpansOK` 作为明确声明的表示假设被接受；未经确认的写出、读取或读取完成不能作为表示假设。严格 3 项：PH-05、PH-18，以及限后端连接的 PH-19。条件性 6 项：PH-03 与 PH-07（检查设备 FW-1 的解析视图不等于写方边界，第二次评审维持条件性；PH-03 的 Kettle 事实是假想例子与拼接描述）、PH-04（尾部字段的写方分帧）、PH-20 与 PH-21（后续读取位置是推断）、PH-06（需要提前响应手段，读取完成没有直接陈述）。一般事件谓词非空由 `QHist.start_inside_inhabited`、`QHist.straddles_inhabited` 证明，`QHist.req_straddles` 经 `RCB.boundary_03` 构成违反；单元事实到谓词是人工审查，没有具体历史执行的完整见证。47 项中严格对应由 3 项变为 6 项，Kettle 子集中的严格单元与由 Kettle 自身事实支持的严格单元都由 2 项变为 4 项，相对 SD 1.0 新增的严格对应仍为 0。见 [`sd-ii-q-i.md`](sd-ii-q-i.md)。
- **SD-II-Q-II：语义、响应与超时单元的严格历史对应。** 冻结的 DCore v0.3 不变，审查 PH-24、10、30、29、39、08、32、33，经第二次评审 8 项都是条件性，没有新增严格对应。PH-24：F-035、F-036 确认两方内容起点不同、内部字段在后端成为内容，但 `RCB.content_differs_03` 需要的内容字节不等没有冻结依据（F150）。PH-39：F-033 确认响应超读与跨边界交付，但 `RCB.cross_group_03` 需要的完整组、归属记录与 `RespScope` 不能由部分交付推出（F149）。PH-10、29、30 的事实只有机制或能力陈述；PH-08、32、33 缺下一次读取的事件依据（PH-33 的攻击成功不确定读取起点）。F-232 的登记陈述超出引文，只按引文使用。非空成员 `QHist2.content_inhabited`、`QHist2.method_inhabited`、`QHist2.cross_group_inhabited`、`QHist2.resp_cross` 只说明一般谓词非空。SD-II-Q 结束时严格对应 6 项、条件性 14 项，由 Kettle 自身事实支持的严格对应 4 项，相对 SD 1.0 新增的严格对应 0 项。历史事实描述的消息角色与边界分歧，v0.3 需要通过内容值不等或完整观察状态间接表达，这一问题移交 SD-II-R。见 [`sd-ii-q-ii.md`](sd-ii-q-ii.md)。
- **SD-II-R 第一轮：通信一致性的最小候选。** DCore v0.3 保留为冻结的比较基线，不再作为 SD 2.0 的默认候选。47 项按冲突所在的协议对象与 HTTP 的职责重新分类：协议层 Desync 且事实充分 20 项（工作集合 $\mathcal H_{\mathrm{proto}}$，不冻结；PH-02、04 的事实只是单个组件的机制陈述，经第二次评审移出），协议层但事实不足 14 项，跨层 5 项（PH-14、15、16、38、53），应用或策略 4 项（PH-11、12、17、46），无法分类 4 项（PH-25、26、27、31）。候选 `RHcc.HCC`：存在合法的逻辑通信历史，与写方、读方各自记录的区间、解释、回答关系与归属记录相容；裁决 `HSafe`、`HViol`、`HGap` 两两互斥（`RHcc.verdicts_disjoint`）。单连接上 `RHcc.hcc_local` 证明它等价于请求对齐、语义一致、响应归属三条局部性质，历史由观察唯一确定；`StartInside`、`Straddles`、`TwoInOne` 都推出违反。其他组件（如透明防火墙）的消息划分也作为观察（`RHcc.HCCx`）：两种划分冲突即违反，不需要该组件是写方（`RHcc.parse_start_inside`、`RHcc.parse_two_in_one`）；每方一条消息而解释不同即违反，与两方区间无关（`RHcc.one_message_differs`）。`theories/RHccEx.v` 的 26 个见证覆盖九个代表性现象、HF 的流水线运行（`RHccEx.pipe_safe`）与关闭、408、100 Continue、拒绝、提前响应、授权改写等正常行为，以及虚构请求、虚构响应、缺少区间证据等过弱检查。表达增益来自观察的选择，不来自存在量词；按四类重新判断，旧定义确实不能表达的只有 PH-13 与 PH-40 的以关闭为界的跨组变体，PH-22 由 `RCB.boundary_03` 已能表达，PH-54 是未完成的潜在增益，没有一项获得严格对应。按 SD-II-Q 交叉评审第四节检验 PH-03、07、24、33、39（等级都仍是条件性）：候选不再需要 FW-1 的写方角色（PH-03、07）、内容字节不等（PH-24，`RHccEx.v_role`）、组完成与 `RespScope`（PH-39，`RHccEx.v_cross_partial`），但不减少 PH-33 对下一次读取的依赖，PH-39 仍需响应组边界；代理转换在单连接上不能容纳。第二次评审整改（F152–F157）：响应归属改为按响应实例的 `RHccI.HCCI`（重复、颠倒、重叠的记录是不良构的观察 `IIll`，两条响应被合并是违反 `IViol`，第一版 `RHcc.HCC` 都接受，`RHccIEx.old_accepts`）；观察良构 `RHccI.ObsWF` 与候选分开；写方区间已知时 `RHccI.hcci_local` 给出局部等价，`RHccI.resp_conflict` 把违反化为具体请求上的响应实例冲突；额外组件的划分只在是协议或安全决定且作用于同一段字节时进入统一判定（`RHccI.HCCIx`，PH-03 从缺口变为违反，`RHccIEx.ph03_x`）；PH-40 的冻结事实只支持以关闭为界的跨组变体（`RHccIEx.v_100_close_cross`）；正常行为改用 SD-II-N 的 `SNTarget.fwd_ok` 与 HF 的 `HFProxy.FwdReq`（`RHccIEx.n_norm`、`RHccIEx.n_fwd`），PH-13 由同一原始 Host 字段的两种选择规则得出（`RHccIEx.v_host_raw`）。HCC 不冻结。裁决：值得继续，第二轮在两跳上检验共同历史是否多于各跳局部性质加转发关联。见 [`sd-ii-r-v1.md`](sd-ii-r-v1.md)。
- **SD-II-R 第二轮：两跳上的共同通信历史。** 一个代理读若干客户端连接、写一条上游连接；除各跳观察外，代理记录自己的转发（客户端请求作为哪个上游请求转发）与回传（为客户端请求写出的响应回传哪个上游请求的响应），这是它作为中间组件的职责（RFC 9110 §3.7、§7.6）。两跳共同历史 `RHop2.HCC2`：每一跳一份逻辑历史、各跳相容、转发关联在历史上成立。结果 B：每一跳写方已知时，`RHop2.hcc2_local` 证明它恰好等价于逐跳的 `RHccI.HCCI` 加转发关联 `RHop2.FwdC`（转发的值满足事先固定的 `fwdok`，每个上游请求恰好来自一个客户端请求，只沿转发关系回传）。逐跳一致不足以保证联合一致（`RHop2Ex.v2_swap`）。`RHop2.hcc2_e2e` 给出端到端保证：回传给客户端请求的响应由源站为从它转发、并被源站读到的上游请求写出；F-026（每个用户收到上一个用户请求的响应）是这一保证的失败，而每个用户的连接都一致（`RHop2Ex.f026`）。正常行为：按序转发、HF 的 `HFProxy.FwdReq` 作为转发关系、缓存命中、提前终止（`RHop2Ex.n2_pipe`、`RHop2Ex.n2_fwd_hf`、`RHop2Ex.n2_cache`、`RHop2Ex.n2_early`）。没有回传记录时回传错位被接受（`RHop2Ex.n2_swap_unrecorded`），所以转发关系必须是观察。建议最终定义写成逐跳 `HCCI` 加 `FwdC` 的合取，共同历史作为安全解释；HCC 不冻结，没有新增严格对应。见 [`sd-ii-r-v2.md`](sd-ii-r-v2.md)。
- **SD-II-R 第三轮：候选收敛与历史检验。** 单连接、额外解析组件与两跳用同一组四种裁决 `RHop3.Safe3`、`RHop3.Viol3`、`RHop3.Gap3`、`RHop3.Ill3`，两两互斥，单连接是特例（`RHop3.single_verdicts`）。代理的记录与完整性声明进入裁决：回传来源未知是缺口（`RHop3Ex.t_unknown`），转发记录缺失且未声明完整也是缺口（`RHop3Ex.t_unfwd`），完整记录中的错配不论回传记录是否完整都是违反（`RHop3Ex.t_partial`），声明完整而缺来源是不良构的观察。端到端保证 `RHop3.e2e3` 从客户端实际取得的响应出发，按位置对应上游响应实例；上游写方已知时源站处理过来源请求（`RHop3.e2e3_proc`）。响应内容确实来自那条上游响应是代理回传记录本身的含义，由 IV 证明。重试、共享获取、代理自己的重新验证、本地错误、部分转发后的提前作答都判为安全，第二轮的转发唯一性从核心中去掉。请求边界定理直接迁移到 `HCCI`（`RHop3.hcci_no_start_inside`、`RHop3.hcci_no_two_in_one`），观察良构时到达统一裁决（`RHop3.single_start_inside_viol`）。DCore v0.3 的六项严格对应在局部事件谓词层面都保持，没有新增；到统一裁决还缺观察良构的表示义务。两个已知缺陷：裁决依赖记录的解释粒度（`RHop3Ex.coarse_safe`），回传计数误判合法丢弃 1xx 的代理（`RHop3Ex.t_drop_1xx`）。建议继续以这个候选为基础，冻结前先修正这两项。见 [`sd-ii-r-v3.md`](sd-ii-r-v3.md)。
- **SD-II-R 第四轮：候选修正。** 解释域固定为核心通信观察 `RHop4.cview`（方法、选定的目标身份、字段名称、内容起点，各分量可选），比较只在两边都有记录时进行；安全裁决要求每一跳的解释都完整（`RHop4.core_safe_full`），所以第三轮 `coarse_safe` 的情形现在是缺口（`RHop4Ex.t_coarse`）。回传改为逐实例登记（`RHop4.Cons4`）：不合并、不重复、保序、不静默丢弃，代理自己要求的 100 可以省略（RFC 9110 §15.2，`RHop4Ex.t_own_100`），最终响应不能省略（`RHop4Ex.t_omit_final`）；丢弃只在回传记录声明完整、事务已经结束（`RHop4.Ended`）时判断，尚未回传是正常执行前缀（`RHop4Ex.t_pending`），记录不完整时缺少的回传是缺口（`RHop4Ex.t_partial_relay`）。代理记录的悬空引用是不良构的观察（`RHop4.fq_dangling_conn`、`RHop4.fo_and_fq`）。连接级 408 与在途请求的竞态（`HFMultiEx.idle_crosses`）在 `RResolve.HCCIR` 上判为安全（`RResolve.idle_safe`）：区分响应为哪个请求生成与它终止了哪个待决请求，要求服务器已决定结束、此前的请求都已回答、状态码唯一且已知为 408；HS274、普通 200、区间不一致、服务器已读取、流水线中仍待回答的请求都仍是违反，状态缺失是缺口。`core_safe_full` 只说明必需分量都已提供，不说明它们的语义充分（R-III-1 记为 PARTIAL）；目标身份尚未固定为 scheme、authority、path、query（R-IV-9）。PH-54 第一次有具体见证（`RHop4Ex.ph54_c`）。还不具备冻结条件：408 例外未并入两跳，响应观察只有状态码，字段只比较名称。见 [`sd-ii-r-v4.md`](sd-ii-r-v4.md)。
- **SD-II-R 第五轮：统一候选整合。** 第四轮的两跳候选、单连接 408 例外与核心观察合成一个候选。`RHop5` 把终止决定与连接级状态码并入逐跳判断（`RHop5.HCCIxR`）：回传来源对普通上游响应仍要求 `Proc`，只有连接级实例免去，所以源站对空闲连接的 408 可以终止代理的在途事务（`RHop5Ex.t_up408`），而源站从未读取的请求的普通响应仍是违反（`RHop5Ex.v_up_plain`）；408 例外还要求此前每个请求已取得最终响应（F175，RFC 9112 §9.2）：只取得 100 时例外不适用（`RResolve.v_pipe_100`），最终性未知是缺口（`RResolve.g_pipe_final`）；没有连接级响应时裁决与第四轮相同（`RHop5.lift_verdicts`）。`RResp5` 是响应观察：状态码、关联请求方法、中间或最终、内容边界、连接结束，同一连接上必须一致，回传保留状态码、角色与方法（`RResp5Ex.v_bnd`、`RResp5Ex.v_role`）。`RField5` 按 SD-II-N 比较字段值、内容与 Trailer，回传必须保持 HF 的端到端字段，替代第四轮只比名字的分量和固定逐跳名单（`RField5.combine_same`、`RField5.quote_differs`、`RField5.fixed_list_misjudged`、`RField5.value_change_missed`）。`RCore5` 把目标身份固定为 HF 的 origin、路径与查询（`RCore5.scheme_kept`）。`RPrefix5` 证明按序记录的前缀上发现的违反不被后续记录消除（`RPrefix5.cprefix_viol`），提前响应安全而把请求余下部分当新请求读是违反（`RPrefix5.early_desync`）。PH-01、PH-09、PH-23 第一次从 SD-II-L 的历史事件表示一直推到统一裁决的 Viol（`RHist5.ph23_viol5`、`RHist5.ph01_viol5`），F-026 的后果单独陈述（`RHist5.ph23_consequence`）。所有层在同一具体观察上实例化（`RInteg5.i_safe`、`RInteg5.i_value`、`RInteg5.i_status`）；`idle_crosses` 在整合候选上安全，HS274 违反，PH-39 由一般定理得出违反（`RFreeze5.idle5`、`RFreeze5.hs274_5`、`RFreeze5.ph39_5`）；终止状态只有一处表示（`RResp5.EndWF`），连接级实例只能是终止作用的 408（`RHop5.conn_inst_resolves`），未完成读取的区间非空（`RResp5.IpOK`）。SD-II-R-FINAL（F176–F181）把候选收为唯一的正式入口 `HCCv1`（`HCCv1.Observation`、`HCCv1.WF`、`HCCv1.Complete`、`HCCv1.Consistent`，四种裁决 `HCCv1.Safe`、`HCCv1.Viol`、`HCCv1.Gap`、`HCCv1.Ill` 两两互斥，`HCCv1.verdicts_disjoint`），视图、方法与终止的提取都已固定：同一组件对同一响应只记一个状态码（`HCCv1.StatWF`），请求内容起点恢复为视图分量（PH-24，`HCCv1Ex.v_ph24`），代理自己加上 `Expect: 100-continue` 并省略 100 只在它自己作出这一决定时安全（`HCCv1Ex.n_own100`、`HCCv1Ex.v_expect_unowned`），目标身份不可确定时是缺口（`HCCv1Ex.g_target`）；流水线、合法字段处理、`idle_crosses` 安全，HS274、PH-24、PH-39、PH-23、PH-01 违反，状态码缺失是缺口、同一组件的状态码矛盾是 Ill，都在 `HCCv1` 上证明（`HCCv1Ex`）。用户最终验收批准冻结 HCC v1，入口 `HCCv1`，SD-II-R 闭合；下一阶段是在冻结的 HCC v1 上验证历史解释能力（SD-II-S）。见 [`sd-ii-r-v5.md`](sd-ii-r-v5.md)。
- **SD-II-S 第一轮：冻结的 HCC v1 的历史解释能力。** HCC v1 冻结于 #762 的合并提交（定义与审核提交相同，登记核对候选文件不变）。PH-24 成为 HCC v1 第一项严格的非请求边界历史对应（用户批准，限降级后的 HTTP/1.1 一跳）：前后端都认为只有一个请求，却对内容起点判断不同（F-035），在任何良构观察上推出 `HCCv1.Viol`（`SHist1.ph24`）。PH-13 的目标选择（`SHist1.ph13`）、PH-39 的 HEAD 响应超读（`SHist1.ph39`，408 例外不能吸收，`SHist1.over_not_hccixr`）、PH-40 的中间响应冲突（同区间边界冲突或跨组读取，`SHist1.ph40_conflict`）为条件对应（复审 F187、F188）。PH-23 的 F-026 区分代理自身错配（`SHist1.f026`）与上游失步造成的响应队列错位（`SHist1Ex.f026_upstream`，转发与回传记录一致而后端读出三个请求），仍是条件对应。每项都有非空实例与针对性的正常对照（`SHist1Ex.c24`、`SHist1Ex.c13`、`SHist1Ex.c39`、`SHist1Ex.c40`、`SHist1Ex.c026`）。见 [`sd-ii-s1.md`](sd-ii-s1.md)。
- **SD-II-S 第二轮：工作集合全部 20 个单元在 HCC v1 上，严格对应增至 8 项。** CL.0 类事实（PH-05、PH-18）直接写在 HCC v1 的观察上：读方的下一次读取从写方的内容起点开始（`SHist2.BodyAsNext`、`SHist2.body_next`，读方为代理时用客户端一跳 `SHist2.body_next_client`）；PH-19 是读方提前结束请求、从截断处另起请求（`SHist2.EarlyCut`、`SHist2.early_cut`）；PH-10 是同一请求两方字段列表不同（`SHist2.FieldSplit`、`SHist2.field_split`，H-V 可见性分歧）。用户复审批准这四项为严格对应（PH-18 限进入 Pingora 的一跳，PH-19 限降级后的一跳，PH-10 限字段可见性分歧，都限已形成完整读取的实例）。PH-10 是继 PH-24 之后 HCC v1 第二项严格的非请求边界对应；严格对应为 PH-01、05、09、10、18、19、23、24。PH-03、PH-07 的防火墙划分进入上游组件观察（`SHist2.component_split`），只剩组件职责一个前提；PH-54 用固定目标身份表示（`SHist2.ph54`）；PH-33 的 Varnish 与 Apache 实例分开登记；PH-06、PH-22、PH-20、PH-21、PH-32 为条件对应。固定身份接受空主机的 `http`、`https` 目标（`SHist2Ex.empty_host`、`SHist2Ex.empty_host_https`），HF 已有拒绝义务（`HFResource.HttpUri`）但没有传到身份构造，已登记，HCC v1 未改。见 [`sd-ii-s2.md`](sd-ii-s2.md)。
- **SD-II-S 第三轮：进行中的读取与响应记录跨界。** 读方的一次读取，无论完成还是仍在进行，起点落在写出的请求内部或越过写出的起点，都是违反（`SHist3.starts_inside`、`SHist3.crosses`）；写方的一条响应记录越过读方某个响应实例的起点也是违反，不要求此前的响应都正确对应（`SHist3.cross_record`，PH-39 的 `SHist3.ph39_next`）。评审批准 PH-22、PH-39、PH-40（仅跨组变体）、PH-14（路径混淆，`SHist3Ex.ph14_inhabited`）、PH-08 为严格，PH-05、PH-19 的严格范围扩大到后续请求未读完的实例；PH-13 的来源图 2 补录为 F-269、F-270（`evidence/sd-ii-s/supplement.json`，冻结证据不变）后恢复严格；PH-33 保留条件性。严格对应：DCore v0.3 P 阶段 3 项、Q 阶段 6 项，HCC v1 S-II 8 项、S-III 13 项、补录 PH-13 后 14 项（Kettle 24 中 9 项，非请求边界 6 项）。目标视图的实际裁决（F196）：`qok` 比较整个目标视图，两方视图不同即违反（`SHist3.tview_split`）；一方有确定身份、另一方无身份时判 Viol 而非 Gap（`SHist3Ex.f196_det_undet`），双方是同一个无身份视图时判 Gap（`SHist3Ex.f196_undet_same`），HCC v1 对未知目标可能过强（S3-5）。见 [`sd-ii-s3.md`](sd-ii-s3.md)。
- **SD-II-S-FINAL：回归基准与是否修订 HCC v1。** 未知目标的实际裁决查清：同一身份、类别不同也判 Viol（`SFinal.class_split`），在 HCC v1 的记录方式下两方目标视图不同必然两方读法不同（`SFinal.needs_parse_split`），只比较已确定身份的分析用比较保留全部目标事实（`SFinal.target_split_not_tok_u`）。报告给出 20 个工作单元的最终裁决（严格 12、条件 8，每项条件对应都归因）、Kettle 24 项逐项说明（严格 9、条件 8、不能排除 7）、47 项三候选同口径比较（SD 1.0 推出 15，DCore v0.3 Q 阶段严格 6，HCC v1 严格 14），正常对照、已证明的过强判定与仍需独立依据的潜在误判，以及 HS、IV 引用 HCC v1 的正式说明（Safe 推出历史事实不成立所需的忠实性与适用范围前提；¬Viol 不要求目标身份已确定）；计数由 `scripts/check-sd-ii-sfinal.py` 从 47 项表重算。建议不修订冻结的 HCC v1，已知缺陷在 SD-II-T 的候选中处理。见 [`sd-ii-sfinal.md`](sd-ii-sfinal.md)。
- **SD-II-T 第一轮：跨版本候选 HCC-X0 的首轮实际裁决。** 响应归属按每条消息的关联键比较（HTTP/1.1 是位置，HTTP/2、HTTP/3 是流身份），不比较键之间的次序。HF 的 HTTP/2 执行中，两条流按请求顺序完成、逆序完成都判 Safe（`XRun.h2_inorder`、`XRun.h2_reverse`）；同一执行按完成次序归属判 Viol（`XRun.h2_order_proxy`）。HTTP/3 同一连接的两个事务（两个端点的 QPACK 日志构成 `HFH3Audit.completed_set`，`XH3J.two_rows`）判 Safe（`XRun.h3_joint`），错误归属判 Viol（`XRun.h3_swapped`）。HF 的 HTTP/1.1 流水线完整执行用服务器自己的记录判 Safe（`XRun.h1_pipeline`），第二个请求未获回答判 Gap（`XRun.h1_unanswered`）。合法的提前响应与 103 中间响应判 Safe（`XH2.early_safe`、`XH2.interim_safe`）；流取消有记录时判 Safe，没有记录时判 Gap。目标只在两方身份都已确定时比较，已知与未知目标并存判 Gap（`XCand.known_unknown_gap`）。目标身份用请求自己的 `:scheme` 构造，缺失时不补成 http（`XRun.h2_https`、`XRun.scheme_viol`、`XRun.scheme_missing`）。评审整改确认的表达缺口：内容相同的两条响应交换归属后观察不变，HCC-X0 判 Safe（`XInst.x0_instance_gap`、`XRun.h2_same_proxy`），提前响应后终止与仍在进行得到同一观察（`XRun.x0_lifecycle_gap`），留给 T-II；HTTP/2 的服务器一侧仍由客户端一侧镜像（T1-5）。按完成次序归属的 Viol 是 HCC-X0 上的裁决，不是冻结 HCC v1 上的反例。HCC v1 不改。见 [`sd-ii-t1.md`](sd-ii-t1.md)。
- **SD-II-T 第二轮：HCC-X1，消息实例、生命周期与观察来源。** 每条消息分开记录写方生成的实例及其事务、读方实际取得的实例（交付证据）与取得位置、读方的归属、双方的内容视图（`XOne.Misattr`、`XOne.Changed`）；实例身份是结构化的（流, 序号），没有碰撞，也不限每条流的实例数（`XOneH2.rw_nodup`）。HCC-X0 无法区分的相同内容响应互换，在 HCC-X1 上有交付证据时判 Viol、存在相容实例而没有证据时判 Gap（`XOneEx.x0_collapse`、`XOneEx.m_same_bad`、`XOneEx.m_same_nosrc`）；内容改变与错误归属分开（`XOne.misattr_changed_apart`）。每个方向带两侧记录完整性：写方记录完整时读方取得未写出的实例判 Viol，记录不确定完整时判 Gap（`XOneEx.f_unwritten`、`XOneEx.f_untraced`）。重复记录判 Ill，重复交付、两条最终响应、没有请求的响应判 Viol，连接级响应合法（`XOneEx.f_dup_record`、`XOneEx.f_dup_take`、`XOneEx.f_extra_final`、`XOneEx.f_orphan`、`XOneEx.f_conn`）。生命周期每侧每方向记录，提前响应后重置判 Safe，请求仍在发送时只是截至当前一致（`XOneH2.h2_early`、`XOneH2.h2_early_open`），请求未取得即取消在服务器读记录完整时判 Safe（`XOneH2.h2_cancel_unread`）。来源标签不是独立性的证明：同一份记录只改标签裁决就变（`XOneH2.label_decides`），HTTP/2 正常实例的 Safe 以补全假设为前提，只有两侧都来自 HF 的 HTTP/1.1 是无条件安全（`XOne.SafeHF`、`XOneH13.h1_pipeline`）；HTTP/3 的字段节取自两个接收端日志，内容与完成证据取自事务行（`XOneH13.h3_joint`、`XOneH13.h3_fields_only`）。记录完整性也约束孤立响应与抽取：记录不确定完整时孤立响应判 Gap（`XOneEx.f_orphan_srv_open`），H3 日志中有流而事务行缺失时不登记完整（`XOneH13.h3_row_dropped`）。记录真实时，归属冲突恰好是取得了为另一事务生成的实例（`XOne.misattr_means`），无冲突的方向满足单方向的来源与归属一致（`XOne.consistent_history`）。四类裁决互斥（`XOne.verdicts_disjoint`）。字节区间类机制、408 例外与两跳转发不在 HCC-X1 中。HCC v1 不改。见 [`sd-ii-t2.md`](sd-ii-t2.md)。
- **SD-II-T 第三轮 A：H1 字节区间接入 HCC-X1（HCC-X1 的 H1 实例），历史解释能力回归。** 一次取得是哪条写出的消息由字节区间决定（`XOneH1B.srcof`），区间对上时由 HCC-X1 原有的归属与内容冲突判断，对不上且写方记录完整时由 H1 专门的边界条款判 Viol（`XOneH1B.Boundary`、`XOneH1B.boundary_needs_record`）；部分读取非空、不得早于此前读取的终点，任一方向有部分读取都不完成（`XOneH1B.Overlap`、`XOneH1B.partial_not_safe`）；组件划分冲突保留为 H1 条款（`XOneH1B.CompConflict`）；连接级 408 被取得并归给在途请求，只在 HCC v1 的 `Resolves0`、`StatOK`、`FinalOK` 对应的条件下、且客户端视图与写出的 408 相容时不是冲突，例外只覆盖归属差异（`XOneH1B.Res408`、`XOneH1B.res408_view`、`XOneH1B.conn_misattr_viol`；关闭、正文、字段冲突仍判 Viol，`XOneH1Ex.h1b_idle_close`、`XOneH1Ex.h1b_idle_body`、`XOneH1Ex.h1b_idle_field`）。视图是 HCC-X1 `view1` 的各分量（可以未知）加 H1 定界证据（`XOneH1B.hok_v1`）。冻结的 `HCCv1.Viol` 不是输入：HCC v1 的观察只提供区间与视图（`XOneH1Hist.alpha`）。HCC v1 历史推导所用的每个谓词都在 HCC-X1 上给出违反（`XOneH1Hist.x_ph01`、`XOneH1Hist.x_ph23`、`XOneH1Hist.x_starts_inside`、`XOneH1Hist.x_body_next`、`XOneH1Hist.x_early_cut`、`XOneH1Hist.x_crosses`、`XOneH1Hist.x_cross_record`、`XOneH1Hist.x_ph39_next`、`XOneH1Hist.x_role_split`、`XOneH1Hist.x_target_split`、`XOneH1Hist.x_field_split`、`XOneH1Hist.x_component_split`），14 项严格对应逐项保持，工作集合仍是严格 12 项、条件 8 项。正常流水线、正常关闭与两种连接级 408 判 Safe，其中流水线与空闲 408 也在 HF 执行上（`XOneH1Ex.h1b_pipeline`、`XOneH1Ex.h1b_close`、`XOneH1Ex.h1b_idle`、`XOneH1Ex.h1b_408`、`XOneH1Ex.h1b_hf_pipeline`、`XOneH1Ex.h1b_hf_idle`）；HS274 的区间错位形态与同区间正文不同判 Viol（`XOneH1Ex.h1b_hs274`、`XOneH1Ex.h1b_body`）；指定的提前响应见证判 Gap（`XOneH1Ex.h1b_early`）；在已验证的观察上 PH-54 的已知与未知目标由 Viol 变为 Gap（`XOneH1Ex.h1b_det_undet`）。只搬运违反，HCC v1 的 Safe 没有搬过来；HF 执行的抽取用规范序列化长度作区间，边界条款在 HF 执行上未被检验；两跳转发属 T-III-B。见 [`sd-ii-t3a.md`](sd-ii-t3a.md)。
- **SD-II-T 第三轮 B：跨协议转发与端到端共同通信历史（两跳 HCC-X1）。** 两跳观测由两跳各自的 HCC-X1 实例判断，加上代理自己的记录：请求转发关联、自发请求、逐实例响应来源、接管 100-continue 的依据、取得而未回传的上游响应的处置（`XTwo.two`、`XTwo.x1p`、`XTwo.h1p`、`XTwo.Disposed`）；端到端冲突分为一跳失步、协议转换改变语义、代理事务关联错误三类（`XTwo.tconflict_kinds`），记录缺失不当作不存在（`XTwo.assoc_needs_record`），未接管的期望删除与处置未知的上游最终响应只使观测不完成（`XTwo.expect_open_gap`、`XTwo.undisposed_gap`）。端到端 Safe 蕴含两跳 Safe（`XTwo.tsafe_hops`），反向不成立：两跳都 Safe、响应内容相同而端到端 Viol 的对照在 H1→H1、H2→H1、H2→H3 上机检（`XTwoEx.t72_h11_assoc`、`XTwoEx.t73_h21_assoc`、`XTwoEx.t71_h23_assoc`），其客户端含义是为一个交换取得了源站为另一交换写出的响应（`XTwo.assoc_delivered`、`XTwoEx.t73_delivered`）。六类组合都有构造的 Safe 实例（`XTwoEx.t66_h11_safe`、`XTwoEx.t67_h22_safe`、`XTwoEx.t68_h33_safe`、`XTwoEx.t69_h21_safe`、`XTwoEx.t70_h31_safe`、`XTwoEx.t71_h23_safe`），流重置与取消不误判（`XTwoEx.t75_h23_lifecycle`）。在 HF 降级转换的请求计算与指定的代理记录下，PH-19 形态的请求两跳都无冲突而判 Viol（`XTwoHF.t76_ph19_h2`；HTTP/3 为相同机制的实例 `XTwoHF.t76_ph19_h3`），其中转换冲突只依赖转换本身、孤儿请求依赖代理记录（`XTwoHF.ph19_convq_any`、`XTwoHF.ph19_orphan_needs`）；内容起点不同的 CONNECT 情形判后端失步（`XTwoHF.t77_ph24_ws`）；PH-23 的跨流响应后果为构造的条件性实例（`XTwoHF.t78_ph23_chain`、`XTwoHF.t78_f026`）。IV740 的逐实例混合来源、`Expect` 有条件转换与上游响应处置有对应实例（`XTwo.Handled`、`XTwoEx.t79_local_relayed`、`XTwoEx.t79_local_103`、`XTwoEx.t79_replaced`、`XTwoEx.t79_twice`）。冻结的严格历史对应不变，新增范围都是条件性的；代理记录是外部证据，HF 降级没有响应。见 [`sd-ii-t3b.md`](sd-ii-t3b.md)。
- **SD-II-T-FINAL：T 阶段收尾，HCC-X v0.1 冻结为跨版本统一安全研究候选。** 候选由 HCC-X1、它的 H1 实例与两跳观测组成，定义固定在 #823 的提交 `2494446529067c4531731587461e05545a0016df`，冻结于 #827 合入 main 的提交 `f94a0e329adf4595ac8254fbb1c59d8b49d56b9b`，登记 `evidence/sd-ii-t/hccx-v01.json` 核对五个候选文件不变（`scripts/check-sd-ii-tfinal.py`）。锚点集中在 `XFinal`：端到端 Safe 蕴含两跳 Safe（`XFinal.end_to_end_hops`），反向在跨版本上不成立且只由关联冲突造成（`XFinal.hops_not_end_to_end`、`XFinal.hops_not_end_to_end_delivery`），六类组合都有 Safe 实例（`XFinal.six_combinations`），PH-19 的转换冲突只需要 HF 的转换与一条转发关联（`XFinal.translation_conflict`），记录缺失使观测不完成（`XFinal.missing_prevents_complete`），无冲突时才是 Gap、有冲突时仍是 Viol（`XFinal.missing_gap`、`XFinal.conflict_viol`）。最终评审整改发现：两个事务合法共享一次上游获取被判 Viol（`XFinal.shared_fetch_viol`），登记为表达限制，HCC-X v0.1 不宣称为通用 HTTP 代理安全定义。G1–G10 中八项达到、G6 与 G7 部分达到；严格历史对应仍为 14 项；报告列出 H2 客户端 → 代理 → H1 源站 → 回程这条执行需要提供的证据字段与冻结后各分支的职责。HCC v1 继续作为 HS、IV 的正式 H1 研究目标。见 [`sd-ii-t-final.md`](sd-ii-t-final.md)。

<!-- entry roadmap-done 2070 -->
| HTTP 语义完整性 SD-II-A（SD201–SD210） | 交叉评审有条件通过，SDII-F01–F05 已整改，待复核：研究范围与 PH-45–48 复审、54 个单元的历史清单与交叉引用、逐案例安全要求、SD 1.0 覆盖状态（定义层面与综合状态分开）与未覆盖原因、缺口的证据等级、已有增强性质、正常行为的自由度、安全要求汇总、观察局限、跨分支依赖；`make check-sd-ii` | [`sd-ii-a-v1.md`](sd-ii-a-v1.md) |

<!-- entry roadmap-done 2072 -->
| HTTP 语义完整性 SD-II-B（SD211–SD220） | 交叉评审有条件通过，SDII-F06–F10 已整改并经复核批准合入，有效版 $R3^+_{\mathrm{live}}$ 选为 SD 2.0 后续研究的主要候选：R3-T、R3-F、R3-B 的规范依据，R3 与 R7 的候选规约及基础证明，与 `RequestIntegrity` 的差异，逐单元适用性；`make check-sd-ii-b` | [`sd-ii-b-v1.md`](sd-ii-b-v1.md) |

<!-- entry roadmap-done 2074 -->
| HTTP 语义完整性 SD-II-C（SD221–SD230） | 交叉评审有条件通过，SDII-F11–F16 已整改，待复核：固定的 HTTP 语义策略及其覆盖范围与替换接口，R3-T、R3-F 在解析出的请求上，策略的可接纳性，规范目标语义的候选要求，合法改写与重新检查，响应视图前缀与给定构造下的响应归属（SD228、SD229 部分完成），重新评价；`make check-sd-ii-c` | [`sd-ii-c-v1.md`](sd-ii-c-v1.md) |

<!-- entry roadmap-done 2076 -->
| HTTP 语义完整性 SD-II-D（SD231–SD240） | 评审有条件通过，SDII-F17–F24 已整改（R1Exact 与 SD 1.0 的关系、R6 的量化范围、存在性见证与检查记录的索引、协议与策略拆分；初版执行域为空的错误已修正），保留为联合安全性质候选，不作为首页核心结论：HTTP/1.1 联合事件类型，请求与响应的来源关系，字节级的响应 R1，客户端队列与归属，中间响应、关闭与协议切换（事件层），由事件推出归属的 R7，固定策略的 $R3^+_{\mathrm{live}}$ 与 R6，`H1Integrity` 的定义与在合规执行域上的等价定理；`make check-sd-ii-d` | [`sd-ii-d-v1.md`](sd-ii-d-v1.md) |

<!-- entry roadmap-done 2078 -->
| HTTP 语义完整性 SD-II-E（SD241–SD250） | 评审有条件通过，SD250（限制并拆分 SD 1.0）已批准，SDII-F25–F29 已整改：SD 1.0 已有可靠性结论的审查，独立来源保证 `OriginSafe`、`UniqueSafe`、`IsoSafe`，三种违反读法的无条件反例与 `ConsHonest` 下的可靠性定理，观察对判定的影响，`R1Exact` 过强的见证，正常行为对照，SD 1.0 的裁决（限制并拆分，已批准） | `theories/SSOrigin.v`、[`sd-ii-e-v1.md`](sd-ii-e-v1.md)、`evidence/sd-ii-e/` |

<!-- entry roadmap-done 2080 -->
| HTTP 语义完整性 SD-II-F（SD251–SD260） | 完成（待最终复核）：事件来源 `OriginEv`、命题 D 的反例与条件性结论、`OriginEv` ⇒ SD 1.0、`ConsumptionOrigin` 的刻画、HS 上的处理与放弃（SD256 的 A、B）、消费与处理的区分、有效授权 `AuthSafe`、命题 E 的反例；SD256、SD260 完成 | `theories/SFOrigin.v`、`theories/SFAuth.v`、[`sd-ii-f-v1.md`](sd-ii-f-v1.md)、`evidence/sd-ii-f/` |

<!-- entry roadmap-done 2082 -->
| HTTP 语义完整性 SD-II-G（SD261–SD275） | 第二轮整改稿：检查输入保持 `DecPreserve`、授权保证 `AuthOK`；命题 G 限定在已建模检查上的反例；情形 A/B/C 的 HTTP 视图见证；固定身份守卫（`Pinned`）下的条件性等价；`R3dec_live` 与 `AuthSafe` 的关系 | `theories/SGSem.v`、[`sd-ii-g-v1.md`](sd-ii-g-v1.md)、`evidence/sd-ii-g/` |

<!-- entry roadmap-done 2084 -->
| HTTP 语义完整性 SD-II-H（SD276–SD285） | 首轮整改稿：独立、累积、委托三种授权关系；责任覆盖；逐对委托下的可靠性；`backed_nontrivial` 在三种关系下的重新评价；`p_renews` 与逐对委托；累积与委托授权下旧决定失效即违规的条件；合法重新授权；联合运行上 `R3int` 推出 `R3dec_live`、`AuthSafe` 推出累积授权 | `theories/SHAuth.v`、[`sd-ii-h-v1.md`](sd-ii-h-v1.md)、`evidence/sd-ii-h/` |

<!-- entry roadmap-done 2086 -->
| HTTP 语义完整性 SD-II-I（SD286–SD295） | 闭合：检查义务 `CheckDuty` 与授权结果的分离；路径内与必经检查；违反事实；`Covered`、`Backed`、`AuthDelChk`、`AuthChk2` 的保证；来源良构；R6 候选 `R6c` 及其在联合运行上的正常对照 | `theories/SIChk.v`、[`sd-ii-i-v1.md`](sd-ii-i-v1.md)、`evidence/sd-ii-i/` |

<!-- entry roadmap-done 2088 -->
| HTTP 语义完整性 SD-II-J（SD296–SD305） | 闭合：联合候选 `SH1`（SD305 裁决为 v0.1）与对象绑定 `Bind`（表示一致与对象一致）；从被处理对象出发的保证；四项成立而对象不一致的见证；联合运行上的绑定、响应与被处理视图的对应；`u0` 上的成立性与违反 | `theories/SJJoint.v`、[`sd-ii-j-v1.md`](sd-ii-j-v1.md)、`evidence/sd-ii-j/` |

<!-- entry roadmap-done 2090 -->
| HTTP 语义完整性 SD-II-K（SD306–SD320） | 闭合：证据分层（定义层、形式化见证、历史蕴含）与定义覆盖缺口；Kettle 公开研究与历史单元的对应；SD 1.0 与 SH1 的逐单元覆盖；不足的分类；流水线、首请求校验、普通漏检三个联合运行对照；Desync 核心候选 `DCore` | `theories/SKHist.v`、[`sd-ii-k-v1.md`](sd-ii-k-v1.md)、`evidence/sd-ii-k/` |

<!-- entry roadmap-done 2092 -->
| HTTP 语义完整性 SD-II-L（SD321–SD330） | 对应要求（事实谓词、表示约定、非空、正常运行）；四个形式化见证的五问审查；四类一般性数学蕴含与五个单元的历史对应（四项限定范围、一项条件性）；可信基础；后果方向；缺失按证据、语义、定义、对应、证明分类；三层统计 | `theories/SLHist.v`、[`sd-ii-l-v1.md`](sd-ii-l-v1.md)、`evidence/sd-ii-l/` |

<!-- entry roadmap-done 2094 -->
| HTTP 语义完整性 SD-II-M（SD331–SD340） | 闭合：`DCore` 各条款的命题 A、命题 B；精确消费、消费来源、提交来源与终止的区分；`Authorized`、`Bind` 移入执行域前提；执行域非空；DCore v0.2 候选与历史对应回归、21 项逐项登记 | `theories/SMCore.v`、[`sd-ii-m-v1.md`](sd-ii-m-v1.md)、`evidence/sd-ii-m/` |

<!-- entry roadmap-done 2096 -->
| HTTP 语义完整性 SD-II-N（SD344–SD347，第一轮） | 请求目标：`R3keep` 违反可靠性与保证两个方向的反例；按组成部分授权的候选 `R3tc`（HF 目标身份、定义域、三部分拆分）；转发一致性 `fwd_ok`；`R3tdecl` 为辅助规约 | `theories/SNTarget.v`、[`sd-ii-n-v1.md`](sd-ii-n-v1.md)、`evidence/sd-ii-n/` |

<!-- entry roadmap-done 2097 -->
| HTTP 语义完整性 SD-II-N（第二轮，字段与内容） | 字段含义取自 HF，按角色要保持的字段，候选 `R3h`；`R3keep` 在字段方向的误判与漏判；字段缺失与空值；差异与一个预先定义决定的联系 | `theories/SNField.v`、[`sd-ii-n-v2.md`](sd-ii-n-v2.md)、`evidence/sd-ii-n/fields.json` |

<!-- entry roadmap-done 2098 -->
| HTTP 语义完整性 SD-II-N（第三轮，来源与提前终止） | 良构记录上 `R1p` 的边界刻画；已发生的失步与读方位置事实的区分，`R1d` 归档为实验候选；HF 拒绝与消费区间；`R7p` 由服务器顺序与客户端最终性推出 | `theories/SNSource.v`、`theories/SNConn.v`、[`sd-ii-n-v3.md`](sd-ii-n-v3.md)、`evidence/sd-ii-n/source.json` |

<!-- entry roadmap-done 2099 -->
| HTTP 语义完整性 SD-II-O（第一轮，事件表示） | 处理记录、消费区间、消息区间、响应记录分开，取自 HF 运行；各条目的消费；边界候选 `R1e`；四类正式对照；408 交叉的判断 | `theories/SOEvent.v`、`theories/SOCtl.v`、[`sd-ii-o-v1.md`](sd-ii-o-v1.md)、`evidence/sd-ii-o/events.json` |


<!-- entry roadmap-done 2099 -->
| HTTP 语义完整性 SD-II-O（第二轮第一部分，写方记录与响应实例来源） | 写方区间取自客户端记录；已登记、已决定、已写出；完整 `WFrec`；每条响应记录的字节来源；按来源的归属候选；提前组的来源与 `EvEarly` | `theories/SOWrite.v`、`theories/SORead.v`、`theories/SOEarly.v`、[`sd-ii-o-v2.md`](sd-ii-o-v2.md)、`evidence/sd-ii-o/round2.json` |

<!-- entry roadmap-done 2099 -->
| HTTP 语义完整性 SD-II-O（第二轮第二部分第一、二批，组内单条响应） | 组级候选接受从另一条响应内容中解析出的响应；按单条响应的候选 `InstAttribR`、共享见证的加强候选 `InstAttribRV` 及其 HF 定理；组内记录与响应一一按序对应；去掉 `Steady` 的审查与缺口 | `theories/SOResp.v`、[`sd-ii-o-v3.md`](sd-ii-o-v3.md)、`evidence/sd-ii-o/round2b.json` |
| HTTP 语义完整性 SD-II-O（第三轮，O-O2-3） | `InstAttribRV` 在 `KTRun ∧ BodyAgrees ∧ reads` 的所有带标签运行上成立，不需要 `Steady`；前提的必要性未证明 | `theories/SONs.v`、[`sd-ii-o-v4.md`](sd-ii-o-v4.md)、`evidence/sd-ii-o/round3.json` |
| HTTP 语义完整性 SD-II-O-FINAL | DCore v0.3 候选：同一执行上的 `JR1e ∧ R3h ∧ InstAttribRV`；RV 违反蕴含漂移步骤的双重否定存在 | `theories/SOFour.v`、[`sd-ii-o-final.md`](sd-ii-o-final.md)、`evidence/sd-ii-o/final.json` |
| SD-II-RC-A | `DCore03` 在同一统一执行上的定义、违反与三种裁决；正常与违反见证均为 HF 联合运行 | `theories/RCCore.v`、`theories/RCWit.v`、`theories/RCReg.v`、[`sd-ii-rc-a.md`](sd-ii-rc-a.md)、`evidence/sd-ii-rc/rc-a.json` |
| SD-II-RC-B | DCore v0.3 冻结：F129 区间证据唯一性；21 个单元按 $F_h \Rightarrow OViol$ 回归（严格 3、条件性 0、定义层面 16；PH-40 缺口，PH-42 未迁移）；跨组边界不加第四条款；正常对照 | `theories/RCB.v`、`theories/RCReg.v`、[`sd-ii-rc-b.md`](sd-ii-rc-b.md)、`evidence/sd-ii-rc/rc-b.json` |
| SD-II-P-I | 冻结的 DCore v0.3 对 Kettle 24 项的逐项判定：严格 2、定义层面 14、缺口 2、证据未决 1、后果未定 4、核心范围外 1；逐来源事实、反方向安全含义 | [`sd-ii-p-i.md`](sd-ii-p-i.md)、`evidence/sd-ii-p/kettle24.json` |
| SD-II-P-II | 冻结的 DCore v0.3 对其余 23 项的判定：严格 1、定义层面 3、未迁移 1、缺口 8、证据未决 7、后果未定 3；47 项累计 | [`sd-ii-p-ii.md`](sd-ii-p-ii.md)、`evidence/sd-ii-p/rest23.json` |
| SD-II-P-III | 冻结候选 47 项的三版本比较、版本变化解释、17 个定义层面单元的严格对应审查、五类方向建议 | [`sd-ii-p-iii.md`](sd-ii-p-iii.md)、`evidence/sd-ii-p/summary47.json` |
| SD-II-Q-I | 九个请求边界单元的事实表示审查：严格 3（PH-05、18、19）、条件性 6（PH-03、04、06、07、20、21，PH-03、07 经第二次评审维持）；单元级与来源级 Kettle 统计分开；请求事件谓词的非空性 | `theories/QHist.v`、[`sd-ii-q-i.md`](sd-ii-q-i.md)、`evidence/sd-ii-q/q1.json` |
| SD-II-Q-II | 八个单元的事实表示审查：经第二次评审全部条件性；SD-II-Q 总表：严格 6、条件性 14、Kettle 自身事实 4、相对 SD 1.0 新增 0 | `theories/QHist2.v`、[`sd-ii-q-ii.md`](sd-ii-q-ii.md)、`evidence/sd-ii-q/q2.json` |
| SD-II-R 第一轮 | 47 项的协议层范围复核（工作集合 $\mathcal H_{\mathrm{proto}}$ 20 项，不冻结）；单连接通信一致性候选 `HCC` 及其与三条局部性质的等价；其他组件的划分 `HCCx`；26 个正反见证；交叉评审第四节的五个单元与三个问题；第二次评审整改：按实例的 `HCCI`、观察良构、统一判定，工作集合 20 项 | `theories/RHcc.v`、`theories/RHccEx.v`、`theories/RHccI.v`、`theories/RHccIEx.v`、[`sd-ii-r-v1.md`](sd-ii-r-v1.md)、`evidence/sd-ii-r/r1.json` |
| SD-II-R 第二轮 | 两跳共同历史 `HCC2` 与逐跳 `HCCI` 加转发关联 `FwdC` 的等价（结果 B）；逐跳一致不足的见证；端到端保证与 F-026 | `theories/RHop2.v`、`theories/RHop2Ex.v`、[`sd-ii-r-v2.md`](sd-ii-r-v2.md)、`evidence/sd-ii-r/r2.json` |
| SD-II-R 第三轮 | 统一的四种裁决与记录完整性；端到端保证 `e2e3`；代理正常行为对照；20 项工作集合的重新评价与六项严格对应的保持；R75 裁决材料 | `theories/RHop3.v`、`theories/RHop3Ex.v`、[`sd-ii-r-v3.md`](sd-ii-r-v3.md)、`evidence/sd-ii-r/r3.json` |
| SD-II-R 第四轮 | 固定核心观察与解释完整性；逐实例回传与合法省略 100；代理记录的引用有效性；连接级 408 的终止作用；给 HS、IV 的接口；R100 冻结条件 | `theories/RHop4.v`、`theories/RHop4Ex.v`、`theories/RResolve.v`、[`sd-ii-r-v4.md`](sd-ii-r-v4.md)、`evidence/sd-ii-r/r4.json` |
| SD-II-R 第五轮 | 408 例外与终止决定并入两跳，最终性（F175）；响应观察；字段值、内容与 Trailer 改用 SD-II-N 与 HF 端到端关系；目标身份；执行前缀与提前响应；PH-01、PH-09、PH-23 的完整历史链条；整合候选的具体对照与 408 竞态；给 HS、IV 的接口；正式入口 `HCCv1` 与其上的关键回归（F176–F181）；R130 冻结条件（建议冻结为 HCC v1） | `theories/RHop5.v`、`theories/RHop5Ex.v`、`theories/RResp5.v`、`theories/RResp5Ex.v`、`theories/RField5.v`、`theories/RCore5.v`、`theories/RPrefix5.v`、`theories/RHist5.v`、`theories/RFreeze5.v`、`theories/RInteg5.v`、`theories/HCCv1.v`、`theories/HCCv1Ex.v`、[`sd-ii-r-v5.md`](sd-ii-r-v5.md)、`evidence/sd-ii-r/r5.json` |
| SD-II-S 第一轮 | 冻结的 HCC v1 上的历史解释：PH-24 严格对应（已批准）；PH-13、PH-39、PH-40、PH-23 的 F-026 条件对应 | `theories/SHist1.v`、`theories/SHist1Ex.v`、[`sd-ii-s1.md`](sd-ii-s1.md)、`evidence/sd-ii-s/s1.json` |
| SD-II-S 第二轮 | 工作集合其余 13 个单元在 HCC v1 上：PH-05、PH-18、PH-19、PH-10 严格（已批准，严格对应共 8 项），其余条件对应 | `theories/SHist2.v`、`theories/SHist2Ex.v`、[`sd-ii-s2.md`](sd-ii-s2.md)、`evidence/sd-ii-s/s2.json` |
| SD-II-S 第三轮 | 进行中的读取、响应记录跨界、目标身份证据、47 项总表 | `theories/SHist3.v`、`theories/SHist3Ex.v`、[`sd-ii-s3.md`](sd-ii-s3.md)、`evidence/sd-ii-s/s3.json` |
| SD-II-S-FINAL | 回归基准、Kettle 24 逐项说明、47 项三候选比较、正常行为与误判、HS/IV 接口、HCC v1 修订建议 | `theories/SFinal.v`、[`sd-ii-sfinal.md`](sd-ii-sfinal.md)、`scripts/check-sd-ii-sfinal.py` |

<!-- entry roadmap-coverage 2595 -->
| HTTP 语义完整性 SD-II-F 之后至 SD-II-FINAL | 中间响应接入字节模型、HS 的 `ProtoExec` 与 `H1Exec` 的对应、请求目标换成 HF 的语义、R3 接入 HTTP/2 降级、历史与正常行为验证、冻结裁决。HTTP/2 降级扩展暂缓。研究负责人尚未批准任何 SD 2.0 数学定义的冻结工作 | [`sd-ii-d-v1.md`](sd-ii-d-v1.md) 第 10 节 |

<!-- entry limitations-scope 3550 -->
- **HTTP 语义完整性（SD-II-A）**：覆盖状态是一人作出的研究判断，没有第二人复核；14 个 `GAP` 中 12 个是 `CANDIDATE`：安全违反已确认，但没有建立 SD 1.0 成立而违反发生的逐案例执行；PH-11 的确认是由已有定理拼成的论证，PH-42 的确认限于抽象执行层；PH-02、PH-22 中 SD 1.0 所需的提交没有确立；事实都取自 EVAL 已有的提取，没有读原文。每个 `CONDITIONAL` 都相对一个显式的观察约定（C-MAP）。引用的 SC-II、SC-III、HS-IV-C3-B 定理尚未合入。见 [`sd-ii-a-v1.md`](sd-ii-a-v1.md) 第 11 节。

<!-- entry limitations-scope 3552 -->
- **HTTP 语义完整性（SD-II-B）**：R3、R7 是候选规约，见证在很小的抽象模型上，没有接到字节级模型，也没有证明任何实现满足它们；规范化函数还没有完整的 HTTP 实例，所以 10 个历史单元只能在给定语义参数后判为违反；决定的保持只有模型内反例，没有历史案例单独需要它；R7 没有请求与响应的联合执行，不表达等待、关闭与协议切换。见 [`sd-ii-b-v1.md`](sd-ii-b-v1.md) 第 7 节。

<!-- entry limitations-scope 3554 -->
- **HTTP 语义完整性（SD-II-C）**：R3 的正面定理只覆盖两跳 HTTP/1.1 与按 `qw_ok_ctl` 写出的前端，检查记录是构造的；请求目标只覆盖百分号编码的规范化（点路径段、默认端口、空路径、查询、scheme 没有处理），尚未换成 HF 的定义；可接纳性的角色表是对已登记 RFC 条文的人工读法，不完整；`R3canon` 与 `CanonInterp` 是未批准的候选要求；响应方向只有视图前缀，没有字节级 R1，R7 的归属由构造给定，1xx、101、隧道与多路复用不在模型内。见 [`sd-ii-c-v1.md`](sd-ii-c-v1.md) 第 6 节。

<!-- entry limitations-scope 3556 -->
- **HTTP 语义完整性（SD-II-D）**：`H1Integrity` 的肯定结论是条件性的：在所列组件要求下，传输层的条款成立，前端的检查纪律（`R3int` 与 R6）是剩余条件；只有一条连接、两方、HTTP/1.1；字节模型中的响应都是最终响应，中间响应、协议切换与隧道只在事件层；后端按读取次序应答是执行域的一部分；HS 的 `ProtoExec` 与 HF 的请求语义没有接入；反例都是小的抽象执行，没有证明任何实现满足 `H1Integrity`。见 [`sd-ii-d-v1.md`](sd-ii-d-v1.md) 第 9、10 节。 R6 对 `Q` 的每一种检查无条件量化，只适用于全局强制检查的策略；`R1Exact` 比 SD 1.0 多要求最后一次读取完整（`H1Exact.exact_iff`）；归属证明是按序服务器模型下的，`jexec` 没有跨序列的统一时序。

<!-- entry limitations-scope 3558 -->
- **HTTP 语义完整性（SD-II-E）**：独立保证只在内容观察层面（方法、目标、内容），没有请求身份与来源事件，内容相同的请求无法区分；命题 B（观察）开放；`ConsHonest` 是充分条件，没有证明它最弱，也没有证明任何实现满足它（只证明了 `faithful_on` 推出它）；只在一跳、一条连接的 PAIR 执行与 `pi` 观察上；见证的后端是抽象函数；SD 1.0 的裁决是建议，未经评审。

<!-- entry limitations-scope 3560 -->
- **HTTP 语义完整性（SD-II-F）**：事件来源只由字节的产生与消费定义，没有客户端身份与授权上下文；PAIR 模型没有丢弃事件，`OriginEv` 把合法关闭判为来源混合，消费区间由读取器报告的长度重建；HS 的 `ProcOrigin` 只覆盖已提交请求，不覆盖头部检查、提前响应与应用层使用的字节；`AuthSafe` 是候选，只适用于能用检查记录表达的授权。

<!-- entry limitations-scope 3562 -->
- **HTTP 语义完整性（SD-II-G）**：`DecPreserve` 依赖声明的充分依赖集合 `p_dom`，冗余的依赖会制造违反判定（`SGSem.dom_redundant`）；`AuthOK` 依赖策略给出的 `Need` 与 `Allow`，是否是正确的授权标准没有证明；路由、缓存资源身份与字段可信来源没有建模；所有 HTTP 实例都是视图见证，HTTP 可达性没有证明；联合运行上 `SFAuth.AuthSafe` ⇏ `R3dec_live` 未决。

<!-- entry limitations-scope 3564 -->
- **授权关系（SD-II-H）**：组件的责任 `Resp`、限制 `AllowK` 与委托 `Deleg` 都是策略的输入；除联合运行外的 HTTP 执行都是视图见证；累积与委托授权须与责任覆盖 `RespCover` 一起使用；恒等传输的联合运行上不存在保留 `R3int` 的决定失效，有语义改写的联合运行等 HF 的语义；资源身份、响应归属与字段可信来源不在范围内。

<!-- entry limitations-scope 3566 -->
- **检查义务与 R6 候选（SD-II-I）**：强制检查集合 `Must` 与责任、限制、委托一样是策略的输入；`R6c` 的授权结果不要求被委托者实际检查；`ExposedF` 的多跳限制与 `RenewDeleg` 偏强仍未处理；除联合运行 `u0` 外都是视图见证。

<!-- entry limitations-scope 3568 -->
- **联合候选 `SH1`（SD-II-J）**：执行域是一条连接、两个组件、后端按次序回答；被授权的改写、多跳、多来源不在其中；`R1o` 是区间来源，`SFOrigin.OriginEv` 与联合执行没有桥接；后端的每个读取都记为被处理；有实际关闭行为的完整 `SH1` 对照没有构造；一般执行上 ¬`SH1` 推出哪一项违反没有证明。

<!-- entry limitations-scope 3570 -->
- **历史对应（SD-II-K）**：判断在定义层面，以来源确认的事实为给定；一人编码，对照只有 4 个；PH-50、PH-52 不在联合执行域内；本阶段没有一项达到历史蕴含（SD-II-L 之后见下一条）；`DCore` 的违反可靠性尚未独立成立；Kettle 2026-08 的文章是冻结前遗漏的补充材料，没有纳入基准。

<!-- entry limitations-scope 3572 -->
- **严格历史对应（SD-II-L）**：结论成立于明确声明的历史事实表示之下，表示的忠实性（区间来自真实消费记录、事件对应、`x_prod` 的来源、同一执行）不在 Rocq 中，`H1Joint.WF` 只约束长度；四项历史对应只推出边界事实，响应队列投毒（PH-09、PH-23）与敏感响应字段（PH-40）没有推出；PH-42 为条件性；推出的是历史事实 ⇒ ¬`DCore`，不是 ¬`DCore` ⇒ 独立安全违反；`*_not_h1` 只覆盖联合运行域，SD-II-K 的 PARTIAL 项不升级；其余 16 个推出仍在定义层；一人编码。

<!-- entry limitations-scope 3574 -->
- **DCore v0.2 候选（SD-II-M）**：命题 A 只有抽象分离见证或策略、表示层面的论证，`early_legit` 没有机器证明由完整合法协议执行产生；关闭标记是外部观察，与 HS 关闭、放弃事件的对应没有证明；响应方向的末次部分读取只给出结构；命题 B 只推出结构事实，`r1p_violation` 的第四种事实不单独推出剩余字节成为下一请求开头；`R3keep` 在请求目标上有 RFC 合法反例（SD-II-N，`SNTarget.r3keep_not_violation`），Proxy、Gateway 步骤上授予方面的变化不受 `R3keep` 约束；按位置的对应依据响应按请求次序发送（RFC 9112 §9.3.2）；v0.2 不冻结。

<!-- entry limitations-scope 3576 -->
- **R3keep 的目标语义（SD-II-N 第一轮）**：对照执行 `e2` 直接构造两个视图，未证明来自同一个 HF 合法执行；不覆盖 CONNECT、OPTIONS *、全服务器 OPTIONS 与权威形式（普通 OPTIONS 受支持）；源目标无法确定身份的跳不被判断（`SNTarget.TargetJudged`）；Host 生成规则与省略默认端口的转发合法性未建模；`hident` 不同不普遍推出资源不同（跨方案除外）；方案永不可授权只是限定策略；`R3tc` 尚未接入联合定义；字段与内容方向未研究。

<!-- entry limitations-scope 3577 -->
- **字段与内容语义（SD-II-N 第二轮）**：字段含义只区分列表字段与其他字段，没有逐字段语法；代理一跳上的非端到端字段交给 `HFProxy.FwdReq`；内容只比较字节，不涉及内容编码的解码等价；差异与决定的联系不推出 Desync，也没有找到由字段差异推出安全授权失效的例子；除 Accept-Encoding 外，列表字段的缺失与空值是否不同未逐个判断；有 HTTP 依据的内容转换依赖 HF；代理一跳上重新生成的字段不比较；`R3h` 未接入联合定义；`HFProxy.FwdReq` 不允许代理合并多行、`Spec.list_elems` 不保留字段是否存在，已反馈给 HF。

<!-- entry limitations-scope 3578 -->
- **来源与提前终止（SD-II-N 第三轮）**：边界刻画建立在良构记录上，`WFrec` 不是整个 DCore 的域；HF 执行到记录的映射（处理记录与消费区间分开、末次读的状态、服务器顺序与客户端最终性）是待证明义务，分开的事件表示尚未定义；`Straddles` 中 `OneOverTwo` 之外的部分没有历史单元；没有复用 HS 的响应组区间，也没有在 HF 执行中重建 `early_legit`。`SNConn.StartAt` 只是位置事实；`R7p` 尚未容纳 `HFSeq.entry` 中 Idled 条目的连接级 408；协议归属完整性（双方是否把同一段字节交给同一个协议）登记为待评价问题。

<!-- entry limitations-scope 3579 -->
- **事件表示（SD-II-O 第一轮）**：只有服务器一侧的记录直接取自运行，客户端写出的区间在对照中按具体文本给出；拒绝、排出与提前响应的对照是服务器连接的运行；提前响应只有零消费的形式，真前缀消费是 HF 的粒度抽象，表示不了；`ExceptionAttrib` 不保证响应实例的来源；历史迁移是数学迁移，HF 执行对应未证明；PH-42 没有迁移到新表示；`R1e` 与归属候选未冻结；响应组区间、`R3tc`、`R3h` 与 Dom02 尚未接入；协议归属完整性与内容截断登记为待独立判断的问题。


<!-- entry limitations-scope 3579 -->
- **响应实例来源（SD-II-O 第二轮第一部分）**：`SORead.inst_source` 只覆盖最终状态仍在读取、组以自身结束的情形，以关闭结束的组与客户端读完后关闭的连接未覆盖；提前组的来源只在服务器一侧的见证上检查了事件，客户端读到提前组的整条连接见证尚无；提前最终响应之后 `R1_drop` 的一步仍是 `EvQuiet`（`SOEarly.drop_quiet`）；组内单条响应与写出区间的对应、提前组与后续正式响应的归并尚未研究；任意整条连接运行上的 `SOWrite.JR1e` 由 HS 主导；关闭与执行前缀（SD354）、PH-40 的迁移尚未完成；PH-42 只有产生者与归属编号错配的结构定理（`SOHist.producer_mismatch_inst`），线路顺序与产生者编号的独立表示、`jexec` 桥接、`SORead.InstSrc` 与 `SORead.InstAttribV` 的运行对应都未证明。

<!-- entry limitations-scope 3579 -->
- **组内单条响应（SD-II-O 第二轮第二部分第一批）**：`SOResp.inst_attrib_r` 的范围与 `SORead.inst_attrib_v` 相同（`Steady`、`Framings`、客户端仍在读取、完整且以自身结束的组）；`SOResp.lax_inst_v` 的运行不是 `Steady` 的运行，客户端不遵守 `Should`，不与已证明的 HF 保证矛盾；`SOResp.inst_attrib_rv`、`SOResp.body_agrees_rv` 的范围相同；去掉 `Steady` 仍缺三项事实（已消费字节的分解、非 `Steady` 运行的记录、已回答组区间的 `Steady` 依赖）；`BodyAgrees` 保留为显式前提；重复记录、组内交换与 408 整条读取是给定记录上的对照；关闭定界的组、PH-42 的忠实迁移未开始，PH-40 只有组内情形（`SOResp.rv_one_over_two`）；HF #709 的执行域修订没有据此重审。
- **去掉 `Steady` 的响应归属（SD-II-O 第三轮）**：`SONs.local_obligations_rv` 只覆盖完整组；`Keeps`、`BodyAgrees` 对 RV 的必要性未证明，违反方向只有条件性解释；仍需 `reads` 与显式前提 `HSIdle.BodyAgrees`；没有构造客户端仍在读取并读完 Idled 组的具体非 `Steady` 运行；关闭后完成的组（O-O2-1）与 PH-40 跨组对应未做。
- **DCore v0.3 候选（SD-II-O-FINAL）**：只是条款建议，统一执行域、α 与违反定义尚未在 Rocq 中写出（SD-II-RC）；请求侧在每条联合运行上的 `JR1e`（O-O1-1）与多跳对应（O-SDIIO-1）未证明；`SOFour.rv_violation_drift` 只有双重否定形式，没有非空违反见证；三个条款取自同一条联合执行目前是设计要求，Rocq 绑定留给 RC（O-RC-1）；`R3h` 的目标条款在输入目标身份无法确定时不作判断，需接入 `SNTarget.TargetJudged`（O-RC-2）；`WSpans` 描述的是已确定的请求文本（含未写出字节），不是实际写出。
- **DCore v0.3（SD-II-RC-A）**：只覆盖一条 HTTP/1.1 连接；21 个单元尚未在 `DCore03` 上逐项回归，跨组响应边界与多跳观察对应留给 RC-B；请求来源违反只有定义，语义违反只有观察层回归，HF 可达的违反见证尚未构造；`RespScope` 内不出现以关闭定界的完整组尚无一般证明（O-RC-7）。
- **DCore v0.3 冻结（SD-II-RC-B）**：多跳观察对应未形式化，依赖代理改写的现象在单连接核心上判为缺口（O-RC-5）；HF 可达的请求与语义违反见证未构造（O-RC-6）；`RespScope` 内不出现以关闭定界的完整组没有一般证明，只排除了客户端看到输入结束之后的状态（O-RC-7）；`CReq` 在每条运行上成立未证明（O-O1-1）；PH-40 在 v0.3 上是缺口，PH-42 未迁移；请求条款的独立性未建立；排出、提前关闭、空闲 408 对照只有条款层面的证据。
- **Kettle 24 项评价（SD-II-P-I）**：定义层面的 14 项没有逐字节的历史事实表示；HTTP/2 相关单元只在后端连接上评价（O-RC-5）；PH-40 有两项缺口，即响应字段处理语义（F-100）与关闭定界观察（F-119，O-RC-7）；PH-39 的读法依赖观察假设；反方向只证明了独立通信保证失效，进一步的安全影响没有证明。
- **其余 23 项评价（SD-II-P-II）**：规范化与应用解释的差异在冻结的单一视图上不可见；PH-22 的已知事实不足以区分纯活性问题与同时存在的边界失步。
- **请求边界的严格对应（SD-II-Q-I）**：`SpansOK` 是表示假设，不从事实推出；PH-19 只在降级后的后端连接上成立；PH-03、PH-07 的写方角色在冻结材料中没有依据；条件性 6 项缺的事实没有补充；非空性只到一般事件谓词，没有单元的完整形式化见证；严格对应只到边界层面。
- **语义与响应的历史对应（SD-II-Q-II）**：PH-24 缺内容字节不等的依据，PH-39 缺完整组与 `RespScope` 的依据，都只在降级后的后端连接上；PH-10、29、30 的冻结事实只有机制或能力陈述；F-232 的登记陈述超出引文。
- **通信一致性候选（SD-II-R 第一轮）**：只覆盖一条 HTTP/1.1 连接，协议转换与缓存命中只投影到后端连接；HF 正常运行只验证了一条具体运行；“组件自己的解释”与“回答关系”在 HF 中没有对应字段；分类的“事实充分”比严格对应宽；见证检验表达能力，不是历史执行的形式化见证；`HCCx` 仍假定两种划分作用于同一段字节；PH-24 的角色值是表示选择，PH-39 的部分交付见证仍需要响应组边界；`HCCI` 只比较响应区间、不比较文本；组件相关性的两个标记需要事实单独支持；PH-40 的同组合并只有机制陈述；PH-54 的独立目标选择没有具体对应。
- **两跳共同历史（SD-II-R 第二轮）**：只有一个代理和一条上游连接；转发与回传记录是代理自己的观察，冻结材料没有记录它们，F-026 见证中的记录是按事实构造的；`fwdok` 事先固定，H2/H3 的转换没有展开；缓存只表示为不转发而作答；没有回传记录时回传错位无法判断；八个历史单元只有 PH-13、23、40 有两跳见证，全部是定义层面；等价要求每一跳写方已知。
- **统一裁决（SD-II-R 第三轮）**：裁决相对于记录的解释，粒度不足时协议层 Desync 可以判为安全（R-III-1）；回传计数误判合法丢弃 1xx 的代理（R-III-2）；共享获取不要求缓存意义上的等价（R-III-3）；代理记录与完整性声明的真实性需要 IV 证明，见证都是构造的（R-III-4）；只有一个代理与一条上游连接（R-III-5）；工作集合除六项严格对应外都在定义层面（R-III-6）；严格对应到 `Viol3` 还缺观察良构的表示义务（R-III-9）；连接级 408 竞态被误判为违反（R-III-7，第四轮修正）；端到端保证只到位置对应（R-III-8）。
- **候选修正（SD-II-R 第四轮）**：408 例外只在单连接候选上，未并入两跳（R-IV-1）；核心观察的响应一侧只有状态码（R-IV-2）；字段只比较名称，字段值的比较方式未定，`SpRun.req_sim` 只批准用于 HS-V（R-IV-3）；代理可改变的字段名单事先固定（R-IV-4）；目标身份是不透明的值（R-IV-9）；重新验证与提前作答没有在 `RHop4` 上重做（R-IV-5）；写方没有部分写出的表示（R-IV-6）；HTTP/1.0 客户端的 1xx 省略未建模（R-IV-7）；`pexp`、`ust` 的真实性需要 IV 证明（R-IV-8）。
- **统一候选整合（SD-II-R 第五轮）**：执行前缀只处理客户端记录（R-V-4）；完整历史链条只有三项（R-V-5）；回传改变内容的授权不在比较中（R-V-7）；响应视图没有响应字段（R-V-8）；未完成读取的区间是否在实际收到的字节之内由 IV 证明（R-V-9）；转发关系的粒度与 `FwdCorr` 的差别（R-V-10）；部分观察下的状态码一致性（R-V-17）；Expect 决定与缺失字段观察（R-V-18）。
- **冻结 HCC v1 的历史解释（SD-II-S 第一轮）**：PH-13 的两个身份不同没有直接依据（S1-4）；F-026 从 F-025 推出缺后端逐条回答与前端按序回传的前提（S1-2）；PH-40 的敏感响应字段不在 HCC v1 中（S1-3）；HCC v1 上的共享获取对照未重做（S1-6）。
- **冻结 HCC v1 的历史解释（SD-II-S 第二轮）**：部分读取越过写方边界没有推导（S2-2，PH-06、PH-22）；防火墙划分的职责没有来源（S2-3）；固定目标身份接受空主机（S2-4）；PH-20、PH-21、PH-32 的下一次读取由后果推断（S2-5）；PH-18 拓扑不全、PH-32 在客户端一跳（S2-6）；严格对应限于已形成完整读取的实例（S2-7）；PH-33 两个实例的证据缺口（S2-8）。
- **冻结 HCC v1 的历史解释（SD-II-S 第三轮）**：PH-06 的前端写出时机（S3-3）；PH-33 的 Apache 实例与客户端侧对应（S3-4）；一方有确定目标身份、另一方无身份时判 Viol，HCC v1 对未知语义可能过强（S3-5）；PH-40 的同区间变体等保留原等级（S3-6）。

<!-- entry theorems-lines 3620 -->

## HTTP 语义完整性 SD-II（SD-II-B 至 SD-II-F）

见 [`sd-ii-b-v1.md`](sd-ii-b-v1.md)、[`sd-ii-c-v1.md`](sd-ii-c-v1.md)、[`sd-ii-d-v1.md`](sd-ii-d-v1.md)、[`sd-ii-e-v1.md`](sd-ii-e-v1.md)、[`sd-ii-f-v1.md`](sd-ii-f-v1.md)。都是候选规约上的结论，不是冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HISem.r3_not_authorized`、`HISem.r3plus_keeps` | R3 不蕴含授权；$R3^+$ 下途中没有获权改变的方面在两端相同 | 抽象模型 |
| `HISem.recheck_live_not_strict`、`HISem.sem_int_not_dec`、`HISem.live_effective` | 合法改写后重新检查只满足有效版；改写后不再检查两版都不满足；有效版下被依赖的视图满足途中某次检查 | 抽象模型 |
| `HIResp.r7_iff_emits` | 客户端正确识别最终响应时，R7 等价于响应按请求次序发出 | 一条 HTTP/1.1 连接，请求数与次序给定 |
| `HIHttp.twohop_r3sem`、`HIHttp.twohop_front_safe` | 后端读到的每个请求在六个方面与前端写出的一致；只由这些方面决定、在写出视图上成立的条件在后端仍成立 | `qw_ok_ctl`、任一 RFC 解析配置、恒等步骤、`hnf`；检查记录是构造的 |
| `HITarget.twohop_r3sem_t` | 同上，对任意目标语义 `tsem` | 同上 |
| `HIAdmit.framed_not_admissible`、`HIAdmit.wire_differs`、`HIAdmit.proxy_keeps_target` | 声明一致不等于授权合法；同一字节的写方与读方之间任何方面不同即违反 `R3sem`；经过 Proxy 方法、目标、内容不变 | 角色表是人工读法 |
| `HIAdmit.ph13_r3plus`、`HIAdmit.ph13_canon` | 按第一个 Host 定键的决定满足 $R3^+$；加上 `R3canon` 后通不过 `R3int` | 固定实例 |
| `HIRespHttp.resp_r1_r7`、`HIRespHttp.view_not_bytes` | 响应视图前缀，R7 当且仅当按次序回答；视图前缀推不出字节级 R1 | `rfaithful`、`rs_ok`；归属列表给定 |
| `H1Joint.req_spans`、`H1Joint.resp_spans` | 请求与响应方向的字节级 R1：读出的区间恰好是前 $k$ 个写出的区间 | 忠实的读取器、正确的写出 |
| `H1Joint.r7_of_parts` | R1req、R1resp、后端按读取次序回答、前端识别最终响应推出 R7；归属由事件推出 | 联合事件模型 |
| `H1Joint.h1_transport`、`H1Joint.h1_integrity`、`H1Joint.h1_integrity_fails` | 合规执行域的每次运行上传输层条款成立；`H1Integrity` 当且仅当 `R3int` 与 R6 | `qw_ok_ctl`、RFC 解析配置、`answers_f`、`rfaithful`；一条 HTTP/1.1 连接 |
| `H1Exact.r1exact_sd10`、`H1Exact.sd10_early`、`H1Exact.exact_iff` | `R1Exact` 蕴含 SD 1.0，逆向不成立；相继读取上 `R1Exact` 等价于 SD 1.0 加上最后一次读取完整 | 非空写出；`exact_iff` 要求写出递增、相继读取终点不减 |
| `H1Joint.h1_exists_fail`、`H1Joint.sel_control`、`H1Joint.h1_split` | 域中一个前端不检查的成员使 `H1Integrity` 不成立；只执行适用检查的前端也不满足当前 R6；`H1Integrity` 拆成 `TransportIntegrity` 与 `PolicyIntegrity` | 具体运行 `u0`（一个 GET、RFC 后端、204 回答） |
| `SSOrigin.hidden_safe`、`SSOrigin.overread_safe`、`SSOrigin.dupread_safe` | SD 1.0 违反的三种读法各自出现在一个按序原样处理发出请求（`IsoSafe`）的执行上 | 抽象后端，两个相同的 GET |
| `SSOrigin.cons_sound`、`SSOrigin.cons_violation`、`SSOrigin.cons_needed` | 读取器满足 `ConsHonest` 时，`IsoSafe` 推出 SD 1.0 与最后一次读取完整，因此 SD 1.0 违反单向推出 `IsoSafe` 违反；三个见证的后端都不满足该条件（不说明条件必要） | `ConsHonest W be`、写出属于 `W`；PAIR 执行与 `pi` |
| `SSOrigin.early_stop` | `IsoSafe` 与 SD 1.0 成立而 `R1Exact` 不成立 | 抽象后端，一个 GET；未证明是 RFC 合法执行 |
| `SSOrigin.cons_nontrivial` | 一个不忠实的读取器在 `qw_ok` 上满足 `ConsHonest`，并在两个合规 GET 上违反 SD 1.0 | 抽象后端：RFC 分帧后多读一字节 |
| `SFOrigin.content_not_origin`、`SFOrigin.cons_origin`、`SFOrigin.close_not_origin` | 内容一致推不出事件来源一致；`ConsHonest` 下可以；回答后关闭的读取有两个来源 | 来源由字节的产生与消费定义；PAIR 执行与 `pi` |
| `SFAuth.auth_not_gated`、`SFAuth.gated_auth` | 满足有效授权 `AuthSafe` 而违反 R6 的运行；`R3dec_strict` 下 R6 推出 `AuthSafe` | SD-II-D 的运行 `u0`；策略守卫为真 |

<!-- entry architecture-relations 7150 -->
| 历史现象 → 安全要求 → SD 1.0（SD-II-A） | 研究判断与检查程序，不是定理 | `docs/sd-ii-a-v1.md`、`evidence/sd-ii/`、`scripts/check-sd-ii.py` | 安全要求只由来源直接陈述的违反支持；`GAP` 要有独立的 G3 论证与证据等级；R3、R6、R7 的定义（SD-II-B 起） |

<!-- entry architecture-relations 7152 -->
| HTTP/1.1 请求响应联合执行 → `H1Integrity`（SD-II-D） | 已证（合规执行域）：传输层条款成立（`H1Joint.h1_transport`），`H1Integrity` 当且仅当前端检查纪律（`H1Joint.h1_integrity`） | `theories/H1Joint.v`、`evidence/sd-ii-d/` | 中间响应的字节模型、HS `ProtoExec` 的对应、HF 的目标语义 |

<!-- entry architecture-relations 7154 -->
| SD 1.0 违反 → 内容层面的独立保证（SD-II-E） | 条件性、单向：`ConsHonest` 下 SD 1.0 违反推出 `IsoSafe` 违反（`SSOrigin.cons_violation`）；无条件时不成立（`SSOrigin.hidden_safe` 等） | `theories/SSOrigin.v`、`evidence/sd-ii-e/` | 事件身份的来源保证、有效授权保证（SD-II-F）；实现满足 `ConsHonest` 的证明；命题 B |

<!-- entry architecture-relations 7156 -->
| 内容保证 → 事件来源、R6 → 有效授权（SD-II-F） | 两个方向都不成立（`SFOrigin.content_not_origin`、`SFAuth.auth_not_gated`），各有条件性的正面结论（`SFOrigin.cons_origin`、`SFAuth.gated_auth`）；事件来源无条件推出 SD 1.0（`SFOrigin.origin_sd10`） | `theories/SFOrigin.v`、`theories/SFAuth.v`、`evidence/sd-ii-f/` | 完整处理来源（提前响应与应用层使用的字节）、R3 的违反可靠性（SD-II-G） |

<!-- entry architecture-relations 7157 -->
| SD 1.0 ↔ 字节消费来源（SD-II-F） | 已证，双向：`ConsumptionOrigin`（单一来源、来源单射）当且仅当 SD 1.0 且没有空读取（`SFOrigin.consumption_iff`），任意后端；所以非空读取下 SD 1.0 恰好刻画相继读取的消费来源的单一性与排他性 | `theories/SFOrigin.v`、`evidence/sd-ii-f/` | 消费区间由读取器报告的长度重建；与真实字节的对应需要剩余部分是输入后缀 |

<!-- entry architecture-relations 7158 -->
| R3 语义条款违反 → 检查输入保持 → 授权保证（SD-II-G） | 两步都不成立：`R3sem` 违反而 `DecPreserve` 成立（`SGSem.sem_not_needed`）；`DecPreserve` 违反而 `AuthOK` 成立（`SGSem.http_pct_kept`）。¬`R3dec_live` 在抽象执行上也不推出 ¬`AuthOK`（`SGSem.backed_nontrivial`，联合执行上开放）。条件性成立：`R3int`、固定身份守卫、守卫接受全部被授权对象、存在检查记录、对象是有效的被处理对象且有相应授权义务、差异在依赖集合内时，`DecPreserve` 违反推出 `AuthOK` 违反（`SGSem.pinned_auth_violation`）；`R3dec_live` 配合覆盖与守卫可靠推出 `AuthOK`（`SGSem.live_backed`、`SGSem.backed_auth`） | `theories/SGSem.v`、`evidence/sd-ii-g/` | 哪些 HTTP 对象需要身份保持、哪个组件的授权使最终处理合法、HTTP 可达性 |

<!-- entry architecture-relations 7159 -->
| 决定失效 → 授权失效，按授权关系（SD-II-H） | 独立授权下不成立（`SHAuth.backed_three`）；累积授权下限制完备时成立（`SHAuth.lost_cum_violation`）；委托授权下在没有委托时成立（`SHAuth.lost_del_violation`）；`R3dec_live` 推出按重新检查读的委托授权（`SHAuth.live_deleg`），`p_renews` 比逐对委托粗（`SHAuth.renews_coarser`） | `theories/SHAuth.v`、`evidence/sd-ii-h/` | 有语义改写的联合运行、委托授权的语义可靠性、资源身份与响应归属 |

<!-- entry architecture-relations 7160 -->
| 授权结果 ↔ 检查义务（SD-II-I） | 互不蕴含：授权结果成立而强制检查未执行（`SIChk.result_without_checks`）；义务与决定条款结合推出授权结果（`SIChk.duty_live_delchk`、`SIChk.duty_strict_chk2`）；原 R6 单向推出前端强制的义务（`SIChk.gated_duty`），联合运行上等价（`SIChk.hx_gated_duty`） | `theories/SIChk.v`、`evidence/sd-ii-i/` | 联合定义见 SD-II-J |

<!-- entry architecture-relations 7161 -->
| 四项局部性质 ↔ 联合候选（SD-II-J） | 四项并列推不出联合性质（`SJJoint.split_binding`）；加上对象绑定后响应、归属请求、被处理对象与 R6 义务指向同一对象（`SJJoint.sh1_e2e`）；联合运行上绑定总成立（`SJJoint.h1_bind`） | `theories/SJJoint.v`、`evidence/sd-ii-j/` | 改写、多跳与 HS 协议域上的绑定 |

<!-- entry architecture-relations 7162 -->
| SH1 ↔ Desync 核心候选（SD-II-K） | `SH1` ⇔ `DCore` ∧ `R3int` ∧ `R6c`（`SKHist.sh1_split`）；联合运行域内 `DCore` 总成立（`SKHist.core_h1`）；普通授权错误满足 `DCore`、违反 `SH1`（`SKHist.controls_core`） | `theories/SKHist.v`、`evidence/sd-ii-k/` | 连接状态攻击（PH-11）的归属 |

<!-- entry architecture-relations 7163 -->
| 历史事实 ↔ `DCore`（SD-II-L） | 事实谓词 `SLHist.StartInside`、`SLHist.TwoInOne`、`SLHist.OneOverTwo` 推出 `R1o` 不成立（`SLHist.start_inside` 等）；`SLHist.Inversion` 经前端按次序分配（`SLHist.client_mono`）推出 `R7j` 或 `R1o` 不成立（`SLHist.inversion_r7`） | `theories/SLHist.v`、`evidence/sd-ii-l/` | 响应字段处理义务；响应队列后果 |

<!-- entry architecture-relations 7164 -->
| `DCore` ↔ DCore v0.2 候选（SD-II-M） | `SKHist.DCore` ⇒ `SMCore.DCore02`（`SMCore.core_02`），两方向读取非空时 ⇒ `SMCore.DCore02t`（`SMCore.core_02t`）；`H1Joint.R1Exact` ⇒ `SMCore.R1p`（`SMCore.r1x_r1p`）；精确传输下 `R7j` ⇒ `SMCore.R7p`（`SMCore.r7j_r7p`）；联合运行域内 `DCore02` 总成立（`SMCore.core02_h1`） | `theories/SMCore.v`、`evidence/sd-ii-m/` | `R3keep` 的命题 A；结构事实到安全后果 |

<!-- entry architecture-relations 7166 -->
| `R3keep` ↔ 请求目标的资源身份（SD-II-N） | 目标方面与方案一致 ⇒ `SNTarget.TKept`（`SNTarget.keep_target_sound`）；`SNTarget.R3tc` 的目标身份是 `HFTargetUri.target_of` 与 `HFOrigin.ident_of`（`SNTarget.hident`）；无授权组成部分沿链保持（`SNTarget.r3tc_chain`）；非目标方面的差异使 `R3tc` 不成立（`SNTarget.r3tc_differs`） | `theories/SNTarget.v`、`evidence/sd-ii-n/` | 字段与内容方向；HF 目标语义 |

<!-- entry architecture-relations 7167 -->
| `R3keep` 非目标部分 ↔ HF 字段与内容（SD-II-N 第二轮） | `HFProxy.FwdReq` 且不阻断、不转换 ⇒ `SNField.R3h` 在代理一跳上的方法、字段与内容部分（`SNField.fwdreq_keeps`）；字段含义 `SNField.FKeep` 用 `HFField.combine_elems` 的读法 | `theories/SNField.v`、`evidence/sd-ii-n/fields.json` | 逐字段语法；内容编码 |

<!-- entry architecture-relations 7168 -->
| `R1t`、`R7p` ↔ HF 读方状态、拒绝与回答顺序（SD-II-N 第三轮） | 条目只在 `HFSeq.smode` 的 Reading 模式中作出（`SNConn.entry_from_reading`），拒绝可以不消费字节（`SNConn.refuse_unconsumed`），回答按日志条目（`SNConn.answer_by_entry`）；`H1Joint.ServerOrder` 与 `H1Joint.ClientFinal` 推出 `R7p`（`SNSource.r7p_of_parts`） | `theories/SNSource.v`、`evidence/sd-ii-n/source.json` | HF 执行到事件记录的映射 |

<!-- entry architecture-relations 7169 -->
| 事件表示 ↔ HF 服务器运行（SD-II-O 第一轮） | `SOEvent.TRun` 与 `HFServerConn.SRun` 等价（`SOEvent.trun_srun`、`SOEvent.srun_trun`）；处理记录是日志（`SOEvent.procs_log`）；响应按日志顺序（`SOEvent.answers_seq`）；整条连接上的中间归属候选 `HSAttrib.ExceptionAttrib`（`SOCtl.pipeline_joint`、`SOCtl.ctl_idle`），只按值比较（`SOCtl.swap_r7p`） | `theories/SOEvent.v`、`theories/SOCtl.v`、`evidence/sd-ii-o/events.json` | 客户端写出区间的一般对应；响应实例来源；PH-42 |


<!-- entry architecture-relations 7169 -->
| 写方记录、响应实例 ↔ HF 整条连接运行（SD-II-O 第二轮） | 写方区间取自客户端记录（`SOWrite.client_wspans`）；`SNSource.WFrec` 在每条整条连接运行上成立（`SOWrite.wfrec_run`）；带标签的运行与 `HFMulti.Steady` 等价（`SORead.strun_steady`、`SORead.steady_strun`）；每条响应记录解析自同编号日志条目的组文本（`SORead.inst_entry`），或提前组的文本（`SORead.inst_early`） | `theories/SOWrite.v`、`theories/SORead.v`、`theories/SOEarly.v`、`evidence/sd-ii-o/round2.json` | 以关闭结束的组；`R1_drop` 的事件；任意运行上的 `JR1e` |

<!-- entry architecture-relations 7169 -->
| 单条响应 ↔ HF 响应组的写出文本（SD-II-O 第二轮第二部分） | `SOResp.Piece` 把一组的写出文本按临时与最终响应切开；`SOResp.InstAttribR` 蕴含组级包含（`SOResp.attrib_r_v`），在 HF 运行上成立（`SOResp.inst_attrib_r`）；加强候选 `SOResp.InstAttribRV` 共享组的见证并绑定请求，蕴含 `InstAttribV`（`SOResp.rv_v`），在 HF 运行上成立（`SOResp.inst_attrib_rv`） | `theories/SOResp.v`、`evidence/sd-ii-o/round2b.json` | 以关闭结束的组；不遵守 `Should` 的客户端；去掉 `Steady` |
| 响应归属 ↔ HS 的两项局部义务（SD-II-O 第三轮） | `SONs.local_obligations_rv`：`SONs.KTRun ∧ HSIdle.BodyAgrees ∧ reads ⇒ SOResp.InstAttribRV`，不用 `Steady`（`SONs.jrunk_rv` 为存在性推论）；`SONs.jrunk_xinv` 把 `HFMulti.XInv` 推广到 `JRunK` | `theories/SONs.v`、`evidence/sd-ii-o/round3.json` | 关闭后的组；`BodyAgrees` 不能普遍推出 |
| RV 违反 ↔ 客户端漂移（SD-II-O-FINAL） | `SOFour.rv_violation_drift`：`SOFour.JTr ∧ BodyAgrees ∧ reads ∧ ¬InstAttribRV ⇒ ¬¬∃` 漂移步骤；`SOFour.jtr_rv` 为带每步 `Keeps` 的保证 | `theories/SOFour.v`、`evidence/sd-ii-o/final.json` | 非空违反见证未构造 |
| DCore03 ↔ HF 联合运行（SD-II-RC-A） | `RCCore.utr_jrun`、`RCCore.jrun_utr`；`RCCore.cresp_guarantee`（每步 `Keeps`、`BodyAgrees`、`reads` ⇒ `CResp`）；`RCCore.creq_iff`（`CReq ↔ R1e`）；`RCCore.dcore_obs`（HF 投影与观察层 `ODCore` 一致）、`RCCore.reqviol_jr1e` | `theories/RCCore.v`、`evidence/sd-ii-rc/rc-a.json` | `CReq` 在每条运行上成立（O-O1-1）未证明 |
| 历史现象 ↔ `OViol`（SD-II-RC-B） | `RCB.ph01_03`、`RCB.ph09_03`、`RCB.boundary_03`；`RespScope` 内的组内与跨组排除 `RCB.ph40_03`、`RCB.cross_group_03`（不是 PH-40 的历史对应）；steady 运行是统一执行（`RCB.steady_utr`），不产生响应违反（`RCB.steady_no_resp_viol`） | `theories/RCB.v`、`evidence/sd-ii-rc/rc-b.json` | 多跳对应（O-RC-5）；PH-40 缺口；PH-42 未迁移 |

<!-- entry guide-paths 8600 -->

### HTTP 语义完整性 SD-II

<!-- entry guide-paths 8610 -->

1. [`sd-ii-a-v1.md`](sd-ii-a-v1.md)：SD-II-A 报告。第 0 节回答六个问题，第 2 节是 54 个单元的总表，第 4 节是 SD 1.0 的覆盖、缺口的证据等级与定义层面的覆盖，第 5 节是已有性质，第 6 节是正常行为的自由度，第 7 节是安全要求的维度，第 8 节是观察局限。逐单元的登记在 `evidence/sd-ii/coverage.json`。
2. [`sd-ii-b-v1.md`](sd-ii-b-v1.md)：SD-II-B 报告。第 1 节是规范依据，第 3 节是 R3 的规约，第 4 节是与 `RequestIntegrity` 的差异，第 5 节是 R7，第 6 节是逐单元适用性。
3. [`sd-ii-c-v1.md`](sd-ii-c-v1.md)：SD-II-C 报告。第 1 节是固定的语义策略，第 2 节是解析出的请求上的 R3，第 3 节是改写与重新检查，第 4 节是响应方向，第 5 节是重新评价。
4. [`sd-ii-d-v1.md`](sd-ii-d-v1.md)：SD-II-D 报告。第 0 节回答联合安全性质的问题，第 1 节是联合事件类型，第 3 节是字节级 R1，第 6 节是 R7 及其反例，第 8 节是 `H1Integrity` 与执行域，第 9 节是证明与未满足的条件。定理从 `theories/H1Joint.v` 的 `r7_of_parts` 读起，再读 `h1_transport`、`h1_integrity`。 第 11 节是 SDII-F17–F22 的整改记录；R1Exact 与 SD 1.0 的比较在 `theories/H1Exact.v`。
5. [`sd-ii-e-v1.md`](sd-ii-e-v1.md)：SD-II-E 报告。第 0 节回答“SD 1.0 违反能让人确信什么”，第 2 节是内容层面的独立保证，第 3 节是三种读法与 `ConsHonest` 下的条件性结论，第 5 节是命题 C，第 7 节是 SD250 裁决与 SD 1.0 的使用规则。定理从 `theories/SSOrigin.v` 的 `cons_sound` 读起，再读三个见证。
6. [`sd-ii-f-v1.md`](sd-ii-f-v1.md)：SD-II-F 报告。第 0 节是命题 D 与 E 的回答，第 1 节是事件来源，第 3 节是消费与处理，第 4 节是有效授权。定理从 `theories/SFOrigin.v` 的 `hidden_not_origin`、`cons_origin` 读起，再读 `theories/SFAuth.v` 的 `auth_not_gated`。
7. [`sd-ii-g-v1.md`](sd-ii-g-v1.md)：SD-II-G 报告（第二轮整改稿）。第 6 节是 SD275 的裁决，第 0 节是结论，第 1 节是 `DecPreserve` 与 `AuthOK`，第 3 节是情形 A/B/C 的对照，第 5 节是 HTTP 见证的可达性。定理从 `theories/SGSem.v` 的 `http_pct_kept`、`pinned_auth_violation`、`live_backed` 读起。
8. [`sd-ii-h-v1.md`](sd-ii-h-v1.md)：SD-II-H 报告（首轮整改稿）。第 6 节是 SD285 的裁决，第 0 节是结论，第 3 节是已有见证在三种授权关系下的对照表。定理从 `theories/SHAuth.v` 的 `backed_three`、`live_deleg`、`renews_coarser` 读起。
9. [`sd-ii-i-v1.md`](sd-ii-i-v1.md)：SD-II-I 报告（闭合稿）。第 6 节是 SD295 的裁决（R6 候选 v0.1），第 0 节是结论，第 3 节是 R6 各项违反的含义，第 4 节登记可复用引理 `SHAuth.h1_live`。定理从 `theories/SIChk.v` 的 `result_without_checks`、`u0_r6c` 读起。
10. [`sd-ii-j-v1.md`](sd-ii-j-v1.md)：SD-II-J 报告（闭合稿）。第 6 节是 SD305 的裁决与 HS 接入，第 0 节是结论（第 6 条是 `sh1_h1` 的适用域），第 1 节是四项候选版本的选择，第 2 节是对象绑定 `Bind` 与 SD298–SD300 的审查，第 3 节是违反的含义，第 6 节是 HS 接入建议。定理从 `theories/SJJoint.v` 的 `split_binding`、`sh1_e2e`、`h1_bind` 读起。
11. [`sd-ii-k-v1.md`](sd-ii-k-v1.md)：SD-II-K 报告（闭合稿）。开头是长期指导原则与五个问题，第 0 节回答 SD315 的四个问题，第 3 节是按证据等级的覆盖对照，第 5 节是 `DCore` 违反的含义，第 6 节是适用范围与设计建议，第 7 节是逐单元表，第 8 节是裁决。定理从 `theories/SKHist.v` 的 `u2_first_only`、`sh1_split` 读起。
12. [`sd-ii-l-v1.md`](sd-ii-l-v1.md)：SD-II-L 报告（闭合稿）。第 0 节是评审口径的结论，第 1 节是对应要求与可信基础，第 2 节是四个见证的五问审查，第 3 节是事实清单与 PH-42 复核，第 4 节是后果方向与正常行为的范围，第 5 节是缺失分类与 `ResponseSemanticProcessing`，第 7 节是裁决。定理从 `theories/SLHist.v` 的 `start_inside`、`ph42_core` 读起。
13. [`sd-ii-m-v1.md`](sd-ii-m-v1.md)：SD-II-M 报告（闭合稿）。第 0 节是结论与逐条款表，第 2 节是精确消费、提交来源与终止，第 3 至 6 节是各条款与执行域，第 7 节是历史对应回归与 21 项登记，第 8 节是 DCore v0.2 候选，第 10 节是整改记录。定理从 `theories/SMCore.v` 的 `early_legit`、`r1p_violation`、`core_02` 读起。
14. [`sd-ii-n-v1.md`](sd-ii-n-v1.md)：SD-II-N 第一轮报告（请求目标，第二次整改稿）。第 0 节是结论，第 1 节是资源身份与定义域，第 2 节是具体消息表，第 3 节分开 URI 等价、代理转发与网关改写，第 4 节是按组成部分授权的 `R3tc`，第 6 节是历史覆盖逐项复核，第 9 节是整改记录。定理从 `theories/SNTarget.v` 的 `scheme_missed`、`tgranted_too_wide`、`r3tc_fixes` 读起。
15. [`sd-ii-n-v2.md`](sd-ii-n-v2.md)：SD-II-N 第二轮报告（字段与消息内容）。第 0 节是结论，第 1 节是 `hnf` 与 HF 读法的差别，第 2 节是对照表，第 3 节是按角色要保持的字段，第 4 节是候选 `R3h`，第 6 节是差异与决定，第 7 节是历史回归，第 11 节是评审整改。定理从 `theories/SNField.v` 的 `fwd_misjudged`、`quote_missed`、`ae_missed`、`ae_hop` 读起。
16. [`sd-ii-n-v3.md`](sd-ii-n-v3.md)：SD-II-N 第三轮报告（消息来源、提前终止与响应归属）。第 0 节是结论，第 2 节是 `R1p` 的来源保证，第 3 节是末次部分读取，第 4 节是响应归属，第 6 节是待证明义务。第 10 节是评审整改，第 11 节是复核整改与阶段闭合。定理从 `theories/SNSource.v` 的 `r1p_boundary`、`r7p_of_parts` 与 `theories/SNConn.v` 的 `refuse_unconsumed`、`unsafe_not_yet` 读起。
17. [`sd-ii-o-v1.md`](sd-ii-o-v1.md)：SD-II-O 第一轮报告（HF 正式执行上的事件表示）。第 0 节是结论，第 2 节是事件与记录的表，第 3 节是各条目的消费，第 4 节是边界候选，第 6 节是四类正式对照，第 7 节是义务与登记的问题，第 11 节是第一轮评审的修订。定理从 `theories/SOEvent.v` 的 `trun_srun`、`minv_run`、`took_span` 与 `theories/SOCtl.v` 的 `ctl_idle`、`idle_judged` 读起。
18. [`sd-ii-o-v2.md`](sd-ii-o-v2.md)：SD-II-O 第二轮第一部分报告（写方记录与响应实例来源）。第 0 节是结论，第 1 节是写方记录的层次，第 2 节是完整良构，第 3 节是响应实例来源与值匹配的区别，第 4 节是提前响应的分类审查，第 8b 节是移植到 #690 之后的执行域。定理从 `theories/SOWrite.v` 的 `client_wspans`、`wfrec_run` 与 `theories/SORead.v` 的 `recs_ok`、`inst_source` 读起。
19. [`sd-ii-o-v3.md`](sd-ii-o-v3.md)：SD-II-O 第二轮第二部分第一批报告（组内单条响应的来源与 `Steady` 的审查）。第 0 节是结论，第 1 节是宽松客户端运行，第 2 节是 O-O2-3 的审查；第 7–12 节是第二批（#713 首轮评审：F113–F115、O-O2-3）。定理从 `theories/SOResp.v` 的 `lax_inst_v`、`lax_not_r` 读起，第二批从 `InstAttribRV`、`inst_attrib_rv` 读起。
20. [`sd-ii-o-v4.md`](sd-ii-o-v4.md)：SD-II-O 第三轮报告（去掉 `Steady` 后的响应归属）。第 0 节是结论，第 1 节是三项义务。定理从 `theories/SONs.v` 的 `local_obligations_rv`、`jrunk_xinvn` 读起。
21. [`sd-ii-o-final.md`](sd-ii-o-final.md)：SD-II-O-FINAL 报告。开头是五个问题，第 5 节是 DCore v0.3 候选条款，第 7 节是给 HS 的定理清单与遗留义务。
22. [`sd-ii-rc-a.md`](sd-ii-rc-a.md)：SD-II-RC-A 报告。第 4 节是 `DCore03` 与违反定义，第 5 节是两个见证。定理从 `theories/RCCore.v` 的 `DCore03`、`Viol03` 和 `theories/RCWit.v` 的 `rc_normal`、`rc_violation` 读起。
23. [`sd-ii-rc-b.md`](sd-ii-rc-b.md)：SD-II-RC-B 冻结报告。开头是五个问题，第 1 节是 F129、F130，第 2 节是 21 个单元的逐项回归，第 4 节是跨组边界裁决，第 8 节是冻结的定义与依赖。定理从 `theories/RCB.v` 的 `ph01_03`、`boundary_03`、`cross_group_03` 读起。
24. [`sd-ii-p-i.md`](sd-ii-p-i.md)：SD-II-P-I 报告。第 2 节是逐项结果，第 3、4 节按来源拆分 PH-39 与 PH-40，第 5 节是反方向的独立安全含义，第 7 节是统计。
25. [`sd-ii-p-ii.md`](sd-ii-p-ii.md)：SD-II-P-II 报告。第 1 节是逐项结果，第 3 节是差异来源，第 4 节是 47 项的累计。
26. [`sd-ii-p-iii.md`](sd-ii-p-iii.md)：SD-II-P-III 汇总报告。第 1 节是 47 项的三版本比较，第 2 节解释版本变化，第 3 节审查 17 个定义层面单元，第 4 节是方向建议。
27. [`sd-ii-q-i.md`](sd-ii-q-i.md)：SD-II-Q-I 报告（请求边界单元的严格历史对应）。开头是方法与五个问题，第 1 节是九项结果，第 2 节是逐项审查，第 3 节是更新后的统计。非空性从 `theories/QHist.v` 的 `start_inside_inhabited`、`straddles_inhabited` 读起。
28. [`sd-ii-q-ii.md`](sd-ii-q-ii.md)：SD-II-Q-II 报告。开头是方法与五个问题，第 1 节是八项结果，第 2 节是逐项审查，第 3 节是 SD-II-Q 的总表。非空成员从 `theories/QHist2.v` 的 `content_inhabited`、`cross_group_inhabited` 读起。
29. [`sd-ii-r-v1.md`](sd-ii-r-v1.md)：SD-II-R 第一轮报告。第 0 节是五个问题，第 1 节是 47 项的协议层范围复核，第 3 节是候选与单连接等价，第 4 节是正常行为与过弱检查，第 5 节是九个代表性现象，第 7 节是裁决，第 9 节是交叉评审第四节的五个单元与三个问题，第 10 节是第二次评审整改（F152–F157）。整改后的候选从 `theories/RHccI.v` 的 `HCCI`、`hcci_local`、`resp_conflict` 读起。定理从 `theories/RHcc.v` 的 `HCC`、`hcc_local` 读起，见证在 `theories/RHccEx.v`。
30. [`sd-ii-r-v2.md`](sd-ii-r-v2.md)：SD-II-R 第二轮报告。第 0 节是五个问题，第 2 节是两跳历史与结果 B，第 3 节是正常行为与过弱检查，第 4 节是八个历史单元，第 5 节是裁决。定理从 `theories/RHop2.v` 的 `HCC2`、`hcc2_local`、`hcc2_e2e` 读起，见证在 `theories/RHop2Ex.v`。
31. [`sd-ii-r-v3.md`](sd-ii-r-v3.md)：SD-II-R 第三轮报告。第 1 节是统一裁决与记录完整性，第 2 节是端到端保证，第 3 节是代理记录的来源与 IV 的义务，第 6 节是工作集合与严格对应，第 7 节回答六个问题。定理从 `theories/RHop3.v` 的 `Cons3`、`e2e3`、`single_verdicts` 读起，见证在 `theories/RHop3Ex.v`。
32. [`sd-ii-r-v4.md`](sd-ii-r-v4.md)：SD-II-R 第四轮报告。第 2 节是逐实例回传，第 3 节是固定核心观察，第 4 节是连接级 408，第 6 节是给 HS 与 IV 的接口，第 7 节是冻结条件。定理从 `theories/RHop4.v` 的 `Cons4`、`core_safe_full` 与 `theories/RResolve.v` 的 `HCCIR` 读起。
33. [`sd-ii-r-v5.md`](sd-ii-r-v5.md)：SD-II-R 第五轮报告。开头是五个问题，依次是 408 例外并入两跳、响应观察、目标身份、字段值、执行前缀、完整历史链条、给 HS 与 IV 的接口、整合候选的具体对照、冻结条件（R130 节列出建议冻结的定义）、SD-II-R-FINAL（正式入口、F181 历史统计与冻结清单）。定理从 `theories/HCCv1.v` 的入口读起，再看 `theories/RHop5.v` 的 `Cons5`、`relay_source` 与 `theories/RHist5.v` 的 `ph23_viol5`。
34. [`sd-ii-s1.md`](sd-ii-s1.md)：SD-II-S 第一轮报告。开头是五个问题和冻结锚点，然后是方法、五个单元的事实、表示与推导、证据边界与统计。定理从 `theories/SHist1.v` 的事实谓词与 `ph24`、`ph39`、`ph40_conflict`、`ph13`、`f026` 读起，交叉评审整改（F182–F186）在报告同名一节。
35. [`sd-ii-s2.md`](sd-ii-s2.md)：SD-II-S 第二轮报告。按评审第九节的顺序：PH-05、PH-18、PH-19 迁到 HCC v1，PH-03、PH-07 的组件划分，PH-54 的固定目标身份，其余单元，最后是不严格的原因汇总。定理从 `theories/SHist2.v` 的 `ReadInside` 与 `read_inside` 读起。
36. [`sd-ii-s3.md`](sd-ii-s3.md)：SD-II-S 第三轮报告。第一节是响应记录跨界（F188），第二节是进行中的读取，第三节是目标身份证据，第四节是 47 项总表与 Kettle 24 项回归。定理从 `theories/SHist3.v` 的 `seq_no_inside` 读起。
- **SD-II-U 第一轮：从有限历史事实证明通信不一致（待用户验收）。** 在冻结的 HCC-X v0.1 上重审 16 项条件性对应。写方记录完整时，读方一次不对应任何写出消息的完整读取就是违反（`UHist1.unmatched_viol`），由此读方在写出起点开始而在别处结束（`UHist1.same_start_viol`）、在写出内部开始（`UHist1.starts_inside_viol`）、读到的请求多于写出（`UHist1.more_reads_viol`）都推出违反，不需要下一次读取的起点或进一步后果；PH-20、PH-21、PH-32、PH-06、PH-03（转发实例）、PH-33（Varnish 实例）的已确认读取事实对所有完整历史推出违反（`UHist1.early_end`、`UHist1.late_end`、`UHist1.other_end`、`UHist1.rest_as_new`，且没有满足事实的安全观察，`UHist1.early_end_unsafe`）。PH-29、PH-30、PH-04、PH-15、PH-53、PH-54 各有满足全部已确认事实的安全历史，作为证据不足的依据（`UHist1.w29_safe`、`UHist1.w30_safe`、`UHist1.w04_safe`、`UHist1.w_same_target`）。PH-07、PH-16、PH-41、PH-42 保持条件性。候选缺陷 U-I-D1：写方记录未声明完整时 HCC-X 对早结束的读取判 Gap，而任何完整历史都是违反（`UHist1.early_gap`）。若验收，严格对应由 14/47 变为 20/47（Kettle 9/24 变为 15/24）。另附 HS 042 见证的审查答复：HF 双方都把 042 当作最终响应，而投影把它当作中间响应（`UHist1.low_role_split`），建议登记为异常输入适用域上的过强判定候选。见 [`sd-ii-u1.md`](sd-ii-u1.md)。
