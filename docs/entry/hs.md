<!-- HTTP 标准安全性 HS：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1240 -->
- **HTTP 标准安全性 HS-I（HS01–HS10）。** HS 只问一件事：所有参与者都严格遵守 HTTP 标准时，是否仍可能发生 SD 1.0 意义下的请求走私（YES：∃τ∈H_RFC，ChainSmuggling(π(τ))；NO：对所有 τ 都不发生）。命题对任意研究域与观察映射写成 `HSMain.HSYes`、`HSMain.HSNo`，两者互斥（`HSMain.hs_no_iff`）。第一轮在 HTTP/1.1 的 H1-v1 域上得到 NO：发送方按规范写法写出合规请求（Content-Length 或 chunked 分帧），接收方的每个接受都落在 RFC 读方关系 `Allowed` 内，任意有限条请求、任意有限跳数，每一跳都满足 `HopSI` 与 `Exclusive`，所以没有 `ChainSmuggling`（`HSMain.hs_h1_no`）；域非空（`HSMain.hs_h1_nonvacuous`），观察映射不预设结论（`HSDomain.pi_can_violate`）。对任何更大的发送方类，RFC 层引理 `SelfDelim` 是 NO 的充分条件（`HSMain.hs_h1_reduction`），逆命题没有证明。完整 HTTP/1.1 的结论仍是 OPEN：规范写法之外的 RFC 发送方写法、MUST 级读方与 `Allowed` 的关系、Expect 与提前响应等执行步骤、链上各跳的衔接是剩余义务。不使用 Profile、TD 或实现模型，SD 1.0 未修改。见 [`hs-v1.md`](hs-v1.md)。

<!-- entry results-main 1241 -->
- **HTTP 标准安全性 HS-II-A（HS11–HS20）。** NO 推广到 H1-v2 域：发送方 `HSSend.RfcSends` 直接按 RFC 9112 文法定义，字段值与 trailer 两侧的 OWS、obs-text、每个 chunk 不同的块长写法与 chunk 扩展、任意 last-chunk、以 chunked 结尾的任意传输编码列表（如 `gzip, chunked`）与参数都在域内；读方仍是接受落在 `Allowed` 内的任意函数（`HSSend.hs_h1v2_no`）。`Allowed` 接受每个 H1-v2 写入，且每个接受都停在写入末尾（`HSSend.rfc_sends_allowed`、`HSSend.rfc_sends_accept_unique`）；H1-v1 嵌入 H1-v2，字节不变，H1-v2 的字节语言严格更大（`HSSend.of_qw_bytes`、`HSSend.h1v2_bytes_strictly_larger`）。闭合的是 `RfcSends` 域上的安全性；完整 HTTP/1.1 仍是 OPEN，剩下 RFC 合规发送方被 `RfcSends` 覆盖（HS-O1c）、`theories/Grammar.v` 与 RFC ABNF 的对应（HS-O6）、RFC 合规接收方在合规报文流上的接受边界正确（HS-O2）、执行步骤（HS-O3）。见 [`hs-ii-a-v1.md`](hs-ii-a-v1.md)。

<!-- entry results-main 1242 -->
- **HTTP 标准安全性 HS-II-B（HS21–HS30）。** 规范覆盖与接收方义务两侧都有了可证的陈述。发送方：`HSSpec.SpecSends` 在字节上按 RFC 9112 §2.1、§5.1、§6.3、§7.1 写出规范发送方（字段行是整行一条文法规则，chunked 正文是逐行的字节关系），并证明每条这样的报文都是 H1-v2 的写入（`HSSpec.spec_sends_covered`），于是 H1-v2 的 NO 适用于它（HS-O1c 在这套描述上闭合）。接收方：`HSSpec.RfcFramesOn` 把 §2.1、§2.2、§5.1、§6.3 的分帧义务写成字节层条件，不提 `Allowed` 也不提 Profile，不约束接收方上交的正文表示，也只在规范发送方产生的报文流上要求（较强的 `HSSpec.RfcReads` 蕴含它）；满足义务的接收方在规范报文流上的每次完整接受都在报文末尾停下（`HSSpec.spec_end_framed`、`HSSpec.spec_end`，HS-O2 在这套义务上闭合）。由此得到 H1-v3 域（规范发送方 × 义务接收方）上的 NO（`HSSpec.hs_h1v3_no`），证明路径不经过 `Allowed`，域非空（`hs_h1v3_nonvacuous`）。`theories/Grammar.v` 对 RFC ABNF 的逐条审计没有发现模型比标准窄的地方（HS-O6 部分闭合，仍是人工对照）。新增两项义务：容错解析在合规报文流上是否改变分帧（HS-O7），profile 接收方满足义务的桥接（HS-O8）。见 [`hs-ii-b-v1.md`](hs-ii-b-v1.md)。

<!-- entry results-main 1243 -->
- **HTTP 标准安全性 HS-II-C（HS31–HS40）。** 接收方一侧的两项义务闭合。前提审计：边界正确性只用到 `HSRecv.SpecFrames`（头部各行非空且不含 LF、字段行可解码、正文按 §6.3 分帧），请求行文法、target 形式、Host、Content-Length 与 Transfer-Encoding 的条件都不是它的前提（`HSRecv.frames_end`，且该前提严格弱于 `SpecSends`：`HSRecv.frames_not_sends`）。义务的刻画：在任何一类合规报文流上，分帧义务与「空输入不取请求且每次接受都停在报文末尾」等价（`HSRecv.frames_on_iff`）；这条等价刻画的是指定输入域上的局部接受边界正确性，链级安全性由 `HSSpec.hs_reduction_reader` 从它充分地推出。覆盖：`Spec.Profile` 描述的接收方族里每个成员都在类内，容错选择任意（`HSRecv.be_spec_frames`），其中 `be_spec lenient_req` 接受裸 LF 报文而 `be_spec strict` 不接受（`HSRecv.lenient_accepts_lf`），于是 HS-O7 与 HS-O8 在这个族内闭合（`ws_colon` 为假、发送方域为 `SpecSends`）；「所有 RFC 合规接收方都能由该族描述」没有证明，登记为 HS-O9。非空性换成真正的 RFC 接收方：两跳执行、接收方是 `be_spec lenient_req`、两条报文分别按 Content-Length 与 chunked 分帧（`HSRecv.hs_h1v3_nonvacuous_spec`）。发送方前提放宽到 `SpecFrames` 的 H1-v4 域上同样为 NO（`HSRecv.hs_h1v4_no`）；义务对发送方类反单调（`HSRecv.frames_on_antitone`），所以 H1-v4 的接收方类更窄，两个执行域之间没有建立包含关系，H1-v3 的接收方覆盖结果也没有迁移过去。见 [`hs-ii-c-v1.md`](hs-ii-c-v1.md)。

<!-- entry results-main 1244 -->
- **HTTP 标准安全性 HS-III-A（HS41–HS50）。** 研究对象从「已经完整到达的报文流」换成「一条连接上的执行」：写入可以被任意切碎、与读取任意交错，连接可以关闭（`HSExec.XStep`，可达性用 `INVCore.Reach`）。核心不变量是每个可达状态消费掉的字节恰好是发送方的前 k 条报文（`HSExec.x_boundary`），由它得到载体层的 `HopSI` 与 `Exclusive`（`HSExec.xpi_boundary`）与动态执行域 H1-v5 上的 NO（`HSExec.hs_h1v5_no`），非空性见证用形式化自己的接收方 `be_spec lenient_req`（`HSExec.hs_h1v5_nonvacuous`）。观察映射是非平凡的：每五个字节接受一次的接收方在可达状态上使 `HopSI` 不成立（`HSExec.xpi_can_violate`，只闭合非平凡性 HS-O5a，写方观察时机、读方接受与 SD 提交的对应、中间状态判定仍是 HS-O5b–d）。动态与静态报文模型的关系是两条方向不同的结论而不是双向等价：动态执行的已接受边界满足静态模型的前缀性质（`HSExec.x_boundary`），满足指定接受条件的静态边界序列可以由动态执行实现（`HSExec.x_reads_reachable`）。这条安全定理是**条件性**的：除 RFC 分帧义务外，证明还用到 `HSExec.PrefixStable`（接受不因后续字节到达而改变）。已证的是只有分帧义务不够——`HSExec.xreader_needs_prefix_stable` 给出满足全部 HS-II 义务、却在三字节后接受并产生边界违例的接收方；未证的是它的必要性，也未确定它与 RFC 的报文完整性、增量处理与连接管理义务之间的逻辑关系（HS-O10）。对形式化接收方族它是定理（`HSExec.be_spec_prefix_stable`）。发送与交付的区别、读取过程中的内部状态、响应方向、Expect 与提前响应、升级与 CONNECT、带状态接收方、关闭与写入的竞争都还没有建模（HS-O10–HS-O13）。见 [`hs-iii-a-v1.md`](hs-iii-a-v1.md)。

<!-- entry results-main 1245 -->
- **HTTP 标准安全性 HS-III-B（HS51–HS60）。** 动态边界保证不需要 HS-III-A 的流式接受稳定性。把接收方义务换成「在一条由完整请求组成的流的任何已到达前缀上，当接收方发生提交时，本次消费的字节恰好构成一条完整的规范请求，并保留其后的剩余字节」（`HSLife.CommitsComplete`；它强于「完整请求已经到达」，前半对应 RFC 9110 §6.1 的完整性，后半对应持久连接上请求首尾相接地读取，整体能否由标准推出仍是 HS-O10）之后，执行级边界不变量照样成立（`HSLife.y_boundary`），而且接收方可以带任意内部状态、可以非确定，HS-II 的 `BoundaryOn` 也不再是前提（这不是说它被蕴含，受限版本见 `HSLife.commits_complete_boundary_on_arrivals`）：排除「提交半条报文」的是完整请求的前缀无关性（`HSLife.frames_prefix_unique`、`complete_prefix_eq`），那是 RFC 分帧规则本身的性质。由此得到 H1-v6 域上的 NO（`HSLife.hs_h1v6_no`）与非空性（`hs_h1v6_nonvacuous`）。生命周期被拆开：增量处理不消费也不提交，读方报文只由提交事件产生且每次提交恰好新增一条（`HSLife.y_ends_only_commit`、`HSLife.y_commit_ends`），写方报文的条数由写入完成刻画（`HSLife.xfull_spec`）。H1-v5 的每条执行连同观察一起嵌入 H1-v6（`HSLife.x_in_h1v6`），且存在满足新义务却不在 `HSExec.XReader` 内的接收方（`HSLife.h1v6_strictly_wider`，这是接收方类的严格扩展，没有证明 SD 可观察轨迹集合严格变大），所以域更宽、条件更弱。`PrefixStable` 里边界论证真正用到的只是剩余字节分量（`HSLife.RestStable`，削弱是严格的）。忠实性两侧有见证：半条报文在路上不算违例（`y_partial_write_safe`），提前提交在可达状态上使 `HopSI` 不成立（`ypi_can_violate`）。响应方向、Expect 与提前响应、升级与 CONNECT、发送与交付的区别仍未建模。见 [`hs-iii-b-v1.md`](hs-iii-b-v1.md)。

<!-- entry results-main 1246 -->
- **HTTP 标准安全性 HS-III-C（HS61–HS70）。** HS-III-B 的提交义务被拆成两条各有独立规范依据的义务，并证明两条合起来才够。接收方在提交时报告两件事：它**归于**这条已收到请求的字节与它**消费**的字节数，模型不强制两者一致（`HSConn.zreader`）。(A) `HSConn.ClaimsComplete`：归属的字节是本域的一条完整规范请求且是已到达字节的前缀（规范依据 RFC 9110 §6.1）；(B) `HSConn.ConsumesClaim`：消费量恰好等于归属长度（「不少于」与 RFC 9112 §9.3 有关，但 §9.3 约束的是连接生命周期而非单次提交；「不多于」没有直接条文，RFC 9112 §9.3.2 允许并行处理安全方法的流水线请求、只要求响应按接收顺序发送，所以响应顺序既推不出顺序处理也推不出消费上界）。两条推出 `HSLife.CommitsComplete`（`HSConn.claims_commits_complete_on`，(B) 只需在 `Arrival P` 的输入上成立，全局形式是特例 `HSConn.consumes_claim_on`，相应更宽的域 `H1v7On` 上同样成立 NO：`HSConn.hs_h1v7_on_no`、`HSConn.z_compliant_on`），于是 H1-v7 的每条执行都是 H1-v6 的执行（`HSConn.z_to_y`），边界不变量与 NO 一起传过来（`HSConn.z_boundary_on`、`HSConn.zpi_boundary_on`、`HSConn.hs_h1v7_no`），非空性用形式化接收方给出（`HSConn.hs_h1v7_nonvacuous`）。(A) 单独不足以建立动态边界安全性：归属完全正确却多消费一个字节的接收方满足 (A)、违反 (B)，并能到达观察不满足 `SDGeneric.StructIntegrity` 的状态（`HSConn.claim_without_consume_violates`）；这条结论是「(A) 推不出安全性」，并没有证明安全性反过来要求 (B)，也没有声称该见证在其他方面都符合 RFC。HS-O10 据此收窄为 HS-O10a–c，三项都 OPEN，其中「不多于」方向没有直接条文。逻辑消费进度与报文边界逐条对齐：已逻辑消费的字节恰好是前 k 条完整请求的拼接、未消费的恰好是其余请求的拼接（`HSConn.z_consumed_exact`）；`z_pos` 是逻辑消费位置而不是物理读取位置或解析进度，两者的对应登记为 HS-O14。发送、交付、消费成为三件事，`ZDeliver` 是独立事件且结论不依赖交付时机（`HSConn.z_ord`、`HSConn.xfull_mono`），于是「写出即可读」假设被消除；`ZAbort` 让执行可以不提交就停下，中止不产生读方观察；它是中止的抽象表达，本文件没有响应发送事件，所以不能说它表达了 RFC 9112 §9.3 的关闭义务。响应方向与响应内容、Expect 与提前响应、升级与 CONNECT、关闭与写入竞争仍未建模。见 [`hs-iii-c-v1.md`](hs-iii-c-v1.md)。

<!-- entry results-main 1247 -->
- **HTTP 标准安全性 HS-III-D（HS71–HS80）。** HS-III-C 的两条义务不再是独立的安全假设。本轮把**物理读取**与**逻辑消费**分开建模（状态里有已写出、已交付、已物理读入缓冲区、已逻辑消费四个位置，序关系 `HSCons.c_ord` 不需要接收方的任何义务），并把提交定义成「提交分帧函数在待处理输入上报出的那条请求，消费的字节恰好是分帧判定归于它的字节」。于是归属义务由报文非空性、HS-II 的分帧义务 `HSRecv.BoundaryOn` 与 HS-III-A 的 `HSLife.RestStable` 三者一起推出（`RestStable` 不可省略）、消费义务按构造成立（`HSCons.framing_gives_obligations`），H1-v8 域上接收方一侧的条件只剩这两条分帧条件，没有单独的消费假设（`HSCons.c_boundary`、`HSCons.hs_h1v8_no`、`HSCons.hs_h1v8_not_yes`，形式化接收方族满足它们：`HSCons.be_spec_h1v8`）。这不等于「从 RFC 推出了消费义务」：本轮证明的是，一旦把逻辑消费定义成「移除分帧判定出的那条请求」，该义务就是这个定义的内容，其来源落在 RFC 9112 §6 的分帧规则而不是 §9 的连接管理；标准是否要求实现这样做、以及实现的消费行为是否与其分帧判定一致仍然开放（HS-O15）。H1-v8 的接收方是函数式分帧器，没有非确定性、任意内部状态与独立的增量处理事件，所以它**不包含** H1-v6、H1-v7，而是另一组条件下的安全保证。预读是允许且无害的：`HSCons.c_ahead_safe` 给出一条可达执行，缓冲区里完整躺着第二条请求而只提交了一条，观察仍然安全。完整计划流中尚未逻辑消费的部分与剩余请求逐条对应（`HSCons.c_consumed_exact`；当前缓冲区只是它的一个前缀：`HSCons.cbuf_prefix`、`HSCons.cbuf_in_remaining`），每次提交都落在报文边界上，所以「提交下一条请求之前，先前提交过的请求都已完整逻辑消费且不越界」在本模型里是结论而非假设（`HSCons.c_commit_at_ends`、`HSCons.c_reuse_body_read`）——但模型没有响应发送事件与连接复用决策，所以这不是 RFC 9112 §9.3 完整生命周期义务的定理化；关闭之后不再产生读方观察（`HSCons.c_closed_stuck`）。响应方向与响应内容、Expect 与提前响应、升级与 CONNECT、关闭与写入竞争、不可靠或乱序交付仍未建模。见 [`hs-iii-d-v1.md`](hs-iii-d-v1.md)。

<!-- entry results-main 1248 -->
- **HTTP 标准安全性 HS-IV-A（HS81–HS90）。** 先回答前置问题：不引用待证性质，形式化协议本身是什么。冻结的协议执行域 `HSProto.ProtoExec` 只说三件事——发送方每条报文是字节层规范发送方 `HSSpec.SpecSends`、接收方是形式化 RFC 接收方族的成员 `HSProto.ProtoRecv`（某个 `Spec.Profile` 经 `ReqFwd.be_spec` 得到的分帧函数，容错开关自由，只要求禁止字段名与冒号间空白的那个开关关闭）、执行是 H1-v8 的执行——定义里不出现 `HopSI`、`StructIntegrity`、`Exclusive`、`ChainSmuggling` 中的任何一个。在这个域上，H1-v8 的两条接收方前提都是定理（`HSProto.proto_framing`：`BoundaryOn` 来自 HS-II-C 的 `be_spec_frames` 与 `frames_on_iff`，`RestStable` 来自 HS-III-A 的 `be_spec_prefix_stable`），于是**无附加安全条件**的安全定理成立（`HSProto.proto_in_h1v8`、`HSProto.hs_proto_no`、`HSProto.hs_proto_not_yes`），域非空（`HSProto.hs_proto_nonvacuous`）。执行模型没有把结论预设进去：同一模型里换一个不属于该族、每五字节切一刀的分帧函数，就能到达观察不满足结构完整性的可达状态（`HSProto.proto_model_permits_violation`、`HSProto.be_half_not_boundary`）。接收方族由形式化解析算法给出（`ReqFwd.be_spec q` 是对 `Exec.spec q` 的投影），安全定理量化该族的全部成员；它与独立规范关系 `Spec.Req` 之间的覆盖与等价程度未核查（HS-O16）。域的定义及其依赖按含义冻结为 **HS-Proto v1.0**（`scripts/hs-freeze.py`、[`hs-proto-v1-freeze.txt`](hs-proto-v1-freeze.txt)：11 条核心定义、10 条陈述、63 条锚点，`--check` 接进 `scripts/check-hs.sh`）。这不是原始命题的答案：`ProtoExec` 还不含响应方向、Expect 与提前响应、升级与 CONNECT、关闭与写入竞争，接收方族的覆盖性（HS-O9）与分帧驱动消费语义的覆盖性（HS-O15）也未证明。两种「无附加条件」必须分开：**冻结域上除域成员关系外不需要附加安全条件**已经证明，**扩大后的域仍然不需要**没有证明，不安全时需要哪些附加条件也还没有研究。见 [`hs-iv-a-v1.md`](hs-iv-a-v1.md)。

<!-- entry results-main 1249 -->

- **HTTP 标准安全性 HS-IV-B（HS91–HS100）。** HS-IV-A 的冻结域里，接收方族是**解析函数**族（`ReqFwd.be_spec q`，即对解析算法 `Exec.spec q` 的投影）；形式化协议本身却是关系 `Spec.Req`。本轮把准入条件换成那条关系：`HSRel.ProtoRel R` 只要求「接收方每次可能做的提交都是协议关系允许的一次解析」（`HSRel.RelRfc`：存在某个 `ws_colon` 为假的 profile 在当前输入上分帧出这条请求、留下这些剩余字节），接收方可以不确定、可以每次换一个 profile，定义里没有 `BoundaryOn`、`RfcFramesOn`、`RestStable`，也没有任何安全谓词。结果：关系与解析函数在「方法 + 边界」上逐点等价，两个方向都无前提（`HSRel.rel_of_iff`、`HSRel.rel_rfc_iff`，来自 `Main.spec_accept` 与 `Main.spec_complete`——后者给出**同一个**剩余字节），差别只在字段值里 SP 的条数（`SpRun.req_sim`）与 close 标志；这比安全结论需要的更强，因为 SD 观察 `HSCons.cpi` 读的是写方锚点、足迹与累计提交终点，方法并不进入 `ChainSmuggling` 的观察；边界由关系自己定死，任意两个 profile 的两次接受方法相同、剩余相同（`HSRel.rel_rfc_unique`，来自 `Ambiguity.req_unique`，证明里不出现解析函数）；H1-v8 一侧的分帧义务在这里是**推论**而不是准入条件（`HSRel.rel_rfc_boundary`、`HSRel.rel_rfc_empty`）；关系域与冻结域在执行级互相嵌入，两个域的**观察集合相等**（链长与各跳 SD 观察：`HSRel.proto_exec_in_rel`、`HSRel.rel_exec_in_proto`、`HSRel.proto_rel_same_obs`，观察等式由 `reflexivity` 得证），所以逐次换 profile 这一自由度在当前 SD 观察上没有产生新的边界行为；准入之后的关系在「方法 + 剩余字节」上还是偏函数（`HSRel.proto_rel_functional`），框架允许的非确定性落在「是否提交」与「这次用哪个 profile 的许可」上。`hs_rel_no` 的形式是「子关系 ⟹ 安全」，沿可达状态包含迁移，**不是**「子关系 ⟹ 剩余字节稳定」——稳定性只用在代表函数 `be_spec lenient_req` 上，是证明工具而非准入要求。于是**第二个二值结论也是 YES**：`HSRel.hs_rel_no`，准入条件里没有任何附加安全条件，域非空且见证里的接收方就是整条关系（`HSRel.hs_rel_nonvacuous`）。模型照旧不预设结论：每五字节切一刀的接收方装得进同一套语义并到达不安全观察，挡住它的是准入条件，而挡住它的那一步正是上面那条分帧推论（`HSRel.rel_excludes_be_half`、`HSRel.rel_model_permits_violation`）。HS-O16 就此在本模型关心的数据上关闭，残余改记为 HS-O16a；HS-O9 收窄为「`Spec.Profile` 这个参数化是否穷尽 RFC 的容错许可」。剩下最大的一块是生命周期覆盖（HS-O3、HS-O12 余项），也就是 HS-IV-C。见 [`hs-iv-b-v1.md`](hs-iv-b-v1.md)。

<!-- entry results-main 1250 -->

- **HTTP 标准安全性 HS-IV-C1（HS101–HS110）。** 把**响应**加进执行模型：临时响应、最终响应及其顺序约束（连接关闭沿用 H1-v8 已有的关闭事件）。状态在 H1-v8 的四个位置之外多两项记账——已收到最终响应的请求条数（它同时就是下一条要答复的请求下标，这一条把 RFC 9112 §9.3.2 的响应顺序义务编进状态）与收到过临时响应的请求（`HSResp.lst` 的 `l_fin`、`l_prov` 两个字段）。本轮刻意不预设事件顺序：最终响应可以发生在被答复的请求提交之前（RFC 9110 §10.1.1，`HSResp.l_final_before_commit` 给出可达见证），临时响应不计作处理完成且只发给当前正在答复的那条请求（`HSResp.l_resp_scope`）。接收方一侧原样沿用 HS-IV-B 的准入条件 `HSRel.ProtoRel`。主要结果：**响应扩展是保守扩展**——两个模型双向对应且逐跳观察相同（`HSResp.rreach_to_lreach`、`HSResp.lreach_to_rreach`、`HSResp.life_rel_same_obs`，响应事件在投影下是原地步），边界不变量直接迁移（`HSResp.l_boundary`），响应不进入 SD 观察（`HSResp.lpi`、`HSResp.lpi_resp_blind`：观察只是投影后状态的函数）。于是**第三个二值结论也是 YES**：`HSResp.hs_resp_no`，准入条件里没有任何安全谓词、也没有关于响应时机的假设，域非空且见证里响应真的发出过（`HSResp.hs_resp_nonvacuous`：两跳、每跳两条请求全部提交，请求 0 有临时响应，两条都已最终答复）。准确的读法是：在保持原有请求执行语义的条件下，加入当前定义的临时响应与最终响应事件，无需额外安全假设即可保持 SD 1.0 的请求边界安全性——这些事件不改变任何请求方向的状态，请求一侧没有一条步骤带响应前提，也没有「响应触发请求处理状态变化」的事件和独立的连接复用决策事件。§9.3 的两支在模型里各自**可用**（`HSResp.l_committed_consumed`：凡已提交的请求其字节都已完整逻辑消费，这一条与响应无关；`HSResp.l_close_available`：关闭动作在任何状态可用），但义务本身不是定理（HS-O18）。新登记 HS-O17：模型不要求被答复的请求已经开始到达，RFC 9110 §10.1.1 意义上的提前响应因此无法表述——`HSResp.l_final_before_commit`、`HSResp.l_final_after_read` 只说明模型允许最终响应先于请求提交。见 [`hs-iv-c1-v1.md`](hs-iv-c1-v1.md)。

<!-- entry results-main 1251 -->

- **HTTP 标准安全性 HS-IV-C2（HS111–HS120）。** 加进两件真正改变请求方向行为的机制：**抽象头部阶段标记**（接收方先为这条请求落一个标记才能答复它；已证的是两层：发出过响应时连接上已有字节读到——`HSKeep.k_resp_arrived`，任意域无前提——以及严格域中符合定理前提时被标记的那条请求已开始到达——`HSKeep.k_head_arrival`；一般执行域中响应与对应请求到达的完整关系仍待证，这是 HS-O17a 的范围）与**放弃未消费字节**（已经答复了正在接收的那条请求之后，接收方可以不把剩余字节读完就把消费指针推过去——`HSKeep.KStep` 的 abandon 分支，前两轮无法表述）。步骤关系带参数 `strict`：`strict = true` 时提交要求 `k_skip s = 0`，即放弃过字节之后不得再提交。**结论在这两个域上不同**（`HSKeep.hs_keep_guard_separation`）：带守卫时 NO，准入条件与 HS-IV-B 完全一样、没有任何安全谓词（`HSKeep.hs_keep_no`，域非空且响应真的发出过：`HSKeep.hs_keep_nonvacuous`）；去掉守卫时 **YES**（`HSKeep.hs_keep_yes`）——这是 HS 这条线上第一个 YES。违反见证是具体可达的（`HSKeep.ks_bad_reach`、`HSKeep.kpi_bad_violates`）：发送方写出两条完整合规请求，接收方为第一条落头部标记、答复它（当前模型允许的响应事件；不能直接援引 RFC 9110 §10.1.1 作为规范许可，那一条的情形以完整头部等前提为条件）、放弃它的字节、再提交第二条请求；它的每次提交都是协议关系允许的解析，但在 H1 观察下读方的那一条请求被记成横跨了发送方的两条报文，`HopSI` 不成立。同一个状态在守卫之下不可达（`HSKeep.ks_bad_not_strict`），带守卫的执行可以擦除成 HS-IV-B 的执行且擦除不改变观察（`HSKeep.kreach_erase`、`HSKeep.kpi_erase`），HS-IV-B 的全部执行也都嵌入本轮的域（`HSKeep.rreach_to_kreach`，在每次提交前插入头部事件）。**对外结论按 HS-IV-C2-R 审计修订**：两个相差一项执行约束的执行域得到了不同的安全结论；该约束与 RFC 9112 §9.3 的准确对应（HS-O18 重新打开）以及扩展语义下 SD 观察映射的忠实性仍待审查，否定侧登记为 `MODEL_OBSERVATION_VIOLATION`，不得读作「协议条款必要性已证」或「真实走私状态」。新登记 HS-O19（Expect／100-continue 的语义；`HSKeep.ExpectWait` 只是一条等待条件，`hs_keep_no_expect` 的证明并未用到它）与 HS-O20（真实接收方「放弃未消费字节」是否就是 `KS_abandon`）。见 [`hs-iv-c2-v1.md`](hs-iv-c2-v1.md)。

<!-- entry results-main 1252 -->

- **HTTP 标准安全性 HS-IV-C2-R（HS121–HS130）。** 对上一轮结论的独立审计，不加任何执行机制、不构造新反例。两个域的差别精确到一条前提（`HSObs.kstep_relax`、`HSObs.kreach_relax`、`HSObs.kstep_strict_of_noskip`：没放弃过字节的状态上两域步骤相同）。见证放弃的不是「请求正文」而是第一条请求的**头部**：那条请求只带 Host 字段，按 RFC 9112 §6.3 第七条内容长度为零，形式化解析器也返回空内容（`HSObs.msg_get_content_empty`、`HSObs.witness_abandons_head`），所以它不能证明违反「读完整个请求正文」，`strict = true` 与 §9.3 的对应**没有建立**（HS-O18 重新打开，定理改名 `hs_keep_guard_separation`）。更要紧的是观察映射：SD 1.0 的 H1 实例把读方报文的锚点用「上一条提交的终点」重建出来，这在每次提交都从上一条终点开始时忠实，`KS_abandon` 一跳过字节就不再忠实。把起点显式记进状态之后（`HSObs.ost`、`HSObs.OStep`，与原执行双向对应：`HSObs.oreach_kreach`、`HSObs.kreach_oreach`），两种观察**表示相等**的充要条件是 `HSObs.Contiguous`（`HSObs.contiguous_iff`，充分方向本轮证明、必要方向由 SC 线的交叉评审补上；**安全判定相等**则只有充分方向，必要性未刻画），而观察记录本身的良构性对所有域成立且只由步骤关系推出（`HSObs.o_starts_length`：每个提交终点对应一个起点），严格域满足它且起点恰是写方前 j 条报文的总长（`HSObs.o_starts_strict`、`HSObs.o_contiguous_strict`），于是正面结论在忠实观察下重证一遍（`HSObs.opi_boundary_strict`、`HSObs.hs_keep_no_faithful`）；而见证状态在执行自身的足迹下满足 `HopSI` 与 `Exclusive`（`HSObs.opi_bad_sound`、`HSObs.keep_yes_observation_artifact`），被放弃的字节不被任何读方报文认领（`HSObs.skip_unclaimed`）。因此否定侧登记为 `MODEL_OBSERVATION_VIOLATION`：已证明的是模型与观察之间的对应问题，不是协议层的走私状态；SD 1.0 的载体不必修改，要改的是 H1 实例化方式。头部标记一个字节就能落下（`HSObs.k_head_one_byte`、`HSObs.k_head_one_byte_buf`），所以 HS-O17 拆为 a（已证）／b（未证）／c（OPEN）。二值结论据此重新登记：`ProtoExec`／`RelExec`／`LifeExec`／`KeepExec true`／`OKeepExec true` 都是 YES，`KeepExec false` 的 NO 带「该观察在这个域上已证明存在误判」的限定，`OKeepExec false` 为 OPEN，完整形式化 HTTP/1.1 仍为 OPEN；`HSKeep.hs_keep_yes` 作为观察忠实性的回归测试保留，不再计入协议不安全的证据。新登记 HS-O21（人为放宽的那个域里是否存在在忠实观察下也不安全的执行，本轮未构造，优先级低于原始协议命题）与 HS-O22（被放弃的字节不归入任何读方报文，所以忠实观察下的安全结论也不排除「整条报文被静默丢弃」——那在 `SDGeneric.Complete` 的层面，`ChainSmuggling` 看不到；由 SC 线指出）。见 [`hs-iv-c2-r-v1.md`](hs-iv-c2-r-v1.md)。

<!-- entry results-main 1253 -->

- **HTTP 标准安全性 HS-IV-C3-A（HS131–HS140）。** 把执行域里的「一条请求」接到仓库已有的形式化解析语义上。前几轮的提交事件只知道「协议关系承认缓冲区的某个前缀」，不知道这个前缀内部的结构，所以头部阶段只能是一个计数器（HS-F53 的判定由此而来）。本轮用 `Spec.Head` 定义请求头部完成（`HSHead.HeadFull`、`HSHead.HeadAt`），用已有解析器给出它的可判定对应物 `HSHead.head_end`（`HSHead.head_end_sound` 经 `Sound.head_loop_sound`，`HSHead.head_end_some` 经 `Complete.head_loop_complete`），并证明头部完成对追加字节单调（`HSHead.head_at_app`）、请求行与头部长度由字节串唯一确定（`HSHead.head_at_unique`、`HSHead.head_det`，跨 profile）、一条完整请求的方法与目标就是它头部的方法与目标（`HSHead.req_head`），以及**协议关系承认的每一次提交，其缓冲区里本来就已经有一个完整头部**（`HSHead.rel_rfc_head`）。在此之上重建一次生命周期（`HSHead.nst`、`HSHead.NStep`）：头部事件只有解析器真读出完整头部时才能发生，响应事件带它所回应的请求下标且只能指向头部已解析的请求，三类响应统一指向第一条尚未拿到最终响应的请求（`HSHead.n_resp_first_unanswered`、`HSHead.n_final_advance`、`HSHead.n_prov_no_advance`、`HSHead.n_continue_no_advance`，按 RFC 9112 §9.2／§9.3.2；模型约束的是线上顺序，内部处理阶段未表示），临时响应、最终响应与请求完成在状态上互不重叠（`HSHead.n_inv`、`HSHead.n_final_head`、`HSHead.n_prov_head`），而且响应指向的那条请求的头部记录确实是流上从它起点开始的一个完整头部（`HSHead.n_heads_sound`、`HSHead.n_resp_head`；`HSHead.n_resp_arrived` 单独只给出「连接上读到过字节」），Expect／100-continue 事件只能针对头部已解析、正文未提交、尚未拿到最终响应的那条请求，并且有两条真实字节串的见证：`HSHead.msg_exp`（无正文，只是模型内部的非空性见证——RFC 9110 §10.1.1 禁止客户端在无内容的请求里生成该期待，`HSSpec.SpecSends` 尚未覆盖这条发送方义务，登记在 HS-O19）与 `HSHead.msg_exp_c`（`POST` 带 `content-length: 5` 与正文，符合发送方义务，`HSHead.msg_exp_c_sends`、`HSHead.head_end_msg_exp_c`、`HSHead.fs_exp_c_expects`、`HSHead.nc_reach`、`HSHead.hs_norm_expect_conforming` 把头部完成、100-continue、正文到达、正文提交四件事分开），正常终止有刻画与关闭终止性（`HSHead.NormalEnd`、`HSHead.n_close_terminal`、`HSHead.normal_end_answered`；`NormalEnd` 只说「没有留下未答复的已登记请求」，不蕴涵缓冲区里没有未完成的请求，后者是 HS-O25）。观察一侧不再用累计提交终点重建起点：起点记进状态，而**连续性在本域是定理**（`HSHead.n_contiguous`、`HSHead.n_pos_last`），于是记录起点的观察与 H1 观察逐点相等（`HSHead.npi_cpi`、`HSHead.npi_faithful`），HS-IV-C2-R 定位的不忠实在本域不出现。**第五个二值结论是 NO**：`HSHead.hs_norm_no`、`HSHead.hs_norm_not_yes`，准入条件与 HS-IV-B 相同的三条，没有任何安全谓词，域非空且见证跑完了整条生命周期（`HSHead.hs_norm_nonvacuous`：写、交付、读、头部、100-continue、提交、最终响应、正常关闭）。请求方向没有因此变窄也没有变宽：HS-IV-B 的每个可达状态都是本域某个状态的抹除且观察相等（`HSHead.rreach_to_nreach`、`HSHead.rreach_to_nreach_obs`，每次提交前插入头部事件，可行性正是 `rel_rfc_head`），反向抹除也成立（`HSHead.nreach_erase`）。新登记 HS-O23（本域的响应方向比 HS-IV-C1／C2 窄：响应只能指向头部已解析的请求，这是建模选择而非条文推论，更宽域上的既有结论未被改动）、HS-O24（CONNECT 与协议升级留给 HS-IV-C3-B；**乱序响应不是合规行为**——§9.3.2 要求按接收顺序发出，缺的是内部并行处理的表示）与 HS-O25（`NormalEnd` 的更强性质：缓冲区无未完成请求、已发送内容的完整归属，均未证）；HS-O17c 在本域已证、在一般域仍 OPEN；HS-O19 缺口缩小为「事件已形式化且非空、义务侧（活性、417、超时后发送正文）未形式化」。见 [`hs-iv-c3-a-v1.md`](hs-iv-c3-a-v1.md)。

<!-- entry results-main 1254 -->

- **HTTP 标准安全性 HS-IV-C3-B（HS141–HS150）。** 回答交叉评审提出的那个问题：执行域定义里的约束有多少能从协议规范本身推出。方法是把每条义务拆成「独立陈述／域是否满足（充分性）／安全性是否需要（必要性）」三步分开登记。**发送方的 Expect 部分义务**（RFC 9110 §10.1.1 禁止在不含内容的请求里生成 100-continue 期待）写在协议关系上（`HSObl.ExpectSendOk`，用 `req_body` 即 §6.4 的内容而非线上字节），于是 HS-F61 的判定成为定理：HS-IV-C3-A 的那条见证是合规发送却违反该义务（`HSObl.msg_exp_breaks_expect_obligation`），而 HS-F61 新建的那条满足它（`HSObl.msg_exp_c_meets_expect_obligation`，经 `Ambiguity.req_unique` 把一次求值推广到所有解析），`SpecSends` 严格弱于两者之合（`HSObl.spec_sends_expect_stronger`）。这只是发送方义务的一部分：expectation 列表语义不在内（字段值写成 `100-continue, foo` 时谓词即不成立，`HSObl.expects_continue_list_gap`），客户端的发送时序义务也不在内，完整义务交 HF（HS-O19 保留）。**符合规范的 Expect 生命周期**有十一步可达见证（`HSObl.nd_reach`、`hs_expect_lifecycle_conforming`：100-continue 发出时写方游标还停在头部末尾，内容尚未写出），同时如实登记这个等待纪律是允许而非要求（`HSObl.hs_expect_wait_not_required`）。**响应顺序**有累积不变量（`HSObl.n_resp_ord`），**流水线**有见证（`HSObl.hs_pipeline_order`：两条请求都提交后才发响应，响应按 0、1 的接收顺序）——模型只表示线上顺序这一半，内部并行处理没有对应构造（HS-O24）。**四个位置**的区分画进了报文内部（`HSObl.n_head_read`、`HSObl.n_head_inflight`：在途头部的字节已被物理读取但 `n_pos` 未动，尚未逻辑消费）。**RFC 9112 §9.3 本轮仍未形式化**：模型里写下的是一条光标性质（消费光标正好停在最后一次提交的终点，`HSObl.NoGapConsume`），它不引用响应事件、请求内容、关闭与连接复用，所以不是该条款的形式化（HS146 部分完成）。关于它已证的是：规范域总是满足它（`HSObl.norm_no_gap`），带守卫域里它等价于「没放弃过字节」（`HSObl.k_pos_gap`、`HSObl.keep_no_gap_iff`），而在无守卫域里它**不蕴涵 H1 观察下的安全**（`HSObl.no_gap_not_sufficient_h1`，机器证明：C2 的见证满足它却违反 `kpi` 下的 `HopSI`）。该结论的范围只到 H1 观察——同一条执行在忠实观察 `opi` 下是满足载体条件的（`HSObs.opi_bad_sound`），所以既不能推出「§9.3 当前解释不足以保证安全」，也不能推出「§9.3 的正确形态一定是 `HSObs.Contiguous`」（HS-O18）。能证明的是一条**更强的状态限制足以继承安全定理**：无守卫域里「从未放弃过字节」的状态都安全（`HSObl.kreach_strict_of_noskip`、`HSObl.keep_noskip_safe`、逆否形式 `HSObl.keep_violation_needs_gap`），整条执行上即 `HSObl.hs_obl_no`（非空 `hs_obl_nonvacuous`）。这是严格包含而非等价替换：带守卫域允许放弃字节，`HSObl.noskip_strictly_stronger` 给出这样一个可达状态，两域相等与观察集合相同都未证，`k_skip = 0` 也未登记为协议义务。异常终止可达、满足 SD 1.0 的无走私性质，但该性质不保证已读取内容的完整归属——已读未提交的请求不进入任何读方报文（`HSObl.hs_abnormal_end`，HS-O22 由此扩大到异常终止）。规范域的每个状态都是 C2 域里一个 `k_skip = 0` 的状态且观察相同（`HSObl.nreach_to_kreach`）。另一条结论：发送方同时满足分帧义务与 §10.1.1 部分义务的规范域上 NO（`HSObl.hs_norm_expect_no`、`hs_norm_expect_not_yes`、`hs_norm_expect_nonvacuous`）。见 [`hs-iv-c3-b-v1.md`](hs-iv-c3-b-v1.md)。

<!-- entry results-main 1255 -->

- **HTTP 标准安全性 HS-IV-C3-C（HS151–HS155）。** 本轮不扩展执行域，只做三件事：核对协议线（HF）在 HS 脚下改了什么、把 HF 已经写好的定义接过来用、说清安全性质线（SD-II）的新性质需要 HS 提供什么。**依赖核对**有了脚本（`scripts/hs-deps.py`，已接入 `check-hs.sh`）：HS 十七个文件的整个导入闭包是 HS 之外 229 个模块，脚本把它与基准提交（默认 `origin/main`）的差异报出来——判断依据是那个提交的文件清单而不是模块名前缀，所以 HF 的定义一旦合入，HS 可以直接导入；它是差异报告而不是「依赖都已合入」的保证，基准不可用时明确登记为未检查；HF 已改动的旧定义中只有 `Client` 在闭包内（搬进 `ClientReq` 并 Export，接口未变），HS 对 main、HF 在途链与 SD-II 在途链三次重建都通过。**Expect 的列表读法**是唯一一处已可接入的 HF 定义，而且只接到了**发送方**一侧（接收方那一侧（`HSHead.NStep` 的 100-continue 准入前提）仍是整值读法，HF 的 `HFProxy.expects` 尚未合入，HS-D1 因此登记为部分接入）：HF 用 `mem s_100_continue (elems_lower s_expect …)` 读这个字段，HS 接过同一个共享定义后证明整值读法**蕴涵**列表读法（`HSBridge.expects_continue_list`，要先证合规期待值里没有逗号、引号与 OWS），反向不成立（`HSBridge.expects_continue_list_strict`），因而按列表读法陈述的发送方义务严格更强，并有线上见证（`HSBridge.expect_send_ok_l_stronger`，覆盖所有解析是经 `SpRun.fs_sim` 下的 `sq` 比较）。关键是既有结论不变：两条见证的分类在新读法下照旧（`HSBridge.msg_exp_breaks_expect_obligation_l`、`HSBridge.msg_exp_c_meets_expect_obligation_l`），强化后的域上目标定理由**缩小发送方集合**继承（`HSBridge.hs_norm_expect_l_no`，非空 `HSBridge.hs_norm_expect_l_nonvacuous`），协议执行的覆盖范围没有因此扩大。**SD-II 的联合性质**需要的是整个响应方向：规范域里只要请求方向相同，答复状态不同也给出同一个观察（`HSBridge.npi_response_blind`），所以 `H1Integrity` 的响应侧条款在 HS 现有任何域上都无法求值。缺的协议语义登记为 HS-D1–HS-D6，不另建替代模型。见 [`hs-iv-c3-c-v1.md`](hs-iv-c3-c-v1.md)。

<!-- entry results-main 1256 -->

- **HTTP 标准安全性 HS-IV-D（HS156–HS164）。** HS 在等待协议线与安全定义成熟期间**有限恢复**，范围只做**单次交换**。做的是一件事：协议线（HF-III-A）描述一次客户端写入的方式不是写方记录加序列化函数，而是「这串字节对严格读方拼出一条请求」（`u` 非空，且在每条流 `u ++ z` 上严格读方取走请求 `q`、剩下恰好 `z`）；本轮把这种刻画当作 HS 的**发送方类** `HSOct.OctetSender`，并在它上面证明 HS 的目标性质（`HSOct.hs_octet_no`，非空见证 `HSOct.hs_octet_nonvacuous`）。自定界条件不需要新的载体论证，直接来自解析唯一性（`Ambiguity.req_unique` 经 `HSSend.selfdelim_of_req`）。**发送侧的对应建立了**：HS 的严格写方类（OWS 层 `HSSend.xw_ok`）的每个写，其字节都拼出它自己的请求（`HSOct.xw_octets`），而且这个类是前缀自由的（`HSOct.octet_one_cut`，与 HF 的 `req_one_cut` 是同一件事在两边的说法）。反方向**没有**：从一次严格读回反推 HS 的结构化发送方描述需要语法反演，HS 没有。与规范发送方域的比较有一个方向不需要反演，本轮直接给出：`u10` 在新类里而不在 `HSSpec.SpecSends` 里（`HSOct.octets_not_spec_sends`，用 `HSSpec.spec_sends_covered` 加 `octets_not_h1v2`），反向仍 OPEN。量化范围要说准：`OctetSender` 是关于**一次**请求写入的条件，而 `GCompliant` 要的是 `Forall`，所以目标定理覆盖这类写入组成的任意有限列表（见证用两条报文），没有覆盖的是连接那一层——多次交换的应答、持久连接生命周期与响应归属。另外证明新类与 H1-v2 **不可比**：`xw_ext` 是 H1-v2 的写但严格读方 501 拒绝它（`HSOct.h1v2_not_octets`），`GET / HTTP/1.0` 拼得出请求却不是任何 H1-v2 写的字节（`HSOct.octets_not_h1v2`），所以两个域各自需要自己的 NO 定理，而两条都已经有了。执行模型仍是 HS 自己的 `HSMain.gexec`，接收方条件仍是 `HSDomain.ReaderCompliant`，HF 的 `Trip`、`Answers`、`Compliant` 没有进入任何证明。#649 合入 main 后本文件直接导入 `HFOctets`：发送方类用协议线自己的 `ReqOctets` 写成，`HSOct.sends_octets_req_octets` 给出两种写法的等价，不留两份会各自漂移的定义。见 [`hs-iv-d-v1.md`](hs-iv-d-v1.md)。

<!-- entry results-main 1257 -->

- **HTTP 标准安全性 HS-IV-E（HS165–HS170）。** 上一轮借的是协议线**描述**一次客户端写入的方式，本轮把协议线的**执行关系**放进安全定理的前提：`HFDuplex.Trip`（一次交换：客户端的字节、服务端的读与写、客户端的读）与 `HFServerRead.ServerSays`（服务端可以从一条流里取走什么）。**发送方**：一次 `Trip` 里客户端发出的字节正好是上一轮那个字节类（`HSTrip.trip_sent_iff`——一个方向是 `Trip` 自己的 `t_sent` 字段，另一个方向是 `HFDuplex.trip_full` 为任意严格请求字节造出一次完整交换，所以接过来没有损失）。**接收方**：形式化服务端取走的每条请求都是 HS 接收方条件允许的一次接受（`HSTrip.server_says_allowed`，经 `HFServerRead.server_reads`、`Catalogue.every_profile_rfc` 与 `Ambiguity.allowed_accept_iff`），因而每个答复都有一次 `ServerSays` 读作后盾的接收方满足 `HSDomain.ReaderCompliant`（`HSTrip.server_backed_compliant`）；反方向没有证。**单次交换的边界**：服务端拿到整条请求并取走它时，消费掉的字节数恰好等于客户端发出的字节数（`HSTrip.trip_cut_exact`，来自 `HFDuplex.trip_request`），由此造出的 SD 1.0 载体满足 `HopSI` 与 `Exclusive`、没有链式走私（`HSTrip.trip_boundary`）；只拿到一部分的服务端取不走任何请求（`HSTrip.trip_no_read`）。**合起来**：前提里只出现协议线关系的 NO 定理（`HSTrip.hs_hf_no`，非空见证 `HSTrip.hs_hf_nonvacuous`，接收方用 RFC 读方 `be_spec lenient_req`，由 `HSTrip.spec_server_backed` 支撑）。仍然属于 HS 自己的是**组合方式**：`Trip` 只管一次交换，而「若干条写入排成列表」「接收方是一个函数」「观察由 `gobs` 给出」都还是 `HSMain.gexec` 的，所以这条定理不是「形式化 HTTP 的任意执行都没有走私」。见 [`hs-iv-e-v1.md`](hs-iv-e-v1.md)。

<!-- entry results-main 1258 -->

- **HTTP 标准安全性 HS-IV-F（HS171–HS180）。** 本轮把 HS 自建的组合模型从请求方向的结论里**拿掉**：目标定理的前提只有 `HFConn.JRun`——协议线的客户端与服务端在一条连接上的一次运行——结论是没有 SD 1.0 链式走私（`HSJoint.hs_conn_no`），`HopSI`、`Exclusive` 与读写边界相等都在结论一侧，`gexec`、`Steady`、`Framings` 都不在前提里。**两端各记各的账**：`HSJoint.WriteSpan` 只用客户端自己的数据（`HFClientConn.client_texts` ＋ `HFSeq.Texts`），`HSJoint.ReadSpan` 只用服务端自己的日志与余量（`HFSeq.Sequence`）；同一位置两个区间相等是定理（`HSJoint.conn_span_match`，用 `HFMulti.conn_request_text` 与新证的 `HSJoint.sequence_reading_det` 钉死服务端的切分），不是假设。**观察是运行自身的函数**：切点 `HSJoint.ncut` 用规范自己的读方在客户端写出的流上连读（`Main.spec_complete` 保证可算），`HSJoint.conn_write_at`、`HSJoint.conn_read_at` 证明两端实际的区间就是这些切点，`HSJoint.conn_obs_si` 给出载体性质，非空见证是两条流水线 GET 的完整运行（`HSJoint.hs_conn_nonvacuous`，经 `HFMulti.steady_run`）。**HS171 两项整改**：`HSTrip.reader_compliant_iff` 证明 `ReaderCompliant ⟺ ServerBacked`（撤回「接收方很可能严格更宽」的推测），因而 `HSTrip.hf_compliant_iff` 给出 HS-IV-E 与 HS-IV-D 的执行域逐点相同；`HSTrip.hs_trip_exchange_no` 从 `Trip` 的 `t_acts` 取出实际发生的读取，把 `got = Some q'` 与 `got = None` 两个分支合成以 `Trip` 为直接前提的单次交换安全定理。**交叉评审后的四项整改**：写方一侧分清「已开始」「已完整写出」「已被取走」三个位置，证明被取走的请求必定已写出（`HSJoint.conn_read_written`），并给出只保留已写出请求的观察与其上的同一结论（`HSJoint.conn_obs_out`、`HSJoint.hs_conn_out_no`），三者互不相同有见证（`HSJoint.conn_started_not_written`）；单次交换定理去掉「服务端已有完整请求」这个前提（`HSTrip.hs_trip_no`，按 `HFDuplex.trip_cut_request` 处理输入不足的情形）；补上两条请求完成后关闭连接的可达性、关闭前后观察相等与关闭后仍无走私（`HSJoint.hs_conn_closed`）；响应盲性改由新观察自身的定义证明（`HSJoint.conn_obs_response_blind`、`HSJoint.conn_obs_got_blind`）。没有覆盖的：响应方向、消耗字节却没取走请求的拒绝（`HSJoint.conn_obs_refused` 只是明说它不是读方消息）、代理改写、多连接。见 [`hs-iv-f-v1.md`](hs-iv-f-v1.md)。

<!-- entry results-main 1259 -->

- **HTTP 标准安全性 HS-IV-G（HS182–HS190）。** 请求方向已经无条件判下来之后，本轮问另一半：客户端算在第 `i` 条请求头上的响应，是不是服务端为第 `i` 条记录写出的响应。结论是二值的，分两类运行：**服务端没有拒绝过任何记录的运行上是 YES，而且前提只有 `HFConn.JRun`**——上游的 `HFMulti.Steady` 与 `HFMulti.Framings` 在这类运行上都是定理（`HSAnswer.jrun_steady`：记录只增不减，所以末状态没有拒绝蕴涵整条运行都没有，再由 `HFConn.conn_requests` 得到「答复过的记录数不超过已发请求数」；`HSAnswer.framings_no_refusal`：`Framings` 只约束被拒绝的记录），于是归属性质由运行本身给出（`HSAnswer.jrun_attrib`，非空见证 `HSAnswer.resp_attrib_two`）；**含拒绝的运行 OPEN**。两个方向用的是两套互不依赖的表示：请求方向是 SD 1.0 的字节 hop，响应方向是两端的响应记录（`HSAnswer.RespAttrib`、`RespExact`，从运行里取出靠 `HSAnswer.conn_said`、`conn_reply`、`conn_got`；`RespAttrib` 只给出存在对应，不含来源唯一性），彼此看不见对方的数据（`HSAnswer.resp_attrib_octet_blind` 与 `HSJoint.conn_obs_response_blind`）。响应**组**级的字节区间上游已经有了条件性语义（`HFMulti.group_interval`，HF #662：同一段字节同时在两端账上），本轮把它接了出来（`HSAnswer.RespSpan`、`HSAnswer.resp_group_span`；按 HS-IV-H 的 HS-F96，`RespSpan` 带响应序号 i 并保留 `group_interval` 的全部对应关系），但没有在上面建安全结论；组内单条响应的区间仍然没有，客户端状态里也没有逐条响应的字节区间（`ki_owns` 里那条流是存在量化的），这一条登记为 HS-O40。两个前提的约束点也定位清楚了：拒绝记下的方法可以与客户端的不一致（`HSAnswer.framings_can_fail`），服务端记录条数可以超过客户端请求条数（`HSAnswer.log_length_unbounded`）——后者**不是** `Steady` 失效，同一状态里 `s_done = 0`，`Steady` 的数值界照样成立（`HSAnswer.two_ref_meets_steady_bound`），所以日志长度界（HS-O39a）与响应决定数量界（HS-O39b）要分开登记。这些都是**状态级**见证，是否有 `JRun` 能到达没有证（HS-O38、HS-O39a），因此它们不是走私见证，也不能用来否定必要性：`NoRefusal`、`Steady`、`Framings` 的必要性都仍然 OPEN（HS-O41）。响应的四个阶段分开登记（已决定 `HSAnswer.RespDecided`、已开始、已完整写出、客户端已记录，关系见 `HSAnswer.resp_stages`），`resp_closed_no_answer` 只说关闭后不再有新的响应决定，不排除仍有剩余字节送出（`HSAnswer.resp_closed_may_write`）。与 `SKHist.core_h1` 的 `DCore` 没有建立任何对应，HS-F81 的四条门槛原样保留。见 [`hs-iv-g-v1.md`](hs-iv-g-v1.md)。

<!-- entry results-main 1260 -->

- **HTTP 标准安全性 HS-IV-H（HS191–HS200）。** 本轮做的是上一轮留下的拒绝路径，结论有三条。**第一，`HFMulti.Framings` 可能失效的范围被精确定位了**：把 `HFServerConn.log_refused_at`（第 `i` 条拒绝是在「前 `i` 条记录结束处」的字节上做的）与 `HFMulti.texts_nth` 接起来，`HFDuplex.refused_method` 就能用，于是记录里的方法要么就是客户端那条请求的方法，要么既不是 HEAD 也不是 CONNECT（`HSRefuse.conn_refused_method`）；所以 `Framings` 只剩一种失效方式——HEAD 在请求行被读出之前就被拒绝——把它单独命名（`HSRefuse.HeadKnown`）就有 `JRun ∧ HeadKnown ⇒ Framings`（`HSRefuse.conn_framings`），没有 HEAD 请求时则由 `JRun` 单独推出（`HSRefuse.conn_framings_no_head`）。反方向不需要任何前提（`HSRefuse.framings_head_known`），所以在可达运行上两者**等价**（`HSRefuse.head_known_iff`）：`HeadKnown` 仍然是一个附加条件，本轮并没有把这个前提消掉。**第二，两个计数界要分别判定**：还在读取的序列里每条记录都消费了一整条消息，而在客户端的字节上每条这样的消息正好是它的一条请求，所以读取中 `length (s_log) ≤ length (c_sent)`（`HSRefuse.reading_count`、`conn_log_reading`），一般情形是 `≤ length (c_sent) + 1`（`HSRefuse.conn_log_bound`）；**而 `Steady` 要的那条数量界在可达运行上会被超出**（`HSRefuse.ref_run`、`HSRefuse.done_can_pass_sent`：服务端认定输入已结束，在零字节上按 `SS_incomplete` 记下一条 400 并**决定**它的响应，于是 `s_done = 1 > 0 = length (c_sent)`；那条状态里 `s_out` 仍是空的、字节还在 `s_left`，所以被突破的是已决定响应组数，不是已写出字节），`+1` 这个界因此是紧的（`HSRefuse.log_can_pass_sent`）。要分清两件事：**`Steady` 的普遍成立性判为 NO，而响应归属完整性的普遍成立性仍然 OPEN**——同一条见证上 `RespAttrib` 与 `RespExact` 其实都成立，只是两个量化范围都空（`HSRefuse.resp_integrity_without_steady`），于是全域逐执行意义下 `Steady` 与 `NoRefusal` 都不是必要条件，但这条结论依赖空真。偏差被限死：超出客户端请求的那条记录一定是拒绝、一定是最后一条、一定在下标 `length (c_sent)` 上，且那时服务端已不在读取（`HSRefuse.conn_log_extra`、`conn_done_cases`）。**第三，上一轮三条结论的前提换成了 `Steady ∧ HeadKnown`**（`HSRefuse.resp_attrib_head`、`resp_stages_head`、`resp_group_span_head`），其中响应组字节区间按 HS-F96 改写成带响应序号、并保留 `HFMulti.group_interval` 全部对应关系的形式（`HSAnswer.RespSpan`）；一条运行上两个方向并排的结论是 `HSRefuse.hs_conn_answer`。见 [`hs-iv-h-v1.md`](hs-iv-h-v1.md)。

<!-- entry results-main 1261 -->

- **HTTP 标准安全性 HS-IV-I（HS201–HS208）。** 上一轮的区间命题带上了响应序号，本轮把那段偏移上的**字节**说完，并查清 `HFMulti.Steady` 的用途。**第一，区间上两端的字节是同一串**：`HFMulti.group_interval` 的两条等式里 `v0` 与 `w` 同一，抽成只讲字节的 `HSSpan.SpanAt` 后即得按偏移取字节的相等（`HSSpan.span_at_bytes`、`HSSpan.resp_span_at`、`HSSpan.resp_span_agree`）——第 `i` 个已完成响应组在服务端写出流与客户端已收入流的同一对偏移上完全相同。**第二，区间不会移动**：`HFMulti.interval_kept` 对中间步骤不加条件（写、读、关写侧、关闭都在内），但它的偏移是重新存在量化的；本轮用 `c_sent`／`s_said` 只增（`HFMulti.completed_kept`、`HSSpan.grows_firstn`）＋`HFMulti.gtexts_unique` 定住 `v0`，用 `HFMulti.grows_nth`＋`HFMulti.wrote_unique` 定住 `w`，证明后继状态里是**同一对偏移**（`HSSpan.resp_span_fixed`、`resp_span_kept_agree`）。跨状态的四段字节相等与序号对应都直接写进了结论：`c_all[a:b] = s_out[a:b] = c_all'[a:b] = s_out'[a:b]`，而且该序号上的请求与响应组记录没有变（HS-F97）。**第三，现有 HF 定理离不开 `Steady`，但「消不掉」没有被证明**：它们全部经由 `HFMulti.steady_minv` 或 `steady_xinv`，二者都是对 `Steady` 本身的归纳，所以照原样用就必须带着它；**这不等于不存在别的证明可以去掉它**，也不等于 `Steady` 对响应方向是必要的，准确的说法是「目前尚未找到消除 `Steady` 的证明」（HS-F98）。能给的是充分条件，现在有三条——没有拒绝（`HSAnswer.jrun_steady`）、每个相关状态都满足数量界（`HSSpan.jrun_steady_if`）、每个相关状态服务端都还在读取（`HSSpan.jrun_steady_reading`，由 HS194 得到）；这里「每个相关状态」量化的是所有从初态可达、且还能到达目标状态的中间状态，比「某一条给定路径上的状态」更宽（HS-F99）。汇总定理 `HSSpan.hs_conn_span`。见 [`hs-iv-i-v1.md`](hs-iv-i-v1.md)。

<!-- entry results-main 1262 -->

- **HTTP 标准安全性 HS-IV-J（HS209–HS216）。** 连接级响应进入 HF 之前，先把严格归属命题固定下来，并把字节区间与客户端自己的记录接上。**第一，严格归属命题单独固定**：`HSParse.StrictAttrib` 要求客户端记在第 `i` 个请求名下的每条响应都来自服务端对第 `i` 条记录的决定，并且该序号上客户端自己的请求列表里确有一项；两处不能多读——`nth_error (c_sent k) i = Some q` 只说明该请求已被**登记**（`HFClientConn.KStep` 的 `K_start` 与 `K_write` 是独立构造子，不等于字节已发出），`RespDecided` 与 `SentAs` 只是在同序号记录里找出一条**匹配**的响应，不是唯一来源，所以 HF 引入连接级响应后必须另行检查响应**来源**。请求那一半在任意可达运行上无条件成立（`HSParse.conn_got_request`，只用 `HFClientConn.client_owner` 与 `HFClientConn.Owns` 定义里带的 `nth_error`），因此在运行上该命题与 `HSAnswer.RespAttrib` 等价（`HSParse.strict_attrib_iff`）——固定是**定义层面**的，没有证出更强的东西，但它使得将来「允许连接级例外」的版本不能替换它，并且指明连接级响应只可能破坏「记录 `i` 决定了它」那一半，不会破坏「序号 `i` 上有请求」那一半。现在站得住的两类运行是没有拒绝与 `Steady ∧ HeadKnown`（`HSParse.strict_attrib_no_refusal`、`HSParse.strict_attrib_head`）。**第二，区间与客户端记录在同一响应组上对接**：`HSParse.resp_span_parsed` 让 `HSSpan.resp_span_fixed` 与 `HSAnswer.RespExact` 在同一个 `ws` 上相遇，字节级的那段 `w` 与记录级的客户端记录第一次出现在同一条定理的结论里；桥是 `ws` 而不是作用在区间上的解析函数，「客户端对 `[a, b)` 的解析结果等于该请求名下的记录」仍未证明（HS-O48）。**第三，五个阶段分开**：决定、开始写、写完、字节到达两端账上、客户端记录与归属，在已完成的响应组上同时成立（`HSParse.resp_five_stages`），但这是五个不同的命题，没有一般的重合。汇总定理 `HSParse.hs_conn_strict` 把安全命题与严格归属并排陈述，`HeadKnown` 只进 `Steady` 那一项——请求方向无走私的强度仍然只依赖 `HFConn.JRun`。严格一侧是**条件性**结论，全域判定仍是 HS-O42。见 [`hs-iv-j-v1.md`](hs-iv-j-v1.md)。

<!-- entry results-main 1263 -->

- **HTTP 标准安全性 HS-IV-K（HS217–HS224）。** 上一轮把区间与客户端记录接在同一条定理里，桥却是服务端那一项响应序列而非解析，HS-O48 因此留着；本轮沿 `HFDuplex.wrote_all` 把解析一侧做到现有 HF 结果的尽头。**第一，区间的字节解析回该响应组本身**：`HSAnswer.RespSpan` 本来就带着 `HFDuplex.Wrote … false h`（`HSRead.resp_span_wrote`），因为只谈已完成的组，`wrote_all` 的那条前提自动满足，后续字节任意，于是按 HF 客户端读取语义这段字节解析成的记录恰好是该组（`HSRead.span_answers`、`HSRead.resp_span_answers`），而且**消费恰好到区间末尾**——结论里的 `([], after z h)` 既说请求表读空，也说剩下的正是后续字节。消费终点按强度分开公布：任意完整解析的剩余字节恰好是该区间之后的字节（`HSRead.span_rest`，经 `HFDuplex.answers_wrote`，只覆盖 `CNext` 与 `CSwitched`；完整解析停在 `CStop` 时状态不携带剩余字节，说不出），`CKeep` 下存在恰好消费该区间的运行（`HSRead.span_consumed`，存在性），两次完整解析停在同一位置（`HSRead.answers_one`）；任意**实际运行**的消费偏移与区间一致仍 OPEN。**第二，存在一条运行把这组响应原样记下来**：站在区间起点、还等着这个请求的客户端，经 `HFClientConn.answers_run` 有一条后继运行使记录正好多出这组响应本身，而不是它的 `HFDuplex.SentAs` 副本（`HSRead.span_records`、`HSRead.span_got_exact`）；这是**存在性**结论，不是说任意运行都这样记，适用域也很窄——`c_wait k = [q]` 限定只有一个等待中的请求，不覆盖流水线状态，而且没有证明每个 `RespSpan` 之前都存在满足这些前提的起始状态；`RespSpan` 描述的状态已经读过该组，与「站在起点」的状态是不同时刻。**第三，解析一侧是确定的，缺口不在解析**：同一串字节针对同一请求的任意两次完整解析逐条 `rsp_sim` 并停在同一字节（`HSRead.answers_one`、`HSRead.span_read_back`，经 `HFAssoc.answers_exchange` ＋ `Response.exchange_unique`）；组内临时响应也在覆盖范围内（`HSRead.span_group_interim`，100 Continue ＋ 最终响应）。因此 HS-O48 拆成 **HS-O48a（四项，已证）** 与 **HS-O48b（任意运行上的实际记录，仍 OPEN）**，后者再分为 **HS-O48b-1**（任意运行上的记录与该组**语义一致**，`Forall2 rsp_sim`，安全主线优先）与 **HS-O48b-2**（字面相等，次要），缺的是反方向的「运行 → `Answers`」引理（HS-O50）。`HSRead.sent_as_not_eq` 只说明 `SentAs` **作为关系**严格弱于相等，并未在可达运行上造出这样一对，所以不能据此断言内容截断就是障碍。汇总定理 `HSRead.hs_span_read`。见 [`hs-iv-k-v1.md`](hs-iv-k-v1.md)。

<!-- entry results-main 1264 -->

- **HTTP 标准安全性 HS-IV-L A 组（HS225–HS231）。** 上一轮的解析一侧只在**一个**等待中的请求上成立，本轮把这个限制去掉，并钉死运行在一个已写出响应组的前端做不到什么。**第一，队首请求的响应组在有等待队列尾的情况下照样读回来**：同一个对 `HFDuplex.Wrote` 的归纳带着任意等待队列尾 `os`——`A_final` 的递归落在 `HFAssoc.Answers` 的 `A_here` 构造子，而它对任意等待队列都成立，所以尾巴全程不动（`HSPipe.wrote_all_wait`、`HSPipe.span_answers_wait`），运行一侧随之推广（`HSPipe.span_records_wait`、`HSPipe.span_got_exact_wait`）；前提是 `c_wait k = q :: os`，所以证明的是**当前队首**那条请求的组可以完整读取，后面允许排着任意多条等待请求，仍然要求客户端**站在该组首字节**、该请求名下还没有记录，也仍然没有证明每个 `HSAnswer.RespSpan` 之前都存在这样的起始状态，更没有证明从流水线初始状态经过前面所有响应组之后任意指定序号的那个组都能正确读取。**第二，三种收尾分开**（`HSPipe.span_end_cases`）：`CKeep` 给剩余字节，`CTunnel` 给剩余字节与切换，`CClose` 只给 `MClosed`——`CStop` 本来就不携带剩余字节。**第三，组前端做不到两件事**：读成别的响应（`HSPipe.group_first`、`HSPipe.group_step_first`，经 `HFDuplex.front_read`；证明把 `HFClientConn.KStep` 的十个构造子逐一看过，只有 `K_interim` 与 `K_final` 会给记录表添项），以及拒绝并跳过它（`HSPipe.group_no_skip`：`HFClientRead.ClientSays` 的 `CS_refuse` 构造子要求「再来多少字节都解析不出响应」，而已写出的组前端解析得出，所以 `HFClientConn.KStep` 的 `K_skip` 构造子在组内不可达）。这两条的适用域都是**完整响应组已经位于输入前端**的状态，不覆盖只收到部分字节的中间状态；`HFMulti.no_refuse` 已经给出更一般的形式（输入可以是尚未收齐的前缀），连同 `HFMulti.no_refuse_close` 可以直接复用，本轮没有重复证明也没有把结论扩到那里。另外备齐 HS232 的两条通用引理：`HSPipe.answers_keeps`（后续字节到达、输入结束被获知都不推翻已有解析，经 `HFClientRead.client_keeps`）与 `HSPipe.answers_compose`（两条派生首尾相接，序号用 `A_final` 的次数对齐）。HS232 与 HS-O48b-1 在本轮范围内仍 **OPEN**，缺口已缩小为「站在剩余后缀上」的运行归纳；按评审的要求，排除 `K_start`、`K_extra` 不作为最终定理的外部前提，而要证明不变量在这两步下保持——`K_start` 往 `c_sent` 与 `c_wait` 各加一条，`c_owner` 与队首都不变。见 [`hs-iv-l-a-v1.md`](hs-iv-l-a-v1.md)。

<!-- entry results-main 1265 -->

- **HTTP 标准安全性 HS-IV-L B 组（HS232）。** A 组钉死了「运行在一个已写出响应组的**前端**做不到什么」，但没有把它们接成沿运行的归纳；本轮补上这条归纳，HS232 完成。**结论是：客户端在一个响应组上记下的，就是这个组**——只要运行从该组第一个字节开始、该请求名下还没有记录，那么沿任意一条 `HFClientConn.KRun`，客户端在该请求序号下的记录始终是这个组的一个前缀，逐条 `Response.rsp_sim`（`HSTrack.group_run`）；一旦客户端走到下一条请求（`c_owner` 前进一格），记录就是整个组，不多不少（`HSTrack.group_run_passed`），这就是 HS-O48b-1 在单条请求上的判定，另有记录数不超过组内响应数（`HSTrack.group_run_bound`）与按条数对齐的版本（`HSTrack.group_run_exact`）。**中间状态没有附加前提**：读组期间可以有新字节到达、可以发出新请求、可以写、可以转静默、可以获知输入结束、可以关闭，结论都不变——A 组报告预告的「按每个中间状态量化 `c_sent`、`c_all` 不变」这两条前提最终没有出现在定理里。做法是把不变量 `HSTrack.GroupAt` 写成「已记下的前缀（逐条 `rsp_sim`）＋ 仍在客户端前方、本身也是一个 `HFDuplex.Wrote` 组的后缀」，后一半正是 `HFDuplex.Wrote` 的 `W_interim` 构造子的递归前提，于是归纳假设能原样复用；组后面的字节、队列里排在后面的请求、读到第几条，都由存在量词放掉。`HFClientConn.KStep` 的十个构造子逐一过：只有 `K_interim` 与 `K_final` 给记录表添项（都经 `HFDuplex.front_read` 对上组里的下一条），`K_skip` 由 A 组的 `HSPipe.group_no_skip` 排除，`K_extra` 由「队列非空」排除，`K_start` 让 `c_sent` 与 `c_wait` 同时加一而 `c_owner` 不动，其余五个不碰相关字段；`c_owner` 的算术由 `HFClientConn.KInv` 的 `ki_waits` 给出，这也是定理带 `KRun c cfresh k` 的唯一用处。整条流水线的串接、`d = true`（以关闭收尾的组）、字面相等（HS-O48b-2）仍 OPEN。本轮没有改 `HFMulti`，也没有经过 `HFAssoc.Answers`。见 [`hs-iv-l-b-v1.md`](hs-iv-l-b-v1.md)。

<!-- entry results-main 1266 -->

- **HTTP 标准安全性 HS-IV-L C 组（HS-F107 的缺口）。** A 组证明的是**当前队首**那条请求的组能完整读回，B 组的 HS232 把一个组沿整条运行跟住，但给不出**交接状态**——该组读完、客户端正站在下一个组首字节的那个状态。本轮补上它：`HSChain.group_hand` 说若运行越过了这条请求，途中就存在这样一个状态，在那里该组已整组记下（逐条 `Response.rsp_sim`）、客户端站在该组之后的字节上、归属序号恰好前进一格、下一条请求名下还是空的；交接把「读组期间到达的字节」与「读组期间新发出的请求」分别吸收进 `c_in k1 = z ++ y` 与 `c_wait k1 = os ++ os1`，所以 HS-F109 要求不禁掉的那些正常流水线行为都在里面。沿请求列表迭代即得 `HSChain.groups_run`：若输入里排着 `qs` 这串请求各自的响应组（`HSChain.WroteSeq`，每组各自选择自己的收尾，所以「前两组 `CKeep`、第三组 `CClose`」这类序列在内），那么**每一条已越过序号的请求**，它名下的记录就是**它自己那个组**，顺序一致，逐条 `rsp_sim`——这正是 HS-F107 指出「尚未证明」的那条，中间状态仍无附加前提；同一条结论也直接写在 `HFMulti.GTexts` 上（`HSChain.wrote_seq_snoc`、`HSChain.gtexts_wrote_seq`、`HSChain.groups_run_gtexts`）。`c_owner k + j < c_owner k'` 是前提，所以这是安全性而不是推进性：本轮**没有**证明客户端一定能越过每一个请求。沿途另证两条本身就该有的事实：归属序号沿运行不倒退（`HSChain.owner_mono`），已经落在更早请求名下的记录此后不再被动（`HSChain.got_keeps`）。仍然要求**所有**这些组的字节在起始状态就已在缓冲区里（读组期间新到达的字节允许，但「第 j 个组到客户端读到那里时才到」不在结论内，那需要「从组首响应的真前缀上读不出响应」这条，本轮没做）、客户端站在第一个组的首字节、**当前**序号名下还没有记录（更高序号不可能有记录是 `HFClientConn.KInv` 的 `ki_owns` 的推论，`HSChain.got_above`，不再写成前提）、每个组的 `d = false`（即该组不以连接关闭定界，末条响应仍可带 `CClose`）。字面相等（HS-O48b-2）与记录到服务器日志 `s_said` 的对应仍 OPEN。见 [`hs-iv-l-c-v1.md`](hs-iv-l-c-v1.md)。

<!-- entry results-main 1267 -->

- **HTTP 标准安全性 HS-IV-L：接入 HS-O44，三条归属命题各自判定（HS233–HS240）。** HF 的 O44 修改让服务器可以在没收到任何请求的连接上写出自己的 408（`HFSeq.entry` 的 `Idled` 构造子），而客户端会把它记在自己第一条请求名下。本轮按评审要求把归属拆成三条命题分别判定，**三条都保留、互不覆盖**。**第一，冻结的 `HSParse.StrictAttrib` 一字未改，而且看不见这次交叉**：它比较的是同序号的 `c_sent` 与 `s_said`，连接级响应恰好也占住一个序号，所以在 HF 的空闲见证 `HFMultiEx.idle_crosses` 上它照样成立——这一点本轮已机证，因此可以明确记录它不是检测这类交叉的工具。**第二，`HSAttrib.RequestAttrib`（响应来自服务器日志里那条请求的请求级记录）判定为 NO**：同一条见证就是反例（`HSAttrib.request_attrib_fails`），日志第 0 条是 `Idled m`、`HFSeq.asked` 为假，于是「即使双方都遵守形式化 HTTP 语义，客户端记下的响应也未必是服务器针对对应请求产生的响应」成为机证结论；正面条件是服务器既无请求级拒绝也无连接级应答（`HSAttrib.request_attrib_no_refusal`，新定义下 `HSAnswer.NoRefusal` 也排除 `Idled`）。**第三，`HSAttrib.ExceptionAttrib`（允许「连接自己的记录」作为具名例外）判定为 YES**：凡冻结命题成立处它都成立（`HSAttrib.exception_attrib_head`，前提与冻结命题完全相同），例外条款是具名的——该记录是 `Idled`、是日志最后一条、服务器已停。支撑的是数量界 `HSAttrib.log_bounds`（请求级记录的序号落在客户端请求范围内、非请求级的只能是最后那条、总数至多「请求数＋1」，经 `HFMulti.conn_asked` 与 `HFMulti.conn_log_split`）与 `HSAttrib.resp_read_entry`（有记录的序号在日志里一定有记录）。另外两条：`JRun → Steady` 重新判定仍是 NO（`HSAttrib.jrun_not_steady`），以及**在 `RequestAttrib` 失败的那条运行上请求方向的 SD 1.0 边界安全照旧成立**（`HSAttrib.idle_no_smuggling`，经 `HSJoint.hs_conn_no`）——交叉存在，但它本身不是 SD 1.0 请求走私；SD-II 一侧该不该判它不安全仍 OPEN。**第四，例外归属与冻结归属在可达运行上是同一条命题**（`HSAttrib.exception_strict_iff`：`JRun` 下两者等价）——例外条款要求的结构条件已经由 HF 的执行语义保证，所以 `ExceptionAttrib` 的贡献是讲清楚冻结命题允许哪种来源，而不是逻辑上更强；由此 `JRun → ExceptionAttrib` 与 `JRun → StrictAttrib` 一样仍 **OPEN**。**第五，请求级归属缺的是什么，现在是充要的**：`HSAttrib.NoIdleRead`（客户端的记录都不落在连接自己那条记录的序号上）满足 `JRun → (RequestAttrib ↔ StrictAttrib ∧ NoIdleRead)`（`HSAttrib.request_strict_iff`），于是在同序号归属已经成立的域内 `RequestAttrib ↔ NoIdleRead`（`HSAttrib.request_iff_no_idle_read`）——这是该执行域内的充要条件，不是协议层面的最小实现约束；更弱的充分条件是只排除连接级记录而允许请求级拒绝（`HSAttrib.request_attrib_no_idled`：`JRun ∧ HeadKnown ∧ HFMulti.NoIdled → RequestAttrib`，经日志只追加、`HFMulti.conn_log_split` 的数量界与 `HSSpan.jrun_steady_if` 恢复 `Steady`）。**第六，交叉在连接完全关闭之后依然存在**：`HSAttrib.request_attrib_fails_shut` 在 `HFMultiEx.idle_shut`（服务器 `WShut`、客户端 `EFin`）上给出同样的四项判定，所以它不是中间状态的观察假象。没有删除 408、没有重新标记来源、也没有加强 `Steady`。见 [`hs-iv-l-o44-v1.md`](hs-iv-l-o44-v1.md)。

<!-- entry results-main 1268 -->

- **HTTP 标准安全性 HS-IV-L：部分到达，以及记录不变量升级到 `rsp_sim`（HS243–HS245、HS248–HS250）。** 两件事。**第一，把「整组八位组已经在缓冲区前端」这个前提往回推了一步**：一条只到了一半的响应，客户端既读不出来（`HSPartial.front_cut`、`HSPartial.no_early_read`——一次成功的读恰好消耗掉首条响应的全部八位组，所以输入短于它就读不出来），也不能拒绝并跳过（`HSPartial.no_early_skip`，复用 `HFMulti.no_refuse`，不另证）；于是在那种状态下走**任何**一步都不给 `c_got` 添项、不推进 `c_owner`、队首那条请求也还在队首（`HSPartial.partial_no_record`）。这**不是**说客户端只能等：它仍可关闭、可再发请求、可做它自己的步骤允许的任何事；说的是那些步骤都不会**记下**一条响应。**第二，记录不变量从 `HFDuplex.SentAs` 升级到 `Response.rsp_sim`**，消掉了前几轮一直挂着的那条限制。`HFMulti.conn_responses` 按序号把响应对应起来，但 `SentAs` **允许正文被截断、也不约束 trailers**；`HSGot.steady_said_sim` 给的是 `rsp_sim`：版本、状态码、原因短语相等，字段逐项 `fs_sim`，**正文相等**，trailers 逐项 `fs_sim`。见证不用 HF 再改语义就已经在里面：`HFMulti.read_case` 对每一次读都交出服务器一侧的 `RspOctets rstrict` 与 `c_in k = u ++ x'`，**只有读到末条并带 `CClose` 或 `CTunnel` 时除外**，而 `HFDuplex.front_read` 把那个见证直接变成 `rsp_sim`。那两种例外把客户端送进 `MClosed`／`MSwitched`，此后 `reads` 永远为假，所以 `HSGot.reads_back`／`HSGot.reads_run`（`reads` 沿步骤、沿运行向后继承）说明**一个仍然能读的状态不可能是经由那两步到达的**——这正是结论里带 `reads k` 的理由。归纳沿 `HFMulti.Steady` 走，不变量是把 `HFMulti.GI` 的关系抽成参数后的 `HSGot.GIR`（那两条结构引理的证明本来就不看关系是什么），每个中间状态的 `MInv` 直接取自 `HFMulti.steady_minv`。归属跟着升级：`HSGot.SimAttrib`、`HSGot.SimExact`（`HSAnswer.RespAttrib`、`HSAnswer.RespExact` 的 `rsp_sim` 版本，经 `HFDuplex.sim_sent` 退回原版，所以是同一条命题的加强而不是换了对象），以及接到上一轮请求级归属上的 `HSGot.RequestSim`（`HSGot.request_sim`、`HSGot.request_sim_no_idled`）：在「记录不落在连接自己那条记录的序号上」的运行里，客户端读到的每条响应都来自那条请求自己的**请求级**日志条目，而且与服务器写下的那条**正文相等**。前提写成 `Framings` 只是归纳要用 `HFMulti.steady_minv`；在可达运行上 `HSRefuse.head_known_iff` 说明 `HeadKnown` 与 `Framings` **等价**，而 `HFMulti.steady_run` 正好给出那条运行，所以同样的结论直接以 `HeadKnown` 为前提成立（`HSGot.steady_sim_head`、`HSGot.steady_said_sim_head`），本轮已达到评审目标的逻辑强度。`Steady` 也不必留着：`HSAttrib.jrun_steady_no_idled`（从 `request_attrib_no_idled` 内部提出来的独立引理）让 `HSGot.request_sim_jrun` 只要 `JRun ∧ HeadKnown ∧ reads ∧ NoIdled`。本轮已达到评审目标的逻辑强度。`Steady` 也不必留着：`HSAttrib.jrun_steady_no_idled`（从 `request_attrib_no_idled` 内部提出来的独立引理）让 `HSGot.request_sim_jrun` 只要 `JRun ∧ HeadKnown ∧ reads ∧ NoIdled`。**这一条同时把 C 组的两条限制消掉了**：`steady_said_sim` 的前提里没有任何「响应字节已经到齐」的条件（它从服务器的 `s_said` 出发），所以前几轮记为后续工作的「接到 `s_said` 的加强版 GI」本轮给出了，而 `HSChain.groups_run` 那条「所有组的字节必须在起始状态就已在缓冲区里」的限制在 `s_said` 这个表述下不存在——分批到达只是以 `HFDuplex.Wrote` 见证为前提的那种表述里的问题。顺带按评审的提法给出请求级记录的**条数**界 `HSAttrib.asked_bound`（请求级记录不超过客户端的请求数，连接级记录不占额度，经 `HFMulti.conn_log_split`），并把三条命题各自最弱的已证条件写成一条 `HSAttrib.hs_attrib_weakest`。评审问的「能不能去掉 `ExceptionAttrib` 对 `Steady` 的依赖」有了确定答案：经 `HSAttrib.exception_strict_iff`，它和「`JRun` 单独是否推出同序号归属」**是同一个问题**，所以那是**一个** OPEN 而不是两个。见 [`hs-iv-l-got-v1.md`](hs-iv-l-got-v1.md)。

<!-- entry results-main 1269 -->

- **HTTP 标准安全性 HS-IV-M：`HFMulti.Steady` 到底用在哪里（HS269–HS272，含 HS274 的收窄）。** 归属命题都挂着 `Steady`——沿途每个状态都要求「服务器已回答的记录数不超过客户端已登记的请求数」——而 `HSRefuse.done_can_pass_sent` 已证 `JRun` 给不出它。本批先把问题缩小。客户端一侧**根本不需要这个界**，这一条现在是机证的：`HSFree.client_step_free` 把 `HFMulti.client_step` 的结论重证了一遍而不收那条前提（HS-F123 整改——上一版的依据「名字没有再出现」不成立，`K_extra` 分支里丢掉 `HFMulti.Ahead` 第二支的那句 `lia` 会从上下文隐式取用它；改用该分支自己的 `nth_error (c_sent k) (c_owner k) = Some q`，空等待队列时那个序号就是请求数，而没有列表在自己的长度处有元素）。服务器一侧则还需要：读 HF 的脚本，`HFMulti.server_step` 只在 `W_answer` 与 `W_switch` 两处用到它，两处是**同一句话**——服务器将要回答的那条记录在同一序号上有客户端的请求。接着证明这件事 `JRun` 自己就给得出：`HSFree.asked_has_request`（经 `HFMulti.conn_asked`，凡是服务器**读成请求**的记录都满足，不需要 `Steady`），唯一的例外是连接自己那条记录——`HSFree.answer_has_request` 把它钉死：没有请求的记录只能是 `Idled`、是日志最后一条、服务器已停，**而且序号恰好等于客户端的请求数**。于是 `HSAttrib.jrun_steady_no_idled` 不是巧合，排除连接级记录正好就是那个界被用来做的事（`HSFree.no_idled_has_requests`）。再加上 `HSParse.conn_got_request` 把客户端记下响应的序号压在请求数**之下**，两者一夹得到 `HSFree.crossing_index_not_read`：**在当前状态，尚无对应客户端请求的那条连接级记录不会被当前的归属命题检查。** 按 HS-F124 这句话只能说到这里，因为定理是**同一个状态内**的，而 `K_start` 之后 `c_sent` 会变长，同一个序号在后继状态里可能进入客户端的检查范围；那条记录的字节与归属关系如何沿后继状态保持是 HS273c，不能由本定理直接消去。这也不等于证明了 HS274——剩下的是「服务器已停之后、请求数以下那些序号」上的归纳（HS273，让 `HFMulti.Ahead`／`HFMulti.GI` 容纳那一个没有请求的序号），本批没有做；`HFMultiEx.idle_crosses` 那条交叉也**不在**这里排除的范围内，它的 `Idled` 序号是 0 而请求数是 1。第 1 节的依据是读 HF 的证明脚本而**不是**机证命题，第 2、3 节才是机证的。见 [`hs-iv-m-free-v1.md`](hs-iv-m-free-v1.md)。

<!-- entry results-main 1270 -->

- **HTTP 标准安全性 HS-IV-M：用 `HFMulti.final_case` 重做末条响应，`reads` 换成 `opens`（HS260、HS261）。** 上一轮把「读完末条就关闭或切换协议」整类排除在外，评审指出这是**过粗**的：`final_case` 的左支（正常定界，带 `RspOctets rstrict` 见证）**完全不约束 `ck`**，只有右支（以连接关闭定界）没有见证。按这个划分重做之后，末条读取分支对 `CKeep`、`CClose`、`CTunnel` 一视同仁地走左支，经 `HFDuplex.front_read` 升级成 `rsp_sim`；排除右支需要的条件弱化成**客户端没有关闭自己这一侧**（`HSGot.opens k := c_mode k <> MClosed`，`HSGot.reads_opens` 说明它比 `reads` 弱，`HSGot.opens_back`／`HSGot.opens_run` 沿步骤与运行向后继承）。于是**协议切换收尾进入了结论**（HS261）：`MSwitched` 满足 `opens`。对外给出 `HSGot.steady_siminv_open`、`HSGot.steady_said_sim_open`、`HSGot.steady_sim_attrib_open`、`HSGot.steady_sim_head_open`、`HSGot.request_sim_open`、`HSGot.request_sim_jrun_open`，原来的 `reads` 版本作为推论保留、陈述一字未改，引用方不必改调用点。**HS262（正常定界但以 `CClose` 收尾）在运行层面仍 OPEN**：`CClose` 必然置 `MClosed`，所以 `opens` 把所有 `CClose` 挡在外面，而正常定界与以关闭定界的读取之后状态上都是 `MClosed`、不总能区分，需要一个运行级前提（HF 已同意从服务器一侧给出 `final_written_closed`）。**HS267 只完成一半**：`reads` 已证**不必要**，但 `opens` 本身是否必要没有证明。见 [`hs-iv-m-open-v1.md`](hs-iv-m-open-v1.md)。

<!-- entry results-main 1271 -->

- **HTTP 标准安全性 HS-IV-M：`Steady` 要的条件只管已回答的那一段（HS274 的第一步）。** `HSAttrib.jrun_steady_no_idled` 要求**整条日志**没有连接自己那条记录，这比证明真正用到的多：按 `HFMulti.conn_log_split`，那条记录坐在序号 `length l` 上，所以 `s_done s <= length (c_sent k)` **只有在服务器已经回答了它时才会被破坏**。于是条件弱化成 `HSFree.IdleUnanswered s := forall i m, nth_error (s_log s) i = Some (Idled m) -> s_done s <= i`，并证出 `HSFree.jrun_steady_idle_unanswered`；`HSFree.no_idled_unanswered` 说明它比 `NoIdled` 弱，HS269 由它推出。它**不是**逐条继承的，而是靠日志只增与 `s_done` 只增（`HSFree.jrun_done_grows`）沿运行向后继承（`HSFree.idle_unanswered_back`）。三条归属结论因此有了新的适用域：`HSFree.strict_attrib_idle_unanswered`、`HSFree.exception_attrib_idle_unanswered`、`HSFree.sim_attrib_idle_unanswered`。**HS274 仍不是判定**：`HSFree.idle_unanswered_weaker` 只在**状态层面**把两个条件分开，不是可达运行；本节只是把反例必须具备的样子再收窄一层——它必须**回答**连接自己那条记录。见 [`hs-iv-m-free-v1.md`](hs-iv-m-free-v1.md) 的补节。

<!-- entry results-main 1272 -->

- **HTTP 标准安全性 HS-IV-M：以关闭定界的读取必有 FIN，于是条件再弱一层（HS-F126，HS262 的一部分）。** `HSGot.byclose_read_fin`：服务器那一组若以连接关闭定界（`HFOctets.ByClose`），读到它的客户端一定已经收到了结束（`e = EFin`）。证明只有两支——客户端这次读若走自定界那一支，就用 `HFClientRead.byclose_only` 配 `byclose_mono` 得到矛盾，这正是 `HFDuplex.cut_read` 里已有的那段推理；另一支直接给出 `EFin`。于是排除 `HFMulti.final_case` 右支的条件放宽成析取 `HSGot.live k := opens k \/ c_end k <> EFin`（`HSGot.opens_live`、`HSGot.reads_live` 说明它更弱，`HSGot.live_back`／`HSGot.live_run`／`HSGot.jlive_back` 沿步骤与运行向后继承；`K_close` 那一步原先是空分支，现在真证了：它只动 `c_mode`，记录不动）。主形式改成 `HSGot.sim_client_step_live`、`HSGot.steady_siminv_live`、`HSGot.steady_said_sim_live`、`HSGot.steady_sim_attrib_live`、`HSGot.steady_sim_head_live`、`HSGot.request_sim_live`、`HSGot.request_sim_jrun_live`，`opens` 版本与 `reads` 版本都成为推论、陈述一字未改。由此 `HSGot.steady_sim_head_unclosed` **覆盖了「正常定界的响应、客户端读完就关闭自己这一侧、但没有收到 FIN」的运行**，不必等 HF 的 `final_written_closed`；没覆盖的是客户端已经收到 FIN 的那些。见 [`hs-iv-m-open-v1.md`](hs-iv-m-open-v1.md) 第 3b 节。

<!-- entry results-main 1273 -->

- **HTTP 标准安全性 HS-IV-M：允许连接级记录越过请求数的不变量（HS273a）。** `HSFree.client_step_free` 已证 `HFMulti.MInv` 的客户端一侧不需要数量界，服务器一侧只用它保证「将要回答的记录在同一序号上有请求」，而唯一可能没有请求的就是连接自己那条 408，坐在序号 `length (c_sent k)` 上（`HSFree.answer_has_request`）。于是给 `HFMulti.Ahead` 加两种情形：`HSIdle.Crossing`（前方那段是服务器为连接级记录决定的那一组，`u` 是客户端已当作无主字节取走的部分，`T` 是剩下的，并且写方不再 `WOpen`——这不是额外假设，而是因为那条记录是日志最后一条且 `E_idle` 总把连接标为 due，`W_answer` 只能以结束写方的方式回答它）与 `HSIdle.Spent`（那一组的字节已经取尽、服务器也写不了更多，所以前方是空的）。`HSIdle.AheadX`、`HSIdle.MInvX` 由此而来，`HSIdle.minv_minvx` 证明它是 `MInv` 的**推广**，`HSIdle.minvx_fresh` 给出初始状态；**HF 的 `MInv` 与 `Ahead` 原定义一字未动**。客户端各步的归类是机证的：不动请求、记录与 owner 的步原样保留（`HSIdle.crossing_client`、`HSIdle.spent_client`），读取步在这一情形下**不可能发生**（它们要求 owner 处有请求，而这一情形说没有，`HSIdle.crossing_no_read`），`K_extra` 把 `c_in k` 整段取走于是已取走部分变长（`HSIdle.crossing_extra`），`K_start` 在**客户端还没取走该组任何字节**时由 `HFMulti.group_client` 与 `HFMulti.ahead_last` 退回 `Ahead` 本身（`HSIdle.crossing_ahead`）。见 [`hs-iv-m-idle-v1.md`](hs-iv-m-idle-v1.md)。

<!-- entry results-main 1274 -->

- **HTTP 标准安全性 HS-IV-M：遵守 `Should` 的客户端取不走那条 408，客户端侧保持成立（HS273c 的第一半）。** HS273a 留下的第一处未覆盖状态（客户端先取走那一组一部分、之后又在同一序号登记请求）按执行域切开：`K_extra` 要 `HFAssoc.Unowned` 且判定不是 `CStop`，而 `HFAssoc.Unowned` 只有三支——`CStop`（排除）、输入是空白、客户端**不**遵守 `Should`。而**一组写出的响应前面不可能有非空的空白前缀**：`HSIdle.blank_rhead_nil` 经 `HSIdle.pline_crlf`（CRLF 开头时 `Spec.pline` 读出的第一行是空的）与 `HSIdle.statusline_nonempty`（状态行不可能为空，宽松那支经 `Abnf.plus_charclass`）得出，`HSIdle.wrote_rhead`、`HSIdle.blank_wrote_nil` 把它抬到整组的层面（`HFOctets.RspOctets` 的 `Spells` 或 `HFOctets.ByClose` 直接给出整段文本的 `Response.RHead`）。于是 `HSIdle.unowned_blank_nil`：遵守 `Should` 的客户端这一步取走的是空的。由此把情形收紧成「一点都没取走」（`HSIdle.Crossing0`、`HSIdle.AheadX0`、`HSIdle.MInvX0`，`HSIdle.crossing0_crossing`、`HSIdle.minvx0_minvx` 接回一般形式），并证出 **`HSIdle.client_step_x0`：客户端的每一步都保持这个不变量，不带任何数量界**。其中 `K_start` 用 `HSIdle.crossing0_ahead` 闭合（夹出 `c_owner k = length (c_sent k)`，再由 `HSIdle.idle_group_client` 把那条 408 按新请求的方法读出来——这一条**不需要 `JRun`**，只要 `Framings`，而且保留原来的 `dd` 标志），读取步由 `HSIdle.crossing_no_read` 排除，`K_extra` 由上面那条取空。见 [`hs-iv-m-blank-v1.md`](hs-iv-m-blank-v1.md)。

<!-- entry results-main 1275 -->

- **HTTP 标准安全性 HS-IV-M：HS274 的二值答案是 NO——宽松客户端能把连接自己的 408 的正文当成别人的响应。** `HSIdle.head_known_not_attrib` 给出一条可达运行（`HSIdle.lax_crossing_run`），在它上面 `HFConn.JRun`、`HSRefuse.HeadKnown`、`HSGot.live`、`c_end k <> EFin` 全部成立，而 `HSParse.StrictAttrib`、`HSGot.SimAttrib`、`HSAnswer.RespAttrib` **同时失败**：客户端在自己第一个请求的序号上记下一条 200，服务器在同一序号上决定的却是连接自己那条 408。两侧配置只说模型里的形式化合规等级：服务器是 `HSRefuse.origin_late`（`k_lv = Should`），客户端是 `cl_lax = mkCcfg RoleUA true Must`（`c_lv = Must`），**这两个等级不等于「完全遵守 RFC」或「遵守所有 MUST」**，它们与 RFC 全部允许行为的对应程度由 HF 的规范符合性工作负责。构造只用到两个响应：`HSIdle.smug_r`（一条普通的 200）与 `HSIdle.r408b`（408 带正文，正文恰好是 `rser smug_r`），`HSIdle.r408b_ok`、`HSIdle.r408b_wrote` 由 `HFAssoc.octets_of` 按 `RSer.rser_ok` 证明它是一组合法的写出（408 可以带正文，`Content-Length` 与正文长度一致，`Connection: close` 与 `HFDuplex.Told` 一致）。九步依次是 `W_take`＋`E_idle`、`W_answer`、`W_write`（408 的头部）、`K_arrive`、**`K_extra`（经 `U_adrift` 把那段头部丢掉）**、`K_start`（在同一序号登记自己的 `GET`，此刻 `c_wait = [] -> c_in = []` 这条前提正好因为上一步成立）、`W_write`（408 的正文）、`K_arrive`、`K_final`（把它读成自己那个 `GET` 的最终响应）。`SentAs` 与 `rsp_sim` 都要求状态码相等，200 ≠ 408。由此还得到：**`HFMulti.Steady` 是承重的**——这条运行满足 `Framings`（`HSRefuse.conn_framings`）与 `live` 却不满足 `SimAttrib`，所以由 `HSGot.steady_sim_attrib_live` 的逆否它不满足 `Steady`（失效处在第 2 步：`s_done` 变成 1 而 `c_sent` 还是空的）；而 `HeadKnown` 在这里是**空成立**的（它只约束 HEAD）。`HSIdle.head_known_not_exception` 经 `HSAttrib.exception_strict_iff` 与 `HSAttrib.request_strict_iff` 把同一条运行搬到另外两种形式上：**HS275（`JRun ∧ HeadKnown → ExceptionAttrib`）也是 NO**——把连接自己那条记录列为具名例外救不回来，因为客户端记下响应的那个序号上**确实有**自己的请求，缺的是服务器在那个序号决定的响应；而 `HeadKnown` 在这条运行上成立，所以 **`JRun → StrictAttrib` 同样是 NO**（HS277 的一半）。收紧版 `JRun ∧ HeadKnown ∧ obeys (c_lv c) Should → StrictAttrib` 仍然 OPEN。见 [`hs-iv-m-lax-v1.md`](hs-iv-m-lax-v1.md)。

<!-- entry results-main 1276 -->

- **HTTP 标准安全性 HS-IV-M：前方的组链可以越过连接自己那条记录（HS273b 的另一半）。** `HFMulti.Later` 的每一节都要求那个序号上有请求，所以 `HFMulti.Ahead` 的第二支串不到连接自己那条 408 之后。`HSIdle.LaterX` 加一个**终止**情形 `LX_idle`：那个序号上没有请求、日志里是 `Idled`、写方已经结束、并且它是链的最后一节。两条都不是额外假设——那条记录是日志最后一条（`HFMulti.conn_log_split`），而 `E_idle` 把连接标为 due，`W_answer` 只能以结束写方的方式回答它。`HSIdle.later_laterX` 说明这是**推广**（HF 的 `Later` 一字未动），`HSIdle.laterX_len`、`HSIdle.laterX_mono` 是基本性质；`laterX_mono` **不允许 `c_sent` 变长**，因为 `LX_idle` 要的「这个序号上没有请求」正是 `K_start` 会破坏的，而那一步由 `HSIdle.idle_group_client` 接手（那条 408 改按新登记的请求读出来，`LX_idle` 变成 `LX_cons`）——这条限制是真实的。由此 `HSIdle.AheadI`（`Ahead` 的第二支，链换成 `LaterX`）、`HSIdle.AheadX1`、`HSIdle.ahead_aheadx1`、`HSIdle.crossing0_aheadx1`、`HSIdle.ahead_aheadi`，**主结论是 `HSIdle.ahead_snoc_idle`**：它是 `HFMulti.server_step_q` 回答一步的对应物——后者要求被回答的序号上**有**请求，前者要求的恰好是**没有**；`Ahead` 的左支落到 `HSIdle.Crossing0`（非流水线），右支落到 `AheadI`（流水线，链由 `HSIdle.laterX_snoc_idle` 接上一节）。`HSIdle.MInvX1`、`HSIdle.minv_minvx1`、`HSIdle.minvx0_minvx1` 把它接回不变量，`HSIdle.minv_answer_idle` 是 `W_answer` 在那条记录上的整步，**不带任何数量界**（`HFMulti.server_step` 在这一步正是用那个界取出请求的）。见 [`hs-iv-m-later-v1.md`](hs-iv-m-later-v1.md)。

<!-- entry results-main 1277 -->

- **HTTP 标准安全性 HS-IV-M：遵守 `Should` 的客户端，归属命题不需要任何数量条件（HS273d，HS274 收紧版 = YES）。** `HSIdle.strict_attrib_should`／`HSIdle.strict_attrib_head_should`／`HSIdle.exception_attrib_should`：`obeys (c_lv c) Should ∧ JRun ∧ HeadKnown → StrictAttrib`（以及 `HSAttrib.ExceptionAttrib`），**没有 `HFMulti.Steady`、没有 `NoIdled`／`HSFree.IdleUnanswered`、没有 `HSGot.live`／`opens`／`reads`，也没有任何数量界**。于是 SHOULD 这条线就是分界线：越过它归属失败（HS274 = NO），守住它归属成立。进位的不变量是 `HSIdle.MInvC`（`HFMulti.GotInv` ＋「前方是组链、末项可以是那条 408」或「客户端正停在那条 408 前面」）。三块都是机证的：（一）把 `HFMulti.read_case` 的链做成参数（`HSIdle.ChainP`、`HSIdle.AheadC`、`HSIdle.read_case_c`），`HSIdle.ahead_aheadc`／`HSIdle.aheadc_ahead`／`HSIdle.aheadi_aheadc`／`HSIdle.aheadc_aheadi` 四条都是**定义相等**，HF 的陈述一字未动；（二）`HSIdle.client_step_x1`：客户端每一步都保持它，`K_start` 用 `HSIdle.laterX_fill`＋`HSIdle.fill_framings`＋`HSIdle.aheadc_client_fill` 把 `LX_idle` 改写成 `LX_cons`，而 `K_final` 里**读完当前这一组之后下一项就可能是那条 408**，于是状态变成 `HSIdle.Crossing0`——这正是 HS273a 一直在找的那个转移；（三）`HSIdle.server_step_free`：服务器每一步都保持它，**不带任何数量界**。`HFMulti.server_step` 用那个界只做一件事（取出被回答的序号上的请求），本文把它换成两件事——写方已结束时取请求与决定组的每一步都要求 `WOpen`（`HSIdle.server_step_shut`、`HSIdle.minvc_mono`），写方还开着时链里不可能有 `LX_idle`（`HSIdle.laterX_open`、`HSIdle.aheadc_open_ahead`、`HSIdle.minvc_open_minv`），于是退回 `HFMulti.MInv` 本身；而**没有请求的那条记录必然是连接自己的 408，它的回答必然结束写方**：只有 `R1_idle` 会写下那条记录，它读 `Reading`、留下 `Halted`，`E_idle` 同时把连接标为 due，而任何往日志里写记录的步都要求 `Reading`（`HSIdle.reads1_entry`、`HSIdle.ends_idle`、`HSIdle.srun_idle_due`、`HSIdle.jrun_idle_due`），再由 `HFMulti.conn_log_split` 它是日志最后一条（`HSIdle.jrun_idle_last`），所以 `W_answer` 只能以 `cl = true` 回答它——**HS273a 以来一直写成显式前提的「写方已结束」，现在是从运行推出来的**。最后 `HSIdle.jrun_minvc` 沿运行归纳（中间状态的 `Framings` 由 `HFMulti.framings_back` 倒推），`HSIdle.gotinv_strict` 说明 `GotInv` 本身就是归属（配 `HFClientConn.KInv` 的 `ki_owns`）。**语义那一层也跟着去掉了 `Steady`**：`HSGot.sim_client_step_live` 一直只要 `HFMulti.MInv`，数量条件是经 `HFMulti.steady_minv` 进去的，把它换成 `MInvC` 之后同一段归纳就能在任意 `JRun` 上跑——`HSIdle.final_case_c`（把链做成参数，`HFMulti.final_case` 的结论里本来就没有链）、`HSIdle.sim_client_step_x`、`HSIdle.siminv_should`、`HSIdle.sim_attrib_should`、`HSIdle.sim_attrib_head_should`：**`HSGot.SimAttrib` 与 `HSGot.SimExact` 在 `obeys … Should ∧ JRun ∧ HeadKnown ∧ live` 下成立**，其中 `HSGot.live` 是实质的（以连接关闭定界的那一组本来就可能被读短，`HSGot.byclose_read_fin`）。**不过两条结论都只到客户端记下的那一条**：`HFDuplex.SentAs` 允许 `rsp_body r = rsp_body r' ++ b`，所以服务端决定的正文仍可能没有被完整传输；`HSAttrib.RequestAttrib` 也仍然是 NO，这一条本轮也机证了：`HSIdle.should_not_request_attrib` 把 `HFMultiEx.idle_crosses`（客户端 `HFMultiEx.cl2` 的等级正是 `Should`）整理成一条独立结论——服务器一个请求都没读到（`s_all s = []`）却为连接自己决定了一条 408，客户端把它记在自己第一个请求的序号上，于是 `HSAttrib.NoIdleRead` 失败、`RequestAttrib` 跟着失败，而 `StrictAttrib` 与 `ExceptionAttrib` 在同一条运行上成立。三条命题的联合判定写成一条：`HSIdle.attrib_should_joint`——`JRun ∧ HeadKnown ∧ obeys (c_lv c) Should` 下 `StrictAttrib`、`ExceptionAttrib`、`RequestAttrib ↔ NoIdleRead`、`live → SimAttrib ∧ SimExact`，`Framings` 由 `HSRefuse.conn_framings` 得到，不是额外条件。**「SHOULD 是分界线」只能读作 HF 当前两个形式化合规等级之间的判定分界**（HS-F128）：反方向 `StrictAttrib → obeys … Should` 没有证，「不存在更弱的充分条件」也没有证。见 [`hs-iv-m-should-v1.md`](hs-iv-m-should-v1.md)。

<!-- entry results-main 1278 -->

- **HTTP 标准安全性 HS-IV-N：HS291 的答案是 NO——遵守 `Should` 的客户端也去不掉 `HeadKnown`。** `HSIdle.should_head_desync` 与两条推论 `HSIdle.strict_attrib_needs_head`、`HSIdle.framings_not_free`：存在一条可达运行（`HSIdle.head_desync_run`，十步 `HFConn.JStep`），两侧的形式化合规等级**都是 `Should`**（客户端与服务端的 `Should` 条件都写进了结论），而 `HFMulti.Framings`、`HSRefuse.HeadKnown` 与五条归属命题（`StrictAttrib`、`SimAttrib`、`RespAttrib`、`ExceptionAttrib`、`RequestAttrib`）**同时失败**。形状是**按方法定界的错位**：客户端流水线一条 `HEAD` 与一条 `GET`，整条写出 `HEAD` 之后，服务器只收到请求行的前两个字节就按模型里**自己对请求目标长度的限制**拒绝（414；这一步的规范依据有实质性疑问，已作为 HS-O51 交还 HF 独立裁决，见下）。此刻还没有任何请求行到达，于是这条拒绝按 `HFDuplex.AnswersFor` 允许的方法分帧（**不是 HEAD**，`HSIdle.answers_pre2`），结尾用 `E_waits`（`HSIdle.then_drain_pre2`）因而 `s_due = false`，**这条 414 不必宣告关闭**；它带正文，正文恰好是一段完整的 200 响应文本（`HSIdle.r414body_wrote`）。客户端把这条 414 读成自己那条 `HEAD` 的响应——对 HEAD 的响应没有正文，不管 `Content-Length` 写了什么（RFC 9112 §6.3 第 1 条，`Response.no_body`）——于是读到头部就停，正文留在输入里，成为它读到的下一条响应，记在自己那条 `GET` 的序号上。服务器决定了一组，客户端记下了两条：序号 1 上 `nth_error (vgroups s) 1 = None`（本运行 `NoPre s`，所以 `vgroups s = s_said s`），所以连最弱的 `RespAttrib` 都失败。**关键在于客户端一步都没有越界**：没有用 `K_extra`、没有 `U_adrift`、没有丢弃任何字节，按自己请求的方法定界正是 RFC 要求的做法。对照 HS274（那条需要客户端丢掉一段无法归属的字节，收紧到 `Should` 就堵死了），这一条堵不住，所以 `HeadKnown` 不是证明的残留。同一条结论里保留了 `~ ChainSmuggling (conn_obs k s) 0`（`HSJoint.hs_conn_no`），把**请求方向的边界安全**与**响应归属失败**正式分开。三个「已到哪一步」在结论里分别有合取项：服务器收到的字节（`s_all s = pre2`）、客户端已写出的请求（`c_out k = head_u`）、已登记但未写出的请求（`c_left k = gu`）——第二条请求只完成了 `K_start`，**没有**写出。顺带闭合 HS-O38（可达运行上 `Framings` 失效）与 HS-O43（HEAD 盲拒在连接层可达）；HS-O39a／HS-O39b 在 HS-IV-H 已闭合，与本轮无关。`HSAnswer.framings_can_fail` 写的是同类性质的失效但用的是 400 拒绝状态，本轮用的是 414，**不声称那个具体状态已被证明可达**。判定是对 **HF 执行域**说的：`∃ e ∈ HF. ¬StrictAttrib(e)` 已证，`∃ e ∈ RFCConformingHTTP. ¬StrictAttrib(e)` **尚未证明**，两者不可合并。见 [`hs-iv-n-head-v1.md`](hs-iv-n-head-v1.md)。

<!-- entry results-main 1279 -->

- **HTTP 标准安全性 HS-IV-N：HS292——客户端侧的充分条件是一步，不是整个合规等级。** `HSIdle.strict_attrib_nodrift`、`HSIdle.sim_attrib_nodrift`：把 `obeys (c_lv c) Should` 换成对一类步骤的一条禁令。整段归纳里那条前提只用在**一个地方**——`K_extra` 那一支、且只在 `HSIdle.Crossing0` 的情形里，用来排除 `U_adrift`。于是定义漂移步 `HSIdle.Drifts`（等待队列为空、输入不是空白、下一状态就是把输入丢掉）与不漂移的运行 `HSIdle.JRunD`，`HSIdle.should_no_drift` 逐一检查十个 `HFClientConn.KStep` 构造子，说明没有别的构造子有这个足迹。新条件**涵盖**旧条件：`HSIdle.should_jrund` 把遵守 `Should` 的每一条运行变成不漂移的运行，`HSIdle.strict_attrib_should_again`、`HSIdle.sim_attrib_should_again` 沿新路线重新证出 HS-IV-M 的两条主定理。并且**严格更弱**：`HSIdle.nodrift_not_should` 给出一条 `c_lv = Must` 的客户端的正常交换（`HSIdle.plain_lax_run`，八步，没有一步漂移），在它上面新定理给出 `StrictAttrib`、`SimAttrib`、`SimExact`，而 `strict_attrib_should` 的前提根本不成立。本轮还把 `HSIdle.exception_attrib_nodrift` 跟着 #690 改成双向形式（`ExceptionAttrib ↔ ReadLogged`）。与 HS291 合起来，HS-F128 要求的限定在客户端一侧有了准确说法：**`~ Drifts` 是目前已证的、更局部的客户端侧充分条件**——已证 `ClientShould ⟹ NoDrift` 与 `NoDrift ∧ HeadKnown ⟹ StrictAttrib`，**没有**证明 `StrictAttrib ⟹ NoDrift`，所以不称它为分界线（HS-F137）。`JRunD` 是起止状态之间的归纳关系，只给出「存在一条无漂移的运行到达该终态」，不断言到达它的所有历史都无漂移（HS-F136）；本轮的安全结论都是终态性质，所以不受影响，但与 SD-II 的带标签执行对接时要保留实际运行历史。HS274 与 HS291 是两类不同的失效来源（客户端丢弃无归属字节／服务器在不知道方法时的分帧依据），但**「至少必须有两个独立条件」不是已证结论**：是否存在一条统一的不变量能同时排除它们尚未判定，接下来按 HS303–HS310 推进。见 [`hs-iv-n-local-v1.md`](hs-iv-n-local-v1.md)。

<!-- entry results-main 1280 -->

- **HTTP 标准安全性 HS-IV-N：HS303–HS308——两项义务各自写成可独立审查的协议性质。** HS292 与 HS291 的陈述还绑在本开发自己的概念上（`HSIdle.Drifts` 是对 `HFClientConn.KStep` 的足迹刻画，`HFMulti.Framings` 直接点名 `HEAD`），本轮各换一种写法。客户端一侧是 `HSIdle.Keeps`：**没有任何一条自己的请求在等的、并且不是空白的输入，不会凭空消失而不被记成一条响应**——只看两个连接状态自己的字段（待读输入、等待队列、已记录的响应），不提合规等级、不提不变量、不提构造子；`HSIdle.keeps_refl` 说明服务器的每一步自动满足它，所以这条义务只落在客户端自己的步骤上，`HSIdle.JRunK` 是逐步满足它的运行（`HSIdle.jrunk_jrund`）。重新表述**没有缩小**已经证明安全的运行域：在客户端真能走的一步上两种读法是同一个条件（`HSIdle.keeps_step`），于是两种运行关系等价（`HSIdle.jrunk_jrund_iff`，HS-F139）。服务器一侧是 `HSIdle.BodyAgrees`：服务器分帧用的方法与客户端在该序号上发出的方法，对**响应能不能带正文**（`Response.no_body`，RFC 9112 §6.3 第 1 条、RFC 9110 §9.3.2）在每个状态码上判断一致——`HSIdle.framings_body_rule` 机证它与 `Framings` **等价**（反向取 `st = 200` 即可），所以这是同一条义务的规范说法，不是加强也不是削弱。它同时读 `s_log` 与 `c_sent`，**是一条跨端条件**，而且 `HFMulti.framed` 只对 `Refused` 与 `Idled` 给出方法，所以准确的名字是**拒绝及空闲响应的跨端分帧一致性条件**（HS-F138）；只依赖服务器自身状态的充分条件由 HS309 从 `HFLimits.LimitsOk` 与 `RefusalStep` 往下推。两项联合推出归属，前提里**没有任何合规等级**：`HSIdle.local_obligations_strict`、`local_obligations_sim`、`local_obligations_exception`（后者按 #690 写成 `ExceptionAttrib ⟺ ReadLogged`）。`HSIdle.local_obligations_not_should` 把**两侧**的等级都换成 `Must`（`HSIdle.plain_both_lax_run`，八步，每步都 `Keeps`），归属仍然成立——这证明的是整体 `Should` 等级**并非必要前提**，不是「两项义务与等级无关」（HS-F140）。各自单独都不够，而且是**互不蕴涵**：`HSIdle.keeps_not_enough`（HS291 的运行每一步都 `Keeps`，`HSIdle.head_desync_keeps`，坏的是服务器的分帧依据）与 `HSIdle.body_rule_not_enough`（HS274 的运行有 `HeadKnown` 因而有 `BodyAgrees`，坏的是客户端丢字节）。两条互不蕴涵各有一条显式推论可引（`HSIdle.jrunk_not_body`、`HSIdle.body_not_jrunk`）。互不蕴涵**不等于**「至少必须有两个独立条件」，后者仍不作判定。判定按执行域分开（HS-F141）：两项联合充分在原始 `JRun` 域与 #709 限制后的执行域上都是 YES，而三条 NO（`Keeps` 单独、`BodyAgrees` 单独、互不蕴涵）只对原始域成立，在新执行域上**待重判**（HS310a、HS310b）——`HFLimits.short_not_ok` 已机证 HS291 的原见证不满足 `LimitsOk`，但排除一个反例不等于全称命题成立。见 [`hs-iv-n-oblig-v1.md`](hs-iv-n-oblig-v1.md)。

<!-- entry results-main 1281 -->

- **HTTP 标准安全性 HS-IV-N：HS309–HS310——修正后的执行域上，响应归属仍然要一条跨端条件。** HF-O51（#709）在执行语义之上加了两条自带规范依据的条件（`HFLimits.LimitsOk`：限额必须落在它所针对的协议对象上；`HFLimits.RefusalStep`：八位组已定下方法时拒绝必须按那个方法分帧），本轮在新执行域上重判 HS291 与 HS274。先把条件绑在**同一条联合运行**上：`HSLimit.JPathD` 就是 `HFConn.JStep`，客户端的每一步不漂移、服务器的每一步保持 `RefusalStep`，并记下实际走过的服务器状态；`HSLimit.jpathd_rfc` 证明记下的那串状态确实是 `HFLimits.RfcRefusalPath`、它的头就是当前服务器状态，并接回 `JRunD`、`JRun`、`SRun`（HS309a，满足「必须对应实际联合运行中的服务器步骤」的要求）。HF 留下的那一层桥接在客户端一侧接上：`HSLimit.limit_refusal_method`、`path_limit_method` 证明**限额拒绝的分帧方法就是客户端在该序号上发出的请求的方法**（用 `HFConn.conn_split` ＋ `HFServerConn.server_log` ＋ `HFSeq.sequence_boundary` 定出读点，再用 `HFClientConn.client_texts`、`texts_nth`、`texts_unique` 消去前缀，`HSLimit.step_request_start`、`step_request_exists`），于是得到服务器一侧的充分条件 `HSLimit.path_head_known` 与合成判定 `HSLimit.path_strict_limits`（`Framings ∧ StrictAttrib ∧ (live → SimAttrib ∧ SimExact)`，HS309b、HS309c、HS310c）。**HS309d**：HS291 的原见证被**配置本身**排除——`HSIdle.srv_lim` 在两个八位组处宣告 414，而那两个八位组是 `"HE"`，此刻没有方法被定下，`HFLimits.short_not_ok` 给出 `~ LimitsOk`，于是这台服务器的任何路径都不是 `RfcRefusalPath`（`HSLimit.head_desync_excluded`）。**HS310a：重判仍然是 NO。** 新见证把 414 换成 RFC 9110 §15.5.9 的 408：服务器 `HSRefuse.origin_late` **没有任何限额**（`LimitsOk` 自动成立），两个八位组进来时没有请求完成所以可以答 408 并继续读（`HSLimit.may_wait_pre2`、`refusal_408_pre2`、`ends_408`），日志项按 GET 分帧而 `"HE"` 不定方法所以 `RefusalEntry` 也自动成立。十步运行 `HSLimit.rfc_desync_path` 与 HS291 同形，`HSLimit.rfc_head_desync` 的结论里两侧都是 `Should`、客户端一步都没有漂移、服务器每一步都满足 `RefusalStep`、限额满足 `LimitsOk`，而 `Framings`、`BodyAgrees`、`HeadKnown` 与五条归属命题同时失败，并专门留了一条 `~ limit st` 说明这条拒绝不是限额拒绝、第 2 节的桥接对它说不上话；请求方向的边界安全照旧保留（`~ ChainSmuggling`）。于是本轮那个核心问题有了答案：**修正后的协议语义本身推不出 `BodyAgrees`**（`HSLimit.rfc_not_body`、`rfc_not_strict`）。**HS310b：HS274 也仍然是 NO。** 它的见证只记 `Idled`，`RefusalEntry` 对 `Idled` 无条件成立，服务器又没有限额，所以服务器路径原封不动留在新域里。判定与路径绑在同一条运行上（HS-F142）：`HSLimit.JPath` 是 `JPathD` **去掉无漂移那一条**、别的一字不改的联合路径关系（`HSLimit.jpathd_jpath`、`jpath_rfc`），`HSLimit.lax_cross_path`、`head_known_rfc`、`rfc_body_not_enough` 都按它陈述，所以服务器的每一步都带着 `RefusalStep`，而不是「另有一条到达相同服务器终态的合规路径」；该运行上 `HeadKnown`、`Framings`、`BodyAgrees` 都成立而归属失败。把它排除在合成判定之外的是客户端那一步，而且指得出来：丢掉 408 头部的那一步正是漂移步（`HSLimit.idle_cross_drifts`）。**HS310d**：三处留口各有机证见证（`HSLimit.rfc_gaps`）——方法未定时的拒绝（`RefusalEntry` 对分帧方法毫无约束，即 HF-O51d）、连接自身的 `Idled` 记录、以及 408 随附的关闭——这是一条**独立策略，不是现行标准的 SHOULD**（HS-F143：RFC 7231 §6.5.7 曾建议随 408 发送 `close`，取代它的 RFC 9110 §15.5.9 已删去该建议，RFC 9112 §9.6 要求的是「打算关闭连接的发送方宜发送 `close`」），HF 在 #709 里正是把它单列为 `HFLimits.CloseOn408` 而没有放进 `RfcRefusalPath`；本轮机证的只有「**这一条具体见证**不满足它」，同类运行是否全部被排除**不作判定**（HS-F144）。判定的域分开写：`∃ e ∈ HF ∧ RfcRefusalPath ∧ NoDrift. ¬StrictAttrib(e)` **已证**，`∃ e ∈ RFCConformingHTTP. ¬StrictAttrib(e)` **尚未证明**，两者不可合并。见 [`hs-iv-n-rfc-v1.md`](hs-iv-n-rfc-v1.md)。

<!-- entry results-main 1282 -->

- **HTTP 标准安全性 HS-IV-O：HS311–HS325——关闭语义封上了 408 那条路线，但它是策略不是标准义务。** 本轮把条件变成路径关系的参数：`HSClose.JPathG`（客户端条件 `P`、服务器条件 `Q` 各作一个参数），`HSClose.jpathg_jpathd`、`jpathg_jpath` 证明 HS309–HS310 的两条关系都是它的**双向**实例，`jpathg_weaken`、`jpathg_both_left/right`、`jpathg_close_refusal`、`jpathg_both_jpath/jpathd` 给出条件的弱化与拆分，于是判定从不离开它所针对的那条运行（HS311–HS313）。关闭条件的效果机证成链：`HFLimits.CloseOn408` 在做出 408 那一步把读取停下；`HSClose.halted_step`、`halted_run` 证明**读取停下之后日志永不再增长**（`HFSeq.Reads1` 里产生记录的构造子都从 `Reading` 或 `Bodying` 出发，从 `Halted` 只有 `R1_halt` 且它不产生记录），所以那条 408 永远是最后一条（HS320）；于是答复它时 `W_answer` 必然走到「这一组结束连接」那一支（`HSClose.answer_due_closes`、`refusal_answer_closes`、`close408_group_closes`，HS314），`Should` 级服务器还必须在该组最后一条响应里声明 close（`HFDuplex.Told`，HS315）；拒绝不可能用隧道组答复，`W_switch` 不是出口（`HFSwitch.refused_not_tunnel`、`HFServerConn.idled_no_tunnel`）。客户端一侧**不需要任何附加条件**：`HSClose.close_stops_client`、`stopped_files_nothing`、`close_stops_filing` 证明它一旦归档了声明 close 的响应，自己的不变量（`ki_told`）就把它放进 `MClosed`／`MSwitched`，此后任何一步都不再归档任何响应（HS316）。连接自身的记录更强：`HSClose.idle_answer_closes` 说它**不需要 `CloseOn408` 这条额外策略**就会结束连接，因为它总是 due 且总是最后一条（`HSIdle.jrun_idle_due`、`jrun_idle_last`）——服务器 `Should` 等级仍是它的前提（HS-F147）。另一面是 `HSClose.idle_head_breaks`：`Idled` 记录是在空白输入上做出的（`HFServerConn.log_idled`）因而不按 HEAD 分帧（`idle_framed`），只要有 HEAD 落在它的序号上，`HeadKnown`、`Framings`、`BodyAgrees` 必然同时失败，而且不需要客户端一侧的任何条件（HS317、HS318）。由此**关闭 HS-F145 的 OPEN，答案是「必要」**：`HSClose.idle_head_path`、`idle_head_witness`、`idle_premise_needed` 给出一条**无漂移**见证（两端 `Should`，服务器每一步同时满足 `RefusalStep` 与 `CloseOn408`，日志里没有任何 `Refused`），`HSLimit.path_strict_limits` 第二项前提去掉就不成立；注意失败的是**条件**而非归属，该运行上客户端尚未归档任何响应，`StrictAttrib` 成立（HS319）。**第一个问题按客户端一侧的条件拆成三档（HS-F146）**：对客户端不作任何要求的那一档判定为 **NO**——`HSClose.jpathg_add_close` 把只约束「追加 `Refused` 408 那一步」的策略加到任何日志里没有这种记录的运行上，于是上一轮 `HSLimit.head_known_rfc` 的见证直接给出反例（`HSClose.close_policy_free_client`、`close_policy_not_strict`）；加上「客户端不漂移」的两档（服务器等级任意／`Should`）仍为 **OPEN**，因为那条见证的客户端恰好漂移（`HSLimit.idle_cross_drifts`）。408 那条路线上要分开说四件事（HS-F147）：HS310a 的**具体见证**已被排除；服务器侧与客户端侧的关闭性质各自成立；**跨端的关闭声明保持尚未证明**——服务器声明 close 的那条响应与客户端在同序号上归档的那条之间，close 字段是否保持，本轮只把它命名为 `HSClose.CloseKept` 并证明 `close_kept_stops`（它正好是 HS315 到 HS316 之间缺的那一步），不能从以 `Framings` 为前提的归属定理借，否则循环；同类运行的普遍排除仍为 OPEN。**第二个问题**按规范原文／HF 的形式化解释／HS 的充分条件三层回答（HS-F149）：`LimitsOk` 与 `RefusalStep` 是有规范依据的 HF 形式化限制，`Told` 是 SHOULD 的形式化表达，`Keeps`／`NoDrift` 是已证可由当前 HF `Should` 客户端推出的**局部充分条件**而非规范原文（RFC 9112 §9.2 的条文与状态转换式的 `Keeps` 之间仍有解释距离），`CloseOn408` 是**额外安全策略而非现行标准的 SHOULD**（HS-F143），`BodyAgrees` 是当前模型无法普遍推出的跨端语义条件——凡用到 `CloseOn408` 的结论都只是关于「遵守该策略的服务器」的结论，不是关于 HTTP/1.1 的结论。HS323 本身是两个问题（HS-F150）：**当前 `HFServerRead.Refusal` 允不允许**非限额非 408 的拒绝在方法未定时做出，是 HS 自己的证明工作，本轮已排除其中两支（`HSClose.prefix_not_hopeless`、`prefix_not_bad_line`、`prefix_refusal_cases`：完整严格请求的前缀上，「再来什么也成不了请求」的两支都不可用），并证明 501 与 417 自己就把方法定下（`unimplemented_fixed`、`expect_other_fixed`、`refusal_open_cases`），只剩 411 与空 Host 的 400 还开着；**规范应不应该允许**才是交 HF 的那一半。HS324 把同一条运行上的两个方向交付 SD-II（`HSClose.sd_two_directions`：请求方向 `~ ChainSmuggling` 与响应方向 `~ StrictAttrib ∧ ~ BodyAgrees` 同时成立），说明已有的请求边界安全结论覆盖不了响应语义失步。见 [`hs-iv-o-close-v1.md`](hs-iv-o-close-v1.md)。

<!-- entry results-main 1283 -->

- **HTTP 标准安全性 HS-IV-P：HS326–HS345——严格响应归属的前提，从「限额状态」放宽到「不是 408」。** 本轮冻结三个执行域（`HSFixed.DomFree`／`DomKeep`／`DomShould`：都带 #709 修正域与 `HFLimits.CloseOn408`，差别只在对客户端的要求与服务器等级），给出包含关系、非空性与「服务器路径就是这条运行自己的」（`HSFixed.dom_should_keep`、`dom_keep_free`、`dom_free_run`、`dom_should_nonvacuous`，HS326–HS328）。**主结果**是拒绝条件的分类（HS329–HS332）：`HFServerRead.ServerSays` 有两支会拒绝，一支经 `Spec.Allowed`，另一支是 §8 对「连接收尾时回应不完整请求」的许可（`HSFixed.refusal_or_closing`）；对前一支，服务器在联合运行里读到的是客户端完整严格请求的前缀或包含它（`HSFixed.text_req`），于是「再来什么也成不了请求」的两支当场出局（`text_not_hopeless`、`text_not_bad_line`），余下的 411、空 Host 的 400、501、417 都是读到完整请求行之后才做出的（`length_required_line`、`empty_host_line`、`unimplemented_line`、`expect_other_line`；411 的头部按 `Spec.lenient` 读，它与 `Spec.lenient_req` 只差字段冒号前空白这一个标志，而该标志在起始行位置不被查询（`Spec.ws_colon_at`），故 `HSFixed.reqline_req`、`reqstart_req` 把行搬了过去），而输入里一旦有完整请求行，`HFDuplex.AnswersFor` 直接把分帧钉死（`HSFixed.mayrefuse_line_method`、`refusal_line`、`open_refusal_method`）。把这件事搬到运行上需要两个守卫——`HSFixed.SeenRefusalStep`：既非限额也非 408 的拒绝是在读侧仍开、且确实收到字节时做出的（状态是限额时 `HFLimits.basis_fixed` 本来就给出这两件事）——于是 `HSFixed.path_refusal_method`、`path_head_known_seen`、`path_strict_seen` 把 HS310c 的前提从「每条拒绝都是限额状态」放宽成「没有 408 拒绝」。**跨端关闭保持在最宽那一档上是 NO**（HS333–HS336）：`HSFixed.close_not_kept` 在 `DomFree` 的那条运行上给出反例（服务器第 0 组是带 close 的 408，客户端在序号 0 上归档 200），`Should` 级服务器上同样成立；但那条见证的客户端是漂移的，所以 `DomKeep`／`DomShould` 上该性质仍是 **OPEN**（HS-F152）。精确归属反过来蕴涵它（`HSFixed.GotDecided`、`got_decided_close_kept`），所以拿它证归属是循环的；非循环的路线是响应层的头部一致引理，而这是 **HS 自己的证明工作、不必等 HF**（HS-F154）：`Response.RHead` 的定义不提请求方法，`Response.RHead_mono` ＋ `Response.rhead_exec_complete`（同一输入上的执行结果唯一）＋ `SpRun.field_values_sim` 已经构成现成套路，`Response.resp_unique` 只对同一方法成立是因为它管整条响应含正文，而这里只需要头部（HS346–HS349）。`HSClose.CloseKept` 现在的写法也强于链条所需（它把一组最后一条响应的声明要求传到该序号下的每一条记录，含中间响应），应改成只针对最终响应（HS350–HS352）。**豁免一个序号确实放宽了条件，但现有归纳套不上**（HS337–HS340）：`HSFixed.HeadKnownBut` 与 `head_known_but_head`／`head_known_but_none`／`head_known_but_equiv` 说明只有当豁免处压着 HEAD 时才真放宽，而 `but_not_enough` 正说明这条放宽有实质内容；本轮**没有证伪**「豁免一个序号 ＋ 别的终止条件 ⟹ 严格归属」，只确定现有定理以整体 `Framings` 为前提因而套不上，需要调整归纳不变量（HS356–HS358，HS-F156）。`DomKeep` 与 `DomShould` 仍为 **OPEN**：`HSFixed.DomKeepSeen`、`dom_keep_seen_strict` 说的是**加了两个守卫之后**只剩两类记录（408 拒绝、HEAD 序号上的连接自身记录），而 `DomKeep` 本身还有第三类——不满足 `SeenRefusalStep` 的拒绝，守卫能否由它推出未判定（HS-F151，HS359–HS360）；条件链本身完整，唯一未证前提是关闭保持（`close408_stops_filing`，HS341–HS342）。服务器等级**弥补不了漂移的客户端**（`HSFixed.dom_free_should_not_strict`，HS343），但它在客户端不漂移时是否起作用仍是 OPEN（HS-F153）。SD-II 的响应侧实例败在同一个见证上（`HSFixed.sd_rv_same_hole`，HS344）——失败的是客户端的读法，不是服务器的记录；两条线的适用域并不相同（`SOResp.inst_attrib_rv` 还要求带标签运行与 `reads`），「HS 建立不起 `Framings` 时 `InstAttribRV` 必然失败」与「HS 放宽后 SD-II 可原样复用」都列为待验证（HS-F155）。见 [`hs-iv-p-attrib-v1.md`](hs-iv-p-attrib-v1.md)。

<!-- entry results-main 1284 -->

- **HTTP 标准安全性 HS-IV-Q（第一批）：HS346–HS355——响应头在方法之外唯一，跨端关闭保持的缺口收缩为一条字节位置条件。** 本轮一条新执行域也没有加。`Response.resp_unique` 只对同一方法成立是因为它管整条响应含正文，而 `Response.RHead` 的定义里没有方法这个参数，于是同一串字节上的两次头部解析必然是同一次解析：`Response.RHead_mono` ＋ `Response.rprofile_le_lenient` 把任意 profile 搬到 `rlenient`，`Response.rhead_exec_complete` 把解析变成只吃输入的一次函数求值，`SpRun.fs_sim` 的对称与传递收尾（`HSRHead.rhead_one`，HS346）。字段层面随之得到取值语义一致（`HSRHead.rhead_field_values`，经 `SpRun.field_values_sim`）与 close 声明相同（`rhead_says_close`，经 `HFDuplex.says_close_sim`），整条响应那一层是 `HSRHead.resp_head_one`：两次 `Response.Resp` 方法不同、profile 不同、是否到末尾不同，仍给出相同版本、状态码、原因短语与相似字段，正文留在外面（HS347）。头部不受后来字节影响（`HSRHead.rhead_more`、`pline_more`、`fields_more` 逐一搬运 `Fields` 的五个构造子），前缀上读出的头部就是任何扩展上读出的头部（`rhead_prefix_one`，HS348–HS349）。**HS-F147 的跨端桥接由此非循环地建立**：服务器按 `RSer.rser` 写出、客户端在以它开头的字节上读出的响应，状态码相同、字段相似、close 声明相同，客户端按哪个方法读都不进入前提（`HSRHead.written_close_kept`、`written_close_stops`，HS350）。按 HS-F152，`HSClose.CloseKept` 的中间响应部分可以撤掉：`HSRHead.CloseKeptFinal` 多一个 `Response.interim` 为假的前提，`close_kept_final`、`close_final_stops`、`close_final_stops_filing` 说明 HS316 那一步照样走得通（HS351–HS352）。剩下的不再是关于 close 的问题，而是字节位置：服务器把响应放上线路只有 `HFOctets.RspOctets` 与 `HFOctets.ByClose` 两种方式，两者都给出「那串字节以该响应的头部开头」（`HSRHead.HeadOctets`、`rspoctets_head`、`byclose_head`、`head_octets_close`，HS353），一组的字节以该组最后一条响应的头部字节结尾（`wrote_last`）且在已写出的文本里占一段（`replies_split`、`replied_wrote`，HS354），于是**服务器那一半的对齐义务无条件成立**（`HSRHead.server_last_head`，HS355）。客户端那一半写成 `HSRHead.GotAtGroup`，在它之下完整的 `HSClose.CloseKept`、408 链条结论与状态码／字段的归属都成立，全程不用 `HFMulti.Framings`（`got_at_group_kept`、`got_at_group_stops`、`got_at_group_head`）。**按组内位置的对应**（HS-F157、HS-F158）：客户端的 `K_interim` 也会归档，所以「每条记录都读自该组最后一条响应」过强，原条件保留，另给按位置的版本——`SOResp.Piece` 就是组内位置，`HSRHead.piece_head`（含单条一组的 `wrote_single_head`）说它的字节以该条响应的头部开头，`GotAtPiece`、`got_at_piece_head` 让每条记录只与**它自己那一条**组内响应一致；`GotPlaced`、`got_placed_piece`、`got_placed_head` 沿用 `SOResp.InstAttribR` 的形状把四项位置写全（组在已写文本里的起点 `HFMulti.GTexts`、响应在组内的起点、组文本同时是两侧字节的开头、客户端读点）。**哪些响应算最终**（HS-F159）：`Response.interim` 与 HF 的 `HFAssoc.is_final`（经 `Response.interim_up`）只在 101 上不同（`interim_up_not_101`、`is_final_not_101`），本轮涉及的拒绝与 408 状态码都不小于 400，两种判定一致（`interim_high`、`refusal_final`、`close_kept_final_hf`）。见 [`hs-iv-q-rhead-v1.md`](hs-iv-q-rhead-v1.md)。

<!-- entry results-main 1285 -->

- **HTTP 标准安全性 HS-IV-Q（第二批）：客户端读取轨迹，以及 HS332 两个守卫的判定。** `HFClientConn.KInv` 的 `ki_suffix` 只说未读的尾巴是已到字节的后缀，对已读过的那一段什么也没说；`HSAlign.client_read_trace` 把它补上——任何客户端运行里 `c_all k = concat us ++ c_in k`，每段要么是客户端在那里读出的一条响应的开头（`HSAlign.ChunkHead`，经 `HSAlign.resp_chunk`、`skipped_chunk`，由 `HFOctets.rhead_cut` 与 `HSAlign.rbody_cut` 对 `Response.RBody` 五个构造子逐一取出；`HFOctets.rsp_octets` 只覆盖未到末尾的情形，故单独证），要么是按 `HFAssoc.Unowned` 丢掉的一段，而 `Should` 级客户端丢掉的段都是空白的（`client_read_trace_should`）。这是 `HFServerConn.Replies` 的客户端对应物。**每一段是什么**（HS-F160）：`HSAlign.CSeg`、`CTrace`、`client_ctrace` 给每段打上三种标签——`CS_got i r`（读出并归档，带序号与记录）、`CS_skipped`（拒收后跳过）、`CS_dropped`（按 `HFAssoc.Unowned` 丢弃），中间与最终由记录自己的状态码分辨（归档只增不减：`kstep_got`、`cseg_mono`）。但**每段占据的字节区间仍然没有记下**，所以两条切分还谈不上对上，区间与组边界的对应是下一轮的事（复用 `SOResp.Piece` 与 `HSRHead.GotPlaced`），也不应把它当作 `HFMulti.Framings` 的替身写进执行域。**两个守卫的判定**：`HSFixed.SeenRefusalStep` 的第二条（输入非空白）**可以整个去掉**，但要说准（HS-F161）：非空与非空白并不等价（`[CR; LF]` 非空却空白），证的是桥接从来只用到非空（`HSLimit.step_request_exists` 末尾推出空输入再矛盾，空白性从未进入，于是 `HSAlign.step_request_ne` 换成 `s_in s <> []` 结论不变），而非空是免费的——每步拒绝都带 `HFServerConn.MayRefuse`，其中本就含 `HFServerRead.ReqBegun`，前半即输入非空（`HSAlign.mayrefuse_nonempty`）；第一条（读侧仍开）**只在状态码为 400 时需要**，因为 `HSFixed.refusal_or_closing` 的 §8 那一支只带 400 或 408（`HSAlign.any_refusal_method`）。守卫因此缩成 `HSAlign.Seen400Step`，HS332 的三条结论与 HS341 的 YES 原样搬过去（`seen_of_seen400`、`path_refusal_method_400`、`path_head_known_400`、`path_strict_400`、`DomKeep400`、`dom_keep_seen_400`、`dom_keep_400_strict`），**HS-F151 的第三类收缩为一种情形**：读侧关闭后的 400 拒绝；其中只有 §8 那一支是 HS323 交 HF 裁决的问题，普通拒绝（经 `HFServerRead.Refusal`）对连接结束状态没有要求，两者分开写在 `HSAlign.close_400_cases` 与 `close_400_ordinary`（HS-F162）。见 [`hs-iv-q-align-v1.md`](hs-iv-q-align-v1.md)。

<!-- entry results-main 1286 -->

- **HTTP 标准安全性 HS-IV-Q（第三、四批）：同一字节起点读出同一个头部，以及归纳里框架一致性的位置。** 前三批把响应归属收缩成「客户端读出该记录的那一点是不是服务器那条响应的起点」。`HSPlace.begins_common`（经 `app_eq_app`）说同一串字节的两个开头总有一个是另一个的开头，于是两侧的头部解析按哪边更长分两种情形，各用一次 `HSRHead.head_octets_close` 或 `rhead_prefix_one`，得到 **`HSPlace.head_same_start`：起点相同就读出同一个头部**——不要求客户端读到服务器那条响应的末尾、不要求同一 profile、不要求对请求方法有共识，也完全不用 `HFMulti.Framings`；正文不在内，这正是它不需要「读到末尾」的原因，也说明走私不来自头部读错而来自**起点选错**。`HSPlace.place_head` 把它写成两侧偏移量（等长前缀相同是 `prefix_at_length`，已收字节是已写字节的开头来自 `HFConn.conn_ends`），`HSPlace.GotAtOffset` 是带区间的条件，HS-F158 的四项都在里面（组起点、组内起点用 `SOResp.Piece`、客户端读点、偏移量关系），`got_at_offset_head`／`got_at_offset_close`／`got_at_offset_stops` 给出每条记录与**它自己那一条**组内响应的一致以及接到 `HSClose.close_stops_client` 的结论；**偏移量相等**在不变量的 `HFMulti.Ahead` 那一支上按构造成立（`HSAhead.wrote_first_head`、`aheadi_read_head`、`ahead_read_head`），于是 `HSAhead.read_head_or_crossing` 给出二值结论：**读点上的响应就是该组下一条尚未归档的响应，除非运行处在 `HSIdle.Crossing0` 交叉态**，陈述里没有任何分帧条件——也就是说这一层的**定理签名**缺的不是「分帧一致」而是「不在交叉态」——不变量 `HSIdle.AheadC` 的内部仍然要求剩余响应组能按客户端请求的方法解释为合法写出，签名上去掉 `Framings` 不等于不变量不再要求方法分帧一致；交叉那一支在当前序号上有已发出请求时自己会关掉（HS363）。**归纳里框架一致性用在哪**（HS356–HS358）：`HSMinv.FramingsAt` 是逐序号版本，`IdleFramings` 只要求连接自身记录（`Idled`）那些序号——**客户端一侧只用到后者**（`idle_group_client_idle`、`crossing0_ahead_idle`、`fill_framings_idle`、`aheadc_client_fill_idle`、`client_step_idle`，脚本是 `HSIdle.client_step_x1` 的副本，HSIdle 未改），`MixRun`、`mixrun_minvc`、`mixrun_strict` 说明这样的运行照样带着 `HSIdle.MInvC` 并给出严格归属，`HSIdle.jrun_minvc` 是每步都要全局条件的特例；**服务器一侧仍要全局条件，但也只用在它答复的那个序号**（`HFMulti.group_client`，`HSMinv.ServerNeeds`），`mix_client_but` 说明被豁免的序号上没有连接自身记录时客户端各步对它毫无要求。见 [`hs-iv-q-place-v1.md`](hs-iv-q-place-v1.md)。

<!-- entry results-main 1288 -->
### HS-IV-Q 第六批（按 F165–F169 修订）：两个冻结域上还剩哪些情形

见 [`hs-iv-q-timeout-v1.md`](hs-iv-q-timeout-v1.md)。`theories/HSTimeout.v` 给出：408 在域上是**日志的**最后一条（`dom_keep_408_terminal`）；在 **`HSAlign.DomKeep400` 与 `NoIdleHead` 之下**判定是二值的（`keep400_noidlehead_strict_or_timeout`）；客户端是否在空转序号上发过 HEAD 可判定，于是得到**三分覆盖**（HS366，`keep400_cases`：归属成立、`Terminal408`、`IdleHead`；三支未证互斥，`Terminal408` 与 `StrictAttrib` 可同时成立，HS-F171）。

同时逐条收回第一版放宽了的说法：没有证明 `DomKeep ⟹ StrictAttrib ∨ Terminal408`，冻结域上**尚未解决的情形共三类**：请求级 408、`Idled` 与 HEAD 序号重合、读侧结束后的 400；`Seen400Step` 的作用是**排除**第三类，而 `DomKeep` 不给出它（HS-F165、HS-F170）；「日志不再增长」不等于「不再写出响应或字节」，`W_answer`／`W_write` 对停下的服务器仍可用（HS-F166）；分帧条件的局部化只能取答复**转换前**的序号（`ServerNeedsPre`），而且局部化之后仍要求该序号一致，所以不闭合目标（HS-F167）；`HSIdle.AheadC` 内部带着按客户端方法的 `Wrote`（`aheadi_wrote`、`aheadc_wrote`），签名去掉 `Framings` 不等于不变量去掉它（HS-F168）；客户端那一侧还欠「只要求不漂移」与「`IdleFramings` 在 HEAD 重合时失败」两项（`idle_head_breaks_framings`，HS-F169）。剩余工作不是一项义务。

<!-- entry results-main 1289 -->
### HS-IV-R 第一批：不变量比要证的性质更强

见 [`hs-iv-r-need-v1.md`](hs-iv-r-need-v1.md)。`theories/HSNeed.v` 把分帧条件、不变量与要证的性质在同一个状态上分开：在 `HSFixed.but_not_enough` 的那条 `HSFixed.DomShould` 运行上（两侧 `Should`、客户端不漂移、连接自己的 408 落在 HEAD 序号上），`HFMulti.Framings` 失败，而 `HSIdle.MInvC`、`HFMulti.GotInv` 与 `HSParse.StrictAttrib` 全都成立（`idle_head_minvc`、`need_not_framings`）。所以**分帧条件对不变量和严格归属都不是必要的**——它是归纳走通所需，不是状态所满足。又：性质只用到不变量的第一项（`strict_needs_only_gotinv`），其余三项服务于步骤；要去掉它们得先判定「运行上 `GotInv` 是否蕴涵 `MInvC`」，本批未判定。`GotInv` 只提到组、记录与序号，所以三者不变的步骤保持它（`gotinv_server_same`、`gotinv_server_quiet`、`gotinv_client_same`），工作面缩到归档步骤与答复步骤。

<!-- entry results-main 1290 -->
### HS-IV-R 第二批：正常前缀与末尾那一条分开

见 [`hs-iv-r-tail-v1.md`](hs-iv-r-tail-v1.md)。`HFMulti.GotInv` 本来就是逐序号陈述的，所以 `theories/HSTail.v` 把它按一个序号拆成 `GotAt n` 与 `GotInvBut n`，并给出往返（`gotinv_split_roundtrip`）。真正有用的是 HS373：客户端在那个序号上**没有归档记录**且 `c_owner k <= n` 时，该序号上的条款是空的，整个 `GotInv` 由前缀给出，对那个序号的响应组、分帧与方法没有任何要求（`gotinv_of_but_quiet`、`gotinv_tail_free`）。HS-IV-Q 的超时项正是这个形状（`idle_head_gotinv_split`、`idle_head_but`），这也解释了 `HSNeed.idle_head_minvc` 为何按定义即可算出。拆分是重写而非减弱，步骤仍取完整 `HSIdle.MInvC`。

<!-- entry results-main 1291 -->
### HS-IV-R 第三批：现有不变量确实过强

见 [`hs-iv-r-strong-v1.md`](hs-iv-r-strong-v1.md)。评审要求直接回答的问题——**是否存在满足 `HSParse.StrictAttrib` 却不满足完整 `HSIdle.MInvC` 的可达运行**——答案是**存在**。见证是 `HSIdle.head_desync_run` 的倒数第二个状态 `(dk5, ds4)`：客户端已把 414 的头部当作自己 HEAD 请求的整条答案归档，还没把它的正文当作流水线那条 GET 的答案读走。那里 `HFMulti.GotInv` 与 `StrictAttrib` 成立（`desync_gotinv`、`desync_strict`），而 `MInvC` 的第四项失败（`desync_not_minvc`）：客户端正好在服务器前沿上，`AheadC` 只剩前沿那一支、要求前方文本为空，实际却是 414 的正文；交叉那一支由 `HSIdle.crossing_no_read` 关掉。由此 `HSNeed.GotInvKept` 的前提被**否定**（`gotinv_not_minvc`），携带完整 `MInvC` 的归纳不可能判定每一条满足性质的运行，只能走 `theories/HSTail.v` 的分离路线。**这不说明那条运行是安全的**：再走一步 `GotInv` 就失败（`HSIdle.lax_adrift` 一族）。本批同时修正 HS-F170（统一为三类尚未解决的情形，`Seen400Step` 是排除第三类）与 HS-F171（`keep400_cases` 是三分覆盖，未证互斥）。

<!-- entry results-main 1292 -->
### HS-IV-R 第四批：客户端那一侧不再需要级别

见 [`hs-iv-r-drift-v1.md`](hs-iv-r-drift-v1.md)。HS-F169 的第一项补上了：`theories/HSDrift.v` 把 `HSIdle.client_step_nodrift` 里的 `HFMulti.Framings` 换成 `HSMinv.IdleFramings`（`client_step_idle_nodrift`，脚本照搬、两处改走 `HSMinv` 的弱化引理，原定理不动），于是 `MixRunD` 的客户端那一步只要**不漂移**与 `IdleFramings`，`mixrund_minvc`、`mixrund_strict` **无条件**给出不变量与严格归属——前提里没有 `obeys (c_lv c) Should`；有级别的运行是它的实例（`mixrun_mixrund`，经 `HSIdle.should_no_drift`），所以去掉级别不丢运行。`LocRunD` 再把服务器那一侧换成 `HSTimeout.ServerNeedsPre`，在 `ServerStepLocal` 假设之下不变量既不要级别也不要全局分帧条件。服务器那一步仍未被真正弱化（HS-O52 在 HF），`IdleFramings` 在 `Idled` 与 HEAD 相遇时失败这一项也仍未处理（HS-F169 第二项）。

<!-- entry results-main 1293 -->
### HS-IV-R 第五批：末尾那一条靠头部就够

见 [`hs-iv-r-headtail-v1.md`](hs-iv-r-headtail-v1.md)。`theories/HSHeadTail.v` 给出末尾序号上那个「够弱又够强」的条款，适用于自身不带正文的方法：`HFDuplex.SentAs` 的两半由 `sentas_split` 明写，而记录正文为空时第二半自动成立（`sentas_of_head`），客户端为不带正文的方法读出的记录确实无正文（`resp_body_nil`）；共同起点给出含**原因短语**的头部一致（`head_octets_reason`，补上 `HSRHead.head_octets_close` 丢掉的那一项）。于是 `sentas_of_start`、`gotat_single_head`、`gotinv_tail_head`：组内只有一条响应、客户端只归档一条且从那条响应的起点读时，`HSTail.GotAt` 成立，**没有任何分帧条件**。HEAD 正是这样的方法（`head_no_body`），只需排除 101——`Response.tunnel` 的第二支与方法无关（`head_not_tunnel`、`gotat_head_index`）。本批**依赖**「客户端从响应自己的起点开始读」这一前提，而那正是 `HSStrong` 见证族再走一步时失败的东西；带正文的方法的正文那一半未解决（HS380）。

<!-- entry results-main 1294 -->
### HS-IV-R 第六批：三条反例都不在 DomKeep 与 DomShould 内

见 [`hs-iv-r-judge-v1.md`](hs-iv-r-judge-v1.md)。`theories/HSJudge.v` 不去猜 `HSFixed.DomKeep` 与 `HSFixed.DomShould` 的判定，而是查明已知的三条反例分别在哪里：三条都不在 `DomKeep` 里，而且**各自被域的一个不同条件挡住**——HS291 的 414 见证被 `HFLimits.LimitsOk` 挡（这一条本身是既有结果 `HSLimit.head_desync_excluded`，本批只把它推到域上：`HSJudge.desync_not_free`、`head_desync_outside`），HS274 的漂移见证被 `HSClose.NoDriftStep` 挡（`HSJudge.drifts_km1_km2`；并且 `lax_not_keep` 对任意参数任意路径排除了它的终态，而不只是那一条历史），HS310a 的请求级 408 见证被 `HFLimits.CloseOn408` 挡（`HSJudge.rfc_desync_not_keep`，用 `HSTimeout.dom_keep_408_terminal`）。域内：`DomKeep` 的路径就是从不漂移的运行（`HSJudge.dom_keep_jrund`），客户端的等级要求已消除、无漂移由域直接提供，但 `HSMinv.IdleFramings` 仍要，其失败情形仍开；与请求方法不符的拒绝在 `HSAlign.DomKeep400` 上只可能是 408（`HSJudge.keep400_disagree_408`），读侧结束后的 400 未覆盖。这是一个定位，**不是**判定：域内不存在反例这件事没有被证明。

<!-- entry results-main 1295 -->
### HS-IV-S 第一批：分离后的条款能沿运行保持

见 [`hs-iv-s-keepbut-v1.md`](hs-iv-s-keepbut-v1.md)。`theories/HSKeepBut.v` 给出 `HSTail.GotInvBut` 的两条保持性。关键观察是 `HSTail.GotAt` 把记录对到组的**前缀**上，所以组至少和记录一样长（`HSKeepBut.gotat_fits`），取前缀的位置不会随组变长而移动（`gotat_same`、`gotat_grow`）。服务器一步留下的东西写成 `HSKeepBut.GroupsKeep`：客户端在对的每一组都还在、可以更长，而客户端已经做完的序号原封不动；组不变或末尾追加都满足它（`groups_keep_same`、`groups_keep_append`），而这就足以带过一步（`gotinvbut_server`），完整的 `HFMulti.GotInv` 也一样（`gotinv_server`）。客户端一步最多在它拥有的序号上归档一条记录，并可能把拥有者前进一格（`gotinvbut_file`、`gotinvbut_advance`、`gotinvbut_file_advance`）：其他序号直接过去，归档的那个序号和**离开**的那个序号上条款要重新建立，后者还要完整成立而不只是前缀。那两处在本批里是**前提不是结论**（`keepbut_obligations`）。

<!-- entry results-main 1296 -->
### HS-IV-S 第二批：读取位置就是组的起点

见 [`hs-iv-s-start-v1.md`](hs-iv-s-start-v1.md)。`theories/HSStart.v` 兑现 HS-F177 指出的那个前提：客户端从响应自己的起点开始读。绑定本来就在不变量里——`HSIdle.AheadC` 的组内支说客户端前方的字节是服务器为**它所拥有序号上尚未读过那段组**写出的octets再加别的，而 `HSAhead.minvc_aheadc` 说这同一串就是客户端自己的输入再加一截。于是 `HSStart.read_starts_at_group`：该序号上还没归档记录时，客户端的输入与它自己那一组的octets从同一处开始；究竟哪一串是前缀，说的只是它有没有**收全**。`HSRHead.wrote_single_head` 说单条响应的组写出的octets就拼出该响应头部，所以收全时 `HSHeadTail.sentas_of_start` 直接适用（`HSStart.start_sentas`、`run_start_sentas`），归档后 `HSStart.run_start_gotat` 给出该序号上的 `HSTail.GotAt`——正是 `HSKeepBut.gotinvbut_file` 要的那个义务；按 `K_final`，最终响应归档时拥有者序号加一，推进那一步由 `HSStart.run_start_gotat_advance` 给出（HS-F178）。`run_start_sentas` 的前提按 HS-F183 改成**绑定见证**：这一组的某一份写出字节连同「客户端输入覆盖这一份」，不再全称量化所有编码；去掉全称量词后原来的 `JRun` 与 `HSIdle.MInvC` 在那条定理里不起作用，已从陈述里删去，运行的贡献只在 `read_starts_at_group` 与 `start_obligations`。未闭合的是只收到一部分的那一支、该序号已有记录的情形，以及多于一条响应的组（`HSStart.start_obligations`）。

<!-- entry results-main 1297 -->
### HS-IV-S 第三批：一个特殊分支在运行层上闭合

见 [`hs-iv-s-filed-v1.md`](hs-iv-s-filed-v1.md)。`theories/HSFiled.v` 补上第二批留下的两个前提，并把分离归纳的一个分支在运行层闭合。记录数量：`HSStart.read_starts_at_group` 要那个序号上一条记录也没有，`HSHeadTail.gotat_single_head` 要恰好一条，差的就是客户端自己那一步归档，而它正好放进一条（`HSFiled.filed_once`、`filed_elsewhere`）。服务器停下之后：不再写出东西的服务器把组原样留着（`HSFiled.groups_keep_quiet`），而 HS-F166 指出停下的服务器仍可答复已登记在 `s_pre` 里的记录——那会把虚的最后一组变成实的，最后一组因此变长，只要客户端还没走过那个序号，它仍是一个 `HSKeepBut.GroupsKeep`（`HSFiled.groups_keep_answer`）。合起来：`HSFiled.run_file_gotinv` 给出完整的 `HFMulti.GotInv`，`run_file_strict` 给出 `HSParse.StrictAttrib`，`run_file_strict_head` 对 HEAD 把方法那一侧的条件变成白给（只排除 101）——**不要分帧条件、不要客户端等级、不要执行域**（覆盖前提按 HS-F183 改为绑定见证，`JRun` 与 `MInvC` 不参与，已从陈述里删去）。**HS-F178**：上一版三条定理都要求拥有者序号不变，而按 `K_final`（等待队列少一条、发送记录不动）那对应的是**中间响应**，**最终响应**归档时序号加一，400 与 408 都是最终响应。补齐的是 `HSFiled.owner_advance`（那条算术，前提只是 `HFClientConn.KInv` 本来就带的队列不变量）、`final_filing_reachable`（`HSIdle` 的交错运行与 HEAD 失步运行里各有一次实际发生的最终响应归档，整条运行可达）、`run_file_advance_gotinv`、`run_file_advance_strict`（前缀由 `HSKeepBut.gotinvbut_file_advance` 带着，序号上那一条由 `HSStart.run_start_gotat_advance` 给出：序号加一之后 `HSTail.GotAt` 的第三项不再空成立，而只含一条响应的组由那一条记录正好满足），`run_file_strict_head` 现在两种步骤都覆盖。

<!-- entry results-main 1298 -->
### HS-IV-S 第四批：三类情形由同一个谓词判定

见 [`hs-iv-s-cases-v1.md`](hs-iv-s-cases-v1.md)。HS-F170 留下的三类情形——请求级 408、`Idled` 与 HEAD 重合、读侧结束之后的 400——**不是三个问题**。`HSFiled.run_file_strict` 在这样一个序号上闭合条款的条件是「头部就决定整个 `HFDuplex.SentAs`」，而这成立当且仅当客户端留下的记录不带正文，那是方法与状态码的可判定性质。`theories/HSCases.v` 把它写成 `HeadDecides`：HEAD 在除 101 外的每个状态码上都判定（`decides_head`），而在一个拒绝上（≥ 300 且非 304）**HEAD 是唯一做到的方法**（`refusal_decides_iff`）。于是请求级 408 与读侧结束后的 400 都是「当且仅当方法是 HEAD」（`case_408`、`case_400`），而 `Idled` 与 HEAD 重合那一类里，**HEAD 对应的那一半正文义务**由 `case_idle_head` 给出（按 HS-F182，这不是该类的完整运行层判定：`HSTimeout.keep400_cases` 的三类覆盖照旧保留，一个待证分支都没有删）。304 要单独剔出，因为它 ≥ 300 却不带正文，任何方法都判定（`decides_304`）。谓词成立时条款在运行层闭合（`run_file_strict_decides`）；不成立时缺的是 `SentAs` 的**正文那一半**，与分帧无关。

<!-- entry results-main 1299 -->
### HS-IV-S 第五批：分离归纳合成，以及它还要什么

见 [`hs-iv-s-induct-v1.md`](hs-iv-s-induct-v1.md)。`theories/HSInduct.v` 把本轮四个零件装进一个归纳 `ButRun`：服务器步要 `HSKeepBut.GroupsKeep`，客户端步在归档于豁免序号时什么都不要、否则要那里的条款，**不要 `HFMulti.Framings`、不要级别、不要执行域**（`butrun_jrun`、`butrun_gotinvbut`、`butrun_gotinv`、`butrun_strict`）；豁免序号上什么都没归档且客户端没走过它时，归纳独自就给出严格归属（`butrun_strict_quiet`）。在 `HSAlign.DomKeep400` 上，`HSTimeout.keep400_cases` 那三类里的第三类——`Idled` 落在 HEAD 的序号——只解决了 **HEAD 对应的那一半正文义务**：那里的方法就是 HEAD，头部决定整个条款（`HSInduct.idle_head_decides`、`keep400_idle_head_strict`）；按 HS-F182 这不是该类的完整运行层判定，`keep400_cases` 的三类覆盖照旧保留，一个待证分支都没有删。**HS-F178**：`K_final` 把被答复的请求移出等待队列而不动发送记录，所以最终响应归档时拥有者序号加一，400 与 408 走的是 `BR_advance` 而不是 `BR_file`，这一步由 `HSInduct.butrun_final_step` 接上（一个构造子在一个序号上的义务，不是归纳的覆盖性）。于是本轮没有任何结果兑现的义务有**两项**，本轮不主张只剩一项：一是**答复带正文方法的拒绝，其 `HFDuplex.SentAs` 的正文那一半**（`HSInduct.refusal_body_is_the_gap`），附带的问题是这条义务咬人的状态在那两个域里是否可达；二是**冻结执行域的运行是不是都是 `ButRun`**——步条件是本文的假设，不是 `DomKeep` 或 `DomShould` 的推论，所以 `butrun_strict` 是条件定理。`DomShould` 与 `DomKeep` 同时卡在这两项上。

<!-- entry results-main 1300 -->
### HS-IV-S 第六批：正文那一半，以及它其实不需要方法分类

见 [`hs-iv-s-body-v1.md`](hs-iv-s-body-v1.md)。HS402 列的两项义务里，**第一项已兑现**，而且兑现它用不上 HS393–HS400 为它准备的零件。那些批次是从头部走到归属条款的，于是条款要求正文能由头部单独定死（`HSCases.HeadDecides`），而答复带正文方法的拒绝给不出这件事——缺口是**路线造成的**。`HFDuplex.front_read` 本来就说，客户端在服务器写出的**整条**响应开头处读到的就是那条响应、连正文一起，它要的只有一件事：服务器为这一组写出的字节与客户端已读进来的字节**从同一位置开始**，而这正是 HS392 证过的。`theories/HSBody.v` 把前提**拆成两半**（HS-F179，上一版用一个名字 `StartsAt` 盖住了两件事，并错误地说它「不提分帧、不提方法」）：字节起点一致 `AlignedAt`，与**按客户端请求方法合法写出** `WroteFor`；`starts_at_split` 把拆分写成等式，`wrote_for_is_method_relative` 点出带 `req_method q` 的那一半——它是一条**方法相关的分帧条件**，正是 HS-F168 指出的 `HSIdle.MInvC` 内部可能过强的部分，`HFDuplex.front_read` 对写出与读取用的也是同一个方法参数，所以这里没有东西摆脱得了它。证明 `HSIdle.MInvC` 给出 `StartsAt`（`minvc_starts_at`），并由它给出 `HFDuplex.SentAs`：**头部语义一致，客户端正文是服务器决定正文的前缀**（HS-F180：是前缀关系，不是相等），对任意方法、任意状态码一致（`wrote_front`、`starts_at_sentas`、`starts_at_sentas_open`、`starts_at_sentas_prefix`、`starts_at_body`）；唯一漏掉的是「这一组随连接结束写出、客户端手里还有越过结束点的字节」那一支。**尚未证明**服务器与客户端使用不同分帧依据时，单凭字节起点一致就能得到正文归属。于是 `refusal_body_closed` 在状态码 ≥ 300（非 304）、方法不是 HEAD 时同时给出两件事：头部**确实**定不下正文（`HSInduct.refusal_body_is_the_gap` 原样引用），而条款**照样成立**。分离归纳那一步要的 `HSTail.GotAt` 也由对齐前提单独给出（`starts_at_gotat`），运行层的 `minvc_gotat` 取代 `HSStart.run_start_gotat`：方法条件换成的是对这一组写出方式的条件。第二项义务一点没动，而且上一版说它的方式按 HS-F181 **撤回**：`starts_at_gotat` 给出的是**一个构造子在一个序号上的义务**，它不给出 `GotAt → ButRun`——那一步并不单独成立，还需要路径、服务器步的 `HSKeepBut.GroupsKeep`、每一个归档步骤与豁免序号的处理；所以「每一环都已机证」这句撤回，机证的是每一环**要供给什么**的陈述，而**没有任何域供给其中任何一环**。所以 `HSFixed.DomKeep` 与 `HSFixed.DomShould` 仍然 OPEN，卡的位置从「正文那一半」移到了**前提的两半**：字节位置与方法相关的写出关系。

<!-- entry results-main 1301 -->
### HS-IV-T 第一批：服务器步的义务由真实转换推出

见 [`hs-iv-t-groups-v1.md`](hs-iv-t-groups-v1.md)。HS-F181 指出 `HSInduct.ButRun` 是一条**条件**归纳：它的服务器步要 `HSKeepBut.GroupsKeep`，而此前没有任何结果把它从**真实转换**推出来（HS397 只证了两种服务器：不再写出任何东西的、以及答复已登记在 `s_pre` 里的记录的）。`theories/HSGroups.v` 把它对**每一个** `HFServerConn.SStep` 证出来：`sstep_said_pre` 说十个构造子里七个既不动 `s_said` 也不动 `s_pre`，`W_early` 往 `s_pre` 追加一条，`W_answer` 与 `W_switch` 把 `s_pre` 合成 `s_said` 的一个新组，没有别的；于是 `vgroups_grow_at` **不带任何前提**地给出「步前指到一个组的序号，步后仍指到同一个组、后面至多多出几条响应」。义务的第二半按 `vdone` 分段：低于 `vdone` 的组由 `HFMulti.sstep_vstable` 保证这一步一点没动，不低于 `vdone` 的组客户端还没走过，那一项空成立。所以 `sstep_groups_keep` 的唯一前提是 `c_owner k <= vdone s`，而那是 `HFMulti.MInv` 与 `HSIdle.MInvC` 的**第三项**，于是带不变量的运行上它不是新条件（`minvc_groups_keep`、`minv_groups_keep`）；`jstep_server_groups_keep` 是它在联合层的形态，`butrun_server_step` 把 `BR_server` 的义务从「对运行的假设」变成「**在该前提下**关于这一步的定理」。**这条前提不是白给的**：`owner_bound_not_free` 证明 `HFConn.JRun` 给不出它——HEAD 失步运行里客户端拥有序号 2 而服务器只完成一个组（`vdone ds4 = 1 < 2 = c_owner dk6`）；所以本批**不主张**「无附加条件推出」，`server_step_under_bound` 把两种形态并排写出。那条反例的服务器配置落在冻结域之外（HS-F172），所以两个域给不给这条界仍然开着。仍未解决：客户端的三个构造子（HS415–HS417）、拥有者界在冻结域上的判定、以及两个域的任何判定。

<!-- entry results-main 1302 -->
### HS-IV-T 第二批：客户端自己的每一步

见 [`hs-iv-t-client-v1.md`](hs-iv-t-client-v1.md)。`theories/HSClient.v` 把 `HSInduct.ButRun` 剩下的三个客户端构造子接到真实转换上，并整改 HS-F184、HS-F186。**HS-F184**：`jrun_final_step` 把四件事写进同一条陈述——任何可达联合状态上，客户端只要真的读出一份最终响应，那一步就存在，并且既把记录归在拥有者序号下、又把序号推进一位；推进来自 `K_final` 的形状加上运行自带的队列事实（`jrun_queue`，取自 `HFClientConn.client_waits`，不是假设）。评审点名的那个见证按要求写成四项并列的 `final_filing_step`（`dk4` 到 `dk5`），为此 `HSStrong.head_desync_mid` 拆成 `head_desync_at4` 与 `head_desync_step45`，原陈述一字未改。**HS-F186**：`SameStart` 把「实际消费起点相同」写成定义，`same_start_aligned` 证明它蕴涵 `HSBody.AlignedAt`，反方向没有证且按文本重复的理由不该成立，所以要「同一次写出」的结论不能只拿前缀可比。**HS408–HS411**：`starts_at_gotat_advance` 补上序号推进那一支的 `HSTail.GotAt`，关键是 `wrote_tail_nil`——`HFDuplex.Wrote` 的首响应不是中间响应时它后面就没有别的响应，于是那一组恰好一条，末项成立。**HS415–HS417**：`kstep_got_owner` 证明十个客户端构造子对归档与序号只有四种形状，恰好是 `BR_quiet`、`BR_file`、`BR_advance`、`BR_move`（`K_interim` 归档不动序号、`K_final` 归档且推进、`K_skip` 按升级是否保持开着分成不动与只推进两支、其余六个什么都不动，`K_start` 同时往发送记录和等待队列各加一条所以序号不变）；`butrun_client_step` 由此给出客户端一步，前提里没有服务器侧的任何条件，对不改变归档与序号的步连序号处的条款都不要。与上一批的 `HSGroups.butrun_server_step` 合起来就是 `butrun_step`，它的前提**按转换类型分配**（HS-F189）：服务器步要 `HSKeepBut.GroupsKeep`，客户端步只在真的归档或推进序号时才要拥有者序号处的条款，什么都不改的步什么都不要——从 `HFConn.jfresh` 走一步 `K_quiet` 并取 `n = 1` 时 `GotAt 0` 根本不成立，而这一步照样成立（回归证明 `quiet_from_fresh`）；原来那条统一形式保留为推论 `butrun_step_bound`。**这两项是逐步的充分条件，不是等价刻画**（HS-F190）：机证支持的只有「`ButRun` 推出 `HFConn.JRun`」和「给定这两项条件可以延长一步」，必要性没有证，而且 `BR_server` 本来就直接要 `GroupsKeep`、并不要拥有者界。两项条件本批都没有消除：拥有者界已证不由 `JRun` 推出（`HSGroups.owner_bound_not_free`），序号处的条款只在 `HSBody.StartsAt` 下给出而它的 `WroteFor` 半边在冻结域上是否可得仍然 OPEN。按 HS-F191，`SameStart` 读的是 `s_out s ++ s_left s`（含尚未写出的部分）且没有把字节串绑定到某个响应组的写出事件，`HSTail.GotAt` 给的是同序号记录的语义对应，**实际写出事件与读取事件的来源对应尚未证明**。

<!-- entry results-main 1303 -->
### HS-IV-T 第三批：序号界到底用在哪一步

见 [`hs-iv-t-local-v1.md`](hs-iv-t-local-v1.md)。`theories/HSLocal.v` 把 HS414 的那条前提按转换形状局部化。四种形状里只有一种可能出问题：`s_said` 与 `s_pre` 都不变的、新开一个提前响应组的、把已完成的提前组原样登记成正式组的，都不需要序号界；只有**扩展一个已存在但未完成的提前组**才可能需要。`groups_keep_pre_nil`：`s_pre s = []` 时所有组都在 `s_said` 里，而 `sstep_said_grow` 说一步只往 `s_said` 后面追加，于是 `vgroups_keep_said` 给出「`s_said` 以内的索引步前步后指到同一个组」，**没有序号界也没有 `HFServerConn.SRun`**。`groups_keep_pre_final`：`pre_final (s_pre s) = true` 时 `W_early` 与 `W_switch` 被它们自己的前提挡住，`W_answer` 由 HF-R4 只是把那一组原样登记，所以 `sstep_said_pre_final` 的两种形状都使 `vgroups` 一字不变，同样什么都不要。合起来是 `sstep_groups_keep_local`：前提只在 `s_pre` 非空且未完成时被用到，界的右端是 `length (s_said s)`（可达状态上等于 `vdone s`，见 `sstep_groups_keep_sharp`），而且**整条定理不再需要 `SRun`**——HS414 用 `HFMulti.sstep_vstable` 处理低于 `vdone` 的组，那条要可达性，这里换成纯粹的形状事实。联合层的 `jstep_groups_keep_local` 连 `HFConn.JRun` 都不要（`HSGroups.jstep_server_groups_keep` 是要的），归纳层是 `butrun_server_step_local` 与 `butrun_step_local`。HS-F188 按要求写成定理 `owner_bound_failure_is_not_keep_failure`：HS413 的反例只证伪「`JRun` 给出序号界」，**在同一个状态上任何服务器转换都仍然保持归属**（`s_pre ds4 = []`），所以没有任何结果说服务器步本身会破坏归属；`keep_failure_needs_unfinished_early` 进一步说，要出问题必须有一个可达状态带着**未完成的提前响应组而客户端已经越过它**，这一点仍然 OPEN。

<!-- entry results-main 1304 -->
### HS-O52 接入：服务器步的接口假设消除

见 [`hs-o52-settled-v1.md`](hs-o52-settled-v1.md)。HF-O52 在 HF 一侧已关闭（`HFMulti.server_step_at`：跨一次服务器转换保持联合不变量，只在答复序号真的推进时要求那个序号上的分帧一致）。`theories/HSFramed.v` 把 `HSTimeout.ServerStepLocal` 正式证出来（`server_step_local`），证明分三段：写侧已关闭时由 `HSIdle.server_step_shut` 白给；被答复的位置上有请求时由 HF 自己的 `server_step_at` 做，再经 `HSIdle.minv_minvc` 换回 `HSIdle.MInvC`（`HFMulti.MInv` 与 `MInvC` 之间的转换证明按评审要求保留）；那里没有提前决定的东西时，`MInvC` 的第二分量迫使 `s_pre s = []`，于是只能答复连接自身的记录，`W_answer` 与 `W_switch` 两支用 `HSIdle.ahead_snoc_idle` 手工处理。于是四条推论不再带接口前提：`locrun_minvc_now`、`locrun_strict_now`、`locrund_minvc_now`、`locrund_strict_now`，其中最强的一条单独写成 `strict_without_interface`——**客户端步只要不漂移、服务器步只要在它答复的那个序号上分帧一致，就有严格响应归属**。消除的是接口假设而不是证明义务：`HSTimeout.ServerNeedsPre` 就是 `HSMinv.FramingsAt (s_done s) k s'`，它仍是 `LocRun`、`LocRunD` 的转换条件，冻结域上是否可得没有回答；HS-F172 关于 `MInvC` 在 `HSFixed.DomKeep`、`HSFixed.DomShould` 上是否过强的问题原样留着。`HSIdle` 一字未动，原因与代价写在报告第 4 节。

<!-- entry results-main 1305 -->
### HS418–HS420：Idled–HEAD 分支归结为服务器那一组的形状

见 [`hs-iv-t-idlehead-v1.md`](hs-iv-t-idlehead-v1.md)。`theories/HSIdleHead.v` 处理 `HSTimeout.keep400_cases` 留下的三类之一——客户端在某序号发了 HEAD 而服务器在那里留下 `Idled` 条目。**这一类并没有被判定掉**；被判定的是它归结为什么。`HeadReadAt` 把需要的东西写成一条：服务器在那个序号上的那一组是单独一条且写出的就是一个头部，客户端在那里恰好归档了一条、按 HEAD 解析且不是 101。由它直接得到：`head_read_gotat`（**HS418**，序号处的条款成立，理由是 HS-IV-R 的 `HSHeadTail.gotat_head_index`——客户端那份记录没有正文可争，`HSHeadTail.head_no_body`，分帧唯一可能起作用的 101 被 `HSHeadTail.head_not_tunnel` 排除）；`butrun_head_file`（**HS419**，在 HEAD 序号上归档的一步延长分离归纳，**没有对齐前提、没有 `HSBody.StartsAt`、不带 `HFDuplex.Wrote`**，也不管这一步是否推进序号，因为 `HSClient.butrun_step` 只要序号处的条款）；`butrun_head_strict`（**HS420**，豁免序号就是 HEAD 序号时整条运行严格归属），`idle_head_run_strict` 再把它和 `HSInduct.butrun_strict_quiet` 合起来覆盖两边。`idle_head_obligation_named` 证的是 `HeadReadAt` 蕴涵 `HeadGroupSingle` 与那条条款，**不是反过来**（HS-F195 更正：这一支并没有归结为 `HeadGroupSingle` 一条义务，`HeadReadAt` 还要求客户端恰好归档一条、用同一段头部字节解析、状态码非 101，运行层结论另外还要 `ButRun`）；另外 `HSRHead.HeadOctets` 只说字节以那条响应的头部开头、后面还可以有剩余，并不要求响应没有正文（HS-F196 更正，原先「带正文的拒绝不是这种形状」撤回）。

<!-- entry results-main 1306 -->
### HS421–HS430：空闲序号的两侧都判了

见 [`hs-iv-u-idle-answer-v1.md`](hs-iv-u-idle-answer-v1.md)。`theories/HSIdleAnswer.v` 把 #752 的三条意见整改掉，并把两个判定正式机证。**HS423**：无条件要求 `HSIdleHead.HeadGroupSingle` 是 **NO**——`HSClose.idle_head_path` 走到的终态 `HSRefuse.ref_s2 m` 日志是 `[Idled m]`、`s_said` 与 `s_pre` 都空，于是 `HFServerConn.vgroups` 是空表，任何序号上都没有响应组，而那条运行可达且严格归属成立（客户端什么都没归档），所以它不是这一支安全性的必要条件（`head_group_single_not_necessary`）；`group_says_nothing_of_the_client` 用同一个见证说明光看服务器那一组的形状推不出客户端那边的事，但那个状态根本没有响应组，所以只说明了一半（HS-F199）；补上的见证是 `group_single_without_filing`（由 `idle_head_answered` 再走一步服务器的 `W_answer` 到 `HSRefuse.ref_s3 m`）：序号 0 上有了那一组单条 408 和它的头部字节，而客户端的记录表仍是空的。**HS424–425**：服务器已经答复该序号时 **YES**——`HFServerConn.Replied (Idled m)` 的定义本身就要求「一条响应、状态 408、按条目记下的定界方法写出」，配上 `HFServerConn.server_reply` 与 `HSRHead.wrote_single_head` 得 `replied_idle_group`：那一组是单条、408、且写出的字节以它的头部开头，一点新假设都没加。**HS426–428**：**在 `HFMulti.GotInv` 之下**，客户端在该序号上归档的记录也必定是 408（`idle_record_408`，由 `HFDuplex.SentAs` 把状态码带过来，与服务器怎么分帧无关），越过该序号时恰好一条（`idle_record_single`），该序号上严格归属的条款成立且来源就是服务器那条 408（`idle_index_strict`）。按 HS-F198，这三条都是条件性分析：对应关系本身来自不变量，换成冻结域同样的命题是 **OPEN**，而 `HSIdle.gotinv_strict` 说明一旦拿到 `GotInv`，整个严格归属目标就已经达成。**HS429–430**：`filed_needs_group` 说在 `GotInv` 之下，没有响应组的序号上不可能有归档；蕴涵是单向的，不能据此说「尚未答复的序号上是否可能已有归档」与「这条运行保不保持不变量」是同一个问题（HS-F199）。**HS421（HS-F193）**：`butrun_step_local_guarded` 把 #748 的两个守卫带进局部化的服务器条件，`groups_keep_owner_said_at` 再把序号界的前提从「存在未完成的提前响应组」收紧为「这一步真的改动了前沿那一组」。

<!-- entry results-main 1307 -->
### HS431–HS435：服务器空闲掉一个 HEAD 之后，客户端就停在那里

见 [`hs-iv-u-idle-frozen-v1.md`](hs-iv-u-idle-frozen-v1.md)。`theories/HSIdleFrozen.v` 把 `HFServerConn.idle_framed`（空白输入上的记录永远不是为 HEAD 定界的）用到 `HSMinv.IdleFramings` 上：在任何 `HFConn.JRun` 里，只要某个 HEAD 的序号上已有空闲记录，这个条件就失败（`idle_head_not_idle_framings`，不要求域、不要求不变量）。**HS431–HS432**：`LD_client` 的最后一个前提正是它，而客户端的请求表只增不减，所以那条运行**不能再接客户端步**（`locrund_no_client_step_at_idle_head`、`locrund_idle_head_frozen`、`locrund_idle_head_is_frozen`）。**HS433**：必须按原方向读：证的是**路线自己的客户端条件失败**，不是「该序号上的归属成立」；同一件事反过来还是一个负面结果，`LocRunD` 路线从该状态起不能继续覆盖这一分支（`idle_head_rules_out_locrund_route`）。按 HS-F200 还要限定范围：这只管该状态**之后**，既没有说客户端此前没在那个序号归档过，也没有让运行前缀作废——前缀那一段照样适用 `LocRunD` 和它已建立的不变量。**HS434–HS435**：`HSFixed.DomShould` 与 `HSFixed.DomKeep` 都不要求 `IdleFramings`，所以仍是 **OPEN**，而且缺口没有收窄（HS-F201）：`idle_head_gap_is_the_pre_group` 以 `HFMulti.GotInv` 为前提，而 `HSIdle.gotinv_strict` 从这个不变量就能推出整个严格归属目标，所以那条析取是条件性的情形二分，不是把冻结命题归结到 `s_pre`；它的右支也只说提前响应组存在，没有给出 `pre_final (s_pre s) = false`。两个域真正剩下的问题是如何在它们上面取得 `GotInv`，或绕开它直接建立 `HSParse.StrictAttrib`。

<!-- entry results-main 1308 -->
### HS438–HS441：空闲记录与同序号的提前响应组不可能并存

见 [`hs-iv-v-pre-v1.md`](hs-iv-v-pre-v1.md)。`theories/HSIdlePre.v` 机证了评审点名的那条纯服务器命题，结论与预判一致：可达状态上若 `s_done` 处的日志条目是 `Idled m`，则 `s_pre s = []`（`idled_no_pre`），**不需要客户端条件、不需要 `HFMulti.GotInv`、不需要执行域**。理由在读取规则：`R1_idle` 只能从 `Reading` 产生空闲记录，`W_early` 只能从 `Bodying q` 填 `s_pre` 且要求 `s_done = length s_log`，而从 `Bodying q` 出去会记日志的只有 `R1_rest`（记的正是 `Took q`），从 `Halted` 出去根本记不了日志。沿 `SRun` 归纳的不变量 `PreAt` 由此成立：提前组开着时，前沿那条日志要么还没出现，要么是那个请求自己的 `Took`（`pre_entry_took`）。**HS441**：于是 #754 析取的右支被排除，`HSIdleAnswer.idle_record_408` 的 `i < length (s_said s)` 前提被消去（`idle_record_408_any`、`idled_index_said`），而且这种状态上 `HFServerConn.vgroups` 恰好就是 `s_said`（`idled_groups_said`）。**HS-F201 的裁决不变**：这些结论仍以 `GotInv` 为前提，而 `HSIdle.gotinv_strict` 从该不变量就能推出整个严格归属目标，从条件性分析里去掉一个情形不会让它变成无条件的。

<!-- entry results-main 1309 -->
### HS442–HS450：归属只可能在归档的那一步丢失

见 [`hs-iv-v-keep-v1.md`](hs-iv-v-keep-v1.md)。`theories/HSKeepStrict.v` 把「沿运行保持」做完了，而且全部无条件——不要求执行域、不要求 `HFMulti.GotInv`、不要求任何分帧条件。**HS442**：`HFServerConn.vgroups` 沿服务器步逐点增长（`sstep_groups_grow`：`W_answer`、`W_switch` 把前沿那一组补成 `map fst (s_pre s) ++ ws` 再追加，`W_early` 补成 `map fst (s_pre s) ++ [r]`，其余八个构造子不动 `s_said` 与 `s_pre`），于是 `HSAnswer.RespDecided` 单调。**HS443**：因此每个服务器步都保持 `HSParse.StrictAttrib`（`sstep_strict`、`srun_strict`），不归档的客户端步也保持它（`kstep_strict_nofile`）。**HS448**：配合 `HSClient.kstep_got_owner` 得 `strict_lost_only_when_filing`——归属只可能在归档的那一步丢失；更进一步，`fileok_iff_strict` 证明「配置上所有可达状态都满足严格归属」**等价于**逐步的 `FileOk`（归档步上那条记录是服务器在该序号决定过的响应），两个方向都证了。空闲记录是服务器步做出来的，所以那几步不改变归属（`idle_head_keeps`）。**HS449–HS450**：等价定理**不能**用来归结冻结域（HS-F202）——`FileOk` 量化的是一个配置下的**所有** `JRun`，而 `HSFixed.DomKeep`、`HSFixed.DomShould` 对路径另加了 `NoDriftStep`、`HFLimits.RefusalStep`、`HFLimits.CloseOn408`，所以「域强制 `FileOk`」严格更强。而且这条更强的命题是**假的**（HS-F203）：`HSClose.idle_head_path` 把 `HSIdle.cl_should`、`HSRefuse.origin_late` 的一条运行放进两个域，`HSLimit.rfc_desync_path` 给出同一配置下另一条不满足严格归属的运行（`HSJudge.rfc_desync_not_keep` 解释过它落在域外），于是 `not_fileok_cl_should`、`dom_keep_not_fileok` 得出「域强制 `FileOk`」判为 **NO**（`dom_keep_fileok_no`、`dom_should_fileok_no`）。**原目标——两个域上的 `HSParse.StrictAttrib`——仍为 OPEN 且本批没有推进它**；`HSTimeout.IdleHead` 还是对终态的条件，对运行前缀不封闭，整配置的归纳等价搬不过去。

<!-- entry results-main 1310 -->
### HS451–HS453：HS-V 的候选版本、执行域与解释策略固定

见 [`hs-v-a-fix-v1.md`](hs-v-a-fix-v1.md)。`theories/HSHccFix.v` **不证明任何安全性质**，它固定 HS-V 后面要反复引用的三件事。**HS451**：候选取 SD-II #755 合入后 main 上的 `RHccI`——按响应实例的单连接候选 `RHccI.HCCI`、与候选分开的 `RHccI.ObsWF`、四值裁决 `RHccI.ISafe`／`RHccI.IViol`／`RHccI.IGap`／`RHccI.IIll`（本实例上记作 `HSafe`、`HViol`、`HGap`、`HIll`），分解用 `RHccI.hcci_local`（本文的 `hcci_parts`）；`RHop3` 及更晚的多跳接口不在本轮范围。随这一版本登记的 SD-II 裁决：`HFMultiEx.idle_crosses` 的差异属候选误判（R-III-7），不是协议缺陷；无走私一律写 `SDCore.ChainSmuggling`。**HS452**：执行域分三层——`ExecBase`（只有 `HFConn.JRun`，支持「形式化协议本身」的主张）、`ExecRfc`（加 `HFLimits.LimitsOk` 与 `HFLimits.RefusalStep`，对应 RFC 义务）、`ExecPolicy`（再加 `HFLimits.CloseOn408`，已裁决为**额外部署策略**）；三层的包含关系与非空性都证了（`exec_policy_rfc`、`exec_rfc_base`、`exec_layers_nonempty`），`HSFixed.DomKeep`、`HSFixed.DomShould` 落在策略层内（`dom_keep_policy`）。**凡是需要 `ExecPolicy` 的结论都不能说成「标准自身的保证」。** **HS453**：值类型取完整的 `Spec.request`，`hok := SpRun.req_sim`，只批准用于本执行域；G3 一并登记——`SpRun.sq` 压缩的是所有连续空格而不只是 obs-fold 展开的那些（对照 `SNField.quote_missed`），所以 `hok` 不是通用语义等价关系。

<!-- entry results-main 1311 -->
### HS454–HS457：请求侧投影的区间、忠实性与两条主结论

见 [`hs-v-a-req-v1.md`](hs-v-a-req-v1.md)。`theories/HSProjReq.v` 把 HF 执行的请求侧投到 `RHccI.iobs` 上，区间**不是本轮发明的**：`HSJoint.ncut` 只从客户端的字节流算切点，`qspan` 因此是执行的函数；`HSJoint.conn_write_at` 说第 `i` 个请求确实占据 `qspan k i`，`HSJoint.conn_read_at` 说日志下标 `j` 处的完整读取占据同一区间（即 HS175 的 `HSJoint.conn_span_match`）。`iw_of`（写方）与 `ir_of`（读方的 `Took` 前缀）都以 `qspan` 作下标函数，忠实性机证（`iw_of_faithful`、`ir_of_faithful`），**没有用 `HSParse.StrictAttrib`、`HFMulti.GotInv`、`HSKeepStrict.FileOk` 或 `RHccI.HCCI` 的成立来生成观察**。主结论：只以 `HFConn.JRun`（即 `HSHccFix.ExecBase`）为前提，请求侧的 `RHccI.ILAlign` 与 `RHccI.ILSem hok` 成立（`proj_align`、`proj_sem`、`proj_request_side`），`reqproj_nonvacuous` 证前提可满足。按 SD-II 的裁决，`HFConn.conn_requests` 的贡献归 HF；`¬`[`SDCore.ChainSmuggling`]` ⇒ ILSem` 仍是单独待评价的命题。两项限制写在定义与前提里：`NoPartial`（无 `Bodying`，故 `ip = None` 忠实，`bodying_not_reqproj` 机证有部分读取的执行在本文没有投影）与 `NoLateTook`（拒绝或空闲记录之后不再有完整读取，`ir_of_complete` 才成立）。**本轮没有靠丢弃拒绝、提前响应或尾部记录换取正面结论。**

<!-- entry results-main 1312 -->
### HS458：响应实例终于有了自己的字节区间

见 [`hs-v-a-resp-v1.md`](hs-v-a-resp-v1.md)。`HSAnswer.RespSpan` 只给整个响应**组**一个区间，HS-F96 登记的缺口是「组里的单个响应还没有自己的区间」，SD-II 的 F152 同指（`RHcc.LResp` 不固定组内响应的条数与顺序）。`theories/HSProjResp.v` 从字节本身补上：`HFDuplex.Wrote` 本就按组归纳，每条 1xx 贡献自己的文本、最后一条贡献其余（`wrote_chunks`），区间即 `H1Joint.spans_of` 跑在这些文本长度上。`RHccI.Seq`（不重叠、非空）成立，因为响应文本从不为空（`HFExpect.rspoctets_nonempty` 与本文的 `byclose_nonempty`）。主定理 `resp_instance_spans`：组的区间 `(a, b)` 内每条 `s_said` 的响应都有自己的区间，按写出顺序、互不重叠、恰好铺满 `(a, b)`，且区间上的字节在服务器写出流与客户端接收流里是同一段。`group_inst_count` 用候选自己的访问器 `RHccI.inst_at` 复述一遍：条数等于组内响应条数，别的序号取回空表。**这是基础设施，不是安全结论**：整条连接的 `ig`（含连接级响应标 `None`）仍待 HS459，客户端记录 `ic` 待 HS460。

<!-- entry results-main 1313 -->
### HS459：整条连接的响应区间列表

见 [`hs-v-a-ig-v1.md`](hs-v-a-ig-v1.md)。`theories/HSProjIg.v` 在 `HFMulti.GTexts`（HF 对已写出响应流的归纳说明，一组一条 `HFDuplex.Wrote`）上做归纳，构造整条连接的 `ig`：`IgSpec` 要求没有一条标成 `None`、每个标签指向真实存在的组、区间满足 `RHccI.Seq` 且落在流内、`RHccI.inst_at` 取回的条数等于该组响应条数、每个区间上的字节就是那条响应的文本。`gtexts_ig` 证明这样的列表对每个 `GTexts` 都存在；`resp_span_ig` 把它接到 `HSAnswer.RespSpan` 上（它本来就携带前面那些组的 `GTexts`）。偏移不是我们算的：归纳步里新组从 `length v` 起算，`Seq` 的保持靠「旧区间都在 `length v` 之前」与 `H1Joint.spans_of_ge`，旧区间的字节不因后续写入而改变（`slice_app`）。**没有做的事写在条件里**：连接级响应（标 `None`）由 `IgSpec` 第一条直接排除、留给 HS462，未写完的组（`s_pre`）不在 `GTexts` 内，客户端记录 `ic` 待 HS460，`RHccI.LRespI` 要两侧都投完才谈得上。

<!-- entry results-main 1314 -->
### HS460：客户端的响应记录与它读到的区间

见 [`hs-v-a-ic-v1.md`](hs-v-a-ic-v1.md)。`theories/HSProjIc.v` 给 `ic` 的单组形态：客户端的记录在 `c_got` 里，但**一条记录本身不等于一次已完成的读取**，所以区间只取自客户端已经越过的组——在 `i < c_owner k`、`i < s_done s` 与 HF 层条件（`HFMulti.Steady`、`HSRefuse.HeadKnown`、`reads`）之下，`HSParse.resp_span_parsed` 给出该组字节位于 `c_all` 中未读尾巴 `c_in` 之前，且服务器写出的响应逐条按序就是客户端记在第 `i` 个请求名下的那些（`HFDuplex.SentAs`，不是相等）。`group_records_spans`：两侧携带同一张区间表，条数三者一致（服务器写了几条、几个区间、客户端记了几条），每条区间都在未读尾巴之前结束，字节在 `c_all` 与 `s_out` 里相同。`group_lrespi_at` 把 `RHccI.LRespI` 在该序号上的两个合取项单独挑出。**只覆盖两侧都已完成的组**：进行中的组、整条连接的拼接、连接级记录与 `LRespI` 本身都没做。

<!-- entry results-main 1315 -->
### HS461：观察的良构性与「只回答写过的请求」

见 [`hs-v-a-wf-v1.md`](hs-v-a-wf-v1.md)。`RHccI.ObsWF` 与候选是分开的（SD-II F152、F154）：不良构的记录判 `RHccI.IIll` 而不是 `RHccI.IViol`，所以它必须被证明。`theories/HSProjWf.v` 把请求侧的两个分量证了：`HSJoint.texts_ncut_lt` 给区间非空、`HSJoint.texts_ncut_mono` 给区间按序，二者只依赖 `Texts`，而它对任何 `HFConn.JRun` 都由 `HFClientConn.client_texts` 给出，于是 `iw_of_seq`、`ir_of_seq`、`reqproj_obswf` 成立（其中 `took_prefix_bound` 先证完整读取的条数不超过发出的请求数，依据 `HFConn.conn_requests`）。`group_known` 给单组观察的 `RHccI.Known`：标签被 `length (iw_of k) = length (c_sent k)` 界住，依据是 `i < c_owner k` 与 `owner_le`。**没有把片段拼成某个执行的观察**：单组的 `ig`／`ic` 会断言服务器没回答别的请求、客户端也没记别的东西，这对多组连接是假的，拼装留给 HS462–463。

<!-- entry results-main 1316 -->
### HS462：连接级响应标 `None`，以及它让候选付出的代价

见 [`hs-v-a-none-v1.md`](hs-v-a-none-v1.md)。服务器没有读到对应请求就写出的响应是连接级响应，`ig` 标 `None`；HF 里最直接的一类是 `Idled` 记录（408，RFC 9110 §15.5.9、RFC 9112 §9.5），SD-II 的 R-III-7 已裁决这种响应的因果来源是连接而非同序号的请求。`theories/HSProjNone.v` 给两件事：`idle_no_read`——空闲序号上没有读取事件，`HSProjReq.ir_of` 在第一条非 `Took` 处停住；以及**对 HS459 的更正**——`HSProjIg.IgSpec` 只把标签绑到 `s_said` 的条目上，而空闲组确实有这样的条目，所以单靠它，408 可以被标成同序号请求的回答，这不忠实；`IgTagOk` 补上「标签必须指向服务器真的读到过的请求」，`idle_forces_none` 证明它在空闲序号上强制 `None`，`igspec_tagok` 给出 HS459 的列表何时满足它。判定随形状而定：该请求名下没有实例而客户端名下有记录时 `RHccI.LRespI` 与 `RHccI.HCCI` 都不成立（`lrespi_fails`、`idle_record_breaks_lrespi`、`idle_record_not_hcci`）。**按 SD-II 的裁决这是候选误判（R-III-7），不是协议缺陷**，本轮没有为躲开它做任何安排；客户端真的归档了那条记录的运行见证仍然欠着（HS464–465）。

<!-- entry results-main 1317 -->
### HS463：整条连接的一份观察，候选判它安全

见 [`hs-v-a-conn-v1.md`](hs-v-a-conn-v1.md)。`theories/HSProjConn.v` 把 HS454–HS462 的零件拼成**一次执行的一份观察**：`respspan_gtexts` 把第 `n` 组上的 `HSAnswer.RespSpan` 扩成 `0..n` 组的 `HFMulti.GTexts`（接上该组自己的 `HFDuplex.Wrote`），于是只要 `S n = s_done s` 且 `s_pre s = []`，HS459 的构造就覆盖服务器写出的每一组；`ic_of` 从同一张列表读出客户端那一侧。`conn_projection`：观察满足 `RHccI.ObsWF`、`RHccI.Known`、`HSProjNone.IgTagOk`，两侧按序号取回同一张区间表，客户端记录条数与服务器写出条数逐组相等（由 `HSParse.resp_span_parsed` 的逐条 `HFDuplex.SentAs` 证出，不是设定），并且 **`RHccI.HCCI` 成立**；`conn_projection_safe` 把它读成 `HSHccFix.HSafe`。**这是本线第一次在忠实投影出来的 HF 执行上拿到候选的正面裁决。** 条件一条都不是摆设：每个覆盖到的日志项必须是 `Took`（有一条 `Idled` 或 `Refused` 就按 HS462 翻向 `¬HCCI`）、`NoPartial s`、客户端已读完这些组、以及完整性条件「客户端没有在覆盖范围外归档记录」——最后这条候选的判定并不需要，但一份漏掉客户端记录的观察可能被错判为安全，所以写成前提。

<!-- entry results-main 1318 -->
### HS464–HS465：两组回归，HS-V-A 收束

见 [`hs-v-a-regression-v1.md`](hs-v-a-regression-v1.md)。**HS464**（`theories/HSProjEx.v`）：HS463 的条件集非空——流水线运行 `HFMultiEx.two_k`／`two_s`（`two_safe`）与本文现建的单次交换 `one_done`（`one_safe`）都满足全部条件，投影出的观察裁决为 `HSHccFix.HSafe`，条件在具体状态上逐条核对。**HS465**（`theories/HSProjDiff.v`）：`idle_joint` 在同一个形式执行（`HFMultiEx.idle_crosses`）上同时给出 `HFConn.JRun`、`¬`[`SDCore.ChainSmuggling`]`、`HFMulti.GotInv`、`HSParse.StrictAttrib`、`RHccI.ObsWF`、`RHccI.Known`、`HSProjNone.IgTagOk`、请求 0 名下没有响应实例（408 只能标 `None`）、客户端确实把 408 归档在请求 0 名下，以及 **`RHccI.HCCI` 不成立**——即 HS-V 要求的联合反例，并顺带补上 HS-IV 登记为 OPEN 的「客户端真的会归档」。**不可转移声明**：SD-II 已裁决这是候选误判（R-III-7），用户已批准冻结 HCC v1（空闲 408 判安全），所以**旧版 `RHccI` 上的这个反例不是 HCC v1 的反例**；保留它只是因为 HS 不得靠把该执行移出域外换取正面结论。对 `HCCv1.Safe` 的重新核对等 `theories/HCCv1.v` 合入 main。

<!-- entry results-main 1319 -->
### HS466–HS467：HS-V-A 评审的整改

见 [`hs-v-b-fix-v1.md`](hs-v-b-fix-v1.md)。用户的集中评审给出六项整改，本轮做需要改陈述的五项（`theories/HSProjFix.v`，6 条）。**F209**：已登记请求的区间铺到客户端决定好的字节末尾而不是输出末尾（`spans_reach_unsent`、`qspan_past_out`），SD-II 按冻结的 HCC v1 答复写方记录可以包含已决定但未完全输出的消息，代价是 `ir` 与 `ip` 的区间必须落在 `c_out` 内这项投影义务，正面结论先放在完整写出的运行上。**F210**：`HSProjReq.took_prefix` 在第一条非 `Took` 处停住，之后的完整读取不进入投影（`late_took_dropped`），HS465 的「请求两侧投影忠实 YES」已拆成三行，任意 `JRun` 下的完整性是 OPEN。**F211**：具体见证没有把 `ig`、`ic`、`ip` 绑到执行上，记为 NO。**F212**：`Took`、`Refused`、`Idled` 三类分开登记（`refused_is_asked`），请求级拒绝投影为 `Some i`，而记在请求名下的响应使该请求的实例表非空（`inst_at_some`），所以翻向另一边的机制只对连接级 `None` 成立。**F213**：补上 HS463 漏列的五个前提，并把 `s_pre` 改成完整性读法的条件（`pre_group_beyond`）。最高优先级的 **F208** 要新证明，归 HS468–HS470：`HSProjConn.ic_of` 只接受 `ig`，客户端区间不是证据。

<!-- entry results-main 1932 -->
### HS673：三种来源，同一条投影，同一个事实（F365、F366）

见 [`hs-vi-c-h3made-v1.md`](hs-vi-c-h3made-v1.md)。HS671 只登记了「冻结提取分不开三种来源」这件事，本轮接上 HF 线的 G10（`theories/HXMade3.v`）把它**证成定理**。`HSH3Made.read_then_answers`：同流已读取时，无论真实来源是本流请求、别的流的请求还是无来源，提取都给 `Answers ((0,false),0) ((0,true),0)`；`HSH3Made.unread_then_stray`：同流未读取时，三种来源都给 `Stray ((0,false),0)`。两条都用 `HSH3Made.any_source_over`（`HXMade3.any_labels` 的薄封装：任意来源可配任意 `HFXH3End.CRun`）。

未读取那一侧要一条新执行，因为 G10 现有见证的 `XSay` 不带字段声明，冻结提取得不到响应段。`HSH3Made.ahead_events` 就是 HS660 的事件表、**只把服务器读请求那一步移到它写完响应之后**，字节一个没改：`HSH3Made.ahead_is_a_run` 给出传输层可达（`HFXH3Free.xgo`），`HSH3Made.ahead_unread` 说开始写响应时该流一无所读，于是 `HSH3Made.ahead_stray` 由 HS671 的 `HSH3Why.stray_from_any_unread` 得出。**`ahead_c` 已被证明不在合规域里**（`HSH3Made.ahead_not_in_domain`，F370）：挪动读取之后服务器在事件 23 交付请求的解码字段、事件 33 才读到对应 HEADERS，与 `HSH3Src.delivery_source` 冲突，所以它是传输层对照见证，不能当合规域的反例。来源标注也已绑定到具体响应（`HXMade3.Source_of t 0 0 src`，经 `HXMade3.wire_blind`，F371），而 `fit_c` 上的 `Some 4` 只是「另一个请求流编号的来源标注」；真实存在另一条请求的见证是 `HSH3Made.mix_other_request`（HS663 双流执行，服务器在流 0 作答前确实读到过流 4 请求的一个帧）。

本轮还做掉了 F363 的简化路线：`HSH3Made.no_desync_from_domain` 说 `xs c = t` ＋ `CRun` ＋ `H3Fit` ＋ `Prompted` ＋ `TRConn3.In_turn` 就给出 `~ Desync3 c`，**不要 `Done_then`、不要 `One_way`**（`HSH3Safe.sound3_from_fit` → `TRConn3.conn3_core` → `TRExact3.exact_no_desync`，单元层面用 `HSH3Safe.no_unsourced`）；但它给不出 `Core (Src3 c)`，那一侧要等价式因而仍要 `Done_then`。

F365 也在本轮：`HSH3Made.grounded_not_from_wire` 说「生成之前读过」（G10 的 `HXMade3.Grounded`，看 `MMake`）**不是投影的函数**——HF 线的 `HXMade3Ex.ahead_all` 在同一条投影上给出两种判定——而冻结提取的条件（`~ TRConn3.Unasked_at`，看 `TRConn3.Starts_at` 即 `XSay` 的位置）是。两个问题不能相互替代。

<!-- entry results-main 1944 -->
### HS675：`Prompted` 换成协议义务，`In_turn` 要的是读取（F363）

见 [`hs-vi-c-h3turn-v1.md`](hs-vi-c-h3turn-v1.md)。YES 判定剩下的两项前提，本轮处理掉一项。连接层的两个声明里只有 `CEnd` 有自己的前提（`HFXH3End.CStep` 的 `CS_end` 要求该 lane 已结束、未被叫停、并被整条取走），`CDone` 只要求这一侧还活着，所以 `HFXH3End.Prompted` 的作用就是借前者给后者加内容：`HSH3Turn.prompted_drained` 说 `Prompted` 下每个 `CDone` 处该 lane 都已 `HFXH3End.Drained`。把这条义务单独写成 `HSH3Turn.Settled`（不提 `CEnd`），再用 `HSH3Turn.promptly` 在每个 `CDone` 前补一个 `CEnd`，就有 `HSH3Turn.settled_promptly`（运行保持）、`HSH3Turn.promptly_xs`（投影一字不差）、`HSH3Turn.promptly_prompted`，而提取看不出差别（`HSH3Turn.full3_promptly`、`HSH3Turn.in_turn_promptly`、`HSH3Turn.deeds_promptly`、`HSH3Turn.took3_promptly`、`HSH3Turn.unsent3_promptly`）。于是 **`HSH3Turn.settled_no_desync`：`xs c = t` ＋ `HFXH3End.CRun` ＋ `HSH3Fit.H3Fit` ＋ `Settled` ＋ `TRConn3.In_turn` ⟹ `~ Desync3 c`，`Prompted` 的记账形式消除**。`HSH3Turn.lift_settled` 给出正面的一边（`HSH3Turn.fit_settled`、`HSH3Turn.mix_settled`：HS660 与 HS663 的执行都满足），`HSH3Turn.part_early_not_settled` 给出排除的一边。**两个条件互不蕴含**：`HSH3Turn.bare_c` 满足 `Settled` 而不满足 `Prompted`，`HSH3Turn.stopped_c` 反过来（`XS_stop` 只要求存活，所以消息交付完毕之后仍可合法地叫停，`Settled` 的 `x_stop` 那一项就失败）。所以消除的是记账形式，**不是无条件放宽执行域**（F373）。`TRConn3.In_turn` 本轮没有消除，但证清了内容——它要的是**读取**而不是**到达**（`TRConn3.Asked_by` 只看 `HFXH3Free.heard`，而 `heard` 只由 `XRead` 填充），并且 `HSH3Turn.unasked_undelivered` 说域内的违反必然是「服务器没有解码过这条请求就作答」（依据 `HSH3Src.delivery_source`）。

<!-- entry results-main 1956 -->
### HS681：合规域里一条没读就作答的执行

见 [`hs-vi-c-h3blind-v1.md`](hs-vi-c-h3blind-v1.md)。HS675 把域内违反 `TRConn3.In_turn` 的形状收窄成「服务器没读也没解码这条请求就作答」，本轮把这样一条执行建了出来：`HSH3Blind.blind_events` 是 HS660 的字节表，**一个字节没改**，只把服务器读请求、交付请求字段与段确认的写出**作为一整块**移到写完响应之后（`HSH3Blind.blind_order` 逐下标核对，段确认仍在解码之后）。`HSH3Blind.blind_is_a_pair` 证明它在形式化合规域里（`HSH3Fit.H3Fit`，两侧义务逐条补齐），`HSH3Blind.blind_request_arrived` 证明响应开始写出时请求的八个八位组**已经全部到达**、客户端也已 `XFin`，只是服务器还没读。于是 `HSH3Blind.blind_not_in_turn`（`H3Fit` 推不出 `In_turn`）、`HSH3Blind.blind_stray`（提取记为 `Stray`）、`HSH3Blind.blind_desync3`（客户端取用那 12 个八位组，`DA_none` 归属失步）；`HSH3Blind.blind_settled` 又证明它满足 HS675 的 `HSH3Turn.Settled`，所以准确的结论是 `CRun` ＋ `H3Fit` ＋ `Settled` 推不出无失步。作答时刻的状态由 `HSH3Blind.blind_state_at_answer` 逐项读出（已写 8、已到达 8、已取走 0、`x_fin` 真、该请求流 `heard` 为空，而编码器流上的 4 条指令已读），`HSH3Blind.blind_no_delivery_yet` 另证此前没有这条请求字段段的解码交付。**登记为两条关于 `H3Fit` 的 NO（待机检验收）**：`H3Fit ⟹ In_turn` 与 `H3Fit ⟹ 无冻结 SD 2.0 失步`。完整 RFC 合规域与 SD 2.1 **维持 OPEN**：用户已裁决暂不接受它作为完整 RFC 合规域的 NO 见证，带正文的 200 响应要解释服务器如何确定请求方法、目标资源与「成功处理」的语义（RFC 9110 §5.3、§15.3.1）。

<!-- entry results-main 2016 -->
### HS690：三个版本落在同一处，差别只在协议给了什么

见 [`hs-vi-d-sum-v1.md`](hs-vi-d-sum-v1.md)。HTTP/1.1 也进了同一个框架（`theories/HSVers.v`）：HSD-IV-A 那条连接 `HSDH1.head8z` 上的四种登记（`HSDSd21.zt`）给出 `HSVers.h1_take_not_on_conn`（投影定不下客户端把八位组用在哪条请求上）与 `HSVers.h1_plus_not_on_use`（投影加使用事实仍定不下 SD 2.1 判定）。`HSVers.versions_table` 把三个版本的这两条放进一条定理。**这里的 NO 说的是信息不充分，不是说三个协议都有失步。** 差别在协议给出的关联保证：HTTP/1.1 的顺序本身就是关联（`HSDSd21.s21_counted`，客户端把每个八位组记在服务器写它时那条请求的号下，代价是要 `ZRule ZNone`＋`HSDH1.H1` 这个域），HTTP/2、HTTP/3 用流号代替顺序，适用域更宽，而流号说的是「在哪条流上说」，不是「为哪条请求而产生」，单一来源下两者重合，多来源下不再重合。三条是不同定义下的不同性质，**没有排强弱**，排强弱要的语义映射本轮没有建立（HS-F389）。成果名称按用户审定为**「三代 HTTP 形式化执行域中 SD 2.1 判定的信息不充分性定理」**，不用「真实事务来源不可观察性定理」的说法。无失步的充分条件三条都在（`HSDSd21.s21_safe`、`TRMade2.own_fine`＋`TRMade2.sound_desync`、`TRMade3.own_fine`＋`TRMade3.sound_desync`），每一条都要端内部的事实。HS-VI-D 到此收尾。

<!-- entry results-main 2004 -->
### HS688–HS689：HTTP/2 的判定也落在归属一项上

见 [`hs-vi-d-h2made-v1.md`](hs-vi-d-h2made-v1.md)。在 SD-2.1-B 的 HTTP/2 执行层（`TRMade2.RRun`）上，`HSH2Made.plus_split2` 把判定拆成只看形式化连接投影的 `HSH2Made.Wire_part2` 与归属 `TRMade2.Astray`；归属与判定都不被投影加客户端使用事实决定（`HSH2Made.astray_not_on_use2`、`plus_not_on_use2`，先证于 `TRMade2.Grounded2` 子域）。见证是 SD-2.1-B 的 `TRMade2Ex.normal_fine` 与 `TRMade2Ex.other_seen`：同一条连接 `TRMade2Ex.two_c`、同一组 `RTake`、两张来源表、相反判定，而投影那一块对两条都不成立（`HSH2Made.two_part_free`），所以差别全在归属。HS685 的较粗投影经 `HFXH2Into.shape` 映射后是这份投影的函数（`HSH2Made.shape_wire`），所以结论不是扔掉读取事件换来的——但这不等于 `conn` 能还原原始事件表，`shape` 丢掉的部分本轮不证可逆。第二层的另一半也已证：同一条连接、同一张来源表、两种使用（`HSH2Made.take_not_on_conn`、`take_not_on_conn_g`）。**HTTP/2 与 HTTP/3 至此落在同一处，各有自己的见证。**

<!-- entry results-main 1992 -->
### HS685：HTTP/2 上生成在线路上，交付不在

见 [`hs-vi-d-h2seen-v1.md`](hs-vi-d-h2seen-v1.md)。HTTP/2 的线路投影（`HSH2Seen.wire_of`：把字节放上连接的事件，去掉一端拿它们做什么）决定「某端在某流上生成的第 k 条消息」（`HSH2Seen.generated_on_wire`，经 `HSH2Seen.said_wire`），但**不**决定「客户端是否持有整条响应」（`HSH2Seen.delivery_not_on_wire`）：HS641 的交换与 `HSH2Seen.one_unread`（同样的动作，只少了客户端末次读）在连接上放的字节逐项相同（`HSH2Seen.one_same_wire`），一条交付、一条不交付。与 HTTP/3 的第二层同形。这一层给的来源事实到 `HSH2Seen.h2_origin_facts` 为止——交付指名了生成者，没有指名为哪个请求而生成。

<!-- entry results-main 1980 -->
### HS682–HS684：连接记录决定判定的哪一部分

见 [`hs-vi-d-h3seen-v1.md`](hs-vi-d-h3seen-v1.md)。`HSH3Seen.plus_split` 把 SD 2.1 的失步判定按「看得见／看不见」重新分组：`TRMade3.desync_is` 的前三项都只看**形式化连接投影**（`HSH3Seen.Wire_part`），第四项归属（`TRMade3.Astray`）不是。于是性质分成三层，并且严格可分（`HSH3Seen.seen_table`）：**投影就决定**的（`TRConn3.In_turn`、前三项）、**要投影加客户端使用事实**才决定的（`TRMade3.Takes`）、**两者都不决定**的（归属、`TRMade3.Desync_plus`、`HXMade3.Own_stream`）。HS678 那对判定相反的执行上前三项都不成立（`HSH3Seen.mix_part_free`），所以两个判定之间的**全部**差别就是归属一项。换句话说，「响应是为哪个请求生成的」不是模型记少了，而是任何只看这份投影的判据都填不上的缺口；补上它要端点自己的证据，完整前提见 `TRMade3.own_fine`（`WRun` ∧ `Sound3` ∧ `Grounded` ∧ `Own_stream` ∧ `By_stream`）。三条否定结论在 `HXMade3.Grounded` 子域上单独成立（`HSH3Seen.grounded_table`）；否定结论不随执行域自动缩小，肯定结论随（`HSSeen.settles_domain`）。

<!-- entry results-main 1968 -->
### HS678–HS679：`Grounded` 定不下响应来源，盲答执行上 `Own_stream` 不可达

见 [`hs-vi-c-h3lanes-v1.md`](hs-vi-c-h3lanes-v1.md)。本轮用 HS677 的构造器 `HXMade3Put.grounded_lanes`，在 HS663 的两流连接上造出**两条投影完全相同、都满足 `HXMade3.Grounded`、每条流都恰一条响应、而来源登记不同**的执行（`HSH3Lanes.mix_two_sources`）：一条把流 0 的响应登记在流 0 的请求名下（因而满足 `HXMade3.Own_stream`），另一条登记在流 4 的请求名下（因而不满足）。所以**`Grounded` 不足以确定响应来源**，而线路上看不出区别——冻结 SD 2.0 对这两条执行判同一结果（`HSH3Safe.mix_verdict` 只看投影）。另一面是 HS681 的盲答执行：`HSH3Lanes.blind_no_own` 证明凡投影为 `HSH3Blind.blind_c` 且满足 `Grounded` 的执行都**不可能**满足 `Own_stream`（那条 200 写出时服务器在该流上什么都没听到），`HSH3Lanes.blind_answer_elsewhere` 进一步说它的来源必然是别的流或无来源，`HSH3Lanes.blind_w_no_own` 把同一结论抬到 SD 2.1 的 `TRMade3.WRun` 上——与 `TRMade3.own_fine` 对上：想用「按自己这条流归属」在那条执行上清掉失步，是做不到的。支撑这些的是一组一般工具：响应帧能从哪里开始，在一条具体连接上是个有限检查（`HSH3Lanes.frames_late`、`HSH3Lanes.frames_on`、`HSH3Lanes.heard_at_writes`）。本轮还把判定做到了 SD 2.1 的执行层：`HSH3Lanes.mix_two_verdicts` 给出同一条连接上两次 SD 2.1 运行，**客户端的使用事实逐条相同**（都取流 0 响应的第 0 个八位组、都归于请求 0），一条无失步、一条失步，差别只在登记，所以「`mix_c` 在 SD 2.1 下是否失步」不是由投影决定的问题；而消息边界一类的失步与登记无关——`HSH3Lanes.message_plus` 证明任何 SD 2.1 运行只要投影上有 `TRDesync.D_message` 就有 `TRMade3.Desync_plus`，`HSH3Lanes.part_early_plus` 把 HS672 的提前声明见证接了上去。提升用的是 SD 线已有的 `TRMade3.mrun_w`（`HSH3Lanes.blank_w`），并显式补上 `W_take` 的使用事实，不拿归属检查空真的运行宣布安全。

<!-- entry results-main 1920 -->
### HS672：提前声明判为失步（HTTP/3 的第一个执行层面 NO）

见 [`hs-vi-c-h3early-v1.md`](hs-vi-c-h3early-v1.md)。HS670 把提前声明登记为 OPEN，理由是冻结的等价式不适用；用户的 F362 要求直接展开冻结的 `Desync3` 判定。`theories/HSH3Early.v`（新建）判出来了：**`HSH3Early.part_early_desync3` 说有失步，`HSH3Early.part_early_not_core` 说核心不成立**。

判定点是 `TRDesync.Desync` 第一支 `TRDesync.D_message` 的 `DM_short`：写方在流 0 上的消息是 12 个八位组（`HSH3Early.part_early_put`，经 `TRDesyncThree.deeds3` 的 `T_put`），而读方的 `CDone` 声明使它那一侧按**已结束**切，把读到的 9 个八位组记成一条完整消息（`HSH3Early.part_early_got`，经 `TRDesyncThree.deeds3` 的 `T_done`），`9 < 12`。读方的解码见证是这条执行里客户端实际交付的那一个（`HSH3Early.decodes_dlv`，用 `HSH3Read.dlv_of`）。一般形式 `HSH3Early.declare_short_desync` 对任意连接成立：**读方把一段消息宣告为完整，而同一起点的写方消息延伸到读方所认定的终点之外（`f < z' < z`），就构成 SD 2.0 的消息边界失步**；两端的消息恰好同处结束时本定理不判定（F368）。

`Core` 这一侧也能判，因为 `TRExact3.exact_no_desync` 的前提只有 `HFXH3End.CRun` 与 `TRExact3.Full_frames`（没有 `Done_then`、没有 `One_way`），两项都由域给出（`HSH3Early.part_early_full_frames`）；再经 `TRUnits.With_units` 的 `U_old`、`TRCommon.core_less` 与 `TRGate.re_core` 从「有失步」反推「核心不成立」。**这是 SD 2.0 定义下的失步判定，不是规范违反判定**——`HFXH3End.CStep` 的 `CS_done` 只要求存活，HF 专门保留了这种执行能力。另有 F363 第一项：`HSH3Early.one_way_from_fit` 说 `H3Fit` 直接推出 `TRExact3.One_way`，于是 `HSH3Safe.verdict_from_domain` 还要额外给的是 `Prompted`、`Done_then` 与 `TRConn3.In_turn` 三项（F369：`In_turn` 不能从剩余义务里消失，它正是「响应开始之前是否读取过请求单元」）。F367 也在本轮补上：`HSH3Early.cut_zero_no_span` 说 HS666 的取消执行在首流上根本没有响应段，所以 `HSH3Early.cut_no_stray_zero` 说那里既没有 `Answers` 也没有 `Stray`。

<!-- entry results-main 1908 -->
### HS671：事务来源与流号归属（三个问题分别回答）

见 [`hs-vi-c-h3why-v1.md`](hs-vi-c-h3why-v1.md)。`theories/HSH3Why.v`（新建）按用户的要求**分别**回答三问，并且第三问不引用前两问，三问的答案并不一致。

**响应是否在请求所属的流上传输**：是，且是按构造如此——`HSH3Why.answers_same_stream` 从归属事实本身反演出同一个流号出现两次（`((i, false), f)` 是响应段，`((i, true), 0)` 是同一个 `i` 上的请求起点），模型里不存在跨流配对的事实。**响应产生前是否已经收到请求**：是，但只在冻结定义的弱义上——`HSH3Why.answers_request_first` 经 `TRConn3.made_asked` 给出响应开始的那个时刻与那时的 `TRConn3.Asked_by`，它只要求服务器已读到该流的一个 HEADERS 或 DATA 单元（未知帧不算，读到而未解码的 HEADERS 算），不要求请求全部到达、已被解码或已被宣告读完，`HSH3Why.asked_by_without_done` 给出归属立在「请求还没读完」的历史上的情形。

**响应是否确实为该请求生成**：**本轮无法回答，登记为 HF 的表达能力缺口**。`HSH3Why.answers_from_any_request` 说明了原因——`TRConn3.Conn3` 的规则 `N_for` 的充分条件只要「有一个响应段」加「在它开始前读到过任意一个 HEADERS 或 DATA 单元」，该单元的字节、字段、位置与响应的字节都不进入前提，**前提里没有把两者联系起来的条件**。HF 线已确认并接下这个缺口，范围是 **HTTP/3 直连、由源站作答**（`HFXH3Free.XRun`、`HFXH3End.CRun`、`HFXBackH3.h3_back` 都不记来源；代理一侧的 `BGive` 与 HTTP/1.1 的 `HXOrder.Made_for` 不缺）。另一侧的 `HSH3Why.stray_from_any_unread` 说冻结提取对「该流未读到单元」只给一个 `Stray`，分不开「为本流尚未读到的请求生成」「无来源」「为别的流生成」三种情形，这一缺口（SD2-F53 ↔ G10）本轮只登记，冻结定义未动。具体执行的归属事实见 `HSH3Why.fit_answers`、`HSH3Why.part_answers`、`HSH3Why.mix_answers_zero`、`HSH3Why.mix_answers_four`、`HSH3Why.cut_answers_four`，而 `HSH3Why.cut_no_answer_zero` 说 HS666 的取消执行在首流上连一个响应段都没有，那条流上既无 `Answers` 也无 `Stray`。

<!-- entry results-main 1896 -->
### HS670：四条 HTTP/3 执行的安全判定（第一份二值结论）

见 [`hs-vi-c-h3safe-v1.md`](hs-vi-c-h3safe-v1.md)。HS669-C-2 把 HS 的执行接到冻结的 `TRUnits3.src3_core` 之后，本轮回答它留下的问题：**有没有失步**。`theories/HSH3Safe.v`（新建）给出四条具体执行的判定——`HSH3Safe.fit_verdict`（HS660）、`HSH3Safe.part_verdict`（HS669-C-1 分阶段执行）、`HSH3Safe.mix_verdict`（HS663 反序完成）、`HSH3Safe.cut_verdict`（HS666 合法取消），每条都是 **`Core (Src3 c)` YES、`Desync3 c` NO**。

判定全部走冻结定义。`TRUnits.desync_u_is` 把 `Desync3` 拆成连接事实层面的 `TRDesync.Desync (deeds3 c)` 与单元层面的无来源消费 `TRUnits.D_unsourced`：前者由 `TRConn3.conn3_core` ＋ `TRExact3.exact3` 得到，其四项前提里 `TRConn3.Sound3` **由执行域直接给出**（`HSH3Safe.sound3_from_fit`：一致性来自 `HSH3Fit.fit_consistent_both`，不写空单元来自 `HSH3Core.out_says_nonempty`），`HFXH3End.Prompted` 由声明的构造给出，`TRConn3.In_turn` 由布尔判据 `TRConn3.turnb` 在每条执行上验算；后者是本轮的一般结果 `HSH3Safe.no_unsourced`——**只要连接是一条 `CRun` 且两端 `Sound3`，就不存在被读方当作消息一部分而写方没有放进任何消息的字节**，证明只用 `TRConn3.read_part`（读方听到的单元是写方所说单元的前缀）。`HSH3Safe.verdict_from_domain` 把这些合成一条可复用的判定定理。

**A／B／C 三阶段与提前声明**：C 阶段的声明有传输层依据（`HSH3Core.stage_c_end_notice`），判定就是 `part_verdict`；A、B 阶段没有有依据的声明，那里的声明都是提前声明——`HSH3Safe.part_early` 是「B 阶段宣告完整后继续读」的连接，`HSH3Safe.part_early_run` 说它合法且字节不变，而 `HSH3Safe.part_early_not_prompted` 与 `HSH3Safe.part_early_not_done_then` 说它既不满足 `Prompted` 也不满足 `Done_then`，**所以冻结的 `conn3_core` 与 `src3_core` 都不适用，提前声明的判定本轮给不出，如实登记为 OPEN**。

**这属于哪一层执行域**：四层里的**第四层**——当前实际接入的四条具体执行，每条在 `HSH3Fit.H3Fit` 意义下合规并配了本轮选定的声明扩展。**没有任何关于整个 `H3Fit` 的结论，更没有关于 HTTP 标准的结论。**

<!-- entry results-main 1884 -->
### HS669-C-3：保住什么，什么仍可能失效（F354–F356）

见 [`hs-vi-c-h3keep-v1.md`](hs-vi-c-h3keep-v1.md)。`theories/HSH3Keep.v`（新建）把三条整改落在可达的执行上。**F354**：`HSH3Keep.pend_t` 是 A 阶段的执行再加一段**从未交付**的字段段（服务端再写一段、客户端读到它），`HSH3Keep.pend_before` 有实例、`HSH3Keep.pend_loses` 没有、`HSH3Keep.old_reading_not_monotone` 给出 `∃ t u. ReaderMessage(t) ∧ ¬ReaderMessage(t ++ u)` 并附 `HFXH3Free.XRun` 的可达性（**证明层次**：只到传输层运行，没有再证 `HSH3Fit.H3Fit` 的域内义务）。

**F355**：`HSH3Keep.ReaderMessageUpto` 把生命周期建在 `HSH3Live.reads_upto` 上，三态 `HSH3Keep.Life2None`／`Life2Part`／`Life2Whole` 由 `HSH3Keep.life2_cases` 与 `HSH3Keep.life2_apart` 给出，`HSH3Keep.upto_agrees` 说无待决位置时与旧判定一致，`HSH3Keep.pend_keeps` 说同一条扩展下新读法**保住了**实例。它不是单调的：消息以 trailer 结束后再读到帧，`HFH3Frames.step` 一律给 `None`（`HSH3Keep.pend2_breaks`）。所以按评审建议分成两件事——`HSH3Keep.MessageFormed`（某个前缀上装出过实例，**单调**：`HSH3Keep.formed_mono`、`HSH3Keep.upto_formed`）与当前事件表是否仍是消息（可能失效：`HSH3Keep.formed_without_current`）。

**F356**：`HSH3Keep.upto_is_shape` 说 `ReaderMessageUpto` 恰是 `HFH3Frames.complete_shape`（一个形状），`HSH3Keep.accepted_is_more` 说 `HFH3Frames.accepted` 还要 `HFH3Frames.whole`；`HSH3Keep.pend3_t` 把那个待决段交付后结构成立（`HSH3Keep.pend3_has_shape`）而消息是模型自己定义的 `HFH3Frames.malformed`（`HSH3Keep.pend3_malformed`，经 `HFH3Frames.second_response`：trailer 带着 `:status`）。于是四项事实**需要分别记录**，其中两条蕴涵已经成立（F360）：读方完整消费蕴涵写方结束（`HSH3Keep.read_complete_gives_ended`，经 `HSH3Keep.fin_flag_event`——`x_fin` 只能由 `XFin` 置位），消息语义合法蕴涵结构形成（`HSH3Keep.legality_gives_shape`）；反方向都不成立，`HSH3Keep.shape_without_legality` 给出结构成立而消息不合法的那条执行，**语义合法没有进入任何实例判定的前提**。

<!-- entry results-main 1872 -->
### HS669-C-2：从 HF 的执行提取 SD 2.0 所需的事实

见 [`hs-vi-c-h3core-v1.md`](hs-vi-c-h3core-v1.md)。SD 2.0 已冻结，HTTP/3 的提取是 `TRUnits3.Src3`，等价式 `TRUnits3.src3_core` 要求连接满足 `TRExact3.Full_frames`、`TRExact3.One_way` 与 `TRExact3.Done_then`。`theories/HSH3Core.v`（新建）把这三项从执行本身与两端自己的义务里取出来：`HSH3Core.lift_ends` 说一条 HF-X 执行加上两端的声明（`CEnd`／`CDone`，排在全部字节事件之后）就是一条连接，**持有同样的字节**（`HSH3Core.lift_xs`），`HFXH3End.Prompted` 与 `Done_then` 按构造成立；`HSH3Core.one_way_in` 用 HS 线已有的 `HSH3Once.delivered_once` 从读方义务 `HFXH3Plays.In_` 推出 `One_way`，`HSH3Core.one_way_pair` 把两端合成连接一级的那一条，**没有外填**；`HSH3Core.full_frames_of` 把 `Full_frames` 化成「这条执行不写空单元」。

**传输层通知与读方自行声明是两件事**：`CEnd` 要「存活 ∧ 未停读 ∧ 对端 FIN ∧ 字节全部取走」，`HSH3Core.can_end_is_read_complete` 说这恰是「存活 ∧ 未重置 ∧ `HSH3Live.ReadComplete w i s`」，于是 `HSH3Core.stage_b_no_end_notice`（B 阶段拿不到 `CEnd`）与 `HSH3Core.stage_c_end_notice`（C 阶段拿得到）。但 `CDone` **只要求存活**（`HSH3Core.declare_needs_only_life`），所以读方仍可提前宣告完整：`HSH3Core.early_done_run` 说这是一条持有同样字节的合法连接，`HSH3Core.early_done_not_prompted` 说前面没有 `CEnd` 的声明一律不满足 `HFXH3End.Prompted`，`HSH3Core.stage_b_early_done` 与 `HSH3Core.cut_zero_early_done` 给出 B 阶段与 HS666 取消执行上的两条。**提前声明是否构成失步按冻结定义独立判定**（HS670）。

**四条执行都接上了冻结的等价式**：`HSH3Core.fit_core_iff`（HS660）、`HSH3Core.part_core_iff`（HS669-C-1 的分阶段执行）、`HSH3Core.mix_core_iff`（HS663）、`HSH3Core.cut_core_iff`（HS666），即 `Core (Src3 c) ⟺ ~ Desync3 c`。**五项核心是否真的成立（也就是有没有 `Desync3`）本轮不作判断**，那是 HS670；`TRExact3.Full_frames` **由执行域直接推出**（`HSH3Core.out_says_nonempty`：`HFXH3Plays.Out` 的每个写出分支都要 `read_unit` 成功，而 `HFXH3Units.unit_nonempty` 排除空输入 → `HSH3Core.full_frames_from_fit`、`HSH3Core.domain_gives_full_frames`），`HSH3Core.one_way_pair` 也允许两端各用自己的限制与预算。报告第五节逐项登记了哪些事实可直接得到、哪些依赖额外假设（**声明是附加构造**：`CEnd`／`CDone` 不在执行里，是为得到连接而加的，所以证明的是「存在满足要求的声明扩展」而不是「实际发生的声明就是这些」）、哪些当前无法表达（**事务归属由流号给定**——`TRConn3.Conn3` 的 `N_for`／`N_none` 把响应段归到同一流号的请求上，只附一个时序条件，归属本身不是从 HTTP 语义推出的；按语义消费完毕；中间响应与 trailer 在 `TRConn3.msgs` 里的体现；是否 `Desync3`）。

<!-- entry results-main 1860 -->
### HS669-C-1：消息生命周期——写方结束、读方读完、消息语义（F351–F353）

见 [`hs-vi-c-h3live-v1.md`](hs-vi-c-h3live-v1.md)。HS669-A 的生命周期判定把写方的 FIN 当成了读方的消费。`theories/HSH3Live.v`（新建）把三件事分开：`HSH3Live.WriterEnded`（写方写出了 FIN，事件表的事实）、`HSH3Live.ReadComplete`（读方取走了每一个字节且通道已结束，**状态**的事实，即 `HFXH3End.Drained`）、`HSH3Live.ReaderMessage`（读取装配成一条带内容的消息）。`HSH3Live.fin_not_read` 给出最小见证：写方写完并 FIN 时读方可以一个字节都没读，所以 `HSH3Read.ReaderWhole` 在与 `ReadComplete` 的对应关系证明之前不能当作 SD 2.0 的完整消费事实（F351）。F352 的不一致写成了 `HSH3Live.ended_breaks_old`（带 trailer 的消息同时满足旧的 `ReaderNone` 与 `ReaderMessageExists`），本轮换成一条判据 `HSH3Live.carries`，三态 `HSH3Live.LifeNone`／`LifePart`／`LifeWhole` 由 `HSH3Live.life_cases`（必居其一）、`HSH3Live.life_apart`（两两互斥）、`HSH3Live.life_none_iff`（`LifeNone ⟺ ~ ReaderMessage`）给出。

**单调性（F353）**：按 HS669-A 的读法**不成立**——`HSH3Live.pending_erases` 说读取记录里只要有一个未交付的 HEADERS 单元，整张事件表就是 `None`，`HSH3Live.later_pending_erases` 据此给出「前缀上有实例、延长后没有」的反例。本轮的 `HSH3Live.read_upto` 把「已经形成的事件表」与「仍在等待解码的位置」分开保存：`HSH3Live.upto_is_reads_as` 保证没有待决位置时与旧读法一致（HS669-A 的结果一条不丢），`HSH3Live.dlv_mono` 说交付只会累积，`HSH3Live.instance_never_erased` 说任意追加执行后事件表仍以原来的为前缀——**已经形成的实例不会被新的待决项抹去**。

**部分消息执行（A／B／C）**：`theories/HSH3Part.v`（新建）把 HS660 的执行挪动两个事件——客户端一读到 HEADERS 帧就交付响应字段，服务端在客户端读两个 DATA 帧之间才结束通道——得到 `HSH3Part.par_t`，三个阶段是同一条执行的连续前缀：A（未 FIN／已交付／主体未读完）、B（已 FIN／已交付／主体未读完）、C（已 FIN／已交付／主体已读完），见 `HSH3Part.par_stage_a`、`HSH3Part.par_stage_b`、`HSH3Part.par_stage_c`。**B 与 C 被新判定区分（`LifePart` 对 `LifeWhole`），而旧判定区分不了**：`HSH3Part.par_old_whole_at_b` 说在 B 上 `HSH3Read.ReaderWhole` 已经成立（还有一个 DATA 帧没读），而 `HSH3Read.ReaderPart` 不可能成立（它要求通道未结束）。`HSH3Part.par_upto_stages` 说明 A 与 B 的消息结构完全相同，**结构里看不出消费**。这条执行在域里：`HSH3Part.par_is_a_pair`（`HSH3Fit.H3Fit`）。HS666 的取消执行作为独立回归保留：`HSH3Part.cut_life_none`。

<!-- entry results-main 1848 -->
### HS669-A＋B：按读取位置重建读方实例，以及「有没有实例」（F347–F350）

见 [`hs-vi-c-h3read-v1.md`](hs-vi-c-h3read-v1.md)。HS668 的读方实例是「交付的字段列表 ＋ 读到的 DATA 列表」一对，丢掉了两类事件的相对位置。本轮把实例建在读取位置上：`theories/HSH3Read.v`（新建，15 条）用 HS664 的那个下标定义 `HSH3Read.Delivered`（读方为这条流上第 `j` 个读取单元交付了哪些字段）与找出它的函数 `HSH3Read.dlv_of`，再用 `HSH3Read.reads_as` 把这条通道读到的单元**按读取顺序**变成帧事件表——HEADERS 单元填入为那个位置交付的字段，DATA 单元给出载荷，`HSH3Read.reads_as_sound` 保证每一项都落在它自己的位置上。于是 `HSH3Read.fit_reader_streams` 与 `HSH3Read.mix_reader_streams`：**读方按读取顺序重建出来的事件表，就是写方那一侧的事件表**（`HFH3Examples.qstream`、`XH3.rs0`、`[Headers q2]`、`[Headers a4]`）。`HSH3Read.fit_delivery_after_data` 把交付时间单独记下来——HS660 执行里第 42 个事件读 HEADERS、43 与 44 读两个 DATA、45 才交付字段，所以按交付时间重排消息是错的。

**三态与唯一性**：`HSH3Read.ReaderNone`、`HSH3Read.ReaderPart`、`HSH3Read.ReaderWhole` 互斥（三条 `reader_*_not_*`），完整的见证是 `HSH3Read.fit_reader_whole`，未交付的是 `HSH3Read.cut_reader_zero_none`（HS666 取消的流 0 连事件表都没有）；部分消息在本域没有见证，如实登记。`HSH3Read.split_cases`、`HSH3Read.split_unique`、`HSH3Read.one_instance_unique` 补上 F348：满足 HS668 条件的切分唯一。

**终态与存在性**：`theories/HSH3Hold.v`（新建，10 条）补 `HFH3Frames.accepted` 允许的另一种终态——`HSH3Hold.ended_pieces` 说 trailer 之后既无字段段也无 DATA，`HSH3Hold.content_to_ended` 与 `HSH3Hold.await_ended` 给出以 trailer 结束的方向怎么切（F349）。`HSH3Hold.read_heads`／`HSH3Hold.heads_read` 让每个交付的字段段带上它被读到的位置，`HSH3Hold.head_positions_rise` 说这些位置两两不同，所以**字段内容相同的两个段仍是两个实例**，中间响应有了自己的身份。`HSH3Hold.ReaderMessageExists` 把「有没有实例」写成谓词（F350），`HSH3Hold.cut_zero_writer_whole_reader_none` 则把 SD 2.0 事实提取的约束写成定理：写方装出完整请求并发了 FIN、读方读到了那个 HEADERS 帧，而读方一个字段段都没有交付、没有消息实例——`WriterComplete(i) ⇒ ReaderMessageExists(i)` 这条无条件蕴涵不成立。取消本身是不是失步，仍要按 SD 2.0 独立判断。

<!-- entry results-main 1836 -->
### HS668：消息实例切分（F337，部分解决）

见 [`hs-vi-c-h3msg-v1.md`](hs-vi-c-h3msg-v1.md)。F337 留下的问题是：两段不同的字节是两个读取单元实例，它们是不是同一条 HTTP 消息要由消息语法与实例切分决定，而实例切分此前在 HS 线里没有定义。`theories/HSH3Msg.v`（新建，11 条）把 `HFH3Frames.step` 已经规定的形状证出来：`HSH3Msg.content_pieces` 说一旦这个方向开始带消息，**其后读到的 DATA 载荷恰好就是这条消息的主体片段、按原顺序、中间不夹任何字段段**（拦住第二个字段段的是 `HSH3Msg.ended_stays`）；`HSH3Msg.await_content` 与 `HSH3Msg.one_instance_per_direction` 给出切分本身——只要 `HFH3Frames.scan` 装配出一条消息（即不带 trailer 的 `Content` 终态），事件就**存在**「若干中间响应段 → 一个首个字段段 → 其后的 DATA」这样的切分，于是**「哪些读取构成这条消息」在模型里有了答案**。

**读方的实例**：`HSH3Msg.delivered_heads` 是读方在这条流上交付出来的字段列表，`HSH3Msg.heard_data` 是它读到的 DATA 载荷，`HSH3Msg.reader_instance` 合成一对。`HSH3Msg.fit_instances`、`HSH3Msg.mix_instances`、`HSH3Msg.mix_instances_are_the_writers`、`HSH3Msg.reader_instances` 在 HS660 与 HS663 的四条消息上验算了**读方实例就是写方装出的实例**；而 `HSH3Msg.cut_zero_no_instance` 给出两层分得最清楚的一处——HS666 取消执行里客户端在流 0 上写出的事件照样装配成完整请求，服务端在那条流上却一个字段段都没有交付。由此登记为 SD 2.0 事实提取的约束：**写方装出完整消息不蕴涵读方已经交付**，发送、读取、解码交付、消息接受与事务处理必须分别建模；取消本身是不是失步仍要按 SD 2.0 独立判断。F337 只算部分解决，四项待办是 F347（按读取位置恢复消息结构）、F348（切分唯一性）、F349（带 trailer 的终态与中间响应的实例身份）、F350（实例存在条件）。归属仍不在 `HFXH3Free.XRun` 里（F311、F312）。

<!-- entry results-main 1824 -->
### HS667：驻留表、待决字段段与解码结果的对应（F334）

见 [`hs-vi-c-h3blk-v1.md`](hs-vi-c-h3blk-v1.md)。此前每条见证都是「把一个段对着一张表算一次」，F334 要的是对应本身。`theories/HSH3Blk.v`（新建，18 条）给出四条一般结论：`HSH3Blk.wait_iff` 说**等待就是表落后**（`Wait` 当且仅当 `inserted tb < ric s`；插入计数达到之后结果不再是 `Wait`，但仍可能是 `Failed`，成功交付另需解码成功与队列顺序，F345）；`HSH3Blk.in_bound`、`HSH3Blk.blocked_within_budget` 说沿着读方的任何一条 `HFXH3Plays.In_`，解码器始终满足 `HFQpackDecode.decoder_bound`，其 `allowance` 就是建它时的阻塞流预算，于是**等待中的流数始终不超过读方宣告的预算**；`HSH3Blk.step_table`、`HSH3Blk.table_steady`、`HSH3Blk.table_needs_instruction` 说**驻留表只因读到编码器指令而变**，所以只要那个段仍在队列里、且没有读到编码器指令，它的等待判定就保持不变（不是说它一定会等到指令——它也可以被放弃，F346）；`HSH3Blk.delivery_needs_table` 说一次交付发生前那一刻，段在队列里、要求的插入计数已被达到、并且在当时的表下解码出被交付的那些字段——这正补上了 HS664 登记的「动态表依赖要单独表达」。

**三条执行，在关键的那一刻**：`HSH3Blk.fit_blocked_state` 与 `HSH3Blk.fit_unblocked_state`（HS660，阻塞后解除）、`HSH3Blk.mix_blocked_state`（HS663，阻塞期间另一条流完成）、`HSH3Blk.cut_blocked_state` 与 `HSH3Blk.cut_abandon_clears`（HS666，阻塞期间被放弃，放弃后队列清空并欠下取消）——一个等待中的段的三种去向都有了实例。另外 `HSH3Blk.xstop_mono`、`HSH3Blk.cut_no_read_ever` 把 HS666 的「紧接着不能读」加强成「隔多少事件都不能读」（F342），`HSH3Blk.mix_three_orders` 把发送顺序、交付顺序与响应 FIN 顺序分开摆明：反的是响应完成相对请求发送，而它与服务器能交付的顺序一致（F344）。

<!-- entry results-main 1812 -->
### HS665：两条流各自是一次完整交换（F338）

见 [`hs-vi-c-h3fin-v1.md`](hs-vi-c-h3fin-v1.md)。HS663 的「反序完成」只到帧层与字段交付层——`HSH3Mix.mix_answers_in_reverse` 的陈述里没有 FIN。本轮在 HS663 自己的见证上补齐 F338：`HSH3Fin.fin_upto4` 说第一段结束时流 4 已被两端结束、流 0 的服务器 FIN 还没有（服务器在那条流上一个帧都没写）；`HSH3Fin.fin_zero_ends`、`HSH3Fin.fin_order` 说流 0 之后正常结束，服务器的两个 FIN 正是反序的（第 28 个与第 44 个事件）；`HSH3Fin.fin_records` 给出四条记录等式，两条流同时开着也不串。

**两条完整交换**：`HSH3Fin.fin_exchange_zero` 把流 0 的那一对接到 HF 的示例交换 `XH3.stream0`；`HSH3Fin.fin_exchange_four` 给出流 4 的那一对——请求是 `HSH3Two.q2`，响应是 `HSH3Mix.a4`，一个不带主体也不带 content-length 的纯 200，`HSH3Fin.a4_layout`、`HSH3Fin.a4_valid` 证明它是合法的最终消息（HTTP/3 用流的结束给主体定界）。`HSH3Fin.fin_four_complete_early` 说流 4 的这次完整交换在第一段里就已经成立，`HSH3Fin.mix_completes_in_reverse` 把以上收成一条。于是**反序完成现在也是消息层的结论**。归属仍不在 `HFXH3Free.XRun` 里（F311、F312），消息实例切分仍未做（F337）。

<!-- entry results-main 1800 -->
### HS666：一条流在等待中被取消，另一条正常走完

见 [`hs-vi-c-h3cut-v1.md`](hs-vi-c-h3cut-v1.md)。HS661 证了「放弃之后不再交付」，可域里每条见证都不放弃任何流，那条定理一直是空真的。本轮给出带**真实取消行为**的见证 `theories/HSH3Cut.v`：执行 `HSH3Cut.cut_t` 的前 31 个事件就是 HS663 的第一段（流 0 等动态表、流 4 走完），之后服务器不去解除流 0 的阻塞，而是放弃它——`Abandon` 并按 QPACK 的规则欠下一条 Stream Cancellation，`XStop` 停止读取客户端的流 0，再在自己的解码器流上写出 `Cancel 0`，客户端读到（`HSH3Cut.cut_cancel_sent`）。

**取消是合规行为**：`HSH3Cut.cut_client_conforms`、`HSH3Cut.cut_server_conforms` 给出两端的 `HFXBudget.H3Budgeted`，`HSH3Cut.cut_is_a_pair` 把这条执行放进 HS660 的域 `HSH3Fit.H3Fit`。这里 `HFXH3Joint.Final` 第一次需要真证明（此前靠「没有放弃事件」交差），本轮给了可复用的判定 `HSH3Cut.finalb` 与 `HSH3Cut.final_from_check`。

**被取消的那条流**：`HSH3Cut.cut_waiting_when_abandoned` 说放弃时段仍在等（ric 2，而服务器一条编码器指令都没读过）；`HSH3Cut.cut_after_abandon` 让 HS661 的 `HSH3Once.abandoned_not_delivered` 在这条执行上不再空真；`HSH3Cut.cut_zero_never_delivered` 说整条执行里没有一个被交付的段属于流 0；`HSH3Cut.cut_stops_stream0` 与 `HSH3Cut.cut_no_more_reads` 说取消之后再读那条通道根本不构成一条执行；`HSH3Cut.cut_zero_unanswered` 说服务器读到过那条请求的 HEADERS 帧、客户端也 FIN 了它，而服务器在那条流上一个帧都没写。**取消与另一条流的正常完成可以共存**：`HSH3Cut.cut_stream4_whole`——但流 4 是在取消**之前**完成的（事件 27 是它的 FIN，31 才是放弃），所以这不是「取消之后其他流仍能继续推进」，后者要等另一条见证（F341）。取消的**理由**不在模型里，归属仍在模型之外（F311、F312）。

<!-- entry results-main 1788 -->
### 字段交付的唯一字节来源：`HSH3Src.delivery_source`

HS661 到 HS663 的三环接成了一条定理。在 HS660 的执行域 `HSH3Fit.H3Fit` 里，只要某处交付了一个字段段，就存在一个文本与一个字段块，使得：读方在那条通道的那个位置上读到的正是它们；写方在**同一序号**上写出了同样的字节，并且声明的就是被交付的那组字段；这些字节是该通道字节序列上一段**确定且非空**的区间；该端在这条流上的任何别的位置都不覆盖这段里的任何一个字节；其后不再有同一流同一位置的第二次交付。

一句话：**每次字段段交付均对应唯一的 HEADERS 帧读取位置，该位置具有确定且非空的对端写出字节区间，同一位置不会重复交付。**两点限定：内容相同的字段段仍然可以出现在不同位置（区间不同只说明是不同的读取单元实例）；QPACK 动态表所提供的信息依赖**不**包含在这段 HEADERS 帧区间内。SD 线可以直接引用这一条，不必再走 `HSH3Once.delivered_once`、`HSH3Byte.place_bytes`、`HSH3Byte.place_once`、`HSH3Fit.fit_origin_client` 这几步。具体数字见 `HSH3Src.fit_request_source`（8 字节）与 `HSH3Src.mix_second_source`（13 字节）。归属与消息实例仍在模型之外（F311、F312、F337），域上的三项判定仍是 OPEN（F315、F336）。

<!-- entry results-main 1776 -->
### 登记：空闲 408 被用作请求答复时的归属失步与来源缺失

这一条不是 HS 自己的定理，是 SD-TR 线查出来、由 HS 登记的发现（用户裁决）。服务端在**空闲**连接上写出一个 408，当时没有任何请求；客户端或中间件随后把它当作**后发请求**的响应。下面逐条按 main 上的定理原文登记——973 之后同名定理的陈述有变化，引用一律以 main 的源码为准。

- `TRKindEx.idle_astray`：下游与上游**都是 HTTP/1.1** 的完整代理执行。该执行同时满足 `TRKindEx.core1_` 不成立、`Desync (TRKindEx.deeds1_ …)` 成立、`TRKindEx.astray1_` 成立——也就是说，新版核心判定识别出了这条执行，独立定义的失步判定也判它失步。973 之前同名定理陈述的是旧核心**成立**，两者不可混用。
- `TRVia2Idle.idle2_stray`：下游 HTTP/2、**上游 HTTP/1.1** 的代理执行。它陈述的是：每条上游连接 `Up_ok`，整体 `Core (All_ …)` 不成立，`InStep_ …` 不成立，而那个 408 被交付给客户端。它**没有**陈述 `Desync`。来源缺失另见 `TRVia2Idle.idle2_uncaused`。
- `TRVia3Idle.idle3_stray`：下游 HTTP/3、**上游 HTTP/1.1**。它陈述的是：下游单独看核心成立（`Core (Dn3 …)`），上游 `Up_ok`，整体 `Core (All3 …)` 不成立、`InStep3 …` 不成立。同样**没有**陈述 `Desync`。来源缺失另见 `TRVia3Idle.idle3_uncaused`。

因此要分清三类判定：**旧核心判定**（973 之前的陈述）、**独立的失步判定**（`Desync`，目前只有上面第一条明确给出）、**新版核心判定**（main 上的 `TRKindEx.core1_`）。后两条见证的上游都是 HTTP/1.1，所以它们**不是**纯 HTTP/2、纯 HTTP/3 的空闲响应见证，也不能被引用为「已证失步」。SD-TR 另有一条纯 HTTP/3 单连接的归属见证尚未合入 main，其中的响应也不是 408，等合入后再在这里登记。

登记还要说清三件事。**只生成或到达不算失步**：408 自己写出来、送到对端，都还不是失步；**被用作答复**时才算。**双方各自是否合规，以各自的规范依据为准**：上面这些定理都不证明完整的 RFC 符合性，所以这里不作「谁违规」的结论。**这是模型中的失步**，不是真实软件里的漏洞结论，也不是 PoC。

对 HS 的意义：一条执行可以在模型里逐项满足我们已经形式化的那些义务，仍然出现归属失步——所以 HS 的最终命题必须把「归属」作为独立的一项，而不是从字段解释一致推出来。这也正是 HS-F311、F312 登记的缺口：归属还不在 `HFXH3Free.XRun` 里。

<!-- entry results-main 1764 -->
### HS663：两条异质并发请求，反序完成，两端都合规

见 [`hs-vi-c-h3mix-v1.md`](hs-vi-c-h3mix-v1.md)。`theories/HSH3Mix.v`（新建，33 条）把 HS658 的异质并发、反序完成见证与 HS660 的双向 QPACK 合规合在一起：执行 `HSH3Mix.mix_t`（60 个事件）有两条请求流，流 0 是 HS660 的**被阻塞**请求（字段段引用两条尚未读到的动态条目，响应带两个 DATA），流 4 的请求**不含任何动态引用**（静态索引加带静态名字的字面量，块 `HSH3Mix.blk4` 解析出 `HSH3Mix.sec4` 并解码出 HS658 的 `HSH3Two.q2`，响应不带主体）。**异质**：`HSH3Mix.mix_blocked_vs_static` 说流 0 的段在只有静态表时给 `Wait`（ric 2）、流 4 的直接 `Decoded`（ric 0）；内容也不同（`HSH3Mix.mix_requests_differ`、`HSH3Mix.mix_responses_differ`）。**反序完成，且阻塞流不挡别的流**：在第一段结束时（`HSH3Mix.mix_upto4`，`HSH3Mix.mix_upto4_prefix` 说它是前缀），服务器在流 4 上写完整条响应、客户端读完并交付了字段段，而服务器在流 0 上一个字节都还没写（`HSH3Mix.mix_answers_in_reverse`），且谁都还没交付流 0 的字段段（`HSH3Mix.mix_blocked_does_not_block`）；`HSH3Mix.mix_delivery_order` 给出顺序：流 0 的请求先被读到、流 4 的字段段先被交付、流 0 的最后交付。**两端都合规**：`HSH3Mix.mix_client_conforms`、`HSH3Mix.mix_server_conforms` 给出两端的 `HFXBudget.H3Budgeted`，于是 `HSH3Mix.mix_is_a_pair` 把这条执行放进 HS660 的域 `HSH3Fit.H3Fit`——域现在有了第二个成员，而且是异质并发的那一种，域的结论随之适用（`HSH3Mix.mix_consistent`、`HSH3Mix.mix_second_request_origin`、`HSH3Mix.mix_first_request_origin`）。**本轮的「反序完成」只到帧层与字段交付层**：`HSH3Mix.mix_answers_in_reverse` 的陈述里不含 FIN，流的完整生命周期与两条流各自的完整交换留到下一轮（F338）。

<!-- entry results-main 1752 -->
### HS662：一个位置就是流上的一段字节区间

见 [`hs-vi-c-h3byte-v1.md`](hs-vi-c-h3byte-v1.md)。`theories/HSH3Byte.v`（新建，25 条）接着 HS661 把 F335 做完。一端在某条流上的「位置」就是 `HFXH3Free.heard` 的第几项；本轮给每个位置配一段字节区间 `HSH3Byte.span_start`、`HSH3Byte.span_stop`，并证明三件事。**区间里的字节就是那一项的字节**（`HSH3Byte.place_bytes`，在写方自己的 `HFXH3Free.said` 记录里；`HSH3Byte.place_bytes_state` 落在连接状态的 `x_txt` 上）——证明短是因为 `HFXH3Free.carried` 已经说完传输层：读方偏移恰等于它读到的字节总长，而读到的字节是写方写出字节的前缀，一字不差。**区间非空**（`HSH3Byte.heard_nonempty`、`HSH3Byte.span_nonempty`）：传输规则本身允许读零字节，非空来自读方的合规——`HFXH3Plays.In_` 的每条读取规则都要求 `HFQpackWire.read_unit … txt = Some (u, [])`，而 `HFXH3Units.unit_nonempty` 说空字节串解析不出单元。**两个位置不共享任何字节**（`HSH3Byte.spans_disjoint`、`HSH3Byte.places_apart`、`HSH3Byte.place_once`：流上的一个字节至多属于一个位置）。所以「同一条物理字节区间被读两次并登记成两个位置」在连接的一条执行里不会发生，HS661 报告里留的那个问号到此有了答案。在 HS660 的交换上：客户端在请求流的三个位置是 0–6、6–9、9–12，服务器的唯一位置是 0–8（`HSH3Byte.fit_client_spans`、`HSH3Byte.fit_server_span`），区间里的字节就是对端写出的 `HSH3Fit.qhead`、`HSH3Fit.rhead`（`HSH3Byte.fit_request_bytes`、`HSH3Byte.fit_response_bytes`）。

<!-- entry results-main 1740 -->
### HS661：一个字段段只被交付一次

见 [`hs-vi-c-h3once-v1.md`](hs-vi-c-h3once-v1.md)。`theories/HSH3Once.v`（新建，22 条）把 F331 做成定理。HS659 的 `HSH3Same.delivery_unique` 只说「同一流同一位置的两次交付携带相同字段」，字段相同的两份副本仍然是两条消息。本轮只用 `HFXH3Plays.In_`——一端的读取侧，对另一端不作任何假设——对读方的待决队列 `i_src` 立四项不变式（`HSH3Once.src_inv`，对 13 条规则归纳）：`HSH3Once.Bound`（队列里每个位置严格小于该流已读单元数）、`HSH3Once.Keyed`（没有两项带相同的流与位置）、`HSH3Once.Below`（每次已发生的交付，其位置在那一刻严格小于已读单元数）、`HSH3Once.Fresh`（队列里没有哪一项的位置是该流已交付过的）。于是 `HSH3Once.delivered_once`：**一条读取执行里，同一流同一位置不会被交付两次**——第二次交付得在队列里重新找到那个位置，而 `Fresh` 说它不在。评审要求的四点各自成命题：同流位置严格递增（`HSH3Once.queue_below_next`、`HSH3Once.begun_above_queue`）、交付即出队（`HSH3Once.deliver_dequeues`，用 `HSH3Once.take_src_split` 加 `Keyed`）、已交付位置不回队（`HSH3Once.delivered_not_requeued`）、放弃流后不再交付（`HSH3Once.stays_gone`：`HFXH3Life.abandon_forgets` 只管放弃那一刻，本轮补上「以后也没有」——队列唯一变大的规则是读到 HEADERS 帧，而那张帧若在被放弃的流上就落在放弃之后，与 `HFXH3Joint.Final` 矛盾；于是 `HSH3Once.abandoned_not_delivered`）。在 HS660 的双向合规交换上有 `HSH3Once.fit_delivered_once`：服务器在流 0 位置 0 交付请求字段段之后，没有同一位置的第二次交付。

<!-- entry results-main 1728 -->
### HS660：第一条双向 QPACK 合规的完整 HTTP/3 交换

见 [`hs-vi-c-h3fit-v1.md`](hs-vi-c-h3fit-v1.md)。`theories/HSH3Fit.v`（新建，47 条）给出上一轮评审定下的里程碑：一条**同时**满足完整 HTTP 交换与双向 QPACK 合规的执行 `HSH3Fit.fit_t`（50 个事件，两端各一条控制流、编码器流、解码器流，加请求流 0）。容量是算出来的——QPACK 条目大小为「名字＋值＋32」，`:authority: a` 占 43、`:path: //` 占 39，容量 64 装不下两条，故两端宣告 128。请求块 `03 00 d1 d7 81 80` 过 `HFQpackWire.parse_section`，对空表解码给 `Wait`，读完两条插入后解码出**恰好** `HFH3Examples.query`（`HSH3Fit.request_block_decodes`），响应块同样给出 `HFH3Examples.answer`。**两端都把两个角色演全**：`HSH3Fit.fit_writes_client`、`fit_reads_server`、`fit_writes_server`、`fit_reads_client` 四条 `HFXH3Plays.Out`／`In_` 派生，加上宣告与采纳容量（`fit_announces_client`、`fit_adopts_server`、`fit_announces_server`、`fit_adopts_client`，经 SETTINGS）、**宣告与采纳阻塞额度**（`HSH3Fit.fit_says_both_client`、`HSH3Fit.fit_takes_both_server` 等四条，走 `HFXBudget.AnnouncesBoth` 与 `HFXBudget.AdoptsBoth`。F332：`QPACK_BLOCKED_STREAMS` 默认为零，而这条执行刻意阻塞一条流，所以两端的 SETTINGS 必须宣告 1；`HFXConform.H3Conforms` 把这项额度留成存在量词，缺口在合规条件的组装层，按 F333 登记给 HF 后已补成 `HFXBudget.H3Budgeted`，本轮直接用它）、**读到对端 SETTINGS 之前只按默认值写**（`HSH3Fit.fit_early_server`、`HSH3Fit.fit_early_client`，走 `HFXBudget.early_until`）、单一控制流（`fit_one_control_client`、`fit_one_control_server`，对任意流号成立）与放弃后的读取义务（`fit_final`），合成两端各自的 `HFXConform.H3Conforms`。**执行域去掉了 `CountWindow` 前提（F327）**：`HSH3Fit.H3Fit` 只要求 `HSH3Dom.H3Dom` 加两端各自的 `HFXBudget.H3Budgeted`，容量与阻塞额度都按协议交叉（一端当编码器用的正是另一端宣告的），`HSH3Fit.fit_consistent_both` 由 `HFXConform.h3_both` 给出两个方向的 `HFXH3Life.Consistent3`，而 `HSH3Fit.fit_window` 把窗口本身变成**结论**（走 `HFXH3Joint.count_window` 与 `back_of`）。**交付的来源落在交付之前（F329）**：`HSH3Fit.fit_origin_server`、`fit_origin_client` 说交付发生时，写方已在执行前缀里写出了那个字段段并认定了那些字段，`fit_request_origin`、`fit_response_origin` 在这条执行的两次交付上验到。**阻塞是走出来的（F330）**：`HSH3Fit.fit_blocks_then_delivers` 钉住事件次序（第 18 个读帧、第 22–23 个读插入、第 24 个交付），`fit_acknowledges` 给出两端写出的 Section Acknowledgement。汇总定理 `HSH3Fit.fit_compliant_exchange` 把 22 个合取合成一条。这里的「合规」始终指形式化模型里的那几项义务，两份 RFC 要求的更多，所以不等于在每一方面都符合 RFC。

<!-- entry results-main 1716 -->
### HS659：同一条执行里两端对消息的解释一致

见 [`hs-vi-c-h3same-v1.md`](hs-vi-c-h3same-v1.md)。前四轮都停在字段以下，一个 HEADERS 帧**是什么意思**没有碰，因为那由 QPACK 决定、而 QPACK 走自己的 lane。`theories/HSH3Same.v`（新建，11 条）把这一步接上，前提摆在明处：执行域 `HSH3Same.H3Both` 是 `HSH3Dom.H3Dom` 再加三项——写方按 `HFXH3Plays.Out` 出、读方按 `HFXH3Plays.In_` 入、两端同一个最大表容量，以及 `HFXH3Plays.CountWindow`。域是**按方向**给的（两个方向各有自己的表），`HSH3Same.both_directions` 才把请求方向与响应方向合起来，而且两个方向各带自己的最大容量（F326：容量是分别协商的，不共用一个参数）。结论：`HSH3Same.units_prefix` 把 HS655 的八位组前缀提升到**单元序列**一层；`HSH3Same.fields_as_declared` 说读方交付的每个字段段都是写方在该段所指的流上、在交付所指的位置上作为 HEADERS 帧写出的，写方认定它携带的字段恰好就是交付的那些，所以同一条执行里一个字段段只有一种读法；`HSH3Same.delivered_frame_was_said`、`HSH3Same.delivered_frame_in_record` 把它接回 HS656 的帧记录（`HSH3Inst.said_frames`）；`HSH3Same.delivery_unique` 说同流同位置的两次交付字段相同。非空性按 F318 跟随本轮的域：`HSH3Same.ex_is_both` 证 `HFXH3Ex.ex_t` 落在域内（`HFXH3Ex.example_run`、`HFXH3Ex.client_writes`、`HFXH3Ex.server_reads`、`HFXH3Ex.ex_window`），`HSH3Same.ex_fields_agree` 在它上面得到 `HFXH3Ex.example_agrees` 那条结论。

<!-- entry results-main 1704 -->
### HS-VI-C 交叉验证：盲拒执行与 HS 的分帧条件

见 [`hs-vi-c-blind-v1.md`](hs-vi-c-blind-v1.md)。`theories/HSBlind.v`（新建，15 条）回答用户在 PR 941 评审第三节的要求：`TRBlindEx.blind_ends` 与 HS291、`HSRefuse.HeadKnown`、`HSIdle.BodyAgrees` 是什么关系。两个方向都机证了。**HS → SD-2.0**：`HSBlind.head_known_ends` 说 `HeadKnown` 加上客户端没有丢弃内容（`TRNumber.Straight_`）就给出 SD-2.0 的 `TRHop.Ends_`（走 `TRStandard.ends_standard`），`HSBlind.body_agrees_ends` 是用 `HSIdle.BodyAgrees` 写的同一条，`HSBlind.head_known_core` 再加上 SD-2.0 自己的三项事实（`TRBook.BoundaryB`、`TRBook.HopB`、`TREnds.Level`）由 `TRNumber.hop_safe` 给出整个统一核心 `TRCommon.Core`；这几条都不要求任何合规等级。**SD-2.0 → HS**：`HSBlind.blind_without_head_known` 只用 `blind_ends` 就在那条执行上推出 `~ HFMulti.Framings`、`~ BodyAgrees`、`~ HeadKnown`；`HSBlind.blind_at_hs291` 证明 `HFXRun.replay TRBlindEx.blind = (HSIdle.dk5, HSIdle.ds4)`，即它到达的正是 HS291 那条执行第九步的状态，`HSBlind.hs291_conditions` 与 `HSBlind.hs291_from_blind` 说明 HS291 在 `HSIdle.dk6` 上报告的三条与这里否定的三条是同一批命题——同一条见证，不是第二条。**合起来**：`HSBlind.four_facts_not_enough`、`HSBlind.core_not_from_four`、`HSBlind.head_known_is_enough` 说 SD-2.0 的三项事实加 `Straight_` 不足以给出 `Ends_` 或核心，而 `HeadKnown` 加 `Straight_` 足以。按 F322，`HeadKnown` 的定性是**已证明有效的充分条件之一**：本轮没有证 `Ends_ ∧ Straight_ ⇒ HeadKnown`，也没有证 `HeadKnown` 与 `BodyAgrees` 等价（`HSIdle.framings_body_rule` 证的是 `Framings` 与 `BodyAgrees` 的等价）。非空性按 F318 跟随加强后的域：`HSBlind.short_ends` 用 `HFXOctetsEx.short` 那条普通交换给出 `HeadKnown` 与 `Ends_` 同时成立的执行。

<!-- entry results-main 1692 -->
### HS658：两条并发请求，响应反序完成

见 [`hs-vi-c-h3two-v1.md`](hs-vi-c-h3two-v1.md)。一条请求分不出正确归属与碰巧对上的归属，所以本轮按评审要求给出**异质请求、异质响应、反序完成**的见证 `theories/HSH3Two.v`：流 0 问 HF 的示例请求，流 4 问另一条（`HSH3Two.q2`，另一个 authority 与 path，合法性由 `HSH3Two.q2_valid` 证），两条请求都结束之后服务器**先**把流 4 的响应整条写完、客户端整条读完，**之后**才在流 0 上写第一个字节（`HSH3Two.answered_in_reverse`：此时 `said_frames AtServer 0 two_pre = []`）。三项异质性各有定理（`HSH3Two.request_fields_differ`、`HSH3Two.requests_differ`、`HSH3Two.responses_differ`），所以没有结论能靠内容相等或顺序巧合满足。`HSH3Two.read_per_stream` 给出四条等式：每条流上一端读到的正是对端在该条流上的记录，两条流同时开着且反序完成也不串；`HSH3Two.two_units` 证明八条记录都是请求流的单元记录，**两端在两条流上都合规**。按复审意见，字段块这次是**能解析**的：四个块都是 RIC 0、Delta Base 0 加静态表索引行（`HSH3Two.blocks_parse`），`XDec` 交付的正是各自块解析出的字段段，且都不欠确认（`HSH3Two.no_blocking_and_no_acknowledgement`）——但字段行**解码出来的字段**与写方认定的字段还没对上，那是 HS660 的。消息层：`HSH3Two.two_exchanges` 给出每条流上的一次交换（流 0 取自 `XH3.stream0`，流 4 由 `HSH3Two.exch2`）。**归属仍未建立**：服务器为什么把某条响应写进某条流不在 `XRun` 里（F311、F312）。

<!-- entry results-main 1680 -->
### HS657：单请求的完整执行及非空见证

见 [`hs-vi-c-h3one-v1.md`](hs-vi-c-h3one-v1.md)。前两轮冻结了域、命名了方向，都没有给出一条真正载有请求与响应的执行；`theories/HSH3One.v` 的 `one_t` 给出了：请求流 0 上，客户端写一个 HEADERS 帧并结束 lane，服务器读到后写 HEADERS 与两个 DATA 帧并结束自己的 lane，客户端全部读走。按评审的验收要求，**请求与响应确实来自对应方向的记录**：`HSH3One.request_from_the_clients_record`、`HSH3One.response_from_the_servers_record` 给出读到的帧正是对端 lane 上的记录，`HSH3One.nothing_left_unread` 说明两个方向都没有未读尾巴。帧字节是真的帧字节：`HSH3One.one_units` 证明四条记录都是请求流的单元记录（`HFXH3Units.Units` 在 `HFXH3Units.kind0 0` 上），**两端在单元层都合规**。见证还接到 HF 的消息层：`HSH3One.one_request_events`、`HSH3One.one_response_events` 把两条 lane 读成 `HFH3Examples.qstream` 与 `XH3.rs0`，`HSH3One.one_exchange` 说这两条消息是流 0 上的一次交换（取自 `XH3.stream0`），`HSH3One.one_request_carried_whole` 收成一条。两个 `XDec` 交付的字段与写方认定的一致是**构造如此**，`XRun` 不强制它——强制要靠两端的 QPACK 合规，留给 HS659、HS660。按 F316 还机证登记了这条执行**不是** QPACK 合规见证：两个字段块各一字节，`HFQpackWire.parse_section` 读完 Required Insert Count 后还要 Delta Base 的字节，所以都解析不出字段段（`HSH3One.blocks_do_not_parse`），两个字段段的 RIC 为 0 因而不欠确认（`HSH3One.no_acknowledgement_owed`）。汇总定理按 F317 补齐四项 `Units`、无未读尾巴、两端 FIN，以及以执行自己的记录为参数的交换（`HSH3One.one_exchange_on_the_records`）。

<!-- entry results-main 1668 -->
### HS656：请求流两个方向的身份

见 [`hs-vi-c-h3inst-v1.md`](hs-vi-c-h3inst-v1.md)。一条请求流是两条 lane：客户端在流 `i` 上说的是请求方向，服务器在同一条 `i` 上说的是响应方向（RFC 9114 §4.1）。`HSH3Inst.DirId`、`HSH3Inst.request_dir`、`HSH3Inst.response_dir` 只命名**方向**，`HSH3Inst.dir_named_by_stream` 给出单射；HTTP/3 允许一条请求流上有多个中间响应与一条最终响应，所以它**不是**消息实例身份（没有序号），切分留给 HS661（F313）。`HSH3Inst.exchange_on_one_stream` 与 `HSH3Inst.exchange_is_on_a_request_stream` 是 `HFH3Lifecycle.exchange` 这个**定义的结构性质**（定义里本就含 `rid = qid`），它的 `q`、`r` 与执行的实际消息之间没有建立联系，所以「任意合规执行中实际收到的响应都属于该流上的请求」仍是 **OPEN**（F311）；原先「HTTP/3 不需要归属函数、与 HTTP/2 存在本质分水岭」的判断已**撤回**（F312：两者都规定响应走请求所在的流，HTTP/3 的优势是传输层自带逐流交付、减少了一部分证明义务，但 QUIC 不知道服务器为什么把某条响应写进某条流）。帧这一层的承载是 `HSH3Inst.frames_carried`；`HSH3Inst.closed_after_fin`、`HSH3Inst.closed_after_reset` 及其帧版本只说明**写入序列**封闭，不说明消息完整，也不说明对端解码完成。`HSH3Inst.said_frames` 读的是字段**块**，`exchange` 的两侧是带**字段**的事件，桥是 QPACK，走另一条 lane，留给 HS660。

<!-- entry results-main 1656 -->
### HS655：纯 HTTP/3 执行域的冻结

见 [`hs-vi-c-h3dom-v1.md`](hs-vi-c-h3dom-v1.md)。HTTP/3 这一段从冻结执行域开始：执行就是 `HFXH3Free.XRun`（一条连接、两端、落在各条 QUIC 流的字节上，每端自己说它写下或读到的字节是什么意思），域 `HSH3Dom.H3Dom` 只加一条——触及的每个流都有合法标识符（`HFH3Transport.in_range`）。不要求任何一端合规，不要求某条流上载有消息，不要求两端意见一致；各端的合规性一律作为定理前提出现。流标识符决定什么，本轮一次证清：`HSH3Dom.ident_forced`（有权使用 `i` 的只能是 `initiator i` 与 `direction_of i`）、`HSH3Dom.index_forced`（标识符就是种类加序号）、`HSH3Dom.request_client_bidi` 与 `HSH3Dom.request_index_inj`（请求流正是客户端发起的双向流，`i ↦ i / 4` 在其上单射——这只是标识符的算术，没有证明它与执行中实际开启次序一致，F314）、`HSH3Dom.stream_kinds`（合法标识符只有请求流、单向流 `HSH3Dom.UniStream`、服务器发起的双向流三组；控制流、QPACK 流、推送流都落在单向流里，具体哪一种由流类型识别）。传输**无条件**承载的是流身份（`HSH3Dom.read_is_prefix`：一端在某条流上读到的正是对端在该条流上写下的开头，别的 lane 进不来），**有前提**才承载单元切分（`HSH3Dom.units_carried`，两端都按 `HFXH3Units.Units` 读），**不**承载读法本身（`HSH3Dom.reading_not_carried` 证明的是「传输允许同一段字节有两种解释」这一表达能力事实；本域上 Safe、¬Viol、Gap 三项都是 **OPEN**，因为还没有定义任何安全判据与投影，F315）。

<!-- entry results-main 1644 -->
### HS654：HTTP/2 协议事实的接口（F308）

见 [`hs-vi-c-h2face-v1.md`](hs-vi-c-h2face-v1.md)。SD 2.0 继续保持候选状态、第二层会有 SD-H1／SD-H2／SD-H3 三个协议实例，所以本轮把这条线能提供的 HTTP/2 事实整理成**与候选版本无关**的一个接口 `theories/HSH2Face.v`：语句里不提核心候选、相位机或 SD 的任何定义，只用流、单元、消息、实例、重置说话。`HSH2Face.h2_protocol_facts` 一次给出四组——交付（`HFXH2Msg.delivered_said`）、三层与残留的重置义务（`HSH2Layer.layers_and_their_gaps`）、切分与执行的对应（`HSH2Cut.cut_on_a_run`）、增长只追加（`HSH2Cut.said_units_more`）；`HSH2Face.h2_observation_facts` 给出观察这一侧：请求半边是客户端成帧的事件、响应半边是客户端保留下来的，与服务器两侧之间是前缀关系，所以要双端一致性不必回到帧层。**接口不提供的**也一并登记（F308）：响应来源不可由连接观察恢复，而它与任一候选的来源概念之间**还没有对应定理**；端点心目中的响应实例；两条最终响应不被并成一条只在 END_STREAM 之后；归属只在审计忠实性与 `wfb` 之下；以及 F305 那条「答完再重置」的映射待定。

<!-- entry results-main 1632 -->
### HS653：切分与执行的对应（F307）

见 [`hs-vi-c-h2cut-v1.md`](hs-vi-c-h2cut-v1.md)。`HSH2Core.said_living` 讲的是切分算法产生的序列的形状，不需要执行；F307 要的是另一半——切分交回的消息确实是执行里实际的响应实例。**说的一侧**（`theories/HSH2Cut.v`，新建）：没有东西被漏掉（`HFXH2Msg.parts_all`，每个说过的单元落在恰好一条消息里）；`HSH2Cut.one_final_part` 说切分交回的消息里种类为最终的至多一条而且是最后一条，`HSH2Cut.at_most_one_final` 由此得出两条最终消息必是同一条；`HSH2Cut.nothing_after_whole` 把 HF-X 的 `HFXH2Msg.after_fin` 从项抬到实例，说执行上结束该流的单元之后这条流不再说任何东西，所以第二条响应不可能跟在一条已经结束流的响应后面，消息结束之后也没有东西可隐藏。**限定**：第一条最终响应尚未结束流时，同一条流上又出现一个字段段，这一层**没有**排除——`HSH2Cut.nothing_follows_an_end` 是锐形式（有后继的单元必定没带 END_STREAM），排除它要靠消息语法，而 `HFXH2Unit` 按设计略去了消息语法（HF 自己有 `HFH2Message.response`）。`HSH2Cut.cut_on_a_run` 把这四件事写成一个语句。**F306 等的那一步**：`HSH2Cut.subs_front_run` 用执行本身消掉 `HSH2Core.subs_front` 的前提，于是提取保持执行前缀**不再留旁条件**。**读的一侧**（`theories/HSH2Layer.v`，原 HS652 草稿本轮归入）：`HSH2Layer.no_silent_drop` 说任一执行任一条流上，要么这一端把读到的全部保留，要么它自己发过 RST_STREAM——没有静默丢弃；`HSH2Layer.layers_and_their_gaps` 把三层与两个缺口写成一个语句并给第一个缺口加上重置义务，`HSH2Layer.gives_up_drop_forces_reset` 用一般定理取回 HS646 的已知事实，`HSH2Layer.gaps_are_different` 用 `gives_up` 与 `lost` 把两个缺口分开。仍未证的是**端点自己心目中的响应实例是否就是这个切分**。

<!-- entry results-main 1620 -->
### HS651：消息生命周期与合法中止，F303–F306

见 [`hs-vi-c-h2core-v1.md`](hs-vi-c-h2core-v1.md)。按复审裁决，HS651–HS654 先交付**独立于候选版本**的协议事实，暂缓证明 HTTP/2 满足完整的 Core2；相位机用的是 `TRDown` 自己的定义，本轮没有改 SD-2.0 的任何文件。**流的生命周期**：HTTP/2 自己的状态机不区分一条消息（流停在 `Open` 上可以连发几个字段段），所以生命周期要从消息上读，而 HTTP/2 切消息靠状态码类别（`HFXH2Msg.parts`、`HFXH2Msg.interim_unit`）。`HSH2Core.said_subs` 把一端在一条流上的承诺读出来，`HSH2Core.said_living` 证明这个序列按 SD-2.0 自己的定义是活的（`TRDown.Living`），`HSH2Core.sub_phase_tale` 说这里算的相位就是 `TRDown.phase_of`，`HSH2Core.phase_ends` 说最后一条消息带 END_STREAM 时相位正是 `Finished`。**F306：终局性用种类，不用 END_STREAM**。`Open` 的布尔参数指的是「这是不是最终响应」，而 HS644 已证它与 END_STREAM 在未完成的消息上不同（`HSH2Src.final_before_end`），所以现在取自 `HSH2Src.FinalResp`，消息是否完成由 `Close` 单独表达；回归见证 `HSH2Core.final_before_end_subs`（`gives_up` 上正在发送的 200 记成 `[Open 1 true None]`，相位 `Sending true`）。`HSH2Core.subs_front` 进一步证明**提取保持执行前缀**——读到更多只会追加承诺——前提正是执行会给的事实（结束该流的单元之后这条流不再说话）；若终局性仍取自 END_STREAM，已读出的 `Open false` 会在最后一段正文到达后变成 `Open true`，等于回头改写已发生的历史。**切分只给开始与结束**：`HSH2Core.subs_shape`、`HSH2Core.no_tunnel`（重置在执行里但在消息之外，隧道这一层没有建模）。**F305：合法重置怎么读**。HF-X 的 `HFXH2Ex.early` 是合法执行——答完整条最终响应后在同一条流上发 RST_STREAM(NO_ERROR)，正是 RFC 9113 §8.1 自己写的情形，`HSH2Core.reset_after_done_allowed` 说明协议状态机允许那一步，`HSH2Core.early_is_a_run` 给出可达性。`HSH2Core.early_final_then_reset` 证的是三件事：响应已结束、重置确实发了、承诺序列停在 `Finished`；`HSH2Core.nothing_after_final` 说从 `Finished` 出发对任何承诺都没有下一步，所以只能得到条件结论——*如果*把这个重置记成该事务的放弃，序列就没有相位。那个「如果」本轮不裁定：服务器已经答完，它要停的是请求方向，优先要试的读法是请求传输中止而响应事务完成。所以**「`Living` 误拒合法 HTTP/2 执行」尚未成立**，本轮不改 `TRDown`，也不建议加 `Finished → Stopped`。另外 `said_living` 讲的是切分算法产生的序列的形状，它与实际响应实例的对应**尚未证明**（F307，HS653）。**F303**：`XOneDec.completeb_ok` 只给「布尔为真 ⇒ `Complete`」，所以本轮补上命题本身——`HSH2Bound.not_finished_going` 与 `HSH2Bound.gives_up_not_complete`，`gives_up` 上两种观察都 `¬Complete`，不依赖布尔判据。**F304**：`HSH2Cond` 的 `f_both_reset` 准确说法是**双方发送重置的事实一致**（两端都没发也算一致）。**F308**：`HSH2Bound.origin_not_from_conns` 决定不了的是 HF-X 的 `Right2`，它与 `TRDown.Made`（上游连接、读取实例、所属事务、终局性）之间还没有正式对应定理，只能登记为「已有不可恢复性证据，对应关系 OPEN」。

<!-- entry results-main 1608 -->
### HS649、HS650：观察的上限写成定理，阶段结论冻结

见 [`hs-vi-c-h2bound-v1.md`](hs-vi-c-h2bound-v1.md)。`theories/HSH2Bound.v`（新建，14 条）做完第二组评审的四项整改。**F299**：HS648 的正反见证闭合成定理，`HSH2Bound.origin_not_from_conns` 说**没有任何**连接事件上的逻辑谓词（不限于可计算函数）恰好刻画「交下去的响应是为它所答的那条请求做的」——执行域是那个代理的可达执行（`HSH2Bound.ProxyRun`、`HSH2Bound.story_runs`，由 `HFXH2PairEx.either_run`），依据是 `HFXH2PairEx.same_frames`、`HFXH2PairEx.stream_right`、`HFXH2PairEx.stream_wrong`；`HSH2Bound.origin_hidden_from_a_served_client` 再并上 `HFXH2PairEx.either_there`，说明两条执行里客户端都整条收到同一条响应。按裁决，这叫**不可由连接观察确定**，不是计算意义上的不可判定，而且只说代理选的上游来源，纯源站内部的生成来源仍是语义缺口。**F300**：HS646 说「两个消息半边相同所以判定相同」被撤回——`XOneH2.ccq`、`XOneH2.ccr` 读 `XOneH2.reset`，只有带控制事件的投影看得见；`HSH2Bound.chrono_no_reset` 说消息投影从不报重置，`HSH2Bound.gives_up_states` 算出被重置那条流上 `Aborted` 对 `Going` 的差别，`HSH2Bound.gives_up_obs_differ` 说两个观察不相等，`HSH2Bound.no_reset_same_obs` 给出确实成立的等价（无相关重置时两者相等），`HSH2Bound.gives_up_open` 说明那条执行上两种观察都不完整，所以 `HSH2Stop.abort_is_recorded` 只是状态记录正确。**F301**：`HSH2Cond` 的重置条件改名为 `f_both_reset`，`HSH2Bound.sent_rst`、`HSH2Bound.heard_rst`、`HSH2Bound.reset_is_client_sent`、`HSH2Bound.sent_vs_heard` 把「本端发送」「本端收到」「流已终止」「实例因重置中止」四件事分开，`HSH2Bound.gives_up_not_faithful` 说明这条条件确实排除了 HF-X 的合法单边重置。**F302**：HS647 改称条件记录对应与归属约束定理，P₃b 保留 `wfb` 前提，`Faithful ⇒ SafeHF` 与 `Faithful ⇒ ¬Viol` 明写未证。阶段结论按用户裁决冻结在 [`hs-vi-b-h2done-v1.md`](hs-vi-b-h2done-v1.md)。

<!-- entry results-main 1596 -->
### HS648：阶段验收，协议规则的分界线

见 [`hs-vi-b-h2done-v1.md`](hs-vi-b-h2done-v1.md)。`theories/HSH2Line.v`（新建，4 条）回答本阶段的问题——HTTP/2 的协议规则能独立保证到哪一层，从哪一层起要端点内部的来源事实——答案是三层。第一层由连接事件自己决定：`HSH2Line.what_the_protocol_gives` 把交付指认生成者（`HFXH2Msg.delivered_said`）、两端解释一致（`HSH2Both.both_front`）与残留的分类（`HSH2Stop.residue_cases`）并排，对任何线路执行、任何流成立。第二层要审计忠实性条件：`HSH2Cond.attribution_forced` 与 `HSH2Cond.srv_is_ideal` 在 `HSH2Cond.Faithful` 之下成立。第三层协议给不出，而且**可以证明**它给不出：`HSH2Line.obs_from_events` 与 `HSH2Line.verdict_from_events` 说审计观察以及它上面的任何判定都只是连接单元事件的函数，`HSH2Line.frames_do_not_fix_origin` 则取 HF-X 自己的两条代理故事——连接上的帧完全相同（`HFXH2PairEx.same_frames`），其中一条里交下去的响应却是为另一条请求做的（`HFXH2PairEx.stream_right`、`HFXH2PairEx.stream_wrong`）。两条并排就是：任何读连接事件的判定都决定不了响应的来源，所以 P₃c 不是还没证，是这一层的执行语义不记录它要讲的那件事。按 QA 线的核对，缺口的范围是单条连接的执行（`HFXH2Wire.WRun`），HF-X 的代理层已经带着这项事实，P₃c 应陈述在 `HFXProxy.PRun` 上并作为代理的义务。

<!-- entry results-main 1584 -->
### HS647：条件性一般安全定理，P₃b 终于对每条执行成立

见 [`hs-vi-b-h2cond-v1.md`](hs-vi-b-h2cond-v1.md)。`theories/HSH2Cond.v`（新建，10 条）把 HS641–HS646 的协议事实合成一条条件性定理，条件逐条命名在 `HSH2Cond.Faithful` 里：客户端的流从**执行**独立枚举（HS643 的 `HSH2Proj.ccovers`）、两边的覆盖标志成立、服务器在每条流上读到的请求与封出的响应就是观察显示的（E1、E2 无残留）、两端对重置的记录一致。在这些条件下，`HSH2Cond.srv_is_ideal` 证明服务器自己的记录逐分量等于 HCC-X 为那个观察构造的理想记录，于是 `HSH2Cond.obs_is_ideal` 说真实执行的观察就是它自己的理想观察、只是两边都标成 `FromHF`——而 `XOneH2.ideal_not_safehf` 说理想记录本身永远给不出 `SafeHF`。最要紧的一条是 `HSH2Cond.attribution_forced`：在**任何**执行上，任何把实际出现的键移离自己的归属函数都被判为违反，HS644 的 `HSH2Src.aid_unique` 成了它在 HS642 那条执行上的特例（`HSH2Cond.two_forced`），P₃b 至此对每条执行成立（只到键这一级）。`HSH2Cond.faithful_counts` 说明两条记录条件不是对观察的假设：由 HS645 的一般前缀定理，某条流两边投影的消息事件条数相等就够了。`HSH2Cond.one_faithful`、`HSH2Cond.two_faithful` 说明条件不空。无条件的 `Safe` 仍然没有：`XOne.Complete` 要的记录完整性与「每条写出的实例都被取走或被中止」在任意执行上是那条执行的事实，本轮没有把它们藏进一个叫安全的假设里。一般定理统一用带控制事件的 `HSH2Stop.obs_wire`（是否把 `HSH2Proj.obs_chrono` 降为它的消息部分待用户裁决）。

<!-- entry results-main 1572 -->
### HS646：重置、GOAWAY，以及残留的两种来源

见 [`hs-vi-b-h2stop-v1.md`](hs-vi-b-h2stop-v1.md)。`theories/HSH2Stop.v`（新建，18 条）补上 HS645 留下的两件事。第一，残留的来源分得开：`HSH2Stop.heard_units` 是一端在一条流上读到的单元，`HSH2Stop.kept_heard` 说它保留的是读到的开头（一端一旦在某条流上不再保留就不会再保留），`HSH2Stop.heard_said` 说它读到的是另一端说过的开头，于是 `HSH2Stop.residue_cases` 把 HS645 的尾巴拆成「已读未保留」与「尚未读到」两段——非空的尾巴本身不是通信缺失（F297）。第二，控制事件进入观察（F293）：`HSH2Stop.obs_all`、`HSH2Stop.obs_wire` 保留 `RST_STREAM` 与 `GOAWAY`，`HSH2Stop.half_all`、`HSH2Stop.wire_sreq`、`HSH2Stop.wire_srsp` 证明两个半边没变，所以 HS645 的一般结论原样适用（`HSH2Stop.wire_e1`、`HSH2Stop.wire_e2`），而 `HSH2Stop.reset_said`、`HSH2Stop.drain_said` 说明审计记下的中止与 GOAWAY 都对应执行里的事件，不是投影的发明。谁能留下「已读未保留」的残留也判清楚了：`HSH2Stop.drop_needs_reset` 由 `HFXH2Unit` 的 `US_late` 规则说明一端读而不保留只发生在它自己已重置那条流时，`HSH2Stop.rst_said` 说那个状态必定来自它自己说出的 `RST_STREAM`，`HSH2Stop.dropped_was_reset` 把两者合起来。回归见证是 `HSH2Stop.gives_up_residue`（`HFXH2Ex.gives_up`：客户端重置流 1 后照读不误，尾巴是已读未保留的，而 `HSH2Proj.obs_chrono` 丢掉了那条重置），判据一侧是 `HSH2Stop.abort_is_recorded`（流 1 报成 `Aborted`，不是缺失的响应）。

<!-- entry results-main 1560 -->
### HS645：同一执行内双端解释一致，E1 与 E2 一般化

见 [`hs-vi-b-h2both-v1.md`](hs-vi-b-h2both-v1.md)。补充那一轮说明原始帧之间并不互不相干（HPACK 的表属于整条连接），所以跨执行的交错不变性（命题 A）不是自由的；本轮（`theories/HSH2Both.v`，新建，18 条）证的是**命题 B**——同一条执行里两端对越过线路的东西解释相同。`HSH2Both.both_front` 说在任何线路执行、任何流上，一端整条读到的逐事件就是另一端在那条流上说过的开头；它经 `HFXH2Msg.kept_said` 用的是 HF-X-V 的 `HFXH2Same.same_frames`，那条定理不问两端各自选了多大的表尺寸或上限，所以这里既不要求流隔离，也不要求两端设置相同。接着 `HSH2Both.chrono_sreq`、`HSH2Both.chrono_srsp` 证明保序投影逐流给出的正是客户端自己说出与留下的事件，于是 `HSH2Both.e1_general`、`HSH2Both.e2_general` 把 HS641 补充里只在两条执行上算过的 E1、E2 变成对**任何**执行成立的定理（差一个尾巴，两边投影的消息事件条数相等时由 `HSH2Both.e1_read_all`、`HSH2Both.e2_read_all` 合上），两条见证成了它们的实例（`HSH2Both.one_e1_general`、`HSH2Both.two_e1_general`、`HSH2Both.two_e2_general`）。按 F297，那个尾巴不只是「尚未读到」：`kept_units` 数的是接收端**保留**下来的事件，所以它也可以装已经读到、但因为那一端重置了这条流而没有保留的事件（`HFXH2Ex.other_goes_on` 就是这样一条执行），非空的尾巴本身并不等于通信有缺失。按 F298，`HSH2Both.normal_front` 直接以 `HSH2Origin.H2Normal`——两端各有自己的策略与上限的那个域——为前提，经 `HSH2Origin.h2_stream_front` 在同一条线路见证上同时给出 E1、E2 的前缀结论，并保留与原执行的事件对应。全程只用 `events_of` 比较消息语义，不要求跨执行的 `uinst` 坐标相等（F292）。

<!-- entry results-main 1548 -->
### HS644：响应交付的流与它的来源

见 [`hs-vi-b-h2src-v1.md`](hs-vi-b-h2src-v1.md)。`theories/HSH2Src.v`（新建，6 条）问 HS640 的实例配对对响应来源说了什么。一般结论两条：`HSH2Src.resp_origin` 说在任何线路执行里，客户端在流 `i` 上整条收到的第 `k` 条响应就是服务器在那条流上生成的第 `k` 条，`HSH2Src.req_origin` 是请求方向的同一件事（两条都来自 `HFXH2Msg.delivered_said`，不依赖例子）。反过来不成立：`HSH2Src.lost_undelivered` 用 `HFXH2Ex.lost` 给出一条执行，服务器把响应整条生成、整条写出，客户端却在那条流上没有任何整条消息。`HSH2Src.AfterRequest` 刻画「服务器先把请求读完才在该流上说话」：`HSH2Src.one_after` 说 HS641 的执行满足它，`HSH2Src.early_no_request`、`HSH2Src.early_not_after` 与 `HSH2Src.early_answered_without_after` 说 `HFXH2Ex.early` 不满足，而客户端在那里已经整条收到了响应。按 F296，它**不是**答复性的必要条件——提前响应与中间响应都是合法的 HTTP，主线的 `TRSync.TransactionLink` 也只要求已交付的响应对应到该事务请求的读写记录——所以准确的结论只是：同流响应已完整交付，推不出服务器此前已完整接收该流的请求。按评审的 F289，`HSH2Src.again` 给出一条带 103 中间响应的执行：请求是实例 `(1,0)`，103 是响应实例 `(1,0)`，200 是 `(1,1)`，`HSH2Src.again_no_exchange` 说 `HSH2Pair.Exchange` 在位置 1 上配不出来（那里没有请求实例），`HSH2Src.Answers` 与 `HSH2Src.exchange_answers` 把关系一般化为请求实例 `(i,0)` 对响应实例 `(i,j)`，HS640 的定理原样保留。按 F294，终结流与响应种类分开：`HSH2Src.EndsStream` 只说末单元带不带 END_STREAM，`HSH2Src.InterimResp`、`HSH2Src.FinalResp` 由第一个单元是不是 1xx 头部决定种类，`HSH2Src.inst_kind` 证明在完整实例上两者取值相同，`HSH2Src.final_before_end` 用 `HFXH2Ex.gives_up` 给出不完整消息上两者分离的执行。按 F290、F295，`HSH2Src.aid_reads_the_record`（经 `XOneH2.rw_id`）说明恒等归属只是照搬审计观察本来就带着的流号，`HSH2Src.aid_unique` 说明在 HS642 的执行上，实际出现的两条流（1 和 3）中任何一条的键被移离自己都会被判违反（限定：良构观察，且只约束实际出现的键）——但按流号归属只到流级交付，给不出 `TransactionLink`。

<!-- entry results-main 1536 -->
### 第二组补充：合法帧交错下的请求实例一致性

见 [`hs-vi-b-h2weave-v1.md`](hs-vi-b-h2weave-v1.md)。`theories/HSH2Weave.v`（新建，7 条）说交错碰不到消息。这一轮在评审调整编号之前完成，与调整后的 HS643（F286–F288）相互独立：那三项关心投影有没有保留执行的顺序与覆盖范围，这一轮关心交错本身改不改变每条流的消息。一般结论不依赖具体执行：`HSH2Weave.Weave` 是保序交错关系，`HSH2Weave.weave_stream` 说只要插进来的单元都不在流 `i` 上，`stream_units i` 的结果就是这条流单独时的那些，`HSH2Weave.weave_events` 给出事件列相同。具体执行 `HSH2Weave.woven` 在 `HFXH2Ex.crossing` 上加了两端答复：流 1 的头部段分两帧、正文再分两帧，流 3 的帧插在中间，服务器先答流 3 后答流 1；`HSH2Weave.woven_exchange` 由 `HSH2Pair.wire_exchange` 给出两条流各自的一对实例，`HSH2Weave.woven_asks` 算出服务器读到的两条请求正是客户端分别想发的那两条（跨越交错拼起来，内容不同），`HSH2Weave.woven_alone` 则把流 3 的帧全部拿掉后算出流 1 上读到的请求消息完全相同。HTTP/1.1 的连接上两条请求的字节只能首尾相接，「谁的字节到哪里为止」要靠长度或分块编码说清楚；HTTP/2 的帧自带流号与长度，所以交错不产生新的歧义。

<!-- entry results-main 1524 -->
### HS641（续）：把 HF-X 的执行投影进安全观察

见 [`hs-vi-b-h2proj-v1.md`](hs-vi-b-h2proj-v1.md)。`theories/HSH2Proj.v`（新建，12 条）接上了 HS641 登记的那处接缝：`HSH2Proj.obs_of` 把一条 `HFXH2Wire.WRun` 投影成一串 `HFH2AuditSession` 的审计观察（客户端说出的单元成为 `Local` 帧，客户端留下的成为 `Remote` 帧），`HSH2Proj.srv_of` 则把服务器记录全部取自执行里服务器自己的一侧——读取取自 `kept_units Server`、封出取自 `said_units Server`、生命周期取自它自己的 END_STREAM 与 RST_STREAM（`HSH2Proj.own_rst`）、完整性标志取自它自己经手的流（`HSH2Proj.scovers`），所以 `XOneH2` 列的 E5 由构造给出。`HSH2Proj.one_audit` 说明 HS641 那条执行的投影是一条真正的审计运行，`HSH2Proj.one_reads` 是 E1、`HSH2Proj.one_writes` 是 E2、`HSH2Proj.one_life` 是这条执行上的 E4，于是 `HSH2Proj.one_record` 说由服务器一侧造出的记录与 `XOneH2` 从客户端审计算出的相等——这在这里是关于执行的定理，不是 `ideal` 的完成假设。结论 `HSH2Proj.one_safehf` 与 `HSH2Proj.two_safehf`（HS642 的两条并发流）是**两端都来自 HF 的安全判定**，正是 `XOneH2.ideal_not_safehf` 对 `Ideal` 记录排除掉的那一档；本项目此前在 HTTP/2 上的安全结论都建立在完成假设上。按评审的三项整改：F286 由 `HSH2One.one_normal`、`HSH2Two.two_normal` 把两条见证经 `HFXH2Into.from_wire` 送回冻结域；F287 更正了「投影对这两条执行是按时间的」这一说法——`HSH2Proj.obs_of` 其实是**按流整理的观察**，`HSH2Proj.obs_chrono` 才保留客户端事件的实际顺序（`HSH2Proj.two_chrono_order` 证明两者在 HS642 的逆序答复上确实不同），`HSH2Proj.two_audit` 说保序观察是真正的审计运行，`HSH2Proj.two_safehf_chrono` 直接对它给出 `SafeHF`，`HSH2Proj.h2obs_same` 则一般地说明 `XOneH2.h2obs` 只通过逐流投影、逐流重置与覆盖检查读取观察，所以这三项相同时整理不改判定；F288 用 `HSH2Proj.cstreams`／`HSH2Proj.ccovers` 从执行本身枚举客户端的流（含服务器尚未读到的），`HSH2Proj.covers_not_circular` 给出 `XOneH2.covers` 的循环取证风险的具体见证。剩下的主要缺口是审计忠实性：HF 没有定义从 `WRun` 到 `observation` 的映射，所以没有 HF 一侧的定理说“HF 的客户端审计给出的就是 `obs_of t`”。接缝归属是协调者的选择，待用户评审。

<!-- entry results-main 1512 -->
### HS642：两条内容不同的并发流，答复顺序相反

见 [`hs-vi-b-h2two-v1.md`](hs-vi-b-h2two-v1.md)。`theories/HSH2Two.v`（新建，3 条）给出两条并发的流：客户端在流 1 与流 3 上各发一条权威不同的 GET，服务器**先答流 3、后答流 1**。`HSH2Two.two_goes` 由计算确认驱动接受它，`HSH2Two.two_exchange` 说它是一条 `HFXH2Wire.WRun`、两条请求在服务器一端都完整、两条响应在客户端一端都完整，于是由 `HSH2Pair.wire_exchange` 每条流各有自己的一对实例；`HSH2Two.two_asks` 算出服务器在两条流上读到的是两个不同的字段段（权威分别是 `a` 与 `b`），两条流没有混。这正是 HTTP/2 相对 HTTP/1.1 省下来的那一步：HTTP/1.1 里对应靠顺序（第一组的 `HSXConv.normal_match` 要从归档顺序与字节区间重建），这里答复顺序反过来也不影响归属，流号自己带着它。按评审的 F286，`HSH2Two.two_small` 与 `HSH2Two.two_normal` 把这条执行经 `HFXH2Into.from_wire` 落回冻结的 `HSH2Origin.H2Normal` 域。接缝的归属（HF-X 执行到 HCC-X1 的 HTTP/2 审计观察）由协调者先定为 HS 做投影定理，报告第三节注明待用户评审。

<!-- entry results-main 1500 -->
### HS641：一条真实的 HTTP/2 执行，以及接入安全观察还差什么

见 [`hs-vi-b-h2one-v1.md`](hs-vi-b-h2one-v1.md)。`theories/HSH2One.v`（新建，3 条）用 `HFXH2Ex` 的驱动造出流 1 上的一条 GET 与它的回答（头部段加一个 DATA 帧），每一步由计算给出：`HSH2One.one_goes` 说驱动接受这串动作，`HSH2One.one_exchange` 说它是一条 `HFXH2Wire.WRun`、请求在服务器一端完整、响应在客户端一端完整，于是由 `HSH2Pair.wire_exchange` 两端在流 1 位置 0 上持有同一对实例，`HSH2One.one_asks` 说服务器读出的请求字段段就是客户端想表达的那一个（逐字段相等）。所以 HS639 的域与 HS640 的配对都不是空的——而且域的非空性是正式证明的：按评审的 F286，`HSH2One.one_small` 验完 `HFXH2Into.from_wire` 要的 `sized` 条件（`HSH2One.smallb_sized` 把它化成可计算的检查），`HSH2One.one_normal` 由此给出一条 `HSH2Origin.H2Normal` 的执行，而不只是 `WRun` 一侧的对应执行。**接入安全观察这一步缺的是一座桥**：HCC-X1 的 HTTP/2 实例 `XOneH2` 消费的是 `HFH2AuditSession.observation`（客户端一侧、解压之后的审计观察），而本组用的是 HF-X 的 `HFXH2Free.iev` 与 `HFXH2Wire.wev`，两套形式化之间还没有对应定理，所以本轮不投影，也不声称投影过。`XOneH2` 自己列出的五项外部证据义务里，E1、E2 的内容已由 `HSH2Pair.wire_req_inst`、`HSH2Pair.wire_rsp_inst` 给出，E3（完整性标志）与 E4（生命周期记录）还没有，E5 在结构上由 `HFXH2Into.Behaves` 的「各说一端」满足。

<!-- entry results-main 1488 -->
### HS640：流身份、请求实例与响应实例

见 [`hs-vi-b-h2pair-v1.md`](hs-vi-b-h2pair-v1.md)。`theories/HSH2Pair.v`（新建，6 条）在 HS639 冻结的域上写下流身份与两个方向消息实例的对应。`HSH2Pair.ReqInst`、`HSH2Pair.RspInst` 是一端在某条流某个位置生成的完整消息（`HFXH2Msg.Generated` 的两个方向），`HSH2Pair.Exchange` 是这条流这个位置上的一对实例；`HSH2Pair.inst_unique` 证明流号与位置定死实例（一端在那里至多生成一条完整消息），`HSH2Pair.inst_pair_unique` 把它抬到一对实例上。在 `HFXH2Wire.WRun` 上，`HSH2Pair.wire_req_inst` 与 `HSH2Pair.wire_rsp_inst` 说一端完整读到的（`HFXH2Msg.Delivered`）就是对端在那里生成的实例，`HSH2Pair.wire_exchange` 说两个方向都读全时两端拿到同一对实例；`HSH2Pair.h2_exchange` 把这些落到 `HSH2Origin.H2Normal` 上，底下走的是 `HFXH2Into.into_run` 与 `HFXH2Msg.delivered_said`。这就是 HTTP/2 相对 HTTP/1.1 省下来的部分：不需要字节区间，也不需要归档顺序。但 `Exchange` 没有说响应是**为**这个请求生成的——连接事件里带的是流号与位置，不是原因，所以本组的 P₃ 仍未证，P₄ 也不预先假定可由 P₁ 到 P₃ 推出。

<!-- entry results-main 1476 -->
### HS639：冻结纯 HTTP/2 目标域（HS-VI-B 第二组）

见 [`hs-vi-b-h2-v1.md`](hs-vi-b-h2-v1.md)。HS-VI-B 第一组按评审正式冻结（结论表、不再主动扩展的四项与四条重启条件写在报告第零节），本轮开始第二组「HTTP/2 单连接事务一致性」，范围限于单连接纯 HTTP/2，不含 HTTP/2 到 HTTP/1.1 的转换。HF-X 已冻结，所以 HS 只从 [`hf-x-viii-v1.md`](hf-x-viii-v1.md) 第六节的稳定接口取用结论，并按每条接口自己要求的强度取用：`HFXConform.H2Conforms` 与 `HFXConform.h2_both` 只给帧一级的解释一致；要走到消息层只有一条通道，即两端的 `HFXH2Into.Behaves`（强于 `H2Conforms`，另约束流状态行为）经 `HFXH2Into.into_run` 得到 `HFXH2Wire.WRun`；`HFXH2Msg.kept_said` 与 `HFXH2Msg.delivered_said` 再在 `WRun` 上给出流上的消息来源。`theories/HSH2Origin.v`（新建）把后两步合成：`HSH2Origin.H2Normal` 是本轮的执行域（`HFXH2Free.IRun` 加两端 `Behaves`），`HSH2Origin.h2_stream_origin` 说在这个域上一端在某条流上完整交付的消息就是对端在同一条流上生成的同号消息，`HSH2Origin.h2_stream_front` 说一端保留的内容是对端所说内容的开头。三条不能越级取用的界线也写进了报告：帧解释一致推不出消息层结论；解释一致推不出「此刻已交付」（`HFXConform.agree_without_delivery`），所以完整交付必须写成前提；归属不是解释一致的推论（`HFXH2PairEx.stream_wrong`），单跳上能得到的归属只有「同一条流、同一个序号」。本轮还按评审登记了 HS-F283（现有证明接口确有信息损失，但损失是否只来自证明接口仍 OPEN，`HSXConv.Squeezed` 只是已证的充分条件），并按 HS-F284 在第一组报告里完整列出 `HSXConv.normal_match` 的基础执行域、按 HS-F285 把结论改述为同序号响应组及读取语义的对应，而非事务生成归属。本组的四个命题里，P₁ 在单连接上成立（以 `HFXH2Msg.Delivered` 为前提），P₃、P₄ 未证，且不预先假定 P₄ 可由 P₁ 到 P₃ 推出。

<!-- entry results-main 1464 -->
### HS638：条件性的正常 HTTP/1.1 响应对应

见 [`hs-vi-b-conv-v1.md`](hs-vi-b-conv-v1.md)。`theories/HSXConv.v`（新建，17 条）收敛 HS-VI-B 第一组。**HS-F281**：归档条件不再写在一个配置的所有运行上——`HSXConv.FiledAt` 是一个客户端状态上的谓词，`HSXConv.FiledRun` 与 `SORead.STRun` 同构，只在每个经过的状态上要求它，说的正是当前运行及其前缀；`HSXConv.filed_of_order` 说明旧条件是特例，`HSXConv.got_keys_filed`、`HSXConv.recs_indexed_filed` 在新条件下重得归档顺序，`HSXConv.first_filed` 证明 HS630 的运行确实满足它（非空性检验）。**HS-F282**：`HSXConv.said_index` 从 `HFMulti.received_written` 取得 `i < s_done s`（服务器一端的条件 `pre_final (s_pre s) = false` 下 `HFServerConn.vdone` 就是 `s_done`），`HSXConv.said_group` 据此把 `HFServerConn.vgroups` 的第 `i` 组换成服务器自己已完成的 `s_said` 的第 `i` 项。**总定理**：`HSXConv.normal_match` 在 `FiledRun`、分帧、客户端仍在读、`pre_final (s_pre s) = false`、`rlen (recs l) = cpos k` 下，给出每条归档记录的字节区间、所属请求、服务器已完成的那一组、文本来源与整组 `Response.rsp_sim`，陈述里不含任何 HCC-X 概念；`HSXConv.first_normal` 是它在 HS630 运行上的回归。**HS-F279**：`HSXConv.fs_sim_not_fkeep_list` 证明「按列表读取」不是充分条件（`Spec.list_elems` 只清理元素首尾空白），`HSXConv.fs_sim_elems` 给出 `fs_sim` 真正保证的东西。**HS-F280**：`HSXConv.fs_sim_norm`、`HSXConv.rsp_sim_fsame` 给出归一化这一侧的桥接，`RSer.rser_roundtrip` 与 `Response.resp_unique` 的对照定位了信息丢失点。

<!-- entry results-main 1452 -->
### HS637（第二部分）：归档顺序是定理，整组语义对应已接上

见 [`hs-vi-b-idx-v1.md`](hs-vi-b-idx-v1.md)。`theories/HSXIdx.v`（新建，12 条）处理 #898 评审的三处收紧，并按 #900 的评审改走已有路线接上整组响应的语义对应。**HS-F275**：`HSXPin.RecIndexed`（第 j 条归档记录的归属键是 j）不再是前提——在 `HSXIdx.FilesInOrder` 这类运行上（归档的都是终局响应、没有组被跳过，两项都写在一个配置的运行上，不比较两端记录）它是定理：`HSXIdx.jstep_got` 给出一次 `HFConn.JStep` 对 `c_got` 的二分，`HSXIdx.recs_keys` 证明运行的标签正好带着 `c_got` 的键（依据 `SORead.jlab` 的定义与 `HSXTile.jlab_none_eq`），`HSXIdx.got_keys_seq` 证明这些键就是 `seq 0 (c_owner k)`——归档必定前进用的是 HF 自己的不变量字段 `ki_final`，前进必定归档用的是「没有组被跳过」，`HSXIdx.recs_indexed` 收尾。**HS-F276**：`HSXIdx.match_bytes` 在完整交付（`c_in k = []` 且客户端收全输出）下给出 `s_out s = concat us`，于是那些区间是服务器自己输出上的区间。**HS-F277**：`HSXIdx.first_match`、`HSXIdx.mix_match` 把 `HSXPin.recs_match` 的十项前提落到 HS630 与 HS633 的既有运行上（分帧前提来自 `HSAnswer.framings_no_refusal`），不新造运行。 **HS-F272**：`HSXIdx.recs_full` 把 `HSXPin.recs_match` 的区间结论与 `HSGot.steady_said_sim` 的语义结论合到同一条归档记录上（`Steady` 由 `SORead.strun_steady` 从 `STRun ∧ Framings ∧ reads` 得到），于是每条归档记录既有服务器输出上的字节区间，又有与服务器那一组响应逐条 `Response.rsp_sim`；同时 `HSXIdx.fs_sim_not_fsame` 指出 `SpRun.fs_sim` 不蕴含 HCC-X 的 `RField5.fsame`，差在空白压缩，所以 HS-F272 仍然开着。

<!-- entry results-main 1440 -->
### HS637（第一部分）：响应语义一致的执行依据，HS-F272 闭合

见 [`hs-vi-b-sem-v1.md`](hs-vi-b-sem-v1.md)。`theories/HSXSem.v`（新建，9 条）不去加强 `HFDuplex.SentAs`，而是绕开它：读在某一组文本开头的那一步，读到的是这一组的第一条响应，差别只到空格游程（`HSPipe.group_first`，底下是 `HFCut.classify_read`），而 `Response.rsp_sim` 要求正文相等、尾部字段相似。`HSXSem.step_group_first` 把它接到一次客户端归档步上（依据 `SORead.kstep_got`：归档步必然带着 `ClientSays … (c_in k) (CRead r' x' ck)`），`HSXSem.step_body_pinned` 给出语义读法。`HSXSem.group_front` 用 `SORead.owner_start` 与 `SORead.begins_unique_gtexts` 把这一步接到运行上，`HSXSem.begins_le`（同一输出的两个前缀按长度互为前缀）把交付条件化成一个字节计数，`HSXSem.delivered_front` 与 `HSXSem.delivered_step_pinned` 合起来给出：**客户端收到的字节数一旦够到这一组的末尾，它归档的那条响应与服务器写出的那一条在正文和尾部字段上一致**，而这是从完整字节交付推出的，不是从 `SentAs` 推出的。HS-F272 **没有**因此闭合：本轮只覆盖一组的第一条响应，尾部字段只到 `fs_sim` 而非相等，`rsp_sim` 到 HCC-X 视图一致性这一层没有做，字节计数本身也还是前提。下一轮改走 `HSRead.span_read_back`（它一次给出整组的 `Forall2 rsp_sim`，代价是要把运行的若干连续归档步提取成 `Answers` 证据，并处理流水线中后续等待的请求）。`Begins (c_all k) (s_out s)` 来自 `HFConn.conn_ends`，不是新假设。

<!-- entry results-main 1428 -->
### HS636：两套区间的逐项对应，以及响应语义还差什么

见 [`hs-vi-b-pin-v1.md`](hs-vi-b-pin-v1.md)。`theories/HSXPin.v`（新建，13 条）按用户评审的五步接上 HS635 留下的缺口。**文本对应（HS-F273）**：`HSXPin.gtexts_texts` 说一条 `HFMulti.GTexts` 链就是每组一段文本的拼接，而且每个前缀仍是对应组前缀的链，并给出逐项来源（第 i 段是为第 i 条请求、第 i 组响应写出的）；`HSXPin.gtexts_pin` 用 `SORead.begins_unique_gtexts` 把同一输出上覆盖前 i 组的任何一条链钉成这些文本的前 i 段，`HSXPin.run_gspans` 把两条落到一次运行上。**区间相等（HS-F271）**：`HSXPin.recs_match` 把客户端自己的铺砌（HS634）、服务器的布局（HS635）与 `SORead.RecOK` 的包含关系交给 `HSXJoin.tilings_agree`，得到逐条区间相等与同序号归属；它的十项前提里没有「两端记录相等」，但要分清强度：`RecIndexed`（第 j 条记录的组序号是 j）已经预设了客户端按序归档，所以结论应读作「在客户端按序归档等条件下」（HS-F275）；`HFMulti.Framings` 同时检查 `s_log` 与 `c_sent`，是跨端条件（HS-F276）。另外 `HSXPin.recs_match` 的结论是关于 `c_all k` 的，没有直接给出 `s_out s = concat us`，也没有给出 `us` 与 `HSXJoin.srv_texts_tile` 的服务器文本列表逐项相等。**语义（HS-F272）**：`HFDuplex.SentAs` 的正文条件只要求客户端正文是服务器正文的开头，字段也只到 `fs_sim`，所以本轮不用它宣布语义一致；`HSXPin.exchange_fields` 写明它给的是版本、状态码、原因与字段相似，`HSXPin.sentas_body_full` 把正文相等归约为一个长度事实，剩余义务是从完整交付推出客户端正文不短于服务器正文。**见证**：`HSXPin.two_match` 把全部十项前提落到 HS632 的流水线运行上。

<!-- entry results-main 1416 -->
### HS635：服务器一侧的响应文本铺满它的输出

见 [`hs-vi-b-join-v1.md`](hs-vi-b-join-v1.md)。`theories/HSXJoin.v`（新建，21 条）做一般响应对应定理的另一半与它的前提交代。**区间算术**：`HSXJoin.STiles` 说一串区间首尾相接、每段非空、长度之和等于终点；`HSXJoin.recs_stiles` 把 HS634 的客户端铺砌转成区间铺砌；`HSXJoin.spans_from_stiles` 说只要每段文本非空，`HSLayout.spans_from` 这个布局就铺满这些文本；`HSXJoin.tilings_agree` 说两个起点相同、终点相同、段数相同且逐段包含的铺砌逐段相等——「终点相同」是本轮补上的前提，它是一条字节计数等式，不是「两端记录相等」。**服务器一侧**：`HSXJoin.replies_texts` 给 `HFServerConn.server_replies_nopre` 拆出的每组文本命名并支持双向按序号取用，`HSXJoin.srv_texts_tile` 说在服务器自己的条件下（从 `sfresh` 起的运行、没有提前写出的字节、没有欠着没写的字节、已答复条数等于响应组数、每组至少一条响应）这些文本按序铺满它的输出，文本非空由 `HSXJoin.replied_nonempty` 从组里有响应推出。**前提交代（HS-F270）**：`HSXJoin.Settled` 单独命名 `SORead.inst_attrib` 对每条记录要求的 `i < c_owner k` 与 `i < s_done s`，`HSXJoin.settled_of_done` 说它来自「只为已完成拥有的组归档」加 `c_owner k <= s_done s`——后者正是连接提前关闭或某组还在写时不成立的那一项；`HSXJoin.settled_attrib` 在此之下取到同序号的日志条目、响应组、文本与 `Replied`；`HSXJoin.first_settled`、`HSXJoin.two_settled` 说这个域不空。`HSAnswer.RespSpan` 已同时引用两端记录，本轮按用户评审不再把它归为服务器内部条件。

<!-- entry results-main 1404 -->
### HS633–HS634：异质流水线，以及客户端自己的读取铺满

见 [`hs-vi-b-mixed-v1.md`](hs-vi-b-mixed-v1.md)。两件事。其一（HS633，HS-F267）：`theories/HSXMixed.v` 把流水线那条见证换成两侧都可区分的内容——客户端先请求 `/` 再请求 `/b`，服务器先答 200（正文 `abc`）再答 404（正文 `none`），四段字节的长度互不相同（`HSXMixed.mix_lengths`）。`HSXMixed.mix_run` 是这条真实运行，`HSXMixed.mix_dirq_same`／`mix_dirr_same` 仍证明两端分别算出的表逐行相等，`HSXMixed.mix_rows` 把两端的响应记录逐行列出，并且两条响应的状态码与正文不同、两条请求的目标不同；裁决是 `HSXMixed.mix_xf_safe`、`mix_xf_not_viol`，前提是两个目标各一条 `HSOne.TargetDet`。这条回归对照的是 REF-X 的 REF-T3：HS632 里每条消息都长得一样，所以「归属正确」有可能只是因为无从区分，换成可区分的内容之后结论仍然成立。其二（HS634）：`theories/HSXTile.v` 给出一般响应对应定理里只提客户端的那一半——`HSXTile.recs_chain` 对任意运行证明客户端自己归档时记下的区间互不重叠、按序排列、都落在它消费掉的字节之内；加上「客户端只因为归档响应而消费字节」这一条（区间长度之和等于 `SORead.cpos`，不涉及任何服务器记录），`HSXTile.recs_tiles` 给出这些区间恰好铺满那段前缀，`HSXTile.tiles_consec` 给出第 j+1 段从第 j 段结束处开始。三条见证都满足：`HSXTile.first_tiles`、`HSXTile.two_tiles`、`HSXMixed.mix_tiles`。

<!-- entry results-main 1392 -->
### HS632：双请求流水线的真实执行接入统一观察

见 [`hs-vi-b-two-v1.md`](hs-vi-b-two-v1.md)。`theories/HSXPipe.v` 把 HS630 的做法推到最小的能分出顺序的执行：客户端在收到任何响应之前先发两条 GET，服务器读出两条、各答一条、客户端各自归档。`HSXPipe.two_run` 是这条执行的带标签运行——步骤是 `theories/HFMultiEx.v` 里 `two_done` 那条执行的，改用 `SORead.STRun` 的 `ST_step` 走，为的是拿到客户端自己的读取标签（`SORead.jlab` 从两端状态算出每一步的标签，`HSXPipe.l_two` 只是把算出来的写下来）。观察 `HSXPipe.two_xf` 的每一张表仍由 `HSXObs`／`HSXViews` 的投影函数从末状态算出，手工给的只有 span 布局要的响应文本，`HSXPipe.two_out` 证明它拼起来就是 `s_out two_s`。**一次交换分不出走私关心的顺序，两次可以**：`HSXPipe.two_dirr_same` 说客户端归档在请求 1 名下的那段区间，正是服务器为自己第二次交换写出的那一段，而且这是两端分别算出来再证相等的。裁决是 `HSXPipe.two_xf_safe`、`two_xf_not_viol`、`two_xf_not_gap`，前提仍只有 `HSOne.TargetDet`；`NormalObs` 里的 `Konce`（同一个键最多一行响应写出）与四张生命周期表在这条执行上不再是空条件。请求区间同样由 `HSXPipe.two_srv_reads`／`two_read_spans` 证明是服务器自己的读取区间，`HSXPipe.two_buffers` 给出两端都没有未读未写字节、归档条数等于发出条数。

<!-- entry results-main 1380 -->
### HS630：一条真实执行的记录满足 `NormalObs`

见 [`hs-vi-b-first-v1.md`](hs-vi-b-first-v1.md)。`theories/HSXFirst.v` 关闭了 HS-F261 第三层的第一个实例。`HSXFirst.first_run` 是 `HSAfter.l_after` 的第一次交换走到两端都办完为止的真实运行（末状态是 HF 自己走到的 `HSAfter.ak4` 与 `HSAfter.as4`）；`HSXFirst.first_xf` 的每一张表都由 `HSXObs`／`HSXViews` 的投影函数从那个末状态算出来，手工给的只有 span 布局要的响应文本，而 `HSXFirst.first_out` 证明它就是服务器写出的字节。**关键差别**：`HSXNormal.NormalDir` 要的 `br b = bw b` 在 `HSXNormal.one_obs` 里是装配进去的，这里两张表分别从两端算出来而相同是证出来的——`HSXFirst.first_dirq_same` 与 `HSXFirst.first_dirr_same`；响应方向那一条的理由是客户端按 `HSXObs.cmeth` 取自己发出那条请求的方法、服务器按日志里 `Took q` 的 `req_method q`，两者相同（`HSXFirst.first_cmeth`）。裁决是 `HSXFirst.first_xf_safe`（`XOneH1B.HSafe`）、`first_xf_not_viol`、`first_xf_not_gap`，前提只剩 `HSOne.TargetDet`。请求区间也不只是客户端那一侧：`HSXFirst.first_jrun` 把这条运行给成 `HFConn.JRun`，`HSXFirst.first_srv_reads` 实例化 `HSXObs.srv_reads_of_run`，`HSXFirst.first_read_span` 给出那一行的区间就是服务器自己的 `HSJoint.ReadSpan`（HS-F265）。按 HS-F266 归档为「首条真实 HF 执行上的条件安全见证，读写记录相等已证明，完整性标志的统一提取仍待完成」，`HSXFirst.first_buffers` 是标志背后的执行事实。仍 OPEN 的是一般投影定理：响应方向缺一条 HF 定理，说客户端归档的响应实例就是服务器写出的那一个实例。

<!-- entry results-main 1368 -->
### HS629：连接级 408 可以先于任何请求

见 [`hs-vi-b-begun-v1.md`](hs-vi-b-begun-v1.md)。`theories/HSXBegun.v` 回答「`HSFinal.DomRange` 与 `HFXRun.XRun` 能否推出 `HXRead.GenAfterBegun`」，**答案是不能，反例在域内**。`HSXBegun.tbegun` 是两步执行：服务器在一个请求字节都没有收到的连接上登记一条 `Idled` 条目（空输入时 `HFDuplex.AnswersFor` 的方法标记就是空串，`HSXBegun.answers_nil`），然后写出带 `connection: close` 的 408 并关闭连接，RFC 9110 §15.5.9 明确允许。`HSXBegun.begun_run` 给出这条 `HFXRun.XRun`，`HSXBegun.begun_refusals`（没有 `Refused` 条目）与 `HSXBegun.begun_status`（唯一响应是 408）让 `HXTail.own_dom_range` 给出 `HSXBegun.begun_dom` 的域成员资格，而 `HSXBegun.not_genafter` 说明条件不成立：这条 408 是服务器日志第 0 条，组号为 0，而前缀里 `begun` 为空，条件要的是 `0 < 0`。汇总定理是 `HSXBegun.dom_run_not_genafter`。域里没有能排除它的条件：`HFLimits.RefusalEntry` 只约束 `Refused` 形状的条目，对 `Idled` 恒真，而会排除这条执行的计数条件属于 `SORead.STRun`，不属于域。结论是 `HXRead.GenAfterBegun` 是一条**排除了合法执行的额外条件**，HF-X 把它作为显式前提携带是正确的，凡是用到它的结论都应当写明不覆盖连接级响应先行的执行。按 HS-F263，这条判定主张的是「`HXRead.GenAfterBegun` 排除了域内的合法执行，`HSXBegun.dom_run_not_genafter` 是其中一条」，它直接约束的是响应生成事件与请求开始事件之间的顺序；至于被排除的运行是否恰好就是连接级响应先行的那一类，没有证明。后续接口建议区分三件事：响应在连接上的组序号、生成时对应的请求身份（允许不存在）、客户端归档时使用的请求身份。

<!-- entry results-main 1367 -->
### HS626–HS628：HCC-X 的第一条一般安全定理

见 [`hs-vi-a-normal-v1.md`](hs-vi-a-normal-v1.md)（**待用户验收**）。`theories/HSXNormal.v`（新建）。前四轮算的都是具体执行的裁决，这一轮反过来问记录要长成什么样候选才判安全。**一个方向**：`HSXNormal.NormalDir` 说两张表就是同一张表（`XOneH1B.br b = XOneH1B.bw b`）、没有部分读取、两个记录标志置位、写出区间互不相同；于是 `HSXNormal.normal_dir_noconflict` 排除 `XOne.DirConflict` 的五支，`HSXNormal.normal_dir_no_boundary`／`normal_dir_no_overlap` 排除另两条，`HSXNormal.normal_dir_taken`／`normal_dir_keys`／`normal_dir_sourced`／`normal_dir_traced`／`normal_dir_full` 给出取用与证据三项。关键一步是 `HSXNormal.src_of_nodup`：候选用字节区间作实例身份，同一方向里区间互异时取用关系唯一，而区间互异由良构性的区间排序给出，不是额外假设——**用字节区间作实例身份在 HTTP/1.1 的单连接顺序语义下是良定义的**。**两个方向**：`HSXNormal.NormalObs` 再加没有分量划分、两侧非镜像、响应键都是请求键、同键不会有两行响应、四张生命周期表每项 `Ended` 且覆盖每个键、每个交换都有终局响应、视图完整带方法，于是 `HSXNormal.normal_safe`（良构 ＋ `NormalObs` ⟹ `XOneH1B.HSafe`），连带 `normal_not_viol`、`normal_not_gap`。**非空**：`HSXNormal.one_obs_normal`、`one_obs_safe` 给出一份满足它的具体观察。**还差的一半**：`one_obs` 是按 HF 的记录手工装配的，「正常的 HF 执行投影出来的观察满足 `NormalObs`」还没有证——那要两端记录相同的投影定理（`HSJoint.conn_read_at`），归 HS-VI-B，所以本轮不把这条定理计入已获得的协议安全保证。

<!-- entry results-main 1366 -->
### HS625：通信无法继续时，HCC-X 卡在哪一条子句

见 [`hs-vi-a-life-v1.md`](hs-vi-a-life-v1.md)（**待用户验收**）。`theories/HSXLife.v`（新建）。六类生命周期各自定位到候选的一条子句，都是一般结论：请求未发完与响应未读完落在 `XOneH1B.HFinished` 的「没有部分读取」两项上，无冲突时判 `XOneH1B.HGap`（`HSXLife.part_q_gap`、`HSXLife.part_r_gap`）——协议允许写一半停下，候选也不把它记为冲突，只说义务未结清；写出而对端从未读取落在 `XOneH1B.TakenQ`、`XOneH1B.TakenR` 上，而且要交换未中止、对端未中止、408 条款不适用三个否定前提才成立（`HSXLife.unread_q_not_complete`、`HSXLife.unread_r_not_complete`）；交换仍是 `Going` 落在 `XOne.Closed` 上（`HSXLife.going_not_complete`）；协议切换落在 `XOne.Full` 上——RFC 9112 §6.3 第 2 条让 101 与 CONNECT 的 2xx 不再按 HTTP/1.1 定界，`HSRview.bnd_of` 返回 `None`（`HSXLife.switch_no_bnd`、`HSXLife.switch_101_no_bnd`），视图于是不是 `XOneH1B.hfull`（`HSXLife.switch_not_full`、`HSXLife.switch_take_not_complete`），**101 是一处证据缺口而不是潜在的 NO**，与 F256 的裁决一致。**提前响应候选看不见**：观察把两个方向记成两张独立的区间表，`XOneH1B.HConflict0` 与 `XOneH1B.HComplete` 没有任何一条子句跨方向比较区间，所以「服务器在读完请求前就答复」在这份观察里不是一个形状，它是事件历史的事实，归 HF-X。**SD-II 的 F263**：`HSXLife.cl_takes_meth_cons` 给出 HS 构造的每一行读取记录，其方法分量就是客户端自己发出的那个下标上的请求的方法，所以候选的 `MethCons` 加在良构性上不会让 HS 的任何执行失去良构（`HSXLife.head_meth_cons` 是 HEAD 那条执行上的实例）。

<!-- entry results-main 1365 -->
### HS621–HS624：这条执行的 HCC-X 裁决，以及两侧定界不一致的真实见证

见 [`hs-vi-a-close-v1.md`](hs-vi-a-close-v1.md)（**待用户验收**）。`theories/HSXViews.v`、`theories/HSXHead.v`（新建）。**第一条判为 Safe 的真实执行**：`HSXViews.after_xf_noconflict` 逐条排除去掉 408 那次读取之后的六支冲突，`HSXViews.after_xf_consistent` 经 `XOneH1B.res408_consistent` 给出 `~ XOneH1B.HConflict`，`HSXViews.after_xf_complete` 给出 `XOneH1B.HComplete`（`XOne.Evidence` 九项、`XOneH1B.MethFull`、`XOneH1B.HFinished` 都由执行本身结清，唯一外部条件是 `HSOne.TargetDet`，与 HCC v1 同一项），于是 `HSXViews.after_xf_safe`：HS516 那条「200 后接连接级 408」的真实执行在 HCC-X v0.1 下判为 `XOneH1B.HSafe`，判 Safe 的关键一步正是 408 条款豁免了那次如实记下的误归属。**服务器视图的定界取值按 SD-II 的 V-C8 改正**：`HSXViews.bnd_srv` 让写方的定界只由它自己的头部与关闭决定——分块记 `Chunked`，带 `Content-Length` 记 `Len n`，都没有记 `ToClose`；这条 408 带 `Content-Length: 0`，取值不变。**两侧定界不一致的真实执行**：`HSXHead.head_run` 把同一条执行的第二个请求换成 HEAD，服务器照旧写出连接级 408 并关闭，于是服务器按自己的 `Content-Length: 0` 记 `Len 0`（`HSXHead.head_srv_bnd`），客户端按 RFC 9112 §6.3 第 1 条记 `NoBody`（`HSXHead.head_cl_bnd`），而两侧读到的字节区间、字段、空正文与关闭完全相同；`HSXHead.head_agree_but_bnd` 证明 `XOneH1B.hok` 的十项里除 `h1bd` 外九项全部成立，`HSXHead.head_not_hok` 给出第十项不成立，`HSXHead.head_no_res408` 于是给出 408 条款在这条执行上对任何 k 都不适用，`HSXHead.head_viol` 给出 `XOneH1B.HViol`。**同一套协议行为，只因为待答请求从 GET 换成 HEAD，裁决就从 Safe 变成 Viol**，这是 SD-II 在 F257 里要的真实执行见证。

<!-- entry results-main 1364 -->
### HS616–HS620：HCC-X 要的视图，以及 HCC v1 的视图给不了什么

见 [`hs-vi-a-views-v1.md`](hs-vi-a-views-v1.md)（**待用户验收**）。`theories/HSXViews.v`。**第一条实质差异**：HCC v1 判响应只看状态码、方法、角色、分界与关闭，不带字段、正文与尾部字段（`HSXViews.hr_unknown`），而 HCC-X 的完整性要这三项，于是 `HSXViews.hr_not_full` 给出 `XOneH1B.HR v` 永远不是 `XOneH1B.hfull`，`HSXViews.v1_views_not_safe` 给出**任何一次响应读取的视图取自 HCC v1 的观察都不可能判 Safe**——与那条执行做了什么无关。迁移必须从协议自己的记录重新造视图。**HF 给得出**：`HSXViews.rsp_hv_known` 与 `HSXViews.rsp_hv_conn` 从 `Response.response` 自己的字段、正文、尾部字段造视图，`HSXViews.rsp_hv_known_full`、`HSXViews.rsp_hv_conn_full` 满足 `hfull`，`HSXViews.rsp_hv_known_meth` 对上 `XOneH1B.MethFull` 只在有交换号的行上要方法，`HSXViews.rsp_hv_conn_known_ok` 给出两侧视图一致（服务器不知道方法由 `agree` 放过，分界要两侧算出同一个值）。**良构性判据**：`HSXViews.xobs_wf_crit` 完全不读响应方向（除了没有部分读取），所以换视图不动任何良构性结论。**第一份真实执行的观察**：`HSXViews.after_xf`（HF 自己的视图）与 `HSXViews.after_x1`（HCC v1 的视图）取 HS516 那条 200 后接连接级 408 的执行，`HSXViews.after_xf_wf`、`HSXViews.after_x1_wf` 都给出 `XOneH1B.HWF`，`HSXViews.after_x1_not_safe` 是那条一般结论的实例。**408 例外**：`HSXViews.after_xf_res408` 兑现 `XOneH1B.Res408` 的十七项条件，`HSXViews.after_xf_misattr` 如实给出客户端那次归档在候选眼里确实是一次 `XOne.Misattr`，所以裁决取决于去掉那次读取之后的观察是否仍然一致。

<!-- entry results-main 1363 -->
### HS611–HS615：把 HF 的真实 HTTP/1.1 执行接到 HCC-X v0.1

见 [`hs-vi-a-obs-v1.md`](hs-vi-a-obs-v1.md)（**待用户验收**）。HS-VI 起判的是冻结的 HCC-X v0.1 研究候选，HCC v1 转为回归基线。`theories/HSXObs.v` 建立第一份有执行依据的 H1 观察。**接口**（HS611）：一跳核心 `XOne`、`XOneView`、`XOneDec` 与 H1 实例 `XOneH1B`，入口是 `XOneH1B.hobs` 与四类裁决，一个候选文件都没有改；`HSXObs.x1_verdicts`、`HSXObs.x1_safe_parts`、`HSXObs.x1_partial_not_safe` 把裁决在本线重述，候选一改这个文件就编译不过。**客户端侧**（HS612）：`HSXObs.cl_writes`（`c_sent` ＋ `HSProjReq.qspan` ＋ `HSOne.qvf`）、`HSXObs.cl_takes`（`HSProjRead.ic_ev` ＋ `c_got`）、`HSXObs.cmeth`、`HSXObs.cl_cq`／`cl_cr`，忠实性是 `HSXObs.cl_writes_faithful` 与 `HSXObs.cl_takes_faithful`；客户端把连接级 408 归档在某条请求名下时如实记成 `Some i`，于是那正是 `XOneH1B.Res408` 要例外处理的那次 `XOne.Misattr`。**服务器侧**（HS613）：`HSXObs.srv_writes`（`s_said` ＋ `HSLayout.spans_of` ＋ `HSDomRun.tag_at`）、`HSXObs.srv_view`（没读到请求的组不带方法）、`HSXObs.srv_sq`／`srv_sr`；读取记录**不取客户端的区间**，`HSXObs.SrvReadRows` 只认服务器自己的 `HSJoint.ReadSpan`，而客户端的区间满足它是一条定理 `HSXObs.srv_reads_of_run`，依据是 HF 自己的 `HSJoint.conn_read_at`——两端一致在这里是结论不是输入。**区间与身份**（HS614）：`HSXObs.src_of_in`、`HSXObs.src_of_none`、`HSXObs.src_of_written` 给出 `XOneH1B.srcof` 的两面。**装配与来源**（HS615）：`HSXObs.hobs_of` 的每一个状态之外的参数都是 HF 给不出的东西（响应分段、服务器读取记录、组件划分、四个记录完整性标志、关闭证据），两侧来源标签都是 `FromHF`；`HSXObs.hobs_of_wf` 从构造本身证出 `XOne.WF` 的全部七项，`XOneH1B.HWF` 只差区间互斥，`HSXObs.hobs_of_keys` 说明两侧的交换集合不要求相同。

<!-- entry results-main 1362 -->
### HS606–HS610：主命题收敛审查

见 [`hs-v-c-converge-v1.md`](hs-v-c-converge-v1.md)。`theories/HSConverge.v` 回答评审的五问里需要证明的那一部分。**目标子域的形状来自 HF 自己的规则**：`said_close_last`——说 close 的那一组是服务器完成的最后一组（`HFServerConn.close_said_closes`），而 HF 写拒绝响应的规则产出的就是带 `connection: close` 的响应；配合 `HSPre.told_not_reads`，`tail_shape_from_close` 给出：凡是客户端归档了一条说 close 的响应、服务器在第 `i` 组写出它的运行，那一组就是最后一组，并且客户端已不在 `reads` 里。所以「连接级响应位于末尾」与「末状态不可读」都不是这条研究线挑出来的切片。`converge_witness` 把第一问收在一条定理里：一条 `HSFinal.DomRange` 的执行，`Resolves0` 来自运行、`StatOK` 只依赖服务器、`FinalOK` 只问更早的状态，裁决是 `¬HCCv1.Viol`；运行级 `Safe` 等价形式 `HSCond.dom_range_tail_iff` 仍无实例，而条件性排除 `Viol` 与布局级 `Safe` 等价形式都有。报告第四节按「服务器写出了什么」给出未覆盖的六个执行类别。其中「较早响应是 101」这一类**本轮已在目标子域内关闭**：HS-F235 的结论（101 由切换规则排除在此前的完整交换之外）在 HF 里已有现成不变式——`HSFinal.no101_group` 覆盖 `S j < s_done s` 的每一组，而 `said_close_last` 正好把连接级那一组钉在 `S i = s_done s` 上，于是 `j < i` 的每一组都被覆盖，而 `RResolve.FinalOK` 只看 `j < i`；`no101_earlier` 与 `no101_of_close` 是这条结论，`dom_range_noviol_closed` 是 `HSNoViol.dom_range_noviol` **去掉 101 前提**的版本，`after_noviol_closed` 是它的实例。未覆盖的类别里最值得追的是**连接级响应是 `Refused st` 而 `st ≠ 408`**：`RResolve.StatOK` 无来源而普通路线必然失败（`HSNeeded.tail_breaks_plain`）。按 HS-F257 的裁决，它**只登记为 OPEN 的未覆盖类别，不作为协议安全性的负面证据**——还缺这类执行是否满足必要性定理的全部观察前提、`Refused` 的实际来源与归属、以及该裁决是否对应一处独立的通信历史分歧；这一支移交 HS-VI 在 HCC-X 下重新裁决。按 HS-F254，`dom_range_noviol` 一族取的是两条运行加若干对应关系，并没有要求后者是前者走出来的，所以本轮补 `STExt`（两状态之间的带标签运行关系）、`strun_ext`（延伸之后仍是运行）与 `dom_range_noviol_step`（把第二条运行换成第一条的延伸，`l = l0 ++ ls`），并用 `after_ext`（客户端归档 408 并关闭的单独一步）与 `after_noviol_step` 把本线见证接到这条关系上。按 HS-F255，运行级条件定理的 `exists gtab, forall o` 不等于具体观察的裁决，报告把「执行侧前提已实例化」「五项义务各自已证」「具体观察的 `¬Viol` 成立」三条分开登记。

<!-- entry results-main 1361 -->
### HS601–HS605：条件性排除 Viol，一条有实例的定理

见 [`hs-v-c-noviol-v1.md`](hs-v-c-noviol-v1.md)。`theories/HSNoViol.v` 按评审要求交 `DomRange(e) ∧ C(e) ⇒ ¬Viol(π(e))` 的形式。`HSPrefix.tail_noviol` 早已说明排除 `HCCv1.Viol` 比 `HCCv1.Safe` 便宜：只要 `RResolve.Resolves0`、`RHccI.HCCI qok (strip o cpre)`、`RResolve.StatOK`、`RResolve.FinalOK`、`RResp5.Agree` 五项，不要任何完整性条件，也不要 `RHccI.ObsWF`、`HSPrefix.OneTail`、`RHop5.FunR`。本轮把这五项按 HS591–HS600 找到的最窄来源各自接到运行上：`Resolves0` 来自 `HSPre.resolves_pre_run`、`StatOK` 来自 `HSSides.server_statok`（只依赖服务器）、`FinalOK` 来自本轮的 `finalok_pre_range`——`FinalOK cpre i sts` 只谈 `cpre` 与状态表，读的归档正是更早那个状态已经有的那份，所以 `reads` 同样只问最终归档之前的状态（`finalok_pre_run`）。剩下 `HCCI(strip)` 与 `Agree` 两项仍是显式前提，而且报告写明：**这两项是候选自己的性质，不是协议义务**。主定理是 `dom_range_noviol`，`C` 按「已由协议域保证／需要证明的执行形状／可选安全策略／当前证明技术限制／仍直接包含 HCC 性质」五类列在报告里；按 HS-F252 的要求，`SORead.STRun ⇒ HFMulti.Steady` 这条隐含依赖登记在「当前证明技术限制」一行。前提可满足：`after_dom_range_noviol` 把主定理应用到 200 后接连接级 408 的运行上，十八项前提逐条兑现（为此把 `HSDomRun.after_path` 按空闲方法＝空方法重放成 `after_path_nil`、`after_dom_range_nil`，使域成员资格与 `HSPre.after_pre_run` 说的是同一条运行），裁决本身是 `after_noviol`。

<!-- entry results-main 1360 -->
### HS596–HS600：把投影的接缝一侧一侧分开

见 [`hs-v-c-sides-v1.md`](hs-v-c-sides-v1.md)。`theories/HSSides.v` 做四项整改。**HS-F247**：`dom_range_no_safe_faithful` 把 `HSBoth.dom_both_no_safe_universal` 的执行域加强到 `HSFinal.DomRange`，保留「写方自己的请求决定这条陈述说的是哪些观察」那层对应关系。**HS-F249**：`StatOK` 的来源收窄到只依赖服务器——`ServerLayout`（`concat ts = s_out s`、每段文本解析成服务器自己那一组的一条响应、状态表＝区间表）足以给出 `server_statok` 与 `server_funr`，客户端是否收全、是否归档全部响应不起作用；更底下的 `table_span_status` 说明函数性只要「状态表＝服务器响应的区间表」与区间非空。**HS-F248**：`layout_split` 把 `HSLayout.LayoutOk` 拆成 `ServerLayout` 与 `ClientSeen`（`c_all k = s_out s`、`map snd (c_got k) = concat (s_said s)`），后者以假设的身份出现——它在本线两条运行上成立（`after_client_seen`、`low42_client_seen`），但不是关于一般执行的定理；`ServerLayoutQ` 按位置取方法，`server_layout_q` 说共用一个方法只是常值情形，于是混合方法的流水线也覆盖。**HS-F250**：接缝两侧分开证明——`seam_tables` 与 `recs_grow_at` 给客户端归档的增长，`idled_no_inst` 是服务器那一侧的一般定理：任何以 `HSDomRun.tags_srv` 为标签的表，在不是「服务器读到的请求」的条目序号上没有实例，所以 `inst_at` 在那里不增长；`after_seam_sides` 把两侧落到 200 后接 408 的运行上。最后 `after_sources` 与 `low42_sources` 是投影条件登记表的形式化版本：正反两条见证的每个分量来自哪一侧，连同「客户端那一侧仍是假设」，写在同一条定理里。

<!-- entry results-main 1359 -->
### HS591–HS595：在客户端关闭之前走完运行级路线

见 [`hs-v-c-pre-v1.md`](hs-v-c-pre-v1.md)。上一轮查到的障碍——`HSResolve.resolves_of_run` 要 `reads k`，而目标子域的末状态上客户端已关闭——本轮按「把证明放到最终归档之前」的路线解决。`HSPre.told_not_reads` 先把障碍判成一般结论：由 `HFClientConn.KInv` 的 `ki_told`，客户端归档里只要有一条 `says_close` 的响应，它就在 `MClosed` 或 `MSwitched`，因而不在 `reads` 里；配合 `HSPre.final_close_not_reads`（以 `CClose` 收下终响应的那一步，走到的状态同时持有记录并在 `reads` 之外），可知这不是两条见证的偶然，而是这一形状的每条运行都如此，所以运行级论证只能在更早的状态上读归档。`HSPre.after_pre_run` 把 HS516 那条运行重放到最终归档前的状态（`HSAfter.ak7`，`c_mode = MSend`），并让两个状态都带自己的标签（`l_after = l_pre ++ [JRec 1 …]`）；空闲方法取空方法，于是 `HSPre.after_framings` 成立。`HSPre.after_gtab`：请求 0 的来源表不再是手写的——`HSProjSeq.gs_build` 按服务器自己写出的字节铺开那一组，`HSResolve.prefix_tables` 说它与客户端自己的记录逐项相等，`length gs = 1` 定死它只能是 `[(sp200, Some 0)]`，正是 HS516 手写进 `HSAfter.oafter` 的那一项。`HSPre.recs_keep_below` 是最后一步保持较早序号归档的一般引理。核心成果是 `HSPre.resolves_pre_run`：`RResolve.Resolves0` 在运行的末状态成立，而 `reads` **只问更早的状态**；装配部分抽成 `HSPre.resolves_of_table`，其中没有一处看客户端的模式。`HSPre.after_resolves_run` 与 `HSPre.after_cond_run` 是在 200 后接连接级 408 的完整执行上的实例化。

<!-- entry results-main 1358 -->
### HS586–HS590：一条条件安全定理，条件分了类

见 [`hs-v-c-cond-v1.md`](hs-v-c-cond-v1.md)（**待用户验收**）。首要命题仍是 OPEN，本轮交它的条件形式。`HSCond.dom_range_tail_iff` 直接量化执行：给定 `HSFinal.DomRange` 里一条日志以连接级 408 结尾的执行，且区间表就是这条运行的布局，则 `HCCv1.Safe` 与七项完备性条件等价；`HSPrefix.tail_safe` 的五项义务里 `RResolve.StatOK`（布局）、`RResolve.FinalOK`（域的状态码范围）、`RHop5.FunR`（布局，新增 `HSCond.layout_funr`）、`RResolve.Resolves0`（运行）四项在定理内部消掉，只剩 `RHccI.HCCI qok (strip o cpre)`。本轮还查明一个障碍：`HSResolve.resolves_of_run` 要求 `reads k`，而目标子域的末状态上客户端已随归档一并关闭（`MClosed`），所以那条运行级路线暂时用不到那里。于是同时给出 `HSCond.layout_tail_iff`（`Resolves0` 与 `FinalOK` 作显式前提，只用布局消掉 `StatOK` 与 `FunR`），并由 `HSCond.after_cond` 给出把每一项前提都给全的具体执行。`HSCond.answers_for_nil` 与 `HSCond.ok3_framings`：什么都没读到时服务器回答的方法是空方法，不是 HEAD，所以那条 200 运行满足 `HFMulti.Framings`。

<!-- entry results-main 1357 -->
### HS581–HS585：两条接缝与 `StatOK`

见 [`hs-v-c-seam-v1.md`](hs-v-c-seam-v1.md)（**待用户验收**）。`HSSeam.split_both_pre` 把两条接缝的分解带上标签前缀（`HSSeam.LPre`），答 HS-F241；`HSSeam.inst_at_same_lt` 把前提收窄到 `j < i`、`HSSeam.inst_at_at_i` 给出末尾序号上差的那一个区间、`HSSeam.inst_at_seam` 合起来，答 HS-F242。最值钱的一条是 `HSSeam.layout_statok`：在满足 `HSLayout.LayoutOk` 且每条响应文本非空的运行上，区间的起点严格递增（`HSSeam.spans_from_start_inj`），所以区间决定状态码（`HSSeam.layout_span_status`），于是 `RResolve.StatOK` 只要末尾区间那一行是 408 就成立，**不再需要任何归属条件**。这里的全称是对满足 `LayoutOk` 的运行全称，还不是对 `HSFinal.DomRange` 全称——该域上的 `LayoutOk` 要等 `HSProjSeq.tables_of_run` 一支。本轮不改任何判定。

<!-- entry results-main 1356 -->
### HS571–HS575：区间布局，正反见证共用一套构造

见 [`hs-v-c-layout-v1.md`](hs-v-c-layout-v1.md)（**待用户验收**）。`HSLayout.LayoutOk` 说一张区间表是某条运行的布局要满足五件事：文本接起来正好是服务器写出的字节、客户端收到同一串字节、客户端归档的是服务器自己记下的响应、每段文本都是同位置那条响应的合规序列化（`HFOctets.RspOctets`）、表就是把文本依次铺开得到的区间配上那些响应的状态码。`HSLayout.layout_sound` 由此得到：表里每一行的区间从两侧各自的字节流里切出来的正好是那条响应的文本，挂在区间上的状态码就是那条响应的状态码。`HSLayout.safe_witness_layout` 与 `HSLayout.viol_witness_layout` 是验收：判 `Safe` 的那条运行与判 `Viol` 的 042 运行满足同一个 `LayoutOk`，观察里 HCC v1 真正裁决的 `ig` 区间就是布局表的区间。本轮不改任何判定；`LayoutOk` 仍只对本线这两族运行证明，执行域全称要等 `HSProjSeq.tables_of_run` 一支。

<!-- entry results-main 1355 -->
### HS566–HS570：`DomBoth` 上排除 `Viol` 判定为 NO

见 [`hs-v-c-low-v1.md`](hs-v-c-low-v1.md)。`HSLow.dom_both_viol` 给出一条 `HSBoth.DomBoth` 的完整执行，它按两侧自己的状态建出来的观察被 HCC v1 判为 `HCCv1.Viol`，于是「`∀e∈DomBoth, ¬Viol(π(e))`」在**当前这套见证构造下**从 OPEN 变成 **NO**；统一忠实投影下的同名命题要等 F231／F233 闭合（HS-F244）。构造是把 `HSDomRun.after_path` 那条 15 步运行的第一条响应参数化（`HSLow.low_path_m`），再用 HF 为 HS-F235 交来的 042 响应（`HSStatus.below`）实例化。042 满足 HF 当前写方入口接受的三位数字语法并被 `DomBoth` 接受，但违反 RFC 9110 §15 的状态码取值范围（HS-F243），所以这不是一条完全符合 RFC 的通信见证，也没有证明 HTTP 标准允许请求走私；准确的定性是 HF 当前协议合规执行域的一处过度近似，而这处过度近似足以改变 HCC 的最终裁决。缺的前提是 `RResolve.FinalOK` 的 `200 <= st`，`HCCv1.verdicts_disjoint` 保证这条执行落在 `Viol` 一侧而不是「判不出来」一侧。`theories/HSRegress.v` 把旧见证在 `HSFinal.DomRange` 上重新证了一遍（`dom_range_safe`、`dom_range_safe_no`、`low42_not_range`、`dom_range_proper`），042 见证正是新域排除的那一条。

<!-- entry results-main 1354 -->
### HS561–HS565（后半）：前缀条件是自动满足的

见 [`hs-v-c-once-v1.md`](hs-v-c-once-v1.md)。第二条归属路线在前缀上带着 `HFMulti.NoIdled`，本轮证明本线裁出来的那个前缀自动满足它：`HFServerConn.idled_closes` 说日志里有连接级 408 的连接是 `Halted` 的，`HFServerConn.server_shut` 说 `Halted` 的服务器日志再也不会增长，所以一条日志里不可能有两个这样的条目（`HSOnce.noidled_before_idle`，配套 `HSOnce.jrun_srun` 把一条运行的服务器一侧取出来）。于是 `HSOnce.idle_prefix_invs_auto`、`HSOnce.idle_prefix_recs_auto` 是第二条路线的两个结果而前提里不再有 `NoIdled`。另一项前提 `RefRefusals.plainly` 在没有拒绝的运行上是平凡的（`HSOnce.idle_prefix_invs_norefusal`、`HSOnce.idle_prefix_recs_norefusal`），但这**不是** `HSBoth.DomBoth ⇒ plainly`：该域里完全可以有带正文的拒绝响应，本轮没有构造，所以那一行仍是 OPEN。

<!-- entry results-main 1353 -->
### HS561–HS565（前半）：状态码范围由 HF 答复，域给不出哪一半

见 [`hs-v-c-final-v1.md`](hs-v-c-final-v1.md)。HF 维护线对 HS-F235 的审查结论是定义不改：最终响应在 200–599 是**角色入口**那一层的协议义务（`HSRange.session_range`），而连接层不检查它。该线交来的两个文件收进本线：`theories/HSRange.v`（`no101_before`、`client_101_last`、`session_range`、`final_from_range`）与 `theories/HSStatus.v`（`below` 最终状态码 042、`above` 700，两条完整运行都在 `HSBoth.DomBoth` 内，都是 `any_status` 的实例）。本线据此做三件事：`HSFinal.finalok_of_run_lt` 把 `HSResolve.finalok_of_run` 的范围前提收窄到 `j < i`（HF 指出必须先收窄，因为 `no101_before` 只覆盖后面还有已答复请求的组）；`HSFinal.no101_group` 在稳定状态上消解 `S j < s_done s` 的组的 101 条件，**最后一个更早请求那一例仍为 OPEN**；`HSFinal.dom_both_no_range` 判定 `DomBoth ⇒ 100 <= st` 为 **NO**，有具体运行为证，所以前提保持显式、`HCCv1` 不动。另立 `HSFinal.DomRange`（`DomBoth` 加「每条响应的状态码在 100–599」，冻结定义一个没改），`HSFinal.finalok_of_run_range` 在它上面得到 `RResolve.FinalOK`，101 的条件仍写在前提里。

<!-- entry results-main 1352 -->
### HS556–HS560：两次运行分解接到同一条运行上

见 [`hs-v-c-pair-v1.md`](hs-v-c-pair-v1.md)。`HSSplit.run_split_last_record` 与 `HSBrief.run_split_before_idle` 各是自己的存在命题，合起来只有两个状态而没有任何关系（HS-F237）。`HSPair.split_both` 是一次归纳，结论里两个状态在同一条运行上，先后关系定死：客户端的一步归档记录而不动服务器日志，服务器的一步写日志而 `SORead.jlab` 是 `JNone`，所以两个事件是不同的两步，归纳每一步只会落在三种情形之一（是归档那一步、是写下 `Idled` 那一步、或两个事件都在更早的前缀里）。**是哪一种次序仍是析取**：要排除第二支需要「末尾那条记录就是这条 408 的记录」，那又回到响应归属。`HSPair.split_both_invs` 回答第三个问题：日志为 `lg` 的那个状态上，只要拒绝都是一条空正文响应且 `lg` 里没有更早的空闲 408，`HSBrief.Attrib` 就成立，前提里没有 `HFMulti.Framings`；而写下 `Idled` 之后第二条路线什么也给不出。第四个问题（`HSSplit.strip_hcci` 要的 `RHccI.inst_at` 逐序号相等）归约成只关于客户端归档的一件事：`HSPair.inst_at_same`、`HSPair.inst_at_same_below` 证明在每个状态的表与该状态记录相符的前提下，两张表在 `j < i` 上相等，而 `j = i` 正是那条新记录落的地方。

<!-- entry results-main 1351 -->
### HS551–HS555：第二条归属路线真的接进了现有定理

见 [`hs-v-c-path-v1.md`](hs-v-c-path-v1.md)。上一轮说剩下的是把现有定理「按 `HSBrief.Attrib` 改写」，这句话不成立：`SOResp.recs_p` 不是在末状态用一次 `HFMulti.Framings`，它沿执行回溯（`HFMulti.framings_back`），再在一步的两端各取一次 `HFMulti.MInv` 与 `HFMulti.XInv`，只知道末状态的那对不变式喂不动那个归纳。所以要参数化的不是不变式，而是归纳携带的东西：**一个可回溯的不变量来源**。`HSPath.recs_p_src` 把它作为参数（一条回溯律、一条「稳定状态上给出那对不变式」的律），证明就是 `SOResp.recs_p` 的证明把那三处换掉，其余一字未改——这本身就是结论：`HFMulti.Framings` 进入那个归纳只是作为这样一个来源。两条路线都是这样的来源（`HSPath.framings_src`、`HSPath.brief_src`，后者的回溯律由 `HSBrief.plainly_jstep` 与 `HSPath.noidled_jstep` 拼成），于是同一条归属定理有了两个实例：`HSPath.recs_p_framings` 逐字重证 `SOResp.recs_p`，`HSPath.recs_p_brief` 给出同样结论而**前提里没有任何一方对分帧依据的一致要求**。`HSPath.idle_prefix_recs` 落到本线关心的运行上：末尾是连接级 408 的运行，在服务器写出那条 408 之前的前缀上，记录的归属由第二条路线给出。`SORead.inst_source`、`SOResp.inst_piece`、`SOResp.inst_attrib_r` 在 SD-II-O 线自己的文件里，仍按 `HFMulti.Framings` 陈述，本文件不改别人线的定理。

<!-- entry results-main 1350 -->
### HS546–HS550：不依赖 Framings 的归属，响应级与区间级

见 [`hs-v-c-brief-v1.md`](hs-v-c-brief-v1.md)。本项目此前只有一条路通到响应归属——`HFMulti.Framings`，而 `HSBoth.DomBoth` 不给它。REF-X 的 `RefRefusals.brief_minv` 是另一条：`HFMulti.Steady`、`RefRefusals.plainly`（每次拒绝恰由一条无 Transfer-Encoding、Content-Length 为 0 的响应答复）与 `HFMulti.NoIdled` 给出 `HFMulti.MInv`，**前提里没有任何「两端对请求方法认识一致」的条件**。它的 `NoIdled` 排除连接级 408 本身，但不排除它之前的前缀。`run_split_before_idle` 在服务器记下 `Idled` 的那一步处分解运行（用 `HFLimits.sstep_log` 直接归纳；这与 `HSSplit.run_split_last_record` 按客户端归档分解不是同一处），`plainly_jstep`／`plainly_run` 把拒绝的分帧条件沿运行向前回溯，`idle_prefix_minv`／`idle_prefix_gotinv` 在那个较早状态上得到 `HFMulti.GotInv`，`after_prefix_gotinv` 说明 HS516 的见证满足条件（它不记录任何拒绝，`plainly` 是平凡情形）。`gotinv_recorded` 与 `idle_prefix_records` 把 `HSResolve.prefix_nonempty` 的内容在前缀上做成**不依赖 `Framings`** 的版本。**区间级那一半也走通了（HS550）**：读 `HFMulti.steady_xinv` 的证明会发现 `Framings` 在那里只用来在每个状态上取得 `HFMulti.MInv`，然后交给 `HFMulti.client_xstep` 与 `HFMulti.server_xstep`，所以换成 `plainly` 加 `HFMulti.NoIdled` 同一个归纳照样走通（`brief_xinv`、`noidled_back`）。于是 `framings_attrib` 与 `brief_attrib` 给出同一结论的两条路（`Attrib k s` 即 `HFMulti.MInv` 与 `HFMulti.XInv` 的合取），`idle_prefix_invs` 把两者都落到前缀状态上。**但还不能直接插进现有定理**：`HSProjSeq.gs_build`、`HSProjSeq.tables_of_run`、`HSResolve.prefix_tables` 与 `SOResp` 那一族都按 `Framings` **陈述**，要用第二条路必须把它们改写成按 `Attrib` 陈述，本轮没有做。`dom_both_tail_noviol` 把现状写成一条定理：五项义务成立就给出 `~ HCCv1.Viol`，而域的前提在证明里根本没用到——这是现状的记录，不是朝主命题迈出的一步。

<!-- entry results-main 1349 -->
### HS544–HS545：运行在记下最后一条记录处分解，裁掉之后的历史由较早状态给出

见 [`hs-v-c-split-v1.md`](hs-v-c-split-v1.md)。`run_split_last_record`：若运行自身标签给出的归档是 `cpre ++ [(i, sp)]`，则这条运行经过一个归档恰为 `cpre` 的状态，并从那里走到末状态；证明就是直接归纳，一步要么记下一条记录要么不记（`ic_ev_snoc`），所以归档一次只长一条。**这条引理不说那个较早状态是一条正常连接**——那仍要 `HSSafe4.Normal`，其中含归属。`strip_hcci`：设较早状态的观察与末状态的观察只差写方多出若干**服务器从未读过**的请求，则前者被判 `RHccI.HCCI` 就给出 `RHccI.HCCI qok (strip o cpre)`；用到 `seq_app_left`（`RHccI.Seq` 对前缀封闭，因为 `H1Joint.Excl` 与 `SMCore.NonEmptyReads` 只对小于长度的下标说话）与 `hcci_iw_app`（把 `HSPrefix.hcci_snoc_none` 迭代到整条未读尾巴）。于是这一项剩下的运行侧义务只有「较早状态的投影被判 `HCCI`」，也就是 `HSSafe4.conn_projection_gs`，而它要 `HFMulti.Framings`——与 `RResolve.Resolves0` 归约到的是同一件事：响应归属。

<!-- entry results-main 1348 -->
### HS543：408 例外的整包条件是排除违反所必需的

见 [`hs-v-c-needed-v1.md`](hs-v-c-needed-v1.md)。`theories/HSNeeded.v` 回答评审要求写明的那一问。对末尾是连接级响应、且客户端把它归档了的连接：候选的**普通路线必然失败**（`tail_breaks_plain`，客户端在某序号下有记录而服务器表在该序号下没有实例，`RHccI.LRespI` 不成立；`lrespi_fails_q` 是 `HSProjNone.lrespi_fails` 的 qview 版本，`inst_at_above` 给出该序号下无实例），于是一致性只能来自 408 例外（`cons_needs_resolves`），而例外的**整包**（`RResolve.Resolves0`、候选对裁掉那条记录后历史的判断、`RResolve.StatOK`、`RResolve.FinalOK`）对每个候选解都不成立时，在 `HCCv1.WF` 下裁决是 `HCCv1.Viol` 而不是 `HCCv1.Gap`（`tail_viol_without_resolves`）。所以例外的**整包**条件是排除违反所必需的。**必需的是这个包，不是我们推出它的前提**：`HFMulti.Framings` 与 `HFMulti.Steady` 只是 `HSResolve.resolves_of_run` 的充分前提，它们本身是否必需仍为 OPEN，而 `HSClose.idle_head_witness` 正是一条 `Framings` 不成立而归属仍成立的运行。`low_status_tail_viol` 把它落到已有见证的那处失败上：前缀里某条响应在状态表里的状态码低于 200，由 `HSPrefix.resolves_unique` 解唯一，一条就否掉所有解，裁决是 `Viol`——而这种状态码在语法上合法（`HSResolve.final_status_needs_range`）。**这是一处已登记的可能误判**：运行侧未证（需要一个会写出低于 200 状态码的服务器），所以还不是已证的误判。

<!-- entry results-main 1347 -->
### HS536–HS542：408 例外的条件，从任意执行推出

见 [`hs-v-c-resolve-v1.md`](hs-v-c-resolve-v1.md)。`theories/HSResolve.v` 把 `HSPrefix.tail_safe` 的五项义务从两条具体运行搬到任意执行上。**`RResolve.Resolves0` 现在从运行推出**（`resolves_of_run`）：服务器读了 `i` 条请求、客户端发得更多、客户端在序号 `i` 上归档的连接级响应是归档里最后也是唯一的一条，则存在服务器自己那 `i` 组的表，使任何按常规方式投影这条运行、并以该表加一条标签为 `None` 的连接级条目为 `ig` 的观察都满足例外的条件。代价明写在前提里：`HFMulti.Framings`（归属，`dom_both_framings_no` 登记 `HSBoth.DomBoth` 不给它，F223 的反例就在这个域里）与 `SORead.STRun`（`HFMulti.Steady`，域同样不给——联合路径不阻止服务器为客户端还没发的请求写一组）。中间两条可单独使用：`prefix_tables` 去掉了 `HSProjSeq.tables_of_run` 里「所有记录都在前 `n` 条请求名下」那条前提（连接级响应破坏的正是它），`prefix_nonempty` 说已完成的请求在归档里必有记录。**`RResolve.StatOK` 的运行侧由 HF 自己的规则给出**：`HFServerConn.Replied` 对 `Idled` 条目只允许一条响应、状态码 408（`idled_is_408`、`statok_from_server`），与客户端无关。**`RResolve.FinalOK` 的运行侧也已证**：`last_record_final` 说一组的最后一条记录承载这一组的终局响应且不是中间响应，但 `Response.interim` 为假不等于状态码 ≥ 200——`final_status` 要三条（`100 ≤ st`、`st ≠ 101`、非中间），而 `final_status_needs_range` 给出见证：3DIGIT 允许 42 这样的状态码（`RSer.st_bytes_ok`），它既不是中间响应也不满足 `FinalOK` 要的 `200 ≤ st`，**HCC v1 的例外在这里预设了语法不保证的东西**。

<!-- entry results-main 1346 -->
### HS531–HS535：两条连接级 408 的见证进入执行域

见 [`hs-v-c-domrun-v1.md`](hs-v-c-domrun-v1.md)。`theories/HSDomRun.v` 把 HS478（零前缀）与 HS516（单请求前缀）两条运行重建为 `HSClose.JPathG` 路径（`after_path`、`idle_path`），路径带着经过的服务器状态表，于是读出更强的归属：两条都在 `HSHccFix.ExecRfc` 里（`after_exec_rfc`、`idle_exec_rfc`），也都在 `HSBoth.DomBoth` 里（`after_dom_both`、`idle_dom_both`），后者正是未决主命题所在的域。**这里的 `HFLimits.RefusalStep` 是平凡情形**：`HFLimits.RefusalEntry` 只约束 `Refused` 条目，而这两条运行只记录 `Took` 与 `Idled`（`refusal_took`、`refusal_idled`），所以它不是「会拒绝的服务器把框定写对了」的证据；`HFLimits.LimitsOk` 同理用的是 `HFLimits.no_limits_ok`。HS-F231 的大部分也在这里：`tag_at` 从服务器自己的日志读标签，`tags_srv` 给出整条日志的标签表，`tags_srv_tagok` 是一般定理——任何以服务器自己的标签为标签的表都满足候选的要求 `HSProjNone.IgTagOk`；`after_ig_tags`、`idle_ig_tags` 说明两条运行的表恰是如此；`after_responses_from_sides` 把状态接回服务器自己那几组响应的 `rsp_status`；`after_views_from_sides` 把两侧视图的结束决定换成各自的 `HSEnd.said_rclose` 与 `HSEnd.got_rclose`，结果与常量视图相同。最后 `dom_both_after`（`i = 1`）与 `dom_both_idle`（`i = 0`）把域、`HSPrefix.tail_safe` 的五项义务与 HCC v1 的裁决写进同一条定理：五项都成立，裁决是 `HCCv1.Safe`，因而不是 `HCCv1.Viol`。

<!-- entry results-main 1345 -->
### HS524–HS530：任意有限前缀之后的连接级 408，一条定理覆盖

见 [`hs-v-c-prefix-v1.md`](hs-v-c-prefix-v1.md)。`theories/HSPrefix.v` 把 HS478（零长度前缀）与 HS521（单请求前缀）变成同一条定理的两个实例。**路线上的限制先记下来**（评审第四节）：正常连接的投影契约 `HSBoth.ProjObs` 不能套到含连接级 408 的观察上——连接级响应在 `ig` 里是 `None` 而客户端把它记在下一个请求名下，于是末尾序号上 `inst_at = []` 而 `recs_at = [s]`，契约的最后一条必然不成立，尽管 HCC v1 可以把这份观察判为安全。所以这一批全部走 `RResolve.Resolves0` 的消解规则。`tail_safe`：设 `s` 是观察里唯一的连接级响应（`OneTail`）且被 `Resolves0` 在序号 i 上消解，则 `HCCv1.Safe` **等价于**两端视图那七项条件；前缀只通过三处进入——`RHccI.HCCI qok (strip o c)`、状态表一侧（`RResolve.StatOK`、`RResolve.FinalOK` 与「更早请求的最后一条响应状态已知」）、以及 `Resolves0` 自己的最后两项（`tail_prefix_match`、`tail_resolved_empty`）——**没有一项数前缀长度或看前缀内容**。`resolves_unique` 说明连接级响应只有一条时 `Resolves0` 的解唯一，于是完整性那条对所有解的全称检查由它即可。`FinalOK` 与 `FinalKnown` 分开收（一致性要前者，完整性要后半），`tail_safe_known` 是合并版本。`tail_noviol` 把两种裁决分开：排除违反只要 `Resolves0`、`HCCI qok (strip o c)`、`StatOK`、`FinalOK` 与视图一致，**不要任何完整性条件**。`idle_tail_iff`、`after_tail_iff` 是两条见证的实例，证明体除引理名外完全相同。投影一侧新增 `hcci_snoc_none`：读方从未读到、也没有响应的请求可以扩展任何已判定的观察。

<!-- entry results-main 1344 -->
### HS521–HS523：一次完整交换之后的连接级 408，例外第一次不是空满足

见 [`hs-v-c-after-v1.md`](hs-v-c-after-v1.md)。到本轮为止，HS 判过的每条运行都只带一条请求，所以 HCC v1 的 408 例外（`RResolve.Resolves0`）虽然一直被满足，却一直是**空满足**：它在 `i = 0` 上生效，「此前每条请求都已答复、其每条响应客户端都已取走」这组条件没有任何东西要检查。`theories/HSAfter.v` 给出第一条有东西要检查的运行：`after_run` 是 15 步的 `SORead.STRun`，前 8 步完成一次 GET／200 交换并在序号 0 归档，第 9、10 步客户端再发一条请求并写到线上而服务器始终没读它，第 11–13 步服务器以连接级 408 结束，第 14、15 步客户端收下并在**序号 1** 上归档。标注 `l_after` 是运行自己的记录事件表（F219 的口径），`HSProjRead.ic_ev l_after = [(0, (0, 41)); (1, (41, 94))]` 两条区间都由 `SORead.jlab` 从客户端自己的位置算出。于是 `after_resolves` 在 `i = 1` 上给出例外的全部条件，其中 `forall j < 1` 那一项真的要检查（请求 0 的实例表非空，且客户端取走的正是那一条）；`after_strip` 之后剩下的历史不是空的（一条请求配一条响应，再加一条没有响应的请求）；`RResolve.FinalOK` 与 `RResolve.StatOK` 第一次在非空状态表上检查。判定是 `HCCv1.Safe`（`after_wf`、`after_complete`、`after_cons`、`after_safe`、`after_hcc1_safe`），其中 `RResp5.EndWF` 第一次有两条响应可比：连接结束的决定必须落在最后一条上，200 的 `rclose` 是 `Some false`、408 的是 `Some true`，两者都由各自的数据算出。

<!-- entry results-main 1343 -->
### HS516–HS520：整改、「域推不出 `Framings`」，以及真正的双方 SHOULD 域

见 [`hs-v-c-fix-v1.md`](hs-v-c-fix-v1.md)。`theories/HSBoth.v` 做三件事。**一、前提不可得（HS-F223）**：`HSClose.idle_head_witness` 是一条两端都在 `Should`、客户端不漂移、服务器走拒绝路径、满足 `HFLimits.CloseOn408` 且限制合理的运行，而它上面 `HFMulti.Framings` 不成立（服务器还没读到那条 HEAD 请求）；`dom_should_not_framings`、`dom_keep_not_framings` 是见证形式，`dom_should_framings_no`、`dom_keep_framings_no` 是全称否定形式。所以不该再尝试从冻结域推出 `Framings`，剩余义务是直接处理前提失败的运行。**二、正常连接的忠实版本（HS-F225）**：`ProjObs` 把 HS490 的投影契约写成谓词（写方请求及其视图、读方读到的请求、无部分读取、客户端记录来自运行自身的标注、每个请求名下的实例表恰为其记录），`hcci_transfer` 指出候选只通过 `RHccI.inst_at` 读 `ig`，于是 `normal_proj_hcci` 给出：正常连接的**每一份**满足契约的观察都满足 `RHccI.HCCI`，与响应实例的排列无关。`normal_proj_noviol` 由此给出判定，`normal_proj_viol_views` 把剩余口子说死：正常连接上若真有违反，只能是两端对某条响应自身视图的分歧，不可能是通信历史本身对不上。**三、双方 SHOULD 域（HS-F227）**：`DomBoth` ＝ `HSHccFix.ExecRfc` ＋ 两端都在 `Should`，不含 `HFLimits.CloseOn408`，也不对客户端步骤加协议以外的条件；`dom_should_both` 说明冻结域（客户端也在 `Should` 时）落在其中，`dom_both_nonvacuous` 给非空性，`dom_both_safe_no`、`dom_both_no_safe_universal` 用 `OPTIONS *` 的连接级 408 判定「全部 Safe」为 **NO**、「存在 Gap」为 **YES**，`cross_not_both` 说明 HS274 的见证进不了这个域（它的客户端只在 `Must`），所以「全部非 Viol」在这里仍是 **OPEN**。

判定表现在是五行：

| 执行域 | 全部 Safe | 全部非 Viol | 存在 Gap |
| --- | --- | --- | --- |
| `HSHccFix.ExecBase` | NO | NO | YES |
| `HSHccFix.ExecRfc` | NO | NO | YES |
| `HSHccFix.ExecPolicy` | NO | NO | YES |
| `HSBoth.DomBoth`（双方 SHOULD，无额外策略） | NO | OPEN | YES |
| `HSFixed.DomShould`（冻结域） | NO | OPEN | YES |

<!-- entry results-main 1342 -->
### HS511–HS515：冻结 SHOULD 域上两级归属的前提与范围

见 [`hs-v-c-should-v1.md`](hs-v-c-should-v1.md)。`theories/HSShould.v` 做的是那唯一空格的正面一半。`HSFixed.DomKeep` 对客户端只要求不漂移，但在 `HFClientConn.KStep` 的十个构造子上，唯一可能丢掉未记录输入的步骤是 `K_extra`，而它的结果状态恰好是 `HSIdle.Drifts` 的形状，所以域拿到的其实是「每步都保留」：`dom_keep_jrunk` 顺着 `HSJudge.dom_keep_jrund` 与 `HSIdle.jrunk_jrund_iff` 把路径变成 `HSIdle.JRunK`。**序号一级的归属不是本轮的新结果**（HS-F222）：`HSJudge.dom_keep_framings_strict`、`HSJudge.dom_should_framings_strict` 早已给出同一条带 `HFMulti.Framings` 前提的定理，本轮只是调用它们；没有前提的 `DomKeep → StrictAttrib`、`DomShould → StrictAttrib` 仍是 OPEN。本轮真正新增的是**区间一级** `dom_keep_rv`（`DomKeep` ＋ `Framings` ＋客户端仍在读 ⟹ 存在标注使 `SOResp.InstAttribRV` 成立：序号 i 名下的记录就是第 i 组的那些响应，按组内位置一条条对上），其适用范围按 `SOResp.InstAttribRV` 自己的量化读（HS-F224）：只覆盖客户端已经越过的序号（`HFClientConn.c_owner`），当前序号上的部分归档、客户端已关闭、两端分帧不一致都不在其内。`dom_should_noviol_normal` 把 HS-V-B 的主定理接到域上，但它断言的是「存在一份安全观察」，不是「任何投影都不违反」——忠实版本见 HS516–HS520 的 `HSBoth.normal_proj_hcci`。`cross_not_keeps` 确认 HS274 的见证确实被该域排除。

<!-- entry results-main 1341 -->
### HS506–HS510：四层域上的十二格判定，只剩一格

见 [`hs-v-c-layers-v1.md`](hs-v-c-layers-v1.md)。`theories/HSLayers.v` 把两条见证放进更窄的层里。**HS274 的违反运行满足服务器侧的全部义务**：`cross_path` 把它重建成客户端用 `HSClose.AnyStep`、服务器用 `HSClose.BothStep RefusalStep CloseOn408` 的一条路径（服务器唯一的日志项是 `Idled`，`HFLimits.RefusalEntry` 对它恒真；`HFLimits.CloseOn408` 只约束写入 `Refused` 408 的步骤，这条运行里一条都没有，所以空成立），于是 `cross_policy`、`cross_rfc` 成立，`exec_rfc_noviol_no` 在同一个运行上给出 `ExecRfc`、`ExecPolicy` 与投影的 `HCCv1.Viol`——**遵守 RFC 的拒绝义务、再加上「408 就关连接」这条额外策略，都不排除违反**。那条运行真正需要的是客户端把只读到一半的响应丢掉，`cross_drifts` 证明那一步正是 `HSIdle.Drifts`，也就是 SHOULD 域的 `HSClose.NoDriftStep` 唯一禁止的那种步骤：**排除这条违反的条件在客户端，不在服务器**。**间隙运行则落在冻结的 SHOULD 域里**：`opts_path`、`opts_keep`、`opts_should` 给出 `HSFixed.DomKeep` 与 `DomShould` 的路径，`dom_should_safe_no` 与 `policy_safe_no` 由此判定 `DomShould`、`ExecPolicy`、`ExecRfc` 的「全部 Safe」都是 NO、「存在 Gap」都是 YES。这一格不触动 HS-IV 的冻结结论——那是请求方向的 `SDCore.ChainSmuggling`，这里是 HCC v1 的完整性要求做不出 `OPTIONS *` 的目标身份。四层十二格里**只剩 `DomShould → forall e, ~ Viol(pi(e))` 一格**，那正是 HS520 的问题。

<!-- entry results-main 1340 -->
### HS-F219：三条特殊运行的记录区间改由运行自身给出，`ExecBase → ~ Viol` 判为 NO

见 [`hs-v-c-events-v1.md`](hs-v-c-events-v1.md)。`theories/HSEvent.v`（21 条）把 HS478、HS480／HS500 与 HS274 三条连接级回归按 SD-II-O 的标注运行重建：空闲 408 与 `OPTIONS *` 的 408 用 `SORead.STRun`（`idle_strun`、`opts_strun`），HS274 的交叉运行用 `SOFour.JTr`（`cross_trace`）——后者必须用 `SOFour.JTr`，因为服务器在客户端还没发出请求时就写出了 408，`SORead.STRun` 要求的「回答数不超过请求数」在那一步不成立。标签 `SORead.jlab` 取客户端在归档那一步前后的消费位置 `SORead.cpos`，于是 `HSProjRead.ic_ev` 给出的区间就是运行自己的（`opts_ic_ev`、`cross_ic_ev`、`opts_cpos`、`cross_cpos`）。`cross_recs_lax` 证明 `SOResp.l_lax` 这份手写记录表正是这条运行产生的，于是 `cross_inst_v_ev` 与 `cross_not_r_ev` 成立于运行自身的记录。客户端的连接结束标志同样取自它自己的读取（`cross_end_from_read`：读成 `CKeep`，因此 `HSEnd.got_rclose` 为 `false`，而服务器那边 `HSEnd.said_rclose` 为 `true`），`cross_viol_gen` 把 `HSSafe6.cross_viol` 按读方的结束标志一般化，`cross_viol_faithful` 用两端各自的值重新给出违反。由此 `forall e in ExecBase, ~ Viol(pi(e))` 从 OPEN 改判 **NO**（`exec_base_noviol_no_ev`）。**这条改判要连前提一起读**：那条运行的客户端不遵守 SHOULD（`HSDomains.cross_not_should`），所以它说的是基础执行域不排除违反，而不是 HTTP/1.1 的推荐行为允许请求走私；HS-IV 冻结域上 SD 1.0 的 YES 不变。

<!-- entry results-main 1339 -->
### HS501–HS505：执行域上的第一批正式判定——三条 NO

见 [`hs-v-c-domains-v1.md`](hs-v-c-domains-v1.md)。`theories/HSDomains.v` 把 HS500 与 HS479 的两条见证放进 HS452 的三层域里：`opts_rfc` 把 `OPTIONS *` 那条运行重建为带 `HFLimits.RefusalStep` 的路径（服务器只写入 `Idled` 记录，而 `RefusalEntry` 对它恒真），于是它在 `ExecRfc` 内，因而也在 `ExecBase` 内；`cross_base` 给出 HS274 的运行在 `ExecBase` 内，`cross_not_should` 指出它的客户端不遵守 SHOULD。判定因此是：`forall e in ExecBase, Safe` **NO**（`exec_base_safe_no`，被 `Gap` 打掉；`exec_base_no_safe_universal` 把它加强为全称否定——任何写方视图取自客户端自己请求的观察都不可能 `Safe`，与区间怎么提取无关）、`forall e in ExecRfc, Safe` **NO**（`exec_rfc_safe_no`，满足 RFC 义务并不恢复判定）；`forall e in ExecBase, ~ Viol` 有定理在手（`exec_base_noviol_no`，HS274 的运行被判 `Viol`），但那条投影的 `ic` 区间仍手工填写（F219），所以域级登记仍记 OPEN。`ExecRfc` 能否排除 `Viol`、SHOULD 域与策略域上的判定仍 OPEN，两域的 `exists e, Gap` 则都是 YES。F221 的精确分类也在这里：`oq_target_unsupported` 说明这是**候选把该请求目标形式排除在外**（`TUnsupported`），不是运行证据不足（`oq_not_noauth`），正常见证的请求则是 `gq_target_ident`。两种否定要分开读：前两条是候选覆盖范围的事实（星号形式的目标做不出身份），第三条是两个组件对同一段字节给出互相矛盾的通信历史。

<!-- entry results-main 1338 -->
### HS500：HF 自己的一条运行被判「间隙」，HS480 由 OPEN 转 YES

见 [`hs-v-c-gap-v1.md`](hs-v-c-gap-v1.md)。`theories/HSGap.v` 补上评审 F218 指出的缺口：此前只有观察层的 `HSSafe6.idle_gap_views`，没有一条 HF 可达的 `Gap` 运行。运行就是 HF 自己的空闲 408（在 HS 这边按同样的步骤重建），只改一处——客户端问的是 `OPTIONS *`。HF 照常收发它（`opts_idle_run`，终态与空闲 408 那条运行逐项相同），但星号形式不在 `SNTarget.supported` 之列，于是目标类别是 `TUnsupported`（`oq_target_undet`），请求视图不完整。`opts_gap_run`：这条运行的投影被 HCC v1 判 `Gap`——良构与一致都成立，只有完整性不成立；`opts_gap_not_safe`：由 `HCCv1.verdicts_disjoint`，它既不是 `Safe` 也不是 `Viol`。观察的形状与 HS478 给空闲 408 建的那一份完全一样，区间、响应、记录都取自运行本身，只有请求不同。

<!-- entry results-main 1337 -->
### HS496–HS499：观察覆盖了什么，标签从哪来，`FullRead` 能推出多少

见 [`hs-v-c-cover-v1.md`](hs-v-c-cover-v1.md)。`theories/HSCover.v` 对 F216 的五问逐条作答：`AllTook s n`（覆盖长度以内每条日志都是完整读取）之下，读取表不漏（`all_took_ir`）、连接级与拒绝响应不混入（`all_took_not_idled`、`all_took_not_refused`）、`HSProjJoin.ig_of gs 0` 的标签恰是 `0 … length gs - 1` 因而每个标签都有真实的 `Took` 来源（`ig_of_tag_range`、`gs_tag_ok`，即 F216 要的 `HSProjNone.IgTagOk` 导出）；`s_pre s = []` 与 `c_left k = []` 则推不出来（HF 的不变量允许 `s_pre` 非空而服务器处于 `Halted`），因此写进 `Covered` 作为条件，并给出它们的用处（`covered_no_open`、`covered_iw_in_out`）。`covered_projection` 把 HS490 的投影与这三项保证并列导出。`theories/HSFull.v` 处理 F217：条数那一半直接证出（`full_read_counts`），内容那一半不可能从 `HFDuplex.SentAs` 得到（`sentas_not_bodies`，HF 自己的 414／200 见证），能够消除它的前提是 `rsp_sim`（`SimRead`、`full_read_from_sim`）。

<!-- entry results-main 1336 -->
### HS494–HS495：连接结束标志取自两侧各自的执行

见 [`hs-v-c-end-v1.md`](hs-v-c-end-v1.md)。按 SD-II 对 `rclose` 的冻结解释——写方的值是「它自己决定关闭且这是它的最后一条响应」（`RResp5.EndWF` 绑定），读方的值是它自己对「这条响应之后连接结束」的认识，两侧一致只来自 `RResp5.rokc` 的 `RHop4.agree eq`——`theories/HSEnd.v` 把这个值从两侧各自的状态里取出来：`said_rclose` 用 `s_write`（`WLast`／`WShut`／`WGone` 为关闭）与「是最后一组」，`got_rclose` 用 `c_mode`（`MClosed`）与「是最后归档的一条」。`said_endwf_shape` 对上 `EndWF` 要的双条件形状。`normal_end_agree`：服务器未关闭且客户端仍在读时两侧都给 `false`，于是 `rokc` 成立（`rclose_same`）。`rclose_diff`：取值不同则 `rokc` 不可能成立。

<!-- entry results-main 1335 -->
### HS491–HS493：请求正文起点取自两侧各自的执行

见 [`hs-v-c-qs-v1.md`](hs-v-c-qs-v1.md)。`theories/HSQstart.v` 把 F214 指出的外部参数换掉：`HeadStart p x n` 说「在 `p` 下解析 `x`，头部占前 `n` 个八位组」，它在同一段字节上唯一（`head_start_one`）、在 `strict` 与 `lenient_req` 下相同（`head_start_sl`）、后续字节不改变它（`head_start_more`）。`SentStart k i n` 读自客户端自己写出的那段（`HSJoint.WriteSpan` 里的 `HFOctets.ReqOctets`），`TookStart d s i n` 读自服务器自己收到的那段（`HSJoint.ReadSpan` 里的 `Spec.Req`），两者在运行上都存在且唯一（`sent_start_exists`、`sent_start_det`、`took_start_exists`、`took_start_det`）。主定理 `start_agree`：联合运行上两个数相等——桥是 `HSJoint.conn_span_match`（区间重合）、`HFOctets.req_octets` 与 `HSSpec.app_split_len`（两次切分对齐），再用 `head_start_more` 与 `head_start_sl` 消掉 profile 的差别。`start_views` 把它接回候选：`RField5.qok` 的 `agree eq (qs …)` 现在来自这条定理，不再来自两侧共用的函数。

<!-- entry results-main 1334 -->
### HS-V-B 评审后的判定登记：各执行域分开记

见 [`hs-v-b-reg-v1.md`](hs-v-b-reg-v1.md) 与 [`hs-v-b-wire-v1.md`](hs-v-b-wire-v1.md)。`Normal` 上的现有观察存在性安全定理是 **YES**（`HSSafe4.run_normal_safe`，参数化请求视图、所列条件下的已覆盖响应组，非空见证 `HSSafe5.one_normal`、`HSSafe5.two_normal`）；`Normal` 上完整忠实投影的安全定理待 F214–F217（HS491–HS499）；全部 `ExecBase` 是否安全**有否定候选**——`HSSafe6.hs274_hcc1_viol` 给出一条 HF 运行被判 `Viol`，而 `Safe` 与 `Viol` 互斥，只待核实该运行投影的忠实性与域成员资格（HS502–HS503）；`ExecRfc`、双方遵守 SHOULD、额外部署策略三域仍 OPEN。两条全称命题分开记：`forall e in D, Safe` 回答能否保证完整通信一致性，`forall e in D, ~ Viol` 回答能否排除候选所识别的违反，因为 `~Safe` 推不出 `Viol`，一条 `Gap` 运行只打掉前者（HS505）。

<!-- entry results-main 1333 -->
### HS478–HS480：三组回归在 HCC v1 上，接到 HF 的执行

见 [`hs-v-b-reg-v1.md`](hs-v-b-reg-v1.md)。`idle_hcc1_safe`：`HFMultiEx.idle_crosses`（服务器没读出请求就答 408，客户端把它归档在自己的请求下）在 HCC v1 下判 `Safe`，走 `RResolve.Resolves0` 的 408 例外分支；写方对这条响应的视图不带方法，因为服务器从来没读到过方法。`hs274_hcc1_viol`：HS274 的运行（客户端把从 408 正文里读出的 200 归档在请求 0 下）判 `Viol`，因为客户端记下的区间落在那条响应的内部，与响应自己的区间不同。`idle_gap_views` 与 `undet_not_complete`：目标身份不可确定时判 `Gap`——良构与一致都成立，只有完整性不成立；这个前提因此只加在 `Safe` 一侧。按评审 F218，这一条只是观察层的定理，**HF 自身的可达 `Gap` 运行见证尚未交付，HS480 保持 OPEN**；按 SD-II 对 `rclose` 的冻结解释，写方的 `rclose` 是「发送方决定关闭且这是最后一条响应」、读方的是读方自己的认识，两侧一致是要证的结论：HS478 的运行两侧都用 `CClose`，传 `true true` 忠实；HS274 的运行服务器用 `CClose` 而客户端归档用 `CKeep`，忠实的读方值是 `false`，于是 `RResp5.rokc` 另外失败一次——该运行因两条独立理由判 `Viol`（补成忠实取值是 HS494–HS495）。按 F219，前两条回归的 `ic` 区间是手工填写的，HS274 那条运行上的请求也只是已登记（`c_out = []`、`c_left = gu`），尚未实际输出到连接上。

<!-- entry results-main 1332 -->
### HS476–HS477：HS490 的域非空，见证绑定完整观察

见 [`hs-v-b-wit-v1.md`](hs-v-b-wit-v1.md)。`one_normal` 与 `two_normal` 在 HS464 用过的两条具体运行上验完 `HSSafe4.Normal` 的每一项——单次交换与双请求流水线——`one_safe_v1`、`two_safe_v1` 由此给出 HCC v1 的 `Safe` 判定，于是 HS490 的主定理不是空真的。每一项都在具体状态上算过：响应的分帧判定给出边界、客户端的归档与服务器写出的响应逐条相同、请求的值正规性与目标身份从请求本身算出。同时按 F211 把 HS490 的结论加强为绑定完整观察：`ip` 是 `None`，`ic` 是客户端自己的记录事件，写方在每个请求上的实例恰好是那些记录。

<!-- entry results-main 1331 -->
### HS490：正常连接上，HCC v1 判协议执行安全

见 [`hs-v-b-wire-v1.md`](hs-v-b-wire-v1.md)。`run_hcc1_safe` 与 `run_normal_safe` 把前六轮的四块接成一条定理：在 HS485–HS486 那一类运行上，再加上 `Normal` 收齐的域条件（每条响应的分帧判定给出内容边界、客户端拿到内容的全部、值正规、目标身份确定），HCC v1 判这份观察 `Safe`，而投影逐条取自实际事件——写方视图取客户端实际发出的请求，读方视图取服务器实际读出的请求，两张响应表分别取服务器决定的响应与客户端记下的响应，两表相等是证出来的。按评审 F214–F216，结论要照字面读作**参数化请求视图上、满足所列条件的已覆盖响应组观察安全**：内容起点 `qs` 与连接结束标志 `rend` 都还是两侧共用的参数，`Normal` 也没有要求 `c_left k = []`、`s_pre s = []` 或请求读取表无遗漏。接线的三件事是：区间的标号与组对上（`conn_projection_gs` 加 `tag_unique`）、两侧请求的方法相等（`HFConn.conn_requests` 的 `SpRun.req_sim`）、每组的 `Forall2` 加内容完整变成两表相等（`HSRok.sent_rv_eq` 加 `HSAsm.gtable_ext`）。这是 HS-V 第一条在 HF 执行上给出 HCC v1 安全判定的定理，不再是归约或等价式；它覆盖的域与忠实性限制见 HS491–HS498。

<!-- entry results-main 1330 -->
### HS490（装配，第三部分）：表给定时判安全，组数据沿运行读出

见 [`hs-v-b-safe-v1.md`](hs-v-b-safe-v1.md)。`safe_from_tables`：观察良构、不记部分读取、每条响应都为某个请求生成、候选在请求视图上的判断成立、区间依次排开、请求视图完整，加上运行给出的两张视图表满足那几条关于自身数据的条件，HCC v1 就判这条连接 `Safe`——`HSHcc1.one_safe` 的十四项在表给定时全部消除。另一半是把表的输入沿运行读出来：`dat_of` 取投影自己的组、客户端第 `j` 个请求的方法、服务器为它决定的响应，`datr_of` 取同样的区间与方法加客户端自己记下的响应，`group_data` 给出每组「响应条数等于区间条数、至少一条、两侧按位置两两 `HFDuplex.SentAs`」（最后一条来自 `HFMulti.conn_responses`）。剩下的只有把两者接上的簿记。

<!-- entry results-main 1329 -->
### HS490（装配，第二部分）：按组造表

见 [`hs-v-b-asm-v1.md`](hs-v-b-asm-v1.md)。一条连接的区间按组来，`gtable` 就是按组的走法。本轮的新结果是**区间互不相同**：HCC v1 要表是区间的函数，而 `seq_nodup` 说明 `RHccI.Seq`（依次排开且非空）蕴含 `NoDup`，于是表是函数与值无关（`tag_unique`、`gtable_fun`）。其余：区间正是各组区间顺次接起来（`gtable_spans`）、表项是某组的区间与该组某条响应的视图加该组请求的方法（`one_group_in`、`gtable_meth`）、视图在分帧判定给出边界处完整（`gtable_full`）、区间与写方实例一一覆盖（`gtable_within`、`gtable_onto`）、结束决定只落在最后一组的最后一个区间（`gtable_close`）。两个组件对每条响应持有同一个视图时，两张表是同一个列表（`gtable_ext`），于是 `RResp5.Agree rokc` 由函数性加自反性得到（`gtable_agree`）。

<!-- entry results-main 1328 -->
### HS490（装配，第一部分）：两侧何时相符，表是什么形状

见 [`hs-v-b-rok-v1.md`](hs-v-b-rok-v1.md)。HF 在服务器的决定与客户端的记录之间给的是 `HFDuplex.SentAs`，HS475 已证这只到 `RResp5.rfwdc`。本轮划清界线：客户端拿到的内容完整时两侧是同一个视图（`sent_rv_eq`、`sent_rokc`，分帧判定对 SP 连续串不敏感，`sentas_kind` 经 `HFGiven.coded_kind_sim`）；只拿到开头时唯一可能不同的是按计数分帧的内容边界（`sentas_bnd_nolen`、`sent_rokc_nolen`），状态、方法、角色在任何情形下都相符。另一半是表的形状：`vtab` 按顺序走区间，取那条响应的视图与它所回答请求的方法，结束决定落在最后一个区间（`vtab_close`），并证出表是区间的函数（`vtab_fun`）、区间正是给定的那些（`vtab_spans`）、视图在分帧判定给出边界处完整（`vtab_full`）、方法就是给定的方法（`vtab_meth`）。`vtab` 不知道运行的任何事。

<!-- entry results-main 1327 -->
### HS487–HS489：正常单连接执行上，HCC v1 只剩响应一侧

见 [`hs-v-b-one-v1.md`](hs-v-b-one-v1.md)。`HSHcc1.one_safe` 把 HCC v1 对一条 HF 连接的要求列成十四个合取项；本轮把所有关于请求的项证掉。HS485–HS486 的表沿值上的映射搬到视图类型（`vobs`、`vhist`），良构性与判断的写方一半只看区间，直接搬过去（`vobs_obswf`、`vobs_compatwi`）；值唯一起作用的 `RHccI.CompatRI` 由 HS483–HS484 的「两侧同一条请求」接上（`SameReqs`、`vobs_compatri`、`hcci_qviews`、`samereqs_qn`、`samereqs_nosp`）；每条响应都为某个请求生成时（`NoLoose`，来自 `HSProjSeq.ig_no_none`）状态义务全部落空，请求视图的完整性由目标身份确定给出（`views_qfull`，用 HS474 的 `qv_full`）。结论是等价式而非安全结论：`normal_safe`、`normal_safe_targets`、`run_one`、`run_one_targets` 说的是判定只取决于 `ConnWF`、`EndWF`、`ConnFull`、`Agree` 这四项响应视图义务。

<!-- entry results-main 1326 -->
### HS483–HS484：受限域上的请求语义一致性

见 [`hs-v-b-qrun-v1.md`](hs-v-b-qrun-v1.md)。在任何带请求投影的联合运行上，服务器第 `j` 位读到的请求与客户端第 `j` 位写出的请求是同一条：两侧的值都无 SP 连续串时相等（`run_req_eq`），视图因此相同（`run_qview_eq`）、`RField5.qok` 成立（`run_qok`、`run_qok_all`）；若客户端的请求里根本没有 SP，则对服务器一侧不必有任何假设（`run_req_eq_nosp`、`run_qok_nosp`，经 `SpRun.sq_eq_nosp`）。单侧正规不足以定死另一侧，这一点本轮查明。条件的来源是 HF 自己的保证 `SpRun.req_sim` 只等同到 SP 连续串，消除它所需的确切命题已写在报告第四问里，候选未作任何修改。

<!-- entry results-main 1325 -->
### HS481–HS482：每个区间都落在实际上了线的字节之内（F209）

见 [`hs-v-b-out-v1.md`](hs-v-b-out-v1.md)。`HSProjReq.qspan` 切的是已写出加未发送的字节，所以区间可能伸到服务器读不到的位置（`HSProjFix.qspan_past_out`）。SD-II 答复 F209 时把「每个区间必须落在 `c_out` 内」交给了投影方。本轮：读方一侧无条件成立（`ir_in_out`、`ir_table_in_out`），因为读取区间是从 `s_all s` 切出的，而它在任何联合运行上都是 `c_out k` 的前缀（`HFConn.conn_ends`）；写方一侧一般只能界到「已写出加未发送」（`iw_in_written`），在已决定的都已发送的运行上（`c_left k = []`）落在 `c_out` 之内（`iw_in_out`、`iw_table_in_out`、`req_intervals_in_out`）。差额被界定而不是消除。

<!-- entry results-main 1324 -->
### HS485–HS486：两侧的表各自良构，F208 闭合

见 [`hs-v-b-seq-v1.md`](hs-v-b-seq-v1.md)。**读方**：客户端自己的记录表满足 `RHccI.ObsWF` 对读方的要求（`ic_ev_seq`）——不重叠这一条对运行归纳证明，因为记录是以该步前后的已消费位置记下的（`SORead.jlab`）而已消费位置从不后退（`SORead.kstep_cpos`，给出 `ic_ev_excl`），非空来自 `SORead.RecOK`（`ic_ev_nonempty`）。**写方**：一条运行的各组首尾相接（`respspan_zero`、`respspan_chain`，经 `HFMulti.gtexts_unique`），据此造出带 `chained` 的组数据（`gs_build`），`HSProjJoin.ig_of` 的区间因此也是 `RHccI.Seq`（`ig_of_excl`、`ig_of_nonempty`、`ig_of_within`、`chunks_positive`），且表里只有请求级实例、标号都在已完成的范围内（`ig_no_none`、`ig_tags`）。**连接一级**：在与 HS463 相同的执行条件下，存在一个观察，写方表来自服务器自己的组、读方表来自客户端自己的读取事件、两者在每个实例上相等，`RHccI.ObsWF`、`RHccI.Known`、`RHccI.HCCI` 全部成立，候选判安全（`tables_of_run`、`conn_projection_ev`、`conn_projection_ev_safe`）。**F208 由此闭合**：两表的相等是定理，不是定义。

<!-- entry results-main 1323 -->
### HS475：响应视图接到冻结的 HCC v1

见 [`hs-v-b-rview-v1.md`](hs-v-b-rview-v1.md)。`RResp5.rview` 的五个分量由 `rv_of` 从 HF 自己掌握的东西建出：状态码与角色取自响应本身，方法取自它所答复的请求（`rv_meth_qv` 与 HS474 的 `HSQview.qv_of` 对接，消除 `RResp5.ConnWF` 的方法项），结束标志只落在服务器端决定所针对的那一条上（`rv_close_last`），内容边界取自 HF 自己的分帧判定 `HFOctets.rsp_kind` 而不是另立一套——无正文为 `NoBody`、无 Transfer-Encoding 也无 Content-Length 为 `ToClose`、只有 Content-Length 为 `Len` 且长度取实际正文（`rv_bnd_nobody`、`rv_bnd_close`、`rv_bnd_len`），由此临时响应的边界必为 `NoBody`（`rv_interim_nobody`，经 `interim_no_body` 与 `interim_not_tunnel`）。边界可表示时视图完整（`rv_full`）。**差额**：HF 的 `HFDuplex.SentAs`（决定好的响应与已写出的那一段）给出状态码、方法与角色即 `RResp5.rfwdc`（`sent_rfwdc`），但不给 `RResp5.rokc`——按计数定界时边界是实际字节数，所以两者是同一区间上的两个视图（`sent_not_rokc`）。这正是「不能把 `s_said` 当成已写出字节」这条规矩的形式化内容。

<!-- entry results-main 1322 -->
### HS473：单连接的 HF 执行进入 HCC v1 的观察类型

见 [`hs-v-b-enter-v1.md`](hs-v-b-enter-v1.md)。`HCCv1.Observation` 是一个代理的类型：若干客户端连接、一条上游连接、各组件决定的状态码与各自对每条响应的视图。HF 的一次运行只有一条连接，本轮把装配固定为 `one`（连接进上游槽位，代理槽位全空），并把候选的三项条件在这条连接上**等价地**归约成一张清单：`HCCv1.WF` 等价于六项（`one_wf`：`RHccI.XObsWF`、`RHop5.FunR`、`RResp5.ConnWF`、`RResp5.EndWF`、`RResp5.IpOK`、`StatOne`），`HCCv1.Complete` 等价于六项（`one_complete`），`HCCv1.Consistent` 等价于两项（`one_cons`：`RHop5.HCCIxR` 与 `RResp5.Agree`），四个判定随之归约（`one_safe`、`one_viol`、`one_gap`、`one_ill`）。等价而非蕴含，所以这张清单不漏也不多。由构造消除的是代理相关的全部义务（客户端连接表、转发表、代理自己的 Expect 因而 `HCCv1.ExpectTie` 成立、上游状态表、`RResp5.RelayV`）以及 `HCCv1.StatWF` 三项里的两项。本轮不判定任何执行；值类型从 `Spec.request` 换成 `RField5.qview`、从区间换成 `RResp5.rview` 是 HS474 与 HS475。

<!-- entry results-main 1321 -->
### HS471–HS472：切分由执行定死，两侧的表在每组上相等

见 [`hs-v-b-join-v1.md`](hs-v-b-join-v1.md)。HS470 只证到「存在一种切分」。**HS471**：同一段已写出的组文本对同一组响应只有一种按响应的切法（`chunks_unique`，对 `HFDuplex.Wrote` 的三支归纳，临时响应那一支先用 `byclose_not_interim` 排掉关闭定界，再用 `HFMulti.rsp_text_unique` 逐段消去），所以一组的区间不是投影的选择，执行把它定死了（`group_spans_unique`）。**HS472**：写出这一侧的实例表改为由组数据本身构造——每组贡献自己文本按响应切开的区间并标上该组序号（`ig_of`，取出与越界为空由 `inst_at_ig_of`、`inst_at_ig_of_lt`、`inst_at_ig_of_ge` 给出），组数据由 `groups_data` 对组数归纳造出；在同一条运行上，每一个已完成的组里，客户端自己读取事件给的记录表与这张表是同一张（`ev_meets_ig`），两侧没有一侧由另一侧构造。不走 `HSProjIg.IgSpec` 的原因是它对组内区间不说首尾相接，取不出「第 j 组的区间就是该组文本的切分」。连接一级仍用 HS459 的表与 `HSProjConn.ic_of`，改写是 HS473。

<!-- entry results-main 1320 -->
### HS468–HS470：客户端的区间由客户端自己给出（F208）

见 [`hs-v-b-read-v1.md`](hs-v-b-read-v1.md)。F208 是评审定的最高优先级。HS463 的 `HSProjConn.ic_of` 只接受 `ig` 作为输入，读取这一侧根本没有进入过输入。本轮改用仓库已有的事件模型：`SORead.cpos` 是客户端已消费的字节数，`SORead.jlab` 记下每一步新增记录所属的请求与该步前后的 `cpos`，也就是这次读取实际消费的区间，`SORead.STRun` 与 `HFMulti.Steady` 等价。`ic_ev` 把事件表变成观察的 `ic`（`ic_ev_recs`、`ic_ev_labels`、`ic_ev_count`）。**HS469**：只用客户端的事件就证明了 HS463 原先从服务器那一侧拿来的性质——每个请求名下的记录条数等于该组响应数、每段区间非空、后一段不早于前一段结束、区间落在已收字节之内（`ic_ev_spec`，依据 `SOResp.inst_attrib_rv`）。**HS470**：在同一条完成的组上，这些区间正好是该组文本按响应切开的区间，起点是组的起点、终点是组的终点（`ic_meets_group`）；关键一步是 `SOResp.Piece` 的第 `n` 块就是 `HSProjResp.wrote_chunks` 的第 `n` 段（`piece_chunks`，靠 `HFMulti.rsp_text_unique` 逐段消去，中间响应不可能以关闭定界——`byclose_not_interim`），两侧的 `v0` 与 `w` 由 `HFMulti.gtexts_unique`、`HFMulti.wrote_unique` 对齐。接到 HS459 的 `ig` 还差切分唯一性，归 HS471–HS472。

<!-- entry results-main 1319 -->
### HS474：请求视图接到冻结的 HCC v1

见 [`hs-v-b-qview-v1.md`](hs-v-b-qview-v1.md)。用户批准把 HS 的目标改为 `∀e∈𝓔_HF, Safe_HCCv1(α(e))` 后，本轮把请求这一侧换成 `theories/HCCv1.v` 固定的实例：视图是 `RField5.qview`，连接内一致是 `RField5.qok`，完整是 `RField5.qfull`。`qv_of` 的每个分量都取自持有它的那一方自己的请求，目标身份由该请求自己的方法、目标与字段经 `RCore5.tview_of` 得出（`qv_faithful`）。HF 自己的请求保证 `SpRun.req_sim` 把字段值只等同到 SP 连续串，而 HCC v1 对非列表字段逐字节比较（`SNField.quote_missed`），所以 `req_sim` 本身不给 `qok`：`sim_not_qok` 是模型里的见证，`sim_not_qt` 指出差的是目标身份本身。补上正规性前提 `QN` 后，两侧持有的就是同一个请求（`req_sim_eq`），一致性成立（`qv_qok`）；目标身份确定时完整性成立（`qv_full`）。这不说 HF 的执行能产生这样一对请求，也不是 Desync 断言。

<!-- entry results-proved 1400 -->
- HS04–HS09（HS-I）：合规 HTTP/1.1 一跳的定义与到 SD 1.0 载体的观察映射；`Allowed` 接受在合规写入末尾停下；合规一跳的边界完整性；H1-v1 域上的 NO 与非空性；任意发送方类上 NO 的充分条件 `SelfDelim`。全部不含公理。

<!-- entry results-proved 1401 -->
- HS13–HS19（HS-II-A）：按 RFC 9112 文法定义的请求发送方关系 `RfcSends`；它的写入被一个 RFC profile 读回、被 `Allowed` 接受且所有接受停在写入末尾；`SelfDelim` 与 H1-v2 域上的 NO；H1-v1 嵌入 H1-v2。全部不含公理。

<!-- entry results-proved 1402 -->
- HS21–HS29（HS-II-B）：字节层的规范发送方 `SpecSends` 与它被 `RfcSends` 覆盖；RFC 接收方分帧义务 `RfcReads` 与只在规范报文流上要求的较弱义务 `RfcFramesOn`；头部各行与报文结束位置的唯一性；H1-v3 域上的 NO 与非空性；块长行切分与 chunked 正文前缀唯一性。全部不含公理。

<!-- entry results-proved 1403 -->
- HS31–HS39（HS-II-C）：边界正确性实际使用的发送方前提 `SpecFrames` 与它的严格更弱性；分帧义务与局部边界正确性在合规域上的等价与它对发送方类的反单调性；线上原始正文不是 §6.3 的正文内容；形式化接收方族满足义务；按 Content-Length 与按 chunked 分帧的两跳非空性见证；H1-v4 上的 NO。全部不含公理。

<!-- entry results-proved 1404 -->
- HS43–HS49（HS-III-A）：一条连接的执行域（写入切碎、读写交错、关闭）与可达状态上的边界不变量；执行状态到 SD 1.0 载体的观察映射与它的可违反性；动态执行域 H1-v5 上的 NO 与用形式化接收方给出的非空性；写完再逐条读的执行可达性；`PrefixStable` 不是分帧义务的推论。全部不含公理。

<!-- entry results-proved 1405 -->
- HS51–HS59（HS-III-B）：完整请求的前缀无关性；带内部状态、可非确定的接收方执行语义与三类生命周期事件；只凭「提交时消费的字节恰好是一条完整请求、剩余字节保持为其后缀」得到的执行级边界不变量；H1-v6 上的 NO 与非空性；`PrefixStable` 到 `RestStable` 的严格削弱；H1-v5 连同观察嵌入 H1-v6；写入完成与提交分别刻画两侧观察。全部不含公理。

<!-- entry results-proved 1406 -->
- HS62–HS69（HS-III-C）：把归属字节与消费量分开表示的接收方；归属义务 (A) 与逻辑消费义务 (B)（限定到 `Arrival` 输入的形式与全局形式）推出 HS-III-B 的提交义务；(A) 单独不足以建立安全性的反面见证；写入、交付、消费三个游标的序关系与交付透明性；已消费字节恰好是前若干条完整请求的拼接；H1-v7 上的 NO 与用形式化接收方给出的非空性。全部不含公理。

<!-- entry results-proved 1407 -->
- HS72–HS79（HS-III-D）：写出、交付、物理读取、逻辑消费四个位置及其序关系；分帧判定定义的逻辑消费；由分帧义务推出 HS-III-C 的归属与消费义务；待处理输入与剩余请求的逐条对应；提交落在报文边界上与「复用前读完正文」的模型内结论；关闭后不再产生读方观察；H1-v8 上的 NO、非空性与预读见证。全部不含公理。

<!-- entry results-proved 1408 -->
- HS83–HS89（HS-IV-A）：不含安全条件的冻结协议执行域；形式化 RFC 接收方族的成员资格推出 H1-v8 的两条分帧前提；该域上无附加安全条件的 NO 与非空性；执行模型不预设结论的反面见证（违反分帧义务的分帧函数可达不安全观察）。全部不含公理。

<!-- entry results-proved 1409 -->

- HS91–HS100（HS-IV-B）：规范关系 `Spec.Req` 与解析函数族 `Exec.spec`／`ReqFwd.be_spec` 的准确关系；soundness 与 completeness 的量化范围与前提审计；关系允许的行为与解析函数选择的行为的差别（只剩字段值 SP 条数与 close 标志）；跨 profile 的边界唯一性；以协议关系为唯一准入条件的接收方执行语义（非确定、可每次换 profile）；该定义不预设安全结论的三条证据；关系域与 HS-IV-A 冻结域的双向包含与观察相等；动态执行所需分帧条件由关系推出；关系域上的非空性与无附加安全条件的安全定理（`HSRel.hs_rel_no`）。

<!-- entry results-proved 1410 -->

- HS101–HS110（HS-IV-C1）：响应事件与请求身份（按连接上的提交序号）；临时响应、最终响应与请求处理完成的区分；响应顺序、唯一性与「答复先于提交」的可达性；连接持久化、复用与关闭两支义务（复用那一支已成定理）；生命周期扩展后的 SD 观察映射与「响应对观察透明」；与 HS-IV-B 模型的双向对应与边界不变量迁移；生命周期域上的非空性与无附加安全条件的安全定理（`HSResp.hs_resp_no`）。

<!-- entry results-proved 1411 -->

- HS111–HS120（HS-IV-C2）：抽象头部阶段标记与「答复一条请求」的前置条件（HS-O17a）；「答复之后放弃未消费字节」这一动作的形式化；一条提交侧执行约束的充分性，以及两个相差这一项的域上安全结论不同；边界不变量被破坏的确切形状（消费指针与报文边界之间的差额）；带守卫的执行向 HS-IV-B 的擦除映射。

<!-- entry results-proved 1412 -->

- HS121–HS130（HS-IV-C2-R）：两个执行域的准确数学差异；模型约束与 RFC 9112 §9.3 的对应审计（见证放弃的是头部而非正文，机器可验）；请求正文／请求整体／逻辑消费／放弃四个概念的类型区分；H1 观察映射把读方锚点由累计提交终点重建这条约定及其忠实性的充分条件；把提交起点记进状态的精化域与原域的双向对应；严格域上的忠实性与正面结论在忠实观察下的重证；见证在忠实足迹下的结构完好与「放弃的字节无人认领」；头部阶段标记一字节即可触发；第四个二值结论的四种解释判定与 `MODEL_OBSERVATION_VIOLATION` 登记。

<!-- entry results-proved 1413 -->

- HS131–HS140（HS-IV-C3-A）：基于 `Spec.Head` 与已有解析器的请求头部完成及其可判定对应物；头部完成对追加字节的单调性；请求行与头部长度的唯一性与跨 profile 不变性；完整请求的方法与目标由头部给出；协议关系承认的提交其缓冲区必已含完整头部；记录头部、响应下标与提交起点的规范生命周期执行域；响应与对应请求的关联及临时／最终／完成三者的状态区分；Expect／100-continue 事件、三类响应的统一关联规则与线上响应顺序、模型内部见证与符合发送方义务的见证各一条；正常终止的刻画与关闭的终止性；头部记录的来源不变量与统一的响应—头部关联定理；本域中提交连续性是定理，因而观察忠实；规范生命周期域上的第五个二值结论与非空性；HS-IV-B 与本域在请求方向上的互相嵌入与观察相等。

<!-- entry results-proved 1414 -->

- HS141–HS150（HS-IV-C3-B）：写在协议关系上的 Expect 发送方**部分**义务、`SpecSends` 对它的严格更弱性与它没覆盖的 expectation 列表语义；符合规范的 Expect 生命周期见证与「等待是允许而非要求」的登记；响应顺序的累积不变量；流水线线上顺序的见证；头部字节已物理读取而未逻辑消费；一条模型内部的光标性质（`NoGapConsume`）、规范域对它的满足、带守卫域里它与「没放弃过字节」的等价，以及它在无守卫域里**不蕴涵 H1 观察下安全**的机器证明；无守卫域里「从未放弃过字节」即安全，以及该限制严格强于原守卫；异常终止的可达性、它满足的无走私性质与观察盲区；规范域到 `k_skip = 0` 的 C2 域的嵌入与观察相等；发送方另满足 §10.1.1 部分义务的规范域上的 NO。

<!-- entry results-proved 1415 -->

- HS151–HS155（HS-IV-C3-C）：执行层的严格包含见证；HF 的 Expect 列表读法与 HS 整值读法的单向蕴涵及其严格性见证；两条既有见证在新读法下的分类不变；强化发送方类上目标定理的继承与非空性；规范域观察对响应方向的完全盲区。导入闭包经 `scripts/hs-deps.py` 检查不含其他研究线在途模块。

<!-- entry results-proved 1416 -->

- HS156–HS164（HS-IV-D）：以「字节拼出一条请求」刻画的发送方类上的 NO 定理与非空见证；HS 严格写方类落在该类之内的发送侧对应；该类的前缀自由性；该类与 H1-v2 两个方向的不可比见证；NO 背后两条载体性质的单独陈述；HS 的写法与协议线 `HFOctets.ReqOctets` 的等价；字节类不包含在规范发送方域里的推论。

<!-- entry results-proved 1417 -->

- HS165–HS170（HS-IV-E）：`Trip` 的客户端字节与字节发送方类的等价；形式化服务端的读是 HS 接收方条件允许的接受；单次交换里服务端消费的字节数恰为客户端发出的字节数及其载体边界性质；只拿到部分报文时取不走请求；前提只含协议线执行关系的 NO 定理与两条报文的非空见证。

<!-- entry results-proved 1418 -->

- HS171–HS180（HS-IV-F）：接收方两条件的等价与两轮执行域的逐点相同；以 `Trip` 为直接前提的单次交换安全定理；连接运行里写方区间与服务端实际读取区间的定义、两者相等、以及它们都等于规范读方算出的切点；连接运行的 SD 1.0 观察及其 `StructIntegrity` 与 `Exclusive`；以 `JRun` 为唯一前提的 NO 定理；两条流水线请求的非空见证；结论汇总与拒绝不计入读方消息；已开始／已写出／已取走三个位置的区分与只保留已写出请求的观察上的同一结论；去掉完整输入前提的单次交换定理；关闭连接后的可达性、观察不变与无走私；按定义成立的响应盲性。

<!-- entry results-proved 1419 -->

- HS182–HS190（HS-IV-G）：从运行取出两端的响应记录；与请求观察互不依赖的响应归属表示；等待中的请求名下只有临时响应、写侧关闭后不再归属响应；上游两前提下的归属性质；无拒绝运行上 `Steady` 与 `Framings` 都成为定理，因而只凭 `JRun` 的响应归属定理与两请求见证；两个条件约束点的状态级见证（日志长度界与响应决定数量界分开）；响应四个阶段的关系；带响应序号的响应组字节区间；两个方向并排的结论。

<!-- entry results-proved 1420 -->

- HS191–HS200（HS-IV-H）：拒绝记录的来源、判定前缀与消费范围；记录里的方法与客户端请求的对应；可达运行上 `HeadKnown` 与 `Framings` 等价；读取中与一般情形的日志长度界；`Steady` 数量界在可达运行上被超出的见证（只决定、未写出）；同一见证上归属成立而 `Steady`、`NoRefusal` 失效；偏差只在最后一条拒绝上的刻画；响应方向三条结论的前提由 `Framings` 换成 `HeadKnown`；带响应序号的响应组字节区间；一条运行上两个方向并排的结论。

<!-- entry results-proved 1421 -->

- HS201–HS208（HS-IV-I）：响应组区间上两端字节一致；后续步骤与关闭都不移动该区间（同一对偏移、组内字节不变，四段字节相等与序号对应直接写入结论）；`Steady` 的用途审查（现有证明依赖它，但「消不掉」与「必要」都未证明）与两条新的充分条件（逐状态数量界、逐状态仍在读取）；记录级与字节级并排的汇总定理。

<!-- entry results-proved 1422 -->

- HS209–HS216（HS-IV-J）：严格响应归属命题的固定与两类运行上的**条件性**判定（全域仍 OPEN）；响应组字节区间与客户端记录在同一响应组上的对接（三个层次里的前两个，实际解析对应待证）；响应的产生、开始写、写完、到达、解析归属五个阶段分开成立；安全命题与严格归属并排的汇总定理（`HeadKnown` 只进 `Steady` 那一项）。HS213、HS214 与例外一侧的归属命题等 HF 的 HS-O44 定义修改落地。

<!-- entry results-proved 1423 -->

- HS217–HS224（HS-IV-K）：响应组区间的字节按 HF 客户端读取语义解析回该组本身、任意完整解析的剩余字节恰好是其后的字节（`CNext`／`CSwitched`）；存在一条运行把该组原样记下来；同一串字节的两次完整解析逐条 `rsp_sim` 且停在同一字节；组内临时响应的具体见证；`SentAs` 作为关系严格弱于相等的见证；HS-O48 拆为已证的五项与仍 OPEN 的「任意运行上的实际记录」（再分语义一致与字面相等两项）。

<!-- entry results-proved 1424 -->

- HS225–HS231（HS-IV-L A 组）：队首请求的响应组在任意长的等待队列尾之前仍读回该组、运行一侧随之推广；三种收尾分开；组前端（完整组已在输入前端的状态）读不成别的响应、也不能拒绝跳过；到达与「输入结束」不推翻已有解析、两条派生首尾相接。HS232（运行 → `Answers`）与 HS-O48b-1 在本轮范围内仍 OPEN。

<!-- entry results-proved 1425 -->

- HS232（HS-IV-L B 组）：沿任意一条客户端运行，一个已写出响应组在该请求序号下的记录始终是该组的前缀（逐条 `rsp_sim`），客户端走到下一条请求后就是整个组；中间状态无附加前提。HS-O48b-1 在单条请求上判定为 YES；整条流水线的串接与 HS-O48b-2 仍 OPEN。全部不含公理。

<!-- entry results-proved 1426 -->

- HS-IV-L C 组：归属序号沿运行不倒退、更早请求的记录不再被动；一个组读完时的交接状态存在（客户端站在该组之后、序号前进一格、下一条请求名下为空）；沿请求列表迭代后，每一条**已越过序号**的请求名下的记录都是它自己那个组，逐条 `rsp_sim`，每组各自选择收尾，并与 `HFMulti.GTexts` 对应。HS-O48b-1 在整条流水线上判定为 YES（条件：组的字节起始已到齐、站在第一个组首字节、当前序号无记录、各组不以关闭定界）。安全性而非推进性。全部不含公理。

<!-- entry results-proved 1427 -->

- HS233–HS240、HS251–HS255：三种记录的数量界；`RequestAttrib` 判定为 NO（机证反例是 HF 的空闲见证，连接完全关闭后仍然如此），在同序号归属已成立的域内它等价于 `NoIdleRead`，只排除连接级记录即可恢复；`ExceptionAttrib` 判定为 YES，且在 `JRun` 上与冻结的 `StrictAttrib` 等价；冻结命题在同一见证上仍成立；`JRun → Steady` 仍为 NO；交叉运行上请求方向仍无 SD 1.0 走私。判定都带适用域，`JRun` 单独是否足够仍 OPEN。HS 既有文件在 HS-O44 新定义上原样编译通过。全部不含公理。

<!-- entry results-proved 1428 -->

- HS243–HS245、HS248–HS250、HS256–HS258：响应只到了一半时客户端读不出、也跳不过，任何一步都不记下响应；`reads` 沿运行向后继承；按序号的记录对应从 `SentAs` 升级到 `rsp_sim`（正文相等、trailers 逐项相关），归属与请求级归属同样升级。适用域 `Steady ∧ HeadKnown ∧ reads`（`NoIdled` 时只要 `JRun`）；末条响应以连接关闭定界的那一支不在内。这条表述不需要「响应字节已经到齐」。另有请求级记录的条数界，以及三条归属命题**已证充分条件与等价关系**的合并公布（未证其最弱性）。全部不含公理。

<!-- entry results-proved 1429 -->

- HS269–HS272、HS274（收窄）：`Steady` 的界在现有归纳里只被用来保证「服务器将要回答的记录在同一序号上有客户端的请求」；`HFMulti.conn_asked` 对所有请求级记录给出这件事且只要 `JRun`；唯一的例外是连接自己那条记录，它的序号恰好等于客户端的请求数，而客户端从不在那个序号上记响应。所以在**当前状态**，尚无对应请求的那条记录不会被当前的归属命题检查（HS-F124：这是同状态的性质，不是沿运行的性质）。客户端一侧不需要这个界，这一条由 `HSFree.client_step_free` 机证。**没有**消除任何已有定理的 `Steady` 前提。全部不含公理。

<!-- entry results-proved 1430 -->

- HS260、HS261：末条响应改按 `HFMulti.final_case` 的两支定界划分，左支不约束客户端如何收尾；排除右支的条件从 `reads` 弱化为 `opens`（客户端未关闭自己这一侧），协议切换收尾进入结论。`reads` 版本作为推论保留。HS262 在运行层面仍 OPEN，HS267 只证了 `reads` 不必要。全部不含公理。
- HS274 的第一步：`Steady` 要的条件从「整条日志没有连接级记录」弱化为「已回答的那一段没有」（`HSFree.IdleUnanswered`、`HSFree.jrun_steady_idle_unanswered`），三条归属结论随之扩大适用域，并有可达见证 `HSFree.idle_unanswered_run`。HS274 本身仍不是判定。不含公理。
- HS-F126：以连接关闭定界的读取必有 `EFin`（`HSGot.byclose_read_fin`），于是排除条件弱化为 `HSGot.live`（未关闭自己这一侧**或**未收到结束），`HSGot.steady_sim_head_unclosed` 覆盖了一部分正常定界的关闭运行。不含公理。
- HS273a：`HSIdle.MInvX` 是 `HFMulti.MInv` 的推广（`HSIdle.minv_minvx`），允许末尾有一条尚无对应请求的连接级记录；客户端各步对新情形的归类已机证，`K_start` 的闭合由 `HSIdle.crossing_ahead` 给出。HS273b 只覆盖一半，HS273c、HS273d 未做。不含公理。
- HS273c 的第一半：写出的一组前面不可能有非空的空白前缀（`HSIdle.blank_wrote_nil`），所以遵守 `Should` 的客户端取不走那条 408（`HSIdle.unowned_blank_nil`），客户端每一步都保持收紧后的不变量（`HSIdle.client_step_x0`），不带数量界。宽松客户端那一半未判定，HS273b 仍只有一半，HS273d 未做。不含公理。
- HS274：**答案是 NO**。`HSIdle.head_known_not_attrib` 是一条可达运行，上面 `JRun ∧ HeadKnown ∧ live ∧ c_end k <> EFin` 全部成立而三条归属命题（`StrictAttrib`、`SimAttrib`、`RespAttrib`，最后一条已是最弱的一条）同时失败。执行域只差一件事：客户端不遵守 `Should`（`U_adrift`），服务器一侧没有任何让步。同一条运行由已有安全定理的逆否证明不满足 `HFMulti.Steady`。**HS275 与 `JRun → StrictAttrib`（HS277 的一半）跟着一起判定为 NO**（`HSIdle.head_known_not_exception`）。收紧版（加 `obeys (c_lv c) Should`）仍然 OPEN。不含公理。
- HS273b 的另一半：前方的组链推广到连接自己那条记录之后（`HSIdle.LaterX`、`HSIdle.later_laterX`、`HSIdle.ahead_snoc_idle`、`HSIdle.minv_answer_idle`），服务器走进交叉状态的那一步在**流水线情形**下也闭合了，且不带数量界。`s_write s' <> WOpen` 仍是显式前提（要去掉它需要一条「日志里出现 `Idled` 蕴含 `s_due = true`」的运行级引理）；客户端一侧对流水线情形（`HSIdle.AheadI`）的保持与 HS273d 都未做。不含公理。
- HS273d，即 HS274 的收紧版：**答案是 YES**。`HSIdle.strict_attrib_should` 在 `obeys (c_lv c) Should ∧ JRun ∧ Framings` 下给出 `HSParse.StrictAttrib`，没有 `Steady`、没有 `NoIdled`／`IdleUnanswered`、没有 `live`／`opens`／`reads`，也没有任何数量界；`HSIdle.client_step_x1` 与 `HSIdle.server_step_free` 是两侧的保持，后者把「写方已结束」从前提变成由运行推出（`HSIdle.srun_idle_due`、`HSIdle.jrun_idle_last`）。结论只到 `HFDuplex.SentAs`（字节级前段）。语义那一层（`HSGot.SimAttrib`、`HSGot.SimExact`）**也不再需要 `Steady`**，只需要另加 `HSGot.live`（`HSIdle.sim_attrib_head_should`）；`RequestAttrib` 仍然是 NO。不含公理。

- HS291（HS276 的主目标）：**答案是 NO**。`HSIdle.strict_attrib_needs_head`：`JRun ∧ obeys (c_lv c) Should → StrictAttrib` 有反例；`HSIdle.framings_not_free`：`HFMulti.Framings` 在 `Should` 域里也不是定理。见证 `HSIdle.should_head_desync` 的两侧都是 `Should` 级，失效的来源是**服务器在还不知道方法时就生成了响应并按带正文的方法分帧**，而客户端按自己请求的方法定界。HS277 早已是 NO，不再重判；剩下的是 HS292 及 HS303–HS310（比整个 `Should` 配置更局部的充分条件）：两条见证说明了两类失效来源，**是否存在一条统一的不变量能同时排除它们尚未判定**。判定限于 HF 当前执行域，其中 414 提前拒绝的规范依据由 HS-O51 裁决。

- HS292：客户端侧的充分条件已经局部化。`HSIdle.strict_attrib_nodrift` 用 `HSIdle.JRunD`（不漂移的运行）替掉 `obeys (c_lv c) Should`，`HSIdle.should_jrund` 证明新条件涵盖旧条件，`HSIdle.nodrift_not_should` 证明它严格更弱（`Must` 级客户端的正常交换上归属成立）。没有证明 `~ Drifts` 是**最弱**的客户端侧条件，只证了它比整个 `Should` 配置弱且足够。

<!-- entry results-proved 1431 -->

- HS303–HS308：两项局部义务各自写成了不依赖本开发概念的协议性质（`HSIdle.Keeps`、`HSIdle.BodyAgrees`），`HSIdle.framings_body_rule` 证明后者与 `HFMulti.Framings` 等价，`HSIdle.local_obligations_strict` 证明两项联合推出严格归属且前提里没有合规等级，`HSIdle.local_obligations_not_should` 给出两侧都在 `Must` 级的见证。各自单独不够且互不蕴涵（`HSIdle.keeps_not_enough`、`HSIdle.body_rule_not_enough`）；是否存在一条统一的不变量同时蕴涵两者仍未判定。

<!-- entry results-proved 1432 -->

- HS309–HS310：修正后的执行域（`HFLimits.LimitsOk` ＋ `RefusalStep`，绑在实际联合运行的服务器步骤上，`HSLimit.JPathD`、`jpathd_rfc`）上重判完毕。**合成判定成立**：`HSLimit.path_limit_method` 把限额拒绝的分帧方法接到客户端发出的方法上，`HSLimit.path_head_known`、`path_strict_limits` 给出 `Framings ∧ StrictAttrib ∧ (live → SimAttrib ∧ SimExact)`。**两条单独充分仍然是 NO**：`HSLimit.head_desync_excluded` 证明 HS291 的原见证被配置排除，但 `HSLimit.rfc_head_desync` 用 408 给出新见证（两侧 `Should`、无漂移、`RfcRefusalPath`、`LimitsOk`，而归属与 `BodyAgrees` 同时失败），`HSLimit.head_known_rfc` 说明 HS274 的服务器路径完全在新域内（按 `HSLimit.JPath` 陈述，与运行绑在一起，`jpathd_jpath`）。于是 `HSLimit.rfc_not_body`：**HTTP/1.1 修正后的语义本身推不出跨端分帧一致性**。留口三处见 `HSLimit.rfc_gaps`；`CloseOn408` 是独立策略而非现行标准的 SHOULD，本轮只证了现有见证不满足它，`LimitsOk ∧ RefusalStep ∧ CloseOn408` 是否足够未作判定。

<!-- entry results-proved 1433 -->

- HS311–HS325：条件作为参数的统一路径关系（`HSClose.JPathG` 与两条双向实例），关闭语义的完整链条（`halted_step`／`halted_run` ⟹ 408 永远是最后一条 ⟹ `answer_due_closes`／`close408_group_closes` 强制结束连接 ⟹ `Should` 级声明 close ⟹ `close_stops_filing` 客户端不再归档），连接自身记录的两面（`idle_answer_closes` 无条件结束连接；`idle_head_breaks` 必然破坏跨端分帧条件），以及 **HS-F145 的 OPEN 关闭**：`idle_premise_needed` 证明 `HSLimit.path_strict_limits` 第二项前提不可删。「修正域 ＋ `CloseOn408` ⟹ 严格归属」按客户端条件分三档：对客户端无要求那一档为 **NO**（`close_policy_free_client`、`close_policy_not_strict`），加上「不漂移」的两档仍 **OPEN**；跨端关闭声明保持命名为 `CloseKept`，未证；HS323 的模型内部那一半已排除两支拒绝并定出 411 与空 Host 400 两支待办（`prefix_refusal_cases`、`refusal_open_cases`）。`CloseOn408` 属于**额外安全策略**，不是现行标准的 SHOULD。

<!-- entry results-proved 1434 -->

- HS326–HS345：三个执行域的冻结与包含关系；拒绝条件的分类（`Spec.Allowed` 那一支在联合运行里必定已读出请求行，`HFDuplex.AnswersFor` 随即钉死分帧），**HS310c 的前提由此从「每条拒绝都是限额状态」放宽成「没有 408 拒绝」**（`HSFixed.path_refusal_method`、`path_head_known_seen`、`path_strict_seen`，代价是写明 `HSFixed.SeenRefusalStep` 两个守卫）；跨端关闭保持在 `DomFree`（含 `Should` 级服务器）上的反例（`close_not_kept`、`dom_free_should_not_strict`，不漂移两档仍 OPEN）与它由精确归属反推（`got_decided_close_kept`）；「只豁免末尾记录」等价于原条件除非豁免处是 HEAD（`head_known_but_equiv`、`but_not_enough`，该方向未被证伪）；服务器等级弥补不了漂移的客户端（`dom_free_should_not_strict`，不漂移时是否起作用 OPEN）；与 SD-II `SOResp.InstAttribRV` 共享见证（`sd_rv_same_hole`，适用域不同）。`DomKeepSeen` ＋ 无 408 拒绝 ＋ `Idled` 条件为 **YES**；`DomKeep`／`DomShould` 仍 OPEN，且 `DomKeep` 另有「不满足守卫的拒绝」一类未覆盖。

<!-- entry results-proved 1435 -->

- HS346–HS355：响应头在请求方法之外唯一（`HSRHead.rhead_one`、`resp_head_one`，跨方法、跨 profile，正文不在内）；头部不受后来字节影响（`rhead_more`、`rhead_prefix_one`）；**服务器写出的 close 就是客户端读出的 close，非循环**（`written_close_kept`、`head_octets_close`）；`HSClose.CloseKept` 的中间响应部分可撤（`close_kept_final`、`close_final_stops`）；服务器输出里确实有以该组最后一条响应头部开头的一段字节，且不假设任何分帧一致性（`wrote_last`、`replies_split`、`server_last_head`）；在客户端读取位置条件 `GotAtGroup` 之下，完整的关闭保持与头部归属成立（`got_at_group_kept`、`got_at_group_head`）。跨端关闭保持本身与 `DomKeep`／`DomShould` 上的严格归属仍 OPEN，缺口收缩为一条字节偏移条件。

<!-- entry results-proved 1436 -->

- HS353（客户端一半的结构）、HS359、HS360：客户端已读过的字节切成「读出的响应 ＋ 丢弃段」的序列（`HSAlign.client_read_trace`），`Should` 客户端的丢弃段都空白（`client_read_trace_should`）；每段的种类、归档段的序号与记录都记了下来（`CSeg`、`CTrace`、`client_ctrace`），区间未记；原守卫（非空白）可以去掉，因为桥接只用到非空而非空免费（`mayrefuse_nonempty`、`step_request_ne`，非空与非空白不等价）；守卫「读侧仍开」只在状态码 400 上需要（`any_refusal_method`、`Seen400Step`），HS332 与 HS341 的结论原样成立（`path_strict_400`、`dom_keep_400_strict`）。边界对齐与 `DomKeep`／`DomShould` 的判定仍 OPEN。

<!-- entry results-proved 1437 -->

- HS353a、HS354a、HS355a–b、HS356–HS358：同一字节起点的两次读取给出同一个头部（`HSPlace.head_same_start`，不需读到末尾、不需同一 profile、不需方法共识）；写成两侧偏移量后的归属与 close 保持（`place_head`、`GotAtOffset`、`got_at_offset_head`、`got_at_offset_close`、`got_at_offset_stops`）；归纳的客户端一侧只需要连接自身记录那些序号上的框架一致（`HSMinv.client_step_idle`、`MixRun`、`mixrun_strict`），服务器一侧仍需全局条件但只用在被答复的那个序号（`ServerNeeds`、`mix_client_but`）。偏移量相等本身、服务器那一步的逐序号化、`DomKeep`／`DomShould` 的判定仍 OPEN。

<!-- entry results-proved 1439 -->
### HS-IV-Q 第六批（HS364、HS366，按 F165–F169 修订）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSTimeout.jpathg_keep` | 把路径条件作为参数，从 `HSClose.JPathG` 读出服务器那一侧的 `HFLimits.KeepPath` | 无 |
| `HSTimeout.dom_keep_408_terminal` | **HS364**：`HSFixed.DomKeep` 上日志里的 408 是**日志的**最后一条，连接 `Halted` 且待关 | 域自带的 `HFLimits.CloseOn408`（按 HS-F143 是策略而非现行 RFC 的 SHOULD 合规要求） |
| `HSTimeout.dom_keep_408_log_closed` | 停下来的服务器不再追加请求日志。**不**蕴涵不再产生响应、不再写出字节或客户端不再归档：`W_answer`、`W_write` 仍可用（HS-F166） | 同上 |
| `HSTimeout.keep400_noidlehead_strict_or_timeout`、`should400_noidlehead_strict_or_timeout` | 在 `HSAlign.DomKeep400` 与 `NoIdleHead` 之下，要么 `HFMulti.Framings` 与 `StrictAttrib`（`live` 时并 `SimAttrib`／`SimExact`）成立，要么 `Terminal408`。**不是**关于 `DomKeep`／`DomShould` 本身的判定（HS-F165） | `DomKeep400`（即 `DomKeep` 加 `Seen400Step`）与 `NoIdleHead` |
| `HSTimeout.keep400_cases` | **HS366**：`idle_head_b` 可判定，于是 `DomKeep400` 上得到三分**覆盖**——归属成立、`Terminal408`、`IdleHead`；三支**未证互斥**（HS-F171） | `DomKeep400`；读侧结束后的 400 由 `Seen400Step` 排除，在 `DomKeep` 上仍是一类 |
| `HSTimeout.ServerNeedsPre`、`server_needs_pre_of_framings`、`ServerStepLocal`、`LocRun`、`locrun_minvc`、`locrun_strict` | **HS-F167**：局部化要取答复转换前的序号；弱化本身作为假设 `ServerStepLocal`（HS 不改 HF 文件），在它之下客户端步骤只要 `IdleFramings`、服务器步骤只要 `ServerNeedsPre` 就保持不变量与严格归属 | 假设 `ServerStepLocal`；客户端 `Should`。局部化仍要求答复序号一致，故不闭合目标 |
| `HSTimeout.aheadi_wrote`、`aheadc_wrote` | **HS-F168**：`HSIdle.AheadC` 内部要求剩余响应组能按客户端请求的方法合法写出，所以签名上去掉 `Framings` 不等于不变量去掉方法分帧一致 | 无 |
| `HSTimeout.idle_head_breaks_framings` | **HS-F169**：`Idled m` 落在客户端发 HEAD 的序号上且 `m` 不是 HEAD 时，`HSMinv.IdleFramings` 失败 | 无 |

<!-- entry results-proved 1440 -->
### HS-IV-R 第一批（HS369–HS371）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSNeed.idle_head_minvc` | 空转-HEAD 状态上 `HSIdle.MInvC` 成立（四项按定义算出） | 无 |
| `HSNeed.need_not_framings` | **HS369**：存在 `HSFixed.DomShould` 的运行，其上 `~ Framings`、`~ HeadKnown`，而 `MInvC`、`GotInv`、`StrictAttrib` 成立；分帧条件对两者都不必要 | 无（见证） |
| `HSNeed.strict_needs_only_gotinv`、`minvc_gotinv` | **HS370**：`StrictAttrib` 只需 `HFMulti.GotInv`，`MInvC` 其余三项是步骤要的 | 联合运行 |
| `HSNeed.GotInvKept`、`gotinv_kept_of_minvc` | 若能证「运行上 `GotInv` 蕴涵 `MInvC`」，客户端那一步就只需保持 `GotInv`；该前提**未判定** | 客户端 `Should`，`HSMinv.IdleFramings` |
| `HSNeed.gotinv_server_same`、`gotinv_server_quiet`、`gotinv_client_same` | **HS371**：不改组、不改已归档记录与序号的步骤保持 `GotInv`，于是只剩归档步骤与答复步骤要操心 | 无 |

<!-- entry results-proved 1441 -->
### HS-IV-R 第二批（HS372–HS374）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSTail.GotAt`、`GotInvBut`、`gotinv_at`、`gotinv_but`、`gotinv_tail`、`gotinv_of_but`、`gotinv_split_roundtrip` | **HS372**：`GotInv` 按一个序号拆成「该序号的条款」与「其余序号的合取」，并能合回 | 无（重写，不是减弱） |
| `HSTail.gotinv_of_but_quiet`、`gotinv_tail_free` | **HS373**：序号 `n` 上没有归档记录且 `c_owner k <= n` 时，`GotInv` 由前缀给出，对该序号的组、分帧、方法无任何要求 | 两项都不能省 |
| `HSTail.idle_head_gotinv_split`、`idle_head_but` | **HS374**：空转-HEAD 状态对每个 `n` 都有 `GotInvBut n`，那里的 `GotInv` 不依赖任何响应组 | 无 |

<!-- entry results-proved 1442 -->
### HS-IV-R 第三批（优先问题的判定）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSStrong.head_desync_mid` | 到 HEAD 失步中间状态 `(dk5, ds4)` 的联合运行（原先只存在于 `HSIdle.head_desync_run` 内部） | 无 |
| `HSStrong.desync_sentas`、`desync_gotinv`、`desync_strict` | 该状态上客户端手上的记录正是服务器决定的那条，`HFMulti.GotInv` 与 `HSParse.StrictAttrib` 成立 | 无 |
| `HSStrong.desync_not_minvc` | 同一状态上 `HSIdle.MInvC` **不成立**：客户端在前沿上，`AheadC` 的前沿支要求前方文本为空，而实际是 414 的正文；交叉支由 `crossing_no_read` 关掉 | 无 |
| `HSStrong.strict_without_minvc` | **存在**满足 `StrictAttrib` 却不满足完整 `MInvC` 的可达运行 | 无 |
| `HSStrong.gotinv_not_minvc` | 「运行上 `GotInv` 蕴涵 `MInvC`」为**假**，即 `HSNeed.GotInvKept` 的前提被否定 | 无 |

<!-- entry results-proved 1443 -->
### HS-IV-R 第四批（HS375–HS377）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSDrift.client_step_idle_nodrift` | **HS375**：客户端那一步在**不漂移**与 `HSMinv.IdleFramings` 之下保持 `HSIdle.MInvC`（原 `HSIdle.client_step_nodrift` 不动） | 不漂移；`IdleFramings` |
| `HSDrift.MixRunD`、`mixrund_minvc`、`mixrund_strict` | **HS376**：客户端只要不漂移与 `IdleFramings`、服务器仍取完整 `Framings` 的运行，**无条件**保持不变量并给出严格归属 | 无（不再要求客户端 `Should`） |
| `HSDrift.mixrun_mixrund` | 有级别的运行是 `MixRunD` 的实例，去掉级别不丢运行 | `obeys (c_lv c) Should` |
| `HSDrift.LocRunD`、`locrund_minvc`、`locrund_strict` | **HS377**：服务器那一侧换成 `HSTimeout.ServerNeedsPre` 后，在 `ServerStepLocal` 假设之下不变量既不要级别也不要全局分帧条件 | 假设 `ServerStepLocal`；仍要求读到与答复的那些序号一致 |

<!-- entry results-proved 1444 -->
### HS-IV-R 第五批（HS378–HS380）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSHeadTail.sentas_split` | `HFDuplex.SentAs` 等价于「头部四项一致」与「记录正文是响应正文的前缀」两半 | 无 |
| `HSHeadTail.sentas_of_head`、`resp_body_nil` | **HS378**：记录正文为空时头部一致即给出 `SentAs`；不带正文的方法读出的记录确实无正文 | `tunnel = false`、`no_body = true` |
| `HSHeadTail.head_octets_reason` | 共同起点给出版本、状态码、**原因短语**、字段语义四项一致（`HSRHead.head_octets_close` 缺原因短语） | 无 |
| `HSHeadTail.sentas_of_start`、`gotat_single_head`、`gotinv_tail_head` | **HS379**：组内一条响应、客户端一条记录、从该响应起点读、方法不带正文 ⇒ `HSTail.GotAt`；接上分离即得完整 `HFMulti.GotInv` | 无分帧条件；要求读点就是该响应的起点 |
| `HSHeadTail.head_no_body`、`head_not_tunnel`、`gotat_head_index` | HEAD 恒为不带正文的方法；`Response.tunnel` 的 101 那一支与方法无关，故 HEAD 序号上的条款只需排除 101 | `rsp_status r2 <> 101` |

<!-- entry results-proved 1445 -->
### HS-IV-R 第六批（HS381–HS385）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSJudge.srv_lim_not_ok`、`desync_not_free`、`desync_not_keep`、`desync_not_should`、`head_desync_outside` | **HS381**：414 见证的服务器配置不合规（引 `HSLimit.head_desync_excluded`），故其**任何**状态都不在三个冻结域里 | 无 |
| `HSJudge.drifts_km1_km2`、`km1_km2_not_nodrift`、`two_causes` | **HS382**：漂移见证的限制是合规的，被挡住的是客户端第一步 | 无 |
| `HSJudge.lax_head_known`、`lax_not_strict`、`lax_not_keep` | **HS382a**：该见证的**终态**被排除，对任意参数与任意路径——它满足体裁规则，而 `dom_keep_framings_strict` 会给出它所没有的严格归属 | 无 |
| `HSJudge.rfc_desync_not_keep`、`rfc_desync_not_should` | **HS382b**：请求级 408 见证的终态被 `HFLimits.CloseOn408` 排除，对任意路径 | 无 |
| `HSJudge.dom_keep_jrund`、`dom_keep_framings_strict`、`dom_should_framings_strict`、`keep_client_step`、`keep_client_stays` | **HS383**：`DomKeep` 的路径是从不漂移的运行；客户端等级已消除，无漂移由域提供 | `IdleFramings` 仍要 |
| `HSJudge.keep400_disagree_408`、`keep_seen_disagree_408` | **HS384**：在 `HSAlign.DomKeep400` 上，与请求方法不符的拒绝记录必是 408 | 读侧结束后的 400 未覆盖 |
| `HSJudge.keep_judgement` | **HS385**：三条排除与域内已证部分合成一条 | 不是判定 |

<!-- entry results-proved 1446 -->
### HS-IV-S 第一批（HS389–HS391）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSKeepBut.gotat_fits` | **HS389**：`HSTail.GotAt` 蕴含组至少和该序号的记录一样长 | 无 |
| `HSKeepBut.gotat_same`、`gotat_grow` | 组不变条款直接过；组变长仍对得上前缀，但客户端已做完的序号上组不许变长 | 无 |
| `HSKeepBut.GroupsKeep`、`groups_keep_same`、`groups_keep_append` | **HS390**：一步服务器动作留下的组条件；组不变或末尾追加都满足它 | 无 |
| `HSKeepBut.gotinvbut_server`、`gotinv_server` | 分离后的条款与完整 `HFMulti.GotInv` 都能带过这样一步 | 无分帧条件 |
| `HSKeepBut.gotinvbut_file`、`gotinvbut_advance`、`gotinvbut_file_advance` | **HS391**：客户端归档一条、拥有者前进一格，或两者同时；其他序号的条款直接过去 | 归档序号与离开序号上的条款是**前提** |
| `HSKeepBut.keepbut_obligations` | 两条保持性并排，并写明剩下的义务形状 | 不闭合豁免序号 |

<!-- entry results-proved 1447 -->
### HS-IV-S 第二批（HS392–HS394）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSStart.read_starts_at_group` | **HS392**：客户端在它拥有的序号上还没归档记录时，其输入与该组的octets从同一处开始（一串是另一串的前缀） | `MInvC`、`reads`、该序号有请求、`c_owner < vdone` |
| `HSStart.start_sentas` | **HS393**：单条响应的组写出的octets拼出其头部，客户端输入以之开头时解析所得即为该响应 | 方法不带正文（`tunnel` 假、`no_body` 真） |
| `HSStart.run_start_sentas` | 同上，前提为**绑定见证**（HS-F183）：该组的某一份写出字节已被客户端输入覆盖 | 不再全称量化所有编码；`JRun` 与 `MInvC` 不参与，已删去 |
| `HSStart.run_start_gotat`、`run_start_gotat_advance` | **HS394**：归档后得到该序号上的 `HSTail.GotAt`；序号不变对应中间响应，最终响应归档时序号加一（HS-F178） | 同上 |
| `HSStart.start_obligations` | 把剩下的二选一单列：收全，或只收到一部分 | 后者未闭合 |

<!-- entry results-proved 1448 -->
### HS-IV-S 第三批（HS395–HS397）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSFiled.filed_once`、`filed_elsewhere` | **HS395**：归档前为空、归档一条则恰好一条；在别的序号归档则该序号数量不动 | 无 |
| `HSFiled.groups_keep_quiet` | **HS396**：不再写出东西的服务器把组原样留着 | `s_said`、`s_pre` 不变 |
| `HSFiled.groups_keep_answer` | 停下的服务器答复 `s_pre` 里的记录时最后一组变长，仍是 `HSKeepBut.GroupsKeep` | 客户端尚未走过该序号 |
| `HSFiled.run_file_gotinv` | **HS397**：组只含一条响应、从自己起点读、方法不带正文、前缀条款已成立，则归档后完整 `HFMulti.GotInv` 成立 | 无分帧条件、无等级、无执行域；覆盖前提为绑定见证（HS-F183） |
| `HSFiled.run_file_strict` | 同上再经 `HSIdle.gotinv_strict` 给出 `HSParse.StrictAttrib` | 同上 |
| `HSFiled.owner_advance` | **HS-F178**：最终响应归档时拥有者序号加一；序号不变的那一步对应中间响应 | 只需 `KInv` 的队列不变量 |
| `HSFiled.final_filing_reachable` | 两条实际可达运行里各有一次最终响应归档并推进序号 | 非空实例，机器计算 |
| `HSFiled.run_file_advance_gotinv`、`run_file_advance_strict` | 推进那一步的条款与严格归属 | 同 `run_file_gotinv`，另用 `gotinvbut_file_advance` |
| `HSFiled.run_file_strict_head` | 对 HEAD，方法那一侧的条件是白给的；两种步骤都覆盖 | 仅排除 `rsp_status = 101` |

<!-- entry results-proved 1449 -->
### HS-IV-S 第四批（HS398–HS400）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSCases.HeadDecides`、`decides_head` | **HS398**：判定条款的谓词；HEAD 在除 101 外的每个状态码上都满足它 | 无 |
| `HSCases.refusal_no_body`、`refusal_no_tunnel`、`refusal_decides_iff` | 在拒绝上（状态码 ≥ 300 且非 304），满足该谓词**当且仅当**方法是 HEAD | 需排除 304 |
| `HSCases.decides_304`、`decides_204` | 304 上任何方法都判定；204 上任何非 CONNECT 的方法都判定 | 无／`m` 非 CONNECT |
| `HSCases.case_408`、`case_400`、`case_idle_head` | **HS399**：请求级 408 与读侧结束后的 400 都是「当且仅当 HEAD」；`Idled` 与 HEAD 重合那一类直接成立 | 无 |
| `HSCases.run_file_strict_decides` | **HS400**：谓词成立时该序号上的条款在运行层闭合；归档与归档并推进两种步骤都覆盖（HS-F178） | 同 `HSFiled.run_file_strict` |
| `HSCases.three_classes` | 三类的答案合成一条 | 不断言未判定两类的可达性 |

<!-- entry results-proved 1450 -->
### HS-IV-S 第五批（HS401–HS402）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSInduct.gotinvbut_fresh`、`gotinvbut_same` | 起点处分离条款空成立；记录与拥有者都不动时转移 | 无 |
| `HSInduct.ButRun`、`butrun_jrun`、`butrun_gotinvbut` | **HS401**：每一步都保住分离条款的运行，确为 `HFConn.JRun`，且处处带着 `HSTail.GotInvBut` | 步条件是假设，非由域推出 |
| `HSInduct.butrun_gotinv`、`butrun_strict` | 配上豁免序号的条款即得完整 `HFMulti.GotInv` 与 `HSParse.StrictAttrib` | 豁免序号条款为前提 |
| `HSInduct.butrun_strict_quiet` | 豁免序号上无归档且客户端未走过它时，归纳独自给出严格归属 | 无 |
| `HSInduct.idle_head_decides`、`keep400_idle_head_strict` | **HS402**：`Idled` 落在 HEAD 序号那一类，头部决定整个条款；条款由 `HSFiled.run_file_strict` 在该序号的前提给出 | `rsp_status <> 101` |
| `HSInduct.keep400_what_is_left`、`refusal_body_is_the_gap` | 剩下的唯一义务是答复带正文方法的拒绝的正文那一半 | 不断言其可达性 |

<!-- entry results-proved 1451 -->
### HS-IV-S 第六批（HS403–HS405）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSBody.AlignedAt`、`WroteFor`、`StartsAt`、`starts_at_split`、`wrote_for_is_method_relative` | **HS403**：前提拆成字节起点一致与**按客户端请求方法合法写出**两半（HS-F179） | 后一半是方法相关的分帧条件，未消掉 |
| `HSBody.minvc_starts_at` | `HSIdle.MInvC` 给出 `StartsAt` | 就是 HS392 的结论 |
| `HSBody.wrote_front` | 一组的第一条响应与它的字节：要么是完整响应，要么这一组随连接结束 | 无 |
| `HSBody.starts_at_sentas` | 对齐之后客户端读到的就是这一组第一条响应：头部语义一致、客户端正文是服务器决定正文的**前缀**（HS-F180） | 漏掉「随连接结束写出且客户端越过结束点」一支 |
| `HSBody.starts_at_sentas_open`、`starts_at_sentas_prefix`、`starts_at_body` | 该组不随连接结束、或客户端只读进前缀时无漏；正文那一半单独摘出 | 无方法条件、无状态码条件 |
| `HSBody.refusal_body_closed` | **HS404**：带正文方法的拒绝上头部定不下正文，而条款照样成立 | `dd = false` |
| `HSBody.starts_at_gotat`、`minvc_gotat` | 分离归纳那一步的 `HSTail.GotAt` 由对齐前提单独给出，取代 `HSStart.run_start_gotat` | 取代的是方法条件，换成该组写出方式的条件 |
| `HSBody.body_obligation_discharged`、`alignment_is_what_is_left` | **HS405**：第一项义务在这一形式下已兑现；每一环只机证了「要供给什么」，`GotAt → ButRun` 不单独成立（HS-F181） | 第二项义务未动；无域供给任一环 |

<!-- entry results-proved 1452 -->
### HS-IV-T 第一批（HS412–HS414）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSGroups.sstep_said_pre` | **HS412**：十个服务器构造子对 `s_said`、`s_pre` 只有三种形状 | 无 |
| `HSGroups.vgroups_grow_at` | 步前指到一个组的序号步后仍指到它，至多多出几条响应 | **无前提** |
| `HSGroups.sstep_groups_keep` | **HS413**：可达状态上任何一步都给出 `HSKeepBut.GroupsKeep` | 以 `c_owner k <= vdone s` 为前提 |
| `HSGroups.minvc_groups_keep`、`minv_groups_keep` | 带 `HSIdle.MInvC` 或 `HFMulti.MInv` 时该义务无条件 | 前提取自不变量第三项 |
| `HSGroups.jstep_server_groups_keep` | 联合层：不动客户端的 `JStep` 保住组 | 同上 |
| `HSGroups.butrun_server_step`、`butrun_server_step_minvc` | **HS414**：`BR_server` 的义务是**在该前提下**关于这一步的定理 | 同上 |
| `HSGroups.owner_bound_not_free` | 该前提不是 `HFConn.JRun` 的推论：HEAD 失步运行里 `vdone ds4 = 1 < 2 = c_owner dk6` | 该见证的服务器配置在冻结域外（HS-F172） |
| `HSGroups.server_step_under_bound` | 两种形态并排：给定界时成立，给定 `MInvC` 时成立 | — |
| `HSGroups.server_obligation_settled` | 客户端走过的序号上那个组在这一步后一字不差 | 同上 |

<!-- entry results-proved 1453 -->
### HS-IV-T 第二批（HS406–HS417）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSClient.jrun_queue` | 等待队列是发送记录的后缀 | 只要 `HFConn.JRun` |
| `HSClient.jrun_final_step` | **HS406**：真实最终读取的那一步存在，归档在拥有者序号下且序号推进一位 | 只要 `JRun` 与该读取 |
| `HSClient.final_filing_step` | 评审点名的见证，运行、相邻 `JStep` 与两条等式并列 | 无（具体见证） |
| `HSClient.same_start_aligned` | **HS407**：消费起点相同蕴涵前缀可比 | 客户端读到的是服务器写出的前缀 |
| `HSClient.wrote_tail_nil` | 首响应不是中间响应时，这次写出只有这一条 | 无 |
| `HSClient.starts_at_gotat_advance` | **HS408–HS411**：序号推进那一支的 `HSTail.GotAt` | `HSBody.StartsAt` 与记录非中间响应 |
| `HSClient.kstep_got_owner` | **HS415**：客户端每一步对归档与序号只有四种形状 | 队列事实（由运行给出） |
| `HSClient.butrun_client_step` | **HS416**：客户端一步延长 `HSInduct.ButRun` | 仅拥有者序号处的条款 |
| `HSClient.butrun_step` | **HS417**：任一侧的一步都延长分离归纳 | 按类型分配：服务器守卫与真正归档时的条款 |
| `HSClient.butrun_step_bound` | 同上的统一形式 | 拥有者界与该条款 |
| `HSClient.quiet_from_fresh` | 从 `jfresh` 的静默步无需任何条款 | 无 |
| `HSClient.step_obligations_named` | 两项逐步**充分**条件（必要性未证） | 同上 |

<!-- entry results-proved 1454 -->
### HS-IV-T 第三批（HS-F187、HS-F188）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSLocal.sstep_said_grow` | 一步只往 `s_said` 后面追加 | 无 |
| `HSLocal.vgroups_keep_said` | `s_said` 以内的索引步前步后指到同一个组 | 无 |
| `HSLocal.groups_keep_pre_nil` | **F187a**：没有提前开始的组时义务成立 | 无界、无 `SRun` |
| `HSLocal.sstep_said_pre_final` | 提前组已完成时转换只有两种形状 | 无 |
| `HSLocal.groups_keep_pre_final` | **F187b**：提前组已完成时义务成立 | 无界、无 `SRun` |
| `HSLocal.groups_keep_owner_said` | 客户端没越过 `s_said` 时义务成立 | 仅该界 |
| `HSLocal.sstep_groups_keep_local` | **F187**：界只在 `s_pre` 非空且未完成时被用到 | 无 `SRun` |
| `HSLocal.sstep_groups_keep_sharp` | 同上，界写成 `vdone` 的形态 | `SRun` |
| `HSLocal.jstep_groups_keep_local` | 联合层形态 | **不要 `JRun`** |
| `HSLocal.butrun_step_local` | HS417 的局部化版本 | 局部界与序号处的条款 |
| `HSLocal.owner_bound_failure_is_not_keep_failure` | **F188**：反例状态上任何服务器转换仍保持归属 | 无 |
| `HSLocal.keep_failure_needs_unfinished_early` | 要出问题必须有未完成提前组且客户端已越过 | 无 |

<!-- entry results-proved 1455 -->
### HS-O52 接入

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSFramed.server_step_local` | `HSTimeout.ServerStepLocal` 成立 | 无（HF 的 `server_step_at`） |
| `HSFramed.locrun_minvc_now` | `LocRun` 上不变量成立 | `obeys (c_lv c) Should` |
| `HSFramed.locrun_strict_now` | `LocRun` 上严格归属 | 同上 |
| `HSFramed.locrund_minvc_now` | `LocRunD` 上不变量成立 | 无 |
| `HSFramed.strict_without_interface` | 不漂移的客户端步加答复序号处分帧一致，给出严格归属 | 无外部接口假设 |

<!-- entry results-proved 1456 -->
### HS418–HS420（Idled–HEAD 分支）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSIdleHead.head_read_gotat` | **HS418**：HEAD 序号处的条款由头部给出 | `HeadReadAt` |
| `HSIdleHead.butrun_head_file` | **HS419**：该序号上归档的一步延长分离归纳 | 无方法相关写出条件 |
| `HSIdleHead.butrun_head_strict` | **HS420**：豁免序号为 HEAD 序号时整条运行严格归属 | `HeadReadAt` |
| `HSIdleHead.idle_head_run_strict` | 两种情况合起来覆盖该分支 | `HeadReadAt` 或该序号空且未越过 |
| `HSIdleHead.idle_head_obligation_named` | 剩余义务就是 `HeadGroupSingle` | — |

<!-- entry results-proved 1457 -->
### HS421–HS430（空闲序号两侧）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSIdleAnswer.groups_keep_owner_said_at` | 序号界只在真的改动前沿那一组时才要 | 无 |
| `HSIdleAnswer.butrun_step_local_guarded` | **HS421**：局部服务器条件 + #748 的守卫 | 按转换类型 |
| `HSIdleAnswer.head_group_single_not_necessary` | **HS423**：无条件 `HeadGroupSingle` 为 NO（可达、严格归属、无任何响应组） | 无 |
| `HSIdleAnswer.replied_idle_group` | **HS424–425**：已答复的空闲序号上那一组是单条、408、头部字节 | `SRun` |
| `HSIdleAnswer.head_group_single_replied` | 同上，写成 `HeadGroupSingle` 的形态 | `SRun` |
| `HSIdleAnswer.group_single_without_filing` | **HS-F199**：`HeadGroupSingle` 成立而客户端未归档的可达见证 | 无 |
| `HSIdleAnswer.idle_record_408` | **HS426**：客户端在该序号的记录是 408（条件性，HS-F198） | `GotInv` |
| `HSIdleAnswer.idle_record_single` | **HS427**：越过该序号时恰好一条 | `GotInv` |
| `HSIdleAnswer.idle_index_strict` | **HS428**：该序号上严格归属的条款，来源是那条 408 | `GotInv` |
| `HSIdleAnswer.filed_needs_group` | **HS429–430**：无响应组的序号上不可能有归档（单向蕴涵） | `GotInv` |
| 冻结域上该序号的客户端记录必为 408 | **OPEN** | — |

<!-- entry results-proved 1458 -->
### HS431–HS435（空闲 HEAD 之后的运行）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSIdleFrozen.idle_head_not_idle_framings` | 空闲 HEAD 序号上 `HSMinv.IdleFramings` 失败 | `JRun` |
| `HSIdleFrozen.kstep_sent_at` | 客户端步保留已发请求在原序号 | `KStep` |
| `HSIdleFrozen.locrund_no_client_step_at_idle_head` | **HS431**：该状态上客户端步不满足 `LD_client` 末项 | `JRun` + 该步其余前提 |
| `HSIdleFrozen.locrund_idle_head_frozen` | **HS432**：写成 `HSDrift.LocRunD` 的形态 | `LocRunD` |
| `HSIdleFrozen.locrund_idle_head_is_frozen` | **HS433**：以 `HSTimeout.IdleHead` 为前提的形态 | `LocRunD` |
| `HSIdleFrozen.idle_head_rules_out_locrund_route` | 该路线从该状态起不能继续覆盖这一分支（负面结果） | `JRun` |
| `HSIdleFrozen.idle_head_gap_is_the_pre_group` | 条件性的情形二分，不是对冻结命题的归结（HS-F201） | `SRun` + `GotInv` |

<!-- entry results-proved 1459 -->
### HS438–HS441（空闲记录与提前响应组）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSIdlePre.reads1_bodying_entry` | `Bodying q` 下记的日志只能是 `Took q` | 无 |
| `HSIdlePre.reads1_halted_entry` | `Halted` 下记不了日志 | 无 |
| `HSIdlePre.srun_pre_at` | `PreAt` 是 `HFServerConn.SRun` 的不变量 | 无 |
| `HSIdlePre.pre_entry_took` | 提前组开着时前沿日志只能是 `Took` | `SRun` |
| `HSIdlePre.idled_no_pre` | **HS439–440**：`Idled` 在前沿 ⇒ `s_pre = []` | `SRun` |
| `HSIdlePre.idled_groups_said` | 该状态上 `vgroups = s_said` | `SRun` |
| `HSIdlePre.idled_index_said` | 归档所在的空闲序号必在 `s_said` 之内 | `SRun` + `GotInv` |
| `HSIdlePre.idle_record_408_any` | **HS441**：去掉序号界的 408 判定 | `SRun` + `GotInv` |

<!-- entry results-proved 1460 -->
### HS442–HS450（沿运行的保持）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSKeepStrict.sstep_groups_grow` | **HS442**：响应组沿服务器步逐点增长（＝ `HSGroups.vgroups_grow_at`，HS-F204 后直接引用） | 无 |
| `HSKeepStrict.sstep_respdecided` | `HSAnswer.RespDecided` 沿服务器步单调 | 无 |
| `HSKeepStrict.sstep_strict` | **HS443**：服务器步保持 `HSParse.StrictAttrib` | 无 |
| `HSKeepStrict.srun_strict` | 服务器运行保持它 | 无 |
| `HSKeepStrict.kstep_strict_nofile` | 不归档的客户端步保持它 | 无 |
| `HSKeepStrict.strict_lost_only_when_filing` | **HS448**：归属只可能在归档步丢失 | 客户端队列前缀 |
| `HSKeepStrict.strict_run` | `FileOk` ⇒ 沿整条运行的归属 | 无 |
| `HSKeepStrict.fileok_iff_strict` | `FileOk` 与整配置归属**等价**（按配置量化，不蕴涵冻结域的归结） | 无 |
| `HSKeepStrict.not_fileok_cl_should` | 存在同时有冻结域运行、却不满足 `FileOk` 的配置 | 无 |
| `HSKeepStrict.dom_keep_fileok_no`、`dom_should_fileok_no` | **HS-F203**：「域强制 `FileOk`」判为 **NO** | 无 |
| `HSKeepStrict.idle_head_keeps` | 空闲记录那几步不改变归属 | 无 |
| `HSFixed.DomShould`、`HSFixed.DomKeep` 的 `IdleHead` 分支 | **OPEN**，缺口＝域是否强制 `FileOk` | — |

<!-- entry results-proved 1461 -->
### HS451–HS453（HS-V 的接口固定）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSHccFix.hok_refl`、`hok_sym`、`hok_trans` | 解释策略 `hok`（＝`SpRun.req_sim`）是等价关系 | 无 |
| `HSHccFix.hverdicts_disjoint` | 四值裁决在本实例上互斥 | 无 |
| `HSHccFix.hcci_parts` | `RHccI.HCCI` ⟺ `ILAlign` ∧ `ILSem` ∧ `LRespI` | 写方已知、`ObsWF`、`Known` |
| `HSHccFix.exec_policy_rfc`、`exec_rfc_base` | 执行域三层的包含关系 | 无 |
| `HSHccFix.dom_keep_policy`、`dom_should_policy` | 两个冻结域落在策略层内 | 无 |
| `HSHccFix.exec_layers_nonempty` | 三层都非空 | 无 |

<!-- entry results-proved 1462 -->
### HS454–HS457（请求侧投影）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSProjReq.iw_of_faithful` | `iw_of` 的每一项都是客户端真实发出的请求，带真实的 `WriteSpan` | `JRun` |
| `HSProjReq.ir_of_faithful` | `ir_of` 的每一项都对应日志里的一条 `Took`，带真实的 `ReadSpan` | `JRun` |
| `HSProjReq.ir_of_complete` | 完整读取一条都不漏 | `NoLateTook` |
| `HSProjReq.bodying_not_reqproj` | 有部分读取的执行在本文没有请求投影 | `s_mode s = Bodying q` |
| `HSProjReq.proj_align` | 请求侧 `RHccI.ILAlign` 成立 | `JRun`、`ReqProj` |
| `HSProjReq.proj_sem` | 请求侧 `RHccI.ILSem hok` 成立 | `JRun`、`ReqProj` |
| `HSProjReq.proj_request_side` | 两者同时成立 | `ExecBase`、`ReqProj` |
| `HSProjReq.reqproj_nonvacuous` | 前提可满足（`ir` 为空，带完整读取的见证欠在 HS464） | `AnswersFor [] m` |

<!-- entry results-proved 1463 -->
### HS458（响应实例的区间）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSProjResp.wrote_chunks` | 响应组的字节按 `HFDuplex.Wrote` 的归纳分成每条响应的文本 | `Wrote` |
| `HSProjResp.rsptext_nonempty` | 响应文本从不为空 | — |
| `HSProjResp.spans_of_seq` | 由文本长度算出的区间满足 `RHccI.Seq` | 每段非空 |
| `HSProjResp.resp_instance_spans` | 组内每条响应有自己的区间，按序、铺满 `(a,b)`，两端流里同一段 | `HSAnswer.RespSpan` |
| `HSProjResp.group_inst_count` | `RHccI.inst_at` 取回的区间条数＝组内响应条数，别的序号为空 | `HSAnswer.RespSpan` |

<!-- entry results-proved 1464 -->
### HS459（整条连接的 `ig`）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSProjIg.gtexts_ig` | 每个 `HFMulti.GTexts` 都有一份满足 `IgSpec` 的响应区间列表 | `GTexts` |
| `HSProjIg.resp_span_ig` | 一个组之前的那些组已经有忠实的 `ig` | `HSAnswer.RespSpan` |
| `HSProjIg.slice_app` | 区间上的字节不因后续写入而改变 | 区间落在已写出的部分内 |
| `HSProjIg.excl_app`、`nonempty_app` | 两段区间拼接后仍是对连接的顺序使用 | 后段都在前段之后 |

<!-- entry results-proved 1465 -->
### HS460（客户端响应记录的区间）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSProjIc.group_records_spans` | 已完成组上客户端记录与服务器实例携带同一张区间表，条数一致、逐条 `SentAs`，区间在未读尾巴前结束 | `JRun`、`HeadKnown`、`Steady`、`reads`、`i < c_owner k`、`i < s_done s` |
| `HSProjIc.group_lrespi_at` | `RHccI.LRespI` 在该序号上的两个合取项成立 | 同上 |
| `HSProjIc.recs_at_tagged`、`recs_at_tagged_other` | 客户端记录按序号取回正确的区间表 | — |

<!-- entry results-proved 1466 -->
### HS461（`ObsWF` 的请求侧与 `Known`）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSProjWf.iw_of_seq`、`ir_of_seq` | 请求两侧的区间满足 `RHccI.Seq` | `JRun` |
| `HSProjWf.reqproj_obswf` | `RHccI.ObsWF` 里请求投影负责的两个分量 | `JRun`、`ReqProj` |
| `HSProjWf.took_prefix_bound` | 完整读取的条数不超过发出的请求数 | `JRun` |
| `HSProjWf.group_known` | 单组观察满足 `RHccI.Known`，两侧区间都是 `Seq` | HS460 的前提集 |

<!-- entry results-proved 1467 -->
### HS462（连接级响应）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSProjNone.idle_no_read` | 空闲序号上没有完整读取，投影在那里没有读取事件 | `JRun`、该序号是 `Idled` |
| `HSProjNone.idle_forces_none` | 标签必须指向真的读到过的请求时，空闲组只能标 `None` | `IgTagOk` |
| `HSProjNone.igspec_tagok` | HS459 的列表何时满足 `IgTagOk` | 覆盖的每个组序号在日志里都是 `Took` |
| `HSProjNone.lrespi_fails` | 某序号没有实例而有客户端记录时 `RHccI.LRespI` 不成立 | — |
| `HSProjNone.idle_record_not_hcci` | 同样的观察判 `¬HCCI`（按 SD-II 属 R-III-7 候选误判） | 写方已知、`ObsWF`、`Known`、`IgTagOk`、该序号是 `Idled`、客户端有记录 |

<!-- entry results-proved 1468 -->
### HS463（整条连接的观察）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSProjConn.respspan_gtexts` | 第 `n` 组的 `RespSpan` 扩成 `0..n` 组的 `GTexts` | `RespSpan` |
| `HSProjConn.recs_at_ic_of` | 客户端侧按序号取回的区间表与服务器侧相同 | `ig` 里没有 `None` 条目 |
| `HSProjConn.conn_projection` | 整条连接的观察满足 `ObsWF`、`Known`、`IgTagOk`、逐组条数一致，且 `RHccI.HCCI` 成立 | 见报告条件表 |
| `HSProjConn.conn_projection_safe` | 该观察的裁决是 `HSHccFix.HSafe` | 同上 |

<!-- entry results-proved 1469 -->
### HS464–HS465（两组回归）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSProjEx.one_done` | 单次交换的运行（`Steady`、`Framings`、`c_owner = 1`） | 无 |
| `HSProjEx.one_safe`、`two_safe` | 单请求与流水线两条执行的投影裁决为 `HSHccFix.HSafe` | 无 |
| `HSProjDiff.idle_joint` | 同一执行上：无走私 ∧ 严格归属 ∧ `¬RHccI.HCCI` | 无 |
| `HSProjDiff.idle_no_smuggling` | 该执行确无走私，所以这不是走私发现 | 无 |

<!-- entry results-proved 1470 -->
- HS466–HS467（HS-V-B）：HS-V-A 评审的五项陈述整改及其依据——请求区间越过已输出字节（`spans_reach_unsent`、`qspan_past_out`）；非 `Took` 记录之后的完整读取不进入投影（`late_took_dropped`）；记在请求名下的响应使该请求的实例表非空、HF 自己区分请求级与连接级来源（`inst_at_some`、`refused_is_asked`）；提前响应自成一组（`pre_group_beyond`）。

<!-- entry results-proved 2070 -->
### 来源不在线路上：`HSH3Made.read_then_answers`、`HSH3Made.unread_then_stray`、`HSH3Made.grounded_not_from_wire`

接上 G10 的来源模型后可以证：同一条连接投影上，本流请求、别的流的请求与无来源这三种生成来源各有一条 `HXMade3.MRun`（`HSH3Made.any_source_over`，经 `HXMade3.any_labels`），而冻结的 HTTP/3 提取只看投影，所以已读取时一律 `Answers`、未读取时一律 `Stray`。未读取那一侧的见证 `HSH3Made.ahead_c` 是 HS660 的字节表、只把服务器读请求那一步挪到响应之后（`HSH3Made.ahead_is_a_run`，传输层可达，而 `HSH3Made.ahead_not_in_domain` 证明它不在合规域里）。来源标注绑定到具体响应用 `HXMade3.wire_blind`，真实存在另一条请求的对照是 `HSH3Made.mix_other_request`。另外「生成之前读过」不是投影的函数（`HSH3Made.grounded_not_from_wire`），冻结提取的时序条件则是。

<!-- entry results-proved 2082 -->
### 判定不再需要记账前提：`HSH3Turn.settled_no_desync`

HTTP/3 的无失步判定此前要 `HFXH3End.Prompted`，那是连接层的记账条件。它的内容是一条协议义务：每个 `CDone` 处该 lane 已经结束并被读方整条取走（`HSH3Turn.prompted_drained`，经 `HFXH3End.end_grounds`）。把义务单独写成 `HSH3Turn.Settled` 之后，`HSH3Turn.settled_promptly` 补回缺的 `CEnd`、`HSH3Turn.promptly_xs` 保证投影不变、`HSH3Turn.deeds_promptly` 与 `HSH3Turn.in_turn_promptly` 保证提取出的事实与 `TRConn3.In_turn` 不变，于是 `HSH3Turn.settled_no_desync` 用 `Settled` 取代 `Prompted`。`HSH3Turn.part_early_not_settled`：被 `Settled` 排除的是真正的协议违反（提前声明），不是记账口味。

<!-- entry results-proved 2094 -->
### `In_turn` 推不出来：`HSH3Blind.blind_is_a_pair`、`HSH3Blind.blind_not_in_turn`、`HSH3Blind.blind_desync3`

形式化合规域里有一条执行，服务器在读请求之前就写出了整条响应：请求的字节早已全部到达、客户端也已结束该流（`HSH3Blind.blind_request_arrived`），服务器只是没有读。它满足 `HSH3Fit.H3Fit`（`blind_is_a_pair`）与 `HFXH3End.Prompted`（`blind_is_a_connection`），但不满足 `TRConn3.In_turn`，而冻结提取把那条响应记为 `Stray`，客户端取用后给出归属失步（`blind_desync3`）。所以 `TRConn3.In_turn` 不是 `H3Fit` 的推论，HS675 的 `HSH3Turn.settled_no_desync` 去掉它就不成立。**这不证明它是最弱的必要条件，也不把它写进合规义务。**

<!-- entry results-proved 2142 -->
### HTTP/1.1 的判定边界：`theories/HSVers.v`

HS690 把 HTTP/1.1 放进 `HSSeen.Settles`：`HSVers.R1Ran`（`TRMade1.RRun` 在 HSD-IV-A 那组配置上）、`HSVers.Same_conn1`、`HSVers.Same_use1`、`HSVers.On_conn1`、`HSVers.On_use1`、`HSVers.Plus1`。见证全部取自 `HSDSd21`（`zt`、`zt_run`、`zt_conn`、`zt_takes`、`zt_is`），本轮没有新建执行。`HSVers.versions_table` 是三个版本的汇总。

<!-- entry results-proved 2130 -->
### 判定框架与协议无关：`theories/HSSeen.v`

HS682 中与 HTTP 无关的部分（`HSSeen.Settles` 及 `view_settles`、`settles_read`、`settles_finer`、`settles_domain`）单独成文件，HTTP/3 的 `HSH3Seen` 与 HTTP/2 的 `HSH2Seen` 取的是同一组，HTTP/2 的文件因此不必带上 HTTP/3 的依赖闭包。HTTP/3 的定理与名字不变。

<!-- entry results-proved 2118 -->
### 一种视角决定一个性质：`HSSeen.Settles`、`HSSeen.settles_read`

`HSSeen.Settles run same P` 说 `same` 等同的两条运行在 `P` 上一致；`HSSeen.settles_read` 说这与「存在一个只看视角的判据，在所有运行上与 `P` 同真假」等价（`same` 自反、对称、传递时），`HSSeen.view_settles` 是另一个方向，`HSSeen.settles_finer` 说粗视角决定的细视角也决定。这三条与 HTTP 无关，任何「有运行、有等价关系」的层都能用，HTTP/2 的层也在内。HTTP/3 上的两种视角是 `HSH3Seen.Same_record`（形式化连接投影 `TRMade3.conn` 相同）与 `HSH3Seen.Same_use`（投影与 `TRMade3.Takes` 的集合都相同）。形式化连接投影不等于实际网络观测：它含 `CEnd`、`CDone` 这类模型事件，没有证明都能从抓包恢复；关系是单向的，实际观测若是该投影的函数，投影定不下来的性质它也定不下来（`HSSeen.settles_finer` 的逆否）。`HSSeen.settles_domain` 是另一条单向：被决定的性质随执行域缩小而保持，定不下来的不随。

<!-- entry results-proved 2106 -->
### 来源登记不被线路决定：`HSH3Lanes.mix_two_sources`、`HSH3Lanes.blind_no_own`

同一条连接的同一个投影上有两次运行，都满足 `HXMade3.Grounded`、都是每条流恰一条响应，而流 0 上那条响应的来源一个是流 0、一个是流 4；只有前者满足 `HXMade3.Own_stream`。所以按生成时登记来源的模型（SD 2.1）在这条投影上得不到确定的判定，`Grounded` 这一层条件还不够。反过来，在 HS681 的盲答执行上，`Grounded` 与 `Own_stream` **不能同时成立**：那条 200 写出时服务器在流 0 上一帧都没听到（`HSH3Lanes.blind_unheard`），而 `HXMade3.own_heard` 要求听到过。判定层面的那一步由 `HSH3Lanes.mix_two_verdicts` 补齐：同一条连接、同一种使用，一条运行无 `TRMade3.Desync_plus`、一条有。

<!-- entry results-proved 2058 -->
### 提前宣告完整就是失步：`HSH3Early.declare_short_desync`、`HSH3Early.part_early_desync3`、`HSH3Early.part_early_not_core`

在任何连接里，读方宣告某条流上的消息完整、而写方在该流上的消息还延伸到读方取走的范围之外，就有 `TRDesync.Desync (deeds3 c)`：读方的声明使它那一侧按已结束切，于是短的那一段被记成整条消息（`TRDesync.D_message` 的 `DM_short`）。HS669-C-1 的 B 阶段提前声明 `HSH3Safe.part_early` 正是如此（写方 12 个八位组，读方 9 个），所以 `Desync3 part_early` 成立而 `Core (Src3 part_early)` 不成立——`TRExact3.exact_no_desync` 只要 `CRun` 与 `Full_frames`，两项都由执行域给出。`HSH3Early.one_way_from_fit` 另把 `TRExact3.One_way` 也变成域内义务的推论，于是 `HSH3Safe.verdict_from_domain` 还要额外给的是 `Prompted`、`Done_then` 与 `TRConn3.In_turn` 三项。

<!-- entry results-proved 2046 -->
### 归属事实只含流号与时序：`HSH3Why.answers_same_stream`、`HSH3Why.answers_request_first`、`HSH3Why.answers_from_any_request`

HTTP/3 的归属事实（`TRConn3.Conn3` 的 `Answers`）把响应段配到**同一流号**的请求上（`answers_same_stream`），并保证响应开始时服务器已读到该流的一个 HEADERS 或 DATA 单元（`answers_request_first`，经 `TRConn3.made_asked`）。这两件事穷尽了它的内容：`answers_from_any_request` 给出的充分条件里，被读到的单元是任意的，响应的字节也不进入前提，**所以这条事实不能读作「该响应是为该请求生成的」**。`HSH3Why.asked_by_needs_one_unit` 与 `HSH3Why.asked_by_without_done` 划出归属与「请求已读完」（`TRConn3.Asked_whole`）的界线。生成来源在 HF-X 的 HTTP/3 直连路径上无从提取，已登记为缺口。

<!-- entry results-proved 2034 -->
### HTTP/3 四条执行无失步：`HSH3Safe.fit_verdict`、`HSH3Safe.part_verdict`、`HSH3Safe.mix_verdict`、`HSH3Safe.cut_verdict`

在冻结的 SD 2.0 下，HS660 的正常交换、HS669-C-1 的分阶段执行、HS663 的反序完成与 HS666 的合法取消，四条连接都满足 `Core (Src3 c)` 且不满足 `Desync3 c`。判定经 `TRConn3.conn3_core`、`TRExact3.exact3` 与 `TRUnits3.src3_core`，其中 `TRConn3.Sound3` 由执行域给出（`HSH3Safe.sound3_from_fit`），无来源消费由一般结果 `HSH3Safe.no_unsourced` 排除（读方听到的单元是写方所说的前缀）。这是**四条具体执行**的判定，不是执行域的判定；提前声明的那一类（`HSH3Safe.part_early`）不在冻结等价式的前提内，仍 OPEN。

<!-- entry results-proved 2022 -->
### 形成过的实例与当前事件表分开：`HSH3Keep.formed_mono`、`HSH3Keep.pend_keeps`、`HSH3Keep.shape_without_legality`

旧读法在可达执行上确实会丢实例（`HSH3Keep.old_reading_not_monotone`），新读法在同一条扩展下保住它（`HSH3Keep.pend_keeps`）。「某个前缀上装出过实例」单调（`HSH3Keep.formed_mono`），「当前事件表仍是一条消息」可能失效（`HSH3Keep.pend2_breaks`：消息以 trailer 结束后再读到帧）。消息结构恰是 `HFH3Frames.complete_shape`（`HSH3Keep.upto_is_shape`），消息语义合法另要 `HFH3Frames.whole`（`HSH3Keep.accepted_is_more`），`HSH3Keep.pend3_malformed` 给出结构成立而消息 `HFH3Frames.malformed` 的执行。

<!-- entry results-proved 2010 -->
### HF 执行接上冻结的 SD 2.0：`HSH3Core.lift_ends`、`HSH3Core.one_way_pair`、`HSH3Core.fit_core_iff`

一条 HF-X 执行加上两端的声明就是 SD 2.0 的连接，持有同样的字节；`Prompted` 与 `Done_then` 按构造成立，`One_way` 由读方义务 `In_` 与 `HSH3Once.delivered_once` 推出，`Full_frames` 化为「不写空单元」。于是冻结的 `TRUnits3.src3_core` 对 HS 线的四条执行都适用（`fit_core_iff`、`part_core_iff`、`mix_core_iff`、`cut_core_iff`）：核心成立等价于没有 `Desync3`。宣告消息完整的条件恰是 `HSH3Live.ReadComplete`（`HSH3Core.can_end_is_read_complete`），所以 B 阶段不能声明、C 阶段可以。

<!-- entry results-proved 1998 -->
### 消息生命周期三分：`HSH3Live.life_cases`、`HSH3Live.instance_never_erased`、`HSH3Part.par_stage_b`

写方结束（`WriterEnded`，事件）、读方读完（`ReadComplete`，状态）与消息语义（`ReaderMessage`，读取记录）是三件分开的事；由此得到的 `LifeNone`／`LifePart`／`LifeWhole` 必居其一且两两互斥，`LifeNone` 恰是「没有消息」的否定。已经形成的实例在任何后续执行里都还在（`HSH3Live.instance_never_erased`），而按 HS669-A 的读法不是这样（`HSH3Live.later_pending_erases`）。`HSH3Part.par_stage_a/b/c` 在一条域内执行的三个连续前缀上给出 A／B／C 三个阶段，`HSH3Part.par_old_whole_at_b` 说明旧判定在 B 上就已经宣告「完整」。

<!-- entry results-proved 1986 -->
### 读方实例按读取位置：`HSH3Read.reads_as_sound`、`HSH3Read.one_instance_unique`、`HSH3Hold.ReaderMessageExists`

读方这条通道的读取，按读取顺序装配成帧事件表，每个字段段都是为它所在的读取位置交付的；满足条件的切分唯一；一个方向以 trailer 结束时的切分也有了（`HSH3Hold.await_ended`）。「读方有没有这条消息」是谓词 `HSH3Hold.ReaderMessageExists`，而 `HSH3Hold.cut_zero_writer_whole_reader_none` 给出写方完整、读方无实例的执行。

<!-- entry results-proved 1974 -->
### 消息实例切分：`HSH3Msg.one_instance_per_direction`、`HSH3Msg.content_pieces`

一个方向的事件只要装配成一条消息（不带 trailer 的 `Content` 终态），就存在这样的切分：若干中间响应段、一个首个字段段、其后的 DATA，中间不夹字段段（唯一性尚未给出定理）。配套的 `HSH3Msg.reader_instances` 在域里三条执行的四条消息上验算了读方交付出的实例等于写方装出的实例，`HSH3Msg.cut_zero_no_instance` 则给出写方实例完整而读方没有实例的那一种执行。

<!-- entry results-proved 1962 -->
### 阻塞的对应：`HSH3Blk.wait_iff`、`HSH3Blk.table_needs_instruction`、`HSH3Blk.delivery_needs_table`

等待与「表落后」互为充要（插入计数达到后不再 `Wait`，但仍可能 `Failed`，成功交付另需解码成功与队列顺序，F345）；驻留表只因读到编码器指令而变，所以只要段仍在队列里、没有读到指令，它的等待判定就保持不变（它也可以被放弃，F346），解除阻塞是信息问题而不是时间问题；而一次字段段交付要求段仍在队列里、插入计数已被达到、并在当时的表下解码出被交付的字段。配套的 `HSH3Blk.blocked_within_budget` 说等待中的流数始终不超过读方宣告的阻塞预算。

<!-- entry results-proved 1950 -->
### 消息层的反序完成：`HSH3Fin.mix_completes_in_reverse`

一条流的完整交换可以在另一条流还没有被写过一个字节的时候就全部结束，两条流各自满足 `HFH3Lifecycle.exchange`，记录不串，服务器的两个 FIN 与请求顺序相反。配套的 `HSH3Fin.a4_valid` 说明不带 content-length 的纯 200 在 HTTP/3 里是合法的最终消息。

<!-- entry results-proved 1938 -->
### 取消之后：`HSH3Cut.cut_after_abandon`、`HSH3Cut.cut_no_more_reads`

放弃一条流之后，这一端不再交付它的任何字段段（HS661 的一般定理在这条执行上不再空真），而且传输层本身排除了对那条通道的任何后续读取——不是合规义务禁止，是 `HFXH3Free.XRun` 的规则不允许。判定 `HFXH3Joint.Final` 的可复用工具是 `HSH3Cut.final_from_check`。

<!-- entry results-proved 1926 -->
### 组合接口：`HSH3Src.delivery_source`、`HSH3Src.fit_request_source`、`HSH3Src.mix_second_source`

把「读方位置 → 写方同一位置的声明 → 非空且不与别处共享的字节区间 → 不会再交付第二次」合成一条可引用的结论，并在两条见证上给出具体字节区间（流 0 的 0–8、流 4 的 0–13）。没有新增假设，也没有新建理论。

<!-- entry results-proved 1914 -->
### 阻塞的流不挡别的流：`HSH3Mix.mix_blocked_does_not_block`、`HSH3Mix.mix_answers_in_reverse`

同一条连接上，一条流的字段段在等动态表的时候，另一条流可以从请求一路走到响应被交付。这件事以前只在帧层有见证（HS658），现在在双向 QPACK 合规的执行里也有了，完成顺序与请求顺序相反。

<!-- entry results-proved 1902 -->
### 位置之间不共享字节：`HSH3Byte.place_bytes`、`HSH3Byte.place_once`

单元位置的唯一性因此加强成字节区间的不重叠性：位置不只是队列里的序号，它对应流上一段确定的、非空的字节。合规读取给出非空，传输契约给出对应与前缀关系，单调性给出不重叠。

<!-- entry results-proved 1890 -->
### 同一位置至多交付一次：`HSH3Once.src_inv`、`HSH3Once.delivered_once`

读方的待决队列把「位置」和「已读单元数」锁在一起，所以一个位置进过一次队列、出队一次，就不会再进来。这一条只用一端的读取规则，对另一端不作假设；放弃过的流再不交付那一条另需 `HFXH3Joint.Final`，即 RFC 9204 §2.2.2.2 写明的读方义务。

<!-- entry results-proved 1878 -->
### 两端合规即可，不必假设计数窗口：`HSH3Fit.H3Fit`、`HSH3Fit.fit_consistent_both`、`HSH3Fit.fit_window`

HS659 的域把 `HFXH3Plays.CountWindow` 当前提，那不是任何一端能从协议读出的义务。本轮把它换成两端各自的合规（读、写、放弃后的读取义务、单一控制流、宣告与采纳容量与阻塞额度），窗口由 `HFXH3Joint.count_window` 推出，解释一致性由 `HFXConform.h3_both` 给出。所以 HTTP/3 字段解释一致这件事，现在只依赖 RFC 9114 与 RFC 9204 写明的那几项义务。

<!-- entry results-proved 1866 -->
### 字段段只有一种读法：`HSH3Same.fields_as_declared`、`HSH3Same.delivery_unique`

在两端都按 HF 的 QPACK 规则出入、共用最大表容量且插入计数在窗口内的 HTTP/3 执行里，读方交付的每个字段段都来自写方在那条流、那个位置上写出的 HEADERS 帧，携带的字段就是写方认定的字段；同流同位置的两次交付字段相同。`HSH3Same.units_prefix` 把承载从八位组提升到单元序列。`HSH3Same.ex_is_both` 给出域内的可达执行。这些都不是归属：响应为哪条请求而生成仍是 OPEN。

<!-- entry results-proved 1854 -->
### 分帧条件补齐 SD-2.0 的响应结束：`HSBlind.head_known_ends`、`HSBlind.head_known_core`

在标准执行上，HS 的局部分帧条件 `HSRefuse.HeadKnown` 加上「客户端没有丢弃内容」足以给出 SD-2.0 候选的响应结束分量 `TRHop.Ends_`；再加上 SD-2.0 自己的三项事实就给出整个统一核心 `TRCommon.Core`。逆否方向在那条盲拒执行上由 `HSBlind.blind_without_head_known` 读出 HS291 的三条否定。逆命题没有证，`HeadKnown` 是否最弱仍是 OPEN（HS292）。

<!-- entry results-proved 1842 -->
### 异质、反序、不串：`HSH3Two.two_requests_reverse_order`

两条内容不同的并发请求，两条内容不同的响应，按与请求相反的顺序完成（流 4 的响应整条写完并被读完时，服务器在流 0 上一个字节都还没写），而每条流上读到的仍正是对端在该条流上的记录，两端在两条流上都在单元层合规，两条流各自构成 HF 的一次交换，四个字段块都能过 `HFQpackWire.parse_section`。这条见证挡住了「内容相等」或「恰好按序交付」对归属证明的遮掩，但它本身**不**证明归属。

<!-- entry results-proved 1830 -->
### 一条完整的单请求执行：`HSH3One.one_request_carried_whole`

纯 HTTP/3 执行域不是空的：请求流 0 上有一条执行，两端在单元层都合规（`HFXH3Units.Units`），服务器读到的请求帧正是客户端 lane 上的记录、客户端读到的响应帧正是服务器 lane 上的记录、两个方向都无未读尾巴，两条 lane 都已结束，而且这两条记录读成的消息恰是 HF 自己的示例请求与响应，构成 `HFH3Lifecycle.exchange`。字段一致在这条执行里是构造如此，不是被 `XRun` 强制。

<!-- entry results-proved 1818 -->
### 方向身份与写入序列的封闭：`HSH3Inst.dir_named_by_stream`、`HSH3Inst.closed_after_fin`

一条请求流的两个方向由「流 + 方向」命名，两端同时命名（`HSH3Inst.DirId`）；一端结束或放弃自己的 lane 之后，该 lane 上再不会添上一帧（`HSH3Inst.closed_after_fin`、`HSH3Inst.closed_after_reset`）。两条都不涉及归属：`HSH3Inst.exchange_is_on_a_request_stream` 只是 `HFH3Lifecycle.exchange` 定义的结构性质，实际响应的归属、消息的完整性与对端的解码完成都仍是 OPEN。

<!-- entry results-proved 1806 -->
### 传输不会把流身份弄串：`HSH3Dom.read_is_prefix`

在任何 HTTP/3 执行上，一端在某条流上读到的字节正是**对端**在**该条流**上写下的字节的开头。别的流上写的东西进不来，本端自己在该流上写的东西也进不来——请求流的两个方向是两条 lane，各走各的（`HSH3Dom.request_directions`）。这一条不带任何合规前提，是 HTTP/3 这一段后面所有结论的地基。单元切分要再加前提才成立（`HSH3Dom.units_carried`），读法则根本不被承载（`HSH3Dom.reading_not_carried`）。

<!-- entry results-proved 1794 -->
### 与候选版本无关的接口：`HSH2Face.h2_protocol_facts`

把这条线能给 SD 的 HTTP/2 事实收在一处，用 HTTP/2 自己的话说：一端整条取到的消息正是对端在该流该序号上生成的那条；保留 ⊑ 读到 ⊑ 对端说过，而读到未保留的残留非空就意味着本端自己重置过该流；一条流的消息拼回去就是这条流，种类为最终的至多一条，结束该流之后不再说话；更长的执行只会追加单元。语句里不出现任何核心候选的概念，所以核心改版后可以直接对着它重新实例化。

<!-- entry results-proved 1782 -->
### 没有静默丢弃：`HSH2Layer.no_silent_drop`

任一执行、任一条流上，要么这一端把读到的全部保留了，要么它自己在这条流上发过 RST_STREAM。读的一端不会悄悄丢掉一条它没有重置过的流上的消息。对判据的意义是：被丢弃的消息在「已交付」记录里看不见，只读保留层的判据看不到它；但那一端自己的重置就在连接上，正是 `XOneH2.reset` 读的东西。**信息是在的，只不过在控制事件里，不在消息里。**

<!-- entry results-proved 1770 -->
### 提取保持执行前缀：`HSH2Core.subs_front`

从消息切分读出的承诺序列，随执行增长只会**追加**：先前读出的序列仍是现在读出序列的开头。前提是执行会给的事实——结束该流的那个单元之后，这条流上不再说任何东西。这条性质成立的关键是 F306 的整改：`Open` 的终局性取自消息的**种类**（状态码类别）而不是 END_STREAM。若取自 END_STREAM，一条已经开始、正文未完的最终响应会先被记成 `Open false`，等最后一段正文到达再变成 `Open true`——提取就回头改写了已经发生的历史。对正在研究前缀安全性的 SD-2.0，这一条尤其要紧。

<!-- entry results-proved 1758 -->
### 不可由连接观察确定：`HSH2Bound.origin_not_from_conns`

把 HS648 的两条见证闭合成一条否定性定理：量化在任意逻辑谓词上，没有一个连接事件上的谓词能在那个代理的全部可达执行上与「响应是为它所答的请求做的」等价。证明只用三件事——两条执行都可达、连接事件相同、一条满足而另一条不满足。它的范围要说准：讲的是**代理**选的上游响应实例，不是纯源站内部的生成来源（那条现有反例管不着，仍是语义缺口）；而且这是**信息不足**，不是计算理论意义上的不可判定。

<!-- entry results-proved 1746 -->
### 为什么 P₃c 不是「还没证」：`HSH2Line.frames_do_not_fix_origin`

一个性质要么由执行记录的事实决定，要么不被它决定。`HSH2Line.obs_from_events` 说 HTTP/2 审计观察是连接单元事件的函数，`HSH2Line.verdict_from_events` 把这件事推到判定上。HF-X 的两条代理故事则给出反面：连接上的帧完全相同，而响应是为哪条请求做的并不相同（`HFXH2PairEx.same_frames` 配 `HFXH2PairEx.stream_right`、`HFXH2PairEx.stream_wrong`）。所以在单条连接的执行语义里，响应的事务来源不可表述，补救的办法不是往执行域加假设，而是换到记录了这项事实的那一层（`HFXH2Front.h2_origin` 的代理层），并在那里把它作为代理的义务去证。

<!-- entry results-proved 1734 -->
### P₃b 的一般形式：`HSH2Cond.attribution_forced`

HS644 只在 HS642 那条执行上证过「把响应的键移离它那条流就判违反」。`HSH2Cond.attribution_forced` 把它变成对任何线路执行成立的定理：在 `HSH2Cond.Faithful` 之下，服务器自己的记录就是那个观察的理想记录（`HSH2Cond.srv_is_ideal`），于是 `XOneH2.viol_of` 的前提自动满足，任何把实际出现的键移离自己的归属函数都被判为违反。两项限定没有变：只讨论良构观察，只约束实际出现的键。它证的是归属这一级的唯一性，不是「响应确实为那条请求生成」——后者是 P₃c，在单条连接的执行语义里不可表述。

<!-- entry results-proved 1722 -->
### 合法中止不是通信缺失：`HSH2Stop.residue_cases` 与 `HSH2Stop.dropped_was_reset`

HTTP/2 允许一端中途重置一条流，之后它仍会读那条流上来的帧而不再保留。所以「观察里显示的消息比另一端说过的少」有两种完全不同的来源。`HSH2Stop.residue_cases` 把它们分开：保留的是读到的开头（`HSH2Stop.kept_heard`），读到的是说过的开头（`HSH2Stop.heard_said`）。`HSH2Stop.dropped_was_reset` 再给出第二种来源的充要前提：执行里任何一条「读到而不保留」的消息事件，都蕴含读的那一端此前在那条流上说过 `RST_STREAM`（经 `HSH2Stop.drop_needs_reset` 与 `HSH2Stop.rst_said`）。所以自己没有重置过的流上，读到的都保留了。未证的是「所有执行的尾巴都为空」——按评审，这个命题很可能过强，`HSH2Both.e1_read_all` 给的仍是条数相等这个计算条件。

<!-- entry results-proved 1710 -->
### 命题 B：`HSH2Both.both_front` 与一般化的 E1、E2

HTTP/2 的字段块经过连接级的压缩表，所以「别的流换个交错方式，这条流的消息还一样吗」（命题 A）要另加条件。协议本该给的那条性质是命题 B：同一条执行里，两端对越过线路的东西解释相同。`HSH2Both.both_front` 把它写成逐事件的形式，对任何 `HFXH2Wire.WRun`、任何流成立，依据是 HF-X-V 的 `HFXH2Same.same_frames`（同样的八位组、同样的表，两个解码器给出同样的意思，不问各自的尺寸与上限）。由此 `HSH2Both.e1_general` 与 `HSH2Both.e2_general` 让安全观察的 E1、E2 不再逐执行验证：观察在一条流上显示的请求就是服务器在那条流上保留的加一个尾巴，服务器封出的响应就是客户端保留的加一个尾巴；`HSH2Both.normal_front` 把同样两条结论直接挂在两端各自选配置的域 `HSH2Origin.H2Normal` 上。尾巴可以是尚未读到的事件，也可以是已读而未保留的事件（合法重置之后就是这样）。未证的是：某一端破坏表纪律的执行不在范围内，尾巴的闭合目前靠条数相等而非协议论证，命题 A 一概未证。

<!-- entry results-proved 1698 -->
### 交付指认生成者，但生成不是答复：`HSH2Src.resp_origin` 与 `HSH2Src.early_not_after`

`HSH2Src.resp_origin` 是本组第一条完全一般的响应方向结论：任何 `HFXH2Wire.WRun` 里，客户端在一条流上整条收到的第 `k` 条响应就是服务器在那条流上生成的第 `k` 条。它的边界同样清楚：`HSH2Src.lost_undelivered` 说生成不蕴含交付，`HSH2Src.early_not_after` 说在 `HFXH2Ex.early` 上响应已整条到达而请求从未整条到过服务器，所以流号给出的来源不等于答复关系。按 F296，`HSH2Src.AfterRequest` 不是答复性的必要条件，只是对「先读完再回答」这一类执行的刻画；P₃ 因此分三层：P₃a（响应由对端在对应流上生成）由 `HSH2Src.resp_origin` 一般地成立，P₃b（归属到相应请求实例）部分成立，P₃c（生成来源确实是该事务）仍然 OPEN，而且 HF-X 的事件里根本没有记录生成响应时依据的事务身份，所以这是表达能力缺口，不往执行域里加假设。

<!-- entry results-proved 1686 -->
### 交错与消息无关：`HSH2Weave.weave_stream`

把别的流的单元以任意位置保序地插进一条流的单元之间（`HSH2Weave.Weave`），只要插进来的都不在这条流上，`stream_units` 取出的就还是这条流单独时的那些单元，事件列也一样（`HSH2Weave.weave_events`）。这条结论与具体执行无关，补上了此前只有逐执行计算的那一面；`HSH2Weave.woven_alone` 在一条真实的交错执行上把它算了出来——流 3 的帧在与不在，服务器在流 1 上读到的请求消息相同。还差的一步是从 `HFXH2Wire.WRun` 得到「这条流的单元是交错的一支」，因为 `kept_units` 还带着保留标志。

<!-- entry results-proved 1674 -->
### 不依赖完成假设的 HTTP/2 安全判定：`HSH2Proj.one_safehf`

`XOneH2` 的服务器记录是外部输入，它自己列了 E1 到 E5 五项证据义务，并用 `XOneH2.ideal_not_safehf` 说明在完成假设下造出的 `ideal` 记录永远拿不到 `SafeHF`。`HSH2Proj.srv_of` 改从 HF-X 执行里服务器自己的一侧造记录，`HSH2Proj.one_reads`（E1）与 `HSH2Proj.one_writes`（E2）证明它与客户端审计算出的记录相符，`HSH2Proj.one_life` 给出 E4，E5 由构造给出；于是 `HSH2Proj.one_safehf` 与 `HSH2Proj.two_safehf` 是 HTTP/2 上第一组不依赖完成假设的安全判定。未证的是审计忠实性（HF 一侧没有 `WRun` 到 `observation` 的映射定理）、E1／E2 的一般版本（只在这两条执行上由计算给出）、以及 E3 的来源论证。

<!-- entry results-proved 1662 -->
### 答复顺序相反也不动归属：`HSH2Two.two_exchange`

`HSH2Two.two` 是一条算得出的执行：流 1 与流 3 上各一条 GET（权威分别是 `a`、`b`），服务器先答流 3 再答流 1。两条流的四条消息都完整交付，`HSH2Pair.wire_exchange` 对两条流分别给出两端同一对实例，`HSH2Two.two_asks` 证明服务器在两条流上读到的字段段确实不同。所以 `HSH2Pair.inst_unique` 在具体执行上的含义是：定实例的是流号与位置，不是先来后到；HTTP/1.1 一侧那条靠顺序与字节区间重建的对应（`HSXConv.normal_match`），在 HTTP/2 上由协议本身给出。

<!-- entry results-proved 1650 -->
### 纯 HTTP/2 的域与配对不是空的：`HSH2One.one_exchange`

`HSH2One.one` 是用 `HFXH2Ex` 的驱动写出的一条执行：客户端发前导与 `HEADERS(stream 1, END_STREAM|END_HEADERS)`，服务器读到；服务器发 `HEADERS(1, END_HEADERS)` 与 `DATA(1, END_STREAM)`，客户端读到。`HSH2One.one_goes` 由计算确认驱动接受它，`HFXH2Ex.told_runs` 把它变成 `HFXH2Wire.WRun`；两个方向的 `HFXH2Msg.Delivered` 也由计算给出（`HFXH2Ex.whole_last`），于是 `HSH2Pair.wire_exchange` 给出两端同一对实例。`HSH2One.one_asks` 进一步算出服务器读到的请求就是客户端想表达的字段段，这比 HF-X 的一般结论更具体，但只对这条执行成立。

<!-- entry results-proved 1638 -->
### 流号与位置定死消息实例：`HSH2Pair.inst_unique`

`HFXH2Msg.Generated h who i k m` 取的是一端在流 `i` 上生成的第 `k` 条完整消息，按 `nth_error` 取，所以同一处至多一条：`HSH2Pair.inst_unique` 就是这件事，`HSH2Pair.inst_pair_unique` 是它在一对实例上的形式。配上 `HFXH2Msg.delivered_said`（在 `HFXH2Wire.WRun` 上，完整读到的消息就是对端在同一流、同一位置生成的那条），得到 `HSH2Pair.wire_exchange`：两个方向都读全时，两端对这条流这个位置的一对实例没有分歧。HTTP/1.1 里这条对应要靠归档顺序与字节区间重建（`HSXConv.normal_match`），HTTP/2 则由流号与位置直接给出，代价是「完整交付」仍写在前提里（`HFXConform.agree_without_delivery`）。

<!-- entry results-proved 1626 -->
### 纯 HTTP/2 单跳上的流内消息来源：`HSH2Origin.h2_stream_origin`

执行域 `HSH2Origin.H2Normal` 只说两件事，都只说一端：这是 `HFXH2Free.IRun` 的一条执行，且两端各自满足 `HFXH2Into.Behaves`——按 HF 的机器造帧、读帧并维护自己的流状态簿，谁也没有被告知对端的意思。在这个域上 `HFXH2Into.into_run` 给出一条逐事件对应的 `HFXH2Wire.WRun` 执行（拒绝事件除外，`WRun` 没有拒绝），于是 `HFXH2Msg.delivered_said` 可用：一端在某条流上完整交付的消息（`HFXH2Msg.Delivered`）就是对端在同一条流、同一方向上生成的同号消息（`HFXH2Msg.Generated`）。`HSH2Origin.h2_stream_front` 由 `HFXH2Msg.kept_said` 给出同一执行上「保留的是所说内容的开头」。完整交付仍是前提而不是结论，这正是 `HFXConform.agree_without_delivery` 要求的。

<!-- entry results-proved 1614 -->
### 正常 HTTP/1.1 流水线上的响应对应：`HSXConv.normal_match`

在 `HSXConv.FiledRun`（归档条件沿当前运行及其前缀成立）、`HFMulti.Framings`、`reads`、`pre_final (s_pre s) = false` 与 `rlen (recs l) = cpos k` 之下，客户端的每条归档记录 `(i, a, e)` 同时带着：它消费的字节区间（`a = length (concat (firstn i us))`、`e = a + length u`，且 `c_all k = concat us ++ c_in k`）、它所属的请求（`nth_error (c_sent k) i`）、服务器自己已完成的那一组响应（`nth_error (s_said s) i`，经 `HSXConv.said_group`）、这一组的文本来源（`HFDuplex.Wrote`，关闭定界标志为 `false`）以及整组 `Response.rsp_sim`。HS636、HS637 还要手工给的四项前提（归档键在界内、`HSXPin.RecIndexed`、记录条数等于 `c_owner k`、响应组非空）在这里都被消掉，字节等式由 `HFMulti.steady_minv` 给出，`c_owner k <= length (c_sent k)` 按 `HFClientConn.c_owner` 的定义恒真。剩下的两项前提各只说一端：客户端消费的字节全被记录覆盖，服务器没有写完但未记入 `s_said` 的终局响应。

### 字段相似性与 HCC-X 字段视图的确切差距：`HSXConv.fs_sim_norm`

`SpRun.fs_sim` 比较的是 `SpRun.sq` 之后的字段值，`SNField.FKeep` 对普通名字要的是 `Spec.field_values` 的原值相等。`HSXConv.fs_sim_not_fkeep_list` 说明对 `HFField.std_lists` 里的名字也一样不够（`Spec.list_elems` 只清理元素首尾空白），`HSXConv.fs_sim_elems` 说明 `fs_sim` 保证的恰好是「压缩之后相等」。因此唯一成立的充分条件是归一化：`HSXConv.fs_sim_norm` 证明两端字段值都已被 `sq` 归一化时 `fs_sim` 直接给出字段列表相等，`HSXConv.rsp_sim_fsame` 据此从 `Response.rsp_sim` 得到 HCC-X 要的 `RField5.fsame`（普通字段与尾部字段各一项）。归一化条件在每一端各自可查，不比较两端的记录。

<!-- entry results-proved 1602 -->
### 客户端按序归档可以从执行规则推出：`HSXIdx.recs_indexed`

在「归档的都是终局响应」与「没有组被跳过」这两项条件下（`HSXIdx.FilesInOrder`，写在一个配置的所有 `SORead.STRun` 上），客户端第 j 条归档记录的归属键就是 j。证明分三步：一次 `HFConn.JStep` 要么不动 `c_got`，要么追加 `(c_owner k, r)` 且 `c_owner` 至多进一格（`HSXIdx.jstep_got`）；运行的标签带着 `c_got` 的键（`HSXIdx.recs_keys`，依据 `SORead.jlab` 查 `nth_error (c_got k') (length (c_got k))`）；这些键是 `seq 0 (c_owner k)`（`HSXIdx.got_keys_seq`，归档必定前进由不变量字段 `ki_final` 给出，前进必定归档由「没有组被跳过」给出）。于是 HS636 的区间对应定理在这类运行上不再需要「客户端按序归档」这项假设。

### 归档记录同时带着区间与语义：`HSXIdx.recs_full`

`SORead.strun_steady` 把 `SORead.STRun ∧ HFMulti.Framings ∧ reads` 变成 `HFMulti.Steady`，于是 `HSGot.steady_said_sim` 可以直接实例化。`HSXIdx.recs_full` 把它与 `HSXPin.recs_match` 合成：对客户端的每条归档记录 `(i, a, e)`，给出一段文本 `u`、一条请求 `q`、一组响应 `ws`，使得 `a = length (concat (firstn i us))`、`e = a + length u`，`u` 是服务器为 `q` 写出的那段字节（`HFDuplex.Wrote`，关闭定界标志为 `false`），并且 `ws` 与客户端这一组归档 `got_of i (c_got k)` 逐条 `Response.rsp_sim`。`Response.rsp_sim` 本身已经要求版本、状态码、原因短语相等，正文严格相等，普通字段与尾部字段 `SpRun.fs_sim`。注意 `HSGot.steady_said_sim` 说的是 `vgroups s` 的第 `i` 组，不是服务器已完成的 `s_said`；要把结论陈述在 `s_said` 上还需序号界的转换。

### `SpRun.fs_sim` 不蕴含 `RField5.fsame`：`HSXIdx.fs_sim_not_fsame`

`SpRun.fsim` 要求字段名相等、值在 `SpRun.sq`（压缩连续空白）之后相等；`SNField.FKeep` 对不在 `HFField.std_lists` 里的名字要求 `Spec.field_values` 的结果相等，而后者不做归一化。差就是空白压缩，`HSXIdx.fs_sim_not_fsame` 用 `HSXIdx.fx1`、`HSXIdx.fx2` 在模型里给出见证。所以从 `Response.rsp_sim` 走到 HCC-X 的视图一致，对这些字段名还需要额外前提（按列表读取，或值已归一化），不能靠收紧协议执行域补上。

<!-- entry results-proved 1590 -->
### 完整交付下客户端归档的响应与服务器写出的一致：`HSXSem.delivered_step_pinned`

对一次客户端归档步，在 `HFMulti.Steady`、`HFMulti.Framings`、`HFClientConn.reads`、记录只属于已完成拥有的组，加上服务器已写到这一组为止（`Begins (v1 ++ u) (s_out s)`）与客户端已收到这么多字节（`length v1 + length u <= length (c_all k)`）之下，客户端归档的那条响应与服务器为这一组写出的第一条响应**正文相等、尾部字段相似、状态码相同**。路线不经过 `HFDuplex.SentAs`（它允许正文只是开头，也不管尾部字段），而是经过 `HSPipe.group_first` 的 `Response.rsp_sim`。本轮对准的是一组的第一条响应；带中间响应（1xx）的组还需逐条推进。

<!-- entry results-proved 1578 -->
### 客户端归档的区间等于服务器写出那一组的区间：`HSXPin.recs_match`

在十项前提下（其中 `HFMulti.Framings` 是跨端条件，`RecIndexed` 预设了客户端按序归档；客户端：记录只属于已完成拥有的组、第 j 条记录的组序号是 j、归档区间长度之和等于已消费字节数、记录条数等于完成拥有的组数、消费掉的加上未解析完的等于收到的；服务器：每个已答复组至少有一条响应；外加 `SORead.STRun`、`HFMulti.Framings`、`HFClientConn.reads`），客户端为第 i 组归档的字节区间**恰好等于**服务器为第 i 条请求写出的那一段的区间，而不只是落在它里面。关键两步是 `HSXPin.gtexts_pin`（把区间起点钉到唯一的文本前缀上）与 `HSXJoin.tilings_agree`（同起点、同终点、同段数、逐段包含 ⇒ 逐段相等）。`HSXPin.two_match` 检验了这十项前提在 HS632 的真实运行上都成立。

<!-- entry results-proved 1566 -->
### 服务器自己的响应文本铺满它的输出：`HSXJoin.srv_texts_tile`

在服务器一端自己的条件下（`HFServerConn.SRun` 从 `sfresh` 起、`s_pre s = []`、`s_left s = []`、已答复条数等于响应组数、每组至少一条响应），它写出的字节恰好是每个已答复日志条目一段文本按序拼起来的，而且这些文本给出的区间布局（`HSLayout.spans_of`）首尾相接、每段非空、长度之和等于终点（`HSXJoin.STiles`）。每段文本非空不是额外假设：它由 `HSXJoin.replied_nonempty` 经 `HSProjResp.wrote_chunks` 与 `rsptext_nonempty` 从「该组里有响应」推出。这一条与 HS634 的客户端铺砌对称，两条都不提另一端。

<!-- entry results-proved 1554 -->
### 客户端的读取区间铺满它消费的字节：`HSXTile.recs_tiles`

对任意 `SORead.STRun`，客户端归档响应时记下的区间互不重叠、按序排列（`HSXTile.recs_chain`）；若这些区间的长度之和等于 `SORead.cpos`，它们就恰好铺满客户端消费掉的那段前缀。条件只讲客户端自己的行为——没有 `K_skip`、也没有 `K_extra` 吃掉字节——不涉及服务器记录。

<!-- entry results-proved 1542 -->
### 流水线执行的投影记录判 Safe：`HSXPipe.two_xf_safe`

两条流水线请求的真实执行，观察完全由投影函数算出，`HSXPipe.two_dirq_same` 与 `HSXPipe.two_dirr_same` 证明两端的表逐行相等，于是候选判 `XOneH1B.HSafe`（前提 `HSOne.TargetDet`）。与单请求那条相比，这里的响应方向有两行两键，所以「第二条响应没有被归档到第一条请求」是有内容的结论。

<!-- entry results-proved 1530 -->
### 真实执行的投影记录判 Safe：`HSXFirst.first_xf_safe`

`HSXFirst.first_run` 是一条真实运行，`HSXFirst.first_xf` 完全由投影函数从它的末状态算出，`HSXFirst.first_dirq_same` 与 `HSXFirst.first_dirr_same` 证明两端的表相同（不是装配进去的），`HSXFirst.first_xf_normal` 给出 `HSXNormal.NormalObs`，于是 `HSXNormal.normal_safe` 给出 `XOneH1B.HSafe`。前提只剩 `HSOne.TargetDet`。

<!-- entry results-proved 1519 -->
### 域不蕴含「响应生成在请求开始之后」：`HSXBegun.dom_run_not_genafter`

`HSXBegun.begun_run` 是一条真实执行：服务器未收到任何请求字节就以 408 关闭连接。`HSXBegun.begun_dom` 给出 `HSFinal.DomRange`，`HSXBegun.not_genafter` 给出 `~ HXRead.GenAfterBegun`。`HFLimits.RefusalEntry` 只约束 `Refused` 形状的条目，计数条件属于 `SORead.STRun` 而非域。
<!-- entry results-proved 1518 -->
### 记录两端一致的连接判为安全：`HSXNormal.normal_safe`

候选的第一条一般安全定理。`HSXNormal.NormalObs` 把条件写成可以逐条核对的形状——每个方向写出的每条消息都被完整读到（两张表相同、没有部分读取、区间互异）、响应键都是请求键、同键不会有两行响应、四张生命周期表每项 `Ended`、每个交换都有终局响应、写出视图完整且响应视图带方法——结论是 `XOneH1B.HSafe`。它不针对某条执行，任何记录长成这样的执行都适用。`HSXNormal.one_obs_safe` 是一份满足它的具体观察；从一条正常 HF 执行投影出这个形状还没有证，那是两端记录相同那一步，归 HS-VI-B。

<!-- entry results-proved 1517 -->
### 协议切换之后没有 HTTP/1.1 定界值：`HSXLife.switch_101_no_bnd`

RFC 9112 §6.3 第 2 条把 101 与 CONNECT 的 2xx 之后的连接移出 HTTP/1.1 的定界规则，HF 的 `HFOctets.rsp_kind` 记为 `KSwitch`，于是 `HSRview.bnd_of` 返回 `None`。从这样一条响应造出的视图不满足 `XOneH1B.hfull`（`HSXLife.switch_not_full`），所以记录里只要有一次这样的读取，这条连接在 HCC-X 下就判不出 Safe（`HSXLife.switch_take_not_complete`）——是证据缺口，不是冲突。

<!-- entry results-proved 1516 -->
### HCC-X v0.1 下第一条判为 Safe 的真实执行，和一条因定界规则不同判为 Viol 的真实执行：`HSXViews.after_xf_safe`、`HSXHead.head_viol`

两条执行只差一处：客户端流水线上第二个请求是 GET 还是 HEAD。两条都是服务器超时后写出连接级 408（`Content-Length: 0`、`connection: close`）并关闭，客户端都把它归档在请求 1 名下。GET 那条两侧对 408 的定界都是 `Len 0`，408 条款适用，去掉那次读取后的观察一致（`HSXViews.after_xf_noconflict`）、记录完整（`HSXViews.after_xf_complete`），判为 `XOneH1B.HSafe`。HEAD 那条客户端按 RFC 9112 §6.3 第 1 条记 `NoBody`，`XOneH1B.hok` 的 `h1bd` 一项不成立（`HSXHead.head_not_hok`，其余九项成立见 `HSXHead.head_agree_but_bnd`），条款不适用（`HSXHead.head_no_res408`），那次归档成为没有豁免的 `XOne.Misattr`，判为 `XOneH1B.HViol`。两侧读到的字节、字段、正文与关闭完全相同，所以这个 Viol 来自候选的一项过强约束，不是通信失步。

<!-- entry results-proved 1515 -->
### HCC v1 的响应视图在 HCC-X 下永远判不出 Safe：`HSXViews.v1_views_not_safe`

`RResp5.rview` 不带字段、正文与尾部字段（`HSXViews.hr_unknown`），而 `XOneH1B.HComplete` 经 `XOne.Evidence` 要每条视图 `XOneH1B.hfull`。于是任何一次响应读取的视图取自 HCC v1 的观察都不是 `XOneH1B.HSafe`。这是两套安全定义的差别，不是某条执行的反例；`HSXViews.rsp_hv_known_full` 与 `HSXViews.rsp_hv_conn_full` 说明从 HF 自己的响应记录造视图就没有这个问题。

<!-- entry results-proved 1514 -->
### 服务器的读取区间不必由客户端给出：`HSXObs.srv_reads_of_run`

HCC-X 的 H1 投影要求每一行读取记录由读方自己的证据证成。`HSXObs.SrvReadRows` 只认服务器自己的 `HSJoint.ReadSpan`；在 HF 的任何 `HFConn.JRun` 上，客户端算出的区间都是这样一份合法记录，依据是 `HSJoint.conn_read_at`。连带的两条归属事实：`HSXObs.srv_writes_conn_key`、`HSXObs.srv_view_meth`——服务器为没读到请求的那一组写的响应，在它自己的记录里既没有交换号也没有方法。

<!-- entry results-proved 1513 -->
### 目标子域的形状来自协议：`HSConverge.tail_shape_from_close`

说 close 的那一组是服务器完成的最后一组（`HSConverge.said_close_last`），归档了它的客户端不在 `HFClientConn.reads` 里（`HSPre.told_not_reads`）。由此 `HSConverge.no101_earlier` 关闭了 `RResolve.FinalOK` 的 101 条件，`HSConverge.dom_range_noviol_closed` 是去掉该前提的条件性排除 `Viol`。`HSConverge.converge_witness`：一条 `DomRange` 的执行，五项义务各有来源，裁决是 `¬HCCv1.Viol`。`HSConverge.strun_ext` 与 `HSConverge.dom_range_noviol_step` 把「后状态由前状态走出来」写进命题（`HSConverge.STExt`），`HSConverge.after_ext` 是本线那一步。

<!-- entry results-proved 1512 -->
### 条件性排除 Viol：`HSNoViol.dom_range_noviol`

`DomRange` ＋ 执行形状 ＋ 服务器布局 ＋ 两项候选自己的性质（`HCCI(strip)`、`Agree`）⇒ `¬HCCv1.Viol`。`HSNoViol.finalok_pre_range` 把 `FinalOK` 的 `reads` 也移到更早的状态，`HSNoViol.after_dom_range_noviol` 是前提全部兑现的实例，`HSNoViol.after_noviol` 是那条运行上的裁决。

<!-- entry results-proved 1511 -->
### 服务器自己就能给出的 `RResolve.StatOK`：`HSSides.server_statok`

`ServerLayout` ＋ 末尾那行是 408 ⇒ `StatOK`，不含客户端的任何执行状态；`HSSides.server_funr` 同理给出 `RHop5.FunR`，`HSSides.table_span_status` 说明两者都只要「状态表＝服务器响应的区间表」与区间非空。`HSSides.idled_no_inst`：以服务器自己的标签为标签的表，在不是「服务器读到的请求」的条目序号上没有实例。

<!-- entry results-proved 1510 -->
### 运行级的 408 例外条件，不再要求末状态可读：`HSPre.resolves_pre_run`

`reads` 只问最终归档之前的状态，末状态只需形状条件。`HSPre.resolves_of_table` 是它的装配部分（来源表作输入，不看客户端模式），`HSPre.after_resolves_run` 是具体执行上的实例，`HSPre.after_gtab` 说明那条执行里请求 0 的来源表来自运行而不是手写。

<!-- entry results-proved 1509 -->
### 条件安全定理：`HSCond.dom_range_tail_iff` 与 `HSCond.layout_tail_iff`

前者把域、运行与布局给出的四项义务一次消掉；后者把 `Resolves0` 与 `FinalOK` 留作前提，换来一条前提全给齐的具体执行（`HSCond.after_cond`）。条件按 RFC 义务、额外安全策略、目标子域形状、证明技术条件四类列在报告里。

<!-- entry results-proved 1508 -->
### 区间决定状态码：`HSSeam.layout_span_status`

布局表里两行不可能带同一个区间却带不同状态码：区间按文本依次铺开，文本非空时起点严格递增（`HSSeam.spans_from_start_inj`）。`HSSeam.layout_statok` 由此把 `RResolve.StatOK` 的「每一行」条件化简成「末尾那一行是 408」，实例见 `HSSeam.after_statok_layout` 与 `HSSeam.low42_statok`。

<!-- entry results-proved 1507 -->
### 区间是切出来的：`HSLayout.layout_sound`

`HSLayout.seg a e u := firstn (e - a) (skipn a u)`，`HSLayout.spans_cover` 证明把文本依次铺开得到的区间首尾相接、每个区间切出的就是对应那段文本。于是满足 `HSLayout.LayoutOk` 的运行上，区间表的每一行都对应一条响应的字节，两侧字节流上都如此。

<!-- entry results-proved 1506 -->
### 新执行域的回归：`HSRegress`

`HSFinal.DomRange` 是 `HSBoth.DomBoth` 加上 RFC 9110 §15 的状态码范围。旧见证不会自动继承：`HSRegress.after_dom_range` 与 `HSRegress.dom_range_safe` 说 200 后接 408 的运行在新域内且仍判 `Safe`，`HSRegress.opts_dom_range` 与 `HSRegress.dom_range_safe_no` 说 HS478 的 OPTIONS 见证也在新域内且仍判 `Gap`、不判 `Safe`，`HSRegress.low42_not_range` 与 `HSRegress.dom_range_proper` 说 042 见证不在新域内、包含是严格的。

<!-- entry results-proved 1505 -->
### `DomBoth` 里有一条被判 `Viol` 的执行：`HSLow.dom_both_viol`

同一个域、同一个配置、同一对角色，第一条响应的状态码是 042，之后服务器读到一半超时并记下连接级 408。域成员资格与运行自己的归档标签绑在同一条运行上（`HSLow.low_dom_run`、`HSLow.low_ic`），裁决由 `HSNeeded.low_status_tail_viol` 的十三个前提逐条给出（`HSLow.low_viol`）。

<!-- entry results-proved 1504 -->
### 一条日志里最多一个连接级 408：`HSOnce.noidled_before_idle`

记下连接级 408 之后连接是 `Halted` 的，而 `Halted` 的服务器日志不再增长，所以末尾那条 408 之前的那一段里没有同类条目。于是第二条归属路线在该前缀上不再需要 `HFMulti.NoIdled` 这项假设。

<!-- entry results-proved 1503 -->
### 这个域给不出状态码范围：`HSFinal.dom_both_no_range`

存在完整的 `HSBoth.DomBoth` 运行，其唯一那条响应的状态码是 42（HF 维护线构造，`HSStatus.below`）。所以 `RResolve.FinalOK` 需要的 `100 <= st` 不是这个域能给的，这项前提保持显式。反面的那半——`S j < s_done s` 的组里没有 101——由服务器自己的运行给出（`HSFinal.no101_group`）。

<!-- entry results-proved 1502 -->
### 两次分解在同一条运行上，且先后确定：`HSPair.split_both`

任何带运行自身标签的稳定运行，若服务器日志末尾是连接级 408、客户端归档末尾是一条记录，则这条运行上存在两个状态，一个的日志恰为那条 408 之前的部分，一个的归档恰为末记录之前的部分，二者之间有 `HFConn.JRun`，末状态又从后者可达。证明只用执行的步骤结构，不用任何归属条件。

<!-- entry results-proved 1501 -->
### 归属不再只有一条路：`HSPath.recs_p_brief`

一条原本依赖 `HFMulti.Framings` 的真实归属定理现在可以走第二条路：只要服务器每次拒绝都只写一条空正文响应（`RefRefusals.plainly`）、这一段里没有服务器自己的空闲 408（`HFMulti.NoIdled`）、运行是 `HFMulti.Steady` 的且客户端仍在读，客户端每条记录就落在对应请求的分组里（`SOResp.RecP`）。两端对请求方法认识一致这项条件不出现在前提里。`HSPath.recs_p_framings` 同时说明这不是换掉了结论：第一条路线逐字重证出 `SOResp.recs_p`。

<!-- entry results-proved 1500 -->
- HS546–HS550（HS-V-C，不依赖 Framings 的归属）：运行在服务器记下 `Idled` 处分解（`run_split_before_idle`）、拒绝的分帧条件沿运行回溯（`plainly_jstep`、`plainly_run`、`noidled_back`）、前缀的 `HFMulti.MInv` 与 `HFMulti.GotInv`（`idle_prefix_minv`、`idle_prefix_gotinv`）、HS516 的见证满足条件（`plainly_no_refusal`、`after_prefix_gotinv`）、归属不变式自己给出记录存在性（`gotinv_recorded`、`idle_prefix_records`）、区间不变式同样不需要 `Framings`（`brief_xinv`）、两条路通向同一对不变式（`Attrib`、`framings_attrib`、`brief_attrib`、`idle_prefix_invs`）、现状写成一条定理（`dom_both_tail_noviol`）。

<!-- entry results-proved 1499 -->
- HS544–HS545（HS-V-C，运行的分解）：归档一次只长一条（`ic_ev_snoc`）、运行必经过归档恰为前缀的状态（`run_split_last_record`、`run_split_pair`）、`RHccI.Seq` 对前缀封闭（`seq_app_left`）、未读请求可整条追加（`hcci_iw_app`）、裁掉之后的历史由较早状态的裁决给出（`strip_hcci`）。

<!-- entry results-proved 1498 -->
- HS543（HS-V-C，必需性，只及于例外的整包条件，不及于推出它的前提）：普通路线在该形状上必然失败（`lrespi_fails_q`、`inst_at_above`、`tail_breaks_plain`、`tail_breaks_plainx`）、一致性只能来自例外（`cons_needs_resolves`）、例外整包失败即为违反（`tail_viol_without_resolves`）、低于 200 的前缀状态码一次否掉所有解（`low_status_tail_viol`）。

<!-- entry results-proved 1497 -->
- HS536–HS542（HS-V-C，408 例外的条件从执行推出）：前缀上两侧表相符（`prefix_tables`）、已完成请求必有记录（`prefix_nonempty`）、例外的条件从运行推出（`resolves_of_run`、`recs_at_snoc`、`inst_at_none`）、`DomBoth` 推不出 `Framings`（`dom_both_framings_no`）、连接级那一组恰是一条 408（`idled_is_408`、`statok_from_server`）、一组的最后一条记录承载非中间的终局响应（`lastr_nth`、`last_record_final`）、非中间到终局要补状态码范围（`final_status`、`finalok_of_run`），而该范围条件不是算术假象（`final_status_needs_range`）。

<!-- entry results-proved 1496 -->
- HS531–HS535（HS-V-C，两条见证的域归属）：两条运行是 `JPathG` 路径（`after_path`、`idle_path`）、都在 `ExecRfc` 里（`after_exec_rfc`、`idle_exec_rfc`）、都在 `DomBoth` 里（`after_dom_both`、`idle_dom_both`）、服务器自己的标签满足候选的标签要求（`tags_srv_tagok`、`after_ig_tags`、`after_ig_tagok`、`idle_ig_tags`、`idle_ig_tagok`）、状态与响应来自两侧自己的状态（`after_responses_from_sides`）、视图的结束决定与方法来自各自（`after_views_from_sides`、`after_methods_from_client`）、域与五项义务与裁决同在一条定理（`dom_both_after`、`dom_both_idle`、`after_statok`、`after_finalok`、`after_agree`）。

<!-- entry results-proved 1495 -->
- HS524–HS530（HS-V-C，任意有限前缀之后的 408）：读方未读的请求扩展任何判定（`hcci_snoc_none`）、解决记录唯一（`resolves_unique`）、例外对前缀的两项要求单列（`tail_prefix_match`、`tail_resolved_empty`）、任意有限前缀的裁决等价于两端视图的七项条件（`tail_wf`、`tail_complete`、`tail_cons`、`tail_safe`、`tail_safe_known`）、`~ Viol` 严格少要四项（`tail_noviol`）、零长度与单请求前缀是同一条定理的两次实例（`idle_tail_iff`、`after_tail_iff`）。

<!-- entry results-proved 1494 -->
- HS521–HS523（HS-V-C，非零前缀的连接级 408）：一次完整交换之后的连接级 408 运行（`after_run`）、其投影在 `i = 1` 上满足 408 例外的全部条件（`after_resolves`、`after_strip`、`after_hccixr`）、判定为安全（`after_wf`、`after_complete`、`after_cons`、`after_safe`、`after_hcc1_safe`、`after_exec_base`）。

<!-- entry results-proved 1493 -->
- HS516–HS520（HS-V-C，评审整改）：冻结域推不出 `HFMulti.Framings`（`dom_should_not_framings`、`dom_keep_not_framings`、`dom_should_framings_no`、`dom_keep_framings_no`）；正常连接的每一份忠实投影都满足候选，违反只可能出在响应视图的分歧上（`ProjObs`、`hcci_transfer`、`normal_proj_hcci`、`normal_proj_noviol`、`normal_proj_viol_views`）；真正的双方 SHOULD 域单列出来并判定两格（`DomBoth`、`dom_should_both`、`dom_both_nonvacuous`、`dom_both_safe_no`、`dom_both_no_safe_universal`、`cross_not_both`）。

<!-- entry results-proved 1492 -->
- HS511–HS515（HS-V-C，冻结 SHOULD 域的正面一半）：`DomKeep` 的路径是每步保留的运行（`dom_keep_jrunk`），区间一级的归属第一次搬到冻结域上（`dom_keep_rv`、`dom_should_rv`、`dom_should_attributes`），HS274 的见证被该域排除（`cross_not_keeps`），正常连接上存在一份安全观察（`dom_should_noviol_normal`）。序号一级的严格归属沿用 `HSJudge.dom_keep_framings_strict`、`HSJudge.dom_should_framings_strict`，判定未变：带 `Framings` 前提为 YES，不带前提仍 OPEN。

<!-- entry results-proved 1491 -->
- HS506–HS510（HS-V-C，层级归属与判定）：HS274 的违反运行是 `ExecPolicy`／`ExecRfc` 的路径（`cross_path`、`cross_policy`、`cross_rfc`），其关键客户端步骤是漂移（`cross_drifts`），两层的「全部非 Viol」判为 **NO**（`exec_rfc_noviol_no`）；HS500 的间隙运行是 `HSFixed.DomKeep`／`DomShould` 的路径（`opts_path`、`opts_keep`、`opts_should`），`DomShould`、`ExecPolicy`、`ExecRfc` 的「全部 Safe」判为 **NO**、「存在 Gap」判为 **YES**（`dom_should_safe_no`、`policy_safe_no`）。四层十二格只剩 `DomShould → forall e, ~ Viol` 一格。

<!-- entry results-proved 1490 -->
- HS-F219（HS-V-C 整改）：三条特殊运行的标注重建与区间（`idle_strun`、`opts_strun`、`cross_trace`、`opts_ic_ev`、`cross_ic_ev`、`opts_cpos`、`cross_cpos`、`cross_recs_lax`），HS274 的两条候选结论搬到运行自身记录上（`cross_inst_v_ev`、`cross_not_r_ev`），两端各自的连接结束标志（`cross_end_from_read`）与按它们重述的违反、安全、间隙（`cross_viol_gen`、`cross_viol_faithful`、`idle_safe_ev`、`opts_gap_ev`），以及服务器组区间与正常组提取函数的对应（`cross_ig_from_spans`）。由此 `ExecBase → ~ Viol` 判为 **NO**（`exec_base_noviol_no_ev`）。

<!-- entry results-proved 1489 -->
- HS501–HS505（HS-V-C，执行域判定）：`OPTIONS *` 的 408 运行在 `ExecRfc` 内（`opts_rfc`、`opts_base`），HS274 的运行在 `ExecBase` 内且客户端不遵守 SHOULD（`cross_base`、`cross_not_should`）；由此 `ExecBase → Safe` 与 `ExecRfc → Safe` 都是 **NO**（`exec_base_safe_no`、`exec_rfc_safe_no`，经 `opts_gap_at` 把间隙结论固定到具名状态），前者并加强为全称否定（`exec_base_no_safe_universal`）；`ExecBase → ~ Viol` 有定理（`exec_base_noviol_no`）但域级登记待 F219。目标类别的精确分类：`oq_target_unsupported`、`oq_not_noauth`、`gq_target_ident`。层间包含关系复述于 `layers_order`、`should_in_policy`。

<!-- entry results-proved 1488 -->
- HS500（HS-V-C，F218 整改）：HF 可达的 `Gap` 见证交付（`opts_idle_run`、`opts_gap_run`、`opts_gap_not_safe`），HS480 由 OPEN 转 YES。由此 `forall e, JRun(e) -> Safe(pi(e))` 在基础执行域上**不成立**——注意这是因为 `Gap`（视图不完整）而不是因为 `Viol`，所以 `forall e, ~ Viol(pi(e))` 那一条不受影响。

<!-- entry results-proved 1487 -->
- HS496–HS499（HS-V-C，F216–F217 整改）：覆盖长度以内全是完整读取时，读取表无遗漏、不混入连接级与拒绝响应、每个标签都有真实来源（`all_took_ir`、`all_took_not_idled`、`all_took_not_refused`、`gs_tag_ok`、`covered_projection`）；`s_pre = []` 与 `c_left = []` 改为显式条件（`Covered`、`covered_no_open`、`covered_iw_in_out`）。`FullRead` 的条数一半证出（`full_read_counts`），内容一半从 `SentAs` 推不出（`sentas_not_bodies`），改由 `rsp_sim` 前提给出（`SimRead`、`full_read_from_sim`、`sim_bodies`、`sim_counts`）。

<!-- entry results-proved 1486 -->
- HS494–HS495（HS-V-C，F215 整改）：连接结束标志由两侧各自的状态给出（`said_rclose`、`got_rclose`），正常域里相等（`normal_end_agree`、`open_said_false`、`reading_got_false`），空闲 408 上两侧都为真（`idle_end_agree`），HS274 的运行上两侧不等（`cross_end_differ`），因而那条运行的两侧响应视图无论携带什么区间都不满足 `RResp5.rokc`（`cross_rclose_viol`）——HS479 的 `Viol` 由此有了第二条独立理由。

<!-- entry results-proved 1485 -->
- HS491–HS493（HS-V-C，F214 整改）：请求正文起点从客户端实际写出与服务器实际解析两侧分别取出（`SentStart`、`TookStart`），各自唯一（`sent_start_det`、`took_start_det`），并在任何联合运行上相等（`start_agree`）；两侧各用自己的起点造出的请求视图仍满足 `RField5.qok`（`start_views`）。固定函数 `qstart` 在见证运行上与执行给出的数一致（`gu_head_start`、`one_sent_start`），带正文的请求上它是消息内部的位置（`pq_head_start`、`pq_start_interior`）。

<!-- entry results-proved 1484 -->
- HS478–HS480（HS-V-B，三组回归）：HF 的空闲 408 运行在 HCC v1 下安全（`idle_hcc1_safe`、`oidle_hccixr`），HS274 的运行冲突（`hs274_hcc1_viol`、`ocross_not_hccixr`），目标身份不可确定时是间隙（`idle_gap_views`）；目标身份只影响完整性，对任何该形状的观察都如此（`not_views_undet`、`undet_not_complete`、`undet_not_safe_run`）。按 F218，间隙一项只到观察层，HF 可达执行的见证仍欠（HS480 OPEN）；按 F219，两条回归的 `ic` 区间手工填写，HS274 的请求已登记未输出。

<!-- entry results-proved 1483 -->
- HS476–HS477（HS-V-B，见证一组）：`HSSafe4.Normal` 在两条具体的 HF 运行上成立，HCC v1 判它们安全（`one_normal`、`one_safe_v1`、`two_normal`、`two_safe_v1`）；所需的值正规性、目标身份与分帧边界都从请求与响应本身算出（`gq_qn`、`gq_target`、`ok3_bnd`）。

<!-- entry results-proved 1482 -->
- HS490（HS-V-B，装配完成）：在 `Normal` 这个域上，HF 的执行经忠实投影后被 HCC v1 判 `Safe`（`run_hcc1_safe`、`run_normal_safe`）；运行给出的分组同时提供候选的区间与两侧的响应（`conn_projection_gs`），区间的标号因而唯一确定它属于哪个请求（`in_inst_at`、`in_recs_at`、`recs_at_in`），两个组件的响应在内容完整时给出同一视图（`f2_rv`、`f2_both`）。

<!-- entry results-proved 1481 -->
- HS490（HS-V-B，装配第三部分）：两张视图表满足关于运行自身数据的那几条条件时，HCC v1 判该连接 `Safe`（`safe_from_tables`）；运行的组数据可按组读出，每组的响应条数等于区间条数、至少一条、两个组件的响应按位置两两 `HFDuplex.SentAs`（`group_data`、`map_fst_ig_of`）。

<!-- entry results-proved 1480 -->
- HS490（HS-V-B，装配第二部分）：依次排开且非空的区间两两不同（`seq_nodup`），故按组造出的视图表是区间的函数（`gtable_fun`）；该表满足 HCC v1 对 `ConnFull`、`EndWF` 与 `ConnWF` 中除方法对接外的各项（`gtable_spans`、`gtable_full`、`gtable_within`、`gtable_onto`、`gtable_close`），两个组件视图相同时两表相等并相符（`gtable_ext`、`gtable_agree`）。

<!-- entry results-proved 1479 -->
- HS490（HS-V-B，装配第一部分）：客户端内容完整时两个组件对同一条响应持有同一个视图（`sent_rv_eq`、`sent_rokc`），否则只有按计数分帧的内容边界可能不符（`sentas_bnd_nolen`、`sent_rokc_nolen`）；一张按区间走出来的视图表满足 HCC v1 对表的各项要求（`vtab_fun`、`vtab_spans`、`vtab_full`、`vtab_meth`、`vtab_close`）。

<!-- entry results-proved 1478 -->
- HS487–HS489（HS-V-B）：在正常单连接执行上，HCC v1 的 `WF`／`Complete`／`Consistent` 中所有关于请求的义务被消除，判定等价于四项响应视图义务（`vobs_obswf`、`vobs_compatwi`、`vobs_compatri`、`hcci_qviews`、`views_qfull`、`normal_wf`、`normal_complete`、`normal_cons`、`normal_safe`、`normal_safe_targets`、`run_one`、`run_one_targets`）。

<!-- entry results-proved 1477 -->
- HS483–HS484（HS-V-B）：联合运行的两侧在同一位置持有同一条请求，于是 HCC v1 的连接级请求一致性由 HF 的执行给出（`run_req_eq`、`run_qview_eq`、`run_qok`、`run_qok_all`）；条件两档，客户端请求无 SP 时读方一侧无需假设（`req_sim_nosp`、`run_req_eq_nosp`、`run_qok_nosp`），前提语法上可检查（`nosp_qn`）。

<!-- entry results-proved 1476 -->
- HS481–HS482（HS-V-B，F209）：读方的每个请求区间落在客户端已写出的字节之内，无附加条件（`ir_in_out`、`ir_table_in_out`）；写方的区间在 `c_left k = []` 的运行上同样如此（`iw_in_out`、`iw_table_in_out`、`req_intervals_in_out`），一般情形的上界含未发送部分（`iw_in_written`）。

<!-- entry results-proved 1475 -->
- HS485–HS486（HS-V-B，F208 闭合）：读方记录表与写方实例表各自满足 `RHccI.ObsWF`（`ic_ev_seq`、`ic_ev_excl`、`ic_ev_nonempty`、`ig_of_excl`、`ig_of_nonempty`、`ig_tags`、`ig_no_none`），组首尾相接（`respspan_zero`、`respspan_chain`、`gs_build`），连接一级的观察由两侧独立产生并相等，候选判安全（`tables_of_run`、`conn_projection_ev`、`conn_projection_ev_safe`）。

<!-- entry results-proved 1474 -->
- HS475（HS-V-B）：HCC v1 的响应视图由 HF 自己的数据建出且忠实（`rv_faithful`、`rv_role`、`rv_close_last`），内容边界等于 HF 的分帧判定（`rv_bnd_nobody`、`rv_bnd_close`、`rv_bnd_len`、`rv_interim_nobody`、`interim_no_body`、`interim_not_tunnel`、`rv_full`），方法与请求视图对接（`rv_meth_qv`）；`HFDuplex.SentAs` 给出 `RResp5.rfwdc` 而非 `RResp5.rokc`，差额有模型见证（`sent_rfwdc`、`sent_not_rokc`）。

<!-- entry results-proved 1473 -->
- HS473（HS-V-B）：单连接装配 `one` 下 HCC v1 的三项条件与四个判定的等价归约（`one_wf`、`one_complete`、`one_cons`、`one_safe`、`one_viol`、`one_gap`、`one_ill`），代理相关义务由构造消除（`one_hx`、`one_crs`、`one_cvw`）。

<!-- entry results-proved 1472 -->
- HS471–HS472（HS-V-B，F208）：一组响应的文本只有一种按响应的切分（`chunks_unique`、`chunks_one`、`group_spans_unique`）；写出这一侧的实例表由组数据构造（`ig_of`、`inst_at_ig_of`、`inst_at_ig_of_lt`、`inst_at_ig_of_ge`、`groups_data`）；在受限域上每个已完成的组里两侧的区间表相等（`ev_meets_ig`）。

<!-- entry results-proved 1471 -->
- HS468–HS470（HS-V-B，F208）：客户端的记录表与区间只从它自己的读取事件产生（`ic_ev`、`ic_ev_recs`、`ic_ev_labels`、`ic_ev_count`），并在此基础上证明条数、非空、顺序与落在已收字节之内（`ic_ev_spec`）；在完成的组上这些区间就是该组文本按响应切开的区间（`ic_meets_group`、`piece_chunks`、`byclose_not_interim`）。

<!-- entry results-proved 1470 -->
- HS474（HS-V-B）：HF 的请求保证 `SpRun.req_sim` 加上值的正规性等于请求相等（`req_sim_eq`），因而 HCC v1 的连接内请求一致性成立（`qv_qok`）；目标身份确定时请求视图完整（`qv_full`）；请求视图忠实（`qv_faithful`）；`req_sim` 与 `RField5.qok` 之间的 SP 连续串差额有模型见证（`sim_not_qok`、`sim_not_qt`）。

<!-- entry roadmap-done 2040 -->
| HTTP 标准安全性 HS-I（HS01–HS10） | 交叉评审有条件通过，HS-F01–F04 已整改：现有语义盘点、RFC 对应、PS 审计、合规执行定义、观察映射与忠实性、Rocq 目标命题、非空性、H1-v1 上的 NO 与充分条件、发送方覆盖清单、剩余义务 HS-O1–HS-O5；`scripts/check-hs.sh` | [`hs-v1.md`](hs-v1.md) |

<!-- entry roadmap-done 2041 -->
| HTTP 标准安全性 HS-II-A（HS11–HS20） | RFC 9112 发送方覆盖清单（含规范强度与“超集”项）、H1-v1 写方的覆盖审计、`RfcSends`、H1-v1 与 H1-v2 的对应、`Allowed` 在扩展域上的接受与唯一性、π 的忠实性、H1-v2 上的 `SelfDelim` 与 NO、剩余义务 HS-O1–HS-O6；交叉评审有条件通过，HS-F05–F09 已整改 | [`hs-ii-a-v1.md`](hs-ii-a-v1.md) |

<!-- entry roadmap-done 2042 -->
| HTTP 标准安全性 HS-II-B（HS21–HS30） | RFC 9110/9112 分帧条款清单（发送方与接收方两侧）、`theories/Grammar.v` 对 RFC ABNF 的逐条审计与四类区分、字节层规范发送方 `SpecSends`、覆盖定理、接收方分帧义务 `RfcReads` 与 `RfcFramesOn`、头部与报文结束位置的边界正确性、H1-v3 上的 NO 与非空性、新增义务 HS-O7–HS-O8；`scripts/check-hs.sh` | [`hs-ii-b-v1.md`](hs-ii-b-v1.md) |

<!-- entry roadmap-done 2043 -->
| HTTP 标准安全性 HS-II-C（HS31–HS40） | `spec_end` 前提的机器审计（`SpecFrames`）、正文表示与分帧的分离见证、只约束合规流的接收方义务与它同局部边界正确性的等价及其反单调性、形式化接收方族满足义务（HS-O7、HS-O8 在该族内闭合，新增规范对应假设 HS-O9）、Content-Length 与 chunked 两种分帧的非空性见证、H1-v4 上的 NO；交叉评审有条件通过，HS-F14–F17 已整改；`scripts/check-hs.sh` | [`hs-ii-c-v1.md`](hs-ii-c-v1.md) |

<!-- entry roadmap-done 2044 -->
| HTTP 标准安全性 HS-III-A（HS41–HS50） | 可复用执行语义盘点（`INVCore`、`Prefix`、`backend`）、RFC 9110/9112 请求生命周期与连接管理义务清单、独立于实现的执行域 `XStep`、执行状态到 SD 1.0 的观察映射与非平凡性见证、可达状态上的边界不变量、动态执行与静态报文模型的两条单向结论、条件的三层登记与 `PrefixStable` 独立性的机器证明、H1-v5 上的条件性 NO 与非空性、HS-O5 拆分与新增义务 HS-O10–HS-O13；交叉评审有条件通过，HS-F18–F22 已整改；`scripts/check-hs.sh` | [`hs-iii-a-v1.md`](hs-iii-a-v1.md) |

<!-- entry roadmap-done 2045 -->
| HTTP 标准安全性 HS-III-B（HS51–HS60） | RFC 9110 §6.1 完整性与增量处理义务的形式化读法、处理与提交分开的生命周期事件、带任意内部状态且可非确定的接收方、完整请求前缀无关性、只凭完整性义务得到的边界不变量、H1-v6 上的 NO 与非空性、`PrefixStable` 到 `RestStable` 的严格削弱、H1-v5 嵌入 H1-v6、两侧观察时机的刻画与忠实性见证、HS-O11a–c 闭合与 HS-O10 的替换；交叉评审有条件通过，HS-F23–F27 已整改；`scripts/check-hs.sh` | [`hs-iii-b-v1.md`](hs-iii-b-v1.md) |

<!-- entry roadmap-done 2046 -->
| HTTP 标准安全性 HS-III-C（HS61–HS70） | 规范义务的独立核对清单、报文完整性／处理进度／消费进度／提交／连接生命周期五者分别表示、归属与消费分离的接收方、完整性义务与消费义务各自的规范依据、两条义务推出 HS-III-B 的提交义务、(A) 单独不够的反面见证、消费边界与报文边界的逐条对齐、交付作为独立事件与交付透明性、中止分支、H1-v7 上的 NO 与非空性、HS-O10 收窄为 HS-O10a–c 且 HS-O12 部分闭合；`scripts/check-hs.sh` | [`hs-iii-c-v1.md`](hs-iii-c-v1.md) |

<!-- entry roadmap-done 2047 -->
| HTTP 标准安全性 HS-III-D（HS71–HS80） | 与逻辑消费有关的规范义务核对、物理读取与逻辑消费的分离、分帧语义对逻辑消费的定义、报文边界与剩余输入的对应、逻辑消费位置与 SD 观察位置的关系、持久连接义务适用阶段与中止／关闭、由分帧义务直接推出消费边界保证、H1-v8 上的 NO 与预读见证、HS-III 阶段性总结（已证性质／规范解释／额外假设三张表，HS-O10a–c 收窄、新增 HS-O15）；`scripts/check-hs.sh` | [`hs-iii-d-v1.md`](hs-iii-d-v1.md) |

<!-- entry roadmap-done 2048 -->
| HTTP 标准安全性 HS-IV-A（HS81–HS90） | 形式化协议定义的盘点、协议定义／解析算法／执行模型／安全假设的区分、不含安全条件的冻结协议执行域与量化范围、协议定义不隐含待证性质的两条证据、观察映射、H1-v8 全部前提的来源审计、可由协议语义推出的前提、剩余覆盖义务清单（含 HS-O16：解析函数族与规范关系的关系）、该域上无附加条件的安全定理与非空性、「冻结域无附加条件」与「完整协议无附加条件」的区分、协议域的冻结登记 HS-Proto v1.0、下一阶段 HS-IV-B 计划；`scripts/check-hs.sh`、`scripts/hs-freeze.py` | [`hs-iv-a-v1.md`](hs-iv-a-v1.md) |

<!-- entry roadmap-done 2049 -->

| HTTP 标准安全性 HS-IV-B（HS91–HS100） | 规范关系与解析算法的准确关系、soundness／completeness 的量化范围审计、关系允许与函数选择的差别、跨 profile 边界唯一性、以协议关系为准入条件的接收方执行语义、该定义不预设结论的三条证据、与冻结域的双向包含与观察相等、分帧义务作为推论、关系域上的无附加条件安全定理与非空性、HS-O16 的关闭与 HS-IV-C 计划；`scripts/check-hs.sh` | [`hs-iv-b-v1.md`](hs-iv-b-v1.md) |

<!-- entry roadmap-done 2050 -->

| HTTP 标准安全性 HS-IV-C1（HS101–HS110） | 响应事件与请求身份、临时／最终响应与处理完成的区分、RFC 允许的事件顺序（含「答复先于提交」的可达见证）、持久化与复用义务的两支（复用那一支成为定理）、生命周期扩展后的观察映射、与 HS-IV-B 的双向对应、边界不变量迁移、生命周期域上的第三个二值结论与非空性、HS-O17 的登记与 HS-IV-C2 计划；`scripts/check-hs.sh` | [`hs-iv-c1-v1.md`](hs-iv-c1-v1.md) |

<!-- entry roadmap-done 2051 -->

| HTTP 标准安全性 HS-IV-C2（HS111–HS120） | 抽象头部阶段标记（HS-O17a）、响应与请求身份、「答复后放弃未消费字节」的建模、一条提交侧执行约束的表述、Expect 等待条件、关闭的终态性、第四个二值结论在两个域上不同（带守卫为 NO、去掉为 YES）；协议层读法按 HS-IV-C2-R 修订 | `theories/HSKeep.v`（27 条）、[`hs-iv-c2-v1.md`](hs-iv-c2-v1.md) |

<!-- entry roadmap-done 2052 -->

| HTTP 标准安全性 HS-IV-C2-R（HS121–HS130） | 第四个二值结论的独立审计：两域差异的精确化、§9.3 对应审计（HS-O18 重新打开、定理改名）、术语与类型一致性、H1 观察映射忠实性的充分条件与严格域的满足性、正面结论在忠实观察下的重证、见证在忠实足迹下结构完好（否定侧登记为 `MODEL_OBSERVATION_VIOLATION`）、头部标记与完整头部的区分（HS-O17 拆为 a／b／c）、两侧可信假设分别登记、新增 HS-O21 | `theories/HSObs.v`（29 条）、[`hs-iv-c2-r-v1.md`](hs-iv-c2-r-v1.md) |

<!-- entry roadmap-done 2053 -->

| HTTP 标准安全性 HS-IV-C3-A（HS131–HS140） | 请求头部完成的定义与可判定对应物（接到 `Spec.Head` 与 `Exec.head_loop`）、请求身份与完整头部的关系、响应与对应请求的规范关联、临时响应／最终响应／请求完成的形式区分、Expect–100-continue 事件与两条见证（模型内部／符合发送方义务）、三类响应的统一关联与线上顺序、正常终止的刻画与关闭终止性、头部记录来源不变量、本域中观察忠实性是定理、HS-IV-B 的互相嵌入与观察保持、第五个二值结论（`NormExec` 上 NO）、新增 HS-O23／HS-O24／HS-O25；交叉评审 HS-F61–F65 已整改 | `theories/HSHead.v`（53 条）、[`hs-iv-c3-a-v1.md`](hs-iv-c3-a-v1.md) |

<!-- entry roadmap-done 2054 -->

| HTTP 标准安全性 HS-IV-C3-B（HS141–HS150） | 协议义务与执行规则的对应：Expect 发送方部分义务的独立陈述与两条见证的分类、符合规范的 Expect 生命周期、响应顺序累积不变量、流水线线上顺序见证、报文内部四个位置的区分、光标性质在 H1 观察下**不蕴涵安全**的机器证明、无守卫域里更强状态限制的充分性及其严格更强性、必要性登记为 OPEN、异常终止与观察盲区、域之间的嵌入、发送方强化域上的 NO | `theories/HSObl.v`（44 条）、[`hs-iv-c3-b-v1.md`](hs-iv-c3-b-v1.md) |

<!-- entry roadmap-done 2055 -->

| HTTP 标准安全性 HS-IV-C3-C（HS151–HS155） | 接入协议线与安全性质线的定义：导入闭包的依赖核对脚本与三次基线重建、HF 的 Expect 列表读法接入与既有结论不变、强化发送方类上目标定理的继承、规范域观察对响应方向的盲区、依赖登记 HS-D1–HS-D6。后续：等 HF 给出 RFC 9112 9 的正式语义与响应决策语义，再在其上直接证明目标命题 | `theories/HSBridge.v`（26 条）、[`hs-iv-c3-c-v1.md`](hs-iv-c3-c-v1.md) |

<!-- entry roadmap-done 2056 -->

| HTTP 标准安全性 HS-IV-D（HS156–HS164） | 单次交换范围内的有限恢复：把协议线刻画一次客户端写入的方式接成 HS 的发送方类并证明其上的 NO、HS 严格写方类的发送侧对应与前缀自由性、与 H1-v2 的两向不可比见证、按 #649 实际交付物更新 HS-D1–HS-D6。后续：等 HF-III-C 以后的连接生命周期语义与 HF-III-E 的 Expect 时序，再把接收侧与多次交换接上 | `theories/HSOct.v`（17 条）、[`hs-iv-d-v1.md`](hs-iv-d-v1.md) |

<!-- entry roadmap-done 2057 -->

| HTTP 标准安全性 HS-IV-E（HS165–HS170） | 把协议线的执行关系放进安全定理的前提：`Trip` 的客户端字节与字节发送方类等价、`ServerSays` 的读落在 HS 接收方条件内、单次交换的消费边界与载体性质、前提只含协议线关系的 NO 定理与非空见证。后续：等 HF-III-C 的连接语义，把若干次交换组成一条连接的执行并证明组合后的边界 | `theories/HSTrip.v`（15 条）、[`hs-iv-e-v1.md`](hs-iv-e-v1.md) |

<!-- entry roadmap-done 2058 -->

| HTTP 标准安全性 HS-IV-F（HS171–HS180） | 直接在协议线的连接执行上证明无走私：HS-F79–F82 的整改（接收方两条件等价、从 `t_acts` 取出实际读取、SD-II 四项门槛的登记、上游复用）、两端各自的字节区间与它们相等、由运行算出的 SD 1.0 观察及其载体性质、以 `JRun` 为唯一前提的 NO 定理与两条流水线请求的非空见证。后续：响应方向的载体（入口是 `HFMulti.conn_responses`）、拒绝所消费字节的记账、代理改写与多连接 | `theories/HSJoint.v`（35 条）、[`hs-iv-f-v1.md`](hs-iv-f-v1.md) |

<!-- entry roadmap-done 2059 -->

| HTTP 标准安全性 HS-IV-G（HS182–HS190） | 判定连接执行上的响应归属：从运行取出两端响应记录、与请求观察互不依赖的归属表示、上游两前提下的归属性质、`Steady` 与 `Framings` 的协议语义来源核对、无拒绝运行上只凭 `JRun` 的归属定理与非空见证、两个条件约束点的状态级见证、两方向并排的结论。后续：含拒绝运行的判定（HS-O38、HS-O39a、HS-O39b）、响应组字节区间的接入（HS-O40）、三个前提的必要性（HS-O41） | `theories/HSAnswer.v`（22 条）、[`hs-iv-g-v1.md`](hs-iv-g-v1.md) |

<!-- entry roadmap-done 2060 -->

| HTTP 标准安全性 HS-IV-H（HS191–HS200） | 拒绝路径：记录的来源、输入范围与消费范围；记录与客户端请求的实际对应；日志长度界与响应决定数量界分别判定（前者成立到 `+1` 且紧，后者在可达运行上被超出）；`Framings` 的规范依据与它唯一的缺口；响应方向前提由 `Framings` 换成 `HeadKnown`；两方向并排的结论。后续：`RespAttrib` 本身是否会在非 `Steady` 的可达运行上失效（HS-O42）、HEAD 盲拒在连接层是否可达（HS-O43）、三项传输与错误语义的审查（HS-O44a–c，交还 HF）、三种意义下的必要性（HS-O41a–c） | `theories/HSRefuse.v`（22 条）、[`hs-iv-h-v1.md`](hs-iv-h-v1.md) |

<!-- entry roadmap-done 2061 -->

| HTTP 标准安全性 HS-IV-I（HS201–HS208） | 响应组字节区间：两端字节一致、后续步骤与关闭不移动区间；`Steady` 用途审查与三条充分条件；记录级与字节级汇总。后续：组内单条响应的区间与客户端解析一侧的对接（HS-O40）、响应方向的 SD 1.0 字节载体（HS-O45）、是否存在别的证明能去掉 `Steady`（HS-O46）、严格归属与允许连接级例外的归属分别判定（HS-O47） | `theories/HSSpan.v`（9 条）、[`hs-iv-i-v1.md`](hs-iv-i-v1.md) |

<!-- entry roadmap-done 2062 -->

| HTTP 标准安全性 HS-IV-J（HS209–HS216） | 严格归属命题的固定与两类运行上的条件性判定、区间与客户端记录对接（前两个层次）、五阶段分开、安全命题与归属并排汇总。后续：客户端对区间的解析结果是否等于该请求名下的记录（HS-O48）、与 SD-II `R1p_resp` 的对接（HS-O49）、接入 HF 连接级记录后重判 `Steady` 与数量界（HS213、HS214）、例外一侧的归属命题（HS-O47） | `theories/HSParse.v`（7 条）、[`hs-iv-j-v1.md`](hs-iv-j-v1.md) |

<!-- entry roadmap-done 2063 -->

| HTTP 标准安全性 HS-IV-K（HS217–HS224） | 响应组区间的解析一侧：解析回该组、剩余字节与消费终点按强度分开公布、存在原样记下的运行、解析确定性、临时响应见证、`SentAs` 与相等的差距；HS-O48 的分项判定。后续：运行 → `Answers` 方向的引理（HS-O50）、任意运行上的实际记录（HS-O48b-1 语义一致优先、HS-O48b-2 字面相等次要）、HF 连接级记录落地后的 HS213–HS215 | `theories/HSRead.v`（14 条）、[`hs-iv-k-v1.md`](hs-iv-k-v1.md) |

<!-- entry roadmap-done 2064 -->

| HTTP 标准安全性 HS-IV-L A 组（HS225–HS231） | 队首请求的响应组解析与运行（允许任意长的等待队列尾）、三种收尾、组前端的两条禁止（读错、跳过）、`answers_keeps` 与 `answers_compose`。后续：HS232 的运行归纳（HS-O50）、HS-O48b-1、B 组接入 HF 的连接级记录（HS233–HS240） | `theories/HSPipe.v`（11 条）、[`hs-iv-l-a-v1.md`](hs-iv-l-a-v1.md) |

<!-- entry roadmap-done 2065 -->

| HTTP 标准安全性 HS-IV-L B 组（HS232） | 沿运行的归纳：不变量 `HSTrack.GroupAt`、`HSTrack.group_run` 与三条判定（`HSTrack.group_run_passed`、`HSTrack.group_run_exact`、`HSTrack.group_run_bound`），中间状态无附加前提；HS-O48b-1 在单条请求上判定为 YES。后续：整条流水线的串接、`d = true` 的组、HS-O48b-2、B 组余下的 HS233–HS240（等 HF #681） | `theories/HSTrack.v`（5 条）、[`hs-iv-l-b-v1.md`](hs-iv-l-b-v1.md) |

<!-- entry roadmap-done 2066 -->

| HTTP 标准安全性 HS-IV-L C 组（HS-F107 的缺口，含 HS-F110–F112 整改） | `HSChain.owner_mono`、`HSChain.got_keeps`、`HSChain.got_above`、交接状态 `HSChain.group_hand`、沿流水线迭代 `HSChain.groups_run`（每组各自收尾）与 `HSChain.groups_run_gtexts`；HS-O48b-1 在整条流水线上判定为 YES。后续：响应字节分批到达（`HFDuplex.front_read` 的长度关系 ＋ `HFMulti.no_refuse`）、HS-O48b-2、记录到 `s_said` 的对应（加强版 GI） | `theories/HSChain.v`（10 条）、[`hs-iv-l-c-v1.md`](hs-iv-l-c-v1.md) |

<!-- entry roadmap-done 2067 -->

| HTTP 标准安全性 HS-IV-L：HS-O44 接入与三条归属命题（HS233–HS240、HS251–HS255） | 既有定理在新定义上原样通过；`HSAttrib.log_bounds`；`RequestAttrib`＝NO（`request_attrib_fails`、关闭后的 `request_attrib_fails_shut`），充要条件 `request_strict_iff`／`request_iff_no_idle_read`，充分条件 `request_attrib_no_idled`；`ExceptionAttrib`＝YES 且与冻结命题等价（`exception_strict_iff`）；`jrun_not_steady`；`idle_no_smuggling`。后续：SD-II 一侧的判定（HS-O49）、接到 `s_said` 的加强版记录不变量、`JRun` 单独下的归属、HS-O48b-2 | `theories/HSAttrib.v`（15 条）、[`hs-iv-l-o44-v1.md`](hs-iv-l-o44-v1.md) |

<!-- entry roadmap-done 2068 -->

| HTTP 标准安全性 HS-IV-L：部分到达与记录不变量升级到 `rsp_sim`（HS243–HS245、HS248–HS250） | `HSPartial.front_cut`、`no_early_read`、`no_early_skip`、`partial_no_record`；`HSGot.reads_back`／`reads_run`；`HSGot.GIR`、`steady_siminv`、`steady_said_sim`；归属升级 `HSGot.SimAttrib`、`SimExact`、`RequestSim`。后续：用 `HFMulti.final_case` 重构末条响应的证明并覆盖 `CTunnel` 与正常定界的 `CClose`（HS260–HS263）、判定 `ByClose` 下的正文一致性与 `s_left` 的关系（HS264–HS265）、`reads` 是否必要（HS267）、消除 `Steady`（HS269–HS278）、HS-O48b-2 | `theories/HSPartial.v`（4 条）、`theories/HSGot.v`（20 条）、`theories/HSAttrib.v`（19 条）、[`hs-iv-l-got-v1.md`](hs-iv-l-got-v1.md) |

<!-- entry roadmap-done 2069 -->

| HTTP 标准安全性 HS-IV-M：`Steady` 的实际用途与 HS274 的收窄（HS269–HS272） | `HSFree.asked_has_request`、`HSFree.answer_has_request`、`HSFree.no_idled_has_requests`、`HSFree.read_below_sent`、`HSFree.crossing_index_not_read`。后续：HS273 让 `HFMulti.Ahead`／`HFMulti.GI` 容纳没有请求的那个序号、HS274／HS275 的判定、HS276–HS278 | `theories/HSFree.v`（7 条）、[`hs-iv-m-free-v1.md`](hs-iv-m-free-v1.md) |

<!-- entry roadmap-done 2070 -->

| HTTP 标准安全性 HS-IV-M：末条响应按定界方式重做，`reads` 换成 `opens`（HS260、HS261） | `HSGot.opens`、`HSGot.reads_opens`、`HSGot.opens_back`、`HSGot.opens_run`、`HSGot.sim_client_step_open`、`HSGot.steady_siminv_open`、`HSGot.steady_said_sim_open`、`HSGot.steady_sim_attrib_open`、`HSGot.steady_sim_head_open`、`HSGot.request_sim_open`、`HSGot.request_sim_jrun_open`。后续：HS262 的运行级前提（等 HF 的 `final_written_closed`）、HS263–HS265（等 HF-III-H3 的「实际写出的响应」）、HS267 的必要性 | `theories/HSGot.v`（31 条）、[`hs-iv-m-open-v1.md`](hs-iv-m-open-v1.md) |

<!-- entry roadmap-done 2071 -->

| HTTP 标准安全性 HS-IV-M：`Steady` 要的条件只管已回答的那一段（HS274 的第一步） | `HSFree.IdleUnanswered`、`HSFree.no_idled_unanswered`、`HSFree.jrun_done_grows`、`HSFree.idle_unanswered_back`、`HSFree.jrun_steady_idle_unanswered`、`HSFree.strict_attrib_idle_unanswered`、`HSFree.exception_attrib_idle_unanswered`、`HSFree.sim_attrib_idle_unanswered`、`HSFree.idle_unanswered_weaker`。后续：把两个条件在**可达运行**上分开，以及 HS274 本身的判定 | `theories/HSFree.v`（17 条）、[`hs-iv-m-free-v1.md`](hs-iv-m-free-v1.md) |

<!-- entry roadmap-done 2072 -->

| HTTP 标准安全性 HS-IV-M：以关闭定界的读取必有 FIN，条件弱化为 `live`（HS-F126） | `HSGot.byclose_read_fin`、`HSGot.live`、`HSGot.opens_live`、`HSGot.reads_live`、`HSGot.live_back`、`HSGot.live_run`、`HSGot.jlive_back`、`HSGot.sim_client_step_live`、`HSGot.steady_siminv_live`、`HSGot.steady_said_sim_live`、`HSGot.steady_sim_attrib_live`、`HSGot.steady_sim_head_live`、`HSGot.request_sim_live`、`HSGot.request_sim_jrun_live`、`HSGot.steady_sim_head_unclosed`。后续：客户端已收到结束又关闭的那一段（等 HF 的 `final_written_closed`）、`live` 的必要性 | `theories/HSGot.v`（45 条）、[`hs-iv-m-open-v1.md`](hs-iv-m-open-v1.md) |

<!-- entry roadmap-done 2073 -->

| HTTP 标准安全性 HS-IV-M：允许连接级记录越过请求数的不变量（HS273a） | `HSIdle.Crossing`、`HSIdle.Spent`、`HSIdle.AheadX`、`HSIdle.MInvX`、`HSIdle.minv_minvx`、`HSIdle.minvx_fresh`、`HSIdle.crossing_client`、`HSIdle.spent_client`、`HSIdle.crossing_no_read`、`HSIdle.crossing_extra`、`HSIdle.crossing_ahead`。后续：HS273b 的另一半（`HFMulti.Later` 的推广）、HS273c（`HSIdle.StaleAhead`，工具是 `HSPartial`）、HS273d | `theories/HSIdle.v`（7 条）、[`hs-iv-m-idle-v1.md`](hs-iv-m-idle-v1.md) |

<!-- entry roadmap-done 2074 -->

| HTTP 标准安全性 HS-IV-M：客户端侧保持（HS273c 的第一半） | `HSIdle.pline_crlf`、`HSIdle.statusline_nonempty`、`HSIdle.blank_rhead_nil`、`HSIdle.wrote_rhead`、`HSIdle.blank_wrote_nil`、`HSIdle.unowned_blank_nil`、`HSIdle.Crossing0`、`HSIdle.AheadX0`、`HSIdle.MInvX0`、`HSIdle.crossing0_crossing`、`HSIdle.minvx0_minvx`、`HSIdle.minvx0_fresh`、`HSIdle.idle_group_client`、`HSIdle.crossing0_ahead`、`HSIdle.client_step_x0`。后续：宽松客户端那一半的判定、HS273b 的另一半、HS273d | `theories/HSIdle.v`（19 条）、[`hs-iv-m-blank-v1.md`](hs-iv-m-blank-v1.md) |

<!-- entry roadmap-done 2075 -->

| HTTP 标准安全性 HS-IV-M：HS274 判定为 NO（宽松客户端的可达见证） | `HSIdle.cl_lax`、`HSIdle.smug_r`、`HSIdle.r408b`、`HSIdle.split408`、`HSIdle.lax_adrift`、`HSIdle.smug_octets`、`HSIdle.r408b_ok`、`HSIdle.r408b_wrote`、`HSIdle.no_reqstart_nil`、`HSIdle.lax_crossing_run`、`HSIdle.head_known_not_attrib`、`HSIdle.head_known_not_exception`（HS275 与 HS277 的一半）。后续：收紧版（加 `obeys … Should`）的判定、HS273b 的另一半、HS273d、HS276 | `theories/HSIdle.v`（28 条）、[`hs-iv-m-lax-v1.md`](hs-iv-m-lax-v1.md) |

<!-- entry roadmap-done 2076 -->

| HTTP 标准安全性 HS-IV-M：前方的组链越过连接级记录（HS273b 的另一半） | `HSIdle.LaterX`、`HSIdle.later_laterX`、`HSIdle.laterX_len`、`HSIdle.laterX_mono`、`HSIdle.laterX_snoc_idle`、`HSIdle.AheadI`、`HSIdle.AheadX1`、`HSIdle.ahead_aheadx1`、`HSIdle.crossing0_aheadx1`、`HSIdle.ahead_aheadi`、`HSIdle.ahead_snoc_idle`、`HSIdle.MInvX1`、`HSIdle.minv_minvx1`、`HSIdle.minvx0_minvx1`、`HSIdle.minv_answer_idle`。后续：客户端一侧对 `AheadI` 的保持（`client_step_x1`）、从运行推出写方已结束、HS273d | `theories/HSIdle.v`（39 条）、[`hs-iv-m-later-v1.md`](hs-iv-m-later-v1.md) |

<!-- entry roadmap-done 2077 -->

| HTTP 标准安全性 HS-IV-M：遵守 `Should` 的客户端的归属（HS273d，HS274 收紧版 = YES） | `HSIdle.ChainP`、`HSIdle.AheadC`、`HSIdle.read_case_c`、`HSIdle.aheadc_none`、`HSIdle.aheadc_some`、`HSIdle.ahead_aheadcX`、`HSIdle.laterX_fill`、`HSIdle.fill_framings`、`HSIdle.aheadc_client_fill`、`HSIdle.MInvC`、`HSIdle.client_step_x1`、`HSIdle.laterX_open`、`HSIdle.aheadc_open_ahead`、`HSIdle.minvc_open_minv`、`HSIdle.minvc_mono`、`HSIdle.server_step_shut`、`HSIdle.reads1_entry`、`HSIdle.ends_idle`、`HSIdle.srun_idle_due`、`HSIdle.jrun_idle_due`、`HSIdle.jrun_idle_last`、`HSIdle.server_step_free`、`HSIdle.gotinv_strict`、`HSIdle.jrun_minvc`、`HSIdle.strict_attrib_should`、`HSIdle.strict_attrib_head_should`、`HSIdle.exception_attrib_should`。`HSIdle.final_case_c`、`HSIdle.sim_client_step_x`、`HSIdle.siminv_should`、`HSIdle.sim_attrib_should`、`HSIdle.sim_attrib_head_should`（语义那一层也去掉了 `Steady`）。后续：正文完整传输那一层（`SentAs` 的前段 slack） | `theories/HSIdle.v`（84 条）、[`hs-iv-m-should-v1.md`](hs-iv-m-should-v1.md) |

<!-- entry roadmap-done 2078 -->

| HTTP 标准安全性 HS-IV-N：HS291 判定为 NO（按方法定界的错位） | `HSIdle.r414body_ok`、`HSIdle.r414body_wrote`、`HSIdle.no_start_pre2`、`HSIdle.answers_pre2`、`HSIdle.not_only400_pre2`、`HSIdle.refusal_pre2`、`HSIdle.may_refuse_pre2`、`HSIdle.head_u_octets`、`HSIdle.passed_head_u`、`HSIdle.not_passed_pre2`、`HSIdle.then_drain_pre2`、`HSIdle.ends_pre2`、`HSIdle.head_desync_run`、`HSIdle.should_head_desync`、`HSIdle.strict_attrib_needs_head`、`HSIdle.framings_not_free` | `HeadKnown` 不可去掉，`Framings` 在 `Should` 域里不是定理（HF 执行域内），HS-O38 与 HS-O43 闭合 |

<!-- entry roadmap-done 2079 -->

| HTTP 标准安全性 HS-IV-N：HS292（客户端侧条件局部化到一步） | `HSIdle.should_level`、`HSIdle.Drifts`、`HSIdle.JRunD`、`HSIdle.jrund_jrun`、`HSIdle.should_no_drift`、`HSIdle.should_jrund`、`HSIdle.client_step_nodrift`、`HSIdle.jrund_minvc`、`HSIdle.strict_attrib_nodrift`、`HSIdle.strict_attrib_head_nodrift`、`HSIdle.exception_attrib_nodrift`、`HSIdle.siminv_nodrift`、`HSIdle.sim_attrib_nodrift`、`HSIdle.strict_attrib_should_again`、`HSIdle.sim_attrib_should_again`、`HSIdle.no_drift_blank`、`HSIdle.no_drift_wait`、`HSIdle.smug_wrote`、`HSIdle.plain_lax_run`、`HSIdle.nodrift_not_should` | 充分条件从合规等级换成一步的禁令，涵盖旧条件且严格更弱 |

<!-- entry roadmap-done 2080 -->

| HTTP 标准安全性 HS-IV-N：HS303–HS308（两项义务各自独立表述） | `HSIdle.Keeps`、`HSIdle.keeps_nodrift`、`HSIdle.keeps_refl`、`HSIdle.keeps_blank`、`HSIdle.keeps_wait`、`HSIdle.JRunK`、`HSIdle.jrunk_jrund`、`HSIdle.jrunk_jrun`、`HSIdle.BodyAgrees`、`HSIdle.framings_body_rule`、`HSIdle.head_known_body_agrees`、`HSIdle.local_obligations_strict`、`HSIdle.local_obligations_sim`、`HSIdle.local_obligations_exception`、`HSIdle.plain_both_lax_run`、`HSIdle.local_obligations_not_should`、`HSIdle.head_desync_keeps`、`HSIdle.keeps_not_enough`、`HSIdle.body_rule_not_enough` | 两项义务与合规等级脱钩、联合充分、各自不够且互不蕴涵 |

<!-- entry roadmap-done 2081 -->

| HTTP 标准安全性 HS-IV-N（HS309–HS310） | 把 HF-O51 的两条条件绑在实际联合运行的服务器步骤上（`HSLimit.JPathD`、`jpathd_rfc`）；限额拒绝的分帧方法与客户端发出的方法一致（`path_limit_method`）；合成判定 `path_strict_limits`；HS291 原见证被配置排除（`head_desync_excluded`）；新执行域上 HS291 与 HS274 **重判仍为 NO**（`rfc_head_desync`、`head_known_rfc`，后者按只保留服务器侧条件的 `JPath` 陈述，核心推论 `rfc_not_body`）；三处留口 `rfc_gaps`；`scripts/check-hs.sh` | [`hs-iv-n-rfc-v1.md`](hs-iv-n-rfc-v1.md) |

<!-- entry roadmap-done 2082 -->

| HTTP 标准安全性 HS-IV-O（HS311–HS325） | 条件作参数的统一路径关系 `JPathG` 与双向实例；`CloseOn408` 的完整效果链（日志冻结 ⟹ 408 必为最后一条 ⟹ 答复组必须结束连接 ⟹ `Should` 级声明 close ⟹ 客户端不再归档）；`idle_answer_closes` 不需要额外策略即结束连接；`idle_head_breaks` 与 `idle_premise_needed`（**HS-F145 的 OPEN 关闭，答案「必要」，范围限 `HeadKnown`／`Framings`／`BodyAgrees`**）；第一个问题按客户端条件分三档（无客户端条件那一档 **NO**，另两档 OPEN）；跨端关闭保持命名为 `CloseKept` 未证；HS323 模型内部那一半排除两支拒绝；前提性质按规范原文／形式化解释／充分条件三层清点（`CloseOn408` 是策略不是标准义务）；HS324 向 SD-II 交付同一运行上的两个方向；`scripts/check-hs.sh` | [`hs-iv-o-close-v1.md`](hs-iv-o-close-v1.md) |

<!-- entry roadmap-done 2083 -->

| HTTP 标准安全性 HS-IV-P（HS326–HS345） | 三个执行域的冻结、包含关系与非空性；拒绝条件分类（两支拒绝路线、`Allowed` 那支必定已读出请求行）与 **HS310c 前提放宽为「没有 408 拒绝」**；跨端关闭保持在宽域上的反例与它对精确归属的依赖（不漂移两档 OPEN）；「只豁免末尾记录」的放宽等价性（方向未证伪）；服务器等级弥补不了漂移的客户端；与 SD-II `InstAttribRV` 共享见证（适用域不同）；`DomKeepSeen` ＋ 两条记录条件为 YES，`DomKeep`／`DomShould` 仍 OPEN；`scripts/check-hs.sh` | [`hs-iv-p-attrib-v1.md`](hs-iv-p-attrib-v1.md) |

<!-- entry roadmap-done 2084 -->

| HTTP 标准安全性 HS-IV-Q（第一批，HS346–HS355） | 响应头在方法与 profile 之外唯一、字段语义一致、前缀保持；跨端 close 保持的非循环证明；`CloseKept` 只针对最终响应的切分；服务器一侧对齐义务无条件成立，剩余缺口收缩为客户端读取位置 `GotAtGroup`；`scripts/check-hs.sh` | [`hs-iv-q-rhead-v1.md`](hs-iv-q-rhead-v1.md) |

<!-- entry roadmap-done 2085 -->

| HTTP 标准安全性 HS-IV-Q（第二批，HS353 客户端一半、HS359–HS360） | 客户端读取轨迹（`Replies` 的客户端对应物）与 `Should` 客户端的空白丢弃段；两个守卫的判定——「输入非空」免费、「读侧仍开」只在 400 上需要，HS-F151 第三类收缩为 §8 那一支；`scripts/check-hs.sh` | [`hs-iv-q-align-v1.md`](hs-iv-q-align-v1.md) |

<!-- entry roadmap-done 2086 -->

| HTTP 标准安全性 HS-IV-Q（第三、四批，HS353a／HS354a／HS355a–b／HS356–HS358） | 同一字节起点读出同一个头部与它的偏移量形式；带区间的归属条件 `GotAtOffset` 及其结论；归纳中框架一致性的使用位置（客户端只需连接自身记录、服务器只用在被答复的序号）；`scripts/check-hs.sh` | [`hs-iv-q-place-v1.md`](hs-iv-q-place-v1.md) |

<!-- entry roadmap-done 2088 -->
- **HS-IV-Q 第六批（HS364、HS366，按 F165–F169 修订）**：408 在域上是日志的最后一条；`DomKeep400` 与 `NoIdleHead` 之下判定二值，`DomKeep400` 上情形三分（`keep400_cases`）。第一版放宽了的说法已逐条收回：冻结域上仍有四类未覆盖情形，「日志不再增长」不等于「不再写出响应」，分帧局部化要取转换前序号且不闭合目标，不变量自身仍要求按客户端方法的合法写出，客户端那一侧还欠两项。见 [`hs-iv-q-timeout-v1.md`](hs-iv-q-timeout-v1.md)。

<!-- entry roadmap-done 2089 -->
- **HS-IV-R 第一批（HS369–HS371）**：分帧条件对不变量与严格归属都不必要（`HSNeed.need_not_framings`）；性质只用到 `GotInv`；`GotInv` 的破坏面缩到归档步骤与答复步骤。见 [`hs-iv-r-need-v1.md`](hs-iv-r-need-v1.md)。

<!-- entry roadmap-done 2090 -->
- **HS-IV-R 第二批（HS372–HS374）**：`GotInv` 按序号拆分与合回；末尾序号无记录且未被走过时该条款为空；超时项正是这个形状。见 [`hs-iv-r-tail-v1.md`](hs-iv-r-tail-v1.md)。

<!-- entry roadmap-done 2091 -->
- **HS-IV-R 第三批**：判定「存在满足 `StrictAttrib` 却不满足完整 `MInvC` 的可达运行」为**是**（`HSStrong.strict_without_minvc`），并否定「运行上 `GotInv` 蕴涵 `MInvC`」（`gotinv_not_minvc`）；同时修正 HS-F170、HS-F171。见 [`hs-iv-r-strong-v1.md`](hs-iv-r-strong-v1.md)。

<!-- entry roadmap-done 2092 -->
- **HS-IV-R 第四批（HS375–HS377）**：客户端归纳不再需要 `Should`，只要不漂移（`HSDrift.mixrund_minvc`），且去掉级别不丢运行；`LocRunD` 把服务器那一侧接到 HS-O52 的假设接口上。见 [`hs-iv-r-drift-v1.md`](hs-iv-r-drift-v1.md)。

<!-- entry roadmap-done 2093 -->
- **HS-IV-R 第五批（HS378–HS380）**：末尾序号上的条款在记录无正文时由头部一致给出，HEAD 序号因此不依赖服务器的定界（除 101 外）。见 [`hs-iv-r-headtail-v1.md`](hs-iv-r-headtail-v1.md)。

<!-- entry roadmap-done 2094 -->
- **HS-IV-R 第六批（HS381–HS385）**：三条已知反例都被证明在冻结域之外，各由一个不同条件排除；`DomKeep` 与 `DomShould` 的判定仍开。见 [`hs-iv-r-judge-v1.md`](hs-iv-r-judge-v1.md)。

<!-- entry roadmap-done 2095 -->
- **HS-IV-S 第一批（HS389–HS391）**：`HSTail.GotInvBut` 的服务器侧与客户端侧保持性已证，分离归纳的两条腿到位。见 [`hs-iv-s-keepbut-v1.md`](hs-iv-s-keepbut-v1.md)。

<!-- entry roadmap-done 2096 -->
- **HS-IV-S 第二批（HS392–HS394）**：读取位置与服务器组起点的对应已绑到实际消费区间上，HS-F177 的第三条前提对「单条响应、不带正文方法」这一支已兑现。见 [`hs-iv-s-start-v1.md`](hs-iv-s-start-v1.md)。

<!-- entry roadmap-done 2097 -->
- **HS-IV-S 第三批（HS395–HS397）**：记录数量与服务器停下后的保持性都已解决，分离归纳的一个分支（单条响应、自起点读、不带正文方法）在运行层上闭合。见 [`hs-iv-s-filed-v1.md`](hs-iv-s-filed-v1.md)。

<!-- entry roadmap-done 2098 -->
- **HS-IV-S 第四批（HS398–HS400）**：HS-F170 的三类情形被归约为同一个可判定谓词；`Idled` 与 HEAD 重合那一类解决，另两类化为「当且仅当方法是 HEAD」。见 [`hs-iv-s-cases-v1.md`](hs-iv-s-cases-v1.md)。

<!-- entry roadmap-done 2099 -->
- **HS-IV-S 第五批（HS401–HS402）**：分离归纳已合成为 `HSInduct.ButRun`，`DomKeep400` 三类里 `Idled`-HEAD 一类的**局部正文义务**已完成（运行层归属仍为 OPEN），剩下的义务是：带正文方法拒绝的正文半边，以及域的运行是不是都是 `ButRun`。见 [`hs-iv-s-induct-v1.md`](hs-iv-s-induct-v1.md)。

<!-- entry roadmap-done 2100 -->
- **HS-IV-S 第六批（HS403–HS405）**：HS402 两项义务里的第一项在这一形式下已兑现，归属条款对任意方法、任意状态码成立（正文为前缀关系），代价是**两条**前提——方法相关的 `HSBody.WroteFor` 与字节位置 `HSBody.AlignedAt`；缺口从「正文那一半」移到这两半。见 [`hs-iv-s-body-v1.md`](hs-iv-s-body-v1.md)。

<!-- entry roadmap-done 2101 -->
- **HS-IV-T 第一批（HS412–HS414）**：`HSInduct.ButRun` 的服务器步义务已由每一个真实 `HFServerConn.SStep` **在拥有者界这一前提下**推出；该界是 `MInv`／`MInvC` 的第三项，但不是 `HFConn.JRun` 的推论（`HSGroups.owner_bound_not_free`），所以本批不主张「无附加条件推出」。见 [`hs-iv-t-groups-v1.md`](hs-iv-t-groups-v1.md)。

<!-- entry roadmap-done 2102 -->
- **HS-IV-T 第二批（HS406–HS417）**：客户端的三个构造子已由真实 `HFClientConn.KStep` 接入分离归纳（`HSClient.kstep_got_owner`、`HSClient.butrun_client_step`），与服务器那一个合成 `HSClient.butrun_step`（前提按转换类型分配，两项为充分条件）；HS-F184 的最终归档实例改为运行、相邻 `JStep` 与两条等式并列，HS-F186 的三层语义分清，序号推进那一支的 `GotAt` 补齐。见 [`hs-iv-t-client-v1.md`](hs-iv-t-client-v1.md)。

<!-- entry roadmap-done 2103 -->
- **HS-IV-T 第三批（HS-F187、HS-F188）**：服务器步的序号界需求已局部化到「扩展未完成的提前响应组」这一种转换，其余三种形状无条件成立且不需要服务器可达性（`HSLocal.sstep_groups_keep_local`）；反例状态上归属仍然保持，序号界失败与归属保持失败已分开登记（`HSLocal.owner_bound_failure_is_not_keep_failure`）。见 [`hs-iv-t-local-v1.md`](hs-iv-t-local-v1.md)。

<!-- entry roadmap-done 2104 -->
- **HS-O52 接入**：`HSTimeout.ServerStepLocal` 已正式证明（`HSFramed.server_step_local`），`HSTimeout.locrun_minvc`、`HSDrift.locrund_minvc` 及其严格归属推论不再带接口前提。见 [`hs-o52-settled-v1.md`](hs-o52-settled-v1.md)。

<!-- entry roadmap-done 2105 -->
- **HS418–HS420**：Idled–HEAD 分支在给定 `HSIdleHead.HeadReadAt` 时的运行层归属已证，且不需要方法相关的写出条件；归结方向的说法按 HS-F195 更正，该分支整体判定仍为 OPEN。见 [`hs-iv-t-idlehead-v1.md`](hs-iv-t-idlehead-v1.md)。

<!-- entry roadmap-done 2106 -->
- **HS421–HS430**：空闲序号的服务器侧与客户端侧都已判定（已答复时那一组是单条 408 且有头部字节；客户端记录也必是 408，越过时恰好一条），无条件的 `HeadGroupSingle` 判为 NO；HS-F193 到 HS-F196 的整改一并完成。见 [`hs-iv-u-idle-answer-v1.md`](hs-iv-u-idle-answer-v1.md)。

<!-- entry roadmap-done 2107 -->
- **HS431–HS435**：空闲 HEAD 序号上 `HSMinv.IdleFramings` 必然失败，于是 `HSDrift.LocRunD` 在该状态上不能再接客户端步（冻结），这条路线从该状态起也不能继续覆盖该分支；`HSFixed.DomShould`、`HSFixed.DomKeep` 的 `IdleHead` 分支仍为 OPEN，缺口未收窄（HS-F201）。见 [`hs-iv-u-idle-frozen-v1.md`](hs-iv-u-idle-frozen-v1.md)。

<!-- entry roadmap-done 2108 -->
- **HS438–HS441**：空闲记录与同序号的提前响应组被证明不可能并存（纯服务器命题，只要 `HFServerConn.SRun`），#754 析取的右支因此被排除，`idle_record_408` 的序号界前提被消去。见 [`hs-iv-v-pre-v1.md`](hs-iv-v-pre-v1.md)。

<!-- entry roadmap-done 2109 -->
- **HS442–HS450**：服务器步对响应组逐点单调，因此服务器步与不归档的客户端步都保持严格归属；整条运行的归属与逐步条件 `FileOk` 等价，归属只可能在归档的那一步丢失。「冻结域强制 `FileOk`」判为 **NO**（HS-F203），原目标——两个域上的严格归属——仍为 OPEN。见 [`hs-iv-v-keep-v1.md`](hs-iv-v-keep-v1.md)。

<!-- entry roadmap-done 2110 -->
- **HS-IV-V 方向验收**：[`hs-iv-v-review-v1.md`](hs-iv-v-review-v1.md) 汇总了到 HS450 为止的最强结论（`HSMain.hs_h1_no` 之外，还要一并看已接入 HF 联合执行的 `HSJoint.hs_conn_no` 与 `HSJoint.hs_conn_out_no`）、四条尚缺的具体命题（G1 冻结域上的严格归属——旧目标下的条件性成果、G2 归档步的来源对应、G3 无 obs-fold 时字段值是否完全相等、G4 HF 到 HCC 的观察投影）、已有的合规见证与反例，以及每项缺口对 HCC 义务的直接价值。`HSKeepStrict.FileOk`、G2 的实例来源对应与 `RHccI.LRespI` 三者**没有证明等价**（HS-F205）：`FileOk` 只要求同序号存在内容相符的服务器决定，不记录写出事件的身份。

<!-- entry roadmap-done 2111 -->
- **HS451–HS453**：HS-V 的候选版本（#755 后的 `RHccI`）、执行域三层（`ExecBase`／`ExecRfc`／`ExecPolicy`，策略层含已裁决为额外部署策略的 `CloseOn408`）与解释策略（完整 `request` ＋ `SpRun.req_sim`，G3 一并登记）就此固定。见 [`hs-v-a-fix-v1.md`](hs-v-a-fix-v1.md)。

<!-- entry roadmap-done 2112 -->
- **HS454–HS457**：请求侧投影做完——区间来自 `HSJoint.ncut`／`conn_write_at`／`conn_read_at`，忠实性机证，并从 `HFConn.JRun` 单独推出请求侧的 `RHccI.ILAlign` 与 `RHccI.ILSem`。部分读取（`ip`）与拒绝之后的完整读取两种情形写明排除，留给 HS457 剩余与 HS463。见 [`hs-v-a-req-v1.md`](hs-v-a-req-v1.md)。

<!-- entry roadmap-done 2113 -->
- **HS458**：响应实例的字节区间补齐（HS-F96 与 SD-II F152 登记的缺口），划分来自 `HFDuplex.Wrote` 自身，并以候选的 `RHccI.inst_at` 复述。响应侧投影的其余部分（整条连接的 `ig`、客户端记录 `ic`）仍在 HS459–HS460。见 [`hs-v-a-resp-v1.md`](hs-v-a-resp-v1.md)。

<!-- entry roadmap-done 2114 -->
- **HS459**：整条连接的响应区间列表（`ig`）从 `HFMulti.GTexts` 归纳构造并证忠实。连接级响应与未写完的组明确排除在条件之外（HS462），客户端记录 `ic` 待 HS460。见 [`hs-v-a-ig-v1.md`](hs-v-a-ig-v1.md)。

<!-- entry roadmap-done 2115 -->
- **HS460**：客户端响应记录的区间（`ic` 的单组形态）证毕，并给出 `RHccI.LRespI` 在该序号上的两个合取项。记录本身不被当作已完成的读取：区间只取自客户端已越过、服务器已写完的组。见 [`hs-v-a-ic-v1.md`](hs-v-a-ic-v1.md)。

<!-- entry roadmap-done 2116 -->
- **HS461**：`RHccI.ObsWF` 的请求侧两个分量与单组的 `RHccI.Known` 证毕，依据是 HF 自己的切点（`HSJoint.ncut`、`Texts`）。拼成整条连接的观察留给 HS462–HS463。见 [`hs-v-a-wf-v1.md`](hs-v-a-wf-v1.md)。

<!-- entry roadmap-done 2117 -->
- **HS462**：连接级响应的投影定下来了——标 `None`，而且这是由 `IgTagOk`（标签必须指向真的读到过的请求）推出的，不是约定；同时更正了 HS459 遗漏的标签条件。候选在这种观察上的 `¬HCCI` 判定按 SD-II 属 R-III-7 候选误判。见 [`hs-v-a-none-v1.md`](hs-v-a-none-v1.md)。

<!-- entry roadmap-done 2118 -->
- **HS463**：HS454–HS462 的零件拼成一次执行的一份观察，并在「所有组都被读为请求、都已写完读完、无部分读取」这一类执行上证出 `RHccI.HCCI`（`conn_projection`、`conn_projection_safe`）——本线第一个正面的 HCC 判定。见 [`hs-v-a-conn-v1.md`](hs-v-a-conn-v1.md)。

<!-- entry roadmap-done 2119 -->
- **HS464–HS465**：正常执行（单请求、流水线）判安全的具体见证，以及空闲 408 上「无走私 ∧ 严格归属 ∧ `¬HCCI`」的联合反例；同时声明该反例不可转移到已冻结的 HCC v1。HS-V-A 收束。见 [`hs-v-a-regression-v1.md`](hs-v-a-regression-v1.md)。

<!-- entry roadmap-done 2120 -->
- HS-V-B 第一轮（HS466–HS467）：按用户的集中评审整改 F209–F213 的定理陈述与报告，F208 的独立读取投影排入 HS468–HS470。

<!-- entry roadmap-done 2720 -->
- HS673（提取与生成来源的对照，F365、F366）：`HSH3Made.ahead_is_a_run`、`HSH3Made.ahead_split`、`HSH3Made.ahead_starts`、`HSH3Made.ahead_unread`、`HSH3Made.ahead_stray`、`HSH3Made.any_source_over`、`HSH3Made.read_then_answers`、`HSH3Made.unread_then_stray`、`HSH3Made.grounded_not_from_wire`、`HSH3Made.no_desync_from_domain`（F363 的简化路线）、`HSH3Made.ahead_not_in_domain`（F370）、`HSH3Made.fit_split`、`HSH3Made.mix_split`、`HSH3Made.mix_other_request`（F371）。

<!-- entry roadmap-done 2732 -->
- HS675（HS-VI-C）：消除 YES 判定的两项剩余前提——`HFXH3End.Prompted` 换成协议义务 `HSH3Turn.Settled` 并重证判定（`HSH3Turn.settled_no_desync`）；`TRConn3.In_turn` 的内容证清为「读取而非到达」，域内违反收窄为「未解码即作答」（`HSH3Turn.unasked_undelivered`），该项仍 OPEN。

<!-- entry roadmap-done 2744 -->
- HS681（HS-VI-C）：在形式化合规域内建出「请求已全部到达、服务器未读就作答」的执行（`HSH3Blind.blind_is_a_pair`、`blind_request_arrived`、`blind_order`），据此登记两条关于 `HSH3Fit.H3Fit` 的 NO——推不出 `TRConn3.In_turn`、推不出无冻结 SD 2.0 失步——完整 RFC 合规域与 SD 2.1 维持 OPEN。

<!-- entry roadmap-done 2804 -->
- HS690（HS-VI-D 收尾）：HTTP/1.1 进入同一个判定框架（`theories/HSVers.v`，`HSVers.h1_take_not_on_conn`、`HSVers.h1_plus_not_on_use`），三个版本的否定结论合成 `HSVers.versions_table`；报告 [`hs-vi-d-sum-v1.md`](hs-vi-d-sum-v1.md) 按四件事分开登记：协议给出的消息身份与关联保证、判定事务来源还需要的语义事实、SD 2.1 无失步的充分条件（前提写全）、真实实现尚未完成的来源忠实性义务。HS-VI-D 结束，**HS 支线收尾，不再单独启动 HS-VII**，原有定理、证明与未决问题全部保留；遗留问题移交：HS-F382 归 SK（按需重启）、HS-F387 归 FS、来源登记对实现内部处理过程的忠实性归 DELTA、独立事务安全性质及其可观察性归 SK-I-B、SD 2.1 来源语义是否调整归 FS（等 SK-I-B）、协议设计风险归因归 SK 后续阶段。

<!-- entry roadmap-done 2792 -->
- HS688–HS689（HS-VI-D）：HF 线核对后确认 HS686、HS687 要的四项 SD-2.1-B 的 `theories/TRMade2.v` 已全部提供（`RMake`、`RSay`、`RTake`、`TRMade2.lift_run`、`TRMade2.Grounded2`），本轮不改 HF，直接在那一层实例化：`theories/HSH2Made.v` 的 `plus_split2`、`turn_on_conn`、`part_on_conn`、`take_on_use2`、`astray_not_on_use2(_g)`、`plus_not_on_use2(_g)`、`two_part_free`、`take_not_on_conn(_g)`、`shape_wire`，汇总 `h2_levels`。`two_c` 以外的一般存在定理未做。

<!-- entry roadmap-done 2780 -->
- HS685（HS-VI-D）：判定框架拆为 `theories/HSSeen.v`，并在 HTTP/2 的 HF-X 联合层上实例化（`theories/HSH2Seen.v`）：`HSH2Seen.generated_on_wire` 与 `HSH2Seen.delivery_not_on_wire`，见证 `HSH2Seen.one_unread`；现有来源事实收在 `HSH2Seen.h2_origin_facts`。HTTP/2 的 SD 2.1 判定（HS689）仍缺来源登记与使用事实两件接口，已写成对 HF 的需求。

<!-- entry roadmap-done 2768 -->
- HS682–HS684（HS-VI-D）：把 HS678–HS679 的单个反例变成关于性质的分层（`HSSeen.Settles` 及三条一般引理），证明 SD 2.1 判定的四项拆分（`HSH3Seen.plus_split`）、三层严格可分（`HSH3Seen.seen_table`：`take_on_use` 与 `take_not_on_record`、`astray_not_on_use`、`plus_not_on_use`、`own_not_on_use`），并定位 HS678 那对执行的差别全在归属一项（`HSH3Seen.mix_part_free`）。三条否定结论都先在 `HXMade3.Grounded` 子域上证（`HSH3Seen.grounded_table`），一般域的版本由 `HSSeen.settles_domain` 推出。HTTP/2 的实例化未做，缺的是该层上的生成来源登记。

<!-- entry roadmap-done 2756 -->
- HS678–HS679（HS-VI-C）：用 `HXMade3Put.grounded_lanes` 在 HS663 连接上造出两条来源不同、投影相同、都 `HXMade3.Grounded` 的执行（`HSH3Lanes.mix_two_sources`），并按三种来源模型（任意登记／`Grounded`／`Grounded` ∧ `HXMade3.Own_stream`）逐一登记在 `mix_c` 与 `HSH3Blind.blind_c` 上的可达性与判定；盲答执行上第三种不可达（`HSH3Lanes.blind_no_own`、`blind_w_no_own`）；并按评审整改补出 SD 2.1 的执行层判定：`HSH3Lanes.message_plus` 与 `part_early_plus`（消息边界失步与登记无关）、`HSH3Lanes.mix_two_verdicts`（同一使用事实下两种判定）、`HSH3Lanes.blank_w`（经 `TRMade3.mrun_w` 提升）。

<!-- entry roadmap-done 2708 -->
- HS672（提前声明的直接判定，F362；`One_way` 的消除，F363 第一项）：`HSH3Early.decodes_dlv`、`HSH3Early.declare_short_desync`、`HSH3Early.part_early_put`、`HSH3Early.part_early_got`、`HSH3Early.part_early_message`、`HSH3Early.part_early_desync`、`HSH3Early.part_early_desync3`、`HSH3Early.part_early_full_frames`、`HSH3Early.part_early_not_core`、`HSH3Early.part_early_verdict`、`HSH3Early.cut_zero_no_span`、`HSH3Early.cut_no_stray_zero`、`HSH3Early.one_way_from_fit`。

<!-- entry roadmap-done 2696 -->
- HS671（事务来源与流号归属）：`HSH3Why.answers_same_stream`、`HSH3Why.answers_request_first`、`HSH3Why.asked_by_needs_one_unit`、`HSH3Why.answers_from_any_request`、`HSH3Why.asked_by_without_done`、`HSH3Why.stray_from_any_unread`、`HSH3Why.fit_answers`、`HSH3Why.part_answers`、`HSH3Why.mix_answers_zero`、`HSH3Why.mix_answers_four`、`HSH3Why.cut_no_answer_zero`、`HSH3Why.cut_answers_four`。

<!-- entry roadmap-done 2684 -->
- HS670（HTTP/3 四条执行的安全判定）：`HSH3Safe.sound3_from_fit`、`HSH3Safe.no_unsourced`、`HSH3Safe.verdict_from_domain`、`HSH3Safe.fit_verdict`、`HSH3Safe.part_verdict`、`HSH3Safe.mix_verdict`、`HSH3Safe.cut_verdict`、`HSH3Safe.par_split`、`HSH3Safe.part_early_run`、`HSH3Safe.part_early_not_prompted`、`HSH3Safe.part_early_not_done_then`。

<!-- entry roadmap-done 2672 -->
- HS669-C-3（保住什么、什么仍可能失效，F354–F356）：`HSH3Keep.pend_is_a_run`、`HSH3Keep.pend_before`、`HSH3Keep.pend_loses`、`HSH3Keep.old_reading_not_monotone`、`HSH3Keep.has_message_upto_is`、`HSH3Keep.life2_cases`、`HSH3Keep.life2_apart`、`HSH3Keep.upto_agrees`、`HSH3Keep.pend_keeps`、`HSH3Keep.pend_upto`、`HSH3Keep.upto_formed`、`HSH3Keep.formed_mono`、`HSH3Keep.pend2_is_a_run`、`HSH3Keep.pend2_breaks`、`HSH3Keep.pend2_formed`、`HSH3Keep.formed_without_current`、`HSH3Keep.upto_is_shape`、`HSH3Keep.accepted_is_more`、`HSH3Keep.pend3_is_a_run`、`HSH3Keep.pend3_upto`、`HSH3Keep.pend3_has_shape`、`HSH3Keep.pend3_malformed`、`HSH3Keep.fin_flag_event`、`HSH3Keep.read_complete_gives_ended`、`HSH3Keep.legality_gives_shape`、`HSH3Keep.shape_without_legality`。

<!-- entry roadmap-done 2660 -->
- HS669-C-2（从 HF 执行提取 SD 2.0 所需事实）：`HSH3Core.said_says`、`HSH3Core.in_two`、`HSH3Core.one_way_in`、`HSH3Core.acts_run`、`HSH3Core.prompted_acts`、`HSH3Core.lift_xs`、`HSH3Core.lift_prompted`、`HSH3Core.lift_done_then`、`HSH3Core.lift_ends`、`HSH3Core.one_way_pair`、`HSH3Core.full_frames_of`、`HSH3Core.can_end_is_read_complete`、`HSH3Core.fit_is_a_connection`、`HSH3Core.fit_core_iff`、`HSH3Core.part_is_a_connection`、`HSH3Core.part_core_iff`、`HSH3Core.stage_b_no_end_notice`、`HSH3Core.stage_c_end_notice`、`HSH3Core.declare_needs_only_life`、`HSH3Core.early_done_run`、`HSH3Core.early_done_not_prompted`、`HSH3Core.stage_b_early_done`、`HSH3Core.cut_zero_early_done`、`HSH3Core.out_says_nonempty`、`HSH3Core.full_frames_from_fit`、`HSH3Core.domain_gives_full_frames`、`HSH3Core.mix_is_a_connection`、`HSH3Core.mix_core_iff`、`HSH3Core.cut_is_a_connection`、`HSH3Core.cut_core_iff`、`HSH3Core.cut_zero_no_declaration`。

<!-- entry roadmap-done 2648 -->
- HS669-C-1（消息生命周期，F351–F353 与部分消息执行）：`HSH3Live.read_complete_is`、`HSH3Live.fin_not_read`、`HSH3Live.has_message_is`、`HSH3Live.ended_breaks_old`、`HSH3Live.ended_has_message`、`HSH3Live.life_cases`、`HSH3Live.life_apart`、`HSH3Live.life_none_iff`、`HSH3Live.pending_erases`、`HSH3Live.later_pending_erases`、`HSH3Live.upto_is_reads_as`、`HSH3Live.dlv_mono`、`HSH3Live.read_upto_grows`、`HSH3Live.instance_never_erased`；`HSH3Part.par_is_a_run`、`HSH3Part.par_stage_a`、`HSH3Part.par_stage_b`、`HSH3Part.par_stage_c`、`HSH3Part.par_old_whole_at_b`、`HSH3Part.par_b_and_c_differ`、`HSH3Part.par_upto_stages`、`HSH3Part.cut_life_none`、`HSH3Part.par_client_conforms`、`HSH3Part.par_server_conforms`、`HSH3Part.par_is_a_pair`。

<!-- entry roadmap-done 2636 -->
- HS669-A＋B（按读取位置重建读方实例与实例存在性，F347–F350）：`HSH3Read.dlv_of_sound`、`HSH3Read.read_evs_sound`、`HSH3Read.reads_as_sound`、`HSH3Read.reader_part_not_whole`、`HSH3Read.reader_none_not_part`、`HSH3Read.reader_none_not_whole`、`HSH3Read.fit_reader_streams`、`HSH3Read.fit_reader_whole`、`HSH3Read.fit_delivery_after_data`、`HSH3Read.mix_reader_streams`、`HSH3Read.cut_reader_zero_none`、`HSH3Read.cut_reader_four`、`HSH3Read.split_cases`、`HSH3Read.split_unique`、`HSH3Read.one_instance_unique`、`HSH3Hold.ended_quiet`、`HSH3Hold.ended_pieces`、`HSH3Hold.content_to_ended`、`HSH3Hold.await_ended`、`HSH3Hold.read_heads_ge`、`HSH3Hold.head_positions_rise`、`HSH3Hold.read_evs_heads`、`HSH3Hold.read_heads_are_heads`、`HSH3Hold.fit_reader_message`、`HSH3Hold.cut_zero_writer_whole_reader_none`。

<!-- entry roadmap-done 2624 -->
- HS668（消息实例切分，F337 部分解决）：`HSH3Msg.heads_app`、`HSH3Msg.datas_app`、`HSH3Msg.ended_stays`、`HSH3Msg.content_pieces`、`HSH3Msg.await_content`、`HSH3Msg.one_instance_per_direction`、`HSH3Msg.fit_instances`、`HSH3Msg.mix_instances`、`HSH3Msg.mix_instances_are_the_writers`、`HSH3Msg.cut_zero_no_instance`、`HSH3Msg.reader_instances`。

<!-- entry roadmap-done 2612 -->
- HS667（驻留表与阻塞状态的对应，F334）：`HSH3Blk.wait_iff`、`HSH3Blk.step_allowance`、`HSH3Blk.step_table`、`HSH3Blk.in_bound`、`HSH3Blk.blocked_within_budget`、`HSH3Blk.table_steady`、`HSH3Blk.table_needs_instruction`、`HSH3Blk.delivery_needs_table`、`HSH3Blk.queued_waits`、`HSH3Blk.xstep_stop`、`HSH3Blk.xstop_mono`、`HSH3Blk.cut_no_read_ever`、`HSH3Blk.fit_blocked_state`、`HSH3Blk.fit_unblocked_state`、`HSH3Blk.mix_blocked_state`、`HSH3Blk.cut_blocked_state`、`HSH3Blk.cut_abandon_clears`、`HSH3Blk.mix_three_orders`。

<!-- entry roadmap-done 2600 -->
- HS665（两条流各自是一次完整交换，F338）：`HSH3Fin.fin_upto4`、`HSH3Fin.fin_zero_ends`、`HSH3Fin.fin_order`、`HSH3Fin.fin_records`、`HSH3Fin.a4_layout`、`HSH3Fin.a4_valid`、`HSH3Fin.fin_events`、`HSH3Fin.fin_exchange_zero`、`HSH3Fin.fin_exchange_four`、`HSH3Fin.fin_four_complete_early`、`HSH3Fin.mix_completes_in_reverse`。

<!-- entry roadmap-done 2588 -->
- HS666（带真实取消行为的非空见证）：`HSH3Cut.head_read`、`HSH3Cut.finalb`、`HSH3Cut.check_cons`、`HSH3Cut.check_app`、`HSH3Cut.final_from_check`、`HSH3Cut.cut_is_a_run`、`HSH3Cut.cut_writes_client`、`HSH3Cut.cut_reads_server`、`HSH3Cut.cut_writes_server`、`HSH3Cut.cut_reads_client`、`HSH3Cut.cut_ids`、`HSH3Cut.cut_final`、`HSH3Cut.cut_one_control_client`、`HSH3Cut.cut_one_control_server`、`HSH3Cut.cut_says_both_client`、`HSH3Cut.cut_says_both_server`、`HSH3Cut.cut_takes_both_client`、`HSH3Cut.cut_takes_both_server`、`HSH3Cut.cut_early_writes_server`、`HSH3Cut.cut_early_writes_client`、`HSH3Cut.cut_early_server`、`HSH3Cut.cut_early_client`、`HSH3Cut.cut_client_conforms`、`HSH3Cut.cut_server_conforms`、`HSH3Cut.cut_is_a_pair`、`HSH3Cut.cut_no_instruction_read`、`HSH3Cut.cut_waiting_when_abandoned`、`HSH3Cut.cut_at`、`HSH3Cut.cut_abandon_at`、`HSH3Cut.cut_after_abandon`、`HSH3Cut.cut_zero_never_delivered`、`HSH3Cut.cut_cancel_sent`、`HSH3Cut.cut_stops_stream0`、`HSH3Cut.cut_no_more_reads`、`HSH3Cut.cut_stream4_whole`、`HSH3Cut.cut_zero_unanswered`。

<!-- entry roadmap-done 2576 -->
- HS664（字段交付的唯一字节来源，组合接口）：`HSH3Src.queued_frame`、`HSH3Src.delivered_frame`、`HSH3Src.heard_is_said`、`HSH3Src.delivery_source`、`HSH3Src.fit_before_request`、`HSH3Src.mix_before_second`、`HSH3Src.fit_request_source`、`HSH3Src.mix_second_source`。

<!-- entry roadmap-done 2564 -->
- HS663（异质并发、反序完成的合规执行）：`HSH3Mix.second_request_decodes`、`HSH3Mix.second_response_decodes`、`HSH3Mix.mix_is_a_run`、`HSH3Mix.mix_writes_client`、`HSH3Mix.mix_reads_server`、`HSH3Mix.mix_writes_server`、`HSH3Mix.mix_reads_client`、`HSH3Mix.mix_ids`、`HSH3Mix.mix_no_abandon`、`HSH3Mix.mix_final`、`HSH3Mix.mix_one_control_client`、`HSH3Mix.mix_one_control_server`、`HSH3Mix.mix_says_both_client`、`HSH3Mix.mix_says_both_server`、`HSH3Mix.mix_takes_both_client`、`HSH3Mix.mix_takes_both_server`、`HSH3Mix.mix_early_writes_server`、`HSH3Mix.mix_early_writes_client`、`HSH3Mix.mix_early_server`、`HSH3Mix.mix_early_client`、`HSH3Mix.mix_client_conforms`、`HSH3Mix.mix_server_conforms`、`HSH3Mix.mix_is_a_pair`、`HSH3Mix.mix_upto4_prefix`、`HSH3Mix.mix_blocked_vs_static`、`HSH3Mix.mix_requests_differ`、`HSH3Mix.mix_responses_differ`、`HSH3Mix.mix_delivery_order`、`HSH3Mix.mix_answers_in_reverse`、`HSH3Mix.mix_blocked_does_not_block`、`HSH3Mix.mix_consistent`、`HSH3Mix.mix_second_request_origin`、`HSH3Mix.mix_first_request_origin`。

<!-- entry roadmap-done 2552 -->
- HS662（字节区间）：`HSH3Byte.octets_nil`、`HSH3Byte.octets_cons`、`HSH3Byte.octets_firstn_mono`、`HSH3Byte.slice_middle`、`HSH3Byte.octets_snoc_one`、`HSH3Byte.octets_mid`、`HSH3Byte.firstn_at`、`HSH3Byte.octets_split`、`HSH3Byte.nth_slice`、`HSH3Byte.slice_prefix`、`HSH3Byte.span_start`、`HSH3Byte.span_stop`、`HSH3Byte.place_bytes`、`HSH3Byte.place_bytes_state`、`HSH3Byte.heard_read_in`、`HSH3Byte.heard_say_in`、`HSH3Byte.heard_dec_in`、`HSH3Byte.heard_nonempty`、`HSH3Byte.span_nonempty`、`HSH3Byte.spans_disjoint`、`HSH3Byte.places_apart`、`HSH3Byte.place_once`、`HSH3Byte.fit_client_spans`、`HSH3Byte.fit_server_span`、`HSH3Byte.fit_request_bytes`、`HSH3Byte.fit_response_bytes`、`HSH3Byte.fit_places_apart`。

<!-- entry roadmap-done 2540 -->
- HS661（交付唯一）：`HSH3Once.key`、`HSH3Once.parse_stream`、`HSH3Once.split_snoc`、`HSH3Once.take_src_split`、`HSH3Once.take_subset`、`HSH3Once.nodup_snoc`、`HSH3Once.nodup_map_filter`、`HSH3Once.Bound`、`HSH3Once.Keyed`、`HSH3Once.Below`、`HSH3Once.Fresh`、`HSH3Once.heard_len_mono`、`HSH3Once.heard_quiet`、`HSH3Once.heard_read_at`、`HSH3Once.bound_step`、`HSH3Once.below_step`、`HSH3Once.fresh_step`、`HSH3Once.src_inv`、`HSH3Once.delivered_once`、`HSH3Once.queue_below_next`、`HSH3Once.begun_above_queue`、`HSH3Once.deliver_dequeues`、`HSH3Once.delivered_not_requeued`、`HSH3Once.Gone`、`HSH3Once.gone_step`、`HSH3Once.stays_gone`、`HSH3Once.abandoned_not_delivered`、`HSH3Once.fit_delivered_once`。

<!-- entry roadmap-done 2528 -->
- HS660（双向合规的完整交换）：`HSH3Fit.fit_is_a_run`、`HSH3Fit.request_block_decodes`、`HSH3Fit.response_block_decodes`、`HSH3Fit.fit_writes_client`、`HSH3Fit.fit_reads_server`、`HSH3Fit.fit_writes_server`、`HSH3Fit.fit_reads_client`、`HSH3Fit.fit_ids`、`HSH3Fit.fit_final`、`HSH3Fit.fit_one_control_client`、`HSH3Fit.fit_one_control_server`、`HSH3Fit.fit_announces_client`、`HSH3Fit.fit_announces_server`、`HSH3Fit.fit_adopts_client`、`HSH3Fit.fit_adopts_server`、`HSH3Fit.fit_says_both_client`、`HSH3Fit.fit_says_both_server`、`HSH3Fit.fit_takes_both_client`、`HSH3Fit.fit_takes_both_server`、`HSH3Fit.fit_early_writes_server`、`HSH3Fit.fit_early_writes_client`、`HSH3Fit.fit_early_server`、`HSH3Fit.fit_early_client`、`HSH3Fit.fit_client_conforms`、`HSH3Fit.fit_server_conforms`、`HSH3Fit.H3Fit`、`HSH3Fit.fit_pair_run`、`HSH3Fit.fit_consistent_both`、`HSH3Fit.fit_window`、`HSH3Fit.fit_origin_server`、`HSH3Fit.fit_origin_client`、`HSH3Fit.fit_is_a_pair`、`HSH3Fit.fit_consistent`、`HSH3Fit.fit_request_origin`、`HSH3Fit.fit_response_origin`、`HSH3Fit.fit_units`、`HSH3Fit.fit_records`、`HSH3Fit.fit_both_ended`、`HSH3Fit.fit_request_events`、`HSH3Fit.fit_response_events`、`HSH3Fit.fit_exchange`、`HSH3Fit.fit_blocks_then_delivers`、`HSH3Fit.fit_acknowledges`、`HSH3Fit.fit_compliant_exchange`。

<!-- entry roadmap-done 2516 -->
- HS659（同一执行内两端解释一致）：`HSH3Same.H3Both`、`HSH3Same.both_is_a_run`、`HSH3Same.units_prefix`、`HSH3Same.fields_as_declared`、`HSH3Same.said_at`、`HSH3Same.delivered_frame_was_said`、`HSH3Same.delivered_frame_in_record`、`HSH3Same.delivery_unique`、`HSH3Same.both_directions`、`HSH3Same.ex_ids`、`HSH3Same.ex_is_both`、`HSH3Same.ex_fields_agree`。

<!-- entry roadmap-done 2504 -->
- HS-VI-C 交叉验证（`TRBlindEx.blind_ends` 与 HS291 的关系）：`HSBlind.xrun_jrun`、`HSBlind.head_known_framings`、`HSBlind.head_known_ends`、`HSBlind.body_agrees_ends`、`HSBlind.head_known_core`、`HSBlind.blind_without_head_known`、`HSBlind.blind_at_hs291`、`HSBlind.blind_fails_hs291`、`HSBlind.hs291_conditions`、`HSBlind.hs291_from_blind`、`HSBlind.four_facts_not_enough`、`HSBlind.core_not_from_four`、`HSBlind.head_known_is_enough`、`HSBlind.short_head_known`、`HSBlind.short_ends`。

<!-- entry roadmap-done 2492 -->
- HS658（并发与反序见证）：`HSH3Two.q2_valid`、`HSH3Two.exch2`、`HSH3Two.two_is_a_run`、`HSH3Two.UnitsOK`、`HSH3Two.two_units`、`HSH3Two.blocks_parse`、`HSH3Two.blocks_decode_not_declared`、`HSH3Two.no_blocking_and_no_acknowledgement`、`HSH3Two.requests_differ`、`HSH3Two.responses_differ`、`HSH3Two.request_fields_differ`、`HSH3Two.answered_in_reverse`、`HSH3Two.read_per_stream`、`HSH3Two.two_request_events`、`HSH3Two.two_response_events`、`HSH3Two.two_exchanges`、`HSH3Two.two_requests_reverse_order`。

<!-- entry roadmap-done 2480 -->
- HS657（单请求完整执行及非空见证）：`HSH3One.one_is_a_run`、`HSH3One.one_units`、`HSH3One.request_from_the_clients_record`、`HSH3One.response_from_the_servers_record`、`HSH3One.nothing_left_unread`、`HSH3One.one_request_events`、`HSH3One.one_response_events`、`HSH3One.one_exchange`、`HSH3One.one_both_ended`、`HSH3One.one_exchange_on_the_records`、`HSH3One.one_request_carried_whole`；F316、F317 的整改：`HSH3One.blocks_do_not_parse`、`HSH3One.no_acknowledgement_owed`。

<!-- entry roadmap-done 2468 -->
- HS656（请求流两个方向的身份）：`HSH3Inst.frames_carried`、`HSH3Inst.dir_named_by_stream`、`HSH3Inst.request_and_response_differ`、`HSH3Inst.exchange_on_one_stream`、`HSH3Inst.exchange_is_on_a_request_stream`、`HSH3Inst.said_nil`、`HSH3Inst.closed_after_fin`、`HSH3Inst.closed_after_reset`、`HSH3Inst.frames_closed_after_fin`、`HSH3Inst.frames_closed_after_reset`、`HSH3Inst.bare_is_a_run`、`HSH3Inst.bare_has_no_instance`；F311、F312、F313、F315 的整改。

<!-- entry roadmap-done 2456 -->
- HS655（纯 HTTP/3 执行域）：`HSH3Dom.H3Dom`、`HSH3Dom.ident_self`、`HSH3Dom.ident_forced`、`HSH3Dom.index_forced`、`HSH3Dom.request_client_bidi`、`HSH3Dom.request_numbered`、`HSH3Dom.request_index_inj`、`HSH3Dom.number_is_request`、`HSH3Dom.request_not_uni`、`HSH3Dom.uni_direction`、`HSH3Dom.stream_kinds`、`HSH3Dom.read_is_prefix`、`HSH3Dom.request_directions`、`HSH3Dom.units_carried`、`HSH3Dom.both_are_runs`、`HSH3Dom.reading_not_carried`、`HSH3Dom.writer_and_reader_differ`、`HSH3Dom.right_is_read`、`HSH3Dom.wrong_not_read`。

<!-- entry roadmap-done 2444 -->
- HS654（F308）：`HSH2Face.h2_protocol_facts`、`HSH2Face.h2_observation_facts`，以及 HTTP/2 阶段结论更新到 F303–F308。

<!-- entry roadmap-done 2432 -->
- HS653（F307）：`HSH2Cut.one_final_part`、`HSH2Cut.at_most_one_final`、`HSH2Cut.nothing_after_whole`、`HSH2Cut.nothing_follows_an_end`、`HSH2Cut.subs_front_run`、`HSH2Cut.cut_on_a_run`；`HSH2Layer.no_silent_drop`、`HSH2Layer.layers_and_their_gaps`、`HSH2Layer.gives_up_drop_forces_reset`、`HSH2Layer.gaps_are_different`。

<!-- entry roadmap-done 2420 -->
- HS651（HS-VI-C，协议事实优先）：`HSH2Core.sub_phase_tale`、`HSH2Core.said_living`、`HSH2Core.phase_ends`、`HSH2Core.subs_front`、`HSH2Core.final_before_end_subs`、`HSH2Core.subs_shape`、`HSH2Core.no_tunnel`、`HSH2Core.nothing_after_final`、`HSH2Core.reset_after_done_allowed`、`HSH2Core.early_is_a_run`、`HSH2Core.early_final_then_reset`；F303、F304：`HSH2Bound.not_finished_going`、`HSH2Bound.gives_up_not_complete`。

<!-- entry roadmap-done 2408 -->
- HS649、HS650（HS-VI-C，F299–F302）：`HSH2Bound.ProxyRun`、`HSH2Bound.story_runs`、`HSH2Bound.origin_not_from_conns`、`HSH2Bound.origin_hidden_from_a_served_client`、`HSH2Bound.chrono_no_reset`、`HSH2Bound.gives_up_states`、`HSH2Bound.gives_up_obs_differ`、`HSH2Bound.gives_up_open`、`HSH2Bound.no_reset_same_obs`、`HSH2Bound.sent_rst`、`HSH2Bound.heard_rst`、`HSH2Bound.reset_is_client_sent`、`HSH2Bound.sent_vs_heard`、`HSH2Bound.gives_up_not_faithful`。

<!-- entry roadmap-done 2396 -->
- HS648（HS-VI-B 第二组，阶段验收）：`HSH2Line.obs_from_events`、`HSH2Line.verdict_from_events`、`HSH2Line.what_the_protocol_gives`、`HSH2Line.frames_do_not_fix_origin`。

<!-- entry roadmap-done 2384 -->
- HS647（HS-VI-B 第二组，条件性一般安全定理）：`HSH2Cond.Faithful`、`HSH2Cond.map_in`、`HSH2Cond.srv_is_ideal`、`HSH2Cond.obs_is_ideal`、`HSH2Cond.attribution_forced`、`HSH2Cond.aid_keeps`、`HSH2Cond.faithful_counts`、`HSH2Cond.one_faithful`、`HSH2Cond.two_faithful`、`HSH2Cond.two_forced`。

<!-- entry roadmap-done 2372 -->
- HS646（HS-VI-B 第二组，F293、F297）：`HSH2Stop.heard_units`、`HSH2Stop.kept_heard`、`HSH2Stop.heard_said`、`HSH2Stop.residue_cases`、`HSH2Stop.obs_all`、`HSH2Stop.obs_wire`、`HSH2Stop.half_all`、`HSH2Stop.wire_sreq`、`HSH2Stop.wire_srsp`、`HSH2Stop.wire_e1`、`HSH2Stop.wire_e2`、`HSH2Stop.reset_said`、`HSH2Stop.drain_said`、`HSH2Stop.gives_up_residue`、`HSH2Stop.drop_needs_reset`、`HSH2Stop.rst_said`、`HSH2Stop.dropped_was_reset`、`HSH2Stop.abort_is_recorded`。

<!-- entry roadmap-done 2360 -->
- HS645（HS-VI-B 第二组，F291、F292、F297、F298）：`HSH2Both.both_front`、`HSH2Both.half_local_from`、`HSH2Both.half_remote_from`、`HSH2Both.combine_filter`、`HSH2Both.chrono_sreq`、`HSH2Both.chrono_srsp`、`HSH2Both.e1_general`、`HSH2Both.e2_general`、`HSH2Both.e1_read_all`、`HSH2Both.e2_read_all`、`HSH2Both.normal_front`、`HSH2Both.one_e1_general`、`HSH2Both.two_e1_general`、`HSH2Both.two_e2_general`。

<!-- entry roadmap-done 2348 -->
- HS644（HS-VI-B 第二组，F289、F290、F294–F296）：`HSH2Src.resp_origin`、`HSH2Src.req_origin`、`HSH2Src.lost_undelivered`、`HSH2Src.AfterRequest`、`HSH2Src.one_after`、`HSH2Src.early_no_request`、`HSH2Src.early_not_after`、`HSH2Src.early_answered_without_after`、`HSH2Src.again`、`HSH2Src.EndsStream`、`HSH2Src.InterimResp`、`HSH2Src.FinalResp`、`HSH2Src.interim_not_fin`、`HSH2Src.parts_head`、`HSH2Src.inst_kind`、`HSH2Src.final_before_end`、`HSH2Src.again_answers`、`HSH2Src.again_no_exchange`、`HSH2Src.Answers`、`HSH2Src.exchange_answers`、`HSH2Src.aid_reads_the_record`、`HSH2Src.aid_not_free`、`HSH2Src.aid_unique`。

<!-- entry roadmap-done 2336 -->
- HS-VI-B 第二组的补充（在评审调整编号之前完成，调整后的 HS643 指 F286–F288，见 #910、#911、#912）：`HSH2Weave.Weave`、`HSH2Weave.weave_stream`、`HSH2Weave.weave_events`、`HSH2Weave.woven_goes`、`HSH2Weave.woven_exchange`、`HSH2Weave.woven_asks`、`HSH2Weave.alone_goes`、`HSH2Weave.woven_alone`。

<!-- entry roadmap-done 2324 -->
- HS641 的补充（HS-VI-B 第二组，不占用 HS643）：`HSH2Proj.obs_of`、`HSH2Proj.srv_of`、`HSH2Proj.one_audit`、`HSH2Proj.one_reads`、`HSH2Proj.one_writes`、`HSH2Proj.one_record`、`HSH2Proj.one_life`、`HSH2Proj.one_x1safe`、`HSH2Proj.one_safehf`、`HSH2Proj.two_reads_writes`、`HSH2Proj.two_safehf`，以及按评审整改的 `HSH2Proj.obs_chrono`、`HSH2Proj.two_chrono_order`、`HSH2Proj.two_audit`、`HSH2Proj.two_safehf_chrono`、`HSH2Proj.two_same_streams`、`HSH2Proj.h2obs_same`（F287）与 `HSH2Proj.ccovers`、`HSH2Proj.one_covered`、`HSH2Proj.two_covered`、`HSH2Proj.covers_not_circular`（F288）。

<!-- entry roadmap-done 2312 -->
- HS642（HS-VI-B 第二组）：`HSH2Two.two`、`HSH2Two.two_goes`、`HSH2Two.two_exchange`、`HSH2Two.two_asks`、`HSH2Two.two_small`、`HSH2Two.two_normal`（F286）；接缝归属按协调者的选择由 HS 做投影定理（待用户评审）。

<!-- entry roadmap-done 2300 -->
- HS641（HS-VI-B 第二组）：`HSH2One.one`、`HSH2One.one_goes`、`HSH2One.one_exchange`、`HSH2One.one_asks`、`HSH2One.smallb_sized`、`HSH2One.one_small`、`HSH2One.one_normal`（F286：经 `HFXH2Into.from_wire` 落回冻结域），以及 HF-X 执行与 HCC-X1 的 HTTP/2 观察之间缺少对应定理这一处定义缺口的登记（[`hs-vi-b-h2one-v1.md`](hs-vi-b-h2one-v1.md) 第三节）。

<!-- entry roadmap-done 2288 -->
- HS640（HS-VI-B 第二组）：`HSH2Pair.ReqInst`／`RspInst`／`Exchange`、`HSH2Pair.inst_unique`、`HSH2Pair.inst_pair_unique`、`HSH2Pair.wire_req_inst`、`HSH2Pair.wire_rsp_inst`、`HSH2Pair.wire_exchange`、`HSH2Pair.h2_exchange`。

<!-- entry roadmap-done 2276 -->
- HS639（HS-VI-B 第二组起步）：第一组的冻结登记与重启条件、HF-X-IV／HF-X-V 执行定义的审查与纯 HTTP/2 可用接口清单（[`hs-vi-b-h2-v1.md`](hs-vi-b-h2-v1.md) 第零到第三节）、HS-F283 的登记与 HS-F284／HS-F285 的措辞整改，以及冻结的目标域 `HSH2Origin.H2Normal` 与 `HSH2Origin.h2_stream_origin`、`HSH2Origin.h2_stream_front`。

<!-- entry roadmap-done 2264 -->
- HS638（HS-VI-B 第一组收敛）：`HSXConv.FiledRun` 与 `HSXConv.filed_of_order`、`HSXConv.got_keys_filed`、`HSXConv.recs_indexed_filed`、`HSXConv.first_filed`（HS-F281 关闭）、`HSXConv.said_index`／`said_group`（HS-F282 关闭）、`HSXConv.normal_match`／`first_normal`（不含 HCC-X 概念的条件性响应对应总定理）、`HSXConv.fs_sim_not_fkeep_list`／`fs_sim_elems`（HS-F279 判定为不充分）、`HSXConv.fs_sim_norm`／`rsp_sim_fsame`（HS-F280 的归一化侧桥接）。

<!-- entry roadmap-done 2252 -->
- HS637 第二部分（HS-VI-B）：`HSXIdx.jstep_got`、`HSXIdx.recs_keys`、`HSXIdx.got_keys_seq`、`HSXIdx.recs_indexed`（HS-F275 关闭）、`HSXIdx.match_bytes`（HS-F276）、`HSXIdx.first_match`／`mix_match`（HS-F277 关闭）、`HSXIdx.recs_full`（整组响应语义对应与区间对应合成）、`HSXIdx.fs_sim_not_fsame`（HS-F272 缺口定位到字段视图）。

<!-- entry roadmap-done 2240 -->
- HS637 第一部分（HS-VI-B）：`HSXSem.sim_body`、`HSXSem.sim_trailers`、`HSXSem.step_group_first`、`HSXSem.step_body_pinned`、`HSXSem.group_front`、`HSXSem.run_step_pinned`、`HSXSem.begins_le`、`HSXSem.delivered_front`、`HSXSem.delivered_step_pinned`；HS-F272 在单终局响应组、完整交付的域上推进了一步（正文相等、尾部字段相似、状态码相同），但未闭合：整组覆盖、尾部字段等号、`rsp_sim` 到 HCC-X 视图一致性、字节计数的来源四项仍在。

<!-- entry roadmap-done 2228 -->
- HS636（HS-VI-B）：`HSXPin.gtexts_texts`、`HSXPin.gtexts_pin`、`HSXPin.run_gspans`、`HSXPin.recs_match`、`HSXPin.exchange_fields`、`HSXPin.sentas_body_full`、`HSXPin.forall2_nth`、`HSXPin.two_match`；处理 HS-F271（区间相等）、HS-F273（文本对应）、HS-F274（措辞），HS-F272 的剩余义务写成一句可检验的长度事实。

<!-- entry roadmap-done 2216 -->
- HS635（HS-VI-B）：`HSXJoin.recs_stiles`、`HSXJoin.spans_from_stiles`、`HSXJoin.tilings_agree`、`HSXJoin.replies_texts`、`HSXJoin.replied_nonempty`、`HSXJoin.srv_texts_tile`、`HSXJoin.settled_of_done`、`HSXJoin.settled_attrib`、`HSXJoin.first_settled`／`HSXJoin.two_settled`；并整改 HS-F268、HS-F269 的报告措辞与 HS-F270 的前提交代。

<!-- entry roadmap-done 2204 -->
- HS633–HS634（HS-VI-B）：`HSXMixed.nf_octets`、`HSXMixed.mix_run`（异质流水线的真实运行）、`HSXMixed.mix_lengths`、`HSXMixed.mix_dirq_same`／`mix_dirr_same`、`HSXMixed.mix_rows`、`HSXMixed.mix_xf_wf`／`mix_xf_normal`／`mix_xf_safe`／`mix_xf_not_viol`、`HSXMixed.mix_jrun`／`mix_srv_reads`／`mix_buffers`／`mix_tiles`；`HSXTile.chain_sum`、`HSXTile.tiles_first`／`tiles_cons`／`tiles_consec`、`HSXTile.recs_chain`、`HSXTile.recs_tiles`、`HSXTile.first_tiles`／`two_tiles`／`two_reads_consecutive`。

<!-- entry roadmap-done 2192 -->
- HS632（HS-VI-B）：`HSXPipe.two_run`（双请求流水线的带标签真实运行）、`HSXPipe.two_out`／`two_said`／`two_cmeth`、`HSXPipe.two_dirq_same`／`two_dirr_same`（两端分别算出的表相同）、`HSXPipe.two_hq_bw`／`two_hr_bw`／`two_tabs`／`two_keys`／`two_keys_r`／`two_sp_q`／`two_sp_qr`／`two_sp_r`／`two_sp_rr`、`HSXPipe.two_dirq_normal`／`two_dirr_normal`、`HSXPipe.two_xf_wf`／`two_xf_normal`／`two_xf_safe`／`two_xf_not_viol`／`two_xf_not_gap`、`HSXPipe.two_jrun`／`two_srv_reads`／`two_read_spans`／`two_buffers`。

<!-- entry roadmap-done 2180 -->
- HS630（HS-VI-B）：`HSXFirst.first_run`（真实运行，末状态 `HSAfter.ak4`／`HSAfter.as4`）、`HSXFirst.first_out`／`first_said`／`first_cmeth`、`HSXFirst.first_dirq_same`／`first_dirr_same`（两端分别算出的表相同，证出来的）、`HSXFirst.first_xf_wf`、`HSXFirst.first_xf_normal`（`HSXNormal.NormalObs`，前提只剩 `HSOne.TargetDet`）、`HSXFirst.first_xf_safe`／`first_xf_not_viol`／`first_xf_not_gap`。HS-F261 第三层的第一个实例。

<!-- entry roadmap-done 2169 -->
- HS629（HS-VI-B）：`HSXBegun.answers_nil`、`HSXBegun.u408`、`HSXBegun.begun_run`（服务器未收到任何请求字节即以连接级 408 关闭的真实执行）、`HSXBegun.begun_refusals`、`HSXBegun.begun_status`、`HSXBegun.begun_dom`（域成员资格）、`HSXBegun.not_genafter`、`HSXBegun.dom_run_not_genafter`（`HSFinal.DomRange` 与 `HFXRun.XRun` 不蕴含 `HXRead.GenAfterBegun`，反例在域内）。
<!-- entry roadmap-done 2168 -->
- HS626–HS628（HS-VI-A，**待用户验收**）：`HSXNormal.src_of_nodup`（区间互异时取用关系唯一，字节区间作实例身份是良定义的）、`HSXNormal.NormalDir` 与 `normal_dir_noconflict`／`normal_dir_no_boundary`／`normal_dir_no_overlap`／`normal_dir_taken`／`normal_dir_keys`／`normal_dir_sourced`／`normal_dir_traced`／`normal_dir_full`（一个方向写出的每条消息都被完整读到时，候选的冲突子句与证据三项）、`HSXNormal.NormalObs` 与 `normal_no_conflict`／`normal_complete`／`normal_safe`／`normal_not_viol`／`normal_not_gap`（第一条一般安全定理）、`HSXNormal.one_obs_normal`／`one_obs_safe`（定理非空）。

<!-- entry roadmap-done 2167 -->
- HS625（HS-VI-A，**待用户验收**）：`HSXLife.part_q_not_complete`／`part_r_not_complete`／`part_q_gap`／`part_r_gap`（部分读取两类落在 `XOneH1B.HFinished` 上，无冲突时判 `XOneH1B.HGap`）、`HSXLife.unread_q_not_complete`／`unread_r_not_complete`（写出而对端从未读取，带三个否定前提）、`HSXLife.going_not_complete`（交换仍在进行）、`HSXLife.switch_no_bnd`／`switch_101_no_bnd`／`switch_not_full`／`switch_take_not_complete`（协议切换是定界证据缺口）、`HSXLife.cl_takes_meth_cons`／`head_meth_cons`（SD-II F263：解释响应所用的方法就是该事务请求的方法）。

<!-- entry roadmap-done 2166 -->
- HS621–HS624（HS-VI-A，**待用户验收**）：`HSXViews.after_xf_noconflict`／`after_xf_consistent`（去掉 408 那次读取之后的观察逐条排除六支冲突）、`HSXViews.hq_full`／`after_xf_complete`（记录完整，唯一外部条件是 `HSOne.TargetDet`）、`HSXViews.after_xf_safe`／`after_xf_not_viol`／`after_xf_not_gap`（HCC-X v0.1 下第一条判为 Safe 的真实 HTTP/1.1 执行）、`HSXViews.bnd_srv`（按 SD-II V-C8 改正写方视图的定界取值）、`HSXHead.head_run`（HEAD 待答、连接级 408 的真实执行）、`HSXHead.head_srv_bnd`／`head_cl_bnd`／`head_agree_but_bnd`／`head_not_hok`（两侧只在 `h1bd` 上不一致）、`HSXHead.head_no_res408`／`head_misattr`／`head_conflict`／`head_viol`（冻结版判 Viol，F257 的真实执行见证）。

<!-- entry roadmap-done 2165 -->
- HS616–HS620（HS-VI-A，**待用户验收**）：`HSXViews.hr_not_full`／`hr_unknown`／`v1_views_not_safe`（HCC v1 的响应视图在 HCC-X 下永远判不出 Safe）、`HSXViews.rsp_hv_known_full`／`rsp_hv_conn_full`／`rsp_hv_known_meth`／`rsp_hv_conn_known_ok`（HF 自己的记录给得出候选要的视图）、`HSXViews.xobs_wf_crit`（良构性的一般判据，不读响应方向）、`HSXViews.after_xf_wf`／`after_x1_wf`／`after_x1_not_safe`（第一份真实 HF 执行的 HCC-X 观察）、`HSXViews.after_xf_res408`／`after_xf_misattr`（408 例外在 H1 条款下的十七项条件，以及那次归属确实是候选眼里的误归属）。

<!-- entry roadmap-done 2164 -->
- HS611–HS615（HS-VI-A，**待用户验收**）：`HSXObs.x1_verdicts`／`x1_safe_parts`／`x1_gap_parts`／`x1_partial_not_safe`（固定 HCC-X v0.1 的单跳 H1 接口）、`HSXObs.cl_writes_faithful` 与 `HSXObs.cl_takes_faithful`（客户端自己的记录）、`HSXObs.SrvReadRows` 与 `HSXObs.srv_reads_of_run`（服务器自己的读取记录，不预设两端一致）、`HSXObs.srv_writes_faithful`／`srv_writes_conn_key`／`srv_view_meth`（服务器自己的响应记录）、`HSXObs.src_of_in`／`src_of_none`／`src_of_written`（字节区间作为实例身份的证据）、`HSXObs.hobs_of` 与 `HSXObs.hobs_of_wf`／`hobs_of_keys`（装配、来源登记与良构性）。

<!-- entry roadmap-done 2163 -->
- HS606–HS610（HS-V-C）：`HSConverge.said_close_last`、`HSConverge.said_close_last_run`、`HSConverge.tail_shape_from_close`（目标子域的形状来自 HF 自己的规则）、`HSConverge.converge_witness`（第一问的非空实例）、`HSConverge.after_tail_shape`、`HSConverge.no101_earlier`／`no101_of_close`／`dom_range_noviol_closed`／`after_noviol_closed`（101 条件在目标子域内关闭）、`HSConverge.strun_ext`／`HSConverge.dom_range_noviol_step`／`HSConverge.after_ext`／`HSConverge.after_noviol_step`（F254：两个状态同属一条执行）；并按「服务器写出了什么」登记六个未覆盖的执行类别，非 408 拒绝那一类按 F257 登记为 OPEN 并移交 HS-VI。**HS-V-C 在此冻结**：HCC v1 转为回归基线，下一阶段 HS-VI 迁移至 HCC-X v0.1。

<!-- entry roadmap-done 2162 -->
- HS601–HS605（HS-V-C）：`HSNoViol.finalok_pre_run` 与 `HSNoViol.finalok_pre_range`（`FinalOK` 只问更早状态）、`HSNoViol.dom_range_noviol`（条件性排除 `Viol`，`C` 分五类）、`HSNoViol.after_path_nil` 与 `HSNoViol.after_dom_range_nil`（域成员资格与运行同指一条执行）、`HSNoViol.after_dom_range_noviol`（前提全部兑现的实例）、`HSNoViol.after_noviol`（裁决）。

<!-- entry roadmap-done 2161 -->
- HS596–HS600（HS-V-C）：`HSSides.dom_range_no_safe_faithful`（F247）、`HSSides.ServerLayout` 与 `HSSides.server_statok`／`server_funr`／`table_span_status`（F249）、`HSSides.layout_split` 与 `HSSides.ServerLayoutQ`（F248）、`HSSides.seam_tables`／`recs_grow_at`／`idled_no_inst`／`after_seam_sides`（F250、F242）、`HSSides.after_sources` 与 `HSSides.low42_sources`（投影条件登记）。

<!-- entry roadmap-done 2160 -->
- HS591–HS595（HS-V-C）：`HSPre.told_not_reads` 与 `HSPre.final_close_not_reads`（`reads` 障碍的一般判定）、`HSPre.after_pre_run`（最终归档前的状态及其标签）、`HSPre.after_framings`、`HSPre.after_gtab`（请求 0 的来源表来自运行）、`HSPre.recs_keep_below`、`HSPre.resolves_of_table` 与 `HSPre.resolves_pre_run`（`Resolves0` 在末状态成立，`reads` 只问更早状态）、`HSPre.after_resolves_run` 与 `HSPre.after_cond_run`（具体执行上的实例化）。

<!-- entry roadmap-done 2159 -->
- HS586–HS590（HS-V-C）：`HSCond.layout_funr`、`HSCond.dom_range_tail_iff`（运行级条件安全定理，四项义务在内部消掉）、`HSCond.layout_tail_iff` 与 `HSCond.after_cond`（布局级形式＋具体执行）、`HSCond.answers_for_nil` 与 `HSCond.ok3_framings`；并查明 `reads k` 在目标子域末状态上为假这一障碍。

<!-- entry roadmap-done 2158 -->
- HS581–HS585（HS-V-C）：`HSSeam.split_both_pre`（F241，分解带标签前缀）、`HSSeam.inst_at_same_lt` 与 `HSSeam.inst_at_at_i`、`HSSeam.inst_at_seam`（F242，前提收窄并定量描述末尾序号）、`HSSeam.layout_span_status` 与 `HSSeam.layout_statok`（`StatOK` 在布局上不再需要归属），实例 `HSSeam.after_statok_layout`、`HSSeam.low42_statok`。

<!-- entry roadmap-done 2157 -->
- HS571–HS575（HS-V-C）：定义 `HSLayout.LayoutOk` 与 `HSLayout.layout_sound`，把区间布局从「按两侧状态写出来」变成「从两侧字节流里切出来」；`HSLayout.after_layout`、`HSLayout.low_layout`、`HSLayout.low42_layout` 把同一套构造用在正反两个见证上，`HSLayout.safe_witness_layout` 与 `HSLayout.viol_witness_layout` 是打包结论。

<!-- entry roadmap-done 2156 -->
- HS566–HS570（HS-V-C）：把 `HSDomRun.after_path` 的第一条响应参数化（`HSLow.low_path_m`、`HSLow.low_dom_both_m`、`HSLow.low_run_m`）、把域成员资格与运行标签绑在同一条运行上（`HSLow.low_dom_run`）、补齐四条忠实性（`HSLow.low_ig_tags`、`HSLow.low_responses_from_sides`、`HSLow.low_methods_from_client`、`HSLow.low_ic`）、用 042 响应实例化并判出 `Viol`（`HSLow.low42_dom_run`、`HSLow.dom_both_viol`），`∀e∈DomBoth, ¬Viol(π(e))` 在当前见证构造下改判为 NO。按评审整改 HS-F243（042 的 RFC 定性）、HS-F244（判定分两层，补 `HSLow.low_views_from_sides`）、HS-F245（恢复 `DomBoth` 上存在 `Gap` 为 YES），并新增 `theories/HSRegress.v` 做新执行域的回归（`after_dom_range`、`dom_range_safe`、`opts_dom_range`、`dom_range_safe_no`、`low42_not_range`、`dom_range_proper`）。

<!-- entry roadmap-done 2155 -->
- HS561–HS565 后半（HS-V-C）：前缀的 `HFMulti.NoIdled` 自动满足（`HSOnce.noidled_before_idle`、`HSOnce.jrun_srun`）、第二条路线去掉该前提（`HSOnce.idle_prefix_invs_auto`、`HSOnce.idle_prefix_recs_auto`）、没有拒绝的运行上连 `plainly` 也不要（`HSOnce.idle_prefix_invs_norefusal`、`HSOnce.idle_prefix_recs_norefusal`）。

<!-- entry roadmap-done 2154 -->
- HS561–HS565 前半（HS-V-C，附加条件的来源）：收下 HF 对 HS-F235 的答复与证明（`theories/HSRange.v`、`theories/HSStatus.v`）、把范围前提收窄到 `j < i`（`HSFinal.finalok_of_run_lt`）、消解一部分 101 条件（`HSFinal.no101_group`）、判定范围条件为域给不出（`HSFinal.dom_both_no_range`）、另立 `HSFinal.DomRange` 并在其上得到 `RResolve.FinalOK`（`HSFinal.dom_range_status`、`HSFinal.finalok_of_run_range`）。

<!-- entry roadmap-done 2153 -->
- HS556–HS560（HS-V-C，接通两次分解）：两个分解点落到同一条运行上并定出先后（`HSPair.split_both`、`HSPair.split_both_order`）、较早状态上的不变量不要 `Framings`（`HSPair.split_both_invs`）、`HSSplit.strip_hcci` 要的服务器表逐序号相等归约成客户端归档的一件事并证完组合部分（`HSPair.recs_at_snoc_other`、`HSPair.inst_at_same`、`HSPair.inst_at_same_below`）。

<!-- entry roadmap-done 2152 -->
- HS551–HS555（HS-V-C，把第二条路线接进去）：按 HS-F238 重做——参数化「可回溯的不变量来源」而不是不变式（`HSPath.recs_p_src`）、两条路线各作为一个实例（`HSPath.framings_src`、`HSPath.brief_src`、`HSPath.noidled_jstep`、`HSPath.brief_jstep`）、同一条归属定理的两个版本（`HSPath.recs_p_framings`、`HSPath.recs_p_brief`）、落到连接级 408 之前的前缀上（`HSPath.idle_prefix_recs`）。

<!-- entry roadmap-done 2151 -->
- HS-V-C 第十六轮（HS546–HS550）：响应级与区间级归属都有了不依赖 `HFMulti.Framings` 的路线（REF-X 的 `RefRefusals.brief_minv`、本轮的 `brief_xinv` 与运行分解），两条路通向同一对不变式 `Attrib`。主命题 `∀e∈DomBoth, ¬HCCv1.Viol(e)` 仍为 OPEN，五项义务在全域上逐项仍为 OPEN（见 `hs-v-c-brief-v1.md` 的判定表）。下一步是把 `HSProjSeq.gs_build`、`HSProjSeq.tables_of_run`、`HSResolve.prefix_tables` 与 `SOResp` 一族按 `Attrib` 改写，第二条路才能插进去。

<!-- entry roadmap-done 2150 -->
- HS-V-C 第十五轮（HS544–HS545）：`RHccI.HCCI qok (strip o c)` 从「整条运行上的未知」收成「较早状态的投影被判 `HCCI`」加两条接缝。下一步是那两条接缝（`HSProjReq.qspan` 对追加字节的稳定性、读方请求表在末尾步骤中不变），以及 `RResp5.Agree` 的运行侧。

<!-- entry roadmap-done 2149 -->
- HS-V-C 第十四轮（HS543）：408 例外的整包条件由「我们这条路线的充分条件」定性为「排除 `HCCv1.Viol` 所必需的条件」；`HFMulti.Framings` 与 `HFMulti.Steady` 是否必需仍为 OPEN。下一步是运行在记下 `Idled` 的那一步处分解，把 `RHccI.HCCI qok (strip o c)` 接到运行上。

<!-- entry roadmap-done 2148 -->
- HS-V-C 第十三轮（HS536–HS542）：五项义务里 `RResolve.Resolves0` 从任意该形状的执行推出，`RResolve.StatOK` 与 `RResolve.FinalOK` 的运行侧也已证；`RHccI.HCCI qok (strip o c)` 与 `RResp5.Agree` 未动。下一步是响应归属——`HSBoth.DomBoth` 推不出 `HFMulti.Framings`，要么补它，要么走不依赖它的路线。

<!-- entry roadmap-done 2147 -->
- HS-V-C 第十二轮（HS531–HS535）：两条连接级 408 的见证进入 `HSBoth.DomBoth`，`HSPrefix.tail_safe` 的五项义务在这两条上全部为 YES，全域版本仍全部 OPEN。下一步按评审第三节第二组，从域的定义逐项推出这五项，顺序上先要 `RResolve.Resolves0`。

<!-- entry roadmap-done 2146 -->
- HS-V-C 第十一轮（HS524–HS530）：任意有限前缀之后的连接级 408 由一条定理覆盖，零长度前缀与单请求前缀成为它的两个实例；`Safe` 与 `~ Viol`、`FinalOK` 与 `FinalKnown` 分开登记。下一步按评审第五节，首要命题是 `HSBoth.DomBoth` 上的「全部非 Viol」。

<!-- entry roadmap-done 2145 -->
- HS-V-C 第十轮（HS521–HS523）：n = 1 的具体见证做完——一次完整交换之后的连接级 408 被判安全，408 例外第一次不是空满足。下一步 HS524–HS530：把它推广到任意有限正常请求前缀，并让零长度前缀（HS478）成为同一条定理的特例。

<!-- entry roadmap-done 2144 -->
- HS-V-C 第九轮（HS516–HS520）：按评审整改 F222–F227，撤回「严格归属转 YES」，证明冻结域推不出 `Framings`，把正常连接的结论改成对每一份忠实投影成立的形式，并单列不含额外策略的双方 SHOULD 域。下一步是 HS521–HS530：任意有限正常请求前缀之后的连接级 408，零长度前缀作为特例。

<!-- entry roadmap-done 2143 -->
- HS-V-C 第八轮（HS511–HS515）：冻结 SHOULD 域上区间一级的归属成立，序号一级沿用 `HSJudge` 的已有条件定理，判定表未变。

<!-- entry roadmap-done 2142 -->
- HS-V-C 第七轮（HS506–HS510）：两条见证的层级归属做完，服务器侧三层的六格与 SHOULD 域的两格一并判定，十二格只剩 `DomShould → forall e, ~ Viol`。HS511–HS520 承接原定的「正常请求前缀之后的连接级 408」。

<!-- entry roadmap-done 2141 -->
- HS-V-C 第六轮（HS-F219）：三条连接级回归的记录区间与两端结束标志改由运行自身给出，F219 关闭；`ExecBase → ~ Viol` 由 OPEN 改判 NO。下一步是 `ExecRfc → ~ Viol`（把 HS274 的运行重建成带 `HFLimits.RefusalStep` 的路径）与 HS506–HS520。

<!-- entry roadmap-done 2140 -->
- HS-V-C 第五轮（HS501–HS505）：执行域关系与成员资格核对完成，三条全称命题判为 NO；`ExecRfc → ~ Viol`、SHOULD 域与策略域仍 OPEN。下一步是 HS506–HS520（正常请求前缀之后的连接级 408）。

<!-- entry roadmap-done 2139 -->
- HS-V-C 第四轮（HS500 的 F218 部分）：HF 可达的 `Gap` 运行见证交付，HS480 关闭。F219（三项特殊回归统一用执行证据）仍欠，与 HS506–HS520 的连接级响应投影是同一件事。

<!-- entry roadmap-done 2138 -->
- HS-V-C 第三轮（HS496–HS499）：F216 的五问逐条作答，F217 归约到 `rsp_sim` 前提。本组还剩 HS500（F218–F219）。

<!-- entry roadmap-done 2137 -->
- HS-V-C 第二轮（HS494–HS495）：F215 整改完成，连接结束标志改由两侧各自的运行数据给出；SD-II 的 `rclose` 冻结解释到位。本组还剩 HS496–HS500。

<!-- entry roadmap-done 2136 -->
- HS-V-C 第一轮（HS491–HS493）：F214 整改完成，请求正文起点改由两侧各自的执行给出并证一致；本组还剩 HS494–HS500（F215–F219）。

<!-- entry roadmap-done 2135 -->
- HS-V-B 集中评审：主定理有条件通过，进入 HS-V-C（HS491–HS520）。整改项 F214（请求正文起点由实际执行得到）、F215（连接结束信息的来源，待 SD-II 对 `rclose` 的冻结解释）、F216（观察完整性与标签来源）、F217（判定 `FullRead` 能否从现有条件推出）、F218–F219（三项特殊回归统一使用执行证据）排在 HS491–HS500；HS501–HS505 用现有成果首次正式判定 `ExecBase`／`ExecRfc`；HS506–HS520 做「正常请求前缀之后出现连接级 408」。

<!-- entry roadmap-done 2134 -->
- HS-V-B 第十五轮（HS478–HS480）：三组回归接到 HF 自己的执行上，HS-V-B 的任务表（HS466–HS490）做完；评审后 HS480 退回 OPEN（欠 HF 可达的 `Gap` 运行见证）。

<!-- entry roadmap-done 2133 -->
- HS-V-B 第十四轮（HS476–HS477）：HS490 的域在两条具体运行上非空，见证按 F211 绑定完整观察；本组还剩 HS478–HS480 三项。

<!-- entry roadmap-done 2132 -->
- HS-V-B 第十三轮（HS490 装配完成）：条件安全定理证完，`∀e∈𝓔_HF, Safe_HCCv1(α(e))` 在 `Normal` 域上从 OPEN 变为 YES；下一步是 HS476–HS480 的见证一组。

<!-- entry roadmap-done 2131 -->
- HS-V-B 第十二轮（HS490 装配第三部分）：表给定时的判定与运行的组数据都证完，只剩把两者接上的簿记。

<!-- entry roadmap-done 2130 -->
- HS-V-B 第十一轮（HS490 装配第二部分）：按组造表的走法写出，HCC v1 对表的各项在装配层证完，只剩沿运行填输入。

<!-- entry roadmap-done 2129 -->
- HS-V-B 第十轮（HS490 装配第一部分）：两侧视图相符的界线划清，响应视图表的形状证完。

<!-- entry roadmap-done 2128 -->
- HS-V-B 第九轮（HS487–HS489）：HCC v1 在正常单连接上的请求一侧全部证完，剩余义务缩到响应视图表的四项。

<!-- entry roadmap-done 2127 -->
- HS-V-B 第八轮（HS483–HS484）：候选的请求一致性义务在受限域上换成 HF 的保证，并把消除该条件所需的核心命题定位清楚（G3 的直接答复）。

<!-- entry roadmap-done 2126 -->
- HS-V-B 第七轮（HS481–HS482）：投影的请求区间落在实际上了线的字节之内，F209 交回的那一项在读方一侧无条件消除、写方一侧在已全部发送的运行上消除。

<!-- entry roadmap-done 2125 -->
- HS-V-B 第六轮（HS485–HS486）：F208 在连接一级闭合——两侧的表各自良构、各自独立产生，相等由定理给出。

<!-- entry roadmap-done 2124 -->
- HS-V-B 第五轮（HS475）：响应侧视图接到冻结的 HCC v1，边界取自 HF 自己的分帧判定，并登记「决定好的响应」与「已写出的那一段」之间的差额。

<!-- entry roadmap-done 2123 -->
- HS-V-B 第四轮（HS473）：定下单连接的 HF 执行怎样进入 `HCCv1.Observation`，并把候选条件等价归约成一张逐项清单。

<!-- entry roadmap-done 2122 -->
- HS-V-B 第三轮（HS471–HS472，并补上 HS474 的文件）：切分唯一，两侧的区间表在每个已完成的组上相等。

<!-- entry roadmap-done 2121 -->
- HS-V-B 第二轮（HS468–HS470）：F208 的主体完成——读取这一侧独立产生，并与写出这一侧在完成的组上重合。

<!-- entry roadmap-done 2120 -->
- HS-V-B（HS474）：请求侧投影接到冻结的 HCC v1，固定请求视图并证明其忠实、一致与完整所需的分量，登记 `req_sim` 与 `qok` 之间的差额。

<!-- entry limitations-scope 3430 -->
- **HTTP 标准安全性（HS-I 到 HS-IV-C1）**：NO 在 H1-v2、H1-v3、H1-v4 这三个报文流域与 H1-v5、H1-v6、H1-v7、H1-v8 这四个动态执行域上成立，并且在**不含任何安全条件**的冻结协议执行域 `HSProto.ProtoExec`（发送方规范、接收方属于形式化 RFC 接收方族、H1-v8 执行语义）上也成立（`HSProto.hs_proto_no`）。发送方是字节层的规范发送方 `HSSpec.SpecSends`（它被 `RfcSends` 覆盖已证明），H1-v4 只要求其中与分帧有关的三条（`HSRecv.SpecFrames`）。报文流域的接收方是在合规报文流上满足 RFC 9112 §2.1、§2.2、§5.1、§6.3 分帧义务（`HSSpec.RfcFramesOn`）的任意函数，在合规域上这条义务等价于「每次接受都停在报文末尾」（`HSRecv.frames_on_iff`，链级安全性由它充分地推出），`Spec.Profile` 描述的接收方族里每个成员都满足它（`HSRecv.be_spec_frames`，`ws_colon` 为假）。执行域把写入切碎、读写交错、增量处理、交付延迟、中止与连接关闭纳入模型：H1-v5 用的是分帧义务加 `HSExec.PrefixStable`（后者不是前者的推论，`HSExec.xreader_needs_prefix_stable`，必要性未证）；H1-v6 把它换成以完整报文消费为内容的一条义务——在一条由完整请求组成的流的任何已到达前缀上，每次提交所消费的字节恰好构成一条完整规范请求并保留其后的剩余字节（`HSLife.CommitsComplete`）——接收方可以带任意内部状态、可以非确定，H1-v5 连同观察嵌入其中（`HSLife.x_in_h1v6`）；H1-v7 再把这条义务拆成归属义务 (A)（`HSConn.ClaimsComplete`）与消费义务 (B)（`HSConn.ConsumesClaimOn`，全局形式 `HSConn.ConsumesClaim` 是其特例），两条合起来推出 H1-v6 的义务（`HSConn.claims_commits_complete_on`），(A) 单独不足以建立安全性（`HSConn.claim_without_consume_violates`），并且把发送与交付区分开（结论不依赖交付时机，限可靠、有序、前缀交付模型）；H1-v8 再把物理读取与逻辑消费分开，接收方可以任意预读并缓存多条请求（`HSCons.c_ord`、`HSCons.c_ahead_safe`），而且 (A) 与 (B) 在这里是定理而不是假设——接收方一侧的条件只剩 HS-II 的分帧义务 `BoundaryOn` 与 HS-III-A 的 `RestStable`（H1-v8 的接收方是函数式分帧器，因此并不包含 H1-v6、H1-v7 的关系型接收方）（`HSCons.framing_gives_obligations`、`HSCons.hs_h1v8_no`），形式化接收方族满足它们（`HSCons.be_spec_h1v8`）。仍然信任的是：`theories/Grammar.v` 的规则就是 RFC 的 ABNF（HS-O6，人工审计）、条款清单没有漏掉与边界有关的 MUST、形式化的接收方族覆盖了 RFC 合规接收方（HS-O9）、归属义务与 RFC 9110 §6.1 的对应（HS-O10a，在 H1-v8 里已归并到分帧义务的条款审计）、消费义务的规范依据（HS-O10b、HS-O10c，在 H1-v8 里不再需要，因为逻辑消费由分帧判定给出）、真实接收方的逻辑消费确实由它自己的分帧判定决定（HS-O15，可在实现侧审计）、模型的逻辑消费位置对应实现的逻辑消费而不是它的读指针（HS-O14，预读无害已证）、容错开关的 RFC 许可（HS-O13，未逐条审计）、模型的提交点对应真实接收方把请求交给应用层的点（HS-O5c 余项）、π 的约定忠实（非平凡性已闭合 HS-O5a，写方观察时机仍开放 HS-O5b，中间状态判定有两侧见证 HS-O5d）。已知比标准窄的地方（人工审计识别出的清单，未证明穷尽）：发送方不含 CONNECT 与 HTTP/1.0、版本固定为 HTTP/1.1、target 判定取 `Spec.strict`；执行模型是一跳一条连接、单发送方、报文序列事先固定，不含响应方向与响应内容、Expect、提前响应、中途停止后复用、协议升级与重开，也不含关闭与写入的竞争（HS-O12 余项）；链上各跳相互独立。π 对完整 HTTP 语义的忠实性开放。HTTP/2、HTTP/3 与跨版本转换没有开始。原始命题（形式化协议允许的**全部**执行都无走私）仍未回答。就冻结域而言所缺的是覆盖义务——接收方族的覆盖性（HS-O9）、解析函数族与规范关系的关系（HS-O16）、分帧驱动消费语义的覆盖性（HS-O15）、响应方向与生命周期（HS-O3、HS-O12 余项）——而不是安全条件；但把域按这张清单扩大之后是否仍然不需要附加安全条件，本身没有证明（HS-III-A 已经出现过一次「报文流域够用、动态执行域不够用」）。冻结域的定义及其依赖锁在 HS-Proto v1.0 清单里（`scripts/hs-freeze.py --check`）。HS-IV-B 把准入条件从解析函数族换成形式化协议关系本身（`HSRel.ProtoRel`：接收方每次提交都是 `Spec.Req` 允许的一次解析，可以不确定、可以每次换 profile），NO 在这个关系域上同样成立且同样没有附加安全条件（`HSRel.hs_rel_no`）；关系与解析函数在观察读到的数据上逐点等价（`HSRel.rel_of_iff`、`HSRel.rel_rfc_iff`），边界由关系自己定死（`HSRel.rel_rfc_unique`），所以这一步换掉的是「协议定义 vs 解析算法」这条界线（HS-O16 关闭，残余 HS-O16a：字段值 SP 条数与 close 标志），不是域的大小——在分帧维度上关系域与冻结域一样大。HS-IV-C1 再把响应加进执行模型（临时响应、最终响应事件及其顺序约束，接收方准入不变），NO 在这个生命周期域上同样成立且同样没有附加安全条件（`HSResp.hs_resp_no`）；但这些事件不改变请求方向的状态，两个域的观察集合相同（`HSResp.life_rel_same_obs`），所以本轮证明的是响应扩展的保守性：在保持原有请求执行语义的条件下，加入当前定义的响应事件无需额外安全假设。RFC 9112 §9.3 的两支各自可用（`HSResp.l_committed_consumed` 已提交请求的消费完整性，与响应无关；`HSResp.l_close_available` 关闭动作可用），义务本身不是定理（HS-O18）；`HSResp.l_final_before_commit`、`HSResp.l_final_after_read` 说明模型允许最终响应先于提交，但 RFC 9110 §10.1.1 的前置条件（方法、目标与完整头部已收到）无法表述（HS-O17）。HS-IV-C2 再加进抽象头部阶段标记与「答复之后放弃未消费字节」这个动作，**结论在这两个域上不同**：带那条提交侧守卫（放弃过字节之后不得再提交）时 NO 且准入条件与 HS-IV-B 相同（`HSKeep.hs_keep_no`、`HSKeep.hs_keep_nonvacuous`），去掉守卫时 **YES**——存在可达状态，接收方的每次提交都是协议关系允许的解析，但在 H1 观察下读方的一条请求被记成横跨写方两条报文（`HSKeep.hs_keep_yes`、`HSKeep.ks_bad_reach`、`HSKeep.kpi_bad_violates`），而同一状态在守卫之下不可达（`HSKeep.ks_bad_not_strict`、`HSKeep.hs_keep_guard_separation`）。HS-IV-C2-R 对这个否定结果做了独立审计，结论是必须写明的三条限定：(1) 守卫与 RFC 9112 §9.3 的**对应没有建立**——见证放弃的是第一条请求的头部而不是正文（那条请求按 §6.3 第七条内容长度为零，`HSObs.msg_get_content_empty`），HS-O18 重新打开，普遍必要性（任何安全域都满足守卫）未陈述也未证明；(2) SD 1.0 的 H1 实例用「上一条提交的终点」重建读方锚点，这条约定在能放弃字节的域里**不忠实**，忠实的充分条件是每次提交都从上一条终点开始（`HSObs.Contiguous`、`HSObs.opi_kpi_of_contiguous`），严格域满足它（`HSObs.o_contiguous_strict`），放宽域的那个见证不满足，而且在执行自身的足迹下该见证满足 `HopSI` 与 `Exclusive`（`HSObs.keep_yes_observation_artifact`）——因此否定侧登记为 `MODEL_OBSERVATION_VIOLATION`，当前已证明的是模型与观察的对应问题，不是协议层的走私状态，也不足以支持「分帧规则不足以保证无走私」这种说法；(3) 正面结论不受影响，换成忠实观察后重证一遍（`HSObs.opi_boundary_strict`、`HSObs.hs_keep_no_faithful`），HS-I 到 HS-IV-C1 的全部结果都落在「每次提交从上一条终点开始」这个条件之内。头部标记只要求缓冲区里有一个未消费的字节，一个字节就能落下（`HSObs.k_head_one_byte`），所以 HS-O17 拆为 HS-O17a（已证）／HS-O17b（方法与目标已确定，未证）／HS-O17c（完整头部已收到，OPEN）。仍然没有的：响应内容与状态码、由响应内容驱动的请求处理、Expect 与 100-continue 自身的语义（HS-O19，`ExpectWait` 只是等待条件且 `hs_keep_no_expect` 的证明没有用到它）、关闭与写入竞争、CONNECT 与升级（HS-IV-C3）、真实接收方「放弃未消费字节」是否就是 `KS_abandon`（HS-O20），以及放宽域里是否存在在忠实观察下也不安全的执行（HS-O21）；响应方向本身不在 SD 观察里，响应走私需要另外立题。见 [`hs-iv-a-v1.md`](hs-iv-a-v1.md) 第 8、9.1、11、12 节、[`hs-iv-b-v1.md`](hs-iv-b-v1.md) 第 3、8 节、[`hs-iv-c1-v1.md`](hs-iv-c1-v1.md) 第 4、9 节与 [`hs-iv-c2-v1.md`](hs-iv-c2-v1.md) 第 5、9 节。

<!-- entry limitations-scope 3431 -->

- **HTTP 标准安全性 HS-IV-C3-A**：规范生命周期域 `HSHead.NormExec` 上 NO 成立且准入条件与 HS-IV-B 相同（`HSHead.hs_norm_no`）。这一轮把执行域里的请求接到了形式化解析语义上，所以 HS-IV-C2-R 指出的两处薄弱点在本域不再出现：头部事件要求解析器真的读出完整头部（`HSHead.head_end`、`HSHead.head_end_sound`），观察起点由状态记录而连续性是定理（`HSHead.n_contiguous`、`HSHead.npi_faithful`）。仍然窄于标准的地方：响应方向比 HS-IV-C1／C2 更窄——响应只能指向头部已解析的请求（HS-O23，这是建模选择，理由是 `HSHead.req_head` 给出的「响应按它回应的请求标识、请求按头部标识」，不是条文推论；HS-IV-C1／C2 更宽响应域上的 `HSResp.hs_resp_no`、`HSKeep.hs_keep_no` 未被改动，安全覆盖没有丢失）；正常终止只有刻画与可达性、没有义务（`HSHead.NormalEnd`、`HSHead.n_close_terminal`，`NS_close` 无前提是刻意的，否则就等于用预设安全结论定义准入条件）；Expect／100-continue 有事件和两条见证（其中 `msg_exp` 无正文，只是模型内部见证：RFC 9110 §10.1.1 禁止无内容请求携带该期待，而 `SpecSends` 尚未覆盖这条发送方义务；`msg_exp_c` 带内容，符合该义务），但没有活性义务，417 与超时后发送正文未建模（HS-O19）；正常终止的刻画只覆盖已登记的请求（HS-O25）；CONNECT 与协议升级未建模，流水线请求的**内部并行处理**未表示——线上响应顺序按 §9.2／§9.3.2 已约束，乱序响应不是合规行为（HS-O24）；正文方向在执行域里仍然只是「被消费的字节数」，分块扩展与 trailer 的转发语义未进入生命周期。`strict` 守卫与 RFC 9112 §9.3 的对应仍未建立（HS-O18），本轮完全没有引用它。

<!-- entry limitations-scope 3432 -->

- **HTTP 标准安全性 HS-IV-C3-B**：本轮不扩大执行域，而是把域的约束与协议条款对齐。已经分清的四层：(1) 已确定来自协议且安全性确实需要——接收方与发送方的分帧义务；(2) 模型内部的限制，已知可以用更强的状态限制替代以继承安全定理——HS-IV-C2 的提交守卫，无守卫域上「每个状态都没有放弃过字节」足以得到同一结论（`HSObl.hs_obl_no`、`HSObl.keep_noskip_safe`），但这是严格更强的限制（`HSObl.noskip_strictly_stronger`），两域相等、观察集合相同、以及 `k_skip = 0` 对应哪条条文，三者都未证；(3) 连形态都还没有定——RFC 9112 §9.3 **尚未形式化**，`HSObl.NoGapConsume` 只是模型内部的光标性质，`HSObs.Contiguous` 只是观察连续性性质，本轮只证明了前者不蕴涵 H1 观察下的安全（`HSObl.no_gap_not_sufficient_h1`），条款的正式语义由 HF 提供（HS-O18）；(4) 仍是建模选择——响应只能指向头部已解析的请求（HS-O23）、没有内部处理阶段（HS-O24）、`KS_abandon` 的粒度（HS-O20）。另外登记：活性义务（服务器必须回应、417、超时）完全不在模型内，Expect 的发送方义务只覆盖了一部分（列表语义与发送时序未表示，HS-O19）；异常终止时已读未提交的请求不进入任何读方报文，`ChainSmuggling` 看不见「被丢弃」只看得见「被错误归属」（HS-O22 扩大到异常终止，属 `SDGeneric.Complete` 层面，连同起点重建问题移交 SDII）。

<!-- entry limitations-scope 3433 -->

- **HTTP 标准安全性 HS-IV-C3-C**：本轮不扩展执行域，也不为缺失的协议语义另建替代定义，所以**正式 RFC 语义所覆盖的安全证明范围没有增长**。已接入的只有 Expect 的列表读法，而且只在发送方一侧（HS-D1 为部分接入，接收方那一侧（`HSHead.NStep` 的 100-continue 准入前提）仍用整值读法）；仍缺的是 §10.1.1 的发送时序义务与内容存在性对应（HS-D2）、RFC 9112 §9.3 的正式语义（HS-D3，HS-O18）、响应决策语义（HS-D4，HF 已有但在途）、带响应字节的执行语义（HS-D5）、`SpecSends` 与 SD-II 写方类的对应（HS-D6）。另外登记：规范域的观察完全看不见响应方向（`HSBridge.npi_response_blind`），所以 SD-II-D 的 `H1Integrity` 在 HS 现有域上无法求值；`OblExec` 与带守卫域的包含在状态层与执行层都已证明是严格的（`HSObl.noskip_strictly_stronger`、`HSObl.keep_strict_not_obl`），但两域的观察集合是否相同仍未比较。

<!-- entry limitations-scope 3434 -->

- **HTTP 标准安全性 HS-IV-D**：本轮只换了**发送方一侧的刻画方式**，执行模型（`HSMain.gexec`）与接收方条件（`HSDomain.ReaderCompliant`）都没有变，所以这**不是**「协议线的客户端都不会走私」。HS-D6 不整体关闭，拆成四条登记：`HSSend.xw_ok ⇒ OctetSender` 已证（D6a）；`OctetSender` 与 `HSSpec.SpecSends` 部分可判定（D6b，`OctetSender ⊄ SpecSends` 已证，反向 OPEN、需要语法反演，HS-O26）；SD-II 的 `ReqFwdDev.qw_ok_ctl` 与 HF 发送方类 OPEN（D6c，`H1Joint.H1Exec` 要的正是 `qw_ok_ctl`）；HF 实际执行里的客户端写入尚未正式接入（D6d，`HFDuplex.Trip` 的 `t_sent` 已经是 `ReqOctets strict`，可直接提取）。HS-D3 核对后仍登记为不可引用：#649 给的是单次交换的结论，HS 需要的是跨多次交换的义务。HS-D5 改为「单次交换具备、未接入」。HS-O29 已关闭：#649 合入 main 后 `theories/HSOct.v` 直接导入 `HFOctets`，`OctetSender` 用 `ReqOctets` 写成，等价由 `HSOct.sends_octets_req_octets` 给出（本轮新增问题编号为 HS-O26–O29，不重用上一轮的 HS-O23–O25）。SD-II 的 `SIChk.hx_wf`、`SHAuth.h1_live` 与已合入的 `SJJoint.sh1_h1` 都以 `H1Joint.H1Exec` 为前提，HS 没有通向那个执行模型的映射（门槛是 `qw_ok_ctl`，即 HS-D6c），本轮只登记不引用。

<!-- entry limitations-scope 3435 -->

- **HTTP 标准安全性 HS-IV-E**：安全定理的前提里第一次出现协议线自己的执行关系（`HFDuplex.Trip`、`HFServerRead.ServerSays`），但**组合方式仍是 HS 的** `HSMain.gexec`：`Trip` 只管一次交换，写入排成列表、接收方作为函数、观察由 `gobs` 给出这三件事都不是协议线的，所以 `HSTrip.hs_hf_no` 不能读成「形式化 HTTP 的任意执行都没有走私」（HS-O30）。`HSTrip.server_says_allowed` 当时只有一个方向，并推测接收方条件严格更宽——HS-IV-F 证明反方向也成立（`HSTrip.reader_compliant_iff`），该推测撤回，HS-O31 关闭，因而 HS-IV-E 的贡献是定义对应而不是域的扩大。`HSTrip.trip_boundary` 只刻画一次交换的载体，两次交换之间的边界仍未定义（HS-O32）。HS 的观察仍只看请求方向，`Trip` 的下行字节在任何载体里都还没有位置（HS-O33）。

<!-- entry limitations-scope 3436 -->

- **HTTP 标准安全性 HS-IV-F**：`HSJoint.hs_conn_no` 覆盖的是**一条连接的请求方向**。载体里没有响应（`HSBridge.npi_response_blind` 仍然适用，HS-O37）；一个拒绝可能读走若干字节，而 `conn_obs` 既不把它当读方消息也不给它记账（HS-O34）；代理转发时改写报文的语义没有碰，载体只看入口流（HS-O35）；载体是一条连接上的字节偏移，跨连接的关系还没有载体（HS-O36）。HS-O30、HS-O31、HS-O32 本轮关闭（HS-O30 与 HS-O32 的关闭范围只到请求方向）。写方一侧要分清三个位置：`HSJoint.Started`（`K_start` 已把请求放进 `c_sent`）、`HSJoint.Written`（文本已完整写进 `c_out`）、`HSJoint.Taken`（服务端已取走），`HSJoint.conn_read_written` 证明被取走的请求必定已写出，`HSJoint.conn_obs_out` 把写方一侧收紧到已写出的请求并在其上重证同一结论（`HSJoint.hs_conn_out_no`），`HSJoint.conn_started_not_written` 给出三者互不相同的见证。新观察不含响应数据由它自身的定义证明（`HSJoint.conn_obs_response_blind`、`HSJoint.conn_obs_got_blind`），不再借用旧观察上的 `HSBridge.npi_response_blind`。引用 SD-II 的门槛按 HS-F81 拆成四条：`qw_ok_ctl`（HS-D6c）、`rfaithful`（HS-D6e）、`answers_f`（HS-D6f）、HF 执行与 `h1run` 观察的对应（HS-D6g），四条都 OPEN，所以 `SJJoint.sh1_h1` 即使在 HS-D6c 解决后也不能自动套用；下一阶段优先考虑 `SKHist.core_h1` 的 `DCore`。

<!-- entry limitations-scope 3437 -->

- **HTTP 标准安全性 HS-IV-G**：响应归属的结论只覆盖**服务端没有拒绝过任何记录的运行**（`HSAnswer.jrun_attrib`）；含拒绝的运行 OPEN，本轮既没有证成立也没有证不成立。归属是**记录级**的：响应组级的字节区间上游已有条件性语义（`HFMulti.group_interval`），本轮把它接了出来（`HSAnswer.resp_group_span`；HS-F96 后带响应序号与全部对应关系），没有建安全结论，组内单条响应的区间仍然没有（HS-O40）。`HSAnswer.framings_can_fail` 与 `HSAnswer.log_length_unbounded` 是状态级见证，说明约束点在拒绝路径上（当时没有证明有 `JRun` 能到达，登记为 HS-O38、HS-O39a；**此后 `HSIdle.should_head_desync` 给出了一条可达运行，在它上面 `Framings` 失效且归属确实失败**，HS-O38 闭合——不过那条运行用的是 414 拒绝，`framings_can_fail` 那个 400 状态本身仍未证明可达；HS-O39a 与 HS-O39b 在 HS-IV-H 已另行闭合），因此它们不是走私见证；其中日志长度界与 `Steady` 的响应决定数量界是两回事，同一状态仍满足 `Steady`（`HSAnswer.two_ref_meets_steady_bound`，HS-O39b）。`NoRefusal`、`Steady`、`Framings` 的必要性都没有研究，也不能由状态级见证否定（HS-O41）。`RespAttrib` 只给出存在对应，`RespExact` 只覆盖已读到最终响应的请求组；`resp_closed_no_answer` 不排除剩余输出字节（`HSAnswer.resp_closed_may_write`）。SD-II 已推进到 DCore v0.2，后续不再以旧版 `SKHist.core_h1` 为唯一对接目标。与 `SKHist.core_h1` 的 `DCore` 没有建立对应，HS-F81 的四条门槛（HS-D6c、D6e、D6f、D6g）原样保留。

<!-- entry limitations-scope 3438 -->

- **HTTP 标准安全性 HS-IV-H**：`Steady` 不能由 `JRun` 卸掉——`HSRefuse.done_can_pass_sent` 是一条**可达**运行上的见证。但它**不是**走私见证：那条运行里客户端一条请求都没发，所以没有自己的响应被错配，`RespAttrib` 在它上面是空真的（HS-O42）。而且被突破的是**已决定**响应组数：那条状态里 `s_out` 仍为空、字节还在 `s_left`。`HFServerConn.SStep` 的 `W_end` 构造子只要求原先是 `EOpen`，`HFConn` 的服务端一侧又不动 `s_all`，所以模型允许服务端在客户端仍在发送时单方面认定输入已结束——**但本轮不认定缺口就在这里**：RFC 9112 §9.5 允许随时关闭连接，RFC 9293 §3.6.1 的半关闭语义只约束「正常收到对端发送结束」这一种事件，而且 `HFServerRead.NoRequest`（不存在完整请求）本来就不蕴涵「存在一条已开始但未完成的请求」，所以只同步 FIN 与发送状态未必能消除这个反例。三项待审问题交还 HF（HS-O44a–c），HF 不应以恢复 `Steady` 为目标。此外**不要把 `Steady` 的普遍性 NO 读成响应归属的普遍性 NO**：后者仍然 OPEN（HS-O42）。全域逐执行意义下 `Steady` 与 `NoRefusal` 的必要性已被同一条见证否定，但依赖空真的量化范围；有实际读取、有完整交换、以及统一安全条件三种意义下仍 OPEN（HS-O41a–c）。`HeadKnown` 与 `Framings` 在可达运行上等价，所以它是附加条件而非被消掉的前提。`HeadKnown` 失效的那种运行（HEAD 在请求行读出前被拒绝，`HFMultiEx.blind_head` 是其字节形态）当时没有构造（HS-O43）；**此后 `HSIdle.head_desync_run` 在连接层构造了出来，HS-O43 闭合**。`NoRefusal`、`Steady`、`HeadKnown` 的必要性都没有研究（HS-O41）。本轮没有新建执行模型，也没有与 SD-II 的 `DCore`（已到 v0.2）建立对应。

<!-- entry limitations-scope 3439 -->

- **HTTP 标准安全性 HS-IV-I**：字节级的结论只到**响应组**：组内单条响应仍然没有自己的区间（HS-O40）。区间讲的是客户端**已收入的流** `c_all` 与服务端**已写出的流** `s_out` 在同一对偏移上字节相同，**不**表示客户端已把这段解析成响应——解析一侧（`HFAssoc.Answers`）没有接；`HFMulti.Written` 也只是写出进度越过了该组，不是对端已读走。现有 HF 响应定理照原样用都必须带着 `Steady`（它是整条运行的归纳不变量，见报告第 4 节），但**不存在别的证明能去掉它、以及它是否必要，都没有证明**——准确的说法是「目前尚未找到消除 `Steady` 的证明」，HS-O44 的定义修改之后还要重判（HS-O46）。本轮新增的两条充分条件都是**逐状态**条件，而且量化的是所有从初态可达、且还能到达目标状态的中间状态，比「某一条给定路径上的状态」更宽。字节区间上还没有建立任何安全结论，响应方向仍没有 SD 1.0 意义下的载体（HS-O45）。

<!-- entry limitations-scope 3440 -->

- **HTTP 标准安全性 HS-IV-J**：严格归属命题的固定是**定义层面**的——在可达运行上它与 `HSAnswer.RespAttrib` 等价（`HSParse.strict_attrib_iff`），本轮没有证出更强的结论；它在非 `Steady` 的可达运行上是否成立仍是 HS-O42，所以严格一侧只是**条件性**结论。定义里有两处不能多读：`nth_error (c_sent k) i = Some q` 只是该请求已被**登记**，不是字节已发出（`HFClientConn.KStep` 的 `K_start` 与 `K_write` 是独立构造子）；`RespDecided` 与 `SentAs` 只给出同序号记录里的一条**匹配**响应，没有证明那是唯一来源，连接级响应进入后必须另行检查来源。区间与客户端记录的对接经由同一个 `ws`，**不**表示客户端解析了 `[a, b)` 那段字节——三个层次里只证了前两个（字节区间 ⇄ 服务端决定、服务端决定 ⇄ 客户端记录逐条 `SentAs`），第三个即解析一侧（`HFAssoc.Answers`）仍然没有接（HS-O48），而且对接仍需 `Steady`、`HeadKnown`、`reads k` 与「该组已完成」。五个阶段只在已完成的响应组上同时成立，彼此之间没有一般的蕴涵关系。HF 的 HS-O44 定义修改尚未落地，所以连接级响应记录（HS213）、修改后的 `Steady` 与数量界（HS214）、允许连接级例外的归属命题都没有做；本轮对 SD-II 候选性质也没有做任何映射断言（HS-O49）。

<!-- entry limitations-scope 3441 -->

- **HTTP 标准安全性 HS-IV-K**：解析一侧的结论都是**关于那段字节**的，不是关于任意一条运行的记录。`HSRead.span_got_exact` 是**存在性**结论——存在一条后继运行把该组原样记下来，不是说任意运行都这样记；它的前提状态是**站在区间起点**的状态（`c_wait k = [q]`、`c_in k = w ++ z`），而 `HSAnswer.RespSpan` 描述的状态已经读过该组，本轮没有把两者接成一条运行，并且要求该请求名下还没有记录；`c_wait k = [q]` 还限定**只有一个**等待中的请求，所以不覆盖流水线状态，也没有证明每个 `RespSpan` 之前都存在这样的起始状态。消费终点只对 `CNext` 与 `CSwitched` 给得出剩余字节（`CStop` 不携带剩余字节），任意**实际运行**的消费偏移与区间一致仍 OPEN。任意运行上的实际记录与解析结果的关系仍是 **HS-O48b**，分为语义一致（`Forall2 rsp_sim`，**HS-O48b-1**，优先）与字面相等（**HS-O48b-2**，次要）：缺一条「运行 → `Answers`」方向的引理（HS-O50），而 `HSAnswer.RespExact` 只给 `HFDuplex.SentAs`。`HSRead.sent_as_not_eq` 只是关系层面的见证，**没有**在满足本轮前提的可达运行里造出这样一对，所以不能据此认定内容截断是障碍。本轮也没有碰 HF 的 HS-O44 连接级记录。

<!-- entry limitations-scope 3442 -->

- **HTTP 标准安全性 HS-IV-L A 组**：HS-F104 的三条限制里只去掉了一条。仍然要求客户端**站在该组首字节**（`c_in k = w ++ z`）、该请求名下还没有记录，并且**没有**证明每个 `HSAnswer.RespSpan` 之前都存在这样的起始状态。`CClose` 一支说不出剩余字节（`CStop` 不携带）。证明的是**当前队首**那条请求的组（前提 `c_wait k = q :: os`），没有证明从流水线初始状态经过前面所有组之后任意指定序号的组都能正确读取。`HSPipe.group_first` 与 `group_no_skip` 讲的是**组前端**的一步，不是整条运行，适用域是完整响应组已在输入前端的状态，不覆盖只收到部分字节的中间状态（`HFMulti.no_refuse` 有更一般的形式，可直接复用）：HS232（运行 → `Answers`）与 HS-O48b-1 在本轮范围内仍然 OPEN，缺的是「站在剩余后缀上」的运行归纳；排除 `K_extra` 与 `K_start` **不**作为最终定理的外部前提，而要证明不变量在这两步下保持。本轮没有改 `HFMulti` 的不变量，也没有碰 HF 的 HS-O44 分支。

<!-- entry limitations-scope 3443 -->

- **HTTP 标准安全性 HS-IV-L B 组**：HS232 的结论是**单条请求**粒度的。前提里仍要求运行从该组首字节开始（`c_in k = w ++ z`）、该请求名下还没有记录，并且**没有**证明每个 `HSAnswer.RespSpan` 之前都存在这样的起始状态（HS-F104 的这条限制未解除）；组本身要求 `HFDuplex.Wrote` 的 `d = false`，以关闭收尾的组（`W_close` 构造子一支）未处理；结论是 `Forall2 rsp_sim`，字面相等（HS-O48b-2）仍 OPEN。把单条请求的判定沿流水线串成整条运行的结论还缺一条衔接（第 i 条请求的组以第 i-1 条读完的状态为起点），`HSPipe.span_end_cases` 的 `CKeep` 一支是为它准备的，但串接本轮没写。组是作为前提给进来的，把它接到服务器自己的日志上仍是 HS-O48a 的事，本轮没有新增任何「记录的唯一来源」结论，HS-F100 的措辞限制继续有效。HS233–HS240 等 HF #681 完成 HF-F88–F90 并合入；HF #681 里的 `idle_crosses`（尚未进 main）不是 `HSParse.StrictAttrib` 的反例（连接级 408 恰好占住日志位置 0），要成为反例需要 HS237 的 `RequestAttrib` 再加一条「该序号的日志记录是请求级记录」，本轮没有机证。

<!-- entry limitations-scope 3444 -->

- **HTTP 标准安全性 HS-IV-L C 组**：`HSChain.groups_run` 要求**所有**这些组的字节在起始状态就已经在缓冲区里（`c_in k = w ++ z` 的 `w` 是整串组的字节）。读组**期间**新到达的字节是允许的，但「第 j 个组的字节等客户端读到那里才到达」这种情形不在结论内——那需要另外证明「从一个组首响应的真前缀上读不出响应」，本轮没做（材料已备：`HFDuplex.front_read` 的长度关系与 `HFMulti.no_refuse`）。此外要求客户端站在第一个组的首字节、**当前**序号名下还没有记录，每个组都是 `HFDuplex.Wrote` 的 `d = false`（该组不以连接关闭定界；末条响应仍可带 `CClose`）。结论按**已越过的序号**给出（`c_owner k + j < c_owner k'`），**不**包含推进性：没有证明客户端一定能越过每一个请求。结论仍是逐条 `Forall2 rsp_sim`（HS-O48b-1），字面相等（HS-O48b-2）仍 OPEN；组仍是作为前提给进来的，接到服务器日志 `s_said` 上的「加强版 GI」本轮没有做。

<!-- entry limitations-scope 3445 -->

- **HTTP 标准安全性 HS-IV-L（HS-O44 接入）**：三条归属命题的 `SentAs` 都来自冻结命题 `HSParse.StrictAttrib`，而 `HFDuplex.SentAs` 允许正文被截断、也不约束 trailers，所以它**不是** `Response.rsp_sim`；把记录对应接到服务器日志 `s_said` 上并给出 `rsp_sim` 的「加强版 GI」本轮没有做。`ExceptionAttrib` 的例外条款只说「该记录是 `Idled`、是日志最后一条、服务器已停」，**不**包含状态码或规范条件的判断（408 的规范依据属于 HF 的 O44c 裁决）。`RequestAttrib` 的否定是一条**具体见证**上的否定；恢复条件给到了该执行域内的充要形式（`NoIdleRead`）与一个更弱的充分条件（只排除连接级记录），但这些都**不是**协议层面的最小实现约束。三条命题的 YES 判定都只在已证适用域内成立（`Steady ∧ HeadKnown`，或 `JRun ∧ NoRefusal`，或 `JRun ∧ HeadKnown ∧ NoIdled`）；`JRun` **单独**是否推出同序号归属或例外归属仍然 OPEN，`JRun → Steady` 已被否定并不蕴含全域归属命题被否定。另外，按 HF-F95 的正式裁决登记 `JRun` 与协议切换执行域（`GRun`）的交接，三件事：**已在 `JRun` 执行域内证明的安全性质在该执行域内继续有效**；纯 HTTP 的扩展执行——切换缓冲区两侧都空、且客户端一侧没有结束发送（`g_cfin = false`，这个条件必须保留）——**可以**恢复 `JRun`（`grun_jrun`），所以本线的结论在那一类运行上确实适用；而一般的扩展执行恢复不了 `JRun`（`grun_not_jrun`），扩展过去时必须重新检查联合执行前提与安全性质本身，**不能通过单端投影自动继承**。反方向的嵌入（`jrun_grun`）用的是 loose 契约，所以不能无条件推广到任意具体协议契约。`grun_not_jrun` 的反例正是用 `HFMulti.conn_asked` 证的：那条运行上请求级记录的序号超出了客户端的请求范围，所以 `conn_asked` 的结论在协议切换域里不成立，`HSJoint.hs_conn_no` 等以 `JRun` 为前提的结论也就不能自动搬过去。（这三条在 HF 的 PR #686 里，尚未进 main，所以这里只写不带模块前缀的名字。）SD-II 一侧该不该把这条运行判为不安全（HS-O49）仍 OPEN；响应方向本来就不在 SD 1.0 的观察里，所以 `idle_no_smuggling` 说的是「这不是 SD 1.0 请求走私」，不是「这没有风险」。

<!-- entry limitations-scope 3446 -->

- **HTTP 标准安全性 HS-IV-L（记录不变量升级到 `rsp_sim`）**：`reads k` 是用到的前提，但**没有证明它必要**。`HFMulti.final_case` 把末条响应分成两支：**正常定界**那支照样给出 `RspOctets rstrict` 见证，**以连接关闭定界**那支给的是 `ByClose rstrict …`，所以把 `CClose` 与 `CTunnel` 一并排除是**过粗**的，真正要单独研究的只有 `ByClose` 那一支。而在那一支上，与服务器**决定**的响应比正文相等**不成立**：`HFConn.conn_fin` 给出 `c_end k = EFin → c_all k = s_out s`（客户端收到的恰好是**已写出**的字节），但 `WriteEnded` **推不出** `s_left = []`——`HFServerConn` 的 `W_shut` 原样保留 `s_left`，`SInv` 的 `si_said` 对应的是 `s_out ++ s_left` 即决定的**全部**文本，所以服务器可以在「已决定但尚未写出」的正文还留着时关闭，客户端按关闭定界读到的就是截断的正文（HF 线确认这是有意的设计）。`HFMulti.final_interval` 的右支把这件事写了出来：决定的文本在客户端拿到的字节之后还有 `bb`。于是比较对象要分两种情形**分别陈述**：自定界的响应读完时整组已写出（`HFMulti.Written`），与决定的响应比是对的，本轮的结论正是这一情形；以关闭定界的响应应当与**实际写出的字节**比，HF 将在 HF-III-H3 引入这个正式概念，HS 等它而不另造一套。在 HF 答复与用户裁决之前，不把任何一种比较对象写成唯一正确的那一种，也不改动任何冻结定义。HS246、HS247（分段到达的一般不变量）没有做，已获批暂缓：`HSPartial` 只覆盖「首条响应是严格前缀」这一种部分到达，而且两条都只讲**当前队首**那条请求，不是流水线尾部的陈述。

<!-- entry limitations-scope 3447 -->

- **HTTP 标准安全性 HS-IV-M（`Steady` 的实际用途）**：「`HFMulti.client_step` 从不使用这个界」「`HFMulti.server_step` 只在两处用到」是**读 HF 证明脚本**得出的，不是机证的命题——这种话没法写成定理。能机证的是 `HSFree.asked_has_request`、`HSFree.answer_has_request` 与 `HSFree.crossing_index_not_read`。本批**没有**消除任何已有定理的 `Steady` 前提，只证明了要消除它还差什么（HS273）；`HSGot.steady_said_sim` 等结论的适用域一字未改。`HSFree.crossing_index_not_read` 排除的是「服务器回答了连接级记录而客户端尚未在该序号登记请求」这种状态，**不**包括 `HFMultiEx.idle_crosses` 那条交叉（它的 `Idled` 序号 0 落在请求数 1 之下）。

<!-- entry limitations-scope 3448 -->

- **HTTP 标准安全性 HS-IV-M（`live` 取代 `opens` 与 `reads`）**：HS262 只覆盖了一部分。`HSGot.steady_sim_head_unclosed` 覆盖「正常定界、客户端读完就关闭自己这一侧、但**没有**收到结束」的运行；仍未覆盖的是客户端**已经收到结束**（`c_end k = EFin`）又关闭了自己这一侧的那些——那里 `HSGot.live` 的两支都不成立，等 HF 在 #690 补的 `final_written_closed`（前提是该组按自身长度定界，不要求 `ck <> CClose`）。HS267 只完成一半：`reads` 已证不必要（先 `opens` 后 `live`），`live` 本身是否必要没有证明。`ByClose` 一支按用户裁决归 HF-III-H3。

<!-- entry limitations-scope 3450 -->

- **HTTP 标准安全性 HS-IV-M（HS273a）**：两处状态尚未覆盖，都写成了确切命题而不是含糊带过。**其一**，客户端已取走那一组的一部分（`u <> []`）之后又在该序号登记了请求：前方那段成了「头部已被丢掉的一组的真尾巴」，`HSIdle.AheadX` 三支都不覆盖它。走到这个状态只能经由 `K_extra`，而 `HFAssoc.Unowned` 在 `n <> CStop` 时只有两种来路——输入是空白，或客户端不遵守 `Should`（`HFAssoc.unowned_should`），所以反例该往「空白尾巴」与「宽松客户端」去找。要证的东西写成了 `HSIdle.StaleAhead`（这种状态下客户端在 owner 处记不下任何响应），**没有**证它，也**没有**把它当作假设用在任何定理里；预定的工具是 `HSPartial`。**其二**，流水线情形：客户端的 owner 落后而服务器答完所有请求后又答了那条 408，这时 `HFMulti.Ahead` 第二支的 `HFMulti.Later` 要覆盖的最后一个序号没有请求，`L_cons` 覆盖不了，需要一个允许最后一项是连接级记录的 `LaterX` 与对应的 `ahead_snoc`，本轮没有做。所以 HS273b 只覆盖了从 `Crossing`／`Spent` 出发的那一半（会破坏它们的服务器步都要求 `s_write s = WOpen`，与情形中的 `s_write s <> WOpen` 矛盾）。按评审要求，这里**没有**对客户端加任何额外限制：如果最后发现宽松客户端确实使归属命题失效，应当保留该执行并正式判定 NO。

<!-- entry limitations-scope 3451 -->

- **HTTP 标准安全性 HS-IV-M（HS273c 的第一半）**：`HSIdle.client_step_x0` 与 `HSIdle.unowned_blank_nil` 带 `obeys (c_lv c) Should`，这是**这两条新结论自己的适用域**，**没有**加到任何已有定理上。宽松客户端（`U_adrift`）那一半没有判定：那样的客户端可以丢弃任意字节，于是能走进「头部已被丢掉的一组的真尾巴」那种状态。按评审要求，如果它确实使归属命题失效，应当保留该执行并正式判定 NO，而不是给定理加客户端限制。**这两半此后都已判定**：宽松客户端那一半是 NO（`HSIdle.head_known_not_attrib`），遵守 `Should` 那一半是 YES（`HSIdle.strict_attrib_head_should`），见 [`hs-iv-m-lax-v1.md`](hs-iv-m-lax-v1.md) 与 [`hs-iv-m-should-v1.md`](hs-iv-m-should-v1.md)。

<!-- entry limitations-scope 3449 -->

- **HTTP 标准安全性 HS-IV-M（`IdleUnanswered`）**：HS274（`JRun ∧ HeadKnown → StrictAttrib`）仍然**不是**判定，只是把反例必须具备的样子收窄到「必须**回答**连接自己那条记录」。可达见证已经补上（`HSFree.idle_unanswered_run`，`HSRefuse.ref_run` 的第一步，那里 `IdleUnanswered` 与 `Steady` 成立而 `NoIdled` 不成立），所以新条件在可达执行域上确实扩大了覆盖范围；`HSFree.idle_unanswered_weaker` 则只是状态层面的分开。另外 `HSFree.crossing_index_not_read` 是**同一个状态内**的性质：`K_start` 之后 `c_sent` 会变长，同一个序号可能在后继状态进入客户端的检查范围，保持性属于 HS273c（HS-F124）。另外 `NoIdleRead` 不可能从 `JRun` 推出：`HFMulti.conn_log_split` 只给 `length l <= length (c_sent k)`，连接级记录的序号可以落在请求数之下（`HFMultiEx.idle_crosses` 就是这种形状），所以 `RequestAttrib` 与 `StrictAttrib` 在 `JRun` 上不等价这件事没有变。

<!-- entry limitations-scope 3452 -->

- **HTTP 标准安全性 HS-IV-M（HS274 = NO）**：判定结论本身带执行域——`HSIdle.head_known_not_attrib` 里的客户端**不遵守 `Should`**（遵守 `Should` 的那一半已判定为 YES，见 `HSIdle.strict_attrib_head_should`）。它说的是「模型允许」，不是「实现如此」：没有任何证据说真实服务器会把一段完整响应文本放进 408 的正文里，见证只是对「HF 的执行语义允许的服务器」那个全称量词的一次实例化。它也**没有**说这条运行合乎 RFC：只说它落在 HF 的 `c_lv = Must` 执行域里，而那一步用的 `U_adrift` 在 HF 里挂在 `Should` 级上；RFC 9112 §9.2 把「没有待处理请求时收到的数据不得视为有效响应」定为 MUST NOT，HF 的 `Must` 级是否覆盖它由 HF 的规范符合性工作判定（HS-F127）。收紧版 `JRun ∧ HeadKnown ∧ obeys (c_lv c) Should → StrictAttrib` 此后已判定为 **YES**（`HSIdle.strict_attrib_head_should`），响应**语义**一致那一层也跟着判定为 YES（`HSIdle.sim_attrib_head_should`，只多要一个 `HSGot.live`）。`HeadKnown` 的**必要性**（HS276）仍然没有做：本轮只证了它不充分，而「不要 `HeadKnown`、只要遵守 `Should`」（HS-F130）是下一轮的主目标。

<!-- entry limitations-scope 3453 -->

- **HTTP 标准安全性 HS-IV-M（HS273b 的另一半）**：`HSIdle.minv_answer_idle` 把「写方已经结束」写成显式前提，而不是从运行里推出来的。要去掉它需要一条「日志里出现 `Idled` 蕴含 `s_due s = true`」的运行级引理，那又要「`Halted` 之后不会再有 `W_take`」；本轮没有做，**此后由 `HSIdle.srun_idle_due`（经 `HSIdle.reads1_entry`）做掉了**。`HSIdle.laterX_mono` 不允许 `c_sent` 变长，这不是证明技巧：`K_start` 确实会把 `LX_idle` 变成 `LX_cons`（工具是 `HSIdle.idle_group_client`）。**这三件事此后都已做完**：客户端一侧的保持是 `HSIdle.client_step_x1`，「写方已结束」由 `HSIdle.srun_idle_due` 与 `HSIdle.jrun_idle_last` 从运行推出（于是 `HSIdle.server_step_free` 不带任何数量界），HS273d 是 `HSIdle.strict_attrib_should`。

<!-- entry limitations-scope 3454 -->

- **HTTP 标准安全性 HS-IV-M（HS273d 的边界）**：`HSIdle.strict_attrib_should` 的结论是 `HFDuplex.SentAs`，也就是**字节级前段**（`rsp_body r = rsp_body r' ++ b`）。所以它不保证服务端决定的正文被完整传输（第五节的裁决依旧成立），只保证客户端记下的那条是服务器在同一序号决定的那条的前段。响应**语义**一致（`Response.rsp_sim`、`HSGot.SimExact`）在同一轮里也去掉了 `HFMulti.Steady`（`HSIdle.sim_attrib_head_should`），但它要 `HSGot.live`：以连接关闭定界的那一组本来就可能被读短（`HSGot.byclose_read_fin`），这一条不是证明的残留。`HSAttrib.RequestAttrib` 仍然是 NO——它额外要求那个序号上的记录 `asked a = true`，而被读走的那条 408 的 `asked` 是 false（差别精确地定在 `HSAttrib.NoIdleRead` 上）。执行域里的 `obeys (c_lv c) Should` 不能去掉，HS274 的见证就是去掉之后的反例。

  **「SHOULD 是分界线」只能读作两个形式化合规等级之间的分界（HS-F128）**：已证的是 `obeys (c_lv c) Should ∧ JRun ∧ HeadKnown → StrictAttrib`，以及去掉那条前提后全称命题有反例（HS274 = NO）；**没有**证明 `StrictAttrib → obeys (c_lv c) Should`，也**没有**证明不存在比整个 `Should` 配置更弱的充分条件（更局部的充分条件登记为 HS292）。`HeadKnown` 的必要性是下一轮的主目标（HS276，HS-F130）：`HSIdle.strict_attrib_should` 本身不要 `HeadKnown`，但它要 `HFMulti.Framings`，而 `Framings` 目前只有从 `HeadKnown` 来的那一条路（`HSRefuse.conn_framings`）；要么在 `Should` 域里直接证出 `Framings`，要么给出一条遵守 `Should`、不满足 `HeadKnown` 而归属失败的可达运行。HS277 已经是 NO，不再重复判定。

<!-- entry limitations-scope 3455 -->

- **HTTP 标准安全性 HS-O51（登记的新义务）：响应来源的四类区分。** 归属命题一直以**序号**为来源依据，它要求服务器决定的每一组都能回到 `s_log` 的同一个序号上。HF-R4 之后这一条不再普遍成立：提前响应（已开始处理、但尚未完整登记的请求）进入 `vgroups` 而 `s_log` 里没有条目，已决定的组数也可能超过日志长度（见证 `HFExpectConnEx.early_close`）。于是来源要分成四类——`Took`（已完整消费）、`Refused`（请求级拒绝）、`Idled`（连接级超时的那条 408）、**提前响应**——而且**第四类必须有独立身份**：即使那个请求最后被放弃、永远不会生成 `Took`，也要能追溯它的提前响应属于哪个请求实例。本轮按评审裁决把 HF 的 `NoPre`（`s_pre s = []`，#690 里新加的）作为前提接受，不在本轮消除；代价是**记录级的命题在有提前响应的运行上不能当安全结论来读**（`HSAttrib.RequestAttrib`、`HSAttrib.ExceptionAttrib` 这类「序号 `i` 上有一条 `asked` 记录」的结论只在 `NoPre` 下成立）。接下来的三步写在 [`hs-iv-m-src-v1.md`](hs-iv-m-src-v1.md) 第 3 节：把 `HSIdle` 的来源依据按 `vgroups` 重写、给第四类来源一个与 `s_log` 序号并列的标识、接上 `HFLife.final_written_closed` 与 `final_kept` 收尾 HS262。

<!-- entry limitations-scope 3456 -->

- **HTTP 标准安全性 HS-IV-N（HS291 = NO）**：判定说的是「**模型允许**」，不是「实现如此」——没有任何证据说真实服务器会把一段完整响应文本放进 414 的正文里，见证只是对「HF 的执行语义允许的服务器」那个全称量词的一次实例化。它也没有说这条运行里谁违反了 RFC，更没有说 HTTP 标准本身允许这种行为：两侧在模型里都是 `Should` 级，这两个等级与 RFC 全部允许行为的对应程度由 HF 的规范符合性工作负责（HS-F127）。必须区分两个命题——`∃ e ∈ HF. ¬StrictAttrib(e)` **已证**，`∃ e ∈ RFCConformingHTTP. ¬StrictAttrib(e)` **尚未证明**。见证使用的限制是 `lim_pre2 = fun st u => st = 414 /\ u = pre2`，而 HF 把限制抽象成任意谓词 `limits := nat -> bytes -> Prop`，于是模型允许服务器在**尚未收到请求目标**时宣告它超长；RFC 9112 §3 与 RFC 9110 §15.5.15 把 414 与**已经收到**的超长 request-target 联系起来，RFC 9110 §9.3.2 又禁止在 HEAD 响应中发送内容，而方法未识别时提前拒绝的正文与定界义务规范没有现成答案。这项规范充分性审查作为 **HS-O51**（O51a–g）交还 HF 独立裁决，本 PR 的证明作为旧模型上的回归材料保留。它**没有**判定 `HeadKnown` 是不是最弱的那个充分条件，只证了去掉它不行；更局部的充分条件是 HS292 与 HS303–HS310：两条见证说明了两类失效来源（HS274 是客户端丢弃行为，HS291 是服务器分帧依据），**是否存在一条统一的不变量能同时排除它们尚未判定**，「至少必须有两个独立条件」不是已证结论。

<!-- entry limitations-scope 3457 -->

- **HTTP 标准安全性 HS-IV-N（HS292 的边界）**：`HSIdle.strict_attrib_nodrift` 把客户端侧的条件换成了一步的禁令（`~ Drifts`），但**没有**证明它是最弱的那一条——只证了它比整个 `Should` 配置弱、并且足够。`JRunD` 是**起止状态之间的归纳关系**，只能说某个终态可由无漂移的运行到达，不能断言到达它的所有历史都无漂移（HS-F136）；本轮结论都是终态性质，所以不受影响，但与 SD-II 带标签执行对接时要保留实际历史。反方向 `StrictAttrib ⟹ NoDrift` 没有证明，所以 `~ Drifts` 只能称作**目前已证的、更局部的客户端侧充分条件**，不是分界线（HS-F137）。`HSIdle.Drifts` 是按**足迹**刻画那一步的（等待队列为空、输入不是空白、下一状态把输入丢掉），`HSIdle.should_no_drift` 逐支检查十个构造子说明别的步骤没有这个足迹；这是对 `HFClientConn.KStep` 当前十个构造子的检查，HF 若新增构造子需要重查。现有表述里服务器一侧仍然要 `HFMulti.Framings`，而 HS291 证明整个 `Should` 配置也推不出它，所以客户端侧的局部化**不能**单独撑起归属；但**是否存在一条统一的不变量同时排除两类失效来源，本轮不作判定**，「至少必须有两个独立条件」不是已证结论（HS303–HS310）。

<!-- entry limitations-scope 3458 -->

- **HTTP 标准安全性 HS-IV-N（HS303–HS308 的边界）**：`HSIdle.Keeps` 与 `HSIdle.BodyAgrees` 是**可独立审查**的写法，不是**最弱**的条件——本轮没有研究各自一侧能不能再弱。两条「单独不够」的判定说明两项义务**互不蕴涵**（`HSIdle.keeps_not_enough`、`HSIdle.body_rule_not_enough`），但这**不等于**「至少必须有两个独立条件」：是否存在第三条、同时蕴涵两者的统一不变量仍未判定。`BodyAgrees` 是**跨端**条件（同时读 `s_log` 与 `c_sent`），服务器单凭自身状态验证不了，而且只约束拒绝与空闲响应（`framed` 对 `Took` 返回 `None`），HS-F138 要求照此称呼它。`BodyAgrees` 的陈述不预设 HS-O51 的裁决——无论 HF 怎样限制 `limits`，这条义务的写法都不变，变的是哪些执行满足它；#709 合入后，三条 NO（`Keeps` 单独充分、`BodyAgrees` 单独充分、互不蕴涵）只对原始 `JRun` 域成立，新执行域上待重判（HS310a、HS310b，HS-F141）。`Keeps` 是对两个连续状态的条件，`HSIdle.JRunK` 要求它逐步成立；它不排除客户端在**别的**意义上失去字节（例如连接被关闭后剩余输出未读，见 `HSAnswer.resp_closed_may_write`）。

<!-- entry limitations-scope 3459 -->

- **HTTP 标准安全性 HS-IV-N（HS309–HS310 的边界）**：重判结论说的仍然是「**模型允许**」，不是「实现如此」——没有任何证据说真实服务器会把一段完整响应文本放进 408 的正文里。必须区分两个命题：`∃ e ∈ HF ∧ RfcRefusalPath ∧ NoDrift. ¬StrictAttrib(e)` **已证**（`HSLimit.rfc_head_desync`），`∃ e ∈ RFCConformingHTTP. ¬StrictAttrib(e)` **尚未证明**，两者不可合并；见证里 408 这条拒绝本身有规范依据，按 GET 分帧之所以在模型里通过，是因为此刻没有方法被定下、`HFLimits.RefusalEntry` 对它没有约束（HF-O51d）。`HSLimit.path_strict_limits` 的代价写在前提里：日志里的拒绝**都必须是限额拒绝**，连接自身的 `Idled` 记录必须不落在 `HEAD` 上——两项的必要性判定**不同**（HS-F145）：第一项有反例所以去不掉（`HSLimit.rfc_head_desync`），第二项仍是 **OPEN**，因为带 `Idled` 记录的那条见证同时违反客户端的无漂移条件，不能说明在其余前提不变时这一项去不掉。408 随附的关闭是一条**独立策略，不是现行标准的 SHOULD**（HS-F143：RFC 7231 §6.5.7 曾建议，取代它的 RFC 9110 §15.5.9 已删去，RFC 9112 §9.6 只对「打算关闭连接的发送方」提出该建议），HF 把它单列为 `HFLimits.CloseOn408` 而不在 `RfcRefusalPath` 里；本轮机证的只有「**现有见证**不满足它」（HS-F144），从 `s_due = true` 到客户端进入 `MClosed` 还要经过 `W_answer`、`Told`、响应解析与 `K_final` 几道环节，本轮没有机证这条链，所以**不能**说同类运行全部被排除，更不能说**「`LimitsOk ∧ RefusalStep ∧ CloseOn408` 足够」**——既没有证明也没有反例。此外，「`CloseOn408` 算不算现行 HTTP 标准自身的义务」是规范解释问题，登记等 HF 裁决（HS323）。HS291 的原判定（NO）原样保留，没有因为原见证被新域排除而改判。仍然没有证明 `~ Drifts`、`Keeps`、`BodyAgrees`、`HeadKnown` 中任何一条是**最弱**的条件，也没有判定是否存在统一的不变量或独立条件的最少数量（评审要求暂不研究）。

<!-- entry limitations-scope 3460 -->

- **HTTP 标准安全性 HS-IV-O（HS311–HS325 的边界）**：「修正域 ＋ `HFLimits.CloseOn408` ⟹ 严格响应归属」按客户端一侧的条件分三档，**只有第一档有判定**：对客户端不作任何要求时为 **NO**（`HSClose.close_policy_free_client`、`close_policy_not_strict`，用的是上一轮 `HSLimit.head_known_rfc` 的见证，它的日志里根本没有 `Refused` 记录，所以自动满足该策略）；加上「客户端不漂移」的两档（服务器等级任意／`Should`）仍为 **OPEN**，那条见证答不了，因为它的客户端恰好漂移。408 那条路线上必须分开说四件事（HS-F147）：(1) HS310a 的**具体见证**已被排除（它把 408 留着不关，`HSLimit.rfc_gaps`）；(2) 服务器侧（HS314、HS315）与客户端侧（HS316）的关闭性质各自成立；(3) **跨端的关闭声明保持尚未证明**——服务器声明 close 的那条响应与客户端在同一序号上归档的那条之间，close 字段是否保持，本轮只命名为 `HSClose.CloseKept` 并证明它正好补上 HS315 到 HS316 之间的那一步（`close_kept_stops`），**没有证明也没有假设**；它不能从现有归属定理借，那些都以 `HFMulti.Framings` 为前提，而这正是争议运行上失败的条件，借过来就是循环；(4) 「满足 `CloseOn408` 的运行里不存在同形见证」仍未机证（HS-F144 的要求仍然适用），要在这种运行上直接判定还需要一条不以 `Framings` 为前提的归属归纳（重做 `HSIdle.MInvC` 那条归纳）。`HSClose.idle_answer_closes` 不需要 `CloseOn408` 这条额外策略，但服务器 `Should` 等级仍是它的前提，不是「不需要任何条件」。HS319 关闭了 HS-F145 的 OPEN，范围是「`Idled` 不落在 HEAD 序号上」对 `HSRefuse.HeadKnown`、`HFMulti.Framings`、`HSIdle.BodyAgrees` 必要（HS-F148）；对 `HSParse.StrictAttrib` **尚未判定**，因为见证上客户端还没归档任何响应，`StrictAttrib` 在它上面是空成立的。前提的性质按三层分（HS-F149）：`LimitsOk`、`RefusalStep` 是有规范依据的 HF 形式化限制，`HFDuplex.Told` 是 SHOULD 的形式化表达，`HSIdle.Keeps`／`NoDrift` 是**已证可由当前 HF `Should` 客户端推出的局部充分条件**而不是规范原文（RFC 9112 §9.2 说没有未决请求时收到的数据不得当作有效响应并建议关闭、纯 CRLF 例外，与状态转换式的 `Keeps` 之间仍有形式化解释的距离），`CloseOn408` 是**额外安全策略**不是现行标准的 SHOULD（HS-F143），`BodyAgrees` 是当前模型无法普遍推出的跨端语义条件——把安全性质写进执行域不算证明，所以凡用到这些前提的结论都写明了前提。HS323 是两个问题（HS-F150）：当前 `HFServerRead.Refusal` 允不允许非限额非 408 的拒绝在方法未定时做出，属 HS 的证明工作，本轮排除了「再来什么也成不了请求」的两支（`HSClose.prefix_not_hopeless`、`prefix_not_bad_line`），并证明 501 与 417 自带已读出的请求行因而方法已定（`unimplemented_fixed`、`expect_other_fixed`），**还开着的只有 411 与空 Host 的 400**（`refusal_open_cases`）；规范应不应该允许这种情形才是交 HF 的那一半，HF 线暂停故只登记。`HSClose.halted_step` 是对 `HFSeq.Reads1` 当前构造子的逐支检查，HF 若新增构造子需要重查。

<!-- entry limitations-scope 3461 -->

- **HTTP 标准安全性 HS-IV-P（HS326–HS345 的边界）**：`HSFixed.DomKeep` 与 `DomShould` 上的严格归属**仍未判定**。已证的 YES 是在更窄的 `HSFixed.DomKeepSeen` 上（`dom_keep_seen_strict`：加上两个守卫、没有 408 拒绝、`Idled` 不落在 HEAD 序号上），而 `dom_keep_seen_keep` 只给出 `DomKeepSeen ⟹ DomKeep` 一个方向，所以两个域的剩余义务要分开记：`DomKeepSeen` 剩 408 拒绝与 HEAD 序号上的连接自身记录两类，`DomKeep` 还多一类——**不满足 `SeenRefusalStep` 的拒绝**（读侧已不开，或输入空白），两个守卫能否由原始执行域推出未判定（HS-F151，HS359–HS360）。这两个守卫不是定理：§8 允许服务器在连接收尾时对已开始但不完整的请求回 400，而没有说该响应按哪个方法分帧（`HSFixed.refusal_or_closing` 的第二支），**规范是否应当允许这样分帧属于 HF 的裁决**（HS323 的后一半）；限额状态不需要这两个守卫（`HFLimits.basis_fixed` 已给出）。跨端的关闭保持（`HSClose.CloseKept`）在 `DomFree` 上、包括 `Should` 级服务器上，**是假的**（`HSFixed.close_not_kept`、`dom_free_should_not_strict`），但那条见证的客户端漂移，所以 `DomKeep`／`DomShould` 上它是 **OPEN**（HS-F152）；精确形式的归属反过来蕴涵它（`got_decided_close_kept`），所以它不能作为证明归属的杠杆。非循环的路线是响应层的头部一致引理，而这是 HS 自己的证明工作，不等 HF（HS-F154）：`Response.RHead` 不提请求方法，`Response.RHead_mono`、`Response.rhead_exec_complete`、`SpRun.field_values_sim` 已构成套路；`Response.resp_unique` 只对同一方法成立是因为它管整条响应含正文。`CloseKept` 当前写法也强于所需（把一组最后一条响应的声明要求传到该序号下每一条记录，含中间响应），应改成只针对最终响应（HS350–HS352）。`HSFixed.close408_stops_filing` 是唯一用到它的陈述，它以此为前提。「允许末尾记录有分帧差异」这条放宽在当前定义下等价于原条件，除非豁免的序号上正好压着一条 HEAD（`head_known_but_equiv`），而 `but_not_enough` 说明放宽确有实质内容；本轮**没有证伪**「豁免一个序号 ＋ 别的终止条件 ⟹ 严格归属」，只确定现有归属定理以整体 `Framings` 为前提因而套不上，剩下的是把 `HSIdle.MInvC` 的不变量调整后重做（未做，HS356–HS358）。服务器 `Should` 等级弥补不了一个漂移的客户端（`dom_free_should_not_strict`），但它在客户端不漂移时是否改变判定（`DomKeep` 与 `DomShould` 之间）仍是 OPEN（HS-F153）。与 SD-II 的关系只到共享见证为止（`sd_rv_same_hole`）：`SOResp.inst_attrib_rv` 的前提还包括带标签运行与 `HFClientConn.reads`，所以「HS 建立不起 `Framings` 时 `SOResp.InstAttribRV` 必然失败」与「HS 放宽条件后 SD-II 证明可原样复用」都是待验证事项（HS-F155）。本轮没有研究最弱条件、统一不变量或独立条件的最少数量，也没有为缺失的协议语义另建替代定义。

<!-- entry limitations-scope 3462 -->

- **HTTP 标准安全性 HS-IV-Q 第一批（HS346–HS355 的边界）**：`HSRHead.GotAtGroup` 与 `GotAtPiece` 都只说「存在一段满足两侧解析关系的字节」，**没有**把那段字节与 `s_out`、`c_all` 或客户端真实读点绑在一起（HS-F158）；`GotPlaced` 是把位置写全的版本，同样只证了「在它之下结论成立」，**全局 `GotAtGroup` 不再是下一轮的目标**，下一轮做的是这些位置之间的区间对应。`HSRHead.server_last_head` 分解的是**已决定**的响应文本 `s_out s ++ s_left s`，其中 `s_left s` 尚未送出，写完时才落在 `s_out s` 上（`server_last_head_sent`）。头部唯一性**不覆盖正文**，方法在正文边界上的作用一点没有被削弱，`Response.resp_unique` 仍只对同一方法成立，本轮也没有试图推广它。`HSRHead.GotAtGroup` 是一个**条件，不是定理**：已证的是在它之下关闭保持与头部归属成立，以及服务器那一半无条件成立（`HSRHead.server_last_head`）；客户端那一半——归档时输入的起点正好落在该组最后一条响应的头部——**未证**，它需要客户端已读位置与服务器已写位置之间的对应。本轮把这个缺口从「关于 close」变成「关于偏移量」，没有填上。因此 `HSFixed.close408_stops_filing` 的未证前提仍然未证，`HSFixed.close_not_kept` 的反例也仍然有效：那条运行的客户端漂移，恰恰不满足 `GotAtGroup`，两者不矛盾；`DomKeep`／`DomShould` 上的严格归属仍是 OPEN。`HSRHead.aligned_close_final`（按 `RSer.rser` 写出）与 `got_at_group_kept`（按 `HSRHead.HeadOctets`）是两种强度的条件下的同一结论，后者更弱，因为 `HFOctets.ByClose` 那一支没有 `RSer.rser_ok`；两者是否等价未判定。本轮没有研究最弱条件、统一不变量或独立条件的最少数量，也没有改动 HF 的任何定义。

<!-- entry limitations-scope 3463 -->

- **HTTP 标准安全性 HS-IV-Q 第二批（HS353 客户端一半、HS359–HS360 的边界）**：`HSAlign.client_read_trace` 是关于**状态**的；带标签的 `CTrace` 记下了每段的种类与归档段的序号、记录（HS-F160），但**没有**记下每段占据的字节区间，所以两条切分谈不上已经对上——跳过的响应与丢弃段仍不进 `c_got`。**区间对应仍未证**：客户端第 `i` 条记录所在的段与服务器第 `i` 组最后一条响应的字节是否同一段，正是分帧一致性在做的事，不可能无条件成立，也不应再被当作 `HFMulti.Framings` 的替身写进执行域；本轮只把两边的切分都准备好。非空与非空白不等价（HS-F161）：本轮证的是桥接只用到非空、而非空免费，因此原来那条非空白守卫可以移除，不是「非空白本身被推出」；这一点只对已检查的那一处用法成立（`HSLimit.step_request_exists` 的空输入矛盾）。读侧关闭后的 400 里，普通拒绝与 §8 那一支必须分开（HS-F162，`HSAlign.close_400_cases`），不能都算作 `SS_incomplete`。守卫「读侧仍开」**既没有被证伪也没有被证明**：本轮只证它在 400 以外用不上，读侧关闭后的 400 拒绝在模型里是否可达、规范是否允许，都没有判定（§8 那一支，HS323 交 HF）。`HSAlign.DomKeep400` 上的 YES 与 `HSFixed.dom_keep_seen_strict` 一样仍要「没有 408 拒绝」与「`Idled` 不落在 HEAD 序号上」两条记录条件。

<!-- entry limitations-scope 3464 -->

- **HTTP 标准安全性 HS-IV-Q 第三、四批的边界**：`HSPlace.GotAtOffset` 是**条件，不是定理**——本批证的是「在它之下归属与 close 保持成立」，偏移量相等在 `HFMulti.Ahead` 那一支上成立，在交叉态上不成立，**当前序号上有已发出请求时交叉不成立**（`HSAhead.minvc_aheadc`，由 `HSIdle.crossing_no_read`），于是读点与记录的对应在 `HSIdle.MInvC` 之下无条件成立；但 `MInvC` 自身目前只能由 `jrun_minvc`／`jrund_minvc` 得到，两者都要 `HFMulti.Framings`，所以这不是「归属不需要分帧一致」，而是缺口整体移到了「如何在没有 `Framings` 的情况下建立 `MInvC`」；`HSAhead.read_head_or_crossing` 只管读点上的那一条响应，并要求服务器已决定当前序号那一组，边界上提前决定的响应（`HFMulti.vopen`）那一支没有覆盖。`HSPlace.head_same_start` 只管头部：正文边界仍然看方法，走私仍然可能，它说的是走私不来自头部读错而来自起点选错。`HSMinv.MixRun` **不是新的执行域**，只是把「每一步各自需要多强的前提」写出来的记法，最终判定仍针对冻结的 `HSFixed.DomKeep` 与 `DomShould`，本批没有给执行域添加任何限制。服务器那一步的逐序号化**没有做**（`HFMulti.group_client` 仍取全局条件），所以「豁免一个序号 ＋ 别的终止条件 ⟹ 严格归属」仍未判定，HS337–HS340 的方向仍只是方向。`HSMinv.client_step_idle` 的脚本是 `HSIdle.client_step_x1` 的副本（只改前提与两处用法），为的是不动 HSIdle 已有的陈述，重复是刻意的。

<!-- entry limitations-scope 3466 -->
- **HS-IV-Q 第六批**：`keep400_noidlehead_strict_or_timeout` 与 `keep400_cases` 的非归属分支**不是**「归属失败」，只是未判定，不要读成模型里存在反例。证明的是 `DomKeep400 ∧ NoIdleHead ⟹ (Framings ∧ StrictAttrib) ∨ Terminal408`，**没有**证明 `DomKeep ⟹ StrictAttrib ∨ Terminal408`：请求级 408、`Idled` 与 HEAD 序号重合、读侧结束后的 400 都未覆盖，`HSAlign.Seen400Step` 在 `DomKeep` 上是第四类（HS-F165）。`dom_keep_408_log_closed` 只说不再追加请求日志，`W_answer`、`W_write` 仍允许停下的服务器回答已登记的记录并写出欠下的字节，所以「此后不再产生响应」「不再写出字节」「客户端不再归档」都未证（HS-F166）。分帧条件的局部化只能取答复转换前的序号，且局部化之后仍要求该序号方法一致，因此不闭合目标（HS-F167）。`HSIdle.AheadC` 内部的 `Wrote` 说明不变量自身仍要求方法分帧一致（HS-F168）。`HSMinv.MixRun` 与 `HSTimeout.LocRun` 仍要求客户端 `Should`，而冻结域只要求不漂移；`IdleFramings` 正是 `Idled` 落在 HEAD 序号上时失败的那一条（HS-F169）。剩余工作不是一项义务，不应整体移交 HF。

<!-- entry limitations-scope 3467 -->
- **HS-IV-R 第一批**：`HSNeed.need_not_framings` 是**一个状态**上的分离，不是对整条归纳的判定，不要读成「分帧一致可以去掉」；`HSIdle` 的客户端步骤仍在它读到的每个序号上用到该条件。`MInvC` 其余三项并非无用，而是服务于步骤；要去掉它们须先判定「运行上 `GotInv` 是否蕴涵 `MInvC`」（`GotInvKept` 的前提），本批只在空转-HEAD 状态上验证过，一般情形未判定。HS371 的三条按 `GotInv` 定义读出，不含协议内容。

<!-- entry limitations-scope 3468 -->
- **HS-IV-R 第二批**：按序号的拆分是**重写不是减弱**，没有任何一步因此少要条件；`HSIdle` 的客户端与服务器步骤仍取完整 `HSIdle.MInvC`，把分离带进归纳是 HS375 以后的工作。`gotinv_of_but_quiet` 的两个条件都不能省：客户端一旦走过该序号，`HFMulti.GI` 还要求该组记录数与组长度相等。

<!-- entry limitations-scope 3469 -->
- **HS-IV-R 第三批**：`HSStrong.strict_without_minvc` **不说明那条见证运行是安全的**——再走一步同一个客户端就把被挤占的响应归档，`GotInv` 随即失败（`HSIdle.lax_adrift` 一族）；本批只比较两个谓词在同一状态上的真假。也没有说 `MInvC` 的哪一项该去掉：失败的是第四项，而第四项正是客户端那一步用来定位读点的东西，去掉它要先有替代条款（HS375 以后）。

<!-- entry limitations-scope 3470 -->
- **HS-IV-R 第四批**：服务器那一步**没有**被弱化（`MixRunD` 仍取完整 `HFMulti.Framings`，`LocRunD` 取的是假设 `HSTimeout.ServerStepLocal`，HS-O52 在 HF 那边）；HS-F169 的第二项仍未解决——`HSMinv.IdleFramings` 正是 `Idled` 与 HEAD 相遇时失败的那一条。本批改善的是**前提**而不是**覆盖面**：第三批已判定携带完整 `MInvC` 的归纳不可能判定每一条满足性质的运行。

<!-- entry limitations-scope 3471 -->
- **HS-IV-R 第五批**：结论**依赖**「客户端从那条响应自己的起点开始读」，本批没有提供这一条——它正是 `HSStrong.strict_without_minvc` 那一族再走一步时失败的东西（客户端把 414 的正文当成下一条响应的起点）。对确实带正文的方法，头部一致留下 `HFDuplex.SentAs` 的正文那一半未决（HS380，`sentas_split` 明写了这一半）。`Response.tunnel` 的 101 支与方法无关，所以 HEAD 的推论带着 `rsp_status <> 101` 这一个排除。

<!-- entry limitations-scope 3472 -->
- **HS-IV-R 第六批**：没有证明 `HSFixed.DomKeep` 或 `HSFixed.DomShould` 上严格归属成立。域内**不存在**反例这件事没有被证明——证的只是三条**已知**反例不在域内，而已知反例被排除不能当作安全性证明。HS381 的「配置不合规」部分是既有结果（`HSLimit.head_desync_excluded`）。`HSJudge.keep_client_step` 仍要求 `HSMinv.IdleFramings`，执行域不提供它；服务器等级是否影响判定仍开。`HSJudge.keep400_disagree_408` 不覆盖读侧结束之后的 400，那是 `HSAlign.Seen400Step` 留在外面的一种。HS-O52 的服务器侧接口仍是假设（`HSTimeout.ServerStepLocal`）。

<!-- entry limitations-scope 3473 -->
- **HS-IV-S 第一批**：归档序号上的条款、以及拥有者**离开**的那个序号上的完整条款，在 `theories/HSKeepBut.v` 里都是前提而非结论；本批不说它们从哪里来。`HSHeadTail.gotat_head_index` 是一个来源，但它自己还有三个要由实际运行建立的前提——组内只有一条响应、客户端该序号只有一条记录、两侧解析有共同起点——这是 HS-F177 记下的未完成事项，尚未与实际消费区间绑定。

<!-- entry limitations-scope 3474 -->
- **HS-IV-S 第二批**：`HSStart.read_starts_at_group` 的二选一只闭合了一支。客户端只收到服务器写出的**一部分**时，读点仍是组的起点，但还解析不出完整头部，这一支没有闭合。该序号上**已有记录**的情形不在范围内（HS392 要 `got_of` 为空，那才使未读那段就是整组；更靠后的响应要落在 `HSRHead.GotAtPiece` 那一段上）。多于一条响应的组也不在范围内，`HSRHead.wrote_single_head` 只管一条。

<!-- entry limitations-scope 3475 -->
- **HS-IV-S 第三批**：闭合的只是一个分支。分支之外仍有：多于一条响应的组、该序号上已有记录的情形、客户端只收到服务器写出的一部分（三者来自第二批），以及前缀条款 `HSTail.GotInvBut` 本身——`theories/HSKeepBut.v` 只负责带着它走，不负责造出它。

<!-- entry limitations-scope 3476 -->
- **HS-IV-S 第四批**：没有证明那两类未判定的情形（非 HEAD 方法上的请求级 408、读侧结束后的 400）在 `HSFixed.DomKeep` 内可达且该序号上有归档记录，也没有闭合它们。`theories/HSCases.v` 只说：若它们可达，那里要证的是 `HFDuplex.SentAs` 的**正文那一半**，而纯头部论证够不着它；缺的不是任何与分帧有关的东西。

<!-- entry limitations-scope 3477 -->
- **HS-IV-S 第五批**：没有证明每一条 `HSFixed.DomShould` 或 `HSFixed.DomKeep` 的运行都是某个 `HSInduct.ButRun`——`ButRun` 的步条件是假设，不是从执行域推出来的。也没有闭合「答复带正文方法的拒绝」那一类，`HSInduct.refusal_body_is_the_gap` 只是把它点名。那条义务咬人的状态在两个域里是否可达，同样未判定。

<!-- entry limitations-scope 3478 -->
- **HS-IV-S 第六批**：没有证明任何执行域供给 `HSBody.StartsAt` 的任一半——字节位置 `HSBody.AlignedAt` 与方法相关的写出关系 `HSBody.WroteFor` 都没有。后者是 HS-F168 点过的 `HSIdle.MInvC` 内部可能过强的那一部分，**没有被消掉**。`HSIdle.MInvC` 蕴涵它，反方向没有证，它是否**严格**更弱也没有证——本轮只说明它的陈述里不含 `HSIdle.AheadC` 的链条条件与 `Ch` 参数。也没有排除「这一组随连接结束写出、客户端手里还有越过结束点的字节」这一支，只把它隔离成 `dd = true`。HS402 的第二项义务（域的运行是不是都是 `HSInduct.ButRun`）一点没动。

<!-- entry limitations-scope 3479 -->
- **HS-IV-T 第一批**：只解决了 `HSInduct.ButRun` 六个构造子里的服务器那一个。客户端的三个（`BR_file`、`BR_advance`、`BR_move`）的义务是拥有者序号上的那条条款（HS415–HS417），`HSBody.starts_at_gotat` 只从一条没有任何域供给的前提给出它。拥有者界 `c_owner k <= vdone s` 本身在不带 `HFMulti.MInv` 或 `HSIdle.MInvC` 的运行上仍是前提，而且**已证它不由 `HFConn.JRun` 单独推出**（`HSGroups.owner_bound_not_free`：HEAD 失步运行里 `vdone ds4 = 1 < 2 = c_owner dk6`）；它在冻结域上成不成立仍然开着，因为那条见证的服务器配置落在域外（HS-F172）。所以本批不主张「无附加条件推出」。两个域的判定一点没动。

<!-- entry limitations-scope 3480 -->
- **HS-IV-T 第二批**：`HSInduct.ButRun` 的六个构造子现在都由真实转换给出，但**两项逐步条件一项都没有消除**。拥有者界 `c_owner k <= vdone s` 仍然只来自 `HFMulti.MInv`／`HSIdle.MInvC` 的第三项，且已证不由 `HFConn.JRun` 推出（`HSGroups.owner_bound_not_free`）。拥有者序号处的那条条款，本批只在 `HSBody.StartsAt` 之下给出（`HSClient.starts_at_gotat_advance` 也一样），而 `StartsAt` 的 `WroteFor` 半边是方法相关的合法写出关系，冻结域上是否可得仍然 OPEN（HS-F179、HS-F172）。`HSClient.SameStart` 只证了单向：前缀可比推不出消费起点相同，文本重复时可比的字节可以落在两个偏移上，所以凡要「同一次写出」的结论都不能只拿 `HSBody.AlignedAt`；与 SD-II 做实例来源对应时还需要记录来源那一层，它不是字节命题。`Idled` 与 HEAD 重合分支在运行层仍未判定，`DomKeep`、`DomShould` 的严格归属仍然 OPEN。

<!-- entry limitations-scope 3481 -->
- **HS-IV-T 第三批**：序号界的需求缩小了，但没有消除。仍然未判定的是：是否存在可达的联合状态，带着一个**未完成的提前响应组而客户端已经越过它**（`HSLocal.keep_failure_needs_unfinished_early` 说明只有这种状态才可能破坏 `HSKeepBut.GroupsKeep`）。「`HFConn.JRun` 且这一步是服务器步 ⇒ `GroupsKeep`」本身**既未证也未证伪**：HS413 的反例只证伪了「`JRun` ⇒ 序号界」，在那个状态上归属仍然保持（`HSLocal.owner_bound_failure_is_not_keep_failure`），所以不能拿它说服务器步会破坏归属。客户端步在拥有者序号处的条款不受本批影响，仍只在 `HSBody.StartsAt` 之下给出。

<!-- entry limitations-scope 3482 -->
- **HS-O52 接入之后**：消除的是接口假设，不是证明义务。`HSTimeout.ServerNeedsPre k s s'` 展开就是 `HSMinv.FramingsAt (s_done s) k s'`，仍然是 `HSTimeout.LocRun` 与 `HSDrift.LocRunD` 的服务器转换条件，冻结域上是否可得没有回答；HS-F172 关于 `HSIdle.MInvC` 在 `HSFixed.DomKeep`、`HSFixed.DomShould` 上是否过强的问题原样留着。`HSIdle.server_step_free` 没有改用局部版本：局部证明放在新文件里，`HSIdle` 一字未动，所以库里同时存在全局 `HFMulti.Framings` 版本与答复序号局部版本。

<!-- entry limitations-scope 3483 -->
- **HS418–HS420 之后**：`HSTimeout.IdleHead` 这一类**没有**判定掉。已证的是给定 `HSIdleHead.HeadReadAt` 之后这一支要什么；**它并没有归结为 `HeadGroupSingle` 一条义务**（HS-F195 更正），而且 `HSRHead.HeadOctets` 并不要求响应没有正文（HS-F196 更正）。`HSTimeout.keep400_cases` 另外两类（请求级 408、读侧结束后的 400）一点没动。

<!-- entry limitations-scope 3484 -->
- **HS421–HS430 之后**：`HSTimeout.IdleHead` 这一类仍未整体判定，但缺口比原先小且更明确。服务器那一侧已判（已答复时单条 408、头部字节，`HSIdleAnswer.replied_idle_group`），客户端记录的语义那一侧已判（必是 408、越过时恰好一条），无响应组的序号上在不变量下不可能有归档。**剩下的是**：客户端读取的起点与服务器那一组写出的起点是不是同一处（HS-F186、HS-F191 的第二与第四层，`HSClient.SameStart` 只证了单向，写出事件与读取事件的来源对应没有证），以及这一对应如何沿整条运行保持（HS431–HS433 未做）。`HSFixed.DomShould` 与 `HSFixed.DomKeep` 的 `IdleHead` 分支（HS434–HS435）仍为 OPEN。凡以 `HFMulti.GotInv` 为前提的归属条款都只是条件性分析（HS-F198）：`HSIdle.gotinv_strict` 表明在冻结域上一旦拿到 `GotInv`，整个严格归属目标就已经达成，所以「冻结域上该序号的客户端记录必为 408」本身仍是 OPEN。另外要记住两条更正：`HSRHead.HeadOctets` 不要求响应没有正文（HS-F196），`HeadReadAt` 推出 `HeadGroupSingle` 而非反之（HS-F195）。

<!-- entry limitations-scope 3485 -->
- **HS434 与 HS435 仍为 OPEN**：`HSFixed.DomShould` 与 `HSFixed.DomKeep` 都不要求 `HSMinv.IdleFramings`，所以 HS431–HS432 的冻结对它们不适用，而且 `HSIdleFrozen.idle_head_rules_out_locrund_route` 证明了 `HSDrift.LocRunD` 这条路线**不可能**补上这一分支（该分支的定义状态与这条路线的客户端条件直接相斥）。缺口没有因此收窄（HS-F201）：`HSIdleFrozen.idle_head_gap_is_the_pre_group` 以 `HFMulti.GotInv` 为前提，而 `HSIdle.gotinv_strict` 从该不变量即可推出整个严格归属目标，所以它是条件性的情形二分；它的右支也只说提前响应组存在，没有给出 `pre_final (s_pre s) = false`。两个域真正剩下的是如何在它们上面取得 `GotInv`，或绕开它直接建立 `HSParse.StrictAttrib`。另外按 HS-F200，HS431–HS432 是**路线条件失败**而非归属成立，而且只管该状态之后——客户端此前有没有在那个序号归档过要另行证明，运行前缀仍然适用 `LocRunD`；辅助条件的失败也不构成 SD 1.0 的请求走私反例（`HSClose.idle_head_witness` 那条运行上严格归属照样成立）。

<!-- entry limitations-scope 3486 -->
- **HS438–HS441 之后**：排除提前响应组这一支并没有改变冻结域的判定。`HSIdlePre.idle_record_408_any` 与 `idled_index_said` 仍以 `HFMulti.GotInv` 为前提，而 `HSIdle.gotinv_strict` 从该不变量即可推出整个 `HSParse.StrictAttrib`，所以这一批去掉的是条件性分析里的一个情形，不是条件本身（HS-F201 的裁决不变）。本分支真正剩下的障碍仍是：在 `HSFixed.DomShould`、`HSFixed.DomKeep` 上取得 `GotInv`，或绕开它直接建立 `StrictAttrib`。

<!-- entry limitations-scope 3487 -->
- **HS442–HS450 之后**：`HSKeepStrict.fileok_iff_strict` 是按**配置**量化的，而冻结域限制的是路径，所以它不能用来归结冻结域（HS-F202）；「域强制 `FileOk`」这条更强的命题已判为 **NO**（HS-F203）。`HSFixed.DomShould`、`HSFixed.DomKeep` 上的严格归属仍为 **OPEN**，原样未动。要推进它仍需要归档步上实际读取字节与服务器写出实例的来源对应（HS-F191 第四层）——注意这与 `FileOk` 不是一回事，`FileOk` 只要求同序号存在内容相符（`HFDuplex.SentAs`）的服务器决定，不记录写出事件的身份。另外 `HSTimeout.IdleHead` 对运行前缀不封闭，整配置的归纳等价搬不到这一支上。

<!-- entry limitations-scope 3488 -->
- **HS-V 的两条范围限制**：其一，`HSHccFix.hok`（＝`SpRun.req_sim`）**只批准用于 HS-V 的执行域**，不是通用语义等价关系——`SpRun.sq` 压缩所有连续空格而不保留来源（对照 `SNField.quote_missed`），所以「无 obs-fold 时能否推出字段值完全相等」（G3）在 HS-V 内是 OPEN；它所缺的核心命题后来由 `RSExact.request_exact` 证明（严格 profile 接受的八位组，任何 profile 读出的请求都与它相同；只给出请求对象相等，剩余字节、连接状态与后续执行的相等都不在内），HS-V 的定理尚未改用它。其二，需要 `HSHccFix.ExecPolicy` 这一层（含 `HFLimits.CloseOn408`）的结论属额外部署策略下的保证，不能说成 HTTP 标准自身的保证。

<!-- entry limitations-scope 3489 -->
- **请求侧投影的两项排除**：`HSProjReq.ReqProj` 含 `NoPartial`，所以服务器处在 `Bodying`（读了请求的头部、还没读完内容）时，本项目**没有**给出请求投影，`ip` 该填什么仍是 OPEN（`bodying_not_reqproj` 把这一排除机证了）；`HSProjReq.ir_of_complete` 需要 `NoLateTook`（拒绝或空闲记录之后不再有完整读取），不满足它的执行会漏掉读取事件，完整性仍是 OPEN。两项都写在前提里而不是悄悄按 `None` 处理，因为任一项若被默默丢弃都会让候选更容易成立。

<!-- entry limitations-scope 3490 -->
- **HS458 只处理单个响应组**：`HSProjResp.resp_instance_spans` 以 `HSAnswer.RespSpan` 为前提，因此继承它的条件（`HFMulti.Steady`、`HFMulti.Framings`、`reads`、`i < c_owner k`、`i < s_done s`），并且不对整条连接的 `ig` 作任何断言——跨组拼接、以及**连接级响应**（标 `None`、不属于任何请求）都留给 HS459。客户端侧的响应记录 `ic` 尚未投影（HS460）。

<!-- entry limitations-scope 3491 -->
- **HS459 的 `ig` 不含连接级响应**：`HSProjIg.IgSpec` 的第一个条件要求列表里没有标 `None` 的条目，所以它的结论只覆盖没有连接级响应的情形，而不是把连接级响应当成某个请求的响应混进去；单独处理留给 HS462。未写完的那一组（`s_pre`）也不在 `HFMulti.GTexts` 之内，因此同样不在结论范围里。

<!-- entry limitations-scope 3492 -->
- **HS460 只覆盖两侧都已完成的组**：`HSProjIc.group_records_spans` 要求 `i < c_owner k` 与 `i < s_done s`，所以对正在进行中的那一组没有任何断言；整条连接的 `ic`、连接级记录（客户端把响应记在连接上而非某个请求上）与 `RHccI.LRespI` 本身都还没有做。前提集与 `HSSpan.hs_conn_span` 用的是同一套，但本轮没有给出具体的非空见证，欠在 HS464。

<!-- entry limitations-scope 3493 -->
- **HS461 不构造整份观察**：单组的 `ig` 与 `ic` 会断言「服务器没有回答别的请求、客户端也没有记录别的东西」，这对有多个组的连接是假的，所以本项目没有把这些片段拼成某个执行的一份观察；拼装与连接级响应（标 `None`）留给 HS462 与 HS463。

<!-- entry limitations-scope 3494 -->
- **HS462 的 `¬HCCI` 结论有两处限定**：其一，它是在被固定的那一版候选 `RHccI`（#755）上的判定，而 SD-II 已在 `HCCv1`（#762，尚未合入 main）里修复了 R-III-7，所以候选换过去之后要重新核对（HS465）；其二，前提里的「客户端真的在该序号下归档了一条记录」还没有具体运行见证，HS-IV 已把它登记为 OPEN，现在仍然欠着。

<!-- entry limitations-scope 3495 -->
- **HS463 的正面判定限于一类执行**：条件是每个覆盖到的日志项都是 `Took`（没有 `Idled` 也没有 `Refused`）、`S n = s_done s` 且 `s_pre s = []`、`S n <= c_owner k`、`HSProjReq.NoPartial`，外加完整性前提「客户端没有在覆盖范围外归档记录」（候选的判定不需要它，但缺了它观察会漏掉客户端记录，可能被错判为安全；HF 层依据是 `HFClientConn` 不变式的 `i <= c_owner s`，精确推导待后续）。不满足其中任何一条的执行本项目不作断言，`Refused` 组的投影也尚未单独处理。

<!-- entry limitations-scope 3496 -->
- **HS465 的反例限于旧版候选**：它是在 HS451 固定的 `RHccI`（#755）上的判定。SD-II 已裁决该情形属候选误判（R-III-7），用户已批准冻结 HCC v1 并在其中把空闲 408 判为安全，因此**这个反例不是 HCC v1 的反例**。另按用户裁决，此后不得把观察不足、观察不良构或证明未完成表述为 HTTP Desync（`¬Safe(e) ⇏ Viol(e)`）。

<!-- entry limitations-scope 3497 -->
- HS463 的客户端区间不是独立证据：`HSProjConn.ic_of` 只接受 `ig` 作为输入，`recs_at (ic o) i = inst_at (ig o) i` 由构造保证（F208，最高优先级，整改归 HS468–HS470）。在它做完之前，本线不声称两个组件的观察各自独立。
- 请求读取投影的完整性只在 `NoLateTook` 下成立：`HSProjReq.took_prefix` 在第一条非 `Took` 的记录处停住（`late_took_dropped`），任意 `JRun` 下是否所有完整读取都进入投影是 OPEN（F210）。`NoPartial s` 只说终态不在 `Bodying`，`ip = None` 的实际证据也待补。
- 请求的写出区间可能含尚未实际输出的字节（`qspan_past_out`，F209）。SD-II 答复写方记录允许如此，代价是 `ir` 与 `ip` 的区间必须落在 `c_out` 内这项投影义务；在它做完之前，正面结论限于完整写出（`c_left k = []`）的运行。
- 具体安全见证尚未把 `ig`、`ic`、`ip` 绑到那次执行上（F211，交付放在 HS476–HS480）。

<!-- entry limitations-scope 4110 -->
- **HS673 之后仍缺的几项**：**尚未证明冻结 SD 2.0 的五项核心本身有缺陷**，证到的是「投影不足以看出来源」——存在两条 G10 执行，投影相同、来源不同而提取出的事实相同。要严格证明「当前投影不足以判定这类事务失步」，还需要一个不只依赖投影的独立失步判定，并证它在这两条执行上取不同值；SD 2.0 一侧还没有这样的定义，所以这一步未做，冻结定义按用户裁决保持不变（`TRConn3.Unasked_at` 与五项核心一字未动）。**`HSH3Made.ahead_c` 已被证明不在合规域**（`HSH3Made.ahead_not_in_domain`，F370），所以它是传输层对照见证，不是「流已存在但尚无请求字节到达的提前响应」的合规见证，也不能当合规域的反例——那一格按用户裁决是**有条件允许、具体见证 OPEN**。域上的 Safe、Viol、Gap 三项仍是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 4122 -->
- **`TRConn3.In_turn` 仍是前提**（HS675）。它要的是服务器**读过**这条请求流的一个报文帧（`TRConn3.Asked_by` 只看 `HFXH3Free.heard`，而 `heard` 只由 `XRead` 填充），所以它既不是「请求已到达」也不是「字段已解码交付」——三件事要分开，**没有读取推不出没有到达**，「作答前没读过」也不自动决定这条响应的生成来源。`HSH3Turn.unasked_undelivered` 覆盖的只是：域内一无所读就作答者，此前这条流上也没有过交付（依据 `HSH3Src.delivery_source`）；它没有说请求没到达，也没有说这样的执行是否合规。
- **`HSH3Turn.Settled` 是候选合规条件，不是已证的规范推论**（F372）。前两项对应 RFC 9000 §3.2 的 Data Recvd 与 Data Read，依据较强；第三项 `x_stop = false` 是本线为了接上 `CS_end` 的前提而加的，规范含义未分清：HF 的 `XStop`（`XS_stop` 只要求存活，只置一位）、QUIC 的 STOP_SENDING（RFC 9000 §3.5 说它不保证后续到达的数据被忽略）、应用层放弃读取（HF 没有单独事件）、消息完整交付之后的停止（按 §3.5 不收回已交付的东西），这四件事在模型里还没有分开。`HSH3Turn.stopped_c` 就是第四种情形被当前定义排除掉的样子。
- `Core (Src3 c)` 那一侧仍要等价式，因而仍要 `TRExact3.Done_then`：`HSH3Turn.settled_no_desync` 只消除了无失步判定这一侧的记账前提。

<!-- entry limitations-scope 4134 -->
- **`HFXBudget.H3Budgeted` 不约束读取、字段解码与段确认三者的因果次序**（HS681）。`HSH3Blind.blind_events` 的次序是构造时自己摆对的（确认在解码之后，合 RFC 9204 §4.4.1），不是域内义务保证的；`HSH3Src.delivery_source` 只保证交付之前读到过对应位置的 HEADERS。
- **形式化合规域没有 RFC 9110 的请求处理语义**（HS681）。`HSH3Blind.blind_c` 里服务器一个字节都没读就写出了带两字节正文的 200，域内义务拦不住它；要判它是否满足完整 RFC 合规，得解释服务器如何确定请求方法、目标资源与「成功处理」（RFC 9110 §5.3、§15.3.1）。用户已裁决**暂不接受它作为完整 RFC 合规域的 NO 见证**。
- `HSH3Blind.blind_c` 在 SD 2.1 下的判定**未证明**：2.1 按生成时登记的来源判，同形状的执行在 SD 线已证，本执行的实例化留给 HS679。
- **HF 不分开表达「写方已执行 FIN」与「读方已获知最终流长度」**（HS681）：`x_fin` 是 lane 上的一个位，由写方的 `XFin` 置真，读方获知最终长度没有独立事件，也没有独立字段。
- **200 的生成依据在形式化域里没有义务**（HS681，F377）：作答时请求方法与目标资源都定不下来（字段段未解码），「成功处理」与「表示对应于目标资源」HF 不表达，`HFH3Examples.answer` 也没有 Date（RFC 9110 §6.6.1 对有时钟的源站要求它）。规范解释登记两种：R₀（完整编码字段段到达传输端）与 R₁（HTTP 层已取得完整可解释的请求字段），**完整 RFC 合规域暂以 R₁ 为主要解释，R₀ 为平行候选**。

<!-- entry limitations-scope 4194 -->
- **来源登记的忠实性仍是 OPEN**（HS690）：三个版本的否定结论都在说「线路不够，要端内部的事实」，而端内部的事实在真实程序上目前只能假设——没有任何一条证明说某个真实程序写出的字节确实是为它登记的那条请求产生的。这条假设若被证伪，受影响的不是否定结论（只会更强），而是 `HSDSd21.s21_safe`、`TRMade2.own_fine`、`TRMade3.own_fine` 这三条充分条件在该实现上的可用性。另外，`HFXH2Wire.WRun` 与 `TRMade2.RRun` 只在两端合规的域上双向对应（HS-F387，已由 [FS-II](fs-ii.md) 证明；不合规的执行没有对应，`FSH2Dom.conform_needed`），形式化连接投影与实际网络观测的关系未证（HS-F382）。
- **否定结论的继承方向只有一个**（HS-F388）：视角与待判定性质不变时，`~ HSSeen.Settles` 随执行域**扩大**自动保持（见证仍在域内，`HSVers.not_settles_grows`），随域缩小未必保持；可确定性则相反（`HSSeen.settles_domain`）。投影、判定定义或执行表示一变，两条都不适用，要另行建立对应。
- **不能推广到更严格的操作语义**（HS-F390）：本轮的来源与使用都是自由的事件登记（HTTP/1.1 的见证甚至允许来源指向尚未写出的请求，`HSDSd21.s21_both_off`；`TRMade2.Grounded2`、`HXMade3.Grounded` 也只要求登记前已被听到，不要求因果忠实）。SK-I-A（#1089）在另一套由处理步骤导出来源的操作模型里得到「请求归属固定可确定、处理尝试与原始内容来源仍不可观察」，两套模型之间没有执行对应定理，结论不可互推。

<!-- entry limitations-scope 4182 -->
- **HTTP/2 的见证只在一条连接上**（HS689）：`HSH2Made` 的否定结论用的是 `TRMade2Ex.two_c`（HS642 两流交换的投影）；HTTP/2 没有 `HXMade3Put.grounded_lanes` 那样的一般构造，所以「任意连接上都能造出判定相反的一对」未证。这不影响已登记的 NO，只影响覆盖面。

<!-- entry limitations-scope 4170 -->
- **HTTP/2 层没有生成来源的登记**（HS685）：`HFXH2Wire.wev` 的事件带端、位置、流号与条目，没有 `MMake` 那样的事件，所以 HTTP/3 的「同一投影、两种来源登记」见证在这一层造不出来——这是 `HSH2Src` 的 P3c 自 HS644 起 OPEN 的原因。要的接口有四件（来源登记事件、加登记后的保守性、`HXMade3.Grounded` 的同形条件、客户端使用事实的事件），属 HF 的执行语义。
- **HTTP/2 的线路投影也不是实际网络观测**（HS685）：`HSH2Seen.wire_of` 留下的 `WWrite`、`WArrive` 是模型里的写出与到达。

<!-- entry limitations-scope 4158 -->
- **HTTP/2 上还没有这条界线**（HS684）：`HSH3Seen` 的一般引理与协议无关，但 HTTP/2 的联合层没有生成来源的登记（没有 `HXMade3` 的 `MMake` 那样的事件），所以「同一投影、两种来源登记」这对见证在 HTTP/2 上无法构造，`HSH2Src` 自 HS644 登记的 P3c 仍只是「模型不记这种事实」，不是「记录定不下来」。
- **`HXMade3.Grounded` 自己落在哪一层未知**（HS684）：`HSH3Seen` 证了 `HXMade3.Own_stream` 不被记录与使用事实决定，`Grounded` 还没有——`HSH3Blind.blind_c` 上缺一条明确**不** `Grounded` 的执行，`HSH3Lanes.blind_answer_elsewhere` 只给了「来源不是流 0 自己」。
- **使用事实取的是 `TRMade3.Takes` 的集合**（HS683）：`HSH3Seen.Same_use` 不要求 `WTake` 列表逐项相同（见证执行实际上相同），也没有建立完整客户端使用历史的忠实性定理。
- **「定不下来」只对已给出见证的执行域成立**（HS684，F383）：已证的是当前 `TRMade3.WRun` 模型与 `HXMade3.Grounded` 子域（`HSH3Seen.plus_not_on_use`、`plus_not_on_use_g`）。特定真实实现的执行域是 **OPEN**——那对见证是否在该域内未证；已证明来源不变量的实现域要单独证明。`HSSeen.settles_domain` 只把**肯定**结论搬进子域。
- **形式化连接投影不等于实际网络观测**（HS683，F382）：`TRMade3.conn` 含 `CEnd`、`CDone` 等模型事件，本项目没有证明它们都能从实际抓包恢复。本轮的否定结论对「实际观测是该投影的函数」这一侧有利，反方向（实际观测能定的事投影也能定）没有证。

<!-- entry limitations-scope 4146 -->
- **`HXMade3.Grounded` 不足以确定响应来源**（HS678）：`HSH3Lanes.mix_two_sources` 的两条执行投影相同、都 `Grounded`，来源登记却不同。要得到确定的判定，模型必须额外要求登记满足更强的条件，例如 `HXMade3.Own_stream`。
- **SD 2.1 在 `HSH3Blind.blind_c` 上的判定仍未证明**（HS679）：投影为 `blind_c` 的 SD 2.1 运行本身有（`HSH3Lanes.blank_w`），缺的是**带实际使用事实的执行**——`blank_w` 的运行里 `TRMade3.Takes` 为空，归属检查空真。已证的是「`Grounded` ∧ `Own_stream` 这条路不可用」（`HSH3Lanes.blind_w_no_own`）。`mix_c` 上的判定已经证到执行层（`HSH3Lanes.mix_two_verdicts`）。
- **模型中的来源登记不等于真实的业务因果**（HS678–HS679）：`HSH3Lanes.mix_two_verdicts` 证明的是两种满足 `HXMade3.Grounded` 的登记都可达且判定不同，**没有**证明真实实现能产生这两种因果历史；使用事实那一侧也只追加了一个明确的响应字节，不是完整的客户端使用历史的忠实性定理。
- **核心的否定没有随失步一起迁移**（HS679，F379）：`HSH3Lanes.message_plus` 只给 `TRMade3.Desync_plus`；`Core` 一侧要分别核对 `TRMade3.plus_exact`、`TRMade3.sound_verdict` 的前提（`Full_frames`、`One_way`、`Done_then`），本轮没做。
- **凡以 `TRConn3.In_turn` 或 `TRConn3.Asked_by` 为前提的 HTTP/3 安全命题，在 SD 2.1 下都要重证**（HS679）：它们把归属交给流号与读取次序推断，而 2.1 按生成时的登记判。受影响的裁决逐条列在 [`hs-vi-c-h3lanes-v1.md`](hs-vi-c-h3lanes-v1.md) 第六节——`HSH3Safe.verdict_from_domain`、`HSH3Made.no_desync_from_domain`、`HSH3Turn.settled_no_desync` 三条域内判定，以及 `HSH3Safe.mix_verdict`、`HSH3Blind.blind_verdict` 一类具体执行上的判定。**经归属判定的那些在 SD 2.1 下取决于登记**，而经 `TRDesync.D_message` 判定的不取决于它：`HSH3Early.part_early_verdict` 的失步一侧已由 `HSH3Lanes.part_early_plus` 迁移完毕（F379），HTTP/1.1 与 HTTP/2 的既有裁决按用户的版本管理裁决不自动继承。本轮不改这些命题，也不把 `In_turn` 加回合规义务。

<!-- entry limitations-scope 4098 -->
- **HS672 之后仍缺的几项**：判出的是**这一条**提前声明（`HSH3Safe.part_early`）的失步，一般形式 `HSH3Early.declare_short_desync` 还带着「读方切出的消息短于写方的消息」这一前提，**哪些域内执行一定满足它没有证**，所以「任意域内执行里的任意提前声明都失步」仍未证。这是 **SD 2.0 定义下的失步判定，不是规范违反判定**：没有说提前声明违反了 HTTP/3 的哪条义务，`HFXH3End.CStep` 的 `CS_done` 只要求存活。F363 第二项（`Prompted` 在相应执行条件下能否推出 `Done_then`，线索是 `HFXH3End.end_grounds`、`HFXH3End.drained_step` 与读取单元非空性）未做，所以 `HSH3Safe.verdict_from_domain` 仍要额外给 `Prompted`、`Done_then` 与 `TRConn3.In_turn` 三项。域上的 Safe、Viol、Gap 三项仍是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 4086 -->
- **HS671 之后仍缺的几项**：**生成来源无法表达**——HF-X 的 HTTP/3 直连路径（`HFXH3Free.XRun`、`HFXH3End.CRun`、`HFXBackH3.h3_back`）不记录响应由什么制成，所以「响应是否确实为该请求生成」在现有模型里既不能证也不能否，已登记为 HF 的表达能力缺口并交由 HF 补充接口（`theories/HXMade3.v`，待评审与合入），HS **不**用流号与时序两问去关闭它，也不预设正确归属。归属的时序条件是弱的：`TRConn3.Asked_by` 只要一个 HEADERS 或 DATA 单元，不要求请求收全、解码或读完。**冻结提取分不开三种来源情形**：`HSH3Why.stray_from_any_unread` 说「该流未读到单元」这一个条件就足以给出 `Stray`，所以「为本流那个还没读到的请求生成」「无来源」「为别的流的请求生成」三者来源事实不同而事实相同——这是 SD2-F53 这条提取约定与 G10 来源模型的缺口，本轮只**登记**，冻结的五项核心与 `TRConn3.Unasked_at` 的定义一字未动，凡引用 SD2-F53 推「无来源」处都应改读为「该流未读到单元」。**「流已存在但尚无请求字节到达时的提前响应」按用户裁决是有条件允许，具体合规见证仍 OPEN**：RFC 9114 §4.1 允许提前响应且未要求先收到任何请求字节，RFC 9000 §3.1、§3.2 使该流可以在只收到更高编号流的数据时就已存在（§19.8 的禁止不覆盖这一情形），而 RFC 9110 §5.3 **禁止**在收到完整请求头部前将请求应用于目标资源，所以提前返回 408／503 一类错误响应与据尚未收到的方法、路径、字段生成响应必须分开。域上的 Safe、Viol、Gap 三项仍是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 4074 -->
- **HS670 之后仍缺的几项**：判定是**四条具体执行**的（第四层执行域），**不能推到 `HSH3Fit.H3Fit` 的全部执行，更不能推到 HTTP 标准**；推广要么对任意域内执行证明 `TRConn3.In_turn` 与 `HFXH3End.Prompted` 一类前提（前者未必成立——`TRExact3.ahead1_seen` 给出 `In_turn` 失败时核心不成立的执行），要么另走路线。**提前声明未判定**：`HSH3Safe.part_early` 既不满足 `Prompted` 也不满足 `Done_then`，冻结的 `conn3_core` 与 `src3_core` 都不适用，要判定必须直接处理 `TRDesyncThree.deeds3`。声明仍是附加构造（F359），判定的是「这条执行配上这组声明」。`In_turn` 只说响应开始时请求已到，**不说响应确实是为那个请求生成的**（F311、F312，HS671）。畸形消息、1xx、trailer、取消之外的重置、`GOAWAY` 与推送都还没有执行。域上的 Safe、Viol、Gap 三项仍是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 4062 -->
- **HS669-C-3 之后仍缺的几项**：`HSH3Keep.pend_t`、`pend2_t`、`pend3_t` 三条执行只证到传输层 `HFXH3Free.XRun`，**没有**证 `HSH3Fit.H3Fit` 的域内义务，所以它们是「传输层可达的见证」而不是「域内执行」（域内执行目前是 HS660、HS661、HS666 与 `HSH3Part.par_t` 四条）。`HSH3Keep.MessageFormed` 说的是「某个前缀上装出过实例」，**不记是哪一条**，与 HS669-B 按读取位置区分的实例身份还没有接起来。结构与语义合法分开了，但**合法性本身仍没有在域里判定**：没有证明域内执行读到的消息都 `HFH3Frames.accepted`，也没有登记 `HFH3Frames.malformed` 在域内是否可达。归属仍在模型之外（F311、F312）。域上的 Safe、Viol、Gap 三项判定仍全是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 4050 -->
- **HS669-C-2 之后仍缺的几项**：**声明是附加构造，不是从执行提取的事实**——`CEnd`／`CDone` 不在执行里，每条执行的声明清单按末状态**手选**并统一排在全部字节事件之后，所以证明的是「存在满足要求的声明扩展」，不是「参与方实际发生的声明就是这些」；`Prompted` 与 `Done_then` 也只在这个排法下按构造成立，而 `HSH3Core.stage_b_early_done` 已经给出不满足 `Prompted` 的合法连接（读方提前宣告完整，`CDone` 只要求存活）。`One_way` 要两端都有 `In_` 义务，对任意 `cev` 列表不成立。**提前声明是否构成失步尚未判定**。**事务归属在 HTTP/3 的提取里是由流号给定的**：`TRConn3.Conn3` 的 `N_for`／`N_none` 把响应段归到同一流号的请求上，只附 `TRConn3.Unasked_at` 这一个时序条件，归属本身不是从 HTTP 语义推出的（HS671 要裁决）。「按语义消费完毕」目前只能近似为 `HSH3Live.ReadComplete`。HS669-A／B 的消息切分与 `TRConn3.msgs` 之间还没有桥，中间响应与 trailer 在那边如何体现未核对。**是否 `Desync3` 本轮不作判断**（HS670）。域上的 Safe、Viol、Gap 三项判定仍全是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 4038 -->
- **HS669-C-1 之后仍缺的几项**：`HSH3Live.ReadComplete` 是「取走了每一个字节且通道已结束」，**不是**「读方把消息按语义消费完毕」——后者还要每个字段段都已交付、主体长度与 `content-length` 相符等，本轮不涉及。`HSH3Live.instance_never_erased` 说的是**事件表只增不减**，不是「待决位置最终一定会被解开」：一个段可以永远等下去（HS667 `HSH3Blk`）。B 这种状态（写方已结束、读方未读完）本身是不是失步**本轮不作判断**，那要按 SD 2.0 的定义独立判定。带 trailer 的消息有了判定，域里仍**没有**带 trailer 的执行，也没有带 1xx 的执行。归属仍在模型之外（F311、F312）：这条响应为哪条请求生成，生命周期判定一概不问。本轮的「合规」仍限于形式化模型里的那几项义务，不等于完整的 RFC 合规。域上的 Safe、Viol、Gap 三项判定仍全是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 4026 -->
- **HS669-A＋B 之后仍缺的几项**：**部分消息没有见证**——域里三条执行的写方 FIN 都在字段交付之前写出，所以只要读方的实例存在，通道就已经结束；要造「正在收主体」的见证得新增执行，本轮按裁决没有新增，如实登记为未给出。读方实例等于写方事件表仍只在三条执行上验算，**不是一般定理**。`HSH3Hold.ReaderMessageExists` 只看这条通道的读取与交付，**不问归属**（F311、F312）。带 trailer 的终态有了切分，但域里没有带 trailer 的执行，也没有带 1xx 的执行。本轮的「合规」仍限于形式化模型里的那几项义务，不等于完整的 RFC 合规。域上的 Safe、Viol、Gap 三项判定仍全是 **OPEN**，自此作为历史登记保留（F315、F336）。

<!-- entry limitations-scope 4014 -->
- **HS668 之后仍缺的几项**：**切分不等于归属**——本轮说的是哪些读取属于同一条消息，不是这条响应为哪条请求生成，归属仍在模型之外（F311、F312）。读方实例等于写方实例只在三条执行上验算，**不是一般定理**；一般地说，两侧之间只有 HS664 的字节来源与 HS667 的表对应这两条桥。**一般的读方实例切分还没有建立**，四项待办：F347（`HSH3Msg.reader_instance` 把字段列表与 DATA 列表并排放着，丢掉了两类事件的相对位置——HS660 自己就是先读 HEADERS、再读两个 DATA、最后才交付字段，所以要用 HS664 的读取位置把字段段放回原位，并把交付时间单独记）、F348（切分唯一性）、F349（主要定理的前提是不带 trailer 的 `Content` 终态，`HFH3Frames.accepted` 还允许带 trailer 的 `Ended`；中间响应也没有各自的实例身份）、F350（「读方没有实例」目前只证到 `HSH3Msg.delivered_heads` 为空，还没有实例存在与否的谓词）。没有跨流或跨连接的实例合并，也没有中间件转发时的实例重切。**字段来源（HS664）、消息实例（本轮）与事务来源是三件事**，前两件全部证明也不自动给出第三件。本轮的「合规」仍限于形式化模型里的那几项义务，不等于完整的 RFC 合规。域上的 Safe、Viol、Gap 三项判定仍全是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 4002 -->
- **HS667 之后仍缺的几项**：本轮说的是读方状态的对应，**没有说明表为什么会落后**——写方插入了什么、什么时候让读方看到，是写方的行为。没有「取消之后另一条流继续交付」的见证（F341，按裁决暂不增加并发排列见证）。归属仍在模型之外（F311、F312），消息实例切分仍未做（F337）。`HSH3Blk.delivery_needs_table` 给的是「存在一个策略使之解码出那些字段」，不区分 `reject_high` 两种策略下的差别。本轮的「合规」仍限于形式化模型里的那几项义务，不等于完整的 RFC 合规。域上的 Safe、Viol、Gap 三项判定仍全是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 3990 -->
- **HS665 之后仍缺的几项**：完整交换说的是两条消息各自合法、在同一条流上，**不是**说它们之间有因果关系——归属仍不在 `HFXH3Free.XRun` 里（F311、F312）。消息实例切分仍未做（F337）：本轮用的是 `HSH3One.said_events` 与 `HSH3Inst.heard_frames` 这一层的记录等式，没有定义实例。只有两条流、一种交错形状；`HSH3Fin.a4_valid` 只针对那一个纯 200 响应，不是对「无 content-length 响应」的一般结论。本轮说的「完整交换」是 `HFH3Lifecycle.exchange` 的那几项条件，不等于完整的 RFC 合规。域上的 Safe、Viol、Gap 三项判定仍全是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 3978 -->
- **HS666 之后仍缺的几项**：**取消的理由不在模型里**——服务器为什么放弃一条流（超时、策略、资源）不是 `HFXH3Free.XRun` 的一部分，本轮只说放弃之后会怎样；也**不是「取消就安全」**，证的是这条执行里被取消的流没有被交付，不是任何取消都不会造成归属问题。没有写方一侧的取消（RESET_STREAM），也没有「取消后又被对端当作完整消息」的反例。消息实例切分与完整交换仍未做（F337、F338），驻留表与阻塞解除的对应仍是 F334，归属仍在模型之外（F311、F312）。域上的 Safe、Viol、Gap 三项判定仍全是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 3966 -->
- **HS664 之后仍缺的几项**：**动态表依赖仍需单独表达**——这一条追溯的是字节，那段字节解码成哪些字段还要看读方当时的驻留表（同一个块在不同的表下可以给 `Wait`——这一点本轮没有见证，`HSH3Mix.mix_blocked_vs_static` 比较的是同一张起始表下两个不同字段段的结果，见 F343），驻留表与阻塞解除的对应仍是 F334。这一条只说「被交付的字段段来自哪一段字节」，不说「这条响应是为哪条请求生成的」——归属仍在模型之外（F311、F312），HS 登记的空闲 408 发现正说明它必须单列。两个位置是两个读取单元实例，合成一条 HTTP 消息要由消息语法与实例切分决定（F337），消息实例层仍未定义。结论只在一端、一条连接、一条执行内部，不跨连接也不跨中间件。本轮没有新理论，只有接口组装。域上的 Safe、Viol、Gap 三项判定仍全是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 3954 -->
- **HS663 之后仍缺的几项**：「反序完成」只在帧层与字段交付层成立——`HSH3Mix.mix_answers_in_reverse` 没有把 FIN 写进陈述，流 0 在第一段结束时也还没有服务器的 FIN，两条流各自是否构成 `HFH3Lifecycle.exchange` 的完整交换本轮未证（F338，下一轮补）。本轮仍是字段段与交付事件，没有消息实例层面的结论——不同区间对应不同的读取单元实例，它们是否属于同一条 HTTP 消息由消息语法与实例切分决定（F337）。这条执行不放弃任何流，所以 HS661 的「放弃后不再交付」在它上面仍是空真的；阻塞状态与读方驻留表的对应仍未派生（F334）。并发只到两条流、一种交错形状。本轮说的「合规」仍限于形式化模型里的那几项义务，不等于完整的 RFC 合规，0-RTT 不在范围内。域上的 Safe、Viol、Gap 三项判定仍全是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 3942 -->
- **HS662 之后仍缺的几项**：字节区间不重叠不等于消息不重复——消息实例还没有定义，位置携带什么字段、什么时候算一条消息仍是下一步。不同区间对应的是不同的**读取单元实例**，它们是否属于同一条 HTTP 消息由消息语法与实例切分决定（F337）——本轮在 HS660 的交换上算出的 0–6、6–9、9–12 就是三个单元实例合成一条 HTTP 响应；字节相同的两个位置同样不等于同一条消息（两个合法的中间响应可以携带完全相同的字段）。结论只在一端、一条流、一条执行内部，不跨流也不跨连接。`XRead` 记录的字节与 `HFXH3Plays.In_` 的解析是两件事，本轮用的非空性来自后者。域上的 Safe、Viol、Gap 三项判定仍全是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 3930 -->
- **HS661 之后仍缺的几项**：交付唯一只在一端的一条执行内部，不跨连接、不跨中间件；`HSH3Once.delivered_once` 说的是同一流同一位置，同一流**不同位置**的两个段本来就是两条消息，相同字段内容出现在不同位置也不构成重复消息（两个合法的中间响应可以携带完全相同的字段）。「同一条物理字节区间能否被读两次并登记成两个位置」本轮**没有判定**（F335）：这一轮的域只有 `HFXH3Plays.In_`，不含传输层约束，所以在那里看不到答案，但也不能据此说完整的 HTTP/3 执行模型允许它——`XS_read`（`HFXH3Free` 的构造子） 从当前 `x_took` 偏移开始读并把它前推，`HFXH3Units.unit_nonempty` 又排除了空单元，所以在 `HFXH3Free.XRun` 之下，同一接收端同一流的位置很可能已经覆盖互不重叠且非空的字节区间，把它证出来是 HS662 的第一项。放弃流不再交付那一条（`HSH3Once.abandoned_not_delivered`）目前只是定理，还没有配套见证——HS660 的交换不放弃任何流（`HSH3Fit.fit_no_abandon`），所以它在那条执行上是空真的。交付是否一定发生仍未建模：`HFXH3Plays.In_` 允许读方把段留在队列里不交付（HS657 的驻留问题）。本轮能登记的是局部性质「同一位置至多交付一次」，域上的 Safe、Viol、Gap 三项判定仍全是 **OPEN**（F315、F336）。

<!-- entry limitations-scope 3918 -->
- **HS660 之后仍缺的几项**：合规条件的组装层原先缺阻塞额度（F332、F333）——`HFXConform.H3Conforms` 把 `Out`、`In_` 的阻塞额度留成存在量词，所以两端都满足它并不排除一端阻塞了对端从未允许的流；HF 已补成 `HFXBudget.H3Budgeted`，本轮的域改用它，0-RTT 仍不在范围内。阻塞状态与读方 `In_` 的驻留表对应还没派生（F334，放在后续 PR）。本轮说的「合规」限于形式化模型的那几项义务，不等于完整的 RFC 合规。同一字段段至多交付一次仍是 **OPEN**（F331）——`HSH3Same.delivery_unique` 只说同一位置的两次交付携带相同字段，要排除「交付两次」需要对 `HFXH3Plays.In_` 的待决队列 `i_src` 立不变式（每条流上位置严格递增、`take_src` 取最早的一个），本轮没有做这条归纳。HS658 的异质并发、反序执行仍只到帧层与解析层（F319），给它配上合规的编解码是下一步。归属（这条响应是为那条请求生成的）仍不在 `XRun` 里（F311、F312）。读方何时认定消息完整仍未建模，等 HF 线的公共结束事件（SD-2.0 的 F32）。`HSH3Fit.H3Fit` 允许两个方向容量不同（`c`、`d`），但非空见证只给了都是 128 的一组。域上 Safe、Viol、Gap 三项仍全是 OPEN。

<!-- entry limitations-scope 3906 -->
- **解释一致到哪一层（HS659）**：`HSH3Same.H3Both` 里的 `HFXH3Plays.CountWindow` 是**前提**，在执行上逐条核对，本轮没有推出它（一般的充分条件在 `HFXH3Joint.count_window`，其中要求读方不再读自己已放弃的流，否则有反例 `HFXH3JointEx.jx_diverge`）。字段解释一致**不是归属**：响应为哪条请求而生成仍是 OPEN（F311）。HS657、HS658 的两条执行**不在**本域内——它们按帧层构造（F316、F319），配上合规的 `Out`、`In_` 是 HS660 的任务，本轮没有为了纳入它们而放宽域。非空见证 `HFXH3Ex.ex_t` 上只有一条请求方向的字段段，**没有完整的 HTTP 交换**，所以 `H3Dom ∧ UnitsOK ∧ QpackOK ∧ ExchangeOK` 这条更强的非空性仍未建立（F318，留给 HS660）。读方何时认定消息完整没有建模：`XRun` 里 FIN 只进写方状态，读方没有「得知流已结束」的事件，这一项已按 SD-2.0 的 F32 交由 HF 线补齐（`RecvFin` 与 `DeclareEnd` 分开表达），HS661 的切分等它落地。动态表只到窗口这一层，阻塞、解除阻塞与取消义务本轮没有定理。本域上 Safe、¬Viol、Gap 三项仍全是 OPEN。

<!-- entry limitations-scope 3894 -->
- **这一轮交叉验证的范围（HS-VI-C）**：`TRHop.Ends_` 只是统一核心的一个分量，`HSBlind.head_known_core` 仍把另外三项事实当前提，所以 `HSRefuse.HeadKnown` 补的是这一个分量，不是整个核心。`HSBlind.head_known_ends` 的**逆命题没有证**：就本轮而言，一条执行可以不满足 `HeadKnown` 而仍然满足 `Ends_`，`HSBlind.blind_without_head_known` 是在那条具体执行上得到的。`HeadKnown` 只能定性为**已证明有效的充分条件之一**（F322）：没有证 `Ends_ ∧ Straight_ ⇒ HeadKnown`，也没有证它与 `HSIdle.BodyAgrees` 等价（等价的是 `HFMulti.Framings` 与 `BodyAgrees`）。是否最弱仍是 OPEN（HS292 已把它削到单步的 `HFMulti.FramedAt`，本轮没有接），按裁决暂不研究。只覆盖 HTTP/1.1 单连接的标准执行加 `TRNumber.Straight_`：HTTP/2 一侧只有 SD 自己的 `TRVia2Ex.frames_blind`，HTTP/3 一侧还没有对应结论，SD2-F31 要的来源对应不在本轮范围内。本域上 `Safe`、`¬Viol`、`Gap` 三项都是 OPEN：本轮没有把 HS 的安全判据接到这个域上，`Ends_` 与 `Core` 是 SD-2.0 的候选判据；`TRBlindEx.blind` 证明的是「四项事实加上无丢弃仍定不出响应的结束」这一充分性事实。那条执行的服务器用 414 拒绝，方法未定时如何分帧的规范依据在 HF-O51d 仍未定，本轮没有触碰。

<!-- entry limitations-scope 3882 -->
- **并发见证没有建立归属（HS658）**：`theories/HSH3Two.v` 说明记录不串、异质的反序交换可能，但「每条响应是为该流上的那条请求生成的」不在 `XRun` 里。字段块这次能过 `HFQpackWire.parse_section`（RIC 0、Delta Base 0、静态表索引行），可是**块能解析不等于它解码出来就是写方认定的那些字段**：四个块的字段行条数是 1、2、1、2，而声明的字段数是 4、4、2、2，`HSH3Two.blocks_decode_not_declared` 机证了至少前三个块解码出的字段与声明的不同（F319）。所以这条执行是帧层与解析层的见证，不是解码层的，真正能解码出目标字段的编码留给 HS660（F318 的双向合规执行同样在 HS660）。另外每个 `XDec` 的最后一个参数是该字段段在本流已读单元中的位置（`HFXH3Plays.In_` 的 `In_rhead` 分支），流 4 的两处原先写成 `4`，已改为 `0`（F320）。并发只到两条流、每条一次交换，没有中间响应、没有重置、没有推送。域上 Safe、Viol、Gap 三项仍全是 OPEN。

<!-- entry limitations-scope 3870 -->
- **单请求见证到此为止（HS657）**：`theories/HSH3One.v` 的两个 `XDec` 交付的正是写方认定的字段，而 `XRun` 里没有任何东西强制这一点——传输不承载意义，这里成立只因为构造如此（强制要靠 `HFXH3Plays.fields_agree`、`HFXH3Joint.count_window`，HS659、HS660）。**它不是 QPACK 合规见证，而且这一点是机证的**（F316）：两个字段块各一字节，`HFQpackWire.parse_section` 还需要 Delta Base 的字节，所以 `HSH3One.blocks_do_not_parse` 给出两个块都解析不出字段段；`HSH3One.one_units` 讲的是帧，不是 QPACK。按 F318，满足双向 QPACK 合规的单请求执行最迟在 HS660 另外建立（从 `HFXH3Ex.client_writes`、`HFXH3Ex.server_reads`、`HFXH3Ex.example_agrees` 接入），**不能用本轮这条见证排除那条命题的空真风险**。域上 Safe、Viol、Gap 三项仍全是 OPEN，本轮加的是非空性。执行只有一条流，并发见证在 HS658。

<!-- entry limitations-scope 3858 -->
- **方向身份这一层能给到哪（HS656）**：`HSH3Inst.DirId` 只到「流 + 方向」，里面没有序号，所以它是方向级身份而**不是**消息实例身份；中间响应与最终响应的切分留给 HS661（F313）。`HSH3Inst.exchange_is_on_a_request_stream` 是 `HFH3Lifecycle.exchange` 定义的结构性质，它的 `q`、`r` 与执行的实际消息没有联系，「任意合规执行中实际收到的响应都属于该流上的请求」是 **OPEN**（F311）；「HTTP/3 与 HTTP/2 在归属上存在本质分水岭」的判断已撤回（F312）。`closed_after_fin`、`closed_after_reset` 只证写入序列封闭，不证消息完整、也不证对端已完成 QPACK 解码。lane 上的帧带字段块、exchange 的事件带字段，桥是 QPACK 且走另一条 lane（HS660）。本域上 Safe、¬Viol、Gap 三项都是 OPEN（F315）：`bare_is_a_run` 证明的是「合法标识符可以不承载任何完整消息」这一表达能力事实。跨连接的来源问题与 HTTP/2 完全一样；推送流（`HFH3Lifecycle.pushed`）未进入身份定义。

<!-- entry limitations-scope 3846 -->
- **纯 HTTP/3 执行域的范围（HS655）**：`HSH3Dom.H3Dom` 上的 QUIC 只是一份契约——原样按序到达、可任意切开、流间先后随意、可结束（`XFin`）可放弃（`XReset`）可停读（`XStop`）；包、丢包重传、拥塞与流量控制数值、0-RTT、连接迁移、加密都没有建模。域只管标识符合法，不管某条 lane 的类型是否与它的用途相符（类型在流上第一个整数里，见 `HFH3Transport.first_uni`，本轮没有把它接到标识符上）；服务器发起的双向流没有按 RFC 9114 §6.1 当作错误处理（`HSH3Dom.stream_kinds` 只把它单列为第三组）。QPACK 的等待、解除阻塞与取消义务（`HFXH3Life.wait_iff`、`HFXH3Life.cancel_owed`）只登记为域内语义，本轮没有定理，HS660 必须把编码器流与请求流的依赖当作解释一致性的前提处理，**不能照搬 HTTP/2 的证明前提**。本域上 `Safe`、`¬Viol`、`Gap` 三项都是 OPEN（F315）：本轮没有在 `XRun` 上定义任何安全判据，`XH3`、`XStream` 现有的 H3 结论建在手写的 `xobs` 上；`reading_not_carried` 证明的是「传输允许同一段字节有两种端点解释」这一表达能力事实，算不算缺口要等安全定义与投影。另外 `sid_of` 对 `XDec` 返回 `None`，`d_ids` 只覆盖写在传输事件上的流号，QPACK 操作内部引用的流留给 HS660；`i / 4` 的单射不等于与实际开启次序的对应（F314）。

<!-- entry limitations-scope 3834 -->
- **接口不提供的（HS654）**：`theories/HSH2Face.v` 收的是本线已证的 HTTP/2 事实；它**不**提供响应的来源（`HSH2Bound.origin_not_from_conns` 否定了连接观察这条路，而它与任一候选的来源概念之间还没有对应定理，F308）、端点心目中的响应实例、END_STREAM 之前的「不合并」、以及无条件的归属（只在审计忠实性与 `wfb` 之下）。F305 那条「答完再重置」的映射也仍待定。

<!-- entry limitations-scope 3822 -->
- **切分的范围（HS653）**：`theories/HSH2Cut.v` 证的是「这条流上说过什么」的切分与执行对应——不漏、最终响应至多一条、结束之后无可隐藏。「两条最终响应不被并成一条」只在 END_STREAM **之后**成立：第一条尚未结束流时又来一个字段段，本层规则没有排除（`HSH2Cut.nothing_follows_an_end` 给出锐形式），排除它要靠 `HFXH2Unit` 按设计略去的消息语法。**端点自己心目中的响应实例是否就是这个切分**仍未证；一端若在一条流上写出两条最终响应，先违反的是协议（`HSH2Cut.nothing_after_whole`），这不是关于端点内部的事实。读的一侧 `HSH2Layer.no_silent_drop` 给出的是「丢弃必有本端重置」，它不说明判据能从消息层看见丢弃——看见它要读控制事件。

<!-- entry limitations-scope 3810 -->
- **消息切分之外的事（HS651）**：`HSH2Core` 的承诺序列只从 `HFXH2Msg.parts` 读，所以里面只有开始与结束（`HSH2Core.subs_shape`；重置要从 `HSH2Proj.own_rst` 取）也没有隧道（`HSH2Core.no_tunnel`，CONNECT 这一层没有建模）。`HSH2Core.early_final_then_reset` 与 `HSH2Core.nothing_after_final` 只给出条件结论：*如果*把「答完再重置」的那个重置记成该事务的放弃，承诺序列就没有相位；那个映射本轮不裁定（优先读法是请求传输中止、响应事务完成），所以**「`Living` 误拒合法执行」尚未成立**。`HSH2Core.said_living` 讲的是切分算法产生的序列的形状，不需要 `WRun`；它与合法执行中实际响应实例的对应**尚未证明**（F307）。`HSH2Core.subs_front` 的前缀保持带执行前提。另外 `HSH2Bound.no_reset_same_obs` 只是充分条件，反方向没有证，也还没有证出两种投影最终安全判定不同的执行；`origin_not_from_conns` 与 `TRDown.Made` 的对应关系 OPEN（F308）。

<!-- entry limitations-scope 3798 -->
- **两种投影与两种重置（HS649）**：消息半边相同**不**蕴含判定相同（F300 已撤回原说法），`XOneH2.ccq`、`XOneH2.ccr` 读 `XOneH2.reset`；安全证明正式用 `HSH2Stop.obs_wire`，`HSH2Proj.obs_chrono` 只作消息接口。`HSH2Cond` 的 `f_both_reset` 要求的是**双方发送重置的事实一致**（两端都发过、或两端都没发，都算一致；只有单边发了才不满足），和「两端如何认定流已终止」之间不宣称一般性的蕴含；`HSH2Bound.gives_up_not_faithful` 说明它排除了合法的单边重置执行。`HSH2Bound.no_reset_same_obs` 是**充分条件**，反方向没有证，也还没有证出两种投影最终安全判定不同的执行。`HSH2Stop.abort_is_recorded` 只是状态记录正确：`HSH2Bound.gives_up_open` 说那条执行上两种观察都不完整。F299 的否定结论只针对代理选的上游来源，纯源站内部的生成来源仍是语义缺口。

<!-- entry limitations-scope 3786 -->
- **第二组收口时仍开着的（HS648）**：`∀e∈D, Safe(π(e))` 与 `∀e∈D, ¬Viol(π(e))`（归属方向已闭合，其余分量要的是执行事实）、审计忠实性（HF 没有从执行到观察的映射，`HSH2Stop.obs_wire` 仍是 HS 自己的投影）、命题 A（跨执行的交错不变性）、HTTP/2 的 101 与隧道切换、以及「每个事务至多一个最终响应实例」。`HSH2Proj.obs_chrono` 与 `HSH2Stop.obs_wire` 并存，判定相同但 `XOneH2.reset` 只在后者上非空，统一用哪个待用户裁决。

<!-- entry limitations-scope 3774 -->
- **无条件的安全判定仍然没有（HS647）**：`HSH2Cond` 的结论都在 `HSH2Cond.Faithful` 之下。`XOne.Complete` 要的 `Evidence` 与 `Finished`——记录完整性、每条写出的实例都被取走或被中止、收全响应的事务有最终响应——在任意执行上是那条执行的事实，不是协议的推论，所以 `∀e∈D, Safe(π(e))` 与 `∀e∈D, ¬Viol(π(e))` 仍然 OPEN（归属方向已由 `HSH2Cond.attribution_forced` 闭合）。`Faithful` 的覆盖与重置两项目前是执行上的计算条件，没有从协议规则推出来。

<!-- entry limitations-scope 3762 -->
- **残留与观察的并存（HS646）**：`HSH2Stop.dropped_was_reset` 说清了「已读未保留」的残留必定带着读方自己的 `RST_STREAM`，但「所有执行的尾巴都为空」没有证，也不打算证。`HSH2Proj.obs_chrono` 与 `HSH2Stop.obs_wire` 目前并存：安全判据只看两个半边，所以两者判定相同，但 `XOneH2.reset` 只在带控制事件的投影上非空——一般定理该统一用哪一个，待用户裁决。审计忠实性缺口仍在：HF 没有定义从执行到观察的映射，这两个投影都是 HS 自己的。

<!-- entry limitations-scope 3750 -->
- **命题 B 的范围（HS645）**：`HSH2Both.both_front` 讲的是越过线路的东西——`HFXH2Wire` 只有「帧按说出的样子被读到」的执行，两端的表纪律是 HF-X 放在那里的；某一端破坏这个纪律的执行不在结论范围内，也没有被判安全。`HSH2Both.e1_general`、`HSH2Both.e2_general` 留了一个尾巴，它可能是尚未读到的事件，也可能是已读而未保留的事件（合法重置之后，`HFXH2Ex.other_goes_on`），所以非空尾巴不等于通信缺失；两条推论靠两边投影的条数相等合上，不是协议论证，哪些终止条件能消掉它是 HS646 的问题。命题 A（跨执行的交错不变性）一概未证。

<!-- entry limitations-scope 3738 -->
- **答复关系仍是开的（HS644）**：按 F296，`HSH2Src.AfterRequest` 既不是答复性的必要条件（提前响应与中间响应都合法，`TRSync.TransactionLink` 也不要求先读完请求），也没有给出充分条件，而且它与 `TRSync.TransactionLink` 之间没有映射证明；`HSH2Src.one_after` 里的时点是算出来的执行前缀，没有一般性的前缀单调性引理把它推广。P₃c（响应的生成来源确实是该请求所属事务）仍然 OPEN：HF-X 的事件只带端点、序号、流号和单元，没有记录生成响应时依据的事务身份，这是交给语义适用性审查的表达能力缺口，不在 HS 内部用假设补。`ProtocolState` 的「最终响应之后不再有别的响应归给该事务」一项在 HTTP/2 上也还没有证，`HSH2Src.inst_kind` 只是在完整实例上把种类与终结流对齐；`HSH2Src.aid_unique` 是逐执行的结论，不是归属唯一性的一般定理。

<!-- entry limitations-scope 3726 -->
- **交错结论的三层边界（第二组补充，F291–F293）**：`HSH2Weave.weave_stream` 讲的是**已解释**单元列，从 `HFXH2Wire.WRun` 得到「这条流的单元是交错的一支」还差一步（`kept_units` 带着保留标志）；「任意合法原始帧交错都保持目标流的消息解释」没有证，也不能无条件推广，因为 HPACK 的表属于整条连接（`HSH2Weave.shared_state_matters`）。跨执行比较只用消息语义，不要求 `uinst` 坐标相等（F292）。`HSH2Proj.obs_chrono` 目前过滤掉控制事件，`RST_STREAM`、`GOAWAY` 的保留方式要在 HS646 之前定清楚（F293）。交错执行也还没有接进安全观察：审计运行的证明目前只覆盖单帧头部段。

<!-- entry limitations-scope 3714 -->
- **审计忠实性缺口（HS641 的补充）**：`HSH2Proj.obs_chrono`／`HSH2Proj.obs_of` 是 HS 自己定义的、从 HF-X 执行到 `HFH2AuditSession` 观察的投影（前者保序，后者按流整理）。`HSH2Proj.one_audit` 说明它的像是一条合法的审计运行，E1、E2 说明逐流事件列与服务器自己一侧相符，但没有 HF 一侧的定理说“HF 的客户端审计对这条执行给出的就是 `obs_of t`”。E1、E2 也只在 HS641、HS642 的两条执行上由计算给出，不是对一切 `HFXH2Wire.WRun` 的一般定理；E3 只到“由服务器自己经手的流算出”这一档，其来源（例如由连接关闭保证）未证；还没有带 `RST_STREAM` 或 `GOAWAY` 的执行。

<!-- entry limitations-scope 3702 -->
- **HTTP/2 这一侧的并发结论目前只有具体执行**：`HSH2Two.two` 说明答复顺序相反时归属不动，但这是一条执行上的计算结果，不是帧交错下的一般性定理（HS643 的任务）；响应方向的逐字段相等也还没有给出，`RST_STREAM`、`GOAWAY` 与合法提前结束没有处理。

<!-- entry limitations-scope 3690 -->
- **HF-X 的 HTTP/2 执行与 HCC-X1 的 HTTP/2 观察之间没有桥**：`XOneH2.h2obs` 的输入是 `HFH2AuditSession.observation`，而 HS 本组用的是 `HFXH2Free.iev` 与 `HFXH2Wire.wev`，两套形式化之间没有对应定理，所以纯 HTTP/2 域上的三项固定报告都还是 OPEN——缺的不是判据，是投影。`XOneH2` 的外部证据义务里 E3（完整性标志有依据）与 E4（生命周期记录跟着自己的 END_STREAM 与 RST_STREAM）也还没有。把 `wev` 执行与审计观察对上，是由 HS 做成投影定理还是由 SD-II 为观察层加一个以 `HFXH2Wire.WRun` 为输入的变体，需要先定下来再动手。

<!-- entry limitations-scope 3678 -->
- **`HSH2Pair.Exchange` 不是因果归属**：它只说同一条流、同一个位置上两个方向各生成了什么，没有说响应是为这个请求生成的（P₃ 未证），跨代理时连流号都不保证归属（`HFXH2PairEx.stream_wrong`）；局部对应能否组成一致的事务历史（P₄）也没有证，并且不预先假定它可由 P₁ 到 P₃ 推出。`HFXH2Msg.Delivered` 仍是前提；这个域还没有非空见证执行，没有并发流交错、`RST_STREAM`／`GOAWAY` 与 HPACK 的处理，也没有接到任何安全判定上。

<!-- entry limitations-scope 3666 -->
- **HTTP/2 这一侧目前只有协议事实，没有安全判定**：`HSH2Origin.H2Normal` 还没有接到任何安全候选上，HTTP/2 的投影与判据都还没有定义，所以这个域上的三项固定报告都是 OPEN；`HFXH2Msg.Delivered` 仍是前提（按 `HFXConform.agree_without_delivery`，解释一致推不出此刻已交付），这个域也还没有 HS 自己的非空见证运行；跨代理的响应归属（HFX-O7）没有动，流号不保证归属的见证是 `HFXH2PairEx.stream_wrong`；本轮不含 HTTP/2 到 HTTP/1.1 的转换。

<!-- entry limitations-scope 3654 -->
- **`HSXConv.normal_match` 仍带两项前提，且不触及 HCC-X**：`rlen (recs l) = cpos k`（客户端消费的字节全被归档记录覆盖）与 `pre_final (s_pre s) = false`（服务器没有写完但未记入 `s_said` 的终局响应）都没有从执行规则推出，只是各自落在一端；它的结论止于 `Response.rsp_sim`，HCC-X 的一般 Safe 定理不因此成立。

- **字段视图的缺口只定位了一半**：`HSXConv.fs_sim_norm` 要的归一化条件在正常 HF 执行里是否恒成立，本轮没有证；`RSer.rser_roundtrip` 给出的是精确结果，而 HS 这一侧的 `Response.rsp_sim` 来自 `Response.resp_unique`／`Response.spec_resp_complete`，后者的结论本身只到相似，要补上就需要解析层关于规范序列化字节上解析确定性的定理，属于 `Response`／`RSer` 这一层。目前没有合规执行的反例。

- **非空性检验只覆盖 HS630 的运行**：`HSXConv.first_filed` 只对 HS630 的那条运行给出 `FiledRun`，HS633 的混合运行没有做；`HSXIdx.mix_match` 仍按 HS637 的路线直接计算 `HSXPin.RecIndexed`。

<!-- entry limitations-scope 3642 -->
- **`HSXIdx.match_bytes` 没有把两套文本列表对齐**：它给出 `s_out s = concat us`，但没有断言 `us` 与 `HSXJoin.srv_texts_tile` 构造的服务器文本列表逐项相等；那一条要用 `HFMulti.wrote_unique`，而它要求其中一个 `Wrote` 的关闭定界标志为 `false`，覆盖范围另算。另外 `HSXIdx.FilesInOrder` 是写在一个配置的所有运行上的条件，不是从客户端步骤规则本身推出的；它排除的正是归档中间响应与跳过响应组这两类执行。

- **`HSXIdx.recs_full` 的语义对应停在 `Response.rsp_sim`**：它给出的字段与尾部字段关系是 `SpRun.fs_sim`，而 HCC-X 的响应视图用 `RField5.fsame`，两者差一个空白压缩（`HSXIdx.fs_sim_not_fsame`），所以还推不出视图一致；而且它说的是 `vgroups s` 的第 `i` 组，不是服务器已完成的 `s_said`，两者之间还缺序号界的转换。

<!-- entry limitations-scope 3630 -->
- **语义一致目前只覆盖一组的第一条响应**：`HSXSem.delivered_step_pinned` 走的是 `HSPipe.group_first`，它说的是读在组文本开头的那一步读到这一组的第一条响应。单终局响应组里这就是全部，带中间响应（1xx）的组还要逐条推进。另外它的交付条件 `length v1 + length u <= length (c_all k)` 是前提，没有从 HS636 的区间相等反推。尾部字段只到 `fs_sim` 而不是相等，`rsp_sim` 与 HCC-X 视图一致性的关系也还没有建立，所以 HS-F272 仍然开着（HS638 收敛时交代）。

<!-- entry limitations-scope 3618 -->
- **响应语义一致尚未证明**：`HFDuplex.SentAs` 的正文条件是 `exists b, rsp_body r = rsp_body r' ++ b`，允许客户端正文只是服务器正文的开头，字段也只到 `fs_sim`，尾部字段不在其中。所以 HS 目前不声称「客户端归档的响应与服务器写出的响应语义一致」，也不由此声称 HCC-X 视图一致（HS-F272）。缺的是一步：从完整交付推出客户端正文不短于服务器正文；`HSXPin.sentas_body_full` 已把正文相等归约到这一点，可走 `HFExpect.received_decided` 的 `rsp_sim` 路线，或从区间相等加一条取值层的往返引理（`HFMulti.rsp_text_unique` 只给文本边界唯一，不给取值唯一）。

<!-- entry limitations-scope 3606 -->
- **区间相等还不等于实例相等**：`HSXJoin.tilings_agree` 只给区间。要把它用到真实运行上，还缺把 `SORead.inst_attrib` 的起点 `v0`（该组之前那些组的文本拼起来）钉到 `concat (firstn i ts)` 上这一步，可用的工具是 `SORead.begins_unique_gtexts`。此外 `HSXJoin.settled_of_done` 的 `c_owner k <= s_done s` 是充分条件里的一项假设：连接在最后一条响应写完之前关闭、或某一组还在写时它**可能**不成立（尚未证明必然失效，服务器在写而客户端也未归档时数量界仍可能成立），这类记录只能走 `SORead.inst_attrib_v` 的提前组那一支。区间相等之后，响应语义一致仍需单独交代（HS-F271，归 HS636）。

<!-- entry limitations-scope 3594 -->
- **HS634 只是一般对应定理的一半**：`HSXTile.recs_chain` 与 `recs_tiles` 只讲客户端一端。拼成「客户端归档的每条完整响应都唯一对应一条服务器写出实例，且区间、交换归属与响应语义一致」，还需要服务器各组按序铺满它的输出（`HSProjResp.resp_instance_spans` 配 `HSAnswer.RespSpan`）与记录条数等于写出条数；HS635、HS636 做这一步。HS633 的异质见证仍是单条执行，响应组里只有一条最终响应，带中间响应（1xx）的组没有见证。

<!-- entry limitations-scope 3582 -->
- **HS632 仍是实例，不是一般投影定理**：`HSXPipe.two_xf_normal` 证的是这条流水线执行上两端的表相同，仍然用的是计算。一般形式要走 `HFConn.conn_ends` 给出的前缀前提与 `HSJoint.conn_read_at`，而且按用户的要求不能把「两端记录相等」写进执行域。完整性标志在这条执行上也仍是观察声明的字段（`HSXPipe.two_buffers` 只给出标志背后的执行事实）。

<!-- entry limitations-scope 3570 -->
- **HS630 关闭的是第三层的一个实例，不是一般投影定理**：`HSXFirst.first_xf_normal` 证的是这一条执行上两端的表相同，用的是计算。一般形式要走 `HSJoint.conn_read_at` 加上响应方向的对应物，而响应方向那一半目前没有：**客户端归档一条响应时，没有一条 HF 定理说它归档的实例就是服务器写出的那一个实例**。另外完整性标志（两个方向的 `bwc`、`brc` 与 `bp = None`）仍是观察自己声明的字段，本轮的运行满足所声明的情况，但不是执行强迫取这些值；这条执行也只有一次正常完成的交换，流水线、连接级响应与 HEAD 的执行都不满足 `HSXNormal.NormalObs`。

<!-- entry limitations-scope 3547 -->
- **用到 `HXRead.GenAfterBegun` 的结论不覆盖连接级响应先行的执行**（HS629）：该条件不能由 `HSFinal.DomRange` 导出，`HSXBegun.dom_run_not_genafter` 给出域内反例（服务器未收到任何请求字节即以 408 关闭连接，`Idled` 条目不受 `HFLimits.RefusalEntry` 约束）。它是一条排除了合法执行的额外前提，不是派生性质；要覆盖这类执行需要把「响应归档到哪条请求」与「这条请求是否已经开始」分开记录，而不是加强域。
<!-- entry limitations-scope 3560 -->
- **HS626 的一般安全定理分三层归档**（HS-F261）：`HSXNormal.normal_safe`（满足 `NormalObs` 的良构观察判 `XOneH1B.HSafe`）已证；`HSXNormal.one_obs_normal`／`one_obs_safe`（存在满足条件的观察）已证，保留 `HSOne.TargetDet` 前提，而且那是**手工装配的观察，不是第二条真实 HF 执行见证**；「正常 HF 执行必然产生这样的观察」仍是 OPEN。`NormalDir` 已经要求读写两表相等，这本身就承担了协议执行里重要的一部分一致性义务，所以第一条不能读成协议保证了它。`HSXNormal.src_of_nodup` 归为区间身份构造的条件正确性：HF 执行的记录是否满足所需的区间互异性质，需要另外证明。

<!-- entry limitations-scope 3546 -->
- **一般安全定理只证了候选侧那一半**（HS626）：`HSXNormal.normal_safe` 说记录长成 `HSXNormal.NormalObs` 的观察判为 Safe，`HSXNormal.one_obs_normal` 说这个形状可满足；但「正常的 HF 执行投影出来的观察满足 `NormalObs`」还没有证。`NormalObs` 要求两端的表相同，那正是两端一致那一步，要由 `HSJoint.conn_read_at` 从运行证出来——`HSXObs.srv_reads_of_run` 已走通服务器读取一侧，客户端归档一侧还没有。所以这条定理不计入已获得的协议安全保证。
- **同一个键的多条响应与多条连接级响应未定**（HS628，SD-II 已登记为 V-12 与 V-13）：`HSXNormal.NormalObs` 为排除 `XOne.ExtraFinal` 假设了同一个键不会有两行响应，这对只有终局响应的交换成立，带 100-continue 或 103 的交换则不成立，而候选没有说该怎么判（V-12：本阶段接受这条假设，`HSXNormal.normal_safe` 的适用域已写明只覆盖只有终局响应的交换，v0.2 方向交用户裁决）；`XOneH1B.Res408` 也只给了一条终止性 408 的例外，一条连接上若有两条无交换号的响应，候选一律判误归属（V-13：维持现判，要放开需先有执行见证说明那是合法通信，本线目前没有这样的执行）。

<!-- entry limitations-scope 3545 -->
- **放宽版的完整裁决归 SD-II（HS-F259）**：HS 只证了冻结版的裁决，以及「十项比较里差异仅在 `h1bd`」这一条事实（`HSXHead.head_agree_but_bnd`、`HSXHead.head_not_hok`）。`HSXHead.hok_conn` 只是 HS 这边为了指明冻结版卡在哪一项而写的本地镜像，不是候选本身；放宽后的 `XOneH1B.HSafe` 本线**没有证明**，它归 SD-II 的 F260，对的是 `UViewC` 的候选定义。
- **HS-VI-A 的两条 H1 观察是「可达执行＋手工装配的观察」**（HS-F260）：`HSAfter.after_run` 已改成一条具体运行（空输入时的空标记，`HSAfter.answers_nil`），`HSXViews.after_said`／`after_out`／`after_ok3_octets`／`after_t408_octets` 证明观察里的响应与文本就是运行自己的记录与写出的字节，`HSXViews.after_buffers` 给出两侧都没有未读未写字节这一执行事实；但 `XOneH1B.hobs` 的完整性标志是观察自己声明的字段，上面的引理只说明执行与所声明的值一致，**不是执行强迫取这个值**。所以这里是可达执行上手工装配的观察，不是统一执行投影上的存在性。坐标按 SD-II 的 V-15 取原始通信字节：请求区间来自 `HSProjReq.qspan`（切 `c_out`），响应区间来自 `HSLayout.spans_of`（取 `after_out` 认定的写出字节）。
- **Gap 只有判据，没有落在判据上的具体执行**：`HSXLife.part_q_gap`、`HSXLife.part_r_gap` 给出什么形状判 `XOneH1B.HGap`，但还没有一条具体执行被证明具有那个形状；`HSXViews.after_x1` 已知 `~ XOneH1B.HSafe`，还要排除 `XOneH1B.HConflict` 才能定为 Gap。
- **候选的观察记不住两个方向之间的事件顺序**（HS625 提出，SD-II 已登记为 V-11，留待 v0.2 接口）：`XOneH1B.HConflict0` 与 `XOneH1B.HComplete` 的子句只在同一个方向内部比较区间，所以「服务器在读完请求之前就答复」在这份观察里不是一个形状，候选判不出它。提前响应本身合规，顺序证据真正有用的地方是归属——响应写出时对应请求读到了哪里；要补的形状是这一项，证据来自 HF-X 的联合事件历史，与 HF-X-III 的生命周期接口一起设计。

<!-- entry limitations-scope 3544 -->
- **连接级响应的分界比较过强，已登记为 HCC-X v0.1 的定义缺口**（HS620 提出，SD-II 在 V-C8 裁决，F256–F260）：`XOneH1B.Res408` 要两侧对那条 408 的视图在 `XOneH1B.hok` 下一致，其中含 `h1bd` 相等，即定界方法一致。`HSXHead.head_viol` 给出域内一条真实执行：客户端待答请求是 HEAD，两侧读到同一段字节、同一组字段、同一具空正文、同一个关闭，只因为一侧按 `Content-Length` 一侧按 §6.3 第 1 条，冻结版就判 `XOneH1B.HViol`。候选放松（连接级响应不比较 `h1bd`）归 SD-II；HS 主线仍以冻结版为准。

<!-- entry limitations-scope 3543 -->
- **HCC-X 的 H1 观察里有五类信息 HF 给不出**（HS615）：服务器输出按响应切开的分段、服务器读取记录（`HSJoint.ReadSpan` 是关系而非函数）、相关组件对同一段字节的划分、四个记录完整性标志、客户端看到连接关闭的证据。`HSXObs.hobs_of` 把它们当参数，所以「记录是全的」在模型层始终是外部论证；`XOneH1B.boundary_needs_record` 说明标志为假时边界条款根本不判。
- **HCC-X 下还没有任何判定**：`HSXObs.hobs_of_wf` 只给出 `XOne.WF`，`XOneH1B.BSeq` 与全部冲突条款未动，`HSafe`、`HViol`、`HGap` 在任何执行域上都还没有结论。
- **本线暂不依赖 HF-X 的事件接口**：用户对 PR 848 的评审（HFX-F01）指出事件标签可能与实际动作不符，整改完成前本线仍从 HF 自己的状态取事实。

<!-- entry limitations-scope 3542 -->
- **一般条件定理只要求对应关系，不要求执行关系**（HS-F254）：`HSNoViol.dom_range_noviol` 与 `HSConverge.dom_range_noviol_closed` 取两条分别可达的运行加若干对应关系，字面上允许它们不是同一条执行；带执行关系的版本是 `HSConverge.dom_range_noviol_step`（`HSConverge.STExt` 加 `l = l0 ++ ls`），本线见证经 `HSConverge.after_ext` 满足它。
- **运行侧实例化不等于具体观察的裁决**（HS-F255）：`HSNoViol.after_dom_range_noviol` 与 `HSConverge.after_noviol_closed`／`after_noviol_step` 的结论是 `exists gtab, forall o, …`，源码没有展示这里的见证必然就是本线那份具体观察的实例表；具体观察的 `¬Viol` 由 `HSNoViol.after_noviol` 单独给出。本阶段按「执行侧前提已实例化／五项义务各自已证／具体观察的 `¬Viol` 成立」三条分开登记，不扩大为任意忠实投影下的一般安全保证。

<!-- entry limitations-scope 3541 -->
- **未覆盖的执行类别（HS606–HS610 第四节）**：没有说 close 的响应的正常连接（契约含归属）、连接级响应已写出但客户端尚未归档、连接级响应是非 408 的 `Refused`、较早响应里有 101、含中间响应或 HEAD／CONNECT 升级或三条以上请求的流水线、客户端走 `K_skip` 的执行。后两类没有实例，前四类各自缺一条路。
- **非 408 的连接级拒绝登记为 OPEN**（HS-F257）：`RResolve.StatOK` 无来源而普通路线必然失败（`HSNeeded.tail_breaks_plain`），但这类执行是否满足必要性定理的全部观察前提、`Refused` 的实际来源与归属、以及该裁决是否对应一处独立的通信历史分歧都未证，所以它**不是协议安全性的负面证据**，只是未覆盖的类别，移交 HS-VI 在 HCC-X 下重新裁决。101 的那一类已在目标子域内关闭（`HSConverge.no101_earlier`）。

<!-- entry limitations-scope 3540 -->
- **条件性排除 `Viol` 的前提里仍有两项是 HCC 自己的性质**：`RHccI.HCCI qok (strip o cpre)` 与 `RResp5.Agree rokc (wv, rv)`。它们不是协议义务，所以 `HSNoViol.dom_range_noviol` 还不能由协议域单独推出首要命题。
- **`SORead.STRun` 隐含要求 `HFMulti.Steady`**（`SORead.strun_steady`，HS-F252）：`HSNoViol.dom_range_noviol` 两处都要 `STRun`，所以它仍然隐含要求 `Steady`；`HSFinal.DomRange` 能否给出这条带标签的执行仍是独立问题。

<!-- entry limitations-scope 3539 -->
- **`HSSides.ClientSeen` 是一项执行范围限制，不是证明技术条件**（HS-F258）：客户端已收全服务器写出的字节、已归档全部响应，这两条在本线两条运行上成立（`HSSides.after_client_seen`、`HSSides.low42_client_seen`），一般执行上未证，而要求它就把客户端尚未读完或只归档了一部分的执行排除在外。拿 `HSLayout.LayoutOk` 当一般安全定理的执行域，会提前排除尚未收全、部分归档或两侧记录有差异的运行。
- **双端视图来源与对应的统一陈述仍未闭合**：`HSSides.after_sources` 与 `HSSides.low42_sources` 登记的是两条具体见证的分量来源，不是任意执行的统一忠实投影（HS-F244、HS-F248 的剩余部分）。

<!-- entry limitations-scope 3538 -->
- **`HSCond.dom_range_tail_iff` 完整前提的非空性仍未判定**：HS-F251 的第三问。本轮没有去构造它，因为 `HSPre.resolves_pre_run` 已经不需要末状态的 `reads`；那条定理作为组合定理保留。
- **`HSPre.resolves_pre_run` 仍要求更早状态上的 `HFMulti.Framings`**：域给不出这一条（`HSResolve.dom_both_framings_no`），那条 200 运行上成立（`HSPre.after_framings`）。
- **`HSPre.after_gtab` 只给请求 0 这一项的来源**：不是任意执行的统一忠实投影，HS-F244 与 HS-F248 仍未关闭。

<!-- entry limitations-scope 3537 -->
- **`HFMulti.Steady` 与 `RefRefusals.plainly` 在 `HSFinal.DomRange` 上仍未判定**：本轮这条路线不经过它们，所以没有被迫判定，它们挡的是第二条归属路线。

<!-- entry limitations-scope 3536 -->
- **`RResolve.StatOK` 的剩余缺口已并入 `LayoutOk` 的域全称**：`HSSeam.layout_statok` 对满足 `HSLayout.LayoutOk` 的运行全称成立，但「`HSFinal.DomRange` 里每条执行都满足 `LayoutOk`」尚未证明，所以 `StatOK` 还不是执行域全称的。
- **两条接缝的两种次序仍是析取**：`HSSeam.split_both_pre` 只说两段的标签是前缀，没有判定哪一支成立。

<!-- entry limitations-scope 3535 -->
- **`HSLayout.LayoutOk` 只对本线的两族运行证明**：要把它推到 `HSBoth.DomBoth`／`HSFinal.DomRange` 全称，需要从运行算出区间表的函数（`HSProjSeq.tables_of_run` 一支），本线尚未做。
- **`c_all k = s_out s` 在这两条运行上是事实，不是一般定理**：一般情况下它是「客户端确实收到了服务器写出的字节」这条投递假设，本线没有把它接到 HF 模型自己的表达上。

<!-- entry limitations-scope 3534 -->
- **`HSLow.dom_both_viol` 的强度与正面见证对称**：观察、状态表、两侧视图仍是手写的，四条忠实性只把标签、状态码、方法、区间编号接回两侧状态，**没有**证明服务器写出的字节恰好落在那两个区间上（HS-F233、F231）。不接受这种忠实性的读者，应当同时不接受这条证伪和 #816 的正面见证。
- **`HSFinal.DomRange` 上「排除 `Viol`」仍是 OPEN**：本轮的反例被该域的状态码范围排除（`HSRegress.low42_not_range`），本线没有构造该域内的反例，也没有在该域上把五项义务逐项闭合。
- **`HSFinal.DomRange` 还不能叫完整的 RFC 合规执行域**：它只把状态码范围这一条写了进去，HF 是否还漏掉别的直接影响裁决的规范义务，尚未检查。

<!-- entry limitations-scope 3533 -->
- **`RefRefusals.plainly` 在本线仍是附加条件**：它在没有拒绝的运行上平凡（`HSOnce.idle_prefix_invs_norefusal`），但 `HSBoth.DomBoth ⇒ plainly` 未判定——该域里可以有带正文的拒绝响应，本线没有构造这样的运行（HS-F239）。
- **`HFMulti.Steady` 在 `HSBoth.DomBoth` 上的地位仍未判定**（HS-F234）：一般执行域上的反例不能搬到合规域上。

<!-- entry limitations-scope 3532 -->
- **状态码范围不是 `HSBoth.DomBoth` 能给的**：HF 维护线构造了最终状态码为 042 与 700 的两条完整运行，都在该域内（`HSStatus.below`、`HSStatus.above`）。范围是角色入口那一层的义务（`HSRange.session_range`），连接层不检查。所以 `RResolve.FinalOK` 的这项前提保持显式，或者改用另立的 `HSFinal.DomRange`。
- **101 条件只消解了一部分**：`HSFinal.no101_group` 覆盖 `S j < s_done s` 的组，最后一个更早请求（`S j = s_done s`）仍未覆盖。`HSRange.client_101_last` 指出一条路线，但要把它接上还需要「客户端读到的那条响应是该请求的最终响应」。

<!-- entry limitations-scope 3531 -->
- **两个分解点的次序仍是析取**：`HSPair.split_both` 给出两个状态在同一条运行上，但哪一支成立尚未判定；要排除「客户端先归档、服务器后写 408」那一支，需要「末尾那条记录就是这条 408 的记录」，而那是响应归属。
- **写下 `Idled` 之后第二条路线失效**：`HFMulti.NoIdled` 在那之后不成立，所以 408 之后的那一段只能靠 `HFMulti.Framings`。

<!-- entry limitations-scope 3530 -->
- **第二条路线只接进了归属链条的第一环**：`HSPath.recs_p_brief` 不要 `HFMulti.Framings`，但 `HSResolve.prefix_tables` 还要 `SORead.inst_source` 那一侧，而 `SORead.inst_source`、`SOResp.inst_piece`、`SOResp.inst_attrib_r` 在 SD-II-O 线自己的文件里仍按 `HFMulti.Framings` 陈述。`HSPath.recs_p_src` 的抽象正是它们各自需要的那一条，但本线不改别人线的定理，所以 `theories/HSPath.v` 里是一份改写副本，长久的做法是那条线把自己的定理参数化。
- **`RefRefusals.plainly` 在 HS 这边仍是附加条件**，不是协议义务：它来自参考实现对拒绝响应形状的选择，`HSBoth.DomBoth` 是否推出它尚未判定。所以第二条路线目前给出的是一项附加条件下的归属定理。

<!-- entry limitations-scope 3529 -->
- **不依赖 `HFMulti.Framings` 的路线还插不进现有定理**：`theories/HSBrief.v` 证明了两条路都通向 `HFMulti.MInv` 与 `HFMulti.XInv` 的合取（`framings_attrib`、`brief_attrib`），但本项目自己的定理——`HSProjSeq.gs_build`、`HSProjSeq.tables_of_run`、`HSResolve.prefix_tables`、`SOResp` 一族——都按 `HFMulti.Framings` **陈述**，必须改写成按那对不变式陈述，第二条路才能用上。改写是机械工作，尚未做。
- **主命题仍为 OPEN**：`HSBrief.dom_both_tail_noviol` 的域前提在证明里没有用到，它记录现状而非进展；五项义务在 `HSBoth.DomBoth` 全域上逐项仍为 OPEN。

<!-- entry limitations-scope 3528 -->
- **两条接缝还没接上**（`theories/HSSplit.v`）：`HSSplit.strip_hcci` 要「末状态的请求表是较早状态的请求表加上未读请求」，而 `HSProjReq.qspan` 由 `ncut` 算在整条字节串上，所以需要一条「在已有请求的范围内 `ncut (v ++ z) i = ncut v i`」的引理；还要「从较早状态到末状态读方的请求表不变」，因为那几步里服务器只记下一条 `Idled`，没有新的 `Took`。两条都未证。

<!-- entry limitations-scope 3527 -->
- **一处已登记的可能误判，运行侧未证**：前缀里一条状态码低于 200 的响应加上末尾连接级响应，HCC v1 判 `HCCv1.Viol`（`HSNeeded.low_status_tail_viol`），而这种状态码在语法上合法（`HSResolve.final_status_needs_range`）。HF 的执行能否走到这样一份观察尚未证明——本项目的参考服务器不写这种状态码——所以这不是一条已证的候选误判，只是一处登记。

<!-- entry limitations-scope 3526 -->
- **`RResolve.FinalOK` 不是标准语法给得出的**：`Response.status_code` 是 3DIGIT，所以低于 100 的状态码在语法上就是状态码，而这样的响应既不是 `Response.interim`，也不满足 `FinalOK` 要的 `200 ≤ st`（`HSResolve.final_status_needs_range`）。HCC v1 的 408 例外在这里预设了语法不保证的东西；`HSResolve.finalok_of_run` 把状态码范围与「不是 101」显式写在前提里。
- **`HSBoth.DomBoth` 既不给 `HFMulti.Framings` 也不给 `HFMulti.Steady`**：前者由 `HSResolve.dom_both_framings_no` 登记（F223 的反例在该域内），后者是因为联合路径不阻止服务器为客户端还没发的请求写一组响应。`HSResolve.resolves_of_run` 两条都要，所以 `RResolve.Resolves0` 在该域上是**被归约到响应归属**，不是被消解。

<!-- entry limitations-scope 3525 -->
- **区间布局还没有独立构造**（HS-F231 的余下部分）：`HSAfter.oafter` 与 `HSSafe6.oidle` 里的区间仍是常量，只通过 `HSAfter.after_iw`、`after_ir`、`after_ic` 与运行相连。把服务器那几组响应在 `s_out` 上的布局也独立算出来，需要一个允许连接级分组（标签为 `None`）的 `HSProjIg.IgSpec`，现有的那条明确排除 `None`。标签、状态、两侧视图的结束决定与方法已经接回各自的状态（`theories/HSDomRun.v`）。
- **`HSPrefix.tail_safe` 的五项义务只在两条具体运行上为 YES**：`RResolve.Resolves0`、`RHccI.HCCI qok (strip o c)`、`RResolve.StatOK`、`RResolve.FinalOK`、`RResp5.Agree` 在 `HSBoth.DomBoth` 全域上都还是 OPEN，本轮没有从域的定义推出其中任何一项。

<!-- entry limitations-scope 3524 -->
- **`HSBoth.ProjObs` 不适用于含连接级 408 的观察**（HS-F228 的后半）：末尾序号上 `RHccI.inst_at (RHccI.ig o) i = []` 而 `RHccI.recs_at (RHccI.ic o) i = [s]`，契约的最后一条必然不成立，这类观察必须走 `RResolve.Resolves0`（`theories/HSPrefix.v`）。另外 `HSBoth.normal_proj_hcci`、`normal_proj_noviol` 只给出「每一份满足契约的观察都满足候选」与「再加视图一致则不是 `Viol`」两条，**不是**四值裁决完全一致：`Safe` 与 `Gap` 的区分另需完整性条件。独立构造的服务器投影与客户端投影能否满足 `ProjObs` 的最后一条，尚未登记。
- **任意有限前缀的投影构造还没有**：`tail_safe` 覆盖任意有限前缀的裁决，但从一条实际执行得到满足 `OneTail` 与 `Resolves0` 的观察，目前只有 n = 0（`HSSafe6`）与 n = 1（`HSAfter`）两条具体运行。

<!-- entry limitations-scope 3523 -->
- **非零前缀的连接级 408 目前只有 n = 1 的具体见证**（`after_safe`）：任意有限前缀的一般定理（HS524–HS530）还要把正常连接的组表接上一条末尾的连接级响应，并证明 `RResolve.FinalKnown`。另外这条运行的域归属只给到 `HSHccFix.ExecBase`——它是否属于 `ExecRfc`、`HSFixed.DomKeep` 或 `HSBoth.DomBoth`，要把同一条运行按 `HSClose.JPathG` 重建才能知道。

<!-- entry limitations-scope 3522 -->
- **双方 SHOULD 域的「全部非 Viol」仍 OPEN**（`HSBoth.DomBoth`）：已知的违反见证（HS274）客户端只在 `Must`，被 `cross_not_both` 挡在域外，所以那一格既没有证明也没有反例。另外 `normal_proj_noviol` 只覆盖正常连接，而且它对响应视图仍要求两端一致（`RResp5.Agree`）——视图本身是否就是两端各自的真实视图，属 F214–F217 的投影忠实性义务，未关闭。按 HS-F226，不走「把未答复记录、部分读取、未读字节判为 `RHccI.ObsWF` 不成立」的路线：那些都可能是合法执行的中间状态。

<!-- entry limitations-scope 3521 -->
- **两级归属都以 `HFMulti.Framings` 为前提，而这个前提在域上不成立**（`HSJudge.dom_keep_framings_strict`、`dom_keep_rv`；`HSBoth.dom_should_framings_no`、`HSBoth.dom_keep_framings_no`）：所以不带前提的 `DomKeep → StrictAttrib`、`DomShould → StrictAttrib` 仍是 OPEN，而且**不可能**靠从域里推出 `Framings` 来关闭。区间一级的结论只覆盖客户端已越过的序号（HS-F224）。另外 `SentAs` 只给前缀（F217 的另一半），所以序号一级的归属不保证客户端读到的与服务器写出的完全相同。

<!-- entry limitations-scope 3520 -->
- **SHOULD 域上「全部 Safe」为 NO 的读法**：见证是 `OPTIONS *` 的连接级 408（`dom_should_safe_no`），判成 `Gap` 的原因是候选做不出星号形式目标的身份（F221 的 `TUnsupported`），**不是**协议缺陷，也**不**触动 HS-IV 关于请求方向 `SDCore.ChainSmuggling` 的冻结结论。即：即使双方都遵守 SHOULD，HCC v1 也不是对所有合法 HTTP/1.1 请求都给得出判定。另一方面，`DomShould → forall e, ~ Viol` 仍 OPEN，而且是四层十二格里唯一还空着的一格——已知的违反见证靠客户端的漂移步骤（`cross_drifts`），正好被该域的不漂移条件挡在门外。

<!-- entry limitations-scope 3519 -->
- **`ExecBase → ~ Viol` 判为 NO 的适用范围**：见证是 HS274 的运行，它的客户端不遵守 SHOULD（`HSDomains.cross_not_should`）。所以基础执行域不排除 HCC v1 意义下的通信历史违反，但这不说明 HTTP/1.1 的推荐行为允许请求走私。`ExecRfc → ~ Viol` 仍 OPEN：`ExecRfc` 只约束服务器步骤，要把那条运行登记进去得把它重建成带 `HFLimits.RefusalStep` 的路径。SHOULD 域与策略域三项仍全 OPEN。

<!-- entry limitations-scope 3518 -->
- **各域固定报告三项**（`forall e, Safe`、`forall e, ~ Viol`、`exists e, Gap`）：`ExecBase` 现在是 NO／NO／YES（第二项由 F219 关闭后改判，见 `exec_base_noviol_no_ev`），`ExecRfc` 是 NO／OPEN／YES，SHOULD 域与策略域三项全 OPEN。**两种 NO 的性质不同，不能混读**：`ExecBase → Safe` 与 `ExecRfc → Safe` 被 `Gap` 打掉（`OPTIONS *` 的目标做不出身份，视图不完整），这是候选覆盖范围的事实；`ExecBase → ~ Viol` 被 HS274 的 `Viol` 打掉，那是两个组件对同一段字节给出矛盾说法（该见证的投影已在 F219 中改为运行自身给出）。此外 HS274 的运行是否在 `ExecRfc` 内还没有断言——`ExecRfc` 只约束服务器步骤，但要把它放进去需要把那条运行重建成带 `RefusalStep` 的路径，本轮没有做；SHOULD 域与策略域上的判定同样仍 OPEN，而 HS274 的客户端正是不遵守 SHOULD 的那一类（`cross_not_should`），所以「客户端遵守 SHOULD」只是候选的附加条件，还不是定理。

<!-- entry limitations-scope 3517 -->
- **F219 已关闭**（`theories/HSEvent.v`）：HS478、HS479 与 HS500 三条特殊回归的 `ic` 区间现在都等于 `HSProjRead.ic_ev` 作用在运行自身标签上的结果。连接级响应没有被读出的请求，所以正常组那套以 `HSAnswer.RespSpan` 为前提的提取仍然不适用；这里走的是另一条路——客户端归档那一步前后的消费位置（`SORead.cpos`）。HS506–HS520「正常请求前缀之后的连接级 408」仍欠，那是请求数一般化的问题，不再是区间来源的问题。

<!-- entry limitations-scope 3516 -->
- **`Covered` 的两项是条件，不是推论**：`s_pre s = []` 推不出来（HF 的不变量只说 `s_pre` 非空且日志已全部答复时服务器处于 `Halted` 或某个 `Bodying q`，`NoPartial` 只排除后者），`c_left k = []` 同样是条件。因此 HS490 的覆盖范围仍受这两项限制。`FullRead` 的内容一半也还没有消除：它被归约成每组一条 `rsp_sim`（`HSFull.SimRead`），而把这条事实从 HF 客户端的步骤关系里导出还没有做——对自定界响应这是一次 `Response.Resp` 解析的唯一性（`HFOctets.rsp_one_cut`），对按连接关闭定界的响应则本来就可能只读到前缀（`HSFull.sentas_not_bodies`）。

<!-- entry limitations-scope 3515 -->
- **结束标志的取值也还没有进入主定理**：`HSEnd.said_rclose` 与 `got_rclose` 按组给出两侧各自的值，但 HS490 的响应视图仍用两侧共用的 `rend` 参数（`HSRview.rv_of` 的 `Some (rend && last)`）。另外读方的值取自 `c_mode` 与「是最后归档的一条」，这是从终态读出的认识：HF 的终态并不逐条记录客户端归档时的 `CKeep`／`CClose`，所以逐条的读方决定只能从运行的步骤里取，本轮没有做。

<!-- entry limitations-scope 3514 -->
- **执行给出的起点还没有进入主定理**：`HSQstart.start_agree` 按序号给出两侧相等的正文起点，但 HS490 的陈述仍用 `HSOne.qvf` 的函数形式（`g : request -> nat`），所以主定理现在仍是参数化请求视图上的结论。把它改写成按序号取 `SentStart`／`TookStart` 属于 HS496–HS498。另外 `qstart`（序列化器的头部长度）只在组件按 `H1Ser.ser` 分帧时等于执行给出的数：同一个请求值可以用别的字节分帧，那时起点是 `SentStart` 从那些字节读出的数，不是 `qstart`。

<!-- entry limitations-scope 3513 -->
- **HS490 的结论要照字面读**（评审 F214–F216）：它是**参数化请求视图上、满足 `Normal` 所列条件的已覆盖响应组观察安全**，不是「整条连接安全」。请求内容起点 `qs` 由外部函数 `g` 给出、两侧共用，所以「同一个请求值给出同一个起点」来自定义而非字节流（HS491–HS493）；连接结束标志 `rend` 同样是两侧共用的任意布尔值，`rclose` 表示哪一种事实（发送方决定关闭、接收方读后决定关闭、连接实际结束、消息在连接上的最终位置）要由 SD-II 的冻结解释定下（HS494–HS495）。

<!-- entry limitations-scope 3512 -->
- **`Normal` 不保证投影覆盖了整条连接**（评审 F216–F217）：它没有要求 `c_left k = []`、`s_pre s = []` 或 `NoLateTook s`，而 `s_pre` 可能含尚未进入 `s_said` 的响应、`ir_of` 在第一个非 `Took` 记录处停止、`NoPartial` 只检查终态是否 `Bodying`；`conn_projection_gs` 对已组合出的实例统一用 `Some i` 标签，陈述里没有要求对应位置都是 `Took`，也没有导出 `IgTagOk`（HS496–HS498）。`FullRead` 同时要求每组记录条数一致与对应位置正文相等，因此是一条实质性的跨端前提，不能读作「客户端已经读完」；用 `SimInv`／`rsp_sim` 与完整读取证明消除它是 HS499，必要时先在自定界响应上消除。

<!-- entry limitations-scope 3511 -->
- 「正常连接安全」（HS490）与「连接自身的 408 安全」（HS478）仍是两条互不相交的定理：前者要求服务器读出了每个请求，后者是服务器一条也没读出来的情形，两者之间（读出了若干个请求之后再答 408）还没有定理。F196 的第二档（一方没有记录目标视图）在 HS 的投影上不出现，故未给定理。三项回归的判定都是条件性的：`ic` 区间手工填写而非取自 `HSProjRead.ic_ev`（F219），HS274 那条运行上的请求已登记但 `c_out = []`（SD-II 允许观察纳入写方决定的消息，所以结论不受影响，但它不是「请求写出完毕」的见证），目标不可确定一项只有观察层定理、欠一条 HF 可达运行（F218，HS480 仍 OPEN）。

<!-- entry limitations-scope 3510 -->
- 具体见证目前只有两条运行（单次交换与双请求流水线），都用同一个请求与同一条响应；`Normal` 在更一般的请求、字段与分帧方式上是否可满足，没有额外见证。`HFMultiEx.idle_crosses`、HS274 与目标不可确定三组在 HCC v1 上的判定还没有接到 HF 的执行上（HS478–HS480），`theories/HCCv1Ex.v` 里只有它们的抽象见证。

<!-- entry limitations-scope 3509 -->
- HS490 的条件安全定理只覆盖 `Normal` 这个域，整个 `𝓔_HF` 上的判定仍然 OPEN。`Normal` 排除的是：分帧判定不给内容边界的连接（`KSwitch` 的协议升级与 `KFault` 的分帧冲突）、客户端内容不完整的连接（此时两侧只有按计数分帧的 `rbnd` 可能不同，是否构成候选误判待 SD-II 裁决）、服务器有半条读取的连接、字段值里有连续 SP 的请求，以及目标身份未确定的连接（`Safe` 需要视图完整，按 F208 这一条不加到 `¬Viol` 一侧）。

<!-- entry limitations-scope 3508 -->
- `safe_from_tables` 是蕴含式，其前提尚未在一条具体运行上验证完：还要把区间的标号与组对上、把两侧请求的方法相等接进来、把每组的 `Forall2 HFDuplex.SentAs` 加「客户端内容完整」变成两表相等。随之定下的域条件是：每条响应的分帧判定给出边界（`KSwitch`／`KFault` 除外）、客户端拿到内容的全部、值正规、目标身份确定。

<!-- entry limitations-scope 3507 -->
- 装配层证到的是「表满足 HCC v1 对表的要求」，不是「运行上这些要求成立」：`gtable` 的区间、方法与响应仍由运行提供，`ConnWF` 中「视图的方法与请求视图的方法相符」还需要运行给出区间的标号（哪个区间属于哪个请求）。

<!-- entry limitations-scope 3506 -->
- 两个组件对一条响应的视图只在客户端拿到内容完整时相符；否则按 `sentas_bnd_nolen` 只剩按计数分帧的内容边界这一处可能不符，而这一处是否构成候选误判还没有判断——要先分清它属于 HF 投影、候选语义还是执行域差异。装配 `vtab` 的三个输入还要给 `HSProjSeq.gs_build` 一个输出每组响应与请求的版本，并把 `RHccI.Seq` 推成区间的 `NoDup`。

<!-- entry limitations-scope 3505 -->
- HS487–HS489 给的是等价式，不是安全结论：`normal_safe` 说 HCC v1 的 `Safe` 等价于四项响应视图义务加请求视图完整性，并没有说这些义务成立。装配响应视图表还要先定清楚取服务器的哪一个视图（`HSRview.sent_not_rokc` 说明 `HFDuplex.SentAs` 只给 `RResp5.rfwdc`），并按 IV-F169 把四种「结束」分开记（`docs/iv-x-c3.md`、`HccClose.closed_other`）。

<!-- entry limitations-scope 3504 -->
- 请求一致性带条件：HF 两侧之间的保证是 `SpRun.req_sim`，只把字段值等同到 SP 连续串（展开 obs-fold 时用几个 SP 由接收方决定，NUL→SP 同理；`Main.spec_complete`），而 HCC v1 逐字节比较，这样一对会被候选分开（`HSQview.sim_not_qok`）。消除条件所需的命题是「被 `Spec.strict` 接受的字节，任何 profile 读出的请求都与它相同」，现有核心定理只给到 `req_sim`，HS-V 内没有证出，后来由 `RSExact.request_exact` 证明；`run_qok` 尚未改用它，仍带 `QN` 或 `NoSP`。

<!-- entry limitations-scope 3503 -->
- 写方区间与实际上线字节之间的差额只被界定而未消除：`c_left k <> []` 时 `HSProjReq.qspan` 的上界含未发送的字节（`iw_in_written`），落在 `c_out` 之内只在 `c_left k = []` 的运行上证明（`iw_in_out`）。按 SD-II 对 F209 的裁决这不是候选的缺陷，而是投影必须标明的适用范围。

<!-- entry limitations-scope 3502 -->
- F208 闭合后仍留下的是执行域：`conn_projection_ev` 的前提与 HS463 相同（日志全是 `Took`、服务器无部分读取、无提前响应），另加 `SORead.STRun`、`HFMulti.Framings`、`HFClientConn.reads` 与「客户端归档的请求号不超过最后一个已完成的组」。拒绝与部分读取的投影仍是 OPEN。而且这一结论是在 HS-V-A 的候选（`RHccI.HCCI`，值类型 `Spec.request`）上证的，换到冻结的 HCC v1 上还要装配视图表并消除 `HSHcc1.one_safe` 清单里的其余各项。

<!-- entry limitations-scope 3501 -->
- 响应视图的内容边界只覆盖 HF 分帧判定的四种结果：`KSwitch`（101 或 CONNECT 的 2xx，连接离开 HTTP/1.1）与 `KFault`（判不出分帧）在 `RResp5.bnd` 里没有对应的值，视图因此不完整；按冻结时的规矩这只给出 `Gap` 的可能，不是 `Viol`。另外，同一区间上「服务器决定好的响应」与「它已写出的那一段」是两个视图（`sent_not_rokc`），装配观察时必须说明取的是哪一个并给出依据，HS475 本身没有做这个选择。

<!-- entry limitations-scope 3500 -->
- HS473 的归约是类型与条件一级的，不含任何执行：`one` 的六个参数还要由 HF 的执行填出来，而且值类型要先换掉——HS-V-A 的 `HSProjConn.conn_projection` 产出的观察以 `Spec.request` 为值、以区间为响应，不能直接填进 `one`。请求侧的映射由 HS474 给出，响应侧的 `RResp5.rview` 还没有（HS475）。

<!-- entry limitations-scope 3499 -->
- F208 在连接一级尚未消除：`HSProjConn.conn_projection` 仍然以 HS459 `HSProjIg.gtexts_ig` 存在量化出来的表为输入，并用 `HSProjConn.ic_of` 从它造出读取侧的表。HS471–HS472 已经在每个已完成的组上把两侧的表各自独立产生并证明相等（`ev_meets_ig`），但把连接一级的观察重建在 `HSProjRead.ic_ev` 与 `ig_of` 之上还没有做（HS473）；在那之前，连接一级定理的读取侧仍然不是由客户端的事件产生的。

<!-- entry limitations-scope 3498 -->
- 两侧观察的相等在 HS470 只证到「存在一种切分」（`ic_meets_group`）；HS471 的 `chunks_unique` 已经把它收紧为唯一，HS472 据此在每个已完成的组上给出两侧区间表相等。遗留的是连接一级，见下一条。

<!-- entry limitations-scope 3497 -->
- HS-V-B 的请求一致性带一个显式前提：被比较的字段值与 Trailer 值对 `SpRun.sq` 已是正规形（`QN`）。HF 自己的保证 `SpRun.req_sim` 只把值等同到 SP 连续串，HCC v1 则逐字节比较，差额有模型见证（`sim_not_qok`、`sim_not_qt`）。这段差额在 HF 的执行上是否可达尚未回答（OPEN）；按冻结时保留的规矩，`¬Safe` 不蕴含 `Viol`，所以它不是 HTTP Desync 的断言。

<!-- entry architecture-relations 7060 -->
| RFC 读方关系 `Allowed` + RFC 写方 → SD 1.0 边界（HS-I） | 已证（H1-v2 域）：`HSDomain.allowed_on_write`、`HSDomain.pi_boundary`、`HSMain.hs_h1_reduction`、`HSSend.rfc_sends_selfdelim`、`HSSend.hs_h1v2_no` | `theories/HSDomain.v`、`theories/HSMain.v`、`theories/HSSend.v` | MUST 级读方（HS-O2）、文法与 RFC ABNF 的对应（HS-O6）、执行步骤（HS-O3） |
| RFC 文法（字节层规范发送方与接收方义务）→ SD 1.0 边界（HS-II-B） | 已证（H1-v3 域）：`HSSpec.spec_sends_covered`、`HSSpec.spec_end_framed`、`HSSpec.spec_end`、`HSSpec.hs_reduction_reader`、`HSSpec.hs_h1v3_no` | `theories/HSSpec.v` | 文法与 RFC ABNF 的对应（HS-O6） |
| 字节层接收方义务 ⇄ RFC 读方关系 `Allowed`（HS-II-C） | 已证（合规域）：`HSRecv.frames_end`、`HSRecv.frames_on_iff`、`HSRecv.be_spec_frames`、`HSRecv.hs_h1v4_no` | `theories/HSRecv.v` | 执行步骤（HS-O3）、带状态读方与 π（HS-O5） |
| 分帧义务 + 流式接受稳定性 → 执行级 SD 1.0 边界（HS-III-A） | 已证（H1-v5 执行域）：`HSExec.x_boundary`、`HSExec.xpi_boundary`、`HSExec.hs_h1v5_no`、`HSExec.xreader_needs_prefix_stable` | `theories/HSExec.v` | 响应方向与 Expect（HS-O3 余项）、带状态读方（HS-O11）、关闭与写入竞争（HS-O12） |
| RFC 完整性义务 → 执行级 SD 1.0 边界（HS-III-B） | 已证（H1-v6 执行域，接收方可带状态、可非确定）：`HSLife.frames_prefix_unique`、`HSLife.y_boundary`、`HSLife.hs_h1v6_no`、`HSLife.x_in_h1v6` | `theories/HSLife.v` | 完整性义务的条文对应（HS-O10）、响应方向与交付（HS-O3 余项、HS-O12） |
| 形式化 RFC 接收方族 → 执行级 SD 1.0 边界，无附加安全条件（HS-IV-A） | 已证（冻结协议域 `ProtoExec`，定义锁在 HS-Proto v1.0 清单里）：`HSProto.proto_framing`、`HSProto.proto_in_h1v8`、`HSProto.hs_proto_no`、`HSProto.hs_proto_nonvacuous`；反面：`HSProto.proto_model_permits_violation` | `theories/HSProto.v`、`scripts/hs-freeze.py` | 接收方族的覆盖性（HS-O9）、解析函数族与规范关系的关系（HS-O16）、消费语义的覆盖性（HS-O15）、生命周期覆盖（HS-O3、HS-O12 余项）；域扩大后是否仍无附加安全条件未证 |
| 协议关系 + 头部标记 + 放弃未消费字节 + 提交侧守卫 → 执行级 SD 1.0 边界（HS-IV-C2） | 已证（`KeepExec true`）：`HSKeep.k_stage`、`HSKeep.k_head_arrival`、`HSKeep.k_boundary`、`HSKeep.kreach_erase`、`HSKeep.hs_keep_no`、`HSKeep.hs_keep_nonvacuous`；忠实观察下同样成立：`HSObs.opi_boundary_strict`、`HSObs.hs_keep_no_faithful` | `theories/HSKeep.v`、`theories/HSObs.v` | 守卫与 RFC 9112 §9.3 的对应（HS-O18）、响应内容、Expect 语义（HS-O19）、关闭与写入竞争、CONNECT 与升级（HS-IV-C3） |
| 同一个域去掉守卫 → **H1 观察下存在违反见证**（HS-IV-C2，登记为 `MODEL_OBSERVATION_VIOLATION`） | 已证（`KeepExec false`）：`HSKeep.ks_bad_reach`、`HSKeep.kpi_bad_violates`、`HSKeep.hs_keep_yes`、`HSKeep.ks_bad_not_strict`、`HSKeep.hs_keep_guard_separation`；审计：见证在执行自身的足迹下结构完好（`HSObs.opi_bad_sound`、`HSObs.keep_yes_observation_artifact`、`HSObs.skip_unclaimed`） | `theories/HSKeep.v`、`theories/HSObs.v` | 该违反的协议解释（HS-O18、HS-O20）；放宽域里是否存在在忠实观察下也不安全的执行（HS-O21）；最弱前提未研究 |
| H1 观察映射的忠实性（HS-IV-C2-R） | 已证：忠实的充分条件是每次提交从上一条终点开始（`HSObs.Contiguous`、`HSObs.opi_kpi_of_contiguous`），严格域满足（`HSObs.o_starts_strict`、`HSObs.o_contiguous_strict`），精化域与原域双向对应（`HSObs.oreach_kreach`、`HSObs.kreach_oreach`），头部标记一字节即可落下（`HSObs.k_head_one_byte`） | `theories/HSObs.v` | 必要方向只有见证、没有一般证明；HS-O17b、HS-O17c；SD 1.0 的 H1 实例化方式是否要改 |
| 协议关系 + 响应事件 → 执行级 SD 1.0 边界，无附加安全条件（HS-IV-C1） | 已证（生命周期域 `LifeExec`：临时响应、最终响应及其顺序约束，请求方向语义不变）：`HSResp.l_resp_ord`、`HSResp.l_final_before_commit`、`HSResp.l_final_after_read`、`HSResp.l_committed_consumed`、`HSResp.l_close_available`、`HSResp.l_boundary`、`HSResp.hs_resp_no`、`HSResp.hs_resp_nonvacuous`；与 HS-IV-B 的对应与观察集合相等：`HSResp.rreach_to_lreach`、`HSResp.lreach_to_rreach`、`HSResp.lpi_resp_blind`、`HSResp.life_rel_same_obs` | `theories/HSResp.v` | 响应内容、由响应触发的请求处理状态变化、连接复用决策事件与 §9.3 义务（HS-O18）、Expect／100-continue、请求提前终止、关闭与写入竞争、CONNECT 与升级（HS-O3、HS-O12 余项，HS-IV-C2）；被答复请求是否已开始到达（HS-O17） |
| 形式化协议关系 `Spec.Req` → 执行级 SD 1.0 边界，无附加安全条件（HS-IV-B） | 已证（关系域 `RelExec`，接收方可非确定、可每次换 profile）：`HSRel.rel_of_iff`、`HSRel.rel_rfc_iff`、`HSRel.rel_rfc_unique`、`HSRel.rel_rfc_boundary`、`HSRel.hs_rel_no`、`HSRel.hs_rel_nonvacuous`；与冻结域的对应：`HSRel.proto_exec_in_rel`、`HSRel.rel_in_proto`、`HSRel.robs_rexec_of`；反面：`HSRel.rel_model_permits_violation` | `theories/HSRel.v` | 生命周期覆盖（HS-O3、HS-O12 余项）、`Spec.Profile` 是否穷尽 RFC 容错许可（HS-O9 收窄后）、字段值与 close 标志的对应（HS-O16a） |
| 分帧义务 → 逻辑消费边界与执行级 SD 1.0 边界（HS-III-D） | 已证（H1-v8 执行域，含任意预读）：`HSCons.framing_gives_obligations`、`HSCons.c_boundary`、`HSCons.c_consumed_exact`、`HSCons.c_reuse_body_read`、`HSCons.hs_h1v8_no` | `theories/HSCons.v` | 实现的逻辑消费是否由其分帧判定决定（HS-O15）、与物理读指针的对应（HS-O14）、响应方向与关闭竞争（HS-O3 余项、HS-O12 余项） |
| 请求归属义务 + 逻辑消费义务 → 执行级 SD 1.0 边界（HS-III-C） | 已证（H1-v7 与更宽的 H1-v7On 执行域，含交付延迟与中止）：`HSConn.claims_commits_complete_on`、`HSConn.z_boundary_on`、`HSConn.z_consumed_exact`、`HSConn.hs_h1v7_on_no`、`HSConn.hs_h1v7_no`；反面：`HSConn.claim_without_consume_violates` | `theories/HSConn.v` | 消费义务两个方向的规范依据（HS-O10b、HS-O10c）、逻辑消费与物理读取的对应（HS-O14）、响应方向与关闭竞争（HS-O3 余项、HS-O12 余项） |

<!-- entry architecture-relations 7070 -->
| 形式化解析语义 → 执行域中的请求头部与请求身份（HS-IV-C3-A） | 已证：头部完成的定义与可判定对应物（`HSHead.HeadFull`、`HSHead.head_end`、`HSHead.head_end_sound`、`HSHead.head_end_some`）、追加单调性（`HSHead.head_at_app`）、唯一性与跨 profile 不变性（`HSHead.head_at_unique`、`HSHead.head_det`）、完整请求的方法与目标由头部给出（`HSHead.req_head`）、协议关系承认的提交必已含完整头部（`HSHead.rel_rfc_head`） | `theories/HSHead.v` | 正文方向（分块扩展、trailer）在执行域里仍只是字节数；HS-O17c 在一般执行域仍 OPEN |
| 协议关系 + 规范生命周期 → 执行级 SD 1.0 边界，无附加安全条件（HS-IV-C3-A） | 已证（规范生命周期域 `HSHead.NormExec`：头部完成事件、响应与对应请求的关联、100-continue、正常终止）：`HSHead.n_inv`、`HSHead.n_resp_head`、`HSHead.n_heads_sound`、`HSHead.n_contiguous`、`HSHead.npi_faithful`、`HSHead.n_boundary`、`HSHead.hs_norm_no`、`HSHead.hs_norm_nonvacuous`；与 HS-IV-B 的互相嵌入与观察相等：`HSHead.rreach_to_nreach`、`HSHead.rreach_to_nreach_obs`、`HSHead.nreach_erase` | `theories/HSHead.v` | 响应方向比 HS-IV-C1／C2 窄（HS-O23）；正常终止无义务且刻画只覆盖已登记请求（HS-O25）、100-continue 无活性且发送方义务未覆盖（HS-O19）；CONNECT、升级与内部并行处理（HS-O24） |

<!-- entry architecture-relations 7080 -->
| RFC 9110 10.1.1 发送方部分义务 → 发送方类的强化（HS-IV-C3-B） | 已证：部分义务写在协议关系上（`HSObl.ExpectSendOk`）、两条见证的分类（`HSObl.msg_exp_breaks_expect_obligation`、`HSObl.msg_exp_c_meets_expect_obligation`）、`SpecSends` 的严格更弱（`HSObl.spec_sends_expect_stronger`）、符合规范的生命周期见证（`HSObl.hs_expect_lifecycle_conforming`）、强化域上的 NO（`HSObl.hs_norm_expect_no`） | `theories/HSObl.v` | expectation 列表语义未覆盖（`HSObl.expects_continue_list_gap`）、客户端发送时序义务未表示、活性义务（HS-O19）；完整发送方义务交 HF |
| 消费光标性质 ⇄ 执行域的约束（HS-IV-C3-B） | 已证：光标性质（`HSObl.NoGapConsume`）、规范域满足它（`HSObl.norm_no_gap`）、带守卫域里等价于没放弃过字节（`HSObl.keep_no_gap_iff`）、**H1 观察下它不蕴涵安全**（`HSObl.no_gap_not_sufficient_h1`）、无守卫域里「从未放弃过字节」即安全（`HSObl.keep_noskip_safe`、`HSObl.hs_obl_no`）且该限制严格更强（`HSObl.noskip_strictly_stronger`）、规范域嵌入 `k_skip = 0` 的 C2 域且观察相等（`HSObl.nreach_to_kreach`） | `theories/HSObl.v` | RFC 9112 9.3 本身未形式化，正式语义待 HF（HS-O18）；忠实观察下的充分性与必要性（HS-O21）；`KS_abandon` 的规范对应（HS-O20） |

<!-- entry architecture-relations 7090 -->

| HF 的 Expect 列表读法 ⇄ HS 的整值读法（HS-IV-C3-C） | 已证：整值蕴涵列表（`HSBridge.expects_continue_list`）、反向不成立（`HSBridge.expects_continue_list_strict`）、按列表读法的发送方义务严格更强（`HSBridge.expect_send_ok_l_stronger`）、两条见证分类不变（`HSBridge.msg_exp_breaks_expect_obligation_l`、`HSBridge.msg_exp_c_meets_expect_obligation_l`）、强化域上 NO 的继承（`HSBridge.hs_norm_expect_l_no`） | `theories/HSBridge.v` | §10.1.1 的发送时序义务与内容存在性对应（HS-D2、HS-O19） |
| HS 的观察 ⇄ SD-II 的联合安全性质（HS-IV-C3-C） | 已证：规范域的观察对响应方向完全盲（`HSBridge.npi_response_blind`） | `theories/HSBridge.v` | 带响应字节的执行语义（HS-D5）、写方类的对应（HS-D6），与 SD-II-D 的 U8 同一件事 |

<!-- entry architecture-relations 7091 -->

| HF 的客户端字节刻画 ⇄ HS 的发送方类（HS-IV-D） | 已证：该刻画上的 NO（`HSOct.hs_octet_no`）、HS 严格写方类落在其中（`HSOct.xw_octets`）、前缀自由（`HSOct.octet_one_cut`）、与 H1-v2 两向不可比（`HSOct.h1v2_not_octets`、`HSOct.octets_not_h1v2`）、不包含在规范发送方域里（`HSOct.octets_not_spec_sends`） | `theories/HSOct.v` | `SpecSends ⊆ OctetSender`（HS-O26，需要语法反演）、接收方条件与 `HFServerRead.ServerSays` 的比较（HS-O27）、从 `HFDuplex.Trip` 提取（HS-D6d） |

<!-- entry architecture-relations 7092 -->

| HF 的单次交换执行关系 ⇄ HS 的安全定理（HS-IV-E） | 已证：`Trip` 的客户端字节与字节发送方类等价（`HSTrip.trip_sent_iff`）、`ServerSays` 的读是 HS 允许的接受（`HSTrip.server_says_allowed`、`HSTrip.server_backed_compliant`）、单次交换的消费边界（`HSTrip.trip_cut_exact`、`HSTrip.trip_boundary`）、前提只含协议线关系的 NO（`HSTrip.hs_hf_no`） | `theories/HSTrip.v` | 多次交换组成连接的执行（HS-O30，等 HF-III-C）、反方向的接收方比较（HS-O31）、响应方向（HS-O33） |

<!-- entry architecture-relations 7093 -->

| HF 的连接执行 ⇄ SD 1.0 载体（HS-IV-F） | 已证：两端各自的字节区间（`HSJoint.WriteSpan`、`HSJoint.ReadSpan`）与它们相等（`HSJoint.conn_span_match`）、两端实际区间等于规范读方算出的切点（`HSJoint.conn_write_at`、`HSJoint.conn_read_at`）、运行的观察满足 `StructIntegrity` 与 `Exclusive`（`HSJoint.conn_obs_si`）、以 `JRun` 为唯一前提的 NO（`HSJoint.hs_conn_no`）与两条流水线请求的非空见证（`HSJoint.hs_conn_nonvacuous`） | `theories/HSJoint.v` | 响应方向（HS-O37）、拒绝消耗字节的记账（HS-O34）、代理改写（HS-O35）、多连接（HS-O36） |

<!-- entry architecture-relations 7094 -->

| HF 的连接执行 ⇄ 响应归属（HS-IV-G） | 已证：两端响应记录从运行取出（`HSAnswer.conn_said`、`conn_reply`、`conn_got`）、与请求观察互不依赖的归属表示（`HSAnswer.RespAttrib`、`resp_attrib_octet_blind`）、上游两前提下成立（`HSAnswer.resp_attrib_steady`）、无拒绝运行上 `Steady` 与 `Framings` 都是定理（`HSAnswer.jrun_steady`、`framings_no_refusal`）因而只凭 `JRun` 成立（`HSAnswer.jrun_attrib`） | `theories/HSAnswer.v` | 含拒绝的运行此后有了判定（`HSIdle.should_head_desync`：`Framings` 失效且归属失败，HS-O38 闭合；HS-O39a／HS-O39b 在 HS-IV-H 已闭合）、响应组字节区间的接入（HS-O40，上游已有 `HFMulti.group_interval`）、三个前提的必要性（HS-O41） |

<!-- entry architecture-relations 7095 -->

| HF 的拒绝路径 ⇄ 两个前提（HS-IV-H） | 已证：拒绝记录的来源与消费范围（`HSRefuse.refused_source`、`refused_span`）、记录方法与客户端请求的对应（`HSRefuse.conn_refused_method`）、`Framings` 由运行与 `HeadKnown` 推出（`HSRefuse.conn_framings`）、日志长度界 `+1` 且紧（`HSRefuse.conn_log_bound`、`log_can_pass_sent`）、可达运行上 `HeadKnown ⟺ Framings`（`HSRefuse.head_known_iff`）、`Steady` 数量界在可达运行上被超出（`HSRefuse.done_can_pass_sent`，只决定未写出）、同一见证上归属仍成立（`HSRefuse.resp_integrity_without_steady`，空真）、偏差只在最后一条拒绝上（`HSRefuse.conn_log_extra`） | `theories/HSRefuse.v` | `RespAttrib` 在非 `Steady` 运行上是否失效（HS-O42）、HEAD 盲拒是否可达（HS-O43）、传输与错误语义三项（HS-O44a–c，交还 HF）、三种意义下的必要性（HS-O41a–c） |

<!-- entry architecture-relations 7096 -->

| HF 的响应组区间 ⇄ 字节级对应（HS-IV-I） | 已证：区间上两端字节一致（`HSSpan.span_at_bytes`、`resp_span_agree`）、后续步骤与关闭不移动区间（`HSSpan.resp_span_fixed`，用 `HFMulti.gtexts_unique`、`wrote_unique`）、`Steady` 的三条充分条件（`HSAnswer.jrun_steady`、`HSSpan.jrun_steady_if`、`jrun_steady_reading`）、记录级与字节级汇总（`HSSpan.hs_conn_span`） | `theories/HSSpan.v` | 组内单条响应的区间与解析一侧的对接（HS-O40）、响应方向的 SD 1.0 字节载体（HS-O45） |

<!-- entry architecture-relations 7097 -->

| HF 的响应组区间 ⇄ 客户端记录（HS-IV-J） | 已证：严格归属命题的固定与两类运行上的判定（`HSParse.StrictAttrib`、`HSParse.conn_got_request`、`HSParse.strict_attrib_iff`、`HSParse.strict_attrib_head`、`HSParse.strict_attrib_no_refusal`）、字节区间与客户端记录在同一响应组上的对接（`HSParse.resp_span_parsed`）、五阶段分开（`HSParse.resp_five_stages`）、安全命题与严格归属并排（`HSParse.hs_conn_strict`） | `theories/HSParse.v` | 客户端对区间的解析结果是否等于该请求名下的记录（HS-O48）、允许连接级例外的归属命题（HS-O47）、与 SD-II `R1p_resp` 的对接（HS-O49） |

<!-- entry architecture-relations 7098 -->

| HF 的客户端读取语义 ⇄ 响应组区间（HS-IV-K） | 已证：区间带 `Wrote` 见证（`HSRead.resp_span_wrote`）、区间解析回该组且消费到末尾（`HSRead.span_answers`、`HSRead.span_consumed`）、存在原样记下的运行（`HSRead.span_records`、`HSRead.span_got_exact`，经 `HFClientConn.answers_run`）、解析确定性（`HSRead.answers_one`，经 `Response.exchange_unique`）、临时响应见证（`HSRead.span_group_interim`）、`SentAs` 与相等的差距（`HSRead.sent_as_not_eq`） | `theories/HSRead.v` | 运行 → `Answers` 方向的引理（HS-O50）、任意运行上的实际记录（HS-O48b） |

<!-- entry architecture-relations 7099 -->

| HF 的客户端读取语义 ⇄ 流水线与运行步骤（HS-IV-L A 组） | 已证：队首请求的组解析，允许任意长的等待队列尾（`HSPipe.wrote_all_wait`）与运行（`HSPipe.span_records_wait`、`span_got_exact_wait`）、三种收尾（`HSPipe.span_end_cases`）、组前端读不成别的响应（`HSPipe.group_first`、`group_step_first`）、组内 `K_skip` 不可达（`HSPipe.group_no_skip`）、`HSPipe.answers_keeps`、`HSPipe.answers_compose` | `theories/HSPipe.v` | HS232 的运行归纳（HS-O50）、HS-O48b-1、B 组的连接级记录 |

<!-- entry architecture-relations 7100 -->

| HF 的客户端运行 ⇄ 一个响应组的归属（HS-IV-L B 组） | 已证：不变量 `HSTrack.GroupAt`、沿运行的归纳 `HSTrack.group_run`，以及三条判定 `HSTrack.group_run_passed`（走到下一条请求后记录就是整组）、`HSTrack.group_run_exact`、`HSTrack.group_run_bound`；中间状态无附加前提 | `theories/HSTrack.v` | 整条流水线的串接、`d = true` 的组、HS-O48b-2、HS-O50 反向接回 `HFAssoc.Answers` |

<!-- entry architecture-relations 7101 -->

| HF 的客户端运行 ⇄ 整条流水线的响应归属（HS-IV-L C 组） | 已证：序号单调与旧记录不变（`HSChain.owner_mono`、`HSChain.got_keeps`）、交接状态（`HSChain.group_hand`）、沿流水线迭代（`HSChain.groups_run`，不变量 `HSChain.ChainAt`，序列 `HSChain.WroteSeq`） | `theories/HSChain.v` | 字节分批到达时的等待、HS-O48b-2、记录到 `s_said` 的对应 |

<!-- entry architecture-relations 7102 -->

| HF 的连接级响应（HS-O44c）⇄ 响应归属的三条命题（HS233–HS240） | 已证：数量界（`HSAttrib.log_bounds`）、序号有记录（`HSAttrib.resp_read_entry`）、`RequestAttrib`＝NO（`HSAttrib.request_attrib_fails`）与其正面条件（`HSAttrib.request_attrib_no_refusal`）、`ExceptionAttrib`＝YES（`HSAttrib.exception_attrib_head`、`HSAttrib.exception_attrib_no_refusal`）、`HSAttrib.jrun_not_steady`、`HSAttrib.idle_no_smuggling`、三条并列公布（`HSAttrib.hs_attrib_three`） | `theories/HSAttrib.v` | SD-II 一侧的判定（HS-O49）、接到 `s_said` 的加强版记录不变量、HS-O48b-2 |

<!-- entry architecture-relations 7103 -->

| HF 的读取见证（`read_case`、`front_read`）⇄ 按序号的记录对应（HS248–HS250） | 已证：`reads` 向后继承（`HSGot.reads_back`、`HSGot.reads_run`）、关系抽参数的不变量（`HSGot.GIR`、`HSGot.steady_siminv`）、逐条 `rsp_sim`（`HSGot.steady_said_sim`）、归属升级（`HSGot.SimAttrib`、`HSGot.SimExact`、`HSGot.RequestSim`） | `theories/HSGot.v` | `ByClose` 那一支的正文一致性与 `s_left`、`reads` 的必要性、HS-O48b-2 |

<!-- entry architecture-relations 7104 -->

| `HFMulti.Steady` 的沿途数量界 ⇄ 归属命题的前提（HS269–HS272） | 已证：请求级记录由 `HFMulti.conn_asked` 直接给出所需事实（`HSFree.asked_has_request`）、连接级记录的序号被钉在客户端请求数上（`HSFree.answer_has_request`）、该序号不会被检验（`HSFree.crossing_index_not_read`） | `theories/HSFree.v` | HS273：让 `HFMulti.Ahead`／`HFMulti.GI` 容纳没有请求的那个序号 |

<!-- entry architecture-relations 7105 -->

| `HFMulti.final_case` 的两支定界划分 ⇄ 末条响应的记录（HS260、HS261） | 已证：左支不约束客户端如何收尾，排除右支只需 `HSGot.opens`（`HSGot.sim_client_step_open`、`HSGot.steady_siminv_open`），协议切换收尾进入结论 | `theories/HSGot.v` | HS262 的运行级前提、`ByClose` 一支（HF-III-H3） |

<!-- entry architecture-relations 7106 -->

| `HFMulti.conn_log_split` 的 `l ++ o` 分解 ⇄ `HFMulti.Steady` 的那个界（HS274 的第一步） | 已证：界只有在服务器**回答了**连接级记录时才被破坏，条件弱化为 `HSFree.IdleUnanswered`（`HSFree.jrun_steady_idle_unanswered`） | `theories/HSFree.v` | HS274 本身的判定 |

<!-- entry architecture-relations 7107 -->

| `HFOctets.ByClose` 的定界方式 ⇄ 客户端是否收到结束（HS-F126） | 已证：以连接关闭定界的读取必有 `EFin`（`HSGot.byclose_read_fin`），于是 `HSGot.live` 够用，`HSGot.steady_sim_head_unclosed` 覆盖一部分正常定界的关闭运行 | `theories/HSGot.v` | 客户端已收到结束又关闭的那一段 |

<!-- entry architecture-relations 7108 -->

| 连接自己那条 408 的序号 ⇄ 客户端的 owner（HS273a） | 已证：`HSIdle.MInvX` 是 `HFMulti.MInv` 的推广，容纳该记录越过请求数的状态；客户端各步的归类与 `K_start` 的闭合（`HSIdle.crossing_ahead`） | `theories/HSIdle.v` | `HSIdle.StaleAhead`；`HFMulti.Later` 的推广 |

<!-- entry architecture-relations 7109 -->

| `HFAssoc.Unowned` 的三支 ⇄ 写出的一组没有空白前缀（HS273c 的第一半） | 已证：遵守 `Should` 的客户端取不走那条 408（`HSIdle.unowned_blank_nil`），客户端每一步都保持 `HSIdle.MInvX0`（`HSIdle.client_step_x0`） | `theories/HSIdle.v` | 宽松客户端那一半的判定 |

<!-- entry architecture-relations 7110 -->

| 连接级 408 的正文 ⇄ 客户端的响应归属（HS274） | 已证为 **NO**：`HSIdle.head_known_not_attrib`——不遵守 `Should` 的客户端丢掉那条 408 的头部、在同一序号登记请求、再把正文读成自己的响应；同一条运行由 `HSGot.steady_sim_attrib_live` 的逆否不满足 `HFMulti.Steady` | `theories/HSIdle.v` | 收紧版（加 `obeys … Should`）的判定 |

<!-- entry architecture-relations 7111 -->

| 前方的组链 ⇄ 连接自己那条记录（HS273b 的另一半） | 已证：`HSIdle.LaterX` 是 `HFMulti.Later` 的推广（`HSIdle.later_laterX`），末项可以是连接级记录；服务器走进交叉状态的那一步在流水线情形下闭合（`HSIdle.ahead_snoc_idle`、`HSIdle.minv_answer_idle`） | `theories/HSIdle.v` | 客户端一侧对 `HSIdle.AheadI` 的保持；从运行推出写方已结束 |

<!-- entry architecture-relations 7112 -->

| 客户端的 SHOULD 级取舍 ⇄ 响应归属（HS273d） | 已证为 **YES**：`HSIdle.strict_attrib_should`——客户端遵守 `Should` 时归属不需要任何数量条件；两侧的保持是 `HSIdle.client_step_x1` 与 `HSIdle.server_step_free`，后者把「写方已结束」从前提变成由运行推出 | `theories/HSIdle.v` | 响应语义一致（`HSGot.SimExact`）那一层 |

<!-- entry architecture-relations 7113 -->

| 响应的来源 ⇄ 归属的依据（HS-O51） | **登记的义务**：四类来源（`Took`、`Refused`、`Idled`、提前响应）中第四类在 `s_log` 里没有条目，必须另给独立身份；本轮以 HF 的 `NoPre` 为前提接受 | `theories/HSIdle.v`、HF 的 `s_pre`／`vgroups`／`vdone` | 按 `vgroups` 重写来源依据；提前响应的请求实例标识（与 HF-F97 的 `AnsweredFor` 是同一缺口的两端） |

<!-- entry architecture-relations 7114 -->

| 响应的分帧依据 ⇄ 响应的定界依据（HS291） | 已证为 **NO**：`HSIdle.should_head_desync`——服务器在还不知道方法时按带正文的方法分帧（`Refused 414` ＋ `HSIdle.answers_pre2`），客户端按自己请求的 `HEAD` 定界（`Response.no_body`），同一条连接上两种依据取自不同来源，错位可达 | `theories/HSIdle.v` | 比整个 `Should` 配置更局部的充分条件（HS292、HS303–HS310），`HeadKnown` 是否最弱，以及 414 提前拒绝的规范依据（HS-O51，交 HF） |

<!-- entry architecture-relations 7115 -->

| 客户端的合规等级 ⇄ 不变量的保持（HS292） | 已证：整段归纳只有 `K_extra` 一支用到 `obeys … Should`，换成一步的禁令后结论不变（`HSIdle.client_step_nodrift`、`HSIdle.strict_attrib_nodrift`），且新条件涵盖旧条件（`HSIdle.should_jrund`）并严格更弱（`HSIdle.nodrift_not_should`） | `theories/HSIdle.v` | `~ Drifts` 是否最弱；`KStep` 若新增构造子要重查足迹 |

<!-- entry architecture-relations 7116 -->

| 两项局部义务 ⇄ 响应归属（HS303–HS308） | 已证：客户端义务写成只看连接状态的 `HSIdle.Keeps`（服务器的每一步自动满足，`HSIdle.keeps_refl`），服务器义务写成正文规则的一致性 `HSIdle.BodyAgrees` 并与 `HFMulti.Framings` 等价（`HSIdle.framings_body_rule`），两项联合推出严格归属且前提无合规等级（`HSIdle.local_obligations_strict`、`local_obligations_sim`、`local_obligations_exception`），两侧都在 `Must` 级时仍成立（`HSIdle.local_obligations_not_should`），各自单独不够且互不蕴涵（`HSIdle.keeps_not_enough`、`HSIdle.body_rule_not_enough`） | `theories/HSIdle.v` | 各自是否最弱；是否存在同时蕴涵两者的统一不变量；HS-O51 的裁决如何改变满足 `BodyAgrees` 的执行域 |

<!-- entry architecture-relations 7117 -->

| HF 的规范条件 ⇄ 响应归属（HS309–HS310） | 已证：把 `HFLimits.LimitsOk` 与 `RefusalStep` 绑在实际联合运行走过的服务器状态上（`HSLimit.JPathD`、`jpathd_rfc`），限额拒绝的分帧方法等于客户端在该序号上发出的方法（`HSLimit.path_limit_method`），由此合成严格归属（`HSLimit.path_strict_limits`）；但两条条件**单独**都不够——新执行域上 HS291（`HSLimit.rfc_head_desync`，408 见证）与 HS274（`HSLimit.head_known_rfc`，按只保留服务器侧条件的 `HSLimit.JPath` 陈述，`jpathd_jpath` 保证覆盖无漂移的运行）重判仍为 NO，核心推论 `HSLimit.rfc_not_body`：修正后的协议语义本身推不出跨端分帧一致性 | `theories/HSLimit.v` | 方法未定时拒绝的分帧依据（HF-O51d）；连接自身的 `Idled` 记录（该前提的必要性 OPEN）；`CloseOn408` 一并要求后是否足够，以及它算不算标准自身的义务（HS323） |

<!-- entry architecture-relations 7118 -->

| 关闭策略 ⇄ 响应归属（HS311–HS325） | 已证：条件作参数的统一路径关系（`HSClose.JPathG` 与 `jpathg_jpathd`／`jpathg_jpath` 双向实例）；`HFLimits.CloseOn408` 的效果链——读取停下后日志冻结（`halted_step`、`halted_run`）⟹ 408 永为最后一条 ⟹ 答复组必须结束连接（`answer_due_closes`、`close408_group_closes`）⟹ `Should` 级服务器声明 close（`HFDuplex.Told`）⟹ 客户端不再归档任何响应（`close_stops_filing`）；连接自身记录不需额外策略即结束连接（`idle_answer_closes`，服务器 `Should` 仍是前提），但落在 HEAD 序号上必然破坏跨端分帧条件（`idle_head_breaks`、`idle_premise_needed`）；对客户端无要求的那一档判定为 NO（`jpathg_add_close`、`close_policy_free_client`、`close_policy_not_strict`）；拒绝的分类已排除两支并定出两支待办（`prefix_not_hopeless`、`prefix_not_bad_line`、`prefix_refusal_cases`、`refusal_open_cases`） | `theories/HSClose.v` | 加「客户端不漂移」的两档是否足够（OPEN）；跨端关闭声明保持（`CloseKept`，未证）；411 与空 Host 400 两支拒绝的分类；规范应否允许该情形（HS323 交 HF）；不带 `Framings` 前提的归属归纳 |

<!-- entry architecture-graph 2500 -->
    HS["HTTP 标准安全性 HS<br/>H_RFC、π、HSYes/HSNo"] -->|已证：hs_h1v2_no（H1-v2 域）、hs_h1_reduction| H
    A -->|复用：Allowed、req_unique、qser_roundtrip| HS

<!-- entry guide-paths 8400 -->

### HTTP 标准安全性 HS

<!-- entry guide-paths 8410 -->

1. [`hs-v1.md`](hs-v1.md)：HS-I 报告。第 0 节是结论，第 4 节是合规执行的定义与四类条件的区分，第 9 节是剩余义务，第 10 节回答每轮的三个问题。定理从 `theories/HSDomain.v` 的 `WriterCompliant`、`ReaderCompliant`、`pi` 读起，再读 `theories/HSMain.v` 的 `HSNo`、`hs_h1_no` 与 `hs_h1_reduction`。
2. [`hs-ii-a-v1.md`](hs-ii-a-v1.md)：HS-II-A 报告。第 1 节是 RFC 9112 发送方覆盖清单，第 3 节是 `RfcSends` 的四类条件，第 9 节是剩余义务。定理从 `theories/HSSend.v` 的 `RfcSends`、`selfdelim_of_req`、`hs_h1v2_no` 读起。
3. [`hs-ii-b-v1.md`](hs-ii-b-v1.md)：HS-II-B 报告。第 2 节是 `theories/Grammar.v` 对 RFC ABNF 的逐条审计，第 4、6 节是字节层的规范发送方与接收方义务，第 9 节是剩余义务与可信假设清单。定理从 `theories/HSSpec.v` 的 `SpecSends`、`RfcFramesOn`、`spec_sends_covered`、`spec_end`、`hs_h1v3_no` 读起；第 12 节是交叉评审 HS-F10–F13 的整改。
4. [`hs-ii-c-v1.md`](hs-ii-c-v1.md)：HS-II-C 报告。第 1 节是边界证明实际使用的前提审计，第 3 节是义务与边界正确性的等价，第 5、6 节回答 HS-O7 与 HS-O8，第 10 节是剩余假设与交付给 TD 的理论知识，第 13 节是交叉评审 HS-F14–F17 的整改。定理从 `theories/HSRecv.v` 的 `SpecFrames`、`frames_end`、`frames_on_iff`、`be_spec_frames`、`hs_h1v4_no` 读起。
5. [`hs-iii-a-v1.md`](hs-iii-a-v1.md)：HS-III-A 报告。第 1 节是可复用执行语义的盘点，第 2 节是 RFC 关于请求生命周期与连接管理的义务清单，第 3、4 节是执行域与观察映射，第 7 节是可达状态上的边界不变量，第 8 节是条件的三层登记与 `PrefixStable` 的独立性（已证）与必要性（未证），第 11 节是剩余义务与交付给 TD 的理论知识，第 14 节是交叉评审 HS-F18–F22 的整改。定理从 `theories/HSExec.v` 的 `XStep`、`XReader`、`x_boundary`、`xpi`、`hs_h1v5_no` 读起。
6. [`hs-iii-b-v1.md`](hs-iii-b-v1.md)：HS-III-B 报告。第 1 节是 RFC 完整性与增量处理义务的形式化读法，第 2 节是三类生命周期事件，第 7 节是 `PrefixStable` 的削弱，第 8 节是只凭完整性义务得到边界保证的主结果，第 11 节是条件来源、剩余义务与交付给 TD 的理论知识，第 14 节是交叉评审 HS-F23–F27 的整改。定理从 `theories/HSLife.v` 的 `frames_prefix_unique`、`CommitsComplete`、`y_boundary`、`hs_h1v6_no`、`x_in_h1v6` 读起。
7. [`hs-iii-c-v1.md`](hs-iii-c-v1.md)：HS-III-C 报告。第 1 节是独立核对的规范义务清单，第 2 节是五件事分别表示的对照表，第 3 节是连接生命周期事件，第 5 节是消费边界与报文边界的对齐，第 7 节是两条义务推出提交义务及 (A) 单独不够的反面见证，第 10 节是条件的三层登记、剩余义务与交付给 TD 的理论知识，第 13 节是交叉评审 HS-F28–F32 的整改。定理从 `theories/HSConn.v` 的 `ClaimsComplete`、`ConsumesClaimOn`、`claims_commits_complete_on`、`z_boundary_on`、`hs_h1v7_on_no` 读起。
8. [`hs-iii-d-v1.md`](hs-iii-d-v1.md)：HS-III-D 报告，也是 HS-III 的阶段性总结。第 1 节是与逻辑消费有关的规范义务，第 2 节是四个位置，第 3 节是分帧语义对逻辑消费的定义，第 8 节是主结果，第 9 节是 H1-v8 的 NO 与预读见证，第 11 节是已证性质、规范解释与额外假设三张表。定理从 `theories/HSCons.v` 的 `cbuf`、`CStep`、`framing_gives_obligations`、`c_boundary`、`hs_h1v8_no` 读起。
9. [`hs-iv-a-v1.md`](hs-iv-a-v1.md)：HS-IV-A 报告。第 1 节是形式化协议定义的盘点，第 2 节是协议定义／解析算法／执行模型／安全假设的区分，第 3 节是冻结的执行域与量化范围，第 4 节是「定义不隐含结论」的两条证据，第 6–8 节是前提来源审计与剩余覆盖义务，第 9 节是无附加条件的安全定理（第 9.1 节区分「冻结域无附加条件」与「完整协议无附加条件」），第 11 节是三个验收问题与 HS-IV-B 计划，第 12 节是协议域的冻结登记 HS-Proto v1.0。定理从 `theories/HSProto.v` 的 `ProtoRecv`、`ProtoExec`、`proto_framing`、`hs_proto_no` 读起。
11. [`hs-iv-c1-v1.md`](hs-iv-c1-v1.md)：HS-IV-C1 报告。第 1 节是响应事件与请求身份，第 2 节是临时响应、最终响应与处理完成的区分及条款依据，第 3 节是事件顺序不变量与「答复先于提交」的见证，第 4 节是 §9.3 两支义务与 HS-F34 的对照表（含「已解决一半」说法的撤回），第 5 节是观察映射，第 6、7 节是与 HS-IV-B 的双向对应、观察集合相等与不变量迁移，第 9 节是三个二值结论、规范依据表与剩余义务，第 13 节是 HS-F46–F50 的整改表。定理从 `theories/HSResp.v` 的 `LStep`、`l_resp_ord`、`l_committed_consumed`、`hs_resp_no` 读起。
12. [`hs-iv-c2-v1.md`](hs-iv-c2-v1.md)：HS-IV-C2 报告，开头有按 HS-F51–F56 与 HS-IV-C2-R 审计修订的说明框。第 1 节是头部阶段标记与 HS-O17a，第 4 节是「放弃未消费字节」这个动作，第 5 节是那条提交侧守卫以及「这是不是把安全条件塞进域定义」的回答，第 8 节是观察的忠实性（已按审计改写），第 9 节是第四个二值结论与见证的逐步说明，第 10 节是规范依据与剩余义务，第 14 节是 HS-F51–F56 的整改表。定理从 `theories/HSKeep.v` 的 `KStep`、`k_boundary`、`hs_keep_no`、`hs_keep_yes` 读起。
13. [`hs-iv-c2-r-v1.md`](hs-iv-c2-r-v1.md)：HS-IV-C2-R 审计报告。第 0 节是修订后的对外结论，第 1 节是两个域的准确差异，第 2 节是守卫与 RFC 9112 §9.3 的对应审计（含四条撤回），第 3 节是术语与类型，第 4、5 节是 H1 观察映射的前提与忠实性的验收标准，第 6 节是头部标记与完整头部的区分，第 7 节是完整性／归属／消费，第 8 节是两侧可信假设，第 9 节是四种解释的判定与 `MODEL_OBSERVATION_VIOLATION` 的登记，第 10 节是撤回、改名与义务表。定理从 `theories/HSObs.v` 的 `ofoot`、`Contiguous`、`opi_kpi_of_contiguous`、`keep_yes_observation_artifact`、`hs_keep_no_faithful` 读起。
14. [`hs-iv-c3-a-v1.md`](hs-iv-c3-a-v1.md)：HS-IV-C3-A 报告。第 0 节是三问答复，第 1 节是请求头部完成的定义与它同已有解析器的关系，第 2 节是请求身份与头部的关系（`rel_rfc_head` 是本轮的枢纽），第 3 节是规范生命周期执行域与它的不变量，第 4 节是 Expect／100-continue 与它的字节串见证，第 5 节是正常终止，第 6 节是本域中观察忠实性的证明，第 7 节是 HS-IV-B 的互相嵌入，第 9 节是见证执行与第五个二值结论的覆盖表，第 10 节逐条对照本轮研究约束，第 11 节是未解决问题（含新增 HS-O23、HS-O24），第 12 节是距离最终目标的分解。定理从 `theories/HSHead.v` 的 `HeadFull`、`head_end`、`rel_rfc_head`、`NStep`、`n_contiguous`、`hs_norm_no`、`rreach_to_nreach` 读起。
16. [`hs-iv-c3-c-v1.md`](hs-iv-c3-c-v1.md)：HS-IV-C3-C 报告。第 0 节是四问答复，第 2 节是依赖核对与三次基线重建，**第 3 节是 HF 的 Expect 列表读法的接入与既有结论的复核**，第 4 节是 SD-II 需要 HS 提供什么，第 6 节是依赖登记 HS-D1–HS-D6，第 8 节写明本轮没有做的事。定理从 `theories/HSBridge.v` 的 `ExpectsContinueL`、`expects_continue_list`、`expect_send_ok_l_stronger`、`hs_norm_expect_l_no`、`npi_response_blind` 读起。
15. [`hs-iv-c3-b-v1.md`](hs-iv-c3-b-v1.md)：HS-IV-C3-B 报告。第 0 节是四问答复，第 1 节是 Expect 的发送方**部分**义务与它没覆盖的三处，第 2 节是符合规范的生命周期与「等待不是要求」，第 5 节是报文内部的四个位置，**第 6 节是那条光标性质，以及它的结论为什么只到 H1 观察**，第 7 节是「更强的状态限制继承安全定理」与五行登记表，第 8 节是异常终止与观察盲区，第 10 节是覆盖表，第 13 节把「域的约束有多少来自协议」分成四层。定理从 `theories/HSObl.v` 的 `ExpectSendOk`、`NoGapConsume`、`no_gap_not_sufficient_h1`、`keep_noskip_safe`、`noskip_strictly_stronger`、`hs_obl_no`、`hs_norm_expect_no` 读起。
10. [`hs-iv-b-v1.md`](hs-iv-b-v1.md)：HS-IV-B 报告。第 1 节是 `Spec.Req`、`Allowed`、`Exec.spec`、`ReqFwd.be_spec` 的准确关系，第 2 节是 soundness 与 completeness 的量化范围与前提，第 3 节是「关系允许的」与「函数选择的」的逐维对照，第 4 节是以协议关系为准入条件的执行语义，第 5 节是「定义没有预设结论」的三条证据，第 6、7 节是与冻结域的对应与关系域上的安全定理，第 8 节是第二个二值结论、HS-O16 的处理与 HS-IV-C 计划。定理从 `theories/HSRel.v` 的 `RelRfc`、`ProtoRel`、`rel_rfc_iff`、`rel_rfc_unique`、`hs_rel_no` 读起。
17. [`hs-iv-d-v1.md`](hs-iv-d-v1.md)：HS-IV-D 报告。第 0 节是四问答复，**第 1 节是本轮的九条结果与两点不要读成更强结论的说明**，第 2 节是 HF-III-A 实际交付物的核对（含 Expect 只有 417 一处），第 3 节是 HS-D1 到 HS-D6 的逐条更新，第 4 节是 SD-II 两条引理的适用范围，第 5 节写明本轮没有做的事。定理从 `theories/HSOct.v` 的 `OctetSender`、`hs_octet_no`、`xw_octets`、`octets_not_h1v2`、`octet_one_cut` 读起。
18. [`hs-iv-e-v1.md`](hs-iv-e-v1.md)：HS-IV-E 报告。第 0 节是四问答复，第 1 节是本轮八条结果的来源对照，**第 2 节写明前提里出现的是什么、不是什么（组合方式仍是 HS 的）**，第 3 节是 HS-D 登记的更新（D6d 已接入），第 4 节写明本轮没有做的事，第 5 节是 HS-O30–O33。定理从 `theories/HSTrip.v` 的 `TripSent`、`server_says_allowed`、`trip_cut_exact`、`trip_boundary`、`hs_hf_no` 读起。
19. [`hs-iv-f-v1.md`](hs-iv-f-v1.md)：HS-IV-F 报告。第 0 节是四问答复，第 1 节是本轮结果与来源对照，**第 2 节写明这一轮前提里到底有什么（没有 `gexec`、没有 `Steady`／`Framings`、没有边界假设）**，第 3 节是 HS-F81 的四条门槛登记，第 4 节是上游复用，第 5 节写明本轮没有做的事，第 6 节是 HS-O34–O37 与三条关闭。定理从 `theories/HSJoint.v` 的 `WriteSpan`、`ReadSpan`、`conn_span_match`、`ncut`、`conn_obs`、`conn_obs_si`、`hs_conn_no`、`hs_conn_final` 读起。

<!-- entry guide-paths 8420 -->

20. [`hs-iv-g-v1.md`](hs-iv-g-v1.md)：HS-IV-G 报告。第 0 节是四问答复，第 1 节是结果与来源对照，**第 5 节写明已证的充分条件与没有证的必要性（按 HS-F87、HS-F88 整改过）**，第 6.5 节逐条登记归属性质的强度边界，第 8 节是 OPEN。
21. [`hs-iv-h-v1.md`](hs-iv-h-v1.md)：HS-IV-H 报告。第 0 节是四个问题的答案，第 1 节是结果与来源对照，第 3 节是 `Framings` 的规范依据与它唯一的缺口，**第 4、5 节是两个计数界的分别判定与那条见证说明了什么、没说明什么**，第 7 节是二值结论现在的样子，第 10 节是 OPEN。

<!-- entry guide-paths 8430 -->

22. [`hs-iv-i-v1.md`](hs-iv-i-v1.md)：HS-IV-I 报告。第 1 节是本轮八项任务的完成情况，第 2、3 节是字节一致性与区间不移动的两条结论及其「要说准」，**第 4 节是 `Steady` 在 HF 响应证明里的逐条用途审查、五件事分开的判定表与三条充分条件**，第 7 节是 OPEN。

<!-- entry guide-paths 8440 -->

23. [`hs-iv-j-v1.md`](hs-iv-j-v1.md)：HS-IV-J 报告。第 1 节是八项任务的完成情况（含两项未开始、一项部分完成的说明），**第 2 节是严格归属命题的固定、「两半强度不一样」与两处不能多读**，第 3 节是区间与客户端记录的对接、三个层次的状态表及其「要说准」，第 4 节是五个阶段的判定表，第 6 节是对 SD 1.0 与 SD-II 候选性质的影响，第 8 节是 OPEN。

<!-- entry guide-paths 8450 -->

24. [`hs-iv-k-v1.md`](hs-iv-k-v1.md)：HS-IV-K 报告。第 2 节是区间里的 `Wrote` 见证，第 3 节是解析与消费偏移，**第 4 节是「存在一条运行原样记下」及其三条「要说准」**，第 6 节是解析确定性与 `SentAs` 的差距，**第 7 节是 HS-O48 的分项判定表（含 HS-O48b 的语义一致／字面相等两项）与剩余条件**，第 9 节是 OPEN。第 3 节另有消费终点的四种强度表。

<!-- entry guide-paths 8460 -->

25. [`hs-iv-l-a-v1.md`](hs-iv-l-a-v1.md)：HS-IV-L A 组报告。第 2 节是队首请求加任意等待队列尾的推广与仍在的限制，第 3 节是三种收尾，第 4 节是组前端的两条禁止，第 5 节是两条通用引理，**第 6 节是 HS232 还差什么的零件表**，第 8 节是 OPEN。

<!-- entry guide-paths 8470 -->

26. [`hs-iv-l-b-v1.md`](hs-iv-l-b-v1.md)：HS-IV-L B 组报告。第 2 节是不变量 `GroupAt` 与三个存在量词放掉了什么，第 3 节是 HS232 与三条判定的对照表，**第 4 节是十个 `KStep` 构造子逐一怎么过**，**第 5 节是前提与适用域的五条**，第 6 节是对 HS-O48b-1 的回答与仍 OPEN 的部分，第 7 节是与 HF #681 的关系。

<!-- entry guide-paths 8480 -->

27. [`hs-iv-l-c-v1.md`](hs-iv-l-c-v1.md)：HS-IV-L C 组报告。第 1 节是序号单调与旧记录不变，第 2 节是交接状态与它必须携带的三件事，第 3 节是沿流水线的迭代，**第 4 节是前提与适用域的五条（尤其是「响应字节要先到齐」）**，第 5 节是对 HS-O48b-1 与 HS-F107 的回答表。

<!-- entry guide-paths 8490 -->

28. [`hs-iv-l-o44-v1.md`](hs-iv-l-o44-v1.md)：HS-O44 接入与三条归属命题的报告。开头是三条命题、三个答案与**各自适用域**的对照表，**第 3a 节是等价性与精确的恢复条件**，第 4a 节是完全关闭后的见证，第 2 节是数量界，**第 3 节是 `RequestAttrib` 的否定见证与它的正面条件**，第 4 节是 `ExceptionAttrib` 的具名例外，第 5 节是 `StrictAttrib` 的处置，**第 6 节是对 SD 1.0 与 SD-II 的影响**，第 7 节是既有定理在新定义上的复核。

<!-- entry guide-paths 8500 -->

29. [`hs-iv-l-got-v1.md`](hs-iv-l-got-v1.md)：部分到达与记录不变量升级的报告。开头是两件事与交付表（每条带适用域），**第 1 节是见证从哪来、为什么必须带 `reads`**，第 2 节是归属跟着升级并与 `SentAs` 版本互推，**第 1a 节是 `HeadKnown` 与 `Steady` 两个前提怎么去掉的**，第 4 节把 HS257 拆成 257a／257b，**第 5 节是写准的限制（`reads` 未证必要、`ByClose` 那一支的正文一致性、HS246–HS247 暂缓）**。

<!-- entry guide-paths 8510 -->

30. [`hs-iv-m-free-v1.md`](hs-iv-m-free-v1.md)：`Steady` 实际用途的报告。**第 1 节把整条依赖归结为一句话**（依据是读 HF 的脚本），第 2 节是 `JRun` 自己就给得出那句话、以及唯一的例外在哪，**第 3 节是 HS274 的收窄与它不等于什么**，第 4 节是本批与剩下任务的状态表。

<!-- entry guide-paths 8520 -->

31. [`hs-iv-m-open-v1.md`](hs-iv-m-open-v1.md)：末条响应按定界方式重做的报告。第 1 节是 `final_case` 的两支与左支为什么不约束 `ck`，第 2 节是 `opens` 与它比 `reads` 弱在哪，第 3 节讲清楚 HS262 与 HS267 各差了什么，**第 3b 节是 HS-F126：以关闭定界的读取必有 FIN，条件弱化为 `live`**，第 4 节是与 HF 的分工。

33. [`hs-iv-m-idle-v1.md`](hs-iv-m-idle-v1.md)：HS273a 的报告。第 1 节是「为什么只差一件事」，第 2 节是不变量的三种情形与 `s_write s <> WOpen` 的来历，第 3 节是客户端各步的归类，**第 4 节把两处未覆盖的状态写成确切命题**，第 5 节是限制。

34. [`hs-iv-m-blank-v1.md`](hs-iv-m-blank-v1.md)：HS273c 第一半的报告。第 1 节是「写出的一组前面不可能有非空的空白前缀」那条链子（`pline` → 状态行非空 → `RHead` → 整组），第 2 节是收紧后的不变量与客户端每一步的保持，**第 3 节写清楚宽松客户端那一半仍未判定**。

32. [`hs-iv-m-free-v1.md`](hs-iv-m-free-v1.md) 的**补节**：`Steady` 要的条件只管已回答的那一段。先是 `IdleUnanswered` 的来历（`conn_log_split` 的 `l ++ o`），然后是它为什么不能逐条继承、靠什么继承，**最后讲准这一步没有做到什么**（状态层面与可达运行的区别、HS274 仍不是判定、`NoIdleRead` 不可能从 `JRun` 推出）。

35. [`hs-iv-m-lax-v1.md`](hs-iv-m-lax-v1.md)：HS274 判定为 NO 的报告。**第 1 节是见证本身**（两个响应的定义、九步运行逐步写出），第 2 节是这条运行落在哪里（`HeadKnown` 空成立、`Steady` 为什么不成立、执行域只差哪一件事），**第 3 节写清楚它说了什么、没说什么**，以及给安全专家的线索，第 4 节是跟着一起判定的 HS275 与 HS277，第 5 节是剩下的收紧版。

36. [`hs-iv-m-later-v1.md`](hs-iv-m-later-v1.md)：HS273b 另一半的报告。第 1 节是 `LaterX` 的终止情形与它为什么不是额外假设，**第 2 节是走进交叉状态的那一步与它和 HF 回答一步（现为 `HFMulti.server_step_q`）的对照**，第 3 节是接回不变量，第 4 节把还差的三件事写成确切命题。

37. [`hs-iv-m-should-v1.md`](hs-iv-m-should-v1.md)：HS273d 的报告，也是 HS-IV-M 的收尾。**第 1 节是不变量的四块**（链做成参数、客户端步、服务器步不带数量界、从 `GotInv` 到归属），第 2 节写清楚它说了什么、没说什么（`SentAs` 只是字节级前段，`rsp_sim` 那一层仍需 `Steady`，`RequestAttrib` 仍是 NO），**第 3 节是与 HS274 的对照表**。

38. [`hs-iv-m-src-v1.md`](hs-iv-m-src-v1.md)：HS-O51 的登记，没有机证内容。第 1 节是四类来源的表，**第 2 节是「为什么序号这套依据在 HF-R4 之后不够用」**，第 3 节是接下来的三步，第 4 节写清楚这次没有做什么。

39. [`hs-iv-n-head-v1.md`](hs-iv-n-head-v1.md)：HS291 判定为 NO 的报告。第 1 节是十步运行逐步写出，并把「服务器收到的字节／客户端已写出的请求／已登记但未写出的请求」三者分开，**第 2 节是「客户端哪一步都没有越界」的逐条对照**并列出 HS274 与 HS291 两类失效来源的分类表，第 3 节是 414 提前拒绝的规范依据存疑与交还 HF 的 HS-O51，第 4 节是顺带闭合的 HS-O38 与 HS-O43，第 5 节是 HS292 与 HS303–HS310 还剩什么。

40. [`hs-iv-n-local-v1.md`](hs-iv-n-local-v1.md)：HS292 的报告。第 1 节说明那条前提只用在哪一支，第 2 节是漂移步的足迹刻画，**第 3 节是换条件之后的定理与「涵盖旧条件」的机证**，第 4 节是严格更弱的见证，第 5 节是与 HS291 的关系，以及本文**没有**证明「至少必须有两个独立条件」这一点和 HS303–HS310 的排期。

<!-- entry guide-paths 8530 -->

41. [`hs-iv-n-oblig-v1.md`](hs-iv-n-oblig-v1.md)：HS303–HS308 的报告。第 1 节是客户端义务 `Keeps` 的协议写法与「服务器每一步自动满足」，第 2 节是服务器义务 `BodyAgrees` 与它同 `Framings` 的等价证明，第 3 节是两项联合的三条结论，第 4 节是两侧都在 `Must` 级的见证，**第 5 节是「各自单独都不够、但互不蕴涵不等于必须恰好两条」的判定表**，第 6 节是边界。

<!-- entry guide-paths 8531 -->

42. [`hs-iv-n-rfc-v1.md`](hs-iv-n-rfc-v1.md)：HS309–HS310 的报告。第 1 节是把 HF 的两条条件绑在同一条联合运行上的 `JPathD` 与只保留服务器侧条件的 `JPath`，第 2 节是限额拒绝与客户端请求之间的桥接和合成判定，第 3 节是 HS291 原见证被配置排除，**第 4 节是新执行域上 408 见证与「修正后的语义推不出 `BodyAgrees`」的答案**，第 5 节是 HS274 的重判与那张填满的判定表，第 6 节是仍然留口的三处（含 `CloseOn408`），第 7 节是边界。

<!-- entry architecture-relations 7119 -->

| 拒绝状态 ⇄ 分帧钉死（HS326–HS345） | 已证：两支拒绝路线的区分（`HSFixed.refusal_or_closing`）；`Spec.Allowed` 那一支在联合运行里必定已读出请求行（`text_req`、`text_not_hopeless`、`text_not_bad_line`、`refusal_line`，含 `lenient`→`lenient_req` 的起始行搬运 `reqline_req`、`reqstart_req`），`HFDuplex.AnswersFor` 随即钉死分帧（`mayrefuse_line_method`）；运行层面带两个守卫的放宽（`SeenRefusalStep`、`path_refusal_method`、`path_head_known_seen`、`path_strict_seen`）；三个执行域与其包含关系（`DomFree`、`DomKeep`、`DomShould`、`DomKeepSeen`）；跨端关闭保持在 `DomFree`（含 `Should` 级服务器）上为假（`close_not_kept`、`dom_free_should_not_strict`）且由精确归属反推（`got_decided_close_kept`）；豁免一个序号的等价性（`head_known_but_equiv`、`but_not_enough`）；与 SD-II 共享见证（`sd_rv_same_hole`） | `theories/HSFixed.v` | `DomKeep`／`DomShould` 的判定（OPEN）与 `DomKeep` 多出的第三类未覆盖拒绝；不漂移两档上的关闭保持（OPEN）；响应层的跨方法头部一致引理（HS346–HS349，HS 自己做）；§8 那一支的规范解释（HS323 交 HF）；`HSIdle.MInvC` 的不变量调整；服务器等级在不漂移时的作用（OPEN） |

<!-- entry architecture-relations 7120 -->

| 响应头 ⇄ 跨端关闭保持（HS346–HS355） | 已证：同一串字节上的响应头解析在方法与 profile 之外唯一（`HSRHead.rhead_one`、`resp_head_one`），字段取值语义一致与 close 声明相同（`rhead_field_values`、`rhead_says_close`），头部的前缀保持（`rhead_more`、`rhead_prefix_one`）；服务器写出与客户端读出之间 close 保持，不经任何归属定理（`written_close_kept`、`HeadOctets`、`head_octets_close`）；`HSClose.CloseKept` 可切到最终响应（`CloseKeptFinal`、`close_kept_final`）；服务器输出里一组最后一条响应的头部字节确实存在（`wrote_last`、`replies_split`、`server_last_head`）；客户端读取位置条件下的完整关闭保持与头部归属（`GotAtGroup`、`got_at_group_kept`、`got_at_group_head`） | `theories/HSRHead.v` | 客户端读取位置本身（`GotAtGroup` 未证，HS353 剩余部分）；正文层不在内；`DomKeep`／`DomShould` 的判定仍 OPEN；`HSIdle.MInvC` 的不变量调整（HS356–HS358）与两个守卫的可推出性（HS359–HS360） |

<!-- entry architecture-relations 7121 -->

| 客户端读取轨迹 ⇄ 守卫的判定（HS353 客户端一半、HS359–HS360） | 已证：客户端已读过的字节切成「读出的响应 ＋ 丢弃段」的序列（`HSAlign.ReadTrace`、`client_read_trace`、`resp_chunk`、`skipped_chunk`、`rbody_cut`），`Should` 客户端的丢弃段都空白（`client_read_trace_should`）；守卫「输入非空」免费（`mayrefuse_nonempty`、`step_request_ne`）；守卫「读侧仍开」只在 400 上需要（`any_refusal_method`、`Seen400Step`、`seen_of_seen400`）与搬过去的 HS332、HS341（`path_refusal_method_400`、`path_head_known_400`、`path_strict_400`、`DomKeep400`、`dom_keep_400_strict`） | `theories/HSAlign.v` | 段与 `c_got` 记录的对应（未记账）；边界对齐（未证）；读侧关闭后的 400 拒绝是否可达与规范是否允许（HS323 交 HF）；`DomKeep`／`DomShould` 的判定仍 OPEN |

<!-- entry architecture-relations 7122 -->

| 字节起点 ⇄ 响应归属（HS353a、HS354a、HS355a–c） | 已证：同一串字节的两个开头可比（`HSPlace.begins_common`、`prefix_at_length`）；同一起点读出同一个头部（`head_same_start`，不需读到末尾）；偏移量形式（`place_head`）；带区间的条件与其结论（`GotAtOffset`、`got_at_offset_head`、`got_at_offset_close`、`got_at_offset_stops`）；不变量的 `HFMulti.Ahead` 支上读点就是组内下一条响应的起点，二值结论「除非处在交叉态」（`HSAhead.wrote_first_head`、`aheadi_read_head`、`ahead_read_head`、`read_head_or_crossing`）；当前序号上有已发出请求时交叉不成立，于是读点与记录的对应在 `MInvC` 之下无条件成立（`minvc_aheadc`、`minvc_read_case`、`minvc_read_head`） | `theories/HSPlace.v`、`theories/HSAhead.v` | `MInvC` 自身仍由 `HFMulti.Framings` 得到（未判定能否去掉）；边界上提前决定的响应那一支未覆盖；正文边界仍看方法 |
| 归纳 ⇄ 框架一致性的使用位置（HS356–HS358） | 已证：逐序号版本与只管连接自身记录的版本（`HSMinv.FramingsAt`、`IdleFramings`、`framings_at`、`framings_idle`、`idle_framings_but`）；客户端一侧只需后者（`idle_group_client_idle`、`crossing0_ahead_idle`、`fill_framings_idle`、`aheadc_client_fill_idle`、`client_step_idle`）；混合运行照样给出严格归属（`MixRun`、`mixrun_jrun`、`mixrun_minvc`、`mixrun_strict`）；服务器一侧的用处定位在被答复的序号（`ServerNeeds`、`mix_client_but`） | `theories/HSMinv.v` | 服务器那一步的逐序号化（未做，`HFMulti.group_client` 仍取全局条件）；HS337–HS340 仍未判定 |

<!-- entry architecture-relations 7124 -->
| 两个冻结域上的剩余情形（HS364、HS366） | 已证：408 是日志最后一条；`DomKeep400 ∧ NoIdleHead` 上判定二值；`DomKeep400` 上情形三分 | `theories/HSTimeout.v` | `DomKeep`／`DomShould` 本身未判定（四类未覆盖情形）；408 之后仍可写出响应与字节（未证不写）；局部分帧弱化只作假设 `ServerStepLocal`，且不闭合目标；不变量自身仍要求按客户端方法的合法写出；客户端归纳仍要求 `Should` |

<!-- entry architecture-relations 7125 -->
| 不变量与性质的强弱（HS369–HS371） | 已证：`Framings` 对 `MInvC` 与 `StrictAttrib` 都不必要；性质只用 `GotInv`；不动组与记录的步骤保持 `GotInv` | `theories/HSNeed.v` | 「运行上 `GotInv` 蕴涵 `MInvC`」未判定；归纳能否去掉 `Framings` 未判定 |

<!-- entry architecture-relations 7126 -->
| 正常前缀与末尾那一条（HS372–HS374） | 已证：`GotInv` 按序号拆分与合回；末尾无记录且未走过时条款为空；超时项是这个形状 | `theories/HSTail.v` | 步骤仍取完整不变量；「运行上 `GotInv` 蕴涵 `MInvC`」仍未判定 |

<!-- entry architecture-relations 7127 -->
| 不变量与性质的强弱，判定（HS-IV-R 第三批） | 已证：存在满足 `StrictAttrib` 却不满足完整 `MInvC` 的可达运行；「运行上 `GotInv` 蕴涵 `MInvC`」为假 | `theories/HSStrong.v` | 不含该运行是否安全的判断；替代条款未给出 |

<!-- entry architecture-relations 7128 -->
| 客户端归纳的前提（HS375–HS377） | 已证：客户端那一步只要不漂移与 `IdleFramings`；去掉级别不丢运行；服务器侧接到假设接口 | `theories/HSDrift.v` | 服务器步骤未真正弱化；`IdleFramings` 在 HEAD 重合时失败；覆盖面未变 |

<!-- entry architecture-relations 7129 -->
| 末尾条款与头部一致（HS378–HS380） | 已证：记录无正文时头部一致即给出 `SentAs`；HEAD 序号的条款不依赖分帧（除 101 外） | `theories/HSHeadTail.v` | 「读点就是该响应的起点」是前提而非结论；带正文方法的正文那一半未决 |

<!-- entry architecture-relations 7130 -->
| 三条反例的位置（HS381–HS385） | 已证：414 见证因配置不合规、漂移见证因 `HSClose.NoDriftStep`、408 见证因 `HFLimits.CloseOn408` 而在域外 | `theories/HSJudge.v` | 定位而非判定；域内不存在反例未证 |

<!-- entry architecture-relations 7131 -->
| 分离条款的保持性（HS389–HS391） | 已证：服务器追加与客户端归档／前进都保持 `HSTail.GotInvBut` | `theories/HSKeepBut.v` | 归档序号与离开序号上的条款是前提，不是结论 |

<!-- entry architecture-relations 7132 -->
| 读点与组起点的对应（HS392–HS394） | 已证：未归档时客户端输入与自己那组的octets同起点，收全即给出该序号的 `HSTail.GotAt` | `theories/HSStart.v` | 只收到一部分、已有记录、多条响应的组三种情形未闭合 |

<!-- entry architecture-relations 7133 -->
| 一个分支的运行层闭合（HS395–HS397、HS-F178） | 已证：归档给出恰好一条记录，服务器停下后组仍可带着走，归档与归档并推进两种步骤都有，于是该分支上完整 `HFMulti.GotInv` 与 `HSParse.StrictAttrib` 成立 | `theories/HSFiled.v` | 只是一个分支；前缀条款与覆盖前提仍需别处给出 |

<!-- entry architecture-relations 7134 -->
| 三类情形的归约（HS398–HS400） | 已证：三类由 `HSCases.HeadDecides` 统一判定，拒绝上当且仅当方法是 HEAD | `theories/HSCases.v` | 未判定两类的可达性与闭合都不在范围内 |

<!-- entry architecture-relations 7135 -->
| 分离归纳的合成（HS401–HS402、HS-F178、HS-F182） | 已证：`HSInduct.ButRun` 处处带着分离条款；`Idled`-HEAD 类上 HEAD 那一半已解决；最终响应归档走 `BR_advance`，该步由 `butrun_final_step` 接上 | `theories/HSInduct.v` | 两项义务都开着：步条件是假设，带正文方法拒绝的正文半边未闭合；`keep400_cases` 三类覆盖未减 |

<!-- entry architecture-relations 7136 -->
| 归属条款的正文半边（HS403–HS405、HS-F179–F181） | 已证：`WroteFor`（按客户端方法合法写出）加 `AlignedAt`（字节起点一致）给出 `HFDuplex.SentAs`，正文为前缀关系，对任意方法一致 | `theories/HSBody.v` | 两半前提都无域供给；方法相关的那一半未消掉；随连接结束写出且客户端越过结束点那一支未排除 |

<!-- entry architecture-relations 7137 -->
| 服务器步的归纳义务（HS412–HS414） | 已证：每一个真实 `HFServerConn.SStep` 在拥有者界下都给出 `HSKeepBut.GroupsKeep` | `theories/HSGroups.v` | 该界取自不变量第三项，但不是 `JRun` 的推论（`owner_bound_not_free`）；客户端三个构造子未解决 |

<!-- entry architecture-relations 7138 -->
| 客户端步的归纳义务（HS415–HS417） | 已证：每一个真实 `HFClientConn.KStep` 落在四个客户端构造子之一，`HSClient.butrun_step` 是两侧合起来的一步，前提按转换类型分配 | `theories/HSClient.v` | 两项是充分条件而非等价刻画；服务器守卫与拥有者序号处的条款都未在冻结域上判定 |

<!-- entry architecture-relations 7139 -->
| 服务器步义务的局部化（F187、F188） | 已证：四种转换形状里只有「扩展未完成的提前响应组」可能需要序号界，其余三种无条件成立且不需要 `SRun` | `theories/HSLocal.v` | 那一种形状在冻结域上出不出现仍 OPEN；反例不说明归属会失败 |

<!-- entry architecture-relations 7140 -->
| 服务器步的局部分帧接口（HS-O52） | 已证：`HSTimeout.ServerStepLocal` 成立，四条推论不再带接口前提 | `theories/HSFramed.v` | 答复序号处的分帧一致仍是转换条件；`MInvC` 是否过强仍 OPEN |

<!-- entry architecture-relations 7141 -->
| Idled–HEAD 分支的运行层（HS418–HS420） | 已证：给定 `HSIdleHead.HeadReadAt`，该序号的条款、归档那一步与整条运行的严格归属都成立，且不需要方法相关写出条件 | `theories/HSIdleHead.v` | 归结方向只有 `HeadReadAt` 推出 `HeadGroupSingle`（HS-F195）；该分支整体判定仍 OPEN |

<!-- entry architecture-relations 7142 -->
| 空闲序号两侧的判定（HS421–HS430） | 已证：已答复时那一组是单条 408 且其字节以它的头部开头；客户端在该序号的记录必是 408，越过时恰好一条；无响应组的序号上在不变量下不可能有归档 | `theories/HSIdleAnswer.v` | 无条件 `HeadGroupSingle` 为 NO；起点对应与整条运行的保持仍 OPEN |
<!-- entry architecture-relations 7143 -->
| 空闲 HEAD 之后的运行（HS431–HS435） | 已证：空闲 HEAD 序号上 `HSMinv.IdleFramings` 必失败，`HSDrift.LocRunD` 在该状态上接不了客户端步，该路线从该状态起也不能继续覆盖这一分支 | `theories/HSIdleFrozen.v` | 两个冻结域的该分支仍 OPEN，缺口是如何取得 `HFMulti.GotInv` |

<!-- entry architecture-relations 7144 -->
| 空闲记录与提前响应组（HS438–HS441） | 已证：`Idled` 在前沿时 `s_pre` 必空，于是 `vgroups = s_said`，空闲序号上的归档必落在 `s_said` 之内 | `theories/HSIdlePre.v` | 结论仍以 `HFMulti.GotInv` 为前提，冻结域的判定未变 |

<!-- entry architecture-relations 7145 -->
| 沿运行的保持（HS442–HS450） | 已证：响应组沿服务器步逐点增长，服务器步与不归档的客户端步都保持严格归属，整条运行的归属与单步条件 `FileOk` 等价；「冻结域强制 `FileOk`」为 NO | `theories/HSKeepStrict.v` | 两个域上的严格归属仍 OPEN，且不能经由 `FileOk` 归结 |

<!-- entry architecture-relations 7146 -->
| HS-V 的接口固定（HS451–HS453） | 候选＝#755 后的 `RHccI`（`HCCI`、`ObsWF`、四值裁决、`hcci_local`）；执行域＝`ExecBase` ⊂ `ExecRfc` ⊂ `ExecPolicy`；解释＝完整 `request` ＋ `SpRun.req_sim` | `theories/HSHccFix.v` | 不含任何安全性质；投影（HS454 起）尚未开始 |

<!-- entry architecture-relations 7147 -->
| 请求侧投影（HS454–HS457） | `qspan`／`iw_of`／`ir_of` 把 HF 执行的请求两侧投到 `RHccI.iobs`；忠实性来自 `HSJoint.conn_write_at`、`conn_read_at`；`ILAlign`、`ILSem` 来自 `HFConn.conn_requests` | `theories/HSProjReq.v` | 只处理 `NoPartial` 的执行；响应侧 `ig`、`ic` 保持自由，不作断言 |

<!-- entry architecture-relations 7148 -->
| 响应实例的区间（HS458） | `wrote_chunks` 取出 `HFDuplex.Wrote` 的划分，`H1Joint.spans_of` 给区间，`resp_instance_spans` 把它接到 `HSAnswer.RespSpan` 上，`group_inst_count` 接到 `RHccI.inst_at` 上 | `theories/HSProjResp.v` | 单组；整条连接的 `ig`、连接级响应与 `ic` 未处理 |

<!-- entry architecture-relations 7149 -->
| 整条连接的响应区间（HS459） | 在 `HFMulti.GTexts` 上归纳构造 `ig`，组内划分来自 `HSProjResp.wrote_chunks`，偏移来自归纳本身 | `theories/HSProjIg.v` | 不含连接级响应与未写完的组；`ic` 与 `LRespI` 未做 |

<!-- entry architecture-relations 7150 -->
| 客户端响应记录的区间（HS460） | `HSParse.resp_span_parsed` 的逐条 `SentAs` 对应 ＋ HS458 的实例区间，得出两侧同一张区间表与 `RHccI.LRespI` 的单序号形态 | `theories/HSProjIc.v` | 只限两侧都已完成的组；整条连接的拼接与连接级记录未做 |

<!-- entry architecture-relations 7151 -->
| 观察良构性（HS461） | `HSJoint.texts_ncut_lt`／`texts_ncut_mono` ＋ `client_texts` 给请求侧的 `RHccI.Seq`；`owner_le` 给 `RHccI.Known` | `theories/HSProjWf.v` | 不拼装整份观察；连接级响应未处理 |

<!-- entry architecture-relations 7152 -->
| 连接级响应（HS462） | `IgTagOk` 补上 `HSProjIg.IgSpec` 缺的标签条件，`idle_forces_none` 强制 `None`，`lrespi_fails` 把形状直接变成候选的判定 | `theories/HSProjNone.v` | `¬HCCI` 是在 `RHccI` 这一版候选上的判定；客户端归档的运行见证欠着 |

<!-- entry architecture-relations 7153 -->
| 整条连接的观察（HS463） | `respspan_gtexts` 扩出覆盖全部组的 `GTexts`，`ic_of` 读出客户端侧，`hcci_parts` 把三项分解合成 `RHccI.HCCI` | `theories/HSProjConn.v` | 正面判定限于无 `Idled`／`Refused`、无部分读取、客户端已读完的连接 |

<!-- entry architecture-relations 7154 -->
| 两组回归（HS464–HS465） | `conn_projection_safe` 实例化在 `HFMultiEx.two_k`／`two_s` 与本文的 `one_done` 上；`idle_joint` 把 `idle_crosses` 投影后交给 `HSProjNone.idle_record_not_hcci` | `theories/HSProjEx.v`、`theories/HSProjDiff.v` | 反例针对 `RHccI`，不可转移到 HCC v1 |

<!-- entry architecture-relations 7155 -->
- `theories/HSProjFix.v`（HS467）是整改的依据层：它只陈述投影与 HF 状态之间的事实（区间铺到决定好的字节、提前响应自成一组、请求名下的实例表非空），不改任何既有定理，`theories/HSProjReq.v`、`theories/HSProjNone.v`、`theories/HSProjConn.v` 的结论原样保留。

<!-- entry architecture-relations 7750 -->
`theories/HSH3Made.v`（HS673）是 HS 线与 HF 线 G10 之间的接口：来源模型来自 `theories/HXMade3.v`（`MRun`、`under`、`makes`、`Source_of`、`Grounded`、`Named`、`any_labels`）与 `theories/HXMade3Ex.v`（`ahead`、`ahead_all`），冻结提取仍是 `theories/TRConn3.v` 的 `Conn3`（`Answers`、`Stray`、`Starts_at`、`Asked_by`、`Unasked_at`、`msgs`、`full3`），未读取一侧的见证由 `theories/HSH3Fit.v` 的 `fit_events` 重排而来并经 `theories/HFXH3Free.v` 的 `xgo` 与 `theories/HFXH3End.v` 的 `xrun_c` 证可达，`Stray` 一步用 `theories/HSH3Why.v` 的 `stray_from_any_unread`，已读取一侧直接用 `theories/HSH3Core.v` 的 `fit_c` 与 `theories/HSH3Why.v` 的 `fit_answers`。

<!-- entry architecture-relations 7762 -->
`theories/HSH3Turn.v`（HS675）接在 `theories/HSH3Made.v` 之后，处理 YES 判定剩下的两项前提。它向下用 `HFXH3End.end_grounds`（`CEnd` 的前提）与 `HFXH3End.done_anywhere`（`CDone` 没有前提）说明 `HFXH3End.Prompted` 的内容，向上用 `HSH3Made.no_desync_from_domain` 与 `TRDesync.desync_more` 把结论从补过声明的执行搬回原执行。`HSH3Turn.promptly` 是这两者之间的桥：它只在每个 `CDone` 前插一个 `CEnd`，`HFXH3End.xs` 看不见，所以 `TRConn3.full3`、`TRDesyncThree.deeds3`、`TRConn3.In_turn`、`TRUnits3.Took3`、`TRUnits3.Unsent3` 都不变。`In_turn` 这一侧则接 `HSH3Src.delivery_source`，把域内可能的违反收窄成「未解码即作答」。

<!-- entry architecture-relations 7774 -->
`theories/HSH3Blind.v`（HS681）是 `theories/HSH3Turn.v` 的反面：HS675 说域内的 `TRConn3.In_turn` 违反只能长成「没读也没解码就作答」，本文件就按那个形状建执行。它复用 `theories/HSH3Fit.v` 的事件表与全部义务策略（`fow`、`fir`、`HSH3Fit.fit_settings_sent`、`fit_settings_applied`、`fit_view`、`early_s_t`、`early_c_t`），用 `HSH3Core.lift_ends` 变成连接，用 HS671 的 `TRConn3.Conn3` 规则取 `Stray`，用 HS672 的 `HSH3Early.decodes_dlv` 取客户端的解码，最后经 `TRDesyncThree.deeds3` 的 `T_put`、`T_unasked`、`T_used` 与 `TRDesync.D_attribution` 的 `DA_none` 得出失步。

<!-- entry architecture-relations 7834 -->
`theories/HSVers.v`（HS690）是 HS-VI-D 的收口：它只取别处已证的结论，自己只加 HTTP/1.1 的实例化。向下取 `theories/HSDSd21.v`（HSD-IV-A 的 `zt` 四种登记与 `zt_is`）、`theories/TRMade1.v`（`RRun`、`conn`、`Takes`），框架取 `theories/HSSeen.v`，汇总时引用 `theories/HSH2Made.v` 与 `theories/HSH3Seen.v`。它不新增任何执行、见证或假设。

<!-- entry architecture-relations 7822 -->
`theories/HSH2Made.v`（HS688–HS689）坐在 SD-2.1-B 之上：来源登记、使用事实与判定来自 `theories/TRMade2.v`（`RMake`、`RSay`、`RTake`、`TRMade2.conn`、`Takes`、`Astray`、`Desync_plus`、`desync_is`、`same_quiet`、`Grounded2`），见证来自 `theories/TRMade2Ex.v`（`normal_fine`、`other_seen`、`two_c`、`two_ends`），框架引理来自 `theories/HSSeen.v`，与 HS685 那份较粗投影的关系经 `theories/HFXH2Into.v` 的 `shape`。它不改上游的任何定义，也不依赖 HTTP/3 的文件。

<!-- entry architecture-relations 7810 -->
`theories/HSSeen.v`（HS685）只有一个对类型通用的 `Section`，不引用 HTTP 的任何东西，是 `theories/HSH3Seen.v` 与 `theories/HSH2Seen.v` 共用的那一层。`theories/HSH2Seen.v`（HS685）从 `theories/HFXH2Wire.v` 取事件表与 `said_`、从 `theories/HFXH2Msg.v` 取 `Generated`、`Delivered`、`Whole_`、从 `theories/HFXH2Ex.v` 取驱动器与动作宏（`pass_`、`out_`）造 `one_unread`，从 `theories/HSH2One.v` 取 HS641 的交换作另一半见证，来源事实则来自 `theories/HSH2Src.v`。它不依赖 HTTP/3 的任何文件。

<!-- entry architecture-relations 7798 -->
`theories/HSH3Seen.v`（HS682–HS684）只在已有结果之上分层，不碰任何定义：一般部分（`HSSeen.Settles`、`view_settles`、`settles_read`、`settles_finer`）在一个对类型通用的 `Section` 里，不引用 HTTP 的任何东西；HTTP/3 的实例化从 `theories/TRMade3.v` 取 `conn`、`Takes`、`Astray`、`Desync_plus`、`desync_is`、`mrun_w`，从 `theories/TRDesync.v`、`theories/TRUnits3.v` 取 `D_message`、`D_state`、`D_unsourced`、`Took3`、`Unsent3` 拼成 `HSH3Seen.Wire_part`，见证全部来自 `theories/HSH3Lanes.v`（`mix_two_verdicts`、`mix_two_sources`、`mix_live`、`blank_run`）。它与 `theories/HSH3Lanes.v` 的分工是：那里造执行，这里说这些执行把哪些性质留在了记录之外。

<!-- entry architecture-relations 7786 -->
`theories/HSH3Lanes.v`（HS678–HS679）把 HS677 的构造器用到两条具体连接上：它从 `theories/HXMade3Put.v` 取 `HXMade3Put.grounded_lanes` 与 `HXMade3Put.writes_put`，从 `theories/HXMade3.v` 取 `HXMade3.own_heard`、`heard_of_stays`、`put_in_run`、`made_before`，连接本身来自 `theories/HSH3Core.v`（`HSH3Core.mix_c`）与 `theories/HSH3Blind.v`（`HSH3Blind.blind_c`），SD 2.1 一侧的两条推论经 `theories/TRMade3.v` 的 `TRMade3.wrun_m` 与 `TRMade3.own_fine`。文件自带的一般工具（`HSH3Lanes.frames_late`、`frames_on`、`heard_at_writes`）把 `grounded_lanes` 的「每个写出位置都已听到」化成具体连接上的 `vm_compute` 检查，别的研究线要在自己的执行上用这个构造器时可以直接复用。SD 2.1 一侧全部走 `theories/TRMade3.v` 的现成接口：`TRMade3.mrun_w` 提升、`W_take` 补使用事实、`TRMade3.own_fine` 与 `TRMade3.sound_desync` 定判定、`TRMade3.desync_is` 把线路层失步原样带过来，本文件不另造 SD 2.1 的构造。

<!-- entry architecture-relations 7738 -->
`theories/HSH3Early.v`（HS672）直接用冻结的失步定义判定：失步的各支来自 `theories/TRDesync.v`（`Desync`、`D_message` 及其 `DM_short`），事实的读法来自 `theories/TRDesyncThree.v`（`deeds3` 及其 `T_put`、`T_done`），`Core` 一侧的前向半边来自 `theories/TRExact3.v`（`exact_no_desync`）而不是等价式，核心的下降来自 `theories/TRCommon.v`（`core_less`）、`theories/TRGate.v`（`re_core`）与 `theories/TRUnits.v`（`U_old`、`left_inj`）。被判定的执行是 `theories/HSH3Safe.v` 的 `part_early`，读方的解码见证用 `theories/HSH3Read.v` 的 `dlv_of`，域内义务（`Full_frames`、`One_way`）经 `theories/HSH3Core.v` 的 `full_frames_from_fit` 与 `one_way_pair` 从 `theories/HSH3Fit.v` 的 `H3Fit`、`theories/HFXBudget.v` 的 `H3Budgeted` 推出。

<!-- entry architecture-relations 7726 -->
`theories/HSH3Why.v`（HS671）只做归属这一件事：归属事实与其旁条件全部来自 `theories/TRConn3.v`（`Conn3` 的 `N_for`、`conn3_answers`、`Asked_by`、`Asked_whole`、`Starts_at`、`Unasked_at`、`made_asked`、`early_asked`、`in_turn_at`、`turnb`、`msgs`、`full3`），四条连接与 `cx_no_done` 取自 `theories/HSH3Core.v`，`theories/HSH3Safe.v` 只为接着 HS670 的判定而引入。生成来源不在这些模块里：HTTP/3 直连一侧（`theories/HFXH3Free.v`、`theories/HFXH3End.v`、`theories/HFXBackH3.v`）没有记录来源的事件，而代理一侧的 `theories/HFXBack.v`（`BGive`）与 HTTP/1.1 的 `theories/HXOrder.v`（`Made_for`）有，缺口因此只登记在 HTTP/3 直连这条路径上。

<!-- entry architecture-relations 7714 -->
`theories/HSH3Safe.v`（HS670）是 HS 线第一处给出 SD 2.0 二值判定的文件：等价式与提取来自 `theories/TRUnits3.v`（`src3_core`、`Src3`、`Desync3`、`In_message`）与 `theories/TRUnits.v`（`desync_u_is`、`D_unsourced`），连接事实与其核心来自 `theories/TRConn3.v`（`conn3_core`、`Sound3`、`In_turn`、`turnb`、`read_part`）与 `theories/TRExact3.v`（`exact3`），失步定义来自 `theories/TRDesync.v` 与 `theories/TRDesyncThree.v`（`deeds3`）。HS 一侧的输入是 `theories/HSH3Core.v`（四条连接、`Prompted`、`Done_then`、`One_way`、`out_says_nonempty`、`full_frames_from_fit`）、`theories/HSH3Fit.v`（`H3Fit`、`fit_consistent_both`）与 `theories/HSH3Part.v`（分阶段执行）。

<!-- entry architecture-relations 7702 -->
`theories/HSH3Keep.v`（HS669-C-3）建在 HS669-C-1 之上：读取与待决位置取自 `theories/HSH3Live.v` 的 `reads_upto`，起点执行是 `theories/HSH3Part.v` 的 `par_a`（A 阶段前缀），三条见证执行都用 `theories/HFXH3Free.v` 的 `xgo`／`xgo_ok` 证可达，消息形状与合法性判据全部来自 `theories/HFH3Frames.v`（`scan`、`step`、`complete_shape`、`accepted`、`whole`、`malformed`、`second_response`），字段与响应取自 `theories/HFH3Examples.v` 的 `answer`，字节与段取自 `theories/HSH3Fit.v` 的 `rhead`／`rblk`／`db`／`rsec`。

<!-- entry architecture-relations 7690 -->
`theories/HSH3Core.v`（HS669-C-2）是 HS 线与 SD 2.0 之间的接口：连接与声明取自 `theories/HFXH3End.v`（`CRun`、`CStep`、`xs`、`Prompted`、`Drained`、`xrun_c`），三项边条件是 `theories/TRExact3.v` 的 `Full_frames`／`One_way`／`Done_then`，提取与等价式是 `theories/TRUnits3.v` 的 `Src3`、`Desync3` 与 `src3_core`（冻结），事实的产生规则在 `theories/TRConn3.v` 的 `Conn3`（归属由 `(i, false)`／`(i, true)` 的流配对给出）。读方义务来自 `theories/HFXH3Plays.v` 的 `In_`，唯一交付那一条来自 `theories/HSH3Once.v` 的 `delivered_once`，读方读完那一条来自 `theories/HSH3Live.v` 的 `ReadComplete`，四条执行分别是 `theories/HSH3Fit.v` 的 `fit_t`、`theories/HSH3Part.v` 的 `par_t`、`theories/HSH3Mix.v` 的 `mix_t` 与 `theories/HSH3Cut.v` 的 `cut_t`。

<!-- entry architecture-relations 7678 -->
`theories/HSH3Live.v` 与 `theories/HSH3Part.v`（HS669-C-1）把读方生命周期接到状态一侧：`ReadComplete` 直接用 `theories/HFXH3End.v` 的 `Drained`，`WriterEnded` 看的是 `theories/HFXH3Free.v` 的 `XFin` 事件，消息判据来自 `theories/HFH3Frames.v` 的 `scan` 与 `phase`，读取记录与交付仍取自 HS669-A 的 `theories/HSH3Read.v`（`reads_as`、`dlv_of`）与 HS669-B 的 `theories/HSH3Hold.v`（`ReaderMessageExists`）。新增的执行 `HSH3Part.par_t` 是 `theories/HSH3Fit.v` 的 `fit_t` 挪动两个事件所得，域内义务用的是同一套：`theories/HFXH3Plays.v` 的 `Out`／`In_`、`theories/HFXBudget.v` 的 `H3Budgeted`、`theories/HSH3Dom.v` 的 `H3Dom` 与 `theories/HSH3Fit.v` 的 `H3Fit`，`Final` 一项走 `theories/HSH3Cut.v` 的 `final_from_check`，取消执行的回归引用同文件的 `cut_t`。

<!-- entry architecture-relations 7666 -->
`theories/HSH3Read.v` 与 `theories/HSH3Hold.v`（HS669-A＋B）把读方一侧接到帧层的切分上：读取记录取自 `theories/HFXH3Free.v` 的 `heard`，交付事件直接读同文件的 `XDec`／`Deliver`，交付下标与 `theories/HFXH3Life.v` 的 `Consistent3`、`theories/HFXH3Plays.v` 的 `In_` 用的是同一个，切分规则全部来自 `theories/HFH3Frames.v` 的 `step`／`consume`／`scan`／`next_is_interim`／`accepted`，HS668 的 `theories/HSH3Msg.v` 提供 `heads`／`datas` 与 `one_instance_per_direction`，三条执行仍是 `theories/HSH3Fit.v` 的 `fit_t`、`theories/HSH3Mix.v` 的 `mix_t` 与 `theories/HSH3Cut.v` 的 `cut_t`，写方一侧的事件表引用 `theories/HSH3One.v` 的 `qstream` 与 `theories/XH3.v` 的 `rs0`，待决字段段那一条仍在 `theories/HSH3Blk.v` 的 `cut_blocked_state`。

<!-- entry architecture-relations 7654 -->
`theories/HSH3Msg.v`（HS668）把帧层的切分规则接到 HS 线的见证上：切分本身是 `theories/HFH3Frames.v` 的 `step`、`consume`、`scan` 与 `next_is_interim` 的推论，写方一侧的事件序列取自 `theories/HSH3One.v` 的 `said_events`，读方一侧的 DATA 取自 `theories/HSH3Inst.v` 的 `heard`，交付出的字段直接读 `theories/HFXH3Free.v` 的 `XDec` 事件，三条执行分别落在 `theories/HSH3Fit.v` 的 `fit_t`、`theories/HSH3Mix.v` 的 `mix_t` 与 `theories/HSH3Cut.v` 的 `cut_t` 上，具体消息引用 `theories/HFH3Examples.v` 的 `query`／`answer`、`theories/HSH3Two.v` 的 `q2` 与 `theories/HSH3Mix.v` 的 `a4`。

<!-- entry architecture-relations 7642 -->
`theories/HSH3Blk.v`（HS667）把 QPACK 解码器的状态机接到 HS 线的执行上：等待的判据直接来自 `theories/HFQpackSection.v` 的 `decode_section`，预算的守恒用 `theories/HFQpackDecode.v` 的 `decoder_bound`、`decoder_step_bound` 与 `enqueue`，交付那一步的前提用同文件的 `not_early` 与 `in_stream_order`，读方状态的每一步用 `theories/HFXH3Joint.v` 的 `in_snoc` 与 `IStep`，停止读取的保持性用 `theories/HFXH3Free.v` 的 `XS_stop`、`xrun_det` 与 `at_lane`，三条实例分别落在 `theories/HSH3Fit.v` 的 `fit_t`、`theories/HSH3Mix.v` 的 `mix_upto4` 与 `theories/HSH3Cut.v` 的 `cut_t` 上。

<!-- entry architecture-relations 7630 -->
`theories/HSH3Fin.v`（HS665）把 HS663 的见证接到消息层：执行与第一段前缀取自 `theories/HSH3Mix.v`（`mix_t`、`mix_upto4`、`a4`），记录层的等式用 `theories/HSH3Inst.v` 的 `heard_frames`／`said_frames` 与 `theories/HSH3One.v` 的 `said_events`，完整交换的条件来自 `theories/HFH3Lifecycle.v` 的 `exchange`，流 0 的那一对直接引用 `theories/XH3.v` 的 `stream0`，流 4 的请求用 `theories/HSH3Two.v` 的 `q2_valid`，响应的合法性按 `theories/HFH3Examples.v` 的 `answer_layout`／`answer_valid` 的样子对 `theories/HFH3Message.v` 的 `final_message` 重做一遍（这次走 `length_ok` 的左支，因为那条响应不带 content-length）。

<!-- entry architecture-relations 7618 -->
`theories/HSH3Cut.v`（HS666）复用的是前几轮的全部脚手架：事件表的前 31 个来自 `theories/HSH3Mix.v`（`HSH3Mix.blk4`、`HSH3Mix.sec4`、`HSH3Mix.rsec4`、`HSH3Mix.a4`），域与策略来自 `theories/HSH3Fit.v`（`H3Fit`、`fit_settings_sent`、`fit_settings_applied`、`fow`／`fir`），合规条件是 `theories/HFXBudget.v` 的 `H3Budgeted`，放弃一步由 `theories/HFQpackDecode.v` 的 `emit_cancel` 约束、由 `theories/HFXH3Plays.v` 的 `In_abandon` 接进读方状态，停止读取与「之后不能再读」来自 `theories/HFXH3Free.v` 的 `XS_stop` 与 `xrun_det`，而「放弃之后不再交付」直接引用 `theories/HSH3Once.v` 的 `abandoned_not_delivered`。新加的只有 `HFXH3Joint.Final` 的判定 `HSH3Cut.finalb`。

<!-- entry architecture-relations 7606 -->
`theories/HSH3Src.v`（HS664）不引入新理论，只做组装：待决项与那次 HEADERS 读取的对应来自 `theories/HFXH3Plays.v` 的 `in_inv`（`ii_src`）与 `in_last_deliver`、`take_src_incl`，读方所持单元等于写方同序号所写来自同文件的 `units_agree`、`nth_firstn`，写方的字段声明经 `theories/HSH3Fit.v` 的 `fit_origin_client`／`fit_origin_server` 回到 `theories/HFXConform.v`，字节区间与不共享来自 `theories/HSH3Byte.v` 的 `place_bytes`、`span_nonempty`、`place_once`，不重复交付来自 `theories/HSH3Once.v` 的 `delivered_once`，两条具体见证分别落在 `theories/HSH3Fit.v` 的 `fit_t` 与 `theories/HSH3Mix.v` 的 `mix_t` 上。

<!-- entry architecture-relations 7594 -->
`theories/HSH3Mix.v`（HS663）把 HS 线的两条支路接在一起：执行域、SETTINGS 的引理与逐步派生的策略取自 `theories/HSH3Fit.v`（`H3Fit`、`fit_settings_sent`、`fit_settings_applied`、`fow`／`fir`），第二条请求的内容取自 `theories/HSH3Two.v` 的 `q2`，合规条件是 `theories/HFXBudget.v` 的 `H3Budgeted`（含 `early_until`），解释一致性与交付来源经 `theories/HSH3Fit.v` 的 `fit_consistent_both`、`fit_origin_server` 回到 `theories/HFXConform.v`。

<!-- entry architecture-relations 7582 -->
`theories/HSH3Byte.v`（HS662）第一次把 HS 线接到传输层：主体是 `theories/HFXH3Free.v` 的 `carried`（`ca_took`、`ca_read`）与 `octets`，非空性来自 `theories/HFXH3Plays.v` 的读取规则加 `theories/HFXH3Units.v` 的 `unit_nonempty`，安静事件那一步复用 `theories/HSH3Once.v` 的 `heard_quiet`，具体区间落在 `theories/HSH3Fit.v` 的 `fit_t` 上。

<!-- entry architecture-relations 7570 -->
`theories/HSH3Once.v`（HS661）接在 `theories/HSH3Fit.v` 之上，但主体只依赖 `theories/HFXH3Plays.v` 的读取规则 `In_` 与 `take_src`：四项不变式都是对那组规则的归纳，不碰 `theories/HFXConform.v` 的合规条件，也不需要另一端的 `Out`。放弃流那一条取 `theories/HFXH3Life.v` 的 `abandon_forgets` 作对照，前提取 `theories/HFXH3Joint.v` 的 `Final`；最后一条定理把结论落在 `theories/HSH3Fit.v` 的 `fit_t` 上。

<!-- entry architecture-relations 7558 -->
`theories/HSH3Fit.v`（HS660）接在 `theories/HSH3Same.v` 之上，并第一次把 HS 线接到 HF-X-VIII 的 `theories/HFXConform.v` 与 `theories/HFXBudget.v`：执行域 `H3Fit` 用后者的 `H3Budgeted`（容量与阻塞额度都绑到 SETTINGS），解释一致性经 `budgeted_conforms` 回到 `H3Conforms`，解释一致性用它的 `h3_both`，交付来源用它的 `h3_origin`，窗口用 HF-X-VII 的 `theories/HFXH3Joint.v`（`count_window`、`back_of`）。SETTINGS 一侧走 `theories/HFH3ControlSettings.v` 与 `theories/HFXH3Cap.v`，逐步派生 `Out`／`In_` 的策略取自 `theories/HFXH3JointEx.v`（本文件另加一条 `side`，用来处理前提为假的那些副条件），消息层与交换仍取自 `theories/HSH3One.v` 的 `said_events` 与 `theories/XH3.v` 的 `stream0`。

<!-- entry architecture-relations 7546 -->
`theories/HSH3Same.v`（HS659）接在 `theories/HSH3Dom.v`、`theories/HSH3Inst.v` 之上，是本线第一个把 HF-X 的 QPACK 两端规则（`theories/HFXH3Plays.v` 的 `Out`、`In_`、`units_agree`、`fields_agree`、`CountWindow`）接进 HS 执行域的文件；非空见证取自 `theories/HFXH3Ex.v`。它不碰 HTTP/1.1、HTTP/2 一侧的模块，也不引用 SD 的任何候选定义。

<!-- entry architecture-relations 7534 -->
`theories/HSBlind.v`（HS-VI-C 交叉验证）是本线第一个同时引用 HS 与 SD-2.0 候选的文件：HS 一侧取 `theories/HSRefuse.v` 的 `HeadKnown`、`conn_framings` 与 `theories/HSIdle.v` 的 `BodyAgrees`、`framings_body_rule` 及 HS291 的状态，SD-2.0 一侧取 `theories/TRStandard.v` 的 `ends_standard`、`theories/TRNumber.v` 的 `hop_safe` 与 `theories/TRBlindEx.v` 的 `blind_ends`，桥是 `theories/QARead.v` 的 `run_embeds`、`run_hf`。它不碰 HTTP/2、HTTP/3 的任何模块，也不改动 SD 的任何定义。

<!-- entry architecture-relations 7522 -->
`theories/HSH3Two.v`（HS658）与 `theories/HSH3One.v` 并列，接在 `theories/HSH3Dom.v`、`theories/HSH3Inst.v` 之上，并复用 `HSH3One.said_events` 把 lane 记录读成消息事件；字段块的解析走 `theories/HFQpackWire.v` 的 `parse_section`，流 4 的请求合法性自己证（HF 示例的同样路径），响应那一半与流 0 的交换都取自 `theories/XH3.v`。

<!-- entry architecture-relations 7510 -->
`theories/HSH3One.v`（HS657）把三层接在一条执行上：传输与域取自 `theories/HFXH3Free.v` 与 `theories/HSH3Dom.v`，单元层的合规取自 `theories/HFXH3Units.v` 的 `Units`、`kind0`，消息层取自 `theories/HFH3Examples.v` 与 `theories/XH3.v` 的 `stream0`（`HFH3Lifecycle.exchange`）。QPACK 一侧只出现 `XDec` 事件本身，不引用 `theories/HFXH3Plays.v`。

<!-- entry architecture-relations 7498 -->
`theories/HSH3Inst.v`（HS656）建在 `theories/HSH3Dom.v` 上：帧的承载顺着 `HSH3Dom.units_carried` 下来，实例的封闭用 `theories/HFXH3Free.v` 的 `no_more_after_fin`、`no_more_after_reset`，与 HF 消息层的接口只到 `theories/HFH3Lifecycle.v` 的 `exchange`。它不引用 HTTP/2 一侧的任何模块。

<!-- entry architecture-relations 7486 -->
`theories/HSH3Dom.v`（HS655）是本线 HTTP/3 部分的底座：执行取自 `theories/HFXH3Free.v` 的 `XRun`，流标识符的算术取自 `theories/HFH3Transport.v`，单元切分的承载取自 `theories/HFXH3Units.v` 的 `same_units` 与 `free_unit`。它不碰 HTTP/2 一侧的任何模块，也不引用 SD 的任何候选定义。

<!-- entry architecture-relations 7474 -->
`theories/HSH2Face.v`（HS654）是本线对外的接口层：它只汇总 `theories/HFXH2Msg.v`、`theories/HSH2Layer.v`、`theories/HSH2Cut.v`、`theories/HSH2Both.v`、`theories/HSH2Stop.v` 已证的事实，语句里不出现 `theories/TRDown.v` 或任何核心候选的概念，供 SD 的协议实例直接引用。

<!-- entry architecture-relations 7462 -->
`theories/HSH2Cut.v`（HS653）接在 `theories/HSH2Core.v` 上：它用 `theories/HFXH2Msg.v` 的 `parts_all`、`after_fin`、`uscan_more` 与 `theories/HFXH2Wire.v` 的 `said_app`，把切分与执行对上，并消掉 `HSH2Core.subs_front` 的前提。`theories/HSH2Layer.v` 走读的一侧，建在 `theories/HSH2Stop.v` 的 `kept_heard`、`heard_said`、`residue_cases`、`drop_needs_reset` 之上。

<!-- entry architecture-relations 7450 -->
`theories/HSH2Core.v`（HS651）把 SD-2.0 的 `theories/TRDown.v` 只读地接进来：相位机（`TRDown.phase`、`TRDown.moves`、`TRDown.phase_of`、`TRDown.Living`）用的是 SD-2.0 自己的定义，承诺序列从 `theories/HFXH2Msg.v` 的消息切分读出，中止从 `theories/HSH2Proj.v` 的 `own_rst` 取，见证来自 `theories/HFXH2Ex.v` 的 `early`。HS 不改 `TRDown` 的任何东西。

<!-- entry architecture-relations 7438 -->
`theories/HSH2Bound.v`（HS649）把 `theories/HFXProxy.v` 与 `theories/HFXH2Front.v` 的代理执行接进来（`PRun`、`conns`、`Right2`、`DeliveredAs2`），用 `theories/HFXH2PairEx.v` 的两条故事给出否定结论，并对 `theories/HSH2Stop.v` 的 `obs_wire` 与 `theories/HSH2Proj.v` 的 `obs_chrono` 做判定比较，结论回写到 `theories/HSH2Cond.v` 的条件命名上。

<!-- entry architecture-relations 7426 -->
`theories/HSH2Line.v`（HS648）是第二组的收口：它把 `theories/HFXH2Msg.v`、`theories/HSH2Both.v`、`theories/HSH2Stop.v` 的三条一般结论合成一条「协议自己给的」定理，并把 `theories/HFXH2PairEx.v` 的两条代理故事引进来，作为「连接事件决定不了响应来源」的反面证据。

<!-- entry architecture-relations 7414 -->
`theories/HSH2Cond.v`（HS647）是本组的汇合点：它以 `theories/HSH2Stop.v` 的 `obs_wire` 为观察，用 `theories/HSH2Both.v` 的 `e1_read_all`、`e2_read_all` 把记录条件化归为执行上的条数事实，用 `theories/HSH2Proj.v` 的 `srv_of`、`ccovers` 作为服务器一侧的证据，再接 `theories/XOneH2.v` 的 `ideal`、`relabel`、`viol_of` 得到条件性的判定结论。

<!-- entry architecture-relations 7402 -->
`theories/HSH2Stop.v`（HS646）在 `theories/HSH2Both.v` 之上把控制事件接进观察：它用 `theories/HFXH2Msg.v` 的 `fronted_front`、`hears_fronted`、`same_seen` 排出「保留 ⊑ 读到 ⊑ 说过」的链条，用 `theories/HFXH2Unit.v` 的 `US_late` 规则与 `p_rst` 判断谁能留下未保留的残留，并把 `theories/XOneH2.v` 的 `reset`、`ccq`、`ccr` 接到这个带控制事件的投影上。

<!-- entry architecture-relations 7390 -->
`theories/HSH2Both.v`（HS645）把 `theories/HFXH2Same.v`（HF-X-V）经 `theories/HFXH2Msg.v` 的 `kept_said` 接到本组的投影上：它用 `theories/HFXH2Wire.v` 的 `carried_units`、`theories/HFXH2Msg.v` 的 `uinsts_carried` 与 `events_project`，把 `theories/HSH2Proj.v` 的 `obs_chrono` 逐流还原成客户端自己的事件，再用 `theories/XH2.v` 的 `sreq`、`srsp` 接到 `theories/XOneH2.v` 的观察上。

<!-- entry architecture-relations 7378 -->
`theories/HSH2Src.v`（HS644）用 `theories/HFXH2Msg.v` 的 `Delivered`／`Generated`／`delivered_said`、`theories/HFXH2Ex.v` 的 `lost` 与 `early` 两条执行，以及（为 F290）`theories/XOneH2.v` 的 `rw_id`、`viol_of` 与本组的 `theories/HSH2Proj.v`。它不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7366 -->
`theories/HSH2Weave.v`（第二组补充）的一般部分只用 `theories/HFXH2Msg.v` 的 `stream_units` 与 `events_of`，具体部分用 `theories/HFXH2Ex.v` 的 `crossing` 与驱动，并用 `theories/HSH2Pair.v` 的 `wire_exchange` 得到两条流各自的实例对。它不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7354 -->
`theories/HSH2Proj.v`（HS641 的补充）是本组与安全层之间的接缝文件：它一侧用 `theories/HFXH2Msg.v` 的 `kept_units`／`said_units`／`events_of`，另一侧用 `theories/HFH2AuditSession.v` 的 `observation`／`run` 与 `theories/XOneH2.v` 的 `h2obs`／`srv`／`X1Safe`，并借 `theories/XH2.v` 的书册引理走通审计运行。它不修改任一侧，也不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7342 -->
`theories/HSH2Two.v`（HS642）与 `theories/HSH2One.v` 用同一组接口：`theories/HFXH2Ex.v` 的驱动与帧构造、`theories/HFXH2Msg.v` 的 `Delivered`、`theories/HFXH2Unit.v` 的 `events_of`、`theories/HSH2Pair.v` 的 `wire_exchange`。它不碰 HTTP/1.1 一侧的任何文件，也不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7330 -->
`theories/HSH2One.v`（HS641）只用 `theories/HFXH2Ex.v` 的驱动（`told`、`ends_in`、`goes`、`told_runs`、`whole_last` 与帧构造 `head_`、`data_`、`pass_`）、`theories/HFXH2Msg.v` 的 `Delivered`、`theories/HFXH2Unit.v` 的 `events_of`、`theories/HSH2Pair.v` 的 `wire_exchange`，以及 `theories/HFXH2Into.v` 的 `from_wire`（把这条执行落回冻结域）。它不碰 HTTP/1.1 一侧的任何文件，也不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7318 -->
`theories/HSH2Pair.v`（HS640）只用 `theories/HFXH2Msg.v` 的 `Generated`／`Delivered`／`delivered_said`、`theories/HFXH2Wire.v` 的 `WRun`、`theories/HFXH2Into.v` 的 `into_run`／`shape`／`no_refusal` 与 `theories/HSH2Origin.v` 的 `H2Normal`。它不碰 HTTP/1.1 一侧的任何文件，也不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7306 -->
`theories/HSH2Origin.v`（HS639）只用 HF-X 冻结的 HTTP/2 接口：`theories/HFXH2Free.v` 的 `IRun`、`theories/HFXH2Into.v` 的 `Behaves`／`into_run`／`shape`／`no_refusal`、`theories/HFXH2Wire.v` 的 `WRun`、`theories/HFXH2Msg.v` 的 `Delivered`／`Generated`／`delivered_said`／`kept_said`。它不碰 HTTP/1.1 一侧的任何文件，也不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7294 -->
`theories/HSXConv.v`（HS638）只用 `theories/SORead.v` 的 `STRun`／`strun_steady`、`theories/HFConn.v` 的 `conn_ends`、`theories/HFClientConn.v` 的 `krun_inv`／`cfresh_inv` 与不变量字段 `ki_final`、`theories/HFMulti.v` 的 `received_written`／`vgroups_below`／`said_done`／`steady_minv`／`vdone_open`、`theories/HSGot.v` 的 `steady_said_sim`，以及 `theories/HSXIdx.v`、`theories/HSXPin.v` 的既有结论；非空性一侧引用 `theories/HSXFirst.v` 与 `theories/HSAfter.v` 的状态，字段一侧只读 `theories/SpRun.v`、`theories/Spec.v`、`theories/RField5.v`、`theories/SNField.v`、`theories/HFField.v` 的定义。不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7282 -->
`theories/HSXIdx.v`（HS637 第二部分）只用 `theories/HFConn.v` 的 `JStep`／`conn_ends`、`theories/HFClientConn.v` 的 `kstep_got`／`krun_inv` 与不变量字段 `ki_final`、`theories/SORead.v` 的 `jlab`／`recs`，以及 `theories/HSXTile.v`、`theories/HSXPin.v` 的既有结论；回归一侧引用 `theories/HSXFirst.v`、`theories/HSXMixed.v` 与 `theories/HSAnswer.v` 的 `framings_no_refusal`；语义一侧只用 `theories/HSGot.v` 的 `steady_said_sim` 与 `theories/SORead.v` 的 `strun_steady`，字段一侧只读 `theories/SpRun.v`、`theories/RField5.v`、`theories/SNField.v` 的定义。不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7270 -->
`theories/HSXSem.v`（HS637 第一部分）只用 `theories/SORead.v` 的 `kstep_got`、`owner_start`、`begins_unique_gtexts`，`theories/HSPipe.v` 的 `group_first`（底下是 `theories/HFCut.v` 的 `classify_read`），以及 `theories/HFConn.v` 的 `conn_ends`。它不经过 `HFDuplex.SentAs`，也不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7258 -->
`theories/HSXPin.v`（HS636）建在 `theories/HSXJoin.v` 的区间算术之上：它只用 `theories/HFMulti.v` 的 `GTexts`、`conn_exchange`，`theories/SORead.v` 的 `RecOK`、`owner_start`、`begins_unique_gtexts`，以及 `theories/HSXTile.v` 的客户端铺砌，自己不新增任何关于两端记录相等的假设。见证一侧引用 `theories/HFMultiEx.v` 与 `theories/HSProjEx.v` 的既有事实。不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7246 -->
`theories/HSXJoin.v`（HS635）分三层，彼此不交叉：区间算术层只谈自然数（`HSXJoin.STiles`、`HSXJoin.tilings_agree`），不提任何一端；服务器层只用 `theories/HFServerConn.v` 的 `server_replies_nopre` 与 `theories/HSProjResp.v` 的 `wrote_chunks`，不提客户端；前提交代层（`HSXJoin.Settled`）只谈序号，不比较任何字节。它不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7234 -->
`theories/HSXTile.v` 只用 `theories/SORead.v` 的标签与 `theories/HFClientConn.v` 的客户端步进，整条不提服务器记录；`theories/HSXMixed.v` 沿用 `theories/HSXPipe.v` 的运行骨架，换掉第二条请求与第二条响应，响应字节的合法性走 `theories/Server.v` 的 `resp_exec_sound`，裁决仍走 `theories/HSXNormal.v`。两者都不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7222 -->
`theories/HSXPipe.v` 重走 `theories/HFMultiEx.v` 的 `two_done` 那条双请求执行，改用 `theories/SORead.v` 的 `ST_step` 以取得客户端读取标签；观察的每一张表取自 `theories/HSXObs.v` 与 `theories/HSXViews.v` 的投影函数，区间序列用 `theories/HSAfter.v` 的 `seq_two`，裁决走 `theories/HSXNormal.v` 的 `normal_safe`／`normal_not_viol`。它不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7210 -->
`theories/HSXFirst.v` 只用 `theories/HSAfter.v` 的状态与步骤构件重走第一次交换，观察的每一张表取自 `theories/HSXObs.v` 与 `theories/HSXViews.v` 的投影函数，裁决走 `theories/HSXNormal.v` 的 `normal_safe`；它不修改 HF、HCC-X 或其他研究线的任何文件。

<!-- entry architecture-relations 7202 -->
`theories/HSXBegun.v` 把 `theories/HFServerConn.v` 的空闲拒绝规则与 `theories/HFDuplex.v` 的 `AnswersFor` 接到 `theories/HFXRun.v` 的事件执行上，域成员资格取自 `theories/HXTail.v` 的 `own_dom_range`，被否证的条件取自 `theories/HXRead.v` 的 `GenAfterBegun`；它不修改 HF、HCC-X 或其他研究线的任何文件。
<!-- entry architecture-relations 7201 -->
`theories/HSXNormal.v` 只对任意 `XOneH1B.hobs` 说话：它把「一个方向写出的每条消息都被完整读到」写成 `NormalDir`，由此推出该方向上候选的全部冲突子句与证据三项，再由 `NormalObs` 合成一般安全定理。它用 `theories/HSXObs.v` 的区间引理（`src_of_in`、`in_indexed`）与 `theories/HSXViews.v` 的视图完整性引理，但不依赖任何一条具体执行；非空实例按 HF 的记录手工装配，与运行的连接留给 HS-VI-B。

<!-- entry architecture-relations 7200 -->
`theories/HSXLife.v` 不造执行也不造观察：它只对任意 `XOneH1B.hobs` 说话，把六类生命周期终止各自对应到候选的一条子句上，所以任何一条被证明具有那个形状的执行都直接得到裁决。它用到 `theories/HSXHead.v` 只为给 SD-II F263 的一般结论配一个实例。

<!-- entry architecture-relations 7199 -->
`theories/HSXHead.v` 在 `theories/HSXViews.v` 之上只加一条执行：它重走 `theories/HSAfter.v` 那条联合步进，把客户端流水线上第二个请求换成 HEAD，服务器侧的状态原样复用（服务器从未读到那个请求），观察用 `theories/HSXObs.v` 的同一组装配函数造，所以两条执行的裁决差异只能来自视图比较本身。`hok_conn` 是本文件为了指明冻结版卡在 `h1bd` 一项而写的本地镜像，`theories/XOneH1B.v` 不改。

<!-- entry architecture-relations 7198 -->
`theories/HSXViews.v` 在 `theories/HSXObs.v` 之上只做视图：记录的形状（区间与键）由 `takes_of`、`writes_of` 以视图函数为参数，HS611–HS615 的记录是它们取 `theories/RResp5.v` 视图的实例，本文件另给从 `theories/Response.v` 自己的字段、正文与尾部字段造的视图；良构性的一般判据 `xobs_wf_crit` 只用 `theories/HSXObs.v` 已有的键与位置引理，所以两套视图共用同一个证明。

<!-- entry architecture-relations 7197 -->
`theories/HSXObs.v` 是本线接 HCC-X 的边界层：它只读 `theories/HFClientConn.v` 与 `theories/HFServerConn.v` 的状态，经 `theories/HSProjReq.v`、`theories/HSProjRead.v`、`theories/HSRview.v`、`theories/HSLayout.v`、`theories/HSDomRun.v` 的既有分量，装成 `theories/XOneH1B.v` 的 `hobs`；两端一致的那一步由 `theories/HSJoint.v` 的 `conn_read_at` 提供，候选文件本身不改。

<!-- entry architecture-relations 7196 -->
`theories/HSConverge.v` 把 `theories/HFServerConn.v` 的 `close_said_closes` 与 `theories/HSPre.v` 的 `told_not_reads` 接起来，说明目标子域的形状来自协议；第一问的非空实例取自 `theories/HSNoViol.v`、`theories/HSSides.v` 与 `theories/HSPre.v` 在同一条运行上的结论；`HSConverge.STExt` 是本文件自带的两状态运行关系，`strun_ext` 把它接回 `theories/SORead.v` 的 `STRun`。

<!-- entry architecture-relations 7195 -->
`theories/HSNoViol.v` 把 `theories/HSPrefix.v` 的 `tail_noviol` 作为出口，五项义务分别取自 `theories/HSPre.v`（`Resolves0`）、`theories/HSSides.v`（`StatOK`）、本文件（`FinalOK`）与 `theories/HSAfter.v`、`theories/HSDomRun.v` 已证的那两项，域成员资格取自 `theories/HSFinal.v` 的 `DomRange`。

<!-- entry architecture-relations 7194 -->
`theories/HSSides.v` 把 `theories/HSLayout.v` 的 `LayoutOk` 拆成服务器侧与客户端侧，`theories/HSSeam.v` 的状态码结论改挂在服务器侧那一半上，并用 `theories/HSDomRun.v` 的 `tags_srv` 给出服务器那一侧接缝的一般定理；正反两条见证的分量来源取自 `theories/HSDomRun.v`、`theories/HSLow.v` 与 `theories/HSPre.v`。

<!-- entry architecture-relations 7193 -->
`theories/HSPre.v` 把 `theories/HSAfter.v` 的那条运行重放到最终归档之前的状态，再接 `theories/HSProjSeq.v`（`gs_build`）与 `theories/HSResolve.v`（`prefix_tables`、`prefix_nonempty`）读出来源表，最后把 `theories/HSResolve.v` 的 `Resolves0` 装配搬到不看客户端模式的形式上，供 `theories/HSCond.v` 的条件定理使用。它不改 `theories/HSAfter.v`、`theories/HSCond.v` 以及任何既有文件。

<!-- entry architecture-relations 7192 -->
`theories/HSCond.v` 把 `theories/HSFinal.v`（域与 `FinalOK`）、`theories/HSResolve.v`（运行到 `Resolves0`）、`theories/HSLayout.v` 与 `theories/HSSeam.v`（布局、`StatOK`、`FunR`）接到 `theories/HSPrefix.v` 的 `tail_safe` 上，给出条件安全定理；它的具体执行取自 `theories/HSAfter.v` 与 `theories/HSDomRun.v` 已证的那几条。

<!-- entry architecture-relations 7191 -->
`theories/HSSeam.v` 重证 `theories/HSBrief.v` 与 `theories/HSSplit.v` 的两条分解并带上标签前缀，再接 `theories/HSPair.v` 的两条接缝；它的 `StatOK` 一段接在 `theories/HSLayout.v` 的 `LayoutOk` 上。已合入 main 的那三个文件一个字没有改动。

<!-- entry architecture-relations 7190 -->
`theories/HSLayout.v` 只依赖 HF 的两侧状态投影与 `HFOctets.RspOctets`，不碰 HCC 的定义：它把 `theories/HSAfter.v`、`theories/HSLow.v` 的两族运行的区间表都写成 `table_of`，再由 `layout_sound` 得到逐行的字节对应；`theories/HSRegress.v` 提供它用到的两个域成员资格。

<!-- entry architecture-relations 7189 -->
`theories/HSLow.v` 把 `theories/HSDomRun.v` 的运行构造与 `theories/HSAfter.v` 的观察层各抄一份并按第一条响应参数化，再用 `theories/HSStatus.v`（HF 对 HS-F235 的答复）里的 042 响应实例化，裁决走 `theories/HSNeeded.v` 的 `low_status_tail_viol`；运行一侧用 `SORead.STRun` 取标签，忠实性一侧对应 `HSDomRun` 为正面见证写的那四条。它不修改 HF 的文件，也不修改其他研究线的文件。`theories/HSRegress.v` 接在 `theories/HSFinal.v` 的 `DomRange` 上，把 `theories/HSDomRun.v` 的正面见证、`theories/HSBoth.v` 与 `theories/HSLayers.v` 的 OPTIONS 见证、以及 `theories/HSLow.v` 的 042 见证逐条在新域上重新判定。

<!-- entry architecture-relations 7188 -->
`theories/HSOnce.v` 把 `HFServerConn` 的两条事实（`idled_closes`、`server_shut`）接到 `theories/HSBrief.v` 与 `theories/HSPath.v` 的结果上，去掉第二条归属路线在前缀上的 `HFMulti.NoIdled` 前提；它的 `jrun_srun` 把 `HFConn.JRun` 的服务器一侧取成 `HFServerConn.SRun`。

<!-- entry architecture-relations 7187 -->
`theories/HSRange.v` 与 `theories/HSStatus.v` 是 HF 维护线对 HS-F235 的审查成果，收进本线：前者只依赖 HF 与基础模块（最上层是 `HFMulti` 与 `HFIngressTransaction`），后者另用 `HSClose`、`HSFixed`、`HSHccFix`、`HSBoth` 的例子。`theories/HSFinal.v` 把两者接到 `HSResolve.finalok_of_run` 上：收窄前提、消解一部分 101 条件、判定范围条件为域给不出，并另立 `DomRange`。

<!-- entry architecture-relations 7186 -->
`theories/HSPair.v` 把 `theories/HSSplit.v` 与 `theories/HSBrief.v` 的两处分解接到一起：一次归纳同时给出两个分解点，并用 `SORead.jlab` 在服务器步骤上为 `JNone`、以及 `HFLimits.sstep_log` 的两种情形，证明两个事件是不同的两步。它再经 `HSBrief.brief_attrib` 给出较早状态上的 `HSBrief.Attrib`，并把 `HSSplit.strip_hcci` 要的 `RHccI.inst_at` 相等归约到 `HSProjSeq.tables_of_run` 的结论上。

<!-- entry architecture-relations 7185 -->
`theories/HSPath.v` 把 `SOResp.recs_p` 的前提参数化成「一个可回溯的不变量来源」：一条沿 `HFConn.JStep` 回溯的律，加一条「在 `HFMulti.Steady` 的状态上给出 `HSBrief.Attrib`」的律。`HFMulti.Framings`（配 `HFMulti.framings_back`）与 `HSPath.Brief`（配 `HSBrief.plainly_jstep`、`HSPath.noidled_jstep`）各是一个实例，所以 `SOResp` 那条归属定理与 REF-X 的拒绝分帧条件在这里接上。它依赖 `theories/HSBrief.v` 的 `Attrib` 与两条供给定理，并经 `HSBrief.run_split_before_idle` 落到连接级 408 之前的前缀。

<!-- entry architecture-relations 7184 -->
- `theories/HSBrief.v` 是 HS 第一处直接用 REF 线成果的文件：它只从 `theories/RefRefusals.v` 取 `brief_minv`、`plainly` 与 `plainly_back`，其余都是本线自己的运行分解。它不改 REF 与 HF 的任何文件，也不改 `theories/HSResolve.v` 的前提——那边仍按 `Framings` 陈述，这边给出另一条到归属的路。

<!-- entry architecture-relations 7183 -->
- `theories/HSSplit.v` 把 `theories/HSPrefix.v` 的 `hcci_snoc_none` 与 `theories/HSBoth.v` 的 `hcci_transfer` 接到运行的分解上，不碰候选，也不碰 `theories/HSResolve.v` 的前提。它与 `theories/HSResolve.v` 的分工是：那边把 `RResolve.Resolves0` 归约到归属，这边把 `RHccI.HCCI qok (strip o c)` 归约到同一件事。

<!-- entry architecture-relations 7182 -->
- `theories/HSNeeded.v` 只用候选自己的结构：`RHccI.hcci_local` 把 `RHccI.HCCI` 换成三项（其中 `RHccI.LRespI` 是失败的那项），`RHop5.HCCIxR` 的两支给出「例外是唯一出路」，`HSPrefix.resolves_unique` 把「对每个解都失败」收成「对唯一解失败」。它不碰运行，也不碰 `theories/HSResolve.v` 的前提。

<!-- entry architecture-relations 7181 -->
- `theories/HSResolve.v` 站在三处既有结果上，不新造机器：`HSProjSeq.gs_build` 与 `HFMulti.received_recorded` 给前缀上的两侧相符，`HFMulti.written_out` 与 `HFServerConn.Replied` 给连接级那一组的形状，`SOResp.last_read_final` 给一组最后一条记录的响应。它只做一件新事：把这些接到 `theories/RResolve.v` 的例外条件上，并把 `theories/HSPrefix.v` 的五项义务按运行侧与表侧分开。

<!-- entry architecture-relations 7180 -->
- `theories/HSDomRun.v` 不新证裁决：它重走 `theories/HSAfter.v` 的 15 步与 `theories/HSEvent.v` 的 7 步，把 `SORead.STRun` 换成 `HSClose.JPathG`，于是服务器状态表随路径一起带出来，`HSHccFix.ExecRfc` 与 `HSBoth.DomBoth` 才有话可说。裁决部分直接引用 `HSAfter.after_safe` 与 `HSSafe6.idle_safe_views`，五项义务引用 `theories/RResolve.v` 与 `theories/HSPrefix.v` 的条件。

<!-- entry architecture-relations 7179 -->
- `theories/HSPrefix.v` 只在 `theories/HSHcc1.v` 的三条等价（`one_wf`、`one_complete`、`one_cons`）与 `theories/RResolve.v`、`theories/RHop5.v` 的消解规则之上做重排，不新证裁决，也不碰 `theories/HSSafe1.v` 的组表路线——组表要求 `HSOne.NoLoose`（`ig` 里没有 `None`），正是含连接级 408 的观察做不到的那一条。`theories/HSSafe6.v` 与 `theories/HSAfter.v` 的两条见证经 `idle_tail_iff`、`after_tail_iff` 挂到同一条定理上。

<!-- entry architecture-relations 7178 -->
- `theories/HSAfter.v` 不依赖 `theories/HSSafe4.v` 的组表：它直接按 `HSHcc1.one_wf`、`one_complete`、`one_cons` 列出的义务逐条做，所以它是「例外分支」的独立样本，和 `theories/HSSafe6.v` 的 `idle_safe_views`（零长度前缀）并列。推广到任意有限前缀时，两者应当被同一条定理覆盖。

<!-- entry architecture-relations 7177 -->
- `theories/HSBoth.v` 位于 `theories/HSShould.v` 之上，只依赖已有层：见证取自 `theories/HSClose.v` 的 `idle_head_witness`（HS-IV 为这个目的建的那条运行）与 `theories/HSLayers.v` 的 `dom_should_safe_no`，正常连接的结论改写自 `theories/HSSafe4.v` 的 `conn_projection_gs` 与 `theories/HSOne.v` 的 `hcci_qviews`，判定仍只调用 `HSHcc1.one_cons` 与 `RHccI.hccix_nil`。`DomBoth` 是新定义，但它不替换 `HSFixed.DomShould`：两者并列登记。

<!-- entry architecture-relations 7176 -->
- `theories/HSShould.v` 不新证任何底层事实：序号一级的归属直接调用 `theories/HSJudge.v` 的 `dom_keep_framings_strict`、`dom_should_framings_strict`，区间一级接 `theories/SONs.v` 的 `jrunk_rv`（SD-II-O 的结论），正常连接接 `theories/HSSafe4.v` 的 `run_normal_safe`。`theories/HSBoth.v` 在它之上只做三件事：把「域推不出 `Framings`」写成定理、把正常连接的结论改写成对每一份忠实投影都成立的形式、单列不含额外策略的双方 SHOULD 域。

<!-- entry architecture-relations 7175 -->
- `theories/HSLayers.v` 把 `theories/HSEvent.v` 与 `theories/HSGap.v` 的两条运行按 `theories/HSClose.v` 的 `JPathG` 再重建一次，这回换上更强的步骤性质（客户端 `NoDriftStep`、服务器 `BothStep RefusalStep CloseOn408`），因此同一条运行同时具有 `HSHccFix.ExecRfc`、`ExecPolicy` 与 `HSFixed.DomKeep`、`DomShould` 的形态；判定部分只调用 `HSDomains.opts_gap_at`、`HSEvent.cross_viol_gen` 与 `HCCv1.verdicts_disjoint`，不新证任何裁决。

<!-- entry architecture-relations 7174 -->
- `theories/HSEvent.v` 不改 HF、也不改 SD-II-O 的任何文件：它把 `theories/HSGap.v`、`theories/HFMultiEx.v` 与 `theories/HSIdle.v` 三条运行的步骤项照原样重建一遍，只把串联换成 `SORead.STRun` 与 `SOFour.JTr` 的步骤构造子 `ST_step`、`JT_step`，于是每一步都带上 `SORead.jlab` 的标签；`HSProjRead.ic_ev` 作用在标签上，再接到 `theories/HSSafe6.v` 的 `idle_safe_views`、`idle_gap_views` 与 `cross_viol`（经 `cross_viol_gen` 按读方结束标志一般化）上。`SOFour.JTr` 的步骤表本身用不到，`jt_more` 把它藏起来。

<!-- entry architecture-relations 7173 -->
- `theories/HSDomains.v` 把 `theories/HSGap.v` 的运行按 `theories/HSClose.v` 的 `JPathG` 重建一遍（同样的步骤项，只是把 `Begins`、`FinFrom` 与步骤性质分开传），因此同一条运行既有 `HSHccFix.ExecBase` 的形态也有 `ExecRfc` 的形态；判定部分只用 `HCCv1.verdicts_disjoint` 与 `theories/HSSafe6.v` 的 `idle_gap_views`、`hs274_hcc1_viol`。

<!-- entry architecture-relations 7172 -->
- `theories/HSGap.v` 不改 HF 的任何文件：它按 `theories/HFMultiEx.v` 里空闲 408 那条运行的步骤在 HS 这边重建一条同形状的运行（`K_start`／`K_write`／`K_arrive`／`K_final` 与 `W_take`／`W_answer`／`W_write`），只把请求换成 `OPTIONS *`，再接到 `theories/HSSafe6.v` 的 `idle_gap_views` 上。

<!-- entry architecture-relations 7171 -->
- `theories/HSCover.v` 建在 `theories/HSSafe4.v` 的 `conn_projection_gs` 之上，只补三件事：标签范围（`theories/HSProjJoin.v` 的 `ig_of`）、读取表的覆盖（`theories/HSProjReq.v` 的 `took_prefix_all`）、写方区间的界（`theories/HSProjOut.v` 的 `iw_in_out`）。`theories/HSFull.v` 不碰投影，只在 `HFDuplex.SentAs` 与 `Response.rsp_sim` 这两个 HF 关系之间划清界限，并用 `theories/HSIdle.v`／`theories/HSStrong.v` 的见证说明前者不够。

<!-- entry architecture-relations 7170 -->
- `theories/HSEnd.v` 只看两侧各自的状态字段（`s_write`、`c_mode`）与 HF 自己的计数不变量（`HFMulti.said_done`），再接到 `RResp5.rokc` 与 `theories/HSRview.v` 的 `rv_of` 上；它不经过投影装配，所以可以在 HS490 的陈述改写之前单独使用，也用在三条具体运行（`HFMultiEx.idle_crosses`、`HFMultiEx.two_k`／`two_s`、`HSIdle.lax_crossing_run`）上。

<!-- entry architecture-relations 7169 -->
- `theories/HSQstart.v` 只用两样东西：HF 自己的切点引理（`HFOctets.head_cut`、`HFOctets.req_octets`、`HFOctets.req_one_cut`、`HFServerRead.head_one`、`HFServerRead.head_strict_lenient`）与 HS 已有的区间对应（`HSJoint.WriteSpan`、`HSJoint.ReadSpan`、`HSJoint.conn_span_match`）。它不经过 `theories/HSOne.v` 的装配，因此可以独立于 HS490 的陈述使用；接回候选的那一步在 `start_views`，用的是 `theories/HSQview.v` 的 `qv_qok`。

<!-- entry architecture-relations 7168 -->
- `theories/HSSafe6.v` 取 `theories/HSHcc1.v` 的归约（`one_wf`、`one_complete`、`one_cons`）作为接口，自己构造观察（`oidle`、`ocross`）并接到 `theories/HFMultiEx.v` 与 `theories/HSIdle.v` 的运行上；它不经过 `theories/HSProjSeq.v` 的投影装配，因为这两条运行一条没有读出的请求、一条不是 `HFMulti.Steady`。

<!-- entry architecture-relations 7167 -->
- `theories/HSSafe5.v` 把 `theories/HSSafe4.v` 的条件安全定理接到 `theories/HFMultiEx.v` 与 `theories/HSProjEx.v` 的具体运行上；它用 `SORead.steady_strun` 把 `HFMulti.Steady` 的见证升为带事件的运行，再用 `HSProjRead.ic_ev_labels` 把客户端记录的标号限在那些请求上，除此之外不新增对投影层的依赖。

<!-- entry architecture-relations 7166 -->
- `theories/HSSafe4.v` 是 HS-V-B 的汇流点：它同时依赖候选一侧（`theories/HSOne.v` 的归约）、装配层（`theories/HSAsm.v`、`theories/HSSafe1.v`）与 HF 运行（`theories/HSProjSeq.v`、`theories/HSSafe3.v`）。它重做了一遍 `HSProjSeq.conn_projection_ev` 的构造（`conn_projection_gs`），只为把那里用过而没有导出的分组交出来；除此之外不改动投影层的任何文件。

<!-- entry architecture-relations 7165 -->
- `theories/HSSafe1.v` 合流：它把 `theories/HSOne.v` 的归约与 `theories/HSAsm.v` 的表性质接成一条结论，依赖面仍只有候选一侧与装配层。`theories/HSSafe2.v` 是簿记层（`HSProjJoin.ig_of` 的区间、按下标读数据），`theories/HSSafe3.v` 则第一次取 HF 运行作前提，用 `HSProjMeet.ic_meets_group` 与 `HFMulti.conn_responses` 读出每组的数据。

<!-- entry architecture-relations 7164 -->
- `theories/HSAsm.v`（HS490 装配第二部分）在 `theories/HSVtab.v` 之上按组造表：`one_group` 用 `H1Joint.spans_of` 与 `HSProjResp.ilens` 定一组的区间，`gtable` 把各组接起来并只给最后一组传结束决定；它对 `RHccI` 的使用只有 `RHccI.Seq`（经 `seq_nodup` 转成 `NoDup`），对运行没有依赖。

<!-- entry architecture-relations 7163 -->
- `theories/HSRok.v` 与 `theories/HSVtab.v`（HS490 装配第一部分）夹在 `theories/HSRview.v` 与装配之间：前者把 `HFDuplex.SentAs` 与 `RResp5.rokc` 的关系定清楚，后者给出造表的走法 `vtab` 并证出 HCC v1 对表的各项要求；两者都不依赖任何 HF 运行，运行只负责提供区间、方法与响应。

<!-- entry architecture-relations 7162 -->
- `theories/HSOne.v` 与 `theories/HSOneRun.v`（HS487–HS489）是装配层的上半：前者只依赖 `theories/HCCv1.v` 一侧与 `theories/HSQview.v`、`theories/HSQrun.v`，把观察沿值映射搬到视图类型并把 `HSHcc1` 的三条等价式归约到响应视图义务；后者把它接到 `theories/HSProjSeq.v` 的 `conn_projection_ev` 上，于是结论落在一条 HF 运行上。

<!-- entry architecture-relations 7161 -->
- `theories/HSQrun.v`（HS483–HS484）把 `theories/HSQview.v` 的视图结论落到执行上：前提只有 `HFConn.JRun` 与 `HSProjReq.ReqProj`，经 `HSProjReq.proj_sem` 取得 HF 的 `SpRun.req_sim`，再由 `HSQview.req_sim_eq` 或本层的 `req_sim_nosp`（经 `SpRun.sq_eq_nosp`）升到相等，最后用 `HSQview.qok_refl` 给出 `RField5.qok`。

<!-- entry architecture-relations 7160 -->
- `theories/HSProjSeq.v`（HS485–HS486）是两侧表良构性的那一层：读方一侧由 `SORead.jlab` 与 `SORead.kstep_cpos` 证出 `ic_ev_seq`，写方一侧由 `respspan_chain` 与 `theories/HSProjJoin.v` 的 `ig_of` 证出 `RHccI.Seq`，最后 `conn_projection_ev` 用 `theories/HSProjConn.v` 的 `proj_align`、`proj_sem` 与本层的两表相等重证 HS463 的结论，不再使用 `HSProjConn.ic_of`。

<!-- entry architecture-relations 7159 -->
- `theories/HSRview.v`（HS475）把 HF 的响应与 `theories/HCCv1.v` 固定的响应视图接起来：`rv_of` 造 `RResp5.rview`，边界经 `HFOctets.rsp_kind` 与 `Response.no_body`、`Response.tunnel`，方法经 `rv_meth_qv` 接到 `theories/HSQview.v` 的 `qv_of`，差额由 `HFDuplex.SentAs` 一侧的两条结果登记。

<!-- entry architecture-relations 7158 -->
- `theories/HSHcc1.v`（HS473）是 HS 与 `theories/HCCv1.v` 之间的接口层：`one` 用 `RHop4.single4` ＋ 空的 `crs` ＋ 空的客户端视图装出 `HCCv1.Observation`，`one_wf`、`one_complete`、`one_cons` 把 `HCCv1.WF`、`HCCv1.Complete`、`HCCv1.Consistent` 等价地归约到这一条连接上。它不依赖 HS 自己的任何执行结果。

<!-- entry architecture-relations 7157 -->
- `theories/HSProjJoin.v`（HS471–HS472）是两侧对接的那一层：`chunks_unique` 把 `theories/HSProjMeet.v` 的「存在一种切分」收紧为唯一，`ig_of` 从组数据造出写出侧的实例表并由 `inst_at_ig_of` 与 `RHccI.inst_at` 对接，`ev_meets_ig` 把它与 `theories/HSProjRead.v` 的 `ic_ev` 在每个已完成的组上对齐。它不改 `theories/HSProjConn.v` 的任何结论。

<!-- entry architecture-relations 7156 -->
- `theories/HSProjRead.v`（HS468–HS469）把 `SORead` 的事件模型接到 `RHccI` 的观察上：`ic_ev` 由 `SORead.recs` 产生 `ic`，`ic_ev_recs` 对接 `SOResp.recs_at`，性质来自 `SOResp.inst_attrib_rv`。`theories/HSProjMeet.v`（HS470）把它与 `theories/HSProjResp.v` 的服务器区间对上，中间件是 `piece_chunks`。

<!-- entry architecture-relations 7155 -->
- `theories/HSQview.v`（HS474）把 HF 的请求与 `theories/HCCv1.v` 固定的请求视图接起来：`qv_of` 从一方自己的请求造 `RField5.qview`，`qv_qok` 把 HF 的 `SpRun.req_sim` 连到 `RField5.qok`，`qv_full` 连到 `RField5.qfull`，目标身份经 `RCore5.tview_of`、`SNTarget.tclass_of`。

<!-- entry guide-paths 8532 -->

43. [`hs-iv-o-close-v1.md`](hs-iv-o-close-v1.md)：HS311–HS325 的报告。第 1 节是条件作参数的 `JPathG`，第 2–3 节是关闭条件对服务器与对客户端各做了什么，第 4 节是「读取停下之后日志不再增长」，第 5 节是连接自身记录与 **HS-F145 那个 OPEN 的关闭**，**第 6 节把第一个问题按客户端条件拆成三档（第一档 NO，另两档 OPEN），并分开说 408 路线上成立与未成立的四件事**，**第 7 节是前提身份的三层清点表（规范原文／HF 的形式化解释／HS 的充分条件）**，第 8 节是交付 SD-II 的两个方向，**第 9 节是 HS323 的两半与边界**。

<!-- entry guide-paths 8533 -->

44. [`hs-iv-p-attrib-v1.md`](hs-iv-p-attrib-v1.md)：HS326–HS345 的报告。第 1 节是三个执行域与最宽那一档的判定，**第 2 节是本轮主结果——拒绝条件的分类与 HS310c 前提的放宽**，第 3 节是跨端关闭保持在宽域上的 NO、不漂移两档的 OPEN，以及那条响应层引理的非循环路线，第 4 节是「只豁免末尾记录」放宽到什么程度、为什么现有归纳套不上，第 5 节把 `DomKeep` 与 `DomKeepSeen` 的剩余义务分开记，第 6 节是服务器等级弥补不了漂移的客户端（不漂移时的作用仍 OPEN），第 7 节是与 SD-II `InstAttribRV` 的共享见证与适用域差别，**第 8 节是三个问题的回答与判定表**，第 9 节是边界。

<!-- entry guide-paths 8534 -->

45. [`hs-iv-q-rhead-v1.md`](hs-iv-q-rhead-v1.md)：HS346–HS355 的报告，HS-IV-Q 的第一批。**第 1 节是头部这一层为什么能绕开分帧**（`Response.RHead` 不含方法参数，四步机证路线），第 2 节是跨端关闭保持的非循环证明，第 3 节是 `CloseKept` 只保留最终响应那部分，**第 4 节是服务器一侧对齐义务的消解与剩下的 `GotAtGroup`**，第 5 节是判定表的变化，**第 6 节写清楚说了什么、没说什么**（正文不在内、客户端读取位置未证、与 `HSFixed.close_not_kept` 的反例不矛盾），第 7 节是检查。

<!-- entry guide-paths 8535 -->

46. [`hs-iv-q-align-v1.md`](hs-iv-q-align-v1.md)：HS353 客户端一半与 HS359–HS360 的报告。第 1 节是客户端读取轨迹（十个构造子的归纳与两条切段引理），**第 2 节写清楚剩下的只有边界对齐、且它不该再被当作 `Framings` 的替身**，第 3 节是「输入非空」这个守卫为什么免费，**第 4 节是「读侧仍开」只在 400 上需要与 `Seen400Step`**，第 5 节是判定表的变化，第 6 节写清楚说了什么、没说什么，第 7 节是检查。

<!-- entry guide-paths 8536 -->

47. [`hs-iv-q-place-v1.md`](hs-iv-q-place-v1.md)：HS353a、HS354a、HS355a–b 与 HS356–HS358 的报告。**第 1 节是「同一字节起点读出同一个头部」**（两种情形的分法，以及为什么不需要读到末尾），第 2 节把起点写成两侧偏移量并给出带区间的条件 `GotAtOffset`，**第 3 节是归纳里框架一致性用在哪**（客户端只需连接自身记录、服务器只用在被答复的序号、`MixRun`），第 4 节是判定表，**第 5 节写清楚说了什么、没说什么**（偏移量相等未证、`MixRun` 不是执行域、服务器那一步没做、副本是刻意的），第 6 节是检查。

<!-- entry guide-paths 8538 -->
- 想知道**两个冻结域上到底还差什么**：读 `theories/HSTimeout.v`。它先用 `jpathg_keep` 把域的路径条件读成 `HFLimits.KeepPath`，经 `HFLimits.late_halts` 得到 408 在日志里的终局性，再把判定写成带全部前提的二值形式与三分分类（`keep400_cases`）。文件开头按 HS-F165 到 HS-F169 列出了**没有**证明的五件事，读结论前先读那一段。

<!-- entry guide-paths 8539 -->
- 想知道**现有不变量是不是比安全性质更强**：读 `theories/HSNeed.v`。`need_not_framings` 给出 `Framings` 失败而归属成立的见证，`strict_needs_only_gotinv` 指出性质只用到 `GotInv`，`gotinv_*_same` 指出哪些步骤根本动不了它。

<!-- entry guide-paths 8540 -->
- 想把**末尾那一条响应单独处理**：读 `theories/HSTail.v`。`gotinv_split_roundtrip` 给出按序号的拆分与合回，`gotinv_of_but_quiet` 给出末尾条款为空的两个条件，`idle_head_but` 是超时项落在这个形状里的例子。

<!-- entry guide-paths 8541 -->
- 想知道**现有不变量是否过强**的判定：读 `theories/HSStrong.v`。`head_desync_mid` 提出 HEAD 失步那条运行的中间状态，`desync_gotinv` 与 `desync_not_minvc` 在同一状态上把性质与不变量分开，`gotinv_not_minvc` 给出否定结论。

<!-- entry guide-paths 8542 -->
- 想看**客户端归纳最少需要什么**：读 `theories/HSDrift.v`。`client_step_idle_nodrift` 是不要级别的客户端步骤，`mixrund_minvc` 是由它得到的无条件不变量，`mixrun_mixrund` 说明去掉级别不丢运行。

<!-- entry guide-paths 8543 -->
- 想给**末尾那一条响应**找一个不依赖分帧的条款：读 `theories/HSHeadTail.v`。`sentas_split` 把 `SentAs` 拆成头部与正文两半，`sentas_of_head` 说记录无正文时只剩头部，`gotat_head_index` 是 HEAD 序号上的成品（只排除 101）。

<!-- entry guide-paths 8544 -->
- 想知道 `DomKeep`、`DomShould` 的判定**为什么**还开着：读 `theories/HSJudge.v`。`desync_not_free`、`lax_not_keep`、`rfc_desync_not_keep` 分别把三条已知反例排除在域外，三者用的是域的三个不同条件；`keep_judgement` 把它们和域内已证的部分合在一处。

<!-- entry guide-paths 8545 -->
- 想把末尾分离的条款沿运行推下去：读 `theories/HSKeepBut.v`。`GroupsKeep` 是服务器那一步要留下的组条件，`gotinvbut_server` 带过服务器步，`gotinvbut_file_advance` 带过客户端步；两处剩下的义务在 `keepbut_obligations` 里写明。

<!-- entry guide-paths 8546 -->
- 想知道「客户端从响应自己的起点开始读」这件事从哪里来：读 `theories/HSStart.v`。`read_starts_at_group` 从 `HSIdle.AheadC` 的组内支和 `HSAhead.minvc_aheadc` 推出同起点，`run_start_gotat` 与 `run_start_gotat_advance` 把它接到 `HSKeepBut.gotinvbut_file`、`gotinvbut_file_advance` 的义务上。

<!-- entry guide-paths 8547 -->
- 想看分离归纳在运行层上真正闭合的那个分支：读 `theories/HSFiled.v`。`run_file_gotinv` 与 `run_file_advance_gotinv` 是成品（后者是最终响应归档并推进序号的那一步，见 `owner_advance` 与 `final_filing_reachable`），`run_file_strict_head` 是它在 HEAD 上的形态（只排除 101），`groups_keep_answer` 处理停下的服务器仍答复 `s_pre` 的那一步。

<!-- entry guide-paths 8548 -->
- 想知道 HS-F170 那三类情形各自是什么状态：读 `theories/HSCases.v`。`HeadDecides` 是判定它们的谓词，`refusal_decides_iff` 说在拒绝上只有 HEAD 满足它，`three_classes` 是那张表。

<!-- entry guide-paths 8549 -->
- 想看冻结域判定所需证明的**形状**：读 `theories/HSInduct.v`。`ButRun` 是那条归纳，`butrun_strict` 是它配上豁免序号条款后的成品，`refusal_body_is_the_gap` 点名剩下两项义务里的第一项。

<!-- entry guide-paths 8550 -->
- 想看归属条款**为什么不需要按方法分类**：读 `theories/HSBody.v`。`AlignedAt` 与 `WroteFor` 是前提的两半（后者是方法相关的那一半，`starts_at_split` 写明拆分），`starts_at_sentas` 是由两半得到的条款（正文为前缀），`refusal_body_closed` 是带正文方法拒绝上的那一句，`alignment_is_what_is_left` 是缺口。

<!-- entry guide-paths 8551 -->
- 想看归纳义务**真的由 HF 转换推出**的那一条：读 `theories/HSGroups.v`。`sstep_said_pre` 是十个构造子的形状，`vgroups_grow_at` 是无前提的单调性，`sstep_groups_keep` 是义务本身，`butrun_server_step` 是它接到 `HSInduct.ButRun` 上的形态，`owner_bound_not_free` 是「那条前提不是白给的」那个反例。

<!-- entry guide-paths 8552 -->
- 想看**客户端的步**怎么接进分离归纳：读 `theories/HSClient.v`。`kstep_got_owner` 是十个客户端构造子到四种形状的分类，`butrun_client_step` 是客户端一步，`butrun_step` 是两侧合起来的一步（前提按转换类型分配），`quiet_from_fresh` 是从 `jfresh` 出发的静默步回归，`step_obligations_named` 是两项逐步充分条件的陈述。同一个文件里 `jrun_final_step` 与 `final_filing_step` 是 HS-F184 要的那条绑定陈述，`SameStart` 与 `same_start_aligned` 是 HS-F186 的语义边界。

<!-- entry guide-paths 8553 -->
- 想知道**序号界到底用在哪一步**：读 `theories/HSLocal.v`。`groups_keep_pre_nil` 与 `groups_keep_pre_final` 是两种无条件成立的情形，`sstep_groups_keep_local` 是局部化后的义务，`keep_failure_needs_unfinished_early` 是「要出问题只能出在未完成的提前响应组上」，`owner_bound_failure_is_not_keep_failure` 是 HS-F188 要求分开登记的那两件事。

<!-- entry guide-paths 8554 -->
- 想看 HS-O52 怎么接进来：读 `theories/HSFramed.v`。`server_step_local` 是接口命题的证明，四条 `_now` 推论是去掉前提之后的原陈述，`strict_without_interface` 是其中最强的一条。

<!-- entry guide-paths 8555 -->
- 想看 Idled–HEAD 这一支还差什么：读 `theories/HSIdleHead.v`。`HeadReadAt` 是这一支需要的全部，`butrun_head_file` 是不带方法条件的归档步，`butrun_head_strict` 是运行层结论，`HeadGroupSingle` 与 `idle_head_obligation_named` 是留下的那条义务。

<!-- entry guide-paths 8556 -->
- 想看空闲序号两侧各判成了什么：读 `theories/HSIdleAnswer.v`。`head_group_single_not_necessary` 是无条件要求那一组存在的反例，`replied_idle_group` 是已答复时那一组的形状（单条、408、头部字节），`idle_record_408` 与 `idle_record_single` 是客户端那边的判定，`filed_needs_group` 是「没有响应组就不可能有归档」（单向），`group_single_without_filing` 是「那一组在而客户端没归档」的可达见证，`butrun_step_local_guarded` 与 `groups_keep_owner_said_at` 是接口整改。注意带 `HFMulti.GotInv` 的那几条都是条件性的（HS-F198）。

<!-- entry guide-paths 8557 -->
- 想看服务器空闲掉一个 HEAD 之后会怎样：读 `theories/HSIdleFrozen.v`。`idle_head_not_idle_framings` 是支点（任何运行上该条件都失败），`locrund_idle_head_is_frozen` 是冻结结论，`idle_head_rules_out_locrund_route` 是「这条路线从该状态起走不通」的负面结果，`idle_head_gap_is_the_pre_group` 是一个带 `HFMulti.GotInv` 的情形二分（条件性的，不是对冻结命题的归结）。

<!-- entry guide-paths 8558 -->
- 想看空闲记录与提前响应组为什么不能并存：读 `theories/HSIdlePre.v`。`PreAt` 是那条不变量，`sstep_pre_at` 是逐构造子的检查，`idled_no_pre` 是结论，`idle_record_408_any` 是去掉序号界之后的 408 判定。读取规则那一侧的依据是 `R1_idle`、`R1_rest` 与 `W_early`。

<!-- entry guide-paths 8559 -->
- 想看归属沿运行怎么保持：读 `theories/HSKeepStrict.v`。`sstep_groups_grow` 是单调性的根据，`sstep_strict` 与 `kstep_strict_nofile` 是两类保持步，`strict_lost_only_when_filing` 是「只可能在归档步丢失」，`fileok_iff_strict` 是整配置归属与单步条件的等价，`dom_keep_not_fileok` 是「冻结域不强制 `FileOk`」的见证。注意等价是按配置量化的，判定冻结域不能走这条路（HS-F202、HS-F203）。

<!-- entry guide-paths 8560 -->
- 想知道 HS 现在手上有什么、还缺什么：读 [`hs-iv-v-review-v1.md`](hs-iv-v-review-v1.md)。第 1 节是最强结论（请求方向要看 `HSJoint.hs_conn_no` 与 `HSJoint.hs_conn_out_no`，不是只看 `HSMain.hs_h1_no`），第 2 节把剩余义务写成四条命题并说明 `FileOk`、来源对应与 `RHccI.LRespI` 三者未证等价，第 3 节是见证与反例各自证明了什么、不证明什么，第 5 节是当前判定表。

<!-- entry guide-paths 8561 -->
- 想知道 HS-V 用的是哪一版候选、哪个执行域、什么解释策略：读 `theories/HSHccFix.v`。`HSafe`／`HViol`／`HGap`／`HIll` 是四值裁决在本实例上的名字，`hcci_parts` 是要分头处理的三项分解，`ExecBase`／`ExecRfc`／`ExecPolicy` 是三层执行域，`hok` 是解释策略。做投影时请从 `HSJoint.WriteSpan`、`HSJoint.ReadSpan`、`HSJoint.conn_span_match` 与 `HFConn.conn_requests` 入手。

<!-- entry guide-paths 8562 -->
- 想知道 HF 的执行怎么变成 HCC 的观察：读 `theories/HSProjReq.v`。`qspan` 是字节区间（由 `HSJoint.ncut` 决定，不是投影的自由选择），`iw_of`／`ir_of` 是请求两侧的列表，`iw_of_faithful`／`ir_of_faithful` 是它们的忠实性，`ReqProj` 是「这个观察是这次执行的请求投影」，`proj_align`／`proj_sem` 是只靠 `HFConn.JRun` 得到的两条主结论。要看哪些情形被排在断言之外，读 `NoPartial`、`NoLateTook` 与 `bodying_not_reqproj`。

<!-- entry guide-paths 8563 -->
- 想知道组里的单个响应各占哪一段字节：读 `theories/HSProjResp.v`。`wrote_chunks` 是划分的来源（`HFDuplex.Wrote` 自己的归纳），`ilens`／`H1Joint.spans_of` 是区间，`resp_instance_spans` 是主定理，`group_inst_count` 把它换成候选的 `RHccI.inst_at` 说法。

<!-- entry guide-paths 8564 -->
- 想知道整条连接的响应区间列表是怎么来的：读 `theories/HSProjIg.v`。`IgSpec` 是这份列表要满足的六个条件，`gtexts_ig` 是构造，`resp_span_ig` 是接到 `HSAnswer.RespSpan` 的入口；`slice_app`、`excl_app`、`nonempty_app` 是归纳步里用到的三条辅助结论。

<!-- entry guide-paths 8565 -->
- 想知道客户端那一侧的响应记录怎么拿到区间：读 `theories/HSProjIc.v`。`tagged_ic` 是记录表的构造，`group_records_spans` 是主定理（含「区间在未读尾巴之前结束」这一条，说明读取真的发生过），`group_lrespi_at` 是它对 `RHccI.LRespI` 的直接贡献。

<!-- entry guide-paths 8566 -->
- 想知道观察为什么良构（而不是被假定良构）：读 `theories/HSProjWf.v`。`qspan_seq` 是请求侧区间顺序性的核心，`reqproj_obswf` 是它对 `RHccI.ObsWF` 的贡献，`group_known` 是 `RHccI.Known` 的单组形态。

<!-- entry guide-paths 8567 -->
- 想知道连接级响应（例如空闲 408）怎么投影、以及它为什么会让候选判 `¬HCCI`：读 `theories/HSProjNone.v`。`IgTagOk` 是标签的忠实性条件（HS459 漏掉的那一条），`idle_forces_none` 是它在空闲序号上的后果，`idle_record_not_hcci` 是候选的判定——按 SD-II 的 R-III-7，那是候选误判而不是协议缺陷。

<!-- entry guide-paths 8568 -->
- 想知道一次 HF 执行怎么变成一份完整的观察、候选又怎么判它：读 `theories/HSProjConn.v`。`conn_projection` 是拼装与判定，`conn_projection_safe` 是裁决，条件表在报告 `docs/hs-v-a-conn-v1.md` 第 3 节——尤其注意那条完整性前提为什么必须写出来。

<!-- entry guide-paths 8569 -->
- 想看具体见证：正常执行读 `theories/HSProjEx.v`（`one_safe`、`two_safe`），差异回归读 `theories/HSProjDiff.v`（`idle_joint`）。后者是 HS-V 要求的联合反例，读它之前请先看报告里的不可转移声明。

<!-- entry guide-paths 8570 -->
- 想知道 HS-V-A 的结论哪些要打折扣：读 [`hs-v-b-fix-v1.md`](hs-v-b-fix-v1.md) 的第一节，每一项整改后面都给了 `theories/HSProjFix.v` 里对应的那条定理；再回看 `hs-v-a-conn-v1.md` 改正后的条件表。

<!-- entry guide-paths 9165 -->
- 想知道「冻结的归属提取到底能不能看出响应是为谁生成的」：读 `theories/HSH3Made.v` 的 `read_then_answers` 与 `unread_then_stray`（三种来源、同一条投影、同一个事实），未读取那一侧的执行怎么造的看 `ahead_events` 与 `ahead_is_a_run`，写出时间与生成时间的区别看 `grounded_not_from_wire`，再看 [`hs-vi-c-h3made-v1.md`](hs-vi-c-h3made-v1.md) 第四节——**哪些已证、哪些未证、为什么不改冻结定义**。

<!-- entry guide-paths 9177 -->
想看「判定的前提还剩什么」，从 `theories/HSH3Turn.v` 读起：先 `HSH3Turn.prompted_drained`（`HFXH3End.Prompted` 的内容），再 `HSH3Turn.Settled` 与 `HSH3Turn.settled_promptly`（把记账换成义务），然后 `HSH3Turn.settled_no_desync`（换掉之后的判定）。想看 `TRConn3.In_turn` 卡在哪里，读 `HSH3Turn.unasked_undelivered`，再回头看 `theories/HSH3Made.v` 的 `HSH3Made.ahead_not_in_domain`：那条执行正是「到达了但没读」的样子，而它不在合规域里。

<!-- entry guide-paths 9189 -->
想看「`In_turn` 为什么去不掉」，读 `theories/HSH3Blind.v`：先 `HSH3Blind.blind_order` 与 `HSH3Blind.blind_request_arrived`（这条执行把什么换了位置、响应写出时请求到了没有、读了没有），再 `HSH3Blind.blind_is_a_pair`（它在域里），然后 `HSH3Blind.blind_not_in_turn` 与 `HSH3Blind.blind_desync3`（去掉前提之后的后果）。要看这一项前提的另一面，回到 `theories/HSH3Turn.v`。

<!-- entry guide-paths 9249 -->
想看「三个 HTTP 版本在这个问题上的异同」，读 `theories/HSVers.v`：先 `HSVers.versions_table`（六条否定并排），再回到报告 [`hs-vi-d-sum-v1.md`](hs-vi-d-sum-v1.md) 的四张表——协议给出的关联保证、还需要的端内部事实、无失步的充分条件、尚未完成的义务。想看 HTTP/1.1 这一侧怎么来的，读 `HSDSd21.zt_is`（同一条线路上四种登记的判定）再读 `HSVers.h1_plus_not_on_use`。想知道这些否定结论在换执行域时怎么继承，读 `HSVers.not_settles_grows` 与 `HSSeen.settles_domain`。

<!-- entry guide-paths 9237 -->
想看「HTTP/2 的 SD 2.1 判定落在哪一层」，读 `theories/HSH2Made.v`：先 `HSH2Made.plus_split2`（判定拆成投影一块与归属一块），再 `HSH2Made.two_part_free`（那对见证上投影一块不成立，差别全在归属），最后 `HSH2Made.h2_levels` 与 `HSH2Made.shape_wire`。它与 HTTP/3 的 `theories/HSH3Seen.v` 是同一套语言，可以对照着读。

<!-- entry guide-paths 9225 -->
想看「HTTP/2 上线路决定什么」，读 `theories/HSH2Seen.v`：先 `HSH2Seen.wire_of` 与 `HSH2Seen.said_wire`（什么留在投影里，为什么说过的话是它的函数），再 `HSH2Seen.one_unread` 与 `HSH2Seen.one_same_wire`（同样的字节，少一次读），最后 `HSH2Seen.h2_table`。要的接口写在报告第三节。

<!-- entry guide-paths 9213 -->
想看「哪些安全性质要端点内部证据」，读 `theories/HSH3Seen.v`：先 `HSH3Seen.plus_split`（SD 2.1 判定的四项拆成记录的三项与归属一项），再 `HSH3Seen.mix_part_free`（HS678 那对执行上前三项都不成立，差别全在归属），最后 `HSH3Seen.seen_table`（三层的汇总与严格可分）。一般部分只看 `HSSeen.Settles` 与 `HSSeen.settles_read` 两条即可，它们不涉及 HTTP；要知道结论能不能搬到别的执行域，看 `HSSeen.settles_domain` 与 `HSH3Seen.grounded_table`。

<!-- entry guide-paths 9201 -->
想看「来源登记能不能由线路决定」，读 `theories/HSH3Lanes.v`：先 `HSH3Lanes.mix_two_sources`（同一投影两种来源，只有一种是 `HXMade3.Own_stream`），再 `HSH3Lanes.blind_no_own` 与 `HSH3Lanes.blind_answer_elsewhere`（盲答执行上这一种不可达，来源必然是别的流），最后 `HSH3Lanes.mix_two_verdicts`（同一连接、同一种使用，两种 SD 2.1 判定）与 `HSH3Lanes.message_plus`（哪一类失步与登记无关）。要看构造器本身，回到 `theories/HXMade3Put.v`；要看盲答执行怎么建的，回到 `theories/HSH3Blind.v`。

<!-- entry guide-paths 9153 -->
- 想知道「读方提前宣告消息完整算不算失步」：读 `theories/HSH3Early.v` 的 `part_early_desync3`（算，YES）与 `part_early_not_core`（核心不成立，NO），一般形式看 `declare_short_desync`，判定点看 `part_early_put` 与 `part_early_got`（12 个八位组对 9 个），为什么不需要等价式看 `part_early_full_frames` 一段，再看 [`hs-vi-c-h3early-v1.md`](hs-vi-c-h3early-v1.md) 第一节到第三节——**它是 SD 2.0 定义下的失步判定，不是规范违反判定**。

<!-- entry guide-paths 9141 -->
- 想知道「HTTP/3 的响应到底凭什么算作某个请求的响应」：读 `theories/HSH3Why.v` 的 `answers_same_stream`（同一流号）、`answers_request_first`（响应开始时请求已读到一个单元）与 `answers_from_any_request`（**这就是全部前提，所以它不是生成关系**），归属与「请求已读完」的界线看 `asked_by_needs_one_unit` 与 `asked_by_without_done`，四条执行的具体事实看 `fit_answers` 一组与 `cut_no_answer_zero`，再看 [`hs-vi-c-h3why-v1.md`](hs-vi-c-h3why-v1.md) 第三节与第五节（缺口的范围与规范审查）。

<!-- entry guide-paths 9129 -->
- 想知道「HTTP/3 的这几条执行到底安不安全」：读 `theories/HSH3Safe.v` 的 `fit_verdict`、`part_verdict`、`mix_verdict`、`cut_verdict`（四条都是 `Core` YES、`Desync3` NO），判定怎么拼出来的看 `verdict_from_domain`，一般结果看 `no_unsourced`（没有无来源消费）与 `sound3_from_fit`，提前声明为什么判不了看 `part_early_not_prompted` 与 `part_early_not_done_then`，再看 [`hs-vi-c-h3safe-v1.md`](hs-vi-c-h3safe-v1.md) 第一节到第四节——**尤其是它属于哪一层执行域**。

<!-- entry guide-paths 9117 -->
- 想知道「已经形成的消息实例会不会消失、什么时候当前的事件表不再是消息」：读 `theories/HSH3Keep.v` 的 `old_reading_not_monotone`（旧读法会丢）、`pend_keeps`（新读法保住）、`formed_mono`（形成过就一直成立）与 `pend2_breaks`（消息结束后再读到帧则当前事件表失效），结构与语义合法的分界看 `upto_is_shape`、`accepted_is_more` 与 `pend3_malformed`，再看 [`hs-vi-c-h3keep-v1.md`](hs-vi-c-h3keep-v1.md) 第一节到第三节。

<!-- entry guide-paths 9105 -->
- 想知道「HS 的执行怎么接到冻结的 SD 2.0 上、哪些事实是白拿的」：读 `theories/HSH3Core.v` 的 `lift_ends`（执行加声明即连接）、`one_way_in`／`one_way_pair`（`One_way` 来自读方义务）、`full_frames_of`、`can_end_is_read_complete`（声明要的是读方读完），四条执行的等价式看 `fit_core_iff`／`part_core_iff`／`mix_core_iff`／`cut_core_iff`，逐项登记看 [`hs-vi-c-h3core-v1.md`](hs-vi-c-h3core-v1.md) 第五节。

<!-- entry guide-paths 9093 -->
- 想知道「写方结束了没有、读方读完了没有、消息成形了没有」这三件事怎么分开：读 `theories/HSH3Live.v` 的 `WriterEnded`／`ReadComplete`／`ReaderMessage` 与 `life_cases`，最小见证看 `fin_not_read`，单调性看 `later_pending_erases`（旧读法为假）与 `instance_never_erased`（新读法成立），三个阶段的执行看 `theories/HSH3Part.v` 的 `par_stage_a`／`par_stage_b`／`par_stage_c` 与 `par_old_whole_at_b`，再看 [`hs-vi-c-h3live-v1.md`](hs-vi-c-h3live-v1.md) 第一节到第五节。

<!-- entry guide-paths 9081 -->
- 想知道「读方手里到底有没有这条消息、它由哪些读取构成」：读 `theories/HSH3Read.v` 的 `reads_as` 与 `reads_as_sound`，三态看 `ReaderNone`／`ReaderPart`／`ReaderWhole`，交付时间与结构的分离看 `fit_delivery_after_data`，存在性谓词与取消那条执行看 `theories/HSH3Hold.v` 的 `ReaderMessageExists` 与 `cut_zero_writer_whole_reader_none`，再看 [`hs-vi-c-h3read-v1.md`](hs-vi-c-h3read-v1.md) 第二节到第七节。

<!-- entry guide-paths 9069 -->
- 想知道「哪些读取构成同一条 HTTP 消息」：读 `theories/HSH3Msg.v` 的 `one_instance_per_direction` 与 `content_pieces`，读方那一侧看 `reader_instance` 与 `reader_instances`，写方装得出而读方没有实例的那种执行看 `cut_zero_no_instance`，再看 [`hs-vi-c-h3msg-v1.md`](hs-vi-c-h3msg-v1.md) 第一节到第五节。

<!-- entry guide-paths 9057 -->
- 想知道「一个字段段什么时候算被阻塞、什么时候才能交付」：读 `theories/HSH3Blk.v` 的 `wait_iff`、`table_needs_instruction` 与 `delivery_needs_table`，预算看 `blocked_within_budget`，三条执行的实例看 `fit_blocked_state`、`mix_blocked_state`、`cut_blocked_state`，再看 [`hs-vi-c-h3blk-v1.md`](hs-vi-c-h3blk-v1.md) 第一节到第五节。

<!-- entry guide-paths 9045 -->
- 想确认「反序完成」是不是消息层的结论：读 `theories/HSH3Fin.v` 的 `fin_upto4`、`fin_order` 与 `fin_four_complete_early`，两条完整交换看 `fin_exchange_zero`、`fin_exchange_four`，不带 content-length 的 200 为什么合法看 `a4_valid`，再看 [`hs-vi-c-h3fin-v1.md`](hs-vi-c-h3fin-v1.md) 第一节到第三节。

<!-- entry guide-paths 9033 -->
- 想看「一条流被取消之后会怎样」：读 `theories/HSH3Cut.v` 的 `cut_events` 末尾四个事件与 `cut_after_abandon`、`cut_no_more_reads`，取消是否仍然合规看 `cut_is_a_pair`，另一条流看 `cut_stream4_whole`，再看 [`hs-vi-c-h3cut-v1.md`](hs-vi-c-h3cut-v1.md) 第一节到第四节。

<!-- entry guide-paths 9021 -->
- 想一步拿到「这个字段段是从哪段字节来的、会不会被第二次交付」：读 `theories/HSH3Src.v` 的 `delivery_source`（六项结论写在一条里），具体数字看 `fit_request_source` 与 `mix_second_source`，再看 [`hs-vi-c-h3src-v1.md`](hs-vi-c-h3src-v1.md) 第一节与第二节。

<!-- entry guide-paths 9009 -->
- 想看「一条流被阻塞时另一条流照常走完」：读 `theories/HSH3Mix.v` 的 `mix_t` 与 `mix_answers_in_reverse`、`mix_blocked_does_not_block`，两条流为什么是异质的看 `mix_blocked_vs_static`，再看 [`hs-vi-c-h3mix-v1.md`](hs-vi-c-h3mix-v1.md) 第二节与第三节。

<!-- entry guide-paths 8997 -->
- 想知道「位置」在流上到底对应哪一段字节：读 `theories/HSH3Byte.v` 的 `span_start`、`span_stop` 与 `place_bytes`，不重叠看 `place_once`，具体数字看 `fit_client_spans`，再看 [`hs-vi-c-h3byte-v1.md`](hs-vi-c-h3byte-v1.md) 第二节到第四节。

<!-- entry guide-paths 8985 -->
- 想知道「同一个字段段会不会被交付两次」：读 `theories/HSH3Once.v` 的 `src_inv`（四项不变式）与 `delivered_once`，放弃流那一条看 `stays_gone` 与 `abandoned_not_delivered`，再看 [`hs-vi-c-h3once-v1.md`](hs-vi-c-h3once-v1.md) 第二节与第四节。

<!-- entry guide-paths 8973 -->
- 想看一条**真的在编码和解码**的 HTTP/3 交换：读 `theories/HSH3Fit.v` 的 `fit_t`（50 个事件）与 `fit_compliant_exchange`（本轮验收合成的一条），阻塞看 `fit_blocks_then_delivers`，执行域为什么不再需要 `CountWindow` 看 `H3Fit` 与 `fit_window`，再看 [`hs-vi-c-h3fit-v1.md`](hs-vi-c-h3fit-v1.md) 第三节与第八节。

<!-- entry guide-paths 8961 -->
- 想知道 HTTP/3 两端对字段的解释在什么条件下一致：读 `theories/HSH3Same.v` 的 `H3Both`（加强后的域：两端按规则出入、同一最大容量、计数在窗口内）与 `fields_as_declared`（交付的字段就是写方声明的字段），再看 [`hs-vi-c-h3same-v1.md`](hs-vi-c-h3same-v1.md) 第一节的前提与第五节「本轮没有建立什么」。

<!-- entry guide-paths 8949 -->
- 想知道 HS 的分帧条件与 SD-2.0 统一核心是什么关系：读 `theories/HSBlind.v` 的 `head_known_ends`（HS 的条件足以给出 SD 的响应结束）、`head_known_core`（再加三项事实给出整个核心）与 `blind_without_head_known`（反过来由 SD 的见证读出 HS291 的三条否定），再看 [`hs-vi-c-blind-v1.md`](hs-vi-c-blind-v1.md) 第四节的合论与第七节的局限。

<!-- entry guide-paths 8937 -->
- 想确认见证没有被内容相等或顺序巧合掩盖：读 `theories/HSH3Two.v` 的 `two_requests_reverse_order` 与 `answered_in_reverse`，字段块的可解析性读 `blocks_parse`，再看 [`hs-vi-c-h3two-v1.md`](hs-vi-c-h3two-v1.md) 第七节——归属为什么仍然没有建立。

<!-- entry guide-paths 8925 -->
- 想看一条真正载有请求与响应的 HTTP/3 执行：读 `theories/HSH3One.v` 的 `one_request_carried_whole`（一条语句收齐），再按 [`hs-vi-c-h3one-v1.md`](hs-vi-c-h3one-v1.md) 第四节看它停在哪里——字段一致是构造如此，不是被执行强制。

<!-- entry guide-paths 8913 -->
- 想知道 HTTP/3 的请求与响应对到了哪一步：读 `theories/HSH3Inst.v` 的 `DirId`（只到方向级身份）与 `exchange_is_on_a_request_stream`（只是交换定义的结构性质，实际归属 OPEN），再看 [`hs-vi-c-h3inst-v1.md`](hs-vi-c-h3inst-v1.md) 第二、三节——归属的 OPEN 项与撤回的分水岭判断，以及帧与事件之间的 QPACK。

<!-- entry guide-paths 8901 -->
- 想知道 HTTP/3 这一段在说哪些执行：先读 `theories/HSH3Dom.v` 的 `H3Dom`（域本身）与 `stream_kinds`（标识符的三组），再读 `read_is_prefix`（传输无条件承载流身份）、`units_carried`（单元切分要两端合规）与 `reading_not_carried`（读法不被承载），最后看 [`hs-vi-c-h3dom-v1.md`](hs-vi-c-h3dom-v1.md) 第二节的语义范围与第七节的局限。

<!-- entry guide-paths 8889 -->
- 要把 HTTP/2 的事实接到别处（SD 的协议实例、QA、实现差分）：从 `theories/HSH2Face.v` 的 `h2_protocol_facts` 与 `h2_observation_facts` 读起，它们与核心候选无关；接口**不**提供的那几项列在 [`hs-vi-c-h2face-v1.md`](hs-vi-c-h2face-v1.md) 第二节。

<!-- entry guide-paths 8877 -->
- 想知道观察提取能不能信：读 `theories/HSH2Cut.v` 的 `cut_on_a_run`（切分与执行对应的四件事）与 `subs_front_run`（提取保持执行前缀，无旁条件），再读 `theories/HSH2Layer.v` 的 `no_silent_drop`（丢弃必有本端重置，所以信息在控制事件里）。

<!-- entry guide-paths 8865 -->
- 想知道 HTTP/2 的消息生命周期能给到哪一步：读 `theories/HSH2Core.v` 的 `said_living`（承诺序列是活的）、`phase_ends`（END_STREAM 即终局），再读 `subs_front`（提取保持执行前缀，终局性必须取自消息种类）与 `early_final_then_reset`、`nothing_after_final`（合法的「答完再重置」只给出条件结论，映射未定）。

<!-- entry guide-paths 8853 -->
- 想知道审计观察看不到什么：读 `theories/HSH2Bound.v` 的 `origin_not_from_conns`（代理来源不可由连接观察确定）、`no_reset_same_obs` 与 `gives_up_states`（两种投影何时等价、何时不等价），以及 `gives_up_open`（合法中止被记下来了，但判定并未因此完整）。

<!-- entry guide-paths 8841 -->
- 想一眼看到 HTTP/2 这一组的分界线：读 `theories/HSH2Line.v`（四条）与 [`hs-vi-b-h2done-v1.md`](hs-vi-b-h2done-v1.md) 的第一节表格——哪一层由连接事件决定、哪一层要忠实性条件、哪一层必须换到记录了来源的代理层。

<!-- entry guide-paths 8829 -->
- 想知道「协议能独立保证到哪一层」：读 `theories/HSH2Cond.v` 的 `Faithful`（条件逐条命名）、`srv_is_ideal`（服务器记录就是理想记录）与 `attribution_forced`（P₃b 的一般形式），再读同一文件开头关于 P₃c 与无条件 `Safe` 的两段。

<!-- entry guide-paths 8817 -->
- 想知道合法中止与通信缺失怎么区分：读 `theories/HSH2Stop.v` 的 `residue_cases`（残留的两种来源）、`dropped_was_reset`（未保留的残留必定带着读方自己的重置）与 `abort_is_recorded`（判据把中止报成 `Aborted`）。

<!-- entry guide-paths 8805 -->
- 想知道 HTTP/2 的双端解释一致到底证到了哪一步：读 `theories/HSH2Both.v` 的 `both_front`（命题 B，一般结论）、`e1_general` 与 `e2_general`（安全观察的 E1、E2 一般化）、`normal_front`（两端各自选配置的域上的同一结论），再读同一文件末尾列出的四项未证，特别是尾巴的两种来源。

<!-- entry guide-paths 8793 -->
- 想知道「这条响应是不是对那条请求的答复」在形式化里到哪一步为止：读 `theories/HSH2Src.v` 的 `resp_origin`（协议层面给出的）与 `early_not_after`（协议层面给不出的）；想知道中间响应为什么不能和请求共用一个序号，读同一文件的 `again_no_exchange` 与 `Answers`。

<!-- entry guide-paths 8781 -->
- 想知道帧交错会不会制造新的歧义：读 `theories/HSH2Weave.v` 的 `weave_stream`（已解释单元这一层的一般结论）、`woven_alone`（两条具体执行上读到同一条请求），再读 `shared_state_matters`（原始帧这一层为什么不能推广）。

<!-- entry guide-paths 8769 -->
- 想看一条 HTTP/2 执行怎样接进 HCC-X1 的安全判定，而且不走完成假设：读 `theories/HSH2Proj.v` 的 `obs_chrono`（保序观察）、`srv_of`、`two_safehf_chrono`，再读该文件开头列出的、仍未证的几项；`covers_not_circular` 说明为什么客户端的流要从执行本身枚举。

<!-- entry guide-paths 8757 -->
- 想看 HTTP/2 的流号替代顺序的那一步在具体执行上是什么样：读 `theories/HSH2Two.v` 的 `two_exchange` 与 `two_asks`——答复顺序是反的，归属没有动。

<!-- entry guide-paths 8745 -->
- 想看纯 HTTP/2 上的一条具体执行：读 `theories/HSH2One.v` 的 `one` 与 `one_exchange`；想知道它为什么还没有接进安全观察：读 [`hs-vi-b-h2one-v1.md`](hs-vi-b-h2one-v1.md) 第三节，以及 `theories/XOneH2.v` 开头列出的 E1 到 E5。

<!-- entry guide-paths 8733 -->
- 想知道 HTTP/2 的流号替 HS 省下了哪一步：读 `theories/HSH2Pair.v` 的 `inst_unique` 与 `wire_exchange`，再对照 HTTP/1.1 一侧的 `HSXConv.normal_match`；想知道它没有说什么：读同一个文件开头关于 P₃ 与 P₄ 的说明。

<!-- entry guide-paths 8721 -->
- 想知道 HS 在纯 HTTP/2 上能从 HF-X 直接拿到什么、各要什么条件：读 [`hs-vi-b-h2-v1.md`](hs-vi-b-h2-v1.md) 第三节的清单；想看 HS 在 HTTP/2 上的第一条定理：读 `theories/HSH2Origin.v` 的 `h2_stream_origin` 与它的执行域 `H2Normal`。

<!-- entry guide-paths 8709 -->
- 想看 HS-VI-B 第一组最后得到的是什么：读 `theories/HSXConv.v` 的 `normal_match`，以及它在 HS630 运行上的回归 `first_normal`；想知道「归档条件到底写在谁身上」：读同一个文件的 `FiledRun` 与 `first_filed`；想知道离 HCC-X 的字段视图还差什么：读同一个文件的 `fs_sim_not_fkeep_list` 与 `fs_sim_norm`。

<!-- entry guide-paths 8697 -->
- 想知道「客户端按序归档是假设还是定理」：读 `theories/HSXIdx.v` 的 `recs_indexed` 与它的域 `FilesInOrder`；想知道「那些区间是不是服务器输出上的区间」：读同一个文件的 `match_bytes`；想看一般定理在三条已有运行上的回归：`HSXPin.two_match` 与 `HSXIdx.first_match`、`HSXIdx.mix_match`。想知道「客户端归档的整组响应和服务器写出的那一组是不是同一组」：读同一个文件的 `recs_full`；想知道离 HCC-X 的视图一致还差什么：读同一个文件的 `fs_sim_not_fsame`。

<!-- entry guide-paths 8685 -->
- 想知道「客户端归档的响应和服务器写出的那条到底是不是同一条」：读 `theories/HSXSem.v` 的 `delivered_step_pinned`——正文相等、尾部字段相似、状态码相同，条件是服务器写到了这一组且客户端收到了这么多字节；想知道为什么不用 `HFDuplex.SentAs`：读同一个文件的开头与 `HSFull.sentas_not_bodies`。

<!-- entry guide-paths 8673 -->
- 想知道「客户端读到的那一段是不是正好是服务器为这条请求写出的那一段」：读 `theories/HSXPin.v` 的 `recs_match`，它的前提表逐项标了说的是哪一端；想知道「为什么两套区间的起点能对上」：读同一个文件的 `gtexts_pin`。想知道「两端的响应取值到底一致到什么程度」：读同一个文件的 `exchange_fields`——版本、状态码、原因与字段相似是有的，正文只到前缀，正文相等还差一个长度事实。

<!-- entry guide-paths 8661 -->
- 想知道「服务器写出的那些响应有没有缝隙或重叠」：读 `theories/HSXJoin.v` 的 `HSXJoin.srv_texts_tile`；想知道「两个铺砌要满足什么才能逐段相等」：读同一个文件的 `HSXJoin.tilings_agree`，它的四项前提（同起点、同终点、同段数、逐段包含）里没有一项是「两端记录相等」。想知道 `SORead.inst_attrib` 的那两项索引前提从哪里来、什么时候不成立：读同一个文件的 `HSXJoin.Settled` 与 `HSXJoin.settled_of_done`。

<!-- entry guide-paths 8649 -->
- 想知道「内容不同的两条响应会不会被弄混归属」：读 `theories/HSXMixed.v`——`mix_run` 是 200 与 404 混排的真实运行，`mix_rows` 逐行列出两端的记录并说明两条响应的状态码与正文确实不同。想知道「客户端自己有没有漏读或跳读」：读 `theories/HSXTile.v` 的 `recs_tiles`。

<!-- entry guide-paths 8637 -->
- 想知道「流水线上第二条响应会不会被归档到第一条请求」：读 `theories/HSXPipe.v`——`two_run` 是运行，`two_dirr_same` 是两端响应记录逐行相等（区间、归属键、视图三项），报告 [`hs-vi-b-two-v1.md`](hs-vi-b-two-v1.md) 第二节解释为什么这正是走私见证必须破坏的东西。

<!-- entry guide-paths 8625 -->
- 想知道「有没有一条真实执行的记录是候选判 Safe 的，而且记录不是手工装配的」：读 `theories/HSXFirst.v`——`first_run` 是运行，`first_dirq_same` 与 `first_dirr_same` 是两端记录相同的证明，`first_xf_safe` 是裁决。

<!-- entry guide-paths 8617 -->
- 想知道「HF-X 的 `HXRead.GenAfterBegun` 是不是可以从域证出来」：读 `theories/HSXBegun.v`——`dom_run_not_genafter` 是域内反例，报告 [`hs-vi-b-begun-v1.md`](hs-vi-b-begun-v1.md) 第二节逐条列出域里为什么没有能排除它的条件。
<!-- entry guide-paths 8616 -->
- 想知道「候选到底要一条连接长成什么样才判安全」：读 `theories/HSXNormal.v` 的 `NormalDir` 与 `NormalObs` 两个定义，再看 [`hs-vi-a-normal-v1.md`](hs-vi-a-normal-v1.md) 第一节；第二节是 HCC v1 与 HCC-X 已证差异的完整对照表，第三节是交给 SD-II 的问题清单。

<!-- entry guide-paths 8615 -->
- 想知道「合法关闭为什么会判成 Gap、协议切换为什么判不出 Safe」：读 [`hs-vi-a-life-v1.md`](hs-vi-a-life-v1.md) 第一节的六行表，每一行给了协议允许什么、观察里的形状、卡住的子句与裁决；为什么「提前响应」不在表里，看第二节。

<!-- entry guide-paths 8614 -->
- 想知道「HCC-X 现在能不能判一条真实执行为 Safe、又会在哪里误判」：读 [`hs-vi-a-close-v1.md`](hs-vi-a-close-v1.md) 的第三节与第四节；两条执行只差一个请求方法，裁决从 Safe 变成 Viol，`theories/HSXHead.v` 的 `head_run` 是那条执行本身。

<!-- entry guide-paths 8613 -->
- 想知道「HCC v1 与 HCC-X 到底差在哪」：读 [`hs-vi-a-views-v1.md`](hs-vi-a-views-v1.md) 第六节的差异表，每一行后面都给了对应的定理；最该先看的是第一节——HCC v1 的响应视图在 HCC-X 下永远判不出 Safe。

<!-- entry guide-paths 8612 -->
- 想知道「HF 的一条执行怎么变成 HCC-X 的一份观察、哪些信息 HF 给不出」：读 `theories/HSXObs.v` 的 `hobs_of` 与 [`hs-vi-a-obs-v1.md`](hs-vi-a-obs-v1.md) 第五节的来源登记表；服务器读取记录为什么是关系而不是函数，看同一节的 `qrd` 一行。

<!-- entry guide-paths 8611 -->
- 想知道「哪些执行类别还没被覆盖、附加条件各属哪一类」：读 [`hs-v-c-converge-v1.md`](hs-v-c-converge-v1.md) 第二、四、五节——第二节按协议规范义务／执行范围限制／附加安全策略／当前证明方法依赖四类划分，第四节是六个执行类别，形状条件来自协议与 101 条件的关闭见 `theories/HSConverge.v`。

<!-- entry guide-paths 8610 -->
- 想知道「离首要命题还差哪两项」：读 `theories/HSNoViol.v` 的 `dom_range_noviol`——前提里只剩 `HCCI(strip)` 与 `Agree` 两项是候选自己的性质，其余都已归到协议域、执行形状或证明技术条件。

<!-- entry guide-paths 8609 -->
- 想知道「投影的哪些分量已经有来源、哪些还是假设」：读 `theories/HSSides.v`——`after_sources` 与 `low42_sources` 是那张登记表的形式化版本，`ClientSeen` 是仍然假设的那一条。

<!-- entry guide-paths 8608 -->
- 想知道「为什么运行级的证明要放在客户端关闭之前」：读 `theories/HSPre.v`——`told_not_reads` 说明归档里有一条说 close 的响应就不在 `reads` 里，`resolves_pre_run` 给出只问更早状态的形式。

<!-- entry guide-paths 8607 -->
- 想知道「现在离一条无条件的安全定理还差什么」：读 `theories/HSCond.v`——条件按四类列着，剩下的是 `HCCI(strip)` 的运行侧、`Framings`、以及 `reads k` 在末状态上为假这一条。

<!-- entry guide-paths 8606 -->
- 想知道「`StatOK` 还要不要归属」：读 `theories/HSSeam.v`——在布局上不要了，只要末尾区间那一行是 408。

<!-- entry guide-paths 8605 -->
- 想知道「观察里的区间凭什么是那些区间」：读 `theories/HSLayout.v`——`LayoutOk` 是条件，`layout_sound` 是结论，`safe_witness_layout` 与 `viol_witness_layout` 是正反两个见证各自的实例。

<!-- entry guide-paths 8604 -->
- 想知道「这个域里到底有没有被判 `Viol` 的执行」：读 `theories/HSLow.v`——`dom_both_viol` 给出一条，`low_viol` 说清楚是哪一项前提落空，`HSFinal.DomRange` 则把这条执行排除在外。
- 想知道「换到 `DomRange` 之后旧结论还剩哪些」：读 `theories/HSRegress.v`——正面见证、OPTIONS 见证都还在新域里，042 见证不在。

<!-- entry guide-paths 8603 -->
- 想知道「第二条归属路线在本线的前缀上还要不要额外假设」：读 `theories/HSOnce.v`——`NoIdled` 不要了，`plainly` 在没有拒绝的运行上也不要。

<!-- entry guide-paths 8602 -->
- 想知道「`FinalOK` 的状态码范围从哪来」：读 `theories/HSFinal.v`——`dom_both_no_range` 说这个域给不出，`DomRange` 是把它写进去的另一个域，`HSRange.session_range` 说它在角色入口那一层是协议义务。

<!-- entry guide-paths 8601 -->
- 想知道「同一条运行上两个分解点谁在前」：读 `theories/HSPair.v` 的 `split_both_order`——两支都在，哪一支成立还没判定。

<!-- entry guide-paths 8600 -->
- 想知道「一条按 `HFMulti.Framings` 陈述的定理要怎样才能改用别的前提」：读 `theories/HSPath.v` 的 `recs_p_src` 与它上面那段注释——要换的不是末状态的不变式，而是归纳沿运行携带的那个条件。

<!-- entry guide-paths 8599 -->
- 想知道「响应归属除了 `HFMulti.Framings` 还能怎么来」：读 `theories/HSBrief.v` 的 `brief_attrib`——拒绝的分帧本身够用，前提是每次拒绝只写一条空正文响应，且这一段里没有服务器自己的空闲 408；`idle_prefix_invs` 把它落到末尾是 408 的运行的前缀上。要知道现在卡在哪，读同文件的 `dom_both_tail_noviol` 与它上面那段注释。

<!-- entry guide-paths 8598 -->
- 想知道「裁掉连接级那条记录之后的历史由谁负责」：读 `theories/HSSplit.v` 的 `run_split_last_record` 与 `strip_hcci`——由客户端填那条记录之前的那个状态负责，加上服务器从未读过的那些请求。

<!-- entry guide-paths 8597 -->
- 想知道「某项前提缺了会怎样」：读 `theories/HSNeeded.v` 的 `tail_viol_without_resolves`——在这种形状上，例外整包失败的裁决是违反，不是空白。所以 `theories/HSResolve.v` 里写在前提上的那些条件是必需条件，不是便利。

<!-- entry guide-paths 8596 -->
- 想知道「离 `DomBoth` 上全部非 `Viol` 还差什么」：读 `theories/HSResolve.v` 开头的五项义务表与 `dom_both_framings_no`，答案是响应归属；再读 `final_status_needs_range`，它说明 `RResolve.FinalOK` 另有一项标准语法不保证的预设。

<!-- entry guide-paths 8595 -->
- 想知道「某条具体运行到底在哪个执行域里」：读 `theories/HSDomRun.v` 的 `after_dom_both` 与 `idle_dom_both`，再读同文件开头对 `HFLimits.RefusalStep` 为什么在这两条运行上是平凡情形的说明——归属本身不等于那项义务有分量。

<!-- entry guide-paths 8594 -->
- 想知道「前缀多长都不影响什么」：读 `theories/HSPrefix.v` 的 `tail_safe`，它的前提里只有三处提到前缀（`RResolve.strip` 上的候选判断、状态表、`Resolves0` 自己的两项），没有一处数长度；再读 `tail_noviol`，它说明排除违反比判安全少要三类条件。

<!-- entry guide-paths 8593 -->
- 想看 HCC v1 的 408 例外到底要求什么：读 `theories/HSAfter.v` 的 `after_resolves` 与 `after_strip`——前者在 `i = 1` 上逐条给出 `RResolve.Resolves0` 的八项条件，后者给出拿掉那条解决记录之后剩下的历史；再对比 `theories/HSSafe6.v` 的 `oidle_resolves`，那里同样的条件是空满足。

<!-- entry guide-paths 8592 -->
- 想知道「HTTP 标准自身（双方都遵守 SHOULD、没有额外部署策略）能保证什么」：读 `theories/HSBoth.v` 的 `DomBoth` 定义与 `dom_both_safe_no`，再读 `cross_not_both`——它说明为什么「全部非 Viol」这一格在这个域上还空着，而不是像 `HSHccFix.ExecRfc` 那样已被 HS274 的运行判为 NO。

<!-- entry guide-paths 8591 -->
- 想知道「客户端守规矩时标准给了什么」：读 `theories/HSShould.v` 的 `dom_should_attributes`——两级归属在冻结 SHOULD 域上成立，但都要先有「两端对 HEAD 一致」（`HFMulti.Framings`）与客户端仍在读；再读 `theories/HSBoth.v` 的 `dom_should_framings_no`，它证明这个前提在该域上不成立，所以剩下的义务是直接处理前提失败的运行。

<!-- entry guide-paths 8590 -->
- 想一眼看到「标准本身还剩什么没判」：读 [`hs-v-c-layers-v1.md`](hs-v-c-layers-v1.md) 的十二格表——四层域乘三项命题，只有 `DomShould → forall e, ~ Viol` 还空着；再读 `theories/HSLayers.v` 的 `cross_drifts`，它说明已知的那条违反见证为什么进不了这一格。

<!-- entry guide-paths 8589 -->
- 想核对「那条违反见证的区间到底是不是运行自己的」：读 `theories/HSEvent.v` 的 `cross_trace` 与 `cross_ic_ev`——标签取客户端在归档那一步前后的消费位置，`cross_cpos` 把两个数字直接写出来（`length head408` 与 `length (c_all km5)`，客户端先丢掉了 408 的头部）；再读 `cross_viol_faithful`，它用两端各自的连接结束标志重述同一条违反。

<!-- entry guide-paths 8588 -->
- 想知道「标准本身能不能排除候选所定义的通信历史违反」目前的答案：读 `theories/HSDomains.v` 末尾三条——`exec_base_safe_no`、`exec_rfc_safe_no`、`exec_base_noviol_no`，再读报告里那张表，注意前两条是被间隙打掉的、第三条才是被违反打掉的。

<!-- entry guide-paths 8587 -->
- 想看「协议允许的一条执行被候选判成间隙」长什么样：读 `theories/HSGap.v` 的 `opts_idle_run` 与 `opts_gap_run`——客户端问 `OPTIONS *`，服务器空闲超时答 408，一切都合规，只是候选无法从星号形式的目标做出身份，于是视图不完整。

<!-- entry guide-paths 8586 -->
- 想知道「客户端记下的响应是不是服务器写出的那一条」在 HF 里到底保证到什么程度：读 `theories/HSFull.v`——`SentAs` 只保证读方持有的是内容的前缀，`sentas_not_bodies` 给出前缀严格更短的真实运行，`rsp_sim` 才是「同一条消息」，`full_read_from_sim` 用它推出 `FullRead`。

<!-- entry guide-paths 8585 -->
- 想看「两侧对连接结束的认识可以不同」这件事在 HF 里长什么样：读 `theories/HSEnd.v` 的 `cross_end_differ` 与 `cross_rclose_viol`——服务器用 `CClose` 写出 408，客户端却用 `CKeep` 归档了从那条 408 正文里读出的 200，于是两侧的 `rclose` 一个真一个假。

<!-- entry guide-paths 8584 -->
- 想看一个字段值怎样从「两侧共用的参数」变成「两侧各自的执行结果」：读 `theories/HSQstart.v`，先看 `HeadStart` 的三条性质（唯一、跨 profile 相同、后续字节无关），再看 `start_agree` 的证明怎样只用两侧各自的流（`c_out k ++ c_left k` 与 `s_all s`）把两个数对上。

<!-- entry guide-paths 8583 -->
- 想看同一条连接怎样分出安全、冲突与间隙三种判定：读 `theories/HSSafe6.v` 的 `idle_wf_views`、`idle_complete_views`、`idle_cons_views` 三条，再看 `idle_safe_views` 与 `idle_gap_views` 怎样由它们拼出来——差别只在完整性一项。

<!-- entry guide-paths 8582 -->
- 想确认 HS490 不是空真的：读 `theories/HSSafe5.v` 的 `one_normal`，它逐项验 `HSSafe4.Normal`；再读 `one_safe_v1`，它把整个观察绑到那次执行上（`ip`、`ic` 与写方实例都在结论里）。

<!-- entry guide-paths 8581 -->
- 想看「协议执行本身被判安全」这条定理的域有多大：读 `theories/HSSafe4.v` 的 `Normal`，十二个合取项就是全部前提，每一项都写在运行自己的数据上；再读 [`hs-v-b-wire-v1.md`](hs-v-b-wire-v1.md) 的第四问，那里逐条说明每个限制排除了什么以及怎样消除。

<!-- entry guide-paths 8580 -->
- 想看 HCC v1 判一条连接安全要运行提供什么：读 `theories/HSSafe1.v` 的 `safe_from_tables` 的前提清单，每一条都是关于运行自身数据的；再看 `theories/HSSafe3.v` 的 `dat_of`、`datr_of` 与 `group_data`，那是这些数据的来源。

<!-- entry guide-paths 8579 -->
- 想看响应视图表怎样造出来：读 [`hs-v-b-asm-v1.md`](hs-v-b-asm-v1.md) 的第一问，再看 `theories/HSAsm.v` 的 `gtable` 与 `gtable_close`，以及 `gtable_ext` 为什么能把两个组件的表变成同一个列表。

<!-- entry guide-paths 8578 -->
- 想看两个组件的响应视图什么时候相符：读 [`hs-v-b-rok-v1.md`](hs-v-b-rok-v1.md) 的第一问，再看 `theories/HSRok.v` 的 `sent_rokc`（内容完整）与 `sent_rokc_nolen`（只拿到开头时仍相符的情形），对照 `HSRview.sent_not_rokc` 的见证。

<!-- entry guide-paths 8577 -->
- 想看 HCC v1 在一条正常连接上还剩什么：读 [`hs-v-b-one-v1.md`](hs-v-b-one-v1.md) 的第二问，再看 `theories/HSOne.v` 的 `normal_safe` 与 `normal_safe_targets` 两条等价式，最后看 `theories/HSOneRun.v` 的 `run_one_targets` 怎样把它接到一条运行上。

<!-- entry guide-paths 8576 -->
- 想看请求一致性还差什么：读 [`hs-v-b-qrun-v1.md`](hs-v-b-qrun-v1.md) 的第四问，那里写着要消除条件就得证「strict 接受的字节任何 profile 读出的请求都相同」；再看 `theories/HSQrun.v` 的 `run_qok` 与 `run_qok_nosp` 两档条件，以及 `HSQview.sim_not_qok` 为什么把条件逼出来。

<!-- entry guide-paths 8575 -->
- 想看 F208 怎样闭合：读 [`hs-v-b-seq-v1.md`](hs-v-b-seq-v1.md) 的第二问，再看 `theories/HSProjSeq.v` 的 `ic_ev_seq`（读方）与 `gs_build`（写方），最后是 `conn_projection_ev`，它的 `ig` 与 `ic` 分别来自两侧自己的数据。

<!-- entry guide-paths 8574 -->
- 想看响应视图怎样接上 HCC v1：读 [`hs-v-b-rview-v1.md`](hs-v-b-rview-v1.md) 的「这一段差额是什么」，再看 `theories/HSRview.v` 的 `rv_of` 与 `rv_interim_nobody`，最后是 `sent_rfwdc` 与 `sent_not_rokc`。

<!-- entry guide-paths 8573 -->
- 想看 HCC v1 在一条 HF 连接上到底还要证什么：读 [`hs-v-b-enter-v1.md`](hs-v-b-enter-v1.md) 的第四问，再看 `theories/HSHcc1.v` 的 `one` 与 `one_safe`，右边那三组合取项就是全部剩余义务。

<!-- entry guide-paths 8572 -->
- 想看两侧的观察怎样对上：读 [`hs-v-b-join-v1.md`](hs-v-b-join-v1.md) 的「为什么不能走 `HSProjIg.IgSpec`」，再看 `theories/HSProjJoin.v` 的 `chunks_unique`，然后是 `ig_of` 与 `inst_at_ig_of`，最后是 `ev_meets_ig`。

<!-- entry guide-paths 8571 -->
- 想看两个组件的观察怎样各自独立产生：读 [`hs-v-b-read-v1.md`](hs-v-b-read-v1.md) 第二节，再看 `theories/HSProjRead.v` 的 `ic_ev` 与 `ic_ev_spec`，然后是 `theories/HSProjMeet.v` 的 `piece_chunks` 与 `ic_meets_group`。

<!-- entry guide-paths 8570 -->
- 想看 HS 怎样接上冻结的 HCC v1：先读 [`hs-v-b-qview-v1.md`](hs-v-b-qview-v1.md) 的「这一段差额是什么」，再看 `theories/HSQview.v` 的 `qv_of`、`qv_faithful`，然后是 `req_sim_eq` 与 `qv_qok`，最后是两条见证 `sim_not_qok`、`sim_not_qt`。

<!-- entry theorems-lines 3520 -->

## HTTP 标准安全性 HS-I（HS01–HS10）

见 [`hs-v1.md`](hs-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSMain.hs_no_iff`、`HSMain.hs_no_of_boundary` | 对任意研究域与观察映射，NO 等价于非 YES；每个合规执行有 `ChainBoundary` 时为 NO | — |
| `HSDomain.allowed_on_write`、`HSDomain.reader_faithful` | 合规写入后接任意字节，`Allowed` 的任何接受在写入末尾停下并取出写入的请求；合规读方是忠实读方 | 写入满足 `qw_ok` |
| `HSDomain.spec_reader_compliant` | RFC 读法选择都是合规读方 | `ws_colon = false` |
| `HSDomain.pi_reader_is_run`、`HSDomain.pi_can_violate` | 观察映射只读执行本身；对不合规读方会报告 `BoundaryViolation` | 反例为具体实例 |
| `HSDomain.pi_boundary`、`HSDomain.pi_no_violation` | 合规一跳满足 `HopSI` 与 `Exclusive`，没有 `BoundaryViolation` | 写方 `qw_ok`，读方接受在 `Allowed` 内 |
| `HSMain.hs_h1_boundary`、`HSMain.hs_h1_no`、`HSMain.hs_h1_not_yes` | H1-v1 域上每个合规执行有 `ChainBoundary`，答案为 NO | H1-v1 域 |
| `HSMain.hs_h1_nonvacuous` | 两跳、每跳两条请求（一条 chunked）的合规执行，读方取出两条且无走私 | 具体实例 |
| `HSMain.hs_h1_reduction`、`HSMain.qw_selfdelim`、`HSMain.hs_h1_no_gen` | 任意发送方类满足 `SelfDelim` 与非空时为 NO（充分条件，逆命题未证）；H1-v1 写方满足 | `SelfDelim`、非空 |

## HTTP 标准安全性 HS-II-A（HS11–HS20）

见 [`hs-ii-a-v1.md`](hs-ii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSSend.selfdelim_of_req` | 某个 RFC profile 以正确的剩余字节读回每个写入时，写方类满足 `SelfDelim` | — |
| `HSSend.xchunks_roundtrip`、`HSSend.rfc_sends_roundtrip` | 按 RFC 文法写出的 chunked 内容与整个 H1-v2 写入被读回，剩余字节恰好是后缀 | `RfcSends` |
| `HSSend.rfc_sends_allowed`、`HSSend.rfc_sends_accept_unique` | `Allowed` 接受每个 H1-v2 写入；每个接受读出写入的请求并停在写入末尾 | `RfcSends` |
| `HSSend.xw_ext_strict_rejects` | 严格读法对 `gzip, chunked` 的写入回复 501 | 具体实例 |
| `HSSend.rfc_sends_selfdelim`、`HSSend.rfc_sends_nonempty`、`HSSend.hs_h1v2_no`、`HSSend.hs_h1v2_not_yes` | H1-v2 域上的 `SelfDelim`、非空与 NO | H1-v2 域 |
| `HSSend.of_qw_bytes`、`HSSend.of_xw_sends`、`HSSend.of_qw_sends`、`HSSend.h1v1_bytes_in_h1v2` | H1-v1 与 OWS 中间层在 H1-v2 内，字节不变 | — |
| `HSSend.h1v2_strictly_larger`、`HSSend.h1v2_bytes_strictly_larger` | H1-v2 作为结构化发送方域、也作为字节语言严格更大 | 具体实例 |
| `HSSend.hs_h1v2c_nonvacuous` | 只用 chunked、含块长 `002`、扩展、last-chunk `00`、带 OWS 的 Host 与 trailer 的两跳合规执行，严格读法取出两条且无走私 | 具体实例 |
| `HSSend.hs_h1v2x_nonvacuous` | 同上但声明 `gzip, chunked`：分帧层见证，内容不是 gzip 数据 | 具体实例 |

## HTTP 标准安全性 HS-II-B（HS21–HS30）

见 [`hs-ii-b-v1.md`](hs-ii-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSSpec.field_line_split`、`HSSpec.lines_fields` | 字段行在首个冒号处切开，得到的字段对满足 `xfield_ok`，重新序列化就是原行 | 行匹配 `field_line` |
| `HSSpec.hdline_inj`、`HSSpec.hdlines_inj` | 不含 LF、以 CRLF 结束的行终点唯一；到第一个空行为止的各行唯一确定 | 各行非空且不含 LF |
| `HSSpec.size_ext_split`、`HSSpec.cbody_unique` | 块长行的切分唯一；chunked 正文的内容、trailer 与终点唯一 | `CBody` |
| `HSSpec.spec_sends_covered` | 每个规范发送方报文都是 H1-v2（`RfcSends`）的写入，字节相同 | `SpecSends` |
| `HSSpec.rfc_reads_frames` | 强义务 `RfcReads` 蕴含只在给定输入集上要求、且不绑定正文表示的弱义务 `RfcFramesOn` | `RfcReads` |
| `HSSpec.spec_end_framed`、`HSSpec.spec_end` | 满足 RFC 分帧义务的接收方在规范报文后接任意字节时，每次接受都在报文末尾停下 | `SpecSends`、`RfcFramesOn` |
| `HSSpec.hs_reduction_reader` | 写入非空、接收方空输入不取请求且在写入末尾停下时，该域上为 NO（不经过 `Allowed`） | 三条前提 |
| `HSSpec.hs_h1v3_no`、`hs_h1v3_not_yes` | H1-v3 域（规范发送方 × 义务接收方）上的 NO | H1-v3 域 |
| `HSSpec.hs_h1v3_nonvacuous` | 两跳、每跳两条 GET 的合规执行，接收方取出两条且无走私 | 具体实例 |

## HTTP 标准安全性 HS-II-C（HS31–HS40）

见 [`hs-ii-c-v1.md`](hs-ii-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSRecv.spec_sends_frames`、`HSRecv.frames_not_sends` | 每条规范发送方报文满足分帧前提 `SpecFrames`；反之不然，所以该前提严格更弱 | `SpecSends` / 具体实例 |
| `HSRecv.frames_end` | 只凭分帧前提：满足义务的接收方每次接受都在报文末尾停下 | `SpecFrames`、`FramedAccept` |
| `HSRecv.frames_framed` | 发送方自己的分帧就是一份停在报文末尾的分帧见证 | `SpecFrames` |
| `HSRecv.frames_on_iff` | 在一类合规报文流上，分帧义务等价于「空输入不取请求且每次接受停在报文末尾」 | 该类流都满足 `SpecFrames` |
| `HSRecv.rfc_reads_boundary` | 强义务蕴含规范报文流上的边界正确性 | `RfcReads` |
| `HSRecv.wire_body_not_content` | chunked 报文的线上字节不是这组字段的 §6.3 正文内容 | 具体实例 |
| `HSRecv.be_spec_frames`、`HSRecv.be_spec_lenient_frames` | `Spec.Profile` 描述的接收方族里每个成员都满足义务，容错选择任意 | `ws_colon` 为假，发送方域为 `SpecSends` |
| `HSRecv.frames_on_antitone`、`HSRecv.frames_on_frames_sends` | 分帧义务对发送方类反单调：发送方类越大，接收方类越小 | — |
| `HSRecv.lenient_accepts_lf` | `be_spec lenient_req` 接受三行都以裸 LF 结束的报文，`be_spec strict` 不接受 | 计算判定 |
| `HSRecv.msg_cl_sends`、`HSRecv.msg_ch_sends`、`HSRecv.hs_h1v3_nonvacuous_spec` | 按 Content-Length 与按 chunked 分帧的两条规范报文；接收方是 `be_spec lenient_req` 的两跳执行取出两条且无走私 | 具体实例 |
| `HSRecv.hs_h1v4_no`、`hs_h1v4_not_yes`、`hs_h1v4_nonvacuous` | H1-v4 域（发送方只需 `SpecFrames`）上的 NO 与非空性 | H1-v4 域 |

<!-- entry theorems-lines 3530 -->

## HTTP 标准安全性 HS-III-A（HS41–HS50）

见 [`hs-iii-a-v1.md`](hs-iii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSExec.be_spec_prefix_stable` | 形式化的接收方族满足流式接受稳定性：接受之后追加字节不改变结果 | — |
| `HSExec.x_boundary` | 执行的每个可达状态上，消费掉的字节恰好是发送方的前 k 条报文，接受位置恰好是累积边界的前 k 项 | 发送方报文都在域内，接收方满足 `XReader`（分帧义务 + `PrefixStable`） |
| `HSExec.hop_firstn_boundary` | 严格递增的累积边界取前 k 项时，载体上的 `HopSI` 与 `Exclusive` 成立 | 边界严格递增 |
| `HSExec.xpi_boundary` | 每个可达状态的观察满足 `HopSI` 与 `Exclusive` | 同 `x_boundary`，且每条报文非空 |
| `HSExec.hs_exec_reduction`、`HSExec.hs_h1v5_no`、`HSExec.hs_h1v5_not_yes` | 任意发送方类（报文非空）上执行域的 NO；H1-v5（规范发送方）上的 NO | 执行域成员资格 |
| `HSExec.hs_h1v5_nonvacuous` | 两跳、每跳一条 Content-Length 与一条 chunked 请求、接收方是 `be_spec lenient_req` 的执行在域内，每跳取出两条且无走私 | 具体实例 |
| `HSExec.x_read_at` | 在分帧义务下，对已到达字节的任何一次接受恰好消费当前这条报文 | 发送方报文在域内，`BoundaryOn` |
| `HSExec.x_reads_reachable`、`HSExec.x_full_reach` | 「写完整条流再逐条读」的状态可达；对最宽容的 RFC 解析器无需额外假设 | `XReader`，且接收方在每条报文起点接受 |
| `HSExec.be_spec_lenient_accepts` | 最宽容的 RFC 解析器接受任何规范报文加任意后缀，并停在报文末尾 | `SpecSends` |
| `HSExec.xpi_can_violate`、`HSExec.be_half_not_reader` | 每五个字节接受一次的接收方在可达状态上使 `HopSI` 不成立；它违反分帧义务 | 具体实例 |
| `HSExec.xreader_needs_prefix_stable` | 存在满足分帧义务、违反 `PrefixStable` 的接收方，它在可达状态上产生边界违例：只有分帧义务不足以得到动态安全性（必要性未证） | 具体实例 |

<!-- entry theorems-lines 3540 -->

## HTTP 标准安全性 HS-III-B（HS51–HS60）

见 [`hs-iii-b-v1.md`](hs-iii-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSLife.frames_prefix_unique`、`HSLife.complete_prefix_eq` | 完整请求前缀无关：一条完整请求不是另一条的真前缀；同一段字节上的两条完整请求相等 | `SpecFrames` |
| `HSLife.commit_at_message` | 消费了一条完整请求的提交，消费的就是发送方的下一条请求 | 域内报文都完整分帧 |
| `HSLife.y_ends_only_commit`、`HSLife.y_commit_ends` | 只有提交事件改变读方观察；每次提交恰好新增一条读方报文 | — |
| `HSLife.commits_complete_boundary_on_arrivals` | 同输入域、同接收方表示下，新义务给出边界性质（不是无限定的蕴含） | 函数式接收方，输入是 `Arrival` |
| `HSLife.y_boundary` | 每个可达状态已提交的边界恰好是发送方累积边界的前 k 项 | 发送方报文完整分帧且非空，接收方满足 `CommitsComplete`（不需要 `PrefixStable`、不需要无状态或确定） |
| `HSLife.xlen_xfull`、`HSLife.xfull_next`、`HSLife.xfull_spec` | 写出 n 字节时完整写出的报文条数的刻画 | — |
| `HSLife.ypi_boundary`、`HSLife.hs_life_reduction`、`HSLife.hs_h1v6_no`、`HSLife.hs_h1v6_not_yes` | 可达状态的观察满足 `HopSI` 与 `Exclusive`；H1-v6 域上的 NO | 域成员资格 |
| `HSLife.hs_h1v6_nonvacuous` | 两跳、每跳一条 Content-Length 与一条 chunked 请求的执行在 H1-v6 内，每跳取出两条且无走私 | 具体实例 |
| `HSLife.prefix_rest_stable`、`HSLife.be_wobbly_rest_stable`、`HSLife.be_wobbly_not_prefix_stable` | 边界论证只需要剩余字节稳定；该削弱是严格的 | 具体实例 |
| `HSLife.commits_complete_of_backend`、`HSLife.reader_commits_complete`、`HSLife.rd_count_complete`、`HSLife.be_spec_commits_complete` | 提交动作与某个 backend 一致的带状态接收方满足新义务；形式化接收方族（含带计数器的版本）在域内 | `BoundaryOn` 与 `RestStable`，`ws_colon` 为假 |
| `HSLife.h1v6_strictly_wider` | 存在满足新义务却不在 `HSExec.XReader` 内的接收方：H1-v6 的接收方类严格更宽 | 具体实例 |
| `HSLife.x_to_y`、`HSLife.x_in_h1v6` | H1-v5 的每条执行连同观察嵌入 H1-v6 | H1-v5 域 |
| `HSLife.y_partial_write_safe`、`HSLife.ypi_can_violate`、`HSLife.rd_eager_not_complete` | 半条报文在路上不算违例；三字节就提交的接收方在可达状态上使 `HopSI` 不成立并违反义务 | 具体实例 |

<!-- entry theorems-lines 3550 -->

## HTTP 标准安全性 HS-III-C（HS61–HS70）

见 [`hs-iii-c-v1.md`](hs-iii-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSConn.ClaimsComplete`、`HSConn.ConsumesClaim`、`HSConn.ConsumesClaimOn` | 归属义务（归于一条已收到请求的字节是一条完整规范请求且是已到达字节的前缀）与逻辑消费义务（消费量等于归属长度；全局形式与限定到 `Arrival P` 的形式）的定义 | 定义 |
| `HSConn.consumes_claim_on`、`HSConn.z_compliant_on` | 全局消费义务是限定形式的特例；H1-v7 ⊆ H1-v7On | — |
| `HSConn.claims_commits_complete_on`、`HSConn.claims_commits_complete` | 两条义务合起来推出 HS-III-B 的提交义务 `HSLife.CommitsComplete` | (A)、(B)（后者只需在 `Arrival P` 的输入上成立） |
| `HSConn.claim_without_consume_violates` | (A) 单独不够：归属正确却多消费一个字节的接收方可达的状态使 `HopSI` 不成立 | 具体实例 |
| `HSConn.z_ord`、`HSConn.xfull_mono` | 写入、交付、消费三个游标的序关系是归纳不变量；写方观察随字节数单调 | — |
| `HSConn.z_to_y`、`HSConn.z_boundary_on`、`HSConn.z_boundary` | H1-v7 的每条可达执行是 H1-v6 的执行；每个可达状态已提交的边界恰好是发送方累积边界的前 k 项 | 发送方报文完整分帧且非空，(A)、(B) |
| `HSConn.xs_take_firstn`、`HSConn.z_consumed_exact` | 已逻辑消费的字节恰好是前 k 条完整请求的拼接，未消费的恰好是其余请求的拼接（`z_pos` 是逻辑消费位置，与实现的物理读指针的对应是 HS-O14） | 同上 |
| `HSConn.zpi_reads`、`HSConn.zpi_boundary_on`、`HSConn.zpi_boundary` | 读方报文条数恒等于提交次数；可达状态的观察满足 `HopSI` 与 `Exclusive` | 同上 |
| `HSConn.hs_conn_reduction_on`、`HSConn.hs_conn_reduction`、`HSConn.hs_h1v7_on_no`、`HSConn.hs_h1v7_on_not_yes`、`HSConn.hs_h1v7_no`、`HSConn.hs_h1v7_not_yes` | H1-v7 与更宽的 H1-v7On 域上的 NO | 域成员资格 |
| `HSConn.zr_of_backend_claims`、`HSConn.zr_of_backend_consumes` | 形式化接收方族在 H1-v7 域内（归属与消费都取 backend 实际消费的字节） | `BoundaryOn` 与 `RestStable` |
| `HSConn.hs_h1v7_nonvacuous` | 两跳、每跳一条 Content-Length 与一条 chunked 请求、写入与交付分两步的执行在 H1-v7 内，每跳取出两条且无走私 | 具体实例 |

<!-- entry theorems-lines 3560 -->

## HTTP 标准安全性 HS-III-D（HS71–HS80）

见 [`hs-iii-d-v1.md`](hs-iii-d-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSCons.c_ord` | 已逻辑消费 ≤ 已物理读取 ≤ 已交付 ≤ 已写出 ≤ 流长度 | 可达，接收方无义务 |
| `HSCons.framing_gives_obligations` | 提交与消费由分帧函数给出的接收方满足 HS-III-C 的归属义务与消费义务 | `BoundaryOn`、`RestStable`、报文非空 |
| `HSCons.c_to_z`、`HSCons.c_boundary` | H1-v8 的每条可达执行是 H1-v7 的执行；可达状态已提交的边界恰好是发送方累积边界的前 k 项 | 发送方报文完整分帧且非空，`BoundaryOn`、`RestStable` |
| `HSCons.c_consumed_exact`、`HSCons.cbuf_prefix`、`HSCons.cbuf_in_remaining` | 已逻辑消费的字节恰好是前 k 条完整请求的拼接，完整计划流中尚未消费的部分恰好是其余请求；当前缓冲区是它的一个前缀 | 同上 |
| `HSCons.c_commit_at_ends`、`HSCons.c_reuse_body_read` | 每次提交落在报文边界上；提交第 k+1 条前已把前 k 条（含正文）消费完且没有越界（关于提交的陈述，模型无响应事件与复用决策） | 同上 |
| `HSCons.c_closed_stuck` | 关闭之后任何一步都不再增加读方报文 | — |
| `HSCons.cpi_reads`、`HSCons.cpi_boundary` | 读方报文条数恒等于提交次数；可达状态的观察满足 `HopSI` 与 `Exclusive` | 同上 |
| `HSCons.hs_cons_reduction`、`HSCons.hs_h1v8_no`、`HSCons.hs_h1v8_not_yes` | H1-v8 域上的 NO | 域成员资格 |
| `HSCons.be_spec_h1v8` | 形式化接收方族满足 H1-v8 的两条分帧条件 | `ws_colon` 为假 |
| `HSCons.c_ahead_safe` | 缓冲区里完整躺着第二条请求、只提交了一条的可达状态，观察安全且读方报文恰好一条 | 具体实例 |
| `HSCons.hs_h1v8_nonvacuous` | 写完、交付完、全部读入、提交两次的执行在 H1-v8 内，每跳取出两条且无走私 | 具体实例 |

<!-- entry theorems-lines 3570 -->

## HTTP 标准安全性 HS-IV-A（HS81–HS90）

见 [`hs-iv-a-v1.md`](hs-iv-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSProto.proto_recv_lenient` | 把全部容错选择都打开（`ws_colon` 除外）的接收方在族内 | — |
| `HSProto.proto_framing` | 形式化 RFC 接收方族的成员满足 `BoundaryOn` 与 `RestStable` | 族成员资格（含 `ws_colon` 为假） |
| `HSProto.proto_in_h1v8` | 冻结协议域的每条执行都是 H1-v8 执行 | 域成员资格 |
| `HSProto.hs_proto_no`、`HSProto.hs_proto_not_yes` | 冻结协议执行域上的 NO，**定义里不含任何安全条件** | 域成员资格 |
| `HSProto.hs_proto_nonvacuous` | 两跳、每跳两条请求、全部读入后提交两次的执行在域内且无走私 | 具体实例 |
| `HSProto.be_half_not_boundary` | 每五字节切一刀的分帧函数违反分帧义务 | 具体实例 |
| `HSProto.cs_half_reach`、`HSProto.proto_model_permits_violation` | 同一执行模型里，违反分帧义务的分帧函数可达一个观察不满足 `HopSI` 的状态：模型本身不预设结论 | 具体实例 |

<!-- entry theorems-lines 3580 -->

## HTTP 标准安全性 HS-IV-B（HS91–HS100）

见 [`hs-iv-b-v1.md`](hs-iv-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSRel.rel_of_sound`、`HSRel.rel_of_complete`、`HSRel.rel_of_iff` | 一个 profile 的解析函数与它的规范关系在（提交的方法、边界）上逐点等价 | 无前提（`Main.spec_accept`、`Main.spec_complete`） |
| `HSRel.rel_rfc_iff` | `ws_colon` 为假的 profile 族的许可之并，等于最宽那个 profile 的解析函数 | 无前提（`Mono.Req_mono`） |
| `HSRel.rel_rfc_unique` | 任意两个 profile 的两次接受，方法相同、剩余字节相同 | 无前提（`Ambiguity.req_unique`，证明里不出现解析函数） |
| `HSRel.rel_rfc_boundary`、`HSRel.rel_rfc_empty` | 合规写入后接任意字节时，关系的接受都停在报文末尾；空输入不接受 | 发送方合规 |
| `HSRel.rel_ord` | 对**任意**关系，可达状态的四个位置有序 | 无（模型自带） |
| `HSRel.rreach_creach_iff`、`HSRel.robs_rexec_of` | 函数驱动的接收方在关系语义与 H1-v8 语义下可达状态相同，观察逐跳相等 | 无 |
| `HSRel.proto_rel_functional` | 准入之后的关系在「方法 + 剩余字节」上是偏函数 | `ProtoRel` |
| `HSRel.proto_in_rel`、`HSRel.rel_in_proto`、`HSRel.proto_exec_in_rel`、`HSRel.rel_exec_in_proto`、`HSRel.proto_rel_same_obs` | 关系域与 HS-IV-A 冻结域在执行级互相嵌入，观察集合相等（链长与各跳 SD 观察） | 域成员资格（含 `ws_colon` 为假） |
| `HSRel.hs_rel_no`、`HSRel.hs_rel_not_yes` | 关系域上的 NO，**准入条件里只有「每次提交都是协议关系允许的解析」** | 域成员资格 |
| `HSRel.hs_rel_nonvacuous` | 两跳、每跳两条请求、接收方就是整条关系的执行在域内且无走私 | 具体实例 |
| `HSRel.rel_excludes_be_half`、`HSRel.rel_model_permits_violation` | 每五字节切一刀的接收方装得进同一套语义并到达不安全观察，但不满足准入条件 | 具体实例 |

<!-- entry theorems-lines 3590 -->

## HTTP 标准安全性 HS-IV-C1（HS101–HS110）

见 [`hs-iv-c1-v1.md`](hs-iv-c1-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSResp.l_resp_ord`、`HSResp.l_resp_scope` | 响应只指向已提交的请求或正在接收的那一条；临时响应不越过最终响应的进度 | 无（对任意关系成立） |
| `HSResp.l_final_before_commit` | 最终响应先于提交的状态可达（RFC 9110 §10.1.1）：模型没有预设响应在提交之后 | 具体实例 |
| `HSResp.l_close_available` | 关闭动作在任何状态可用（不是 RFC 9112 §9.3 的关闭义务） | 无 |
| `HSResp.l_committed_consumed` | 凡已提交的请求，其字节已完整逻辑消费（与响应无关） | 准入条件 + 发送方合规 |
| `HSResp.life_rel_same_obs` | 生命周期域与 HS-IV-B 关系域的观察集合相同（跳数与逐跳观察） | 无 |
| `HSResp.lpi_resp_blind` | 响应记账不进入 SD 观察：观察只是投影后状态的函数 | 无 |
| `HSResp.rreach_to_lreach`、`HSResp.lreach_to_rreach` | 生命周期模型与 HS-IV-B 模型双向对应，响应事件在投影下是原地步 | 无 |
| `HSResp.l_boundary` | 边界不变量迁移到生命周期域 | 准入条件 + 发送方合规 |
| `HSResp.hs_resp_no`、`HSResp.hs_resp_not_yes` | 生命周期域上的 NO，**准入条件里没有任何安全谓词，也没有响应时机的假设** | 域成员资格 |
| `HSResp.hs_resp_nonvacuous` | 两跳、每跳两条请求全部提交，请求 0 有临时响应、两条都已最终答复的执行在域内且无走私 | 具体实例 |

<!-- entry theorems-lines 3600 -->

## HTTP 标准安全性 HS-IV-C2（HS111–HS120）

见 [`hs-iv-c2-v1.md`](hs-iv-c2-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSKeep.k_stage` | 头部阶段与响应记账的不变量：`|k_ends| ≤ k_head ≤ |k_ends|+1`、`k_fin ≤ k_head`、`k_skip ≤ k_pos`、发出过响应就说明有字节已读到 | 无（对任意关系成立） |
| `HSKeep.k_resp_arrived` | 发出过响应时连接上已有字节读到（HS-O17a 的第一层） | 无（任意域） |
| `HSKeep.k_head_arrival` | 为第 i 条请求落头部标记的那一刻，这条请求本身已经开始到达（标记不等于头部解析完成；一般执行域中响应与对应请求到达的完整关系仍待证） | 准入条件 + 发送方合规 + 提交侧守卫 + 该状态的前提 |
| `HSKeep.rreach_to_kreach` | HS-IV-B 的每条执行都是本轮的执行（提交前插入头部事件），两种模式都如此 | 准入条件 |
| `HSKeep.k_boundary` | 带守卫时读方边界仍是写方边界的前缀，消费指针与报文边界的差额恰是放弃的字节数 | 准入条件 + 发送方合规 + 提交侧守卫 |
| `HSKeep.kreach_erase`、`HSKeep.kpi_erase` | 带守卫的执行擦除成 HS-IV-B 的执行，擦除不改变观察 | 提交侧守卫 |
| `HSKeep.k_close_terminal` | 关闭是终态：之后唯一可用的步骤是再关闭一次，状态不变 | 无 |
| `HSKeep.hs_keep_no`、`HSKeep.hs_keep_not_yes` | 带守卫的域上 NO，准入条件与 HS-IV-B 相同、无安全谓词 | 发送方合规 + 每次提交都是协议关系允许的解析 + 提交侧守卫 |
| `HSKeep.hs_keep_nonvacuous` | 域非空：两跳、每跳两条请求全部提交，响应真的发出过，没有放弃任何字节 | 具体实例 |
| `HSKeep.ks_bad_reach`、`HSKeep.kpi_bad_violates`、`HSKeep.hs_keep_yes` | 去掉守卫后，H1 观察下的违反可达：答复后放弃该请求的头部字节再提交下一条，读方的一条请求被记成横跨写方两条报文（登记为 `MODEL_OBSERVATION_VIOLATION`，见 HS-IV-C2-R） | 具体实例 |
| `HSKeep.ks_bad_not_strict` | 同一个状态在守卫之下不可达 | 提交侧守卫 |
| `HSKeep.hs_keep_guard_separation` | 第四个二值结论在两个域上不同：带守卫为 NO，去掉为 YES（不蕴涵守卫与 §9.3 等价，也不蕴涵普遍必要性） | 上面两条 |
| `HSKeep.hs_keep_no_expect` | 安全结论在加了 Expect 等待条件的子域上照旧成立——证明只是把 `hs_keep_no` 重述一遍，没有用到该条件，所以它不构成任何关于 Expect 的保证（HS-O19 仍 OPEN） | 同 `hs_keep_no` |

<!-- entry theorems-lines 3610 -->

## HTTP 标准安全性 HS-IV-C2-R（HS121–HS130）

见 [`hs-iv-c2-r-v1.md`](hs-iv-c2-r-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSObs.kstep_relax`、`HSObs.kreach_relax` | 严格域的每一步、每个可达状态都在放宽域里 | 无 |
| `HSObs.kstep_strict_of_noskip` | 没有放弃过字节的状态上，两个域的步骤集合相同——两域的全部分歧都在「放弃之后的提交」这一件事上 | `k_skip s = 0` |
| `HSObs.msg_get_content_empty`、`HSObs.witness_abandons_head` | 见证放弃的 `length msg_get` 个字节是那条请求的头部：这条请求的内容为空（机器计算），所以见证不能证明违反「读完整个请求正文」 | 无（`vm_compute`） |
| `HSObs.ostep_kstep`、`HSObs.oreach_kreach`、`HSObs.kreach_oreach` | 把提交起点记进状态的精化域与原域双向对应：这不是一个新的执行域 | 无 |
| `HSObs.opi_kpi_of_contiguous`、`HSObs.contiguous_iff` | 两种观察**表示相等**当且仅当每次提交都从上一条提交的终点开始（`Contiguous`）；必要方向来自 SC 线的交叉评审。**安全判定相等**只有充分方向 | 无 |
| `HSObs.o_starts_length` | 观察记录的良构性：每个提交终点对应一个起点，对两个模式都成立 | 无（只由 `OStep` 的结构推出） |
| `HSObs.o_starts_strict`、`HSObs.o_contiguous_strict` | 严格域满足这个条件，而且第 j 次提交的起点恰是写方前 j 条报文的总长 | 发送方合规 + 准入条件 + 提交侧守卫 |
| `HSObs.opi_boundary_strict`、`HSObs.hs_keep_no_faithful` | 换成执行自身记录起点的忠实观察之后，严格域上的 NO 照旧成立 | 同 `hs_keep_no` |
| `HSObs.opi_bad_sound`、`HSObs.keep_yes_observation_artifact` | 同一个见证状态：H1 观察下 `~ HopSI`，忠实观察下 `HopSI` 且 `Exclusive`，且它不满足 `Contiguous`——否定结果登记为 `MODEL_OBSERVATION_VIOLATION` | 具体实例 |
| `HSObs.skip_unclaimed` | 被放弃的字节不被忠实观察里的任何读方报文认领：它们被消费，但不被归属 | 具体实例 |
| `HSObs.k_head_one_byte`、`HSObs.k_head_one_byte_buf` | 一个字节到达就能让头部阶段标记落下，所以标记不蕴涵头部解析完成（HS-O17b 未证、HS-O17c OPEN） | `0 < length (xs ws)` |

<!-- entry theorems-lines 3620 -->

## HTTP 标准安全性 HS-IV-D（HS156–HS164）

见 [`hs-iv-d-v1.md`](hs-iv-d-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSOct.SendsOctets`、`HSOct.OctetSender`、`HSOct.sends_octets_req_octets` | 发送方按字节刻画：`u` 非空，且在每条流 `u ++ z` 上严格读方取走同一条请求、剩下恰好 `z`。`OctetSender` 直接用协议线的 `HFOctets.ReqOctets` 写成，`sends_octets_req_octets` 给出 HS 写法与它的等价 | 定义；等价按定义展开即得 |
| `HSOct.hs_octet_no`、`HSOct.hs_octet_not_yes` | 发送方为 `OctetSender`、接收方为 `ReaderCompliant` 的域上没有链式走私 | `HSMain.hs_h1_reduction`；自定界来自 `Ambiguity.req_unique` |
| `HSOct.xw_octets`、`HSOct.xw_octet_sender` | HS 的严格写方类（OWS 层 `HSSend.xw_ok`）的每个写都拼出它自己的请求，落在 `OctetSender` 里 | `HSSend.xw_roundtrip` |
| `HSOct.octet_sender_get`、`HSOct.hs_octet_nonvacuous` | 域非空；两条消息、严格读方的一条执行里读方消息恰为 2，且没有链式走私 | 具体见证 |
| `HSOct.h1v2_not_octets` | `xw_ext` 是 H1-v2 的写，但它的字节拼不出请求（严格读方 501 拒绝）：H1-v2 不在新类之内 | `HSSend.xw_ext_strict_rejects`、`Main.spec_complete` |
| `HSOct.octets_not_h1v2` | `GET / HTTP/1.0` 拼得出请求，却不是任何 H1-v2 写的字节：新类也不在 H1-v2 之内 | `HSSend.rfc_sends_roundtrip`、`Ambiguity.req_unique` |
| `HSOct.hs_octet_boundary` | NO 背后的两条载体性质（`HopSI` 与 `Exclusive`）单独成立 | 同 `hs_octet_no` |
| `HSOct.octet_one_cut` | 该类前缀自由：同一条流上它的两条消息不会在不同位置结束 | `Ambiguity.req_unique` |
| `HSOct.octet_sender_sends` | 用 HS 的写法说同一个类 | 同上 |
| `HSOct.octets_not_spec_sends` | `GET / HTTP/1.0` 在字节类里而不在 `HSSpec.SpecSends` 里：字节类不包含在规范发送方域里 | `HSSpec.spec_sends_covered` ＋ `HSOct.octets_not_h1v2` |

<!-- entry theorems-lines 3630 -->

## HTTP 标准安全性 HS-IV-E（HS165–HS170）

见 [`hs-iv-e-v1.md`](hs-iv-e-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSTrip.TripSent`、`HSTrip.trip_sent_octets`、`HSTrip.octets_trip_sent`、`HSTrip.trip_sent_iff` | 一次 `HFDuplex.Trip` 里客户端发出的字节正好是 `HSOct.OctetSender` 那个类 | 一个方向是 `Trip` 的 `t_sent`，另一个是 `HFDuplex.trip_full` |
| `HSTrip.server_says_allowed` | 形式化服务端取走的每条请求都是 HS 接收方条件允许的一次接受 | `HFServerRead.server_reads`、`Catalogue.every_profile_rfc`、`Ambiguity.allowed_accept_iff` |
| `HSTrip.ServerBacked`、`HSTrip.server_backed_compliant` | 每个答复都有一次 `ServerSays` 读作后盾的接收方满足 `HSDomain.ReaderCompliant`（反方向未证） | 上一条逐点套用 |
| `HSTrip.one_hop`、`HSTrip.trip_cut_exact` | 服务端拿到整条请求并取走它时，消费掉的字节数恰好等于客户端发出的字节数 | `HFDuplex.trip_request` |
| `HSTrip.trip_boundary` | 由这次交换造出的 SD 1.0 载体满足 `HopSI` 与 `Exclusive`，没有链式走私 | 上一条 ＋ `SDCore.boundary_no_smuggling` |
| `HSTrip.trip_no_read` | 只拿到一部分报文的服务端取不走任何请求，载体里没有接收方报文 | `HFDuplex.trip_cut_request` |
| `HSTrip.HFCompliant`、`HSTrip.hs_hf_no`、`HSTrip.hs_hf_not_yes` | 前提里只出现协议线关系的 NO 定理：每条写入是一次 `Trip` 的客户端一侧，接收方由 `ServerSays` 支撑 | 组合方式仍是 `HSMain.gexec` |
| `HSTrip.spec_server_backed`、`HSTrip.hs_hf_nonvacuous` | 域非空：RFC 读方 `be_spec lenient_req` 被 `ServerSays` 支撑；两条报文的执行里读方消息恰为 2 且无走私 | `Main.spec_accept` ＋ `HFServerRead.ServerSays` 的读构造子 |

<!-- entry theorems-lines 3640 -->

## HTTP 标准安全性 HS-IV-F（HS171–HS180）

见 [`hs-iv-f-v1.md`](hs-iv-f-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSTrip.reader_compliant_server_backed`、`HSTrip.reader_compliant_iff` | `HSDomain.ReaderCompliant be ⟺ HSTrip.ServerBacked lim lv e be`，对任意限额、级别与结束状态 | `Ambiguity.allowed_accept_iff` ＋ `Mono.profile_le_lenient_req` ＋ `Mono.Req_mono` |
| `HSTrip.hf_compliant_iff` | HS-IV-E 与 HS-IV-D 的执行域逐点相同 | 上一条 ＋ `HSTrip.trip_sent_iff` |
| `HSTrip.trip_took`、`HSTrip.trip_got_boundary` | 从 `Trip` 的 `t_acts` 取出实际发生的读取；取走了请求时消费字节数恰为客户端发出的字节数，载体满足 `HopSI` 与 `Exclusive` | `HFDuplex.ServerActs` ＋ `HFServerRead.server_agree` |
| `HSTrip.TripObs`、`HSTrip.trip_obs_exists`、`HSTrip.hs_trip_exchange_no` | 没取走请求时读方观察为空；两个分支合成以 `Trip` 为直接前提的单次交换安全定理 | 上一条 ＋ `SDCore.boundary_no_smuggling` |
| `HSJoint.WriteSpan`、`HSJoint.conn_write_span` | 客户端自己的账：它发出的第 `i` 条请求占它写出那条流的 `[a, b)` | `HFClientConn.client_texts`、`HFMulti.texts_nth` |
| `HSJoint.ReadSpan`、`HSJoint.conn_span_sent` | 服务端自己的账：第 `i` 条日志记录前已消费 `a` 字节、这次读到 `b` 停下；取走请求的记录在客户端同一位置有请求 | `HFSeq.Sequence`、`HFConn.conn_requests` |
| `HSJoint.sequence_reading_det`、`HSJoint.conn_span_match` | 服务端在同一日志前缀下的余量唯一；同一位置两端的区间相等 | `HFMulti.conn_request_text` ＋ `HFOctets.req_one_cut` |
| `HSJoint.ncut`、`HSJoint.texts_ncut`、`HSJoint.texts_ncut_mono` | 切点是流自身的函数（规范读方连读 `n` 次），在 `[0, 请求数]` 上严格单调 | `Main.spec_complete` |
| `HSJoint.conn_obs`、`HSJoint.conn_write_at`、`HSJoint.conn_read_at` | 运行的 SD 1.0 观察；两端实际的区间就是这些切点 | 上面各条 |
| `HSJoint.conn_obs_si` | 该观察满足 `StructIntegrity`，读方消息 `Exclusive` | `HFConn.conn_requests` ＋ 切点严格单调 |
| `HSJoint.hs_conn_no`、`HSJoint.hs_conn_final` | `∀ c d k s, JRun c d jfresh (k, s) → ¬ ChainSmuggling (conn_obs k s) 0`，以及本轮结论的汇总 | 前提只有 `JRun`；`SDCore.boundary_no_smuggling` |
| `HSJoint.hs_conn_nonvacuous` | 非空：两条流水线 GET 的完整运行给出两条写方消息与两条读方消息，区间恰为流的两半 | `theories/HFMultiEx.v` 里那条两请求流水线的运行 ＋ `HFMulti.steady_run` |
| `HSJoint.conn_obs_refused` | 被服务端拒绝的日志记录在载体里不是读方消息 | 定义 |
| `HSTrip.hs_trip_no` | 单次交换的安全定理不再要求服务端已有完整请求 | `HFDuplex.trip_cut_request` ＋ 输入足够时的边界定理 |
| `HSJoint.Started`、`HSJoint.Written`、`HSJoint.Taken`、`HSJoint.conn_read_arrived`、`HSJoint.conn_read_written` | 已开始、已完整写出、已被取走三个位置分开；被取走的请求终点不超过已到达字节数，因而不超过已写出字节数 | `HFConn.conn_ends` 的 `Begins (s_all s) (c_out k)` |
| `HSJoint.conn_obs_out`、`HSJoint.conn_obs_out_si`、`HSJoint.hs_conn_out_no` | 只保留已完整写出请求的观察，其上同样没有链式走私 | 上一条 |
| `HSJoint.conn_started_not_written` | 三个位置互不相同：一条只走了一步 `K_start` 的运行里，请求已开始、未写出、未被取走 | 具体见证 |
| `HSJoint.hs_conn_closed` | 两条请求完成后关闭连接可达，关闭前后观察相等，关闭后仍然没有链式走私 | `HFClientConn.KStep` 的关闭构造子 ＋ `HFConn.kstep_out` |
| `HSJoint.conn_obs_response_blind`、`HSJoint.conn_obs_got_blind` | 观察里没有响应数据：两端的响应字段任意改动，hop 不变 | 定义 |

<!-- entry theorems-lines 3650 -->

## HTTP 标准安全性 HS-IV-G（HS182–HS190）

见 [`hs-iv-g-v1.md`](hs-iv-g-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSAnswer.conn_said`、`HSAnswer.conn_reply`、`HSAnswer.conn_got` | 两端的响应记录都从运行里取出：服务端已答复记录的响应列表与字节，客户端每条响应归在哪条请求名下 | `HFServerConn.server_replies`、`server_reply`、`HFClientConn.client_owner` |
| `HSAnswer.RespDecided`、`HSAnswer.RespRead`、`HSAnswer.RespAttrib`、`HSAnswer.RespExact` | 归属的两种问法：客户端算在第 `i` 条请求名下的每条响应都是服务端为第 `i` 条记录写的；已读到最终响应的请求两边列表逐条对应 | 定义，只读 `s_said` 与 `c_got` |
| `HSAnswer.resp_attrib_octet_blind` | 归属表示里没有请求字节：两端的请求流任意改动，命题不变 | 定义 |
| `HSAnswer.resp_waiting_interim` | 还没读到最终响应的请求，名下只有临时响应 | `HFClientConn.KInv` 的 `ki_final` |
| `HSAnswer.resp_closed_no_answer` | 写侧不再打开以后，服务端不再归属任何响应 | 对 `HFServerConn.SStep` 逐构造子 |
| `HSAnswer.resp_attrib_steady` | 上游两个前提下归属成立 | `HFMulti.conn_responses` |
| `HSAnswer.conn_log_sent`、`HSAnswer.conn_done_sent` | 没有拒绝时，记录条数与已答复条数都不超过客户端发出的请求数 | `HFConn.conn_requests` ＋ `HFMulti.said_done` |
| `HSAnswer.sstep_log`、`HSAnswer.jstep_log`、`HSAnswer.no_refusal_grows`、`HSAnswer.jrun_steady` | 记录只增不减，末状态没有拒绝蕴涵整条运行都没有；于是 `HFMulti.Steady` 在这类运行上是定理 | 上一条 |
| `HSAnswer.framings_no_refusal` | `HFMulti.Framings` 只约束被拒绝的记录，无拒绝的运行自动满足 | 定义 |
| `HSAnswer.jrun_attrib`、`HSAnswer.resp_attrib_two` | 只以 `JRun` 与「这次运行没有拒绝」为前提的响应归属定理，及两条流水线 GET 的非空见证 | 以上各条 |
| `HSAnswer.framings_without_no_refusal` | 「没有拒绝」严格强于 `Framings` 所需 | 具体状态 |
| `HSAnswer.framings_can_fail`、`HSAnswer.log_length_unbounded`、`HSAnswer.two_ref_meets_steady_bound` | 约束点在拒绝路径上：记下的方法可以不一致，记录条数可以超过请求条数；后者不是 `Steady` 失效，同一状态仍满足 `s_done ≤ length (c_sent)`（状态级见证，未证可达） | 具体状态 |
| `HSAnswer.resp_stages` | 响应四个阶段分开，已读到最终响应的请求上四者都成立 | `HFMulti.received_decided`、`received_written`、`received_recorded` |
| `HSAnswer.RespSpan`、`HSAnswer.resp_group_span` | 已完成响应组的字节区间：两端账上是同一段字节，命题里带响应序号 i、前 i 组的文本与答复、第 i 条请求与记录（HS-F96） | `HFMulti.group_interval` |
| `HSAnswer.resp_closed_may_write` | 写侧关闭后仍可能送出剩余字节 | 具体状态 |
| `HSAnswer.hs_conn_both`、`HSAnswer.hs_conn_request_any` | 同一条运行两个方向并排：请求方向对所有运行成立，响应方向（本轮所证）要求没有拒绝 | `HSJoint.hs_conn_no` ＋ `HSAnswer.jrun_attrib` |

<!-- entry theorems-lines 3660 -->

## HTTP 标准安全性 HS-IV-H（HS191–HS200）

见 [`hs-iv-h-v1.md`](hs-iv-h-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSRefuse.refused_source` | 日志里的状态码只有两个来源：语法允许的拒绝，或输入已结束而里面没有请求（那时只能是 400 或 408） | `HFServerRead.ServerSays` 逐构造子 |
| `HSRefuse.refused_prefix` | 状态码是在已到达字节的一个前缀上判定的，不是整条消息 | `HFSeq.RefusedAt` |
| `HSRefuse.refused_span` | 一条拒绝要么读过一整条消息（连接继续），要么一个字节都不消费，而那时它是最后一条、读取已停止 | `HFSeq.Sequence` 逐构造子 |
| `HSRefuse.refused_record_free` | `Sequence` 不约束记录里的方法字节；约束它的是 `HFServerConn.MayRefuse` 经 `HFDuplex.AnswersFor` | `HFSeq.Sequence` |
| `HSRefuse.conn_refused_text`、`HSRefuse.conn_refused_method` | 第 `i` 条拒绝是在客户端第 `i` 条请求开始处的字节上做的；记录的方法是那条请求的方法，否则既非 HEAD 亦非 CONNECT | `HFServerConn.log_refused_at`、`HFMulti.texts_nth`、`HFDuplex.refused_method` |
| `HSRefuse.HeadKnown`、`HSRefuse.conn_framings`、`HSRefuse.conn_framings_no_head` | `Framings` 只在「HEAD 在请求行读出前被拒绝」时可能失效；排除它即由 `JRun` 推出 | 上一条 |
| `HSRefuse.framings_head_known`、`HSRefuse.head_known_iff` | 反方向无需前提，故可达运行上 `HeadKnown` 与 `Framings` 等价——它是附加条件，不是被消掉的前提 | 布尔相等 |
| `HSRefuse.reading_count`、`HSRefuse.conn_log_reading` | 还在读取时，记录条数不超过客户端请求条数 | `HFSeq.reading_uncons`、`HFOctets.req_one_cut`、`HFSeq.passed_end` |
| `HSRefuse.conn_log_bound` | 一般情形 `length (s_log) ≤ length (c_sent) + 1` | 上一条 ＋ `HFSeq.sequence_split` |
| `HSRefuse.conn_done_log`、`HSRefuse.conn_done_bound`、`HSRefuse.conn_done_reading` | `s_done ≤ length (s_log)`，故同样的界对已决定的响应数成立 | `HFMulti.said_done`、`HFMulti.replies_length` |
| `HSRefuse.ref_run`、`HSRefuse.done_can_pass_sent`、`HSRefuse.log_can_pass_sent` | **可达运行**上 `s_done = 1 > 0 = length (c_sent)`，故 `¬ Steady`，且 `+1` 的界是紧的；同一状态里 `s_out = []`、`s_left ≠ []`，被突破的是已决定响应组数而非已写出字节 | `W_end`、`SS_incomplete`、`W_answer`、`HFConn.lift_server` |
| `HSRefuse.resp_integrity_without_steady` | 同一条见证上 `RespAttrib ∧ RespExact ∧ ¬Steady ∧ ¬NoRefusal`：全域逐执行意义下两个前提都不必要，但结论依赖空真的量化范围 | 上一条 ＋ `c_got = []`、`c_owner = 0` |
| `HSRefuse.conn_log_extra`、`HSRefuse.conn_done_cases` | 超出客户端请求的记录一定是最后一条拒绝、在下标 `length (c_sent)` 上、读取已停止；数量界只有两种情形 | 以上各条 ＋ `HFConn.conn_requests` |
| `HSRefuse.resp_attrib_head`、`HSRefuse.resp_stages_head`、`HSRefuse.resp_group_span_head` | 响应归属、四个阶段与响应组字节区间，前提里的 `Framings` 换成 `HeadKnown` | `HSAnswer` 对应三条 ＋ `HSRefuse.conn_framings` |
| `HSRefuse.hs_conn_answer` | 一条运行上两个方向并排：请求方向无条件无走私，`Framings` 由 `HeadKnown` 给出，两个计数界，无拒绝或 `Steady` 时的响应归属 | 以上各条 ＋ `HSJoint.hs_conn_no`、`HSAnswer.jrun_attrib` |

<!-- entry theorems-lines 3670 -->

## HTTP 标准安全性 HS-IV-I（HS201–HS208）

见 [`hs-iv-i-v1.md`](hs-iv-i-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSSpan.SpanAt`、`HSSpan.span_at_bytes` | 两条流若是同一个前缀后接同一个块，则该块所占偏移上的字节相同 | 定义 ＋ `firstn`／`skipn` |
| `HSSpan.resp_span_at`、`HSSpan.resp_span_agree` | 第 `i` 个已完成响应组在服务端写出流与客户端已收入流的同一对偏移上字节完全相同 | `HSAnswer.resp_group_span`（经 `HFMulti.group_interval`） |
| `HSSpan.span_block_at` | 按偏移从一条流里取出那个块 | `firstn`／`skipn` |
| `HSSpan.grows_firstn`、`HSSpan.resp_span_fixed` | 连接继续走（含关写侧与关闭）之后仍是**同一对偏移**，组内字节不变；结论里直接给出四段字节相等与该序号上请求、响应组记录不变 | `HFMulti.interval_kept`、`completed_kept`、`gtexts_unique`、`grows_nth`、`wrote_unique` |
| `HSSpan.resp_span_kept_agree` | 同一组事实的推论形式 | 上两条 |
| `HSSpan.jrun_steady_if` | 所有从初态可达、且还能到达目标状态的中间状态都满足数量界时，`HFMulti.Steady` 成立 | 对 `HFConn.JRun` 归纳 |
| `HSSpan.jrun_steady_reading` | 同样范围内服务端都还在读取时 `Steady` 成立 | 上一条 ＋ `HSRefuse.conn_done_reading` |
| `HSSpan.hs_conn_span` | 一条运行上四件事并排：请求方向无走私、记录级归属、第 `i` 组的字节级一致、区间在后续步骤中不动 | 以上各条 ＋ `HSJoint.hs_conn_no`、`HSRefuse.resp_attrib_head` |

<!-- entry theorems-lines 3680 -->

## HTTP 标准安全性 HS-IV-J（HS209–HS216）

见 [`hs-iv-j-v1.md`](hs-iv-j-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSParse.StrictAttrib` | 严格响应归属：客户端记在第 `i` 个请求名下的每条响应都来自服务端对第 `i` 条记录的决定，且该序号上客户端自己的请求列表里有一项（已登记，非已发出；匹配，非唯一来源） | 定义 |
| `HSParse.conn_got_request` | 客户端只会把响应记在自己请求列表已有的序号上 | `HFConn.JRun` ＋ `HFClientConn.client_owner` |
| `HSParse.strict_attrib_iff` | 可达运行上严格归属与 `HSAnswer.RespAttrib` 等价 | 上一条 |
| `HSParse.strict_attrib_no_refusal`、`HSParse.strict_attrib_head` | 没有拒绝、或 `Steady ∧ HeadKnown` 时严格归属成立 | `HSAnswer.jrun_attrib`、`HSRefuse.resp_attrib_head` |
| `HSParse.resp_span_parsed` | 第 `i` 组的那段字节是服务端为记录 `i` 决定的响应序列的文本，而该序列与客户端在该请求名下的记录逐条对应；桥是同一个 `s_said` 项，不是对区间的解析（HS-O48） | `HSSpan.resp_span_fixed` ＋ `HSAnswer.RespExact` |
| `HSParse.resp_five_stages` | 已完成的响应组上，决定、开始写、写完、字节到达两端账上、客户端记录与归属五者同时成立 | 上一条 ＋ `HSRefuse.resp_stages_head` |
| `HSParse.hs_conn_strict` | 一条运行上四件事并排：请求方向无走私（只依赖 `HFConn.JRun`）、两类运行上的严格归属（`HeadKnown` 只进 `Steady` 那一项）、客户端记账只挂自己列表已有的序号 | 以上各条 ＋ `HSJoint.hs_conn_no` |

<!-- entry theorems-lines 3690 -->

## HTTP 标准安全性 HS-IV-K（HS217–HS224）

见 [`hs-iv-k-v1.md`](hs-iv-k-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSRead.resp_span_wrote` | 已完成响应组的区间里带着显式的 `HFDuplex.Wrote … false h` 见证与两段字节等式 | `HSAnswer.RespSpan` ＋ `HSSpan.span_block_at` |
| `HSRead.span_answers`、`HSRead.resp_span_answers` | 该组的字节后接任意字节，按 HF 客户端读取语义解析成的记录恰好是该组，且消费到区间末尾 | `HFDuplex.wrote_all` |
| `HSRead.span_records`、`HSRead.span_got_exact` | 站在区间起点的客户端有一条后继运行，记录正好多出该组本身 | `HFClientConn.answers_run` ＋ `HSRead.got_of_app`、`HSRead.got_of_pairs` |
| `HSRead.span_consumed` | 该后继运行的读取位置正是区间末尾，区间上的字节不变 | 上一条 ＋ `HSSpan.span_block_at` |
| `HSRead.answers_one`、`HSRead.span_read_back` | 同一串字节针对同一请求的两次完整解析逐条 `rsp_sim`，并停在同一字节 | `HFAssoc.answers_exchange` ＋ `Response.exchange_unique` |
| `HSRead.span_rest` | 任意完整解析读到的记录条数等于该组条数，且剩余字节恰好是该区间之后的字节（`CNext`／`CSwitched`；`CStop` 不携带剩余字节） | `HFDuplex.answers_wrote` |
| `HSRead.span_group_interim` | 100 Continue ＋ 最终响应的两条一组同样解析回两条记录 | `HFExpectEx.group_e` |
| `HSRead.sent_as_not_eq` | `HFDuplex.SentAs` 作为关系严格弱于相等（两个抽象响应；未在可达运行上造出这样一对） | 具体见证 |
| `HSRead.hs_span_read` | 一条结论里并排：区间字节、`Wrote` 见证、解析回该组、解析确定性、存在原样记下的运行，以及任意运行上只有 `SentAs` | 以上各条 ＋ `HSParse.resp_span_parsed` |

<!-- entry theorems-lines 3700 -->

## HTTP 标准安全性 HS-IV-L A 组（HS225–HS231）

见 [`hs-iv-l-a-v1.md`](hs-iv-l-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSPipe.wrote_all_wait`、`HSPipe.span_answers_wait` | 队首请求已完成的响应组在任意等待队列尾 `os` 之前照样解析回该组，尾巴原样留下 | 对 `HFDuplex.Wrote` 归纳，同 `HFDuplex.wrote_all` |
| `HSPipe.span_records_wait`、`HSPipe.span_got_exact_wait` | 站在组首字节、队列为 `q :: os` 的客户端有一条后继运行，记录正好多出该组，队列剩下 `os` | 上一条 ＋ `HFClientConn.answers_run` |
| `HSPipe.span_end_cases` | `CKeep` 给剩余字节、`CTunnel` 给剩余字节与切换、`CClose` 给 `MClosed` | 上一条 |
| `HSPipe.group_no_refuse`、`HSPipe.group_no_skip` | 完整响应组已在输入前端时给不出 `CRefuse`，所以 `HFClientConn.KStep` 的 `K_skip` 构造子在该状态上不可达（部分字节的中间状态未覆盖，`HFMulti.no_refuse` 有一般形式） | `Response.RAllowed` ＋ `HFDuplex.rsp_octets_mono` ＋ `Response.rprofile_le_strict_floor` |
| `HSPipe.group_first`、`HSPipe.group_step_first` | 在组前端读出的响应与该组第一条 `rsp_sim`；会添记录的步骤只有 `K_interim` 与 `K_final` | `HFDuplex.front_read` ＋ 对 `HFClientConn.KStep` 的逐构造子检查 |
| `HSPipe.answers_keeps` | 后续字节到达、输入结束被获知都不推翻已有解析（`e <> EFin` 时） | `HFClientRead.client_keeps` |
| `HSPipe.answers_compose` | 一条解析派生接着另一条，序号用 `A_final` 的次数对齐 | 对 `HFAssoc.Answers` 归纳 ＋ `HFAssoc.answers_left` |

<!-- entry theorems-lines 3710 -->

## HTTP 标准安全性 HS-IV-L B 组（HS232）

见 [`hs-iv-l-b-v1.md`](hs-iv-l-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSTrack.wrote_front` | 一个已写出的响应组从第一条拆开：首条的字节在前，其余要么为空（首条即末条），要么本身还是一个组 | 对 `HFDuplex.Wrote` 反演 |
| `HSTrack.GroupAt` | 不变量：已记下的前缀（逐条 `rsp_sim`）＋ 仍在客户端前方、本身也是一个 `HFDuplex.Wrote` 组的后缀 | 定义 |
| `HSTrack.group_run` | 沿任意一条 `HFClientConn.KRun`，不变量始终成立；中间状态无附加前提 | `HSTrack.wrote_front` ＋ `HFDuplex.front_read` ＋ `HSPipe.group_no_skip` ＋ `HFMulti.got_of_snoc` ＋ `HFClientConn.KInv` 的 `ki_waits` |
| `HSTrack.group_run_passed` | 客户端走到下一条请求之后，该序号下的记录就是整个组，逐条 `rsp_sim`（HS-O48b-1 的单请求判定） | 上一条 |
| `HSTrack.group_run_bound`、`HSTrack.group_run_exact` | 记录数不超过组内响应数；条数相等时记录就是整个组 | `HSTrack.group_run` |

<!-- entry theorems-lines 3720 -->

## HTTP 标准安全性 HS-IV-L C 组（HS-F107 的缺口）

见 [`hs-iv-l-c-v1.md`](hs-iv-l-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSChain.owner_mono` | 归属序号沿运行不倒退 | 逐构造子检查 ＋ `HFClientConn.KInv` 的 `ki_waits` |
| `HSChain.got_keeps` | 已经落在更早请求名下的记录此后不再被动 | 同上；添记录的两步只添在当时的 `c_owner` 上 |
| `HSChain.got_above` | 高于当前归属序号的序号上不可能已有记录 | `HFClientConn.KInv` 的 `ki_owns` |
| `HSChain.ChainAt` | 不变量：`HSTrack.GroupAt` 加上写进第一支的交接状态 | 定义 |
| `HSChain.group_hand` | 运行越过该请求时，途中存在交接状态：整组已记下、客户端站在该组之后、序号前进一格、下一条请求名下为空 | `HSTrack.wrote_front` ＋ `HFDuplex.front_read` ＋ `HSPipe.group_no_skip` |
| `HSChain.WroteSeq` | 一串请求各自的响应组按顺序写成的字节 | 定义 |
| `HSChain.wrote_seq_snoc`、`HSChain.gtexts_wrote_seq` | 一组接到序列尾部；`HFMulti.GTexts` 翻译成 `HSChain.WroteSeq`（每组各自选择收尾） | 对序列归纳 |
| `HSChain.groups_run`、`HSChain.groups_run_gtexts` | 每一条**已越过序号**的请求名下的记录就是它自己那个组，逐条 `rsp_sim`（HS-O48b-1 沿整条流水线） | `HSChain.group_hand` ＋ `HSTrack.group_run_passed` |

<!-- entry theorems-lines 3730 -->

## HTTP 标准安全性 HS-IV-L：HS-O44 接入与三条归属命题（HS233–HS240）

见 [`hs-iv-l-o44-v1.md`](hs-iv-l-o44-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSAttrib.log_bounds` | 请求级记录的序号落在客户端请求范围内；非请求级的只能是 `Idled`、日志最后一条、服务器已停；总数至多「请求数＋1」 | `HFMulti.conn_asked` ＋ `HFMulti.conn_log_split` |
| `HSAttrib.resp_read_entry` | 有记录的序号在服务器日志里一定有一条记录 | `HFMulti.said_done` ＋ `HFServerConn.SInv` 的 `si_done` |
| `HSAttrib.RequestAttrib` | 响应来自该序号的**请求级**记录 | 定义 |
| `HSAttrib.ExceptionAttrib` | 同上，但允许连接自己的记录作为具名例外 | 定义 |
| `HSAttrib.request_attrib_fails` | 存在可达的 `HFMulti.Steady` 状态：`StrictAttrib` 与 `ExceptionAttrib` 成立而 `RequestAttrib` **不**成立 | `HFMultiEx.idle_crosses` |
| `HSAttrib.request_attrib_no_refusal` | 服务器既无请求级拒绝也无连接级应答时，归属是请求级的 | `HSParse.strict_attrib_no_refusal` ＋ `HSAttrib.resp_read_entry` |
| `HSAttrib.exception_attrib_head`、`HSAttrib.exception_attrib_no_refusal` | 凡冻结命题成立处，带具名例外的归属都成立 | `HSParse.strict_attrib_head` ＋ `HSAttrib.log_bounds` |
| `HSAttrib.jrun_not_steady` | `JRun` 仍然推不出 `HFMulti.Steady` | `HSRefuse.done_can_pass_sent`（陈述未改） |
| `HSAttrib.idle_no_smuggling` | 在 `RequestAttrib` 失败的那条运行上，请求方向的 SD 1.0 边界安全照旧成立 | `HSJoint.hs_conn_no` |
| `HSAttrib.exception_strict_iff` | 在 `JRun` 上，例外归属与冻结归属等价 | `HSAttrib.resp_read_entry` ＋ `HSAttrib.log_bounds` |
| `HSAttrib.NoIdleRead`、`HSAttrib.request_strict_iff`、`HSAttrib.request_iff_no_idle_read` | 请求级归属 ⟺ 同序号归属 ＋「记录不落在连接自己那条记录的序号上」；在 `Steady ∧ HeadKnown` 内即 ⟺ `NoIdleRead` | 同上 |
| `HSAttrib.request_attrib_no_idled` | 只排除连接级记录（允许请求级拒绝）即可得到请求级归属 | 日志只追加 ＋ `HFMulti.conn_log_split` ＋ `HSSpan.jrun_steady_if` |
| `HSAttrib.request_attrib_fails_shut` | 服务器 `WShut`、客户端 `EFin` 之后，四项判定相同：交叉不是中间状态的假象 | `HFMultiEx.idle_shut` ＋ `HSRefuse.framings_head_known` |
| `HSAttrib.hs_attrib_three` | 三条命题并列：`StrictAttrib`、`ExceptionAttrib`、以及条件成立的 `RequestAttrib` | 以上各条 |

<!-- entry theorems-lines 3740 -->

## HTTP 标准安全性 HS-IV-L：部分到达与记录不变量升级到 `rsp_sim`（HS243–HS245、HS248–HS250）

见 [`hs-iv-l-got-v1.md`](hs-iv-l-got-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSPartial.front_cut`、`HSPartial.no_early_read` | 一次成功的读恰好消耗掉首条响应的八位组，所以输入短于它就读不出来 | `HFDuplex.front_read` |
| `HSPartial.no_early_skip` | 同一个真前缀也不能被拒绝跳过 | `HFMulti.no_refuse`（复用，不另证） |
| `HSPartial.partial_no_record` | 部分到达时任何一步都不改 `c_got`、`c_owner` 与队首 | 以上两条 ＋ 逐构造子检查 |
| `HSGot.reads_back`、`HSGot.reads_run`、`HSGot.jreads_back` | `reads` 沿步骤、沿运行向后继承 | 逐构造子检查：产生 `MSend`／`MQuiet` 的每一步要么保留原模式，要么本就要求它 |
| `HSGot.GIR`、`HSGot.gir_prefix`、`HSGot.gir_add`、`HSGot.gir_grows` | `HFMulti.GI` 把关系抽成参数后的同一条不变量 | 原证明不看关系是什么 |
| `HSGot.steady_siminv`、`HSGot.steady_said_sim` | 已答请求名下的记录就是服务器为它写的那一串，逐条 `rsp_sim`（正文相等） | `HFMulti.read_case` ＋ `HFDuplex.front_read` ＋ `HFMulti.steady_minv`；`reads` 排除 `CClose`／`CTunnel` 收尾 |
| `HSGot.SimAttrib`、`HSGot.SimExact`、`HSGot.steady_sim_attrib` | `HSAnswer.RespAttrib`、`HSAnswer.RespExact` 的 `rsp_sim` 版本 | 同上 |
| `HSGot.sim_attrib_resp`、`HSGot.sim_exact_resp` | 两者都退回 `SentAs` 版本：这是加强，不是换命题 | `HFDuplex.sim_sent` |
| `HSGot.RequestSim`、`HSGot.request_sim`、`HSGot.request_sim_no_idled` | 请求级归属加上正文相等 | `HSAttrib.request_iff_no_idle_read`／`HSAttrib.request_attrib_no_idled` ＋ `HSGot.steady_sim_attrib` |
| `HSAttrib.asked_bound` | 请求级记录的条数不超过客户端的请求数，连接级记录不占额度 | `HFMulti.conn_log_split` |
| `HSAttrib.hs_attrib_weakest` | 三条归属命题**已证明的充分条件与等价关系**汇总（未证最弱性） | 以上各条 |
| `HSAttrib.jrun_steady_no_idled` | 没有连接级记录的可达运行是 `HFMulti.Steady` | `HFMulti.completed_kept` ＋ `HFMulti.conn_log_split` ＋ `HSSpan.jrun_steady_if` |
| `HSGot.steady_sim_head`、`HSGot.steady_said_sim_head` | 同样的结论直接以 `HeadKnown` 为前提 | `HSRefuse.conn_framings` ＋ `HFMulti.steady_run` |
| `HSGot.request_sim_jrun` | 去掉 `Steady`：`JRun ∧ HeadKnown ∧ reads ∧ NoIdled` 即可 | `HSAttrib.jrun_steady_no_idled` |

<!-- entry theorems-lines 3750 -->

## HTTP 标准安全性 HS-IV-M：`Steady` 的实际用途（HS269–HS272）

见 [`hs-iv-m-free-v1.md`](hs-iv-m-free-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSFree.asked_has_request` | 服务器读成请求的记录，同序号上有客户端的请求 | `HFMulti.conn_asked`，只要 `HFConn.JRun` |
| `HSFree.answer_has_request` | 没有请求的记录只能是 `Idled`、是日志最后一条、服务器已停，序号恰好等于客户端的请求数 | 同上 ＋ `HSAttrib.log_bounds` ＋ `HFMulti.conn_log_split` |
| `HSFree.no_idled_has_requests` | 排除连接级记录正好就是 `Steady` 的界被用来做的事 | `HSAttrib.jrun_steady_no_idled` ＋ 上一条 |
| `HSFree.read_below_sent` | 客户端记下响应的序号都在自己的请求数之下 | `HSParse.conn_got_request` |
| `HSFree.crossing_index_not_read` | 在**当前状态**，尚无对应请求的那条记录不会被当前归属命题检查 | 上两条相夹；不是沿运行的性质（HS-F124） |
| `HSFree.client_step_free` | `HFMulti.client_step` 的结论，不带数量界 | `K_extra` 分支改用该分支自己的请求序号 |

<!-- entry theorems-lines 3760 -->

## HTTP 标准安全性 HS-IV-M：末条响应按定界方式重做（HS260、HS261）

见 [`hs-iv-m-open-v1.md`](hs-iv-m-open-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSGot.opens`、`HSGot.reads_opens` | 客户端没有关闭自己这一侧；`reads` 蕴含它 | 定义 |
| `HSGot.opens_back`、`HSGot.opens_run` | 沿步骤、沿运行向后继承 | 逐构造子检查 |
| `HSGot.sim_client_step_open` | 末条读取对 `CKeep`、`CClose`、`CTunnel` 一视同仁地走 `HFMulti.final_case` 左支 | `HFMulti.final_case` ＋ `HFDuplex.front_read` |
| `HSGot.steady_siminv_open`、`HSGot.steady_said_sim_open` | 同样的结论，前提由 `reads` 弱化为 `opens` | 同上 |
| `HSGot.steady_sim_attrib_open`、`HSGot.steady_sim_head_open`、`HSGot.request_sim_open`、`HSGot.request_sim_jrun_open` | 归属各形式的 `opens` 版本 | 同上 |

| `HSFree.IdleUnanswered`、`HSFree.no_idled_unanswered` | 条件只管已回答的那一段；`NoIdled` 蕴含它 | 定义 |
| `HSFree.jrun_done_grows`、`HSFree.idle_unanswered_back` | `s_done` 只增；条件沿运行向后继承 | `HFMulti.sstep_grows`、`HFMulti.completed_kept` |
| `HSFree.jrun_steady_idle_unanswered` | `JRun` ＋ 该条件 ⇒ `HFMulti.Steady` | `HFMulti.conn_log_split` |
| `HSFree.strict_attrib_idle_unanswered`、`HSFree.exception_attrib_idle_unanswered`、`HSFree.sim_attrib_idle_unanswered` | 三条归属结论的新适用域 | 同上 ＋ `HeadKnown`（第三条还要 `HSGot.opens`） |
| `HSFree.idle_unanswered_weaker` | 两个条件在**状态层面**不同 | **不是**可达运行 |

| `HSGot.byclose_read_fin` | 以连接关闭定界的那一组，读到它的客户端已收到结束 | `HFClientRead.client_reads` ＋ `HFClientRead.byclose_only` |
| `HSGot.live`、`HSGot.opens_live`、`HSGot.reads_live` | 未关闭自己这一侧**或**未收到结束；比 `opens`、`reads` 都弱 | 定义 |
| `HSGot.live_back`、`HSGot.live_run`、`HSGot.jlive_back` | 沿步骤、沿运行向后继承 | 逐构造子检查 |
| `HSGot.sim_client_step_live` 及其 `steady_*_live`、`request_sim_*_live` | 同样的结论，前提弱化为 `HSGot.live` | 上三条 |
| `HSGot.steady_sim_head_unclosed` | 客户端未收到结束时的响应语义一致性，收尾方式不限 | `Steady` ＋ `HeadKnown` |
| `HSFree.client_step_free` | `HFMulti.client_step` 的结论，不带数量界 | `K_extra` 分支改用自己的请求序号 |
| `HSFree.idle_unanswered_run` | 可达运行上 `IdleUnanswered` ∧ `Steady` ∧ ¬`NoIdled` | `HSRefuse.ref_run` 的第一步 |

| `HSIdle.MInvX`、`HSIdle.minv_minvx` | 允许连接级记录越过请求数的不变量，是 `HFMulti.MInv` 的推广 | 定义 |
| `HSIdle.crossing_client`、`HSIdle.spent_client`、`HSIdle.crossing_extra` | 不动请求与记录的客户端步保留新情形；`K_extra` 让已取走部分变长 | 逐步检查 |
| `HSIdle.crossing_no_read` | 这一情形下读取步不可能发生 | owner 处没有请求 |
| `HSIdle.crossing_ahead` | 客户端登记请求且未取走该组字节时，情形退回 `HFMulti.Ahead` | `HFMulti.group_client` ＋ `HFMulti.ahead_last` ＋ `Framings`（后状态） |

| `HSIdle.blank_wrote_nil`、`HSIdle.blank_rhead_nil` | 一组写出的响应前面没有非空的空白前缀 | `Spec.pline` ＋ 状态行非空 |
| `HSIdle.unowned_blank_nil` | 遵守 `Should` 的客户端取不走那条 408 的任何字节 | `HFAssoc.Unowned` 的三支 |
| `HSIdle.client_step_x0` | 客户端每一步都保持 `HSIdle.MInvX0`，不带数量界 | `obeys (c_lv c) Should` ＋ `Framings`（后状态） |
| `HSIdle.idle_group_client`、`HSIdle.crossing0_ahead` | 那条 408 按新登记的请求读出，情形退回 `HFMulti.Ahead` | 只要 `Framings`，不需要 `JRun` |

| `HSIdle.r408b_ok`、`HSIdle.r408b_wrote` | 带正文的 408 是一组合法的写出 | `HFAssoc.octets_of` ＋ `RSer.rser_ok` |
| `HSIdle.split408`、`HSIdle.smug_octets` | 那段正文本身是一段完整的 200 响应文本 | `vm_compute` |
| `HSIdle.no_reqstart_nil` | 空输入上读不出请求起始，于是 `HFDuplex.AnswersFor` 给出的方法不是 HEAD／CONNECT | `Early.head_pre_complete` |
| `HSIdle.lax_crossing_run` | 九步可达运行：丢掉 408 的头部、在同一序号登记请求、把正文读成该请求的响应 | `HFConn.JStep` 逐步 ＋ `U_adrift` |
| `HSIdle.head_known_not_attrib` | **HS274 = NO**：`JRun ∧ HeadKnown ∧ live` 下三条归属命题同时失败，且该运行不满足 `Steady` | 上一条 ＋ `HSGot.steady_sim_attrib_live` 的逆否 |
| `HSIdle.head_known_not_exception` | **HS275 = NO**，`JRun → StrictAttrib` 也是 NO（HS277 的一半） | `HSAttrib.exception_strict_iff` ＋ `HSAttrib.request_strict_iff` |

| `HSIdle.LaterX`、`HSIdle.later_laterX`、`HSIdle.laterX_len`、`HSIdle.laterX_mono` | 前方的组链推广到末项是连接级记录的情形；`c_sent` 不能变长是真实限制 | 定义 ＋ `HFMulti.Later` 的三条性质 |
| `HSIdle.laterX_snoc_idle`、`HSIdle.ahead_snoc_idle` | 服务器回答那条 408 的一步：非流水线落到 `HSIdle.Crossing0`，流水线落到 `HSIdle.AheadI` | `HFMulti.server_step_q` 回答一步的对应物，要求那个序号上**没有**请求 |
| `HSIdle.MInvX1`、`HSIdle.minv_minvx1`、`HSIdle.minvx0_minvx1`、`HSIdle.minv_answer_idle` | 整步接回不变量，不带任何数量界 | `W_answer` 在那条记录上的结果形状 ＋ 写方已结束（显式前提） |

| `HSIdle.ChainP`、`HSIdle.AheadC`、`HSIdle.read_case_c` | 把 `HFMulti.read_case` 的链做成参数；两种链的实例都与原定义相等 | HF 的陈述一字未动 |
| `HSIdle.laterX_fill`、`HSIdle.fill_framings`、`HSIdle.aheadc_client_fill` | `K_start` 落在那条 408 的序号上时把 `LX_idle` 改写成 `LX_cons` | `HSIdle.idle_group_client`，只要 `Framings` |
| `HSIdle.MInvC`、`HSIdle.client_step_x1` | 客户端每一步都保持新不变量；`K_final` 之后下一项可能就是那条 408 | `obeys … Should` ＋ `Framings`（后状态），不带数量界 |
| `HSIdle.laterX_open`、`HSIdle.aheadc_open_ahead`、`HSIdle.minvc_open_minv` | 写方还开着时链里没有连接级记录，状态退回 `HFMulti.MInv` | `LX_idle` 要求写方已结束 |
| `HSIdle.reads1_entry`、`HSIdle.ends_idle`、`HSIdle.srun_idle_due`、`HSIdle.jrun_idle_last` | 那条记录蕴含连接已 due，并且是日志最后一条 | `R1_idle` 只在 `Reading` 下发生 ＋ `HFMulti.conn_log_split` |
| `HSIdle.server_step_shut`、`HSIdle.minvc_mono`、`HSIdle.server_step_free` | 服务器每一步都保持新不变量，**不带任何数量界** | 上两行 ＋ `HSFree.asked_has_request` |
| `HSIdle.gotinv_strict`、`HSIdle.jrun_minvc` | `GotInv` 本身就是归属；不变量沿运行成立 | `HFClientConn.KInv` 的 `ki_owns` ＋ `HFMulti.framings_back` |
| `HSIdle.strict_attrib_should`、`HSIdle.strict_attrib_head_should`、`HSIdle.exception_attrib_should` | **HS273d／HS274 收紧版 = YES**：遵守 `Should` 的客户端不需要任何数量条件；HF-R4 之后 `ExceptionAttrib` 恰好等价于日志存在条件 `HSIdle.ReadLogged`（提前响应可能在请求记录之前被读到） | 上面各条 |
| `HSIdle.final_case_c`、`HSIdle.sim_client_step_x` | `HFMulti.final_case` 的链也做成参数；`HSGot` 的语义步改吃 `MInvC` | 读取步在越过情形下由 `HSIdle.crossing_no_read` 排除 |
| `HSIdle.siminv_should`、`HSIdle.sim_attrib_should`、`HSIdle.sim_attrib_head_should` | **`HSGot.SimAttrib`、`HSGot.SimExact` 也不再需要 `Steady`** | 另加 `HSGot.live`（以关闭定界的组会被读短） |
| `HSIdle.attrib_should_joint` | **联合判定**：`JRun ∧ HeadKnown ∧ obeys (c_lv c) Should` 下 `StrictAttrib`、`ExceptionAttrib ↔ ReadLogged`、`RequestAttrib ↔ NoIdleRead ∧ ReadLogged`、`live → SimAttrib ∧ SimExact`（HF-R4 之后在 `vgroups` 上；`ReadLogged` 是已读响应所在序号有日志记录，`NoPre` 蕴含它） | 上面三行 ＋ `HSAttrib.log_bounds` |
| `HSIdle.should_not_request_attrib` | **遵守 `Should` 也得不到 `HSAttrib.RequestAttrib`**：`HFMultiEx.idle_crosses` 上 `StrictAttrib` 与 `ExceptionAttrib` 成立而 `NoIdleRead` 失败 | `HFMulti.steady_run` ＋ `HSIdle.strict_attrib_should` |

| `HSIdle.answers_pre2`、`HSIdle.refusal_pre2`、`HSIdle.may_refuse_pre2`、`HSIdle.then_drain_pre2`、`HSIdle.ends_pre2` | 两个字节上的 414 拒绝：按非 HEAD 的方法分帧，且不必关闭 | `Spec.Allowed` 的 414 支 ＋ `ST_drain` |
| `HSIdle.r414body_wrote` | 带正文的 414 是一组合法写出（不宣告关闭） | `HFAssoc.octets_of` ＋ `RSer.rser_ok` |
| `HSIdle.head_desync_run` | 十一步可达运行：HEAD 的响应没有正文，正文成了下一条响应 | `HFConn.JStep` 逐步 |
| `HSIdle.should_head_desync`、`HSIdle.strict_attrib_needs_head`、`HSIdle.framings_not_free` | **HS291 = NO**：遵守 `Should` 的客户端下 `Framings`、`HeadKnown` 与五条归属命题同时失败 | 上一条 ＋ `HSAttrib.exception_strict_iff`、`HSAttrib.request_strict_iff` |

| `HSIdle.Drifts`、`HSIdle.JRunD`、`HSIdle.should_no_drift`、`HSIdle.should_jrund` | 漂移步的足迹刻画：十个 `KStep` 构造子里只有 `K_extra` 有它，遵守 `Should` 的运行都不漂移 | 逐支检查 ＋ `HFAssoc.unowned_should` |
| `HSIdle.client_step_nodrift`、`HSIdle.jrund_minvc`、`HSIdle.strict_attrib_nodrift`、`HSIdle.sim_attrib_nodrift` | **HS292**：客户端侧的条件换成一步的禁令，结论不变 | `HSIdle.client_step_x1` 的同一段推理 ＋ `HSIdle.blank_wrote_nil` |
| `HSIdle.strict_attrib_should_again`、`HSIdle.sim_attrib_should_again` | 新条件涵盖旧条件（沿新路线重证 HS-IV-M 的两条主定理） | `HSIdle.should_jrund` |
| `HSIdle.plain_lax_run`、`HSIdle.nodrift_not_should` | 严格更弱：`Must` 级客户端的正常交换上归属成立，而旧定理的前提不成立 | `HFConn.JStep` 逐步 ＋ `HSIdle.no_drift_wait` |

<!-- entry theorems-lines 3770 -->

## HTTP 标准安全性 HS-IV-N：两项义务各自独立表述（HS303–HS308）

见 [`hs-iv-n-oblig-v1.md`](hs-iv-n-oblig-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSIdle.Keeps`、`HSIdle.keeps_nodrift`、`HSIdle.keeps_refl` | 客户端义务只看两个连接状态自己的字段，服务器的每一步自动满足 | `blank []` 为真 |
| `HSIdle.JRunK`、`HSIdle.jrunk_jrund`、`HSIdle.jrunk_jrun` | 逐步满足该义务的运行接到 HS292 的 `JRunD` 上 | `HSIdle.keeps_nodrift` |
| `HSIdle.BodyAgrees`、`HSIdle.framings_body_rule` | 服务器义务写成正文规则的一致性，与 `HFMulti.Framings` **等价** | `Response.no_body` 取 `st = 200` |
| `HSIdle.local_obligations_strict`、`local_obligations_sim`、`local_obligations_exception` | 两项义务联合推出严格归属、相似归属与 `ExceptionAttrib ⟺ ReadLogged`，前提里没有合规等级 | `HSIdle.strict_attrib_nodrift`、`sim_attrib_nodrift` |
| `HSIdle.plain_both_lax_run`、`HSIdle.local_obligations_not_should` | 两侧都在 `Must` 级的正常交换上归属成立 | `HFConn.JStep` 逐步 ＋ `HSIdle.keeps_wait` |
| `HSIdle.head_desync_keeps`、`HSIdle.keeps_not_enough` | HS291 的运行每一步都 `Keeps`，坏的是服务器的分帧依据 | `HSIdle.head_desync_run` 同一列步骤 |
| `HSIdle.body_rule_not_enough` | HS274 的运行有 `BodyAgrees`，坏的是客户端丢字节 | `HSIdle.head_known_not_attrib` ＋ `HSIdle.head_known_body_agrees` |

<!-- entry theorems-lines 3780 -->

## HTTP 标准安全性 HS-IV-N：修正后执行域上的重判（HS309–HS310）

见 [`hs-iv-n-rfc-v1.md`](hs-iv-n-rfc-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSLimit.JPathD`、`HSLimit.jpathd_refusal`、`HSLimit.jpathd_head`、`HSLimit.jpathd_rfc` | 本轮两条条件绑在实际联合运行走过的服务器状态上，并接回 `JRunD`、`JRun`、`SRun` | `HFLimits.LimitsOk` ＋ 每一步的 `RefusalStep` |
| `HSLimit.step_request_start`、`HSLimit.step_request_exists`、`HSLimit.limit_refusal_method`、`HSLimit.path_limit_method` | 限额拒绝的分帧方法就是客户端在该序号上发出的请求的方法 | `HFConn.conn_split` ＋ `HFServerConn.server_log` ＋ `HFSeq.sequence_boundary`、`texts_unique` |
| `HSLimit.path_head_known`、`HSLimit.path_strict_limits` | 合成判定：客户端无漂移 ＋ 服务器侧 RFC 条件 ⟹ `Framings ∧ StrictAttrib ∧ (live → SimAttrib ∧ SimExact)` | 日志里的拒绝都是限额拒绝，`Idled` 不落在 `HEAD` 上 |
| `HSLimit.pre2_he`、`HSLimit.head_desync_excluded` | **HS309d**：HS291 的原见证被配置本身排除 | `HFLimits.he_unfixed` ＋ `short_not_ok` |
| `HSLimit.may_wait_pre2`、`refusal_408_pre2`、`ends_408`、`rfc_desync_path`、`rfc_head_desync` | **HS310a**：新执行域上重判 HS291，仍为 **NO**（408 见证，两侧 `Should`、无漂移、`RfcRefusalPath`） | `HFServerRead.MayWait` ＋ `E_waits` ＋ `HFLimits.no_limits_ok` |
| `HSLimit.rfc_not_body`、`HSLimit.rfc_not_strict` | 修正后的协议语义**本身推不出**跨端分帧一致性与严格归属 | `HSLimit.rfc_head_desync` |
| `HSLimit.JPath`、`HSLimit.jpathd_jpath`、`HSLimit.jpath_rfc` | 只保留服务器侧条件的联合路径关系，覆盖无漂移的运行 | `JPathD` 去掉无漂移那一条 |
| `HSLimit.lax_cross_path`、`HSLimit.head_known_rfc`、`idle_cross_drifts`、`rfc_body_not_enough` | **HS310b**：HS274 的服务器路径原封不动留在新域内（与运行绑在同一条 `JPath` 上），排除它的是客户端那一步漂移 | `HFLimits.RefusalEntry` 对 `Idled` 无条件成立 |
| `HSLimit.rfc_gaps` | **HS310d**：三处留口——方法未定时的拒绝、连接自身的记录、`CloseOn408`（独立策略，非现行标准的 SHOULD；只证了现有见证不满足它） | `HFLimits.he_unfixed` ＋ `RefusalEntry` 对 `Idled` 成立 |

<!-- entry theorems-lines 3790 -->

## HTTP 标准安全性 HS-IV-O：关闭语义与前提性质（HS311–HS325）

见 [`hs-iv-o-close-v1.md`](hs-iv-o-close-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSClose.JPathG`、`HSClose.jpathg_jpathd`、`HSClose.jpathg_jpath` | 条件作参数的统一联合路径关系，HS309–HS310 的两条关系都是它的双向实例 | 逐构造子对应 |
| `HSClose.jpathg_weaken`、`jpathg_both_left`、`jpathg_both_right`、`jpathg_close_refusal`、`jpathg_both_jpath` | 条件可弱化、可合并、可拆分，判定不离开所针对的运行 | 归纳 |
| `HSClose.halted_step`、`HSClose.halted_run` | **HS320**：读取停下之后日志、模式与所欠的都不再变 | `HFSeq.Reads1` 产生记录的构造子都从 `Reading` 或 `Bodying` 出发 |
| `HSClose.answer_due_closes`、`refusal_answer_closes`、`idle_answer_closes`、`close408_group_closes` | **HS314、HS315**：答复一条 due 且最后的记录必须结束连接，`Should` 级服务器还要声明 close | `W_answer` 的前提 ＋ `HFDuplex.Told` ＋ 拒绝不可能用隧道组答复 |
| `HSClose.close_stops_client`、`stopped_files_nothing`、`close_stops_filing` | **HS316**：客户端归档声明 close 的响应后不再归档任何响应 | `HFClientConn.KInv` 的 `ki_told` ＋ 归档三支都要 `reads` |
| `HSClose.idle_head_breaks` | **HS317、HS318**：`Idled` 落在 HEAD 序号上必然破坏 `HeadKnown`／`Framings`／`BodyAgrees` | `HFServerConn.log_idled` ＋ `idle_framed` |
| `HSClose.idle_head_path`、`idle_head_witness`、`idle_premise_needed` | **HS319**：HS310c 第二项前提不可删（HS-F145 的 OPEN 关闭） | 无漂移见证，服务器每一步同时满足 `RefusalStep` 与 `CloseOn408` |
| `HSClose.jpathg_add_close`、`close_policy_free_client`、`close_policy_not_strict` | **HS321、HS322（HS-F146）**：修正域 ＋ `CloseOn408`、对客户端无任何要求时，严格归属为 **NO** | 策略只约束追加 `Refused` 408 那一步，见证日志里没有这种记录 |
| `HSClose.CloseKept`、`HSClose.close_kept_stops` | **HS-F147**：跨端关闭声明保持被命名，它正好是 HS315 到 HS316 之间缺的那一步（**该性质本身未证**） | 不借以 `HFMulti.Framings` 为前提的归属定理 |
| `HSClose.prefix_not_hopeless`、`prefix_not_bad_line`、`pre2_not_hopeless`、`prefix_refusal_cases` | **HS323（模型内部，HS-F150）**：完整严格请求的前缀上，`HFServerRead.Hopeless` 与 `Spec.BadRequestLine` 那两支拒绝都不可用 | `HFOctets.ReqOctets` 在 `Spec.strict` 上的回读 |
| `HSClose.unimplemented_fixed`、`expect_other_fixed`、`refusal_open_cases` | **HS323（模型内部）**：501 与 417 自带已读出的请求行，方法已定；非限额非 408 且方法未定的拒绝只剩 411 与空 Host 的 400 | `HFLimits.method_fixed_start` |
| `HSClose.sd_two_directions` | **HS324**：同一条运行上请求方向安全而响应归属失败 | `HSLimit.rfc_head_desync` ＋ `HSJoint.hs_conn_no` |

<!-- entry theorems-lines 3791 -->

## HTTP 标准安全性 HS-IV-P：严格响应归属的前提（HS326–HS345）

见 [`hs-iv-p-attrib-v1.md`](hs-iv-p-attrib-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSFixed.DomFree`、`DomKeep`、`DomShould`、`dom_should_keep`、`dom_keep_free`、`dom_free_run` | **HS326**：三个执行域及其包含关系，服务器路径就是这条运行自己的 | 都带修正域与 `HFLimits.CloseOn408`，差别在客户端条件与服务器等级 |
| `HSFixed.dom_should_nonvacuous`、`dom_keep_nonvacuous` | **HS327**：三档都不空 | HS319 的见证落在最窄那一档 |
| `HSFixed.dom_free_not_strict` | **HS328**：对客户端无要求时，严格归属为 **NO** | HS-IV-O 的见证 |
| `HSFixed.refusal_or_closing` | **HS329**：一条拒绝要么经 `Spec.Allowed`，要么是 §8 在连接收尾时对不完整请求的许可 | `HFServerRead.ServerSays` 的两支 |
| `HSFixed.text_req`、`text_not_hopeless`、`text_not_bad_line`、`reqline_req`、`reqstart_req`、`refusal_line` | **HS330**：联合运行里，既非限额也非 408 的 `Allowed` 拒绝必定在读出完整请求行之后做出 | 服务器输入是客户端完整严格请求的前缀或包含它；`Spec.ws_colon_at` 在起始行位置为假 |
| `HSFixed.mayrefuse_line_method`、`open_refusal_method` | **HS331**：输入里有完整请求行时，`HFDuplex.AnswersFor` 直接把分帧钉死 | 不需额外条件 |
| `HSFixed.SeenRefusalStep`、`path_refusal_method`、`path_head_known_seen`、`path_strict_seen` | **HS332**：HS310c 的前提从「每条拒绝都是限额状态」放宽成「没有 408 拒绝」 | 两个守卫：读侧仍开、确实收到字节；限额状态不需要它们 |
| `HSFixed.close_not_kept` | **HS333**：跨端关闭保持在 `DomFree` 上**不成立**——服务器声明 close，客户端在同序号归档了 200（不漂移的两档仍 OPEN） | `DomFree` 的那条运行，日志里没有任何 `Refused`，客户端漂移 |
| `HSFixed.GotDecided`、`got_decided_close_kept` | **HS334、HS335**：精确形式的归属反过来蕴涵关闭保持，故它不能作为证明归属的杠杆 | —— |
| `HSFixed.HeadKnownBut`、`head_known_but_head`、`head_known_but_none`、`head_known_but_equiv`、`but_not_enough` | **HS337–HS340**：豁免一个序号只有在那里压着 HEAD 时才真放宽，而那正是争议见证的形状——放宽有实质内容，该方向未被证伪 | 逐序号陈述的 `HeadKnown`；现有归属定理以整体 `Framings` 为前提故套不上 |
| `HSFixed.DomKeepSeen`、`dom_keep_seen_keep`、`dom_keep_seen_nonvacuous`、`dom_keep_seen_strict` | **HS341**：在 `DomKeepSeen` 上还能坏事的只剩 408 拒绝与 HEAD 序号上的连接自身记录；`DomKeep` 另有不满足守卫的拒绝一类 | 两个守卫加在服务器步骤上；`dom_keep_seen_keep` 只是单向 |
| `HSFixed.close408_stops_filing` | **HS342**：`Should` 级服务器 ＋ 关闭保持 ⟹ 客户端此后一条都不再归档 | 关闭保持是其中唯一未证的前提 |
| `HSFixed.dom_free_should_not_strict` | **HS343**：服务器遵守 §9.6 的 SHOULD 弥补不了一个漂移的客户端（不漂移时是否起作用仍 OPEN） | `HSRefuse.origin_late` 的等级就是 `Should` |
| `HSFixed.sd_rv_same_hole` | **HS344**：SD-II 的 `SOResp.InstAttribRV` 败在同一个见证上，整条读完 408 的客户端满足它；两条线的适用域并不相同 | `SOResp.inst_attrib_rv` 还要求带标签运行与 `reads`；两项转移结论列为待验证 |

<!-- entry theorems-lines 3792 -->

## HTTP 标准安全性 HS-IV-Q（第一批）：响应头的唯一性与跨端关闭保持（HS346–HS355）

见 [`hs-iv-q-rhead-v1.md`](hs-iv-q-rhead-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSRHead.rhead_one`、`HSRHead.rhead_field_values`、`HSRHead.rhead_says_close` | **HS346、HS347**：同一串字节上的两次响应头解析，版本、状态码、原因短语与剩余输入都相同，字段相似，字段取值语义与 close 声明相同 | `Response.RHead` 的定义不含请求方法；`Response.RHead_mono` ＋ `Response.rhead_exec_complete` ＋ `SpRun.fs_sim` |
| `HSRHead.resp_head_one` | **HS347**：两次 `Response.Resp` 方法不同、profile 不同、是否到末尾不同，仍给出同一个头部（正文不在内） | 同上，经 `Rs_intro` 的头部分量 |
| `HSRHead.pline_more`、`fields_more`、`rhead_more`、`rhead_prefix_one` | **HS348、HS349**：头部不受后来字节影响；前缀上读出的头部就是任何扩展上读出的头部 | 对 `Fields` 的五个构造子逐一搬运 |
| `HSRHead.written_close_kept`、`written_close_stops` | **HS350**：服务器按 `RSer.rser` 写出的 close，就是客户端在那串字节上读出的 close，**不经任何归属定理** | `RSer.rser_ok` ＋ `RSer.rser_roundtrip` ＋ HS346 |
| `HSRHead.CloseKeptFinal`、`close_kept_final`、`close_final_stops`、`close_final_stops_filing` | **HS351、HS352（HS-F152）**：`HSClose.CloseKept` 中间响应那部分义务从未被用过，可以撤掉 | 一条带 close 的记录即足以停下客户端 |
| `HSRHead.ReadAligned`、`aligned_close_kept`、`aligned_close_final` | **HS352**：剩下的不是关于 close 的问题，而是关于字节位置的问题 | 把「记录读自该组最后一条响应的字节」单列为条件 |
| `HSRHead.HeadOctets`、`rspoctets_head`、`byclose_head`、`head_octets_close` | **HS353**：服务器放上线路的两种方式都给出「那串字节以该响应头部开头」，在其上读出的响应与它头部一致 | `HFOctets.RspOctets` 与 `HFOctets.ByClose` 两支 |
| `HSRHead.wrote_last`、`wrote_nonnil`、`last_cons_ne`、`replied_wrote`、`replies_split` | **HS354**：一组的字节以该组最后一条响应的头部字节结尾，并在已写出的文本里占一段 | 对 `HFDuplex.Wrote` 与 `HFServerConn.Replies` 归纳 |
| `HSRHead.server_last_head` | **HS355**：服务器一侧的对齐义务无条件成立，**不假设任何分帧一致性** | `HFServerConn.SInv` 的 `si_said` |
| `HSRHead.GotAtGroup`、`got_at_group_kept`、`got_at_group_stops`、`got_at_group_head` | **HS355**：客户端读取位置条件之下，完整的 `HSClose.CloseKept`、408 链条结论与状态码／字段归属都成立，全程不用 `HFMulti.Framings`（该条件本身未证） | 客户端在该序号上的记录读自该组最后一条响应的头部字节 |
| `HSRHead.wrote_single_head`、`piece_head`、`GotAtPiece`、`got_at_piece_head` | **HS-F157**：按组内位置的对应——每条记录只与它自己那一条组内响应一致，中间响应不再被要求与最终响应相同 | `SOResp.Piece` ＋ 服务器写出的三种方式 |
| `HSRHead.GotPlaced`、`got_placed_piece`、`got_placed_head` | **HS-F158**：把四项位置写全（组的起点、组内起点、两侧字节的开头、客户端读点），结论不变 | 沿用 `SOResp.InstAttribR` 的形状 |
| `HSRHead.server_last_head_sent` | **HS-F158**：该组文本已写完时，分解落在真正写出的 `s_out s` 上 | `s_left s = []` |
| `HSRHead.interim_up_not_101`、`is_final_not_101`、`interim_high`、`refusal_final`、`close_kept_final_hf` | **HS-F159**：`Response.interim` 与 `HFAssoc.is_final` 只在 101 上不同；本轮涉及的拒绝与 408 上两种判定一致 | 状态码不小于 400 |

<!-- entry theorems-lines 3793 -->

## HTTP 标准安全性 HS-IV-Q（第二批）：客户端读取轨迹与守卫的判定（HS353、HS359–HS360）

见 [`hs-iv-q-align-v1.md`](hs-iv-q-align-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSAlign.rbody_cut`、`resp_chunk`、`skipped_chunk` | 客户端读出的每条响应都从手上字节的开头切下一段，段首是它的头部 | 对 `Response.RBody` 的五个构造子逐一处理；不限 profile，也不限是否到末尾 |
| `HSAlign.ChunkHead`、`Seg`、`ReadTrace`、`client_read_trace` | **HS353（客户端一半）**：已读过的字节 `c_all k = concat us ++ c_in k` 切成「读出的响应 ＋ 按 `HFAssoc.Unowned` 丢弃」的序列 | 对客户端运行的十个构造子归纳 |
| `HSAlign.client_read_trace_should` | `Should` 级客户端丢掉的段都是空白的 | `U_close` 被 `n <> CStop` 排除，`U_adrift` 要求不遵守 `Should` |
| `HSAlign.mayrefuse_nonempty`、`step_request_ne` | **HS359**：守卫「输入非空」是免费的——`HFServerConn.MayRefuse` 本就含 `HFServerRead.ReqBegun`，而桥接只用它得到这一件事 | `HSLimit.step_request_exists` 的证明末尾只需要与空输入矛盾 |
| `HSAlign.any_refusal_method` | **HS360**：§8 那一支只带 400 或 408，所以其他状态码上「读侧仍开」这个守卫用不上 | `HSFixed.refusal_or_closing` ＋ `HSFixed.refusal_line` |
| `HSAlign.Seen400Step`、`seen_of_seen400`、`path_refusal_method_400`、`path_head_known_400`、`path_strict_400` | **HS360**：守卫缩成一条「状态码不是 400，或读侧仍开」，HS332 的三条结论原样成立 | 比 `HSFixed.SeenRefusalStep` 弱 |
| `HSAlign.DomKeep400`、`dom_keep_seen_400`、`dom_keep_400_strict` | **HS360**：相应执行域上的 YES；HS-F151 的第三类收缩为「读侧关闭后的 400 拒绝」 | 仍要「没有 408 拒绝」与「`Idled` 不落在 HEAD 序号上」 |
| `HSAlign.CSeg`、`CTrace`、`cseg_seg`、`ctrace_readtrace`、`kstep_got`、`cseg_mono`、`client_ctrace` | **HS-F160**：每段带上标签——读出并归档（带序号与记录）、跳过、丢弃；区间仍未记 | 归档只增不减 |
| `HSAlign.close_400_cases`、`close_400_ordinary` | **HS-F162**：读侧关闭后的 400 分两支——普通拒绝（与结束状态无关，仍在读出请求行之后）与 §8 那一支（必带 `NoRequest` 与 `ReqBegun`） | `HFServerRead.ServerSays` 的两条拒绝来源 |

<!-- entry theorems-lines 3794 -->

## HTTP 标准安全性 HS-IV-Q（第三、四批）：同一字节起点与归纳的前提位置（HS353a、HS354a、HS355a–b、HS356–HS358）

见 [`hs-iv-q-place-v1.md`](hs-iv-q-place-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSAhead.wrote_first_head`、`aheadi_read_head`、`ahead_read_head` | **HS355c**：不变量的 `HFMulti.Ahead` 那一支上两个偏移量按构造相等，所以客户端在读点上读到的就是该组下一条尚未归档的响应的头部 | 服务器已决定当前序号那一组（`c_owner k < vdone s`） |
| `HSAhead.minvc_aheadc`、`minvc_read_case`、`minvc_read_head` | **HS363**：当前序号上有已发出的请求时交叉态不成立（`HSIdle.crossing_no_read`），而归档一条响应的那一步本身就提供这样的请求；于是在 `HSIdle.MInvC` 之下，客户端读出的记录就是该组下一条尚未归档的响应（`SentAs`），字节一层上读点就是它的头部 | `HSIdle.MInvC`（其自身仍由 `HFMulti.Framings` 得到） |
| `HSAhead.read_head_or_crossing` | **HS355c（二值）**：读点上的响应就是该组下一条尚未归档的响应，**除非这条运行处在 `HSIdle.Crossing0` 交叉态**；陈述里没有任何分帧条件 | `HSIdle.MInvC` ＋ `reads k` |
| HS-F163 的限定 | 同一起点上头部语义一致**不**蕴涵后续读点一致：方法相关的正文定界差异仍可能让下一次读取的起点分开，这里不给出任何关于全部走私或全部语义失步的成因判定 | — |
| HS-F164 的限定 | `HSPlace.GotAtOffset` 里存在量化的 `w`、`pp` 尚未绑定服务器实际输出中该组的区间，`p1` 也未绑定产生该记录的消费事件；当前读点的对应已证（`HSAhead.minvc_read_case`），任意历史记录的实际区间来源未由 `GotAtOffset` 单独证明 | — |
| `HSPlace.begins_common`、`prefix_at_length` | 同一串字节的两个开头总有一个是另一个的开头；等长的前缀相同 | `app_eq_app` |
| `HSPlace.head_same_start` | **HS355a**：两次读取从同一个字节开始，就读出同一个头部——版本、状态码一致，字段语义相似，close 声明相同 | 不需读到末尾、不需同一 profile、不需方法共识，不用 `HFMulti.Framings` |
| `HSPlace.place_head` | **HS355b**：写成偏移量——客户端读点与服务器响应起点的偏移量相等时结论成立 | `HFConn.conn_ends` 的 `Begins (c_all k) (s_out s)` |
| `HSPlace.GotAtOffset`、`got_at_offset_head` | **HS353a、HS354a**：带区间的条件（组起点、组内起点、客户端读点、偏移量关系），每条记录与它自己那一条组内响应一致 | 组内位置用 `SOResp.Piece`；偏移量相等本身未证 |
| `HSPlace.got_at_offset_close`、`got_at_offset_stops` | 服务器声明的 close 就是客户端读到的 close，客户端此后不再归档 | 接 `HSClose.close_stops_client` |
| `HSMinv.FramingsAt`、`framings_at`、`IdleFramings`、`framings_idle`、`idle_framings_but` | **HS356**：逐序号的框架一致性，以及只管连接自身记录那些序号的版本 | —— |
| `HSMinv.idle_group_client_idle`、`crossing0_ahead_idle`、`fill_framings_idle`、`aheadc_client_fill_idle`、`client_step_idle` | **HS356、HS357**：归纳的客户端一侧只用到连接自身记录那些序号上的一致 | 脚本是 `HSIdle.client_step_x1` 的副本，HSIdle 未改 |
| `HSMinv.MixRun`、`mixrun_jrun`、`mixrun_minvc`、`mixrun_strict` | **HS357**：客户端步只要求弱前提、服务器步要求全局前提的运行，照样带着 `HSIdle.MInvC` 并给出严格归属 | `HSIdle.jrun_minvc` 是每步都要全局前提的特例 |
| `HSMinv.ServerNeeds`、`server_needs_of_framings`、`mix_client_but` | **HS358**：服务器一侧的用处定位在它答复的那个序号；被豁免的序号上没有连接自身记录时，客户端各步对它毫无要求 | `HFMulti.group_client` 仍取全局条件，逐序号化未做 |
<!-- entry theorems-lines 3796 -->
### `theories/HSTimeout.v`

`jpathg_keep`、`dom_keep_408_terminal`、`dom_keep_408_log_closed`、`NoIdleHead`、`IdleHead`、`Terminal408`、`no_idle_head_iff`、`keep400_noidlehead_strict_or_timeout`、`should400_noidlehead_strict_or_timeout`、`idle_head_b`、`idle_head_b_false`、`idle_head_b_true`、`keep400_cases`、`ServerNeedsPre`、`server_needs_pre_of_framings`、`ServerStepLocal`、`server_step_local_holds_of_framings`、`LocRun`、`locrun_jrun`、`locrun_minvc`、`locrun_strict`、`aheadi_wrote`、`aheadc_wrote`、`idle_head_breaks_framings`。

<!-- entry theorems-lines 3797 -->
### `theories/HSNeed.v`

`idle_head_minvc`、`need_not_framings`、`strict_needs_only_gotinv`、`minvc_gotinv`、`GotInvKept`、`gotinv_kept_of_minvc`、`minvc_at_idle_head`、`gotinv_server_same`、`gotinv_client_same`、`gotinv_server_quiet`。

<!-- entry theorems-lines 3798 -->
### `theories/HSTail.v`

`GotAt`、`GotInvBut`、`gotinv_at`、`gotinv_but`、`gotinv_tail`、`gotinv_of_but`、`gotinv_of_but_quiet`、`gotinv_tail_free`、`idle_head_gotinv_split`、`idle_head_but`、`gotinv_split_roundtrip`。

<!-- entry theorems-lines 3799 -->
### `theories/HSStrong.v`

`head_desync_mid`、`desync_sentas`、`desync_gotinv`、`desync_strict`、`desync_not_minvc`、`strict_without_minvc`、`gotinv_not_minvc`。

<!-- entry theorems-lines 3800 -->
### `theories/HSDrift.v`

`client_step_idle_nodrift`、`MixRunD`、`mixrund_jrun`、`mixrund_minvc`、`mixrund_strict`、`LocRunD`、`locrund_jrun`、`locrund_minvc`、`locrund_strict`、`mixrun_mixrund`。

<!-- entry theorems-lines 3801 -->
### `theories/HSHeadTail.v`

`sentas_of_head`、`sentas_split`、`resp_body_nil`、`head_octets_reason`、`sentas_of_start`、`gotat_single_head`、`gotinv_tail_head`、`head_no_body`、`head_not_tunnel`、`gotat_head_index`。

<!-- entry theorems-lines 3802 -->
### `theories/HSJudge.v`

`srv_lim_not_ok`、`desync_not_free`、`desync_not_keep`、`desync_not_should`、`head_desync_outside`、`drifts_km1_km2`、`km1_km2_not_nodrift`、`two_causes`、`dom_keep_jrund`、`dom_keep_framings_strict`、`dom_should_framings_strict`、`lax_head_known`、`lax_not_strict`、`lax_not_keep`、`rfc_desync_not_keep`、`rfc_desync_not_should`、`keep_client_step`、`keep_client_stays`、`keep400_disagree_408`、`keep_seen_disagree_408`、`keep_judgement`。

<!-- entry theorems-lines 3803 -->
### `theories/HSKeepBut.v`

`gotat_fits`、`gotat_same`、`gotat_grow`、`GroupsKeep`、`groups_keep_same`、`groups_keep_append`、`gotinvbut_server`、`gotinv_server`、`gotinvbut_file`、`gotinvbut_advance`、`gotinvbut_file_advance`、`keepbut_obligations`。

<!-- entry theorems-lines 3804 -->
### `theories/HSStart.v`

`read_starts_at_group`、`start_sentas`、`run_start_sentas`、`run_start_gotat`、`run_start_gotat_advance`、`start_obligations`。

<!-- entry theorems-lines 3805 -->
### `theories/HSFiled.v`

`filed_once`、`filed_elsewhere`、`groups_keep_quiet`、`groups_keep_answer`、`run_file_gotinv`、`owner_advance`、`final_filing_reachable`、`run_file_advance_gotinv`、`run_file_strict`、`run_file_advance_strict`、`run_file_strict_head`。

<!-- entry theorems-lines 3806 -->
### `theories/HSCases.v`

`HeadDecides`、`decides_head`、`refusal_no_body`、`refusal_no_tunnel`、`refusal_decides_iff`、`case_408`、`case_400`、`case_idle_head`、`decides_304`、`decides_204`、`run_file_strict_decides`、`three_classes`。

<!-- entry theorems-lines 3807 -->
### `theories/HSInduct.v`

`gotinvbut_fresh`、`gotinvbut_same`、`ButRun`、`butrun_jrun`、`butrun_gotinvbut`、`butrun_gotinv`、`butrun_strict`、`butrun_strict_quiet`、`butrun_final_step`、`idle_head_decides`、`keep400_idle_head_strict`、`keep400_what_is_left`、`refusal_body_is_the_gap`。

<!-- entry theorems-lines 3808 -->
### `theories/HSBody.v`

`AlignedAt`、`WroteFor`、`StartsAt`、`starts_at_split`、`wrote_for_is_method_relative`、`minvc_starts_at`、`wrote_front`、`starts_at_sentas`、`starts_at_sentas_open`、`starts_at_sentas_prefix`、`starts_at_body`、`refusal_body_closed`、`starts_at_gotat`、`minvc_gotat`、`body_obligation_discharged`、`alignment_is_what_is_left`。

<!-- entry theorems-lines 3809 -->
### `theories/HSGroups.v`

`sstep_said_pre`、`vgroups_grow_at`、`sstep_groups_keep`、`minvc_groups_keep`、`minv_groups_keep`、`jstep_server_groups_keep`、`butrun_server_step`、`butrun_server_step_minvc`、`server_obligation_settled`、`owner_bound_not_free`、`server_step_under_bound`。

<!-- entry theorems-lines 3810 -->
### `theories/HSClient.v`

`jrun_queue`、`jrun_final_step`、`final_filing_step`、`SameStart`、`same_start_aligned`、`aligned_is_the_weak_reading`、`wrote_tail_nil`、`starts_at_gotat_advance`、`snoc_neq`、`kstep_got_owner`、`butrun_client_step`、`butrun_step`、`butrun_step_bound`、`quiet_from_fresh`、`step_obligations_named`。

<!-- entry theorems-lines 3811 -->
### `theories/HSLocal.v`

`sstep_said_grow`、`vgroups_keep_said`、`groups_keep_pre_nil`、`sstep_said_pre_final`、`groups_keep_pre_final`、`groups_keep_owner_said`、`sstep_groups_keep_local`、`sstep_groups_keep_sharp`、`jstep_groups_keep_local`、`butrun_server_step_local`、`butrun_step_local`、`owner_bound_failure_is_not_keep_failure`、`keep_failure_needs_unfinished_early`。

<!-- entry theorems-lines 3812 -->
### `theories/HSFramed.v`

`step_local`、`server_step_local`、`locrun_minvc_now`、`locrun_strict_now`、`locrund_minvc_now`、`locrund_strict_now`、`strict_without_interface`。

<!-- entry theorems-lines 3813 -->
### `theories/HSIdleHead.v`

`HeadReadAt`、`HeadGroupSingle`、`head_read_group`、`head_read_gotat`、`butrun_head_file`、`butrun_head_strict`、`idle_head_run_strict`、`idle_head_obligation_named`。

<!-- entry theorems-lines 3814 -->
### `theories/HSIdleAnswer.v`

`vgroups_tail_one`、`groups_keep_owner_said_at`、`butrun_step_local_guarded`、`head_group_single_not_necessary`、`replied_idle_group`、`head_group_single_replied`、`idle_record_408`、`idle_record_single`、`idle_index_strict`、`filed_needs_group`、`group_says_nothing_of_the_client`、`idle_head_answered`、`group_single_without_filing`。

<!-- entry theorems-lines 3815 -->
### `theories/HSIdleFrozen.v`

`idle_head_not_idle_framings`、`kstep_sent_at`、`locrund_no_client_step_at_idle_head`、`locrund_idle_head_frozen`、`locrund_idle_head_strict`、`locrund_idle_head_is_frozen`、`idle_head_rules_out_locrund_route`、`idle_head_gap_is_the_pre_group`。

<!-- entry theorems-lines 3816 -->
### `theories/HSIdlePre.v`

`reads1_halted_entry`、`reads1_bodying_entry`、`reads1_bodying_none`、`reads1_halted_none`、`sstep_pre_at`、`srun_pre_at`、`pre_entry_took`、`idled_no_pre`、`idled_groups_said`、`idled_index_said`、`idle_record_408_any`、`idle_head_gap_closed`。

<!-- entry theorems-lines 3817 -->
### `theories/HSKeepStrict.v`

`sstep_groups_grow`、`sstep_respdecided`、`sstep_strict`、`srun_strict`、`kstep_strict_nofile`、`strict_lost_only_when_filing`、`jstep_strict`、`strict_run`、`strict_all_fileok`、`fileok_iff_strict`、`idle_head_keeps`、`not_fileok_cl_should`、`dom_keep_not_fileok`、`dom_keep_fileok_no`、`dom_should_fileok_no`。

<!-- entry theorems-lines 3818 -->
### `theories/HSHccFix.v`

`hok_refl`、`hok_sym`、`hok_trans`、`hverdicts_disjoint`、`hcci_parts`、`exec_policy_rfc`、`exec_rfc_base`、`exec_policy_base`、`dom_keep_policy`、`dom_should_policy`、`exec_layers_nonempty`。

<!-- entry theorems-lines 3819 -->
### `theories/HSProjReq.v`

`withspans_nth`、`withspans_length`、`iw_of_nth`、`iw_of_faithful`、`took_prefix_nth`、`ir_of_nth`、`ir_of_faithful`、`took_prefix_all`、`ir_of_complete`、`bodying_not_reqproj`、`proj_align`、`proj_sem`、`proj_request_side`、`reqproj_nonvacuous`。

<!-- entry theorems-lines 3820 -->
### `theories/HSProjResp.v`

`byclose_nonempty`、`rsptext_nonempty`、`wrote_chunks`、`spans_of_nth`、`spans_of_nonempty`、`spans_of_seq`、`concat_split`、`firstn_snoc`、`resp_instance_spans`、`inst_at_tagged`、`inst_at_tagged_other`、`group_inst_count`。

<!-- entry theorems-lines 3821 -->
### `theories/HSProjIg.v`

`inst_at_app`、`excl_app`、`nonempty_app`、`spans_of_le`、`spans_of_pos`、`slice_app`、`gtexts_ig`、`resp_span_ig`。

<!-- entry theorems-lines 3822 -->
### `theories/HSProjIc.v`

`forall2_nth_l`、`recs_at_tagged`、`recs_at_tagged_other`、`group_records_spans`、`group_lrespi_at`。

<!-- entry theorems-lines 3823 -->
### `theories/HSProjWf.v`

`withspans_fst_nth`、`qspan_seq`、`iw_of_seq`、`took_prefix_bound`、`ir_of_seq`、`reqproj_obswf`、`iw_of_length`、`owner_le`、`group_known`。

<!-- entry theorems-lines 3824 -->
### `theories/HSProjNone.v`

`took_prefix_stops`、`idle_no_read`、`idle_forces_none`、`igspec_tagok`、`lrespi_fails`、`idle_record_breaks_lrespi`、`idle_record_not_hcci`。

<!-- entry theorems-lines 3825 -->
### `theories/HSProjConn.v`

`nth_error_firstn_lt`、`respspan_gtexts`、`ic_of_snd`、`recs_at_ic_of`、`conn_projection`、`conn_projection_safe`。

<!-- entry theorems-lines 3826 -->
### `theories/HSProjEx.v`、`theories/HSProjDiff.v`

`two_reads`、`two_headknown`、`two_nopartial`、`two_safe`、`one_done`、`one_safe`；`sent_as_same`、`idle_joint`、`idle_not_hcci`、`idle_no_smuggling`。

<!-- entry theorems-lines 3827 -->
### `theories/HSProjFix.v`

`inst_at_some`、`refused_is_asked`、`late_took_dropped`、`pre_group_beyond`、`spans_reach_unsent`、`qspan_past_out`。

<!-- entry theorems-lines 4430 -->
### `theories/HSH3Made.v`

`HSH3Made.ahead_is_a_run`、`HSH3Made.ahead_split`、`HSH3Made.ahead_starts`、`HSH3Made.ahead_unread`、`HSH3Made.ahead_stray`、`HSH3Made.any_source_over`、`HSH3Made.read_then_answers`、`HSH3Made.unread_then_stray`、`HSH3Made.grounded_not_from_wire`、`HSH3Made.no_desync_from_domain`、`HSH3Made.ahead_not_in_domain`、`HSH3Made.fit_split`、`HSH3Made.mix_split`、`HSH3Made.mix_other_request`。

<!-- entry theorems-lines 4442 -->
| `HSH3Turn.prompted_drained` | `Prompted` 下每个 `CDone` 处该 lane 已 `HFXH3End.Drained` | 无 |
| `HSH3Turn.settled_promptly` | `Settled` 的执行可以补回缺的 `CEnd`，运行与投影不变 | 无 |
| `HSH3Turn.deeds_promptly` | 补声明不改 `TRDesyncThree.deeds3` 的任何一条 | 无 |
| `HSH3Turn.settled_no_desync` | 域内 ＋ `Settled` ＋ `TRConn3.In_turn` ⟹ 无 SD 2.0 失步（不要 `Prompted`） | 无 |
| `HSH3Turn.lift_settled` | `HSH3Core.lift_ends` 的 `Can_end` 前提即 `Settled` | 无 |
| `HSH3Turn.fit_settled`、`HSH3Turn.mix_settled` | HS660 与 HS663 的执行都满足 `Settled` | 无 |
| `HSH3Turn.part_early_not_settled` | 提前声明的执行不满足 `Settled` | 无 |
| `HSH3Turn.bare_settled`、`HSH3Turn.bare_not_prompted` | 有真实声明、满足义务、没有记账 | 无 |
| `HSH3Turn.stopped_prompted`、`HSH3Turn.stopped_not_settled` | 交付完毕后合法叫停：`Prompted` 成立而 `Settled` 不成立 | 无 |
| `HSH3Turn.unasked_undelivered` | 域内一无所读就作答者，此前这条流上也没有过交付 | 无 |

<!-- entry theorems-lines 4454 -->
| `HSH3Blind.blind_is_a_pair` | 「没读就作答」的执行在形式化合规域里（`HSH3Fit.H3Fit`） | 无 |
| `HSH3Blind.blind_request_arrived` | 响应开始写出时请求已全部到达、客户端已结束该流，服务器未读 | 无 |
| `HSH3Blind.blind_order` | 读取、字段交付、段确认的下标次序：确认在解码之后 | 无 |
| `HSH3Blind.blind_not_in_turn` | `HSH3Fit.H3Fit` 推不出 `TRConn3.In_turn` | 无 |
| `HSH3Blind.blind_desync3` | 同一条执行上有冻结 SD 2.0 的归属失步 | 无 |
| `HSH3Blind.blind_settled` | 同一条执行满足 HS675 的 `HSH3Turn.Settled` | 无 |
| `HSH3Blind.blind_state_at_answer` | 作答时刻 lane `(AtClient, 0)` 的实际状态与两处 `heard` | 无 |

<!-- entry theorems-lines 4514 -->
| `HSVers.h1_take_not_on_conn` | HTTP/1.1：投影定不下客户端把八位组用在哪条请求上 | 无 |
| `HSVers.h1_plus_not_on_use` | HTTP/1.1：投影加使用事实仍定不下 SD 2.1 判定 | 无 |
| `HSVers.versions_table` | 三个版本的这两条并排 | 无 |
| `HSVers.not_settles_grows` | 视角与性质不变时，不可确定性随执行域扩大自动保持（`HSSeen.settles_domain` 的逆否） | 无 |

<!-- entry theorems-lines 4502 -->
| `HSH2Made.plus_split2` | HTTP/2 的 SD 2.1 判定 ＝ 投影上的 `HSH2Made.Wire_part2` ∨ 归属 | 无 |
| `HSH2Made.turn_on_conn`、`HSH2Made.part_on_conn` | `TRFreeRun.In_turn2` 与那一块由形式化连接投影决定 | 无 |
| `HSH2Made.take_on_use2` | 客户端取了哪个八位组由投影加使用事实决定 | 无 |
| `HSH2Made.astray_not_on_use2_g`、`HSH2Made.plus_not_on_use2_g` | 归属与判定在 `TRMade2.Grounded2` 子域上就已经定不下来 | 无 |
| `HSH2Made.astray_not_on_use2`、`HSH2Made.plus_not_on_use2` | 一般域的同一结论（经 `HSSeen.settles_domain`） | 无 |
| `HSH2Made.two_part_free` | 那对见证上投影一块不成立，差别全在归属 | 无 |
| `HSH2Made.shape_wire`、`HSH2Made.on_iwire_shape` | HS685 的较粗投影**经 `HFXH2Into.shape` 映射之后**是 `TRMade2.conn` 的函数（不含原始事件表，HS-F385） | 无 |
| `HSH2Made.h2_levels` | HTTP/2 三层分类的汇总 | 无 |

<!-- entry theorems-lines 4490 -->
| `HSSeen.Settles`、`HSSeen.view_settles`、`HSSeen.settles_read` | 一种视角决定一个性质，等价于存在只看该视角的判据（与协议无关） | 无 |
| `HSSeen.settles_finer`、`HSSeen.settles_domain` | 粗视角决定的细视角也决定；被决定的性质随执行域缩小而保持 | 无 |
| `HSH2Seen.said_wire`、`HSH2Seen.said_units_wire` | HTTP/2 上一端说过什么是线路投影的函数 | 无 |
| `HSH2Seen.generated_on_wire` | 某端在某流上生成的第 k 条消息由线路投影决定 | 无 |
| `HSH2Seen.one_unread`、`HSH2Seen.one_same_wire` | 与 HS641 放上同样字节、只少末次读的执行 | 无 |
| `HSH2Seen.one_unread_undelivered` | 那条执行里客户端不持有整条响应 | 无 |
| `HSH2Seen.delivery_not_on_wire` | 客户端是否持有整条响应，线路投影定不下来 | 无 |
| `HSH2Seen.h2_origin_facts`、`HSH2Seen.h2_table` | 这一层给的来源事实，与 HTTP/2 这一行的汇总 | 无 |

<!-- entry theorems-lines 4478 -->
| `HSSeen.view_settles`、`HSSeen.settles_read` | 被一种视角决定，等价于存在只看该视角的判据 | 无 |
| `HSSeen.settles_finer` | 粗视角决定的性质，细视角也决定 | 无 |
| `HSH3Seen.plus_split` | SD 2.1 判定 ＝ 投影上的三项（`HSH3Seen.Wire_part`）∨ 归属 | 无 |
| `HSH3Seen.turn_on_record`、`HSH3Seen.part_on_record` | `TRConn3.In_turn` 与那三项由连接记录决定 | 无 |
| `HSH3Seen.take_on_use`、`HSH3Seen.take_not_on_record` | 客户端取了哪个响应：要使用事实，记录不够 | 无 |
| `HSH3Seen.astray_not_on_use`、`HSH3Seen.plus_not_on_use`、`HSH3Seen.own_not_on_use` | 归属、SD 2.1 判定、`HXMade3.Own_stream` 都不被记录加使用事实决定 | 无 |
| `HSH3Seen.mix_part_free` | HS678 那对执行上 `Wire_part` 不成立，差别全在归属 | 无 |
| `HSH3Seen.seen_table` | 三层分类的汇总，并给出严格可分的见证 | 无 |
| `HSH3Seen.mix_lift` | `mix_c` 上有一条不含 `WTake`、满足 `HXMade3.Grounded` 的 SD 2.1 运行 | 无 |
| `HSSeen.settles_domain` | 被一种视角决定的性质，在任何更小的执行域上仍被它决定 | 无 |
| `HSH3Seen.take_not_on_record_g`、`HSH3Seen.astray_not_on_use_g`、`HSH3Seen.plus_not_on_use_g`、`HSH3Seen.own_not_on_use_g` | 四条否定结论在 `HXMade3.Grounded` 子域上成立 | 无 |
| `HSH3Seen.grounded_table` | 三层分类在 `HXMade3.Grounded` 子域上的整张表 | 无 |

<!-- entry theorems-lines 4466 -->
| `HSH3Lanes.mix_two_sources` | 同一投影上两条 `HXMade3.Grounded` 的执行，来源登记不同，只有一条是 `HXMade3.Own_stream` | 无 |
| `HSH3Lanes.blind_no_own` | 投影为 `HSH3Blind.blind_c` 时 `Grounded` 与 `Own_stream` 不能同时成立 | 无 |
| `HSH3Lanes.blind_answer_elsewhere` | 在 `Grounded` 下那条 200 的来源必然不是流 0 自己 | 无 |
| `HSH3Lanes.blind_any_source` | 任何 `HXMade3.Named` 的来源标签在盲答执行上都可达 | 无 |
| `HSH3Lanes.blind_grounded` | 盲答执行上 `Grounded` 可达（响应登记为无来源） | 无 |
| `HSH3Lanes.blind_w_no_own` | 同一结论在 SD 2.1 的 `TRMade3.WRun` 上 | 无 |
| `HSH3Lanes.heard_at_writes` | 在 `firstn k c` 上听到过，就在每个响应帧写出位置都听到过 | 无 |
| `HSH3Lanes.mix_two_verdicts` | 同一连接、同一使用事实的两次 SD 2.1 运行，一条无失步一条失步 | 无 |
| `HSH3Lanes.message_plus` | 投影上的 `TRDesync.D_message` 在任何 SD 2.1 运行上都给 `TRMade3.Desync_plus` | 无 |
| `HSH3Lanes.part_early_plus` | HS672 的提前声明见证在 SD 2.1 下也判失步 | 无 |
| `HSH3Lanes.blank_w` | 任何连接都有一条不登记任何来源的 SD 2.1 运行（经 `TRMade3.mrun_w`） | 无 |

<!-- entry theorems-lines 4418 -->
### `theories/HSH3Early.v`

`HSH3Early.decodes_dlv`、`HSH3Early.declare_short_desync`、`HSH3Early.part_early_put`、`HSH3Early.part_early_got`、`HSH3Early.part_early_message`、`HSH3Early.part_early_desync`、`HSH3Early.part_early_desync3`、`HSH3Early.part_early_full_frames`、`HSH3Early.part_early_not_core`、`HSH3Early.part_early_verdict`、`HSH3Early.cut_zero_no_span`、`HSH3Early.cut_no_stray_zero`、`HSH3Early.one_way_from_fit`。

<!-- entry theorems-lines 4406 -->
### `theories/HSH3Why.v`

`HSH3Why.answers_same_stream`、`HSH3Why.answers_request_first`、`HSH3Why.asked_by_needs_one_unit`、`HSH3Why.answers_from_any_request`、`HSH3Why.asked_by_without_done`、`HSH3Why.stray_from_any_unread`、`HSH3Why.fit_answers`、`HSH3Why.part_answers`、`HSH3Why.mix_answers_zero`、`HSH3Why.mix_answers_four`、`HSH3Why.cut_no_answer_zero`、`HSH3Why.cut_answers_four`。

<!-- entry theorems-lines 4394 -->
### `theories/HSH3Safe.v`

`HSH3Safe.sound3_from_fit`、`HSH3Safe.no_unsourced`、`HSH3Safe.verdict_from_domain`、`HSH3Safe.fit_verdict`、`HSH3Safe.part_verdict`、`HSH3Safe.mix_verdict`、`HSH3Safe.cut_verdict`、`HSH3Safe.par_split`、`HSH3Safe.part_early_run`、`HSH3Safe.part_early_not_prompted`、`HSH3Safe.part_early_not_done_then`。

<!-- entry theorems-lines 4382 -->
### `theories/HSH3Keep.v`

`HSH3Keep.pend_is_a_run`、`HSH3Keep.pend_before`、`HSH3Keep.pend_loses`、`HSH3Keep.old_reading_not_monotone`、`HSH3Keep.has_message_upto_is`、`HSH3Keep.life2_cases`、`HSH3Keep.life2_apart`、`HSH3Keep.upto_agrees`、`HSH3Keep.pend_keeps`、`HSH3Keep.pend_upto`、`HSH3Keep.upto_formed`、`HSH3Keep.formed_mono`、`HSH3Keep.pend2_is_a_run`、`HSH3Keep.pend2_breaks`、`HSH3Keep.pend2_formed`、`HSH3Keep.formed_without_current`、`HSH3Keep.upto_is_shape`、`HSH3Keep.accepted_is_more`、`HSH3Keep.pend3_is_a_run`、`HSH3Keep.pend3_upto`、`HSH3Keep.pend3_has_shape`、`HSH3Keep.pend3_malformed`、`HSH3Keep.fin_flag_event`、`HSH3Keep.read_complete_gives_ended`、`HSH3Keep.legality_gives_shape`、`HSH3Keep.shape_without_legality`。

<!-- entry theorems-lines 4370 -->
### `theories/HSH3Core.v`

`HSH3Core.said_says`、`HSH3Core.in_two`、`HSH3Core.one_way_in`、`HSH3Core.acts_run`、`HSH3Core.prompted_acts`、`HSH3Core.lift_xs`、`HSH3Core.lift_prompted`、`HSH3Core.lift_done_then`、`HSH3Core.lift_ends`、`HSH3Core.one_way_pair`、`HSH3Core.full_frames_of`、`HSH3Core.can_end_is_read_complete`、`HSH3Core.fit_is_a_connection`、`HSH3Core.fit_core_iff`、`HSH3Core.part_is_a_connection`、`HSH3Core.part_core_iff`、`HSH3Core.stage_b_no_end_notice`、`HSH3Core.stage_c_end_notice`、`HSH3Core.declare_needs_only_life`、`HSH3Core.early_done_run`、`HSH3Core.early_done_not_prompted`、`HSH3Core.stage_b_early_done`、`HSH3Core.cut_zero_early_done`、`HSH3Core.out_says_nonempty`、`HSH3Core.full_frames_from_fit`、`HSH3Core.domain_gives_full_frames`、`HSH3Core.mix_is_a_connection`、`HSH3Core.mix_core_iff`、`HSH3Core.cut_is_a_connection`、`HSH3Core.cut_core_iff`、`HSH3Core.cut_zero_no_declaration`。

<!-- entry theorems-lines 4358 -->
### `theories/HSH3Live.v`、`theories/HSH3Part.v`

`HSH3Live.read_complete_is`、`HSH3Live.fin_not_read`、`HSH3Live.has_message_is`、`HSH3Live.ended_breaks_old`、`HSH3Live.ended_has_message`、`HSH3Live.life_cases`、`HSH3Live.life_apart`、`HSH3Live.life_none_iff`、`HSH3Live.pending_erases`、`HSH3Live.later_pending_erases`、`HSH3Live.upto_is_reads_as`、`HSH3Live.dlv_mono`、`HSH3Live.read_upto_grows`、`HSH3Live.instance_never_erased`；`HSH3Part.par_is_a_run`、`HSH3Part.par_stage_a`、`HSH3Part.par_stage_b`、`HSH3Part.par_stage_c`、`HSH3Part.par_old_whole_at_b`、`HSH3Part.par_b_and_c_differ`、`HSH3Part.cut_life_none`、`HSH3Part.par_final`、`HSH3Part.par_client_conforms`、`HSH3Part.par_server_conforms`、`HSH3Part.par_is_a_pair`、`HSH3Part.par_upto_stages`。

<!-- entry theorems-lines 4346 -->
### `theories/HSH3Read.v`、`theories/HSH3Hold.v`

`HSH3Read.dlv_of_sound`、`HSH3Read.read_evs_sound`、`HSH3Read.reads_as_sound`、`HSH3Read.reader_part_not_whole`、`HSH3Read.reader_none_not_part`、`HSH3Read.reader_none_not_whole`、`HSH3Read.fit_reader_streams`、`HSH3Read.fit_reader_whole`、`HSH3Read.fit_delivery_after_data`、`HSH3Read.mix_reader_streams`、`HSH3Read.cut_reader_zero_none`、`HSH3Read.cut_reader_four`、`HSH3Read.split_cases`、`HSH3Read.split_unique`、`HSH3Read.one_instance_unique`；`HSH3Hold.ended_quiet`、`HSH3Hold.ended_pieces`、`HSH3Hold.content_to_ended`、`HSH3Hold.await_ended`、`HSH3Hold.read_heads_ge`、`HSH3Hold.head_positions_rise`、`HSH3Hold.read_evs_heads`、`HSH3Hold.read_heads_are_heads`、`HSH3Hold.fit_reader_message`、`HSH3Hold.cut_zero_writer_whole_reader_none`。

<!-- entry theorems-lines 4334 -->
### `theories/HSH3Msg.v`

`heads_app`、`datas_app`、`ended_stays`、`content_pieces`、`await_content`、`one_instance_per_direction`、`fit_instances`、`mix_instances`、`mix_instances_are_the_writers`、`cut_zero_no_instance`、`reader_instances`。

<!-- entry theorems-lines 4322 -->
### `theories/HSH3Blk.v`

`wait_iff`、`step_allowance`、`step_table`、`in_bound`、`blocked_within_budget`、`table_steady`、`table_needs_instruction`、`delivery_needs_table`、`queued_waits`、`xstep_stop`、`xstop_mono`、`cut_no_read_ever`、`fit_blocked_state`、`fit_unblocked_state`、`mix_blocked_state`、`cut_blocked_state`、`cut_abandon_clears`、`mix_three_orders`。

<!-- entry theorems-lines 4310 -->
### `theories/HSH3Fin.v`

`fin_upto4`、`fin_zero_ends`、`fin_order`、`fin_records`、`a4_layout`、`a4_valid`、`fin_events`、`fin_exchange_zero`、`fin_exchange_four`、`fin_four_complete_early`、`mix_completes_in_reverse`。

<!-- entry theorems-lines 4298 -->
### `theories/HSH3Cut.v`

`check_cons`、`check_app`、`final_from_check`、`cut_is_a_run`、`cut_writes_client`、`cut_reads_server`、`cut_writes_server`、`cut_reads_client`、`cut_ids`、`cut_final`、`cut_one_control_client`、`cut_one_control_server`、`cut_says_both_client`、`cut_says_both_server`、`cut_takes_both_client`、`cut_takes_both_server`、`cut_early_writes_server`、`cut_early_writes_client`、`cut_early_server`、`cut_early_client`、`cut_client_conforms`、`cut_server_conforms`、`cut_is_a_pair`、`cut_no_instruction_read`、`cut_waiting_when_abandoned`、`cut_at`、`cut_abandon_at`、`cut_after_abandon`、`cut_zero_never_delivered`、`cut_cancel_sent`、`cut_stops_stream0`、`cut_no_more_reads`、`cut_stream4_whole`、`cut_zero_unanswered`。

<!-- entry theorems-lines 4286 -->
### `theories/HSH3Src.v`

`queued_frame`、`delivered_frame`、`heard_is_said`、`delivery_source`、`fit_request_source`、`mix_second_source`。

<!-- entry theorems-lines 4274 -->
### `theories/HSH3Mix.v`

`second_request_decodes`、`second_response_decodes`、`mix_is_a_run`、`mix_writes_client`、`mix_reads_server`、`mix_writes_server`、`mix_reads_client`、`mix_ids`、`mix_no_abandon`、`mix_final`、`mix_one_control_client`、`mix_one_control_server`、`mix_says_both_client`、`mix_says_both_server`、`mix_takes_both_client`、`mix_takes_both_server`、`mix_early_writes_server`、`mix_early_writes_client`、`mix_early_server`、`mix_early_client`、`mix_client_conforms`、`mix_server_conforms`、`mix_is_a_pair`、`mix_upto4_prefix`、`mix_blocked_vs_static`、`mix_requests_differ`、`mix_responses_differ`、`mix_delivery_order`、`mix_answers_in_reverse`、`mix_blocked_does_not_block`、`mix_consistent`、`mix_second_request_origin`、`mix_first_request_origin`。

<!-- entry theorems-lines 4262 -->
### `theories/HSH3Byte.v`

`octets_nil`、`octets_cons`、`octets_firstn_mono`、`slice_middle`、`octets_snoc_one`、`octets_mid`、`firstn_at`、`octets_split`、`nth_slice`、`slice_prefix`、`place_bytes`、`place_bytes_state`、`heard_read_in`、`heard_say_in`、`heard_dec_in`、`heard_nonempty`、`span_nonempty`、`spans_disjoint`、`places_apart`、`place_once`、`fit_client_spans`、`fit_server_span`、`fit_request_bytes`、`fit_response_bytes`、`fit_places_apart`。

<!-- entry theorems-lines 4250 -->
### `theories/HSH3Once.v`

`parse_stream`、`split_snoc`、`take_src_split`、`take_subset`、`nodup_snoc`、`nodup_map_filter`、`heard_len_mono`、`heard_quiet`、`heard_read_at`、`bound_step`、`below_step`、`fresh_step`、`src_inv`、`delivered_once`、`queue_below_next`、`begun_above_queue`、`deliver_dequeues`、`delivered_not_requeued`、`gone_step`、`stays_gone`、`abandoned_not_delivered`、`fit_delivered_once`。

<!-- entry theorems-lines 4238 -->
### `theories/HSH3Fit.v`

`fit_is_a_run`、`request_block_decodes`、`response_block_decodes`、`fit_writes_client`、`fit_reads_server`、`fit_writes_server`、`fit_reads_client`、`in_range_small`、`fit_ids`、`fit_no_abandon`、`fit_final`、`fit_one_control_client`、`fit_one_control_server`、`fit_settings_sent`、`fit_settings_applied`、`fit_announces_client`、`fit_announces_server`、`fit_adopts_client`、`fit_adopts_server`、`fit_says_both_client`、`fit_says_both_server`、`fit_takes_both_client`、`fit_takes_both_server`、`fit_early_writes_server`、`fit_early_writes_client`、`fit_early_server`、`fit_early_client`、`fit_client_conforms`、`fit_server_conforms`、`fit_pair_run`、`fit_consistent_both`、`fit_window`、`fit_origin_server`、`fit_origin_client`、`fit_is_a_pair`、`fit_consistent`、`fit_request_origin`、`fit_response_origin`、`fit_units`、`fit_records`、`fit_both_ended`、`fit_request_events`、`fit_response_events`、`fit_exchange`、`fit_blocks_then_delivers`、`fit_acknowledges`、`fit_compliant_exchange`。

<!-- entry theorems-lines 4226 -->
### `theories/HSH3Same.v`

`both_is_a_run`、`units_prefix`、`fields_as_declared`、`said_at`、`delivered_frame_was_said`、`delivered_frame_in_record`、`delivery_unique`、`both_directions`、`ex_ids`、`ex_is_both`、`ex_fields_agree`。

<!-- entry theorems-lines 4214 -->
### `theories/HSBlind.v`

`xrun_jrun`、`head_known_framings`、`head_known_ends`、`body_agrees_ends`、`head_known_core`、`blind_without_head_known`、`blind_at_hs291`、`blind_fails_hs291`、`hs291_conditions`、`hs291_from_blind`、`four_facts_not_enough`、`core_not_from_four`、`head_known_is_enough`、`short_head_known`、`short_ends`。

<!-- entry theorems-lines 4202 -->
### `theories/HSH3Two.v`

`q2_valid`、`exch2`、`two_is_a_run`、`two_units`、`blocks_parse`、`no_blocking_and_no_acknowledgement`、`requests_differ`、`responses_differ`、`request_fields_differ`、`answered_in_reverse`、`read_per_stream`、`two_request_events`、`two_response_events`、`two_exchanges`、`two_requests_reverse_order`。

<!-- entry theorems-lines 4190 -->
### `theories/HSH3One.v`

`one_is_a_run`、`one_units`、`request_from_the_clients_record`、`response_from_the_servers_record`、`nothing_left_unread`、`one_request_events`、`one_response_events`、`one_exchange`、`blocks_do_not_parse`、`no_acknowledgement_owed`、`one_both_ended`、`one_exchange_on_the_records`、`one_request_carried_whole`。

<!-- entry theorems-lines 4178 -->
### `theories/HSH3Inst.v`

`frames_carried`、`dir_named_by_stream`、`request_and_response_differ`、`exchange_on_one_stream`、`exchange_is_on_a_request_stream`、`closed_after_fin`、`closed_after_reset`、`frames_closed_after_fin`、`frames_closed_after_reset`、`bare_is_a_run`、`bare_has_no_instance`。

<!-- entry theorems-lines 4166 -->
### `theories/HSH3Dom.v`

`ident_self`、`ident_forced`、`index_forced`、`request_client_bidi`、`request_numbered`、`request_index_inj`、`number_is_request`、`request_not_uni`、`uni_direction`、`stream_kinds`、`read_is_prefix`、`request_directions`、`units_carried`、`both_are_runs`、`reading_not_carried`、`writer_and_reader_differ`、`right_is_read`、`wrong_not_read`。

<!-- entry theorems-lines 4154 -->
### `theories/HSH2Face.v`

`h2_protocol_facts`、`h2_observation_facts`。

<!-- entry theorems-lines 4142 -->
### `theories/HSH2Cut.v`

`one_final_part`、`at_most_one_final`、`said_items`、`nothing_after_whole`、`nothing_follows_an_end`、`ends_split`、`said_units_more`、`subs_front_run`、`cut_on_a_run`。

### `theories/HSH2Layer.v`

`pairs_of`、`in_combine_map`、`hears_event`、`kept_when_none`、`read_pairs`、`no_silent_drop`、`layers_and_their_gaps`、`gives_up_drop_forces_reset`、`lost_has_unread`、`gaps_are_different`。

<!-- entry theorems-lines 4130 -->
### `theories/HSH2Core.v`

`sub_next`、`sub_phase_at`、`sub_phase`、`sub_phase_app`、`sub_phase_tale`、`step_open`、`step_close`、`ready_msg`、`ready_open`、`closed_b`、`subs_of`、`said_subs`、`subs_nil`、`subs_cons`、`subs_to`、`ends_cons`、`subs_front`、`living_parts`、`other_stream`、`said_living`、`phase_ends`、`subs_shape`、`no_tunnel`、`final_before_end_subs`、`reset_after_done_allowed`、`early_is_a_run`、`nothing_after_final`、`nothing_after_final_here`、`early_final_then_reset`。

<!-- entry theorems-lines 4118 -->
### `theories/HSH2Bound.v`

`ProxyRun`、`story_runs`、`origin_not_from_conns`、`origin_hidden_from_a_served_client`、`chrono_no_reset`、`gives_up_states`、`gives_up_obs_differ`、`gives_up_open`、`no_reset_same_obs`、`sent_rst`、`heard_rst`、`reset_is_client_sent`、`sent_vs_heard`、`gives_up_not_faithful`。

<!-- entry theorems-lines 4106 -->
### `theories/HSH2Line.v`

`obs_from_events`、`verdict_from_events`、`what_the_protocol_gives`、`frames_do_not_fix_origin`。

<!-- entry theorems-lines 4094 -->
### `theories/HSH2Cond.v`

`Faithful`、`map_in`、`srv_is_ideal`、`obs_is_ideal`、`attribution_forced`、`aid_keeps`、`faithful_counts`、`one_faithful`、`two_faithful`、`two_forced`。

<!-- entry theorems-lines 4082 -->
### `theories/HSH2Stop.v`

`heard_units`、`kept_heard`、`heard_said`、`residue_cases`、`obs_all`、`obs_wire`、`half_all`、`wire_sreq`、`wire_srsp`、`wire_e1`、`wire_e2`、`reset_said`、`drain_said`、`gives_up_residue`、`drop_needs_reset`、`rst_said`、`dropped_was_reset`、`abort_is_recorded`。

<!-- entry theorems-lines 4070 -->
### `theories/HSH2Both.v`

`events_app`、`both_front`、`half_app`、`obs_from_app`、`says_app`、`hears_app`、`half_local_from`、`half_remote_from`、`combine_filter`、`chrono_sreq`、`chrono_srsp`、`e1_general`、`e2_general`、`e1_read_all`、`e2_read_all`、`normal_front`、`one_e1_general`、`two_e1_general`、`two_e2_general`。

<!-- entry theorems-lines 4058 -->
### `theories/HSH2Src.v`

`resp_origin`、`req_origin`、`lost_undelivered`、`one_after`、`early_no_request`、`early_not_after`、`early_answered_without_after`、`again_goes`、`interim_not_fin`、`parts_head`、`inst_kind`、`final_before_end`、`again_answers`、`again_no_exchange`、`exchange_answers`、`aid_reads_the_record`、`aid_not_free`、`aid_unique`、`aid_keeps_keys`。

<!-- entry theorems-lines 4046 -->
### `theories/HSH2Weave.v`

`weave_stream`、`weave_events`、`woven_goes`、`woven_exchange`、`woven_asks`、`alone_goes`、`woven_alone`、`shared_state_matters`。

<!-- entry theorems-lines 4034 -->
### `theories/HSH2Proj.v`

`open1_any`、`open3_any`、`head_any`、`one_audit`、`one_reads`、`one_writes`、`one_record`、`one_life`、`one_x1safe`、`one_safehf`、`two_reads_writes`、`two_safehf`、`one_chrono`、`two_chrono_order`、`two_audit`、`two_chrono_reads_writes`、`two_safehf_chrono`、`two_same_streams`、`flat_map_in`、`h2obs_same`、`one_covered`、`two_covered`、`covers_not_circular`。

<!-- entry theorems-lines 4022 -->
### `theories/HSH2Two.v`

`two_goes`、`two_exchange`、`two_asks`、`two_small`、`two_normal`。

<!-- entry theorems-lines 4010 -->
### `theories/HSH2One.v`

`one_goes`、`one_exchange`、`one_asks`、`smallb_sized`、`one_small`、`one_normal`。

<!-- entry theorems-lines 3998 -->
### `theories/HSH2Pair.v`

`inst_unique`、`inst_pair_unique`、`wire_req_inst`、`wire_rsp_inst`、`wire_exchange`、`h2_exchange`。

<!-- entry theorems-lines 3986 -->
### `theories/HSH2Origin.v`

`h2_stream_origin`、`h2_stream_front`。

<!-- entry theorems-lines 3974 -->
### `theories/HSXConv.v`

`filed_strun`、`filed_of_order`、`got_keys_filed`、`recs_indexed_filed`、`said_index`、`said_group`、`fs_sim_not_fkeep_list`、`fsim_values`、`fs_sim_elems`、`filed_at_last`、`normal_match`、`first_filed`、`first_normal`、`fs_sim_norm`、`fsame_same`、`fs_sim_fsame_norm`、`rsp_sim_fsame`。

<!-- entry theorems-lines 3962 -->
### `theories/HSXIdx.v`

`jstep_got`、`jlab_rec`、`recs_keys`、`nth_error_seq_start`、`got_keys_seq`、`recs_indexed`、`match_bytes`、`first_match`、`mix_match`、`recs_full`、`fs_sim_not_fsame`。

<!-- entry theorems-lines 3950 -->
### `theories/HSXSem.v`

`sim_body`、`sim_trailers`、`step_group_first`、`step_body_pinned`、`group_front`、`run_step_pinned`、`begins_le`、`delivered_front`、`delivered_step_pinned`。

<!-- entry theorems-lines 3938 -->
### `theories/HSXPin.v`

`gtexts_texts`、`gtexts_pin`、`firstn_snoc_nth`、`run_gspans`、`nth_error_det`、`spans_from_len`、`spans_from_slen`、`recs_match`、`forall2_nth`、`sentas_body_full`、`exchange_fields`、`two_match`。

<!-- entry theorems-lines 3926 -->
### `theories/HSXJoin.v`

`schain_sum`、`stiles_first`、`stiles_cons`、`stiles_fin`、`recs_schain`、`recs_sfin`、`recs_slen`、`recs_stiles`、`spans_from_stiles`、`tilings_agree`、`forall_from_nth`、`nth_error_lt`、`nth_firstn_some`、`replies_len`、`replied_nonempty`、`replies_texts`、`srv_texts_tile`、`settled_of_done`、`settled_attrib`、`first_settled`、`two_settled`。

<!-- entry theorems-lines 3914 -->
### `theories/HSXTile.v`

`rend_snoc`、`chain_snoc`、`chain_sum`、`tiles_first`、`tiles_cons`、`tiles_consec`、`jlab_none_eq`、`recs_chain`、`recs_tiles`、`first_tiles`、`two_tiles`、`two_reads_consecutive`。

### `theories/HSXMixed.v`

`nf_octets`、`mix_run`、`mix_out`、`mix_said`、`mix_cmeth`、`mix_lengths`、`mix_dirq_same`、`mix_dirr_same`、`mix_hq_bw`、`mix_hr_bw`、`mix_tabs`、`mix_keys`、`mix_keys_r`、`mix_dirq_normal`、`mix_dirr_normal`、`mix_xf_wf`、`mix_xf_normal`、`mix_xf_safe`、`mix_xf_not_viol`、`mix_rows`、`mix_jrun`、`mix_srv_reads`、`mix_buffers`、`mix_tiles`。

<!-- entry theorems-lines 3902 -->
### `theories/HSXPipe.v`

`two_run`、`two_out`、`two_said`、`two_cmeth`、`two_dirq_same`、`two_dirr_same`、`two_hq_bw`、`two_hr_bw`、`two_tabs`、`two_keys`、`two_keys_r`、`two_dirq_normal`、`two_dirr_normal`、`two_sp_q`、`two_sp_qr`、`two_sp_r`、`two_sp_rr`、`two_xf_wf`、`two_xf_normal`、`two_xf_safe`、`two_xf_not_viol`、`two_xf_not_gap`、`two_jrun`、`two_srv_reads`、`two_read_spans`、`two_buffers`。

<!-- entry theorems-lines 3890 -->
### `theories/HSXFirst.v`

`first_run`、`first_out`、`first_said`、`first_cmeth`、`first_dirq_same`、`first_dirr_same`、`first_hq_bw`、`first_hr_bw`、`first_tabs`、`first_keys`、`first_keys_r`、`first_dirq_normal`、`first_dirr_normal`、`first_xf_wf`、`first_xf_normal`、`first_xf_safe`、`first_xf_not_viol`、`first_xf_not_gap`。

<!-- entry theorems-lines 3878 -->
### `theories/HSXBegun.v`

`answers_nil`、`u408`、`begun_run`、`begun_refusals`、`begun_status`、`begun_dom`、`not_genafter`、`dom_run_not_genafter`。
<!-- entry theorems-lines 3877 -->
### `theories/HSXNormal.v`

`src_of_nodup`、`normal_dir_rows`、`normal_dir_writes`、`normal_dir_noconflict`、`normal_dir_no_boundary`、`normal_dir_no_overlap`、`normal_dir_taken`、`normal_dir_take_of`、`normal_dir_keys`、`normal_dir_sourced`、`normal_dir_traced`、`normal_dir_full`、`all_ended_closed`、`all_ended_no_endconflict`、`normal_no_conflict`、`normal_complete`、`normal_safe`、`normal_not_viol`、`normal_not_gap`、`one_dirq_normal`、`one_dirr_normal`、`one_obs_wf`、`one_obs_keys`、`one_obs_normal`、`one_obs_safe`。

<!-- entry theorems-lines 3876 -->
### `theories/HSXLife.v`

`part_q_not_complete`、`part_r_not_complete`、`part_q_gap`、`part_r_gap`、`unread_q_not_complete`、`unread_r_not_complete`、`going_not_complete`、`switch_no_bnd`、`switch_not_full`、`switch_take_not_complete`、`switch_101_no_bnd`、`cl_takes_meth_cons`、`head_meth_cons`。

<!-- entry theorems-lines 3875 -->
### `theories/HSXHead.v`

`head_run`、`head_cl_bnd`、`head_srv_bnd`、`head_sent`、`head_hq_bw`、`head_hq_br`、`head_br`、`head_bw`、`head_cmeth`、`head_states`、`head_xf_wf`、`head_agree_but_bnd`、`head_not_hok`、`tail_of_two`、`head_no_res408`、`head_misattr`、`head_conflict`、`head_viol`、`head_not_safe`。

<!-- entry theorems-lines 3874 -->
### `theories/HSXViews.v`

`hr_not_full`、`hr_unknown`、`v1_views_not_safe`、`rsp_hv_known_full`、`rsp_hv_conn_full`、`rsp_hv_known_meth`、`rsp_hv_known_final`、`rsp_hv_conn_final`、`rsp_hv_known_ok`、`rsp_hv_conn_known_ok`、`cl_takes_as_takes_of`、`srv_writes_as_writes_of`、`takes_of_shape`、`writes_of_shape`、`xobs_wf_crit`、`qrows_spans`、`after_sent`、`after_sread`、`after_xf_wf`、`after_x1_wf`、`after_x1_not_safe`、`after_xf_br`、`after_xf_bw`、`after_cmeth`、`after_xf_res408`、`after_xf_misattr`、`bnd_srv`、`hq_full`、`after_xf_hq_bw`、`after_xf_hq_br`、`after_xf_states`、`strip_after_rsp`、`strip_after_rsp_w`、`after_xf_rqs_r`、`after_xf_rqs_w`、`lookup_all_ended`、`strip_after_br`、`after_xf_noconflict`、`after_xf_consistent`、`after_xf_rsp_r`、`after_xf_rsp_w`、`after_xf_rqs`、`after_xf_rsp`、`after_xf_keys`、`after_xf_complete`、`after_xf_safe`、`after_xf_not_viol`、`after_xf_not_gap`。

<!-- entry theorems-lines 3873 -->
### `theories/HSXObs.v`

`x1_verdicts`、`x1_safe_parts`、`x1_gap_parts`、`x1_partial_not_safe`、`qrows_length`、`qrows_nth`、`qrows_in`、`qrows_keys`、`qrows_keyed`、`states_keys`、`states_nodup`、`grouped_in`、`srv_read_rows_length`、`srv_reads_of_run`、`in_combine_seq`、`in_indexed`、`src_of_in`、`src_of_none`、`src_of_written`、`map_fst_combine_seq`、`map_snd_combine_seq`、`indexed_fst`、`indexed_snd`、`somes_map_some`、`nodup_pair0`、`wk_xdir`、`wi_xdir`、`rp_xdir`、`rk_xdir`、`keys_of_map`、`xwkeys_of`、`xrkeys_of`、`hobs_of_hq`、`hobs_of_hr`、`hobs_of_keys`、`hobs_of_wf`、`cl_writes_faithful`、`nth_error_pair`、`cl_takes_faithful`、`srv_writes_faithful`、`srv_writes_conn_key`、`srv_view_meth`。

<!-- entry theorems-lines 3872 -->
### `theories/HSConverge.v`

`said_close_last`、`said_close_last_run`、`tail_shape_from_close`、`converge_witness`、`after_tail_shape`、`no101_earlier`、`no101_of_close`、`dom_range_noviol_closed`、`after_noviol_closed`、`strun_ext`、`dom_range_noviol_step`、`after_ext`、`after_noviol_step`（另有两状态之间的运行关系 `HSConverge.STExt`）。

<!-- entry theorems-lines 3871 -->
### `theories/HSNoViol.v`

`finalok_pre_run`、`finalok_pre_range`、`dom_range_noviol`、`after_path_nil`、`after_dom_range_nil`、`after_vgroups`、`after_corr`、`after_no101`、`after_dom_range_noviol`、`after_finalok_pre`、`after_noviol`。

<!-- entry theorems-lines 3870 -->
### `theories/HSSides.v`

`dom_range_no_safe_faithful`、`layout_split`、`layout_server`、`server_layout_sound`、`table_span_status`、`server_span_status`、`server_statok`、`server_funr`、`after_server_layout`、`low42_server_layout`、`after_statok_server`、`low42_statok_server`、`server_layout_q`、`server_q_sound`、`server_q_statok`、`seam_tables`、`recs_grow_at`、`idled_no_inst`、`after_seam_sides`、`after_client_seen`、`low42_client_seen`、`after_sources`、`low42_sources`。

<!-- entry theorems-lines 3869 -->
### `theories/HSPre.v`

`closed_not_reads`、`told_not_reads`、`r408_says_close`、`after_not_reads`、`low_not_reads`、`l_after_pre`、`after_pre_run`、`ak7_reads`、`ak7_owner`、`as7_done`、`pre_ic`、`after_framings`、`after_gtab`、`ic_ev_snoc_rec`、`recs_keep_below`、`after_keeps_below`、`resolves_of_table`、`resolves_pre_run`、`after_got1`、`after_resolves_run`、`final_close_not_reads`、`after_cond_run`。

<!-- entry theorems-lines 3868 -->
### `theories/HSCond.v`

`layout_funr`、`dom_range_tail_iff`、`answers_for_nil`、`ok3_framings`、`layout_tail_iff`、`after_cond`。

<!-- entry theorems-lines 3867 -->
### `theories/HSSeam.v`

`LPre`、`lpre_refl`、`lpre_snoc`、`lpre_len`、`lpre_trans`、`lpre_step`、`run_split_before_idle_pre`、`run_split_last_record_pre`、`split_both_pre`、`recs_at_snoc_same`、`inst_at_same_lt`、`inst_at_at_i`、`inst_at_seam`、`spans_from_start`、`spans_from_start_inj`、`nth_error_combine_rev`、`layout_span_status`、`layout_statok`、`after_statok_layout`、`low42_statok`。

<!-- entry theorems-lines 3866 -->
### `theories/HSLayout.v`

`seg`、`skipn_prefix`、`firstn_prefix`、`seg_mid`、`spans_from`、`spans_of`、`table_of`、`nth_error_combine`、`forall2_nth`、`nth_error_map_some`、`spans_from_nth`、`concat_split`、`spans_cover`、`LayoutOk`、`layout_sound`、`r408_octets`、`after_layout`、`low_layout`、`low42_layout`、`after_ig_layout`、`low_ig_layout`、`safe_witness_layout`、`viol_witness_layout`。

<!-- entry theorems-lines 3865 -->
### `theories/HSRegress.v`

`range_said_two`、`range_said_one`、`after_dom_range`、`dom_range_safe`、`opts_dom_range`、`dom_range_safe_no`、`dom_range_no_safe_universal`、`low42_not_range`、`dom_range_proper`。

<!-- entry theorems-lines 3864 -->
### `theories/HSLow.v`

`low_path_m`、`low_path`、`low_dom_both_m`、`low_dom_both`、`low_run_m`、`low_run`、`low_dom_run`、`low_obswf`、`low_resolves`、`low_wf`、`low_viol`、`low_ig_tags`、`low_responses_from_sides`、`low_views_from_sides`、`low_methods_from_client`、`low_ic`、`low42_dom_both`、`low42_dom_run`、`dom_both_viol`。

<!-- entry theorems-lines 3863 -->
### `theories/HSOnce.v`

`jrun_srun`、`noidled_before_idle`、`idle_prefix_invs_auto`、`idle_prefix_recs_auto`、`idle_prefix_invs_norefusal`、`idle_prefix_recs_norefusal`。

<!-- entry theorems-lines 3862 -->
### `theories/HSFinal.v`

`no101_group`、`finalok_of_run_lt`、`dom_both_no_range`、`DomRange`、`dom_range_both`、`dom_range_status`、`finalok_of_run_range`。

<!-- entry theorems-lines 3861 -->
### `theories/HSStatus.v`

`any_status`、`below`、`above`。

<!-- entry theorems-lines 3860 -->
### `theories/HSRange.v`

`wrote_keep_no101`、`no101_before`、`says101`、`Over`、`client_101_last`、`session_range`、`final_from_range`。

<!-- entry theorems-lines 3859 -->
### `theories/HSPair.v`

`split_both`、`split_both_order`、`split_both_invs`、`recs_at_snoc_other`、`inst_at_same`、`inst_at_same_below`。

<!-- entry theorems-lines 3858 -->
### `theories/HSPath.v`

`recs_p_src`、`framings_src`、`Brief`、`noidled_jstep`、`brief_jstep`、`brief_src`、`recs_p_framings`、`recs_p_brief`、`idle_prefix_recs`。

<!-- entry theorems-lines 3857 -->
### `theories/HSBrief.v`

`plainly_jstep`、`plainly_run`、`run_split_before_idle`、`idle_prefix_minv`、`idle_prefix_gotinv`、`plainly_no_refusal`、`after_prefix_gotinv`、`gotinv_recorded`、`idle_prefix_records`、`noidled_back`、`brief_xinv`、`idle_prefix_invs`、`Attrib`、`framings_attrib`、`brief_attrib`、`dom_both_tail_noviol`。

<!-- entry theorems-lines 3856 -->
### `theories/HSSplit.v`

`ic_ev_snoc`、`run_split_last_record`、`run_split_pair`、`seq_app_left`、`hcci_iw_app`、`strip_hcci`。

<!-- entry theorems-lines 3855 -->
### `theories/HSNeeded.v`

`lrespi_fails_q`、`inst_at_above`、`tail_breaks_plain`、`tail_breaks_plainx`、`cons_needs_resolves`、`tail_viol_without_resolves`、`low_status_tail_viol`。

<!-- entry theorems-lines 3854 -->
### `theories/HSResolve.v`

`recs_at_snoc`、`inst_at_none`、`prefix_tables`、`prefix_nonempty`、`resolves_of_run`、`idled_is_408`、`statok_from_server`、`lastr_nth`、`last_record_final`、`final_status`、`finalok_of_run`、`final_status_needs_range`、`dom_both_framings_no`。

<!-- entry theorems-lines 3853 -->
### `theories/HSDomRun.v`

`refusal_took`、`refusal_idled`、`ss_after`、`after_path`、`after_exec_rfc`、`after_dom_both`、`ss_idle`、`idle_path`、`idle_exec_rfc`、`idle_dom_both`、`tag_at`、`tags_srv`、`tags_srv_tagok`、`after_ig_tags`、`after_ig_tagok`、`idle_ig_tags`、`idle_ig_tagok`、`after_responses_from_sides`、`after_views_from_sides`、`after_methods_from_client`、`after_statok`、`after_finalok`、`after_agree`、`dom_both_after`、`dom_both_idle`。

<!-- entry theorems-lines 3852 -->
### `theories/HSPrefix.v`

`OneTail`、`hcci_snoc_none`、`resolves_unique`、`tail_prefix_match`、`tail_resolved_empty`、`tail_wf`、`tail_complete`、`tail_cons`、`tail_safe`、`tail_safe_known`、`tail_noviol`、`idle_tail_iff`、`after_tail_iff`。

<!-- entry theorems-lines 3851 -->
### `theories/HSAfter.v`

`l_after`、`oafter`、`after_run`、`after_iw`、`after_ir`、`after_ic`、`seq_two`、`after_obswf`、`after_resolves`、`after_strip`、`after_hccixr`、`after_wf`、`after_complete`、`after_cons`、`after_safe`、`after_hcc1_safe`、`after_exec_base`。

<!-- entry theorems-lines 3850 -->
### `theories/HSBoth.v`

`ProjObs`、`DomBoth`、`dom_should_not_framings`、`dom_keep_not_framings`、`dom_should_framings_no`、`dom_keep_framings_no`、`hcci_transfer`、`normal_proj_hcci`、`normal_proj_noviol`、`normal_proj_viol_views`、`dom_both_rfc`、`dom_should_both`、`dom_both_nonvacuous`、`dom_both_safe_no`、`dom_both_no_safe_universal`、`cross_not_both`。

<!-- entry theorems-lines 3849 -->
### `theories/HSShould.v`

`dom_keep_jrunk`、`dom_keep_rv`、`dom_should_rv`、`cross_not_keeps`、`dom_should_noviol_normal`、`dom_should_attributes`。

<!-- entry theorems-lines 3848 -->
### `theories/HSLayers.v`

`cross_path`、`cross_policy`、`cross_rfc`、`cross_drifts`、`exec_rfc_noviol_no`、`opts_path`、`opts_keep`、`opts_should`、`dom_should_safe_no`、`policy_safe_no`。

<!-- entry theorems-lines 3847 -->
### `theories/HSEvent.v`

`jt_more`、`attrib_v_recs`、`attrib_r_recs`、`opts_strun`、`opts_ic_ev`、`opts_cpos`、`opts_gap_ev`、`cross_trace`、`cross_ic_ev`、`cross_cpos`、`cross_recs_lax`、`cross_not_r_ev`、`cross_inst_v_ev`、`cross_end_from_read`、`cross_ig_from_spans`、`cross_viol_ev`、`exec_base_noviol_no_ev`、`cross_viol_gen`、`cross_viol_faithful`、`idle_strun`、`idle_safe_ev`。

<!-- entry theorems-lines 3846 -->
### `theories/HSDomains.v`

`layers_order`、`should_in_policy`、`opts_rfc`、`opts_base`、`cross_base`、`cross_not_should`、`opts_gap_at`、`exec_base_safe_no`、`exec_rfc_safe_no`、`exec_base_noviol_no`、`exec_base_no_safe_universal`、`oq_target_unsupported`、`oq_not_noauth`、`gq_target_ident`。

<!-- entry theorems-lines 3845 -->
### `theories/HSGap.v`

`oq_octets`、`oq_target_undet`、`oq_bnd`、`opts_idle_run`、`opts_gap_run`、`opts_gap_not_safe`。

<!-- entry theorems-lines 3844 -->
### `theories/HSCover.v`

`all_took_not_idled`、`all_took_not_refused`、`all_took_ir`、`all_took_ir_covers`、`all_took_ir_len`、`tagged_tag`、`ig_of_tag_range`、`gs_tag_ok`、`covered_no_open`、`covered_iw_in_out`、`covered_projection`。

### `theories/HSFull.v`

`sim_bodies`、`full_read_from_sim`、`sim_counts`、`full_read_counts`、`sentas_not_bodies`。

<!-- entry theorems-lines 3843 -->
### `theories/HSEnd.v`

`said_endwf_shape`、`open_said_false`、`reading_got_false`、`rclose_same`、`rclose_diff`、`normal_end_agree`、`one_end_agree`、`two_end_agree`、`idle_end_agree`、`cross_end_differ`、`cross_rclose_viol`。

<!-- entry theorems-lines 3842 -->
### `theories/HSQstart.v`

`head_start_one`、`head_start_sl`、`head_start_more`、`req_head_start`、`sent_start_exists`、`sent_start_det`、`took_start_exists`、`took_start_det`、`start_agree`、`gu_head_start`、`one_sent_start`、`pq_octets`、`pq_head_start`、`pq_start_interior`、`start_views`。

<!-- entry theorems-lines 3841 -->
### `theories/HSSafe6.v`

`rv_conn_lfull`、`seq_nil`、`seq_one`、`oidle_xobswf`、`oidle_resolves`、`oidle_strip`、`oidle_hccixr`、`idle_wf_views`、`idle_complete_views`、`idle_cons_views`、`idle_safe_views`、`r408_bnd`、`t408_pos`、`idle_hcc1_safe`、`ocross_not_hccixr`、`cross_viol`、`head408_pos`、`smug_t_pos`、`hs274_hcc1_viol`、`not_views_undet`、`undet_not_complete`、`undet_not_safe`、`idle_gap_views`、`undet_not_safe_run`。

<!-- entry theorems-lines 3840 -->
### `theories/HSSafe5.v`

`map_snd_withspans`、`gq_qn`、`gq_target`、`ok3_bnd`、`one_normal`、`one_safe_v1`、`two_normal`、`two_safe_v1`。

<!-- entry theorems-lines 3839 -->
### `theories/HSSafe4.v`

`conn_projection_gs`、`in_inst_at`、`in_recs_at`、`recs_at_in`、`forall2_map_same`、`f2_both`、`f2_rv`、`run_hcc1_safe`、`run_normal_safe`。

<!-- entry theorems-lines 3838 -->
### `theories/HSSafe1.v`、`theories/HSSafe2.v` 与 `theories/HSSafe3.v`

`last_resp_lastsp`、`safe_from_tables`；`nth_error_seq`、`nth_error_map_seq`、`map_seq_map`、`length_map_seq`、`in_map_seq`、`map_fst_tagged'`、`map_fst_ig_of`；`group_data`。

<!-- entry theorems-lines 3837 -->
### `theories/HSAsm.v`

`seq_nodup`、`tag_unique`、`nth_error_repeat_some`、`one_group_spans`、`one_group_in`、`gtable_spans`、`gtable_in`、`gtable_fun`、`gtable_within`、`gtable_onto`、`gtable_meth`、`gtable_full`、`f2_at`、`vtab_ext`、`one_group_ext`、`gtable_ext`、`gtable_agree`、`lastsp_app`、`lastsp_in`、`nodup_app_disjoint`、`one_group_nonempty`、`gtable_nonempty`、`gtable_close`。

<!-- entry theorems-lines 3836 -->
### `theories/HSRok.v` 与 `theories/HSVtab.v`

`sentas_kind`、`sentas_bnd_nolen`、`sentas_bnd`、`sent_rv_eq`、`sent_rokc`、`sent_rokc_nolen`；`lastsp_nth`、`vtab_nth`、`vtab_nth_inv`、`vtab_in_inv`、`vtab_spans`、`vtab_fun`、`vtab_full`、`vtab_meth`、`vtab_close`。

<!-- entry theorems-lines 3835 -->
### `theories/HSOne.v` 与 `theories/HSOneRun.v`

`map_fst_vrow`、`map_snd_vrow`、`nth_error_vrow`、`nth_error_vtx`、`map_isp_vtx`、`map_ival_vtx`、`resp_of_vtx`、`length_vhist`、`vobs_obswf`、`vobs_compatwi`、`vobs_compatri`、`hcci_qviews`、`samereqs_nosp`、`samereqs_qn`、`wof_vobs`、`views_qfull`、`normal_wf`、`normal_complete`、`normal_cons`、`normal_safe`、`normal_safe_targets`；`run_one`、`run_one_targets`。

<!-- entry theorems-lines 3834 -->
### `theories/HSQrun.v`

`run_req_eq`、`run_qview_eq`、`run_qok`、`run_qok_all`、`nosp_qn`；`fsim_nosp`、`fs_sim_nosp`、`req_sim_nosp`、`nosp_qn'`、`run_req_eq_nosp`、`run_qok_nosp`。

<!-- entry theorems-lines 3833 -->
### `theories/HSProjOut.v`

`ir_in_out`、`ir_table_in_out`、`iw_in_written`、`iw_in_out`、`iw_table_in_out`、`req_intervals_in_out`。

<!-- entry theorems-lines 3832 -->
### `theories/HSProjSeq.v`

`map_snd_ic_ev`、`ic_ev_excl`、`ic_ev_nonempty`、`ic_ev_seq`；`gend_app`、`chained_app`、`gend_ge`、`respspan_zero`、`respspan_chain`、`firstn_s_nth`、`gs_build`；`map_fst_tagged`、`spans_of_le`、`spans_of_pos`、`nonempty_in`、`in_tagged`、`ig_of_within`、`ig_of_excl`、`ig_of_nonempty`、`ig_tags`、`ig_no_none`、`chunks_positive`；`tables_of_run`、`conn_projection_ev`、`conn_projection_ev_safe`。

<!-- entry theorems-lines 3831 -->
### `theories/HSRview.v`

`rv_faithful`、`rv_close_last`、`rv_role`、`interim_not_tunnel`、`interim_no_body`、`rv_interim_nobody`、`rv_bnd_nobody`、`rv_bnd_close`、`rv_bnd_len`、`rv_full`、`rv_meth_qv`、`sent_rfwdc`、`sent_not_rokc`。

<!-- entry theorems-lines 3830 -->
### `theories/HSHcc1.v`

`one_hx`、`one_crs`、`one_cvw`、`one_wf`、`one_cons`、`one_complete`、`one_safe`、`one_viol`、`one_gap`、`one_ill`。

<!-- entry theorems-lines 3829 -->
### `theories/HSProjJoin.v`

`chunks_one`、`chunks_unique`、`group_spans_unique`、`ig_of`、`inst_at_ig_of_lt`、`inst_at_ig_of`、`inst_at_ig_of_ge`、`groups_data`、`ev_meets_ig`。

<!-- entry theorems-lines 3828 -->
### `theories/HSProjRead.v`、`theories/HSProjMeet.v`

`recs_at_ev`、`ic_ev_recs`、`ic_ev_labels`、`ic_ev_count`、`ic_ev_spec`；`byclose_not_interim`、`piece_chunks`、`ilens_firstn`、`firstn_vgroups`、`ic_meets_group`。

<!-- entry theorems-lines 3827 -->
### `theories/HSQview.v`

`sqn_eq`、`nosp_sqn`、`fsim_eq`、`fs_sim_eq`、`req_sim_eq`、`qv_faithful`、`fsame_refl`、`qok_refl`、`qv_qok`、`qv_full`、`sim_not_qok`、`sim_not_qt`。

