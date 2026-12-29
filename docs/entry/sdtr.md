<!-- 事务精化候选 SD-TR：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1497 -->
- **事务精化候选 SD-TR-I：允许中止的抽象事务机，独立于 HCC-X。** 安全定义为执行的提交前缀可由抽象机执行（`TRMach.OK`）且义务已了结（`TRSettle.Settled`）。在单代理、两跳、一对一转发的域内，对会选错的任意代理和任意时刻，抽象机拒绝当且仅当响应错误归属（`TRRun.walk_exactly`）；失步不可修复（`TRMach.never_mended`）。HCC-X v0.1 与 v0.2 两跳层的 Safe 在这个域内可靠（`TRHcc.v01_safe_sound`、`TRHcc.v2_safe_sound`），四条永久 Gap 的执行判 Safe（`TRHcc.gaps_closed`）。HCC-X 的执行观察分不出两次执行，其中一次已把别人回答的开头交给客户端（`TRHcc.no_reading`）；登记每个已开始回答的来源就够（`TRHcc.begun_decides`）。裁决为参考安全规约，不替代 HCC-X；不判断边界与转换错误。见 [`sd-tr-i.md`](sd-tr-i.md)。
- **事务级联合精化 SD-TR-V-A：局部检查何时等于整体检查。** 逐组检查无损，当且仅当整体关系是各组条件的合取（`TRJoin.lossless_local`）；三个字段两两检查仍会漏掉错误（`TRJoin.pairs_not_enough`）。归属与边界合起来等于 `EOK` 与 `Within`（`TRLate.joint_short`）。HEAD 的编码与长度，在沿用上游表示或同编码自产时现有规则已足够（`TRRep.relay_exact`、`TRRep.checks_exact`）；同编码自产须写出新长度。另有两个独立的问题：自产表示改变编码而编码没有登记（`TRRep.same_log`），自产表示沿用不符的旧长度而规则放行（`TRRep.old_length`）；两者都还没有可达的错误执行。响应结束按宣告时刻的事实判定，后来的关闭不能补救（`TREnd.bad_stays`、`TREndEx.early_bad`），HF 的执行都不被误拒（`TREnd.run_no_bad`）。见 [`sd-tr-v.md`](sd-tr-v.md)。
- **联合参考机 SD-TR-V-B：四个条件必须由同一条历史满足。** 联合历史逐步绑定八位组、连接事件与代理的实际转换；参考机恰好接受边界、归属、转换、响应结束都正确的实际历史，错误不可修复（`TRJoint.machine_exactly`、`TRJoint.error_stays`）。各条件分别有依据时仍可能没有共同依据（`TRJointEx.apart_not_joint`）。首轮两跳域内，HCC-X v0.2 判 Safe 的执行都有合法的联合历史，判 Viol 的都有错误归属（`TRJointHcc.safe_joint`、`TRJointHcc.viol_joint`）。域外的差别分为观察不足、规则过弱、规则过强与执行域不一致四类，都只有构造的历史，没有可达执行。见 [`sd-tr-v-b.md`](sd-tr-v-b.md)。
- **代理自产表示与联合转换 SD-TR-V-C：差别在可达执行上成立。** 执行与历史的对应只记录事实（`TRMake.realizes_real`），一次执行合法当且仅当每个回答都给对了请求且转换忠实（`TRMake.good_is`）。在含 HEAD 与自产表示的两跳域内，相对当时的联合参考规约，HCC-X v0.2 会放行沿用旧长度的错误执行（`TRMakeEx.old_length_reached`），会拒绝正确的重新编码（`TRMakeEx.recoding_refused`）；有两个可达执行观察相同而对错不同，任何只看最终观察的判定器都不能分辨（`TRMakeEx.no_final_judge`）。上游响应未知时 v0.2 误报 Viol，把它改判为证据不足不改变任何 Safe（`TRMakeDark.false_violation`、`TRMakeDark.safe_kept`）。联合参考机不检查自产内容的来源（`TRMakeEx.stray_passes`）。这些差别后来归入内容完整性，不是 Desync。见 [`sd-tr-v-c.md`](sd-tr-v-c.md)。
- **HTTP Desync 语义边界 SD-TR-V-D：事务失步与内容错误分开。** Desync 定义为：双方已作出的消息分界、协议状态、事务身份或消息归属解释，不能共同成立于同一条实际历史（`TRSync.Desync`）。原参考规约的转换义务中只有响应种类属于这个核心，其余归入独立的内容完整性（`TRSync.faithful_split`）。内容、编码与状态码可以替换而判定不变（`TRSync.substitution`）；所有字节相同，归属不同仍能区分（`TRSyncEx.same_octets_apart`）。HCC-X v0.2 在两个两跳域内都不漏 Desync（`TRSyncMake.desync_conflict`、`TRSyncRun.conflicts_desync`）；代理自产表示时，它多报的只涉及内容或长度（`TRSyncMake.conflict_in_step`）。这个核心定义已采用，适用于已建立忠实历史对应的执行域；HCC-X v0.3 暂不启动，SD 2.0 暂不冻结。历史 21 项违反中 17 项属于 Desync，4 项视效果而定。见 [`sd-tr-v-d.md`](sd-tr-v-d.md)。
- **核心的必要性、充分性与生效时刻 SD-TR-V-E。** Desync 核心 `Sync` 的五个分量各有只违反它的历史，都不能删去（`TRApart.boundary_alone`、`TRApart.end_alone` 等）；其中的 `Closes` 冗余（`TRApart.closes_free`）。原定义有三处不足，各有构造的见证：源站颠倒次序作答而尚未交付时不能识别（`TRWhenEx.unseen_yet`），从未写出的错误选择被提前判错（`TRWhenEx.unsent_apart`），接受同一响应的完整重复交付（`TRWhenEx.parts_and_twice`）。`TRWhen.Sync2` 修正这三处，已采用为核心定义，并进入 SD 2.0 候选阶段，暂不冻结。它排除列出的七类失步事实（`TRFacts.step_enough`），代理登记自洽时反向也成立（`TRFacts.step_needed`）；其中只有请求边界与响应归属两类有独立的语义对应，其余五类与核心共用谓词，七类是否穷尽现实的失步仍是研究假设。在自产表示域上它与原定义判定相同（`TRWhenMake.make_two`）。另由 HCC-X v0.2 派生三类可重叠的冲突：自产表示域上观察完整时，失步一类恰好是 Desync（`TRKinds.desync_exact`）；完整性一类必有内容错误（`TRKinds.integrity_sound`）。首轮域上对 `Sync2` 的精确对应尚未证明。见 [`sd-tr-v-e.md`](sd-tr-v-e.md)。
- **核心语义充分性验证 SD-2.0-I。** 不增加条款，只检验 `Sync2`。七个分量都不能由其余六个推出（`TRSeven.seven_independent`）。两个小系统各允许一种错误：源站任意取长度时，核心接受当且仅当每个长度都对（`TRCut.core_cut`）；客户端按任意规则判断响应结束时，核心拒绝当且仅当读到的不是一条完整的最终响应（`TRCutEnd.core_end`）。HF 的有序执行从不违反协议切换（`TRLevel.run_level`）。首轮域上 v0.2 的冲突恰好是 `Sync2` 意义下的失步（`TRAgree.conflicts_desync2`）；但那里的执行不决定是否重复交付（`TRAgree.joined_once`、`TRAgree.joined_twice`）。按登记判断归属会拒绝没有给错任何八位组的历史（`TRSeven.own_core`）；按八位组判断的 `TRCore.Core` 在两个域上判定相同，已批准为 SD 2.0 的主候选，`Sync2` 保留作对照；其八个分量的独立性尚未证明。部分内容重复写出、先告知中间响应再交付最终响应，都已裁决本身不构成 Desync，相应条件留待修订。见 [`sd2-i.md`](sd2-i.md)。
- **响应实例、事务生命周期与执行的决定性 SD-2.0-II。** 联合历史加入代理对下游的提交后，同样的八位组写在一条响应内与作为第二条响应提交可以分开，前者不算失步（`TRDownEx.same_octets_two_ways`）。候选核心 `TRDown.Core2` 以事务生命周期取代逐条种类相等：先中间响应后最终响应被接受（`TRDownEx.hint_kept`），把中间响应当作最终响应被拒绝且不可挽回（`TRDownEx.not_mended`）；八个分量各有只违反它的历史（`TRDownEx.eight_lone`）。首轮域的执行不能决定 `Sync2` 与 `Core`（`TRDecide.first_open`），两个执行域都能决定 `Core2`（`TRDecide.first_determined`、`TRDecide.made_determined`），首轮域上 v0.2 的冲突仍恰好是失步（`TRDecide.first_desync2`）。HTTP/2 一个流的多个响应实例总满足生命周期，但不说明归属来源（`TRDownH2.stream_lives`、`TRDownH2.src_free`）。`Core2` 已采用为 SD 2.0 主候选。见 [`sd2-ii.md`](sd2-ii.md)。
- **独立执行语义验证 SD-2.0-III。** 首轮域的历史对应预先保证了生命周期，去掉这一预设，每个归属正确的执行都不能决定核心（`TRAudit.first_presumes`、`TRAudit.first_unkept`）；自产表示域的步骤规则预先禁止重复作答（`TRAudit.made_presumes`）。新的执行语义允许任意提交，历史由步骤逐条读出（`TRServe.commits_kept`），核心成立当且仅当上行正确且下行四项事实成立（`TRServe.serve_core`）。`Living` 由此有了独立依据：客户端读到第二条最终响应时，归档一致性必然不成立（`TRReader.second_final`）。但 `Core2` 不保证客户端归档正确：多出的内容、放弃后继续使用连接、次序颠倒三类执行都满足核心（`TRServeEx.surplus_unseen`、`TRServeEx.gave_up_unseen`、`TRServeEx.order_unseen`），第一类与正常执行的历史完全相同（`TRServeEx.tale_blind`）。加上客户端与写方逐条一致后，客户端不会归入别的请求生成的内容（`TRReader.client_right`）。评审批准增加下游一致性，但须先给出前缀安全的形式；尚不满足冻结条件。见 [`sd2-iii.md`](sd2-iii.md)。
- **下游通信语义闭环 SD-2.0-IV。** 扩展历史保留写出的内容与客户端的归档，不同的执行一定有不同的扩展历史（`TRStory.story_all`）。`DownConsistent` 一旦不成立就不再成立（`TRStory.down_stays`）；逐条写出时，它不成立当且仅当任何后续都不能使两端一致（`TRStory.down_can`、`TRStory.down_serial`）。它识别 `Core2` 漏掉的三类失步（`TRStoryEx.caught`），与 `Core2` 合用后，客户端不会归入别的请求生成的内容，不再要求逐条写出（`TRBoth.both_right`）。任意请求读取规则的单条连接执行都能直接构造联合历史，不经过 `TRCut`（`TRLine.line_run`、`TRLine.line_happened`），其边界正确有等价的事件条件（`TRLine.line_boundary`）。上下游的错误互不修复（`TRBoth.both_stays`）。`TRBoth.CoreD` 已采用为主候选。见 [`sd2-iv.md`](sd2-iv.md)。
- **独立执行语义补全 SD-2.0-V。** 完整写出后放弃与正常关闭的判定相同（`TRMend.drop_verdict`、`TRMend.drop_core`），修订后的核心 `TRMend.CoreN` 仍不可撤销、仍排除错误归属（`TRMend.mend_stays`、`TRMend.new_right`）。上行的边界、归属与协议切换都有只用连接事件陈述的等价条件（`TRBook.book_boundary`、`TRBook.book_hop`、`TREnds.level_exact`），响应结束对任意请求读取规则恒有依据（`TREnds.run_grounded`）；这些条件覆盖跳过响应、多余内容与零字节拒绝。由此得到核心的事件形式 `TRSafe.SafeE`，单条连接上与核心等价（`TRSame.safe_core`）。任意代理程序、任意多条上行连接的完整执行上，它有充要条件（`TRPairs.whole_safe`），并保证客户端归档的每个八位组都由代理为同一请求写出，来自已读响应时依据的也是为同一请求发出的上行请求（`TRPairs.whole_right`）。不逐条写出时，按请求给出证据条件，不足时不当作安全（`TREach.covered_told`、`TRMendEx.not_covered`）。这是 SD 2.0 的 HTTP/1.1 实例，三项整改见下一条；SD 2.0 仍为候选，不冻结。见 [`sd2-v.md`](sd2-v.md)。
- **SD 2.0 的 HTTP/1.1 实例。** 完整代理的执行有三种互斥的结论：`Secure`、`Desync`、`Unsettled`（`TRFace.face_three`、`TRFace.face_secure`）。`Secure` 只有与 `TRAcross.Agreed`、`TRAcross.Fresh` 同时成立时才推出没有事实失步，见下一条。任意代理程序的写出总是逐条的，所以按请求的证据条件由已有条件推出（`TRWhole.tell_serial`、`TRWhole.tell_known`）。未读完即转发的响应不再与自产响应混同（`TRWhole.source_known`、`TRWholeEx.early_unsettled`）。`Secure` 时，客户端读取的每个八位组都落在为同一请求生成的响应的相应位置；那条响应或由代理声明为自产，或由只依据同一请求的已读响应制成（`TRFace.face_right`）。这里的归属是编号对应。阶段性成果，暂不视为稳定的安全基线。这是统一定义的第一个实例，SD 2.0 仍为候选。见 [`sd2-h1.md`](sd2-h1.md)。
- **统一核心 SD-2.0-VI。** `TRCommon.Core` 不含任何 HTTP 版本的概念，只要求两端对消息的声明与消息的来历互不矛盾。线上的声明互不矛盾，当且仅当有同一套消息使它们都为真（`TRCommon.core_common`）；这只对应核心各项中的边界一项，核心整体与联合事务历史的等价尚未证明。经过任意多个代理仍保证端到端归属，要求来历已知（`TRCommon.core_through`）；逐条连接的核心加两项跨连接条件推出整体的核心（`TRCommon.hops_core`），反方向要求单条连接的事实不含制作关系（`TRCommon.core_hops`）；各条连接可以是不同版本。HTTP/1.1 单条连接上，它等于现有三项条件加“两端对响应边界一致”（`TRNumber.hop_safe`）；后一项是新发现的条件（`TREndsEx.three_hold`、`TREndsEx.core_sees`）。带代理的完整执行在同样的前提下满足它（`TRAcross.safe_core`）。HF-X 的 HTTP/2 单连接执行都满足它，含完整响应之后的重置（`TRStreams.streams_core`、`TRStreams.early_fine`）；这是检验，不是 HTTP/2 实例。HTTP/1.1 接口用普通编号表示代理自己的请求，与客户端编号相同时会把错误归属判为 `Secure`，有可达反例（`TRActualEx.borrowed_secure`、`TRActualEx.borrowed_wrong`）；独立的来源身份 `TROrigin.Origin` 消除了它。确定归属不需要读完响应：条件 `TRActual.Fair` 推出没有事实失步（`TRActual.fair_core`），在明确的条件下、相对于现在的事实提取，两者等价（`TRFound.fair_is`）；它识别未读完就转错的执行，并接受转对的执行（`TRActualEx.early_wrong`、`TRActualEx.prompt_fair`）。端到端归属有了因果形式（`TRCause.fair_right`）。证据不足与真正不可区分已分开（`TRObserve.blind_unsettled`、`TRObserve.whole_settled`）。SD 2.0 仍为候选。见 [`sd2-vi.md`](sd2-vi.md)。
- **HTTP/1.1 实例以来源身份陈述的公开接口（SD-2.0-VI 整改）。** 条件 `TRActual.InStep` 恰好等于统一核心成立且来历已知（`TRPublic.public_is`），不含 `own`，不要求读完上行响应；它给出客户端读取的每条响应的端到端归属与来源（`TRPublic.public_right`）。响应边界改为比较服务端实际写出的承诺，关闭定界的截断响应不再误报（`TRCommitEx.cut_fine`）；标准执行在请求分界符合 HF 且客户端没有丢弃内容时满足响应边界一致（`TRStandard.ends_standard`），一般不满足，有可达反例（`TRBlindEx.blind_ends`）。没有矛盾不等于来历已知：源站自行发出的响应被转交时，两者分开（`TRLinkedEx.idle_passed`）。代理把转发的响应声明为自产，在这套语义中不能发现（`TRTrust.unlabel_step`），所以来源声明是可信前提。已验收，是 HTTP/1.1 首选的安全证明接口。见 [`sd2-vi-2.md`](sd2-vi-2.md)。
- **HTTP/2 实例 SD-2.0-VII。** 代理上的归属定理不依赖客户端一侧的 HTTP 版本：满足六条性质的任何一侧，安全条件都恰好等于统一核心成立且来历已知（`TRGate.gate_is`）。HTTP/2 客户端经一个代理到任意多条 HTTP/1.1 上游的完整执行满足它们（`TRVia2.front2_ok`、`TRVia2.via_is`）：客户端在每条流上读到的响应，由答复该流请求的上行响应制成，或由代理声明为自产（`TRVia2.via_right`）；用别的请求的响应作答，必为事实失步（`TRVia2.via_wrong`）。所有连接上的帧完全相同的两次可达执行，一次归属正确，一次错误（`TRVia2Ex.turned_right`、`TRVia2Ex.turned_wrong`、`TRVia2Ex.frames_blind`），所以流编号一致不等于归属正确。核心单独成立，恰好是没有响应被查明属于别的请求（`TRVia2.via_exact`）；来源查不到时既不算安全也不算失步；已知没有请求的响应被用作答复，则核心不成立（`TRVia2Idle.idle2_stray`）。HTTP/2 的事实提取必须包含两端对每段帧的读法，否则漏掉把响应记到别的流上的错误（`TRVia2Many.unseen`、`TRVia2.misfiled_out`）。HTTP/1.1 上，错误归属必为事实失步不再需要 `Placed`（`TRWrong.wrong_out`）。不含 HTTP/2 上游与 CONNECT 隧道，SD 2.0 仍为候选。见 [`sd2-vii.md`](sd2-vii.md)。
- **HTTP/3 实例 SD-2.0-VIII。** HTTP/3 客户端经一个代理到任意多条 HTTP/1.1 上游的完整执行，满足与客户端版本无关的归属定理的六条性质，且不要求两端读法正确（`TRVia3.front3_ok`）；因此得到同样的充要条件（`TRVia3.via3_is`）、端到端归属（`TRVia3.via3_right`）与错误归属的识别（`TRVia3.via3_wrong`）。帧与 QPACK 只作为“两端读法一致”这一个前提进入（`TRConn3.conn3_core`），可由 HF-X 的两端规则推出（`TRVia3.sound_plays`）。得知流结束与宣告消息完整分开登记；过早宣告完整的执行没有被规则排除；发送方此后又写出这条消息的内容，或未结束就重置，核心就不成立（`TRConn3.short3_out`、`TRConn3.early3_out`），恰好在那里结束则成立（`TRJustEx.then_right`）。连接上的事件完全相同的两次可达执行，一次归属正确，一次错误（`TRVia3Ex.both3_right`、`TRVia3Ex.both3_wrong`）。流的结束不是帧：代理提前结束流时内容被截断，而归属与分界仍一致（`TRVia3Ex.short3_run`、`TRVia3Ex.short3_in_step`），这属于内容完整性，不是失步。统一核心没有修改。不含 HTTP/3 上游、CONNECT 隧道与服务端推送，QUIC 为传输契约；SD 2.0 仍为候选。见 [`sd2-viii.md`](sd2-viii.md)。
- **消息完成的依据 SD2-F34 至 F37。** 核心成立且来历已知，仍不保证每项承诺作出时有依据：有可达的完整代理执行，客户端没有得知流结束就宣告响应完整，而两者都成立（`TRJustEx.apart3`）；服务端离开后，核心永远不能发现它（`TRJustEx.never_told`）。为此增加独立的执行层性质，`TRCommon.Core` 不变。HTTP/3 上，读方已得知结束，恰好等于在所有与其局部视图相容的历史中对端都已结束且全部读完（`TRJust.supports_end`）。没有依据的宣告不能被后续事件修复（`TRJust.unjust_stays`）；核心与消息完成的依据互不蕴含，四种组合都可达（`TRJustEx.four_ways`），双方都有依据仍可能失步（`TRJustOneEx.blind_grounds`）。加强的候选在两端读法于每个前缀上都一致时，排除独立定义的错误归属与过早宣告（`TRJustVia.secure3_excludes`），在 HTTP/1.1 标准执行上等于原有的 `InStep`（`TRJustVia.secure1_is`），不要求读完再转发。只覆盖消息完成这一类承诺，归属的依据见下。`Core ∧ Known ∧ Justified` 已采用为正向安全主候选；SD 2.0 仍为候选。见 [`sd2-justified.md`](sd2-justified.md)。
- **跨版本组合 SD-2.0-IX。** 代理的安全条件与两侧的 HTTP 版本都无关：每个版本的连接只需一次证明满足五条性质（`TRTalk.talk1`、`TRTalk.talk2`、`TRTalk.talk3`），放在下游或上游都可以，同一代理的上游也可以混用版本（`TRTalk.mixed_step`）；给定代理的三种记录，核心成立且来历已知，当且仅当两侧连接各自一致，且每条响应取自答复了为同一请求而发的请求的那条响应（`TRCross.cross_is`、`TRTalk.nine_step`）。九种组合都有正反对照：互换、跨连接取用、重复提交与误用代理自己的请求都不满足核心，与任何一侧是否中断无关（`TRNineEx.nine_fine`、`TRNineEx.nine_bad`）。现有的 HTTP/1.1 上游执行是一个特例，原条件与一般条件等价（`TRCrossH1.step_same`、`TRCrossH1.step11`），充要条件不再要求上游没有丢弃内容（`TRCrossH1.pr_is`）。HF-X 补齐 HTTP/2、HTTP/3 上游的执行语义后，九种组合都在完整代理执行上得到同一组结论（`TRBackKinds.pairs_is`、`TRBackKinds.pairs_right`），并各有连接事件完全相同的正反可达执行（`TRBackEx.nine_played`、`TRBackEx.nine_blind`）。HTTP/2 上游的响应来源总是已知（`TRBackKinds.two_known`）；HTTP/3 服务端在没有请求的流上作答时来源未知（`TRBackKinds.three_unasked`）。统一核心没有修改，SD 2.0 仍为候选。见 [`sd2-ix.md`](sd2-ix.md)。
- **归属的依据与统一的安全条件 SD2-F38 至 F41。** 事后能恢复响应的来源，不等于代理给出它时已有依据：上游是 HTTP/3 时，无论客户端用哪个版本，都有可达执行先给出响应、后发出请求：给出时没有归属的依据，此后也补不上，按修订后的核心它也是归属失步（`TRWhoseEx.ahead_astray`）。上游是 HTTP/2 或 HTTP/3 而且一致时，给出响应的当时必有依据（`TRWhoseEx.step_grounds`）。上游是 HTTP/1.1 或 HTTP/2 时，代理在给出响应之前，按自己的归属规则总有一条请求记录可用（`TRWhoseKinds.first1`、`TRWhoseKinds.first2`），只需检查是否给对。这项依据不要求读完响应，流式转发仍然允许（`TRWhoseStream.stream_right`、`TRWhoseStream.stream1`）。`TRSecure.Secure_b` 把核心、来历已知、消息完成与归属的依据合为九种版本组合共用的一个条件（`TRSecure.secure_is`），每种组合都有连接事件完全相同的正反可达执行（`TRSecure.nine_secure`）。IV 的实现尚未接入；SD 2.0 仍为候选。见 [`sd2-origin.md`](sd2-origin.md)。
- **核心误判一例已修订 SD2-F45。** 客户端读完全部响应、服务端也已结束，只是客户端先宣告完整、后得知结束：消息边界、归属与协议状态都一致，而 HTTP/3 原来的事实提取使核心不成立（`TRFin.placed_out`）。修订后核心成立，没有依据仍由 `Justified3` 识别（`TRFin.late3_right`、`TRFin.late3_not`）。见 [`sd2-x.md`](sd2-x.md)。
- **核心按独立的失步定义修订并复验 SD-2.0-X-B、X-B2。** 失步 `D(e)` 按已生效的行为另行定义，不引用核心，已批准为验收基线（`TRDesync.Desync`；有合法复用时为 `TRDesync.Desync_`）。对照它找到两处误判与三处漏判，均已修订：核心删去最终性一项，由临时响应制成的最终响应不再算失步（`TRKindEx.turned_kind`），独立检查 `TRCommon.Kinds` 保留；已知没有请求的响应不得制成答复（`TRKindEx.idle_astray`）；HTTP/3 的帧切分不再是失步事实（`TRDesyncThree.cuts_apart`），先于请求的响应登记为没有请求（`TRExact3.ahead1_seen`）；HTTP/1.1 请求方向加入读取方已形成的边界承诺，它只由读取方自身决定（`TRPledge.Pledged`、`TRPledge.fenced_free`）。修订后核心成立当且仅当没有失步，已证明于 HTTP/1.1 与 HTTP/3 的单条连接（`TRPledge.pledged_core`、`TRExact3.exact3`）、读取规则可替换的两侧 HTTP/1.1 代理（`TRKindEx.joint_exact`），以及两侧各为 HTTP/1.1 或 HTTP/3 的四种组合（`TRDesyncPair.four_exact`）。由此，有失步时核心不成立；核心不成立时，直接得到的是不可能没有失步（`¬¬D`，证明不用排中律），由违反给出具体失步事实见下一条。HTTP/2 的单条连接另行证明，代理两侧尚未接上能表达违反的执行（SD2-F46）。九种组合的归属定理与正反执行已在修订后的核心上重新证明。HTTP/1.1 响应的来源现在取自生成事件，不再由写出次序推出（SD2-F51）：服务端以任意次序作答时，核心成立当且仅当没有失步（`TRMade.formal_exact`），按次序作答时与原提取逐项相同（`TRMade.same_rule`）；已确认的归属随执行延长不变（`TRMade.source_settled`）；PH-42 得到正确判定，在代理后面也是（`TRMadeVia.crossed_formal`、`TRMadeVia.crossed_behind`）。SD 2.0 仍为候选。见 [`sd2-x.md`](sd2-x.md)、[`sd2-desync.md`](sd2-desync.md)。
- **违反核心的具体事实与具体失步互相构造（SD2-F52、F53）。** 在 HTTP/1.1 与 HTTP/3 的单条连接、以及两侧各为其一的代理上，核心的每种违反（`TRBreach.Breach`）都直接构造出一种失步，反过来也是（`TRBreach.formal_breach`、`TRBreach3.breach3_exact`、`TRBreachPair.four_breach`），不使用排中律。HTTP/3 的三项前提逐项移除后等价都不成立（`TRWay3.twice_out`、`TRWay3.after_out`、`TRWay3.empty_out`）；写出的帧都属于报文时，前两项不需要（`TRWay3.exact_all`）。HTTP/2 单条连接上，两端各自认定帧与归流的任意执行也有同样的互相构造（`TRFreeRun.free_exact`）；把它接到代理两侧后，三个版本的九种组合都成立，核心成立当且仅当没有失步，HTTP/1.1 与 HTTP/2 一侧没有前提（`TRFreePair.nine_breach`、`TRFreePair.nine_units_core`）。代理把上游响应读在另一条流上再交给客户端，是可达的归属失步（`TRFreeOver.crossed_over`）。见 [`sd2-x.md`](sd2-x.md)。
- **无来源消费与先于请求的响应（SD2-F54、F53 裁决）。** 参与方把对端没有放进任何报文的单位当作报文的一部分，归入报文实例失步（`TRUnits.Desync_u`）；它由 `k_stray` 识别，核心条件不变，加入后核心成立当且仅当没有失步（HTTP/3 `TRUnits3.src3_core`，HTTP/2 `TRUnits2.src2_core`，HTTP/1.1 与 HTTP/3 的四种代理组合 `TRUnitsPair.four_units_core`）。消费之后再写出的内容不能修复它（`TRUnits3.unsourced_stays`）；内容值读错而单位相同，判定不变（`TRUnits3.misread_same`）。响应先于请求时，仅生成或到达不算失步，首次用作答复时核心与失步定义同时识别（`TRAhead3.first_use`），合法的提前响应不受影响（`TRAhead3.early_fine`）。`k_cross` 有独立必要性：可达的代理执行只违反它，而独立定义判为归属失步（`TRCrossOnly.crossed_only`）。这些结论按单条连接陈述，HTTP/2 与无来源消费在代理上的形式尚未完成。见 [`sd2-x.md`](sd2-x.md)。
- **五项核心（用户 2026-12-29 裁决）。** `k_life` 移出核心，`TRCommon.Core` 为 `k_line`、`k_answer`、`k_cross`、`k_stray`、`k_out` 五项。在正式来源提取、边界承诺、无来源消费、HTTP/2 自由执行与九种代理组合上，五项与原来的六项等价（`TRFive.six1`、`TRFive.six2`、`TRFive.six3`、`TRFiveVia.six_nine`；HTTP/3 要求读到的帧不为空）。脱离执行时不等价（`TRLife.twice_life`），但那组事实不是失步。现有提取不能表达 HTTP/2、HTTP/3 同一条流上的多个最终响应。
- **事实提取的审计。** 九种组合上，执行继续时事实只增不减，具体违反与核心不成立一经出现就保持（`TRPrefix.nine_more`、`TRPrefix.nine_stays`）；按独立定义的失步同样保持，HTTP/3 一侧要求三项前提（`TRPrefix.desync_stays`）。HTTP/2 与 HTTP/3 的消息声明不超出已写出或已读入的部分（`TRMoved.free_real`、`TRMoved.conn3_real`）；HTTP/1.1 写出方的声明是承诺，可以早于实际发送。
- **定义与适用范围已汇总。** [`docs/sd2-definition.md`](sd2-definition.md) 说明 Desync、Core、Known、Justified、Integrity、Conform 各回答什么、互不推出的见证；[`docs/sd2-scope.md`](sd2-scope.md) 列出执行条件、可信前提、提取的忠实性与证明强度。加强条件 `TRSecure.Secure_b` 用较早的事实提取，与九种组合的最终等价之间没有定理。
- **SD 2.0 冻结。** 冻结 `TRUnits.Desync_u`、五项核心 `TRCommon.Core` 与 `TRBreach.Breach`；冻结提交、定理入口、执行域与已知限制见 [`docs/sd2-freeze.md`](sd2-freeze.md)。`Known`、`Justified` 保留，`Secure_b` 不在其中。

<!-- entry roadmap-done 2298 -->
| 事务精化候选 SD-TR-I | 已验收：抽象事务机、双向定理、四种观察裁决、来源记录的推导、与 HCC-X v0.1 和 v0.2 的对照；建议作为 HCC-X 的参考安全规约 | `theories/TRMach.v`、`theories/TRRun.v`、`theories/TRSettle.v`、`theories/TRSource.v`、`theories/TRHcc.v`、[`sd-tr-i.md`](sd-tr-i.md) |
| 事务级联合精化 SD-TR-V-A | 已验收：联合规约简化、联合分解、HEAD 表示转换、响应结束语义；完整的联合参考机不在本阶段 | `theories/TRLate.v`、`theories/TRJoin.v`、`theories/TRRep.v`、`theories/TREnd.v`、`theories/TREndEx.v`、[`sd-tr-v.md`](sd-tr-v.md) |
| 联合参考机 SD-TR-V-B | 已验收：联合历史与参考机、两跳域联合可靠性、`Assoc` 与 `ConvR` 的独立解释、与冻结的 HCC-X v0.2 对照 | `theories/TRJoint.v`、`theories/TRConv.v`、`theories/TRJointRun.v`、`theories/TRJointHcc.v`、`theories/TRJointEx.v`、[`sd-tr-v-b.md`](sd-tr-v-b.md) |
| 代理自产表示与联合转换 SD-TR-V-C | 已验收：含 HEAD 与自产表示的两跳执行域、可达的三类差别、上游响应未知的误报、两项修订候选。当时的 v0.3 建议由 SD-TR-V-D 重新评价 | `theories/TRMake.v`、`theories/TRMakeObs.v`、`theories/TRMakeJudge.v`、`theories/TRMakeEx.v`、`theories/TRMakeRev.v`、`theories/TRMakeDark.v`、[`sd-tr-v-c.md`](sd-tr-v-c.md) |
| HTTP Desync 语义边界 SD-TR-V-D | 已验收，核心定义已采用：Desync 核心与内容完整性分开、内容替换不变性、同字节不同归属的见证、历史 21 项逐项检查。HCC-X v0.3 暂不启动，SD 2.0 暂不冻结 | `theories/TRSync.v`、`theories/TRSyncMake.v`、`theories/TRSyncRun.v`、`theories/TRSyncEx.v`、`theories/TRInteg.v`、`theories/TRIntegMake.v`、[`sd-tr-v-d.md`](sd-tr-v-d.md) |
| 核心的必要性、充分性与生效时刻 SD-TR-V-E | 已验收：原五个分量的独立见证、单跳事务对应错误、生效时刻表、`Sync2`、对七类失步事实的双向对照、v0.2 的派生冲突分类。`Sync2` 已采用为核心，进入 SD 2.0 候选阶段，暂不冻结；重复交付的范围、登记与通信的分离、七分量的独立性留给 SD-2.0-I | `theories/TRApart.v`、`theories/TRWhen.v`、`theories/TRFacts.v`、`theories/TRWhenMake.v`、`theories/TRWhenRun.v`、`theories/TRWhenEx.v`、`theories/TRKinds.v`、[`sd-tr-v-e.md`](sd-tr-v-e.md) |
| 核心语义充分性验证 SD-2.0-I | 已验收：`Sync2` 的七个分量各自必要；请求边界、响应结束在允许出错的小系统上与独立事实等价；协议切换不误判 HF 有序执行；派生判定器与 `Sync2` 对应。`Core` 已批准为主候选；收窄重复交付、以事务生命周期取代逐条种类相等、执行对历史的决定性留给 SD-2.0-II；SD 2.0 不冻结 | `theories/TRSeven.v`、`theories/TRCore.v`、`theories/TRCut.v`、`theories/TRCutEnd.v`、`theories/TRLevel.v`、`theories/TROnce.v`、`theories/TRAgree.v`、[`sd2-i.md`](sd2-i.md) |
| 响应实例与事务生命周期 SD-2.0-II | 已验收，`Core2` 已采用为主候选：下游提交与生命周期、候选核心 `Core2` 及其八个分量的必要性、执行对核心的决定性、与 HTTP/2 响应实例的对接。归属来源（P3c）与含 HTTP/2 一跳的联合历史仍开放；SD 2.0 不冻结 | `theories/TRDown.v`、`theories/TRDownEx.v`、`theories/TRDecide.v`、`theories/TRDownH2.v`、[`sd2-ii.md`](sd2-ii.md) |
| 独立执行语义验证 SD-2.0-III | 已验收：对应关系的审计、记录下游提交与客户端归档的执行语义、核心在其上的充要条件、三类反例。与 QA-II 只对照了信息保留，模型尚未连接；SD 2.0 不冻结 | `theories/TRFree.v`、`theories/TRServe.v`、`theories/TRServeStay.v`、`theories/TRReader.v`、`theories/TRServeEx.v`、`theories/TRAudit.v`、[`sd2-iii.md`](sd2-iii.md) |
| 下游通信语义闭环 SD-2.0-IV | 已验收，`CoreD` 已采用为主候选：扩展历史、前缀安全的 `DownConsistent`、`Serial` 的性质、任意读取规则的单连接历史、上下游组合。代理组合执行的接入由 SD-2.0-V 完成 | `theories/TRStory.v`、`theories/TRStoryEx.v`、`theories/TRLine.v`、`theories/TRBoth.v`、[`sd2-iv.md`](sd2-iv.md) |
| 独立执行语义补全 SD-2.0-V | 阶段验收通过，三项整改已在 HTTP/1.1 实例中完成：放弃的判定修订、按请求的证据条件、事件形式的核心 `SafeE`、完整代理组合执行、实际转发时的错误组合。SD 2.0 仍为候选，不冻结 | `theories/TRMend.v`、`theories/TREach.v`、`theories/TREnds.v`、`theories/TRBook.v`、`theories/TRSafe.v`、`theories/TRSame.v`、`theories/TRPairs.v`、`theories/TRForward.v`、`theories/TRMendEx.v`、`theories/TRSurplusEx.v`、`theories/TRPairsEx.v`、[`sd2-v.md`](sd2-v.md) |
| SD 2.0 的 HTTP/1.1 实例（SD2-F06 至 F10） | 阶段性成果已验收，暂不视为稳定的安全基线：三种结论的正式接口、来源缺口的隔离、端到端归属定理、适用域与公开接口。SD 2.0 不冻结，下一步审计 HTTP/1.1 特有的假设 | `theories/TRWhole.v`、`theories/TRWholeEx.v`、`theories/TRFace.v`、[`sd2-h1.md`](sd2-h1.md) |
| 统一核心 SD-2.0-VI | 设计已批准为主候选：逐项审计 HTTP/1.1 特有的假设，提取不含版本概念的核心，与 HTTP/1.1 单连接和完整代理对接，以 HTTP/2 单连接执行检验；来源身份与客户端编号隔离，归属不再要求读完响应，区分实际失步与证据不足（SD2-F11 至 F18）。原有定义未改；SD 2.0 不冻结，下一步是 HTTP/2 实例 | `theories/TRCommon.v`、`theories/TRHop.v`、`theories/TRNumber.v`、`theories/TRStand.v`、`theories/TRAcross.v`、`theories/TRStreams.v`、`theories/TREndsEx.v`、`theories/TROrigin.v`、`theories/TRActual.v`、`theories/TRFound.v`、`theories/TRCause.v`、`theories/TRCheck.v`、`theories/TRObserve.v`、`theories/TRActualEx.v`、[`sd2-vi.md`](sd2-vi.md) |
| HTTP/1.1 公开接口的整改（SD2-F19 至 F27） | 已验收：公开接口改用来源身份；响应边界按实际承诺比较并进入安全条件；反向结论不再需要 `Placed`；来源的可信边界；正反执行回归；终点承诺只按服务端作答的方法登记（SD2-F28、F29）。旧接口保留；SD 2.0 不冻结，下一步是 HTTP/2 实例 | `theories/TROnePlace.v`、`theories/TRLinked.v`、`theories/TRLinkedEx.v`、`theories/TRCommitEx.v`、`theories/TRStandard.v`、`theories/TRBlindEx.v`、`theories/TRTrust.v`、`theories/TRPublic.v`、`theories/TRPublicEx.v`、`theories/TRSettled.v`、`theories/TRBind.v`、`theories/TRBindEx.v`、[`sd2-vi-2.md`](sd2-vi-2.md) |
| HTTP/2 实例 SD-2.0-VII（SD2-61 至 70） | 阶段验收通过：与客户端版本无关的代理归属定理、HTTP/2 下游的事实映射与充要条件、端到端归属、独立错误识别、正反执行、与 HF-X 来源记录的对应。统一核心未改；HTTP/2 上游与 CONNECT 隧道不在范围内；下一步是 HTTP/3 实例 | `theories/TRGate.v`、`theories/TRVia2.v`、`theories/TRVia2Ex.v`、`theories/TRVia2Many.v`、`theories/TRVia2Idle.v`、`theories/TRWrong.v`、[`sd2-vii.md`](sd2-vii.md) |
| HTTP/3 实例 SD-2.0-VIII（SD2-71 至 80） | 评审有条件通过，阶段性闭合：对接 HF-X 与 HS 的 HTTP/3 执行、逐流的事实映射、六条性质、QPACK 前提的位置、HTTP/3 到 HTTP/1.1 的归属定理、正反执行与来源未知的见证。统一核心未改；登记 SD2-F32、F33；下一步是跨版本组合 | `theories/TRConn3.v`、`theories/TRVia3.v`、`theories/TRVia3Ex.v`、`theories/TRVia3Idle.v`、[`sd2-viii.md`](sd2-viii.md) |
| 承诺的依据（SD2-F34 至 F37） | 评审通过，采用为正向安全主候选：一致但没有依据的可达执行、解码证据的时间局部性、三个版本的消息完成条件、加强的正向候选 `Secure3` 与 `Secure1`、历史回归。统一核心未改；归属、转发、复用等承诺的依据未做 | `theories/TRJust.v`、`theories/TRJustOne.v`、`theories/TRJustTwo.v`、`theories/TRJustVia.v`、`theories/TRJustEx.v`、`theories/TRJustOneEx.v`、[`sd2-justified.md`](sd2-justified.md) |
| 跨版本组合 SD-2.0-IX（SD2-81 至 90） | 代码待验收：HTTP/1.1 上游假设的审计、与两侧版本无关的归属定理、三个版本的连接、HTTP/1.1 上游的等价、九种组合在完整代理执行上的归属定理与正反可达执行。下一步是历史回归、独立充分性与冻结验收（SD-2.0-X） | `theories/TRCross.v`、`theories/TRTalk.v`、`theories/TRCrossH1.v`、`theories/TRNine.v`、`theories/TRNineEx.v`、`theories/TRBack.v`、`theories/TRBackKinds.v`、`theories/TRBackPlay.v`、`theories/TRBackEx.v`、`theories/TRBackH1.v`、[`sd2-ix.md`](sd2-ix.md) |
| 归属的依据与统一条件（SD2-F38 至 F41） | 代码待验收：归属的依据及其与来历已知的关系、流式转发回归、HTTP/2 下游的 `Secure2`、九种组合的 `Secure_b`。IV 实例、连接复用与协议切换的依据未做 | `theories/TRWhose.v`、`theories/TRWhoseKinds.v`、`theories/TRWhoseEx.v`、`theories/TRWhoseStream.v`、`theories/TRJustVia2.v`、`theories/TRSecure.v`、[`sd2-origin.md`](sd2-origin.md) |
| 独立验证（SD-2.0-X） | X-B 已通过，三项修订已获批准；X-B2 已实施修订并复验九种组合，五项核心已随 SD 2.0 冻结（`k_life` 已移出，`Life` 作为独立性质保留，两者在现有各事实提取上等价）：HTTP/1.1、HTTP/3 的单条连接与四种代理组合上，核心成立当且仅当没有失步。响应来源已改用独立生成事件。具体违反与具体失步在这些域上互相构造，HTTP/3 的前提已逐项审计。HTTP/2 单条连接与代理两侧的反向验证已完成，三个版本的九种组合都有等价；无来源消费已归入失步，核心不变 | `theories/TRFin.v`、`theories/TRDesync.v`、`theories/TRPledge.v`、`theories/TRDesyncVia.v`、`theories/TRKindEx.v`、`theories/TRDesyncThree.v`、`theories/TRExact3.v`、`theories/TRDesyncPair.v`、[`sd2-x.md`](sd2-x.md)、[`sd2-desync.md`](sd2-desync.md)、[`sd2-freeze.md`](sd2-freeze.md) |

<!-- entry limitations-scope 3797 -->

- **事务精化候选 SD-TR**：只判断响应归属，不判断边界、内容转换和请求改写。域内一个代理、两跳，每个请求至多转发一次，没有共享、重试、缓存和 1xx。源站与代理在这个域里对边界没有分歧。源站只对完整读完的请求作答；`TRMach` 不接受提前作答，即使归属正确；扩展候选 `TREarly.EOK` 接受，但它过宽：源站读过请求结尾后提前作答时，它看不出响应混入了别的交换的内容；`TRGround.Judge` 补上了这一项，已采用为有限执行域内的归属参考规约。两者都要求网关对自产与替换的登记属实；这已在 `RTSys` 上证明（`TRReal.real_run`），其他系统须各自证明。`Judge` 与归属正确的等价另有条件，不能把任意不接受都解释为归属错误。归属正确按八位组来源定义，没有证明与应用层数据依赖等价。请求边界由正式参考规约 `TRBound.BoundaryOK` 单独判定；它与请求解释错误的等价在 `TRGround` 系统中证明，`RTSys` 的源站总是读对边界，那里只说明它不误拒。`RTSys` 上的双向定理要求 `TRRun.sourced`，只对具体执行逐步检查。观察裁决量化所有相容执行，没有一般算法。来源记录可以少一条的结论要求代理每条响应至多取用一次。见 [`sd-tr-i.md`](sd-tr-i.md) 第九节。响应结束（`TREnd.EndAt`）只覆盖 HTTP/1.1 单条连接，不含协议切换与隧道，HCC-X 的响应投影一般不足以判定它（`TRJointEx.end_not_seen`），只在连接是 HF 执行时不需要；分界正确不表示生成的内容已完整交付。HEAD 自产表示的编码没有登记，编码与长度是否出自同一份表示在这种情形下无法判定（`TRRep.length_no_judge`）。另外，自产表示沿用不符的旧长度时，现有长度检查会通过（`TRRep.old_length`），这与编码登记无关。两者在含自产表示的两跳域内都有可达的错误执行（`TRMakeEx.same_seen`、`TRMakeEx.old_length_reached`），这是模型内的结果，不是对任何实现的结论。联合参考机的可靠性只在首轮两跳域证明；那里代理不生成表示，转换与长度规则没有受到检验；它不覆盖请求改写。见 [`sd-tr-v-b.md`](sd-tr-v-b.md) 第六节。SD-TR-V-C 的执行域让代理自由生成表示，但仍只有一条上游连接，没有流式转发与 1xx，有内容的响应都带长度；源站与连接总是合规，所以边界与响应结束不会出错。联合参考机不检查自产的内容是否由所选响应得来（`TRMakeEx.stray_passes`），HEAD 响应本身也不足以判断这一点（`TRMakeRev.head_origin_unseen`）。见 [`sd-tr-v-c.md`](sd-tr-v-c.md) 第七节。Desync 核心 `TRSync.Sync` 只适用于已建立忠实历史对应的执行域；两个域内只有归属与响应种类可能出错，消息边界、响应结束与协议切换总是正确，这几项没有可达的反例；请求的改写与纯本地生成的回答不能表示；历史 21 项的归类是定义层判断。见 [`sd-tr-v-d.md`](sd-tr-v-d.md) 第十节。各分量单独出错的历史都是构造的，不是可达执行；列出的七类失步事实中五类与核心共用谓词，仍需独立评价，七类是否穷尽现实的失步是研究假设；`Sync2` 会拒绝只有登记出错的历史（`TRSeven.own_core`），对部分内容的重复与先中间后最终的回答过严，已裁决须修订；`Core` 八个分量的独立性尚未证明；请求边界与响应结束的等价只在各允许一种错误、且不含代理交付的小系统上证明，协议切换不误判只对有序执行证明；首轮域的历史对应不记录写出了多少八位组，不能识别重复交付（`TRAgree.joined_twice`），见 [`sd2-i.md`](sd2-i.md) 第十节；派生的冲突分类只在两个两跳域内证明可靠，转发时改坏内容而没有登记操作的只列为证据不足。见 [`sd-tr-v-e.md`](sd-tr-v-e.md) 第九节。

- **`TRDown.Core2` 与主候选 `CoreD`（SD-2.0-II 至 SD-2.0-V）**：它不检查客户端的归档，满足它的执行仍可能把一个请求的响应内容归到另一个请求（`TRServeEx.surplus_unseen` 等三类）；历史没有记录下游写出的内容，仅在历史上增加条件不能弥补（`TRServeEx.tale_blind`）。客户端归档只在 `TRReader` 中处理：一条 HTTP/1.1 连接，响应的结尾由自己的八位组说明，不含以关闭结束的响应，请求方向假定正确。`CoreD`（修订后为 `TRMend.CoreN`）补上了这一项，范围相同：一条到客户端的 HTTP/1.1 连接，任意多条上行连接。它的事件形式 `TRSafe.SafeE` 只在单条连接上证明与它等价（`TRSame.safe_core`）；完整代理执行直接使用 `SafeE`。仍在到达时就转发的响应没有来源编号，结论为 `Unsettled`（`TRWhole.Read_whole`）；代理自产的内容不检查来源，声明是否属实是前提。消息的种类与终点只有在每个请求的消息逐条写出时才能确定（`TREach.Covered`），否则为证据不足；`SafeE`、`SafeW` 不包含这一区分，安全结论须引用 `TRWhole.Secure`。消息没有写明来源时，`Sourced` 不提供保证。首轮域的对应关系按执行状态为每个回答登记恰好一条最终响应，所以生命周期在那里总是成立，不说明代理不会重复提交。HTTP/2 只对接响应实例的结构，不判定归属来源。见 [`sd2-ii.md`](sd2-ii.md) 第九节、[`sd2-iii.md`](sd2-iii.md) 第十节、[`sd2-iv.md`](sd2-iv.md) 第十节与 [`sd2-v.md`](sd2-v.md) 第八、九节

- **承诺的依据 `TRJust.Justified3`、`TRJustOne.Justified1`（SD2-F34 至 F37）**：只检查消息完整这一类承诺，不检查连接复用与协议切换的依据；响应归属的依据与 HTTP/2、HTTP/3 上游见下一条。核心成立而没有依据，不是失步。

- **归属的依据 `TRWhose.Justified_o` 与统一条件 `TRSecure.Secure_b`（SD2-F38 至 F41）**：依据只问代理按自己的记录与归属规则能否说明响应属于谁；规则与服务端实际答复是否相符是另一项前提，HTTP/2 上已证（`TRWhoseKinds.true2`），HTTP/3 上要求两端读法一致（`TRWhoseKinds.true3`），HTTP/1.1 上没有一般证明。来源在给出响应时登记一次，中途更换内容来源不能表达。每个代理的各条上游使用同一版本。HTTP/1.1 的消息完成由 HF 的标准读取规则保证，换成实现的读取规则后须重新证明。用于实现时，依据须在实际作出决定的时刻检查（`TRWhose.Decided_o`），不能用较晚的登记时刻。没有任何实现已证明满足 `Secure_b`。`Secure_b` 用较早的事实提取，不属于 SD 2.0 冻结的保证，迁移之前不能单独引用它说明没有失步。

- **统一核心 `TRCommon.Core`（SD-2.0-VI）**：没有矛盾不等于证据足够，端到端归属另要求来历已知（`TRCommon.Known`）。完整代理上的结论以两端对响应边界一致、客户端没有丢弃内容为前提；标准执行不总满足前者（`TRBlindEx.blind_ends`）；已知的充分条件是 `TRStandard.ends_standard`，没有证明它必要。最终性条件只看同一条线。反向只得到每条连接的条件，以及 `GivenBack` 与 `FinalToo`，不得到下行的 `Living` 与 `Consistent`。`InStep` 或 `InStep2` 不成立不等于失步，来源未知是第三种结论。引用旧接口的 `Secure` 时必须同时满足 `TRAcross.Agreed` 与 `TRAcross.Fresh`，否则有反例（`TRActualEx.borrowed_secure`）。`TRActual.InStep` 没有完整的判定算法；它的反向结论要求来历已知，客户端丢弃过内容的执行仍无确定结论。代理的来源声明是可信前提，虚假声明不能由执行发现（`TRTrust.unlabel_step`）。HTTP/2 实例只覆盖一条下游连接、一个代理与 HTTP/1.1 上游，不含 HTTP/2 上游、CONNECT 隧道与服务端推送；上行条件是前提，没有证明标准执行总满足；END_STREAM 之前写出的第二个最终字段段不会被报告。HTTP/3 实例的范围相同，另以 QUIC 的逐流按序交付为契约，以两端读法一致为端到端归属的前提；过早宣告完整要到发送方下一次结束、重置或继续写出时才由核心识别；字段内容不同而不影响消息切分时，核心不报告。同一代理的上游混用版本时，只有以代理记录为前提的结论，没有完整代理执行；九种组合的正反执行只用一条上游连接（SD-2.0-IX）。见 [`sd2-vi.md`](sd2-vi.md) 第八节、[`sd2-vi-2.md`](sd2-vi-2.md) 第十一节、[`sd2-vii.md`](sd2-vii.md) 第七、八节、[`sd2-viii.md`](sd2-viii.md) 第八节与 [`sd2-ix.md`](sd2-ix.md) 第八节。

<!-- entry architecture-relations 7357 -->
| RT 的执行 → 抽象事务机（SD-TR）→ HCC-X 的对照 | 已证：抽象机拒绝当且仅当响应错误归属（`TRRun.walk_exactly`）；HCC-X v0.1 与 v0.2 两跳层的 Safe 蕴含 SD-TR 的 Safe（`TRHcc.v01_safe_sound`、`TRHcc.v2_safe_sound`），反向不成立（`TRHcc.gaps_closed`） | `theories/TRMach.v`、`theories/TRRun.v`、`theories/TRHcc.v` | 单代理、两跳、一对一转发；抽象机的定义不含 HCC-X 的冲突或裁决 |
| RT 的执行 → 归属与边界的八位组系统（SD-TR） | 已证：每个执行都对应一次如实登记的执行（`TRReal.real_run`）；`Judge` 接受当且仅当没有响应错误归属（`TRReal.real_judge`） | `theories/TRGround.v`、`theories/TRBound.v`、`theories/TRReal.v` | 源站读完请求才作答，边界总是读对 |
| HF 的连接执行 → 响应结束的参考判定（SD-TR） | 已证：每个宣告的结束在宣告时都有依据（`TREnd.run_grounded`） | `theories/TREnd.v`、`theories/TREndEx.v` | HTTP/1.1 单条连接；不判断内容是否完整交付 |
| RT 的执行 → 联合历史 → HCC-X v0.2 的裁决（SD-TR） | 已证：每个执行都有联合历史（`TRJointRun.walk_joint`）；v0.2 的冲突恰好是没有合法联合历史的执行（`TRJointHcc.conflicts_exact`） | `theories/TRJoint.v`、`theories/TRJointRun.v`、`theories/TRJointHcc.v` | 单代理、一条上游连接、一对一转发；域内代理不生成表示，不检验转换与长度规则 |
| 会自产表示的代理的执行 → 联合历史 → HCC-X v0.2 的裁决（SD-TR） | 已证：每个执行都有联合历史，边界与响应结束总是正确（`TRMake.realizes_real`、`TRMake.always_bound`、`TRMake.always_grounded`）；v0.2 的冲突恰好是归属错、读者被误导或长度冲突（`TRMakeObs.fconf_is`），一般不等于联合参考机的拒绝，同编码自产且不沿用旧长度时相等（`TRMakeJudge.conflicts_exact_made`） | `theories/TRMake.v`、`theories/TRMakeObs.v`、`theories/TRMakeJudge.v`、`theories/TRMakeEx.v`、`theories/TRMakeDark.v` | 单代理、一条上游连接、响应读完再作答；操作登记属实 |
| 联合参考规约 `Good` ⇄ Desync 核心与内容完整性（SD-TR） | 已证：`Sync` 与 `Integrity` 合起来，等于 `Good` 加上事务关闭、协议切换、`TransactionLink` 与授权（`TRSync.sync_good`）；两个两跳域内 `Good` 蕴含核心（`TRSyncMake.good_in_step`、`TRSyncRun.run_sync_good`）；v0.2 的冲突包含所有 Desync（`TRSyncMake.desync_conflict`），首轮域内恰好相等（`TRSyncRun.conflicts_desync`） | `theories/TRSync.v`、`theories/TRSyncMake.v`、`theories/TRSyncRun.v`、`theories/TRSyncEx.v`、`theories/TRInteg.v`、`theories/TRIntegMake.v` | 单条上游连接，HTTP/1.1，只登记响应的转换 |
| Desync 核心 `Sync` ⇄ `Sync2` ⇄ 列出的七类失步事实（SD-TR） | 已证：两种定义对任意实际历史的精确差别（`TRWhen.sync_two`）；`Sync2` 与七类事实互补（`TRFacts.step_exactly`）；自产表示域上两者判定相同（`TRWhenMake.make_two`），首轮域上只差不重复交付（`TRWhenRun.run_two`） | `theories/TRWhen.v`、`theories/TRFacts.v`、`theories/TRWhenMake.v`、`theories/TRWhenRun.v` | 单代理，HTTP/1.1；必要性要求代理的登记自洽，且已开始的回答含有所登记响应的八位组；五类事实与核心共用谓词 |
| HCC-X v0.2 的观察 → 派生的三类冲突（SD-TR） | 已证：按原 `Sync`，失步一类恰好是 Desync（`TRKinds.desync_exact`、`TRKinds.first_exact`）；自产表示域上对 `Sync2` 也成立；完整性一类蕴含内容错误（`TRKinds.integrity_sound`）；Viol 与 Gap 至少属于一类，Safe 不属于任何一类（`TRKinds.classes_there`） | `theories/TRKinds.v` | 两个两跳域，观察完整；首轮域上对 `Sync2` 见 `TRAgree.conflicts_desync2`；v0.2 的定义不变 |
| `Sync2`（按登记）⇄ `Core`（按八位组）（SD-2.0-I） | 已证：`Sync2` 蕴含 `Core`（`TRCore.sync2_core`），登记自洽时反向成立（`TRCore.core_sync2`）；两个执行域上判定相同（`TRAgree.run_core`、`TRAgree.make_core`）；`Core` 与七类失步事实的关系不要求登记自洽（`TRCore.core_facts`） | `theories/TRCore.v`、`theories/TRAgree.v` | 单代理，HTTP/1.1；`Core` 为 SD 2.0 主候选，`Sync2` 保留作对照 |
| `Core`（按八位组）⇄ `Core2`（按响应实例与生命周期）（SD-2.0-II） | 已证：`Core` 加上生命周期与来源条件蕴含 `Core2`（`TRDown.core_core2`），`Core2` 加上不重复交付与种类相同蕴含 `Core`（`TRDown.core2_core`）；两个执行域都能决定 `Core2`（`TRDecide.first_determined`、`TRDecide.made_determined`） | `theories/TRDown.v`、`theories/TRDecide.v` | 单代理，HTTP/1.1；历史须登记下游提交；两个域都预先排除了重复提交（`TRAudit.first_presumes`、`TRAudit.made_presumes`） |
| 记录下游提交的执行 → 历史 → `Core2` 与客户端归档（SD-2.0-III） | 已证：历史由步骤读出且总是存在（`TRServe.exec_happened`）；核心成立当且仅当上行正确且下行四项成立（`TRServe.serve_core`）；再加上归档一致，客户端归档的内容都由自己的请求生成（`TRReader.client_right`） | `theories/TRServe.v`、`theories/TRReader.v`、`theories/TRAudit.v` | 单代理，一条下游 HTTP/1.1 连接；上行系统与客户端读法是参数 |
| 任意读取规则的连接执行 `QARead.Run` → 联合历史（SD-2.0-IV） | 已证：不含跳过响应的执行与新系统的执行一一对应，事件相同（`TRLine.line_run`）；历史总是存在（`TRLine.line_happened`）；边界正确等价于源站读取的每一段都落在请求边界上（`TRLine.line_boundary`） | `theories/TRLine.v`、`theories/TRBoth.v` | 单条 HTTP/1.1 连接；规则须有进展（`TRLine.Orderly`）；历史没有跳过响应的动作 |
| 完整代理的组合执行 `QAPair.Pair` → 核心的事件形式 `SafeE`（SD-2.0-V） | 已证：每个执行都有逐事件的叙述，上行事件与下行八位组不变（`TRPairs.tells`、`TRPairs.tell_wire`、`TRPairs.tell_octets`）；`SafeE` 的充要条件（`TRPairs.whole_safe`）；违反不可撤销（`TRPairs.whole_stays`）；单条连接上 `SafeE` 与 `CoreN` 等价（`TRSame.safe_core`） | `theories/TRSafe.v`、`theories/TRSame.v`、`theories/TRPairs.v` | 一条下游、任意多条上游 HTTP/1.1 连接；不可撤销要求上行读取规则满足 `QABound.Solid`；仍在到达的响应没有来源 |
| HF-X 的 HTTP/1.1 连接与代理执行、HTTP/2 连接执行 → 统一核心 `TRCommon.Core`（SD-2.0-VI） | 已证：单条 HTTP/1.1 连接上的充要条件（`TRHop.hop_is`、`TRNumber.hop_safe`）；完整代理上现有条件加响应边界一致推出核心（`TRAcross.safe_core`），核心推出每条连接的条件（`TRAcross.core_wires`）；HTTP/2 执行都满足核心（`TRStreams.streams_core`） | `theories/TRCommon.v`、`theories/TRHop.v`、`theories/TRNumber.v`、`theories/TRStand.v`、`theories/TRAcross.v`、`theories/TRStreams.v` | HTTP/1.1 规则满足 `QABound.Solid`，代理上另要求 `TRStand.Stops`；HTTP/2 只有单条连接，不含归属来源 |
| HTTP/1.1 完整代理执行 ⇄ 统一核心与来历已知（SD-2.0-VI 整改） | 已证：`InStep` 等价于核心成立且 `Known`（`TRPublic.public_is`）；被转交的上行响应或能连到一个请求，或登记为没有请求（`TRLinked.linked_or_stray`） | `theories/TRActual.v`、`theories/TRLinked.v`、`theories/TROnePlace.v`、`theories/TRPublic.v` | 上行没有丢弃内容；读取规则满足 `QABound.Solid`，下行另满足 `TRStand.Stops` 与 `TROnePlace.Moves`；代理的来源声明属实 |
| HTTP/2 下游的完整代理执行 ⇄ 统一核心与来历已知（SD-2.0-VII） | 已证：`TRVia2.InStep2` 等价于核心成立且 `Known`（`TRVia2.via_is`），由与客户端版本无关的 `TRGate.gate_is` 得到；对读完的上行响应，`TRGate.CausedBy` 等价于 HF-X 的 `MadeFor`（`TRGate.made_caused`） | `theories/TRGate.v`、`theories/TRVia2.v` | 上游为 HTTP/1.1 且没有丢弃内容；代理的来源声明属实；不含 CONNECT 隧道 |
| HTTP/3 下游的完整代理执行 ⇄ 统一核心与来历已知（SD-2.0-VIII） | 已证：客户端连接的事实一致且 `TRVia3.InStep3`，等价于核心成立且 `Known`（`TRVia3.via3_is`），由 `TRGate.gate_is` 得到；两端读法一致时第一项恒成立（`TRConn3.conn3_core`） | `theories/TRConn3.v`、`theories/TRVia3.v` | 上游为 HTTP/1.1 且没有丢弃内容；QUIC 为传输契约；代理的来源声明属实；不含 CONNECT 隧道与推送 |
| HTTP/2 一个流的响应实例 → 下游提交（SD-2.0-II） | 已证：第 `j` 个实例是第 `j` 次提交，种类一致，生命周期总成立（`TRDownH2.answers_open`、`TRDownH2.stream_lives`） | `theories/TRDownH2.v` | 只对接实例身份；归属来源不由此得出 |

<!-- entry theorems-lines 3897 -->

## 事务精化候选 SD-TR

见 [`sd-tr-i.md`](sd-tr-i.md)、[`sd-tr-ii.md`](sd-tr-ii.md)、[`sd-tr-iii.md`](sd-tr-iii.md)、[`sd-tr-iv.md`](sd-tr-iv.md)、[`sd-tr-v.md`](sd-tr-v.md)、[`sd-tr-v-b.md`](sd-tr-v-b.md)、[`sd-tr-v-c.md`](sd-tr-v-c.md)、[`sd-tr-v-d.md`](sd-tr-v-d.md)、[`sd-tr-v-e.md`](sd-tr-v-e.md)、[`sd2-i.md`](sd2-i.md)、[`sd2-ii.md`](sd2-ii.md)、[`sd2-iii.md`](sd2-iii.md) 与 [`sd2-iv.md`](sd2-iv.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TRMach.never_mended` | 失步的提交前缀，续上任何提交仍失步 | 无 |
| `TRRun.walk_exactly`、`TRRun.wire_exactly` | 抽象机拒绝，当且仅当响应错误归属 | 任意可达执行的任意时刻，不要求代理正确；后者要求每个状态满足 `TRRun.sourced` |
| `TRSettle.settled_iff` | 已了结，当且仅当 `RTOver.Over` 成立且客户端开始的流都已到达代理 | 任意状态 |
| `TRSettle.near_enough` | 客户端与代理的记录足以裁决每次执行 | 每个请求至多转发一次 |
| `TRObs.safe_mono`、`TRObs.viol_mono` | 证据增加时已确定的裁决不反转 | 仍有相容执行 |
| `TREx.octets_gap` | 只看八位组时裁决为 Gap，且没有判定函数 | 具体执行 |
| `TRRow.all_needs`、`TRRow.inj_needs` | 建立正确归属至少要 n 条来源记录；有单射证据时 n − 1 条 | n ≥ 2 |
| `TRSource.last_row_safe` | 正确且已了结的执行，隐藏一条来源记录后仍判 Safe（观察充分性，不是判定程序） | 代理每条响应至多取用一次，其余来源正确，执行正确且已了结 |
| `TRHcc.v01_safe_sound`、`TRHcc.v2_safe_sound` | HCC-X 判 Safe 时，所有同样观察的执行都正确且已了结 | 不要求代理正确；代理的回答都是最终响应 |
| `TRHcc.assoc_exactly` | HCC-X 关联冲突成立，当且仅当错误归属的回答已写完 | 任意执行 |
| `TRHcc.gaps_closed` | 四次执行在 HCC-X v0.1 与 v0.2 两跳层为 Gap，在 SD-TR 为 Safe | 具体执行 |
| `TRHcc.no_reading`、`TRHcc.begun_decides` | HCC-X 的执行观察不能判断 `OK`；加上已开始回答的来源后可以 | 前者为具体执行，后者为任意执行 |
| `TRHcc.row_implied` | HCC-X 要求的一条来源记录可由其他证据推出 | 具体执行，代理每条响应至多取用一次 |
| `TRV02.v02_exactly` | v0.2 两跳层判 Safe，当且仅当已了结且没有 `RTOver` 的四类原因 | 代理正确 |
| `TRV02.short_of_evidence`、`TRV02.evidence_there` | 四次旧 Gap 执行中，两次缺少证据，两次证据已足够 | 具体执行 |
| `TRV02.told_safe` | 满足 `TRV02.Told` 的 v0.2 观察判 Safe | 首轮域 |
| `TRJudge.ready_safe`、`TRJudge.ready_alone` | 只凭观察即可省略一条来源记录；代理的取用规则不能省 | 前者要求代理每条响应至多取用一次；后者为具体执行 |
| `TREarly.same_as_before` | 接受提前答复的事务机与 `TRMach` 裁决相同 | 首轮域的任意执行 |
| `TREarly.octet_one`、`TREarly.rest_unread`、`TREarly.next_waits` | 每个八位组至多属于一个请求；未读部分不能作为新请求的起点；再开始一个请求前先前的必须读完 | 被接受的任意历史，连接可复用 |
| `TREarly.only_place`、`TREarly.placed_right` | 其余事实自洽时，唯一可能的错误是回答放错交换；获准的回答回到自己的请求 | 任意历史 |
| `TRGround.led_sound`、`TRGround.right_sound` | `EOK` 保证源站开始处理的是正确的请求；再要求作答时没有读过请求结尾，响应就只由本交换的内容生成 | 连接可复用；网关的登记属实 |
| `TRGround.right_exactly` | 补一项记录后的候选 `TRGround.Judge` 与独立定义的归属正确等价 | 同上；其余事实自洽；每个交换在一条连接上至多一个请求；已开始的回答含有所选响应的内容 |
| `TRGround.ground_runs` | 源站读过请求结尾并提前作答时，`EOK` 接受，归属却不正确 | 具体执行 |
| `TRGround.false_records` | 网关把复制的内容登记为自产或替换时，事务机不能发现 | 具体执行 |
| `TRConsume.intact_right`、`TRConsume.later_apart` | 请求消费完整蕴含响应归属正确；反向不成立，作答之后的越界消费是独立的边界错误 | 前者要求 `EOK` 成立且网关的登记属实；后者为具体执行 |
| `TRConsume.sets_start`、`TRConsume.sets_short` | 只用集合包含表述时缺少起点；补上后与 `TRConsume.Intact` 等价 | 前者要求每个交换在一条连接上至多一个请求；后者为具体执行 |
| `TRConsume.rest_open`、`TRConsume.rest_sealed` | 请求有剩余时，无需任何新写入，剩余部分就可能被当作新请求；源站不再消费才能排除 | `TRGround` 系统的任意执行 |
| `TRBound.bound_exactly` | 统一的请求边界条件 `TRBound.BoundaryOK` 与独立定义的请求解释错误恰好互补 | `TRGround` 系统的任意执行，不要求登记属实 |
| `TRBound.later_misread`、`TRBound.bound_alone` | 响应归属与请求边界互不蕴含 | 具体执行 |
| `TRPlace.choice_sound`、`TRPlace.choice_strict` | 在选定时登记交付，所得判定蕴含 `Judge`；反向不成立 | 前者要求登记属实；后者为具体执行 |
| `TRReal.real_run`、`TRReal.real_bound` | `RTSys` 的每个执行都对应一次如实登记的执行，且请求边界正确 | 任意可达执行的任意时刻，不要求网关正确 |
| `TRReal.real_judge`、`TRReal.real_right` | `RTSys` 上 `Judge` 接受，当且仅当没有响应错误归属；归属正确同样如此 | 同上；后者另要求每个交换至多转发一次 |
| `TRBegun.mis_exactly`、`TRBegun.done_settled` | HCC-X 新观察的归属冲突与 `OK` 的否定等价；其了结条件蕴含 `Settled` | 首轮域；后者另要求网关的回答都是最终响应 |
| `TRVerdict.verdict_sound`、`TRVerdict.verdict_right` | HCC-X 新观察的 Safe 与 Viol 可靠；网关正确时，Safe 当且仅当已了结 | 首轮域；Viol 与后者要求响应不带三个特定字段 |
| `TRLate.joint_short` | `Judge` 与 `BoundaryOK` 合起来等价于 `EOK` 与 `Within` | 登记属实 |
| `TRLate.late_step`、`TRLate.bound_not_late` | 宣告结束后又计入内容只由一种动作产生；`BoundaryOK` 排除它 | `TRGround` 系统的任意执行 |
| `TRJoin.join_least`、`TRJoin.lossless_local` | 逐组检查所能达到的最严判定；它等于整体关系，当且仅当整体关系是各组条件的合取 | 无 |
| `TRJoin.key_lossless`、`TRJoin.key_reach` | 各组共用一个能决定结果的键时，逐组检查无损 | 各组都含键且覆盖所有字段；后者只要求在可达域上决定 |
| `TRJoin.pairs_not_enough`、`TRJoin.pairs_no_check` | 三个字段两两联合检查仍会漏掉错误，任何两两检查都不能补救 | 具体关系 |
| `TRRep.get_joint`、`TRRep.relay_exact`、`TRRep.checks_exact` | HCC-X 对编码与长度的检查恰好等于两者描述同一份表示 | 依次为：有内容且上游长度相符或没有；HEAD 沿用上游；HEAD 同编码自产并写出新长度 |
| `TRRep.length_no_judge`、`TRRep.joint_exact` | 只登记长度时没有判定器；同时登记编码与长度即可精确判定 | 前者由规则允许的具体结果得出，不是找到的执行 |
| `TRRep.old_length`、`TRRep.kept_length` | 编码相同的自产表示沿用不符的旧长度，现有检查仍通过；要求保留的长度与已有登记一致后，检查精确 | 前者为规则允许的具体结果，不是找到的执行；后者要求编码相同 |
| `TREnd.bad_stays`、`TREnd.end_stays` | 没有依据的结束宣告在任何后续中仍是错误；已有的依据不会丢失 | 任意事件序列 |
| `TREnd.marks_free`、`TREnd.end_one` | 判定不使用读方自己的读完标记；结束位置与是否最终响应唯一 | 后者要求正常结束之后不再有内容到达 |
| `TREnd.run_grounded`、`TREnd.run_no_bad` | 执行中宣告的每个结束都有依据 | HF 单条 HTTP/1.1 连接的任意执行 |
| `TREndEx.cut_short_right`、`TREndEx.early_bad` | 截断的响应分界正确而内容没有交付；关闭之前的宣告是错误，之后关闭也不能补救 | 具体执行；后者为具体历史及其任意后续 |
| `TRJoint.machine_exactly` | 联合参考机接受，当且仅当是实际历史且四个条件都成立 | 任意联合历史 |
| `TRJoint.error_stays`、`TRJoint.joint_error_stays` | 违反任一条件的历史没有合法的后续；没有合法历史的观察，增长后仍没有 | 后者要求观察逐步增长 |
| `TRJoint.conserves` | 每个如实登记的八位组执行都有联合历史，边界与归属的裁决不变 | `TRGround` 系统 |
| `TRJoint.one_look` | 存在合法历史与所有历史都合法一致 | 相同观察的历史裁决相同 |
| `TRJointEx.apart_not_joint` | 每个条件各有历史满足，却没有一条历史同时满足 | 具体观察 |
| `TRJointEx.end_not_seen`、`TRJointEx.run_ends` | HCC-X 的响应投影不能判定结束是否有依据；连接是 HF 执行时总有依据 | 前者为具体历史，不是可达执行 |
| `TRJointEx.coding_unseen`、`TRJointEx.both_seen` | 自产表示只登记长度时，合法与不合法的历史看起来相同；同时登记编码后，编码与长度的裁决相同 | 前者为具体历史，不是可达执行 |
| `TRJointEx.length_let_pass` | 沿用不符的旧长度时，登记相同的历史全都不合法，现有规则仍通过 | 具体历史，不是可达执行 |
| `TRConv.convr_told`、`TRConv.unknown_convr` | HCC-X 的响应转换冲突成立，当且仅当读者被误导或上游响应未知；后者未必有错误 | 前者要求上游响应没有请求目标；后者为具体观察 |
| `TRJointRun.walk_joint` | 两跳系统的每个执行都有联合历史，其转换都忠实 | 任意可达执行的任意时刻，不要求代理正确 |
| `TRJointHcc.safe_joint`、`TRJointHcc.viol_joint` | v0.2 判 Safe 的执行已了结且联合历史都合法；判 Viol 的执行有错误归属，其余条件都正确 | 首轮域，代理的回答都是最终响应 |
| `TRJointHcc.assoc_error` | HCC-X 关联冲突成立时，有响应内容给了别的请求 | 同上 |
| `TRMake.good_is`、`TRMake.one_verdict` | 执行的联合历史合法，当且仅当每个回答都给对了请求且转换忠实；同一执行的历史裁决相同 | 含 HEAD 与自产表示的两跳域，不要求代理正确 |
| `TRMake.right_maker`、`TRMakeEx.careful_right` | 转换策略正确的代理，所有执行的转换都忠实 | 前者对任意策略；后者为具体的编辑策略 |
| `TRMakeObs.fconf_is`、`TRMakeObs.fsafe_is` | v0.2 的冲突恰为归属错、读者被误导或长度冲突；Safe 恰为已了结且三者都没有 | 同域；后者要求请求目标都已知 |
| `TRMakeJudge.conflicts_exact_made`、`TRMakeJudge.safe_good` | v0.2 的冲突恰好是没有合法联合历史的执行；判 Safe 的执行合法 | 自产表示不改编码、不改内容、不沿用不符的旧长度；转发时长度保留或删除；写出的内容就是登记的内容；HEAD 响应没有内容 |
| `TRMakeJudge.refused_good` | 被 v0.2 拒绝的合法执行，都有一次改了内容或编码的自产 | 同域 |
| `TRMakeJudge.escapes_head` | HEAD 自产表示通过 v0.2 而不忠实，当且仅当编码与写出的不符，或沿用了不符的旧长度 | 单次转换；编码字段不是源站连接专用的 |
| `TRMakeEx.old_length_reached` | 可达执行沿用旧长度，v0.2 判 Safe，它的历史都只有转换错误 | 具体执行 |
| `TRMakeEx.errors_apart` | 归属错误与转换错误可以单独出现，也可以同时出现 | 具体执行 |
| `TRMakeEx.same_seen`、`TRMakeEx.no_final_judge` | 两个可达执行观察相同，一个合法一个不合法；没有只看最终观察的判定器 | 具体执行 |
| `TRMakeEx.recoding_refused` | 正确的重新编码可达，联合参考机接受，v0.2 判 Viol | 具体执行，HEAD 与 GET |
| `TRMakeEx.stray_passes`、`TRMakeRev.length_added` | 联合参考机的遗漏与误拒：接受与所选响应无关的自产内容；拒绝为转发内容补上正确长度 | 前者为可达执行；后者为单次转换，不是域内的执行 |
| `TRMakeRev.good'_prefix`、`TRMakeRev.revised_apart` | 修订候选仍满足错误不可修复；它接受正确的重新编码，拒绝无关内容 | 候选，尚未采用；后者为具体执行 |
| `TRMakeRev.allowed_exact`、`TRMakeRev.allowed_blind` | 编码与长度一起登记后，单次转换的规则与忠实等价；有内容时仍须内容与登记的表示相同 | 前者要求写出的内容就是登记的内容 |
| `TRMakeDark.false_violation` | 同一个合法执行，记录完整时 v0.2 判 Safe，缺少上游响应的记录时判 Viol | 具体执行 |
| `TRMakeDark.safe_kept`、`TRMakeDark.viol_split` | 把上游响应未知改判为证据不足：Safe 不变，离开 Viol 的都成为 Gap | 候选，尚未采用；上游响应不含推送的请求 |
| `TRSync.faithful_split`、`TRSync.sync_good` | 一次转换忠实，恰好是响应种类不变、告诉的内容不变、描述如实；核心加完整性等于原参考规约再加四项 | 任意历史 |
| `TRSync.substitution`、`TRSync.content_free` | 只替换操作、状态码、字段、内容或 Trailer，Desync 判定不变 | 连接上的事件、归属、所用响应与响应种类不变 |
| `TRSync.sync_prefix`、`TRSync.desync_stays` | 失步的历史没有一致的后续 | 实际历史 |
| `TRSyncMake.sync_is` | 历史一致，当且仅当每个回答都给对了请求，且响应种类不变 | 含 HEAD 与自产表示的两跳域，不要求代理正确 |
| `TRSyncMake.desync_conflict`、`TRSyncMake.safe_in_step` | 每个 Desync 都是 v0.2 的冲突；判 Safe 的执行已了结且没有 Desync | 同域；后者要求请求目标都已知 |
| `TRSyncMake.assoc_core` | v0.2 的关联冲突恰好是 Desync，上游响应未知时也成立 | 同域，代理保持响应种类 |
| `TRSyncMake.same_routes` | 请求、源站、代理都不同的两个执行，只要发送次序与归属相同，判定就相同 | 同域 |
| `TRSyncMake.final_judge` | 最终观察足以裁决是否一致 | 同域，源站只给最终响应；不是算法 |
| `TRSyncRun.conflicts_desync`、`TRSyncRun.safe_desync` | v0.2 的冲突恰好是 Desync；判 Safe 的执行已了结且没有 Desync | 首轮两跳域 |
| `TRSyncEx.same_octets_apart`、`TRSyncEx.made_or_taken` | 字节相同，归属不同：一个没有 Desync，一个是 Desync | 具体可达执行 |
| `TRSyncEx.status_roles`、`TRSyncEx.method_roles`、`TRSyncEx.length_roles` | 同一元素可以只影响内容，也可以改变结尾或状态 | 第一项为可达执行，后两项为具体字节 |
| `TRSyncEx.order_disputed` | 源站颠倒次序作答：原参考规约接受，核心定义拒绝 | 具体历史，不是可达执行 |
| `TRInteg.fit_machine`、`TRInteg.allfit_kinds` | 内容完整性层可以逐步检查；它与核心的衔接 | 转换来源的关系由外部给出 |
| `TRIntegMake.head_two`、`TRIntegMake.enough` | 同一条 HEAD 响应对一个资源正确，对另一个错误；同时登记编码、长度与授权即可裁决单次转换 | 前者为具体执行；后者要求写出的内容就是登记的内容 |
| `TRApart.boundary_alone`、`TRApart.attribution_alone`、`TRApart.link_alone`、`TRApart.state_alone`、`TRApart.switch_alone`、`TRApart.end_alone` | 原 `Sync` 的每个分量都有只违反它的历史；`Sync2` 的七个分量见 `TRSeven.seven_independent` | 具体历史，不是可达执行 |
| `TRApart.closes_free` | 响应种类不变时，最终响应之后不再有别的响应自动成立 | 实际历史 |
| `TRWhen.crossing_stays`、`TRWhen.crossing_catches` | 源站颠倒次序作答在代理读到时即可识别，不可修复；无论怎样交付，原 `Sync` 也拒绝 | 实际历史 |
| `TRWhen.sync_two`、`TRWhen.link_from_hop` | 核心定义 `TRWhen.Sync2` 与原 `TRSync.Sync` 的精确差别；单跳对应与归属合起来推出事务对应 | 实际历史 |
| `TRFacts.step_enough`、`TRFacts.step_needed` | `Sync2` 接受的历史没有列出的七类事实；没有这些事实的历史都被接受 | 五类与核心共用谓词；前者无条件，后者要求登记自洽，且已开始的回答含有所登记响应的八位组 |
| `TRWhenMake.make_two`、`TRWhenRun.run_two` | 自产表示域上 `Sync2` 与原 `Sync` 判定相同；首轮域上它等于原 `Sync` 加上不重复交付 | 任意可达执行，不要求代理正确 |
| `TRWhenEx.unseen_yet`、`TRWhenEx.unsent_apart`、`TRWhenEx.parts_and_twice` | 原 `Sync` 不识别未交付的乱序，拒绝从未写出的错误选择，接受完整的重复交付 | 具体历史，不是可达执行 |
| `TRKinds.desync_exact`、`TRKinds.integrity_sound`、`TRKinds.classes_there` | v0.2 的派生分类：失步一类恰好是 Desync，完整性一类蕴含内容错误，每个 Viol 与 Gap 都有归类 | 含 HEAD 与自产表示的两跳域，不要求代理正确；第一项要求上游响应已登记，上游记录缺失时只有可靠性 |
| `TRKinds.recoding_open`、`TRKinds.gap_undecided` | 正确的重新编码只列为证据不足；同一观察可来自一个正确和一个错误的执行 | 具体可达执行 |
| `TRSeven.seven_independent`、`TRSeven.not_implied` | `Sync2` 的每个分量都有只违反它的实际历史，不能由其余六个推出 | 具体历史，不是可达执行 |
| `TRCore.sync2_core`、`TRCore.core_sync2`、`TRCore.core_facts` | 按登记与按八位组两种核心的关系；后者恰好排除七类失步事实，并要求读入与自产回答各出自自己的请求 | 反向要求登记能衔接，且已开始的回答含有所登记响应的八位组 |
| `TRCore.hop_linked_right` | 请求边界正确、登记自洽、单跳不错配时，读入的每个八位组都是为对应请求写出的 | 实际历史 |
| `TRSeven.whole_is_less`、`TRSeven.some_again` | 整条响应的重复提交严格弱于八位组的重复；不绑定完整区间时两者等价 | 实际历史；下游的消息分界没有登记 |
| `TRSeven.own_core`、`TRSeven.unasked_kept` | 只有登记出错的历史被 `Sync2` 拒绝而被 `Core` 接受；没有请求的响应只由登记检查或 `HopRight` 拒绝 | 具体历史，不是可达执行 |
| `TRCut.core_cut`、`TRCut.system_right`、`TRCut.cut_reached` | 源站任意取长度：核心接受当且仅当已取的长度都对；每个错误的长度都可达 | 一条连接，无代理交付；对 `Core` 陈述 |
| `TRCutEnd.core_end`、`TRCutEnd.end_reached`、`TRCutEnd.sound_core` | 客户端按任意规则宣告响应结束：核心拒绝当且仅当宣告的不是一条完整的最终响应 | 一个请求，一条连接；对 `Core` 陈述 |
| `TRLevel.run_level`、`TRLevel.other_level` | HF 有序执行没有不一致的协议切换；客户端取错模式时恰好被拒绝 | 有序执行，不含提前作出最终响应 |
| `TRAgree.conflicts_desync2`、`TRAgree.make_desync` | 首轮域上 v0.2 的冲突恰好是 `Sync2` 意义下的失步；自产表示域上三种核心的失步相同 | 两个两跳域，前者要求观察完整 |
| `TRAgree.joined_once`、`TRAgree.joined_twice` | 首轮域上同一次执行既有不重复交付的历史，写出过上游八位组时也有重复的历史 | 首轮两跳域 |
| `TRDownEx.eight_lone` | 候选核心 `Core2` 的每个分量都有只违反它的实际历史 | 具体历史，不是可达执行 |
| `TRDown.one_final`、`TRDown.nothing_after`、`TRDown.interim_free` | 一个事务至多开始一条最终响应；结束后不再有内容或提交；中间响应不消耗最终响应 | 满足 `Living` 的历史 |
| `TRDown.named_enough` | 八位组归属与取材对应由 `HopRight` 与 `Sourced` 推出 | 每条消息都写明代理所用的响应 |
| `TRDownEx.same_octets_two_ways`、`TRDownEx.hint_kept`、`TRDownEx.interim_as_final`、`TRDownEx.misplaced_refused` | 内容重复与重复响应分开；先中间后最终被接受；中间响应当作最终响应、归入别的事务都被拒绝 | 具体历史，不是可达执行 |
| `TRDecide.determined_one`、`TRDecide.open_no_answer` | 执行决定核心时，一条合法历史即足够；否则不能排除不合法的历史 | 每个执行至少有一条历史 |
| `TRDecide.first_open`、`TRDecide.first_determined`、`TRDecide.made_determined` | 首轮域不能决定 `Sync2` 与 `Core`，两个域都能决定 `Core2` | 首项要求归属正确且写出过上游八位组；后两项要求下游提交按执行状态登记 |
| `TRDecide.first_desync2`、`TRDecide.made_old`、`TRDecide.silent_core2` | v0.2 的冲突恰好是没有满足 `Core2` 的历史；自产表示域上与 `Core` 只差响应种类；没有下游交付时两者相同 | 依次为首轮域、自产表示域、任意无下游交付的历史 |
| `TRDownH2.answers_open`、`TRDownH2.one_final_inst`、`TRDownH2.src_free` | HTTP/2 流上第 `j` 个响应实例是第 `j` 次提交；至多一个最终实例；生命周期不依赖登记的来源 | HTTP/2 的任意记录；不涉及归属来源 |
| `TRFree.core2_free`、`TRFree.one_response`、`TRFree.mute_core` | 去掉登记限制后，原有历史上的核心不变；原有历史对每个请求只用一条响应；不写明来源时核心是其余七项 | 依次为：代理登记自洽的历史；同前；任意历史 |
| `TRServe.serve_core`、`TRServe.commits_kept`、`TRServeStay.serve_stays` | 核心在执行上的充要条件；历史保留全部提交；违反不可修复 | 上行历史都是实际历史且不含下游写出；末项要求写明来源的消息在那条响应读入之后开始 |
| `TRReader.agree_iff`、`TRReader.second_final`、`TRReader.agree_lives` | 客户端归档与写方一致的充要条件；读到第二条最终响应时归档一致性必然不成立；全部读完且一致时每个事务按生命周期前进 | 一条连接，逐条写出；末项要求没有放弃或离开 HTTP |
| `TRReader.client_right`、`TRReader.foreign_exact` | 核心加上归档一致，客户端不会归入别的请求生成的内容；只有核心时，唯一可能的错误是写给一个请求而归到另一个 | 前者同上；后者只要求核心成立 |
| `TRServeEx.surplus_unseen`、`TRServeEx.gave_up_unseen`、`TRServeEx.order_unseen`、`TRServeEx.tale_blind` | 满足 `Core2` 而客户端归错请求的三类执行；第一类与正常执行的历史相同 | 构造的执行，上行历史是给定的 |
| `TRServeEx.each_fine`、`TRServeEx.kind_unseen` | 100 与 200 各有来源地转发被接受；不写明来源时，中间响应当作最终响应只能由客户端看出 | 同上 |
| `TRAudit.first_presumes`、`TRAudit.first_unkept`、`TRAudit.made_presumes` | 首轮域的对应关系与自产表示域的步骤规则各自预设了生命周期 | 第二项要求归属正确 |
| `TRAudit.cut_serve` | 请求边界、归属、来源、生命周期都可能出错的系统上，核心成立当且仅当都没有出错 | 接在 `TRCut` 上，源站的响应完整且为最终响应 |
| `TRStory.down_stays`、`TRStory.down_can`、`TRStory.down_settled` | `DownConsistent` 不可修复；`Down` 不成立当且仅当没有后续能使两端一致；没有打开的消息时等价于 `Agree` | 首项任意扩展历史；后两项要求逐条写出的执行 |
| `TRStory.first_wrong`、`TRStory.second_final_at` | 指出第一条归错的响应与错在哪里；此前都正确时，第二条最终响应被归到更后面的请求 | 逐条写出的执行 |
| `TRBoth.both_right`、`TRBoth.both_core`、`TRBoth.both_stays`、`TRBoth.up_silent` | `CoreD` 排除客户端的错误归属；它的六项充要条件；不可修复；上行步骤不影响 `DownConsistent` | 一条下游连接；`both_stays` 要求写明来源的消息在那条响应读入之后开始 |
| `TRLine.line_run`、`TRLine.line_happened`、`TRLine.line_boundary` | 任意读取规则的连接执行都有联合历史；边界正确的事件条件 | 规则满足 `TRLine.Orderly`；执行不含 `XcSkip`、`XcExtra` |
| `TRStoryEx.overlap_fine`、`TRStoryEx.mixed_caught`、`TRStoryEx.two_wrongs`、`TRBoth.four_ways` | 不逐条写出时可对可错，归错仍被识别；两个错误可以抵消而判定仍不成立；上下游各自对错的四种情形 | 构造的执行 |
| `TRMend.drop_verdict`、`TRMend.drop_core`、`TRMend.mend_stays`、`TRMend.new_right` | 完整写出后，放弃与关闭的判定相同；修订后的核心不可撤销，排除错误归属 | `drop_core` 要求打开的是最终响应 |
| `TREach.covered_told`、`TREach.each_stays`、`TREach.serial_each` | 每个请求的消息逐条写出时，归档的每条响应都有定论；不可撤销；整条连接逐条写出时不增加要求 | 不满足 `Covered` 时为证据不足 |
| `TRBook.book_boundary`、`TRBook.book_hop`、`TREnds.level_exact`、`TREnds.run_grounded` | 上行四项的事件条件，其中响应结束恒成立 | 前两项在 `TRLine` 有历史的执行上 |
| `TRSafe.safe_right`、`TRSafe.safe_stays`、`TRSame.safe_core` | 事件形式的核心：充分、不可撤销，单条连接上与 `CoreN` 等价 | 等价要求执行不含跳过的响应 |
| `TRPairs.whole_safe`、`TRPairs.whole_right`、`TRPairs.whole_boundary`、`TRPairs.wholly_stays` | 完整代理执行上的充要条件、端到端归属、与 `TRJoint.Boundary` 的联系、不可撤销 | 任意代理程序；后两条要求规则满足 `QABound.Solid` |
| `TRForward.forwarded`、`TRForward.cut_through`、`TRPairsEx.cross_seen` | 实际转发时上下游错误的组合；每条连接都正确而代理还错响应 | 构造的抽象执行 |
| `TRFace.face_safe`、`TRFace.face_secure`、`TRFace.face_three`、`TRFace.face_stays` | 完整代理上三种结论的充要条件、互斥与前缀性质 | 任意代理程序；读取规则满足 `QABound.Solid` |
| `TRFace.face_right`、`TRFace.face_boundary` | `Secure` 时逐个八位组的端到端归属，按编号对应；与 `TRJoint.Boundary` 的联系 | 一条下游、任意多条上游 HTTP/1.1 连接；代理如实声明响应由什么制成 |
| `TRCommon.core_common`、`TRCommon.conflict_stays`、`TRCommon.core_through` | 线上的声明互不矛盾等价于有同一套消息（只对应边界一项）；矛盾不可修复；任意多个代理上的端到端归属 | 与版本无关；末项要求来历已知 |
| `TRCommon.hops_core`、`TRCommon.core_hops` | 逐条连接的核心加两项跨连接条件，与整体核心互推 | 各条连接可以是不同版本；后者要求单条连接的事实不含制作关系 |
| `TRHop.hop_is`、`TRNumber.hop_safe`、`TRNumber.same_number` | HTTP/1.1 单条连接上统一核心的充要条件；两端计数何时相同 | 规则满足 `QABound.Solid`；后两项要求没有丢弃内容，末项另要求响应边界一致 |
| `TRStand.stand_one`、`TRAcross.safe_core`、`TRAcross.core_wires` | 代理的每个编号只对应一个位置；完整代理执行与统一核心的对接 | 见 `sd2-vi.md` 第七节 |
| `TROrigin.Origin`、`TROrigin.caused_one`、`TROrigin.old_back` | 代理自己与客户端请求是不同的来源；一条响应至多一个来源；旧编号接口的适用条件 | `old_back` 要求响应都已读完，且 `own` 不等于任何所用编号 |
| `TRActual.fair_core`、`TRFound.fair_is` | 归属正确推出没有事实失步，不要求读完；在明确的条件下两者等价 | 等价另要求上行没有丢弃内容，且满足 `TRFound.Placed` |
| `TRActual.seen_actual`、`TRActual.secure_actual` | 观察到的失步属实；`Secure` 推出没有事实失步 | 后者要求响应边界一致、没有丢弃内容，且满足 `TRAcross.Fresh` |
| `TRCause.fair_right`、`TRCause.fair_not_wrong`、`TRCause.wrong_actual` | 端到端归属的因果形式；独立定义的错误归属不出现在 `Fair` 的执行中，并且必为事实失步 | 没有丢弃内容；`wrong_actual` 另要求 `TRFound.Placed` |
| `TRObserve.blind_unsettled`、`TRObserve.blind_judge`、`TRObserve.whole_settled` | 观察相同而结论不同时必为证据不足，任何判定器都无法改变；完整执行可见时没有证据不足 | 任意执行集合与观察方式 |
| `TRActualEx.early_wrong`、`TRActualEx.early_actual`、`TRActualEx.prompt_fair` | 未读完即转发：转错是错误归属且失步，转对则安全 | 构造的执行 |
| `TRActualEx.borrowed_secure`、`TRActualEx.borrowed_wrong`、`TRActualEx.borrowed_actual` | `own` 与客户端编号相同时，错误归属的执行得到 `Secure` | 构造的执行，`own = 0` |
| `TRStreams.streams_core`、`TRStreams.early_fine`、`TRStreams.dropped_answer` | HTTP/2 执行满足统一核心，含完整响应后的重置；客户端丢弃该响应则不满足 | 单条 HTTP/2 连接；检验，不是实例 |
| `TREndsEx.three_hold`、`TREndsEx.ends_differ`、`TREndsEx.core_sees` | 请求边界、归属、协议状态都成立，而响应边界不一致 | 构造的执行，请求读取规则被替换 |
| `TRPublic.public_is`、`TRPublic.public_core` | `InStep` 等价于统一核心加来历已知；推出没有事实失步 | 完整 HTTP/1.1 代理执行；前者要求上行没有丢弃内容；读取条件见 `sd2-vi-2.md` 第五节 |
| `TRPublic.public_right`、`TRPublic.public_wrong` | 端到端归属与来源；错误归属必不满足 `InStep` | 前者要求下行没有丢弃内容，后者要求每条连接都没有；代理的来源声明属实 |
| `TRPublic.public_old` | 旧接口的 `Secure` 何时推出 `InStep` | 须同时满足 `TRAcross.Agreed`、`TRAcross.Fresh` |
| `TRStandard.ends_standard`、`TRBlindEx.blind_ends` | 标准执行满足响应边界一致的充分条件；去掉 `Framings` 后的可达反例 | HF-X 单条连接；客户端没有丢弃内容 |
| `TRCommitEx.cut_fine`、`TRCommitEx.short_claimed`、`TRCommitEx.short_left` | 截断响应按实际承诺判定：关闭定界不误报；长度未满时宣告完整被识别，放弃则不误报 | 构造的执行与事件序列 |
| `TROnePlace.held_one`、`TRLinked.linked_or_stray`、`TRLinkedEx.idle_passed` | 代理持有的请求位置唯一；事实提取的完整性；核心成立而来历缺失的可达执行 | 见 `sd2-vi-2.md` 第四节 |
| `TRTrust.source_one`、`TRTrust.source_all`、`TRTrust.unlabel_step` | 五种来源至多一种成立、并非都不成立；虚假的自产声明不能由执行发现 | 后者的程序允许任意自产 |
| `TRGate.gate_is`、`TRGate.gate_wrong` | 客户端一侧满足 `TRGate.Front_ok` 时，安全条件等价于核心加来历已知；用别的请求的响应作答必不满足核心 | 上游为 HTTP/1.1 且没有丢弃内容 |
| `TRVia2.via_is`、`TRVia2.via_core`、`TRVia2.via_wrong` | HTTP/2 下游的同样结论；第二项不要求上行没有丢弃内容 | 完整代理执行，任意流交错；条件见 `sd2-vii.md` 第三节 |
| `TRVia2.via_exact`、`TRVia2.via_unknown`、`TRVia2.via_twice` | 核心单独成立的充要条件；来源未知时不满足 `InStep2`；同一条上行响应给了两条流必不满足核心 | 上行没有丢弃内容；末项要求该响应答复某个请求 |
| `TRVia2Idle.idle2_stray` | 没有请求的响应被用作答复，核心不成立的可达 HTTP/2 执行 | 具体可达执行 |
| `TRVia2.via_right`、`TRVia2.via_right2` | 每条流上读到的响应的端到端归属；对读完的上行响应同时得到 HF-X 的归属条件 | 满足 `InStep2`；后者另要求上行没有丢弃内容；代理的来源声明属实 |
| `TRVia2.conn2_core`、`TRVia2.misfiled_out`、`TRVia2.ended_out` | HF-X 的 HTTP/2 连接执行都满足核心；读错流、提前结束都使核心不成立 | 后两项对任意事件序列 |
| `TRVia2Ex.turned_right`、`TRVia2Ex.turned_wrong`、`TRVia2Ex.frames_blind` | 帧完全相同，归属一对一错；只看连接时不能判定 | 具体可达执行 |
| `TRVia2Many.many_right`、`TRVia2Many.many_wrong`、`TRVia2Ex.early_through` | 两条流交错作答的正反执行；提前作答后重置流仍一致 | 具体可达执行 |
| `TRVia2Many.unseen`、`TRVia2Ex.cut_bare_out` | 只按流登记的事实漏掉读错流；空内容响应的提前结束也能识别 | 具体事件序列，不是 HF-X 的执行 |
| `TRBind.more_run`、`TRBind.whole_when` | 未写完的自定界响应必有后续；服务端何时受终点约束的充要条件 | HTTP/1.1，任意请求读取规则 |
| `TRBind.no_end_yet`、`TRBind.not_all`、`TRBind.settled_one` | 以关闭定界的响应在关闭前没有终点，自定界响应写完前没有终点；作答的方法唯一，只取自服务端此前的事件 | 同上 |
| `TRConn3.conn3_core`、`TRConn3.read3_said`、`TRVia3.sound_plays` | 两端读法一致时，HTTP/3 连接的事实满足核心，读方的消息是写方消息的开头；该前提由 HF-X 的两端规则推出 | 单条 HTTP/3 连接，含任意交错与重置；首项另要求得知结束后才宣告完整；末项要求动态表容量相同与计数窗口 |
| `TRConn3.short3_out`、`TRConn3.kind3_out`、`TRConn3.cuts_out` | 提前认定结束、临时与最终响应混淆使核心不成立；帧切分不同使帧的范围互相矛盾，不单独算失步 | 任意事件序列 |
| `TRConn3.early3_out`、`TRVia3Ex.hurry3_out` | 读方宣告完整的消息，发送方又继续写出或以重置放弃，必不满足核心 | HF-X 的任意 HTTP/3 连接执行，两端读法一致 |
| `HFXH3End.crun_x`、`HFXH3End.xrun_c`、`HFXH3End.end_anywhere`、`HFXH3End.done_anywhere` | 加入两个读方动作不改变 HF-X 的执行；HF-X 的每个执行都可扩展 | 任意 HTTP/3 连接执行 |
| `TRVia3.front3_ok`、`TRVia3.via3_is`、`TRVia3.via3_exact`、`TRVia3.via3_sound` | HTTP/3 满足归属定理的六条性质；安全条件与核心单独成立的充要条件 | 完整代理执行；后三项要求上行没有丢弃内容，末项另要求两端读法一致 |
| `TRVia3.via3_right`、`TRVia3.via3_wrong`、`TRVia3.via3_cause`、`TRVia3.via3_unknown`、`TRVia3.via3_twice` | 端到端归属；错误归属必为失步；核心成立时能查到的来源必正确；来源未知时不满足 `InStep3`；一条上行响应给两条流必不满足核心 | 首项要求 `InStep3` 与两端读法一致；其余要求上行没有丢弃内容 |
| `TRVia3Ex.both3_right`、`TRVia3Ex.both3_wrong`、`TRVia3Ex.blind3`、`TRVia3Idle.idle3_stray` | 两条流交错作答的正反执行，连接上的事件相同；只看连接不能判定；没有请求的响应被用作答复，核心不成立 | 具体可达执行 |
| `TRVia3Ex.short3_in_step`、`TRVia3Ex.length_cut`、`TRVia3Ex.reset3_fine`、`TRVia3Ex.late_reset3`、`TRVia3Ex.waits3` | 提前结束流时归属仍一致而内容被截断；声明的长度不符时不合规，核心仍成立；重置只影响一个方向；结束后重置仍完整；未解码时没有消息声明 | 首项为完整代理执行，其余为单条连接 |
| `TRCross.cross_is`、`TRCross.cross_right`、`TRTalk.nine_step`、`TRTalk.mixed_step` | 核心成立且来历已知，当且仅当两侧连接一致且每条响应取自为同一请求而发的请求；代理响应的跨跳因果归属；上游可混用版本 | 三个版本的任意连接；代理的三种记录为前提 |
| `TRBackKinds.pairs_is`、`TRBackKinds.pairs_exact`、`TRBackKinds.pairs_wrong`、`TRBackKinds.pairs_twice`、`TRBackKinds.pairs_right` | 九种版本组合共用的充要条件、错误识别与代理响应的跨跳因果归属 | HF-X 的完整代理执行 `HFXBack.BRun`；各条上游使用同一版本；不直接量化客户端读取的每个八位组 |
| `TRBackEx.nine_played`、`TRBackEx.nine_blind` | 九种组合各有归属正确与取错的可达执行；连接上的事件可以完全相同 | 具体可达执行，一条上游连接、两次交换 |
| `TRBackKinds.begins_place`、`TRBackKinds.shown_answers3` | 代理取用的 HTTP/3 响应，在 SD 的响应区间中有同一起点，并答复同一条流的请求 | 首项任意帧序列；末项要求两端读法一致 |
| `TRWhoseEx.ahead_astray` | 响应先于请求被给出：没有归属的依据，也不能补上，核心不成立 | 具体可达执行；HTTP/3 上游，客户端为任意版本 |
| `TRWhoseEx.step_grounds` | 一致时，代理给出响应的当时已有归属的依据 | HTTP/2 或 HTTP/3 上游的完整代理执行，响应已形成答复声明；HTTP/3 上游要求两端读法一致 |
| `TRWhose.asked_first`、`TRWhoseKinds.first1`、`TRWhoseKinds.first2` | 给出之前，代理按自己的归属规则总有一条请求记录可用；不说明这就是实际来源 | HTTP/1.1 或 HTTP/2 上游的完整代理执行 |
| `TRWhose.just_o_step`、`TRWhose.step_just_o` | 有归属的依据推出一致、核心与来历已知；以及反方向 | 首项要求归属规则与服务端实际答复相符、两侧连接各自一致、最终性成立；末项要求请求总在响应可见之前发出，且响应已形成答复声明 |
| `TRWhoseStream.stream_right`、`TRWhoseStream.stream_wrong`、`TRWhoseStream.stream1` | 只读到头部就转发，给对则有依据，互换则没有；HTTP/1.1 历史回归 | 具体可达执行 |
| `TRJustVia2.secure2_is`、`TRJustVia2.just2_all`、`TRJustVia2.secure2_filed` | `Secure2` 等于 `InStep2`；帧规则已保证消息完成的依据；排除错误归属 | HTTP/2 下游、HTTP/1.1 上游，上行没有丢弃内容；第二项对任意事件序列 |
| `TRSecure.secure_is`、`TRSecure.unjust_stays_b`、`TRSecure.secure_filed`、`TRSecure.ends_ruled`、`TRSecure.origins_ruled`、`TRSecure.nine_secure` | 九种组合的统一条件、不可修复、排除错误归属、哪些依据由执行规则保证、各有正反可达执行 | HF-X 的完整代理执行；各条上游使用同一版本 |
| `TRFin.over_core`、`TRFin.noticed_late` | 宣告时对端已结束且全部读完，则核心成立，无论是否已得知结束；先宣告或先得知，传输事件完全相同 | HTTP/3 任意连接执行；前者要求两端读法一致 |
| `TRDesync.core_is_no_desync` | 核心成立当且仅当没有按行为定义的失步 | HTTP/1.1 任意连接执行，任意满足 `Solid` 的读取规则 |
| `TRKindEx.joint_exact`、`TRKindEx.revised_exact` | 两侧 HTTP/1.1 的代理上，含请求方向承诺的核心成立当且仅当没有失步 | 任意代理程序；首项对可替换的读取规则，下游满足 `Solid`、`Moves`、`Stops`，上游满足 `Solid`；末项为 HF-X 的标准规则 |
| `TRDesyncPair.sides_exact`、`TRDesyncPair.four_exact` | 两侧连接各自等价，则整个代理执行等价；HTTP/1.1 与 HTTP/3 的四种组合 | HTTP/3 一侧同 `TRExact3.exact3`；下游为 HTTP/3 时，给出的响应都有对应请求；不含 HTTP/2 |
| `TRBreachCore.sides_told_core`、`TRFreePair.nine_core`、`TRFreePair.nine_units_core` | 任意两侧的整个代理执行，核心成立当且仅当没有失步；三个版本的九种组合，含无来源消费 | HTTP/3 一侧同 `TRExact3.exact3`；HTTP/2 一侧为 `HFXH2Free` 的任意执行，无前提；不再要求响应都有对应请求 |
| `TRKindEx.labelled_all`、`TRDesyncPair.one_labelled` | 下游为 HTTP/1.1 时，给出的响应都有对应请求 | 任意完整代理执行 |
| `TRPledge.pledged_core`、`TRPledge.pledge_wrong`、`TRPledge.pledge_right`、`TRPledge.same_events` | 加上边界承诺后核心与失步仍等价；承诺与消息不符即失步；遵守核心的规则不受影响；只看事件不能判断承诺 | HTTP/1.1 单条连接的请求方向，任意满足 `Solid` 的读取规则；末项为三种具体规则 |
| `TRMade.formal_exact`、`TRMade.sourced_exact`、`TRMadeVia.made_exact` | 来源取自生成事件时，核心成立当且仅当没有失步 | HTTP/1.1 单条连接，任意次序作答，规则满足 `TRMade.Plain_`；末项为代理的上游一侧，另需 `TRMade.Telling` |
| `TRMade.same_rule`、`TRMade.early_same`、`TRMade.source_settled` | 按次序作答时与原提取逐项相同；提前响应的读取起点就是日志中的请求起点；已确认的归属随执行延长不变 | 规则满足 `TRMade.Plain_`、`TRMade.Telling`；首项按次序作答 |
| `TRMadeVia.crossed_formal`、`TRMadeVia.crossed_behind`、`TRMadeVia.crossed_reached` | PH-42 的乱序响应：核心不成立且为归属失步，按写出次序提取则看不出；在任意代理后面核心都不成立 | 具体可达执行；中项对任意代理与任意处理方式 |
| `TRExact3.exact3` | 核心成立当且仅当没有失步 | HTTP/3 任意连接执行；同一头部只解码出一种结果，宣告完整后不再读，帧不为空 |
| `TRKindEx.turned_kind`、`TRDesyncThree.cuts_apart`、`TRExact3.recut_right` | 没有失步，核心成立；只有响应种类的检查或帧的范围出错 | 具体可达执行；修订前误判 |
| `TRKindEx.idle_astray`、`TRDesyncThree.ahead1_astray`、`TRExact3.ahead1_seen` | 归属失步，核心不成立 | 具体可达执行；修订前漏判 |
| `TRJust.core3_is`、`TRJust.just_core`、`TRJust.given_same` | 核心成立当且仅当每项过早的宣告之后没有更多内容，也没有以重置放弃；有依据则核心成立；对端以重置放弃后，核心成立推出宣告时已得知结束 | HTTP/3 任意连接执行，两端读法一致 |
| `TRJust.supports_end`、`TRJust.evidence_supports`、`TRJust.evidence_own`、`TRJust.late_same` | 得知结束等于所有相容历史都支持；依据推出最终消息确实在那里；依据只取自己的视图；有依据时，后来的解码不改变解释 | HTTP/3 任意连接执行；第二、四项要求两端读法一致 |
| `TRJust.lucky_two`、`TRJust.open_two` | 事实相同而一次有依据、一次没有；写方未结束时核心接受读方的完整声明 | 抽象的两方执行，与版本无关 |
| `TRJustVia.secure3_is`、`TRJustVia.secure3_excludes`、`TRJustVia.secure1_is`、`TRJustVia.secure1_filed` | 加强的候选的充要条件；它排除错误归属与过早宣告 | 完整代理执行，上行没有丢弃内容；首项要求 HTTP/3 两端读法一致，第二项要求在每个前缀上都一致，末项要求每条连接都没有丢弃内容 |
| `TRJustOne.just1_run`、`TRJustOne.just1_ended`、`TRJustTwo.ended2` | 标准执行总有依据；认定完整时对端确已写完或关闭 | HTTP/1.1 与 HTTP/2 单条连接；第二项要求双方按相同方法分帧且没有丢弃内容 |
| `TRJustEx.apart3`、`TRJustEx.never_told`、`TRJustEx.four_ways`、`TRJustEx.two_futures`、`TRJustEx.kept_late`、`TRJustOneEx.blind_grounds`、`TRJustOneEx.regress1` | 一致而没有依据；永远不被核心发现；四种组合；后来的解码改变恢复出的解释而不改变依据；双方有依据而失步；历史回归 | 首、三、末项为完整代理执行，其余为单条连接 |
| `TRWrong.wrong_out` | HTTP/1.1 上，错误归属必为事实失步，不再要求 `Placed` | 每条连接都没有丢弃内容 |

<!-- entry guide-paths 8622 -->

### 事务精化候选

**Desync 的定义见 [`sd-tr-v-d.md`](sd-tr-v-d.md)，建议先读它的前两节**；源码读 `theories/TRSync.v` 的 `Sync`、`Integrity`、`Desync`，再读 `theories/TRSyncEx.v` 的 `same_octets_apart`。各项义务从何时起生效、核心是否充分，见 [`sd-tr-v-e.md`](sd-tr-v-e.md)；源码读 `theories/TRWhen.v` 的 `Sync2` 与 `theories/TRFacts.v`。对这个核心的检验见 [`sd2-i.md`](sd2-i.md)；源码先读 `theories/TRSeven.v`，再读 `theories/TRCut.v` 的 `core_cut`。响应实例与事务生命周期见 [`sd2-ii.md`](sd2-ii.md)；源码先读 `theories/TRDown.v` 的 `next` 与 `Core2`，再读 `theories/TRDownEx.v` 的 `same_octets_two_ways`。核心与实际执行的对应见 [`sd2-iii.md`](sd2-iii.md)；源码先读 `theories/TRServe.v` 的 `Exec`，再读 `theories/TRReader.v` 的 `Agree` 与 `theories/TRServeEx.v` 的 `surplus_unseen`。补上客户端归档的主候选见 [`sd2-iv.md`](sd2-iv.md)；源码先读 `theories/TRStory.v` 的 `Owned` 与 `Down`，再读 `theories/TRLine.v` 的 `acts_of`。事件形式与完整代理执行见 [`sd2-v.md`](sd2-v.md)；源码先读 `theories/TRSafe.v` 的 `SafeE`，再读 `theories/TRPairs.v` 的 `tell` 与 `whole_safe`。需要引用 HTTP/1.1 的结论时见 [`sd2-vi-2.md`](sd2-vi-2.md) 与 `theories/TRPublic.v`；旧接口见 [`sd2-h1.md`](sd2-h1.md) 与 `theories/TRFace.v`。不依赖 HTTP 版本的核心见 [`sd2-vi.md`](sd2-vi.md)；源码先读 `theories/TRCommon.v`，再读 `theories/TRNumber.v`。响应归属与请求边界的参考规约见 [`sd-tr-iv.md`](sd-tr-iv.md)。[`sd-tr-i.md`](sd-tr-i.md)：先读第一节与第八节。源码先读 `theories/TRMach.v` 的 `does`，再读 `theories/TRRun.v` 的 `Misdelivered` 与 `walk_exactly`，然后是 `theories/TREx.v` 开头的表和 `theories/TRHcc.v` 的 `no_reading`。局部检查怎样组合、响应何时算结束，见 [`sd-tr-v.md`](sd-tr-v.md)；源码读 `theories/TRJoin.v` 与 `theories/TREnd.v` 的 `EndAt`、`BadEnd`。四个条件怎样由同一条历史满足，见 [`sd-tr-v-b.md`](sd-tr-v-b.md)；源码读 `theories/TRJoint.v` 的 `Actual`、`Good`，再读 `theories/TRJointEx.v` 的 `apart_not_joint`。代理自产表示时局部规则在哪里出错，见 [`sd-tr-v-c.md`](sd-tr-v-c.md)；源码读 `theories/TRMake.v` 的 `Step`、`good_is`，再读 `theories/TRMakeEx.v`。HTTP/2 实例见 [`sd2-vii.md`](sd2-vii.md)；源码先读 `theories/TRVia2Ex.v` 的 `turned_right` 与 `turned_wrong`，再读 `theories/TRVia2.v` 的 `via_right`。HTTP/3 实例见 [`sd2-viii.md`](sd2-viii.md)；源码先读 `theories/TRConn3.v` 的 `Conn3`，再读 `theories/TRVia3.v` 的 `front3_ok` 与 `theories/TRVia3Ex.v`。
