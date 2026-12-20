<!-- 互操作语言 IL：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry readme-results 700 -->
- **互操作语言（IL）。** 给定任意索引的接收者族，定义三层互操作语言：Weak（允许拒绝与关闭，接受时读法一致）、Strong（全部接受）、Persistent（全部接受且完整保留后续字节），都对任意后缀量化。三层严格包含（`ILWitness.weak_not_strong`、`ILWitness.strong_not_pers`）；在接收者不从空输入读出请求（`WF`）时，每层都是唯一的最大兼容语言，且兼容 ⇔ 包含于该语言（`ILCore.compatW_iff`、`ILCore.ILw_is_greatest`）；这一最大性是展开定义即得的基础性质。有独立内容的结论：极大与最大一般不同，这里重合是因为兼容性对并封闭（`ILCore.maximal_greatest`、`ILWitness.maximal_not_greatest`）；Weak IL 与 `gamma` 构成语言与接收者族之间的 Galois 连接（`ILCore.il_galois`）；三层在连接上分别给出可能为空的前缀、非空前缀与全部转发（`ILCore.ils_compose_progress`、`ILCore.ilp_exact`）；Weak IL 不是可用性保证（`ILWitness.weak_no_progress`）。写出器的写出在全体 RFC profile 族的 Persistent IL 中（`ILCore.ok_pers_spec`）。第二阶段研究编码结构：Persistent IL 在非空族上是观察一致的前缀码（`ILByte.ilp_prefix_view`），唯一可解码有码论与执行两条独立证明（`ILCode.code_ud`、`ILCode.decoder_ud`）；反过来，一个语言能被某个确定性接收者以 Persistent 语义实现，当且仅当它是码字非空（没有空码字）、观察一致的前缀码（函数关系层面 `ILCode.rel_char`，有限语言的可计算构造 `ILCode.finite_char`，无限语言在给定可计算码表时 `ILCode.table_char`）；Persistent 严格强于唯一可解码（`ILCode.ud_not_prefix_free`），Strong 层不保前缀性（`ILByte.ils_not_prefix_free`）。第三阶段研究在线解码：对任意在线解码器，任意分块（含空块、逐字节）得到相同的提交序列与剩余状态（`ILOnline.chunk_invariance`），追加输入不撤销提交（`ILOnline.output_monotone`）；有限语言在线可实现（零前瞻、不提前提交、对语言外输入可靠）当且仅当它是码字非空（没有空码字）、观察一致的前缀码，也当且仅当离线可实现（`ILOnline.finite_online_char`、`ILOnline.finite_online_offline`）。第四阶段把刻画推广到任意语言并研究有限资源：在线解码器总给出精确码表（`ILFinite.online_exact_table`），所以任意语言在线可实现当且仅当它是码字非空、观察一致、有精确码表的前缀码（`ILFinite.online_char`）；有限码有状态类型为 `Fin.t (1 + |P|)` 的解码器，缓存不超过最长码字减一（`ILFinite.fsd_realizes`、`ILFinite.fin_buffer_bound`）；`{0ⁿ1ⁿ2}` 在线可实现而无有限状态实现，`{0ⁿ1}` 无限而有单状态实现，同样的帧把 `n` 作为观察则无有限状态实现（`ILFinite.finite_resource_char`）。第五阶段给出不依赖具体构造的状态下界：引入带观察的剩余等价，任意正确在线解码器中，读到同一运行状态的前缀剩余等价（`ILResidual.same_state_req`），所以 `k` 个两两不等价的活前缀迫使至少 `k` 个可达运行状态（`ILResidual.state_lower_bound`）；约化的剩余表给出达到这一下界的解码器（`ILResidual.rt_minimal`）；`{00, 10}` 观察为常量时最小 2 个状态，观察不同时最小 3 个（`ILResidual.compress_const`、`ILResidual.compress_view`）。第六阶段研究计算性边界：在有限字母表（包括字节）上，有限状态在线可实现当且仅当满足码性质且存在剩余表（`ILCompute.finite_state_iff`）；离线可实现对子语言封闭，`{0ⁿ1 | P(n)}` 总是离线可实现，在线可实现当且仅当 `P` 可判定（`ILCompute.lp_online`）；即时拒绝可实现当且仅当在线可实现且非空前缀的可延伸性可判定（`ILCompute.prompt_char`）；各层关系汇总于 `ILCompute.realizability_hierarchy`。第七阶段回到 HTTP：对当前观察，全体 2^24 个 RFC profile 的 Persistent 与 Strong 语言都等于 `strict` 一个 profile 的语言，并且只需对写出本身做一次 `strict` 解析（`ILProfile.ilp_spec_char`），有正确且完备的判定函数（`ILProfile.ilp_dec_ok`）；Weak 语言等于 `lenient` 一个 profile 的语言（`ILProfile.ilw_lenient`）；两个代表不能互换。第八阶段回答写出器条件 `qw_ok` 与 Persistent IL 的精确关系：三层 IL 对观测等价（字节与观察都相同）封闭，`qw_ok` 的观测饱和 `Sat qw_ok` 是包含它的最小封闭语言；对象层 `qw_ok ⊊ Sat qw_ok`，差别只是接收者看不到的表示（未使用长度上的块长写出器、字段切分），字节投影相同（`ILSender.repr_strict`、`ILSender.loc_strict`）；字节层 `Sat qw_ok ⊊ ILp fam_spec`，等号等价于字节投影包含（`ILSender.sat_ilp_iff`），字段值前的 OWS、无内容的 CONNECT、大写 `CHUNKED` 都是 Persistent 但不由 `qw_ok` 产生（`ILSender.sat_ok_strict`）；在头部与帧字段规范的 Content-Length、chunked 片段上 `ILp fam_spec = Sat qw_ok`，`hx_ok`、`target_ok`、`host_ok` 与帧一致性都由 Persistent 推出（`ILSender.qlen_char`、`ILSender.chunk_char`）。第九阶段把两侧语言写成声明式描述：对任意写出，`ILp fam_spec` 等价于字节与观察满足不调用执行器的关系 `ObsReq`（即 `Req strict` 投影到观察，只是声明式层，不是独立语法）（`ILSyntax.ilp_obs`）；发送方字节语言有独立语法 `SendBO`（报文结构、字段语法、分帧语义、显式块列表与块长一致性），`qw_ok` 写出满足它，满足它的字节+观察可以构造性地重建为原始字节相等的 `qw_ok` 写出，所以 `Sat qw_ok` 恰好由它刻画（`ILSyntax.send_sound`、`ILSyntax.send_complete`、`ILSyntax.sat_send`）；发送语言包含于接收语言在声明式层直接证明（`ILSyntax.send_free_obs`）；块长一致性在字节层也必要（`ILSyntax.consistency_bytes`）。第十阶段给接收方写出独立语法：语法树 `ILRecv.rtree` 及其合法性 `ILRecv.RValid` 只用 ABNF、字节运算与字段语义，不经过 `Req`、`Head`、`Body`、`pline`、`line`，并且 `RecvBO ⇔ ObsReq`（`ILRecv.recv_obs`），所以 `ILp fam_spec` 由它刻画（`ILRecv.ilp_recv`）；这个语法无歧义（`ILRecv.tree_unique`）；七个语法树上的规范性子句给出 `SendBO ⇔ RecvBO ∧ Canonical`（`ILRecv.send_canon`），于是 `ILp fam_spec` 与 `Sat qw_ok` 之差恰好是可表示、被接受而不规范的部分（`ILRecv.ilp_gap`），按七个显式、穷尽、相互独立的类分解（`ILRecv.gap_classes`、`ILRecv.classes_independent`）；块扩展候选 `ILSender.w_ext` 已证不在 `Sat qw_ok` 中（`ILRecv.w_ext_not_sat`），HTTP/1.0 类整体不可表示（`ILRecv.repr_version`）。第十一阶段把这一语法变成计算：树检查器精确（`ILDecode.rvalid_b_iff`），`ILDecode.decode_tree` 从原始字节恢复语法树，`decode_tree x = Some T ⇔ RValid T ∧ ryield T = x`（`ILDecode.decode_iff`）；由此得到接收语言与发送语言的精确码表（`ILDecode.recv_tbl_exact`、`ILDecode.send_tbl_exact`），也就是 `qw_ok` 的精确码表（`ILDecode.qw_ok_table`），再由 IL-III 的刻画得到接收语言、发送语言与 `qw_ok` 的在线可实现性（`ILDecode.recv_online`、`ILDecode.qw_ok_online`，缓存无界）；`ILp fam_spec` 在线可实现 ⇔ 有精确码表，而接收语言的码表不是它的码表（`ILDecode.ilp_online_iff`、`ILDecode.ilp_not_recv_tbl`）。第十二阶段给出任意正确在线解码器的状态下界：只提交报文边界（常量观察）时，正文长度 `N` 需要至少 `N` 个可达状态（`⌈log₂ N⌉` 比特），长度无上限时不存在有限状态解码器（`ILResource.frame_states`、`ILResource.frame_not_finite`）；一次性提交完整正文时，长度 `n+1` 的正文需要至少 `256ⁿ` 个状态（`8n` 比特，`ILResource.obs_states`、`ILResource.obs_bits`）；两类下界在 `qw_ok`、`Sat qw_ok`、`ILp fam_spec` 与两个树语言中各自证明（`ILResource.resource_closure`），没有上界，不宣称复杂度分离。第十三阶段判定可表示性：任意 `qwrite` 的字段列表与块列表可塌缩为至多一个，块长写出器只需一个字节串，所以 `Repr` 等价于只量化有限数据的 `FRepr`（`ILRepr.repr_iff_frepr`），并由穷举切分点判定（`ILRepr.repr_b_spec`，可判定但不高效）；由此得到 `ILp fam_spec` 的精确码表（`ILRepr.ilp_exact_table`），它在线可实现而不可有限状态实现（`ILRepr.ilp_online_not_finite`）；遗留的 `x_inc` 可表示（`ILRepr.x_inc_repr`），除版本类外每个规范性类都有只违反它的 Persistent 写出（`ILRepr.repr_classes`）。第十四阶段给出 Weak 语言的语言论刻画：在接受与拒绝的后缀稳定性、剩余是后缀、被消费前缀单独完整接受这四个 `spec` 已有的性质下，`weak_at` 的关闭分支是多余的（`ILWeak.weak_close_redundant`），`ILw fam_spec` 等于 `lenient` 一个 profile 的 Persistent 语言并上 `lenient` 下所有延伸都被拒绝的写出（`ILWeak.ilw_pers_or_doomed`）；`lenient` 等待更多输入时，成员条件恰好是「不可延伸」，与观察无关（`ILWeak.ilw_cases`）；拒绝 ⇒ 注定失败 ⇒ 不可延伸，注定失败 ⇔ 不可延伸且未接受，等待不推出可延伸（`ILWeak.doomed_iff`、`ILWeak.sep_live`）；Weak 成员判定等价于等待输入上不可延伸性的判定（`ILWeak.weak_dec_of`、`ILWeak.dead_dec_of`、`ILWeak.ilw_b_ok`），四个性质各自必要（`ILWeak.sep_acc`、`ILWeak.sep_trim`、`ILWeak.sep_rej`、`ILWeak.sep_sfx`）；第十五阶段回答等待与前缀闭包的关系：标准 fuel 下 `ONeedMore` 恰好是执行器的 `More`（`ILPending.spec_pending_more`）；以 RFC 关系定义的接受语言的每个真前缀都被报告为等待（`ILPending.semwait_pending`），反过来不成立：未完成的 Connection 值中已有控制字符时，在每个 profile 下任何延伸都不被接受（`ILPending.conn_doomed`），所以 `lenient` 与 `strict` 的等待都不总可延伸（`ILPending.not_live_lenient`）；等待恰好分解为语义等待与注定失败（`ILPending.pending_char`）；在写出上 Weak 判定与等待像上的不可延伸性判定双向归约（`ILPending.ilw_dec_of_dead`、`ILPending.dead_dec_of_ilw`）。第十六阶段把 Weak 判定限制到写出上：每个写出的字节都含完整头部，所以 `lenient` 在写出上只在正文中等待（`ILDecide.qw_head_ended`、`ILDecide.pend_body`），上一轮的死亡等待族不是写出（`ILDecide.conn_not_write`）；在 Content-Length 正文中的等待总可延伸（`ILDecide.len_wait_ext`），所以不等待或等待于 Content-Length 正文的写出由一次解析精确判定（`ILDecide.ilw_decide_len`）；可延伸性有机器可检查的正证书（`ILDecide.pos_cert_iff`），不可延伸性有可靠的负证书（`ILDecide.neg_cert_sound`），组合后的判定处处可靠、在覆盖域上精确（`ILDecide.ilw_dec_cert_exact`）；剩余边界只有 chunked 正文中的等待。构造逻辑下等待只分解为互斥且不可否定的两部分（`ILDecide.pending_nn`），析取需要排中律；判定函数的返回值不使用正证书，任意写出上的完整 Weak 判定登记为开放问题 IL-Open-01。第十七阶段把 IL 接到 ES 执行语义上，不另立执行模型：ES 读取器经两个投影（保留剩余的 `pkeep`、把关闭读作无剩余的 `pclose`）成为 IL 接收者，`pkeep (spec_view_mr q)` 就是 `be_spec q`（`ILExec.keep_spec`），而现有嵌入 `be_mr` 把等待执行为拒绝（`ILExec.be_mr_audit`、`ILExec.proj_exec_split`）；`ESObsDec` 的合同（忠实、稳定、`AccAll`）等价于 `pkeep` 下的 Persistent 兼容加稳定性，所以 `ILp` 是 ES 合同成立的最大写出类（`ILExec.es_contract_iff`、`ILExec.es_contract_greatest`）；忠实等价于 `pclose` 下的 Weak 加关闭标志诚实（`ILExec.faithful_iff_weak`）；Strong 推出 `AccAll`，反之不成立（`ILExec.strong_accall`、`ILExec.accall_not_strong`）；由此 IL 性质加稳定性推出运行中的前缀与边界不变式、O2 级精确重试策略与 AMO 最大性（`ILExec.il_trace_safe`、`ILExec.il_exec_o2`、`ILExec.il_amo_safe`）；`pkeep` 下的 Persistent 不保证持续读取，总是关闭的 RFC 读取器每次运行至多提交一个请求（`ILExec.cl_contrast`）；稳定性、关闭诚实、后缀接受、不关闭各自不可省略（`ILExec.assumption_audit`）。第十八阶段接到 SD 请求走私定义：用解析器剩余定义消息结束位置 `me_rem`，任意执行的 SD 消息记录就是消费记录（`ILSD.recm_rem_recf`）；`pkeep` 下的 Persistent 加稳定性推出 SD 的两个前提 `MsgFaithful`、`MsgStable`（`ILSD.pers_msgfaithful`、`ILSD.stable_msgstable`），于是每次执行满足 `ProvFree`、`HopSI`、`Exclusive`，没有 `BoundaryViolation`（`ILSD.il_sd_safe`）；稳定性下 Strong 等于 Persistent（`ILSD.strong_stable_pers`），Weak 层得不到消息结束位置（`ILSD.skip_needs_me`）；从独立接收语法到任意 profile 每次执行无 `BoundaryViolation` 的端到端定理是 `ILSD.e2e_recv`；边界安全不推出观察之外的内容正确与持续读取（`ILSD.integrity_boundary`）。**IL v1.0 已冻结**（IL-F01–IL-F05）：统一入口 `theories/ILConsolidate.v`（主定理 `ILConsolidate.il_e2e_recv`），总结、可信基审计与开放问题 IL-Open-01–04 见 [`docs/interoperability-language-summary.md`](docs/interoperability-language-summary.md)，核心定义与主定理陈述由 `scripts/il-freeze.py` 冻结（证明不冻结）。见 [`docs/il-v1.md`](docs/il-v1.md)、[`docs/il-v2.md`](docs/il-v2.md)、[`docs/il-v3.md`](docs/il-v3.md)、[`docs/il-v4.md`](docs/il-v4.md)、[`docs/il-v5.md`](docs/il-v5.md)、[`docs/il-v6.md`](docs/il-v6.md)、[`docs/il-v7.md`](docs/il-v7.md)、[`docs/il-v8.md`](docs/il-v8.md)、[`docs/il-v9.md`](docs/il-v9.md)、[`docs/il-v10.md`](docs/il-v10.md)、[`docs/il-v11.md`](docs/il-v11.md)、[`docs/il-v12.md`](docs/il-v12.md)、[`docs/il-v13.md`](docs/il-v13.md)、[`docs/il-v14.md`](docs/il-v14.md)、[`docs/il-v15.md`](docs/il-v15.md)、[`docs/il-v16.md`](docs/il-v16.md)、[`docs/il-v17.md`](docs/il-v17.md)、[`docs/il-v18.md`](docs/il-v18.md)、[`docs/il-v19.md`](docs/il-v19.md)。

<!-- entry readme-proved 900 -->
  - IL01–IL180 与 IL-F01–IL-F05（IL v1.0 已冻结）；

<!-- entry roadmap-done 1200 -->
| 互操作语言 IL（IL01–IL180，IL-F01–IL-F05） | IL-I 完成：接收者族、Weak/Strong/Persistent 三层、包含与严格性、最大性与唯一性、族反单调性与 Galois 连接、接入 `Refine.compose`。IL-II 完成：字节语言、前缀码与唯一可解码（两条证明）、层分离、Persistent 可实现性 ⇔ 非空观察一致前缀码（函数关系、有限语言的可计算构造；无限语言给出充分条件）。IL-III-A 完成：在线解码器模型、分块不变性与输出单调性、零前瞻的在线可实现性；有限语言在线 ⇔ 离线 ⇔ 非空观察一致前缀码。IL-III-B 完成：精确码表的必要性与任意语言的在线刻画；有限构造的缓存不变式、缓存与状态上界、显式有限载体、即时拒绝；识别、帧、观察、存储的分离见证。IL-III-C 完成：带观察的剩余等价、同状态 ⇒ 剩余等价、任意正确解码器的状态下界、剩余表构造与最小性、状态压缩实例。IL-III-D 完成：有限字母表上有限状态 ⇔ 剩余表、离线下闭与离线/在线分离、即时拒绝的刻画与分离、可实现性层次汇总；IL-III 结束。IL-IV-A 完成：profile 序上的接受单调性、Persistent/Strong 归约到 `strict`、Weak 归约到 `lenient`、后缀稳定性与量化消除、可执行成员判定。IL-IV-B 完成：语言投影、观测等价与 IL 不变性、发送方饱和、对象层与字节层严格性的分离、局部写出条件、投影桥、规范 Content-Length 与 chunked 片段的精确刻画。IL-IV-C1 完成：`ILp fam_spec` 的声明式充要条件（声明式层，非独立语法）、接收语言与可表示语言的区分、独立发送方字节语法及其可靠性与构造性完备性、块长一致性、声明式层的包含证明。IL-IV-C2 完成：独立接收语法（语法树、合法性、可靠性与完备性 `RecvBO = ObsReq`、无歧义）、规范性子句与 `SendBO = RecvBO ∩ Canonical`、缺口的逻辑刻画与七类穷尽独立分类、逐类见证；IL-IV-C 闭合。IL-IV-D1 完成：树检查器精确、语法树恢复及其可靠性与完备性、接收与发送语言（含 `qw_ok`）的精确码表、码性质、在线可实现性。IL-IV-D2 完成：边界与完整观察两种资源模型、任意长度规范写出族、分帧状态下界与无界不可有限状态、完整观察的指数状态下界与比特下界、五个语言中的迁移。IL-IV-D3 完成：`qwrite` 的有限表示及其可靠性、完备性与上界、`Repr` 的判定、`ILp fam_spec` 的精确码表与在线实现、`x_inc` 的可表示性与可表示语言中的可达性分类；IL-IV-D 闭合。IL-IV-E1 完成：`weak_at` 审计（关闭分支冗余）、前缀闭包、可延伸/不可延伸/注定失败三个概念及其关系、拒绝闭包、`ONeedMore` 语义、Weak 的语言论刻画、判定性归约到不可延伸性、四个解码器性质的抽象分离。IL-IV-E2-A 完成：`More`/`OutOfFuel` 审计与 fuel 充分性、以 `Req` 定义的接受语言与前缀闭包、等待的完备性、可靠性反例（未完成 Connection 值）与 `LiveP lenient` 的否定、写出上的双向判定归约、`ilw_b` 判定桥。IL-IV-E2-B 完成：构造逻辑审计、写出的头部总会结束、等待分类与 Content-Length 等待的可延伸性、`dom_len` 上的精确判定、正负证书与组合、覆盖域上的 Weak 判定定理；IL-IV-E 阶段闭合，剩余问题登记为 IL-Open-01。IL-V-A 完成：IL 与 ES 的接口审计、两个读取器投影、写出与观察桥、Strong ⇒ `AccAll`、ES 合同 ⇔ Persistent 兼容 + 稳定性、忠实 ⇔ Weak + 关闭诚实、`CompTrace` 不变式与 O2 重试结论的保持、关闭语义、假设审计。IL-V-B 完成：三种边界的审计、由接受结果构造消息结束位置、Persistent + 稳定性推出 `MsgFaithful`/`MsgStable`、执行级 `ProvFree` 与无 `BoundaryViolation`、三层比较、RFC 实例与从接收语法出发的端到端定理、完整性边界。**IL v1.0 — Frozen**，已闭合（IL-F ✅：统一入口 `theories/ILConsolidate.v`、可信基与完整性审计、总结、核心定义与主定理陈述冻结 `docs/il-v1-freeze.txt`，结论统计基线 896 条） | [`il-v1.md`](il-v1.md)、[`il-v2.md`](il-v2.md)、[`il-v3.md`](il-v3.md)、[`il-v4.md`](il-v4.md)、[`il-v5.md`](il-v5.md)、[`il-v6.md`](il-v6.md)、[`il-v7.md`](il-v7.md)、[`il-v8.md`](il-v8.md)、[`il-v9.md`](il-v9.md)、[`il-v10.md`](il-v10.md)、[`il-v11.md`](il-v11.md)、[`il-v12.md`](il-v12.md)、[`il-v13.md`](il-v13.md)、[`il-v14.md`](il-v14.md)、[`il-v15.md`](il-v15.md)、[`il-v16.md`](il-v16.md)、[`il-v17.md`](il-v17.md)、[`il-v18.md`](il-v18.md)、[`il-v19.md`](il-v19.md)、[`interoperability-language-summary.md`](interoperability-language-summary.md) |

<!-- entry roadmap-coverage 1900 -->
| 互操作语言 IL（已冻结，开放问题交接） | IL-IV-D2 剩余：分帧的对数空间上界（得到严格分离所需）、逐步输出正文的资源模型。IL-IV-D3 剩余：`Repr` 的高效判定。IL-Open-01（暂不推进）：chunked 正文中等待的写出是否总可延伸（块数据、块长行、尾部字段三种位置），任意写出上的完整 Weak 判定算法，一般等待输入上死亡等待的完整分类。遗留：其他 profile 族的接收语法。即时拒绝所需的可延伸性判定待研究。IL-V-A 剩余：H2/H3 链、中止与连接池上的逐一实例化，实现模型上的 `CloseOK`，活性。IL v1.0 冻结后不在 IL 分支开启新编号；开放问题按归属推进：IL-Open-01（Weak 全域判定，暂不推进）、IL-Open-02（在线解码器的效率与资源上界）、IL-Open-03（扩大观察范围，优先复用 IP）、IL-Open-04（真实实现对 IL 合同的精化证据，交主线或 EV）；H2/H3 链中 H1 跳的逐一实例化。扩大观察范围（Host、其他字段） | IL-II 留下的开放问题 |

<!-- entry limitations-scope 900 -->
| IL | **IL v1.0 已冻结**（IL-F05）：可信基、观察范围、模型依赖与开放问题 IL-Open-01–04 汇总于 [`interoperability-language-summary.md`](interoperability-language-summary.md) 第 9–10 节；主定理只保证边界安全、观察前缀一致与归属排他，不保证观察之外的字段、连接持续可用、请求最终提交与任何真实部署的安全；只观察方法、请求目标与内容；语言是写出（`qwrite`）的集合；字节投影与观测饱和已建立（IL-IV-B）；接收语言的独立语法与 `ILp fam_spec` 和 `Sat qw_ok` 之差的七类分解已建立（IL-IV-C2），但只对 strict profile，七类是覆盖而非划分，完整性只相对于这七个子句；块长类已由 `ILRepr.w_inc` 证明有可表示成员（IL-IV-D3）；字段语义沿用 `Spec` 的函数，没有写成 ABNF；语法树可计算恢复，接收与发送语言（含 `qw_ok`）有精确码表并在线可实现（IL-IV-D1），解码器缓存无界；状态下界已证（IL-IV-D2：分帧 `N` 个状态、无界时不可有限状态，完整观察 `256ⁿ` 个状态），但控制状态与工作存储没有分开，没有上界因而没有复杂度分离，逐步输出正文的模型未研究；`ILp fam_spec` 的精确码表已由 `Repr` 的判定得到（IL-IV-D3），但判定是穷举搜索、不高效，`Repr` 本身很宽（字段与块长行是任意字节，chunked 写出的观察正文不受块数据约束），前缀性经 strict 解析器证明而非直接在语法树上证明；规范片段的方法、目标语法前提没有去掉后的反例；最大性与唯一性是展开定义即得的基础性质；没有不依赖定义展开的 IL 刻画（例如 `ILs fam_spec` 的语法描述）；可实现性（流式识别）未研究；后缀对全体字节串量化，比连接级所需更强；`ESObsDec.AccAll` 与 Strong 层未连接；严格性见证是抽象接收者；IL-II 的唯一性只是观察的唯一性，不是写出的唯一性；在线可实现性对任意语言已刻画为「非空、前缀、一致且存在精确码表」（IL-III-B），但 Persistent 离线可实现性的可计算版本仍只有这一充分条件；RFC profile 归约只对当前观察证明，扩大到字段需重新审计 `req_sim`；Weak 层在 `lenient` 等待更多输入时的后缀量化已归约为与观察无关的不可延伸性（IL-IV-E1），判定函数以不可延伸性判定为参数，`lenient` 的等待不总可延伸（IL-IV-E2-A：未完成的 Connection 值中的控制字符），死亡等待只给出这一族、没有完整分类，一般等待输入上的不可延伸性是否可判定仍开放；写出只在正文中等待，Content-Length 等待总可延伸（IL-IV-E2-B），chunked 正文中等待的写出是否总可延伸未证，因此 Weak 在写出上只在 `dom_len` 与证书覆盖域上精确可判定，正证书需要外部给出候选后缀，负证书不完备，判定函数的返回值不使用正证书，任意写出上的完整 Weak 判定未得到（登记为 IL-Open-01）；与 ES 的连接（IL-V-A）只到单连接 `CompTrace` 运行与 `ESObsDec` 的重试层，H2/H3 链、中止、连接池没有逐一实例化，只证明安全性不证明活性，`pkeep` 下的 Persistent 不保证持续读取，`CloseOK` 未在实现模型上验证，完整请求观察下的忠实性不能由 IL 推出；与 SD 的连接（IL-V-B）只到单跳 HTTP/1.1 执行，Weak 层需要外部给出消息结束位置，边界安全不推出字段语义、持续读取与请求最终提交；最小状态数 = 剩余类数只在存在约化剩余表时证明；有限状态 ⇔ 剩余表只在有限字母表上证明，构造出的表不是约化的；离线/在线、在线/即时拒绝的严格分离以存在不可判定谓词为条件（这一存在性在不加公理的 Rocq 中不可证）；剩余等价没有判定算法；延迟、观察值的表示大小未研究；即时拒绝只对有限构造证明；在线完备性要求提交后回到初始状态；`qw_ok` 的在线解码器已由精确码表构造（IL-IV-D1） | [`il-v1.md`](il-v1.md) 第 7、8 节、[`il-v2.md`](il-v2.md) 第 7、8 节、[`il-v3.md`](il-v3.md) 第 7 节、[`il-v4.md`](il-v4.md) 第 11 节、[`il-v5.md`](il-v5.md) 第 11 节、[`il-v6.md`](il-v6.md) 第 8 节、[`il-v7.md`](il-v7.md) 第 7 节、[`il-v8.md`](il-v8.md) 第 10 节、[`il-v9.md`](il-v9.md) 第 11 节、[`il-v10.md`](il-v10.md) 第 10 节、[`il-v11.md`](il-v11.md) 第 9 节、[`il-v12.md`](il-v12.md) 第 7 节、[`il-v13.md`](il-v13.md) 第 8 节、[`il-v14.md`](il-v14.md) 第 10 节、[`il-v15.md`](il-v15.md) 第 9 节、[`il-v16.md`](il-v16.md) 第 9 节、[`il-v17.md`](il-v17.md) 第 10 节、[`il-v18.md`](il-v18.md) 第 8 节、[`interoperability-language-summary.md`](interoperability-language-summary.md) 第 9–10 节 |

<!-- entry architecture-graph 1800 -->
    IL["互操作语言 IL<br/>接收者族、三层语言、最大性、前缀码刻画、在线解码"] -->|已证：il_compose、il_galois| F

<!-- entry architecture-relations 5900 -->
| 互操作语言 IL → 组合 | 已证 | `ILCore.compatW_iff`、`ILCore.ILw_is_greatest`、`ILCore.il_galois`、`ILCore.il_compose`、`ILCore.ils_compose_progress`、`ILCore.ilp_exact`、`ILWitness.weak_not_strong`、`ILByte.ilp_prefix_view`、`ILCode.rel_char`、`ILCode.finite_char`、`ILOnline.chunk_invariance`、`ILOnline.finite_online_char`、`ILFinite.online_char`、`ILFinite.finite_resource_char`、`ILResidual.state_lower_bound`、`ILResidual.rt_minimal`、`ILCompute.finite_state_iff`、`ILCompute.prompt_char`、`ILCompute.realizability_hierarchy`、`ILProfile.ilp_spec_char`、`ILProfile.ilw_lenient`、`ILSender.repr_strict`、`ILSender.sat_ilp_iff`、`ILSender.sat_ok_strict`、`ILSender.qlen_char`、`ILSender.chunk_char`、`ILSender.sender_il_char`、`ILSyntax.ilp_obs`、`ILSyntax.send_complete`、`ILSyntax.sat_send`、`ILSyntax.send_free_obs`、`ILSyntax.syntax_char`、`ILRecv.recv_obs`、`ILRecv.tree_unique`、`ILRecv.send_canon`、`ILRecv.ilp_gap`、`ILRecv.gap_classes`、`ILRecv.recv_closure`、`ILDecode.decode_iff`、`ILDecode.send_tbl_exact`、`ILDecode.qw_ok_table`、`ILDecode.qw_ok_online`、`ILDecode.decode_closure`、`ILResource.frame_not_finite`、`ILResource.obs_states`、`ILResource.resource_closure`、`ILRepr.repr_iff_frepr`、`ILRepr.repr_b_spec`、`ILRepr.ilp_exact_table`、`ILRepr.ilp_online_not_finite`、`ILRepr.repr_closure`、`ILWeak.weak_close_redundant`、`ILWeak.weak_char`、`ILWeak.ilw_pers_or_doomed`、`ILWeak.ilw_cases`、`ILWeak.ilw_b_ok`、`ILWeak.weak_closure`、`ILPending.spec_pending_more`、`ILPending.semwait_pending`、`ILPending.conn_doomed`、`ILPending.pending_char`、`ILPending.not_live_lenient`、`ILPending.pending_closure`、`ILDecide.qw_head_ended`、`ILDecide.len_wait_ext`、`ILDecide.ilw_decide_len`、`ILDecide.pos_cert_iff`、`ILDecide.ilw_dec_cert_exact`、`ILDecide.decide_closure`、`ILExec.es_contract_iff`、`ILExec.faithful_iff_weak`、`ILExec.strong_accall`、`ILExec.il_trace_safe`、`ILExec.il_exec_o2`、`ILExec.cl_contrast`、`ILExec.assumption_audit`、`ILExec.exec_closure`、`ILSD.recm_rem_recf`、`ILSD.pers_msgfaithful`、`ILSD.il_sd_safe`、`ILSD.strong_stable_pers`、`ILSD.skip_needs_me`、`ILSD.e2e_recv`、`ILSD.integrity_boundary`、`ILSD.sd_closure`、`ILConsolidate.il_e2e_recv`、`ILConsolidate.il_e2e_send`；[`il-v1.md`](il-v1.md)、[`il-v2.md`](il-v2.md)、[`il-v3.md`](il-v3.md)、[`il-v4.md`](il-v4.md)、[`il-v5.md`](il-v5.md)、[`il-v6.md`](il-v6.md)、[`il-v7.md`](il-v7.md)、[`il-v8.md`](il-v8.md)、[`il-v9.md`](il-v9.md)、[`il-v10.md`](il-v10.md)、[`il-v11.md`](il-v11.md)、[`il-v12.md`](il-v12.md)、[`il-v13.md`](il-v13.md)、[`il-v14.md`](il-v14.md)、[`il-v15.md`](il-v15.md)、[`il-v16.md`](il-v16.md)、[`il-v17.md`](il-v17.md)、[`il-v18.md`](il-v18.md)、[`il-v19.md`](il-v19.md)、[`interoperability-language-summary.md`](interoperability-language-summary.md) | 对接收者族，`compose` 需要的写出类 `W` 的最大者就是 Weak IL；Strong、Persistent 两层在连接上给出更强的结论。最大性是展开定义即得的基础性质。IL-II 给出不提接收者的刻画：可被某个接收者以 Persistent 语义实现的语言恰好是码字非空（没有空码字）、观察一致的前缀码。IL-III-A：有限语言上在线（分块不变、零前瞻）可实现与之等价。IL-III-B：任意语言在线可实现 ⇔ 码字非空、观察一致、有精确码表的前缀码；有限码有显式有限载体的实现，缓存有界；在线可实现不推出有限状态，观察无界可迫使状态无界。IL-III-C：剩余等价给出任意正确解码器的状态下界，约化剩余表达到下界。IL-III-D：有限字母表上有限状态 ⇔ 剩余表；即时拒绝 ⇔ 在线 ∧ 可延伸性可判定；离线、在线、即时拒绝之间的分离以存在不可判定谓词为条件。IL-IV-A：`fam_spec` 的 Persistent、Strong 语言归约到 `strict` 一次解析，Weak 语言归约到 `lenient`。IL-IV-B：三层 IL 对观测等价封闭；`qw_ok` 在对象层严格小于其饱和（只差表示），在字节层严格小于 `ILp fam_spec`（差规范形式与 CONNECT）；在规范 Content-Length、chunked 片段上二者相等。IL-IV-C1：`ILp fam_spec` 的声明式充要条件 `ObsReq`（`Req strict` 的观察投影，尚非独立语法）；发送方字节语言的独立语法 `SendBO` 及其构造性完备性，`Sat qw_ok` 由它精确刻画。IL-IV-C2：接收语言的独立语法 `RecvBO`（不经 `Req`、`pline`、`line`），`RecvBO = ObsReq`，无歧义；`SendBO = RecvBO ∩ Canonical`；二者之差按七个显式、穷尽、独立的类分解。IL-IV-D1：语法树可从字节计算恢复，接收、发送语言（及 `qw_ok`）有精确码表并在线可实现（缓存无界）。IL-IV-D2：任意正确在线解码器的状态下界，分帧（常量观察）需 `N` 个状态、无界时不可有限状态，完整观察需 `256ⁿ` 个状态。IL-IV-D3：`Repr` 有有限表示并可判定，`ILp fam_spec` 有精确码表、在线可实现、不可有限状态；除版本类外每个规范性类都有 Persistent 见证。IL-IV-E1：Weak 语言 = `lenient` 的 Persistent 语言 ∪ 注定被拒的写出；等待分支恰为不可延伸；Weak 判定 ⇔ 等待输入上不可延伸性的判定，四个解码器性质各自必要。IL-IV-E2-A：`ONeedMore` = `More`；接受语言的真前缀都等待（完备），等待不推出可延伸（Connection 值中的控制字符），`LiveP lenient` 不成立；写出上 Weak 判定 ⇔ 等待像上的不可延伸性判定。IL-IV-E2-B：写出只在正文中等待，Content-Length 等待总可延伸，Weak 在 `dom_len` 上一次解析精确，正、负证书组合的判定在覆盖域上精确；剩余边界是 chunked 正文中的等待，登记为 IL-Open-01。IL-V-A：ES 读取器经 `pkeep`/`pclose` 投影为 IL 接收者；`ESObsDec` 的合同 ⇔ `pkeep` 下 Persistent 兼容 + 稳定性；忠实 ⇔ `pclose` 下 Weak + 关闭诚实；IL 性质加稳定性推出 `CompTrace` 不变式与 O2 重试结论；`pkeep` 下 Persistent 不保证持续读取。IL-V-B：`me_rem` 的消息记录就是消费记录；Persistent + 稳定性推出 `MsgFaithful`、`MsgStable`，从而每次执行 `ProvFree`、无 `BoundaryViolation`；稳定性下 Strong = Persistent，Weak 缺消息结束位置；从独立接收语法到 SD 边界安全的端到端定理。IL-F：统一入口 `theories/ILConsolidate.v`、可信基与完整性审计、开放问题 IL-Open-01–04、IL v1.0 冻结（核心定义与主定理陈述） |

<!-- entry architecture-frozen 800 -->
| IL v1.0 | `docs/il-v1-freeze.txt`（28 个核心定义与 `theories/ILConsolidate.v` 的 28 条主定理陈述，沿 IL 定义传递展开，283 段文本的 SHA-256；证明不冻结） | `scripts/check-il.sh`（调用 `scripts/il-freeze.py`） |

<!-- entry guide-concepts 2700 -->
| 互操作语言 | `ILCore.family`、`ILCore.ILw`、`ILCore.ILs`、`ILCore.ILp` | 给定接收者族，族中每个成员都以相同方式读出的写出；三层分别允许拒绝与关闭、要求接受、要求接受且保留后续字节 |

<!-- entry guide-concepts 2800 -->
| 观察一致的前缀码 | `ILCode.PrefixFree`、`ILCode.Coherent`、`ILCode.Realizes` | 没有码字是另一个的真前缀、编码相同则观察相同；恰好是能被某个接收者以 Persistent 语义实现的语言 |

<!-- entry guide-concepts 2900 -->
| 在线可实现、有限状态 | `ILOnline.OnlineRealizes`、`ILFinite.online_char`、`ILFinite.FiniteState` | 逐符号读入、码字末尾即提交；恰好是有精确码表的观察一致前缀码；有限状态是另一个更强的要求，观察无界时可能达不到 |

<!-- entry guide-concepts 3000 -->
| 剩余等价 | `ILResidual.Res`、`ILResidual.REq` | 两个前缀对所有后缀有相同的码字完成条件与观察；任何正确在线解码器都必须区分不等价的前缀，所以剩余类数是状态数下界 |

<!-- entry guide-concepts 3100 -->
| 即时拒绝 | `ILCompute.PromptRealizes`、`ILCompute.Extendable` | 输入一旦不能再接成码字序列就拒绝；比在线可实现多要求判定前缀能否延伸 |

<!-- entry guide-concepts 3200 -->
| 接收方语法树与规范性 | `ILRecv.rtree`、`ILRecv.RValid`、`ILRecv.Canonical`、`ILRecv.gclass` | 接收方接受的字节写成语法树的产出，树保留原始字节，合法性只用 ABNF 与字段语义；规范的树恰好是发送方会写出的，不规范的按违反的子句分为七类 |

<!-- entry guide-concepts 3300 -->
| 发送方字节语法 | `ILSyntax.SendBO`、`ILSyntax.SizeConsistent` | 规范写出器产生的字节+观察，按报文结构、字段语法、分帧与显式块列表描述；同一写出中相同长度的块必须用同一个长度行 |

<!-- entry guide-concepts 3400 -->
| 观测饱和 | `ILSender.oeq`、`ILSender.Sat` | 字节与观察都相同的写出对任何接收者不可区分；`Sat L` 把 `L` 补成对此封闭的最小语言，用来把对象层的表示差异与字节层的真实差异分开 |

<!-- entry guide-paths 2000 -->

### 互操作语言

<!-- entry guide-paths 2100 -->

1. [`il-v1.md`](il-v1.md)：三层定义（第 3 节）、最大性与其理论价值的说明（第 4、7 节）、空真的边界（第 5 节）、与 `compose` 的连接（第 6 节）。

<!-- entry guide-paths 2200 -->
2. [`il-v2.md`](il-v2.md)：编码结构；第 0 节是摘要，第 5 节是层分离表，第 7 节是可实现性的刻画与缺失条件。

<!-- entry guide-paths 2300 -->
3. [`il-v3.md`](il-v3.md)：在线解码；第 2 节是分块不变性，第 3 节是在线可实现的定义，第 5 节是刻画。

<!-- entry guide-paths 2400 -->
4. [`il-v4.md`](il-v4.md)：一般在线刻画与有限资源；第 1 节是精确码表的必要性，第 4–6 节分别是缓存、状态与有限载体，第 8 节是识别、帧、观察、存储的分离见证。

<!-- entry guide-paths 2500 -->
5. [`il-v5.md`](il-v5.md)：剩余等价与最小状态；第 3、4 节是同状态 ⇒ 剩余等价与状态下界，第 6 节是最小性，第 8 节是 `{00, 10}` 的状态压缩实例，第 9 节是必要与充分条件之间的缺口。

<!-- entry guide-paths 2600 -->
6. [`il-v6.md`](il-v6.md)：计算性边界；第 3、4 节是由有限状态解码器构造剩余表与有限状态刻画，第 5 节是离线与在线，第 6 节是即时拒绝，第 7 节是可实现性层次。

<!-- entry guide-paths 2700 -->
7. [`il-v7.md`](il-v7.md)：回到 HTTP；第 1 节审计所用定理，第 3 节是三层的归约与反例，第 4 节是后缀稳定性与量化消除。

<!-- entry guide-paths 2800 -->
8. [`il-v8.md`](il-v8.md)：写出器条件 `qw_ok` 与 Persistent IL 的精确关系；第 0 节是两层回答，第 4–5 节是对象层（表示差异），第 6 节是字节层见证，第 7、8 节是规范片段及其前提表。

<!-- entry guide-paths 2900 -->
9. [`il-v9.md`](il-v9.md)：声明式接收与发送语言；第 0 节区分两种层次，第 4 节是发送语法定义，第 6、7 节是构造性重建与块长一致性，第 10 节是剩余义务。

<!-- entry guide-paths 3000 -->
10. [`il-v10.md`](il-v10.md)：独立接收语法与发送缺口的分解；第 1 节是独立性审计，第 2–4 节是语法树及其可靠性、完备性，第 6、7 节是规范性子句与 `SendBO = RecvBO ∩ Canonical`，第 8 节区分缺口等价与分类并列出逐类见证。

<!-- entry guide-paths 3100 -->
11. [`il-v11.md`](il-v11.md)：HTTP 语言的可计算语法与在线实现；第 1 节是可计算性审计，第 3、4 节是语法树恢复及其可靠性、完备性，第 5 节是精确码表，第 7 节是在线可实现性与 Persistent 投影的区别。

<!-- entry guide-paths 3200 -->
12. [`il-v12.md`](il-v12.md)：HTTP 语言的状态下界；第 1 节是两种资源模型与「状态」「比特」的含义，第 3 节是分帧下界，第 4 节是完整观察下界，第 5 节是在各语言中重新证明分离性质。

<!-- entry guide-paths 3300 -->
13. [`il-v13.md`](il-v13.md)：可表示性的判定与 Persistent 语言的在线实现；第 1 节是 `qwrite` 中无限表示来源的审计，第 2–4 节是有限表示、上界与判定，第 5 节是 Persistent 精确码表与在线实现，第 6 节是 `x_inc` 与可达性分类。

<!-- entry guide-paths 3400 -->
14. [`il-v14.md`](il-v14.md)：Weak 语言的语言论刻画；第 1 节是 `weak_at` 的审计，第 2–5 节是前缀闭包、可延伸性、拒绝闭包与 `ONeedMore` 的语义，第 6 节是刻画，第 7 节是判定性归约，第 8 节是抽象分离。

<!-- entry guide-paths 3500 -->
15. [`il-v15.md`](il-v15.md)：等待语义与可延伸性；第 1–2 节是执行审计与 fuel，第 3 节是由 `Req` 定义的接受语言与前缀闭包，第 4–5 节是等待的完备性、可靠性反例与 `LiveP` 的否定，第 6–7 节是写出上的判定归约与判定桥。

<!-- entry guide-paths 3600 -->
16. [`il-v16.md`](il-v16.md)：写出上 Weak 判定性的精确边界；第 1 节是构造逻辑审计，第 2–4 节是受限域、等待分类与受限归约，第 5–7 节是可判定片段、证书与判定定理，第 8 节是剩余边界。

<!-- entry guide-paths 3700 -->
17. [`il-v17.md`](il-v17.md)：IL 与 ES 执行语义的连接；第 1 节是接口审计，第 2–3 节是读取器投影与写出、观察桥，第 4–5 节是接受性桥与精确桥，第 6–7 节是执行保持与关闭语义，第 8 节是假设审计，第 9 节登记 IL-Open-01。

<!-- entry guide-paths 3800 -->
18. [`il-v18.md`](il-v18.md)：IL 与 SD 请求走私定义的连接；第 1 节是三种边界的审计，第 2–3 节是消息结束位置与执行、边界桥，第 4 节是三层比较，第 5 节是 RFC 实例与端到端定理，第 6 节是完整性边界。

<!-- entry guide-paths 3900 -->
19. [`il-v19.md`](il-v19.md)：统一入口、审计与冻结。

**IL v1.0 已冻结。** 先读 [`interoperability-language-summary.md`](interoperability-language-summary.md)：第 1 节是最终保证（主定理 `ILConsolidate.il_e2e_recv`）及其边界，第 2–8 节回答互操作语言的核心问题，第 9 节是可信基与假设审计，第 10 节是开放问题登记，第 11 节是冻结。

<!-- entry theorems-lines 1000 -->

## 9. 互操作语言 IL（IL01–IL180，IL-F01–IL-F05；IL v1.0 已冻结）

接收者族上的三层语言 `ILw`、`ILs`、`ILp`（`theories/ILCore.v`），严格性与空真见证在 `theories/ILWitness.v`。观察只到方法、请求目标、内容。抽象码论在 `theories/ILCode.v`，HTTP 实例在 `theories/ILByte.v`，在线解码在 `theories/ILOnline.v`，一般在线刻画与有限资源在 `theories/ILFinite.v`，剩余等价与最小状态在 `theories/ILResidual.v`，计算性边界在 `theories/ILCompute.v`，RFC profile 归约在 `theories/ILProfile.v`，`qw_ok` 与 Persistent IL 的精确关系在 `theories/ILSender.v`，声明式接收与发送语言在 `theories/ILSyntax.v`，独立接收语法与缺口分解在 `theories/ILRecv.v`，语法树恢复、精确码表与在线实现在 `theories/ILDecode.v`，状态下界在 `theories/ILResource.v`，可表示性判定与 Persistent 在线实现在 `theories/ILRepr.v`，Weak 语言的语言论刻画在 `theories/ILWeak.v`，等待语义与可延伸性在 `theories/ILPending.v`，写出上 Weak 判定性的边界在 `theories/ILDecide.v`，与 ES 执行语义的连接在 `theories/ILExec.v`，与 SD 请求走私定义的连接在 `theories/ILSD.v`，统一入口在 `theories/ILConsolidate.v`（IL v1.0 冻结，总结见 [`interoperability-language-summary.md`](interoperability-language-summary.md)）。详见 [`il-v1.md`](il-v1.md)、[`il-v2.md`](il-v2.md)、[`il-v3.md`](il-v3.md)、[`il-v4.md`](il-v4.md)、[`il-v5.md`](il-v5.md)、[`il-v6.md`](il-v6.md)、[`il-v7.md`](il-v7.md)、[`il-v8.md`](il-v8.md)、[`il-v9.md`](il-v9.md)、[`il-v10.md`](il-v10.md)、[`il-v11.md`](il-v11.md)、[`il-v12.md`](il-v12.md)、[`il-v13.md`](il-v13.md)、[`il-v14.md`](il-v14.md)、[`il-v15.md`](il-v15.md)、[`il-v16.md`](il-v16.md)、[`il-v17.md`](il-v17.md)、[`il-v18.md`](il-v18.md)、[`il-v19.md`](il-v19.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ILCore.weak_iff_gamma` | `gamma W be` ⇔ `be [] = None` 且 `W` 中每个写出 `weak_at be` | — |
| `ILCore.ILp_ILs`、`ILCore.ILs_ILw` | `ILp ⊆ ILs ⊆ ILw` | — |
| `ILCore.compatW_iff`、`ILCore.compatS_iff`、`ILCore.compatP_iff` | 兼容 ⇔ `WF B` 且包含于对应的 IL | — |
| `ILCore.ILw_is_greatest`、`ILCore.ILs_is_greatest`、`ILCore.ILp_is_greatest` | 每层 IL 是最大兼容语言（基础性质，展开定义即得） | `WF B` |
| `ILCore.ILw_unique`、`ILCore.ILs_unique`、`ILCore.ILp_unique` | 任何极大兼容语言外延等于对应的 IL | `WF B` |
| `ILCore.maximal_greatest`、`ILWitness.maximal_not_greatest` | 并封闭时极大即最大；不并封闭时可有两个极大、没有最大 | — |
| `ILCore.not_WF_no_compat`、`ILWitness.ilw_without_wf` | 有成员从空输入读出请求时没有任何兼容语言，即使 `ILw` 非空 | — |
| `ILCore.empty_compat`、`ILCore.fempty_all`、`ILWitness.all_reject` | 空语言兼容 ⇔ `WF`；空族的 IL 是全体写出；全拒绝时 `ILw` 为全体、`ILs`、`ILp` 为空 | 后者要求族非空 |
| `ILCore.ILw_antitone`、`ILCore.ILw_plus`、`ILWitness.antitone_strict` | 族变大语言变小；不交并的语言是交集；严格 | — |
| `ILCore.il_galois`、`ILCore.il_gamma_il` | `WF B ∧ L ⊆ ILw B` ⇔ `B` 是 `gamma L` 的子族；`ILw ∘ gamma ∘ ILw = ILw` | — |
| `ILCore.il_compose`、`ILCore.compat_compose` | 写出在 Weak IL 中，族的每个成员 `NoSmuggle` | `WF B` |
| `ILCore.ils_compose_progress` | Strong：观察到的前缀非空 | `WF B` |
| `ILCore.ilp_exact` | Persistent：燃料足够时观察到的恰好是全部转发 | `WF B` |
| `ILWitness.weak_not_strong`、`ILWitness.strong_not_pers`、`ILWitness.compat_strict` | 三层严格（抽象接收者） | — |
| `ILWitness.single_not_weak`、`ILWitness.accept_not_weak`、`ILWitness.weak_no_progress` | 单独读对不够；接受不等于一致；Weak 不是可用性 | — |
| `ILCore.ctl_weak_spec`、`ILCore.ok_pers_spec`、`ILCore.dev_weak_ngx_hap` | 已有写出类在全体 profile 族、nginx/HAProxy 模型族的 IL 中 | — |
| `ILByte.ilp_coherent`、`ILByte.ilp_prefix_view`、`ILByte.blp_prefix_free` | Persistent IL：编码相同则观察相同；码字后接 `s` 仍是码字则 `s = []` | 族非空 |
| `ILByte.ilp_nonempty` | Persistent IL 的码字非空 | 族非空、`WF B` |
| `ILCode.code_ud`、`ILByte.ilp_ud_code` | 非空、前缀、一致 ⇒ 唯一可解码（码论证明） | — |
| `ILCode.decoder_ud`、`ILByte.ilp_ud_exact` | 存在实现语言的解码器 ⇒ 唯一可解码（执行证明） | — |
| `ILCode.code_ud_premises`、`ILCode.ud_not_prefix_free` | `code_ud` 的三个前提各不可少；唯一可解码不推出前缀码，也不推出可实现 | — |
| `ILByte.ils_coherent`、`ILByte.ils_not_prefix_free`、`ILByte.ilw_not_coherent`、`ILCode.layer_witnesses` | Strong 保一致与非空但不保前缀与唯一可解码；Weak 都不保 | — |
| `ILByte.ilp_writes_not_unique` | 唯一的是观察，不是写出 | — |
| `ILCode.rel_char`、`ILCode.rcan_total_iff` | 函数关系实现 ⇔ 非空、前缀、一致；其全域性 ⇔「以码字开头」的排中 | — |
| `ILCode.finite_char` | 有限语言：Rocq 解码器存在 ⇔ 非空、前缀、一致 | 符号相等可判定 |
| `ILCode.table_char` | 任意语言：必要条件为非空、前缀、一致；加可计算精确码表则充分 | 码表 |
| `ILByte.qw_ok_code` | 写出器的写出是码字非空、观察一致、唯一可解码的前缀码 | — |
| `ILOnline.chunk_invariance`、`ILOnline.bytes_invariance` | 任意分块（含空块、逐字节）与整段输入的提交序列和最终状态相等 | 任意在线解码器 |
| `ILOnline.output_monotone`、`ILOnline.reject_absorbing` | 追加输入不撤销提交；拒绝不可恢复 | 任意在线解码器 |
| `ILOnline.online_seq`、`ILOnline.online_boundary` | 码字序列被完整读出；码字恰在最后一个符号处提交 | `OnlineRealizes` |
| `ILOnline.online_offline`、`ILOnline.online_code` | 在线解码器给出离线解码器；在线可实现推出非空、前缀、一致 | — |
| `ILOnline.odec_realizes`、`ILOnline.tbl_odec_realizes`、`ILOnline.fin_odec_realizes` | 由码表（与扩展测试）构造在线解码器；有限语言在无码字可接时立即拒绝 | 非空、前缀、一致 |
| `ILOnline.finite_online_char`、`ILOnline.finite_online_offline` | 有限语言：在线可实现 ⇔ 非空、前缀、一致 ⇔ 离线可实现 | 符号相等可判定 |
| `ILOnline.online_table_char` | 任意语言：必要条件为三条码性质；加可计算精确码表则充分 | 码表 |
| `ILFinite.online_exact_table` | 在线解码器给出精确码表：第一次提交恰在末尾的输入恰是码字 | `OnlineRealizes` |
| `ILFinite.online_char` | 任意语言：在线可实现 ⇔ 非空、前缀、一致 ∧ 存在精确码表 | — |
| `ILFinite.fin_reach_inv`、`ILFinite.fin_buffer_bound`、`ILFinite.fin_step_bound` | 有限构造的缓存为空或码字的非空真前缀，长度 `≤ M − 1`；步内临时缓存 `≤ M` | 有限语言，无需码性质 |
| `ILFinite.fin_state_bound`、`ILFinite.fin_finite_state` | 可达状态至多 `1 + |P|` 个 | 有限语言 |
| `ILFinite.fsd_realizes`、`ILFinite.fsd_carrier` | 状态类型为 `Fin.t (1 + |P|)` 的解码器实现有限码 | 非空、前缀、一致 |
| `ILFinite.fin_prompt_reject` | 有限构造拒绝 ⇔ 没有码字以已读符号开头 | 有限语言 |
| `ILFinite.l1_not_finite`、`ILFinite.l2_finite`、`ILFinite.l3_not_finite` | `{0ⁿ1ⁿ2}` 在线但无有限状态实现；`{0ⁿ1}` 无限而单状态；同样的帧以 `n` 为观察则无有限状态实现 | 见证 |
| `ILFinite.finite_resource_char` | IL40 汇总 | — |
| `ILResidual.req_congr`、`ILResidual.trans_complete`、`ILResidual.trans_extend` | 剩余等价对追加输入同余；等价前缀在完成与真延伸后缀上行为一致 | `OnlineRealizes` |
| `ILResidual.same_state_req`、`ILResidual.state_res` | 到达同一运行状态的前缀剩余等价；剩余由状态决定 | `OnlineRealizes` |
| `ILResidual.state_lower_bound`、`ILResidual.state_count_bound`、`ILResidual.unbounded_not_finite` | `k` 个两两不等价活前缀 ⇒ 至少 `k` 个可达运行状态；无界 ⇒ 无有限状态实现 | 任意正确解码器 |
| `ILResidual.rt_realizes`、`ILResidual.rt_finite` | 合法剩余表给出有限状态在线实现 | 非空、前缀、一致 |
| `ILResidual.rt_minimal` | 约化剩余表的解码器达到状态下界；活前缀恰与一个代表等价 | 非空、前缀、一致 |
| `ILResidual.compress_const`、`ILResidual.compress_view`、`ILResidual.reject_free` | `{00, 10}`：常量观察最小 2 态（前缀构造 3 态），不同观察最小 3 态；拒绝策略不唯一 | 见证 |
| `ILResidual.finite_state_char` | 有限状态可实现：必要条件（码性质、精确码表、剩余类有界）与充分条件（剩余表） | — |
| `ILCompute.shorten`、`ILCompute.table_ok` | 首次提交前可达的状态由短于状态数的字达到；有限状态解码器给出合法剩余表 | 有限字母表 |
| `ILCompute.finite_state_iff` | 有限状态在线可实现 ⇔ 三条码性质 ∧ 存在剩余表 | 有限字母表（`ILCompute.byte_fin`） |
| `ILCompute.offline_downward`、`ILCompute.lp_online`、`ILCompute.separation_iff` | 离线可实现对子语言封闭；`{0ⁿ1 \| P(n)}` 在线可实现 ⇔ `P` 可判定；该族中离线/在线分离 ⇔ 存在不可判定谓词 | — |
| `ILCompute.prompt_ext_dec`、`ILCompute.prompt_char` | 即时拒绝可实现 ⇔ 在线可实现 ∧ 非空前缀可延伸性可判定 | — |
| `ILCompute.lq_separation` | `{0ⁿ1 0ᵐ1 \| Q(n,m)}` 总是在线可实现；`∃m Q` 不可判定时不能即时拒绝 | — |
| `ILCompute.realizability_hierarchy` | IL-III 可实现性层次汇总 | — |
| `ILProfile.be_spec_mono`、`ILProfile.pers_up`、`ILProfile.strong_up`、`ILProfile.weak_down` | profile 序上接受单调（观察与剩余不变）；Persistent、Strong 向上传播，Weak 向下传播 | `profile_le` |
| `ILProfile.ilp_strict`、`ILProfile.ils_strict`、`ILProfile.ils_ilp_spec` | `fam_spec` 的 Persistent、Strong 语言等于 `strict` 的；二者在 `fam_spec` 上相等 | 任意写出 |
| `ILProfile.ilw_lenient`、`ILProfile.weak_strict_not_all`、`ILProfile.pers_lenient_not_all` | Weak 语言等于 `lenient` 的；两个代表不能互换 | 任意写出 |
| `ILProfile.be_spec_suffix`、`ILProfile.pers_once`、`ILProfile.once_not_pers` | 每个 profile 后缀稳定；后缀稳定时 Persistent ⇔ 单次完整解析；否则不然 | — |
| `ILProfile.ilp_spec_char`、`ILProfile.ilp_dec_ok` | `ILp fam_spec w ⇔ be_spec strict (qw_bytes w) = Some (观察, [])`；可执行判定正确且完备 | 任意写出 |
| `ILProfile.rfc_reduction` | IL-IV-A 汇总 | — |
| `ILSender.ilp_closed`、`ILSender.ils_closed`、`ILSender.ilw_closed` | 三层 IL 对观测等价 `oeq`（字节与观察相同）封闭 | 任意族 |
| `ILSender.sat_least`、`ILSender.sat_sub_iff`、`ILSender.sat_ok_ilp` | `Sat L` 是包含 `L` 的最小 `oeq` 封闭语言；饱和之间的包含 ⇔ 字节+观察投影包含；`Sat qw_ok ⊆ ILp fam_spec` | — |
| `ILSender.repr_strict`、`ILSender.ok_loc`、`ILSender.loc_sat`、`ILSender.loc_strict` | 对象层 `qw_ok ⊊ qw_ok_loc ⊊ Sat qw_ok`，投影相同（块长写出器、字段切分） | — |
| `ILSender.proj_bridge`、`ILSender.sat_ilp_iff` | 同一 `ILp B` 内字节包含 ⇔ 字节+观察包含；`Sat L = ILp B` ⇔ 字节投影包含 | `B` 有成员，`L ⊆ ILp B` |
| `ILSender.sat_ok_strict` | `Sat qw_ok ⊊ ILp fam_spec`：OWS 字段值、无内容 CONNECT、大写 `CHUNKED` | — |
| `ILSender.qlen_char`、`ILSender.chunk_char` | 规范 Content-Length / chunked 片段上 `ILp fam_spec = Sat qw_ok`，等于显式条件；`hx_ok`、`target_ok`、`host_ok`、帧一致性由 Persistent 推出 | 片段前提（`il-v8.md` 第 7、8 节） |
| `ILSender.sender_il_char` | IL-IV-B 汇总 | — |
| `ILSyntax.obs_req_bridge`、`ILSyntax.ilp_obs` | `ObsReq x v`（`Req strict` 的观察投影）⇔ `be_spec strict x = Some (v, [])`；`ILp fam_spec w ⇔ ObsReq (qw_bytes w) (qw_view w)` | 任意写出 |
| `ILSyntax.ilp_proj_char`、`ILSyntax.x10_not_repr` | `ILp fam_spec` 的字节+观察投影 = 可表示 ∩ `ObsReq`；HTTP/1.0 请求被接受但不可表示 | — |
| `ILSyntax.send_sound`、`ILSyntax.send_complete`、`ILSyntax.sat_send` | 独立发送语法 `SendBO`：`qw_ok` 写出满足它；满足它的字节+观察可构造性地重建为原始字节相等的 `qw_ok` 写出；`Sat qw_ok` 由它刻画 | — |
| `ILSyntax.consistency_needed`、`ILSyntax.consistency_bytes` | 块长一致性在对象层与字节层都必要 | — |
| `ILSyntax.send_free_obs`、`ILSyntax.sat_ilp_decl` | 发送语言（不要求一致性）包含于接收语言，在声明式层直接证明 | — |
| `ILSyntax.syntax_char` | IL-IV-C1 汇总 | — |
| `ILRecv.recv_sound`、`ILRecv.recv_complete`、`ILRecv.recv_obs` | 独立接收语法（语法树 `rtree`、合法性 `RValid`，不经 `Req`、`Head`、`Body`、`pline`、`line`）：`RecvBO x v ⇔ ObsReq x v` | — |
| `ILRecv.ilp_recv` | `ILp fam_spec w ⇔ RecvBO (qw_bytes w) (qw_view w)` | 任意写出 |
| `ILRecv.tree_unique` | 接收语法无歧义：合法树由产出唯一决定 | — |
| `ILRecv.send_canon` | `SendBO x v ⇔ RecvBO x v ∧ Canonical x`；`Canonical` 是语法树上的七个子句，不引用 `SendBO`、`qw_ok`、`Sat`、IL | — |
| `ILRecv.recv_gap`、`ILRecv.ilp_gap` | `RecvBO \ SendBO = RecvBO ∩ ¬Canonical`；`proj_bo (ILp fam_spec) \ SendBO = Repr ∩ RecvBO ∩ ¬Canonical` | — |
| `ILRecv.canon_classes`、`ILRecv.gap_classes`、`ILRecv.classes_independent` | 缺口按七个显式类穷尽覆盖；每类都有只违反它的合法树（类可重叠） | — |
| `ILRecv.w_ows_gap`、`ILRecv.w_conn_gap`、`ILRecv.w_tec_gap`、`ILRecv.w_ext_gap`、`ILRecv.w_trl_gap`、`ILRecv.w_ext_not_sat` | 五类各有 Persistent 而不在 `SendBO` 中的写出；`w_ext` 不在 `Sat qw_ok` 中 | — |
| `ILRecv.repr_version`、`ILRecv.class_status` | 版本类没有可表示成员；块长类的见证 `x_inc` 在 `RecvBO \ SendBO` 中，可表示性未判定 | — |
| `ILRecv.recv_closure` | IL-IV-C2 汇总 | — |
| `ILDecode.rvalid_b_iff` | 树检查器精确：`rvalid_b T = true ⇔ RValid T` | — |
| `ILDecode.decode_sound`、`ILDecode.decode_complete`、`ILDecode.decode_iff` | `decode_tree x = Some T ⇔ RValid T ∧ ryield T = x`（保持原始字节） | — |
| `ILDecode.recv_tbl_exact`、`ILDecode.recv_dec` | 接收语言的精确码表；成员可判定 | — |
| `ILDecode.send_tbl_exact`、`ILDecode.qw_ok_table`、`ILDecode.sat_table` | 发送语言的精确码表，同时是 `qw_ok`、`Sat qw_ok` 的精确码表 | — |
| `ILDecode.recv_code_of`、`ILDecode.recv_code`、`ILDecode.send_code`、`ILDecode.ilp_code` | 被接收语言读出的写出语言都是码字非空（没有空码字）、观察一致的前缀码 | — |
| `ILDecode.recv_online`、`ILDecode.send_online`、`ILDecode.qw_ok_online`、`ILDecode.sat_online` | 在线可实现（零前瞻、末字节提交、任意输入可靠；缓存无界） | — |
| `ILDecode.ilp_online_iff`、`ILDecode.ilp_not_recv_tbl` | `ILp fam_spec` 在线可实现 ⇔ 有精确码表；`recv_tbl` 不是它的码表（`Repr` 的判定未完成） | — |
| `ILDecode.decode_closure` | IL-IV-D1 汇总 | — |
| `ILResource.wl_ok`、`ILResource.wl_bytes` | 任意正文的规范 Content-Length 写出族，头部只依赖长度 | — |
| `ILResource.frame_sep`、`ILResource.frame_states`、`ILResource.frame_bits` | 剩余长度不同则剩余不等价；正文长度 `N` 需至少 `N` 个可达状态、`⌈log₂ N⌉` 比特 | 语言为前缀码且含长度 `N` 的码字；任意观察 |
| `ILResource.frame_not_finite`、`ILResource.frame_upto` | 长度无上限时没有有限状态解码器；长度上限 `N` 的子语言仍需 `N` 个状态 | 同上 |
| `ILResource.obs_sep`、`ILResource.obs_states`、`ILResource.obs_bits` | 完整观察下，长度 `n+1` 的正文需至少 `256ⁿ` 个可达状态、`8n` 比特 | 语言观察一致且含全部该长度正文 |
| `ILResource.qw_ok_seps`、`ILResource.sat_seps`、`ILResource.ilp_seps`、`ILResource.recv_seps`、`ILResource.send_seps` | 两类分离性质在五个语言中各自成立 | — |
| `ILResource.boundary_online`、`ILResource.resource_closure` | 常量观察下 `qw_ok` 在线可实现；IL-IV-D2 汇总 | — |
| `ILRepr.fields_collapse`、`ILRepr.chunks_collapse`、`ILRepr.repr_iff_frepr` | 字段列表、块列表可塌缩为至多一个（字节相同）；`Repr ⇔ FRepr`，`FRepr` 只量化有限数据 | — |
| `ILRepr.frep_bound`、`ILRepr.repr_bounded` | 存在大小不超过输入长度的表示（观察正文除外） | — |
| `ILRepr.repr_b_spec`、`ILRepr.repr_dec` | `Repr` 可判定（穷举切分点，不高效） | — |
| `ILRepr.ilp_tbl_exact`、`ILRepr.ilp_exact_table` | `ILp fam_spec` 的精确码表：`ilp_tbl x = Some v ⇔ Repr x v ∧ RecvBO x v` | — |
| `ILRepr.ilp_online`、`ILRepr.ilp_online_not_finite` | `ILp fam_spec` 在线可实现，且没有有限状态实现 | — |
| `ILRepr.x_inc_repr`、`ILRepr.x_inc_ilp_gap` | `x_inc` 可表示（长度行含 CRLF 的写出），块长类在 `ILp fam_spec \ SendBO` 中有见证 | — |
| `ILRepr.repr_classes` | 除版本类外，每个规范性类都有只违反它的 Persistent 写出；版本类没有 | — |
| `ILRepr.repr_closure` | IL-IV-D3 汇总 | — |
| `ILWeak.weak_close_redundant`、`ILWeak.weak_exact` | 后缀稳定时 `weak_at` 的关闭分支多余：每个接受的延伸读出观察且恰好停在边界 | 接收者后缀稳定 |
| `ILWeak.f_spec_acc`、`ILWeak.f_spec_rej`、`ILWeak.f_spec_sfx`、`ILWeak.f_spec_trim` | 每个 profile 的 `spec` 满足 `AccStable`、`RejStable`、`Sfx`、`Trim` | — |
| `ILWeak.pref_closed`、`ILWeak.pref_idem`、`ILWeak.ext_residual` | 前缀闭包对前缀封闭、幂等；`Ext` 与 IL-III 剩余的关系 | — |
| `ILWeak.acc_ext`、`ILWeak.leftover_dead`、`ILWeak.ext_pending` | 接受的输入可延伸 ⇔ 无剩余；有剩余则不可延伸但非注定失败；可延伸而未完整接受 ⇒ 等待 | 抽象性质 |
| `ILWeak.rej_doomed`、`ILWeak.doomed_dead`、`ILWeak.doomed_iff`、`ILWeak.pending_dead_doomed` | 拒绝 ⇒ 注定失败 ⇒ 不可延伸；注定失败 ⇔ 不可延伸且未接受；等待时不可延伸 ⇔ 注定失败 | 抽象性质 |
| `ILWeak.weak_char`、`ILWeak.weak_cases`、`ILWeak.weak_live` | Weak ⇔ 恰好接受 ∨ 注定失败；三分支形式的等待分支是不可延伸；`Live` 下一次解析决定 | 抽象性质 |
| `ILWeak.ilw_char`、`ILWeak.ilw_pers_or_doomed`、`ILWeak.ilw_cases` | `ILw fam_spec` = `lenient` 的 Persistent 语言 ∪ 注定被拒；等待分支为 `¬ Extendable lenient` | — |
| `ILWeak.weak_dec_of`、`ILWeak.dead_dec_of`、`ILWeak.weak_pi1` | Weak 可判定 ⇔ 等待输入上不可延伸性可判定；Weak 是可判定矩阵上的全称命题 | 抽象性质 |
| `ILWeak.ilw_b_ok`、`ILWeak.ilw_live_dec` | 以不可延伸性判定为参数的精确判定函数；`LiveP lenient` 下无需参数 | 参数在等待输入上正确 / `LiveP lenient` |
| `ILWeak.http_pending_ext`、`ILWeak.http_leftover` | `lenient` 上等待且可延伸的输入；接受后留剩余、不可延伸而非拒绝的输入 | — |
| `ILWeak.sep_acc`、`ILWeak.sep_trim`、`ILWeak.sep_rej`、`ILWeak.sep_sfx`、`ILWeak.sep_live` | 四个性质各自必要；四者不推出 `Live` | — |
| `ILWeak.weak_closure` | IL-IV-E1 汇总 | — |
| `ILPending.spec_pending_more`、`ILPending.oof_zero` | 标准 fuel 下 `ONeedMore ⇔ More`；fuel 0 时 `OutOfFuel` 可达 | — |
| `ILPending.pending_never_accepts`、`ILPending.pending_low_fuel`、`ILPending.settled_fuel` | 等待的输入在任何 fuel 下都不被接受，较小 fuel 下不被判定；已判定的结果在更多 fuel 下不变 | — |
| `ILPending.lacc_spec`、`ILPending.extendable_rel` | 由 `Req` 定义的接受语言与 `spec` 一致；`Extendable` 是它的前缀闭包 | — |
| `ILPending.semwait_pending` | 接受语言的真前缀都被报告为 `ONeedMore` | — |
| `ILPending.pending_char` | 等待时语义等待 ⇔ 可延伸，不可延伸 ⇔ 注定失败 | — |
| `ILPending.conn_doomed`、`ILPending.conn_not_extendable` | 未完成的 Connection 值中有控制字符（非 NUL、CR、LF、HTAB）时，任何延伸都不被接受 | 任意 profile |
| `ILPending.x_conn_pending`、`ILPending.x_conn_doomed`、`ILPending.x_conn_not_dead` | `x_conn` 在 `lenient`、`strict` 下等待，不可延伸，且不是 `HeadDead`、`BodyDead` | — |
| `ILPending.not_live_lenient`、`ILPending.not_live_strict` | `LiveP lenient`、`LiveP strict` 不成立 | — |
| `ILPending.ilw_dec_of_dead`、`ILPending.dead_dec_of_ilw`、`ILPending.qw_bytes_not_onto` | 写出上 Weak 可判定 ⇔ 等待像上不可延伸性可判定；`qw_bytes` 非满射 | — |
| `ILPending.ilw_b_sound`、`ILPending.ilw_b_complete`、`ILPending.conn_b_doomed`、`ILPending.ilw_sandwich` | `ilw_b` 的可靠下近似与完备上近似；`conn_b` 是可靠的可判定死亡检测 | 死亡检测可靠 / 完备 |
| `ILPending.pending_closure` | IL-IV-E2-A 汇总 | — |
| `ILDecide.semwait_doomed_disjoint`、`ILDecide.pending_nn`、`ILDecide.pending_split_lem` | 等待时语义等待与注定失败互斥、并集不可否定；析取需要排中律 | 析取：`Extendable` 的排中律 |
| `ILDecide.ext_nn`、`ILDecide.nnn_ext` | `Ext ⇒ ¬¬Ext`，`¬¬¬Ext ⇔ ¬Ext` | — |
| `ILDecide.qw_head_ended`、`ILDecide.pend_body` | 写出的字节总含完整头部；`lenient` 在写出上只在正文中等待 | — |
| `ILDecide.conn_not_ended`、`ILDecide.conn_not_write` | 死亡等待族 `conn_pre r` 头部未结束，不是任何写出的字节 | `r` 不含 LF |
| `ILDecide.wait_classes`、`ILDecide.len_wait_ext` | 头部结束后等待于 Content-Length 或 chunked 正文；前者总可延伸 | `HeadEnded` |
| `ILDecide.ilw_len_decided`、`ILDecide.ilw_chunk_only` | Content-Length 等待的写出不是 Weak 成员；其余等待写出在 chunked 正文中 | — |
| `ILDecide.dom_len_iff`、`ILDecide.ilw_decide_len` | 在可判定片段 `dom_len` 上 `ilw_b (fun _ => false)` 精确 | — |
| `ILDecide.compose_consistent`、`ILDecide.compose_exact` | 可靠的正、负半测试互不冲突，任一触发处精确 | 两测试可靠 |
| `ILDecide.pos_cert_iff`、`ILDecide.neg_cert_sound` | 正证书 ⇔ 可延伸；负证书推出注定失败与不可延伸 | — |
| `ILDecide.ilw_dec_cert_sound`、`ILDecide.ilw_dec_cert_exact` | 带证书的 Weak 判定处处可靠，在覆盖域上精确 | `Covered`（精确性） |
| `ILDecide.w_lenp_decided`、`ILDecide.w_chkp_cert` | Content-Length 等待与 chunked 等待的写出见证 | — |
| `ILDecide.decide_closure` | IL-IV-E2-B 汇总 | — |
| `ILExec.be_mr_audit`、`ILExec.proj_exec_split` | 现有嵌入 `be_mr` 把 IL 的 `None` 执行为拒绝；投影相同的读取器在空连接上一个关闭、一个等待 | — |
| `ILExec.keep_spec`、`ILExec.be_mr_keep`、`ILExec.keep_norm` | `pkeep (spec_view_mr q) = be_spec q`；`be_mr ∘ pkeep` 恰好清除关闭标志、把等待变成拒绝 | — |
| `ILExec.carrier_qstream`、`ILExec.faithful_vmap`、`ILExec.vmap_not_lift` | 载体即 `qstream`；完整请求下的忠实投影到三元组观察，反之不成立 | — |
| `ILExec.strong_accall`、`ILExec.strong_accall_close`、`ILExec.fam_accall`、`ILExec.accall_not_strong` | Strong（`pkeep` 或 `pclose`）推出 `ESObsDec.AccAll`；`AccAll` 严格更弱 | — |
| `ILExec.es_contract_iff`、`ILExec.es_contract_greatest`、`ILExec.fam_es_contract` | `faithful_tr ∧ accept_stable ∧ AccAll` ⇔ `pkeep` 下 `CompatP` ∧ 稳定；`ILp` 是 ES 合同成立的最大写出类 | `WF`、稳定（最大性） |
| `ILExec.faithful_iff_weak`、`ILExec.drain_strong_not_faithful` | 忠实 ⇔ `WF` ∧ `pclose` 下 `ILw` ∧ `CloseOK`；没有 `CloseOK` 时 Strong 也不推出忠实 | — |
| `ILExec.es_contract_strong_close` | ES 合同推出 `pclose` 下的 Strong | — |
| `ILExec.il_trace_safe`、`ILExec.il_trace_safe_w`、`ILExec.spec_il_trace` | IL 兼容加稳定性推出 `CompTrace` 每个可达状态的前缀与边界不变式 | 稳定；Weak 形式另需 `CloseOK` |
| `ILExec.il_exec_o2`、`ILExec.il_amo_safe`、`ILExec.spec_il_exec_o2` | O2 级精确可执行重试策略；AMO 可靠策略不超出 `SafeRetry` | 稳定；每个逻辑请求可写（AMO） |
| `ILExec.pers_close_noclose`、`ILExec.pers_close_iff_stable` | `pclose` 持久 ⇔ `pkeep` 持久且从不以关闭接受 | 稳定（等价） |
| `ILExec.cl_at_most_one`、`ILExec.cl_not_pers_close`、`ILExec.cl_contrast` | 总是关闭的 RFC 读取器满足 ES 合同与 `pkeep` 下 `ILp`，每次运行至多提交一个请求 | — |
| `ILExec.unstable_pers`、`ILExec.rej_faithful_stable`、`ILExec.assumption_audit` | 稳定性、`CloseOK`、后缀接受、`AccAll`、不关闭各自不可省略 | — |
| `ILExec.exec_closure` | IL-V-A 汇总 | — |
| `ILSD.recm_rem_recf` | 以解析器剩余定义的消息结束 `me_rem`：任意执行的 SD 消息记录等于消费记录 | — |
| `ILSD.rem_faithful_iff`、`ILSD.pers_nodiscard`、`ILSD.pers_msgfaithful` | 忠实读取器上 `MsgFaithful (me_rem) ⇔ NoDiscard`；`pkeep` 下 Persistent 推出它 | 忠实；稳定（`pers_msgfaithful`） |
| `ILSD.stable_msgstable` | `accept_stable` 推出 `MsgStable (me_rem)` | — |
| `ILSD.sd_safe_me` | 任意满足两前提的 `me`：`ProvFree`、`HopSI`、`Exclusive`、无 `BoundaryViolation` | 忠实、稳定、写出非空 |
| `ILSD.il_sd_safe`、`ILSD.il_sd_boundary` | Persistent 兼容加稳定性：每次执行 `ProvFree`、`HopSI`、`Exclusive`、无 `BoundaryViolation`，消息记录等于消费记录 | 稳定 |
| `ILSD.strong_stable_pers`、`ILSD.il_sd_safe_strong` | 稳定性下 `pkeep` 的 Strong 等于 Persistent，Strong 足以推出 SD 边界安全 | `WF`、稳定 |
| `ILSD.il_sd_safe_w`、`ILSD.skip_needs_me` | Weak 层需外部给出消息结束；`mr_skip1` 忠实、稳定、Weak，`me_rem` 不忠实 | `CloseOK`、稳定、给定 `me` |
| `ILSD.spec_sd_safe`、`ILSD.spec_sd_safe_sub`、`ILSD.spec_sd_ok`、`ILSD.spec_sd_sat` | 每个 RFC profile 在 `ILp fam_spec`、`qw_ok`、`Sat qw_ok` 上的 SD 边界安全 | — |
| `ILSD.e2e_recv` | 从独立接收语法 `RecvBO` 到任意 profile 每次执行的前缀不变式、`ProvFree` 与无 `BoundaryViolation` | — |
| `ILSD.integrity_boundary` | 边界安全不推出观察之外的内容正确、持续读取；Weak 层缺消息结束 | — |
| `ILSD.sd_closure` | IL-V-B 汇总 | — |
| `ILConsolidate.il_e2e_recv`、`ILConsolidate.il_e2e_send` | IL v1.0 主定理：独立接收（发送）语法的写出，任意 RFC profile 的每次执行前缀一致、`ProvFree`、无 `BoundaryViolation` | — |
| `ILConsolidate.il_sd_safe_main`、`ILConsolidate.il_integrity_boundary`、`ILConsolidate.il_es_contract`、`ILConsolidate.il_greatest`、`ILConsolidate.il_online_char`、`ILConsolidate.il_recv_grammar`、`ILConsolidate.il_send_canon` | IL v1.0 统一入口中的代表陈述（各以原定理为证明，由 `il-freeze.py` 冻结） | 同原定理 |
