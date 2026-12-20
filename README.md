# fv-http

用 Rocq 形式化 HTTP 报文分帧与请求走私。本项目只做形式化证明和模型中的见证，不直接产出请求走私漏洞或 PoC，不在真实软件或真实环境中复现走私，也不搭建复现环境；但项目构建的形式化基础和发现，应当能为安全专家寻找潜在漏洞提供线索。

## 研究成果概览

**要解决的问题。** 两个 HTTP 组件对同一串字节切出不同的请求边界时，就会发生请求走私：前端以为转发了一条请求，后端却读出两条，或者读出一条前端没有发出的请求。本项目回答三个问题：

1. 什么是走私？要有一个与协议无关、可以机器检查的定义。
2. 什么条件下不会走私？要从 RFC 一路证到具体实现的组合，并说明结论在更现实的执行下还成立多少。
3. 读不到源码时还能保证什么？

**原创理论结果。**

- **与协议无关的走私定义（SD v1.0，冻结）。** 一跳走私是读方提交的请求不能归属任何写方报文，或者两次提交共用一个起点（`BoundaryViolation`）；链级走私是某一跳发生走私（`ChainSmuggling`）。这个定义在良构 HTTP/1.1 上与经典的 K3 定义等价（`SDConsolidate.h1_msg_boundary`），所以是保守扩展；它是请求完整性违反的真子类（`SDConsolidate.corruption_strict`）。总结见 [`docs/smuggling-theory-summary.md`](docs/smuggling-theory-summary.md)。
- **定义充分性（DA）。** 从不引用 SD 定义的五个独立安全原则出发，在共享载体上重新推出 SD 的判定，并给出每个前提必要性的反例。独立的事件表示在 H1、H2、H3 上都与 SD 载体一致（`DAAbs.evsafe_iff`、`DAMux.msafe_iff`、`DAH3Obs.h3_obs_equal`）。对外部文献（RFC 9112、CWE-444、PortSwigger、T-Reqs 等）：SD 刻画的是现象层；`BoundaryViolation` 恰好分解为三种文献读法（`DAExternal.bv_iff_readings`），其中 ¬`HopSI` 与多数现象层定义有条件对应，¬`Exclusive` 是 SD 主动引入的身份唯一性扩展（[`docs/da-external-v2.md`](docs/da-external-v2.md)）。
- **执行语义（ES）。** 把 SD 的一对一立即转发扩展为异步 FIFO、部分写入与连接关闭、顺序重试，证明链级安全结论迁移到这些执行上（`ESChainAsync.es_h2_async`、`ESAbortChain.es_h2_xboundary`、`ESRetryConc.es_z_safe`）。其中证明了重复提交不是走私：每条连接都边界完整时，任意重试仍可重复提交（`ESRetryWitness2.i_dup`）。对只能看到观察历史的前端，按观察层级（只看自己、交付反馈、关闭信息、提交确认）给出了最大可靠重试策略的可执行精确判定（`ESObsDec.es_exec_o01`、`ESObsDec.es_exec_o2`、`ESObsDec.es_exec_o3`），并证明在读方接受完整请求时，相对于逻辑至多一次的最大策略与它一致（`ESObsDec.es_amo_ks`）。DA 的 H1 历史类的反向可达性（O-a′）按层级回答：满足读方合同的执行恰好产生“第 j 条消息就是第 j 次写入”的历史（`ESReach.contract_layer`），它严格小于 `H1Rep`；一个不满足合同的固定读方能产生每个 `H1Rep` 历史（`ESReach.h1rep_layer`）；DA 的结论在前者上与执行双向一致（`ESReach.da_to_es`、`ESReach.es_to_da`）。在有限连接池中（多条连接交错、一条连接按 FIFO 承载多个请求），逐连接的边界安全不足以推出连接池安全；加上连接隔离与可靠的提交记录后，每个后端提交都有全局来源（`ESRes.compose_provenance_sound`），加上分配完整性与不重复的提交记录后，没有请求被提交两次（`ESRes.compose_amo_unique`），并且这些前提在模型的每个可达状态上都已证明（`ESPool.es_pool_safe`）；逐连接 SD 边界安全只约束位置，推不出来源（`ESResWitness.w_sd_not_prov`）。只保存 `N` 个槽位、按代次复用槽位的资源模型精化到这个逻辑连接池（`ESRes.res_sim_step`），全局来源、至多一次与逐连接 SD 安全通过精化迁移到只用运行态陈述的性质上（`ESRes.res_safe`、`ESRes.res_sd`）；复用槽位而不清除旧状态会破坏来源（`ESResWitness.w_stale`）。多个客户端共享持久连接时（每个客户端内 FIFO 派发、客户端之间任意交错），每个后端提交恰有一个来源，属于唯一的客户端，并与该客户端自己的请求相关（`ESShare.share_prov`、`ESShare.share_amo`）；同一客户端在同一连接上的请求按客户端顺序完成，跨连接则不保证（`ESShare.share_client_order`、`ESShareWitness.cross_conn_inversion`）。客户端共享与有限槽位复用同时存在时，统一模型分别被共享模型和资源模型模拟，两条到连接池的路径在共同观察上一致（`ESUnify.unify_obs_full`），来源、至多一次与运行时身份由两边已有结论联合迁移而来，没有对统一模型重新做归纳（`ESUnify.unify_safe`）。在这个统一模型上加入响应方向（逐槽位、逐代次的等待队列，中间响应与最终响应），交给客户端的响应恰好对应一个请求，并且那个请求就是该客户端发出的（`ESResp.resp_owner`），其中交付目标与对应关系来自不同的执行记录；一个请求至多一个最终响应（`ESResp.resp_final_unique`），同一（槽位，代次）上按请求顺序交付（`ESResp.resp_order`），跨槽位则不保证（`ESRespWitness.resp_cross_slot`）。再给响应加上独立于前端队列的后端生成来源：后端在（槽位，代次）上按自己读到的提交生成响应，每个交付的响应恰有一个生成它的请求，并且这个请求由交付目标客户端发出（`ESGen.gen_e2e`），生成来源与前端队列给出的对应一致（`ESGen.gen_queue`）；后端按提交生成响应是模型中的合同，不是从实现推出的。最后把响应换成字节：后端用 RFC 写方写出字节（可以分多次刷出、把一个响应切开），前端用 RFC 参考读方 `spec_resp` 按自己派发的请求方法解析，在不完整的前缀上读不出东西（`ESBytesRFC.rfc_online`）；一次读取恰好消耗一个已生成响应的写入并读回它，字节流中每个位置唯一属于一个响应（`ESBytes.bread_exact`、`ESBytes.bytes_owned`），端到端归属在字节层成立（`ESBytes.bytes_e2e`）；协议切换（101）或“Connection: close”之后前端不再按 HTTP 读该连接（`ESBytesRFC.rfc_tunnel_stops`、`ESBytes.stop_no_read`）。ES-V-H 处理读不完的交换：每个已派发请求处于等待、部分、完成、终止之一，只按一个方向推进，终止的请求永远不会完成（`ESLife.blife_adv`、`ESLife.bterm_not_completed`）；读方返回停止时下一状态停止，HTTP 中停止恰好是关闭或隧道（`ESTerm.reader_stop_next`、`ESTermRFC.rfc_stop_scope`）；以关闭定界的响应需要独立的 EOF 合同 `RdEof`，分帧合同推不出它（`ESTermRFC.online_not_eof`），在该合同下它只在后端关闭后读出且是连接上最后一个写入（`ESTerm.cls_last`）；完成的请求有唯一的最终响应，并在请求与响应都用 RFC 序列化与解析的完整 HTTP 实例中无额外前提地成立（`ESLife.done_e2e`、`ESTermRFC.ht_done_e2e`）。ES-V-I 把两个方向闭合在同一条执行上：字节层的一条执行同时投影为请求方向与响应方向的历史（`ESJoint.joint_trace`），每个提交经派发位置对应唯一的（槽位，代次，序号），提交、后端提交、生成与交付都指向同一个身份（`ESJoint.JId`、`ESJoint.id_generated`）；提交的状态分为未提交、排队、等待、部分、完成、终止，排队与派发互斥，正常关闭不改变状态，清除槽位或读方停止使该槽位的请求进入终态，重开后旧请求保持终态（`ESJoint.dispatched_partition`、`ESJoint.wipe_bidir`、`ESJoint.reopen_bidir`）；总定理在外部合同下对任意有限执行前缀给出联合不变量、完成请求的端到端交付与状态单调，完整 HTTP 实例中合同全部已证（`ESJointMain.es180_joint`、`ESJointMain.ht_joint_main`）。一个提示线索：读方停止之后前端仍可把排队的请求派发到同一连接，这个请求从排队直接终止（`ESJointWitness.jt_run_stopped`、`INVJLife.jdispatch_stopped`）。提前 EOF 只证明了“任何不重开的有限延长中不完成”与“存在一条一直等待的无限执行”（`ESJoint.drained_never_done`、`ESJoint.idle_forever`），没有无限执行上的活性结论。HTTP/1.1 部分到此暂时闭合。ES-VI-A 开始 HTTP/2：多个请求共享一条连接、交错执行、乱序完成的抽象流模型中，流的身份是（连接槽位，代次，Stream ID），提交保留 HTTP/1.1 模型中的原始身份；任意有限交错执行中每个流的投影是合法生命周期运行，每个交付交给发出其所有者的客户端，每个提交完成时恰好收到一个最终响应（`ESMuxMain.es190_mux`）；不同流上的流级事件可以交换（`ESMux.local_commute`），但开流与结束流的事件之间经连接级共享状态相互影响，不能一概交换（`ESMuxWitness.final_enables_start`）；后提交的请求可以先完成（`ESMuxWitness.mx_reverse`）；Stream ID 不是流的身份，连接重建后会被另一个请求复用（`ESMuxWitness.sid_not_identity`）。抽象流状态与 RFC 9113 第 5.1 节的状态机对应（`ESMuxRFC.rfc_sim`），完整的 HTTP/2 帧语义实例留给后续阶段。ES-VI-B 加入终止语义：客户端与服务端各自发起的流重置、GOAWAY 与 Last-Stream-ID、连接的正常、排空、关闭三种状态，以及本地重置后仍在途的帧（到达、连接级更新、应用层交付分开，在途帧没有交付，`ESMuxTerm.late_no_delivery`）；执行状态与处理证据分开，证据分为确定未处理、可能已处理、响应完成，重置本身不推出未处理（`INVMuxTerm.evid_rst_possible`），关于服务端实际行为的结论只在显式的协议遵守合同 `Honest` 下成立（`INVMuxTerm.evid_unproc_sound`、`INVMuxTerm.evid_possible_open`、`INVMuxTerm.unproc_needs_contract`）；GOAWAY 的界只能下降，界低于已完成的流时没有任何合同成立（`ESMuxTermWitness.tw_contradiction`）；总定理见 `ESMuxTermMain.es200`。ES-VI-C 加入流量控制：发送方与接收方各自的连接级与流级窗口（取值于整数，流窗口可为负）、DATA、WINDOW_UPDATE、SETTINGS_INITIAL_WINDOW_SIZE 与双向在途队列；两端窗口之差恰是在途部分（`ESFlowMain.conn_accounting`、`ESFlowMain.str_accounting`），接收方连接窗口从不为负（`ESFlowMain.rcw_nonneg`），重置后在途的 DATA 照常消耗窗口而不交付（`ESFlowMain.recv_accounting`）；可执行性、状态等价、观察等价三种交换性分开定义，后两者互不蕴含（`ESFlowWitness.fw_state_not_obs`、`ESFlowWitness.fw_obs_not_state`），同一连接上不同流的两个 DATA 两种顺序都可执行当且仅当连接窗口覆盖两者（`ESFlowMain.send_send_enab_iff`），共享窗口的竞争使两个各自可执行的事件不可交换（`ESFlowWitness.fw_race`）；资源模型的执行投影到 ES200（`ESFlowMain.es210_es200`）。
- **闭源 Profile（Profile v2，冻结）。** 观测只能缩小候选，不能独立确立实现的语义（`UpperEvidence.consistency_not_coverage`）；契约、观测记录和比较证书给出后，上界、扩展上界、生命周期安全与最优参考的认证都有机器证明（`ProfileV2.profile_v2_baseline`）。总结见 [`docs/profile-research-summary.md`](docs/profile-research-summary.md)。
- **统一不变量框架（INV）。** 在任意带标签迁移系统上定义不变量、归纳性、历史与事件性质和精化迁移：归纳不变量是不变量，每个不变量都有归纳的加强（`INVCore.inv_iff_strengthen`），归纳性对弱化不封闭（`INVCore.ind_not_weaken`）；历史不变量与事件安全是历史扩展系统的状态不变量（`INVCore.hist_iff`）；抽象不变量经带停顿或多步的前向模拟迁移（`INVCore.inv_transfer_star`）。连接池、资源池与共享连接模型都接入了这个框架（`INVPool.res_fwdsim`、`ESShare.share_inv`）。第二阶段处理模型之间的组合：带停顿或多步的前向模拟可以复合（`INVCompose.fwdsim_star_compose`），一个系统的两个抽象的不变量可以联合迁移（`INVCompose.joint_bridge`），但两条模拟分别存在不保证它们的观察相容（`INVCompose.proj_incompatible`）；循环依赖只能放在前状态上（`INVCompose.simultaneous_inv`、`INVCompose.post_cycle_unsound`）。第三阶段加入事件对应（唯一归属、至多一次、有限前缀上的部分匹配）与保持观察的模拟：抽象系统上的观察迹性质迁移到具体系统，不需要具体系统的任何不变量（`INVEvent.trace_transfer`），而只保持状态的模拟不迁移迹性质（`INVEvent.state_sim_not_trace`）。第四阶段处理多段事件对应：唯一归属沿两段对应复合（`INVChain.owned_comp`），两段都至多一次时组合也至多一次（`INVChain.amo_comp`），中间层一对多（一个请求有中间响应和最终响应）时组合不再至多一次（`INVChain.amo_comp_fails`），限制到终态中间事件后恢复（`INVChain.amo_terminal`），并用于把响应的生成来源接到请求来源（`ESGen.gen_owned`）。第五阶段给事件加上位置与区间：首尾相接的区间中每个位置恰好属于一个区间，唯一、覆盖、顺序互不蕴含（`INVInterval.tiling_owned`），并经适配器得到 SD 的结构完整性（`INVInterval.tiling_si`）；至多一次沿任意长度的链成立，一对多的层限制到终态事件后也成立（`INVInterval.amo_chain_terminal`）；观察保持的模拟可以复合（`INVInterval.obsfwdsim_compose`）。第六阶段处理义务的结局：五个状态（未产生、等待、部分、完成、终止）互斥且完备，按固定方向推进，终止不蕴含完成（`INVOblig.oblig_partition`、`INVOblig.term_not_done`）；终止后没有迟到回答时状态在历史扩展下推进，否则终止的义务会被“复活”（`INVOblig.ostat_ext`、`INVOblig.ostat_revived`）；至多一个最终回答是安全性质，“所有义务都结清”不是，最终结清只能作为有限前缀上的活性义务表示（`INVOblig.final_amo_safety`、`INVOblig.settled_not_safety`、`INVOblig.next_decides`）。第七阶段把请求与响应两个方向放在同一条执行上：两阶段义务（先排队，交出后按义务状态推进）有六个状态，顺序推进且不回到排队（`INVJoint.jadv_lift`、`INVJoint.jpartition`）；联合不变量 `INVJLife.JInv` 在字节层模型的每个可达状态上成立，每类事件各自保持它，任意有限历史中每个提交的状态单调（`INVJLife.jinv`、`INVJLife.jprefix`），并作为 ES180 的第一项（`ESJointMain.es180_joint`）。第八阶段在多路复用模型上建立多流联合不变量 `INVMux.MInv`（流键与所有者唯一、Stream ID 分配、旧代次的流在终态、并发上限），它是直接的归纳不变量（`INVMux.minv`），最终响应恰在所有者完成时交付（`INVMux.final_iff`），终态的流不可复活（`INVMux.no_revival`），作为 ES190 的第一项。第九阶段在终止模型上建立含终止原因、GOAWAY 记录与排空状态的联合不变量 `INVMuxTerm.TInv`，本地与远端重置、GOAWAY 都保持流键与所有者（`INVMuxTerm.rst_owned`、`INVMuxTerm.goaway_owned`），完成的证据不丢失（`INVMuxTerm.done_stays`），作为 ES200 的第一项。第十阶段在流量控制模型上建立资源不变量 `INVFlow.FInv`（连接级、流级与初始窗口的记账守恒、取值范围、在途帧指向当前连接上的流），在七类事件下保持（`INVFlow.finv_run`），作为 ES210 的第一项。
- **证明与证伪（PF）。** 「证不出安全」与「不安全」之间的精确距离：安全与违反的对偶在构造逻辑下各需要什么原则（¬Safe ⇒ Violation 对所有系统恰好等价于 DNE，在 nat 可判定性质上恰好是 Markov 原则，`PFDual.calib_not_safe_violation_dne`、`PFDual.calib_not_safe_violation_mp`）；可靠且完备的判定器与语义真值等价（`PFDecide.sound_both_iff`），但对全体系统构造它等价于 LPO（`PFDecide.seq_sound_both_lpo`）；`Unknown` 不蕴含不安全（`PFVerdict.unknown_on_both`）。第二阶段把未完成的证明形式化为证明义务与部分证明状态：已证义务给出单调增强的条件性保证（`PFRoute.pf15_partial_sound`、`PFInfo.stle_entails`），路线失败不推出不安全（`PFRoute.pf17_route_failure_not_falsity`），压成三值结果会丢失语义信息（`PFInfo.forget_information_loss`）。第三阶段研究证明状态的一致性：不可满足的状态蕴含一切，并且是信息序的最大元（`PFCons.entails_all_iff_unsat`、`PFCons.top_iff_unsat`）；分别可满足的证据合并后可以不可满足，共同正确的证据合并后仍正确（`PFCons.pf27_indirect_conflict`、`PFCons.merge_valid`）；一旦有义务被否定，「剩余义务 ⇒ 目标」是空真的（`PFCons.refuted_residual_vacuous`）。第四阶段研究模型到系统的迁移：覆盖与性质保持迁移安全（`PFTransfer.safe_transfer`），欠近似迁移违反（`PFTransfer.violation_transfer`），过近似下的违反可以是虚假反例（`PFTransfer.spurious_counterexample`），模型假设不会被迁移自动消去（`PFTransfer.assumption_not_dropped`），多层迁移可以组合（`PFTransfer.safe_transfer_comp`）。第五阶段把已有的 Profile 证据接到 PF：`Upper` 恰好是 PF 的覆盖（`ProfileAssure.upper_covers`），候选集合上实际覆盖与全部候选安全推出实现安全，非空、实际覆盖、全部安全是三种不同的保证责任（`ProfileAssure.candidate_assurance`、`ProfileAssure.c1_c3_not_c2`），接受语言的覆盖不迁移解析结果的性质（`ProfileAssure.accept_not_parse`）。第六阶段统一保证的表示：主张、按种类登记的假设、由证据解除，组合不丢假设（`PFAssure.chain_keeps_hyps`、`PFAssure.drop_unsound`）；证据是偏序而非全序，取最低的工程等级是有损分类（`PFAssure.no_faithful_level`）；逻辑闭合、显式前提、精化、部署四层互不蕴含（`PFAssure.level_separation`），已有配对定理的报告剩下的是精化与部署（`AssureMatrix.report_env_none`）。第七阶段给出带可检查派生历史的保证证书：有效历史加可靠的基础证据推出派生证据可靠（`PFCert.valid_history_derived_ok`），只有认证的 `Full` 才不需要额外的可靠性前提（`PFCert.cert_full_sound`、`PFCert.computed_full_unsound`）；规范充分性与实现满足规范分开（`PFCert.holds_not_intended`）；用同一套表示审计了规约核心、Profile、函数模型、C 层证明、组合、SD 六类语义层，关于真实程序的主张都停在有条件或未决，剩余依据按 Rocq、外部工具、人工与环境三种来源列出（`AssureAudit.audit_summary_values`）。第八阶段闭合：证据支持与命题成立分开（`PFEvidence.supported_not_established`），精化按完整等价、观察等价、单向、限定范围分级（`PFEvidence.str_le_sound`），非空性分为已见证、已证为空、未知；统一安全保证定理把有效主张、可靠证据、有效派生历史、非空范围、覆盖与保持接到具体系统的安全，迁移条件作为显式的外部假设列出（`PFUnify.unified_assurance`）；逻辑、充分性、精化、证据、部署五维可信基互不蕴含（`PFUnify.five_separation`），审计的证书没有一份五维全部闭合（`AssureAudit.audit_five_values`）；最初的研究问题逐条见 `theories/PFClosure.v`。见 [`docs/pf-v1.md`](docs/pf-v1.md) 到 [`docs/pf-v8.md`](docs/pf-v8.md)。
- **互操作语言（IL）。** 给定任意索引的接收者族，定义三层互操作语言：Weak（允许拒绝与关闭，接受时读法一致）、Strong（全部接受）、Persistent（全部接受且完整保留后续字节），都对任意后缀量化。三层严格包含（`ILWitness.weak_not_strong`、`ILWitness.strong_not_pers`）；在接收者不从空输入读出请求（`WF`）时，每层都是唯一的最大兼容语言，且兼容 ⇔ 包含于该语言（`ILCore.compatW_iff`、`ILCore.ILw_is_greatest`）；这一最大性是展开定义即得的基础性质。有独立内容的结论：极大与最大一般不同，这里重合是因为兼容性对并封闭（`ILCore.maximal_greatest`、`ILWitness.maximal_not_greatest`）；Weak IL 与 `gamma` 构成语言与接收者族之间的 Galois 连接（`ILCore.il_galois`）；三层在连接上分别给出可能为空的前缀、非空前缀与全部转发（`ILCore.ils_compose_progress`、`ILCore.ilp_exact`）；Weak IL 不是可用性保证（`ILWitness.weak_no_progress`）。写出器的写出在全体 RFC profile 族的 Persistent IL 中（`ILCore.ok_pers_spec`）。第二阶段研究编码结构：Persistent IL 在非空族上是观察一致的前缀码（`ILByte.ilp_prefix_view`），唯一可解码有码论与执行两条独立证明（`ILCode.code_ud`、`ILCode.decoder_ud`）；反过来，一个语言能被某个确定性接收者以 Persistent 语义实现，当且仅当它是非空、观察一致的前缀码（函数关系层面 `ILCode.rel_char`，有限语言的可计算构造 `ILCode.finite_char`，无限语言在给定可计算码表时 `ILCode.table_char`）；Persistent 严格强于唯一可解码（`ILCode.ud_not_prefix_free`），Strong 层不保前缀性（`ILByte.ils_not_prefix_free`）。第三阶段研究在线解码：对任意在线解码器，任意分块（含空块、逐字节）得到相同的提交序列与剩余状态（`ILOnline.chunk_invariance`），追加输入不撤销提交（`ILOnline.output_monotone`）；有限语言在线可实现（零前瞻、不提前提交、对语言外输入可靠）当且仅当它是非空、观察一致的前缀码，也当且仅当离线可实现（`ILOnline.finite_online_char`、`ILOnline.finite_online_offline`）。第四阶段把刻画推广到任意语言并研究有限资源：在线解码器总给出精确码表（`ILFinite.online_exact_table`），所以任意语言在线可实现当且仅当它是非空、观察一致、有精确码表的前缀码（`ILFinite.online_char`）；有限码有状态类型为 `Fin.t (1 + |P|)` 的解码器，缓存不超过最长码字减一（`ILFinite.fsd_realizes`、`ILFinite.fin_buffer_bound`）；`{0ⁿ1ⁿ2}` 在线可实现而无有限状态实现，`{0ⁿ1}` 无限而有单状态实现，同样的帧把 `n` 作为观察则无有限状态实现（`ILFinite.finite_resource_char`）。第五阶段给出不依赖具体构造的状态下界：引入带观察的剩余等价，任意正确在线解码器中，读到同一运行状态的前缀剩余等价（`ILResidual.same_state_req`），所以 `k` 个两两不等价的活前缀迫使至少 `k` 个可达运行状态（`ILResidual.state_lower_bound`）；约化的剩余表给出达到这一下界的解码器（`ILResidual.rt_minimal`）；`{00, 10}` 观察为常量时最小 2 个状态，观察不同时最小 3 个（`ILResidual.compress_const`、`ILResidual.compress_view`）。第六阶段研究计算性边界：在有限字母表（包括字节）上，有限状态在线可实现当且仅当满足码性质且存在剩余表（`ILCompute.finite_state_iff`）；离线可实现对子语言封闭，`{0ⁿ1 | P(n)}` 总是离线可实现，在线可实现当且仅当 `P` 可判定（`ILCompute.lp_online`）；即时拒绝可实现当且仅当在线可实现且非空前缀的可延伸性可判定（`ILCompute.prompt_char`）；各层关系汇总于 `ILCompute.realizability_hierarchy`。第七阶段回到 HTTP：对当前观察，全体 2^24 个 RFC profile 的 Persistent 与 Strong 语言都等于 `strict` 一个 profile 的语言，并且只需对写出本身做一次 `strict` 解析（`ILProfile.ilp_spec_char`），有正确且完备的判定函数（`ILProfile.ilp_dec_ok`）；Weak 语言等于 `lenient` 一个 profile 的语言（`ILProfile.ilw_lenient`）；两个代表不能互换。第八阶段回答写出器条件 `qw_ok` 与 Persistent IL 的精确关系：三层 IL 对观测等价（字节与观察都相同）封闭，`qw_ok` 的观测饱和 `Sat qw_ok` 是包含它的最小封闭语言；对象层 `qw_ok ⊊ Sat qw_ok`，差别只是接收者看不到的表示（未使用长度上的块长写出器、字段切分），字节投影相同（`ILSender.repr_strict`、`ILSender.loc_strict`）；字节层 `Sat qw_ok ⊊ ILp fam_spec`，等号等价于字节投影包含（`ILSender.sat_ilp_iff`），字段值前的 OWS、无内容的 CONNECT、大写 `CHUNKED` 都是 Persistent 但不由 `qw_ok` 产生（`ILSender.sat_ok_strict`）；在头部与帧字段规范的 Content-Length、chunked 片段上 `ILp fam_spec = Sat qw_ok`，`hx_ok`、`target_ok`、`host_ok` 与帧一致性都由 Persistent 推出（`ILSender.qlen_char`、`ILSender.chunk_char`）。第九阶段把两侧语言写成声明式描述：对任意写出，`ILp fam_spec` 等价于字节与观察满足不调用执行器的关系 `ObsReq`（即 `Req strict` 投影到观察，只是声明式层，不是独立语法）（`ILSyntax.ilp_obs`）；发送方字节语言有独立语法 `SendBO`（报文结构、字段语法、分帧语义、显式块列表与块长一致性），`qw_ok` 写出满足它，满足它的字节+观察可以构造性地重建为原始字节相等的 `qw_ok` 写出，所以 `Sat qw_ok` 恰好由它刻画（`ILSyntax.send_sound`、`ILSyntax.send_complete`、`ILSyntax.sat_send`）；发送语言包含于接收语言在声明式层直接证明（`ILSyntax.send_free_obs`）；块长一致性在字节层也必要（`ILSyntax.consistency_bytes`）。第十阶段给接收方写出独立语法：语法树 `ILRecv.rtree` 及其合法性 `ILRecv.RValid` 只用 ABNF、字节运算与字段语义，不经过 `Req`、`Head`、`Body`、`pline`、`line`，并且 `RecvBO ⇔ ObsReq`（`ILRecv.recv_obs`），所以 `ILp fam_spec` 由它刻画（`ILRecv.ilp_recv`）；这个语法无歧义（`ILRecv.tree_unique`）；七个语法树上的规范性子句给出 `SendBO ⇔ RecvBO ∧ Canonical`（`ILRecv.send_canon`），于是 `ILp fam_spec` 与 `Sat qw_ok` 之差恰好是可表示、被接受而不规范的部分（`ILRecv.ilp_gap`），按七个显式、穷尽、相互独立的类分解（`ILRecv.gap_classes`、`ILRecv.classes_independent`）；块扩展候选 `ILSender.w_ext` 已证不在 `Sat qw_ok` 中（`ILRecv.w_ext_not_sat`），HTTP/1.0 类整体不可表示（`ILRecv.repr_version`）。第十一阶段把这一语法变成计算：树检查器精确（`ILDecode.rvalid_b_iff`），`ILDecode.decode_tree` 从原始字节恢复语法树，`decode_tree x = Some T ⇔ RValid T ∧ ryield T = x`（`ILDecode.decode_iff`）；由此得到接收语言与发送语言的精确码表（`ILDecode.recv_tbl_exact`、`ILDecode.send_tbl_exact`），也就是 `qw_ok` 的精确码表（`ILDecode.qw_ok_table`），再由 IL-III 的刻画得到接收语言、发送语言与 `qw_ok` 的在线可实现性（`ILDecode.recv_online`、`ILDecode.qw_ok_online`，缓存无界）；`ILp fam_spec` 在线可实现 ⇔ 有精确码表，而接收语言的码表不是它的码表（`ILDecode.ilp_online_iff`、`ILDecode.ilp_not_recv_tbl`）。第十二阶段给出任意正确在线解码器的状态下界：只提交报文边界（常量观察）时，正文长度 `N` 需要至少 `N` 个可达状态（`⌈log₂ N⌉` 比特），长度无上限时不存在有限状态解码器（`ILResource.frame_states`、`ILResource.frame_not_finite`）；一次性提交完整正文时，长度 `n+1` 的正文需要至少 `256ⁿ` 个状态（`8n` 比特，`ILResource.obs_states`、`ILResource.obs_bits`）；两类下界在 `qw_ok`、`Sat qw_ok`、`ILp fam_spec` 与两个树语言中各自证明（`ILResource.resource_closure`），没有上界，不宣称复杂度分离。第十三阶段判定可表示性：任意 `qwrite` 的字段列表与块列表可塌缩为至多一个，块长写出器只需一个字节串，所以 `Repr` 等价于只量化有限数据的 `FRepr`（`ILRepr.repr_iff_frepr`），并由穷举切分点判定（`ILRepr.repr_b_spec`，可判定但不高效）；由此得到 `ILp fam_spec` 的精确码表（`ILRepr.ilp_exact_table`），它在线可实现而不可有限状态实现（`ILRepr.ilp_online_not_finite`）；遗留的 `x_inc` 可表示（`ILRepr.x_inc_repr`），除版本类外每个规范性类都有只违反它的 Persistent 写出（`ILRepr.repr_classes`）。第十四阶段给出 Weak 语言的语言论刻画：在接受与拒绝的后缀稳定性、剩余是后缀、被消费前缀单独完整接受这四个 `spec` 已有的性质下，`weak_at` 的关闭分支是多余的（`ILWeak.weak_close_redundant`），`ILw fam_spec` 等于 `lenient` 一个 profile 的 Persistent 语言并上 `lenient` 下所有延伸都被拒绝的写出（`ILWeak.ilw_pers_or_doomed`）；`lenient` 等待更多输入时，成员条件恰好是「不可延伸」，与观察无关（`ILWeak.ilw_cases`）；拒绝 ⇒ 注定失败 ⇒ 不可延伸，注定失败 ⇔ 不可延伸且未接受，等待不推出可延伸（`ILWeak.doomed_iff`、`ILWeak.sep_live`）；Weak 成员判定等价于等待输入上不可延伸性的判定（`ILWeak.weak_dec_of`、`ILWeak.dead_dec_of`、`ILWeak.ilw_b_ok`），四个性质各自必要（`ILWeak.sep_acc`、`ILWeak.sep_trim`、`ILWeak.sep_rej`、`ILWeak.sep_sfx`）；第十五阶段回答等待与前缀闭包的关系：标准 fuel 下 `ONeedMore` 恰好是执行器的 `More`（`ILPending.spec_pending_more`）；以 RFC 关系定义的接受语言的每个真前缀都被报告为等待（`ILPending.semwait_pending`），反过来不成立：未完成的 Connection 值中已有控制字符时，在每个 profile 下任何延伸都不被接受（`ILPending.conn_doomed`），所以 `lenient` 与 `strict` 的等待都不总可延伸（`ILPending.not_live_lenient`）；等待恰好分解为语义等待与注定失败（`ILPending.pending_char`）；在写出上 Weak 判定与等待像上的不可延伸性判定双向归约（`ILPending.ilw_dec_of_dead`、`ILPending.dead_dec_of_ilw`）。第十六阶段把 Weak 判定限制到写出上：每个写出的字节都含完整头部，所以 `lenient` 在写出上只在正文中等待（`ILDecide.qw_head_ended`、`ILDecide.pend_body`），上一轮的死亡等待族不是写出（`ILDecide.conn_not_write`）；在 Content-Length 正文中的等待总可延伸（`ILDecide.len_wait_ext`），所以不等待或等待于 Content-Length 正文的写出由一次解析精确判定（`ILDecide.ilw_decide_len`）；可延伸性有机器可检查的正证书（`ILDecide.pos_cert_iff`），不可延伸性有可靠的负证书（`ILDecide.neg_cert_sound`），组合后的判定处处可靠、在覆盖域上精确（`ILDecide.ilw_dec_cert_exact`）；剩余边界只有 chunked 正文中的等待。构造逻辑下等待只分解为互斥且不可否定的两部分（`ILDecide.pending_nn`），析取需要排中律。见 [`docs/il-v1.md`](docs/il-v1.md)、[`docs/il-v2.md`](docs/il-v2.md)、[`docs/il-v3.md`](docs/il-v3.md)、[`docs/il-v4.md`](docs/il-v4.md)、[`docs/il-v5.md`](docs/il-v5.md)、[`docs/il-v6.md`](docs/il-v6.md)、[`docs/il-v7.md`](docs/il-v7.md)、[`docs/il-v8.md`](docs/il-v8.md)、[`docs/il-v9.md`](docs/il-v9.md)、[`docs/il-v10.md`](docs/il-v10.md)、[`docs/il-v11.md`](docs/il-v11.md)、[`docs/il-v12.md`](docs/il-v12.md)、[`docs/il-v13.md`](docs/il-v13.md)、[`docs/il-v14.md`](docs/il-v14.md)、[`docs/il-v15.md`](docs/il-v15.md)、[`docs/il-v16.md`](docs/il-v16.md)。
- **意图保持（IP）。** 请求经过转换后是否仍表达发送者的意图：与协议无关地定义解释（一条消息可以有零个、一个或多个意图）、观察者（意图上的等价关系）与跨消息空间的意图等价，区分精确、可靠（不发明意图）、完备（不丢失意图）三种保持，以及排除空真的「接受并保持」（`IPPreserve.ip_exact_iff`、`IPPreserve.ipaccept_witness`）。同一中间解释下三种保持都可组合，两个组件对中间消息读法不一时，每段都正确而整体不正确（`IPCompose.ip_exact_comp_needs_agree`）；观察者精化序恰好是保持序（`IPRefine.finer_iff_ip`）。SD 的 `CommitSemIntegrity` 不是 IP 的实例：它恰好是边界唯一性与 IP 内容保持的合取（`IPBridge.csi_decompose`），对 `EPol` 内容部分是可靠性保持（`IPBridge.csi_epol_sound`），边界部分不能由任何只依赖转换关系的性质表达（`IPBridge.csi_not_relational`）。IP-II 研究观察者组合：非确定解释下逐字段保持不推出联合保持，两个独立、非平凡的字段必有关联丢失（`IPJoint.indep_loss`）；两侧矩形或单侧「细」（歧义只在一个字段上）时可以提升（`IPRect.rect_lift`、`IPRect.thin_l_lift`），并且在独立、可判定的前提下「细」是输入侧的充要条件（`IPLift.lifts_iff`）；三个字段时两两保持也不推出整体保持（`IPFamily.parity_not_joint`）。IP-II-B 把充要条件推广到任意有限观察者族：任意两个不同位置都「细」时族提升成立，不需要独立性（`IPFLift.fthin_flifts`）；族整体独立、可判定时这也是必要的（`IPFLift.flifts_iff`），两两独立不够（`IPFDep.xor_boundary`）。IP-III-A 研究非对称提升：逐项可靠（输出不发明意图）能提升为联合可靠，当且仅当输入是「相对矩形」的（每个分量都在输入中被看到的意图也被联合看到），不需要独立性（`IPRelRect.fsound_relrect_iff`）；族整体独立时这就是族矩形（`IPAsym.fsound_lifts_iff`），不独立时族矩形过强；完备性的对偶在目标侧（`IPDual.fcomplete_into_iff`），源侧的完备性提升在独立族上只剩无意义消息（`IPDual.fcomplete_degenerate_iff`）。IP-III-B 研究授权改写：观察者分为受保护族与可改写族，授权关系 A 不必对称；A 取观察者的等价关系时授权可靠、完备、精确退化为 IP-I 的包含与等价（`IPAuth.aexact_oeq`），A 只改变受保护维度以外的东西时授权可靠给出受保护维度上的可靠、授权精确给出精确（`IPAuth.ieq_of_aexact`）；逐字段授权推出联合授权（对一切相容的逐字段授权）当且仅当输入是族矩形，不需要独立性，不独立时严格强于可靠性提升（`IPAuthJoint.fauth_lifts_iff`）；SD 的 `Conforms` 恰是「保留字段上意图等价 ∧ `auth` 授权可靠」（`IPAuthBridge.conforms_apres`），`seq` 是两跳链的严格过近似（`IPAuthBridge.seq_not_chain`）。IP-IV-A 研究多消息意图与消息身份：一次执行是输入序列、输出序列与位置之间的归属关系；来源存在、唯一、排他、覆盖四个性质互相独立，存在 ∧ 排他 ⇒ 输出不多于输入（不需要唯一性，构造性证明，`IPSeq.origin_le`），四者合起来恰是位置双射；双射且保序时归属就是位置上的恒等（`IPSeqOrder.idpres_diag`）；沿归属的授权内容与消息数量在一次执行上互不蕴含（`IPSeqAuth.seq_duplicates`，更正 IP50 只在关系层面成立的表述）；数量、双射与身份都不能由执行诱导的关系表达（`IPSeqBridge.idpres_not_relational`）。IP-IV-B 给出与 SD 的正式对应：保留写方标识的三元归属上，`CommitSemIntegrity` 恰是存在、双重唯一、源有效、内容存在与沿归属的策略五个归属性质（`IPSDBridge.csi_seqcsi_plus`），`RequestIntegrity` 恰是再加排他性与 `Exclusive`（`IPSDBridge.ri_ternary`），二者都无前提；`WellAnchored` 下 `RequestIntegrity` 恰是二元投影的 `AttrWF ∧ OExists ∧ OUnique ∧ OExcl ∧ PairsIn`（`IPSDBridge.ri_lists`），也恰是带身份意图上的授权可靠性加上归属是部分单射（`IPSDBridge.ri_identity`）；投影丢失写方唯一性（`IPInstance7.proj_loss_sd`），`Exclusive` 在归属层不可表达（`IPInstance7.ri_not_attributional`）。IP-IV-C 推广到任意有限条处理链：SD 自己的 `SDTransMulti.Path` 恰是逐段三元归属经每个中间（写方标识，位置）对的 IP 路径，其投影恰是逐段归属的 n 重复合（`IPMultiBridge.e2e3_e3`、`IPMultiBridge.e2ep_acompN`，无前提），`E2EOriginR`、`E2EExclusiveR` 恰是复合归属的共享见证存在与排他（`IPMultiBridge.e2e_origin_r_iff`、`IPMultiBridge.e2e_exclusive_r_iff`）；唯一、排他、保序在复合下无条件封闭，存在与覆盖需要中间界（`IPAttrComp.acomp_exists_needs_bound`）；两段 `SeqRI` 共享中间内容映射时组合，无其他前提（`IPSeqRIComp.seqri_acomp`），在 `OwnerFaithful` 下逐跳 `RequestIntegrity` 组合为 SD 关于复合来源 `srcN n` 的 `RequestIntegrity`（`IPMultiBridge.chain_ri`）；实际中间消息作见证 ⊊ 存在中间消息 ⊊ `Conforms (seq P Q)`，中间位置唯一确定时仍须证明实际中间内容合规（`IPMultiBridge.level2_not_level3`）；端到端完整性不给出逐跳完整性（`IPSeqRIComp.listri_not_local`、`IPMultiBridge.e2e_not_local_ip`）。IP-IV-D 研究资源敏感的意图保持：把授权可靠性的见证从「存在」改为「单射匹配」（每个输入至多被使用一次，允许合法拒绝），得到 `LinearSound`；`WellAnchored` 与长度匹配下 `RequestIntegrity` 恰是归属上的 `LinearSound`，排他性由匹配的单射性与唯一性推出而不写进定义（`IPLinearBridge.ri_linear`），三个前提各有反例；存在合法匹配不意味着实际归属排他（`IPLinear.linear_trap`），唯一性与目标有效时才有 `LinearSound ⇔ OExcl ∧ IdASound`（`IPLinear.linear_unique_iff`）；不要 `WellAnchored` 时 `RequestIntegrity` ⇔ 锚点匹配 ∧ 双重唯一 ∧ `LinearSound`，双重唯一不是资源性质，锚点资源不在归属层（`IPLinearBridge.ri_resource`）；线性可靠沿共享中间列表无条件组合（`IPLinearComp.linear_acomp`）；内容多重集包含恰是忘掉归属的线性可靠，不表达消息身份（`IPMultiset.msub_iff`、`IPMultiset.msub_not_identity`）。IP-V-A 把它落到主线 H2/H3→H1 联合执行上：在 `SDChainInt.h2_joint_chain_integrity`、`h3_joint_chain_integrity` 的全部前提下，每个可达执行的后端提交序列在模型实际的复合归属（两段 HTTP/1.1 连接归属的关系复合）上是前端提交日志的 `LinearSound (EConf Dec (chain_spec …))`，`ChainIntegrity3` 恰为三跳边界 ∧ `LinearSound` ∧ 迹性质（`IPH23Bridge.h2lin_sound`、`IPH23Bridge.h3lin_sound`）；最终提交数 ≤ 源日志条数，来源不复用，来源位置、解码见证与授权内容落在同一个唯一的源条目上（`IPH23Bridge.h2lin_witness`）；保证范围以 `chain_spec` 的保持集合与授权关系为界，不涉及完整 HTTP 字段语义。IP-V-B 逐项审计这一范围：`Preserve k` 恰是方法、目标、正文与每个保留名字的规范化值这几个投影观察者的联合等价，名字族无限，不能换成有限族（`IPFieldObs.fobs_preserve_split`、`IPFieldObs.fobs_not_finite`），版本、尾部字段、跨名顺序、名字大小写、原始值表示都不被观察（`IPFieldObs.fobs_blind_order` 等）；`req_sim` 是一个有序投影的核，严格细于规范化观察（`IPFieldObs.fobs_sim_ker`）；`sim_spec`、`mid_spec` 的授权固定规范化观察，`ngx_spec` 的授权什么都不固定，保持责任全在保持集合（`IPFieldAudit.ngxa_not_fixes`）；具体 nginx 组合策略下最终请求在 `ngx_kept` 上规范化保持，版本 `(1,1)`、`host` 改写、六个逐跳字段移除、无尾部字段（`IPFieldAudit.ngxa_conf_final`，复用 `SDChainInt.chain_final_auth`），但组合策略不保证 `content-length` 与最终正文一致（`IPFieldAudit.ngxa_framing_gap`）；这些字段结论与实际来源、唯一解码请求落在同一个见证上（`IPFieldChain.fsem_h2`、`IPFieldChain.fsem_h3`），两个具体执行上非空。IP-VI-A 处理这一缺口：主线 `SDChainInt.chain_conforms` 的证明先逐跳得到四个 `Conforms`，再由 `seq` 抽象掉中间请求；保留逐跳见证的精确组合 `XEConf` 严格精确于 `EConf (chain_spec …)`（`IPXComp.xc_chain_sound`、`IPXComp.xc_strict`），在精确组合上成帧与最终正文一致（`IPXComp.frm_xc_ngx`），主线联合执行在逐字相同的前提下满足精确策略（`IPXJoint.xj_h2_chain`），所以每个最终提交的成帧一致性在主线执行上已证，不需要新假设（`IPXJoint.fsx_h2`、`IPXJoint.fsx_h3`）；统一定理把逐跳边界完整性、请求完整性、两种策略的 `ChainIntegrity3` 与 `LinearSound`、实际归属、字段语义与成帧放在同一组见证上（`IPXUnify.ipu_h2`、`IPXUnify.ipu_h3`）。见 [`docs/ip-v1.md`](docs/ip-v1.md)、[`docs/ip-v2.md`](docs/ip-v2.md)、[`docs/ip-v3.md`](docs/ip-v3.md)、[`docs/ip-v4.md`](docs/ip-v4.md)、[`docs/ip-v5.md`](docs/ip-v5.md)、[`docs/ip-v6.md`](docs/ip-v6.md)、[`docs/ip-v7.md`](docs/ip-v7.md)、[`docs/ip-v8.md`](docs/ip-v8.md)、[`docs/ip-v9.md`](docs/ip-v9.md)、[`docs/ip-v10.md`](docs/ip-v10.md)、[`docs/ip-v11.md`](docs/ip-v11.md)、[`docs/ip-v12.md`](docs/ip-v12.md)。
- **从 C 代码到组合定理。** nginx 1.31.10 的请求解析与上游写出由 VST 证明计算函数模型，三个调用方状态机组合成实现层判定，实现连接状态机模拟到链模型，最终得到实现层的不走私定理（`ImplSecure.impl_no_smuggle`）。

**已经证明的。** 以下都是 Rocq 定理，不含 `Admitted`，不依赖公理：

- RFC 9112 的可执行参考解析器留在 RFC 关系内，任何两个 RFC profile 对同一输入切出相同的边界（`Main.spec_sound`、`Ambiguity.req_unique`）；
- nginx、HAProxy、Node.js、Pingora、curl 的函数模型对各自 profile 的精化；
- 配对、降级（H2/H3 → H1）、WAF、存储转发链上的不走私定理；
- SD v1.0 的 38 条核心定理，DA01–DA80、ES01–ES210、PF01–PF80、IL01–IL160、IP01–IP120、INV01–INV100 的结论；
- Profile v1、v2 的基线命题。

完整索引见 [`docs/theorems.md`](docs/theorems.md)。

**有条件的。** 推到真实程序时，结论依赖以下前提（[`docs/limitations.md`](docs/limitations.md)）：

- 模型与实现一致。nginx 的核心路径有代码层证明（L4），其余实现多是函数模型（L3）或读源码写的 profile（L1–L2）；
- nginx 的 VST 证明假设 67 条被调函数合同（其中 5 条已由 `funspec_sub` 或同一合同与被调方的函数体证明连起来，见 CL 与 UL；`parse_request_line`、`parse_header_line`、请求行处理调用的 `read_request_header` 三条在统一结构体布局后连到调用方的类型环境或包含它的共享环境）、一个对齐参数 `base_aligned8`，并且在与主理论不同的 Rocq 版本下检查；
- 读方契约、前端解码、profile 覆盖真实行为、执行模型覆盖现实调度，这些是外部义务；
- SD 定义刻画现实中的走私（O2）：DA 给出与部分外部定义的条件对应（C 级），读法本身需要专家审阅，可能永久保留为外部义务。DA01–DA80 已闭合并进入维护状态，但这不等于 O2 全部闭合（见 [`docs/da-external-v2.md`](docs/da-external-v2.md) 第 10 节）。

**从哪里开始读。**

1. [`docs/architecture.md`](docs/architecture.md)：研究线之间的关系，标出哪些已证、哪些是概念对应、哪些待证；
2. [`docs/theory-guide.md`](docs/theory-guide.md)：核心概念与按主题的阅读路径；
3. [`docs/theorems.md`](docs/theorems.md)、[`docs/limitations.md`](docs/limitations.md)、[`docs/roadmap.md`](docs/roadmap.md)：定理索引、已知局限、后续方向。

设计文档：<https://claude.ai/artifact/2d5Enbz1v9etTDz4sY9STV>

## 覆盖范围

核心是 HTTP/1.1 报文分帧（RFC 9112，请求与响应两个方向）的主规范和可执行的参考解析器。在它之上有：

- HTTP/2、HTTP/3（RFC 9113、7541、9114、9204）的线格式、帧层、流状态与报文层，以及 H2/H3 → H1 的降级翻译；
- 实现模型：nginx 1.31.10、HAProxy 3.5.0、Node.js 26.15.0（llhttp 9.5.0）、Pingora 0.9.1、curl 8.24.0 的函数模型；Envoy 1.40.2、Tomcat 11.0.30、Apache httpd 2.4.72、Go 1.27.5 net/http 的 profile 模型；浏览器（Chromium、Firefox）作客户端；
- 配对定理：前端写出、后端读入，后端按位置读出的请求序列是前端转发序列的前缀（不走私），统一在 `theories/Refine.v` 的组合定理下；H2/H3 客户端经 nginx、HAProxy、Envoy 降级到 H1 后端也有同样的定理；
- WAF（ModSecurity v2/v3、Coraza）作为检查器的不绕过定理，缓存（RFC 9111）与缓存键，PortSwigger（James Kettle）desync 工作的逐类映射；
- 模型中的走私与 bypass 见证（`*_smuggles`、`*_bypass`、`*_witness`）：在模型上可计算，说明某个前提一旦去掉结论就不成立；
- 代码层证明（`implementations/`）：
  - nginx：请求行、头部行、chunked、Host 校验、`process_request_header`、状态行与默认配置下的上游写出器 `ngx_http_proxy_create_request` 的 VST 证明，经桥接定理连到函数模型（`implementations/nginx/`）；
  - HAProxy：chunk 与 Content-Length 解析有 VST 证明，主解析器 `h1_headers_to_hdr_list` 在 Clight 上已证到请求行、头部段与 `http_msg_last_lf` 的组合，函数入口与收尾、与模型的对应还在做；
  - curl：数字解析、Content-Length 循环、`Curl_verify_header` 和 chunk 解码器 `httpchunk_readwrite` 有 VST 证明；
- 独立来源的用例对照：h2spec、gRPC 官方文档与互通测试、RFC 9204 附录 B、RFC 9114 §4.2–§4.3，以及 H3 请求流经 QPACK 解码器连接的组合用例，交给抽取出的模型，不运行任何实现（`validation/xcheck/`）。

## 可信等级

逐条结论的依赖、精化方向、未验证假设和等级见 [`docs/assurance.md`](docs/assurance.md)。要点：

- **结论都在模型里证明。** `theories/` 与 `implementations/nginx/bridge/` 不含 `Admitted`、不依赖公理；推到真实程序还要求模型与代码一致，这一步证据强弱不一。
- **等级**：L4 模型与 C 代码之间有机器证明；L3 对手写函数模型有全称精化；L2 profile 模型加有限实测；L1 只读源码。一条结论取所依赖部分的最低等级。配对（不走私）定理大多只到 L1，因为前端写出器多是读源码写的模型；nginx 默认配置作前端是例外（nginx→nginx L4，nginx→HAProxy L3）。
- **闭源 profile 推断的保证是有条件的**（`docs/impl-evidence.md` 第 20、21 节）：
  - 有源码并且有契约证明时，结论是机器证明的条件保证；
  - 闭源但有可信的厂商契约或其他实现证据时，结论是建立在外部证据上的条件保证；
  - 完全黑盒、只有有限观测时，只能得到候选 profile，无法无条件确认它覆盖实现（`consistency_not_coverage`）。
- **审计都在 CI 中**：公理检查、清单定理（`docs/assurance.md`）、端到端（`docs/assurance-e2e.md`）、旧证明迁移（`docs/legacy-proof-audit.md`）、SD 定义（`check-sd`）、DA（`check-da`）、ES（`check-es`）、PF（`check-pf`）、IP（`check-ip`）、实现精化依赖（`docs/assurance-closure.md`）、三个实现的代码层证明。可信基见 [`docs/trusted-base.md`](docs/trusted-base.md)，前提可满足性见 `theories/NonVacuous.v`。

## 结构

| 目录 | 内容 |
| --- | --- |
| `theories/` | 主规范、H2/H3、各实现的函数模型与 profile、Profile v1/v2、配对与组合定理、走私定义（`SD*.v`）、定义充分性（`DA*.v`）、执行语义（`ES*.v`）、证明与证伪（`PF*.v`，抽象理论，不依赖 HTTP 定义；与 Profile 的连接在 `theories/ProfileAssure.v`，与 assurance 矩阵的连接在 `theories/AssureMatrix.v`，具体定理的保证审计在 `theories/AssureAudit.v`）、意图保持（`IP*.v`，除桥接文件 IPBridge、IPAuthBridge、IPSDBridge、IPInstance7 外不依赖 HTTP 定义） |
| `implementations/` | 各实现的代码层验证，组织原则见 [`implementations/README.md`](implementations/README.md) |
| `implementations/nginx/` | nginx 的纯模型（`model/`）、VST 证明（`proofs/`，来源记录见 [`docs/nginx-port.md`](docs/nginx-port.md)）、桥接与实现精化（`bridge/`，`Impl*.v`） |
| `implementations/haproxy/`、`implementations/curl/` | HAProxy、curl 的 VST / Clight 代码证明 |
| `common/compcert/` | CompCert 3.18 的整数库副本（nginx 纯模型在 Rocq 9.3 下用） |
| `extraction/`、`tests/` | 抽取的可执行解析器与回归语料 |
| `validation/`、`diff/`、`garden/` | 规约验证、独立用例对照与早期差分实测工具（不进证明） |
| `scripts/` | CI 检查脚本 |
| `docs/` | 入口文档（`architecture.md`、`theory-guide.md`、`theorems.md`、`limitations.md`、`roadmap.md`）、各研究线总结、审计与各 profile 文档 |

逐文件说明见 [`docs/structure.md`](docs/structure.md)，核心定理索引见 [`docs/theorems.md`](docs/theorems.md)。

## 核心定理

```coq
(* ws_colon p = false：字段名与冒号之间有空白时拒绝而不是去掉空白
   （RFC 9112 §5.1 的 MUST）；关掉这个决策点的 profile 不在 Allowed 内 *)
Theorem spec_sound : forall p x, ws_colon p = false -> Allowed x (spec p x).
Theorem spec_complete : forall p x r rest close,
  Req p x r rest close ->
  exists r' close', spec p x = OAccept r' rest close' /\ req_sim r r'.
Theorem spec_prefix_accept : forall p x y r rest close,
  spec p x = OAccept r rest close -> spec p (x ++ y) = OAccept r (rest ++ y) close.
Theorem spec_prefix_reject : forall p x y s,
  spec p x = OReject s -> spec p (x ++ y) = OReject s.

(* 接受分支上，Allowed 恰好是所有 profile 的并 *)
Theorem allowed_accept_iff : forall x r rest close,
  Allowed x (OAccept r rest close) <->
  exists p, RfcProfile p /\ ws_colon p = false /\ Req p x r rest close.

(* 同一输入上，任何两个 profile 接受时切出的边界相同；请求只在字段值的
   SP 串长度上可能不同（obs-fold 换成几个 SP 由接收方选，RFC 9112 §5.2）。
   结论不含 c1 = c2：两个 profile 对「这条请求之后是否关连接」可以不同，
   连接生命周期一致不由这条定理给出（见 Stream.v 的前缀定理） *)
Theorem req_unique : forall p q x r1 rest1 c1 r2 rest2 c2,
  Req p x r1 rest1 c1 -> Req q x r2 rest2 c2 -> req_sim r1 r2 /\ rest1 = rest2.

(* 拒绝的状态码只能是 RFC 为该情形给出的那些；403 之类不在其中 *)
Theorem reject_403_not_allowed : ~ Allowed [LF] (OReject 403).
(* 拒绝分支上 Allowed 仍严格更宽：上限类状态码 413、414、431 在任何输入上都被允许
   （实现自定上限，有意过度近似，Profile 里没有上限字段），但没有 profile 会产生；
   所以与 profile 并集相等的结论只对接受分支成立 *)
Theorem allowed_reject_not_complete :
  Allowed [LF] (OReject 431) /\ ~ exists p, RfcProfile p /\ spec p [LF] = OReject 431.
```

## 构建

```sh
nix develop                    # Rocq 9.3、stdlib、stdpp、dune、OCaml（版本由 flake.lock 固定）
dune build                     # 编译全部证明与抽取
dune test --force              # 回归语料
scripts/check-assumptions.sh   # 没有 Admitted / 公理；其余检查见 .github/workflows/ci.yml

# 代码层证明（各自的工具链；CompCert 是非自由软件，需要 NIXPKGS_ALLOW_UNFREE=1 --impure）
nix develop --impure .#nginx   --command make -C implementations/nginx -j3
nix develop --impure .#haproxy --command make -C implementations/haproxy
nix develop .#vst --command bash implementations/curl/setup.sh && nix develop .#vst --command make -C implementations/curl
```

CI 先构建一次，再把各项审计并行跑；三个实现的代码层证明各有一个任务（`nginx-vst`、`haproxy-vst`、`curl-vst`），从干净检出用各自的工具链构建，不依赖任何其他仓库（`implementations/README.md`）。

## 验证

- **独立用例对照**：h2spec、gRPC 官方文档、RFC 9204 附录 B、RFC 9114 的用例交给抽取出的模型（不运行任何实现），见 [`validation/xcheck/README.md`](validation/xcheck/README.md)。
- **规约验证**（ABNF 等价、RFC 示例、按文法生成）：[`docs/validation.md`](docs/validation.md)。
- **差分实测（M2，已停止扩充）**：早期工具在 `diff/`，结论见 [`docs/differential.md`](docs/differential.md)。

## 开发规范

- 每个研究阶段完成时，如果新增了核心理论成果、改变了证明边界或者消除了已有局限，就在同一个 PR 中同步更新相关入口文档：`README.md`、[`docs/architecture.md`](docs/architecture.md)、[`docs/theorems.md`](docs/theorems.md)、[`docs/limitations.md`](docs/limitations.md)、[`docs/roadmap.md`](docs/roadmap.md)、[`docs/theory-guide.md`](docs/theory-guide.md)，以及 [`docs/structure.md`](docs/structure.md) 中的文件说明。这样入口文档始终与源码一致，不需要周期性的集中整理。
- 只做形式化证明和模型中的见证，不直接产出请求走私漏洞或 PoC，不在真实软件或真实环境中复现走私或漏洞，也不搭建复现环境。项目构建的形式化基础和发现，应当能为安全专家寻找潜在漏洞提供线索。
