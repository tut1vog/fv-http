<!-- 元理论 MT：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-main 1170 -->
- **元理论（MT）。** 研究 README 的核心问题，以及更强的终极命题（[`docs/roadmap.md`](roadmap.md)）：是否存在可表达的 Profile 空间、可靠且完备的走私定义，使任意有限 Profile 组合的安全性可被有效判定。MT-I（[`docs/mt-v1.md`](mt-v1.md)）把命题写成 Rocq 定义 `MTCentral.CentralQuestion`：研究域 `MTUniverse.Universe`（实现、环境、组合上下文、执行轨迹、共同观察、独立标准）先于候选对象固定，基础文件不引用任何候选定义（`scripts/mt-indep.py`）；Profile 空间与实现各有轨迹类型，只在共同观察中相遇；`MTContext.SecRel` 是在一切合法上下文中保持观察集合的统一关系，严格强于单体等价（`MTContext.mono_not_ctx`），单向包含不升级为等价（`MTContext.over_not_under`）；`MTExpressiveness.Expressive`、`MTAdequacy.Adequate`（可达观察上的可靠与完备）、`MTDecision.Decidable`（有效表示上的判定过程）分别定义，逻辑、有效、有界与有限轨迹的可判定性分开。命题可以分解与重组（`MTCentral.central_decompose`），可表达性与充分性推出实现组合的安全等于对应 Profile 组合的 SD 安全（`MTCentral.central_system`），再加有效转换与判定过程得到实现级判定（`MTCentral.impl_decision`）。研究域自身加 oracle 定义总满足可表达性与充分性（`MTCentral.id_expressive_adequate`），所以命题的实质在可判定性与两条构造约束（SD 独立于标准写出、Profile 空间有有效表示）；复审后的更正见下一条。七种退化情况各有见证（`MTNonVacuity.nv1_expressive` 至 `MTNonVacuity.nv7_central`），研究域层面的标准非平凡性一次排除前五种（`MTNonVacuity.nontrivial_excludes`）。一个合成实例（研究域无限，每个输入只有一条执行）满足全部三个性质且标准非平凡（`MTToy.toy_central`、`MTToy.toy_nontrivial`）。SD v1.0 接入为安全定义：相对 DA 的 `DToken` 充分性无条件成立（`MTBridge.sd_v10_dtoken_adequate`），相对 `DAuth` 需要可达性条件 `PairCover` 且不可去掉（`MTBridge.sd_v10_dauth_adequate`、`MTBridge.dauth_cover_needed`），相对文献读法的完备方向需要排中律（`MTBridge.sd_v10_readings_complete`）；P3 的 `ObsLe` 是单向包含层（`MTBridge.p3_obsle_over`、`MTBridge.p3_obsle_not_under`）。终极命题在 HTTP 研究域上没有证明；Profile v3、SD v1.0 的 13 项证明义务及现状列在 MT10。

<!-- entry results-main 1171 -->
- **元理论 MT-II-A 与复审修正。** [`docs/mt-v2.md`](mt-v2.md)。把判决放进代码类型（依赖对）后，`CentralQuestion U` 恰好等价于「每个合法实现组合安全或不安全」（`MTSemanticStrength.cq_iff_logical`），排中律推出它对一切研究域成立，反之亦然（`MTSemanticStrength.lem_central`、`MTSemanticStrength.central_all_iff_lem`）：语义命题没有计算内容。有效命题 `MTEffective.EffectiveCQ` 固定原始输入的一阶表示、`list nat` 上的 Profile 代码、转换与判定过程，推出语义命题（`MTEffective.effective_semantic`），并直接给出 Σ 类型的原始输入判定器（`MTEffective.effective_raw_decider`）；对谓词研究域 `MTEffective.unat`，语义命题是逐点排中律，有效命题是布尔判定器。合成实例有可运行的有效实例（`MTToyEffective.toy_effective_cq`）。可表达性分三层（`MTExpressiveness.effective_functional`、`MTExpressiveness.functional_expressive`）。MT11–MT20：实现与 Profile 的单槽上下文等价提升到多槽（`MTEquivalence.ice_lift`），安全关系可按两侧等价饱和（`MTEquivalence.saturate_secrel`）；全的安全关系把不同实现类送到不同 Profile 类（`MTCharacterization.class_separation`），每类一个代表就够（`MTCharacterization.expressive_from_reps`），合成表示定理 `MTRepresentation.representation`；逐点等价推不出可表达（`MTCharacterization.pointwise_not_global`），安全关系族有向时可以（`MTCharacterization.directed_expressive`）；有限类数界是必要不充分条件（`MTMinimal.class_bound`、`MTMinimal.count_not_sufficient`）；粗化观测保持可表达，细化可破坏它（`MTMinimal.coarsen_secrel`、`MTRepresentation.refinement_tradeoff`）。

<!-- entry results-main 1172 -->
- **元理论 MT-II-B：第一个 HTTP 研究域。** [`docs/mt-v3.md`](mt-v3.md)。有效终极命题恰好是原始输入上的有效可判定性（`MTEffective.effective_iff_raw`），所以项目的目标改写为固定候选的 `MTEffective.EffectiveCQFor`。类区分、等价保持与商对应分开（`MTCharacterization.quot_corr`、反例 `MTCharacterization.eqpres_needs_onto`）。HTTP/1.1 后端研究域 `MTHttp.H1`（组件单独或位于 nginx 参考前端之后，端口事件观察）与 Profile v3 后端空间 `MTHttp.P3B`：模拟关系在两种上下文中都是 `CompOver`（`MTHttp.simto_over`）；HAProxy 分阶段连接模型被 `BStep hap_full_mr` 模拟，观察包含、安全迁移与 P3 有序观察包含连成一条机器证明（`MTHttpHap.hap_over`、`MTHttpHap.hap_safe`、`MTHttpHap.hap_p3`）；静默自循环对一切上下文不可见（`MTHttp.stutter_ice`）；模拟关系 `SimTo` 在整个研究域上不是全关系（`MTHttp.h1_not_total`）。精确可表达性所缺的前端反向对应与有限轨迹组合性由 MT-II-C 补上（下一条）。

<!-- entry results-main 1173 -->
- **元理论 MT-II-C：上下文精确性。** [`docs/mt-v4.md`](mt-v4.md)。端口轨迹在 `PCCore.Par` 下是组合的：组合运行恰好是左组件轨迹、右组件端口轨迹与逐事件端口条件的交织（`MTPortTrace.par_fintrace`），右组件端口轨迹包含提升到任意左组件组合（`MTPortTrace.par_trace_mono`），条件是同步读端口标签（读内部事件时有反例 `MTPortTrace.raw_sync_breaks`）。在 HTTP 研究域中，上下文等价恰好是端口轨迹相等（`MTHttpCompose.ice_iff_traceeq`），实现与 Profile v3 后端 profile 安全等价恰好是端口轨迹相等（`MTHttpCompose.seceq_iff_traceeqp`），可表示子域上精确可表达（`MTHttpCompose.h1x_expressive`）。第一个独立的精确实例：缓冲式后端连接与 `BStep mr` 双向模拟，在单独与每个前端上下文中观察相等（`MTHttpBuf.buf_ctx`），用 HAProxy 解析器时有提交请求的执行。复审修正：观察见证推出不可表达（`MTExpressiveness.witness_not_expressive`），整个 H1 不可表达（`MTHttp.h1_not_expressive`），但该研究域比现实 HTTP 后端宽；改变状态的静默步可以被观察（`MTHttp.silent_move_visible`）；定义域、初始状态与执行是独立义务（`MTHttp.dom_not_init`）。完整 H1 没有有效原始表示，连上下文等价类也没有 `list nat` 编码（`MTHttpEff.h1_no_rawrep`、`MTHttpEff.h1_no_class_code`，构造性对角化）；有效子研究域 `MTHttpEff.H1E` 有原始表示并保持观察嵌入 H1。HAProxy 分阶段模型的反向包含仍缺 stage 完备性。

<!-- entry results-main 1174 -->
- **元理论 MT-II 收尾与 MT-III-A：独立标准与观察充分性。** [`docs/mt-v5.md`](mt-v5.md)。H1X 是固定上下文与候选语义下最大的精确可表达子域（`MTHttpCompose.h1w_expressive_iff`、`MTHttpCompose.h1x_maximal`）。可索引、原始可表示、有效呈现分开：可索引不推出原始表示（`MTHttpEff.indexed_not_raw`），闭合族上的原始表示是闭合、可运行的项（`MTHttpEff.h1c_rawrep`），有效子研究域上精确可表达（`MTHttpEff.h1e_expressive`）。MT-III-A 把独立标准放在执行层：观察充分当且仅当标准在可达执行的观察等价类上为常值（`MTSufficiency.obs_sufficient_iff`，复用 `PSRealize.expressible_iff`）；SD 正确性拆成执行到观察、观察到 SD 载体、SD 谓词三个阶段，前两个阶段失败时任何 SD 谓词都无法修复（`MTSufficiency.sd_correct_iff`、`MTSufficiency.stage1_blocks`、`MTSufficiency.stage2_blocks`）。H1 下面加了独立的执行层（`MTHttpCrit.hobs_img`）；独立于 SD 的后端提交完整性基准 `MTHttpCrit.CommitOK` 在缓冲式后端上观察充分（`MTHttpCrit.buf_commit_sufficient`），剩下的 SD 义务只关于观察（`MTHttpCrit.buf_sd_reduces`）。


<!-- entry results-main 1175 -->
- **元理论 MT-III-B：HTTP 执行到 SD 语义。** [`docs/mt-v6.md`](mt-v6.md)。`CommitOK` 的关系 `Rq` 固定为三个有规范来源的基准：计数、视图对应、语义完整性（`MTBaseline.baseline_chain`，每一步都严格）。缓冲式后端的每个可达运行与一个 `CompTrace` 执行锁步对应（`MTSDCarrier.buf_exec`），执行级载体就是 SD 自己的 `SDTransChain.h1hop`（`MTSDCarrier.alphaX_h1hop`）。端口观察不含读方边界：同一观察可以对应 SDsafe 与违反 `HopSI` 的两个载体（`MTSDCarrier.reader_hidden`）；在忠实、稳定、消息终点忠实的读取器上，载体是观察的函数并且 SDsafe，读取器自身关系下的提交完整性也成立（合同是已证的充分条件）（`MTSDCarrier.carrier_factor`、`MTSDCarrier.noclose_chain`）。SDsafe 推出计数完整性（`MTBaseline.sdsafe_count`），与视图对应、语义完整性互不蕴含（`MTBaseline.classification`）：SD 刻画边界与归属，不刻画请求内容。RFC profile 读取器上有贯通执行、观察与载体的受限正面实例（`MTBaseline.h1_instance`）。

<!-- entry results-main 1176 -->
- **元理论 MT-III-B2：性质相对的表达能力。** [`docs/mt-v7.md`](mt-v7.md)。研究目标从完整行为表达改为指定安全性质的表达。观察对性质充分，当且仅当观察等价包含于性质等价（`MTPropExpr.suff_iff_incl`）；实现关系、观察等价、性质等价的两个包含都要单独证明，反方向与正方向都有有限反例（`MTPropExpr.chain_incl`、`MTPropExpr.strict_aq`、`MTPropExpr.fail_aq`）。对性质族充分等价于逐个充分，也等价于存在统一的谓词映射，不用选择原则（`MTPropExpr.uniform_iff_family`）；有效统一推出布尔统一，再推出统一充分，严格性未证（`MTPropExpr.eff_bool`、`MTPropExpr.bool_unif`）。关系层上，每个充分关系都包含于完整行为等价，当且仅当性质族区分完整行为（`MTPropExpr.all_kernels_iff`）；性质是完整行为的函数时，严格粗化恰好等于不区分（`MTPropExpr.strict_iff_nsep`），有限可判定时还能构造出丢失行为的充分抽象（`MTPropExpr.finite_fun_coarser`、`MTPropExpr.nontrivial_coarser`）。计数完整性推不出 SDsafe（`MTBaseline.count_not_sdsafe`）。

<!-- entry results-main 1177 -->
- **元理论 MT-III-C：SD 1.0 的语义忠实性。** [`docs/mt-v8.md`](mt-v8.md)。SD 1.0 不是「请求走私」的唯一忠实定义，而是若干独立标准中一部分的忠实定义：相对 `DToken` 无条件忠实，相对 `DAuth` 在 `PairCover` 下忠实（`MTSDAssess.sd_dtoken_faithful`、`MTSDAssess.sd_dauth_faithful`）；相对计数完整性可靠而不完备，相对语义完整性既不可靠也不完备（`MTSDAssess.sd_count_not_complete`、`MTSDAssess.sd_sem_neither`）。一个固定谓词不能同时忠实于语义不同的两个标准（`MTSemAdequacy.faithful_excl`），因此任何载体谓词都不能同时忠实于计数完整性与视图对应（`MTSDAssess.no_count_view_faithful`）。内部分类完备、语义完备、研究域未被覆盖时的有限样本一致三者互不替代（`MTSemAdequacy.exhaustive_not_complete`、`MTSemAdequacy.sample_not_faithful`）；忠实推出观察充分（`MTSemAdequacy.faithful_suff`）。

<!-- entry results-main 1178 -->
- **元理论 MT-III-D：系统级性质保持与证据迁移。** [`docs/mt-v9.md`](mt-v9.md)。对全部性质的系统等价恰好是轨迹相等，指定的较小性质族可能严格更弱（`MTSystem.all_props_iff_traces`、`MTSystem.syseq_not_traces`），能区分一切系统恰好等于每个系统对闭包封闭（`MTSystem.separates_iff_closed`）。抽象系统上每个安全性质都迁移到具体系统，当且仅当具体执行的像落在抽象系统内；双向迁移当且仅当像相等（`MTSystem.transfer_all_iff`、`MTSystem.exact_all_iff`）。单系统上的逐模型系统级充分恒成立，跨模型统一要求像相同的系统判决相同（`MTSystem.single_trivial`、`MTSystem.uniform_sys_iff`）。性质族等价一般不对上下文封闭（`MTSystem.syseq_not_ctx`）。

<!-- entry results-main 1179 -->
- **元理论 MT-IV-A：有效表示与判定的基础。** [`docs/mt-v10.md`](mt-v10.md)。判定分 `Prop` 析取、和类型、布尔过程三层；唯一选择是从前者得到统一函数的充分条件（`MTEffPres.log_uniform_uc`），两个半判定加析取则直接给出布尔过程数据（`MTEffPres.post_dec_data`）。研究对象有可判定相等时，表示的覆盖已经给出编码器与任意两表示间的翻译（`MTEffPres.cover_encoder`、`MTEffPres.search_translation`）；否则换表示需要翻译数据（`MTEffPres.transport_code`）。对每个性质都要求判定过程推出排中律（`MTEffPres.uniform_all_lem`）。

<!-- entry results-main 1180 -->
- **元理论 MT-IV-B：有限、有界与无限语义。** [`docs/mt-v11.md`](mt-v11.md)。单独的有限性（组件、状态、执行、观察、有界）都不自动给出可判定性。可判定性质总有两值的充分抽象，但列出它实际出现的值推出有限全知原则（`MTFinite.verdict_abstraction`、`MTFinite.image_listing_lpo`）；有限状态的可达不变量有闭合的布尔过程（`MTFinite.reach_dec`）；逻辑上界与可计算上界不同（`MTFinite.data_bound`、`MTFinite.uniform_bound_lpo`）。

<!-- entry results-main 1181 -->
- **元理论 MT-IV-C：计算模型与一般判定边界。** [`docs/mt-v12.md`](mt-v12.md)。模型下可计算推出有 Rocq 判定数据，反向取决于模型（`MTComput.computable_data`、`MTComput.mod_not_computable`）；数学归约不保持可计算性；程序可枚举的模型中对角谓词没有程序，排中律下它仍逻辑可判定（`MTComput.diagonal`、`MTComput.lem_not_computable`）。决定暂不引入外部可计算性库。

<!-- entry results-main 1182 -->
- **元理论 MT-IV-D：性质相对的可判定性。** [`docs/mt-v13.md`](mt-v13.md)。语义充分的抽象不自动给出抽象判定器：在程序可枚举且取反封闭的模型中，性质可直接判定、抽象充分，仍没有可计算的全局抽象判定器（`MTRelDec.no_total_abstract`）。代表元函数或因子映射是传递判定的充分条件，其中代表元在模型层不是必要条件（`MTRelDec.abs_from_rep`、`MTRelDec.effective_refine`）；只在合法输入上要求停机会改变结论（`MTRelDec.legal_domain_matters`）。

<!-- entry results-main 1183 -->
- **元理论 MT-IV-FINAL：可判定性综合。** [`docs/mt-v14.md`](mt-v14.md)。语义充分、逐对象判定、系统级判定、模型内保证分四层，逐步列出所需前提；Rocq 层有一条完整的充分条件链（`MTSynth.object_dec`、`MTSynth.system_dec`）；空域和单一实例的可判定不说明问题。固定 HTTP 候选的统一判定仍为 OPEN。

<!-- entry results-main 1184 -->
- **元理论 MT-V-A：四项研究目标的联合元理论。** [`docs/mt-v15.md`](mt-v15.md)。分别可满足不等于联合可满足（`MTJoint.separate_not_joint`）；不限定候选类时，按答案构造的候选同时满足四项（`MTJoint.trivial_joint`）；实现保证另需观察覆盖（`MTJoint.impl_guarantee`）。框架与候选无关，不评价 Profile v3。

<!-- entry results-main 1185 -->
- **元理论 MT-V-B1：候选准入与语义对应。** [`docs/mt-v16.md`](mt-v16.md)。冻结的 Profile v3 与 SD v1.0 目前不能装配成完整候选，逐字段映射表给出 EXACT、DERIVED、CONDITIONAL、PARTIAL、MISSING、MISMATCH；准入分数学、定义依赖、外部审查三层，数学层不蕴含充分性（`MTAdmit.admmath_not_adequate`）；判定器的三种否定已分开（`MTAdmit.decider_levels`、`MTAdmit.correct_not_computable`）；评价结果层中 `Unknown` 不是强解释也不是相反结论（`MTAdmit.unknown_not_contrary`）；精确覆盖只是充分条件（`MTAdmit.preserving_not_exact`）。不修改任何冻结定义。

<!-- entry results-main 1186 -->
- **元理论 MT-V-B2：固定候选的联合证明义务评价与证据边界。** [`docs/mt-v17.md`](mt-v17.md)。目标对候选字段的依赖矩阵（`MTEval.dep_linked_sd` 等）；在读取派生且充分的前提下，已证明的强解释失败可以归因于证据未定案（`MTEval.strong_failure_is_evidence`）；强解释、证据定案与评价结果的六个蕴含方向，不加前提时都有反例（`MTEval.settled_not_strong`、`MTEval.strong_not_settled`、`MTEval.strongE_not_strong` 等）；缩小候选类可使联合命题不成立（`MTEval.admission_changes_joint`）；联合命题分给定、存在、模型内三种判定器版本（`MTEval.diag_exists_not_model`）。固定候选的证据等级表不扩大已有证明；Profile v3 与 SD v1.0 的联合命题仍是 OPEN。

<!-- entry results-main 1187 -->
- **元理论 MT-V-C：跨分支综合与联合命题的证据边界。** [`docs/mt-v18.md`](mt-v18.md)。固定基线后，把各分支的结论按来源、域、观察、标准与前提登记，列出联合命题的义务总表。Profile v3 加 SD v1.0 的联合命题是 OPEN：没有证明，也没有否定。SD v1.0 在载体层与 `DToken` 等价；公共抽象、事实读取与判定器尚未给出；历史评价没有验证联合命题，也不给出 Profile v3 的表达上界。联合命题本身推不出判定对实现完备（`MTEval.joint_not_preserving`）。

<!-- entry results-main 1188 -->
- **元理论 MT-FINAL：最终报告。** [`docs/mt-final.md`](mt-final.md)。回答五个问题：当前的终极命题、已证明的一般关系、被反例否定的推理、固定候选的结论、开放问题及所需证据。原始终极命题与当前联合命题分开陈述，互不代替。Profile v3 加 SD 1.0 只装配了一部分，联合命题是 OPEN。核心定义与陈述冻结在 [`docs/mt-v1-freeze.txt`](mt-v1-freeze.txt)。实现没有完整编码，不排除联合命题有模型内的判定（`MTEval.joint_model_without_impl_code`）。

<!-- entry results-proved 1280 -->
- MT01–MT10（MT-I）：研究域与合法组合、非空性与标准非平凡性；实现与 Profile 的双层语义；三层观察与 α 的信息来源；Over、Under、Exact 三层上下文关系与安全迁移、单体与上下文等价的分离；独立标准的接口与轨迹层表示；三种强度的可表达性；可达观察上的可靠性、完备性与违反方向的逻辑原则；有效表示与四种可判定性；NV1–NV7 退化见证；终极命题的分解、系统级迁移、条件判定与有限非平凡实例；SD v1.0、DA、P3 的接入；

<!-- entry results-proved 1281 -->
- MT-F01–MT-F04、MT11–MT20（MT-II-A）：语义终极命题与逐点排中律等价；有效终极命题与 Σ 类型判定器；三层可表达性；实现与 Profile 上下文等价、商语义；可表达性的必要条件、充分条件与表示定理；逐点不推全局的反例与有向条件；组合闭包；最小表示的类数界；观测粗化与细化；

<!-- entry results-proved 1282 -->
- MT-F05–MT-F07、MT21–MT30（MT-II-B）：有效终极命题与原始可判定性的双向构造；固定候选的有效命题；类区分、等价保持与商对应；HTTP/1.1 后端研究域与 Profile v3 后端空间；两种上下文的过近似；HAProxy 分阶段模型的贯通证明；静默自循环不可见；`SimTo` 非全；单独上下文的反向条件；

<!-- entry results-proved 1283 -->
- MT-F08–MT-F10、MT31–MT40（MT-II-C）：观察见证推出不可表达，完整 H1 不可表达；静默自循环与改变状态的内部步之分，非空性义务；完整 H1 无原始表示、无等价类编码，有效子研究域；端口轨迹、静默闭包与 `Par` 的投影、重建与组合性；H1 中上下文等价等于端口轨迹相等；反向包含提升到前端上下文；缓冲式后端的精确实例；环境相对精确性；HTTP 表示定理；

<!-- entry results-proved 1284 -->
- MT-F11、MT-F12、MT41–MT50（MT-II 收尾与 MT-III-A）：H1X 最大性；可索引、原始可表示、有效呈现的分离与闭合实例；有效子研究域的精确可表达性；执行层独立标准与可达观察充分性；观察精化；三阶段分解与逐阶段反例；H1 执行层接口；独立 HTTP 基准的观察充分性与 SD 义务的化简；


<!-- entry results-proved 1285 -->
- MT-F13–MT-F15、MT51–MT60（MT-III-B）：三个固定 HTTP 基准与其严格蕴含；忠实模型无反例、真实解析器上的提交运行、合成固定模型内两种判决；五个性质的分类与 SDsafe 的精确位置；执行与 `CompTrace` 的锁步对应；执行级 SD 载体与 SD 的 `h1hop` 相同；读方边界不可观察；合同下观察到载体的映射与性质保持；良构性迁移、计数可迁移、视图对应不可迁移；RFC 读取器上的受限正面实例；

<!-- entry results-proved 1286 -->
- MT-F16–MT-F18、MT61–MT70（MT-III-B2）：载体可恢复严格强于性质可表达；`Rq_sem` 与 `Rq_hap` 互不蕴含；单模型充分与模型族统一充分的区分；术语与量词表；三层等价与包含、两个方向的有限反例；核与精化；族充分的三种等价形式与有效版本；完整行为与性质族的精确关系；严格粗化的关系、函数、可计算三层；有效统一、布尔统一与统一充分的分级；计数完整性推不出 SDsafe；四种独立性与证据来源登记；MT01–MT60 继承矩阵；

<!-- entry results-proved 1287 -->
- MT71–MT80（MT-III-C）：SD 1.0 主张清单；内部分类完备、语义完备、外部覆盖的分层与互不替代；独立标准来源审查；执行、观察、载体、SD 四段的可靠与完备方向及其组合；忠实性的迁移与观察充分性；不同标准下的唯一性与互斥；研究域的限制、粘合与平凡一致；研究域未被覆盖时有限样本推不出忠实；第一份 SD 1.0 语义评价；

<!-- entry results-proved 1288 -->
- MT-F23–MT-F26、MT81–MT90（MT-III-D）：样本全覆盖定理与严格强弱标准；编码层布尔表示的等价；系统级性质的刻画与性质族系统等价；逐执行与系统级充分性的关系；单向与双向迁移的充要条件；跨模型统一的像刻画；上下文封闭条件与反例；有限证据推广的附加条件；EVAL 主张接口；

<!-- entry results-proved 1289 -->
- MT-F27–MT-F29、MT91–MT100（MT-IV-A）：给定性质反向迁移的条件；性质族闭包算子与分离刻画；证据层次分类；现有计算性定义审计；三层判定及互换；搜索型的 Post 定理；有效表示、编码器与翻译；统一性的经典强度；抽象实例；

<!-- entry results-proved 1290 -->
- MT-F30–MT-F33、MT101–MT110（MT-IV-B）：透明的 Post 构造与闭合实例；逻辑判定与有限全知原则的等价；翻译的复合与性质保持；有限性分类与分离；有界语义的判定与截断界；上界与枚举；有限观察与充分抽象；有限状态不变量判定；

<!-- entry results-proved 1291 -->
- MT-F34–MT-F37、MT111–MT120（MT-IV-C）：观察判定所需的计算表示；有限覆盖到精确枚举；计算模型接口与三层可判定性；保持性与对角边界；计算性主张审计与依赖决策；

<!-- entry results-proved 1292 -->
- MT-F38–MT-F41、MT121–MT130（MT-IV-D）：研究域上的充分性；抽象与原性质判定的传递条件；全局抽象判定器的模型内反例；细化、统一性与全称性质；合法域上的可计算性传递；

<!-- entry results-proved 1293 -->
- MT-F42–MT-F45、MT131–MT140（MT-IV-FINAL）：代表元三层与模型内反例；细化的四种情形；携带数据的有限统一；定义桥接、系统级判定、停机规约、受限域与表示变换；否定结果分类；

<!-- entry results-proved 1294 -->
- MT-F46–MT-F48、MT141–MT150（MT-V-A）：抽象谓词沿可计算因子映射传递；研究上下文、候选与联合命题；分别与联合存在；目标间的蕴含与独立性；实现保证迁移；平凡满足审计；

<!-- entry results-proved 1295 -->
- MT-F49–MT-F53、MT151–MT160（MT-V-B1）：研究目标与良构性；判定器与候选分离及模型内不可计算实例；三值评价结果层；保持条件弱于精确覆盖；合并组合的完备性损失；事实读取派生与查表候选、复制候选；映射表与义务清单；

<!-- entry results-proved 1296 -->
- MT-F54–MT-F58、MT161–MT170（MT-V-B2）：对角实例的判定器状态、EVAL 状态对应、准入范围、编码覆盖五层；目标与字段依赖；解释失败的归因；共享强解释的条件；三层解释关系；准入改变联合命题；三种判定器版本；兼容矩阵与证据等级；

<!-- entry results-proved 1297 -->
- MT-F59–MT-F62、MT171–MT180（MT-V-C）：精确表达与性质表达分开；三层解释关系的六个方向各有无前提反例；联合命题推不出 `Preserving`；目标与字段依赖矩阵的 `alpha` 列补全；跨分支主张表与联合义务总表；

<!-- entry results-proved 1298 -->
- MT-F63–MT-F66、MT181–MT190（MT-FINAL）：有效表示的否定结果限定到完整对象与等价类编码；五组核心定理索引；义务 J1–J16 的类别与承接方；固定候选的装配状态；公理、经典前提、引用与冻结审计；

<!-- entry roadmap-done 1970 -->
| 元理论 MT-I（MT01–MT10） | 完成：研究域 `Universe`（先于候选固定，基础文件不依赖候选定义）；双层语义 `ProfileSpace`；三层观察与 `SecDef`；`CompOver`、`CompUnder`、`CompExact`、`SecRel` 与单体等价的分离；独立标准、轨迹层表示与独立性审计；`Overapprox`、`Expressive`、`FunctionalExpressive`（原名 `EffExpressive`）；`SafetySound`、`SafetyComplete`、`Adequate`；`Pres`、`Decidable` 与逻辑、有界、有限轨迹可判定性；NV1–NV7；`CentralQuestion`、分解与重组、`central_system`、`impl_decision`、`central_nontrivial`；合成实例 `toy_central`；SD v1.0、DA、P3 的桥接；Profile v3、SD v1.0 的义务清单。没有修改任何冻结定义 | [`mt-v1.md`](mt-v1.md) |

<!-- entry roadmap-done 1971 -->
| 元理论 MT-II-A（MT-F01–MT-F04、MT11–MT20） | 完成：NV6b 与 `cq_iff_logical`、`lem_central`；`EffectiveCQ`、`RawRep`、`effective_semantic`、`effective_raw_decider`、`unat` 分离与可运行的合成实例；`EffectiveExpressive ⇒ FunctionalExpressive ⇒ Expressive`；`ICE`、`PCE`、`saturate_secrel`；`class_separation`、`expressive_from_reps`、`representation`；`pointwise_not_global`、`directed_expressive`；`secrel_compose`；`class_bound`、`count_not_sufficient`；`coarsen_secrel`、`refinement_tradeoff`；MT-I 文档更正 | [`mt-v2.md`](mt-v2.md) |

<!-- entry roadmap-done 1972 -->
| 元理论 MT-II-B（MT-F05–MT-F07、MT21–MT30） | 完成：`effective_to_raw`、`raw_to_effective`、`effective_iff_raw`；`EffectiveCQFor`、`effective_to_for`、`for_id_iff_raw`；`ClassSep`、`EqPres`、`QuotCorr`、`quot_corr`、`eqpres_needs_onto`；`H1`、`P3B`、`simto_over`、`h1s_overapprox`、`evidence_then_sim`；HAProxy 实例 `hap_simto`、`hap_over`、`hap_safe`、`hap_p3`、`hap_alone_read`；`stutter_ice`、`h1_not_total`、`exact_alone`；第一份 HTTP 表达能力评估 | [`mt-v3.md`](mt-v3.md) |

<!-- entry roadmap-done 1973 -->
| 元理论 MT-II-C（MT-F08–MT-F10、MT31–MT40） | 完成：`ObsWitness`、`witness_not_expressive`、`h1_not_expressive`、`h1_simto_not_total`；`HasInit`、`HasExec`、`dom_not_init`、`silent_move_visible`；`h1_no_rawrep`、`h1_no_class_code`、`H1E`、`h1e_rawrep`；`VRun`、`WStep`、`par_project`、`par_reconstruct`、`par_fintrace`、`par_trace_eq`、`raw_sync_breaks`；`ice_iff_traceeq`、`traceeqp_ctx`、`rev_ctx`；缓冲式后端 `buf_traceeq`、`buf_ctx`、`buf_seceq`、`buf_hap_exec`；`ExactOn`、`exacton_front`、`exacton_not_wider`、`eqon2_not_sym`；`seceq_iff_traceeqp`、`h1x_expressive`；MT-II-B 文档更正 | [`mt-v4.md`](mt-v4.md) |

<!-- entry roadmap-done 1974 -->
| 元理论 MT-II 收尾与 MT-III-A（MT-F11、MT-F12、MT41–MT50） | 完成：`h1w_expressive_iff`、`h1x_maximal`；`IndexedL`、`rawrep_indexed`、`indexed_not_raw`、`h1c_rawrep`、`h1e_expressive`；`ObsSufficient`、`obs_sufficient_iff`、`witness_unique`、`reach_matters`、`refine_sufficient`；`SDCorrect`、`AlphaKeeps`、`SDMatches`、`sd_correct_iff`、`stage1_blocks`、`stage2_blocks`、`three_failures`；`HRun`、`hbeta_img`、`hobs_img`；`CommitOK`、`buf_commit_sufficient`、`commit_nonvacuous`、`hidden_insufficient`、`buf_sd_reduces`；独立标准清单 | [`mt-v5.md`](mt-v5.md) |


<!-- entry roadmap-done 1975 -->
| 元理论 MT-III-B（MT-F13–MT-F15、MT51–MT60） | 完成：`Rq_count`、`Rq_view`、`Rq_sem`、`Rq_hap`、`baseline_chain`、`count_not_view`、`view_not_sem`；`HasCommit`、`GoodCommit`、`BadRun`、`faithful_no_bad`、`spec_good_commit`、`hap_exec_commit`、`fixed_nontrivial`；`sd_count`、`sdsafe_count`、`classification`；`SDsafe`、`buf_exec`、`alphaX`、`alphaX_h1hop`、`reader_hidden`、`no_obs_decider`、`alphaO`、`carrier_factor`、`contract_sdsafe`、`faithful_commit`、`noclose_chain`、`alphaO_needs_contract`；`wf_transfer`、`count_transport`、`view_not_on_carrier`、`h1_instance`；复用登记 | [`mt-v6.md`](mt-v6.md) |

<!-- entry roadmap-done 1976 -->
| 元理论 MT-III-B2（MT-F16–MT-F18、MT61–MT70） | 完成：`EqA`、`EqQ`、`suff_iff_incl`、`incl_ia`、`chain_incl`、`strict_ia`、`strict_aq`、`fail_ia`、`fail_aq`、`kernel_suff`、`refine_rel`；`FamilySufficient`、`UniformSufficient`、`BoolUniform`、`family_iff_each`、`uniform_canonical`、`uniform_iff_family`、`bool_uniform_lem`、`conj_not_family`；`Separates`、`KeepsBehaviour`、`fam_iff_full`、`fameq_coarsest`、`all_kernels_iff`、`prop_weaker`；`carrier_to_property`、`property_not_carrier`、`PerModel`、`UniformModels`、`uniform_iff_union`、`per_model_not_uniform`、`sem_hap_incomparable`；`StrictCoarser`、`FunCoarser`、`strict_iff_nsep`、`fun_strict`、`finite_fun_coarser`、`nontrivial_coarser`；`EffectiveUniform`、`eff_bool`、`bool_unif`；`count_not_sdsafe`；四种独立性、证据来源与继承矩阵 | [`mt-v7.md`](mt-v7.md) |

<!-- entry roadmap-done 1977 -->
| 元理论 MT-III-C（MT71–MT80） | 完成：`Sound`、`Complete`、`Faithful`、`adequate_pointwise`、`Exhaustive`、`exhaustive_not_complete`、`complete_not_exhaustive`、`SampleAgree`、`sample_not_faithful`；`StageSound`、`StageComplete`、`compose_faithful`、`one_way_stage`、`viol_from_sound`；`faithful_suff`、`not_suff_no_faithful`、`faithful_reencode`、`faithful_refine`；`faithful_unique`、`faithful_excl`、`between`；`faithful_sub`、`faithful_union`、`sub_not_sup`、`vacuous_equiv`；`sd_internal`、`sd_dtoken_faithful`、`sd_dauth_faithful`、`dtoken_dauth_agree`、`sd_count_sound`、`sd_count_not_complete`、`sd_sem_neither`、`no_count_view_faithful`；主张清单、标准来源与语义评价报告 | [`mt-v8.md`](mt-v8.md) |

<!-- entry roadmap-done 1978 -->
| 元理论 MT-III-D（MT-F23–MT-F26、MT81–MT90） | 完成：`sample_cover_faithful`、`faithful_sample`、`strictly_stronger`、`strictly_weaker`、`equiv_faithful`、`bool_eff_iff`；`SafeS`、`safe_form`、`SysEq`、`syseq_iff_closure`、`all_props_iff_traces`、`syseq_not_traces`、`SysSuff`、`obs_syssuff`、`syssuff_obs`、`syssuff_not_obs`、`transfer_all_iff`、`exact_all_iff`、`single_trivial`、`uniform_sys_iff`、`per_not_uniform`、`syseq_ctx`、`traces_ctx`、`syseq_not_ctx`、`cover_safe`、`repr_safe`；EVAL 主张接口与假设登记 | [`mt-v9.md`](mt-v9.md) |

<!-- entry roadmap-done 1979 -->
| 元理论 MT-IV-A（MT-F27–MT-F29、MT91–MT100） | 完成：`separates_iff_closed`、`proper_family_separates`、`reverse_without_exact`；`search`、`LogDec`、`SumDec`、`BoolDec`、`sum_bool`、`bool_sum`、`post_dec`、`EPres`、`Encoder`、`CodeDec`、`enc_decides`、`code_log`、`cover_encoder`、`Translation`、`transport_code`、`search_translation`、`uniform_all_lem`、`uniform_halt_lpo`、`instance_not_decider`、`rawrep_pres`、`decidable_booldec`、`even_unary`、`halt_sem`；审计与计算依据登记 | [`mt-v10.md`](mt-v10.md) |

<!-- entry roadmap-done 1980 -->
| 元理论 MT-IV-B（MT-F30–MT-F33、MT101–MT110） | 完成：`post_dec_data`、`div3_runs`、`halts_logdec_lpo`、`trans_comp`、`transport_prop`；`Listed`、`fin_states_not_fin_traces`、`bounded_listed`、`enum_bounded`、`enum_cutoff`、`data_bound`、`uniform_bound_lpo`、`exact_of_listing`、`parity_sufficient`、`verdict_abstraction`、`image_listing_lpo`、`reach_dec`、`history_not_state`、`toy_bounded`、`toy_cutoff`；三张矩阵 | [`mt-v11.md`](mt-v11.md) |

<!-- entry roadmap-done 1981 -->
| 元理论 MT-IV-C（MT-F34–MT-F37、MT111–MT120） | 完成：`obs_rep_safety`、`obs_listing_not_decision`、`listed_exact`、`one_component_infinite`、`computable_data`、`mod_not_computable`、`preserve`、`reduction_not_enough`、`diagonal`、`lem_not_computable`、`principle_relations`；主张审计、外部库隔离试验、依赖决策 | [`mt-v12.md`](mt-v12.md) |

<!-- entry roadmap-done 1982 -->
| 元理论 MT-IV-D（MT-F38–MT-F41、MT121–MT130） | 完成：`decides_data`、`reduction_must_compute`、`composition_must_hold`、`ker_iff_factor`、`abs_from_rep`、`image_dec`、`no_total_abstract`、`effective_refine`、`finite_uniform`、`each_not_uniform`、`pointwise_not_universal`、`on_transfer`、`legal_domain_matters` | [`mt-v13.md`](mt-v13.md) |

<!-- entry roadmap-done 1983 -->
| 元理论 MT-IV-FINAL（MT-F42–MT-F45、MT131–MT140） | 完成：`modn_image_total`、`no_computable_rep`、`semantic_refinement_not_enough`、`finite_uniform_data`、`object_dec`、`system_dec`、`totalon_not_total`、`decideson_not_totalon`、`equivalent_representations`；MT-IV 闭合 | [`mt-v14.md`](mt-v14.md) |

<!-- entry roadmap-done 1984 -->
| 元理论 MT-V-A（MT-F46–MT-F48、MT141–MT150） | 完成：`refine_computable`、`Context`、`Candidate`、`Joint`、`separate_not_joint`、`trivial_joint`、`faithful_strong`、`impl_guarantee`、`impl_exact` | [`mt-v15.md`](mt-v15.md) |

<!-- entry roadmap-done 1985 -->
| 元理论 MT-V-B1（MT-F49–MT-F53、MT151–MT160） | 完成：`ResearchGoal`、`Correct`、`decider_levels`、`correct_not_computable`、`StrongE`、`unknown_not_contrary`、`preserving_not_exact`、`derived_strong_independent`、`copy_joint`；字段映射表与义务清单 | [`mt-v16.md`](mt-v16.md) |

<!-- entry roadmap-done 1986 -->
| 元理论 MT-V-B2（MT-F54–MT-F58、MT161–MT170） | 完成：`dep_*`、`strong_failure_is_evidence`、`strong_shared`、`strong_not_settled`、`admission_changes_joint`、`JointExists`、`diag_exists_not_model`；兼容矩阵与证据等级 | [`mt-v17.md`](mt-v17.md) |

<!-- entry roadmap-done 1987 -->
| 元理论 MT-V-C（MT-F59–MT-F62、MT171–MT180） | 完成：评价基线冻结；表达、充分、判定、解释与实现级结果的跨分支主张表；联合义务 J1–J16；固定候选的联合命题保持 OPEN；`joint_not_preserving`、`settled_not_strong`、`strongE_not_strong`、`strongE_not_settled` | [`mt-v18.md`](mt-v18.md) |

<!-- entry roadmap-done 1988 -->
| 元理论 MT-FINAL（MT-F63–MT-F66、MT181–MT190） | 完成，已通过最终交叉验收，MT v1.0 闭合（冻结基线 `051a6ed`）：最终基线；两个终极命题的对照；五组核心定理；固定候选的装配状态与结论矩阵；J1–J16 的类别与承接方；`joint_model_without_impl_code`；`scripts/mt-freeze.py` 冻结核心定义与陈述 | [`mt-final.md`](mt-final.md) |

<!-- entry roadmap-coverage 2570 -->
| MT 移交的开放问题（MT v1.0 已闭合） | 联合义务 J1–J16 按类别与承接方见 [`mt-final.md`](mt-final.md) 第 9 节；各阶段留下的具体问题： HAProxy 分阶段模型与前端上下文中的执行到 SD 载体映射；真实 RFC 读取器的一般消息终点报告；带内容的载体扩展与 SD 请求完整性分层的对应；多跳链上的同一分解；HAProxy 分阶段模型上的观察充分性；HAProxy 实例的反向包含（stage 完备性与 `IEnv` 中的可达性）；两个可变组件与多端口组件的组合定理；有效子研究域上的可判定性与 `EffectiveCQFor H1E`；带逐槽角色兼容的双可变组件研究域与 nginx 实现模型接入；`R_HTTP` 与 `EffectiveCQFor U_HTTP R_HTTP P3 SD_v1.0`；有向性之外的全局一致性条件；HTTP 研究域的具体选择及其与 PES 外部观察、P3 顺序观察、SD 载体的映射（MT-O1）；任意元数与拓扑的组合语义，P3 组合作为 `PExec` 的实例（MT-O2）；Exact 层的第一个 HTTP 结果或不可能性（MT-O3）；可表达性与可判定性的权衡与受限 Profile 类的可判定性分类（MT-O4，MT-IV）；比源码闭包更强的独立性形式（MT-O5）；Profile v3、SD v1.0 的 13 项义务（O-U1–O-C1） | [`mt-v1.md`](mt-v1.md) MT10、[`mt-v2.md`](mt-v2.md)、[`mt-v3.md`](mt-v3.md)、[`mt-v4.md`](mt-v4.md)、[`mt-v5.md`](mt-v5.md)、[`mt-v6.md`](mt-v6.md)、[`mt-v7.md`](mt-v7.md)、[`mt-v8.md`](mt-v8.md)、[`mt-v9.md`](mt-v9.md)、[`mt-v10.md`](mt-v10.md)、[`mt-v11.md`](mt-v11.md)、[`mt-v12.md`](mt-v12.md)、[`mt-v13.md`](mt-v13.md)、[`mt-v14.md`](mt-v14.md)、[`mt-v15.md`](mt-v15.md)、[`mt-v16.md`](mt-v16.md)、[`mt-v17.md`](mt-v17.md)、[`mt-v18.md`](mt-v18.md) 尚未解决的问题 |

<!-- entry limitations-scope 3200 -->
| MT-I | 终极命题只有定义与抽象结果，没有在 HTTP 研究域上证明或证伪；合成实例 `MTToy` 是合成模型（E1），研究域无限；组合只有统一上下文中同质组件的形式（全是实现或全是 profile），不含混合组合；SD v1.0 与 DA 标准的对应只在 SD 载体上陈述，研究域观察到载体的映射未定义；P3 只以一元上下文接入；判定过程的可计算性是元层面的解读（闭合、无公理的 Rocq 项），没有内部的可计算性理论；标准与 SD 的独立性、代码不含判决都是源码审计，不是定理 | [`mt-v1.md`](mt-v1.md) MT03、MT09、MT10 |

<!-- entry limitations-scope 3201 -->
| MT-II-A | 语义终极命题 `CentralQuestion` 与逐点排中律等价，经典元理论中平凡，没有计算内容；有效命题 `EffectiveCQ` 只有定义、谓词研究域与合成实例，HTTP 研究域上未证；「不存在判定器」（如停机谓词）只是元层面陈述，Rocq 内部没有可计算性理论；转换与代码不含判决是源码审计；表示定理是抽象层结果，HTTP 研究域的 `ICE` 类未确定；类数界只是必要条件 | [`mt-v2.md`](mt-v2.md) |

<!-- entry limitations-scope 3202 -->
| MT-II-B | HTTP 研究域只有后端角色一个可变槽位，前端是固定的 nginx 参考读取器；观察只有端口事件，没有响应方向与请求独立身份；HAProxy 实例只证明了过近似，并依赖 PC 局部合同 H8a–H8g；`SimTo` 在整个研究域上不是全关系，过近似结论只在可模拟子域上；SD v1.0 尚未接入 H1 观察 | [`mt-v3.md`](mt-v3.md) |

<!-- entry limitations-scope 3203 -->
| MT-II-C | 组合定理只替换一个组件，另一侧是全部可见的固定组件，观察是有限端口轨迹（不含拒绝与死锁）；完整 H1 的不可表达性来自比现实 HTTP 后端宽得多的组件（`cdlv`），不说明 Profile v3 表达不了现实实现；第一个精确实例与 profile 共享读取器，精确性在连接管理层；HAProxy 分阶段模型的反向包含未证；有效子研究域 `H1E` 只有原始表示，安全问题的可判定性未研究；「定义不引用 profile」是源码审计 | [`mt-v4.md`](mt-v4.md) |

<!-- entry limitations-scope 3204 -->
| MT-III-A | 独立基准只有一个（后端提交完整性 `CommitOK`），只在缓冲式后端上证明观察充分；请求与写的对应关系 `Rq` 是参数（MT-III-B 已固定为三个基准）；标准与 SD 的独立性是源码审计；「有效呈现」是元层面的性质；SD 的可靠性与完备性未证（观察到载体的映射见 MT-III-B） | [`mt-v5.md`](mt-v5.md) |


<!-- entry limitations-scope 3205 -->
| MT-III-B | 只有缓冲式后端一个模型，HAProxy 分阶段模型与前端上下文未做；观察到 SD 载体的映射只在读取器合同（忠实、稳定、消息终点忠实）下证明，合同的必要性未证，真实 RFC 读取器的消息终点只在一个运行上验证；视图对应与语义完整性不能迁移到 SD 载体，SD 不刻画请求内容；基准的规范来源（`ReqFwd.faithful`、`CompTrace.Inv` 实例）是否就是正确的请求完整性规范，仍是人工选择；独立性是源码审计 | [`mt-v6.md`](mt-v6.md) |

<!-- entry limitations-scope 3206 -->
| MT-III-B2 | 性质相对表达能力的定理都在一般抽象层，HTTP 上只有 MT-III-B 的实例；对一切抽象的陈述用关系核表示，限定为函数核需要商或命题外延，未引入；规范独立与经验独立只登记、没有机器证据，经验独立全部 OPEN；数学独立只由人工审查支持，登记为 CONDITIONAL；函数层严格粗化只在有限可判定条件下构造；布尔统一与有效统一之间的严格性未证 | [`mt-v7.md`](mt-v7.md) |

<!-- entry limitations-scope 3207 -->
| MT-III-C | HTTP 实例只在缓冲式后端一个模型上；`DToken`、`DAuth`、文献读法与 SD 共用载体，独立性只在谓词层面；标准是否适合作独立基准是人工审查（REVIEW）；有效性与可判定性未研究；外部覆盖由 EVAL 负责，有限样本一致不推出普遍忠实 | [`mt-v8.md`](mt-v8.md) |

<!-- entry limitations-scope 3208 -->
| MT-III-D | 全部在一般抽象层，没有新的 HTTP 实例；系统只用轨迹集合表示，不涉及分支时间、公平性与活性；上下文是单参数的关系像；与 MT-II 上下文等价的衔接和 EVAL 接口是人工审查；模型到实现的包含是外部义务 | [`mt-v9.md`](mt-v9.md) |

<!-- entry limitations-scope 3209 -->
| MT-IV-A | 审计是人工审查；`MTEffPres` 不涉及 HTTP，当前 Profile v3 与 SD 1.0 在任何 HTTP 子研究域上的判定过程仍未给出；本仓库没有计算模型，内部可计算性无法陈述；`cover_encoder` 的搜索只保证终止 | [`mt-v10.md`](mt-v10.md) |

<!-- entry limitations-scope 3210 -->
| MT-IV-B | 只在一般抽象层与合成实例；有限状态判定只处理状态不变量，历史性质需要监视器乘积（未做）；没有不可判定性证明，经典原则的推出只是逻辑强度下界；抽取运行是一次性本地试验 | [`mt-v11.md`](mt-v11.md) |

<!-- entry limitations-scope 3211 -->
| MT-IV-C | 计算模型只是参数化接口加两个参考实例；没有可枚举、复合封闭且带通用求值器的模型；合法性谓词下的部分判定未进接口；外部库试验是一次性本地结果 | [`mt-v12.md`](mt-v12.md) |

<!-- entry limitations-scope 3212 -->
| MT-IV-D | 否定结果相对于合成模型的性质，不是任何 HTTP 性质的不可判定性；固定 HTTP 候选的抽象判定器未研究；没有带通用求值器的模型 | [`mt-v13.md`](mt-v13.md) |

<!-- entry limitations-scope 3213 -->
| MT-IV-FINAL | 固定 HTTP 候选在非平凡合法域上的判定算法与不可判定边界均未建立；系统级链条只在 Rocq 层；部分停机反例用极小模型 | [`mt-v14.md`](mt-v14.md) |

<!-- entry limitations-scope 3214 -->
| MT-V-A | 框架与候选无关，未装配 Profile v3 与 SD v1.0；应固定哪个候选类没有回答；反例是极小系统；事实忠实性是外部证据 | [`mt-v15.md`](mt-v15.md) |

<!-- entry limitations-scope 3215 -->
| MT-V-B1 | 未装配完整候选；`read`、`dec` 在冻结版本中缺失；复制候选不被数学准入排除；正确判定器的存在性在 Rocq 层 OPEN；事实语义与案例忠实性是外部证据 | [`mt-v16.md`](mt-v16.md) |

<!-- entry limitations-scope 3216 -->
| MT-V-B2 | 评价框架，不评价 Profile v3 与 SD v1.0；解释评价退化为证据充分性只在派生读取与充分的条件下证明，未证明现有 EVAL 协议发生；联合命题仍 OPEN | [`mt-v17.md`](mt-v17.md) |

<!-- entry limitations-scope 3217 -->
| MT-V-C | 只综合固定基线的版本，不重做历史评价；联合命题 OPEN；公共 `alpha`、`read`、`dom`、`dec` 尚无对象；标准来源、事实记录与源码对应依赖人工审查；综合由同一代理完成 | [`mt-v18.md`](mt-v18.md) |

<!-- entry limitations-scope 3218 -->
| MT-FINAL | 联合命题对 Profile v3 加 SD 1.0 仍是 OPEN，候选只装配了一部分；没有标准计算模型下的不可判定性定理；判定域与判定器的义务没有承接的研究线；反例多为合成实例；综合与审计由同一代理完成 | [`mt-final.md`](mt-final.md) |

<!-- entry architecture-graph 2400 -->
    MT["元理论 MT-I<br/>研究域、Expressive、Adequate、Decidable、CentralQuestion"] -->|已证：sd_v10_dtoken_adequate、sd_v10_dauth_adequate（条件）| H
    J -->|复用：独立标准候选| MT
    P3 -->|已证：p3_obsle_over（一元 Over 层）| MT
    PS -->|复用：expressible_iff| MT
    PF -->|复用：Safe、Violation、LEM、DNE| MT

<!-- entry architecture-relations 6910 -->
| 元理论 MT-I：研究域与三个性质 | 已证（抽象框架）；HTTP 研究域上未证 | `MTCentral.central_decompose`、`MTCentral.central_system`、`MTCentral.impl_decision`、`MTCentral.id_expressive_adequate`、`MTNonVacuity.nontrivial_excludes`、`MTToy.toy_central` | 基础文件不依赖候选定义（`scripts/mt-indep.py`）；可表达性与充分性单独可被退化满足，实质在可判定性与构造约束，见 [`mt-v1.md`](mt-v1.md) |

<!-- entry architecture-relations 6911 -->
| SD v1.0、DA、P3 → MT | 已证（条件性：SD 载体上；P3 一元上下文） | `MTBridge.sd_v10_dtoken_adequate`、`MTBridge.sd_v10_dauth_adequate`、`MTBridge.dauth_cover_needed`、`MTBridge.sd_v10_readings_complete`、`MTBridge.p3_obsle_over`、`MTBridge.p3_obsle_not_under` | 充分性的前提依标准而不同（无条件、`PairCover`、排中律）；P3 精化是 Over 层，不是精确等价，见 [`mt-v1.md`](mt-v1.md) MT05、MT10 |

<!-- entry architecture-relations 6912 -->
| 语义与有效终极命题（MT-II-A） | 已证（抽象框架） | `MTSemanticStrength.cq_iff_logical`、`MTSemanticStrength.lem_central`、`MTEffective.effective_semantic`、`MTEffective.effective_raw_decider`、`MTRepresentation.representation`、`MTCharacterization.pointwise_not_global` | 语义命题等价于逐点排中律；有效命题给出 Σ 类型判定器；可表达性是区分等价类的上下文精确关系，满射时才是商嵌入（`MTCharacterization.quot_corr`），见 [`mt-v2.md`](mt-v2.md)、[`mt-v3.md`](mt-v3.md) |

<!-- entry architecture-relations 6913 -->
| PC、P3 → MT（HTTP 研究域） | 已证（过近似；条件性：PC 局部合同 H8a–H8g） | `MTHttp.simto_over`、`MTHttp.evidence_then_sim`、`MTHttpHap.hap_simto`、`MTHttpHap.hap_over`、`MTHttpHap.hap_p3`、`MTHttp.h1_not_total` | HAProxy 分阶段模型经 PC 证据被 Profile v3 后端 profile 模拟，单独与 nginx 参考前端两种上下文都是 `CompOver`；HAProxy 的精确等价未证，见 [`mt-v3.md`](mt-v3.md) |

<!-- entry architecture-relations 6914 -->
| 端口轨迹组合性 → HTTP 上下文精确性（MT-II-C） | 已证（H1：单个可变后端槽位，固定的 nginx 参考前端） | `MTPortTrace.par_fintrace`、`MTPortTrace.par_trace_eq`、`MTHttpCompose.ice_iff_traceeq`、`MTHttpCompose.seceq_iff_traceeqp`、`MTHttpCompose.h1x_expressive`、`MTHttpBuf.buf_ctx`、`MTHttpEff.h1_no_rawrep` | 组件级端口轨迹相等等价于一切上下文中的精确表达；缓冲式后端是第一个独立精确实例；完整 H1 无有效原始表示，有效子研究域 `H1E` 经恒等嵌入接入，见 [`mt-v4.md`](mt-v4.md) |

<!-- entry architecture-relations 6915 -->
| 执行层标准 → 观察 → SD 载体（MT-III-A） | 已证（阶段 1，缓冲式后端；阶段 2 见 MT-III-B） | `MTSufficiency.obs_sufficient_iff`、`MTSufficiency.sd_correct_iff`、`MTSufficiency.stage1_blocks`、`MTHttpCrit.buf_commit_sufficient`、`MTHttpCrit.buf_sd_reduces` | 观察充分性复用 `PSRealize.expressible_iff`；SD 正确性拆成三个可分别失败的阶段；独立基准 `CommitOK` 不引用 SD、DA、PES、P3，见 [`mt-v5.md`](mt-v5.md) |


<!-- entry architecture-relations 6916 -->
| HTTP 执行 → `CompTrace` 执行 → SD 载体（MT-III-B） | 已证（缓冲式后端；观察级映射在读取器合同下已证） | `MTSDCarrier.buf_exec`、`MTSDCarrier.alphaX_h1hop`、`MTSDCarrier.carrier_factor`、`MTSDCarrier.reader_hidden`、`MTBaseline.sdsafe_count`、`MTBaseline.classification` | 执行级载体复用 `SDTransChain.h1hop` 与 `SDTransJoint.h1_bridge`；观察不含读方边界；SDsafe 只推出计数完整性，见 [`mt-v6.md`](mt-v6.md) |

<!-- entry architecture-relations 6917 -->
| 观察 → 安全性质（MT-III-B2） | 已证（一般抽象层） | `MTPropExpr.suff_iff_incl`、`MTPropExpr.uniform_iff_family`、`MTPropExpr.all_kernels_iff`、`MTPropExpr.prop_weaker` | 性质充分是核包含；完整行为表达只在性质族区分行为时必要；复用 `MTSufficiency.refine_sufficient`，见 [`mt-v7.md`](mt-v7.md) |

<!-- entry architecture-relations 6918 -->
| 独立标准 → SD 1.0 的忠实性（MT-III-C） | 已证（分层；DA 标准上忠实，HTTP 提交基准上不忠实） | `MTSemAdequacy.compose_faithful`、`MTSemAdequacy.faithful_excl`、`MTSemAdequacy.sample_not_faithful`、`MTSDAssess.sd_dtoken_faithful`、`MTSDAssess.sd_count_not_complete`、`MTSDAssess.no_count_view_faithful` | 内部分类完备、语义完备与外部覆盖互不替代；EVAL 的有限材料评价只支持指定范围内的解释一致性，见 [`mt-v8.md`](mt-v8.md) |

<!-- entry architecture-relations 6919 -->
| 抽象系统 → 系统级保证（MT-III-D） | 已证（一般抽象层） | `MTSystem.transfer_all_iff`、`MTSystem.exact_all_iff`、`MTSystem.uniform_sys_iff`、`MTSystem.syseq_not_ctx` | 单向包含只支持抽象到具体的安全迁移；复用 `PFTransfer.safe_transfer`，见 [`mt-v9.md`](mt-v9.md) |

<!-- entry architecture-relations 6920 -->
| 语义表示 → 有效判定（MT-IV-A） | 基础已证（一般抽象层） | `MTEffPres.post_dec`、`MTEffPres.cover_encoder`、`MTEffPres.transport_code`、`MTEffPres.uniform_all_lem` | `MTEffPres.rawrep_pres`、`MTEffPres.decidable_booldec` 桥接 MT-I 与 MT-II 的定义；函数存在不等于算法，见 [`mt-v10.md`](mt-v10.md) |

<!-- entry architecture-relations 6921 -->
| 有限性 → 可判定性（MT-IV-B） | 条件性（一般抽象层） | `MTFinite.reach_dec`、`MTFinite.enum_cutoff_decides`、`MTFinite.image_listing_lpo` | 每种有限性都要配有效数据；复用 `MTDecision.enum_decidable`、`bounded_cutoff`，见 [`mt-v11.md`](mt-v11.md) |

<!-- entry architecture-relations 6922 -->
| 构造性判定 → 模型可计算性（MT-IV-C） | 依赖模型（一般抽象层） | `MTComput.computable_data`、`MTComput.mod_not_computable`、`MTComput.preserve` | 反向恒成立；正向需要模型条件，见 [`mt-v12.md`](mt-v12.md) |

<!-- entry architecture-relations 6923 -->
| 语义充分性 → 有效判定（MT-IV-D） | 条件性（一般抽象层） | `MTRelDec.abs_from_rep`、`MTRelDec.on_transfer`、`MTRelDec.no_total_abstract` | 充分性本身不够，见 [`mt-v13.md`](mt-v13.md) |

<!-- entry architecture-relations 6924 -->
| 语义充分性 → 系统级判定（MT-IV-FINAL） | 条件性（一般抽象层） | `MTSynth.object_dec`、`MTSynth.system_dec` | 还需抽象值上的判定数据与统一精确列表，见 [`mt-v14.md`](mt-v14.md) |

<!-- entry architecture-relations 6925 -->
| 四项研究目标 → 联合命题（MT-V-A） | 框架已定；一般层结果条件性 | `MTJoint.Joint`、`MTJoint.trivial_joint`、`MTJoint.impl_guarantee` | 联合命题需固定上下文和候选类，见 [`mt-v15.md`](mt-v15.md) |

<!-- entry architecture-relations 6926 -->
| 候选准入与判定器分离（MT-V-B1） | 数学层已定；定义依赖与外部审查不形式化 | `MTAdmit.AdmMath`、`MTAdmit.Correct`、`MTAdmit.strong_derived` | 见 [`mt-v16.md`](mt-v16.md) 第 7–10 节 |

<!-- entry architecture-relations 6927 -->
| 目标与候选字段的依赖（MT-V-B2） | 依赖矩阵已证；固定候选的联合评价 OPEN | `MTEval.dep_linked_sd`、`MTEval.strong_shared`、`MTEval.joint_exists_iff` | 见 [`mt-v17.md`](mt-v17.md) 第 2、7 节 |

<!-- entry architecture-relations 6928 -->
| 各分支结论到联合命题（MT-V-C） | 逐项登记；联合命题 OPEN | `MTJoint.Joint`、`MTAdmit.ResearchGoal`、`MTEval.joint_not_preserving` | 见 [`mt-v18.md`](mt-v18.md) 第 9 节 |

<!-- entry architecture-relations 6929 -->
| MT → 后续研究（MT-FINAL） | 框架与一般定理完成；义务按类别移交 | `MTAdmit.ResearchGoal`、`MTEval.JointModel`、`MTAdmit.preserving_exact_verdict` | 见 [`mt-final.md`](mt-final.md) 第 9、11 节 |

<!-- entry guide-concepts 6010 -->
| 研究域（MT） | `MTUniverse.Universe`、`MTUniverse.LegalI`、`MTUniverse.CritNonTrivial` | 实现、环境、组合上下文、执行轨迹、共同观察与独立标准，先于候选对象固定；标准非平凡是研究域层面的要求，不要求单个系统同时安全与不安全 |
| 上下文安全等价（MT） | `MTContext.CompOver`、`MTContext.CompExact`、`MTContext.SecRel`、`MTContext.MonoEq` | 统一关系相关的组件放进同一合法上下文，比较实现组合与 Profile 组合的观察集合；Over 层支持模型安全向实现迁移，Exact 层双向迁移；单体等价更弱 |
| 终极命题（MT） | `MTCentral.CentralQuestion`、`MTCentral.Admissible`、`MTExpressiveness.Expressive`、`MTAdequacy.Adequate`、`MTDecision.Decidable` | 存在 Profile 空间、安全定义、表示与判定过程，使表示可靠完备且有效性可判定，并且三个性质成立 |

| 有效终极命题（MT） | `MTEffective.RawRep`、`MTEffective.EffectiveCQ`、`MTSemanticStrength.SemanticCQ` | 原始输入的一阶表示随研究域固定；Profile 代码、转换与判定过程都是 `list nat` 上的函数；语义版本只要求逐点排中律 |
| 上下文等价类（MT） | `MTEquivalence.ICE`、`MTEquivalence.PCE`、`MTEquivalence.saturate` | 任何合法组合中替换一个槽位，观察集合不变；可表达性只依赖两侧的商 |

| HTTP 研究域（MT） | `MTHttp.H1`、`MTHttp.HComp`、`MTHttp.P3B`、`MTHttp.SimTo` | HTTP/1.1 后端角色组件（自身的迁移系统与部署环境），单独或位于 nginx 参考前端之后；候选是以读取器为参数的 Profile v3 后端 profile；模拟给出各上下文中的观察包含 |
| 端口轨迹（MT） | `MTPortTrace.VRun`、`MTPortTrace.par_fintrace`、`MTHttpCompose.TraceEqP`、`MTHttpCompose.H1X` | 组件自身的可见端口事件序列（静默步可改变状态）；在 `Par` 中组合运行由两侧轨迹交织而成，所以端口轨迹相等就是一切上下文中的精确表达 |
| 有效子研究域（MT） | `MTHttpEff.H1E`、`MTHttpEff.h1_no_rawrep` | 完整 H1 的上下文与等价类都太多，没有 `list nat` 编码；代码索引的组件族与前端族组成有效子研究域，经恒等嵌入保持观察 |
| 观察充分性（MT） | `MTSufficiency.ObsSufficient`、`MTSufficiency.SDCorrect`、`MTHttpCrit.CommitOK` | 独立标准写在执行上；它能在观察上陈述，当且仅当可达执行中同观察者同判决；SD 正确性再分为观察到 SD 载体的信息保留与 SD 谓词本身两步 |
| SD 载体映射（MT） | `MTSDCarrier.alphaX`、`MTSDCarrier.alphaO`、`MTBaseline.SemanticIntegrity` | 执行级载体由收到的写与读取器的消费记录组成，就是 SD 的 `h1hop`；观察只决定写方，读方边界目前只在读取器合同下由观察取得；固定的 HTTP 基准分计数、视图对应、语义三层，SD 只推出计数 |
| 性质相对表达能力（MT） | `MTPropExpr.EqQ`、`MTPropExpr.FamilySufficient`、`MTPropExpr.UniformSufficient`、`MTPropExpr.Separates` | 观察对性质充分就是观察等价包含于性质等价；性质族充分等价于逐个充分与统一映射；只有性质族区分完整行为时，才必须表达完整行为 |
| 语义忠实性（MT） | `MTSemAdequacy.Sound`、`MTSemAdequacy.Complete`、`MTSemAdequacy.Faithful`、`MTSemAdequacy.Exhaustive`、`MTSemAdequacy.SampleAgree` | 安全谓词经载体映射与独立标准逐点一致；内部分类穷尽、相对标准完备、与有限样本一致是三件不同的事；同一谓词不能忠实于两个语义不同的标准 |
| 系统级保证（MT） | `MTSystem.SafeS`、`MTSystem.SysEq`、`MTSystem.SysSuff`、`MTSystem.UniformSys`、`MTSystem.ctx` | 系统是轨迹集合；单向包含支持抽象安全到具体安全的迁移；轨迹相等是对全部性质的系统等价；性质族等价一般不对上下文封闭 |
| 有效表示与判定（MT） | `MTEffPres.EPres`、`MTEffPres.BoolDec`、`MTEffPres.CodeDec`、`MTEffPres.Translation` | 合法性与解码是函数，覆盖只在 `Prop`；布尔过程是数据；`Prop` 中的析取不是算法 |
| 有限性（MT） | `MTFinite.Listed`、`MTFinite.BoundedLength`、`MTFinite.ExactListing`、`MTFinite.reach_dec` | 数学有限、列表数据、精确列表、统一上界是不同的东西；状态不变量可判定需要后继函数与状态列表 |
| 可判定（三层） | `MTComput.LogicalDecidable`、`MTComput.ConstructivelyDecidable`、`MTComput.Computable` | 逻辑二选一、Rocq 判定数据、指定计算模型中的程序 |
<!-- entry guide-paths 8100 -->

### 元理论 MT

<!-- entry guide-paths 8110 -->

1. [`mt-v1.md`](mt-v1.md)：MT-I 阶段报告。开头的结论是总览；MT01–MT03 是研究域、双层语义与观察，MT04 是上下文等价，MT05 是独立标准与 DA 候选，MT06–MT08 是三个性质，MT09 是退化模型表，MT10 是终极命题、有限实例与 Profile v3、SD v1.0 的义务清单。代码在 `theories/MT*.v`，基础文件先读 `theories/MTUniverse.v` 与 `theories/MTCentral.v`。
2. [`mt-v2.md`](mt-v2.md)：MT-I 复审修正与 MT-II-A。MT-F01 是语义命题的强度（NV6b），MT-F03 是有效命题与 Σ 类型判定器，MT11–MT13 是上下文等价与商语义，MT14–MT20 是可表达性的必要条件、充分条件、反例与表示定理。代码在 `theories/MTSemanticStrength.v`、`theories/MTEffective.v`、`theories/MTEquivalence.v`、`theories/MTCharacterization.v`、`theories/MTMinimal.v`、`theories/MTRepresentation.v`。
3. [`mt-v3.md`](mt-v3.md)：MT-II-A 补强与第一个 HTTP 研究域。MT-F05、MT-F06 是有效命题的约化与固定候选，MT-F07 是商空间表述，MT21–MT29 是 H1 研究域、Profile v3 后端空间、过近似、上下文等价与证明义务，MT30 是第一份 HTTP 表达能力评估。代码在 `theories/MTHttp.v`、`theories/MTHttpHap.v`。
4. [`mt-v4.md`](mt-v4.md)：MT-II-B 复审修正与上下文精确性。MT-F08 是观察见证与不可表达，MT-F09 是静默步与非空性，MT-F10 是有效表示边界，MT31–MT35 是端口轨迹与 `Par` 组合性，MT36–MT37 是上下文等价与反向迁移，MT38 是缓冲式后端的精确实例，MT39 是环境相对精确性，MT40 是 HTTP 表示定理。代码先读 `theories/MTPortTrace.v`，再读 `theories/MTHttpCompose.v`、`theories/MTHttpBuf.v`、`theories/MTHttpEff.v`。
5. [`mt-v5.md`](mt-v5.md)：MT-II 收尾与 MT-III-A。MT-F11 是 H1X 最大性，MT-F12 是表示的四个层次，MT41–MT45 是执行层标准、观察充分性与三阶段分解，MT46 是独立标准清单，MT47–MT50 是 H1 执行层与独立 HTTP 基准。代码在 `theories/MTSufficiency.v`、`theories/MTHttpCrit.v`。
6. [`mt-v6.md`](mt-v6.md)：MT-III-B。MT-F13 是三个固定基准，MT-F14 是固定模型上的非平凡性，MT-F15 是五个性质的分类；MT51–MT54 是 SD 载体、锁步执行、观察携带的信息与观察到载体的义务，MT55–MT57 是良构性、基准迁移与条件性保持，MT58 是复用登记，MT59 是受限 H1 实例。代码先读 `theories/MTSDCarrier.v`，再读 `theories/MTBaseline.v`。
7. [`mt-v7.md`](mt-v7.md)：MT-III-B2。MT-F16–MT-F18 是 MT-III-B 的量词与关系更正；MT61 是术语与量词表，MT62–MT65 是三层等价、包含、反例与精化，MT66 是性质族，MT67 是完整行为与性质族的精确关系，MT68 是四种独立性，MT69 是继承矩阵，MT70 是八维报告与范围。代码在 `theories/MTPropExpr.v`。
8. [`mt-v8.md`](mt-v8.md)：MT-III-C。MT71 是 SD 1.0 主张清单，MT72 是三种完备性，MT73 是独立标准来源，MT74–MT76 是分阶段的忠实性与迁移，MT77 是不同标准，MT78 是研究域，MT79 是与 EVAL 的接口，MT80 是语义评价报告。代码先读 `theories/MTSemAdequacy.v`，再读 `theories/MTSDAssess.v`。
9. [`mt-v9.md`](mt-v9.md)：MT-III-D。MT-F23–MT-F26 是 MT-III-C 的复审更正，MT81–MT83 是系统级性质与系统等价，MT84–MT85 是单向迁移与跨模型统一，MT86 是上下文，MT87–MT89 是有限证据、EVAL 接口与假设登记。代码在 `theories/MTSystem.v`。
10. [`mt-v10.md`](mt-v10.md)：MT-IV-A。MT91 是现有定义审计，MT92 是三个层次，MT93–MT95 是表示与翻译，MT96–MT98 是统一性与计算依据，MT99 是抽象实例。代码在 `theories/MTEffPres.v`。
11. [`mt-v11.md`](mt-v11.md)：MT-IV-B。有限性分类与分离矩阵、到可判定性的附加条件矩阵、计算依据矩阵。代码在 `theories/MTFinite.v`，合成实例在 `theories/MTFinInst.v`。
12. [`mt-v12.md`](mt-v12.md)：MT-IV-C。三种可判定、计算性主张审计、外部库评估与依赖决策。代码在 `theories/MTComput.v`。
13. [`mt-v13.md`](mt-v13.md)：MT-IV-D。语义充分性到抽象判定器的条件与反例。代码在 `theories/MTRelDec.v`。
14. [`mt-v14.md`](mt-v14.md)：MT-IV-FINAL。四层传递条件、否定结果分类、对研究目标第三项的义务矩阵。代码在 `theories/MTSynth.v`。
15. [`mt-v15.md`](mt-v15.md)：MT-V-A。四项研究目标的联合形式化与平凡满足审计。代码在 `theories/MTJoint.v`。
16. [`mt-v16.md`](mt-v16.md)：MT-V-B1。候选准入、判定器分离、评价结果层与 Profile v3、SD v1.0 的字段映射。代码在 `theories/MTAdmit.v`。
17. [`mt-v17.md`](mt-v17.md)：MT-V-B2。目标与字段依赖、解释三层关系、兼容矩阵与证据等级。代码在 `theories/MTEval.v`。
18. [`mt-v18.md`](mt-v18.md)：MT-V-C。跨分支综合、联合义务总表与当前证据边界。想知道四项研究目标现在各自到哪一步，先读它的第 0、9、10 节。
19. [`mt-final.md`](mt-final.md)：MT-FINAL。最终报告，可以单独读。只读一篇时读它；它的第 13 节是各阶段报告的索引，第 11 节是核心定理索引。

<!-- entry theorems-lines 3120 -->

## 50. 元理论 MT-I（MT01–MT10）

见 [`mt-v1.md`](mt-v1.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTCentral.central_decompose` | 终极命题等于存在一对候选满足三个性质与表示约束 | — |
| `MTCentral.central_system` | 每个合法实现组合的标准安全性等于某个合法 Profile 组合的 SD 安全性 | Expressive、Adequate |
| `MTCentral.impl_decision` | 判定过程经有效转换与组合编码判定实现组合的安全性 | 函数图是上下文精确关系；Adequate；Decidable；编码正确 |
| `MTCentral.central_nontrivial` | 判定过程在有效代码上两种答案都给出 | 标准非平凡；Admissible；Expressive；Adequate；Decidable |
| `MTCentral.id_expressive_adequate` | 研究域自身作 Profile 空间、oracle 作 SD，满足 Expressive 与 Adequate | 任意研究域 |
| `MTContext.secrel_substitution` | 安全关系下实现组合与 Profile 组合安全、违反都等价 | `SecRel`、合法组合 |
| `MTContext.over_not_under`、`MTContext.under_not_over` | 单向包含不给出另一方向，也不给出等价 | — |
| `MTContext.mono_not_ctx` | 单体等价不是上下文封闭的 | — |
| `MTExpressiveness.over_not_expressive` | 过近似不推出精确可表达 | — |
| `MTExpressiveness.expressive_functional_classical` | 精确可表达推出函数可表达 | 排中律、函数选择作为前提 |
| `MTAdequacy.adequate_traces` | 充分性等于每个合法组合每条轨迹上标准与 SD 判决等价 | — |
| `MTAdequacy.contra_dne` | 由违反方向推回安全方向对全部命题成立，恰好等价于双重否定消去 | — |
| `MTDecision.bounded_cutoff` | 有界判定加可计算截断界给出判定过程 | 截断界正确 |
| `MTDecision.count_not_finite` | 有限组合可以有无穷多条轨迹（单状态循环：无穷的是轨迹集合，不是状态空间） | — |
| `MTNonVacuity.nontrivial_excludes` | 标准非平凡排除 NV1–NV5 | — |
| `MTNonVacuity.nv6_blocked` | 带判决位的表示若有效性可判定，原问题已可判定 | — |
| `MTNonVacuity.nv7_central` | 任何研究域的空限制满足终极命题 | — |
| `MTToy.toy_central` | 合成实例（研究域无限）满足终极命题 | 合成模型（E1） |
| `MTBridge.sd_v10_dtoken_adequate` | SD v1.0 相对 `DToken` 充分 | 观察携带 SD 载体 |
| `MTBridge.sd_v10_dauth_adequate` | SD v1.0 相对 `DAuth` 充分 | 可达跳上 `PairCover` |
| `MTBridge.p3_obsle_over` | P3 的 `ObsLe` 是一元 Over 层 | — |

<!-- entry theorems-lines 3140 -->

## 52. 元理论 MT-II-A（MT-F01–MT-F04、MT11–MT20）

见 [`mt-v2.md`](mt-v2.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTSemanticStrength.cq_iff_logical` | 语义终极命题等价于每个合法实现组合安全或不安全 | — |
| `MTSemanticStrength.lem_central` | 排中律推出一切研究域满足语义终极命题 | 排中律作为前提 |
| `MTSemanticStrength.central_all_iff_lem` | 一切研究域满足语义终极命题，恰好等价于排中律 | — |
| `MTEffective.effective_semantic` | 有效终极命题推出语义终极命题 | — |
| `MTEffective.effective_raw_decider` | 有效实例给出原始输入上的 Σ 类型布尔判定器 | — |
| `MTEffective.unat_semantic_iff` | 谓词研究域上语义命题等价于逐点排中律 | — |
| `MTEffective.unat_effective_decider` | 谓词研究域上有效实例给出谓词的布尔判定器 | — |
| `MTExpressiveness.effective_functional` | 有效可表达推出函数可表达 | — |
| `MTEquivalence.ice_lift` | 单槽上下文等价提升到多槽同时替换 | 合法组合 |
| `MTEquivalence.saturate_secrel` | 安全关系按两侧上下文等价饱和后仍是安全关系 | `SecRel` |
| `MTCharacterization.class_separation` | 全的安全关系把不同实现类送到不同 Profile 类 | `Total`、`SecRel` |
| `MTCharacterization.expressive_from_reps` | 每个实现类一个代表上的安全关系给出可表达性 | 代表集合 |
| `MTCharacterization.pointwise_not_global` | 逐点安全等价推不出可表达 | — |
| `MTCharacterization.directed_expressive` | 安全关系族有向时逐点推出可表达 | 有向 |
| `MTCharacterization.secrel_compose` | 安全关系与 Profile 间安全关系复合仍是安全关系 | — |
| `MTMinimal.class_bound` | 可表达时两两不等价的实现族不长于 Profile 类的代表表 | 有限代表表 |
| `MTMinimal.count_not_sufficient` | 类数界不推出可表达 | — |
| `MTMinimal.coarsen_secrel` | 粗化观测保持安全关系 | — |
| `MTRepresentation.refinement_tradeoff` | 同一 Profile 空间，粗观测可表达，细观测对任何观测映射都不可表达 | 合成模型（E1） |
| `MTRepresentation.representation` | 可表达 ⇔ 某个安全关系在每类代表上有像 | 代表集合与每个类相交 |

<!-- entry theorems-lines 3150 -->

## 53. 元理论 MT-II-B（MT-F05–MT-F07、MT21–MT30）

见 [`mt-v3.md`](mt-v3.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTEffective.effective_iff_raw` | 有效终极命题等价于原始输入上的有效可判定性 | — |
| `MTEffective.for_id_iff_raw` | 退化候选上的固定有效命题等价于原始可判定性 | — |
| `MTEffective.for_cq_for` | 固定候选的有效命题推出语义层的固定候选命题 | — |
| `MTCharacterization.quot_corr` | 全的、满射的安全关系使相关对两侧等价一致 | `Total`、`SecRel`、`Onto` |
| `MTCharacterization.eqpres_needs_onto` | 缺少满射时等价保持失败 | — |
| `MTHttp.simto_over` | 模拟关系在单独与前端两种上下文中都是 `CompOver` | — |
| `MTHttp.h1s_overapprox` | 可模拟子域上 Profile v3 后端空间过近似 | — |
| `MTHttp.h1_not_total` | 存在没有任何后端 profile 能模拟的组件（只关于 `SimTo`；不可表达性见第 59 节） | — |
| `MTHttp.stutter_ice` | 加入静默自循环的组件与原组件上下文等价 | 定义域 |
| `MTHttp.exact_alone` | 单独上下文中精确等价就是有限轨迹集合相等 | 模拟、反向包含 |
| `MTHttpHap.hap_over` | HAProxy 分阶段模型的观察在两种上下文中都是后端 profile 的观察 | PC 局部合同 H8a–H8g（模型层） |
| `MTHttpHap.hap_p3` | 同一包含的 Profile v3 有序观察读法 | 同上 |

<!-- entry theorems-lines 3172 -->

## 59. 元理论 MT-II-C（MT-F08–MT-F10、MT31–MT40）

见 [`mt-v4.md`](mt-v4.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTExpressiveness.witness_not_expressive` | 有观察见证的研究域不过近似、不可表达 | 一元上下文见证 |
| `MTHttp.h1_not_expressive` | 完整 H1 不可表达 | 研究域比现实 HTTP 后端宽 |
| `MTHttp.silent_move_visible` | 改变状态的静默步可以改变观察，破坏上下文等价 | — |
| `MTHttp.dom_not_init` | 定义域中有无初始状态、无轨迹、被每个 profile 模拟的组件 | — |
| `MTHttpEff.h1_no_rawrep` | 完整 H1 没有有效原始表示 | 任意标准 |
| `MTHttpEff.h1_no_class_code` | 没有 `list nat` 编码触到每个上下文等价类 | 任意标准 |
| `MTHttpEff.h1e_rawrep` | 有效子研究域有原始表示，并经恒等嵌入保持观察 | 代码索引的读取器族与前端族 |
| `MTPortTrace.par_fintrace` | `Par` 的观察轨迹 = 端口条件 ∧ 左轨迹 ∧ 右端口轨迹 | 同步读端口标签，左组件全部可见 |
| `MTPortTrace.par_trace_eq` | 右组件端口轨迹相等推出组合观察相等 | 同上 |
| `MTPortTrace.raw_sync_breaks` | 同步读内部事件时组合性失败 | — |
| `MTHttpCompose.ice_iff_traceeq` | H1 中上下文等价恰好是端口轨迹相等 | 定义域 |
| `MTHttpCompose.rev_ctx` | 反向端口轨迹包含推出每个上下文中的反向包含 | — |
| `MTHttpCompose.seceq_iff_traceeqp` | 组件与 profile 安全等价恰好是端口轨迹相等 | 定义域 |
| `MTHttpCompose.h1x_expressive` | 可表示子域上 Profile v3 后端空间精确可表达 | — |
| `MTHttpCompose.exacton_front` | 环境相对精确性在前端保证环境时提升到前端上下文 | 前端保证 |
| `MTHttpCompose.exacton_not_wider` | 受限环境上的精确性不推广到全部轨迹 | — |
| `MTHttpBuf.buf_ctx` | 缓冲式后端与 `BStep mr` 在一切 H1 上下文中观察相等 | 任意读取器 |
| `MTHttpBuf.buf_hap_exec` | 用 HAProxy 解析器时缓冲式后端有提交请求的执行 | — |

<!-- entry theorems-lines 3174 -->

## 60. 元理论 MT-II 收尾与 MT-III-A（MT-F11、MT-F12、MT41–MT50）

见 [`mt-v5.md`](mt-v5.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTHttpCompose.h1w_expressive_iff` | 限制实现成员资格后精确可表达 ⇔ 限制内的定义域组件都可表示 | 固定上下文与候选语义 |
| `MTHttpCompose.h1x_maximal` | H1X 可表达且最大 | 同上 |
| `MTHttpEff.indexed_not_raw` | 可索引不推出原始表示 | — |
| `MTHttpEff.h1e_expressive` | 有效子研究域上族内读取器空间精确可表达 | — |
| `MTSufficiency.obs_sufficient_iff` | 观察充分 ⇔ 可达执行上同观察同判决 | — |
| `MTSufficiency.witness_unique` | 观察层见证在可达观察上唯一 | — |
| `MTSufficiency.refine_sufficient` | 观察精化保持充分性 | 可达执行上区分不少 |
| `MTSufficiency.sd_correct_iff` | SD 正确 ⇔ 存在满足 SD 匹配的观察层见证 | — |
| `MTSufficiency.stage1_blocks` | 观察不充分时任何 SD 都不正确 | — |
| `MTSufficiency.stage2_blocks` | SD 映射合并标准区分的执行时任何 SD 谓词都不正确 | — |
| `MTHttpCrit.hobs_img` | H1 执行层的可达运行投影恰好是 H1 单独观察 | — |
| `MTHttpCrit.buf_commit_sufficient` | 后端提交完整性在缓冲式后端的端口观察上充分 | 任意读取器、任意 `Rq` |
| `MTHttpCrit.hidden_insufficient` | 读内部状态的标准一般不充分 | — |
| `MTHttpCrit.buf_sd_reduces` | 相对 `CommitOK` 的 SD 正确性化为观察上的 `SDMatches` | — |

<!-- entry theorems-lines 3176 -->

## 61. 元理论 MT-III-B（MT-F13–MT-F15、MT51–MT60）

见 [`mt-v6.md`](mt-v6.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTBaseline.baseline_chain` | 语义完整性 ⇒ 视图对应 ⇒ 计数完整性；HAProxy 关系 ⇒ 视图对应 | — |
| `MTBaseline.view_not_sem` | 视图对应不推出语义完整性 | 可达运行 |
| `MTBaseline.faithful_no_bad` | 忠实稳定读取器的模型中没有违反其关系的运行 | `faithful_tr`、`accept_stable` |
| `MTBaseline.spec_good_commit` | RFC profile 读取器有满足语义完整性的提交运行 | profile `strict` |
| `MTBaseline.fixed_nontrivial` | 一个固定合成模型内两种判决都有 | 急切读取器 |
| `MTBaseline.sd_count` | `HopSI` 与 `Exclusive` 推出读方消息不多于写方消息 | 任意载体 |
| `MTBaseline.classification` | 五个性质的蕴含与反例；SDsafe 只推出计数 | 可达运行 |
| `MTBaseline.view_not_on_carrier` | 没有一个载体谓词对两个模型同时判定视图对应 | 两个模型的并集 |
| `MTBaseline.wf_transfer` | 良构性从运行迁移到载体 | 任意读取器 |
| `MTBaseline.h1_instance` | 执行、观察、载体在 RFC 读取器的运行上贯通 | profile `strict`，一个运行 |
| `MTSDCarrier.buf_exec` | 每个可达运行与一个 `CompTrace` 执行锁步对应，记录相同 | 任意读取器 |
| `MTSDCarrier.alphaX_h1hop` | 执行级载体等于 SD 的 `h1hop` | 任意读取器 |
| `MTSDCarrier.reader_hidden` | 同一观察对应 SDsafe 与违反 `HopSI` 的载体 | 两个读取器 |
| `MTSDCarrier.carrier_factor` | 载体是观察的函数 | 忠实、稳定、消息终点忠实 |
| `MTSDCarrier.contract_sdsafe` | 载体满足 `BridgeSafe` | 同上 |
| `MTSDCarrier.noclose_chain` | 读取器自身关系下的提交完整性、SDsafe 与载体分解同时成立 | 忠实、稳定、从不在接受时关闭 |
| `MTSDCarrier.alphaO_needs_contract` | 合同之外观察级映射判错 | 不忠实读取器 |

<!-- entry theorems-lines 3178 -->

## 62. 元理论 MT-III-B2（MT-F16–MT-F18、MT61–MT70）

见 [`mt-v7.md`](mt-v7.md)。一般抽象层，不含 HTTP；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTPropExpr.suff_iff_incl` | 观察充分 ⇔ 观察等价包含于性质等价 | 研究域 `W` |
| `MTPropExpr.chain_incl` | 实现关系保持观察且观察充分，推出实现关系包含于性质等价 | 两个包含分别给出 |
| `MTPropExpr.strict_ia`、`MTPropExpr.strict_aq` | 两个包含都不可逆 | 有限模型 |
| `MTPropExpr.fail_ia`、`MTPropExpr.fail_aq` | 两个包含都可能不成立 | 有限模型 |
| `MTPropExpr.kernel_suff` | 同核的观察充分性相同 | 研究域 `W` |
| `MTPropExpr.family_iff_each` | 族充分 ⇔ 每个成员充分 | — |
| `MTPropExpr.uniform_iff_family` | 统一映射 ⇔ 族充分，不用选择原则 | — |
| `MTPropExpr.bool_uniform_lem` | 布尔统一映射对 `unit` 上一切单成员族成立推出排中律 | — |
| `MTPropExpr.conj_not_family` | 合取充分推不出族充分 | 有限模型 |
| `MTPropExpr.fam_iff_full` | 族充分 ⇔ 保持完整行为 | 区分完整行为、经由完整行为 |
| `MTPropExpr.all_kernels_iff` | 每个充分关系（任意二元关系）包含于完整行为等价 ⇔ 性质族区分完整行为 | — |
| `MTPropExpr.strict_iff_nsep` | 关系层严格粗化 ⇔ 不区分 | `ThroughBehaviour` |
| `MTPropExpr.finite_fun_coarser` | 不区分推出存在丢失行为的充分抽象函数 | 索引与研究域有限，成员可判定，行为可比较 |
| `MTPropExpr.nontrivial_coarser` | 非恒真性质上的严格粗化 | 有限模型 |
| `MTPropExpr.eff_bool`、`MTPropExpr.bool_unif` | 有效统一 ⇒ 布尔统一 ⇒ 统一充分 | — |
| `MTPropExpr.prop_weaker` | 不区分时，性质族由丢失完整行为的抽象表达 | 有限模型 |
| `MTPropExpr.property_not_carrier` | 性质充分推不出载体可恢复 | 有限模型 |
| `MTPropExpr.uniform_iff_union`、`MTPropExpr.per_model_not_uniform` | 模型族统一充分等于不交并上充分，严格强于逐个充分 | — |
| `MTBaseline.sem_hap_incomparable` | `Rq_sem` 与 `Rq_hap` 互不蕴含 | 具体请求 |
| `MTBaseline.count_not_sdsafe` | 计数完整性推不出 SDsafe | 缓冲式后端 |

<!-- entry theorems-lines 3180 -->

## 63. 元理论 MT-III-C（MT71–MT80）

见 [`mt-v8.md`](mt-v8.md)。不修改 SD 或任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTSemAdequacy.adequate_pointwise` | MT07 的 `Adequate` 是可达观察上的逐点忠实 | — |
| `MTSemAdequacy.exhaustive_not_complete`、`MTSemAdequacy.complete_not_exhaustive` | 内部分类完备与语义完备互不蕴含 | 有限模型 |
| `MTSemAdequacy.sample_not_faithful` | 与有限样本一致推不出忠实（一般规则的反例） | 研究域中有一点不在样本中 |
| `MTSemAdequacy.compose_faithful` | 各阶段两个方向组合成整体忠实 | — |
| `MTSemAdequacy.one_way_stage` | 一个阶段只可靠时整体可以只可靠 | 有限模型 |
| `MTSemAdequacy.faithful_suff` | 忠实推出观察充分 | — |
| `MTSemAdequacy.faithful_unique`、`MTSemAdequacy.faithful_excl` | 同时忠实推出两个标准等价；区分点排除同时忠实 | — |
| `MTSemAdequacy.between` | 忠实谓词对更强标准完备、对更弱标准可靠 | — |
| `MTSemAdequacy.faithful_sub`、`MTSemAdequacy.sub_not_sup` | 忠实对子域保持，反之不然 | — |
| `MTSemAdequacy.vacuous_equiv` | 子域上恒真的两个标准在那里等价 | 有限模型 |
| `MTSDAssess.sd_internal` | `BoundaryViolation` 恰好是三种文献读法的并 | 写方锚定；排中律作前提 |
| `MTSDAssess.sd_dtoken_faithful`、`MTSDAssess.sd_dauth_faithful` | SD 相对 `DToken`、`DAuth` 忠实 | — / `PairCover` |
| `MTSDAssess.dtoken_dauth_agree` | `DToken` 与 `DAuth` 等价 | `PairCover` |
| `MTSDAssess.sd_count_sound`、`MTSDAssess.sd_count_not_complete` | SD 对计数完整性可靠、不完备 | 缓冲式后端 |
| `MTSDAssess.sd_sem_neither` | SD 对语义完整性既不可靠也不完备 | 缓冲式后端 |
| `MTSDAssess.no_count_view_faithful` | 没有载体谓词同时忠实于计数完整性与视图对应 | 缓冲式后端，急切读取器 |

<!-- entry theorems-lines 3182 -->

## 64. 元理论 MT-III-D（MT-F23–MT-F26、MT81–MT90）

见 [`mt-v9.md`](mt-v9.md)。一般抽象层；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTSemAdequacy.sample_cover_faithful` | 样本覆盖研究域时，样本一致即忠实 | 全覆盖 |
| `MTSemAdequacy.strictly_stronger`、`MTSemAdequacy.strictly_weaker` | 对严格更强的标准完备且不可靠，对严格更弱的可靠且不完备 | 忠实；研究域中的严格性见证 |
| `MTPropExpr.bool_eff_iff` | `BoolUniform` ⇔ `EffectiveUniform` | 两个编码有左逆 |
| `MTSystem.safe_form` | 安全型系统性质的刻画 | — |
| `MTSystem.syseq_iff_closure` | 性质族系统等价的轨迹层充要条件 | — |
| `MTSystem.all_props_iff_traces` | 全部性质上的系统等价 ⇔ 轨迹相等 | — |
| `MTSystem.syseq_not_traces` | 性质族系统等价推不出轨迹相等 | 有限模型 |
| `MTSystem.obs_syssuff`、`MTSystem.syssuff_obs` | 逐执行充分与系统级充分 | 系统类在 `W` 内 / 含单执行系统 |
| `MTSystem.syssuff_not_obs` | 系统级充分推不出逐执行充分 | 有限模型 |
| `MTSystem.transfer_all_iff`、`MTSystem.exact_all_iff` | 全部性质单向迁移 ⇔ 像包含；双向 ⇔ 像相等 | — |
| `MTSystem.uniform_sys_iff` | 跨模型统一 ⇔ 像相同的系统判决相同 | — |
| `MTSystem.per_not_uniform` | 逐模型推不出统一 | 有限模型 |
| `MTSystem.syseq_ctx`、`MTSystem.syseq_not_ctx` | 性质族等价的上下文封闭条件与反例 | 最弱前置条件封闭 |
| `MTSystem.repr_safe` | 抽象像覆盖加观察充分推出系统安全 | — |

<!-- entry theorems-lines 3184 -->

## 65. 元理论 MT-IV-A（MT-F27–MT-F29、MT91–MT100）

见 [`mt-v10.md`](mt-v10.md)。一般抽象层；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTSystem.separates_iff_closed` | 性质族区分一切系统 ⇔ 每个系统对闭包封闭 | — |
| `MTSystem.proper_family_separates` | 真子族仍区分系统 | — |
| `MTSystem.reverse_without_exact` | 给定性质的反向迁移不需要精确对应 | 有限模型 |
| `MTEffPres.sum_bool`、`MTEffPres.bool_sum` | 和类型与布尔过程互换 | — |
| `MTEffPres.log_pointwise` | 逻辑判定 ⇔ 每点一个布尔值 | — |
| `MTEffPres.log_uniform_uc` | 逻辑判定给出统一函数 | 唯一选择 |
| `MTEffPres.post_dec_data` | 两个半判定加逻辑判定给出布尔过程数据 | — |
| `MTEffPres.enc_decides`、`MTEffPres.code_log` | 代码层判定的力量 | 编码器 / 无 |
| `MTEffPres.cover_encoder`、`MTEffPres.search_translation` | 覆盖给出编码器与翻译 | 研究对象有可判定相等 |
| `MTEffPres.transport_code` | 判定沿翻译迁移 | 翻译数据 |
| `MTEffPres.uniform_all_lem`、`MTEffPres.uniform_halt_lpo` | 过强的统一要求推出经典原则 | — |
| `MTEffPres.instance_not_decider` | 一个实例答对不是判定器 | 有限模型 |

<!-- entry theorems-lines 3186 -->

## 66. 元理论 MT-IV-B（MT-F30–MT-F33、MT101–MT110）

见 [`mt-v11.md`](mt-v11.md)。一般抽象层与合成实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTEffPres.div3_runs` | 透明的 Post 构造可内核求值 | 闭合实例 |
| `MTEffPres.halts_logdec_lpo` | 一切半判定性质逻辑可判定 ⇔ 有限全知原则 | — |
| `MTEffPres.transport_prop` | 保持性质的对应足以迁移判定 | 翻译数据 |
| `MTFinite.fin_states_not_fin_traces`、`MTFinite.fin_alpha_not_fin_states`、`MTFinite.each_finite_not_bounded` | 有限性之间的分离 | 有限模型 |
| `MTFinite.bounded_listed`、`MTFinite.listed_bounded` | 有界长度与有限执行 | 字母有限 / — |
| `MTFinite.enum_bounded`、`MTFinite.enum_cutoff` | 枚举与可判定判决给出有界判定与截断界 | `Enum`、`VerdictDec` |
| `MTFinite.data_bound` | 逐点上界给出上界函数 | 上界条件可判定 |
| `MTFinite.uniform_bound_lpo`、`MTFinite.image_listing_lpo` | 过强的上界或像列表要求推出有限全知原则 | — |
| `MTFinite.verdict_abstraction` | 可判定性质有两值充分抽象 | 布尔过程 |
| `MTFinite.parity_sufficient` | 无限执行、有限充分抽象 | 有限模型 |
| `MTFinite.reach_dec` | 有限状态可达不变量的布尔过程 | 后继函数、状态相等、状态列表 |
| `MTFinite.history_not_state` | 历史性质不是末状态函数 | 有限模型 |

<!-- entry theorems-lines 3188 -->

## 67. 元理论 MT-IV-C（MT-F34–MT-F37、MT111–MT120）

见 [`mt-v12.md`](mt-v12.md)。一般抽象层与合成实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTFinite.obs_rep_safety` | 观察上的布尔表示加像的精确列表判定全局性质 | 两项数据 |
| `MTFinite.obs_listing_not_decision` | 由充分性与精确像列表对任意性质统一得到判定数据，至少承担排中律 | 逻辑强度下界 |
| `MTFinite.listed_exact` | 有限覆盖加成员可判定给出精确列表 | `BoolDec` |
| `MTComput.computable_data` | 模型可计算推出有判定数据 | — |
| `MTComput.mod_not_computable` | 有判定数据不推出模型可计算 | 整除模型 |
| `MTComput.preserve` | 可计算归约保持可计算性 | 模型对复合封闭 |
| `MTComput.reduction_not_enough` | 数学归约不够 | 整除模型 |
| `MTComput.diagonal` | 对角谓词无程序 | 程序可枚举 |
| `MTComput.lem_not_computable` | 逻辑可判定不推出可计算 | LEM 作前提 |
| `MTComput.principle_relations` | LEM、DNE、LPO、WLPO、MP 之间已证关系 | — |

<!-- entry theorems-lines 3189 -->

## 68. 元理论 MT-IV-D（MT-F38–MT-F41、MT121–MT130）

见 [`mt-v13.md`](mt-v13.md)。一般抽象层与合成模型；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTComput.decides_data` | 给定程序返回判定数据 | 正确性证明 |
| `MTComput.reduction_must_compute`、`MTComput.composition_must_hold` | 保持定理的两个前提各自不可省 | 参考模型 |
| `MTRelDec.ker_iff_factor` | 两种充分性表述等价 | — |
| `MTRelDec.abs_from_rep` | 代表元函数给出抽象判定器 | 充分性、判定数据 |
| `MTRelDec.image_dec` | 像上判定器由搜索取得 | `nat` 域、域可判定 |
| `MTRelDec.no_total_abstract` | 充分且性质可判定，仍无可计算的全局抽象判定器 | 模型可枚举、取反封闭 |
| `MTRelDec.each_not_uniform` | 逐个可计算而无统一程序 | LEM 作前提 |
| `MTRelDec.on_transfer` | 合法域上的可计算性传递 | `PreComposes`、可计算归约 |
| `MTRelDec.legal_domain_matters` | 合法域改变可计算性结论 | 参考模型 |

<!-- entry theorems-lines 3190 -->

## 69. 元理论 MT-IV-FINAL（MT-F42–MT-F45、MT131–MT140）

见 [`mt-v14.md`](mt-v14.md)。一般抽象层与合成实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTRelDec.modn_domain_total`、`MTRelDec.modn_image_total` | 反例实例的研究域与抽象像都是全域 | 参考模型 |
| `MTRelDec.no_computable_rep` | 有可计算抽象判定器而无可计算代表元 | 参考模型 |
| `MTRelDec.semantic_refinement_not_enough` | 复合封闭下仅语义细化不够 | 参考模型 |
| `MTRelDec.finite_uniform_data` | 有限判定器集合合成统一判定数据 | 索引可比较 |
| `MTSynth.object_dec` | 因子分解加抽象判定数据给出逐对象判定 | 数据 |
| `MTSynth.system_dec` | 加统一精确列表给出系统级判定 | 数据 |
| `MTSynth.totalon_not_total`、`MTSynth.decideson_not_totalon` | 三种停机规约严格不同 | 参考模型 |
| `MTSynth.single_instance_computable` | 单一实例由常值程序判定 | 逻辑二选一 |
| `MTSynth.equivalent_representations` | 双向可计算归约保持可计算性 | `PreComposes` |

<!-- entry theorems-lines 3192 -->

## 70. 元理论 MT-V-A（MT-F46–MT-F48、MT141–MT150）

见 [`mt-v15.md`](mt-v15.md)。与候选无关的框架与极小实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTRelDec.refine_computable` | 抽象谓词沿可计算因子映射传递 | 模型复合封闭 |
| `MTJoint.separate_not_joint` | 各项分别有候选达到，联合没有 | 两个候选的类 |
| `MTJoint.trivial_joint` | 不限候选类时联合命题可由查表候选满足 | 判定数据、见证、事实一致 |
| `MTJoint.expressive_std_iff_some_sd` | 单一标准的表达能力即存在充分谓词 | — |
| `MTJoint.faithful_strong` | 充分性给出强解释 | 解释非空、事实忠实 |
| `MTJoint.linked_iff_transfer` | 全部抽象谓词可迁移等价于观察覆盖 | — |
| `MTJoint.impl_guarantee`、`MTJoint.impl_exact` | 实现保证与其反向 | 连接、充分、判定；精确覆盖 |

<!-- entry theorems-lines 3193 -->

## 71. 元理论 MT-V-B1（MT-F49–MT-F53、MT151–MT160）

见 [`mt-v16.md`](mt-v16.md)。一般层与小实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTAdmit.wellposed_stronger`、`MTAdmit.joint_without_wellposed` | 良构性强于判定域非空 | — |
| `MTAdmit.decider_levels`、`MTAdmit.correct_not_computable` | 判定器的三种否定不同；模型内无程序 | 参考模型 |
| `MTAdmit.strong_strongE`、`MTAdmit.unknown_not_contrary` | 两层评价的等价与 `Unknown` | 可靠评价；解释均有确定结果 |
| `MTAdmit.preserving_exact_verdict`、`MTAdmit.preserving_not_exact` | 保持等价于判定完备，精确覆盖非必要 | 连接、充分、判定 |
| `MTAdmit.merged_loses_completeness` | 合并组合损失完备性 | 连接、充分 |
| `MTAdmit.strong_derived`、`MTAdmit.derived_blocks_lookup` | 派生读取下强解释与候选无关；事实允许相反结论时没有强解释 | 充分、`ReadDerived` |
| `MTAdmit.oracle_passes`、`MTAdmit.copy_joint` | 冻结读取不够；复制候选通过 | 答案是事实的函数；判定数据 |
| `MTAdmit.admmath_redundant`、`MTAdmit.admmath_nonempty`、`MTAdmit.admmath_not_adequate` | `AdmMath` 等价于 `ReadDerived`；非空；存在准入而不充分的候选 | — |
| `MTAdmit.diag_has_decider` | 对角实例存在正确的 Rocq 判定器 | — |
| `MTAdmit.modeldecider_invariant`、`MTAdmit.encdata_domcovers` | 正确的模型内程序对同一系统的不同代码给同一判决；编码数据给出域覆盖 | — |

<!-- entry theorems-lines 3194 -->

## 72. 元理论 MT-V-B2（MT-F54–MT-F58、MT161–MT170）

见 [`mt-v17.md`](mt-v17.md)。一般层与小实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTEval.dep_linked_sd`、`MTEval.dep_expressive_sem`、`MTEval.dep_adequate_read`、`MTEval.dep_decides_dom_alpha`、`MTEval.dep_decides_dom_read`、`MTEval.dep_explanatory_alpha`、`MTEval.dep_explanatory_dec` | 目标不读的字段被替换后目标不变 | — |
| `MTEval.strong_failure_is_evidence` | 已证明的强解释失败 ⇒ 证据未定案 | `ReadDerived`、`Adequate` |
| `MTEval.settled_not_strong_fault` | 证据已定案而强解释失败 ⇒ 候选不充分 | `ReadDerived` |
| `MTEval.strong_shared` | 读取对应则案例强解释一致 | `ReadCorr` |
| `MTEval.settled_not_strong`、`MTEval.strong_not_settled`、`MTEval.settled_strong_unknown`、`MTEval.strongE_not_strong`、`MTEval.strongE_not_settled` | 强解释、证据定案与评价的六个蕴含方向都有反例 | 不加前提 |
| `MTEval.jointin_mono`、`MTEval.admission_changes_joint` | 候选类单调；缩小可使联合命题不成立 | — |
| `MTEval.joint_exists_iff`、`MTEval.joint_exists_of_joint`、`MTEval.diag_exists_not_model` | 三种判定器版本的关系 | 参考模型 |

<!-- entry theorems-lines 3195 -->
## 73. 元理论 MT-V-C（MT-F59–MT-F62、MT171–MT180）

见 [`mt-v18.md`](mt-v18.md)。以综合为主，新增定理都是小实例；不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTEval.joint_not_preserving` | 满足联合命题的候选可以把安全的实现判为不安全；推不出 `Preserving` 与精确覆盖 | `X2` 上的实例 |
| `MTEval.settled_not_strong` | 证据定案、候选充分，仍可以没有强解释 | 读取非派生的实例 |
| `MTEval.strongE_not_strong` | 不可靠的评价可以给出语义上不成立的强解释 | 评价不可靠的实例 |
| `MTEval.strongE_not_settled` | 评价可靠、候选充分且有强评价，证据仍可以未定案 | 读取非派生的实例 |
| `MTEval.dep_decides_dom_alpha`、`MTEval.dep_explanatory_alpha` | 判定与解释不读 `alpha` | 抽象类型不变 |

<!-- entry theorems-lines 3196 -->
## 74. 元理论 MT-FINAL（MT-F63–MT-F66、MT181–MT190）

见 [`mt-final.md`](mt-final.md)；五组核心定理的完整索引在它的第 11 节。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTEval.joint_model_without_impl_code` | 上下文良构，任何代码都不能触到全部实现，候选仍满足 `JointModel`，且判定对每个实现双向正确 | 合成实例；参考模型 `modM` |
