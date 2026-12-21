<!-- 协议安全基础 PS：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-main 1000 -->
- **协议安全基础（PS）。** 判断外部提出的 HTTP 安全主张哪些能在模型中严格证明、哪些依赖额外假设、哪些属于经验或工程判断。PS-I（[`docs/ps-v1.md`](ps-v1.md)）整理并分类了 Kettle *HTTP/1.1 Must Die* 的 20 条主张，把「协议歧义」拆成接受差异、边界歧义、语义差异、流解析差异四种（`theories/PSDefs.v`），并给出共同接受唯一性的一般判据：两个读方都在同一个读方之下就共同接受唯一（`PSDefs.below_common_coaccept`），对两个读方这也是必要的（`PSDefs.coaccept_unique_join`）。HTTP/1.1 上每个 profile 都在 `lenient` 之下（`PSH1.h1_below_lenient`），这就是 `req_unique` 成立的原因：在已形式化的请求解析片段内，任意两个 profile 共同接受同一输入时剩余字节相同、请求满足 `req_sim`（close 标志等其他差异不在结论内）。条件分帧定理 `PSH1.ps1_conditional_framing`：读法各自被某个 RFC profile 覆盖的两个接收方，共同接受时边界相同，请求序列可比；逆否是边界歧义必然来自越出 profile 的读法（`PSH1.ps1_ambiguity_needs_uncovered`）。前提非空（`PSH1.h1_coaccept_te_cl` 等），覆盖前提也非平凡（`PSH1.cl0_reader_not_covered`）；单请求唯一 ⇒ 流可比 ⇍，即使流处处相等边界仍可不同（`PSDefs.stream_eq_not_coaccept`）。结论是 RFC 允许的差异不必然导致共同接受时的边界歧义；它不证明 HTTP/1.1 整体安全，也不否定 Kettle 关于实现、Expect 类 desync 与升级到 HTTP/2 的判断。PS-II-A（[`docs/ps-v2.md`](ps-v2.md)）回答模型中的结论何时能归属于规范：按 MUST/SHOULD/MAY/未规定与发送方、接收方、连接管理者给出角色化符合性（`theories/PSConform.v`），区分协议内在、带显式合同的条件保证与实现级保证，并证明三者的蕴含与反例。符合 RFC 关系 `Allowed` 的读方一定被覆盖（`PSH1Conform.rfc_reader_covered`），反之不成立；于是 PS-I 的分帧结论推广到任意两个符合 `Allowed` 的读方，成为相对 `Allowed` 的内在分帧性质（`PSH1Conform.h1_intrinsic_framing`）；将其归属于 RFC MUST 级符合性，需要额外的规范覆盖证明或明确的充分性假设。Expect/100-continue 的分帧保证在强化合同 `ob82` 的读法下是内在的，在 MUST 级不是（`PSH1Conform.expect_level`），并且要求发送方与接收方共同承担；`ob82` 强于 RFC 原文，这不是 RFC 的 MUST/SHOULD 分界。nginx、HAProxy 的函数模型不被任何 profile 覆盖（`PSH1Conform.ngx_not_covered`、`hap_not_covered`），它们与 profile 的共同接受一致性不能传递（`PSConform.coagree_not_transitive`）。PS-II-B（[`docs/ps-v3.md`](ps-v3.md)）审计这些形式义务是否如实表达 RFC 原文：把要求拆成触发、例外与履行（`theories/PSAdequacy.v`），给出等价、强化、弱化、不可比与 UNREPRESENTABLE 五种翻译状态及各自的迁移方向（安全性质沿弱化迁移，见证沿强化迁移，`PSAdequacy.weak_transfer`、`strong_witness_transfer`），并证明对所有不受约束的理由谓词均成立的保证等价于 MUST 级保证（`PSAdequacy.should_robust_iff_must`；现实中哪些理由合理需要额外的可接受性假设）。实例上，RFC 9110 §7.5 的触发与例外在 Expect 载体上不可表达，`ob82` 恰是它的必然像并严格更强（`PSH1Adequacy.ob82_strong`）；在自由上下文及三条义务的形式模型中，按原文 Expect 的保证即使在 MUST+SHOULD 级也不是内在的（`PSH1Adequacy.expect_full_not_intrinsic_rfc82`；对可实现执行与完整 RFC 义务集合仍为 `UNKNOWN`），证明实际只需「截断后不复用连接」（`PSH1Adequacy.expect_conditional_noreuse`）。`Allowed` 拒绝 RFC 只以 SHOULD 要求拒绝的非文法输入（`PSH1Adequacy.allowed_rejects_ungrammatical`），所以分帧结论到 MUST 级需要桥梁（`PSH1Adequacy.must_framing_if_bridge`）。PS-II-C（[`docs/ps-v4.md`](ps-v4.md)）把可实现的完整行为集合 `W` 作为显式参数（`theories/PSRealize.v`，复用 PF 的 `Sys` 与 `Expressible`）：一条规范性质能被模型精确表达，当且仅当它在每个可实现的观察等价类上恒定（`PSRealize.expressible_iff`）；可实现性约束只会缩小必然像与可能像之间的不确定区，可能让自由上下文中不可表达的性质变得可表达（`PSRealize.restrict_gains`）。PS-II-B 关于 #82 的结论因此改写为带可实现性前提的形式（`PSH1Realize.r82_unrep_w`、`expect_rfc82_not_intrinsic_w`），前提本身是对协议执行的外部义务（它们是充分前提，不是必要前提）。**PS-II 已闭合并冻结**（[`docs/ps-ii.md`](ps-ii.md)）：215 条结果的核心定理与依赖关系、K01–K20 的重新评价（保留 `UNKNOWN` 与 `OUT_OF_SCOPE`）、外部假设与开放问题 PS-Open-01–06；62 个核心定义与 95 条核心陈述由 `scripts/ps-freeze.py` 冻结（证明不冻结）。PS-III 研究安全保证的系统组合。PS-III-A（[`docs/ps-v5.md`](ps-v5.md)）盘点已有组合定理，区分局部保证（同一输入上的解析一致、写出正确、读方忠实、语义保持、执行保证）与系统保证（边界完整、请求完整、策略保持、意图保持），给出两者之间已证、已否定与未证明的关系矩阵（`theories/PSCompose.v`）：后端在写出类上的完整性加上关系保留策略信息（`Keeps`）足以保持前端逐条检查的策略（`PSCompose.integ_policy`），对所有满足前提的跳，受限于写出类的版本 `KeepsOn W` 也是必要的（`PSCompose.keeps_iff_all_hops`；不受限的 `Keeps` 只是充分）；中间写出类闭合是逐跳完整性沿链组合的已证充分条件（`PSCompose.integ_comp`），去掉它一般组合定理不成立（`integ_comp_needs_outputs`），这不说明每个安全系统都必须满足它。`Refine.NoSmuggle` 与 `TwoHop.validation_each_safe` 是这些定理的实例（`PSH1Compose.integ_iff_nosmuggle`、`validation_each_safe_integ`），后者只覆盖 Host 校验性质；K09、K17 中可形式化的防御主张据此得到条件评价，Host 以外的校验策略为 `UNKNOWN`。PS-III-B（[`docs/ps-v6.md`](ps-v6.md)）把中间组件写成「读方 + 写方」（`theories/PSH1Chain.v`），中继的两条局部义务是写出类包含（`RwOk`）与请求视图保持（`RwPres`），由已有的读方忠实性与 nginx、HAProxy 写方正确性证明给出；当每跳读方忠实（`HopCertified` 含 `faithful (r_be r)`）、写方满足这两条义务且末端读方忠实（`faithful be`）时，任意有限中继链的末端读方读到的是前端转发请求视图（方法、目标、内容）的前缀（`PSH1Chain.http_chain_integrity`），三个中继（RFC 参考、nginx、HAProxy 函数模型）组成的非空实例已证（`PSH1Chain.chain_nonempty`）。字段（包括 Host）不在视图内，转发客户端字段的中继与更宽的写出类为 `UNKNOWN`。PS-III-C1（[`docs/ps-v7.md`](ps-v7.md)）把观察扩展到字段（`theories/PSH1Field.v`）：字段级完整性投影后就是视图级完整性（`PSH1Field.field_view_integ`），而 Host 性质在视图上不可表达（`PSH1Field.host_not_view_expressible`，复用 PS-II-C）；字段保持合同分为原样、规范化、配置重写与不保证四类，各自给出策略保持的条件（重写时前后策略可以不同，`PSH1Field.rewrite_keeps_iff`）；字段感知中继满足局部义务时，复合合同下兼容的字段策略沿有限链保持（`PSH1Field.field_policy`）。实例上，转发 Host 的 nginx 函数模型写方使 Host 策略端到端保持（`PSH1Field.host_policy_hfwd`，非空参考链 `host_chain_nonempty`），配置 Host 的写方不保证原始 Host 值保持，若后端策略对配置的 Host 成立，则可以获得相应的策略保证，该保证可能独立于前端校验（PS-F15）；转发其他客户端字段的写方为 `UNKNOWN`。PS-III-C2（[`docs/ps-v8.md`](ps-v8.md)）评价 K17 的前端校验与规范化（`theories/PSH1Defense.v`）：把后端保证的来源分为从前端策略继承（`Preserve`，即输入域受限的 `KeepsOn`）与由中间步骤建立（`Establish`，不需要前端策略），两者都带显式输入域与非空条件；`Establish` 蕴含 `Preserve`，反之不成立（`PSH1Defense.exact_inherits`）。原样转发只继承，固定重写在域非空时保持即建立、不依赖前端校验（`PSH1Defense.const_independent`），只用 `FFree` 合同推理时只能保证普遍成立的策略，具体写方需独立证明更强合同（`PSH1Defense.free_refine`）。实例上，Host 的转发、规范化、配置三种 nginx 函数模型写方统一为 `FRewrite (map g)`，末端为 nginx 函数模型读方的 Host 策略定理已证（`PSH1Defense.host_ngx_preserve`、`host_ngx_establish`）；转发 Host 时后端保证依赖指定的输入策略假设，对单个 nginx 转发中继与策略「Host 为 a」有组件级见证（`PSH1Defense.fwd_depends`），由哪个组件建立该输入策略需要独立的实现或部署证据；配置中继是最后一个中继时，混合认证链对任意 `WH` 请求流建立策略（`PSH1Defense.mixed_last_config`，非空实例 `mixed_chain_nonempty`）。非平凡 Host 规范化与 Host 以外字段为 `UNKNOWN`。PS-III-D1（[`docs/ps-v9.md`](ps-v9.md)）研究最弱充分前置条件（`theories/PSWlp.v`；WLP 是成熟的程序验证理论，这里的内容在于它与 PS 已有对象的联系）：在输入域 `D` 上，前端策略 `P` 保证后端策略 `Q` 当且仅当 `D ∧ P ⊆ WLP T Q`（`PSWlp.preserve_iff_wlp`）；域内 `WLP`、域外不加限制的条件是按 `ILCore.greatest` 最大的充分前置条件，按逻辑等价唯一（`PSWlp.wlp_greatest`、`weakest_unique`）；它沿关系复合精确地逐跳向前计算（`PSWlp.wlp_comp`、`wlp_rchain`），对行为关系反单调，所以抽象合同可能比具体实现要求更强的输入（`PSWlp.contract_stronger_than_impl`）。部分正确性与进展分开：无输出时 `WLP` 空真，HTTP 前缀语义下不交付任何请求的跳满足一切策略保持陈述（`PSWlp.empty_hop_policy`）。PS-II-B 的必然像 `Box` 是原像关系的 `WLP`（`PSWlp.box_wlp`）。合同语言中可表达、具体组件可实施的最弱条件为 `UNKNOWN`。PS-III-D2（[`docs/ps-v10.md`](ps-v10.md)）把前置条件放到消息流上（`theories/PSStream.v`，不需要消息的可判定相等）：`StreamPre h Q xs := Forall Q (h xs)`，带输入域的 `spre` 是最弱且唯一的充分流条件（`PSStream.spre_greatest`、`spre_unique`），逐消息前端策略充分当且仅当它的流提升包含于其中（`PSStream.policypres_iff_forall_spre`）。流谓词能写成逐消息检查当且仅当它对空列表成立并与拼接相容（`PSStream.decomp_iff`，输入域版本 `decomp_on_iff`）。完整逐消息交付时流级最弱条件就是逐消息的 `WLP`（`PSStream.streampre_map`、`complete_iff`）；只有前缀交付时只在已交付的前缀上精确（`PSStream.streampre_prefix_iff`），一般不可逐消息表达（`PSStream.prefix_not_decomp`，bool 载体上的见证；不可精确表达时是否存在最大的逐消息充分策略为 `UNKNOWN`），逐消息条件只是充分（`PSStream.prefix_not_necessary`）。Host 链在已交付前缀上的单消息条件是 Host 字段策略（`PSStream.host_stream_pre`），完整交付时整个流条件等价于逐消息 Host 校验（`PSStream.host_stream_complete`），一般前缀交付时整个流条件的逐消息可分解性未证。配置语言中的最弱可实施合同与 HTTP 链的完整交付条件为 `UNKNOWN`。**PS-III 已闭合并冻结**（[`docs/ps-iii.md`](ps-iii.md)）：224 条结果的核心定理与依赖关系、系统组合总矩阵、六个问题（组合安全、多跳保证、继承、建立、最弱条件、逐请求可表达性）的回答、K03、K09、K17、K18 组合相关部分的最终评价、证据等级与假设审计、开放问题 PS-Open-01–18；63 个核心定义与 95 条核心陈述由 `scripts/ps-freeze.py --set iii` 独立冻结（PS-II 的冻结清单不变）。PS-IV 比较 HTTP/1.1、HTTP/2、HTTP/3 的协议安全保证，不预设协议之间的顺序，按性质与证据层（S1 规范结构到 S6 源码与部署）逐项登记。PS-IV-A（[`docs/ps-v11.md`](ps-v11.md)）建立比较基础（`theories/PSCross.v`）：共同观察取方法、目标、内容（`PSH1Chain.view`），三种协议上已有的共同接受一致性在这一观察上重新陈述（`PSCross.h1_cobs_coagree`、`h2_id_coagree`、`h3_id_coagree`），HTTP/3 与 HTTP/2 在任意两个 profile 下接受同一消息输入时得到相同请求（`PSCross.h3_h2_cross`）；连接位置、流标识与 `:authority` 在共同观察上不可表达（`PSCross.h1_boundary_unrep`、`h2_stream_unrep`、`h2_authority_unrep`），边界与身份因此需要比共同观察更细的观察（流标识的见证在扩展载体上，PS-F25；在 SD/DA 共同载体上能否比较为 `UNKNOWN`，PS-F27）；HTTP/3 接受的是 HTTP/2 接受的子集，全称性质由 HTTP/2 传到 HTTP/3，而同一个符合 RFC 9114 的 profile 在同一输入上 HTTP/2 接受、HTTP/3 拒绝（`PSCross.h3_not_above_h2_delivery`），所以接受集合的包含不是统一的安全序，也不推出整体安全性或活性的排序（PS-F26）。HTTP/2 到 HTTP/1.1 的翻译只在目标保持 `:path` 时保持共同观察（`PSCross.downgrade_cobs`）；帧层边界、多路复用身份与一般翻译留给后续阶段。PS-IV-B（[`docs/ps-v12.md`](ps-v12.md)）把比较推进到帧层（`theories/PSFrame.v`），每条一致性陈述写明变化的接收方参数与固定的状态：HTTP/2、HTTP/3 的接收方参数（帧大小上限、填充校验、`SETTINGS_MAX_FRAME_SIZE`、角色、流类型、结束标志、被拒绝的帧类型）只能拒绝，接受的帧就是同一个固定解析的结果（`PSFrame.h2_frames_only_rejects`、`h3_frames_only_rejects`），因而共同接受时帧、单元与单流消息相同（`PSFrame.h2_units_coagree`、`h2_stream_coagree`、`h3_frames_coagree`），字段段解码器固定时整个请求相同（`PSFrame.h2_full_coagree`、`h3_full_coagree`）；HTTP/1.1 的 profile 改变读法，每种读法都是 `lenient` 的读法（`PSFrame.h1_below_lenient`），边界一致依赖 `req_unique`。三种协议都通过共同基础行为（`Req lenient`、无上限帧解码、纯扫描）建立共同接受一致性，证明结构不同，协议稳健性的强弱关系未建立（PS-F30）。所以 K13 的「HTTP/2 消息长度无歧义」在模型内应读作「分帧不依赖接收方的读法选择」，这一读法条件成立；它不说明 HTTP/1.1 在已形式化规则内存在共同接受下的边界歧义。HTTP/3 的帧列表一致不直接给出字节切分一致：变长整数的编码宽度不在帧记录里，也不能由帧恢复（`PSSplit.h3_width_unrep`）；字节切分一致经辅助切分关系单独证明（`PSSplit.h3_split_unique`、`h3_bytes_coagree`）。PS-IV-C（[`docs/ps-v13.md`](ps-v13.md)）在 DA 的多路复用历史上比较身份（`theories/PSIdent.v`）：HTTP/1.1 配置的身份安全恰好是 SD 的 K3 条件（`PSIdent.h1_ident_k3`、`h1_ident`），路由的 HTTP/2 读方归属正确、身份安全等价于提交的流 id 不重复（`PSIdent.h2_ident`），HTTP/3 在结构完整性下有对应结论（`PSIdent.h3_ident_obs`），nginx 函数模型链的可达状态上消耗单元确定其声明身份（`PSIdent.h2_reach_ident`、`h3_reach_ident`；仅凭共同消息内容能否在可达集合上恢复流身份为 `UNKNOWN`，PS-Open-19）；身份安全不推出完整消息提交或至少一次交付（`PSIdent.msafe_not_complete`、`msafe_not_delivery`），这两项与活性在三种协议上仍为 `UNKNOWN`。PS-IV-D1（[`docs/ps-v14.md`](ps-v14.md)）研究 HTTP/2、HTTP/3 到 HTTP/1.1 的翻译（`theories/PSTrans.v`）：保证写成「翻译器输入域内，目标读方接受翻译结果加任意后续字节时，停在后续字节处并且与源消息满足关系」，关系的合取可逐项证明（`PSTrans.tguar_conj`），边界、内容、目标、字段、身份分开登记。在整条消息翻译、由 DATA 计算 Content-Length、翻译器合同 `h1_ok` 下，对任意后端 profile 保持边界与内容（`PSTrans.h2_h1_guar`、`h2_h1_content`，HTTP/3 经 `h3_sub_h2` 同样成立，`h3_h1_guar`）；目标是翻译器配置决定的转换，与 `:path` 相等只在原点形式、路径不被改写时成立（`PSTrans.target_origin_verbatim`、`target_absolute_differs`）；`:authority` 存在时后端读到恰好一个 Host 值，在 `sq` 后等于它（`PSTrans.h2_h1_host`）；后端连接上第 `k` 个请求对应第 `k` 个转发流，源映射单射保序（`PSTrans.h2_h1_positional`、`fwd_src_sorted`），流 id 本身不进入后端；翻译跳按 `PSCompose.integ_comp` 与下游组合（`PSTrans.trans_then`）。这些结论来自翻译器合同，不是源协议之间的比较；其他分帧配置与逐步转发不在域内。PS-IV-E（[`docs/ps-v15.md`](ps-v15.md)）用 `PROVED`、`CONDITIONAL`、`REFUTED_IN_MODEL`、`UNKNOWN`、`OUT_OF_SCOPE`、`EMPIRICAL` 六种状态评价 K13–K15：K13 的「消息长度无歧义」在帧边界起点、流 id 固定、干净扫描与解码器相同的前提下为 `CONDITIONAL`，与 HTTP/1.1 的强弱对比未建立；帧层一致本身不推出内容一致（`PSClaims.frames_not_content`，量化的是模型允许的解码器函数；需要额外的解码一致性保证，固定解码器是当前采用的充分条件），「边界唯一 ⇒ 全部端到端性质」作为形式化命题在模型中被否定；「HTTP/3 在消息接受上至少与 HTTP/2 一样」这一特定方向的蕴含被否定，一般协议安全排序为 `UNKNOWN`，接受集合包含本身不足以支持它；「solves this threat」按成分为条件成立、未知或模型外，不是 `PROVED`；K14 的概率主张与 K15 的风险比较为 `EMPIRICAL`；K15 的「第四种长度表示」拆开评价：翻译器引入额外的长度处理决策、承担独立的边界保持义务，这两条在模型内成立；严格意义上的第四种独立长度表示为 `UNKNOWN`（独立性与计数标准未建立），降级导致总体风险上升为 `EMPIRICAL`。HTTP/3 翻译保证有独立的非空实例（`PSClaims.h3_h1_nonempty`）。现有结果支持逐项的条件保证，不支持协议或部署之间的总体安全排序；**PS-IV 已闭合并冻结**（[`docs/ps-iv.md`](ps-iv.md)）：101 条结果的核心定理与依赖关系、`PROVED` 与 `REFUTED_IN_MODEL` 的审计、共同观察的信息损失、五维保证矩阵、K13–K15 的最终评价与开放问题 PS-Open-19–25；43 个核心定义与 81 条核心陈述由 `scripts/ps-freeze.py --set iv` 独立冻结（PS-II、PS-III 的冻结清单不变）。PS-V（[`docs/ps-v16.md`](ps-v16.md)）用已证结论评价工程主张 K16、K17，并汇总 K01–K20 的最终评价，没有新增定理：先区分充分、必要与唯一，必要性与唯一性都相对系统类与性质，否定它们可以用一个见证，肯定它们需要全称证明。K16 的「上游 HTTP/2 是一种方案」按成分评价：已形式化的单跳边界、内容与身份保证条件成立，完整交付与实现符合性未知，消除整个威胁类别超出模型；「唯一」的逻辑必要性读法在视图层面的边界完整上被否定，因为全 HTTP/1.1 的已建模中继链满足该性质（`PSH1Chain.http_chain_integrity`、`chain_nonempty`）；「唯一可行」是经验判断，「长期」超出模型的表达能力。K17 的校验（继承）、规范化与配置重写（建立）、方法内容限制、Expect 类的关闭复用与 WAF 的条件保证都是条件成立；方法内容限制的前提是 `BodyDev.qw_xok`，不带内容只是满足其中一个析取支的充分方式，控制字段义务 `qw_ok_ctl` 仍然需要；`ESPool.es_pool_safe` 是可达池执行上的条件保证，但没有实际发生复用的可达见证，「复用连接必然不安全」记为 `UNKNOWN`。已证性质支持的工程结论是条件性的，不能推成工程可行、唯一或长期有效。**PS 分支已闭合**（[`docs/ps-final.md`](ps-final.md)）：21 个文件、540 条结果；五个最终问题的回答是，HTTP/1.1 在已建模范围内有条件化的唯一性保证，RFC 符合性之外仍需明确组合、转发与执行层义务，HTTP/2+ 有若干条件保证而整体主张超出模型，HTTP/2 对视图层面边界完整不是逻辑上唯一的方案，工程结论只能到特定条件下的充分性；K01–K20 的最终评价与开放问题 PS-Open-01–25 的归属在该文中冻结，后续工作转入 Profile 3.0/PES、主线与 AR，不开启 PS-VI。

<!-- entry roadmap-done 1600 -->
| 协议安全基础 PS-I（PS01–PS10） | 完成：Kettle *HTTP/1.1 Must Die* 20 条主张的整理与分类（数学、经验、概率、工程）；四种协议歧义的定义；`req_unique`、`stream_comparable` 的量词审计与模型覆盖审计；共同接受唯一性的一般判据及其必要性；非空性；单请求唯一、流可比、完整一致三者的严格强弱链；条件分帧定理 `PSH1.ps1_conditional_framing`。没有修改任何已有定义 | [`ps-v1.md`](ps-v1.md) |

<!-- entry roadmap-done 1700 -->
| 协议安全基础 PS-II-A（PS11–PS20，PS-F01、PS-F02） | 完成：义务强度、符合性级别与角色；规范允许、模型表达、实现三层行为集合与迁移方向；协议内在、条件、实现级三类保证的关系与反例；RFC 符合 ⇒ 覆盖（逆不成立），PS-I 分帧结论成为相对 `Allowed` 的内在分帧性质（PS-II-B 更正：不是 MUST 级结论）；nginx、HAProxy 不被覆盖；Expect 的保证在强化合同 `ob82` 读法下内在、MUST 级不内在 | [`ps-v2.md`](ps-v2.md) |

<!-- entry roadmap-done 1800 -->
| 协议安全基础 PS-II-B（PS21–PS30，PS-F03 到 PS-F06） | 完成：触发、例外与履行条件；SHOULD 的合理理由语义（介于 `LFull` 与 `LMust` 之间，稳健保证 = MUST 级保证）；等价、强化、弱化、不可比、UNREPRESENTABLE 五种翻译状态与迁移方向；`ob82` 是强化翻译，按原文 Expect 的保证不内在，实际只需「截断后不复用」；`ob100` 在动作字母表上等价；`Allowed` 与 MUST 级符合的已有与缺失关系；PS-I、PS-II-A 结论重新归属。PS-F03 改正 TE+CL 的条款与关闭义务表述，PS-F04 改正计数并加一致性检查 | [`ps-v3.md`](ps-v3.md) |

<!-- entry roadmap-coverage 2100 -->
| 协议安全基础 PS-II-C（PS31–PS40，PS-F07、PS-F08） | 完成：可实现性谓词与受限观察（复用 PF 的 `Sys`、`Expressible`）；受限 Box/Dia；可表达 ⇔ 在可实现观察类上恒定；空观察类；观察精化与可表达性、不可表达性、保证、见证的迁移方向；PS-II-B 的 #82 结论改写为带可实现性前提的形式；SHOULD 理由的显式可接受性假设 `AdmRobust`；PS29 的 MUST ⊆ `Allowed` 改为 `UNKNOWN` | [`ps-v4.md`](ps-v4.md) |

<!-- entry roadmap-coverage 2200 -->
| 协议安全基础 PS-II-FINAL（PS-II-F01–F05，PS-F09、PS-F10） | 完成：PS-II 闭合并冻结（`ps-freeze.py`）；PS01–PS40 核心定理与依赖图；K01–K20 重新评价；外部假设与开放问题 PS-Open-01–06 | [`ps-ii.md`](ps-ii.md) |

<!-- entry roadmap-coverage 2300 -->
| 协议安全基础 PS-III-A（PS41–PS50，PS-F11、PS-F12） | 完成：已有组合定理盘点；局部保证（L1–L5）与系统保证（G1–G4）分类及关系矩阵；单跳统一陈述（写出类、忠实、`Keeps` 充分，`Keeps` 对所有满足前提的跳必要）；多跳在写出类闭合下组合，缺少时失败；防御合同的组合与反例；K09、K17 的映射；系统组合保证矩阵。PS-F11 把 K03、K18 的转发情形改为 `UNKNOWN`，PS-F12 限定冻结结论中的 Expect 表述 | [`ps-v5.md`](ps-v5.md) |

<!-- entry roadmap-coverage 2450 -->
| 协议安全基础 PS-FINAL（PS-FINAL-01–10，PS-F38–F40） | 完成，**PS 分支闭合**：PS-F38（K16a 按单跳保证、完整交付、威胁类别、工程唯一性四个成分评价）、PS-F39（`qw_xok` 的完整前提）、PS-F40（没有实际复用的可达见证，「复用必然不安全」改为 `UNKNOWN`）；五个最终问题；PS-I 到 PS-V 的研究问题与核心结果；K01–K20 最终评价冻结（原始主张与形式化读法分开）；全部否定性结论的量词、前提、非空性与证据层审计；HTTP/1.1、HTTP/2、HTTP/3 与翻译的保证矩阵；PS-Open-01–25 按 Profile 3.0/PES、主线、AR、ES/INV 归属；与 SD、Profile、ES、IP、IL、PF、DA 的一致性；`check-ps.sh` 检查 PS 文件列表闭合。没有新增定理，不开启 PS-VI | [`ps-final.md`](ps-final.md) |

<!-- entry limitations-scope 1300 -->
| PS | PS-I 只在 RFC 9112 请求方向的已形式化片段中，单连接、直接读字节，不含转发、时序与连接状态、响应方向、HTTP/2/3；接受差异（一方接受、一方拒绝或等待）只得到流可比，结局不一致；PS01 只用了一篇文章（已逐字核对），没有覆盖 Kettle 的白皮书、演讲与其他文章；K05 中客户端停发内容后复用连接是否为 RFC 允许记为 `UNKNOWN`；经验、概率与工程类主张不可形式化，只登记 | [`ps-v1.md`](ps-v1.md) PS06、PS10 与末节 |

<!-- entry limitations-scope 1400 -->
| PS-II-A | 「协议内在」都相对 fv-http 的 `Allowed`，归属到 RFC 原文需要规范充分性假设（不由 Rocq 证明）；Expect 的结论只相对三条义务的表（#82、#100、写出谓词），表是否完整未审计（PS-II-B）；已有配对定理只归类为条件保证，没有逐条写成 `Conditional` 实例；响应方向的 `RAllowed` 未接入 | [`ps-v2.md`](ps-v2.md) |

<!-- entry limitations-scope 1500 -->
| PS-II-B | `Allowed` 与 RFC MUST 级符合集合之间只有部分关系：MUST ⊆ `Allowed` 为 `UNKNOWN`（非文法输入只被 SHOULD 拒绝是反向证据，但没有完整读方的符合性证明，PS-F08），`Allowed` ⊆ MUST 与 ⊆ `Covered` 的桥梁也为 `UNKNOWN`；`should_robust_iff_must` 的 `J` 是不受约束的理由谓词，现实中哪些理由合理需要 `Admissible J` 假设（PS-F07），所以 PS-I 分帧结论在 RFC MUST 级的地位为 `UNKNOWN`；#82 的触发与例外在 `xbeh` 上不可表达，只用审计注记 `xctx` 说明，没有扩展客户端载体；`ob100` 的结论依赖载体充分性假设 A100（未证明）；K05 的两个解释点（最终响应是否构成相反指示、RFC 9110 §8.6 #141 是否适用于截断后复用）为 `UNKNOWN`；24 个 profile 决策点的强度分类依据字段注释与条款表，不由 Rocq 证明 | [`ps-v3.md`](ps-v3.md) |

<!-- entry limitations-scope 1600 -->
| PS-II（总） | PS-II 已冻结；开放问题 PS-Open-01–06（`Allowed` 与 MUST 符合集合、RFC 原文与形式义务的一致性、`Adm`、A100、`W` 的现实证据、`NoReuse` 是否最弱）不在 PS-II 内解决 | [`ps-ii.md`](ps-ii.md) 第 4 节 |

<!-- entry limitations-scope 1700 -->
| PS-II-C | 可实现集合 `W` 是参数，fv-http 不证明任何 `W` 是真实可实现集合；`r82_unrep_w`、`expect_rfc82_not_intrinsic_w` 以 `(xb_abort, ctx_quiet)`、`(xb_abort, ctx_loud)` 可实现为充分前提，这是对协议执行的外部义务，排除这两个行为不推出可表达（PS-F09）；三分法 `BoxW`/`¬DiaW`/`Split` 的完备性只在可判定前提下证明（PS-F10）；观察精化只有「由函数得到 ⇒ 更细」一个方向；`AdmRobust` 的可接受性假设 `Adm` 未给出；`NoReuse` 是严格更弱的充分条件，未证明最弱 | [`ps-v4.md`](ps-v4.md) |

<!-- entry limitations-scope 1800 -->
| PS-III-A | 组合定理是充分条件；必要性只在「对所有满足 `Integ` 的跳」的量词下证明（`keeps_iff_all_hops`，需可判定相等）。已有 HTTP 链定理是一个前端加一个后端；n 跳重新编码的 HTTP 链需要中间写出类闭合，对已建模实现未逐对证明（PS-Open-07）；`validation_each_safe` 只覆盖 Host 校验性质，其他策略的 `Keeps` 为 `UNKNOWN`（PS-Open-08）；防御合同的最弱形式未知（PS-Open-09）；HTTP/2、HTTP/3 不在内 | [`ps-v5.md`](ps-v5.md) |

<!-- entry architecture-graph 2000 -->
    PS["协议安全基础 PS<br/>主张分类、四种协议歧义、共同接受唯一性判据、条件分帧定理"] -->|已证：h1_coaccept_unique、ps1_conditional_framing（复用 req_unique、stream_comparable）| B

<!-- entry architecture-graph 2200 -->
    X -.->|概念：PS01 主张整理与 PS02 分类| PS

<!-- entry architecture-relations 500 -->
| 外部协议安全主张 → 参考语义 | 已证（模型内的数学成分）；概念（主张的分类与语境） | `PSH1.h1_coaccept_unique`、`PSH1.ps1_conditional_framing`、`PSH1.ps1_ambiguity_needs_uncovered`、`PSDefs.coaccept_unique_join` | PS-I：Kettle *HTTP/1.1 Must Die* 的 20 条主张中，范围内的数学成分与模型全部相容；RFC 允许的选择在共同接受时不产生边界歧义，条件是每个读方被某个 profile 覆盖（O9），见 [`ps-v1.md`](ps-v1.md) |

<!-- entry architecture-relations 700 -->
| 形式义务 → RFC 原文（语义充分性） | 已证（翻译关系与迁移方向）；`UNKNOWN`（`Allowed` 与 MUST 级符合集合、K05 的两个解释点） | `PSAdequacy.unrep_no_exact`、`PSAdequacy.should_robust_iff_must`、`PSH1Adequacy.ob82_strong`、`PSH1Adequacy.expect_full_not_intrinsic_rfc82`、`PSH1Adequacy.must_framing_if_bridge` | PS-II-B：`ob82` 是 RFC 9110 §7.5 的强化翻译，触发与例外在 Expect 载体上不可表达，按原文 Expect 的保证不是内在的；`ob100` 在服务器动作字母表上等价；`Allowed` 相对 MUST 级是强化翻译的候选，见 [`ps-v3.md`](ps-v3.md) |

<!-- entry architecture-relations 800 -->
| 模型观察 → 可实现的完整行为（抽象充分性） | 已证（相对可实现集合 `W`，`W` 为参数）；外部义务（具体完整行为是否可实现） | `PSRealize.expressible_iff`、`PSRealize.dia_guarantee`、`PFExpress.Expressible`、`PSH1Realize.r82_unrep_w` | PS-II-C：可表达 ⇔ 在可实现观察类上恒定；PS-II-B 的不可表达与不内在结论各自依赖的可实现完整行为被写成显式前提，见 [`ps-v4.md`](ps-v4.md) |

<!-- entry architecture-relations 900 -->
| 局部保证 → 系统保证（组合） | 已证充分条件（写出类闭合、读方忠实、`Keeps` 或受限的 `KeepsOn W`）；`KeepsOn W` 对所有满足前提的跳必要；HTTP 中继链在视图层面已证（PS-III-B）；字段层面对单个字段名、在声明的字段合同下已证（PS-III-C1）；保证来源（继承或建立）在显式输入域与非空条件下已分开（PS-III-C2）；关系层面的最弱充分前置条件是 `WLP`（PS-III-D1），消息流层面是 `spre`，完整交付时可逐消息表达（PS-III-D2），合同语言中的最弱条件 `UNKNOWN`；转发客户端字段的写方 `UNKNOWN` | `PSCompose.integ_policy`、`PSCompose.keeps_iff_all_hops`、`PSCompose.integ_comp`、`PSH1Compose.integ_iff_nosmuggle`（[`ps-v5.md`](ps-v5.md)）、`PSH1Chain.http_chain_integrity`（[`ps-v6.md`](ps-v6.md)）、`PSH1Field.field_policy`（[`ps-v7.md`](ps-v7.md)）、`PSH1Defense.const_independent`、`PSH1Defense.host_ngx_preserve`（[`ps-v8.md`](ps-v8.md)）、`PSWlp.preserve_iff_wlp`、`PSWlp.wlp_greatest`（[`ps-v9.md`](ps-v9.md)）、`PSStream.spre_greatest`、`PSStream.decomp_iff`（[`ps-v10.md`](ps-v10.md)） |

<!-- entry architecture-relations 950 -->
| 源协议消息 → 翻译后的 HTTP/1.1 读法（协议翻译） | 已证（翻译器合同 `h1_ok`、`BfClFromData`、单条后端连接串行写出下的充分条件，对任意后端 profile）；`UNKNOWN`（其他分帧配置、逐步转发、`:authority` 缺失时的 Host、与 DA 身份载体的桥） | `PSTrans.h2_h1_guar`、`PSTrans.h3_h1_guar`、`PSTrans.h2_h1_host`、`PSTrans.h2_h1_positional`、`PSTrans.trans_then` | PS-IV-D1：保证写成「源有效 ∧ 翻译器合同 ∧ 目标读方接受 ⇒ 剩余字节不变 ∧ 关系 `R`」，边界、内容、目标、字段、身份分开登记，见 [`ps-v14.md`](ps-v14.md) |

<!-- entry guide-concepts 5400 -->
| 协议歧义的四种 | `PSDefs.AcceptDiff`、`PSDefs.BoundaryAmb`、`PSDefs.SemDiff`、`PSDefs.StreamIncomparable` | 两个读方在同一输入上：一方接受一方不接受；都接受但剩余不同；剩余相同但消息不同；同一连接上的消息序列不可比 |

<!-- entry guide-concepts 5500 -->
| 共同接受唯一与覆盖 | `PSDefs.CoAcceptUnique`、`PSDefs.Below`、`PSH1.Covered` | 都接受时边界相同、消息相关；一个读方接受的另一个也以相同剩余接受；读法被某个 RFC profile 覆盖（PS10 的模型覆盖前提） |

<!-- entry guide-concepts 5600 -->
| 三类保证 | `PSConform.Intrinsic`、`PSConform.Conditional`、`PSConform.ImplSafe`、`PSConform.SysConf` | 规范允许的全部行为都安全；加上显式额外合同后安全；某个实现的行为都安全。规范允许按 MUST 或 MUST+SHOULD 级、按角色定义 |

<!-- entry guide-concepts 5700 -->
| 可实现性与可表达性 | `PSRealize.ConstW`、`PSRealize.BoxW`、`PSRealize.DiaW`、`PSRealize.Finer`、`PFExpress.Expressible` | 只在可实现的完整行为 `W` 上量化：性质可表达当且仅当在每个可实现观察类上恒定；没有可实现行为的观察使 `BoxW` 空真；观察变细或 `W` 变小时可表达性保持 |

<!-- entry guide-concepts 5800 -->
| 局部保证与系统保证的组合 | `PSCompose.Integ`、`PSCompose.Keeps`、`PSCompose.KeepsOn`、`PSCompose.PolicyPres`、`PSCompose.Outputs` | 局部保证要变成系统保证，需要写出类闭合与读方忠实（不是同一输入上的解析一致）；策略要在观察关系下保持（`Keeps`）；多跳需要中间写出类闭合 |

<!-- entry guide-concepts 5900 -->
| 翻译关系与不可表达 | `PSAdequacy.nreq`、`PSAdequacy.TRel`、`PSAdequacy.Unrep`、`PSAdequacy.SysConfJ` | RFC 要求拆成触发、例外与履行；形式谓词相对原文是等价、强化、弱化或不可比；载体丢掉了原文依赖的信息时是 UNREPRESENTABLE，不能默认取真或取假；SHOULD 的合理理由是未知参数，`LFull` 与 `LMust` 只是它的两个极端 |

<!-- entry guide-paths 7000 -->

### 协议安全基础

<!-- entry guide-paths 7100 -->

1. [`ps-v1.md`](ps-v1.md)：PS-I 阶段报告。PS01、PS02 是 Kettle *HTTP/1.1 Must Die* 的主张表与分类（每条注明原文章节与是否在范围内）；PS04、PS05 是 `req_unique` 与 `stream_comparable` 的量词审计；PS10 是条件分帧定理的陈述、自然语言解释与它不说明的事。

<!-- entry guide-paths 7200 -->
2. `theories/PSDefs.v`：与协议无关的读方之间的四种差异、共同接受唯一性的判据（`below_common_coaccept`）及其必要性（`coaccept_unique_join`）、三层性质的强弱与反例。

<!-- entry guide-paths 7300 -->
3. `theories/PSH1.v`：HTTP/1.1 实例、非空性与 `ps1_conditional_framing`。

<!-- entry guide-paths 7400 -->
4. [`ps-v2.md`](ps-v2.md)：PS-II-A。PS13 是三层行为集合的对应表，PS15 是 `Covered` 与 RFC 符合的关系，PS19 是三类保证的关系表与 Expect 实例，PS20 是 PS-I 各结论的重新归属。代码在 `theories/PSConform.v`（通用）与 `theories/PSH1Conform.v`（fv-http 实例）。

<!-- entry guide-paths 7500 -->
5. [`ps-v3.md`](ps-v3.md)：PS-II-B。开头的核心关系表给出五种翻译状态下安全性质与见证的迁移方向；PS27、PS28 是 `ob82`、`ob100` 的审计表；PS29 是 `Allowed` 与 MUST 级符合的已有与缺失关系；PS30 是 PS-I、PS-II-A 各结论的重新归属。代码在 `theories/PSAdequacy.v`（通用）与 `theories/PSH1Adequacy.v`（fv-http 实例）。

<!-- entry guide-paths 7600 -->
6. [`ps-v4.md`](ps-v4.md)：PS-II-C。PS34 是可表达性的充要条件，PS37、PS38 是迁移表，PS39 把 PS-II-B 的结论逐条改写为带可实现性前提的形式，PS40 区分自由上下文结论、可实现上下文结论与外部义务。代码在 `theories/PSRealize.v`（通用，复用 PF）与 `theories/PSH1Realize.v`。

<!-- entry guide-paths 7700 -->
7. [`ps-v5.md`](ps-v5.md)：PS-III-A。PS44 是局部保证与系统保证的关系矩阵，PS46、PS47 是单跳与多跳的条件陈述，PS50 是系统组合保证矩阵。

<!-- entry guide-paths 7750 -->
8. [`ps-v6.md`](ps-v6.md)：PS-III-B。PS52–PS54 是中继合同，PS59 是有限链 HTTP 组合定理，PS60 是 HTTP 组合保证矩阵。代码在 `theories/PSH1Chain.v`。

<!-- entry guide-paths 7760 -->
9. [`ps-v7.md`](ps-v7.md)：PS-III-C1。PS64 是四类字段合同及其策略保持条件，PS68 是多跳字段组合定理，PS70 是字段策略保证矩阵。代码在 `theories/PSH1Field.v`。

<!-- entry guide-paths 7770 -->
10. [`ps-v8.md`](ps-v8.md)：PS-III-C2。PS72 是保证来源（继承、建立）的定义，PS75 是固定重写独立建立后端策略的条件，PS80 是 K17 防御评价矩阵。代码在 `theories/PSH1Defense.v`。

<!-- entry guide-paths 7780 -->
11. [`ps-v9.md`](ps-v9.md)：PS-III-D1。PS81 是既有最弱条件理论的盘点，PS83–PS84 是最弱性与唯一性，PS86 是复合，PS87 区分部分正确性与进展。代码在 `theories/PSWlp.v`。

<!-- entry guide-paths 7790 -->
12. [`ps-v10.md`](ps-v10.md)：PS-III-D2。PS92 是流级最弱条件，PS95 是逐消息可分解的充要条件，PS96、PS97 区分完整交付与前缀交付，PS100 是最弱性评价矩阵。代码在 `theories/PSStream.v`。

<!-- entry guide-paths 7795 -->
13. [`ps-iii.md`](ps-iii.md)：PS-III 总结与冻结。先读这一篇：六个问题的回答、系统组合总矩阵、核心定理与依赖图、K03/K09/K17/K18 的组合评价与开放问题 PS-Open-01–18 都在这里。

<!-- entry guide-paths 7797 -->
14. [`ps-v11.md`](ps-v11.md)：PS-IV-A。PS101 是三种协议已有定理的盘点，PS103、PS104 是共同观察与协议专有观察，PS108 是观察适切性审计，PS110 是第一张跨协议保证矩阵。代码在 `theories/PSCross.v`。

<!-- entry guide-paths 7798 -->
15. [`ps-v12.md`](ps-v12.md)：PS-IV-B。PS111 是帧层已有证明的盘点（输入、可变参数、固定状态），PS112 区分唯一解码、共同接受唯一与完整消费，PS117 是帧层到消息层的组合，PS120 是第二版跨协议矩阵与 K13 数学成分的评价。代码在 `theories/PSFrame.v`。

<!-- entry guide-paths 7799 -->
16. [`ps-v13.md`](ps-v13.md)：PS-IV-C。开头是 PS-F28、PS-F29（HTTP/3 精确字节分解与字节边界一致），PS121 是身份理论盘点，PS123 把身份安全与交付侧性质分开，PS127 是可达执行上的身份，PS130 是第三版跨协议矩阵。代码在 `theories/PSSplit.v`、`theories/PSIdent.v`。

<!-- entry guide-paths 7801 -->
17. [`ps-v14.md`](ps-v14.md)：PS-IV-D1。开头是 PS-F31、PS-F32（PS127 的措辞与身份级恰好一次提交），PS131 是已有翻译定理盘点，PS132 是翻译保证的统一形式，PS134–PS138 按边界、内容、目标、Host、身份逐项给出，PS140 是翻译保证矩阵。代码在 `theories/PSTrans.v`。

<!-- entry guide-paths 7802 -->
18. [`ps-v15.md`](ps-v15.md)：PS-IV-E。PS141 把 K13–K15 拆成带量词、范围与比较对象的子主张，PS143 核对边界唯一能推出什么，PS147 是降级的证明义务分配，PS149 是 K13–K15 的证据与结论矩阵，PS150 是 PS-IV 综合评价。代码在 `theories/PSClaims.v`。

<!-- entry guide-paths 7803 -->
19. [`ps-ii.md`](ps-ii.md)：PS-II 总结与冻结。先读这一篇：核心定理表、依赖图、迁移方向总表、K01–K20 的当前评价与开放问题都在这里。

PS 与 EV 的区别：EV 检验 fv-http 自己的结论，PS 检验外部提出的协议安全主张。一条主张与模型「一致」不等于被证明：PS-I 只在已形式化片段中证明分帧层面的结论，经验、概率与工程判断只登记不评价。

<!-- entry theorems-lines 1300 -->

## 11. 协议安全基础 PS（PS01–PS10，PS-I）

PS-I 判断外部的 HTTP/1.1 协议安全主张（Kettle，*HTTP/1.1 Must Die*）哪些能在模型中严格陈述，见 [`ps-v1.md`](ps-v1.md)。不修改任何已有定义，`Ambiguity.req_unique` 与 `Stream.stream_comparable` 原样复用。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSDefs.accept_diff_not_boundary`、`accept_diff_not_sem`、`boundary_not_sem`、`boundary_coaccept`、`sem_coaccept`、`incomparable_diff` | 四种差异不是互相独立的：同一输入上部分互斥、部分蕴含（PS-F01） | — |
| `PSDefs.coaccept_unique_iff` | 共同接受唯一 ⇔ 每个输入上既无边界歧义也无语义差异 | 消息关系与字节相等可判定 |
| `PSDefs.below_common_coaccept` | 两个读方都在同一读方之下，则共同接受唯一 | 消息关系是等价关系 |
| `PSDefs.coaccept_unique_join` | 两个读方共同接受唯一 ⇔ 存在共同的上界读方 | 同上 |
| `PSDefs.coaccept_stream_comparable` | 共同接受唯一 ⇒ 同一连接上的消息序列可比 | — |
| `PSDefs.stream_eq_not_coaccept` | 反例：消息序列在每个输入、每个燃料上都相等，边界仍可不同 | — |
| `PSDefs.coaccept_not_full` | 反例：共同接受唯一不推出完整一致 | — |
| `PSH1.h1_below_lenient` | 每个 profile 的读方都在 `lenient` 之下（`req_unique` 成立的结构性原因） | — |
| `PSH1.h1_coaccept_unique` | 任意两个 profile 共同接受唯一；无边界歧义（`h1_no_boundary_amb`）、无语义差异（`h1_no_sem_diff`） | — |
| `PSH1.h1_coaccept_every_pair` | 非空性：任意两个 profile 至少在一个输入上共同接受 | — |
| `PSH1.h1_accept_diff` | 非空性：`strict` 与 `lenient` 接受的语言不同 | — |
| `PSH1.h1_coaccept_te_cl` | 非空性：共同接受的输入可以走到 TE+CL 这一分帧选择，两方按 chunked 读出同一边界 | — |
| `PSH1.h1_comparable_not_eq` | 两个 RFC profile 的请求序列可比但不相等（1 条对 2 条） | — |
| `PSH1.h1_not_full` | `strict` 与 `lenient` 不完整一致 | — |
| `PSH1.ps1_conditional_framing` | 条件分帧定理：两个读法都被某个 profile 覆盖的接收方共同接受唯一，且请求序列可比 | 两个读方各自 `Covered`（模型覆盖前提） |
| `PSH1.ps1_ambiguity_needs_uncovered` | 两个接收方之间的边界歧义或语义差异，意味着不是两方都被覆盖 | — |
| `PSH1.cl0_reader_not_covered` | 覆盖前提非平凡：CL.0 偏差读方与 `strict` 存在边界歧义，不被任何 profile 覆盖 | — |

<!-- entry theorems-lines 1400 -->

## 12. 协议安全基础 PS-II-A（PS11–PS20）

见 [`ps-v2.md`](ps-v2.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSConform.full_conf_must`、`PSConform.may_irrelevant` | MUST+SHOULD 符合蕴含 MUST 符合；MAY 与未规定不改变符合的行为集合 | — |
| `PSConform.model_transfer`、`PSConform.impl_transfer` | S ⊆ M（或 I ⊆ M）且 M ⊨ φ ⇒ S ⊨ φ（I ⊨ φ），由 `PFTransfer.safe_transfer` 得到 | — |
| `PSConform.under_no_transfer` | M ⊆ S 且 M ⊨ φ 推不出 S ⊨ φ | — |
| `PSConform.down_transfer2` | S 在 M 的向下闭包内、性质反单调时，配对性质从 M 迁移到 S | 性质反单调 |
| `PSConform.intrinsic_conditional`、`conditional_true`、`conditional_not_intrinsic` | 内在 ⇒ 条件；合同恒真时等价；条件推不出内在 | — |
| `PSConform.impl_from_conditional`、`impl_not_intrinsic` | 实现在 S ∩ C 内时继承条件保证；实现安全推不出内在 | — |
| `PSConform.intrinsic_level`、`level_not_intrinsic` | MUST 级内在 ⇒ MUST+SHOULD 级内在，逆不成立 | — |
| `PSConform.coagree_not_transitive` | 与同一参考读方共同接受一致，不能传递到两个读方之间 | — |
| `PSH1Conform.rfc_reader_covered`、`lenient_not_rfc_reader` | 符合 `Allowed` 的读方被覆盖；被覆盖不推出符合 | — |
| `PSH1Conform.h1_intrinsic_framing` | 任意两个符合 `Allowed` 的请求读方共同接受唯一、请求序列可比。这是相对 `Allowed` 的内在分帧性质；归属于 RFC MUST 级符合性需要额外的规范覆盖证明或充分性假设（PS-F05） | 两个读方符合 `Allowed` |
| `PSH1Conform.rfc_reject_breaks_model_property` | fv-http 上的不足近似：每个 profile 都接受的输入，符合 `Allowed` 的读方可以拒绝 | — |
| `PSH1Conform.acceptbound_below`、`below_acceptbound` | `AcceptBound` 与 `BoundaryAgree` 一起推出后端在该 profile 之下；在其之下推出 `AcceptBound` | — |
| `PSH1Conform.ngx_not_covered`、`hap_not_covered`、`ngx_not_accept_conform` | nginx、HAProxy 函数模型不被任何 profile 覆盖；nginx 不符合 `Allowed` 的接受分支 | — |
| `PSH1Conform.ngx_coagree` | nginx 与同意其选择的 profile 共同接受时读法相同 | `ngx_agree_profile` |
| `PSH1Conform.expect_intrinsic_full`、`expect_not_intrinsic_must`、`expect_conditional_must`、`expect_level` | Expect/100-continue：任意时机下后端读到客户端完整发出请求的前缀，在 `LFull`（强化合同 `ob82` 读法）下内在，在 MUST 级不内在，在 MUST 级加合同「客户端继续发送」后成立。`ob82` 强于 RFC 9110 §7.5 原文，`expect_level` 不是 RFC 的 MUST/SHOULD 分界（PS-F06，见第 13 节） | 三条义务的表（#82 的强化版本、#100、写出谓词） |
| `PSH1Conform.expect_sender_not_enough` | 发送方完全符合、接收方违反 #100 时不成立 | — |
| `PSH1Conform.rfc_accept_diff`、`cl0_not_rfc` | S 内存在语言不同的读方；PS-I 的 CL.0 读方不符合 `Allowed` | — |

<!-- entry theorems-lines 1500 -->

## 13. 协议安全基础 PS-II-B（PS21–PS30）

见 [`ps-v3.md`](ps-v3.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSAdequacy.drop_trig_stronger`、`drop_exc_stronger`、`drop_trig_strict`、`drop_exc_strict` | 去掉 RFC 要求的触发条件或例外得到更强的义务；存在不触发（或例外）且不履行的行为时严格更强 | — |
| `PSAdequacy.sysconfj_none`、`sysconfj_all`、`sysconfj_between` | SHOULD 的合理理由作为未知参数 `J`：`J` 恒假是 `LFull`，恒真是 `LMust`，任意 `J` 介于两者之间 | — |
| `PSAdequacy.should_robust_iff_must`、`should_contract_iff_full` | 对所有不受约束的理由谓词 `J` 均成立的保证等价于 MUST 级保证（现实中哪些理由合理需要 `Admissible J` 假设，PS-F07）；`J` 恒假时恰是 `LFull` 保证 | — |
| `PSAdequacy.trel_unique`、`trel_cases` | 等价、强化、弱化、不可比两两互斥，两个包含方向判定后恰有一种成立 | 包含关系可判定（`trel_cases`） |
| `PSAdequacy.unrep_no_exact`、`unrep_true_weak`、`unrep_false_strong` | 不可表达（UNREPRESENTABLE）时不存在等价翻译；默认取真是弱化，默认取假是强化 | `Unrep` |
| `PSAdequacy.box_greatest`、`dia_least`、`unrep_box_strong`、`unrep_dia_weak`、`rep_box_exact` | 必然像是最大的强化翻译，可能像是最小的弱化翻译；不可表达时二者都严格，可表达时必然像等价 | — |
| `PSAdequacy.exact_transfer`、`weak_transfer`、`strong_gap_transfer`、`strong_witness_transfer` | 安全性质沿等价与弱化迁移；强化时当且仅当差集上也成立才迁移；见证沿强化迁移 | — |
| `PSAdequacy.strong_no_transfer`、`incomp_no_transfer`、`weak_witness_no_transfer` | 强化、不可比不迁移安全性质；弱化不迁移见证 | — |
| `PSAdequacy.sysconf_mono` | 逐条强化义务（角色、强度不变）得到更小的符合集合 | — |
| `PSH1Adequacy.r82_unrep`、`ob82_box`、`ob82_strong`、`r82_dia_true` | RFC 9110 §7.5（#82）的触发与例外在 `xbeh` 上不可表达；`ob82` 恰是 #82 的必然像，严格更强；可能像平凡 | — |
| `PSH1Adequacy.expect_full_not_intrinsic_rfc82`、`expect_intrinsic_needs_strengthening` | 在自由上下文及三条义务的形式模型中，按原文 #82，Expect 的保证在 MUST+SHOULD 级也不是内在的（对可实现执行与完整 RFC 义务集合为 `UNKNOWN`，PS-F12）；PS-II-A 的 `expect_intrinsic_full` 依赖强化 | 三条义务的表，#82 按原文 |
| `PSH1Adequacy.expect_conditional_triggered`、`expect_conditional_noreuse`、`noreuse_weaker`、`noreuse_not_from_rfc82` | 每条请求都触发 #82 且无相反指示时成立；证明实际只需「截断后不复用连接」，它严格弱于 `ob82`，且不由原文 #82 推出 | `Triggered` 或 `NoReuse` |
| `PSH1Adequacy.sender_not_enough_rfc82`、`expect_not_should_robust` | 「只有发送方符合不够」迁移到原文 #82；Expect 的保证不是对所有不受约束的理由谓词都稳健（不说明存在现实中合理的例外） | — |
| `PSH1Adequacy.ob100_alphabet`、`skip_nocontent`、`skip_none` | `ob100` 在服务器动作字母表上等价于 RFC 9112 §9.3（#100）；对无内容请求，跳过与读取在后端不可区分 | — |
| `PSH1Adequacy.must_framing_if_bridge`、`must_framing_if_covered`、`bridge_needed` | 任意读方集合包含于 `RfcReader`（或 `Covered`）时 PS-I 分帧结论成立；这一包含不是自动的 | 桥梁包含 |
| `PSH1Adequacy.allowed_rejects_ungrammatical`、`rfc_reader_should_choice` | `Allowed` 拒绝 RFC 只以 SHOULD 要求拒绝的非文法输入；`RfcReader` 含采用 SHOULD 视为错误之选择的读方 | — |

<!-- entry theorems-lines 1600 -->

## 14. 协议安全基础 PS-II-C（PS31–PS40）

见 [`ps-v4.md`](ps-v4.md)。PS-II 的核心定理索引、依赖图与冻结见 [`ps-ii.md`](ps-ii.md)。`W` 是可实现完整行为集合的参数。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSRealize.expressible_iff`、`const_box_expresses` | 规范性质在可实现行为上可由载体谓词精确表达（PF 的 `Expressible`），当且仅当它在每个可实现观察类上恒定；此时 `BoxW` 就是精确翻译 | — |
| `PSRealize.unrepw_iff_split`、`unrepw_not_expressible`、`free_unrep_iff`、`free_const_observable` | 不可表达等价于存在分裂的可实现观察；`W` 取全集时回到 PS-II-B 的 `Unrep` 与 PF 的 `Observable` | — |
| `PSRealize.box_free_w`、`dia_w_free` | 自由 `Box` ⊆ `BoxW`，`DiaW` ⊆ 自由 `Dia` | — |
| `PSRealize.box_vacuous`、`dia_empty`、`box_dia_img`、`boxne_dia` | 没有可实现行为的观察上 `BoxW` 空真、`DiaW` 为假；在可实现观察上 `BoxW` 蕴含 `DiaW` | `Img b`（后两条） |
| `PSRealize.factor_finer`、`finer_refl`、`finer_trans` | 观察精化是预序；由函数得到的观察更粗 | — |
| `PSRealize.const_finer`、`unrepw_coarser`、`const_restrict`、`unrepw_enlarge`、`coarser_loses`、`restrict_gains` | 可表达性沿观察变细、`W` 变小迁移，不可表达性反向迁移；反方向都不成立 | `Finer` 或 `W' ⊆ W` |
| `PSRealize.box_split_excl`、`notdia_split_excl`、`box_notdia_excl`、`trichotomy_dec` | 可实现观察上 `BoxW`、`¬DiaW`、`Split` 两两互斥；三者完备需要显式可判定前提（构造性逻辑下不能一般证明） | 可判定前提（`trichotomy_dec`） |
| `PSRealize.dia_guarantee`、`box_witness`、`guarantee_restrict`、`witness_restrict_lost` | 对可实现规范行为的载体保证恰是 `DiaW` 上的保证；可实现观察上的 `BoxW` 违反给出见证；缩小 `W` 保持保证、可能丢失见证 | `Img b`（见证） |
| `PSRealize.must_adm_robust`、`adm_robust_full`、`adm_robust_must`、`adm_none_full` | 相对显式可接受理由 `Adm` 的 SHOULD 稳健保证介于 MUST 级与 `LFull` 级之间；接受恒真理由时恰是 MUST 级 | `Adm` |
| `PSH1Realize.r82_unrep_w`、`r82_const_quiet`、`r82_const_triggered` | 两个指定完整行为可实现足以推出 #82 在 `xbeh` 上不可表达（充分条件，不是必要条件）；`W` 中从不在发送期间收到响应，或每条都触发且无相反指示时可表达 | 可实现性前提 |
| `PSH1Realize.ob82_boxw`、`boxw_ob82`、`r82_diaw` | `ob82 ⊆ BoxW`；在 `(b, ctx_loud)` 可实现处相等；在 `(b, ctx_quiet)` 可实现处 `DiaW` 为真 | 可实现性前提 |
| `PSH1Realize.expect_rfc82_not_intrinsic_w`、`expect_intrinsic_triggered_w` | `(xb_abort, ctx_quiet)` 可实现足以推出按原文 #82 的 Expect 保证不内在；`W` 中每条都触发且无相反指示时保证成立 | 可实现性前提 |

<!-- entry theorems-lines 1700 -->

## 15. 协议安全基础 PS-III-A（PS41–PS50）

见 [`ps-v5.md`](ps-v5.md)。与协议无关的组合词汇在 `PSCompose`，HTTP/1.1 实例在 `PSH1Compose`；后者只是已有定理的重述。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSCompose.integ_policy`、`contract_compose` | 后端在写出类 `W` 上有 `Integ W R h`、关系 `R` 把策略 `P` 带到 `P'`（`Keeps`）时，前端逐条满足 `P` 推出后端观察逐条满足 `P'` | 前端写出在 `W` 中 |
| `PSCompose.keeps_needed`、`keeps_iff_all_hops`、`integ_policy_on`、`keepson_not_keeps` | 「每个满足 `Integ W R` 的跳都保持策略」⇔ 受限版本 `KeepsOn W P P' R`；`KeepsOn W` 已充分；不受限的 `Keeps` 严格更强、不必要（PS-F13） | 消息类型上相等可判定（仅必要方向） |
| `PSCompose.integ_not_policy`、`first_only_not_policy`、`contract_needs_class`、`contract_needs_keeps` | `Integ` 单独不保持策略；只检查首条不够；去掉写出类或 `Keeps` 条件后组合失败 | 见证（`bool`） |
| `PSCompose.integ_comp`、`prefixr_comp`、`integ_chain`、`policy_chain` | 第一跳输出落在第二跳写出类中（`Outputs`）时，`Integ` 沿链组合，关系为 `IPCompose.comp`；有限链上关系自反传递时同样成立 | `Outputs` |
| `PSCompose.integ_comp_needs_outputs` | 两跳各自有 `Integ`，缺少 `Outputs` 时链不再有 `Integ` | 见证（`bool`） |
| `PSH1Compose.integ_iff_nosmuggle`、`integ_of_compose` | `Refine.NoSmuggle F be` 恰是对每个燃料的 `Integ F (是其视图)`；`Refine.compose` 的这一形式 | — |
| `PSH1Compose.host_integ_spec`、`host_integ_ngx`、`validation_each_safe_integ`、`host_policy_scope` | `TwoHop.pair_hosts` 是 Host 关系上的 `Integ`；`validation_each_safe` 由 `integ_policy` 推出，只覆盖 Host 校验性质 | `qw_ok_ctl` |

<!-- entry roadmap-coverage 2350 -->
| 协议安全基础 PS-III-B（PS51–PS60，PS-F13、PS-F14） | 完成：HTTP 组合接口盘点；中间组件 = 读方 + 写方，义务 `RwOk`（写出类包含）与 `RwPres`（视图保持）；RFC 参考、nginx、HAProxy 函数模型中继已认证；两跳与有限链 HTTP 组合定理及非空实例；HTTP 组合保证矩阵。PS-F13 新增受限 `KeepsOn`，PS-F14 区分充分与必要。PS-Open-07 部分解决 | [`ps-v6.md`](ps-v6.md) |

<!-- entry limitations-scope 1900 -->
| PS-III-B | HTTP 中继链只在视图（方法、目标、内容）层面、`qw_ok` 写出类上、函数模型中已证；中继不转发客户端字段，写方只用 Content-Length 分帧（nginx）或自带 Host（HAProxy）；字段与 Host 策略、更宽写出类、chunked 写方为 `UNKNOWN`；与 `MidChain` 执行语义框架的对应未建立（PS-Open-10）；所有结论都是充分条件 | [`ps-v6.md`](ps-v6.md) |

<!-- entry guide-concepts 5850 -->
| HTTP 中继链 | `PSH1Chain.relay`、`PSH1Chain.RwOk`、`PSH1Chain.RwPres`、`PSH1Chain.http_chain_integrity` | 中间组件先读后写；读方忠实、写方保持视图且写出留在 `qw_ok` 内时，整条链保持请求视图 |

<!-- entry theorems-lines 1800 -->

## 16. 协议安全基础 PS-III-B（PS51–PS60）

见 [`ps-v6.md`](ps-v6.md)。中继 = 读方（`ReqFwd.backend`）+ 写方（`view → qwrite`）。只陈述充分条件。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSH1Chain.wire_integ`、`relay_integ_exact`、`relay_integ` | 忠实读方是视图上的 `Integ`；认证中继在 `qw_ok` 上有 `Integ ViewEq` | 读方忠实；`RwPres` |
| `PSH1Chain.relay_outputs` | `RwOk` 给出中继的 `Outputs qw_ok qw_ok` | 读方忠实 |
| `PSH1Chain.http_two_hop`、`http_chain_integrity`、`http_chain_policy` | 前端 → 有限中继链 → 忠实读方：末端读到前端转发请求视图的前缀；视图上的策略沿链保持 | 每个中继 `HopCertified ∧ InterfaceOK`；末端忠实 |
| `PSH1Chain.rw_ngx_ok`、`rw_hap_ok`、`canon_relay_ok`、`ngx_relay_ok`、`hap_relay_ok` | RFC 参考读方、nginx、HAProxy 函数模型读方配上 nginx、HAProxy 函数模型写方（不转发客户端字段）是认证中继 | Host 值合法 |
| `PSH1Chain.chain_nonempty` | 三个中继组成的链满足全部前提，一条请求经过后被读出 | 无（具体实例） |
| `PSH1Chain.rwok_independent`、`rwpres_independent` | `RwOk` 与 `RwPres` 互不蕴含 | 见证 |
| `PSCompose.outputs_comp`、`outputs_chain` | `Outputs` 沿链组合 | — |

<!-- entry roadmap-coverage 2375 -->
| 协议安全基础 PS-III-C1（PS61–PS70） | 完成：字段语义盘点；字段观察及到视图的投影（PS-II-C 观察精化，Host 在视图上不可表达）；原样、规范化、配置重写、不保证四类字段合同与策略保持条件；字段感知中继的三条义务；多跳字段组合与策略保持定理；Host 转发与 Host 改写中继；非空 Host 保持参考链；字段策略保证矩阵。PS-Open-08 部分解决 | [`ps-v7.md`](ps-v7.md) |

<!-- entry limitations-scope 2000 -->
| PS-III-C1 | 字段级结论只对单个字段名陈述；正面实例只有 Host，写方不转发其他客户端字段（其他字段只用 `FFree` 合同推理，只能保证普遍成立的后端策略；具体写方是否满足更强合同需要独立证明）；完整 nginx 写方的 IP 合同（`IPFieldAudit`）与 `qwrite` 层中继的对应未建立（PS-Open-11）；Trailer、HTTP 版本、所有请求送达均未建立；所有结论都是充分条件，函数模型 | [`ps-v7.md`](ps-v7.md) |

<!-- entry guide-concepts 5875 -->
| 字段保持合同 | `PSH1Field.fkind`、`PSH1Field.fk_rel`、`PSH1Field.VKeeps`、`PSH1Field.FContract`、`PSH1Field.field_policy` | 每一跳对一个字段名声明原样、规范化、配置重写或不保证；前端策略在复合合同下能带到的后端策略，就是后端可以信赖的部分 |

<!-- entry theorems-lines 1900 -->

## 17. 协议安全基础 PS-III-C1（PS61–PS70）

见 [`ps-v7.md`](ps-v7.md)。字段感知中继 = 报告字段的读方（`TwoHop.fbackend`）+ 写方（`fview → qwrite`）。只陈述充分条件。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSH1Field.sees_proj`、`field_view_integ`、`spec_proj`、`ngx_proj` | 字段观察投影到视图；字段级完整性推出 PS-III-B 的视图级完整性；字段读方投影后是 `be_spec`、`be_ngx` | — |
| `PSH1Field.obs_finer`、`host_not_view_expressible` | 字段观察比视图更细（`PSRealize.factor_finer`）；Host 性质在视图上不可表达（`PSRealize.unrepw_not_expressible`） | `qw_ok` |
| `PSH1Field.exact_keeps`、`norm_keeps`、`rewrite_keeps_iff`、`free_keeps_iff` | 四类字段合同下的策略保持条件；重写时前后策略可以不同 | `free_keeps_iff`：前端策略可满足 |
| `PSH1Field.fk_comp_exact_l`、`fk_comp_exact_r`、`fk_comp_rewrite`、`fk_comp_norm`、`fk_comp_free` | 字段合同的复合（与 `FFree` 复合只蕴含 `FFree`，非等价） | — |
| `PSH1Field.frelay_integ`、`frelay_outputs`、`fchain_integ`、`http_field_chain` | 字段感知中继及有限链的字段级完整性；端到端关系是各合同的复合 | `FCertified`、`FIfaceOK`、`FContract`；末端读方忠实且有字段合同 |
| `PSH1Field.field_policy` | 复合合同把前端策略带到后端策略时，字段策略沿链保持 | 同上；`VKeeps` |
| `PSH1Field.hfwd_ok`、`hset_ok`、`spec_reader_norm`、`ngx_reader_exact`、`ngx_reader_hides` | Host 转发写方为 `FExact`，Host 配置写方为 `FRewrite`；RFC 读方 `FNorm sq`，nginx 读方对 `alnum_dash` 名字 `FExact`、其他名字丢弃 | 写出类 `WH`；读方 `HostSeen` |
| `PSH1Field.host_policy_hfwd`、`host_chain_nonempty` | 任意多个 Host 转发中继加 RFC 读方，`sq` 不变的 Host 策略端到端保持；两中继参考链非空 | 同上 |

<!-- entry roadmap-coverage 2390 -->
| 协议安全基础 PS-III-C2（PS71–PS80） | 完成：PS-F15、PS-F16 措辞修正；K17 拆为校验、规范化、配置重写；保证来源（继承、建立、条件、未知）与非空条件；输入域受限的 `Preserve`（即 `KeepsOn`）与 `Establish`；四类字段合同下的继承与建立；固定重写独立建立后端策略的条件；消息层的校验依赖与组件级依赖见证；Host 转发、规范化、配置三种模型；末端 nginx 函数模型读方的 Host 策略定理；混合认证中继链与非空实例；K17 防御评价矩阵 | [`ps-v8.md`](ps-v8.md) |

<!-- entry limitations-scope 2100 -->
| PS-III-C2 | 只评价 Host 一个字段、写出类 `WH`、函数模型；规范化实例只有 `sq`，在 `WH` 上为恒等，非平凡规范化（大小写折叠等）为 `UNKNOWN`（PS-Open-12）；`Dependent` 是关系允许的违反，组件级依赖见证只有转发 Host 一例（`fwd_depends`），规范化后值上策略的组件级依赖未给出（PS-Open-13）；`¬Establish ⇒ Dependent` 需要经典逻辑，未证明；Host 以外字段与 K17 其他成分未评价；所有结论都是充分条件 | [`ps-v8.md`](ps-v8.md) |

<!-- entry guide-concepts 5890 -->
| 保证来源 | `PSH1Defense.Preserve`、`PSH1Defense.Establish`、`PSH1Defense.Inherits`、`PSH1Defense.Established` | 后端策略要么从前端校验继承（去掉前端策略后关系允许违反），要么由某一步自己建立（不需要前端策略）；两者都在显式输入域上陈述，并要求非空 |

<!-- entry theorems-lines 2000 -->

## 18. 协议安全基础 PS-III-C2（PS71–PS80）

见 [`ps-v8.md`](ps-v8.md)。`Preserve D T P Q`：输入域 `D` 上前端策略 `P` 推出后端策略 `Q`；`Establish D T Q`：不需要 `P`。只陈述充分条件，等价都带所写前提。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSH1Defense.preserve_keepson`、`establish_preserve`、`establish_iff_preserve_true`、`preserve_as_domain` | `Preserve` 就是 `KeepsOn`；建立蕴含保持；建立 ⇔ 从平凡策略保持；前端策略可看作更窄的输入域 | — |
| `PSH1Defense.preserve_dom_mono`、`preserve_rel_mono`、`dependent_not_establish`、`inherits_not_established`、`preserve_vacuous` | 单调性；继承与建立互斥；空域上一切都成立 | — |
| `PSH1Defense.exact_preserve`、`exact_establish_iff`、`exact_inherits` | 原样转发保持任意策略，只建立域内已成立的策略；域内有满足与违反 `P` 的值时为继承 | `exact_inherits`：两个见证值 |
| `PSH1Defense.norm_preserve`、`norm_establish_iff`、`rewrite_norm`、`normalize_establish` | 规范化合同保持 `Q ∘ map N`；规范化步是 `FNorm` 步并建立规范形 | 后两条：`N` 幂等 |
| `PSH1Defense.rewrite_preserve_iff`、`rewrite_establish_iff`、`const_establish_iff`、`const_preserve_iff`、`const_independent`、`const_not_inherits` | 固定重写：保持与建立都 ⇔ 策略对配置值成立；非空时保持即建立，不存在继承 | 域非空；前端策略在域上可满足 |
| `PSH1Defense.free_establish_iff`、`free_preserve_iff`、`free_not_inherits`、`free_refine` | 只用 `FFree` 推理只能保证普遍成立的策略；`FFree` 之内的关系可以保持更强策略 | 域非空或前端策略可满足 |
| `PSH1Defense.field_preserve`、`field_establish` | 消息层：复合合同在输入域上保持或建立时，字段策略沿有限链保持或对任意请求流成立 | `FChainOK`；末端读方忠实且有字段合同 |
| `PSH1Defense.hk_ok`、`host_ngx_preserve`、`host_ngx_establish` | Host 写方 `rw_hk g` 满足三条义务，合同 `FRewrite (map g)`；末端 nginx 读方的 Host 策略保持与建立 | `HopsOk`（读方忠实、`HostSeen`、`GOk g`） |
| `PSH1Defense.host_forward_preserve`、`host_normalize_preserve`、`host_normalize_establish`、`host_config_establish`、`fwd_depends` | Host 三种模型，各为单个中继、末端 nginx 函数模型读方：转发继承（`fwd_depends` 只针对策略「Host 为 a」：后端保证依赖该输入策略假设，不说明由哪个组件建立它）、规范化建立规范形、配置建立策略 | 同上；规范化 `N` 幂等；配置值合法 |
| `PSH1Defense.mixed_last_config`、`mixed_fwd_norm_preserve`、`mixed_chain_nonempty`、`mixed_establish` | 配置中继是链上最后一个中继时混合认证链建立策略（其后还有中继需另证保持配置值）；转发与 `sq` 规范化的混合链继承；非空实例 | 同上 |

<!-- entry roadmap-coverage 2395 -->
| 协议安全基础 PS-III-D1（PS81–PS90） | 完成：PS-F17、PS-F18 范围限定；既有最弱条件理论盘点（IL 最大语言与 Galois 连接、PS-II-B 必然像、PS-II-C 受限必然像）；关系上的 `WLP`、`Enabled`、`WP`；`Preserve` 与 `WLP` 的等价；最弱性与唯一性（复用 `ILCore.greatest`）；单调性与严格性见证；两跳与有限链复合；非空与进展；四类字段合同与 Host 链的 `WLP`；与 `KeepsOn`、`Establish`、`Inherits`、`PolicyPres`、`Box` 的连接。PS-Open-09 在关系层面解决 | [`ps-v9.md`](ps-v9.md) |

<!-- entry limitations-scope 2200 -->
| PS-III-D1 | 最弱性是在所有数学谓词中、相对合同关系的；合同语言中可表达的最弱条件与具体组件可实施的条件未处理（PS-Open-15）；HTTP 字段链上消息层的最弱性未实例化（PS-Open-14，PS-III-D2 在消息流层解决）；`WLP` 是部分正确性；`Total` 只说明存在关系后继（可以是空列表），不等于非空交付、完整交付或活性，后三者仍 `UNKNOWN`（PS-Open-16）；`WP` 不解释为一般非确定性执行中的完全正确性；WLP 本身是已有理论，不是原创贡献 | [`ps-v9.md`](ps-v9.md) |

<!-- entry guide-concepts 5895 -->
| 最弱自由前置条件 | `PSWlp.WLP`、`PSWlp.Enabled`、`PSWlp.dwlp`、`PSWlp.preserve_iff_wlp`、`PSWlp.wlp_greatest` | 每个后继都满足后端策略的输入集合；前端策略充分当且仅当它（在输入域上）包含于此；无后继时空真，所以要和 `Enabled` 分开读 |

<!-- entry theorems-lines 2100 -->

## 19. 协议安全基础 PS-III-D1（PS81–PS90）

见 [`ps-v9.md`](ps-v9.md)。`WLP T Q x := ∀y, T y x → Q y`；`T y x`：`y` 在步后，`x` 在步前。WLP 是已有理论，这里的结论是它与 PS 对象的连接。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSWlp.preserve_iff_wlp`、`establish_iff_wlp`、`wlp_sufficient` | 保持 ⇔ `D ∧ P ⊆ WLP`；建立 ⇔ `D ⊆ WLP`；`WLP` 本身充分 | — |
| `PSWlp.wlp_greatest`、`preserve_union_closed`、`weakest_unique`、`weakest_on_domain` | `dwlp` 是最大的充分前置条件（`ILCore.greatest`）；极大即最大，按逻辑等价唯一 | — |
| `PSWlp.wlp_mono_Q`、`wlp_anti_T`、`dwlp_dom_anti`、`wlp_and`、`wlp_or`、`wlp_false_iff`、`wlp_anti_strict`、`wlp_or_strict` | 对目标单调，对行为关系与输入域反单调；合取精确，析取只单向 | — |
| `PSWlp.wlp_comp`、`tcomp_rchain`、`wlp_eq`、`wlp_rchain`、`chain_preserve_iff` | 复合与有限链上逐跳向前计算 `WLP` | — |
| `PSWlp.wlp_disabled`、`wlp_vacuous_witness`、`wp_some`、`total_preserve`、`enabled_comp_iff`、`wp_comp`、`wp_comp_strict`、`empty_hop_policy` | 空真；`WP` 的复合只单向；不交付的跳满足一切 `Integ` 与 `PolicyPres` | `total_preserve`：`Total` |
| `PSWlp.wlp_exact`、`wlp_norm`、`wlp_norm_inv`、`wlp_norm_strict`、`wlp_rewrite`、`wlp_free`、`wlp_host_chain` | 四类字段合同与 Host 链的 `WLP` | `wlp_norm_inv`：策略只依赖 `map N` |
| `PSWlp.wlp_keepson`、`established_wlp`、`inherits_wlp`、`box_wlp` | 与 `KeepsOn`、`Established`、`Inherits`、`PSAdequacy.Box` 的连接 | — |
| `PSWlp.field_wlp_policy`、`host_wlp_policy`、`contract_stronger_than_impl` | 消息层：`WLP` 作前端策略充分；抽象合同可比实现要求更强 | `FChainOK`；`HopsOk` |

<!-- entry roadmap-coverage 2397 -->
| 协议安全基础 PS-III-D2（PS91–PS100） | 完成：PS-F19（`Total` 与送达的区分）、PS-F20（不依赖 `qwrite` 可判定相等）；消息流前置条件 `StreamPre` 与 `PolicyPres`；流级最弱条件的充分性、必要性、最大性与唯一性；`Integ` 与关系 `WLP` 的连接；逐消息可分解的充要条件（全域与输入域）；完整交付与前缀交付；Host 链实例；任意流谓词、逐消息谓词与字段策略三种表达类；最弱性评价矩阵。PS-Open-14 在流层解决 | [`ps-v10.md`](ps-v10.md) |

<!-- entry limitations-scope 2300 -->
| PS-III-D2 | 流级最弱条件对确定性跳 `list M → list N` 陈述；完整交付只作为定理前提，HTTP 链在哪些输入上完整交付只有两个实例（PS-Open-17）；只有前缀交付时最弱条件依赖交付长度，一般不可逐消息检查；配置语言中可表达、具体组件可实施的最弱条件为 `UNKNOWN`（PS-Open-15）；不可分解见证在 bool 载体上、字段策略严格性见证在 `qwrite` 上，不构成同一 HTTP 载体上的整条严格包含链；不可精确逐消息表达时是否存在最大的逐消息充分策略为 `UNKNOWN`（PS-Open-18）；Host 以外字段未实例化 | [`ps-v10.md`](ps-v10.md) |

<!-- entry guide-concepts 5897 -->
| 流级前置条件与逐消息可分解 | `PSStream.StreamPre`、`PSStream.spre`、`PSStream.Decomp`、`PSStream.decomp_iff` | 跳在输入流上交付的每条消息都满足后端策略；能逐条请求检查的流条件恰是对空流成立并与拼接相容的那些；只有前缀交付时一般做不到 |

<!-- entry theorems-lines 2200 -->

## 20. 协议安全基础 PS-III-D2（PS91–PS100）

见 [`ps-v10.md`](ps-v10.md)。`StreamPre h Q xs := Forall Q (h xs)`，`h : list M → list N`。不需要消息类型的可判定相等。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSStream.policypres_iff_streampre`、`policypres_iff_forall_spre` | `PolicyPres` 就是流前置条件；逐消息策略充分 ⇔ 其流提升包含于 `spre` | — |
| `PSStream.spre_greatest`、`ssuff_union_closed`、`spre_unique` | `spre` 是最大的充分流谓词，按逻辑等价唯一 | — |
| `PSStream.integ_streampre` | 前缀完整性加逐消息 `WLP` 推出流前置条件 | `Integ` |
| `PSStream.decomp_iff`、`decomp_on_iff`、`decomp_on_true`、`decomp_needs_nil`、`decomp_needs_app` | 可逐消息表达 ⇔ 空流成立且与拼接相容；两个条件都必要 | 输入域版本：`Forall W` |
| `PSStream.streampre_map`、`policypres_map_iff`、`map_decomp`、`complete_iff` | 完整逐消息交付时流条件 = 逐消息 `Q ∘ f` | `complete_iff`：交付长度等于输入长度 |
| `PSStream.integ_graph_prefix`、`streampre_prefix_iff`、`first1_integ`、`prefix_not_decomp`、`prefix_not_necessary` | 前缀交付时只在交付前缀上精确；一般不可逐消息表达；逐消息条件不必要 | `Integ` 对函数图 |
| `PSStream.ngx_ffaithful_wh`、`host_hop_integ`、`host_stream_pre`、`host_stream_complete`、`host_stream_instances` | Host 链已交付前缀上的单消息条件是 Host 字段策略，完整交付时整个流条件等价于逐消息 Host 校验；两个实例完整交付 | `HopsOk`、`WH` |
| `PSStream.field_expr_decomp`、`method_not_field_expr`、`host_pre_field_expr` | 字段策略是逐消息谓词的真子类；Host 链条件是 Host 字段策略 | — |

<!-- entry roadmap-coverage 2398 -->
| 协议安全基础 PS-III-FINAL（PS-III-F01–F07，PS-F21、PS-F22） | 完成：PS-III 闭合并独立冻结（`ps-freeze.py --set iii`）；PS41–PS100 核心定理与依赖图；系统组合总矩阵；Q1–Q6 的回答；K03、K09、K17、K18 组合相关部分的最终评价；证据等级与假设审计；开放问题 PS-Open-01–18 整理与归属 | [`ps-iii.md`](ps-iii.md) |

<!-- entry limitations-scope 2400 -->
| PS-III（总） | PS-III 已冻结；只有 HTTP/1.1 请求方向、Host 单个字段的正面实例；所有系统保证都是前缀语义下的部分正确性，送达与活性 `UNKNOWN`；定理不引用源码级或部署证据；开放问题 PS-Open-01–18 的状态与归属见 `ps-iii.md` 第 7 节 | [`ps-iii.md`](ps-iii.md) |

<!-- entry roadmap-coverage 2399 -->
| 协议安全基础 PS-IV-A（PS101–PS110，PS-F23、PS-F24） | 完成：PS-F23（原样转发的保持与继承区分）、PS-F24（视图链的读方忠实前提，Host 结论的 RFC 端与 nginx 端）；HTTP/1.1、HTTP/2、HTTP/3 已有定理按精确前提盘点；五类性质、证据层 S1–S6 与判定；共同观察与协议专有观察；三种协议的连接与翻译后观察；观察适切性审计；非空实例；第一张跨协议保证矩阵 | [`ps-v11.md`](ps-v11.md) |

<!-- entry limitations-scope 2500 -->
| PS-IV-A | 共同观察只有方法、目标、内容；连接位置、流标识与 `:authority` 在其上不可表达（流标识的见证在流 id 与可接受消息自由组合的扩展载体上，连接级可实现性是 PS-IV-C 的义务，PS-F25），边界与身份需要更细的观察；在当前观察与位置表示下判为不可比，在 SD/DA 共同载体上的比较为 `UNKNOWN`（PS-F27）。HTTP/2、HTTP/3 的结论在消息层（S2），帧层边界为 `UNKNOWN`（PS-IV-B）；身份结论只引用 DA 已有定理（PS-IV-C）；HTTP/1.1 与 HTTP/2 之间只有 `BfClFromData`、目标保持 `:path` 时的翻译结论（PS-IV-D）；三协议共同实例只是分别选取的输入，不构成翻译定理；送达只有非空实例，活性 `UNKNOWN` | [`ps-v11.md`](ps-v11.md) |

<!-- entry guide-concepts 5898 -->
| 跨协议共同观察与读方族 | `PSCross.CoAgree`、`PSCross.CrossAgree`、`PSCross.Sub`、`PSCross.cobs_h1`、`PSCross.cobs_h2` | 把三种协议的读方写成「profile、输入、接受的消息」，在同一观察（方法、目标、内容）上比较；接受集合更小时已证的全称性质沿包含关系迁移，给定输入的接受反向迁移，所以不构成统一的安全序（PS-F26） |

<!-- entry theorems-lines 2300 -->

## 21. 协议安全基础 PS-IV-A（PS101–PS110）

见 [`ps-v11.md`](ps-v11.md)。读方族 `rd : P → I → option M`；共同观察为 `PSH1Chain.view`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSCross.coagree_map`、`sub_coagree`、`sub_allacc`、`sub_nonempty`、`sub_cross` | 一致观察经函数仍一致；子集读方继承全称性质与一致性，非空性反向传递 | `Sub rd' rd` |
| `PSCross.h1_read_req`、`h1_cobs_coagree`、`h1_pos_coagree` | HTTP/1.1：任意两个 profile 接受同一字节串时，方法、目标、内容与剩余字节相同 | — |
| `PSCross.h2_id_coagree`、`h2_cobs_coagree`、`h2_length`、`h2_monotone` | HTTP/2：接受的请求相同；content-length 与 DATA 总长一致；更严 profile 只拒绝更多 | `h2_monotone`：`mp_le p q` |
| `PSCross.h3_sub_h2`、`h3_id_coagree`、`h3_length`、`h3_monotone`、`h3_h2_cross` | HTTP/3 是 HTTP/2 的子集读方，继承一致性与长度一致；与 HTTP/2 在任意 profile 下接受同一输入时请求相同 | `h3_monotone`：`mp_le p q` |
| `PSCross.downgrade_cobs` | HTTP/2 请求翻译后由任意 HTTP/1.1 profile 读出一个请求，剩余字节不变；目标保持 `:path` 时共同观察相同 | `tp_body t = BfClFromData`、`h1_ok t q` |
| `PSCross.factor_expressible`、`h1_boundary_unrep`、`h2_stream_unrep`、`h2_authority_unrep` | 共同观察的函数都可表达；连接位置、流标识、`:authority` 不可表达 | 可实现行为：某 profile 接受的消息；流标识用扩展载体 `RealS`，不含连接级可实现性 |
| `PSCross.h3_mp_ok_strict`、`h1_get_ok`、`h2_get_ok`、`h3_get_ok`、`common_instance` | 三个读方族非空，所选输入上共同观察均为 `(GET, /, ε)` | — |
| `PSCross.h3_not_above_h2_delivery` | 同一符合 RFC 9114 的 profile、同一输入，HTTP/2 接受而 HTTP/3 拒绝 | — |

<!-- entry roadmap-coverage 2400 -->
| 协议安全基础 PS-IV-B（PS111–PS120，PS-F25–F27） | 完成：PS-F25（`RealS` 是消息可接受性约束，流标识见证在扩展载体上）、PS-F26（接受集合严格包含不是安全排序；送达分三层）、PS-F27（`UNREPRESENTABLE`、`INCOMPARABLE`、`UNKNOWN` 的区分）；帧层已有证明按输入、可变参数、固定状态盘点；唯一解码、共同接受唯一与完整消费的区分；长度概念分类；HTTP/1.1、HTTP/2、HTTP/3 帧层实例化；帧层到消息层的组合；长度保证关系；非空实例；按字节层、帧层、消息层、连接层分开的第二版矩阵与 K13 数学成分评价 | [`ps-v12.md`](ps-v12.md) |

<!-- entry limitations-scope 2600 -->
| PS-IV-B | 帧层一致只覆盖：HTTP/2 从帧边界开始的输入、固定流 id、干净扫描（有流错误时不覆盖）；HTTP/3 单个流。帧层到消息层的组合假设两个接收方用同一个固定的字段段解码器，HPACK/QPACK 的连接级动态表状态未建模（PS-IV-C）；非空实例中的解码器是占位函数；HTTP/3 只有消耗字节下界；跨流归属、身份、交付与活性 `UNKNOWN`；K13 只评价数学成分，总评在 PS-IV-E | [`ps-v12.md`](ps-v12.md) |

<!-- entry guide-concepts 5899 -->
| 只拒绝的读方族 | `PSFrame.OnlyRejects`、`PSFrame.only_rejects_coagree`、`PSFrame.const_coagree` | 读方族的每个成员只接受同一个固定函数的结果时，共同接受必然一致；固定函数与自身一致是平凡的，一致性陈述的内容在于变化的参数只改变拒绝集合 |

<!-- entry theorems-lines 2400 -->

## 22. 协议安全基础 PS-IV-B（PS111–PS120）

见 [`ps-v12.md`](ps-v12.md)。读方族与 `CoAgree` 沿用 `PSCross`；每行写明变化的参数。

| 定理 | 结论 | 可变参数 / 条件 |
| --- | --- | --- |
| `PSFrame.const_coagree`、`only_rejects_coagree` | 固定函数平凡一致；只拒绝的读方族共同接受一致 | `OnlyRejects rd base` |
| `PSFrame.h1_below_lenient`、`h1_rest_coagree` | HTTP/1.1 每种读法都是 `lenient` 的读法；共同接受时剩余字节与已消费长度相同 | profile |
| `PSFrame.h2_frames_only_rejects`、`h2_frames_coagree`、`h2_units_coagree`、`h2_stream_coagree` | HTTP/2 帧、单元序列、单流消息在共同接受时相同 | 帧大小上限、填充校验；流 id 固定 |
| `PSFrame.h2_scan_read_iff`、`h2_scan_coagree` | 干净帧扫描接受的帧相同 | `SETTINGS_MAX_FRAME_SIZE`；续帧状态固定 |
| `PSFrame.h2_frames_fuel_consumed`、`h2_frames_consumed`、`h2_frames_fuel_declared`、`h2_frames_declared` | 接受输入的长度等于各帧 9 字节帧头加载荷之和；每帧载荷长度通过接收方上限 | — |
| `PSFrame.h3_scan_end_free`、`h3_frames_only_rejects`、`h3_frames_coagree` | HTTP/3 接受的帧与结束标志、角色、流类型无关 | 角色、流类型、结束标志 |
| `PSFrame.h3_scan_fuel_consumed`、`h3_frames_consumed` | 每帧至少 2 字节帧头，载荷总长不超过输入（下界；精确分解见 PS-F28 的 `PSSplit`） | — |
| `PSFrame.h2_full_coagree`、`h3_full_coagree` | 帧层组合消息层：共同接受时整个请求相同 | 字段段解码器固定；HTTP/3 结束标志固定 |
| `PSFrame.h2_demo_ok`、`h3_demo_ok` | 两协议帧层与组合读方非空，共同观察 `(GET, /, ε)` | 占位解码器 |

<!-- entry roadmap-coverage 2410 -->
| 协议安全基础 PS-IV-C（PS121–PS130，PS-F28–F30） | 完成：PS-F28（HTTP/3 精确字节分解）、PS-F29（帧序列一致与字节切分一致分开）、PS-F30（三种协议都通过共同基础行为建立共同接受一致性，稳健性强弱未建立）；SD、DA、ES、INV 身份理论盘点；以 DA 多路复用历史为共同身份载体；归属、身份唯一、至多一次、完整提交、至少一次、身份级恰好一次提交的分解与独立性；HTTP/1.1、HTTP/2、HTTP/3 身份连接；模型化链可达状态上的身份；提交与交付关系；非空实例；第三版跨协议矩阵 | [`ps-v13.md`](ps-v13.md) |

<!-- entry limitations-scope 2700 -->
| PS-IV-C | 身份比较在 DA 的 `mhist` 上进行，三种协议进入该载体的前提不同（`DTags ∧ DRecv`、`Routed`、`StructIntegrity`），前提之间没有蕴含关系；可达性结论只针对 nginx HTTP/2、HTTP/3 函数模型链（S5）；完整消息提交、所有请求最终交付与活性在三种协议上为 `UNKNOWN`；HTTP/3 的最终交付至多一次未覆盖（ES 只覆盖 HTTP/2 前端）；可达执行上只证明消耗单元确定声明身份，仅凭共同消息内容能否在可达集合上恢复流身份为 `UNKNOWN`（PS-Open-19，PS-F31）；身份级恰好一次提交（`ExactlyOnce`）不含归属、完整提交、最终响应交付与活性（PS-F32）；HPACK/QPACK 完整状态精化是外部义务 | [`ps-v13.md`](ps-v13.md) |

<!-- entry guide-concepts 5900 -->
| 身份安全与交付侧性质 | `PSIdent.AtLeastOnce`、`PSIdent.CompleteRecv`、`PSIdent.ExactlyOnce`、`DAMuxEvent.MSafe` | `MSafe` 是只声称已发出的标识、归属正确、标识不被两次声称三者之和；完整提交、至少一次与身份级恰好一次提交（`ExactlyOnce`，不含 `Honest`、`CompleteRecv`、`Issued`、最终响应交付与活性，区别于 ES-FINAL 的生命周期交付）是另外的性质，不能由 `MSafe` 推出 |

<!-- entry theorems-lines 2500 -->

## 23. 协议安全基础 PS-IV-C（PS121–PS130）

见 [`ps-v13.md`](ps-v13.md)。共同身份载体是 `DAMuxEvent.mhist`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSSplit.h3_split_exists`、`h3_split_exact` | 接受的 HTTP/3 流恰好是各帧编码的拼接，长度精确对应 | `h3_frames_read` 接受 |
| `PSSplit.h3_split_unique`、`h3_bytes_coagree` | 切分唯一并决定帧；两个都接受的接收方在同样位置切分 | — |
| `PSSplit.h3_width_unrep` | 编码长度不能由解码后的帧表达 | 可实现：纯扫描接受 |
| `PSIdent.msafe_exact_footprint`、`msafe_exactly_once` | `MSafe ∧ CompleteRecv` 时接收恰好消耗声称流的全部单元；`MSafe ∧ AtLeastOnce ⇒ ExactlyOnce` | — |
| `PSIdent.msafe_not_delivery`、`msafe_not_complete`、`once_complete_not_msafe` | 身份安全、完整提交、至少一次、身份级恰好一次提交互不替代 | 抽象历史上的反例 |
| `PSIdent.h1_ident_k3`、`h1_ident` | HTTP/1.1 配置：`MSafe ⇔ K3Formula`，加 `InRange` 后 `⇔ SmugglingFree` | `UWF`、`DWF` |
| `PSIdent.h2_ident`、`h2_claim_is_sid` | HTTP/2：归属正确，`MSafe ⇔ NoDup`；声称的流是消耗帧的流 id | `Routed`、初态、`Committed` |
| `PSIdent.h3_ident_obs` | HTTP/3：`NoDup ⇔ MSafe (h3ahist) ∧ Honest (h3hist)` | `StructIntegrity`、标识序列一致 |
| `PSIdent.h2_reach_ident`、`h3_reach_ident` | nginx 链可达状态：`MSafe`，提交不重复，消耗单元确定其声明身份（仅凭消息内容能否恢复为 `UNKNOWN`，PS-Open-19） | `HReach`、`J3T` |
| `PSIdent.h1_ident_nonempty`、`h2_ident_nonempty`、`h3_ident_nonempty` | 三种协议的非空正面实例 | — |

<!-- entry roadmap-coverage 2420 -->
| 协议安全基础 PS-IV-D1（PS131–PS140，PS-F31、PS-F32） | 完成：PS-F31（PS127 改为「消耗单元确定声明身份」，仅凭共同消息内容在可达集合上恢复流身份为 `UNKNOWN`，登记 PS-Open-19）、PS-F32（`ExactlyOnce` 改称身份级恰好一次提交，与 ES-FINAL 生命周期交付分开）；HTTP/2、HTTP/3 到 HTTP/1.1 已有翻译定理盘点；源消息、翻译结果、目标解析三层观察；统一的翻译保证形式与可实现性；边界、内容、目标、字段、身份五类分开评价；目标转换与 `:path` 相等的区分；Host 字段；连接上的位置身份与单射保序源映射；翻译跳与下游的组合；非空实例；翻译保证矩阵 | [`ps-v14.md`](ps-v14.md) |

<!-- entry limitations-scope 2800 -->
| PS-IV-D1 | 翻译器只覆盖整条消息翻译、`BfClFromData` 分帧与翻译器合同 `h1_ok`（翻译器对域外消息自己作答）；`BfClVerbatim`、`BfChunked`、逐步转发不在域内；字段只在 `fs_sim`（名字相等、值 `sq` 后相等）下保持，Host 只在 `:authority` 存在时有结论（PS-Open-21）；目标与 `:path` 相等只在原点形式、路径不被改写时成立；身份是单条后端连接上的位置对应，流 id 不进入后端，翻译器模型与 DA `mhist` 的桥未建立（PS-Open-20）；翻译跳与 PS-III-B `qwrite` 中继链的拼接未建立；响应方向只引用；K15 的总评留给 PS-IV-E | [`ps-v14.md`](ps-v14.md) |

<!-- entry guide-concepts 5901 -->
| 翻译保证 | `PSTrans.TGuar`、`PSTrans.TReal`、`PSTrans.tguar_conj` | 把翻译写成「源消息 → 翻译器写出的字节 → 目标读方的解析」，保证是「在翻译器输入域内，目标读方接受翻译结果加任意后续字节时，停在后续字节处并且与源消息满足关系 `R`」；`TReal` 排除读方总是拒绝时的空真；关系的合取可逐项证明，所以边界、内容、语义、身份分开评价 |

<!-- entry theorems-lines 2600 -->

## 24. 协议安全基础 PS-IV-D1（PS131–PS140）

见 [`ps-v14.md`](ps-v14.md)。翻译器是 `H2Trans.serialize t`，输入域 `DomH2 t q := h1_ok t q = true`，目标读方 `rd_h1 b` 是 `PSCross.h1_read b`，关系 `RelH2 t q r := req_sim (h1_req t q) r`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSTrans.tguar_conj`、`tguar_dom` | 合取关系的保证 ⇔ 各项的保证；缩小输入域保持保证 | — |
| `PSTrans.rd_h1_spec`、`h2_h1_guar`、`h2_h1_real`、`h2_h1_content` | HTTP/2 到 HTTP/1.1：任意后端 profile 接受翻译结果加任意后续字节时停在后续字节处；方法、内容相等，目标为 `target t q`，版本 1.1，无 Trailer 段，字段 `fs_sim`；域内必接受 | `tp_body t = BfClFromData`、`h1_ok t q` |
| `PSTrans.h3_h1_guar` | HTTP/3 到 HTTP/1.1：同一保证，源域为 HTTP/3 可接受的消息 | 同上；经 `PSCross.h3_sub_h2` |
| `PSTrans.target_origin_verbatim`、`target_checked_vchar`、`target_absolute_differs`、`sp_path_contract` | 原点形式且路径不被改写时目标等于 `:path`；绝对形式下不等；路径重编码决定消息是否在翻译器域内 | 配置；后两条是模型中的配置对比 |
| `PSTrans.h1_host_single`、`fs_sim_values`、`h2_h1_host` | `:authority` 存在时翻译结果恰好一个 Host 值；后端读到恰好一个 Host 值，`sq` 后等于 `:authority` | `h1_ok`、`BfClFromData` |
| `PSTrans.fwd_src_sound`、`fwd_src_ge`、`fwd_src_sorted`、`h2_h1_positional` | 后端第 `k` 个请求对应第 `k` 个转发流，源映射单射保序并指回连接中被接受的流 | 前端分帧配置 `BfClFromData` |
| `PSTrans.trans_hop_forall2`、`trans_hop_integ`、`trans_hop_complete`、`trans_then` | 翻译跳满足 `PSCompose.Integ` 并在写出类内完整交付；与下游跳按 `integ_comp` 组合 | `BfClFromData`；下游写出类包含翻译后的读结果 |
| `PSTrans.h2_h1_nonempty` | 严格 profile 接受的 `fl_get` 在域内，任意后端读出相关请求，目标等于 `:path` | — |

<!-- entry roadmap-coverage 2430 -->
| 协议安全基础 PS-IV-E（PS141–PS150，PS-F33、PS-F34） | 完成：PS-F33（HTTP/3 翻译保证的独立非空实例）、PS-F34（K15 比较措辞限定为配置相关的条件保证，不建立总体风险排序）；K13–K15 拆成带量词、范围与比较对象的子主张；K13 长度无歧义、边界唯一的推论范围、「solves this threat」的完整前提；HTTP/2 与 HTTP/3 各自与共同的保证；K14 概率主张的范围；K15 的结构性主张与证明义务分配；端到端与跨协议转换的可比性；K13–K15 证据与结论矩阵；PS-IV 综合评价 | [`ps-v15.md`](ps-v15.md) |

<!-- entry limitations-scope 2900 -->
| PS-IV-E | 只评价 K13–K15；评价以已有机器证明为依据，本阶段只新增两条桥梁定理；`REFUTED_IN_MODEL` 只否定写出的形式化命题，不否定原文意图；K15 结构性读法的 `PROVED` 限于模型的翻译器配置空间，合同外只引用已有见证；概率与风险比较为 `EMPIRICAL`，模型是确定性的，没有部署或 bug 分布；实现对模型的精化（S6）、HPACK/QPACK 状态、交付与活性仍为 `UNKNOWN`；PS-IV 的闭合审计留给 PS-IV-FINAL | [`ps-v15.md`](ps-v15.md) |

<!-- entry guide-concepts 5902 -->
| 主张评价状态 | `PROVED`、`CONDITIONAL`、`REFUTED_IN_MODEL`、`UNKNOWN`、`OUT_OF_SCOPE`、`EMPIRICAL` | 公开主张先拆成带量词、范围与比较对象的子主张，再逐项归类；`REFUTED_IN_MODEL` 只否定写出的形式化命题；确定性定理不推出概率结论，接受集合包含不推出安全全序，长度唯一不推出全部端到端性质 |

<!-- entry theorems-lines 2700 -->

## 25. 协议安全基础 PS-IV-E（PS141–PS150）

见 [`ps-v15.md`](ps-v15.md)。本阶段以评价已有证据为主，只新增两条桥梁定理。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PSClaims.h3_h1_nonempty` | 严格 profile 的 HTTP/3 读方接受的 `fl_get` 在翻译合同内，任意后端读出满足 `RelH2` 的请求并停在空剩余字节处 | — |
| `PSClaims.frames_not_content` | 同一帧、同一单流消息、同一 profile，两个字段段解码器得到共同观察不同的两个被接受请求 | 解码器函数为参数；不说明解码器符合 HPACK、状态可达或解码器相同是必要条件 |

<!-- entry guide-paths 7804 -->
20. [`ps-iv.md`](ps-iv.md)：PS-IV 总结与冻结。先读这一篇：核心定理与依赖图、`PROVED` 与 `REFUTED_IN_MODEL` 的审计、共同观察的信息损失、边界/内容/身份/交付/组合五维矩阵、K13–K15 的最终评价与开放问题 PS-Open-19–25 都在这里。

<!-- entry roadmap-coverage 2440 -->
| 协议安全基础 PS-IV-FINAL（PS-IV-FINAL-01–10，PS-F35–F37） | 完成：PS-F35（特定交付方向的蕴含被否定，一般安全排序 `UNKNOWN`）、PS-F36（解码器函数与解码器状态的区分）、PS-F37（K15c 原始命题与结构性解释分开）；PS101–PS150 核心定义、定理与依赖图；`PROVED` 与 `REFUTED_IN_MODEL` 的量词与载体审计；共同观察的适用范围与信息损失；五维保证矩阵；K13–K15 最终评价冻结；开放问题分类（PS-Open-22–25 新登记）；非空、公理与复现检查；PS-IV 独立冻结（`ps-freeze.py --set iv`） | [`ps-iv.md`](ps-iv.md) |

<!-- entry limitations-scope 2950 -->
| PS-IV（总） | PS-IV 已冻结；比较只在已形式化的请求方向模型内，HTTP/2、HTTP/3 的正面结论依赖帧边界起点、干净扫描与固定解码器等前提，可达性结论只针对 nginx 函数模型链；协议之间没有建立总体安全排序；翻译结论只覆盖整条消息、`BfClFromData` 的翻译器合同；概率与风险比较为 `EMPIRICAL`；开放问题 PS-Open-16、19–25 的分类见 `ps-iv.md` 第 7 节 | [`ps-iv.md`](ps-iv.md) |

<!-- entry guide-paths 7805 -->
21. [`ps-v16.md`](ps-v16.md)：PS-V。PS152 区分充分、必要与唯一，PS153 是 HTTP/1.1 条件安全定理及其完整前提，PS154、PS155 评价 K16 的「唯一」与「长期可行」，PS156–PS158 评价 K17 各项，PS160 是 K01–K20 的最终评价。本阶段没有新增定理。

<!-- entry guide-paths 7806 -->
22. [`ps-final.md`](ps-final.md)：PS-FINAL，PS 分支的闭合文档。第 1 节是五个最终问题，第 3 节是 K01–K20 的最终评价，第 4 节审计全部否定性结论，第 5 节是保证矩阵，第 6 节是开放问题归属，第 9 节说明闭合检查。

<!-- entry roadmap-coverage 2445 -->
| 协议安全基础 PS-V（PS151–PS160） | 完成：K16、K17 拆成带量词与范围的子主张；充分性、必要性与唯一性的区分及四种逻辑跳跃；HTTP/1.1 条件安全定理及完整前提汇总；K16「唯一」的逻辑必要性与「长期可行」的表达能力；K17 的校验与规范化（继承与建立）、方法内容限制、连接复用与 WAF；K16、K17 证据矩阵；K01–K20 最终评价。没有新增定理 | [`ps-v16.md`](ps-v16.md) |

<!-- entry limitations-scope 3000 -->
| PS-V | 只评价 K16、K17 的数学成分，全部依据已有定理；必要性的否定只针对写出的形式化读法（视图层面边界完整），更强性质下为 `UNKNOWN`；连接池结论 `es_pool_safe` 是长度前缀载体上的条件保证，不是 HTTP/1.1 字节，且缺少实际发生复用的可达见证，「复用必然不安全」为 `UNKNOWN`；工程可行性、长期维护、产品选择与性能代价为 `EMPIRICAL` 或 `OUT_OF_SCOPE`；K01–K20 的最终评价不是对原文作者的反驳 | [`ps-v16.md`](ps-v16.md) |

<!-- entry limitations-scope 3100 -->
| PS（闭合） | PS 已闭合，不再扩展；全部结论在已形式化的请求方向模型内，按条件、未知、模型外与经验分开登记；`REFUTED_IN_MODEL` 只有 K11 强读法、K13「边界唯一 ⇒ 全部端到端性质」与 K16 逻辑必要性读法；连接池中实际发生复用的可达见证缺失；开放问题已归属到其他方向，PS 内不再处理 | [`ps-final.md`](ps-final.md) |
