<!-- 意图保持 IP：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry readme-results 800 -->
- **意图保持（IP）。** 请求经过转换后是否仍表达发送者的意图：与协议无关地定义解释（一条消息可以有零个、一个或多个意图）、观察者（意图上的等价关系）与跨消息空间的意图等价，区分精确、可靠（不发明意图）、完备（不丢失意图）三种保持，以及排除空真的「接受并保持」（`IPPreserve.ip_exact_iff`、`IPPreserve.ipaccept_witness`）。同一中间解释下三种保持都可组合，两个组件对中间消息读法不一时，每段都正确而整体不正确（`IPCompose.ip_exact_comp_needs_agree`）；观察者精化序恰好是保持序（`IPRefine.finer_iff_ip`）。SD 的 `CommitSemIntegrity` 不是 IP 的实例：它恰好是边界唯一性与 IP 内容保持的合取（`IPBridge.csi_decompose`），对 `EPol` 内容部分是可靠性保持（`IPBridge.csi_epol_sound`），边界部分不能由任何只依赖转换关系的性质表达（`IPBridge.csi_not_relational`）。IP-II 研究观察者组合：非确定解释下逐字段保持不推出联合保持，两个独立、非平凡的字段必有关联丢失（`IPJoint.indep_loss`）；两侧矩形或单侧「细」（歧义只在一个字段上）时可以提升（`IPRect.rect_lift`、`IPRect.thin_l_lift`），并且在独立、可判定的前提下「细」是输入侧的充要条件（`IPLift.lifts_iff`）；三个字段时两两保持也不推出整体保持（`IPFamily.parity_not_joint`）。IP-II-B 把充要条件推广到任意有限观察者族：任意两个不同位置都「细」时族提升成立，不需要独立性（`IPFLift.fthin_flifts`）；族整体独立、可判定时这也是必要的（`IPFLift.flifts_iff`），两两独立不够（`IPFDep.xor_boundary`）。IP-III-A 研究非对称提升：逐项可靠（输出不发明意图）能提升为联合可靠，当且仅当输入是「相对矩形」的（每个分量都在输入中被看到的意图也被联合看到），不需要独立性（`IPRelRect.fsound_relrect_iff`）；族整体独立时这就是族矩形（`IPAsym.fsound_lifts_iff`），不独立时族矩形过强；完备性的对偶在目标侧（`IPDual.fcomplete_into_iff`），源侧的完备性提升在独立族上只剩无意义消息（`IPDual.fcomplete_degenerate_iff`）。IP-III-B 研究授权改写：观察者分为受保护族与可改写族，授权关系 A 不必对称；A 取观察者的等价关系时授权可靠、完备、精确退化为 IP-I 的包含与等价（`IPAuth.aexact_oeq`），A 只改变受保护维度以外的东西时授权可靠给出受保护维度上的可靠、授权精确给出精确（`IPAuth.ieq_of_aexact`）；逐字段授权推出联合授权（对一切相容的逐字段授权）当且仅当输入是族矩形，不需要独立性，不独立时严格强于可靠性提升（`IPAuthJoint.fauth_lifts_iff`）；SD 的 `Conforms` 恰是「保留字段上意图等价 ∧ `auth` 授权可靠」（`IPAuthBridge.conforms_apres`），`seq` 是两跳链的严格过近似（`IPAuthBridge.seq_not_chain`）。IP-IV-A 研究多消息意图与消息身份：一次执行是输入序列、输出序列与位置之间的归属关系；来源存在、唯一、排他、覆盖四个性质互相独立，存在 ∧ 排他 ⇒ 输出不多于输入（不需要唯一性，构造性证明，`IPSeq.origin_le`），四者合起来恰是位置双射；双射且保序时归属就是位置上的恒等（`IPSeqOrder.idpres_diag`）；沿归属的授权内容与消息数量在一次执行上互不蕴含（`IPSeqAuth.seq_duplicates`，更正 IP50 只在关系层面成立的表述）；数量、双射与身份都不能由执行诱导的关系表达（`IPSeqBridge.idpres_not_relational`）。IP-IV-B 给出与 SD 的正式对应：保留写方标识的三元归属上，`CommitSemIntegrity` 恰是存在、双重唯一、源有效、内容存在与沿归属的策略五个归属性质（`IPSDBridge.csi_seqcsi_plus`），`RequestIntegrity` 恰是再加排他性与 `Exclusive`（`IPSDBridge.ri_ternary`），二者都无前提；`WellAnchored` 下 `RequestIntegrity` 恰是二元投影的 `AttrWF ∧ OExists ∧ OUnique ∧ OExcl ∧ PairsIn`（`IPSDBridge.ri_lists`），也恰是带身份意图上的授权可靠性加上归属是部分单射（`IPSDBridge.ri_identity`）；投影丢失写方唯一性（`IPInstance7.proj_loss_sd`），`Exclusive` 在归属层不可表达（`IPInstance7.ri_not_attributional`）。IP-IV-C 推广到任意有限条处理链：SD 自己的 `SDTransMulti.Path` 恰是逐段三元归属经每个中间（写方标识，位置）对的 IP 路径，其投影恰是逐段归属的 n 重复合（`IPMultiBridge.e2e3_e3`、`IPMultiBridge.e2ep_acompN`，无前提），`E2EOriginR`、`E2EExclusiveR` 恰是复合归属的共享见证存在与排他（`IPMultiBridge.e2e_origin_r_iff`、`IPMultiBridge.e2e_exclusive_r_iff`）；唯一、排他、保序在复合下无条件封闭，存在与覆盖需要中间界（`IPAttrComp.acomp_exists_needs_bound`）；两段 `SeqRI` 共享中间内容映射时组合，无其他前提（`IPSeqRIComp.seqri_acomp`），在 `OwnerFaithful` 下逐跳 `RequestIntegrity` 组合为 SD 关于复合来源 `srcN n` 的 `RequestIntegrity`（`IPMultiBridge.chain_ri`）；实际中间消息作见证 ⊊ 存在中间消息 ⊊ `Conforms (seq P Q)`，中间位置唯一确定时仍须证明实际中间内容合规（`IPMultiBridge.level2_not_level3`）；端到端完整性不给出逐跳完整性（`IPSeqRIComp.listri_not_local`、`IPMultiBridge.e2e_not_local_ip`）。IP-IV-D 研究资源敏感的意图保持：把授权可靠性的见证从「存在」改为「单射匹配」（每个输入至多被使用一次，允许合法拒绝），得到 `LinearSound`；`WellAnchored` 与长度匹配下 `RequestIntegrity` 恰是归属上的 `LinearSound`，排他性由匹配的单射性与唯一性推出而不写进定义（`IPLinearBridge.ri_linear`），三个前提各有反例；存在合法匹配不意味着实际归属排他（`IPLinear.linear_trap`），唯一性与目标有效时才有 `LinearSound ⇔ OExcl ∧ IdASound`（`IPLinear.linear_unique_iff`）；不要 `WellAnchored` 时 `RequestIntegrity` ⇔ 锚点匹配 ∧ 双重唯一 ∧ `LinearSound`，双重唯一不是资源性质，锚点资源不在归属层（`IPLinearBridge.ri_resource`）；线性可靠沿共享中间列表无条件组合（`IPLinearComp.linear_acomp`）；内容多重集包含恰是忘掉归属的线性可靠，不表达消息身份（`IPMultiset.msub_iff`、`IPMultiset.msub_not_identity`）。IP-V-A 把它落到主线 H2/H3→H1 联合执行上：在 `SDChainInt.h2_joint_chain_integrity`、`h3_joint_chain_integrity` 的全部前提下，每个可达执行的后端提交序列在模型实际的复合归属（两段 HTTP/1.1 连接归属的关系复合）上是前端提交日志的 `LinearSound (EConf Dec (chain_spec …))`，`ChainIntegrity3` 恰为三跳边界 ∧ `LinearSound` ∧ 迹性质（`IPH23Bridge.h2lin_sound`、`IPH23Bridge.h3lin_sound`）；最终提交数 ≤ 源日志条数，来源不复用，来源位置、解码见证与授权内容落在同一个唯一的源条目上（`IPH23Bridge.h2lin_witness`）；保证范围以 `chain_spec` 的保持集合与授权关系为界，不涉及完整 HTTP 字段语义。IP-V-B 逐项审计这一范围：`Preserve k` 恰是方法、目标、正文与每个保留名字的规范化值这几个投影观察者的联合等价，名字族无限，不能换成有限族（`IPFieldObs.fobs_preserve_split`、`IPFieldObs.fobs_not_finite`），版本、尾部字段、跨名顺序、名字大小写、原始值表示都不被观察（`IPFieldObs.fobs_blind_order` 等）；`req_sim` 是一个有序投影的核，严格细于规范化观察（`IPFieldObs.fobs_sim_ker`）；`sim_spec`、`mid_spec` 的授权固定规范化观察，`ngx_spec` 的授权什么都不固定，保持责任全在保持集合（`IPFieldAudit.ngxa_not_fixes`）；具体 nginx 组合策略下最终请求在 `ngx_kept` 上规范化保持，版本 `(1,1)`、`host` 改写、六个逐跳字段移除、无尾部字段（`IPFieldAudit.ngxa_conf_final`，复用 `SDChainInt.chain_final_auth`），但组合策略不保证 `content-length` 与最终正文一致（`IPFieldAudit.ngxa_framing_gap`）；这些字段结论与实际来源、唯一解码请求落在同一个见证上（`IPFieldChain.fsem_h2`、`IPFieldChain.fsem_h3`），两个具体执行上非空。IP-VI-A 处理这一缺口：主线 `SDChainInt.chain_conforms` 的证明先逐跳得到四个 `Conforms`，再由 `seq` 抽象掉中间请求；保留逐跳见证的精确组合 `XEConf` 严格精确于 `EConf (chain_spec …)`（`IPXComp.xc_chain_sound`、`IPXComp.xc_strict`），在精确组合上成帧与最终正文一致（`IPXComp.frm_xc_ngx`），主线联合执行在逐字相同的前提下满足精确策略（`IPXJoint.xj_h2_chain`），所以每个最终提交的成帧一致性在主线执行上已证，不需要新假设（`IPXJoint.fsx_h2`、`IPXJoint.fsx_h3`）；统一定理把逐跳边界完整性、请求完整性、两种策略的 `ChainIntegrity3` 与 `LinearSound`、实际归属、字段语义与成帧放在同一组见证上（`IPXUnify.ipu_h2`、`IPXUnify.ipu_h3`）。IP-VI-B 完成理论总结与冻结，**IP v1.0 — Frozen**：核心结论是在 `WellAnchored` 与内容表示（长度）前提下，请求完整性等价于协议无关、携带消息身份、允许授权改写、限制来源重复使用的资源敏感意图保持（`IPLinearBridge.ri_linear`），并附信息损失表、假设审计与开放问题登记；`theories/IP*.v` 由 [`docs/ip-v1-freeze.txt`](docs/ip-v1-freeze.txt) 冻结（`scripts/ip-freeze.py`，由 `check-ip` 检查）。总结见 [`docs/intent-preservation-summary.md`](docs/intent-preservation-summary.md)；各阶段见 [`docs/ip-v1.md`](docs/ip-v1.md)、[`docs/ip-v2.md`](docs/ip-v2.md)、[`docs/ip-v3.md`](docs/ip-v3.md)、[`docs/ip-v4.md`](docs/ip-v4.md)、[`docs/ip-v5.md`](docs/ip-v5.md)、[`docs/ip-v6.md`](docs/ip-v6.md)、[`docs/ip-v7.md`](docs/ip-v7.md)、[`docs/ip-v8.md`](docs/ip-v8.md)、[`docs/ip-v9.md`](docs/ip-v9.md)、[`docs/ip-v10.md`](docs/ip-v10.md)、[`docs/ip-v11.md`](docs/ip-v11.md)、[`docs/ip-v12.md`](docs/ip-v12.md)。

<!-- entry readme-proved 1000 -->
  - IP01–IP120；

<!-- entry roadmap-done 1300 -->
| 意图保持 IP（IP01–IP120） | **IP v1.0 — Frozen**，已闭合，不再开启新轮次（IP-VI-B ✅：理论总结、信息损失表、假设审计、开放问题登记与主线交接、按文件哈希冻结 `docs/ip-v1-freeze.txt`，证明统计基线 1139 条）。IP-I ✅（抽象基础：解释、观察者、三种保持、组合、精化、与 SD 的关系）、IP-II-A ✅（二元观察者组合与语义关联：联合观察、矩形闭包、单侧条件、提升的充要条件）、IP-II-B ✅（有限观察者族的完整刻画：族提升 ⇔ 两两细，整体独立的必要性与边界）、IP-III-A ✅（非对称提升与相对矩形闭包：可靠性提升 ⇔ 相对矩形，无需独立性；独立时 ⇔ 族矩形；完备性对偶在目标侧）、IP-III-B ✅（授权改写与语义关联：受保护族与可改写族、授权可靠/完备/精确、恒等授权退化、受保护维度保持、逐字段授权提升 ⇔ 族矩形、关系复合与传递性、与 SD 的 `HopSpec`/`Conforms`/`seq`/`EConf` 的对应）、IP-IV-A ✅（多消息意图与消息身份：出现位置、序列解释、归属关系；来源存在/唯一/排他/覆盖互相独立；构造性计数定理；双射与保序 ⇒ 恒等；内容授权与数量互不蕴含；关系层与序列层的桥接）、IP-IV-B ✅（SD 边界定义与多消息 IP 的形式对应：三元归属与二元投影的信息损失；`E2EOrigin` 是共享见证形式；`E2EExclusive` ⇔ `OExcl`；`CommitSemIntegrity` ⇔ `SeqCSI⁺`；`RequestIntegrity` ⇔ `Exclusive` ∧ `SeqRI`，`WellAnchored` 下 ⇔ `AttrWF ∧ OExists ∧ OUnique ∧ OExcl ∧ PairsIn`；带身份意图上的授权可靠性统一内容、存在与有效性）、IP-IV-C ✅（多跳归属与精确组合：二元归属复合的结合律与有界恒等律，逐性质封闭条件；`SDTransMulti.Path` 恰是 IP 多跳路径，`OwnerFaithful` 下等于 `srcN`；n 跳的路径投影损失；实际中间消息 ⊊ 关系复合 ⊊ `seq`；逐段 `SeqRI` 与逐跳 `RequestIntegrity` 的组合及一致性条件；端到端不给出逐跳）、IP-IV-D ✅（资源敏感的意图保持与统一表达：单射见证的授权可靠性 `LinearSound`；陷阱与唯一性/目标有效下的精确等价；`WellAnchored` 下 `RequestIntegrity` ⇔ `LinearSound`，前提极小；不要 `WellAnchored` 时 ⇔ 锚点匹配 ∧ 双重唯一 ∧ `LinearSound`；完备、精确与 `Bij`/`IdPres`；顺序组合；多重集包含 = 忘掉归属的线性可靠，不表达身份）、IP-V-A ✅（H2/H3→H1 联合执行实例化：主线链级完整性 ⇒ 实际复合归属上的 `LinearSound (EConf Dec (chain_spec …))`，`ChainIntegrity3` ⇔ 边界 ∧ `LinearSound` ∧ 迹性质；计数、来源不复用、单一见证；非空实例；范围限于归属与授权内容两层）、IP-V-B ✅（HTTP 字段语义与授权策略审计：`Preserve k` = 方法、目标、正文、保留名字规范化值的投影观察者之交，名字族不可有限化；`req_sim` 是有序投影的核；`ngx_spec`/`mid_spec`/`sim_spec` 的 `AFixes` 判定；具体 nginx 组合策略下的最终字段保证与共享见证；语义覆盖表；组合策略的成帧缺口）、IP-VI-A ✅（精确组合与联合执行统一：`chain_conforms` 的依赖审计、逐跳精确组合 `XEConf` 对 `chain_spec` 的保守性与严格性、成帧不变量、主线联合执行在相同前提下满足精确策略、最终提交成帧一致、与 `ChainIntegrity3` 的统一定理） | [`intent-preservation-summary.md`](intent-preservation-summary.md)；[`ip-v1.md`](ip-v1.md)、[`ip-v2.md`](ip-v2.md)、[`ip-v3.md`](ip-v3.md)、[`ip-v4.md`](ip-v4.md)、[`ip-v5.md`](ip-v5.md)、[`ip-v6.md`](ip-v6.md)、[`ip-v7.md`](ip-v7.md)、[`ip-v8.md`](ip-v8.md)、[`ip-v9.md`](ip-v9.md)、[`ip-v10.md`](ip-v10.md)、[`ip-v11.md`](ip-v11.md)、[`ip-v12.md`](ip-v12.md) |

<!-- entry roadmap-coverage 2000 -->
| 意图保持 IP（已冻结，开放问题交接） | IP v1.0 冻结后不在 IP 分支推进；登记的开放问题按归属交接：主线 SD（`XEConf` 中间请求绑定到实际中间位置、以精确策略陈述链级定理、原始字段值保持、更多实现的实例化、前端拒绝、端到端到逐跳的恢复条件）、ES（带流标识的身份、时间与调度）、协议解码器研究（RFC 9113/9114 解码器正确性）；IP 后续（只在重新开启时）：逐段 `LinearSound` 重新组合、无 `WellAnchored` 的单一资源性质、Hall 定理、`FCompleteEq` 的结构刻画、非独立观察者族 | [`intent-preservation-summary.md`](intent-preservation-summary.md) 第 10 节 |

<!-- entry limitations-scope 1000 -->
| IP | **IP v1.0 已冻结**：全部边界、假设与开放问题已汇总于 [`intent-preservation-summary.md`](intent-preservation-summary.md) 第 8–10 节（信息损失表、假设审计、开放问题登记与主线交接），冻结后不在 IP 分支推进；核心等价 `IPLinearBridge.ri_linear` 需要 `WellAnchored` 与内容长度前提，HTTP 实例只到所建模的字段层次，完整 HTTP 字段语义不被保持，结论只涉及形式模型、不涉及真实实现与部署。意图空间与解释是参数，与真实发送者意图的对应是外部建模决定；观察者只能是等价关系；授权改写（IP-III-B）用意图上的任意关系表达，授权精确不涉及一一对应、消息数量、来源与边界，逐字段授权的充要条件只对「一切相容授权」给出，`CompSpec.rewrites` 与逐字段授权的对应未形式化；IP-I 到 IP-III 的转换是单消息的静态关系，不含状态、拆分与合并（这正是 `CommitSemIntegrity` 边界部分所在，关系层不能表达）；IP-IV-A 的多消息模型只有有限序列与给定的归属关系，没有连接、流、时间与调度，只研究一跳，身份保持读作保序双射（未处理带流标识的重排），IP-IV-B 给出了与 SD 单段请求完整性的正式对应（三元归属上无前提，二元投影上需要 `WellAnchored`），但 `Exclusive`（锚点层）在归属层不可表达，IP69 的统一表达只把内容、存在、源有效写成意图保持，唯一与排他仍是授权关系的结构条件，且要求源与终点同一内容类型；IP-IV-C 把对应推广到 `SDTransMulti` 的多跳链（`Path`、`srcN`、`E2EOriginR`、`E2EExclusiveR`），逐跳请求完整性组合为端到端请求完整性，但逆命题不成立且只给出可恢复部分，`seq` 与关系复合相等只给出充分条件，多跳内容组合只处理 `Mid = eq`（提交内容），`chain_ri` 要求各跳载体为 `nat`（SD 冻结定义的类型）；IP-IV-D 的资源敏感保持只计「至多一次」（单射见证），没有一般的多重集/线性逻辑框架，Hall 型判据只给出存在饱和匹配的形式（Hall 定理未形式化），`RequestIntegrity ⇔ LinearSound` 需要 `WellAnchored`，不要它时写方唯一性不是资源性质、锚点排他不是归属的性质（锚点匹配的刻画接近定义），多跳链上的线性形式未单独对 SD 陈述。IP-V-A 在主线 H2/H3→H1 联合执行上的实例化只覆盖归属与计数、授权内容两层：内容保证恰是 `chain_spec` 的保持集合（方法、目标、正文与 `ngx_req_hidden` 之外字段的 `fnorm` 值）与各跳授权关系所给出的，被隐藏字段、字段顺序与原始分隔、版本、尾部字段、伪首部到 `host` 的映射、解码器本身的正确性、前端拒绝的正确性都不在保证内；单射匹配只适用于主线一条提交对应一条写的模型，不处理合并与拆分；中间方各段自己的 `LinearSound` 未单独陈述。IP-V-B 把这一范围逐项写成观察者：原始字段表示（OWS、SP 串）、不同名字之间的顺序、字段名大小写、伪首部与最终请求的对应都未建模（有不被观察的 Rocq 见证），版本、`host`、成帧、尾部字段只受具体 nginx 组合策略的授权约束；组合策略不保证 `content-length` 与最终正文一致（`IPFieldAudit.ngxa_framing_gap`，单跳成立）；IP-VI-A 表明这是 `seq` 的规约精度问题：逐跳精确组合 `XEConf` 保证一致（`IPXComp.frm_xc_ngx`），主线联合执行在原有前提下满足精确策略，最终提交的成帧一致性已证（`IPXJoint.fsx_h2`、`IPXJoint.fsx_h3`），而 `EConf (chain_spec …)` 本身仍不记录它；精确组合只是存在中间请求的层次 (2)，中间请求作为中间跳实际位置上内容的层次 (3) 没有在 HTTP 执行上陈述；一般中间方规约下的成帧需要两个成帧名字的保持前提（`IPXComp.frm_needs_p2`、`IPXComp.frm_needs_p3`）；`mid_spec` 固定原始值的充分条件只有反例方向。观察者组合（IP-II、IP-II-B）的充要条件（二元与任意有限族）需要观察者整体独立与可判定，两两独立不够；非独立字段上只有充分性方向，其充要条件未解决；非对称（可靠性）提升的充要条件（IP-III-A）不需要独立性，但接近定义展开，可实现性约束在意图层面给出；源侧完备性的刻画需要可判定 | [`ip-v1.md`](ip-v1.md) 第 12 节、[`ip-v2.md`](ip-v2.md) 第 13 节、[`ip-v3.md`](ip-v3.md) 第 13 节、[`ip-v4.md`](ip-v4.md) 第 13 节、[`ip-v5.md`](ip-v5.md) 第 13 节、[`ip-v6.md`](ip-v6.md) 第 15 节、[`ip-v7.md`](ip-v7.md) 第 15 节、[`ip-v8.md`](ip-v8.md) 第 13 节、[`ip-v9.md`](ip-v9.md) 第 14 节、[`ip-v10.md`](ip-v10.md) 第 9、13 节、[`ip-v11.md`](ip-v11.md) 第 10、11 节、[`ip-v12.md`](ip-v12.md) 第 4.1、10 节、[`intent-preservation-summary.md`](intent-preservation-summary.md) 第 8–10 节 |

<!-- entry architecture-graph 1900 -->
    IP["意图保持 IP v1.0（冻结）<br/>解释、观察者、授权改写、多消息身份、资源敏感保持、精确组合、H2/H3 统一定理"] -->|已证：csi_decompose、ri_linear（RequestIntegrity ⇔ LinearSound）、ipu_h2/ipu_h3| I

<!-- entry architecture-relations 6000 -->
| 意图保持 IP → 请求完整性 | 已证（内容部分；IP-IV-B 起含边界部分的归属对应；IP-IV-C 起含多跳链；IP-IV-D 起为资源敏感的单一保持性质） | `IPBridge.csi_decompose`、`IPBridge.csi_preserve_exact`、`IPBridge.csi_epol_sound`、`IPBridge.csi_not_relational`、`IPBridge.norm_sem_incomparable`；[`ip-v1.md`](ip-v1.md)；`IPSDBridge.csi_seqcsi_plus`、`IPSDBridge.ri_ternary`、`IPSDBridge.ri_lists`、`IPSDBridge.ri_identity`；[`ip-v7.md`](ip-v7.md)；`IPMultiBridge.e2e3_e3`、`IPMultiBridge.e2ep_acompN`、`IPMultiBridge.chain_ri`；[`ip-v8.md`](ip-v8.md)；`IPLinearBridge.ri_linear`、`IPLinearBridge.ri_resource`；[`ip-v9.md`](ip-v9.md) | `CommitSemIntegrity` = 边界唯一性 ∧ IP 内容保持；对 `EPol` 是可靠性保持，解码确定时是精确保持；边界部分不是诱导**关系**的性质，但是**三元归属**（源位置、写方标识、最终位置）的性质：`CommitSemIntegrity` ⇔ `SeqCSI⁺`（无前提），`RequestIntegrity` ⇔ `Exclusive` ∧ `SeqRI`（无前提），`WellAnchored` 下 ⇔ 二元投影的 `AttrWF ∧ OExists ∧ OUnique ∧ OExcl ∧ PairsIn`，并且 ⇔ 带身份意图上的授权可靠性 ∧ 归属是部分单射；`Exclusive` 在归属层不可表达（`IPInstance7.ri_not_attributional`）；`WellAnchored` 与长度匹配下 `RequestIntegrity` ⇔ 资源敏感（单射见证）的授权可靠性 `LinearSound`，不要 `WellAnchored` 时 ⇔ 锚点匹配 ∧ 双重唯一 ∧ `LinearSound`。IP 的抽象理论（`IPIntent`、`IPPreserve`、`IPCompose`、`IPRefine`、`IPRelate`，以及 IP-II 的 `IPJoint`、`IPRect`、`IPLift`、`IPFamily`，见 [`ip-v2.md`](ip-v2.md)；IP-II-B 的有限族充要条件 `IPFLift`、`IPFDep`，见 [`ip-v3.md`](ip-v3.md)；IP-III-A 的非对称提升 `IPAsym`、`IPRelRect`、`IPDual`，见 [`ip-v4.md`](ip-v4.md)；IP-III-B 的授权改写 `IPSat`、`IPAuth`、`IPAuthJoint`、`IPAuthComp`，见 [`ip-v5.md`](ip-v5.md)；IP-IV-A 的多消息序列与归属 `IPSeq`、`IPSeqAuth`、`IPSeqCount`、`IPSeqOrder`、`IPSeqBridge`，见 [`ip-v6.md`](ip-v6.md)，其中 `IPSeqBridge.seqcsi_decompose` 是 `CommitSemIntegrity` 形状的抽象镜像；IP-IV-B 的三元归属 `IPOrigin3`、`IPSeqCSI`、带身份意图 `IPSeqIntent`，见 [`ip-v7.md`](ip-v7.md)，与 SD 的正式对应在桥接文件 `IPSDBridge`、`IPInstance7`；IP-IV-C 的归属复合 `IPAttrComp`、n 跳路径 `IPPathN`、完整性组合 `IPSeqRIComp`，见 [`ip-v8.md`](ip-v8.md)，多跳链 `SDTransMulti.Path`/`srcN` 的对应与逐跳 `RequestIntegrity` 的组合在桥接文件 `IPMultiBridge`、`IPInstance8`；IP-IV-D 的资源敏感保持 `IPLinear`、`IPLinearComp`、多重集 `IPMultiset`，见 [`ip-v9.md`](ip-v9.md)，与 SD 的对应在桥接文件 `IPLinearBridge`、`IPInstance9`）不依赖 HTTP 定义；IP-V-A 起应用到主线 H2/H3→H1 联合执行（下一行） |

<!-- entry architecture-relations 6100 -->
| 意图保持 IP → H2/H3 链级完整性 | 已证（IP-V-A：归属与计数、授权内容两层；完整 HTTP 字段语义未覆盖） | `IPH23Bridge.ri_lsound`、`IPH23Bridge.cilin_iff`、`IPH23Bridge.originp_chain2`、`IPH23Bridge.h2lin_sound`、`IPH23Bridge.h3lin_sound`、`IPH23Bridge.h2lin_count`、`IPH23Bridge.h2lin_witness`、`IPH23Instance.h2lin_nonempty`；[`ip-v10.md`](ip-v10.md)；主线 `SDChainInt.h2_joint_chain_integrity`、`SDChainInt.h3_joint_chain_integrity` 未修改，归属是主线的复合来源映射下的实际归属 |

<!-- entry architecture-relations 6200 -->
| 意图保持 IP → HTTP 字段语义 | 已证（IP-V-B：形式模型中的字段语义范围逐项审计；原始表示、跨名顺序、伪首部未建模） | `IPFieldObs.fobs_preserve_split`、`IPFieldObs.fobs_not_finite`、`IPFieldObs.fobs_sim_ker`、`IPFieldAudit.ngxa_guar`、`IPFieldAudit.ngxa_not_fixes`、`IPFieldAudit.mida_fixes`、`IPFieldAudit.ngxa_conf_final`、`IPFieldAudit.ngxa_framing_gap`、`IPFieldChain.fsem_h2`、`IPFieldChain.fsem_h3`、`IPFieldChain.fsem_h2_nonempty`；[`ip-v11.md`](ip-v11.md) | `Preserve k` = 方法、目标、正文、保留名字规范化值的投影观察者之交；`ngx_spec` 的授权不固定任何受保护维度；具体 nginx 组合策略下的最终字段保证（复用 `SDChainInt.chain_final_auth`）与 IP-V-A 的实际来源、唯一解码请求共享同一见证；组合策略不保证成帧与最终正文一致 |

<!-- entry architecture-relations 6300 -->
| 意图保持 IP → 精确组合与主线统一 | 已证（IP-VI-A：精确组合是 IP-IV-C 层次 (2)；位置层的实际中间内容见证未在 HTTP 执行上陈述） | `IPXComp.xc_model_conforms`、`IPXComp.xc_chain_sound`、`IPXComp.xc_strict`、`IPXComp.frm_xc_ngx`、`IPXComp.frm_chain_gap`、`IPXJoint.xj_h2_chain`、`IPXJoint.fsx_h2`、`IPXJoint.fsx_h3`、`IPXUnify.ipu_h2`、`IPXUnify.ipu_h3`、`IPXUnify.ipu_h2_nonempty`；[`ip-v12.md`](ip-v12.md) | 成帧缺口来自 `seq` 丢失中间请求的 `Preserve`；主线联合执行在逐字相同的前提下满足逐跳精确策略，最终提交的成帧一致性已证；统一定理把边界完整性、请求完整性、`LinearSound`、字段语义与成帧放在同一组见证上 |

<!-- entry architecture-relations 6400 -->
| 意图保持 IP → SD 的 `HopSpec` | 已证 | `IPAuthBridge.conforms_apres`、`IPAuthBridge.conforms_seq_iff`、`IPAuthBridge.seq_not_chain`、`IPAuthBridge.econf_asound`、`IPAuthBridge.econf_not_split`；[`ip-v5.md`](ip-v5.md) | `Conforms P` = 受保护族 [`obs_preserve (keep P)`] 上意图等价 ∧ `auth P` 授权可靠；`seq` = 保留集之交 ∧ 授权的关系复合，严格弱于两跳链；`EConf` 是单见证的授权可靠性，解码有歧义时严格强于「`EPol` ∧ 授权可靠」。桥接文件 `theories/IPAuthBridge.v` 只导入 SD 定义，不修改它们 |

<!-- entry architecture-relations 6500 -->
| 意图保持 IP v1.0 总结与冻结 | 冻结（IP-VI-B：无新证明） | `IPLinearBridge.ri_linear`、`IPXUnify.ipu_h2`、`IPXUnify.ipu_h3`；[`intent-preservation-summary.md`](intent-preservation-summary.md) | 核心结论、信息损失表、假设审计与开放问题登记；`theories/IP*.v` 按文件哈希冻结（`docs/ip-v1-freeze.txt`） |

<!-- entry architecture-frozen 700 -->
| IP v1.0 | `docs/ip-v1-freeze.txt`（54 个 `theories/IP*.v` 的字节哈希、1139 条结论名单） | `scripts/check-ip.sh`（调用 `scripts/ip-freeze.py`） |

<!-- entry guide-concepts 4700 -->
| 意图等价 | `IPIntent.IEq`、`IPIntent.Observer` | 两条消息（可在不同协议中）在某个观察者下的意义集合相同；观察者是意图上的等价关系 |

<!-- entry guide-concepts 4800 -->
| 意图保持 | `IPPreserve.IPExact`、`IPPreserve.IPSound`、`IPPreserve.IPAccept` | 转换的输出与输入意义相同、不发明意图；`IPAccept` 另要求输入有意义且被接受，排除空真 |

<!-- entry guide-concepts 4900 -->
| 联合观察与矩形性 | `IPJoint.JSeen`、`IPRect.JRect`、`IPRect.JThin` | 两个字段一起看到的意义；矩形：字段独立变化；细：歧义只在一个字段上，是逐字段保持能提升为联合保持的输入侧充要条件 |

<!-- entry guide-concepts 5000 -->
| 相对矩形闭包 | `IPRelRect.FRelRect`、`IPAsym.FSoundLifts` | 每个分量都在消息中被看到的意图也被联合看到；是逐字段可靠（不发明意图）提升为联合可靠的充要条件，不需要字段独立 |

<!-- entry guide-concepts 5100 -->
| 授权改写 | `IPAuth.ASound`、`IPAuth.AExact`、`IPAuth.APres`、`IPAuth.AFixes` | 输出的每个意图都由输入的某个意图经授权关系 A 得到（可靠），反之亦然（精确）；`APres` 另要求受保护字段意图等价，即 SD 的 `Conforms`；A 不必对称或传递 |

<!-- entry guide-concepts 5200 -->
| 三元归属与带身份意图 | `IPOrigin3.Attr3`、`IPOrigin3.O3Unique`、`IPSeqCSI.SeqCSIPlus`、`IPSeqIntent.IdASound` | 归属保留中间标识（SD 的写方标识）：源位置、写方标识、最终位置；SD 的双重唯一 = 投影唯一 ∧ 写方唯一；`SeqCSIPlus` 是 `CommitSemIntegrity` 的抽象对应；`IdASound` 是意图携带位置、授权身份部分由归属给出时的授权可靠性 |

<!-- entry guide-concepts 5300 -->
| 消息归属与身份 | `IPSeq.Attr`、`IPSeq.OExists`、`IPSeq.OExcl`、`IPSeqOrder.IdPres` | 一次执行中输出位置由哪个输入位置产生；来源存在、唯一、排他、覆盖分别研究；身份保持 = 保序双射，此时归属就是位置上的恒等；内容相同的出现对任何解释不可区分，所以这些性质只能在位置上陈述 |

<!-- entry guide-paths 4000 -->

### 意图保持

**IP v1.0 已冻结。** 先读 [`intent-preservation-summary.md`](intent-preservation-summary.md)：第 1 节是核心问题与最终回答，第 4 节是定理地图，第 8 节是信息损失与边界表，第 9 节是假设审计，第 10 节是开放问题登记与主线交接；需要细节时再读下面的阶段报告。

<!-- entry guide-paths 4100 -->

1. [`ip-v1.md`](ip-v1.md)：转换之后意图是否还在；第 0 节是结论摘要，第 8 节回答 `CommitSemIntegrity` 是否是 IP 实例，第 9 节是退化情形的处理。

<!-- entry guide-paths 4200 -->
2. [`ip-v2.md`](ip-v2.md)：逐字段保持何时推出联合保持；第 0 节是结论摘要，第 7 节是条件格，第 8 节是充要条件及其为何不是循环定义，第 9 节是 n ≥ 3。

<!-- entry guide-paths 4300 -->
3. [`ip-v3.md`](ip-v3.md)：任意有限观察者族的充要条件；第 0 节是结论摘要，第 4 节是「至多一个维度有歧义」的三种形式及其构造性前提，第 10 节比较三种「两两」性质，第 14 节是对 `ip-v2.md` 过强表述的更正。

<!-- entry guide-paths 4400 -->
4. [`ip-v4.md`](ip-v4.md)：只要求可靠或完备时逐字段条件何时提升；第 0 节是精确/可靠/完备三列总表（含源侧与目标侧量化），第 6 节是相对矩形闭包及其接近定义展开的如实评估，第 8 节是量词顺序，第 9 节是严格分离实例。

<!-- entry guide-paths 4500 -->
5. [`ip-v5.md`](ip-v5.md)：授权改写；第 0 节是结论摘要，第 2 节是对 `ip-v4.md` 约束 V 表述的更正，第 6 节是逐字段与联合授权，第 8 节是与 SD 的 `HopSpec`、`Conforms`、`seq`、`EConf` 的对应，第 9 节是授权精确不给出的东西（其中关于消息数量与来源的两句已按 `ip-v6.md` 更正）。

<!-- entry guide-paths 4600 -->
6. [`ip-v6.md`](ip-v6.md)：多消息意图与消息身份；第 0 节是结论摘要，第 2 节是对 IP50 的更正与 SD 边界定义的非形式对应，第 5 节是来源性质的独立性与构造性计数，第 9 节是顺序与身份的分离，第 10 节是关系层与序列层的桥接。

<!-- entry guide-paths 4700 -->
7. [`ip-v7.md`](ip-v7.md)：SD 边界定义与多消息 IP 的形式对应；第 0 节是结论摘要，第 2 节是 SD 定义审计（每个定义量化什么），第 7 节是投影丢失的写方唯一性，第 8、9 节是 `CommitSemIntegrity` 与 `RequestIntegrity` 的两层对应，第 10 节是带身份意图的统一表达及其如实范围，第 11 节是分离与前提最小性。

<!-- entry guide-paths 4800 -->
8. [`ip-v8.md`](ip-v8.md)：多跳归属与精确组合；第 0 节是结论摘要，第 2 节是对 `SDTransMulti`、`HopSpec.seq` 与已有组合定理的审计，第 4 节是逐性质的封闭条件（存在是唯一需要中间界的性质），第 6 节是与 `Path`、`srcN` 的对应总表，第 7 节是三个层次（实际中间消息 ⊊ 关系复合 ⊊ `seq`），第 8 节是组合定理与一致性条件，第 9 节是局部与全局。

<!-- entry guide-paths 4900 -->
9. [`ip-v9.md`](ip-v9.md)：资源敏感的意图保持与统一表达；第 0 节是结论摘要，第 5 节是陷阱（存在匹配不等于归属排他）及唯一性、目标有效下的精确关系，第 6 节是 `RequestIntegrity ⇔ LinearSound` 及前提极小性，第 9 节是多重集与消息身份，第 10 节是不要 `WellAnchored` 时的三分解与无条件统一的边界，第 11 节是 IP-IV 总结与信息损失表。

<!-- entry guide-paths 5000 -->
10. [`ip-v10.md`](ip-v10.md)：IP 在主线 H2/H3→H1 联合执行上的实例化；第 2 节是主线对象审计，第 3 节是通用桥接与复合归属，第 4 节是两个实例定理，第 5、6 节是计数、不复用与单一见证，第 9 节是三个层次与内容策略的确切范围（不是完整 HTTP 语义），第 10 节是假设审计。

<!-- entry guide-paths 5100 -->
11. [`ip-v11.md`](ip-v11.md)：HTTP 字段语义与授权策略审计；第 2 节是 `request`、`Preserve`、`HopSpec` 等对象的表达范围，第 4 节是 `Preserve k` 作为投影观察者之交（目标 A）及它看不到的分量，第 7 节是三个规约的 `AFixes` 判定，第 8 节是具体 nginx 组合策略下的最终保证与成帧缺口，第 9 节是共享见证下的联合字段保证（目标 B），第 10 节是语义覆盖表，第 11 节是假设审计与 IP-VI 开放项。

<!-- entry guide-paths 5200 -->
12. [`ip-v12.md`](ip-v12.md)：精确组合与联合执行统一；第 2 节是 `chain_spec`、`chain_conforms`、`ChainIntegrity3` 与多跳组合定理的依赖审计，第 3 节是单跳、组合规约、精确组合、联合执行四种保证的成帧对照，第 4、5 节是精确组合 `XEConf` 及其对 `chain_spec` 的保守性与严格性（含精度说明），第 6 节是成帧不变量的已证与未决，第 7 节是 H2/H3 联合执行上加强的字段保证，第 8 节是各类保证的关系，第 9 节是统一定理与带定理名的结构图，第 10 节是证明范围、假设审计与闭合评估。

<!-- entry theorems-lines 1100 -->

## 9. 意图保持 IP（IP01–IP120）

除桥接文件 `IPBridge`、`IPAuthBridge`、`IPSDBridge`、`IPInstance7`、`IPMultiBridge`、`IPInstance8`、`IPLinearBridge`、`IPInstance9`、`IPH23Bridge`、`IPH23Instance`、`IPFieldObs`、`IPFieldAudit`、`IPFieldChain`、`IPXComp`、`IPXJoint`、`IPXUnify` 外不依赖任何 HTTP 定义；桥接文件只导入 SD 与主线的定义，不修改它们。详见 [`ip-v1.md`](ip-v1.md)（IP01–IP10）、[`ip-v2.md`](ip-v2.md)（IP11–IP20）、[`ip-v3.md`](ip-v3.md)（IP21–IP30）、[`ip-v4.md`](ip-v4.md)（IP31–IP40）、[`ip-v5.md`](ip-v5.md)（IP41–IP50）、[`ip-v6.md`](ip-v6.md)（IP51–IP60）、[`ip-v7.md`](ip-v7.md)（IP61–IP70）、[`ip-v8.md`](ip-v8.md)（IP71–IP80）、[`ip-v9.md`](ip-v9.md)（IP81–IP90）、[`ip-v10.md`](ip-v10.md)（IP91–IP100）、[`ip-v11.md`](ip-v11.md)（IP101–IP110）与 [`ip-v12.md`](ip-v12.md)（IP111–IP120）。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPIntent.ieq_refl`、`IPIntent.ieq_sym`、`IPIntent.ieq_trans` | 意图等价是等价关系（对称、传递允许跨消息空间） | — |
| `IPIntent.ieq_lift` | 意图等价 ⇔ 两边每个意图在另一边有观察者等价的意图 | 观察者是等价关系 |
| `IPPreserve.ip_exact_iff` | 精确保持 ⇔ 可靠 ∧ 完备 | — |
| `IPPreserve.ipf_exact_graph`、`IPPreserve.ipp_exact_graph` | 函数、部分函数版本就是关系版本在函数图上 | — |
| `IPPreserve.ip_empty`、`IPPreserve.sound_into_junk`、`IPPreserve.complete_into_all` | 拒绝一切、输出无意义、输出意味一切时，相应保证空真地成立 | — |
| `IPPreserve.ipaccept_witness`、`IPPreserve.ipaccept_reject_all` | 「接受并保持」在非空定义域上给出实际相关的意图对；全拒绝不满足它 | 定义域非空 |
| `IPPreserve.ip_id_exact`、`IPPreserve.ipaccept_id` | 恒等转换保持意图；在 D 上接受并保持 ⇔ D 中消息都有意义 | — |
| `IPCompose.ip_exact_comp`、`IPCompose.ip_sound_comp`、`IPCompose.ip_complete_comp` | 三种保证在顺序组合下保持 | 同一中间解释 |
| `IPCompose.ip_exact_comp_agree_iff`、`IPCompose.ip_exact_comp_needs_agree` | 中间读法不一时，整体精确 ⇔ 两种读法在中间消息上等价；否则每段正确而整体不正确 | 两段各自精确 |
| `IPCompose.ipaccept_comp` | 接受并保持在组合下保持 | 值域落在下一段的定义域 |
| `IPRefine.ip_exact_finer`、`IPRefine.finer_converse_fails` | 细观察者的保持推出粗观察者的保持，反之不成立 | 观察者精化 |
| `IPRefine.finer_iff_ip` | 观察者精化序 ⇔ 保持序 | 规范解释 |
| `IPRefine.meet_ieq_unamb`、`IPRefine.meet_not_ieq` | 对两个观察者分别保持推出对其交保持；非确定解释下不成立 | 解释无歧义 |
| `IPRefine.degenerate_iff` | 观察者使所有转换都精确 ⇔ 它关联所有意图 | 规范解释 |
| `IPRelate.norm_ip_iff`、`IPRelate.norm_char` | 规范化函数保持意图 ⇔ 解释在规范化下不变；加上规范性时规范化相等 ⇔ 意图等价 | `NormInv`、`Canonical` |
| `IPRelate.normeq_not_ieq`、`IPRelate.ieq_not_normeq`、`IPRelate.field_not_factor` | 规范化相等、意图等价、字段视图相等之间缺少条件时互不蕴含 | — |
| `IPBridge.preserve_ieq` | `Preserve k` 是规范解释下的意图等价 | — |
| `IPBridge.norm_sem_incomparable`、`IPBridge.norm_sem_ip_split` | 规范化与字段语义观察者互不精化，各有只对一方保持的转换 | — |
| `IPBridge.epol_sound`、`IPBridge.epol_exact`、`IPBridge.epol_not_exact` | `EPol` 是 IP 可靠性；解码确定时是精确保持，有歧义时不是 | 解码确定到 `Preserve k` |
| `IPBridge.csi_decompose`、`IPBridge.csi_preserve_exact`、`IPBridge.csi_epol_sound` | `CommitSemIntegrity` = 边界部分 ∧ 诱导转换的 IP 内容保持 | — |
| `IPBridge.csi_not_relational` | 边界部分不是诱导转换关系的性质，所以 `CommitSemIntegrity` 不是 IP 实例 | — |
| `IPBridge.corruption_ip` | SD 的严格包含反例：边界完整，IP 精确保持失败 | — |
| `IPInstance.ip_nonvacuous` | 每个核心定义在跨协议小模型上都有成立与不成立的实例 | — |

IP-II（IP11–IP20，观察者组合与语义关联），详见 [`ip-v2.md`](ip-v2.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPJoint.jeq_meet`、`IPJoint.jeq_comp` | 联合观察相等 ⇔ 交观察者下意图等价；联合保持推出逐项保持 | — |
| `IPJoint.indep_loss` | 两个独立且非平凡的观察者下，存在逐项等价而联合不等价的消息 | 独立、非平凡 |
| `IPRect.jrect_iff`、`IPRect.rect_maximal` | 矩形 ⇔ 联合观察等于投影之积；矩形类是投影决定联合观察的极大类 | 独立（极大性） |
| `IPRect.rect_lift`、`IPRect.rect_in_sound`、`IPRect.one_rect_not_exact` | 两侧矩形：逐项 ⇒ 联合；单侧矩形只得一个方向的包含 | — |
| `IPRect.unamb_l_lift`、`IPRect.thin_l_lift` | 单侧无歧义、单侧细即可提升 | — |
| `IPLift.lifts_iff`、`IPLift.lift_iff_thin`、`IPLift.lifts_needs_indep` | 输入对所有目标都能提升 ⇔ 输入是细的；独立性不能去掉 | 独立、可判定 |
| `IPLift.strict_chain`、`IPLift.jpair_strict` | 无歧义 ⊊ 交无歧义 ⊊ 细 ⊊ 矩形；成对条件链的严格性 | — |
| `IPFamily.frect_lift`、`IPFamily.parity_not_joint` | 族矩形下逐项 ⇒ 族联合；三个字段时两两（联合）保持不推出整体保持 | 族非空 |
| `IPInstance2.rel_det_iff`、`IPInstance2.ip2_nonvacuous` | 关系被投影唯一决定 ⇔ 细；IP-II 各定义的非空实例 | 相等可判定 |

IP-II-B（IP21–IP30，有限观察者族的完整刻画），详见 [`ip-v3.md`](ip-v3.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPFLift.fthin_flifts` | 任意两个不同位置都 `JThin` ⇒ 族提升 | 族非空 |
| `IPFLift.flifts_thin` | 族提升 ⇒ 任意两个不同位置都 `JThin` | 整体独立、可判定 |
| `IPFLift.flifts_iff`、`IPFLift.flifts_iff_one`、`IPFLift.flifts_iff_lifts` | 族提升 ⇔ 两两细 ⇔ 存在一个维度其余都无歧义 ⇔ 两两二元提升 | 族非空、整体独立、可判定；存在形式另需歧义可判定 |
| `IPFLift.fone_fthin`、`IPFLift.fthin_fone`、`IPFLift.notwo_fthin` | 「至多一个维度有歧义」三种形式之间的蕴含 | 分别：无、歧义可判定、等价关系可判定 |
| `IPFLift.findep_pindep`、`IPFDep.findep_iff_split` | 整体独立 ⇒ 两两独立；整体独立 = 每个位置与其余之交独立 | — |
| `IPFLift.flifts_two`、`IPFLift.lifts_iff_via_family` | 二元退化与 IP18 一致 | — |
| `IPFLift.flifts_nil` | 空族提升 ⇔ 意图空间为空 | — |
| `IPFDep.xor_boundary`、`IPFDep.dup_boundary` | 两两独立不足以得到必要性；重复成员提升而不两两细 | — |
| `IPInstance3.parity_not_fthin`、`IPInstance3.ip3_nonvacuous` | 奇偶消息不两两细；IP-II-B 各定义的非空实例 | — |

IP-III-A（IP31–IP40，非对称提升与相对矩形闭包），详见 [`ip-v4.md`](ip-v4.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPRelRect.fsound_relrect_iff`、`IPRelRect.fsound_v_iff` | 逐项可靠对所有输出提升为联合可靠 ⇔ 输入相对矩形（可带可实现性约束 V） | — |
| `IPAsym.fsound_lifts_iff`、`IPAsym.fsound_two` | 可靠性提升 ⇔ 族矩形；二元时 ⇔ `JRect` | 族非空、整体独立（不需可判定） |
| `IPRelRect.relrect_frect_iff`、`IPRelRect.fthin_frect`、`IPRelRect.flifts_sound` | 独立时相对闭包 = 绝对闭包；细 ⇒ 矩形；精确提升 ⇒ 可靠提升 | 族非空、整体独立；后两者无 |
| `IPDual.fcomplete_into_iff`、`IPDual.fcomplete_lifts_iff`、`IPDual.fcomplete_degenerate_iff` | 目标侧完备 ⇔ 输出相对矩形；源侧完备 ⇔ 无逃逸，独立族上只剩无意义消息 | 无；可判定；整体独立、可判定、两个非平凡位置 |
| `IPDual.flifts_sound_completeeq`、`IPAsym.fsound_complete_flifts` | 精确提升 ⇔ 可靠提升 ∧ 完备一半；可靠 ∧ 完备提升 ⇒ 精确提升，反之不成立 | — |
| `IPInstance4.strict_asym`、`IPInstance4.asym_table`、`IPInstance4.ip4_nonvacuous` | 严格包含（XOR、重复成员、空解释、奇偶）、总表、非空实例 | — |

IP-III-B（IP41–IP50，授权改写与语义关联），详见 [`ip-v5.md`](ip-v5.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPSat.relrect_sat_iff`、`IPSat.fsound_sat_iff` | 相对闭包与可靠性提升只依赖约束 V 在联合观察者下的饱和（更正 ip-v4 第 13 节） | — |
| `IPAuth.asound_oeq`、`IPAuth.aexact_oeq`、`IPAuth.asound_isub_char` | A 为观察者等价时授权可靠 = 输出 ⊆ 输入，授权精确 = `IEq`；处处一致当且仅当 A 就是该等价 | — |
| `IPAuth.isub_of_asound`、`IPAuth.ieq_of_aexact`、`IPAuth.afixes_iff` | A 只改变受保护维度以外时：授权可靠 ⇒ 受保护维度可靠，授权精确 ⇒ 精确；假设一致地不可减弱 | A 固定 P |
| `IPAuthJoint.field_corr_loss`、`IPAuthJoint.fauth_lifts_iff` | 逐字段授权不推出联合授权（对角 → 反对角）；对一切相容逐字段授权提升 ⇔ 输入族矩形 | 族非空（不需独立、可判定） |
| `IPAuthComp.asound_comp`、`IPAuthComp.atrans_iff` | 分段授权 ⇒ 关系复合授权；单一策略封闭 ⇔ 传递 | — |
| `IPAuthBridge.conforms_apres`、`IPAuthBridge.seq_not_chain`、`IPAuthBridge.econf_asound`、`IPAuthBridge.econf_not_split` | `Conforms` = 保留字段等价 ∧ 授权可靠；`seq` 严格弱于两跳链；`EConf` = 单见证授权可靠 | — |
| `IPInstance5.ip5_nonvacuous`、`IPInstance5.taexact_duplicates`、`IPInstance5.taexact_merges` | 非空实例；授权精确的关系可以一对多、多对一（更正（IP-IV-A）：这是关系中的可能输出，不是一次执行实际产生两条输出；执行层面见 `IPSeqAuth.seq_duplicates`） | — |

IP-IV-A（IP51–IP60，多消息意图与消息身份），详见 [`ip-v6.md`](ip-v6.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPSeq.content_not_occ`、`IPSeq.semat_blind` | 出现位置的同一不是内容的同一；内容相同的位置对任何解释不可区分 | — |
| `IPSeq.indep_exists`、`IPSeq.indep_unique`、`IPSeq.indep_excl`、`IPSeq.indep_cover` | 来源存在、唯一、排他、覆盖互相独立 | — |
| `IPSeq.origin_le`、`IPSeq.cover_le`、`IPSeq.origin_count_eq` | 存在 ∧ 排他 ⇒ m ≤ n（不需唯一性）；覆盖 ∧ 唯一 ⇒ n ≤ m；四者 ⇒ m = n；构造性鸽巢 | 归属在界内 |
| `IPSeqCount.bij_funs`、`IPSeqCount.funs_bij` | 四个来源性质 ⇔ 位置之间一对互逆的有界函数 | — |
| `IPSeqOrder.idpres_diag`、`IPSeqOrder.swap_same_content`、`IPSeqOrder.same_content_dupdrop` | 双射 ∧ 保序 ⇒ 归属是恒等；内容序列相等与身份保持互不蕴含 | — |
| `IPSeqAuth.seq_duplicates`、`IPSeqAuth.count_not_auth`、`IPSeqAuth.sep_not_shared`、`IPSeqAuth.srcauth_unique_iff` | 一次执行上内容授权与数量互不蕴含；分离见证不给出共享见证（恒等双射上也不）；有唯一性时共享见证 = 存在 ∧ 每个归属对授权 | — |
| `IPSeqBridge.taexact_induced`、`IPSeqBridge.count_not_relational`、`IPSeqBridge.idpres_not_relational`、`IPSeqBridge.seqcsi_decompose` | 诱导关系上的 `TAExact` = 沿归属的授权精确内容；数量、双射、身份不能由诱导关系表达；`CommitSemIntegrity` 形状 = 存在 ∧ 唯一 ∧ 逐对 | P 外延不变 |
| `IPInstance6.dup_realised`、`IPInstance6.ip6_nonvacuous` | IP50 关系的执行实现；非空实例 | — |

IP-IV-B（IP61–IP70，SD 边界定义与多消息 IP 的形式对应），详见 [`ip-v7.md`](ip-v7.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPOrigin3.o3unique_iff`、`IPOrigin3.proj_loses`、`IPOrigin3.o3unique_not_proj`、`IPInstance7.proj_loss_sd` | SD 的双重唯一 ⇔ 投影唯一 ∧ 写方唯一；投影丢失写方唯一性（两个写方标识指向同一来源），且不能由投影的任何性质表达 | P 外延不变 |
| `IPSDBridge.wa_o3unique`、`IPSDBridge.wa_lossless` | `WellAnchored` 下两种唯一性自动成立，投影无损 | `WellAnchored` |
| `IPSDBridge.e2e_origin_iff`、`IPSDBridge.oexists_e2e`、`IPSDBridge.e2e_unique_si` | `E2EOrigin` 是存在与源锚定的共享见证形式；`OExists` ⇒ `E2EOrigin` 需要 `HopSI H0` 与源有效 | 见 ip-v7 第 5 节 |
| `IPSDBridge.e2e_exclusive_iff` | `E2EExclusive` ⇔ 投影的 `OExcl` | 无 |
| `IPSDBridge.csi_seqcsi_plus` | `CommitSemIntegrity Pol` ⇔ `SeqCSI⁺ Pol`（存在、双重唯一、源有效、内容存在、沿归属的策略） | 无 |
| `IPSDBridge.ri_ternary`、`IPSDBridge.ri_binary`、`IPSDBridge.ri_lists` | `RequestIntegrity` ⇔ `Exclusive` ∧ `SeqRI`；`WellAnchored` 下 ⇔ `AttrWF ∧ OExists ∧ OUnique ∧ OExcl ∧ PairsIn`（`OUnique` 可推出） | `WellAnchored`、长度 |
| `IPSDBridge.ri_identity`、`IPSeqIntent.idsound_mono`、`IPSeqIntent.seqsem_inj` | `RequestIntegrity` ⇔ 带身份意图上的授权可靠性 ∧ 归属是部分单射；唯一与排他不是包含意义下的保持性质 | 同上、一种内容类型 |
| `IPInstance7.ri_not_attributional`、`IPInstance7.hx_lossless_not_ri`、`IPInstance7.ri_not_cover`、`IPInstance7.ri_not_order` | `Exclusive` 在三元归属层不可表达；`RequestIntegrity` 不要求覆盖与顺序 | P 外延不变 |

IP-IV-C（IP71–IP80，多跳归属与精确组合），详见 [`ip-v8.md`](ip-v8.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPAttrComp.acomp_assoc`、`IPAttrComp.acomp_id_wf`、`IPAttrComp.acomp_id_needs_wf` | 二元归属复合结合；`rdiag` 只在有界位置上是恒等 | `AttrWF` |
| `IPAttrComp.acomp_unique`、`IPAttrComp.acomp_excl`、`IPAttrComp.acomp_order`、`IPAttrComp.acomp_exists`、`IPAttrComp.acomp_exists_needs_bound` | 唯一、排他、保序无条件封闭；存在需要第二段只读第一段产生的中间位置 | 中间界 |
| `IPPathN.pathunique_segs`、`IPPathN.path_loses`、`IPPathN.pathunique_not_e3`、`IPInstance8.mid_writer_loss` | 逐段双重唯一 ⇒ 完整路径唯一；端到端三元归属唯一时中间写方仍可丢失，且不可表达 | P 外延不变 |
| `IPMultiBridge.e2e3_e3`、`IPMultiBridge.e2ep_acompN`、`IPMultiBridge.e2e3_srcN`、`IPMultiBridge.e2e_origin_r_iff`、`IPMultiBridge.e2e_exclusive_r_iff` | `SDTransMulti.Path` 恰是 IP 多跳路径，投影恰是 n 重复合；`OwnerFaithful` 下等于 `srcN`；`E2EOriginR`、`E2EExclusiveR` 恰是复合归属的共享见证存在与排他 | `OwnerFaithful`（仅 `srcN`） |
| `IPSeqRIComp.seqri_acomp`、`IPSeqRIComp.seqri_acomp_needs_agree`、`IPSeqRIComp.seqri_N` | 逐段 `SeqRI` 组合为复合策略上的 `SeqRI`；中间读法不一致时不组合 | 共享中间内容映射与计数 |
| `IPMultiBridge.chain_ri`、`IPInstance8.toy_chain_ri` | 逐跳 `RequestIntegrity` ⇒ SD 关于 `srcN n` 的端到端 `RequestIntegrity`；非空 | `OwnerFaithful` |
| `IPMultiBridge.level2_not_level3`、`IPMultiBridge.seq_not_level2`、`IPMultiBridge.seq_level2_fixed` | 实际中间消息作见证 ⊊ 存在中间消息 ⊊ `Conforms (seq P Q)`；后两者在授权固定保留字段时相等 | `AFixes`（充分不必要） |
| `IPSeqRIComp.listri_not_local`、`IPAttrComp.acomp_not_reflect`、`IPMultiBridge.e2e_not_local_ip` | 端到端完整性不给出逐跳完整性 | — |

IP-IV-D（IP81–IP90，资源敏感的意图保持与统一表达），详见 [`ip-v9.md`](ip-v9.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPLinear.idlsound_linear`、`IPLinear.linear_idsound`、`IPLinear.linear_le` | 单射见证的带身份意图授权可靠 ⇔ `LinearSound`；它推出普通可靠与输出数 ≤ 输入数 | 同一内容类型（仅意图形式） |
| `IPLinear.excl_linear`、`IPLinear.linear_trap`、`IPLinear.linear_unique_iff`、`IPLinear.linear_needs_dstin`、`IPLinear.linear_sub_iff` | `OExcl ∧ IdASound ⇒ LinearSound`；反向不成立（存在匹配但归属不排他）；唯一与目标有效下等价；一般地 ⇔ 存在部分单射子归属 | `OUnique`、`DstIn` |
| `IPLinearBridge.ri_linear`、`IPInstance9.ri_linear_needs_wa`、`IPInstance9.ri_trap_sd` | `RequestIntegrity` ⇔ `LinearSound Pol X Y OriginP`；`WellAnchored` 与两个长度各不可去 | `WellAnchored`、长度 |
| `IPLinearBridge.ri_linear_general`、`IPLinearBridge.ri_resource`、`IPLinearBridge.exclusive_amatch`、`IPInstance9.ri_not_linear3` | 不要 `WellAnchored`：⇔ `Exclusive ∧ O3Unique ∧ LinearSound`，`Exclusive` ⇔ 锚点单射分配；三元归属上的资源性质不够 | 长度 |
| `IPLinear.linear_exact_iff`、`IPLinear.exact_unique_iff`、`IPLinear.exact_idpres` | 精确 ⇔ 可靠 ∧ 长度相等；唯一性下 ⇔ `Bij ∧ PairsIn`，保序时 ⇔ `IdPres ∧ PairsIn` | `OUnique`、`AttrWF` |
| `IPLinearComp.linear_acomp`、`IPLinearComp.linear_acomp_needs_agree`、`IPLinearComp.linear_not_reflect`、`IPLinearComp.linear_N` | 线性可靠沿共享中间列表无条件组合；中间不一致时不组合；逆命题不成立 | 共享中间列表 |
| `IPMultiset.linear_msub`、`IPMultiset.msub_iff`、`IPMultiset.perm_exact`、`IPMultiset.msub_not_identity` | 多重集包含 = 忘掉归属的线性可靠；置换 = 全关系上的精确；多重集不表达身份 | 内容可判定相等（计数） |

IP-V-A（IP91–IP100，H2/H3→H1 联合执行实例化），详见 [`ip-v10.md`](ip-v10.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPH23Bridge.ri_lsound`、`IPH23Bridge.cilin_sound`、`IPH23Instance.lsound_needs_ly`、`IPH23Instance.lsound_needs_rep` | `RequestIntegrity`（`ChainIntegrity3`）⇒ 实际归属上的 `LinearSound`；两个条件各不可去 | 源内容是 `X` 的条目、`length Y ≤ length (hr Hn)`；不需 `WellAnchored` |
| `IPH23Bridge.cilin_iff`、`IPH23Bridge.originp_chain2` | `ChainIntegrity3` ⇔ 三跳边界 ∧ `LinearSound` ∧ 迹性质；复合来源映射的归属 = 两段实际归属的关系复合 | `WellAnchored`、长度；`OwnerFaithful` |
| `IPH23Bridge.h2lin_sound`、`IPH23Bridge.h3lin_sound` | 主线每个可达 H2/H3→H1 联合执行：`LinearSound (EConf Dec (chain_spec …)) log (s_got K) (OriginP B2 s)`，含上两行 | 主线定理的全部前提 |
| `IPH23Bridge.h2lin_count`、`IPH23Bridge.h2lin_excl`、`IPH23Bridge.h2lin_witness`（及 `h3lin_*`） | 最终提交数 ≤ 源日志条数；来源排他且唯一，匹配被迫等于实际来源；来源、条目、解码、授权同位且唯一 | 同上 |
| `IPH23Instance.h2lin_nonempty`、`IPH23Instance.h3lin_nonempty` | SD140 的两个具体执行上两条后端提交匹配到两个不同源条目 | 无 |

IP-V-B（IP101–IP110，HTTP 字段语义与授权策略审计），详见 [`ip-v11.md`](ip-v11.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPFieldObs.fobs_preserve_split`、`IPFieldObs.fobs_preserve_iff`、`IPFieldObs.fobs_same` | `Preserve k` ⇔ 方法、目标、正文与每个 `k nm = true` 名字的规范化值观察者一致（接近定义） | 无 |
| `IPFieldObs.fobs_finite_meets`、`IPFieldObs.fobs_not_finite`、`IPFieldObs.fobs_upper_degenerate` | 保留名字有限时是有限族；`kall` 不是任何有限族；大写名字的观察者是全关系 | 有限支撑 |
| `IPFieldObs.fobs_blind_version`、`IPFieldObs.fobs_blind_trailers`、`IPFieldObs.fobs_blind_order`、`IPFieldObs.fobs_blind_case`、`IPFieldObs.fobs_blind_ows`、`IPFieldObs.fobs_lines_seen` | `Preserve kall` 不看版本、尾部、跨名顺序、名字大小写、OWS；区分单行列表与多行 | 无 |
| `IPFieldObs.fobs_sim_ker`、`IPFieldObs.fobs_sim_finer`、`IPFieldObs.fobs_sim_strict` | `req_sim` = `sview` 的核，严格细于 `obs_O kall` | 无 |
| `IPFieldAudit.ngxa_guar`、`IPFieldAudit.ngxa_hidden_split`、`IPFieldAudit.ngxa_cl_consistent`、`IPFieldAudit.ngxa_auth_input` | `ngx_spec` 逐项保证；隐藏名字 = 移除 ∪ 重新生成；单跳成帧与正文一致；授权只读输入正文长度 | 无 |
| `IPFieldAudit.ngxa_not_fixes`、`IPFieldAudit.mida_fixes`、`IPFieldAudit.mida_not_raw`、`IPFieldAudit.sima_fixes`、`IPFieldAudit.sima_not_raw`、`IPFieldAudit.chain_not_fixes` | `AFixes`：`sim_spec`、`mid_spec` 在规范化层成立、原始层不成立；`ngx_spec`、`chain_spec` 不成立 | 无 |
| `IPFieldAudit.ngxa_conf_final`、`IPFieldAudit.ngxa_final`、`IPFieldAudit.ngxa_needs_p2`、`IPFieldAudit.ngxa_needs_p3` | 具体组合策略：`obs_O ngx_kept` ∧ `NgxFinal`；两个下游规约不可替换 | `P2 = ngx_spec hostv'`、`P3s = sim_spec` |
| `IPFieldAudit.ngxa_framing_gap` | 组合策略允许 `content-length: 2` 而最终正文为空 | 无（具体见证） |
| `IPFieldChain.fsem_h2`、`IPFieldChain.fsem_h3`、`IPFieldChain.fsem_h2_gen`、`IPFieldChain.fsem_h3_gen` | 同一来源位置、源条目、唯一解码请求上的方法、目标、正文、字段保持与授权改写 | 主线全部前提 |
| `IPFieldChain.fsem_h2_nonempty`、`IPFieldChain.fsem_h3_nonempty` | SD140 两个具体执行上两条后端提交满足全部结论，来源不同 | 无 |

IP-VI-A（IP111–IP120，精确组合与联合执行统一），详见 [`ip-v12.md`](ip-v12.md)：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPXComp.xc_chain_spec_eq`、`IPXComp.xc_model_conforms`、`IPXComp.xc_chain_conforms_factor` | `chain_spec` 是 `seq` 的左折叠；`chain_conforms` 的前提给出逐跳形式 `XEConf`，`chain_conforms` = 它 + 抽象 | `chain_conforms` 的前提 |
| `IPXComp.xc_list_sound`、`IPXComp.xc_chain_sound`、`IPXComp.xeconf_econf`、`IPXComp.xc_strict` | 精确组合（逐跳 `Conforms` 的关系复合）⇒ `Conforms (chain_spec …)`，反向不成立（成帧缺口对） | 无 |
| `IPXComp.xc_via`、`IPXComp.xc_pinf`、`IPXComp.xc_via_seq` | 以实际中间内容为见证（`PairsInVia`）⇒ 精确组合 ⇒ 组合规约 | 中间内容存在 |
| `IPXComp.frm_ngx`、`IPXComp.frm_preserve`、`IPXComp.frm_xc`、`IPXComp.frm_xc_ngx`、`IPXComp.frm_chain_gap`、`IPXComp.ipu_levels` | 成帧与最终正文一致：单跳与精确组合成立，组合规约不成立 | `P2` 建立或保留、`P3` 保留两个成帧名字（具体组合自动满足） |
| `IPXComp.frm_needs_p2`、`IPXComp.frm_needs_p3` | `frm_xc` 的两个前提不可去掉 | 无（具体见证） |
| `IPXJoint.xj_h2_chain`、`IPXJoint.xj_h3_chain`、`IPXJoint.xj_h2_sound`、`IPXJoint.xj_h3_sound` | 主线联合执行在逐字相同的前提下满足精确策略的 `ChainIntegrity3`；同一见证上 `LinearSound`、唯一来源与解码 | 主线全部前提 |
| `IPXJoint.fsx_h2`、`IPXJoint.fsx_h3`、`IPXJoint.fsx_h2_gen`、`IPXJoint.fsx_h3_gen` | `fsem_h2`/`fsem_h3` 加上同一见证上的精确组合与成帧一致性 | 同 `fsem_h2`/`fsem_h3`（一般规约另需成帧名字前提） |
| `IPXUnify.ipu_pol_chain`、`IPXUnify.ipu_pol_strict`、`IPXUnify.ipu_lsound_chain`、`IPXUnify.ipu_local_e2e` | 精确授权 ⊊ 抽象授权 ⊆ 保持集合上的意图保持；`LinearSound` 对策略单调；端到端与逐跳完整性互不蕴含 | 无 |
| `IPXUnify.ipu_h2`、`IPXUnify.ipu_h3` | 统一定理：逐跳边界完整性、请求完整性、两种策略的 `ChainIntegrity3` 与 `LinearSound`、复合归属、共享见证上的字段语义与成帧 | 主线全部前提，具体规约 |
| `IPXUnify.ipu_h2_nonempty`、`IPXUnify.ipu_h3_nonempty`、`IPXComp.xc_witness` | SD140 两个具体执行上两条后端提交满足全部结论，来源不同；精确组合的具体成员 | 无 |

IP-VI-B（总结与冻结，无新定理）：**IP v1.0 — Frozen**。核心结论、定理地图、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)；54 个 `theories/IP*.v` 与 1139 条结论按字节哈希冻结在 [`ip-v1-freeze.txt`](ip-v1-freeze.txt)，由 `scripts/check-ip.sh`（调用 `scripts/ip-freeze.py`）检查。总结中的核心结论：

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IPLinearBridge.ri_linear` | 请求完整性 ⇔ 实际归属上的资源敏感意图保持 `LinearSound`（协议无关、携带消息身份、允许授权改写、来源至多使用一次） | `WellAnchored`、两端内容列表长度等于读方报文数 |
| `IPLinearBridge.ri_linear_general`、`IPInstance9.ri_not_linear3` | 不要 `WellAnchored` 时还需 `Exclusive` 与双重唯一，后者不是资源性质 | 两个长度等式 |

---
