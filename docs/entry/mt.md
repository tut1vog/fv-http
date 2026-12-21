<!-- 元理论 MT：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-main 1170 -->
- **元理论（MT）。** 研究 README 中的终极命题：是否存在可表达的 Profile 空间、可靠且完备的走私定义，使任意有限 Profile 组合的安全性可被有效判定。MT-I（[`docs/mt-v1.md`](mt-v1.md)）把命题写成 Rocq 定义 `MTCentral.CentralQuestion`：研究域 `MTUniverse.Universe`（实现、环境、组合上下文、执行轨迹、共同观察、独立标准）先于候选对象固定，基础文件不引用任何候选定义（`scripts/mt-indep.py`）；Profile 空间与实现各有轨迹类型，只在共同观察中相遇；`MTContext.SecRel` 是在一切合法上下文中保持观察集合的统一关系，严格强于单体等价（`MTContext.mono_not_ctx`），单向包含不升级为等价（`MTContext.over_not_under`）；`MTExpressiveness.Expressive`、`MTAdequacy.Adequate`（可达观察上的可靠与完备）、`MTDecision.Decidable`（有效表示上的判定过程）分别定义，逻辑、有效、有界与有限轨迹的可判定性分开。命题可以分解与重组（`MTCentral.central_decompose`），可表达性与充分性推出实现组合的安全等于对应 Profile 组合的 SD 安全（`MTCentral.central_system`），再加有效转换与判定过程得到实现级判定（`MTCentral.impl_decision`）。研究域自身加 oracle 定义总满足可表达性与充分性（`MTCentral.id_expressive_adequate`），所以命题的实质在可判定性与两条构造约束（SD 独立于标准写出、Profile 空间有有效表示）；复审后的更正见下一条。七种退化情况各有见证（`MTNonVacuity.nv1_expressive` 至 `MTNonVacuity.nv7_central`），研究域层面的标准非平凡性一次排除前五种（`MTNonVacuity.nontrivial_excludes`）。一个合成实例（研究域无限，每个输入只有一条执行）满足全部三个性质且标准非平凡（`MTToy.toy_central`、`MTToy.toy_nontrivial`）。SD v1.0 接入为安全定义：相对 DA 的 `DToken` 充分性无条件成立（`MTBridge.sd_v10_dtoken_adequate`），相对 `DAuth` 需要可达性条件 `PairCover` 且不可去掉（`MTBridge.sd_v10_dauth_adequate`、`MTBridge.dauth_cover_needed`），相对文献读法的完备方向需要排中律（`MTBridge.sd_v10_readings_complete`）；P3 的 `ObsLe` 是单向包含层（`MTBridge.p3_obsle_over`、`MTBridge.p3_obsle_not_under`）。终极命题在 HTTP 研究域上没有证明；Profile v3、SD v1.0 的 13 项证明义务及现状列在 MT10。

<!-- entry results-main 1171 -->
- **元理论 MT-II-A 与复审修正。** [`docs/mt-v2.md`](mt-v2.md)。把判决放进代码类型（依赖对）后，`CentralQuestion U` 恰好等价于「每个合法实现组合安全或不安全」（`MTSemanticStrength.cq_iff_logical`），排中律推出它对一切研究域成立，反之亦然（`MTSemanticStrength.lem_central`、`MTSemanticStrength.central_all_iff_lem`）：语义命题没有计算内容。有效命题 `MTEffective.EffectiveCQ` 固定原始输入的一阶表示、`list nat` 上的 Profile 代码、转换与判定过程，推出语义命题（`MTEffective.effective_semantic`），并直接给出 Σ 类型的原始输入判定器（`MTEffective.effective_raw_decider`）；对谓词研究域 `MTEffective.unat`，语义命题是逐点排中律，有效命题是布尔判定器。合成实例有可运行的有效实例（`MTToyEffective.toy_effective_cq`）。可表达性分三层（`MTExpressiveness.effective_functional`、`MTExpressiveness.functional_expressive`）。MT11–MT20：实现与 Profile 的单槽上下文等价提升到多槽（`MTEquivalence.ice_lift`），安全关系可按两侧等价饱和（`MTEquivalence.saturate_secrel`）；全的安全关系把不同实现类送到不同 Profile 类（`MTCharacterization.class_separation`），每类一个代表就够（`MTCharacterization.expressive_from_reps`），合成表示定理 `MTRepresentation.representation`；逐点等价推不出可表达（`MTCharacterization.pointwise_not_global`），安全关系族有向时可以（`MTCharacterization.directed_expressive`）；有限类数界是必要不充分条件（`MTMinimal.class_bound`、`MTMinimal.count_not_sufficient`）；粗化观测保持可表达，细化可破坏它（`MTMinimal.coarsen_secrel`、`MTRepresentation.refinement_tradeoff`）。

<!-- entry results-main 1172 -->
- **元理论 MT-II-B：第一个 HTTP 研究域。** [`docs/mt-v3.md`](mt-v3.md)。有效终极命题恰好是原始输入上的有效可判定性（`MTEffective.effective_iff_raw`），所以项目的目标改写为固定候选的 `MTEffective.EffectiveCQFor`。类区分、等价保持与商对应分开（`MTCharacterization.quot_corr`、反例 `MTCharacterization.eqpres_needs_onto`）。HTTP/1.1 后端研究域 `MTHttp.H1`（组件单独或位于 nginx 参考前端之后，端口事件观察）与 Profile v3 后端空间 `MTHttp.P3B`：模拟关系在两种上下文中都是 `CompOver`（`MTHttp.simto_over`）；HAProxy 分阶段连接模型被 `BStep hap_full_mr` 模拟，观察包含、安全迁移与 P3 有序观察包含连成一条机器证明（`MTHttpHap.hap_over`、`MTHttpHap.hap_safe`、`MTHttpHap.hap_p3`）；不可观察的 stage 调用对一切上下文不可见（`MTHttp.stutter_ice`）；整个研究域上 Total 不成立（`MTHttp.h1_not_total`）。精确可表达性还缺前端上下文的反向对应与有限轨迹组合性。

<!-- entry results-proved 1280 -->
- MT01–MT10（MT-I）：研究域与合法组合、非空性与标准非平凡性；实现与 Profile 的双层语义；三层观察与 α 的信息来源；Over、Under、Exact 三层上下文关系与安全迁移、单体与上下文等价的分离；独立标准的接口与轨迹层表示；三种强度的可表达性；可达观察上的可靠性、完备性与违反方向的逻辑原则；有效表示与四种可判定性；NV1–NV7 退化见证；终极命题的分解、系统级迁移、条件判定与有限非平凡实例；SD v1.0、DA、P3 的接入；

<!-- entry results-proved 1281 -->
- MT-F01–MT-F04、MT11–MT20（MT-II-A）：语义终极命题与逐点排中律等价；有效终极命题与 Σ 类型判定器；三层可表达性；实现与 Profile 上下文等价、商语义；可表达性的必要条件、充分条件与表示定理；逐点不推全局的反例与有向条件；组合闭包；最小表示的类数界；观测粗化与细化；

<!-- entry results-proved 1282 -->
- MT-F05–MT-F07、MT21–MT30（MT-II-B）：有效终极命题与原始可判定性的双向构造；固定候选的有效命题；类区分、等价保持与商对应；HTTP/1.1 后端研究域与 Profile v3 后端空间；两种上下文的过近似；HAProxy 分阶段模型的贯通证明；stage 调用不可见；Total 失败；单独上下文的反向条件；

<!-- entry roadmap-done 1970 -->
| 元理论 MT-I（MT01–MT10） | 完成：研究域 `Universe`（先于候选固定，基础文件不依赖候选定义）；双层语义 `ProfileSpace`；三层观察与 `SecDef`；`CompOver`、`CompUnder`、`CompExact`、`SecRel` 与单体等价的分离；独立标准、轨迹层表示与独立性审计；`Overapprox`、`Expressive`、`FunctionalExpressive`（原名 `EffExpressive`）；`SafetySound`、`SafetyComplete`、`Adequate`；`Pres`、`Decidable` 与逻辑、有界、有限轨迹可判定性；NV1–NV7；`CentralQuestion`、分解与重组、`central_system`、`impl_decision`、`central_nontrivial`；合成实例 `toy_central`；SD v1.0、DA、P3 的桥接；Profile v3、SD v1.0 的义务清单。没有修改任何冻结定义 | [`mt-v1.md`](mt-v1.md) |

<!-- entry roadmap-done 1971 -->
| 元理论 MT-II-A（MT-F01–MT-F04、MT11–MT20） | 完成：NV6b 与 `cq_iff_logical`、`lem_central`；`EffectiveCQ`、`RawRep`、`effective_semantic`、`effective_raw_decider`、`unat` 分离与可运行的合成实例；`EffectiveExpressive ⇒ FunctionalExpressive ⇒ Expressive`；`ICE`、`PCE`、`saturate_secrel`；`class_separation`、`expressive_from_reps`、`representation`；`pointwise_not_global`、`directed_expressive`；`secrel_compose`；`class_bound`、`count_not_sufficient`；`coarsen_secrel`、`refinement_tradeoff`；MT-I 文档更正 | [`mt-v2.md`](mt-v2.md) |

<!-- entry roadmap-done 1972 -->
| 元理论 MT-II-B（MT-F05–MT-F07、MT21–MT30） | 完成：`effective_to_raw`、`raw_to_effective`、`effective_iff_raw`；`EffectiveCQFor`、`effective_to_for`、`for_id_iff_raw`；`ClassSep`、`EqPres`、`QuotCorr`、`quot_corr`、`eqpres_needs_onto`；`H1`、`P3B`、`simto_over`、`h1s_overapprox`、`evidence_then_sim`；HAProxy 实例 `hap_simto`、`hap_over`、`hap_safe`、`hap_p3`、`hap_alone_read`；`stutter_ice`、`h1_not_total`、`exact_alone`；第一份 HTTP 表达能力评估 | [`mt-v3.md`](mt-v3.md) |

<!-- entry roadmap-coverage 2570 -->
| 元理论 MT-III 及以后 | 有限轨迹语义在 `PCCore.Par` 下的组合性（前端上下文的反向对应、MT27 逆命题）；HAProxy 实例的反向包含；带逐槽角色兼容的双可变组件研究域与 nginx 实现模型接入；H1 观察到 SD v1.0 载体的映射；`R_HTTP` 与 `EffectiveCQFor U_HTTP R_HTTP P3 SD_v1.0`；有向性之外的全局一致性条件；HTTP 研究域的具体选择及其与 PES 外部观察、P3 顺序观察、SD 载体的映射（MT-O1）；任意元数与拓扑的组合语义，P3 组合作为 `PExec` 的实例（MT-O2）；Exact 层的第一个 HTTP 结果或不可能性（MT-O3）；可表达性与可判定性的权衡与受限 Profile 类的可判定性分类（MT-O4，MT-IV）；比源码闭包更强的独立性形式（MT-O5）；Profile v3、SD v1.0 的 13 项义务（O-U1–O-C1） | [`mt-v1.md`](mt-v1.md) MT10、[`mt-v2.md`](mt-v2.md)、[`mt-v3.md`](mt-v3.md) 尚未解决的问题 |

<!-- entry limitations-scope 3200 -->
| MT-I | 终极命题只有定义与抽象结果，没有在 HTTP 研究域上证明或证伪；合成实例 `MTToy` 是合成模型（E1），研究域无限；组合只有统一上下文中同质组件的形式（全是实现或全是 profile），不含混合组合；SD v1.0 与 DA 标准的对应只在 SD 载体上陈述，研究域观察到载体的映射未定义；P3 只以一元上下文接入；判定过程的可计算性是元层面的解读（闭合、无公理的 Rocq 项），没有内部的可计算性理论；标准与 SD 的独立性、代码不含判决都是源码审计，不是定理 | [`mt-v1.md`](mt-v1.md) MT03、MT09、MT10 |

<!-- entry limitations-scope 3201 -->
| MT-II-A | 语义终极命题 `CentralQuestion` 与逐点排中律等价，经典元理论中平凡，没有计算内容；有效命题 `EffectiveCQ` 只有定义、谓词研究域与合成实例，HTTP 研究域上未证；「不存在判定器」（如停机谓词）只是元层面陈述，Rocq 内部没有可计算性理论；转换与代码不含判决是源码审计；表示定理是抽象层结果，HTTP 研究域的 `ICE` 类未确定；类数界只是必要条件 | [`mt-v2.md`](mt-v2.md) |

<!-- entry limitations-scope 3202 -->
| MT-II-B | HTTP 研究域只有后端角色一个可变槽位，前端是固定的 nginx 参考读取器；观察只有端口事件，没有响应方向与请求独立身份；只证明了过近似，精确等价在前端上下文中缺反向对应与有限轨迹组合性；HAProxy 实例依赖 PC 局部合同 H8a–H8g；整个研究域上 Total 不成立，结论只在可模拟子域上；SD v1.0 尚未接入 H1 观察 | [`mt-v3.md`](mt-v3.md) |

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
| PC、P3 → MT（HTTP 研究域） | 已证（过近似；条件性：PC 局部合同 H8a–H8g） | `MTHttp.simto_over`、`MTHttp.evidence_then_sim`、`MTHttpHap.hap_simto`、`MTHttpHap.hap_over`、`MTHttpHap.hap_p3`、`MTHttp.h1_not_total` | HAProxy 分阶段模型经 PC 证据被 Profile v3 后端 profile 模拟，单独与 nginx 参考前端两种上下文都是 `CompOver`；精确等价未证，见 [`mt-v3.md`](mt-v3.md) |

<!-- entry guide-concepts 6010 -->
| 研究域（MT） | `MTUniverse.Universe`、`MTUniverse.LegalI`、`MTUniverse.CritNonTrivial` | 实现、环境、组合上下文、执行轨迹、共同观察与独立标准，先于候选对象固定；标准非平凡是研究域层面的要求，不要求单个系统同时安全与不安全 |
| 上下文安全等价（MT） | `MTContext.CompOver`、`MTContext.CompExact`、`MTContext.SecRel`、`MTContext.MonoEq` | 统一关系相关的组件放进同一合法上下文，比较实现组合与 Profile 组合的观察集合；Over 层支持模型安全向实现迁移，Exact 层双向迁移；单体等价更弱 |
| 终极命题（MT） | `MTCentral.CentralQuestion`、`MTCentral.Admissible`、`MTExpressiveness.Expressive`、`MTAdequacy.Adequate`、`MTDecision.Decidable` | 存在 Profile 空间、安全定义、表示与判定过程，使表示可靠完备且有效性可判定，并且三个性质成立 |

| 有效终极命题（MT） | `MTEffective.RawRep`、`MTEffective.EffectiveCQ`、`MTSemanticStrength.SemanticCQ` | 原始输入的一阶表示随研究域固定；Profile 代码、转换与判定过程都是 `list nat` 上的函数；语义版本只要求逐点排中律 |
| 上下文等价类（MT） | `MTEquivalence.ICE`、`MTEquivalence.PCE`、`MTEquivalence.saturate` | 任何合法组合中替换一个槽位，观察集合不变；可表达性只依赖两侧的商 |

| HTTP 研究域（MT） | `MTHttp.H1`、`MTHttp.HComp`、`MTHttp.P3B`、`MTHttp.SimTo` | HTTP/1.1 后端角色组件（自身的迁移系统与部署环境），单独或位于 nginx 参考前端之后；候选是以读取器为参数的 Profile v3 后端 profile；模拟给出各上下文中的观察包含 |
<!-- entry guide-paths 8100 -->

### 元理论 MT

<!-- entry guide-paths 8110 -->

1. [`mt-v1.md`](mt-v1.md)：MT-I 阶段报告。开头的结论是总览；MT01–MT03 是研究域、双层语义与观察，MT04 是上下文等价，MT05 是独立标准与 DA 候选，MT06–MT08 是三个性质，MT09 是退化模型表，MT10 是终极命题、有限实例与 Profile v3、SD v1.0 的义务清单。代码在 `theories/MT*.v`，基础文件先读 `theories/MTUniverse.v` 与 `theories/MTCentral.v`。
2. [`mt-v2.md`](mt-v2.md)：MT-I 复审修正与 MT-II-A。MT-F01 是语义命题的强度（NV6b），MT-F03 是有效命题与 Σ 类型判定器，MT11–MT13 是上下文等价与商语义，MT14–MT20 是可表达性的必要条件、充分条件、反例与表示定理。代码在 `theories/MTSemanticStrength.v`、`theories/MTEffective.v`、`theories/MTEquivalence.v`、`theories/MTCharacterization.v`、`theories/MTMinimal.v`、`theories/MTRepresentation.v`。
3. [`mt-v3.md`](mt-v3.md)：MT-II-A 补强与第一个 HTTP 研究域。MT-F05、MT-F06 是有效命题的约化与固定候选，MT-F07 是商空间表述，MT21–MT29 是 H1 研究域、Profile v3 后端空间、过近似、上下文等价与证明义务，MT30 是第一份 HTTP 表达能力评估。代码在 `theories/MTHttp.v`、`theories/MTHttpHap.v`。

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
| `MTHttp.h1_not_total` | 存在没有任何后端 profile 能模拟的组件 | — |
| `MTHttp.stutter_ice` | 加入不可观察内部步的组件与原组件上下文等价 | 定义域 |
| `MTHttp.exact_alone` | 单独上下文中精确等价就是有限轨迹集合相等 | 模拟、反向包含 |
| `MTHttpHap.hap_over` | HAProxy 分阶段模型的观察在两种上下文中都是后端 profile 的观察 | PC 局部合同 H8a–H8g（模型层） |
| `MTHttpHap.hap_p3` | 同一包含的 Profile v3 有序观察读法 | 同上 |
