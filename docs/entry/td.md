<!-- 设计章程与基本假设审查 TD（第二阶段）：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1198 -->
- **TD-I：设计章程与基本假设审查（TD01–TD10）。** 审查 Profile + SD 是问题导出的结构，还是方便的选择。被 D1 的目标决定的，是两侧分开时一条执行上的观察：T₁ 保留的写方边界与读方起点、报文终点，正是「没有对方能区分」的商（写方在字节数相同时）。「每个实现一个 Profile」与「先各自抽象再组合」是架构选择，既没有必要性证明，也没有证明可以取消。若要对全部合法读方精确组合，就不能合并两个不同的写方（至少两条报文）；有限多份可靠的合同也覆盖不了全部安全组合。登记 14 条假设、34 条限制及其前提、9 个方向与 6 个可否定的问题。没有提出新候选。见 [`td-v1.md`](td-v1.md)。

<!-- entry results-proved 1303 -->
- TD04、TD05（TD-I）：T₁ 的两侧观察与「没有对方能区分」的商一致；全部合法读方上组件写方的商是恒等（至少两条报文）；没有有限多份可靠合同接受全部安全组合。全部不含公理。

<!-- entry roadmap-done 2000 -->
| 设计章程与基本假设审查 TD-I（TD01–TD10） | 完成，待交叉评审：假设、限制与设计空间的登记，候选提交模板，非循环性要求与否定条件，六个下一阶段问题；`make check-td` | [`td-v1.md`](td-v1.md) |

<!-- entry limitations-scope 3324 -->
- **设计审查（TD-I）**：假设的归类是人工判断；「没有必要性证明」不是独立性定理。组件级结论在合成组件语言中。九个方向都是未检验的研究假设，没有候选，也没有与 T₀、T₁、T₂ 作优劣比较。见 [`td-v1.md`](td-v1.md) 第 12 节。

<!-- entry architecture-relations 6968 -->
| D1 的目标 → 两侧观察的商；组件商；合同的限制（TD-I） | 定理：`TDAudit.reader_ctx`、`TDAudit.writer_ctx`、`TDAudit.comp_ctx`、`TDAudit.no_finite_contracts` | `theories/TDAudit.v`、`evidence/td/assumptions.json`、`evidence/td/constraints.json` | 受限读方类上的商（TQ-1）；带参数的合同族（TQ-2） |

<!-- entry guide-paths 8156 -->
6. [`td-v1.md`](td-v1.md)：TD-I 报告，现有理论的基本假设哪些必要、哪些是选择。第 0 节是结论，第 4、5 节是假设与限制的登记，第 10 节是下一阶段的问题。定理在 `theories/TDAudit.v`。

<!-- entry theorems-lines 3313 -->

## 设计章程与基本假设审查 TD-I（TD01–TD10）

见 [`td-v1.md`](td-v1.md)。不定义候选，不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDAudit.reader_ctx`、`TDAudit.reader_ctx_cross` | 没有写方能经 Q-END 区分两个读方，当且仅当起点与报文终点相同；此时 Q-CROSS 也不能区分 | D1 |
| `TDAudit.writer_ctx` | 没有读方能经 Q-CROSS 区分的两个写方相等 | D1；字节数相同 |
| `TDAudit.comp_ctx` | 没有合法读方能区分的两个组件写方相等 | 其中一个至少两条报文；全部合法读方 |
| `TDAudit.no_finite_contracts`、`TDAudit.no_exact_contract` | 有限多份可靠合同不能接受全部安全组合；没有一份恰好接受安全组合 | 读方类能在任意字节数处切断输入；两个目标分别成立 |

<!-- entry results-main 1199 -->
- **TD-II-A：抽象边界与表示独立性（TD-F01–F04、TD11–TD20）。** 把必须保留的信息按来源分开。目标本身只要求两个答案；其余三种都是条件下界：要求执行继续时仍够用，才须保留尚未消费的边界；要求两侧分开观察，才须保留已消费的边界；要求写方独立描述、对方可按任意内容作决定，才须保留全部字节。读方只看自己所取的字节时，组件级的商不再是恒等，但字节仍一个不能丢。合成语言上已知的充分观察（键加边界）不是最粗的，CO-06 部分解决。从左到右一起读两侧的联合观察，在消费终点等于报文终点的执行上严格少于 T₁、严格多于答案，但不能分别验证两个组件。没有登记新候选。见 [`td-ii-a-v1.md`](td-ii-a-v1.md)。

<!-- entry results-proved 1304 -->
- TD11–TD20（TD-II-A）：上下文等价的单调性与三个层次；合成语言上商的非平凡性与可判定性；受限读方类上字节与边界能否合并的条件；联合观察的充分性、可续算、与 T₁ 和答案的严格比较，以及可续算观察的下界。全部不含公理。

<!-- entry roadmap-done 2001 -->
| TD-II-A（TD-F01–F04、TD11–TD20） | 完成，待交叉评审：上下文等价与商，受限读方类，联合观察，必须保留的信息按来源划分，六项剩余义务；`make check-td` | [`td-ii-a-v1.md`](td-ii-a-v1.md) |

<!-- entry limitations-scope 3325 -->
- **受限上下文与联合观察（TD-II-A）**：组件级结论在合成组件语言中，长度字段读方只是最小模型；只研究精确保留，不含保守近似；商的不提目标的表示未决（TO-01），联合观察在组件级没有信息优势（TO-04，见 TD-II-B）。见 [`td-ii-a-v1.md`](td-ii-a-v1.md) 第 11、12 节。

<!-- entry architecture-relations 6969 -->
| 读方类 → 写方的商；两侧 → 联合观察（TD-II-A） | 定理：`TDContext.stream_merges`、`TDContext.probes_bytes`、`TDContext.dsl_not_coarsest`、`TDJoint.joint_spec`、`TDJoint.ext_lower` | `theories/TDContext.v`、`theories/TDJoint.v`、`evidence/td/contexts.json` | 商的不提目标的表示（TO-01）；可续算的最粗观察已在限定范围内得到（TO-05，见 [`td-updates-v1.md`](td-updates-v1.md)） |

<!-- entry guide-paths 8157 -->
7. [`td-ii-a-v1.md`](td-ii-a-v1.md)：TD-II-A 报告，必须保留的信息分别来自目标还是架构。第 0 节是结论，第 10 节是综合表。定理在 `theories/TDContext.v` 与 `theories/TDJoint.v`。

<!-- entry theorems-lines 3314 -->

## 抽象边界与表示独立性 TD-II-A（TD11–TD20）

见 [`td-ii-a-v1.md`](td-ii-a-v1.md)。组件语言是合成的。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDContext.eqv_mono`、`TDContext.eqv_union`、`TDContext.mono_strict` | 对方类或性质族变大，等价关系变细，可以严格 | — |
| `TDContext.quot_least`、`TDContext.quot_suff` | 充分的一对观察恰是细于两侧商的一对 | — |
| `TDContext.ctx_dec_wlem` | 对任意读方类统一判定等价，蕴含弱排中律 | — |
| `TDContext.dsl_not_coarsest`、`TDContext.dsl_dec` | 键加边界充分但不是最粗；商的关系可判定 | 合成语言 |
| `TDContext.len_merges`、`TDContext.len_forgets` | 加入长度字段读方后，边界与内容字节仍有可合并的 | 合成语言加首字节长度 |
| `TDContext.stream_merges`、`TDContext.probes_bytes`、`TDContext.stream_bytes` | 只看所取字节的读方类上，商不是恒等，但保留全部字节 | 后两条：至少两条报文，Q-CROSS |
| `TDJoint.joint_spec`、`TDJoint.joint_ext`、`TDJoint.joint_write` | 联合观察的标志就是两个答案；它可以续算 | D1 |
| `TDJoint.joint_below_t1`、`TDJoint.joint_below`、`TDJoint.joint_above`、`TDJoint.joint_not_local` | 严格少于 T₁（或 T₁ 加消费终点），严格多于答案，不是两侧观察 | 第一条：消费终点等于报文终点 |
| `TDJoint.answers_not_ext`、`TDJoint.t1_not_ext` | 只有答案、只有 T₁ 都不能续算 | D1 |
| `TDJoint.ext_lower` | 可续算且对 Q-CROSS 充分的观察决定未消费的长度 | 未越界；停在报文起点；剩余字节数相同 |

<!-- entry results-main 1200 -->
- **TD-II-B：组件描述与联合观察的分离（TD-F05–F09、TD21–TD30）。** 联合观察的信息优势留在执行层：能推出它的组件描述，不比判断两个目标所需的更省。描述层变薄靠的是限定读方类与性质：对不跳过字节的读方，Q-END 与「两个目标都安全」只取决于它在写方报文起点的行为；分界只依赖首部时可以忘掉正文，单独的 Q-CROSS 不行。以报文集合为参数的合同让每个组件只证明一次，它放弃的组合有精确刻画。合成语言上完整的定界字节位置不必要。JDC 判定联合观察整体不通过非循环性准入，剩余部分有条件（AD-01）。没有登记新候选。见 [`td-ii-b-v1.md`](td-ii-b-v1.md)。

<!-- entry results-proved 1305 -->
- TD21–TD30（TD-II-B）：由组件描述推出联合观察的条件与下界；第一处分歧决定 Q-END 与安全；只看首部的读方类上正文可忘与不可忘的分界；报文集合合同的可靠性、精确性与覆盖刻画；联合观察中多余的部分。全部不含公理。

<!-- entry roadmap-done 2002 -->
| TD-II-B（TD-F05–F09、TD21–TD30） | 完成，待交叉评审：四个层次的分离，受限读方类 RC-6，参数化合同（TQ-2），联合观察的审查材料；`make check-td`、`make check-td-measure` | [`td-ii-b-v1.md`](td-ii-b-v1.md) |

<!-- entry limitations-scope 3326 -->
- **组件描述与联合观察的分离（TD-II-B）**：限合成组件语言，读方不跳过字节，写方报文非空；首部以单个字节结束，不含分块编码；合同只证明两个目标都安全，不证明不安全，并放弃安全性依赖报文次序或提前停止的组合；报文集合的现实来源未决（TO-07）。见 [`td-ii-b-v1.md`](td-ii-b-v1.md) 第 12、13 节。

<!-- entry architecture-relations 6970 -->
| 组件描述 → 联合观察；报文集合合同 → 安全（TD-II-B） | 定理：`TDLayer.derives_answers`、`TDLayer.agree_end`、`TDContract.contract_exact`、`TDContract.covered_iff` | `theories/TDLayer.v`、`theories/TDContract.v`、`evidence/td/layers.json` | 报文集合的语法来源与实现证据（TO-07）；跳过字节与分块编码（TO-08） |

<!-- entry guide-paths 8158 -->
8. [`td-ii-b-v1.md`](td-ii-b-v1.md)：TD-II-B 报告，组件描述与执行观察能否分开。第 0 节是结论，第 9 节是参数化合同，第 10 节是三种结构的对照。定理在 `theories/TDLayer.v` 与 `theories/TDContract.v`。

<!-- entry theorems-lines 3315 -->

## 组件描述与联合观察的分离 TD-II-B（TD21–TD30）

见 [`td-ii-b-v1.md`](td-ii-b-v1.md)。组件语言是合成的。Tight：继续读时从本条报文终点开始。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDLayer.derives_answers`、`TDLayer.derives_valid` | 能推出联合观察的描述足以判断两个目标，组件级下界照旧 | 读方合法；后者至少两条报文 |
| `TDLayer.derives_bounds`、`TDLayer.derives_strict` | 类中有不读的读方时须保留全部边界；两个答案不要求 | 后者：合成语言 |
| `TDLayer.key_not_needed` | 完整的定界字节位置不必要 | 合成语言，任意非空定界字节集合 |
| `TDLayer.walk_end`、`TDLayer.walk_safe`、`TDLayer.agree_end` | Q-END 与两个目标都安全只取决于读方在写方报文起点的行为 | Valid、Tight |
| `TDLayer.head_forgets`、`TDLayer.head_not_cross` | 正文对 Q-END 与安全可以忘掉，对 Q-CROSS 不行 | 决定只依赖首部 |
| `TDLayer.joint_not_least`、`TDLayer.rest_not_enough`、`TDLayer.padding_passes` | 联合观察有多余部分；两个标志不能同时去掉；闭包与续算挡不住附加数据 | D1 |
| `TDLayer.rend_not_forced` | 可续算的观察不必决定消费终点 | D1 |
| `TDContract.contract_sound`、`TDContract.contract_all` | 双方各自满足合同则安全；每个组件证明一次 | Valid、Tight |
| `TDContract.contract_exact` | 对读方的要求等价于与该集合的每个写方安全 | Valid、Tight |
| `TDContract.covered_iff`、`TDContract.stream_covered` | 有合同当且仅当报文任意重排仍安全；只看所取字节、且与写方逐条起止一致的读方总有 | Valid、Tight |
| `TDContract.contract_joint` | 合同之下联合观察没有标志，形状限定为写方某个后缀的长度；读了几条不由合同确定 | 消费终点等于报文终点 |

<!-- entry results-main 1201 -->
- **TD-III-A：两个独立的候选概念（TD-F10–F14、TD31–TD40）。** 不使用 Profile v3 与 SD 的术语。TD-α 以报文语言为合同参数，语言直接取自 RFC 语法：它能自己定界，按语法读取的读方无论取哪些许可选择都满足合同；结果只有「保证」与「未决」，未决时指出第一处分歧。TD-β 记录两种切分的端点先后，能判断两个目标，并回答联合观察答不了的来源问题，但没有证明复用。内部审查建议 TD-α 有条件进入完整数学定义，TD-β 暂缓。两者都没有登记为候选，没有真实组件的证据。见 [`td-iii-a-v1.md`](td-iii-a-v1.md)。

<!-- entry results-proved 1306 -->
- TD31–TD40（TD-III-A）：RFC 请求语言的唯一切分与语法读方的合同；未决时的归责；关系表对两个目标的精确性、与 T₁ 和联合观察的比较、不可复合；判断目标与解释来源所需信息不同。全部不含公理。

<!-- entry roadmap-done 2003 -->
| TD-III-A（TD-F10–F14、TD31–TD40） | 完成，待交叉评审：两个内部概念 TD-α、TD-β，非退化要求，对齐 `jdc-contract/1.1` 的候选模板；`make check-td`、`make check-td-measure` | [`td-iii-a-v1.md`](td-iii-a-v1.md) |

<!-- entry limitations-scope 3327 -->
- **两个候选概念（TD-III-A）**：TD-α 限请求方向、读方不跳过字节，拒绝算作安全，未决不表示不安全，且没有真实组件满足合同的证据；TD-β 的信息严格少于 T₁，不能复合或续算，没有证明复用。见 [`td-iii-a-v1.md`](td-iii-a-v1.md) 第 3.4、5.4、9 节。

<!-- entry architecture-relations 6971 -->
| RFC 语法 → 报文语言合同；执行 → 关系表（TD-III-A） | 定理：`TDAlpha.rfc_reads`、`TDAlpha.verdict_sound`、`TDBeta.table_cross`、`TDBeta.table_end` | `theories/TDAlpha.v`、`theories/TDBeta.v`、`evidence/td/concepts.json` | 真实组件满足合同的证据（TO-07）；可复合而不等同于安全的关系 |

<!-- entry guide-paths 8159 -->
9. [`td-iii-a-v1.md`](td-iii-a-v1.md)：TD-III-A 报告，两个内部概念及其去留。第 0 节是结论，第 3 节是报文语言合同，第 5 节是关系观察，第 6 节是设计审查。定理在 `theories/TDAlpha.v` 与 `theories/TDBeta.v`。

<!-- entry theorems-lines 3316 -->

## 两个独立的候选概念 TD-III-A（TD31–TD40）

见 [`td-iii-a-v1.md`](td-iii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDAlpha.rfc_dec`、`TDAlpha.rfc_code` | RFC 请求语言可判定，由它连成的字节流第一条唯一 | 已形式化的请求片段 |
| `TDAlpha.rfc_reads`、`TDAlpha.rfc_safe` | 按语法读取的读方，无论取哪些许可选择都满足合同，与该语言的每个写方组合都安全 | 拒绝算安全 |
| `TDAlpha.gen_weaker` | 不用许可选择的语言对读方要求严格更弱 | — |
| `TDAlpha.blame_reader`、`TDAlpha.blame_writer` | 一方满足合同时，第一处分歧归于另一方 | — |
| `TDAlpha.verdict_sound`、`TDAlpha.open_safe` | 「保证」可靠；「未决」可以是安全的 | 第一条：Lang、Valid、Tight |
| `TDAlpha.count_open`、`TDAlpha.contract_equal` | 合同不确定读了几条；每条读到的都是写出的某一条 | 第二条：Lang、Valid、Tight |
| `TDBeta.table_cross`、`TDBeta.table_end` | 关系表能读出两个目标 | 任意执行 |
| `TDBeta.tab_order` | 关系表只依赖端点的先后 | 严格递增的变换 |
| `TDBeta.joint_no_origin`、`TDBeta.origin_not_enough` | 联合观察答不了来源问题；来源判断不了 Q-END | D1 |
| `TDBeta.table_below_t1`、`TDBeta.table_joint`、`TDBeta.table_not_local` | 严格少于 T₁，与联合观察互不包含，不是两侧观察 | D1 |
| `TDBeta.no_compose`、`TDBeta.aligned_safe` | 关系表不能复合；可复合的对齐关系恰好等价于两个目标都不发生 | 第二条：合法执行 |
| `TDBeta.hub`、`TDBeta.compat_not_trans` | 与不拒绝的参照读方相容恰好是满足合同；相容本身不传递 | 报文集合固定 |
| `TDLayer.dsl_computes`、`TDLayer.red_updates` | 由有限描述算出联合观察；多余部分在读写交错时仍多余 | 第一条：合成语言 |

<!-- entry results-main 1202 -->
- **TD-IV-A：TD-α 的数学定义（TD-F15–F20、TD41–TD50）。** 写方是报文序列的集合，读方是一族带状态的读方；双方对同一语言满足合同，系统的每条执行上两个目标都不发生。这只到「组件全部可能输出」这一层，且以这些集合覆盖真实行为为条件；真实部署还需要四条环境假设。证据分为已证、已否定、未知、域外、未表示五种，与判定分开；合同被否定不说明系统不安全。同一语言下的保证可以任意配对，跨两个语言的组合可以不安全。带状态读方的合同充分而不必要；解释输出不恢复 Q-CROSS。没有登记候选，没有真实组件的证明。见 [`td-iv-a-v1.md`](td-iv-a-v1.md)。

<!-- entry results-proved 1307 -->
- TD41–TD50（TD-IV-A）：带状态读方与组件行为集合上的合同提升；证据状态与判定的可靠性、补全稳定性与终局性；语言包含与保证范围的权衡；执行结局与分歧的对应；两个语言与 RFC 转写的对应例子。全部不含公理。

<!-- entry roadmap-done 2004 -->
| TD-IV-A（TD-F15–F20、TD41–TD50） | 完成，待交叉评审：TD-α 的系统级定义草案，四个保证层次，五个证据状态，执行结局，RFC 对应表；`make check-td`、`make check-td-measure` | [`td-iv-a-v1.md`](td-iv-a-v1.md) |

<!-- entry limitations-scope 3328 -->
- **TD-α 的定义（TD-IV-A）**：保证只到组件全部可能输出，且以行为集合覆盖真实组件为条件；部署层未决。一写一读、一次看到全部剩余字节；带状态读方的合同不精确；分歧位置不恢复 Q-CROSS。见 [`td-iv-a-v1.md`](td-iv-a-v1.md) 第 3、4、7、11 节。

<!-- entry architecture-relations 6972 -->
| 组件行为集合与读方族 → 系统保证；证据 → 判定（TD-IV-A） | 定理：`TDAlphaDef.lift`、`TDAlphaDef.decide_sound`、`TDAlphaDef.decide_stable`、`TDAlphaDef.guar_rect` | `theories/TDAlphaDef.v`、`evidence/td/alpha.json` | 可达状态上的精确读方合同；真实读方的证据状态 |

<!-- entry guide-paths 8160 -->
10. [`td-iv-a-v1.md`](td-iv-a-v1.md)：TD-IV-A 报告，TD-α 的数学定义草案。第 0 节是结论，第 3 节是保证的四个层次，第 5 节是证据与判定，第 6 节是解释输出。定理在 `theories/TDAlphaDef.v`。

<!-- entry theorems-lines 3317 -->

## TD-α 的数学定义 TD-IV-A（TD41–TD50）

见 [`td-iv-a-v1.md`](td-iv-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDAlphaDef.lift`、`TDAlphaDef.lift_can` | 写方集合与读方族对同一语言满足合同，系统的每条执行上两个目标都不发生 | 读方每个状态 Valid、Tight；语言非空 |
| `TDAlphaDef.hreads_not_needed` | 带状态读方的合同不必要 | 合成语言 |
| `TDAlphaDef.decide_sound`、`TDAlphaDef.decide_stable`、`TDAlphaDef.decide_final` | 保证可靠；补全证据不推翻保证；被否定或域外则永远未决 | — |
| `TDAlphaDef.refuted_safe_w`、`TDAlphaDef.refuted_safe_r` | 合同被否定，系统仍可以安全 | 合成语言 |
| `TDAlphaDef.explain_diverge`、`TDAlphaDef.guaranteed_no_part`、`TDAlphaDef.refuse_all` | 执行结局中的分歧就是第一处分歧；保证时没有分歧；保证不推出读取完成 | — |
| `TDAlphaDef.diverge_end`、`TDAlphaDef.diverge_not_cross` | 分歧位置给出 Q-END，给不出 Q-CROSS | 第一条：Valid、Tight |
| `TDAlphaDef.guar_rect`、`TDAlphaDef.lang_tradeoff`、`TDAlphaDef.cross_lang_unsafe` | 同一语言下保证可任意配对；两个语言互不包含；跨语言组合可以不安全 | 后两条：人为构造的严格读方 |
| `TDAlphaDef.gen_strict`、`TDAlphaDef.rfc_empty_line` | GenMsg 严格小于 RfcMsg；请求前的空行属于 RfcMsg 的报文 | 已形式化的请求片段 |
| `TDLayer.computes_vacuous`、`TDLayer.computes_consistent` | 没有覆盖条件时构造性推导可以空真；有覆盖时不同描述结果一致 | — |
| `TDBeta.no_compose_chain` | 关系表在同一串字节的三种切分上也不能复合 | — |

<!-- entry results-main 1203 -->
- **TD-IV-B：固定语言族上的 TD-α（TD-F21–F27、TD51–TD60）。** 参数是事先固定的两个语言 {GenMsg, RfcMsg}；统一保证要求读方在范围内且某一个语言同时承载写方与读方合同，它是可靠的。联合判定为保证当且仅当某个语言的逐语言判定为保证，证据补全不撤回。被保证的组合是每个语言一个矩形的并，两个语言都不多余，并集不是矩形；任何有限语言族都覆盖不了合成读方上的全部安全组合。共同语言的存在、已有证据与有效判定三者分开：若能对任意写方集合判定存在与否，则推出弱排中律（只证明这一方向）。系统非空、执行存在、读取完成分层，正常服务未建模。没有登记候选，没有真实组件的证明。见 [`td-iv-b-v1.md`](td-iv-b-v1.md)。

<!-- entry results-proved 1308 -->
- TD51–TD59（TD-IV-B）：固定语言族上统一保证的可靠性；语言包含下的证据转换；联合判定与逐语言判定等价、补全稳定；矩形之并、单调性、冗余语言的删除、有限族的不完整；共同语言存在性的判定等价于弱排中律；非空与读取完成的分层；解释接口来源的一致性。全部不含公理。

<!-- entry roadmap-done 2005 -->
| TD-IV-B（TD-F21–F27、TD51–TD60） | 完成，待交叉评审：固定语言族上的统一保证与联合判定，命题 A、B、C，证明状态登记，JDC-R1-A 整改对应；`make check-td`、`make check-td-measure` | [`td-iv-b-v1.md`](td-iv-b-v1.md) |

<!-- entry limitations-scope 3329 -->
- **TD-α 的固定语言族（TD-IV-B）**：只有两个语言，都在已形式化的请求片段上；有限族的不完整只在合成读方上证明；正常服务未定义；有状态读方的归责与四种结局的完整可恢复性留在 TD-IV-C。见 [`td-iv-b-v1.md`](td-iv-b-v1.md) 第 10、11 节。

<!-- entry architecture-relations 6973 -->
| 固定语言族上的证据 → 联合判定 → 系统保证（TD-IV-B） | 定理：`TDAlphaMulti.guarF_sound`、`TDAlphaMulti.decideF_one`、`TDAlphaMulti.guarF_rect`、`TDAlphaMulti.finite_langs_incomplete` | `theories/TDAlphaMulti.v`、`evidence/td/alpha.json` | 有状态读方的归责；正常服务；真实组件的证据 |

<!-- entry guide-paths 8161 -->
11. [`td-iv-b-v1.md`](td-iv-b-v1.md)：TD-IV-B 报告，固定语言族上的 TD-α。第 0 节是结论，第 1 节是整改对应，第 4 节是矩形之并与有限族的边界，第 6 节是命题 C。定理在 `theories/TDAlphaMulti.v`。

<!-- entry theorems-lines 3318 -->

## 固定语言族上的 TD-α TD-IV-B（TD51–TD60）

见 [`td-iv-b-v1.md`](td-iv-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDAlphaMulti.guarF_sound` | 读方在范围内，且语言族中某一语言承载双方合同，系统的每条执行上两个目标都不发生 | 语言族中的语言满足 Lang |
| `TDAlphaMulti.conv_states` | 语言包含下证据转换不产生新的确立或否定 | — |
| `TDAlphaMulti.decideF_one`、`TDAlphaMulti.report_joint`、`TDAlphaMulti.decideF_sound`、`TDAlphaMulti.decideF_stable` | 联合判定等价于某个语言的逐语言判定，二者同时报告；可靠；补全不撤回 | — |
| `TDAlphaMulti.alpha_evidence`、`TDAlphaMulti.alpha_evidence_cross` | 写方 GenMsg 配读方 RfcMsg 可经包含关系得到共同语言；反过来不够 | 后一条：人为构造的严格读方 |
| `TDAlphaMulti.guarF_rect`、`TDAlphaMulti.guarF_mono`、`TDAlphaMulti.guarF_redundant` | 保证是矩形之并；语言族增大不缩小保证；被覆盖的语言可删 | — |
| `TDAlphaMulti.alpha_irredundant`、`TDAlphaMulti.alpha_not_rect` | 两个语言都不多余；并集不是矩形 | 人为构造的严格读方 |
| `TDAlphaMulti.finite_langs_incomplete`、`TDAlphaMulti.alpha_incomplete` | 有限语言族覆盖不了全部安全组合 | 合成读方 |
| `TDAlphaMulti.guarF_dec_wlem` | 对任意写方集合判定共同语言存在，推出弱排中律 | — |
| `TDAlphaMulti.sys_inhabited`、`TDAlphaMulti.refuser_degenerate`、`TDAlphaMulti.nondeg_example` | 非空等价于有执行；保证且有执行不推出读取完成 | — |
| `TDAlphaMulti.iface_consistent`、`TDAlphaMulti.parted_record`、`TDAlphaMulti.same_record` | 合同层与执行记录不冲突；Parted 恰是 Q-END；拒绝与关闭不能从执行区分 | 后两条：Valid、Tight |

<!-- entry results-main 1204 -->
- **TD-IV-C：可达历史、解释充分性与组件对应（TD-F28–F33、TD61–TD70）。** TD-α 有了固定语言族的专用判定入口：五项证据按语言命名，自动沿 GenMsg ⊆ RfcMsg 推导缺少的确立证据，同时报告原始证据、推导证据、逐语言与联合结果。可达历史合同只在读方自己可达的位置上提要求，对有状态读方恰好等价于与语言内全部写方组合都安全；写方级与执行级的可达性分别等于系统安全与一条执行的安全，不再自动获得跨写方的复用保证。Finished 与是否 Parted 可由执行记录恢复，拒绝与关闭只恢复位置；T₁ 与 TD-β 同样分不出拒绝与关闭。有状态读方的条件归责成立。对照 nginx 的独立语义，15 项组件表示义务没有一项已证明。没有登记候选，没有冻结。见 [`td-iv-c-v1.md`](td-iv-c-v1.md)。

<!-- entry results-proved 1309 -->
- TD61–TD67（TD-IV-C）与 TD-F30–F33：固定语言族的判定入口及其可靠性、恰当性与补全稳定性；可达历史合同的精确性与严格性；四种可达性；四种结局从执行记录的可恢复性；有状态读方的条件归责；T₁ 与 TD-β 分不出拒绝与关闭；不拒绝不分歧的层次。全部不含公理。

<!-- entry roadmap-done 2006 -->
| TD-IV-C（TD-F28–F33、TD61–TD70） | 完成，待冻结前交叉评审：固定语言族判定入口，可达历史合同，四种可达性，解释可恢复性与条件归责，解释比较矩阵，组件表示义务 15 项；`make check-td`、`make check-td-measure` | [`td-iv-c-v1.md`](td-iv-c-v1.md) |

<!-- entry limitations-scope 3330 -->
- **TD-α 的可达历史与组件对应（TD-IV-C）**：可达历史合同要求读方每个状态 Valid、Tight；第一处分歧对 T₁、TD-β 是否可恢复没有定理；对 nginx 独立语义的 15 项组件表示义务没有一项已证明，读方函数、Tight、多请求与写方都没有表示。见 [`td-iv-c-v1.md`](td-iv-c-v1.md) 第 7、10 节。

<!-- entry architecture-relations 6974 -->
| 可达历史 → 精确的读方合同；证据 → 固定语言族判定入口；执行记录 → 结局（TD-IV-C） | 定理：`TDAlphaReach.reach_exact`、`TDAlphaReach.reach_writer`、`TDAlphaEntry.decideAlpha_guar`、`TDAlphaReach.finished_record` | `theories/TDAlphaReach.v`、`theories/TDAlphaEntry.v`、`evidence/td/alpha.json` | 真实组件的表示（IO-01 至 IO-15） |

<!-- entry guide-paths 8162 -->
12. [`td-iv-c-v1.md`](td-iv-c-v1.md)：TD-IV-C 报告，可达历史、解释充分性与组件对应。第 0 节是结论，第 1 节是整改，第 4 节是四种可达性，第 6 节是解释比较，第 7 节是组件表示义务，第 8 节是冻结准备。定理在 `theories/TDAlphaReach.v`、`theories/TDAlphaEntry.v`。

<!-- entry theorems-lines 3319 -->

## 可达历史与解释充分性 TD-IV-C（TD61–TD70）

见 [`td-iv-c-v1.md`](td-iv-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDAlphaEntry.decideAlpha_guar`、`TDAlphaEntry.decideAlpha_iff` | 固定语言族入口的保证推出统一保证；保证恰是三种合法证据组合 | — |
| `TDAlphaEntry.decideAlpha_stable`、`TDAlphaEntry.decideAlpha_final`、`TDAlphaEntry.one_refuted` | 严格补全下不撤回；公共范围终局时永远未决；单个语言被否定不终结入口 | — |
| `TDAlphaReach.reach_exact`、`TDAlphaReach.reach_on_exact` | 可达历史合同恰是与语言内（或任意集合内）全部写方都安全 | Lang（或 WOk）；每个状态 Valid、Tight |
| `TDAlphaReach.reach_strict`、`TDAlphaReach.reach_stateless` | 严格弱于全历史合同；无状态时等于 Reads | — |
| `TDAlphaReach.reach_env_reuse`、`TDAlphaReach.reach_env_strict`、`TDAlphaReach.reach_writer`、`TDAlphaReach.reach_exec` | 语言级复用到环境；环境级可更宽；写方级等于系统安全；执行级等于一条执行的安全 | — |
| `TDAlphaReach.finished_record`、`TDAlphaReach.stop_position` | Finished 由执行记录与条数恢复；拒绝与关闭只恢复位置 | WOk、Valid、Tight |
| `TDAlphaReach.blame_reader_reach`、`TDAlphaReach.blame_writer_reach` | 一方合同确立时分歧否定另一方合同 | 有状态读方 |
| `TDAlphaReach.t1_same` | T₁ 的观察与关系表分不出拒绝与关闭 | — |

<!-- entry results-main 1205 -->
- **TD-V：TD-α v1.0 冻结，基线为提交 `ac06b61`（TD-F34–F39、TD71–TD80）。** 正式读方合同改为可达历史合同，全历史合同的证据合法迁移；可靠性、单调性、联合保证、判定入口、补全稳定性、语言权衡、并集不是矩形、不完整与弱排中律限制都在新合同上重新证明。证据转换只填入未知项，域外与未表示的不一致报告为冲突；良构证据下保证恰是三种合法组合。不拒绝不分歧与完整读取分开。冻结清单固定入口、语言、规则、输出与所需输入、主张与实现义务（17 项，没有一项已证明），冻结文件的代码散列由检查固定。冻结只表示定义稳定，不表示成功。见 [`td-v1.0.md`](td-v1.0.md)、[`td-final.md`](td-final.md)。

<!-- entry results-proved 1310 -->
- TD71–TD75（TD-V）：可达历史版本的统一保证及其可靠性、证据迁移、语言单调性与 TD-IV-B 结论的迁移；证据良构与冲突报告；良构证据下判定条件恰是三种合法组合；不拒绝不分歧不推出完整读取。全部不含公理。

<!-- entry roadmap-done 2007 -->
| TD-V（TD-F34–F39、TD71–TD80） | 数学核心已验收，冻结基线为提交 `ac06b61`：TD-α v1.0 的正式合同、入口、证据一致性、冻结清单与变更规则；`make check-td`、`make check-td-measure` | [`td-v1.0.md`](td-v1.0.md) |
| TD 冻结后的登记更新（TU-01 至 TU-06） | 完成：按 LR-III-A 的裁决，TO-05 在限定范围内关闭，CS-38 已证明；TD-α v1.0 与冻结清单不变 | [`td-updates-v1.md`](td-updates-v1.md) |

<!-- entry limitations-scope 3331 -->
- **TD-α v1.0（TD-V）**：冻结的是数学候选，不是实现保证；17 项组件表示义务没有一项已证明；Parted 完整元组的恢复在冻结时是 OPEN，之后由 `LRAbs.parted_tuple` 证明（写方无空报文，读方 Valid、Tight）；两个正式语言上可达历史版本的覆盖是否严格更大没有证明。保证是单向的，不要求完备；在现有合同形式、无状态读方全集与两个目标下，RFC 语言合同的写方条件不能再放宽；积压没有上界时两个目标的判定性未决。见 [`td-v1.0.md`](td-v1.0.md) 第 4、6、10 节与 [`td-updates-v1.md`](td-updates-v1.md)。

<!-- entry architecture-relations 6975 -->
| 冻结清单 → TD-α v1.0 的定义与检查（TD-V） | 定理：`TDAlphaReach.guarR_sound`、`TDAlphaEntry.decideAlpha_iff_wf`、`TDAlphaEntry.wf_no_conflict` | `evidence/td/frozen/manifest.json`、`theories/TDAlphaEntry.v`、`theories/TDAlphaReach.v` | JDC 复核；真实组件证据 |

<!-- entry guide-paths 8163 -->
13. [`td-v1.0.md`](td-v1.0.md)：TD-α v1.0 冻结报告。第 2 节是正式数学对象与迁移，第 3 节是证据一致性，第 8 节是变更规则，第 9 节是冻结验收。[`td-final.md`](td-final.md) 是 TD01–TD80 的总结，冻结之后的状态变化见 [`td-updates-v1.md`](td-updates-v1.md)。

<!-- entry theorems-lines 3320 -->

## TD-α v1.0 TD-V（TD71–TD80）

见 [`td-v1.0.md`](td-v1.0.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TDAlphaReach.guarR_sound`、`TDAlphaReach.readsAll_R`、`TDAlphaReach.guarF_R` | v1.0 的保证可靠；全历史合同的证据可用 | 读方在范围内 |
| `TDAlphaReach.readsR_mono`、`TDAlphaReach.guarR_mono`、`TDAlphaReach.guarR_redundant` | 可达历史合同随语言向下单调；保证随语言族单调；被覆盖的语言可删 | — |
| `TDAlphaReach.alpha_irredundant_R`、`TDAlphaReach.alpha_not_rect_R`、`TDAlphaReach.alpha_incomplete_R`、`TDAlphaReach.guarR_dec_wlem` | TD-IV-B 的权衡、并集、不完整与弱排中律限制在 v1.0 上成立 | — |
| `TDAlphaEntry.decideAlpha_iff_wf`、`TDAlphaEntry.wf_no_conflict`、`TDAlphaEntry.derive_only_unknown` | 良构证据下保证恰是三种组合；推导只填入未知项 | — |
| `TDAlphaEntry.consistent_iff`、`TDAlphaEntry.submit_eligible`、`TDAlphaEntry.submit_ineligible`、`TDAlphaEntry.conflict_writers`、`TDAlphaEntry.conflict_readers` | 一致性检查通过当且仅当良构；正式评价入口 `submitAlpha` 对非良构登记一律报告冲突项并保留原始证据与内部结果，不作为评价结果；两个方向都有例子（TD-F40） | — |
| `TDAlphaReach.through_not_complete` | 不拒绝不分歧不推出完整读取 | — |
