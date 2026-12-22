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
- **TD-II-A：抽象边界与表示独立性（TD-F01–F04、TD11–TD20）。** 把必须保留的信息按来源分开。目标本身只要求两个答案；要求执行继续时仍够用，才须保留尚未消费的边界与消费终点；要求两侧分开观察，才须保留已消费的边界；要求写方独立描述、对方可按任意内容作决定，才须保留全部字节。读方只看自己所取的字节时，组件级的商不再是恒等，但字节仍一个不能丢。合成语言上已知的充分观察（键加边界）不是最粗的，CO-06 的回答是否定的。从左到右一起读两侧的联合观察，在消费终点等于报文终点的执行上严格少于 T₁、严格多于答案，但不能分别验证两个组件。没有登记新候选。见 [`td-ii-a-v1.md`](td-ii-a-v1.md)。

<!-- entry results-proved 1304 -->
- TD11–TD20（TD-II-A）：上下文等价的单调性与三个层次；合成语言上商的非平凡性与可判定性；受限读方类上字节与边界能否合并的条件；联合观察的充分性、可续算、与 T₁ 和答案的严格比较，以及可续算观察的下界。全部不含公理。

<!-- entry roadmap-done 2001 -->
| TD-II-A（TD-F01–F04、TD11–TD20） | 完成，待交叉评审：上下文等价与商，受限读方类，联合观察，必须保留的信息按来源划分，六项剩余义务；`make check-td` | [`td-ii-a-v1.md`](td-ii-a-v1.md) |

<!-- entry limitations-scope 3325 -->
- **受限上下文与联合观察（TD-II-A）**：组件级结论在合成组件语言中，长度字段读方只是最小模型；只研究精确保留，不含保守近似；商的不提目标的表示未决（TO-01），联合观察能否用于组件的分别验证未决（TO-04）。见 [`td-ii-a-v1.md`](td-ii-a-v1.md) 第 11、12 节。

<!-- entry architecture-relations 6969 -->
| 读方类 → 写方的商；两侧 → 联合观察（TD-II-A） | 定理：`TDContext.stream_merges`、`TDContext.probes_bytes`、`TDContext.dsl_not_coarsest`、`TDJoint.joint_spec`、`TDJoint.ext_lower` | `theories/TDContext.v`、`theories/TDJoint.v`、`evidence/td/contexts.json` | 分界依赖哪些字节（TO-02）；联合观察在组件级的用法（TO-04） |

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
