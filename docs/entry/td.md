<!-- 设计章程与基本假设审查 TD（第二阶段）：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1198 -->
- **TD-I：设计章程与基本假设审查（TD01–TD10）。** 审查 Profile + SD 是问题导出的结构，还是方便的选择。被 D1 的目标决定的，是两侧分开时一条执行上的观察：T₁ 保留的写方边界与读方起点、报文终点，正是「没有对方能区分」的商（写方在字节数相同时）。「每个实现一个 Profile」与「先各自抽象再组合」是架构选择，既没有必要性证明，也没有证明可以取消。若要对全部合法读方可组合，至少两条报文的写方不能有任何抽象；有限多份可靠的合同也覆盖不了全部安全组合。登记 14 条假设、34 条限制及其前提、9 个方向与 6 个可否定的问题。没有提出新候选。见 [`td-v1.md`](td-v1.md)。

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
