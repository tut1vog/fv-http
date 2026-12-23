<!-- 异构理论族 TD-Σ（TD 的第二条设计路线）：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1206 -->
- **TD-Σ-I：理论资产与证据审计（TDS01–TDS10）。** 异构理论族路线的第一轮：先允许理论异构，再研究哪些异构性可以严格消除。按最低描述规范，已有成果可登记为 32 项资产（17 项完整局部理论、5 项语义模块、7 项证明工具、3 项证据材料），一个 Rocq 模块不自动成为一个理论。证据分五层（分类、形式表示、证据对应、独立支持、独立评价）分别登记：形式表示普遍成立，证据对应最多部分成立，独立支持与独立评价在全部资产与历史类别上都没有一项成立。kettle-mapping 的「十类都有覆盖」只对应形式表示，主分母中有 7 个现象在十类之外。33 项理论关系中已证 23 项，其中 D1 上 SD 与两个目标在 Q-CROSS 上等价、在 Q-END 上分离。没有新定理，没有候选，没有读取 EB 封存材料。见 [`td-sigma-v1.md`](td-sigma-v1.md)。

<!-- entry roadmap-done 2008 -->
| 异构理论族 TD-Σ-I（TDS01–TDS10） | 交叉评审有条件通过，TDS-F01–F05 已整改：设计章程、最低描述规范、资产清单、五层证据、标签独立性、研究域与关系、退化风险，16 项交给 TD-Σ-II 的义务；`make check-td-sigma` | [`td-sigma-v1.md`](td-sigma-v1.md) |

<!-- entry limitations-scope 3332 -->
- **异构理论族审计（TD-Σ-I）**：资产的合并与现象到历史类别的归入是一人的人工判断，没有第二人核对；7 项理论关系只是论证，没有机器检查。证据层次全部取自已有记录，独立支持与独立评价的 OPEN 表示没有记录，不表示已被否定。见 [`td-sigma-v1.md`](td-sigma-v1.md) 第 11 节。

<!-- entry guide-paths 8164 -->
14. [`td-sigma-v1.md`](td-sigma-v1.md)：TD-Σ-I 报告，已有理论作为异构理论族的子理论各自能解释到哪一层。第 0 节是结论，第 3 节是资产清单，第 4、5 节是历史分类与证据层次，第 10 节是交给 TD-Σ-II 的义务。登记在 `evidence/td-sigma/`。

<!-- entry results-main 1206 -->
- **TD-Σ-II-A：异构理论族的第一个原型（TDS11–TDS20）。** 局部理论有了最低的数学接口：研究域、观察和它所说的话。所说的话是关系，可以不回答，也不要求可计算。带标签的不交并按标签调用原有判定，不增也不减。所有子理论可靠、矛盾单独登记时，增加子理论不会减少已有的确定回答；三个合成反例说明，结论整体并不保持，可靠性不能去掉，「取第一个适用的理论」这种选择方式也会丢掉回答。SM-D1、TS-SD、TS-T1、TS-TDB 组成的原型中，三者一致，在 Q-CROSS、Q-END 与来源上的回答都等于 T1 的回答，三者的积也只区分 T1 区分的执行：联合观察相对 T1 没有增加信息。关系表严格少于 T1 却对这三类问题仍然充分，是一个严格更粗的公共抽象实例。TD-α v1.0 的保证推出系统的每条执行都合法、SD 安全且没有 Q-END；逆命题没有建立。见 [`td-sigma-ii-a-v1.md`](td-sigma-ii-a-v1.md)。

<!-- entry results-proved 1311 -->
- TDS11–TDS18（TD-Σ-II-A）：局部理论接口、带标签不交并的嵌入与语义保持、可靠时的保守扩展及三个合成反例、四种结果的适用关系；D1 原型的可靠性、一致性、积与 T1 等价、理论族回答等于 T1；TD-α 正式保证到合法性、SD 安全与无 Q-END 的单向桥接。全部不含公理。

<!-- entry roadmap-done 2008 -->
| 异构理论族原型 TD-Σ-II-A（TDS11–TDS20） | 完成，待交叉评审：局部理论接口、不交并、保守扩展、D1 原型、TD-α 到执行层的桥接、可恢复性矩阵与贡献登记；`make check-td-sigma` | [`td-sigma-ii-a-v1.md`](td-sigma-ii-a-v1.md) |

<!-- entry limitations-scope 3332 -->
- **异构理论族原型（TD-Σ-II-A）**：只有 D1、三类问题和三个子理论；在这里理论族归约到 T1，不推出在其他研究域或任务上成立。理论族的结果在命题层面陈述，没有统一的判定算法。TD-α 桥接的逆命题没有建立。SD 载体能否决定来源没有证明。没有历史解释能力的评价。见 [`td-sigma-ii-a-v1.md`](td-sigma-ii-a-v1.md) 第 13 节。

<!-- entry architecture-relations 6976 -->
| 局部理论接口 → 带标签不交并；D1 原型 → T1；TD-α 保证 → D1 执行（TD-Σ-II-A） | 定理：`TSFamily.says_emb`、`TSFamily.sound_conservative`、`TSProto.union_is_t1`、`TSProto.product_t1`、`TSProto.alpha_sd` | `theories/TSFamily.v`、`theories/TSProto.v`、`evidence/td-sigma/ii-a.json` | 互补覆盖（SO-17）；T1 回答不了的任务（SO-18） |

<!-- entry guide-paths 8164 -->
15. [`td-sigma-ii-a-v1.md`](td-sigma-ii-a-v1.md)：TD-Σ-II-A 报告，几套已有理论放在一起后多了什么。第 0 节是结论，第 4 节是保守扩展的反例，第 8 节说明 D1 原型为什么归约到 T1，第 10 节是可恢复性矩阵。定理从 `theories/TSFamily.v` 的 `theory` 与 `says_emb` 读起，再读 `theories/TSProto.v` 的 `union_is_t1`。

<!-- entry theorems-lines 3321 -->

## 异构理论族原型 TD-Σ-II-A（TDS11–TDS20）

见 [`td-sigma-ii-a-v1.md`](td-sigma-ii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSFamily.emb_label`、`TSFamily.emb_apart`、`TSFamily.emb_inj` | 标签区分理论；嵌入是单射 | 单射要求标签相等可判定 |
| `TSFamily.says_emb`、`TSFamily.sound_emb` | 不交并在嵌入的观察上所说的就是原理论所说的；局部可靠性保留（Σ-A） | — |
| `TSFamily.sound_no_conflict`、`TSFamily.sound_answer`、`TSFamily.says_perm`、`TSFamily.blind_same` | 适用的理论都可靠时回答为真且没有矛盾；结果与顺序无关；由声明事实计算的适用关系看不到答案 | 适用推出在研究域内 |
| `TSFamily.sound_conservative` | 增加子理论不减少已有的确定回答（Σ-B 的正面部分） | 扩展后的子理论都可靠 |
| `TSFamily.conflict_blame` | 矛盾推出适用关系越出研究域或有子理论不可靠 | — |
| `TSFamily.Synthetic.cons_changes`、`TSFamily.Synthetic.unsound_breaks`、`TSFamily.Synthetic.first_breaks` | 结论整体不保持；去掉可靠性或改用按顺序选择时，一般保证会失效 | 合成例子 |
| `TSProto.fam_sound`、`TSProto.fam_no_conflict`、`TSProto.fam_agree` | SD、T1、关系表在三类问题上可靠、不矛盾、回答一致 | D1 的合法执行 |
| `TSProto.sd_factor`、`TSProto.product_t1`、`TSProto.union_is_t1` | SD 载体与关系表是 T1 观察的函数；三者的积与 T1 区分相同；理论族的回答等于 T1 的（Σ-C） | D1 的合法执行；Q-CROSS、Q-END、来源 |
| `TSProto.tb_coarser` | 关系表严格少于 T1，对三类问题仍可靠且完整 | D1 的合法执行 |
| `TSProto.sd_qc_complete`、`TSProto.sd_silent` | SD 只回答 Q-CROSS | D1 的合法执行 |
| `TSProto.alpha_legal`、`TSProto.alpha_sd`、`TSProto.entry_sd`、`TSProto.alpha_t1` | TD-α 保证的系统，每条执行合法、SD 安全且没有 Q-END | GuarR，或 `decideAlpha` 为 Guaranteed |
