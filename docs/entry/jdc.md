<!-- 候选理论比较 JD-C（第二阶段）：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1197 -->
- **JD-C-I：候选理论空间（JDC01–JDC10）。** 规定候选理论的组成与三层比较（信息、性质、系统知识），登记 T₀ =（Profile v3，SD 1.0）与两个独立假说。T₁ 只保留写方各报文的区间和读方各报文的起点与终点，在 D1 上对两个主要目标都充分；凡是把两方分开观察的充分候选，都必须确定读方的报文起点与终点，并在写入字节数已知时确定写方边界，所以 T₁ 接近下限，读方报文终点也不是 T₀ 独有的缺口。T₀ 与 T₁ 的信息在完整接口上不可比较，在 `Exact` 子域上 T₁ 严格更少。T₂ 用上下界表示不完整的知识，给出同样知识下最强的可靠三值判定；只有精化上界的候选不能可靠地判「能够发生」，除非上界中每个观察都违反。答案编码在信息序上最小，但不是两侧观察，因此被排除。三个候选都没有历史解释成绩，不排名。见 [`jd-c-v1.md`](jd-c-v1.md)。

<!-- entry results-proved 1302 -->
- JDC01–JDC10（JD-C-I）：候选比较关系；D1 上两侧观察的信息下界与 T₁ 的充分性；T₀ 与 T₁ 在两个域上的比较；T₂ 三值判定的可靠性与最优性；按共享字节的键组合两侧抽象的精确条件与反例。全部不含公理。

<!-- entry roadmap-done 1998 -->
| 候选理论比较 JD-C-I（JDC01–JDC10） | 完成：候选的组成与适配层登记，三层比较关系，七种退化情形，T₀、T₁、T₂ 的登记与比较，五项剩余义务；`make check-jdc` | [`jd-c-v1.md`](jd-c-v1.md) |

<!-- entry limitations-scope 3323 -->
- **候选理论 T₁、T₂（JD-C-I）**：是研究假说。没有组件描述语言，没有接到实现证明，没有历史解释成绩。T₁ 要求给出读方的报文终点，没有说明它怎样得到（CO-01）；信息下界只针对把写方与读方分开观察的候选。见 [`jd-c-v1.md`](jd-c-v1.md) 第 9、11 节。

<!-- entry architecture-relations 6967 -->
| T₀、T₁ 的观察 → 同一接口上的比较（JD-C-I） | 定理：`JCCompare.info_inc`、`JCCompare.targets_strict`、`JCCompare.info_lt`、`JCCompare.targets_eq` | `theories/JCOrder.v`、`theories/JCLocal.v`、`theories/JCBound.v`、`theories/JCCompare.v`、`evidence/jd/candidates/registry.json` | 解释能力上的比较未决（CO-04）；读方报文终点的来源（CO-01） |

<!-- entry guide-paths 8155 -->
4. [`jd-c-v1.md`](jd-c-v1.md)：JD-C-I 报告，多个候选理论的比较。第 0 节是结论，第 4 节是比较关系，第 5 节是退化情形，第 6、7 节是三个候选。定理在 `theories/JCOrder.v`、`theories/JCLocal.v`、`theories/JCBound.v`、`theories/JCCompare.v`。

<!-- entry theorems-lines 3312 -->

## 候选理论比较 JD-C-I（JDC01–JDC10）

见 [`jd-c-v1.md`](jd-c-v1.md)。研究域与目标沿用 JD-II-A，不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCOrder.info_prop`、`JCOrder.prop_all_info`、`JCOrder.prop_not_info` | 信息更多则性质不弱；逆命题对全部性质成立，对固定的性质族不成立 | — |
| `JCOrder.answer_least`、`JCLocal.answers_not_local` | 答案是信息最少的充分观察；它不是两侧观察的配对 | 后者在 D1 上 |
| `JCLocal.t1_exact` | T₁ 的观察上，两个目标各有布尔判定函数 | — |
| `JCLocal.writer_bound`、`JCLocal.reader_bound`、`JCLocal.t1_least` | 充分的两侧观察必须确定写方边界（写入字节数已知时）与读方报文的起点、终点 | D1；两侧分开观察 |
| `JCLocal.no_finite_side`、`JCLocal.no_finite_reader` | 只取有限多个值的单侧观察不充分 | 分别对 Q-CROSS、Q-END |
| `JCCompare.info_inc`、`JCCompare.targets_strict` | T₀ 与 T₁ 信息不可比较；对两个目标 T₁ 严格更强 | `CReach` |
| `JCCompare.info_lt`、`JCCompare.targets_eq`、`JCCompare.t0_cross`、`JCCompare.t0_not_end` | T₁ 信息严格更少，观察都充分；T₀ 的判定对 Q-CROSS 正确，对 Q-END 不正确 | `Exact` |
| `JCBound.t2_sound`、`JCBound.t2_best`、`JCBound.open_forced` | 三值判定可靠且最强；未决时有两个相容的系统答案相反 | 系统落在上下界之间；观察充分 |
| `JCBound.upper_never_yes`、`JCBound.lower_never_no` | 只有上界的可靠规则不答「能发生」，只有下界的不答「不能发生」 | 前者要求上界中有不违反的观察 |
| `JCBound.join_over`、`JCBound.join_exact`、`JCBound.join_spurious` | 按键连接两侧抽象是过度近似；读方只通过键依赖字节时精确；忘掉字节时产生虚假违反 | `Keyed` |
