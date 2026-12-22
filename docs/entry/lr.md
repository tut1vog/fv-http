<!-- 文献与理论定位审计 LR（第二阶段）：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1230 -->
- **LR-I：文献与理论定位审计（LR01–LR10）。** 对 36 条代表性命题逐条写出与已有理论的数学关系，并把数学、机械化与领域三种新颖性分开评价。抽象一侧基本是经典结果：充分性就是对常量的完备性，也就是数据库的视图决定性与粗糙集的可定义性；没有固定操作时，最粗的充分观察就是答案本身。RFC 报文语言是前缀码；允许拒绝时安全不需要编码条件，不拒绝的服务才需要：可以看全部输入时恰好是唯一可译，只看所取字节时恰好是前缀码。JD 的 Strong 是确定答案加「结论已知」与「解释集非空」，不等于解释力。没有一条命题有证据列为一般数学创新；跨全部 RFC 选择的分帧一致仍是领域新颖性的候选。检索是定向的，不支持「没有先例」。见 [`lr-v1.md`](lr-v1.md)。

<!-- entry results-proved 1309 -->
- LR-I 的对应定理（`theories/LRCorr.v`）：充分性与前向、后向完备性等价；稳定的核与逆像的前向完备等价，最粗的稳定充分关系；报文语言的两级编码条件与不拒绝的读方存在性等价，及其严格分离；RFC 语言是前缀码并可被流式读方完整服务；Profile v1、v3 的 Galois 连接形式。都是经典理论的对应，不主张是新数学。全部不含公理。

<!-- entry roadmap-done 2030 -->
| 文献与理论定位审计 LR-I（LR01–LR10） | 完成，待交叉评审：命题、文献、对应关系与新颖性的登记，四份清单，下一阶段的问题与建议停止的工作；`make check-lr` | [`lr-v1.md`](lr-v1.md) |

<!-- entry limitations-scope 3335 -->
- **理论定位（LR-I）**：检索是定向的，没有引用追踪，不能支持「没有先例」；若干来源只读了摘录或书目，Giacobazzi–Ranzato–Scozzari 2000 的全文没有取得，其结论经前身与后续论文转引；新颖性等级是单人判断，N3 只是候选。完备性对应只针对常量与过滤，不针对组合；Profile v3 的有效子类是否构成抽象域未决。见 [`lr-v1.md`](lr-v1.md) 第 12 节。

<!-- entry architecture-relations 6978 -->
| 本仓库的概念 → 已有理论（LR-I） | 定理：`LRCorr.suff_forward`、`LRCorr.suff_backward`、`LRCorr.serves_iff_code`、`LRCorr.stream_iff_prefix`、`LRCorr.strong_iff`；其余对应见登记 | `theories/LRCorr.v`、`evidence/lr/round-1/correspondence.json` | 部分消费与拒绝下的编码条件（LN-1）；对继续与组合完备的最粗观察（LN-2） |

<!-- entry guide-paths 8190 -->
15. [`lr-v1.md`](lr-v1.md)：LR-I 报告，本项目的结论与已有理论的关系。第 0 节是结论，第 3 至 8 节按理论逐项对照，第 9 节是新颖性清单与下一阶段。定理在 `theories/LRCorr.v`。

<!-- entry guide-concepts 6011 -->
| 与已有理论的对应（LR） | `LRCorr.Cl`、`LRCorr.Stable`、`LRCorr.Nerode`、`LRCorr.Code`、`LRCorr.Serves`、`LRCorr.Certain` | 观察诱导的闭包；对操作稳定的关系与右同余；报文语言的唯一可译；满足合同且不拒绝；对全部相容解释都成立的结论 |

<!-- entry theorems-lines 3319 -->

## 文献与理论定位 LR-I（LR01–LR10）

见 [`lr-v1.md`](lr-v1.md)。这些定理把本仓库的定义与经典概念对上，不主张是新数学。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRCorr.suff_forward`、`LRCorr.suff_backward` | 观察充分，当且仅当诱导的闭包对该性质前向完备；也当且仅当对「与该性质取交」后向完备 | 第二条：集合取在可达域内 |
| `LRCorr.stable_forward`、`LRCorr.nerode_coarsest`、`LRCorr.suff_not_stable` | 核对操作稳定，当且仅当对各逆像前向完备；最粗的稳定充分关系是任意操作序列后答案相同；充分不推出稳定 | 前两条：操作在可达域内封闭 |
| `LRCorr.first_prefix_free`、`LRCorr.rfc_prefix_free` | `TDAlpha.rfc_code` 的形式等价于无前缀冲突；RFC 报文语言满足它 | 后缀任意 |
| `LRCorr.silent_reads`、`LRCorr.serves_iff_code`、`LRCorr.stream_iff_prefix` | 允许拒绝时合同对语言没有要求；存在不拒绝的读方当且仅当唯一可译；存在不拒绝的 Stream 读方当且仅当前缀码 | 后两条：无空报文，成员关系有布尔判定 |
| `LRCorr.code_no_stream`、`LRCorr.rfc_served` | 两级严格不同；RFC 语言有不拒绝的 Stream 读方 | 第一条：两条报文的例子 |
| `LRCorr.writes_adjoint`、`LRCorr.covered_set` | 合同只看到写方用到的报文集合；存在覆盖合同，当且仅当读方与这些报文的任意序列都安全 | 第二条：无状态读方，Valid、Tight |
| `LRCorr.strong_iff`、`LRCorr.weak_iff`、`LRCorr.empty_certain`、`LRCorr.certain_consistent` | Strong、Weak 是确定答案与可能答案加附加条件；解释集为空时正反结论都确定，非空时不会 | — |
| `LRCorr.v1_moore`、`LRCorr.v3_galois`、`LRCorr.v3_gen` | v1 的接受语言在有限交下封闭；v3 的全部状态机与迹集合构成 Galois 连接，闭包是补全前缀 | v3：全部状态机，按迹包含排序 |
