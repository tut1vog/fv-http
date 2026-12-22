# JD-C-II：从独立机制事实到充分抽象（JD-F15、JDC11–JDC20）

2026-12-22。本轮回答：**能否从只描述一个组件的事实，推出 T₁ 需要的观察？判断一条执行需要的信息，和把组件正确组合起来需要的信息，差多少？**

研究域 D1、目标 Q-CROSS 与 Q-END、候选 T₀、T₁、T₂ 都沿用 [`jd-c-v1.md`](jd-c-v1.md)，不修改冻结定义。本轮只用抽象语义、合成模型和已有的形式化资产；历史材料的编码与评分属于 EVAL，这里不做（CO-04）。JD-F11–F14 由 JD 线处理，本文不重复。

标记同上轮：**[证明]** 由 Rocq 定理给出；**[观察]** 由本轮运行的脚本得到；**[假设]** 尚未检验；**[决策]** 是方法上的选择。新增 `theories/JCComp.v`，`theories/JCBound.v` 补了 JD-F15 的定理，都不含公理。登记表 [`evidence/jd/candidates/registry.json`](../evidence/jd/candidates/registry.json) 增加了接口分解、机制事实、独立性审计和可推导性矩阵，`scripts/check-jdc.py` 核对。

## 0. 结论

1. **从组件描述可以推出 T₁ 的观察。** 写方描述为一列非空分段，读方描述为「看到剩余字节时，下一条报文多长、消费多少、是否关闭」。读方只接收字节。两者组合出的总是 D1 的合法执行（`JCComp.sys_legal`），T₁ 的观察是两份描述的函数（`JCComp.t1_derived`）。[证明] 这是 CO-01 在合成模型中的回答；真实组件能否这样描述，仍然未决。
2. **只知道读方消费多少，推不出任何一个目标。** 「读 1 字节后关闭」与「读完全部后关闭」在每个输入上消费相同，两个目标的答案却都相反（`JCComp.consumption_not_enough`）。[证明] 读方的报文终点必须作为机制事实单独给出，这是 RO-01 在组件层的形式。
3. **单条执行与组合之间有严格的信息差距，差在写方的字节。** 对一条执行，写方只需给出报文边界（`JCLocal.t1_exact`）。要对所有合法读方正确组合，写方的观察必须区分任何两个至少有两条报文的不同写方，包括字节（`JCComp.comp_writer_bound`）；写方本身加上读方在每个输入上的起点与报文终点就够了（`JCComp.all_keyed`）。所以只保留边界、或边界加长度的写方观察都不行（`JCComp.comp_gap`）。[证明] 读方一侧没有差距：组合需要的就是执行需要的信息，只是对每个输入都要给出（`JCComp.comp_reader_bound`，有一处例外，见第 6 节）。
4. **差距能按读方的类别缩小。** 读方只通过某个键读字节时，键与边界就够（`JCComp.keyed_comp`）。合成的描述语言里，键是「长度，加上定界字节的位置」（`JCComp.dsl_keyed`、`JCComp.dsl_comp`）；即使在这个语言里，只有边界仍然不够（`JCComp.dsl_needs_delims`）。[证明] 这个键是充分条件；它是否也是必要的，没有证明。
5. **只描述一个组件的事实，承载不了答案。** 违反某个目标的系统，不是「写方满足某事实、读方满足某事实」的配对（`JCComp.answer_not_rect`）。[证明] 所以准入的事实都只说一个组件，答案只能由组合得到；它不能被写进前提。
6. **T₂ 的最强性有适用范围（JD-F15）。** `JCBound.t2_best` 用到两个极端系统：只含下界的系统与只含上界的系统。只要允许的系统类包含它们，结论不变（`JCBound.best_in`）。若一个单元必须有执行（RQ-04 的非空要求），下界非空时结论仍成立（`JCBound.best_nonempty`）；下界为空时不成立：T₂ 答未决，而每个相容的非空系统都违反（`JCBound.empty_lo_gap`）。对此给出修正的判定 `judge_ne`，在非空系统类上可靠且最强（`JCBound.judge_ne_sound`、`JCBound.judge_ne_best`）。若再加组件合法性约束，结论要逐类确认：存在不含上界系统的类，使最强的可靠回答与 T₂ 不同（`JCBound.class_matters`）。[证明]
7. **T₂ 只能叠加在充分的观察上。** 观察把一条违反的执行与一条安全的执行合在一起时，任何基于上下界的判定都不可靠（`JCComp.insufficient_unsound`）；T₀ 在完整接口上就是这样（`JCComp.t2_if2_unsound`），在 `Exact` 子域上可靠（`JCComp.t2_t0_exact`）。[证明]

第 3 条回答了评审提出的问题：差距存在，且在全部合法读方上是普遍的——它不依赖特定的反例，而是对任意写方观察的下界。它的范围是本模型：读方只接收字节、组合是顺序读取的合成语义。

## 1. JD-F15：T₂ 最强性的适用范围

`t2_best` 的前提：上下界相容（`lo ⊆ hi`）；上界中每个观察都来自合法执行（`Hin`）；目标在观察上充分（`HQ`）；「相容的系统」指 `Fits lo hi U` 的任何 U，包括定理自己构造的 `pull lo` 与 `pull hi`。

| 允许的系统 | 结论 | 定理 |
| --- | --- | --- |
| 任何系统 | T₂ 最强 | `JCBound.t2_best` |
| 包含 `pull lo` 与 `pull hi` 的任何类 | T₂ 最强 | `JCBound.best_in` |
| 非空系统，下界非空 | T₂ 最强 | `JCBound.best_nonempty` |
| 非空系统，下界为空 | T₂ 不是最强；只能把「未决」改成「能发生」，并且仅当上界中每个观察都违反 | `JCBound.best_empty_lo`、`JCBound.empty_lo_gap` |
| 非空系统，有限列表 | `judge_ne` 可靠且最强（上界非空） | `JCBound.judge_ne_sound`、`JCBound.judge_ne_best` |
| 组件合法的系统 | 需逐类确认；结论可以改变 | `JCBound.class_matters` |

判断：差别只在下界为空这一种知识状态，而它正是「还没有任何已证实的执行」的常见起点，所以采用 `judge_ne` 作为 T₂ 在非空要求下的判定。[决策] 组件合法性约束下的最强性没有一般结论；`class_matters` 说明它取决于系统类，登记为 CO-07。

## 2. 候选的分层（JDC11）

候选写成 T =（P，⊗，α，K，V）：组件描述、组合、观察、系统知识、判定。这是候选的组织方式，不是新的理论。[决策]

| 层 | T₀ | T₁ | T₂ | 可比较的内容 |
| --- | --- | --- | --- | --- |
| P 组件描述 | 没有：Profile v3 描述一个连接，不分组件 | 合成原型 `JCComp.rdesc`、`JCComp.rspec`，写方分段 | 沿用下层候选 | 只有 T₁ 有，无从比较 |
| ⊗ 组合 | 没有 | `JCComp.sys` | 未定（CO-03） | 同上 |
| α 观察 | `JDProfile.obs_pair` | `JCLocal.t1_obs` | 沿用下层候选 | 信息序：上轮已比较 |
| K 知识 | 一个确切的连接 | 一个确切的执行 | 上下界 `JCBound.Fits` | T₂ 与 T₀、T₁ 不在同一层，不比较信息，只问能否叠加 |
| V 判定 | SD 交叉判定 | `JCLocal.t1_cross`、`JCLocal.t1_end` | `JCBound.Says`、`JCBound.judge_ne` | 性质序：上轮已比较 |

能比较的：α 与 V，在同一研究域上（`JCCompare` 中的结果）。不能比较的：P 与 ⊗，因为只有 T₁ 有；T₂ 与另两者，因为它在 K 层，是叠加关系（第 7 节）。解释能力三者都未决（CO-04）。

## 3. 公共评价接口（JDC12）

评价方只通过五个分开的入口接触候选：

1. **组件描述**：每个组件一份，只说这个组件，来源登记（第 4 节）。
2. **执行观察**：从一条执行读出 α。
3. **系统知识**：确切的执行集合，或上下界。
4. **判定**：每个目标一个回答，只依赖知识与观察。
5. **审计**：依赖了哪些定义（第 8 节）。

登记表的 `interface` 字段为每个候选填这五层，每层写明状态与依据。评价方不读候选内部的其他定义。

## 4. 机制事实的准入（JDC13）

准入条件：一条事实只描述一个组件；它的依据是这个组件自己的规范或代码，而不是两个组件放在一起的行为；它不提目标，也不提案例。

| 编号 | 事实 | 准入 | 依据 | 定义 |
| --- | --- | --- | --- | --- |
| MF-01 | 写方怎样分段 | 是 | 写方自己的规范或代码 | `JCComp.WOk` |
| MF-02 | 读方怎样确定一条报文的长度 | 是 | 读方自己的规范或代码 | `JCComp.rspec`、`JCComp.interp` |
| MF-03 | 读方消费多少、是否关闭 | 是，但单独不够 | 同上 | `JCComp.cons_only` |
| MF-04 | 读方看哪些字节作定界 | 是 | 同上 | `JCComp.key` |
| XF-01 | 这两个组件放在一起会违反 | 否：就是答案 | — | `JCComp.answer_not_rect` |
| XF-02 | 某个案例或版本的标识 | 否：不是机制 | — | — |
| XF-03 | 读方相对写方边界怎样读 | 否：读方看不到写方的边界 | — | `JCBound.joint` |

`answer_not_rect` 把 XF-01 的排除变成定理：答案不能分解成两个单侧事实，所以任何只描述一个组件的事实都不会等于答案。[证明] 依据是否真的来自组件自己的规范，类型检查保证不了，要靠审计（CO-04、DG-07）。

## 5. 组件描述原型（JDC14）

`JCComp.rspec` 有四种读方：定长 `Fixed n`；读到定界字节 `Delim b`；读完全部后关闭 `Whole`；读 n 字节后关闭 `Cut n`。语义 `JCComp.interp` 都满足 `Valid`（`JCComp.dsl_valid`）。写方是任意非空分段。

**能表达**：定长报文、以某个字节结尾的报文、读到连接结束、读出一部分后丢弃其余并关闭。按长度字段读的报文、多字节定界符、多个读方状态，不能表达。[观察] 这个语言只是检验 T₁ 能否从组件描述得到，不是协议模型。

## 6. 哪些观察可以推导（JDC15）

| T₁ 的观察 | 从组件描述 | 定理 |
| --- | --- | --- |
| 写方各报文的区间 | 由 MF-01 直接算出 | `JCComp.t1_derived` |
| 读方各报文的起点 | 由 MF-02 与输入算出 | `JCComp.t1_derived`、`JCComp.run_chain` |
| 读方各报文的终点 | 由 MF-02 算出；只有 MF-03 时不能 | `JCComp.t1_derived`、`JCComp.consumption_not_enough` |

额外输入只有一项：读方的报文终点必须作为读方自己的事实给出。任何 D1 中的读取记录都能由某个描述产生（`JCComp.replay_run`），所以描述层不比执行层少表达能力。[证明]

`comp_reader_bound` 的例外：报文正好结束在输入末尾时，它的终点与任何写方边界重合，Q-END 看不出区别。定理只在没有这种报文的输入上要求区分（`JCComp.Short`）。

## 7. 执行充分性与组合充分性（JDC16、JDC17）

`JCComp.CompSuff aw ar Q`：两个写方在 aw 下相同、两个读方在 ar 下相同时，组合出的系统对 Q 回答相同。上轮的 `JCBound.join_spurious` 是一个反例：忘掉共享字节后组合出虚假违反。本轮把它推广为下界。

| 一侧 | 执行需要 | 组合需要 | 组合足够 | 差距 |
| --- | --- | --- | --- | --- |
| 写方 | 报文边界（`JCLocal.t1_exact`） | 区分任何两个至少两条报文的写方（`JCComp.comp_writer_bound`） | 写方本身与边界（`JCComp.all_keyed`） | 字节；严格（`JCComp.comp_gap`） |
| 读方 | 本次执行的起点与终点（`JCLocal.reader_bound`） | 每个输入上的起点与终点（`JCComp.comp_reader_bound`） | 同左（`JCComp.all_keyed`） | 从一个输入到全部输入，信息种类不变 |

推广的条件：读方取遍全部合法描述。`comp_writer_bound` 的证明为每对写方构造一个专用读方（`JCComp.rsep`、`JCComp.replay`），所以读方类一旦受限，下界就不再直接适用。受限读方类上的结论（JDC17）：

- 充分条件：读方只通过键读字节时，键加边界足够（`JCComp.keyed_comp`）。在 `rspec` 上，键是长度与定界字节的位置（`JCComp.dsl_keyed`）。[证明]
- 必要条件：在 `rspec` 上只有边界不够（`JCComp.dsl_needs_delims`）。[证明] 定界字节的位置是否必要，未证明（CO-06）。

所以 T₁ 的组合层是否比 T₀ 简单，取决于真实读方属于哪一类：若它们只看少数定界字节，键很小；若读方能看任意字节，写方必须整体保留，T₁ 在组合层不比 T₀ 少。上轮 JDC10 登记的失败方式，现在有了精确的判据。

## 8. T₂ 与不同观察（JDC18）

T₂ 可以叠加的条件是观察充分。观察不充分时，存在观察相同而答案相反的两条执行，只含其中一条的两个系统落在同一对上下界之间，答案却不同，所以没有可靠的规则（`JCComp.insufficient_unsound`）。

| 观察 | T₂ | 定理 | 证明义务 |
| --- | --- | --- | --- |
| T₁（D1） | 可靠、最强 | `JCBound.t2_on_t1` | 上下界的依据（CO-02） |
| T₀，完整接口 | 不可靠 | `JCComp.t2_if2_unsound` | — |
| T₀，`Exact` | 可靠 | `JCComp.t2_t0_exact` | 系统落在 `Exact` 内 |
| 任何观察，非空系统 | 用 `judge_ne` | `JCBound.judge_ne_best` | 同上 |

## 9. 独立性与非退化审计（JDC19）

| 检查 | 方法 | 结果 |
| --- | --- | --- |
| 不输入答案 | 组件语言的定义 `JCComp.interp`、`JCComp.run`、`JCComp.sys`、`JCComp.key`、`JCComp.Valid`、`JCComp.WOk` 沿 `Print` 追到的全部定义里，没有 `QCross`、`QEnd`、`qcrossb`、`qendb`、`t1_cross`、`t1_end` | `check-jdc.py --measure` 检查 [观察] |
| 不输入案例标识 | 描述的类型只有字节、数与布尔值 | 类型检查 |
| 读方不看写方 | `JCComp.rdesc` 只接收字节 | 类型检查 |
| 不循环推导 | 判定依赖观察，观察依赖描述，描述不依赖判定 | 同第一项 |
| 不退化为答案 | 单侧事实不能表示答案 | `JCComp.answer_not_rect` |
| 不退化为存储全部 | 组合层的下界说明何时必须存储全部写方 | `JCComp.comp_writer_bound` |

## 10. 可推导性矩阵（JDC20）

登记在 `derivability` 字段。状态取 PROVED、CONDITIONAL、REFUTED、OPEN。

| 候选 | 项目 | 来自 | 状态 | 依据 | 剩余限制 |
| --- | --- | --- | --- | --- | --- |
| T₁ | 写方区间 | MF-01 | PROVED | `JCComp.t1_derived` | — |
| T₁ | 读方起点与终点 | MF-02 | PROVED | `JCComp.t1_derived`、`JCComp.dsl_valid` | 只在合成语言中 |
| T₁ | 读方起点与终点 | MF-03 | REFUTED | `JCComp.consumption_not_enough` | — |
| T₁ | 组合 | MF-01、MF-02、MF-04 | CONDITIONAL | `JCComp.dsl_comp`、`JCComp.keyed_comp` | 键的必要性（CO-06） |
| T₁ | 组合，只用边界 | MF-01、MF-02 | REFUTED | `JCComp.comp_gap`、`JCComp.dsl_needs_delims` | — |
| T₀ | 观察 `obs_pair` | 组件描述 | OPEN | CO-01 | Profile v3 没有组件层 |
| T₂ | 判定 | 上下界 | CONDITIONAL | `JCBound.judge_ne_best`、`JCBound.t2_on_t1` | 依据（CO-02）；组件合法的系统类（CO-07） |
| T₂ | 判定，T₀ 完整接口 | 上下界 | REFUTED | `JCComp.t2_if2_unsound` | — |

## 11. 剩余义务

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| CO-01 | 组件描述语言 | 合成原型完成；真实组件的描述未决 |
| CO-03 | 键与组合规则 | 键的充分条件完成；上下界的组合规则未做 |
| CO-06 | 受限读方类上键的必要性 | 新增 |
| CO-07 | 组件合法的系统类上 T₂ 的最强性 | 新增 |
| CO-02、CO-04、CO-05 | 不变 | 见上轮 |

下一步建议先做 CO-06：它决定 T₁ 的组合层能小到什么程度。CO-02 仍在其后。[决策，待研究负责人确认]

## 12. 局限

- 组合语义是合成的：一个写方，一个读方，顺序读取，读方只接收字节。没有并发、缓冲区边界或多个连接。
- 合成语言的表达范围见第 5 节；真实读方是否属于有小键的类，本轮不回答。
- 读方下界有末尾报文的例外（第 6 节）。
- 写方下界要求至少两条报文。
- 没有历史解释成绩（CO-04）。

## 13. 检查

`make check-jdc`：登记表的接口、事实、审计与矩阵字段齐全，引用的定理都存在，报告提到全部编号。`check-jdc.py --measure` 另外检查第 9 节的依赖闭包（需要 `nix develop` 与已编译的 theories）。
