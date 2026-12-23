# JD-II-B：系统级解释能力与计算边界（JD21–JD30）

2026-12-22。第二阶段 JD-II 的后半部分。问题是：**在什么条件下，执行级充分的 HTTP 抽象能够提升为系统级充分且有效可判定的抽象？**

本轮承接 OQ-08 与 RO-05（[`jd-ii-a-v1.md`](jd-ii-a-v1.md)），同时完成交叉评审的 JD-F08。新增 `theories/JDLift.v`，不含公理；MT 已有的一般结果（`MTContext` 的过度与不足近似、`MTSystem` 的系统性质传递、`MTFinite` 的列表、`MTRelDec` 的逐点与一致判定）没有重证，本轮只补它们没有覆盖的部分：**单个存在性性质**的层次，而不是全部性质或全部观察。登记在 [`evidence/jd/round-3/system.json`](../evidence/jd/round-3/system.json)，`scripts/check-jd.py` 核对每个引用。

**同日按交叉评审修订（JD-F11–F14）**：T0-6 由 REFUTED 改为 OPEN，一般枚举与 HTTP 可达执行分开（JD-F11）；「有限」分成四种，两个目标都覆盖（JD-F12）；近似系统上的搜索改为 CONDITIONAL（JD-F13）；评价记录中 `Exact` 的统计修正（JD-F14，见 [`jd-ii-a-v1.md`](jd-ii-a-v1.md) 第 3 节）。改动之处在第 0、1、7 至 10 节与第 11 节之后的「阶段闭合」。原文见 PR #530 的 `710b016`。**研究负责人决定：完成这些修订后 JD-II-B 阶段性闭合，不展开 JD31–JD40。**

每条结论标明性质：**[证明]**、**[观察]**、**[假设]**、**[决策]**，含义同 [`jd-v1.md`](jd-v1.md)。

## 0. 结论

1. **系统级精确性比行为等价弱得多。** 对一个存在性目标，系统级正确恰好是两项单向保证同时成立：真实违反都出现在抽象系统中（Catches），抽象违反都有真实对应（Grounded）（`JDLift.propeq_iff`）。完整行为等价是它的充分条件，不是必要条件（`JDLift.levels_strict`）。所以候选设计不必追求完整行为精确。[证明]
2. **过度近似只缺一项。** 精化给出 α(U) ⊆ S 时，「无违反」自动可靠；系统级正确**等价于** Grounded（`JDLift.weakest`）。JD-II-A 用的逐点条件（`JDSystem.bad_real`：每个违反的抽象观察都在像中）只是便于证明的充分条件，不必要（`JDLift.pointwise_not_needed`）。[证明]
3. **上下界给出可靠的三分。** 已知 L ⊆ α(U) ⊆ H 时：L 有违反则真实有，H 无违反则真实无，两者答案一致时都精确（`JDLift.two_sided`）。不一致时的处理归 JD-C 的候选比较。[证明]
4. **计算的困难来自系统的表示方式，不来自性质。** 两个目标在单条执行上都有布尔判定。系统按显式列表给出时判定可计算；只证明了列表存在时，只得到命题层的答案，没有算法；只知道列表存在性的双重否定时，统一判定蕴含排中律（`JDLift.finite_not_decidable`）；对任意合法执行枚举统一判定蕴含 LPO（`JDSystem.can_lpo`），而在有效枚举上肯定答案总能搜索得到（`JDLift.can_search`）。这些都是对一般表示类的结论；具体的 HTTP 可达执行类是否可判定仍未确定（T0-6）。[证明]
5. **T₀ 的系统级保证大多是单向的。** 带缓冲后端与 profile 读取器行为等价（两者共享读取器）；HAProxy 分阶段模型与 Profile v3 的精化关系只给出过度近似，也就是只有「无违反」可靠。历史现象都是「能够发生」，需要的正是 T₀ 缺的那一项：Grounded。EVAL 的条件推导都是固定实例，对固定的模型系统是 Grounded，推不出实现类（第 9 节）。[证明与观察]

## 1. 研究对象（JD21）

| 对象 | 定义 |
| --- | --- |
| 具体系统 | D1 中执行的集合 U ⊆ `JDDomain.Legal` |
| 抽象系统 | 观察的集合 S，与 U 经观察 α 相关 |
| 目标 | 存在性 `JDSystem.Can Q U`：有没有一条执行违反 Q |
| 执行级前提 | 在 W 上 Q x ↔ Q_O(α x)（`MTSufficiency.ObsSufficient`） |

系统的表示方式分九类（第 10 节矩阵的行）：单条执行（R1），显式列表（R2），覆盖列表加可判定成员（R2b），已证明列表存在（R3），列表存在性的双重否定（R3b），任意自然数枚举（R4），过度近似（R5），不足近似（R6），上下界（R7）。R4 的结论针对全部合法执行的枚举；可达运行的集合（`MTHttpCrit.HReachR`）是它的一个子类，R4 的否定结论**不**传给它（JD-F11）：从一个大类不能一致判定，推不出它的子类也不能。要把可达运行写成 R4 的形式，还要构造有效的枚举（有效性）并证明它列出全部可达运行（完备性），见 RS-05。[决策]

## 2. 系统级充分性的层次（JD22）

| 层次 | 含义 | 定义 | MT 中的一般形式 |
| --- | --- | --- | --- |
| BehEq | 抽象系统就是真实系统的像（完整行为等价） | `JDLift.BehEq` | `MTSystem.exact_all_iff`，`MTContext.exact_iff` |
| PropEq | 存在性答案一致（性质等价） | `JDLift.PropEq` | — |
| Catches | 真实违反都出现：「无违反」可靠 | `JDLift.Catches` | `MTContext.over_safe` |
| Grounded | 抽象违反都真实：「有违反」可靠 | `JDLift.Grounded` | `MTContext.under_viol` |

关系（全部 [证明]）：

- BehEq ⇒ PropEq（`JDLift.beheq_propeq`），反之不成立：{split4} 与 {split4, skip2} 对 Q-CROSS 的答案相同，系统不同（`JDLift.levels_strict`）。
- PropEq ⇔ Catches ∧ Grounded（`JDLift.propeq_iff`）。
- Catches 与 Grounded 互不蕴含（`JDLift.levels_strict` 的前两项）。

MT 的 `exact_all_iff` 说的是「对**每个**抽象谓词都双向传递」恰好是像相等。本轮的对象是**一个**目标，所以精确性要求降为 PropEq，严格弱于 BehEq。这是候选设计可以利用的余地。[决策]

## 3. 存在性保持的最弱条件（JD23，JD-F08）

| 条件 | 性质 | 依据 |
| --- | --- | --- |
| PropEq 本身 | 必要且充分（定义） | — |
| 过度近似时的 Grounded | 必要且充分 | `JDLift.weakest` |
| 逐点：S 中每个违反的观察都在像中 | 充分，不必要 | `JDLift.pointwise_grounded`、`JDLift.pointwise_not_needed` |
| BehEq | 充分，不必要 | `JDLift.beheq_propeq`、`JDLift.levels_strict` |

逐点条件不必要的例子：真实系统 {split4}，抽象系统 {split4, skip2}，skip2 违反 Q-CROSS 却不在像中；但存在性答案仍然一致，因为 split4 已经违反。逐点条件要求每个抽象违反都对应真实执行，PropEq 只要求有一个。[证明]

## 4. 过度近似（JD24）

- 由单向精化 α(U) ⊆ S 可以得到：抽象系统无违反 ⇒ 真实系统无违反（`JDLift.over_catches`、`JDSystem.over_safe`）。[证明]
- 得不到：抽象系统有违反 ⇒ 真实系统有违反（`JDSystem.over_spurious`）；它恰好等价于 Grounded（`JDLift.weakest`）。[证明]
- 安全性（「所有执行满足」）是对偶情形，MT 已有：`MTSystem.transfer_one_way`、`MTSystem.no_converse_spurious`。

## 5. 不足近似（JD25）

- 由 S ⊆ α(U) 可以得到：抽象系统有违反 ⇒ 真实系统有违反（`JDLift.under_grounded`）。[证明]
- 得不到：抽象系统无违反 ⇒ 真实系统无违反。真实系统 {agree, split4}、抽象系统 {agree}，抽象无违反，真实有（`JDLift.levels_strict`）。[证明]
- 与过度近似对称：过度近似支持「不会发生」，不足近似支持「能够发生」。历史现象几乎都是「能够发生」（[`jd-v1.md`](jd-v1.md) 第 5 节），需要的是不足近似。[决策]

## 6. 双向近似（JD26）

已知下界 L 与上界 H，L ⊆ α(U) ⊆ H（`JDLift.two_sided`）：

- L 有违反 ⇒ 真实系统有违反；
- H 无违反 ⇒ 真实系统无违反；
- L 与 H 的答案一致 ⇒ 两者的答案都与真实系统一致。

答案不一致时，同一对上下界与两种真实答案都相容，判定只能给出「未定」；这部分（三值候选的可靠性、未定的不可避免）由 JD-C 线程作为候选 T₂ 研究，本轮不重复。[决策]

## 7. 有限与有效有限（JD27，JD-F12）

数学上有限，不等于能列出来。「有限」分四种，强弱依次递减（全部 [证明]）：

| 表示 | 定义 | 能得到什么 | 依据 |
| --- | --- | --- | --- |
| 显式列表（R2） | 给出列表本身：`JDLift.ExactL`（一个值，不是命题） | 算法：`{Can} + {¬Can}` | `JDLift.explicit_dec`、`JDSystem.can_listed` |
| 覆盖列表加可判定成员（R2b） | 给出一个覆盖列表，成员可判定 | 算法 | `JDLift.covered_dec`；一般形式 `MTFinite.listed_exact` |
| 已证明列表存在（R3） | `JDLift.Listed`：∃ 列表（命题） | 命题层的 `Can ∨ ¬Can`，不给出算法 | `JDLift.listed_decides` |
| 列表存在性的双重否定（R3b） | `¬¬Listed` | 对两个目标，这一类上的统一判定蕴含排中律 | `JDLift.finite_not_decidable` |

R3b 的证明：系统 `dup P`（agree，以及在 P 成立时加上 split4）**不是不可列的**（`JDLift.nn_listed`），能列出它恰好等于判定 P（`JDLift.listed_iff_lem`），它是否违反 Q-CROSS、Q-END 都恰好是 P（`JDLift.can_dup`、`JDLift.can_dup_end`）。所以若在每个这样的系统上都能判定任一目标，每个命题都可判定。R3 与 R3b 的表示中没有可以搜索的枚举，搜索一列记为不适用；**不主张**在这些系统上搜索不可能（`dup P` 的肯定答案其实可以直接给出 split4）。

结论：系统的表示必须带着列表（或生成它的程序），「有限」这个数学性质不够。[决策]

## 8. 系统级判定的逻辑边界（JD28）

三种意义要分开：

| 意义 | 内容 | 依据 |
| --- | --- | --- |
| 经典存在性 | 「有没有违反的执行」总有真假，但不给出判定 | —（经典逻辑中平凡） |
| 构造性判定 | 对全部合法执行的枚举统一判定，蕴含 LPO；对列表存在性只有双重否定的系统，蕴含排中律；这些是对一般表示类的结论，不传给子类 | `JDSystem.can_lpo`、`JDLift.finite_not_decidable` |
| 有效算法 | 闭合、无公理的 Rocq 项；单条执行与显式列表上有 | `JDDomain.qcross_dec`、`JDLift.covered_dec` |

肯定答案在有效枚举上总能搜索得到：已知存在违反时，按自然数顺序检查就能找到它（`JDLift.can_search`、`cross_search`、`end_search`）。条件是枚举本身是函数、目标在每个元素上可判定。对近似系统 S，搜到的是 S 中的抽象违反：过度近似时它可能是虚假的；不足近似时它的真实对应存在（`JDLift.under_grounded`），但包含关系 S ⊆ α(U) 本身不给出那条具体执行，除非包含关系附带有效的对应（JD-F13）。所以困难全在否定答案「不会发生」上。[证明] LPO 是构造性逻辑上的界，**不是**图灵不可判定性的证明；Rocq 内部没有可计算性理论。[决策]

困难的来源：两个目标在单条执行上都有布尔判定，不随表示改变；困难都来自系统的表示方式（第 10 节矩阵的列 decision）。[证明]

## 9. 映射回 T₀（JD29）

| 编号 | T₀ 中的对象 | 层次 | 值 | 依据 |
| --- | --- | --- | --- | --- |
| T0-1 | 带缓冲后端与 profile 读取器 | BehEq | PROVED | `MTHttpBuf.buf_traceeq`、`buf_ctx`；两者共享读取器，精确性在连接管理一层 |
| T0-2 | HAProxy 分阶段模型 | Catches | PROVED | `MTHttpHap.hap_simto`、`hap_over` |
| T0-3 | HAProxy 分阶段模型 | Grounded | OPEN | 反向包含未证（[`mt-v4.md`](mt-v4.md)）；RS-01 |
| T0-4 | Profile v3 的精化关系 `P3Refine.ObsLe` | Catches | PROVED | 观察包含只给单向保证（`MTSystem.transfer_all_iff`、`no_converse_spurious`） |
| T0-5 | EVAL 的固定实例条件推导 | Grounded | CONDITIONAL | 对固定的模型系统成立，推不出实现类；RS-03 |
| T0-6 | 可达运行的集合 `MTHttpCrit.HReachR` | 判定 | OPEN | `JDSystem.can_lpo` 是对全部合法执行枚举的结论，不传给这个子类；先要有效、完备的枚举（RS-05）（JD-F11 修订，原为 REFUTED） |

T₀ 已满足：执行级充分（JD-II-A，限 `Exact` 子域）、带缓冲后端的行为等价、各精化关系的 Catches。条件满足：固定实例上的 Grounded。缺失：实现类上的 Grounded（RS-01、RS-03），有界研究域的显式列表（RS-04）。[观察]

这与 EVAL-V 的结果一致：条件推导 8/46 全部是固定实例，独立解释 0/46。从本轮的角度看，原因之一是 T₀ 的系统级保证朝着「不会发生」的方向，而历史现象要的是「能够发生」。[观察与假设]

## 10. 系统级能力矩阵（JD30）

列：「无违反」可靠、「有违反」可靠、存在性答案精确、构造性判定、肯定答案可搜索。

| 行 | 系统表示 | 无违反可靠 | 有违反可靠 | 精确 | 判定 | 搜索 |
| --- | --- | --- | --- | --- | --- | --- |
| R1 | 单条执行 | PROVED | PROVED | PROVED | PROVED | NOT_APPLICABLE |
| R2 | 显式列表 | PROVED | PROVED | PROVED | PROVED | PROVED |
| R2b | 覆盖列表加可判定成员 | PROVED | PROVED | PROVED | PROVED | PROVED |
| R3 | 已证明列表存在，没有给出列表 | NOT_APPLICABLE | NOT_APPLICABLE | NOT_APPLICABLE | CONDITIONAL | NOT_APPLICABLE |
| R3b | 列表存在性的双重否定 | NOT_APPLICABLE | NOT_APPLICABLE | NOT_APPLICABLE | REFUTED | NOT_APPLICABLE |
| R4 | 任意自然数枚举（统一于全部合法执行的枚举） | NOT_APPLICABLE | NOT_APPLICABLE | NOT_APPLICABLE | REFUTED | PROVED |
| R5 | 过度近似 | PROVED | CONDITIONAL | CONDITIONAL | CONDITIONAL | CONDITIONAL |
| R6 | 不足近似 | CONDITIONAL | PROVED | CONDITIONAL | CONDITIONAL | CONDITIONAL |
| R7 | 上下界 | PROVED | PROVED | CONDITIONAL | CONDITIONAL | CONDITIONAL |

R1 至 R4 是真实系统本身的表示，可靠性不成问题，标 NOT_APPLICABLE 的格指「不涉及近似」；R3 的判定只到命题层（`Can ∨ ¬Can`），没有算法；R3b 与 R4 判定一列的 REFUTED 指**在这一整类表示上**统一的构造性判定蕴含排中律或 LPO，不指其中某个具体系统类不可判定。R3、R3b 的搜索不适用，因为表示中没有枚举。R5 至 R7 的条件：R5 要 Grounded，R6 要 Catches，R7 要上下界答案一致；判定取决于近似系统本身按哪一行给出；搜索要求近似系统有有效枚举，搜到的是抽象违反（JD-F13）。每格的依据见 `system.json`。

**剩余义务**

| 编号 | 内容 |
| --- | --- |
| RS-01 | 对 T₀ 中只有过度近似的抽象证明 Grounded，或给出虚假违反的实例（原 RO-05） |
| RS-02 | 以见证给出的抽象（固定实例），说明其「无违反」结论不成立的范围 |
| RS-03 | 把固定实例的 Grounded 推广到实现类：对一类实现给出不足近似 |
| RS-04 | 有界的 D1（字节数不超过 n）给出显式列表，把 R4 化为 R2 |
| RS-05 | 具体 HTTP 可达执行类：构造有效、完备的枚举，再研究这一类上的判定（JD-F11 新增） |

## 11. 对研究负责人四个问题的回答

1. **系统级解释需要多强的精确性？** 对一个存在性目标，只需 PropEq，即 Catches 与 Grounded；不需要完整行为等价。在过度近似之上，只需 Grounded。[证明]
2. **哪些困难来自表示方式，哪些来自性质？** 本轮两个目标在单条执行上都可判定；困难全部来自系统的表示（列表、有限而无列表、枚举）。困难集中在否定答案上，肯定答案可搜索。[证明] 对别的目标（例如需要无限执行才能判断的性质），这个结论未必成立。[假设]
3. **是否存在比 T₀ 更简单、仍有充分性潜力的候选？** 本轮给出的方向：直接以上下界（R7）为对象的候选，只需证明两个单向包含，而不需要行为等价；这正是 JD-C 的 T₂。是否「更简单」，要在 JD-C 的复杂度维度下比较。[假设]
4. **不同候选之间能否建立严格的能力比较？** 第 2 节的四个层次在单个目标上已经严格分开（`JDLift.levels_strict`），可以作为候选比较中「系统级」一维的序。[证明与决策]

## 阶段闭合

研究负责人决定（2026-12-22）：完成 JD-F11–F14 后，JD-II-B 阶段性闭合，暂不安排 JD31–JD40；继续扩展一般系统理论的收益，已低于检验新候选是否有真正解释能力的收益。同日的第二次交叉评审确认 JD-F11–F15 通过验收，JD-II-B 正式阶段性闭合；随附的 JDC-F04（评价程序对写方没有报文的执行与 D1 对齐）在 [`jd-ii-a-v1.md`](jd-ii-a-v1.md) 第 3 节处理。剩余义务的安排：

| 义务 | 安排 |
| --- | --- |
| RS-01 | 保留，具体候选需要时再开展 |
| RS-02 | 保留，纳入候选证据审查 |
| RS-03 | 暂缓实现类推广 |
| RS-04 | 暂缓有界枚举研究 |
| RS-05 | 暂缓（JD-F11 新增） |

## 阶段闭合后的登记：LR 给 JD 的结论（2026-12-23）

研究负责人在 LR-III-A 交叉评审（PR 564）中裁决了 LR 给 JD 的四项建议（[`lr-v4.md`](lr-v4.md) 第 8 节）。JD 按裁决登记在 `evidence/jd/round-3/system.json` 的 `lr_feedback`，`scripts/check-jd.py` 核对它与 LR 的登记一致。本节只登记，不改 JD-II-B 的矩阵，也不改 jdc-contract/1.2。

| 编号 | 裁决 | JD 登记的结论 | 适用范围 | 影响的 JD 条目 |
| --- | --- | --- | --- | --- |
| LE-05 | 有条件接受 | 联合命题的前三项（表达、与两个目标一致、可判定）可以同时成立：观察取 `LRAbs.obs`，安全谓词为两个标志都未置位（`LRAbs.sd_adequate`、`LRAbs.sd_decides`）[证明] | 只在执行按长度给出、控制有限、系统自身积压有界的域上；安全与不安全的系统各有一个实例（`LRAbs.sd_decides_safe`、`LRAbs.sd_decides_unsafe`）。不含历史解释能力，也不含真实组件能否写成这样的系统（OPEN）。只看积压不超过上界的执行时安全，推不出系统安全（`LRAbs.bound_hides`），要另证系统自身满足上界（`LRAbs.runs_all`） | — |
| LE-06 | 不接受作为普遍要求 | 局部完备性是构造精确增量抽象的一组充分条件：满足它就没有假告警（`LRAbs.local_propeq`）[证明] | 不满足不说明候选有误；PropEq（含 Grounded）推不出每一步局部完备（`LRAbs.grounded_not_local`）[证明]。`LRAbs.local_iff` 要求对所有合法状态集合精确。**不作为 JD 或 JDC 的准入条件** [决策] | — |
| LE-07 | 接受为充分性证明方法 | 沿运行逐步检查局部完备，是证明 RS-01（Grounded）的一种方法 | 检查失败不能推出存在假告警；有假告警则必有某一步不局部完备（`LRAbs.alarm_blame`）[证明]。`LRAbs.control_no_alarm` 针对状态为控制加 `obs` 的具体系统，与任意合法操作闭包上的结果分开 | RS-01 |
| LE-08 | 不接受，已撤回 | 积压上界是目前已证明的判定充分条件（`LRAbs.bounded_decides`）[证明]；没有上界时 Q-CROSS、Q-END 的判定性 **OPEN**，应继续研究 | 没有证明「无界 ⟹ 不可判定」，也没有不可判定的归约；状态无限、表示无限不等于不可判定。外部的 CFSM 不可判定结果针对特定通信图上的稳定复合状态问题，不直接适用。「无界时不要寻找统一算法」的建议已撤回 [决策] | T0-6、RS-05 |

**LR-III-B（[`lr-v5.md`](lr-v5.md) 第 8 节）给 JD 的两项**，同样登记在 `lr_feedback`：

| 编号 | 裁决 | JD 登记的结论 | 适用范围 |
| --- | --- | --- | --- |
| LE-13 | 接受 | 异构候选（不交并加适用关系）在 ET-VERDICT 与 ET-EXPLAIN 中都按适用关系评价，分别报告：没有适用子理论的对象、有适用子理论但没有回答的对象、互相矛盾的回答 | 两个可靠的子理论同时适用时不会一是一否（`LRHet.sound_compatible`），矛盾回答说明有子理论不可靠；每个对象都有适用子理论，推不出都有确定回答（`LRHet.domain_not_answer`）[证明]。依次询问的可判定条件见 `LRHet.covered_decides`，不要求任何子理论完整。TD 的 LE-10 标签审计通过只说明标签不编码答案，不代表历史证据独立，后者仍按 RQ-23、RQ-25 审查 |
| LE-14 | 有条件接受 | 候选声称联合解释时，要给出同一个对象上的共同解释：接口取值相同不够，还要给出实现它们的共同对象 | 只用于声称联合解释的任务。各自有解释推不出共同解释（`LRHet.glue_not_each`）；`LRHet.glue_iff` 只到接口相容，接口相容推不出有共同对象（`LRHet.coarse_interface`）；有共同对象的充要条件是 `LRHet.realizable_iff` [证明]。共同对象存在是数学条件，历史解释是否成立仍要 ET-EXPLAIN 的证据 |

**LR-III-C（[`lr-v6.md`](lr-v6.md) 第 5 节）给 JD 的一项**：

| 编号 | 裁决 | JD 登记的结论 | 适用范围 |
| --- | --- | --- | --- |
| LE-20 | 接受 | 联合解释分四层登记，并写明停在哪一层：各自有解释（LV-14）、接口相容（LV-15）、有共同对象（LV-16）、所有共同解释一致（LV-17）（`LRComp.levels`） | 「所有解释一致」必须同时给出一个共同解释，否则真空成立（`LRComp.certain_vacuous`）；三个以上的理论要给出整体的共同对象：逐对有共同对象推不出全体有（`LRComp.pairwise_not_all`），成链时逐对接口相容也不够（`LRComp.weak_chain`），投影一致才够（`LRComp.strong_chain`）[证明]。有了全局取值还要另证有合法执行实现它。数学层次与证据维度（事实来源、独立性、事实完整度、历史结论可信程度）分开登记，共同对象存在不自动成为历史解释（RQ-23 至 RQ-27）[决策] |

**LR-IV-A（[`lr-v7.md`](lr-v7.md)）给 JD 的两项**：

| 编号 | 裁决 | JD 登记的结论 | 适用范围 |
| --- | --- | --- | --- |
| LE-24 | 接受 | ET-EXPLAIN 中，候选经过压缩后 Strong 增加不直接计为解释能力提高：先排除竞争解释被误删，再说明有没有新增没有具体对象的解释 | 每个保留下来的解释判断都不变，推不出 Strong 不变：删去竞争解释可以制造虚假的 Strong（`LRExpl.fake_strong`），也可以失去 Strong（`LRExpl.lost_strong`）；删去一个理论而案例、机制、假设范围不变，也推不出整族 Strong 不变（`LRExpl.drop_fake_strong`）[证明]。精确取像的充要条件只在判断取为抽象判断的回拉时成立（`LRExpl.some_exact`、`LRExpl.every_exact`） |
| LE-25 | 部分采纳 | 两类任务的报告把判断、Weak、Strong、机制、事实依据、报文来源分项列出，只要求适用于该任务的维度 | 判断保持推不出机制、报文来源或事实依据保持（`LRExpl.levels_free`、`LRExpl.http_joint_source`、`LRExpl.verdict_not_why`）[证明]。事实依据与报文来源是两个概念，二者的对应没有建立（OPEN）。只是报告方式，jdc-contract/1.2 不改 [决策] |

**严格增益判据（研究负责人 2026-12-23，LR-III-C 评审）。** JD 吸收 `LRComp.gain_iff`：理论族非空，且对每个成员 i 都有另一个成员 j 与对象 d，d 在 j 的回答范围内而不在 i 的回答范围内，联合才对每个成员有严格增益 [证明]。`LRComp.Gain` 本身要求理论族非空（LR-F30），空族不算有增益。登记在 `system.json` 的 `gain_criterion`。候选比较时分别计算、分别报告五种范围增益，不合并：

| 编号 | 范围 |
| --- | --- |
| GR-APPLY | 适用范围 |
| GR-ANSWER | 确定回答范围 |
| GR-SAFE | 安全保证范围 |
| GR-QUESTION | 解释问题范围 |
| GR-HISTORY | 历史案例解释范围 |

没有增加安全判定范围的理论仍可能增加解释范围。GR-HISTORY 只在 ET-EXPLAIN 的证据上计算，不由数学回答范围推出。严格互补只说明现有理论族之间互补，不说明不存在一个单独理论达到联合能力（D1 上 `LRComp.d1_one_number` 就是这样的例子）；「任何单个抽象都达不到联合能力」不作为研究目标。`LRComp.prune` 给出的是包含意义下不可再删的子族，不一定基数最小、唯一、成本最低，也不一定保持解释内容（`LRComp.irreducible_not_smallest`）。五种范围增益是比较报告的内容，不是新的提交字段或比较维度，jdc-contract/1.2 不变 [决策]。

JD 的登记里原来没有「无界即不可判定」的表述：T0-6 已是 OPEN（第 9 节），第 12 节写明 LPO 与排中律是构造性逻辑的界，不是不可判定性。本次在 T0-6、RS-01、RS-05 的条目上加了上述注释。LE-01 至 LE-04、LE-09 至 LE-12、LE-15 至 LE-19、LE-21 至 LE-23 归 TD 登记；LE-26（不采纳）是给 EB 的。

## 12. 局限

- 只研究存在性目标；安全性（全称）是对偶，MT 已有。
- 例子都是 D1 中最小的执行；没有对真实实现的系统证明 Grounded。
- LPO 与排中律是构造性逻辑的界，不是可计算性理论中的不可判定性；它们是对整类表示的结论，具体系统类（如 HTTP 可达执行）的判定没有研究（RS-05）。
- 有界 D1 的显式列表（RS-04）没有构造。
- 本轮没有外部审阅。

## 13. 检查

- `theories/JDLift.v`：不含 `Admitted` 与公理。
- `python3 scripts/check-jd.py`：系统级矩阵每格取五个值之一，每个引用的定理存在，OPEN 都指向剩余义务，表中的行、T₀ 映射与义务都出现在本文中。
