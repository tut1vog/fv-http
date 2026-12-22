# JD-II-B：系统级解释能力与计算边界（JD21–JD30）

2026-12-22。第二阶段 JD-II 的后半部分。问题是：**在什么条件下，执行级充分的 HTTP 抽象能够提升为系统级充分且有效可判定的抽象？**

本轮承接 OQ-08 与 RO-05（[`jd-ii-a-v1.md`](jd-ii-a-v1.md)），同时完成交叉评审的 JD-F08。新增 `theories/JDLift.v`，不含公理；MT 已有的一般结果（`MTContext` 的过度与不足近似、`MTSystem` 的系统性质传递、`MTFinite` 的列表、`MTRelDec` 的逐点与一致判定）没有重证，本轮只补它们没有覆盖的部分：**单个存在性性质**的层次，而不是全部性质或全部观察。登记在 [`evidence/jd/round-3/system.json`](../evidence/jd/round-3/system.json)，`scripts/check-jd.py` 核对每个引用。

每条结论标明性质：**[证明]**、**[观察]**、**[假设]**、**[决策]**，含义同 [`jd-v1.md`](jd-v1.md)。

## 0. 结论

1. **系统级精确性比行为等价弱得多。** 对一个存在性目标，系统级正确恰好是两项单向保证同时成立：真实违反都出现在抽象系统中（Catches），抽象违反都有真实对应（Grounded）（`JDLift.propeq_iff`）。完整行为等价是它的充分条件，不是必要条件（`JDLift.levels_strict`）。所以候选设计不必追求完整行为精确。[证明]
2. **过度近似只缺一项。** 精化给出 α(U) ⊆ S 时，「无违反」自动可靠；系统级正确**等价于** Grounded（`JDLift.weakest`）。JD-II-A 用的逐点条件（`JDSystem.bad_real`：每个违反的抽象观察都在像中）只是便于证明的充分条件，不必要（`JDLift.pointwise_not_needed`）。[证明]
3. **上下界给出可靠的三分。** 已知 L ⊆ α(U) ⊆ H 时：L 有违反则真实有，H 无违反则真实无，两者答案一致时都精确（`JDLift.two_sided`）。不一致时的处理归 JD-C 的候选比较。[证明]
4. **计算的困难来自系统的表示方式，不来自性质。** 两个目标在单条执行上都有布尔判定。系统按显式列表给出时判定可计算；只知道「数学上有限」时，统一判定蕴含排中律（`JDLift.finite_not_decidable`）；按自然数枚举给出时，统一判定蕴含 LPO（`JDSystem.can_lpo`），而肯定答案总能搜索得到（`JDLift.can_search`）。[证明]
5. **T₀ 的系统级保证大多是单向的。** 带缓冲后端与 profile 读取器行为等价（两者共享读取器）；HAProxy 分阶段模型与 Profile v3 的精化关系只给出过度近似，也就是只有「无违反」可靠。历史现象都是「能够发生」，需要的正是 T₀ 缺的那一项：Grounded。EVAL 的条件推导都是固定实例，对固定的模型系统是 Grounded，推不出实现类（第 9 节）。[证明与观察]

## 1. 研究对象（JD21）

| 对象 | 定义 |
| --- | --- |
| 具体系统 | D1 中执行的集合 U ⊆ `JDDomain.Legal` |
| 抽象系统 | 观察的集合 S，与 U 经观察 α 相关 |
| 目标 | 存在性 `JDSystem.Can Q U`：有没有一条执行违反 Q |
| 执行级前提 | 在 W 上 Q x ↔ Q_O(α x)（`MTSufficiency.ObsSufficient`） |

系统的表示方式分七类（第 10 节矩阵的行）：单条执行（R1），显式列表或可判定成员加覆盖列表（R2），数学上有限而没有列表（R3），自然数枚举（R4），过度近似（R5），不足近似（R6），上下界（R7）。可达运行的集合（`MTHttpCrit.HReachR`）属于 R4。[决策]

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

## 7. 有限与有效有限（JD27）

数学上有限，不等于能列出来。

- 系统 `dup P`：agree，以及在命题 P 成立时加上 split4。它**不是不可列的**（`JDLift.nn_listed`），但能列出它恰好等于判定 P（`JDLift.listed_iff_lem`），它是否违反 Q-CROSS 也恰好是 P（`JDLift.can_dup`）。[证明]
- 所以：若对每个「不是不可列」的系统都能判定 Q-CROSS 是否可能违反，则每个命题都可判定（`JDLift.finite_not_decidable`）。[证明]
- 反过来，成员可判定并给出一个覆盖列表，判定就可计算（`JDLift.covered_dec`）；MT 的 `MTFinite.listed_exact` 是同一事实的一般形式。[证明]

结论：系统的表示必须带着列表（或生成它的程序），「有限」这个数学性质不够。[决策]

## 8. 系统级判定的逻辑边界（JD28）

三种意义要分开：

| 意义 | 内容 | 依据 |
| --- | --- | --- |
| 经典存在性 | 「有没有违反的执行」总有真假，但不给出判定 | —（经典逻辑中平凡） |
| 构造性判定 | 对所有枚举统一判定，蕴含 LPO；对「不是不可列」的系统，蕴含排中律 | `JDSystem.can_lpo`、`JDLift.finite_not_decidable` |
| 有效算法 | 闭合、无公理的 Rocq 项；单条执行与显式列表上有 | `JDDomain.qcross_dec`、`JDLift.covered_dec` |

肯定答案在枚举上总能搜索得到：已知存在违反时，按自然数顺序检查就能找到它（`JDLift.can_search`、`cross_search`、`end_search`）。所以困难全在否定答案「不会发生」上。[证明] LPO 是构造性逻辑上的界，**不是**图灵不可判定性的证明；Rocq 内部没有可计算性理论。[决策]

困难的来源：两个目标在单条执行上都有布尔判定，不随表示改变；困难都来自系统的表示方式（第 10 节矩阵的列 decision）。[证明]

## 9. 映射回 T₀（JD29）

| 编号 | T₀ 中的对象 | 层次 | 值 | 依据 |
| --- | --- | --- | --- | --- |
| T0-1 | 带缓冲后端与 profile 读取器 | BehEq | PROVED | `MTHttpBuf.buf_traceeq`、`buf_ctx`；两者共享读取器，精确性在连接管理一层 |
| T0-2 | HAProxy 分阶段模型 | Catches | PROVED | `MTHttpHap.hap_simto`、`hap_over` |
| T0-3 | HAProxy 分阶段模型 | Grounded | OPEN | 反向包含未证（[`mt-v4.md`](mt-v4.md)）；RS-01 |
| T0-4 | Profile v3 的精化关系 `P3Refine.ObsLe` | Catches | PROVED | 观察包含只给单向保证（`MTSystem.transfer_all_iff`、`no_converse_spurious`） |
| T0-5 | EVAL 的固定实例条件推导 | Grounded | CONDITIONAL | 对固定的模型系统成立，推不出实现类；RS-03 |
| T0-6 | 可达运行的集合 `MTHttpCrit.HReachR` | 判定 | REFUTED | 按枚举理解：正答可搜索，统一判定蕴含 LPO |

T₀ 已满足：执行级充分（JD-II-A，限 `Exact` 子域）、带缓冲后端的行为等价、各精化关系的 Catches。条件满足：固定实例上的 Grounded。缺失：实现类上的 Grounded（RS-01、RS-03），有界研究域的显式列表（RS-04）。[观察]

这与 EVAL-V 的结果一致：条件推导 8/46 全部是固定实例，独立解释 0/46。从本轮的角度看，原因之一是 T₀ 的系统级保证朝着「不会发生」的方向，而历史现象要的是「能够发生」。[观察与假设]

## 10. 系统级能力矩阵（JD30）

列：「无违反」可靠、「有违反」可靠、存在性答案精确、构造性判定、肯定答案可搜索。

| 行 | 系统表示 | 无违反可靠 | 有违反可靠 | 精确 | 判定 | 搜索 |
| --- | --- | --- | --- | --- | --- | --- |
| R1 | 单条执行 | PROVED | PROVED | PROVED | PROVED | NOT_APPLICABLE |
| R2 | 显式列表；可判定成员加覆盖列表 | PROVED | PROVED | PROVED | PROVED | PROVED |
| R3 | 数学上有限，没有列表 | NOT_APPLICABLE | NOT_APPLICABLE | NOT_APPLICABLE | REFUTED | REFUTED |
| R4 | 自然数枚举（可达运行） | NOT_APPLICABLE | NOT_APPLICABLE | NOT_APPLICABLE | REFUTED | PROVED |
| R5 | 过度近似 | PROVED | CONDITIONAL | CONDITIONAL | CONDITIONAL | CONDITIONAL |
| R6 | 不足近似 | CONDITIONAL | PROVED | CONDITIONAL | CONDITIONAL | PROVED |
| R7 | 上下界 | PROVED | PROVED | CONDITIONAL | CONDITIONAL | CONDITIONAL |

R1 至 R4 是真实系统本身的表示，可靠性不成问题，标 NOT_APPLICABLE 的格指「不涉及近似」；判定一列的 REFUTED 指统一的构造性判定蕴含 LPO 或排中律。R5 至 R7 的条件：R5 要 Grounded，R6 要 Catches，R7 要上下界答案一致；判定与搜索取决于近似系统本身按哪一行给出。每格的依据见 `system.json`。

**剩余义务**

| 编号 | 内容 |
| --- | --- |
| RS-01 | 对 T₀ 中只有过度近似的抽象证明 Grounded，或给出虚假违反的实例（原 RO-05） |
| RS-02 | 以见证给出的抽象（固定实例），说明其「无违反」结论不成立的范围 |
| RS-03 | 把固定实例的 Grounded 推广到实现类：对一类实现给出不足近似 |
| RS-04 | 有界的 D1（字节数不超过 n）给出显式列表，把 R4 化为 R2 |

## 11. 对研究负责人四个问题的回答

1. **系统级解释需要多强的精确性？** 对一个存在性目标，只需 PropEq，即 Catches 与 Grounded；不需要完整行为等价。在过度近似之上，只需 Grounded。[证明]
2. **哪些困难来自表示方式，哪些来自性质？** 本轮两个目标在单条执行上都可判定；困难全部来自系统的表示（列表、有限而无列表、枚举）。困难集中在否定答案上，肯定答案可搜索。[证明] 对别的目标（例如需要无限执行才能判断的性质），这个结论未必成立。[假设]
3. **是否存在比 T₀ 更简单、仍有充分性潜力的候选？** 本轮给出的方向：直接以上下界（R7）为对象的候选，只需证明两个单向包含，而不需要行为等价；这正是 JD-C 的 T₂。是否「更简单」，要在 JD-C 的复杂度维度下比较。[假设]
4. **不同候选之间能否建立严格的能力比较？** 第 2 节的四个层次在单个目标上已经严格分开（`JDLift.levels_strict`），可以作为候选比较中「系统级」一维的序。[证明与决策]

## 12. 局限

- 只研究存在性目标；安全性（全称）是对偶，MT 已有。
- 例子都是 D1 中最小的执行；没有对真实实现的系统证明 Grounded。
- LPO 与排中律是构造性逻辑的界，不是可计算性理论中的不可判定性。
- 有界 D1 的显式列表（RS-04）没有构造。
- 本轮没有外部审阅。

## 13. 检查

- `theories/JDLift.v`：不含 `Admitted` 与公理。
- `python3 scripts/check-jd.py`：系统级矩阵每格取五个值之一，每个引用的定理存在，OPEN 都指向剩余义务，表中的行、T₀ 映射与义务都出现在本文中。
