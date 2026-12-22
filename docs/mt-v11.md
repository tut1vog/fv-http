# MT-IV-B：有限、有界与无限语义（MT-F30–MT-F33、MT101–MT110）

「组件有限」「状态有限」「轨迹有限」「观察有限」「执行有界」和「可判定」在工程讨论里常被混用。本阶段给出它们之间的形式化关系，只用一般抽象模型和合成实例。

新增文件：`theories/MTFinite.v`（基础文件，只复用 `PFLogic`、`MTDecision`、`MTSufficiency`、`MTEffPres` 及其依赖）与 `theories/MTFinInst.v`（实例文件，复用 `MTToy`）。MT-F30–MT-F33 的定理在 `theories/MTEffPres.v`，复审更正写在 [`mt-v10.md`](mt-v10.md)。没有 `Admitted`，没有新的全局公理；原有定义不变。

## 0. 结论

1. **任何一种单独的有限性都不自动给出可判定性**，下面的矩阵列出各自需要的附加数据。
2. **可判定性质总有有限的充分抽象，难点在别处。** 性质有布尔过程时，以判决值为观察就是充分的两值抽象（`MTFinite.verdict_abstraction`）。安全等价于「像中没有 `false`」。但要对一切监视系统列出**实际出现**的抽象值，就推出有限全知原则（`MTFinite.image_listing_lpo`）。所以要问的不是「是否存在有限抽象」，而是「抽象是否可计算、它的可达值是否可列出」。
3. **无限内部行为可以有有限的充分抽象。** 单状态循环有无穷多条执行，长度奇偶这个两值观察对「长度为偶」充分（`MTFinite.parity_sufficient`）。
4. **有限状态的不变量可判定。** 后继函数有限、状态相等可判定、状态有列表时，「每个可达状态都好」有闭合的布尔过程（`MTFinite.reach_dec`），不需要轨迹有限。
5. **逻辑上界与上界函数是不同的要求。** 上界条件可判定时，逐点存在给出上界函数（`MTFinite.data_bound`）。一般情况下，即使逐点上界在排中律下存在（`MTFinite.pointwise_bound_lem`），要求对每个监视谓词都有上界函数就推出有限全知原则（`MTFinite.uniform_bound_lpo`）。这两条是逻辑强度与构造条件：排中律本身就推出有限全知原则，所以它们不构成严格的计算分离。逐点存在、统一数学函数、统一有效过程是三件事；「没有可计算的上界函数」在建立合适的计算模型前记为 OPEN（[`mt-v12.md`](mt-v12.md) 第 7 节）。

## 1. MT101：分类

系统是执行集合；迁移系统 `MTFinite.TS` 的执行是它能读出的字母串。

| 名称 | 定义 | 是否带数据 |
| --- | --- | --- |
| FiniteComponents | 组件数量有限（`Universe` 的 `arity`） | — |
| FiniteAlphabet / FiniteStates | `MTFinite.Listed` 于字母或状态类型 | `Prop` |
| FiniteReachable / FiniteTraces | `Listed` 于可达状态或执行集合 | `Prop` |
| FiniteObservations | `Listed` 于 `MTFinite.image` | `Prop` |
| BoundedLength | `MTFinite.BoundedLength`：统一长度上界 | `Prop` |
| EffectiveBound | 上界函数（`MTFinite.data_bound` 的结果） | 数据 |
| EffectiveEnumeration | `MTFinite.Listing`、`MTFinite.ExactListing` | 数据 |

「有某个列表包含所有元素」只是数学上的有限性。它不给出列表，也不给出精确列表。

## 2. 有限性蕴含与分离矩阵

| 前提 | 结论 | 状态 | 定理 |
| --- | --- | --- | --- |
| 状态、字母有限 | 执行有限 | DISPROVED | `MTFinite.fin_states_not_fin_traces` |
| 字母有限 | 可达状态有限 | DISPROVED | `MTFinite.fin_alpha_not_fin_states` |
| 每条执行有限 | 存在统一长度上界 | DISPROVED | `MTFinite.each_finite_not_bounded` |
| 可达状态有限 | 状态类型有限 | DISPROVED | `MTFinite.fin_reach_not_fin_type` |
| 执行有限 | 状态类型有限 | DISPROVED | `MTFinite.fin_traces_not_fin_type` |
| 执行有限 | 长度有界 | PROVED | `MTFinite.listed_bounded` |
| 长度有界 + 字母有限 | 执行有限 | PROVED | `MTFinite.bounded_listed`、`MTFinite.bounded_listing` |
| 执行有限 | 观察有限 | PROVED | `MTFinite.listed_image` |
| 观察有限 | 执行有限 | DISPROVED | `MTFinite.obs_not_traces` |
| 观察有限 | 内部状态有限 | DISPROVED | `MTFinite.obs_not_states` |
| 观察有限 | 观察充分 | DISPROVED（两者是不同的义务） | `MTFinite.finite_obs_insufficient` |
| 单个组件 | 状态有限 | DISPROVED | `MTFinite.one_component_infinite` |
| 长度有界（字母无限） | 执行有限 | DISPROVED | `MTFinite.bounded_infinite_alphabet` |
| `Listed`（有限覆盖） | 存在覆盖列表 | PROVED（即定义） | — |
| `Listed` + 成员布尔可判定 | 存在精确列表（`Prop`） | PROVED | `MTFinite.listed_exact` |
| `Listing` 数据 + 成员布尔可判定 | `ExactListing` 数据 | PROVED | `MTFinite.exact_of_listing` |
| `ExactListing` | 覆盖且可靠的枚举数据 | PROVED | `MTFinite.listing_of_exact` |

本文的「有限」取有限覆盖的意义（`Listed` 允许列表含多余元素）。重复与顺序不影响对列表的判决（`MTFinite.forallb_same`）。空集合被 `Listed` 接受，不需要非空假设。

## 3. 有限性到可判定性的附加条件矩阵

| 有限性 | 还需要什么 | 结果 |
| --- | --- | --- |
| 组件数量有限 | 各组件的行为仍任意 | 不给出任何判定（MT-III 的反例） |
| 每次输入有限 | 语义对输入集合的全称量化 | 不给出判定 |
| 执行有限 | 有效枚举（`MTDecision.Enum`）与可判定判决（`MTDecision.VerdictDec`） | 判定（`MTDecision.enum_decidable`） |
| 执行有界 | 同上 | 有界判定与可计算截断界（`MTFinite.enum_bounded`、`MTFinite.enum_cutoff`、`MTFinite.enum_cutoff_decides`） |
| 每个固定界可判定 | 一个可计算的截断界 | 判定（`MTDecision.bounded_cutoff`）；没有截断界时仍有无限全称量词（`MTDecision.all_bounds_safe`） |
| 状态有限 | 后继函数、状态相等、状态列表、初始列表、可判定的状态性质 | 可达不变量判定（`MTFinite.reach_dec`） |
| 状态有限，历史性质 | 性质要能化为状态性质（如与监视器取积） | 一般不是末状态的函数（`MTFinite.history_not_state`）；乘积构造本文未做（OPEN） |
| 观察有限 | 观察上的性质要有计算表示（`MTFinite.ObsRep`），不只是 `ObsSufficient` | 逐条判定（`MTFinite.obs_rep_pointwise`） |
| 观察有限，判定「所有执行都好」 | `ObsRep` 加像的精确列表（充分条件，不是必要条件） | `MTFinite.obs_rep_safety`；若要对任意性质从后两项加观察充分性统一得到判定数据，至少要承担排中律的逻辑强度（`MTFinite.obs_listing_not_decision`，不是不可计算性结论）；列出像一般推出有限全知原则（`MTFinite.image_listing_lpo`） |
| 数学上的上界存在 | 上界函数 | 上界条件可判定时由搜索取得（`MTFinite.data_bound`），否则需另给 |

## 4. 计算依据与逻辑依赖矩阵

| 结果 | 类型 | 经典依赖 | 闭合实例与求值 |
| --- | --- | --- | --- |
| `MTFinite.reach_dec` | 数据（`sig`），透明 | 无 | `MTFinite.three_safe`（`vm_compute`） |
| `MTFinite.data_bound` | 数据，透明 | 无 | 无单独实例 |
| `MTFinite.bounded_listing`、`MTFinite.exact_of_listing` | 数据 | 无 | — |
| `MTFinite.enum_bounded`、`MTFinite.enum_cutoff` | `Prop`，关于给定的 `Db`、`cut` | 无 | `MTFinInst.toy_bounded`、`MTFinInst.toy_cutoff`、`MTFinInst.toy_bounded_runs` |
| `MTFinite.pointwise_bound_lem` | `Prop` | 排中律作前提 | — |
| `MTFinite.uniform_bound_lpo`、`MTFinite.image_listing_lpo` | `Prop` | 结论是有限全知原则（下界，不是不可判定性证明） | — |
| 分离结果 | `Prop` | 无 | 有限模型 |

一次 `vm_compute` 只支持该实例；一般结论由对全部输入量化的定理给出。

## 5. MT108：与 IL 分支的关系

审查（REVIEW）了以下结果，本阶段没有直接复用：

| IL 结果 | 内容 | 依赖 |
| --- | --- | --- |
| `ILCompute.finite_state_iff` | 有限字母上的有限状态可实现性 ⇔ 编码条件加残差表 | 有限字母 `FinAlph`、在线解码语义 |
| `ILResidual.finite_state_char` | 残差类的有限状态刻画 | 同上 |
| `ILResource.frame_upto` | 有界长度下的状态数下界 | 具体请求编码 |

它们刻画的是「哪些语言能被有限状态解码器实现」，不是「任意有限状态系统的安全性可判定」。`MTFinite.reach_dec` 是独立的一般结果。不把 IL 的解码器定理推广为任意系统的判定定理。

## 6. MT109：抽象实例

| 实例 | 说明的现象 |
| --- | --- |
| `loop_sys` | 有限状态、无限执行 |
| `count_sys` | 无限状态、有限观察 |
| `loop_sys` 的字长族 | 每条执行有限、无统一上界 |
| `MTFinInst.toy_bounded` | 闭合的有界判定 |
| `MTEffPres.unary`、`MTEffPres.repeated` | 有效表示变换保持判定规约 |

`flip_sys` 说明历史性质与状态性质的区别（`MTFinite.history_not_state`）。

## 7. 局限

- 全部在一般抽象层与合成实例，不涉及 HTTP；当前 Profile v3 与 SD 1.0 在任何 HTTP 子域上的有效判定仍未给出。
- 有限状态判定只处理状态不变量；一般时序或历史性质需要监视器乘积，未做。
- 不可判定性没有证明：`LEM`、`LPO` 的推出是逻辑强度下界。计算模型层面的讨论见 [`mt-v12.md`](mt-v12.md)。
- 抽取运行是一次性本地试验，不在 CI 中。
