# MT-IV-FINAL：可判定性理论综合与闭合（MT-F42–MT-F45、MT131–MT140）

本文把 MT-IV-A 至 IV-D 的结果连起来，对齐 [`research-goals.md`](research-goals.md) 第三项。只用一般数学结构与合成实例。

新增文件 `theories/MTSynth.v`。MT-F42–MT-F45 在 `theories/MTRelDec.v`，更正写在 [`mt-v13.md`](mt-v13.md)。没有 `Admitted`，没有新的全局公理，没有新依赖；原有定义不变。

## 0. 结论

1. 从语义充分性到系统级判定要经过四层，每一步需要单独的前提（第 2 节）。
2. 一条完整的充分条件链在 Rocq 层成立：抽象充分、抽象值上的判定数据、每个系统抽象值的统一精确列表，合起来判定「系统的每个观察都好」（`MTSynth.system_dec`，实例 `MTSynth.all_even_runs`）。
3. 空判定域和单一实例的「可判定」不说明问题（`MTSynth.empty_domain_vacuous`、`MTSynth.single_instance_computable`）。
4. 固定候选 Profile v3 与 SD v1.0 在非平凡判定域上的统一保证仍未建立（OPEN）。

## 1. MT131：定义与量词对照

| 定义 | 量词 | 层 | 定义域 |
| --- | --- | --- | --- |
| `MTDecision.Decidable` | 给定 `D`，`∀ x` 合法 | Rocq 数据（函数给定） | 合法代码 |
| `MTDecision.LogicalDec` | `∀ x` 合法，二选一 | `Prop` | 合法代码 |
| `MTDecision.BoundedDec`、`Cutoff` | `∀ k x` | 给定函数的规约 | 合法代码 |
| `MTEffective.EffectiveCQ`、`EffectiveCQFor` | 记录 | 数据 | 合法原始输入 |
| `MTEffPres.BoolDec` | `∀ x` | 数据 | 全类型 |
| `MTFinite.ObsRep` | `∀ t` | 数据 | 全类型 |
| `MTRelDec.AbsDec` | 给定 `d`，`∀ x ∈ W` | 给定函数的规约 | `W` |
| `MTComput.Computable` | `∃ p ∀ n` | 模型内 | 全部 `nat` |
| `MTRelDec.ComputableOn` | `∃ p ∀ n ∈ V` | 模型内 | `V` |

MT132 桥接：

| 关系 | 定理 |
| --- | --- |
| `Decidable` 等价于恒等抽象、合法代码域上的 `AbsDec` | `MTSynth.decidable_absdec` |
| `ObsRep` 给出全域 `AbsDec` | `MTSynth.obsrep_absdec` |
| `Computable` 是 `ComputableOn` 的全域特例 | `MTRelDec.decides_on_all` |
| 模型内程序给出判定数据 | `MTComput.decides_data` |
| `RawRep` 与带 `D` 的 `Decidable` 读成合法代码上的表示与判定 | `MTEffPres.rawrep_pres`、`MTEffPres.decidable_booldec` |
| `EffectiveCQFor` 经 `for_to_effective` 回到 `EffectiveCQ` | `MTEffective.for_to_effective` |

## 2. 四层与传递条件

| 从 → 到 | 需要 | 定理 | 缺少时 |
| --- | --- | --- | --- |
| 语义充分 → 逐对象判定（MT133） | 抽象值上性质的判定数据 `BoolDec A QA` | `MTSynth.object_dec` | `MTFinite.obs_listing_not_decision`、`MTRelDec.no_total_abstract` |
| 同上，另一条路 | 原性质判定数据加代表元函数 | `MTRelDec.abs_from_rep` | 代表元非必要（模型层） |
| 逐对象 → 系统全称（MT134） | 每个系统抽象值的统一精确列表 | `MTSynth.system_dec` | `MTFinite.image_listing_lpo` |
| 同上：有限枚举 | `Enum` 与 `VerdictDec` | `MTDecision.enum_decidable` | — |
| 同上：有界 | 可计算的截断界 | `MTDecision.bounded_cutoff` | 只有逐界判定时仍是无限全称（`MTDecision.all_bounds_safe`） |
| 同上：有限状态 | 后继函数、状态相等、状态列表，只处理状态不变量 | `MTFinite.reach_dec` | 历史性质不是末状态函数（`MTFinite.history_not_state`） |
| Rocq 判定 → 模型内保证 | 在模型中实现该函数的程序与停机正确性 | 无一般定理 | `MTComput.mod_not_computable` |
| 模型内结果沿表示传递 | 可计算归约与相应封闭性 | `MTRelDec.on_transfer` | `MTComput.reduction_must_compute`、`MTComput.composition_must_hold` |

精确枚举、有效截断、有限状态是三条不同的充分条件路线；`MTSynth.system_dec` 的适用条件包括系统的观察都在研究域内（`Inside`）。`MTDecision.Decidable` 是给定函数的正确性规约。三者作用不同：精确列表给出抽象值本身；截断界把无限轨迹化为有界枚举；有限状态处理可达性而不需要轨迹有限。

## 3. MT135：三种停机规约

| 规约 | 停机 | 正确 |
| --- | --- | --- |
| `MTComput.Decides` | 全部输入 | 全部输入 |
| `MTSynth.TotalOn` | 全部输入 | 合法输入 |
| `MTRelDec.DecidesOn` | 合法输入 | 合法输入 |

自上而下蕴含（`MTSynth.decides_totalon`、`MTSynth.totalon_decideson`），反向都不成立（`MTSynth.totalon_not_total`、`MTSynth.decideson_not_totalon`）。第二个反例用只有一个部分程序的模型，只说明规约不同；带通用求值器模型中的反例仍为 OPEN。

## 4. MT136：受限判定域

| 域 | 结论能说明什么 |
| --- | --- |
| 空域 | 什么也不说明（`MTSynth.empty_domain_vacuous`） |
| 单一固定实例 | 逻辑上二选一就有常值程序（`MTSynth.single_instance_computable`）；不能同时出现两种真值（`MTSynth.single_not_nontrivial`） |
| 预先登记的有限实例集 | 有判定数据的有限集合有价值，范围限于该集合 |
| 有统一描述的非平凡系统族 | 项目目标要求的最低层次 |
| 完整研究域 | 终极命题的范围 |

评价判定域时分开登记（MT-F47）：

| 条件 | 定位 |
| --- | --- |
| 判定域非空 | 当前项目联合命题的明确要求 |
| 判定域独立确定 | 防止循环论证的研究要求 |
| 域有统一描述 | 评价一般性的重要条件 |
| 两种真值都出现（`MTSynth.NonTrivial`） | 判定器区分能力的评价指标，不是必要条件 |
| 域内性质恒真或恒假 | 单独评估证明价值；例如证明一个预先固定的无限系统族全部安全，是有意义的定理 |

按答案构造的抽象（`MTFinite.verdict_abstraction`）只作存在性或平凡性说明。

## 5. MT137：等价表示

两个表示之间有互为方向的可计算归约，且模型允许在可计算函数后接任意程序，则合法域上的可计算性等价（`MTSynth.equivalent_representations`）。只有数学上的对应不够（`MTComput.reduction_not_enough`）。

## 6. MT138：否定性结果分类

| 类别 | 含义 | 已有结果 |
| --- | --- | --- |
| Semantic insufficiency | 观察不足以定义性质 | `MTSufficiency.coarsen_breaks`、`MTPropExpr.fail_aq`、`MTFinite.finite_obs_insufficient`、`MTRelDec.domain_matters` |
| Logical lower bound | 一般构造蕴含某逻辑原则 | `MTEffPres.uniform_all_lem`、`MTEffPres.uniform_halt_lpo`、`MTFinite.uniform_bound_lpo`、`MTFinite.image_listing_lpo`、`MTFinite.obs_listing_not_decision`、`MTRelDec.pointwise_not_universal` |
| Representation limitation | 当前表示或模型缺少有效转换条件 | `MTComput.mod_not_computable`、`MTComput.reduction_must_compute`、`MTComput.composition_must_hold`、`MTRelDec.no_computable_rep`、`MTRelDec.semantic_refinement_not_enough` |
| Model-relative noncomputability | 指定模型中没有满足规约的程序 | `MTComput.diagonal`、`MTRelDec.no_total_abstract`、`MTRelDec.each_not_uniform` |
| Standard undecidability | 明确的标准计算模型下不可判定 | 无 |
| Open | 未建立 | 见第 8 节 |

前四类都不能升级为第五类。

## 7. MT139：对齐研究目标第三项

| 义务 | 状态 | 依据 |
| --- | --- | --- |
| 实现组合的安全性质可从抽象语义迁移 | 条件性已证（一般层）：实现执行的像含于抽象系统、抽象系统满足抽象谓词、该谓词经抽象对应目标性质。具体实现的符合性属主线 | `MTSystem.transfer_all_iff`、`MTJoint.impl_guarantee` |
| 判定规约的数学表述：编码、合法域、终止、正确 | 已明确 | 第 1、3 节 |
| 判定域非空与评价指标 | 已分列 | 第 4 节 |
| 合成系统上的闭合判定实例 | 已有 | `MTToy.toy_decidable`、`MTSynth.all_even_runs`、`MTFinite.three_safe` |
| 固定 HTTP 候选在某个非平凡合法域上的判定算法 `D` | OPEN | 部分域上有 `MTHttpEff.h1c_rawrep` 作输入表示，没有判定器 |
| `D` 的边界（哪些组合不可判定） | OPEN | 没有针对 HTTP 性质的否定结果 |

## 8. MT140：范围冻结与开放问题

MT-IV 到此闭合。冻结的主张：语义充分性、逐对象判定、系统级判定、模型内保证是四层，向下每一步需要单独前提；否定结果按第 6 节分类引用。

OPEN：固定候选 Profile v3 与 SD v1.0 的判定域与算法；历史性质的监视器乘积；带通用求值器的计算模型及现有判定函数在其中的实现；Rocq 层代表元非必要性。

## 9. 八维评价

| 维度 | 结论 | 状态（证据） |
| --- | --- | --- |
| Expressiveness | 本阶段不改变表达能力结果 | 见 [`mt-v9.md`](mt-v9.md) |
| Adequacy | 本阶段不改变 SD 的评价 | 见 [`mt-v8.md`](mt-v8.md) |
| Soundness | 充分性加判定数据加精确列表给出正确的系统判定 | PROVED（ROCQ） |
| Completeness | 同一条链的另一方向（系统好则判定为真） | PROVED（ROCQ） |
| Effectiveness | 模型层传递需要可计算归约与封闭性 | CONDITIONAL（ROCQ） |
| Decidability | 固定 HTTP 候选的统一判定 | OPEN |
| External Validity | 合成模型，未连接真实实现 | OPEN（EXTERNAL） |
| Limitations | 见第 8 节 | — |
