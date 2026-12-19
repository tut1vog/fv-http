# 证明与证伪（PF）：第四阶段报告（PF31–PF40）模型与系统之间的安全保证迁移

问题：即使模型内部的证明正确、一致、非空（PF-I 到 PF-III），凭什么认为它适用于它所描述的系统？本阶段研究安全保证从抽象模型迁移到具体系统所需的严格条件。两边的轨迹类型不同，安全性质也不默认在抽象下不变。仍然只用抽象数学对象，不引入 HTTP 实现、Profile 数据或部署环境。

证明在 `theories/PFTransfer.v`（只依赖 Stdlib 与 PF 文件），检查由 `scripts/check-pf.sh` 完成：PF01–PF39 共 414 条结论闭合。本阶段所有结论都是构造性的，没有用到任何经典原则。

## 1. PF31–PF32：两个语义空间与观察映射

- 具体系统 `R` 与抽象模型 `M` 是两个 `PFTrace.Sys`，轨迹类型不同；`PFTransfer.Abs` 把它们和观察映射 `alpha : Tr R → Tr M` 放在一起。实例中两边的类型确实不同（nat 到 bool、nat 到 unit），所以结论不依赖类型相同。
- 观察等价 `PFTransfer.ObsEq` 是等价关系（`PFTransfer.obseq_equiv`）。
- 一个具体性质可观察（`PFTransfer.Observable`），是指观察相同的轨迹不能被它区分。
  - 拉回的性质 `PFTransfer.pullP`（P_M ∘ alpha）总是可观察的（`PFTransfer.pullP_observable`）。
  - 可观察的性质都可以写成拉回（`PFTransfer.observable_factors`）。
  - 能区分两条观察相同的轨迹的性质，不能写成任何抽象性质的拉回（`PFTransfer.not_observable_no_factor`）。
- 关系式抽象（`PFTransfer.CoversRel`、`PFTransfer.PreservesRel`）把函数式抽象作为特例（`PFTransfer.covers_graph`、`PFTransfer.preserves_graph`）。安全迁移对关系式抽象同样成立（`PFTransfer.safe_transfer_rel`）。

## 2. PF33–PF34：行为覆盖与性质保持

| 条件 | 定义 | 含义 |
| --- | --- | --- |
| `PFTransfer.Covers` | 每条具体允许轨迹的观察都是模型允许的轨迹 | 过近似 |
| `PFTransfer.Reflects` | 每条模型允许的轨迹都由某条具体允许轨迹实现 | 欠近似 |
| `PFTransfer.Exact` | 两者 | 精确 |
| `PFTransfer.Preserves` | 在具体允许轨迹上，P_M(alpha t) ⇒ P_R(t) | 抽象性质足以保证具体性质 |
| `PFTransfer.ReflectsP` | 在具体允许轨迹上，P_R(t) ⇒ P_M(alpha t) | 具体性质的违反在抽象中可见 |

性质取拉回时两种保持都成立（`PFTransfer.pullP_preserves`）。两种保持都成立时，具体性质在允许轨迹上恰好是拉回（`PFTransfer.preserves_reflects_iff`）。

## 3. PF35：安全保证迁移（验收定理 1）

**`PFTransfer.safe_transfer`：Covers ∧ Preserves ∧ Safe(M, P_M) ⇒ Safe(R, P_R)。** `PFTransfer.safe_transfer_pull` 是性质取拉回时的特例。

两个前提都不能去掉：

- 去掉覆盖：有一条具体轨迹在模型之外（`PFTransfer.safe_transfer_needs_covers`）；
- 去掉保持：两条观察相同的具体轨迹一好一坏，性质不可观察（`PFTransfer.safe_transfer_needs_preserves`）。

**两个方向的不对称。** 下表的每个方向都需要自己的一对条件：

| 迁移方向 | 所需条件 | 定理 |
| --- | --- | --- |
| Safe(M) ⇒ Safe(R) | Covers + Preserves | `PFTransfer.safe_transfer` |
| Violation(M) ⇒ Violation(R)（构造见证） | Reflects + ReflectsP | `PFTransfer.violation_transfer`、`PFTransfer.witness_transfer_violation` |
| ¬Safe(M) ⇒ ¬Safe(R) | Reflects + ReflectsP | `PFTransfer.notsafe_transfer` |
| ¬Violation(M) ⇒ ¬Violation(R) | Covers + Preserves | `PFTransfer.noviolation_transfer` |
| 两个方向都成立 | Exact + 两种保持 | `PFTransfer.exact_transfer_iff`、`PFTransfer.exact_transfer_pull` |

反方向（具体到抽象）：`PFTransfer.safe_reflect`、`PFTransfer.violation_reflect`。

**过近似下的虚假反例。** 只有覆盖与保持时，模型中的违反不迁移：

- `PFTransfer.spurious_counterexample`：模型有违反，具体系统安全，映射不是欠近似；
- `PFTransfer.notsafe_not_transfer`：模型中的 ¬Safe 同样不迁移。

所以足以支持安全证明的模型，未必足以支持证伪。两者需要分别建立的语义保证：证明需要覆盖，证伪需要实现。

带见证的迁移 `PFTransfer.witness_transfer` 需要欠近似的数据形式 `PFTransfer.ReflectsT`（给出实现轨迹本身），因为从 Prop 中的存在量词不能取出 Type 中的见证。这与 PF-I 中 Violation 与 Witness 的区分一致。

## 4. PF36：假设迁移（验收定理 2）

模型在假设下安全 `PFTransfer.SafeUnder M A P`，等价于对「A ⇒ P」的安全（`PFTransfer.safe_under_iff`）。

- **迁移保留假设**：覆盖与保持下，具体系统在拉回的假设 A ∘ alpha 下安全（`PFTransfer.transfer_under`）。具体系统里可以用任何蕴含 A ∘ alpha 的具体假设代替（`PFTransfer.transfer_under_conc`）。
- **假设不能被自动消去**：`PFTransfer.assumption_not_dropped` 中，模型在假设下安全，覆盖与保持都成立，但有一条具体轨迹不满足拉回的假设，具体系统不安全。
- **消去的条件**：在具体语义中证明每条允许轨迹都满足拉回的假设（`PFTransfer.assumption_discharge`）。
- **模型内成立不等于具体系统中成立。**
  - 假设在模型的所有轨迹上成立时，只有借助覆盖才能推到具体轨迹（`PFTransfer.model_assumption_covers`）。
  - 没有覆盖时，假设在模型里处处成立，具体系统中却不成立（`PFTransfer.model_assumption_uncovered`）。

## 5. PF37：条件性保证的迁移

PF-II 的保证是关于世界的。设具体框架与抽象框架之间有世界映射 `g`，并且抽象目标蕴含具体目标（`PFTransfer.GoalT`）。

- 抽象路线拉回为具体路线 `PFTransfer.pull`，义务变为「`ob i (g w)`」，可靠性由抽象路线的可靠性与目标迁移得到（`PFTransfer.pull_sound`）。
- 事实与保证都沿 `g` 拉回（`PFTransfer.pull_facts`、`PFTransfer.pull_entails`）；`g` 满射时保证恰好对应（`PFTransfer.pull_entails_surj`）。
- PF15 的条件性保证迁移为「剩余义务（在 g w 上）⇒ 具体目标」（`PFTransfer.pull_partial_sound`、`PFTransfer.pull_partial_valid`）。
- 正确性只在像点上对应：具体状态在 `w0` 正确，当且仅当抽象状态在 `g w0` 正确（`PFTransfer.pull_valid`）。一个抽象状态对某个抽象世界正确，不说明它对实际具体世界的像正确（`PFTransfer.pull_valid_gap`）。PF-III 的正确性条件因此要在具体世界的像上重新建立，不能沿用模型内的正确性。

## 6. PF38：非空性的保持（验收定理 3）

区分三件事：

| 概念 | 定义 |
| --- | --- |
| 抽象可满足 | `PFTransfer.AbsSat`：模型有允许轨迹 |
| 具体可满足 | `PFTransfer.ConcSat`：具体系统有允许轨迹 |
| 抽象假设在具体系统中可满足 | `PFTransfer.AssumSat`：有具体允许轨迹的观察满足假设 |

- 没有允许轨迹的具体系统对任何性质都安全，这是空真的安全（`PFTransfer.safe_empty`）。
- 覆盖与保持下，模型非空、模型安全、迁移成立，具体系统却可以为空，迁移得到的安全对一个处处为假的性质也成立（`PFTransfer.abs_sat_not_conc`）。欠近似保证具体非空（`PFTransfer.reflects_conc_sat`）；覆盖只给出反方向（`PFTransfer.covers_abs_sat`）。
- 框架层面：拉回状态可满足，当且仅当有具体世界的像满足抽象事实（`PFTransfer.sat_pull_iff`）。它推出抽象可满足（`PFTransfer.sat_pull_abs`），反方向需要抽象事实的世界都在 `g` 的像中（`PFTransfer.sat_abs_pull`），否则不成立（`PFTransfer.sat_pull_gap`）。
- 迁移后的条件性保证可能空真：假设在模型中可满足，具体系统非空，但没有具体轨迹满足拉回的假设，此时得到的保证对处处为假的性质也成立（`PFTransfer.transfer_under_vacuous`）。有具体见证时保证非空（`PFTransfer.transfer_under_nv`）。

所以迁移之后要重新检查非空性：模型的可满足、具体系统的可满足、假设在具体系统中的可满足是三个独立的命题。

## 7. PF39：多层迁移的组合（验收定理 4）

- 覆盖、欠近似都沿合成保持（`PFTransfer.covers_comp`、`PFTransfer.reflects_comp`）。
- 两种性质保持沿合成保持，但需要第一层的覆盖：第二层的保持只对中间模型允许的轨迹成立（`PFTransfer.preserves_comp`、`PFTransfer.reflectsP_comp`）。
- 端到端：两层各自建立安全迁移，就得到端到端的安全迁移（`PFTransfer.safe_transfer_comp`）；违反迁移同样组合（`PFTransfer.violation_transfer_comp`）。
- 恒等映射精确且保持性质（`PFTransfer.id_exact`）。合成满足结合律（`PFTransfer.comp_assoc_id`）。
- 任意有限层：`PFTransfer.Chain`、`PFTransfer.chain_transfer`、`PFTransfer.chain_compose`。
- 中间一层只有覆盖、没有对所需性质的保持时，整条链失败（`PFTransfer.comp_unproved_layer`）。

## 8. PF40：迁移边界

正面结论汇总在 `PFTransfer.pf40_transfer_table`，反例汇总在 `PFTransfer.pf40_transfer_limits`。

**迁移需要的假设：**

1. 覆盖（证明方向）或欠近似（证伪方向）。两者是关于真实系统的命题，理论内不能检查，必须由模型之外的证据建立。这是形式化验证外部有效性的核心义务。
2. 性质保持。安全迁移需要的是单向的保持（抽象性质 ⇒ 具体性质），不是精确表达。具体性质不可观察时，不存在抽象性质精确表达它（`PFTransfer.not_observable_no_factor`），但仍可以有非空的充分保证，对模型覆盖的行为迁移安全（`PFExpress.unexpressible_but_transferable`）。不可观察带来的限制是：模型不能把这个性质的全部情形都判断出来，模型证明安全的抽象性质不能保持到一个不安全的系统（`PFExpress.unexpressible_whole_unsafe`）。

> 第五阶段更正（PF-F03）：原文写「具体性质不可观察时，任何抽象都不能保证它；这时需要更细的观察映射」，把精确表达当成了安全迁移的必要条件。`not_observable_no_factor` 只说明不能精确表达；`safe_transfer` 只需要单向的 `Preserves`。精确表达蕴含保持（`PFExpress.expresses_preserves`），反之不然（`PFExpress.preserves_not_expresses`）。
3. 模型中的假设要在具体语义中重新证明，或者作为显式前提保留在结论中。
4. 迁移后的非空性和正确性要在具体系统中重新检查。
5. 多层抽象中每一层都要有自己的覆盖与保持；第一层的覆盖是第二层保持可用的前提。

**理论限制：**

1. 覆盖与欠近似说的是「真实系统的全部行为」。对闭源或只有有限观测的系统，它们一般不能由观测建立（参见 Profile 研究的 `UpperEvidence.consistency_not_coverage`），只能作为外部证据的结论。
2. 本阶段的系统是轨迹集合，没有建模时间、资源与环境；「违反」只指形式化安全性质的违反，现实危害程度取决于性质的定义与环境假设。
3. 带见证的证伪迁移需要欠近似以数据形式给出（`ReflectsT`），只有 Prop 形式时只能得到存在性。

**与项目其他部分的关系（下一阶段 PF-V）。**

- ES 分支在执行历史上已有过近似与精确表示的机器检查案例：H1 可表示历史是合同执行历史的过近似，精确表示等于合同层的可达历史。按本阶段的表，前者上的安全结论迁移到合同执行，违反不一定迁移；后者上的违反只迁移到某个合同实例，不迁移到给定的固定实例。
- Profile 研究中的候选 profile 集合，对应本阶段的覆盖义务由谁、以什么证据承担。

PF-V 将把这两处作为实例，并与 PF-III 的证据合并结合，研究 Profile 证据体系下的可信边界。
