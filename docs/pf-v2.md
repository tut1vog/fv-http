# 证明与证伪（PF）：第二阶段报告（PF11–PF20）证明义务与诊断信息

问题：完整的安全性证明还没有建立时，我们能严格证明哪些局部结论？未完成的证明保留了多少信息？第一阶段（[`pf-v1.md`](pf-v1.md)）把验证结果压成三值 `Verdict`，所有未决都成了同一个 `VUnknown`；本阶段把证明过程留下的信息本身形式化。仍然是纯抽象理论，不绑定 HTTP 实现。

| 文件 | 内容 |
| --- | --- |
| `theories/PFOblig.v` | PF11：世界、证明路线、证明义务、部分证明状态、四类障碍标签 |
| `theories/PFRoute.v` | PF12–PF17：分解的可靠性、充分与必要条件、部分证明、剩余义务、替代路线与障碍 |
| `theories/PFInfo.v` | PF18–PF19：信息偏序、单调性、压缩为 `Verdict` 时的信息丢失 |

检查：`scripts/check-pf.sh`（PF01–PF20 共 262 条结论闭合，无公理，无经典库，只依赖 PF 文件，本文与 `pf-v1.md` 引用的名字都存在）。本阶段只有 `PFInfo.info_lt_iff_dne` 用到经典原则（显式前提 DNE），其余都是构造性的。

## 1. PF11：对象（`PFOblig.v`）

- **世界。** `PFOblig.Frame` 是一个世界类型 `W` 加上目标 `Goal : W → Prop`。世界是结论所关于的东西：候选系统、模型参数、外部假设的取值。验证者不知道实际是哪个世界；一个证明成立于所有世界，所以它的信息量就是它排除了哪些世界。用世界而不用一个固定命题，才能把「这个状态比那个知道得多」写成语义上的严格差异，而不是数据结构的差异。
- **证明路线。** `PFOblig.Route` 是有限个义务（世界上的谓词），其合取在每个世界上蕴含目标（`rsound`）。一条路线只是一种证明策略。
- **部分证明状态。** `PFOblig.Status` 为 `Proved`、`Refuted` 或 `Open b`，`b` 是 `PFOblig.Barrier` 中的四类障碍之一：技术（`BTech`）、规约（`BSpec`）、建模（`BModel`）、证据（`BEvidence`）。
- **语义。** `PFOblig.Facts`：已证义务在该世界成立，已否定义务在该世界不成立；未决义务不约束任何东西。`PFOblig.Entails st Q`：`Q` 在状态 `st` 允许的每个世界成立，也就是这个状态已经给出的保证。`PFOblig.Valid st w0`：状态对实际世界正确。`PFOblig.Residual`：剩余义务。
- 障碍标签是记录下来的元数据，`Facts` 不看它。哪些标签有语义刻画见第 5 节。

## 2. PF12–PF14：分解、充分条件与必要条件

- 全部义务已证且状态正确 ⇒ 目标成立（`PFRoute.pf12_allproved_goal`、`PFRoute.pf12_allproved_entails`）。路线可以嵌套：某个义务再用子路线证明，合成的路线仍可靠（`PFRoute.pf12_compose_sound`、`PFRoute.pf12_compose_allproved`）。
- **精确路线** `PFRoute.Exact`：每个义务都是目标的必要条件（`PFRoute.pf12_exact_necessary`），此时目标 ⇔ 所有义务（`PFRoute.pf12_exact_iff`）。
- 路线的义务合起来是充分条件（`PFRoute.pf13_route_sufficient`），但单个义务不一定必要（`PFRoute.pf14_single_not_necessary`）。
- 否定必要条件 ⇒ 否定目标（`PFRoute.pf14_necessary_refute`）；否定充分条件不提供信息（`PFRoute.pf14_sufficient_refute_uninformative`、`PFRoute.pf14_sufficient_refute_not_sound`）；既必要又充分时二者等价（`PFRoute.pf14_iff_refute`）。

## 3. PF15–PF16：部分证明与剩余义务（验收定理 1）

**部分证明的可靠性。** 任何状态都给出条件性保证「剩余义务 ⇒ 目标」（`PFRoute.pf15_partial_sound`），状态正确时在实际世界成立（`PFRoute.pf15_partial_valid`）。

> 第三阶段补充：一旦有义务被否定，剩余义务包含这个被否定的义务，所以与事实相容的世界里剩余义务都不成立，「剩余义务 ⇒ 目标」是空真的（`PFCons.refuted_residual_vacuous`）。它非空当且仅当没有被否定的义务，并且路线的义务在框架中联合可满足（`PFCons.residual_nv_route_iff`）。见 [`pf-v3.md`](pf-v3.md) 第 6 节。

**消去已证义务。** 把义务 `i` 标为已证（`PFRoute.prove`）后，剩余义务恰好去掉 `i`（`PFRoute.pf15_prove_residual`），剩余义务变弱（`PFRoute.pf15_prove_residual_weaker`），条件性保证变强（`PFRoute.pf15_prove_guarantee_stronger`），原有保证都保留（`PFRoute.pf15_prove_monotone`），新状态仍正确（`PFRoute.pf15_prove_valid`）。

**条件性结论。**

- 没有被否定的义务时，保证可以只用未决义务写出（`PFRoute.pf16_conditional_open`）。
- 有被否定的义务时，这条路线在所有与事实相容的世界里都无法完成（`PFRoute.pf16_route_dead`、`PFRoute.pf16_dead_no_completion`）。
- 只有路线精确时，被否定的义务才推出目标为假（`PFRoute.pf16_exact_refuted`）。

## 4. PF17：替代路线（验收定理 2）

**路线失败 ≠ 语义失败。**

- 具体实例：同一目标的两条路线，在同一个世界里一条有被否定的义务，另一条全部已证，目标成立（`PFRoute.pf17_two_routes`）；
- 一般陈述：「正确的状态里有被否定的义务 ⇒ 目标为假」不成立（`PFRoute.pf17_route_failure_not_falsity`）；
- 失败的那条路线不是精确路线（`PFRoute.pf17_r_zero_not_exact`）。

**安全性实例：归纳不变式路线。** 义务为：初始状态满足 Inv、Inv 在迁移下封闭、Inv ⊆ Good。

- 这条路线对状态安全可靠（`PFRoute.pf17_invariant_safe`、`PFRoute.pf17_inv_route_sound`）。
- 状态安全与第一阶段 `lts_sys` 上的轨迹安全有对应（`PFRoute.pf17_reach_safe_traces`）。
- 具体系统（初始 0，每步 +2，Good = ≠3）是安全的。
- 取 Inv = Good 时，「封闭」义务被否定（1 → 3）。
- 取 Inv = 偶数时，路线全部已证（`PFRoute.pf17_spec_barrier`）。
- 这就是规约障碍：辅助不变式太弱，路线失败，系统仍然安全。
- 以可达集合为不变式的路线是精确的，它的最后一个义务就是目标本身（`PFRoute.pf17_reach_route_exact`、`PFRoute.pf17_reach_residual_is_goal`）。所以精确路线存在，但它不分解问题。

## 5. 四类障碍的语义

| 障碍 | 有无语义刻画 | 定理 |
| --- | --- | --- |
| 技术 | 有一个充分刻画：未决义务已经被其他事实蕴含时，证明它不增加任何信息（`Facts` 不变） | `PFRoute.pf17_tech_entailed` |
| 规约 | 路线里某个充分但不必要的义务被否定，而目标成立 | `PFRoute.pf17_spec_barrier`、`PFRoute.pf17_good_route_not_exact` |
| 建模 | 模型假设 `Assm` 允许一个目标不成立的世界时，任何只从 `Assm` 推出义务的路线都不存在 | `PFRoute.pf17_model_route`、`PFRoute.pf17_model_barrier`、`PFRoute.pf17_model_barrier_example` |
| 证据 | 外部前提未决时，状态恰好给出「前提 ⇒ 目标」，不给出目标；有前提不成立、目标也不成立的世界 | `PFRoute.pf17_evidence_conditional`、`PFRoute.pf17_evidence_example` |
| 标签本身 | 只在未决标签上不同的两个状态，事实与保证完全相同 | `PFRoute.pf17_tags_no_facts`、`PFRoute.pf17_tags_no_entails` |

所以障碍分类是诊断信息，不是语义信息：它说明证明为什么停下，但不改变已经建立的结论。要让标签可信，需要上表右列的证据，比如规约障碍要有另一条成功的路线，建模障碍要有反模型。

**与证伪的连接。** 在所有世界都允许某条轨迹 `t` 的框架中，「`t` 是好的」是安全的必要条件（`PFRoute.pf17_trace_ob_necessary`）。`PFRoute.pf17_route_refute_violation` 证明的是一个充分条件：路线里的某个义务 `i` 被否定、状态在实际世界 `w0` 正确，并且在 `w0` 上「`t` 是好的」蕴含义务 `i`（前提 `P t → ob R i w0`，即义务 `i` 不强于「`t` 是好的」），那么 `t` 就是违反见证，构造性地得到 `Violation`，不需要 DNE。这条定理不给出必要性：没有证明「否定的义务推出 Violation」只能以这种方式发生。

> 第三阶段更正（PF-F01）：原文此处写「被否定的义务能推出违反，当且仅当它是必要的，并且它的否定落在一条具体的轨迹上」，并把前提说成「蕴含它的义务」。这两处都与定理不符：定理只有充分方向，前提方向是「`t` 是好的」蕴含该义务。已按定理陈述收窄。

## 6. PF18：信息偏序（验收定理 4）

- 语法序 `PFInfo.stle`：未决 ≤ 任何状态，已证、已否定只与自身可比，障碍标签不计。
- 语义序 `PFInfo.info_le st1 st2`：`st2` 允许的世界 ⊆ `st1` 允许的世界。它等价于 `st1` 的每个保证都是 `st2` 的保证（`PFInfo.info_le_entails_iff`）。

**单调性。** 增加有效证据（路线与框架不变）不削弱已建立的保证：`PFInfo.stle_info_le`、`PFInfo.stle_entails`、`PFInfo.stle_conditional`；正确性向下保持（`PFInfo.valid_down`）。

语法序只是充分条件：证明一个已被其他事实蕴含的义务，语法上更多，语义上没有增加（`PFInfo.info_le_not_stle`）。所以衡量证明进展应当用语义序。

**严格性。** `PFInfo.info_lt`：`st1` 允许而 `st2` 排除的世界存在。由此构造性地得到一个 `st2` 蕴含而 `st1` 不蕴含的结论（`PFInfo.info_lt_new_guarantee`）。反方向需要 DNE（`PFInfo.info_lt_iff_dne`）。否定形式的严格序 `PFInfo.info_slt` 构造性地等价于「有新保证」（`PFInfo.info_slt_iff`）。

## 7. PF19：压缩为 Verdict 时的信息丢失（验收定理 3）

`PFInfo.forget`：全部已证为 `VSafe`，否则为 `VUnknown`。`PFInfo.forgetx` 另外在有被否定的义务时给出 `VViolated`。

- 两者都可靠：`PFInfo.forget_sound`、`PFInfo.forgetx_sound_safe`；`forgetx` 的 `VViolated` 只在路线精确时可靠（`PFInfo.forgetx_sound_violated`）。

> 第三阶段更正（PF-F02）：`PFInfo.forgetx_sound_violated` 的结论是 ¬Goal，即目标被否定，不是带见证的 `Violation`。目标为 Safe 时，它给出的是 ¬Safe（`PFCons.forgetx_violated_level`）；把它统一升级为 `Violation` 恰好等价于 DNE（`PFCons.forgetx_violation_upgrade_dne`）。各接口中 `VViolated` 的承诺见 [`pf-v3.md`](pf-v3.md) 第 7 节。
- 两者都单调：`PFInfo.forget_monotone`、`PFInfo.forgetx_monotone`。

**信息丢失定理** `PFInfo.forget_information_loss` 用的例子如下：

- 世界取 bool³，目标为 A ∧ B ∧ C，路线的三个义务就是 A、B、C；
- D1 只证了 A，D2 证了 A 与 B。

定理证明的内容：

- `forget D1 = forget D2 = VUnknown`；
- `info_lt D1 D2`，即存在 D1 允许、D2 排除的世界（true, false, true），这是语义上的严格差异；
- D2 蕴含条件性安全保证「C ⇒ 目标」，D1 不蕴含它。

推广与相关结论：

- 推广到一般路线（`PFInfo.forget_loses_general`）：只要有两个不同的义务，并且其中一个在某个世界不成立，从空状态到只证一个义务就严格增加了信息，而 `forget` 都给出 `VUnknown`。
- 没有解码器能从 `Verdict` 恢复状态的语义内容（`PFInfo.no_decoder_of`、`PFInfo.forget_no_decoder`）。
- 障碍标签也丢失了，只是标签本来就不携带语义信息（`PFInfo.forget_loses_tag`）。

## 8. PF20：诊断边界

**证明诊断能支持的结论**（都是定理）：

1. 已证的义务是机器检查的局部保证。它们给出条件性安全结论「剩余义务 ⇒ 安全」，这个结论随证明进展单调增强（第 3、6 节）。
2. 一条路线被否定时，可以断定这条路线在与事实相容的任何世界里都无法完成（`PFRoute.pf16_route_dead`）。
3. 被否定的义务是安全性的必要条件时，可以断定不安全；否定落在具体轨迹上时，可以构造违反见证（`PFRoute.pf14_necessary_refute`、`PFRoute.pf17_route_refute_violation`）。
4. 有反模型时，可以断定是建模障碍：只靠当前模型假设的任何路线都不能成功（`PFRoute.pf17_model_barrier`）。
5. 两个都是 `Unknown` 的验证结果，可以有严格不同的已建立结论（`PFInfo.forget_information_loss`）。因此验证报告应当保留部分证明状态，而不只是 `Verdict`。

**不能支持的结论：**

1. 一条充分条件路线失败，不推出不安全（`PFRoute.pf17_route_failure_not_falsity`、`PFRoute.pf17_spec_barrier`）。
2. 否定一个只是充分的义务，不提供关于目标的信息（`PFRoute.pf14_sufficient_refute_not_sound`）。
3. 障碍标签不是定理：标为「技术障碍」或「规约障碍」并不证明它是。标签的可信度取决于第 5 节右列的证据。
4. `Unknown` 本身没有诊断价值（第一阶段 `PFVerdict.unknown_on_both`）。诊断价值来自 `Unknown` 背后保留的部分证明状态。
5. 本阶段的结论都是关于模型（世界）的。从部分证明推出真实系统的性质，需要第三阶段研究的模型与现实之间的保证。

**边界。** 本阶段研究的是证明进展与证明障碍的形式化，用来表达形式化工程已经建立了什么、还缺什么。它不提供从证明失败去定位真实系统漏洞的方法，按项目范围也不做这件事。

**下一阶段（PF-III）。** 研究模型中的安全保证在什么条件下迁移到真实系统：过近似与欠近似，`Safe(M) ⇒ Safe(R)` 与 `Violation(M) ⇒ Violation(R)` 所需的不同前提，以及候选模型集合上的三值结论（PF-RQ4、PF-RQ5）。第 1 节的世界框架可以直接作为候选模型集合的载体。
