# 证明与证伪（PF）：第一阶段报告（PF01–PF10）

问题：形式化之后「证不出安全」能否说明「不安全」？本阶段完全不涉及 HTTP 或任何实现，只在抽象的轨迹语义上建立逻辑基础：安全与违反的对偶、证明状态与语义真值的区别、判定器的可靠性与完备性、三值验证结果。

证明文件：

| 文件 | 内容 |
| --- | --- |
| `theories/PFTrace.v` | PF01–PF03：抽象系统、轨迹语义、`Safe`、`Violation`、互斥 |
| `theories/PFLogic.v` | 非构造原则的定义：`LEM`、`DNE`、`WLEM`、`MP`、`LPO`、`WLPO`、`Stable`、`Dec` |
| `theories/PFDual.v` | PF04：逻辑对偶，每个方向需要什么原则（逐实例与全称校准） |
| `theories/PFProof.v` | PF05：证明失败、不可证明、语义为假、否定可证明四个概念 |
| `theories/PFDecide.v` | PF06–PF08：判定器的可靠性、完备性、与语义真值的等价；可判定性的正反结果 |
| `theories/PFVerdict.v` | PF09：三值结果 `VSafe`、`VViolated`、`VUnknown` |

检查由 `scripts/check-pf.sh`（CI 的 audit 矩阵）完成：

- PF 文件中所有 `Theorem`、`Lemma`、`Corollary`、`Example`（151 条）在 `Print Assumptions` 下闭合（Closed under the global context）；
- PF 文件不含 `Admitted`、`Axiom`、`Parameter` 等，也不引入 `Classical`、函数外延、证明无关等库；
- PF 文件只依赖 Stdlib 和彼此，不依赖仓库里的任何 HTTP 定义；
- 本文引用的每个「文件.名字」都在对应文件中存在。

**经典逻辑的标记方式。** 仓库不允许公理，所以经典原则只能以两种形式出现：作为定理陈述里的显式前提（如 `(XM : LEM)`），或者作为一个等价式的一边（「这一结论对所有系统成立 ⇔ LEM」）。凡是陈述里没有这类前提的定理都是构造性的。

## 1. 三个层次（明确区分）

| 层次 | 在本阶段中的对象 | 说明 |
| --- | --- | --- |
| 对象语言 | `PFProof.PSys` 的公式 `Form`、证明 `Prf`、关系 `proves`；`Provable S φ` | 被研究的形式系统，可以是不可靠或不完备的 |
| 元逻辑 | Rocq 的命题：`Safe M P`、`Violation M P`、`Sem φ`，以及关于对象系统的命题 `Sound S` 等 | 本文所有定理都是这一层的定理，由 Rocq 检查 |
| 证明助手的执行 | 不建模 | 某个 tactic 在某个目标上失败，不在理论之内，不支持任何结论。理论中唯一的「证明尝试」模型是带燃料的搜索 `PFProof.Search` |

CI 的输出（「151 条闭合」）是第三层的事实，它说明的是第二层的定理已被机器检查，而不是它们的内容。

## 2. PF01–PF03：系统、性质、互斥

- 系统 `PFTrace.Sys` 是一个轨迹类型 `Tr` 加上允许的轨迹集合 `Allows`。迁移系统 `PFTrace.LTS` 经 `PFTrace.lts_sys` 给出一个 `Sys`（有限执行的标签序列，前缀封闭：`PFTrace.lts_prefix_closed`）。
- `PFTrace.Safe M P := ∀ t, Allows M t → P t`；`PFTrace.Violation M P := ∃ t, Allows M t ∧ ¬P t`；`PFTrace.Witness` 是带见证轨迹的数据形式（`PFTrace.witness_violation`）。
- 互斥是构造性的：`PFTrace.safe_not_violation`、`PFTrace.violation_not_safe`、`PFTrace.safe_violation_exclusive`。
- 构造地，¬Violation 只给出每条允许轨迹上的 ¬¬P：`PFTrace.not_violation_nn`。
- 轨迹集合缩小保持 Safe（`PFTrace.safe_antitone`），扩大保持 Violation（`PFTrace.violation_monotone`）。这是下一阶段过近似、欠近似不对称性的最小内核。
- 两个定义都非空：`PFTrace.safe_inhabited`、`PFTrace.violation_inhabited`。

## 3. PF04：逻辑对偶（重点审查项之一）

| 命题 | 构造性？ | 逐实例的充分条件 | 对所有系统成立 ⇔ |
| --- | --- | --- | --- |
| Safe → ¬Violation | 是 | — | — |
| Violation → ¬Safe | 是 | — | — |
| ¬Violation → Safe | 否 | P 在允许轨迹上稳定（`PFDual.stable_not_violation_safe`） | DNE（`PFDual.calib_not_violation_safe_dne`） |
| ¬Safe → Violation | 否 | 有限轨迹表且 P 可判定（`PFDual.finite_dec_not_safe_violation`） | DNE（`PFDual.calib_not_safe_violation_dne`）；nat 上可判定性质：MP（`PFDual.calib_not_safe_violation_mp`） |
| Safe ∨ Violation | 否 | 有限轨迹表且 P 可判定（`PFDual.finite_dec_dichotomy`） | LEM（`PFDual.calib_dichotomy_lem`）；nat 上可判定性质：LPO（`PFDual.calib_dichotomy_lpo`） |
| ¬Safe ∨ ¬Violation | 否 | — | WLEM（`PFDual.calib_weak_dichotomy_wlem`） |

在 LEM 前提下两个等价都成立：`PFDual.lem_safe_iff_not_violation`、`PFDual.lem_not_safe_iff_violation`、`PFDual.dne_dualities`。

解读：

1. 「¬Safe ⇒ Violation」（从安全的否定得到一条具体的违反轨迹）与「¬Violation ⇒ Safe」不对称。前者对所有系统等价于 DNE；即使限制在 nat 索引的可判定性质上，也恰好是 Markov 原则。后者在 nat 可判定类上无需任何原则（`PFDual.bool_not_violation_safe`）。所以**证伪的构造内容（拿出违反轨迹）比证明的构造内容更依赖逻辑原则**。
2. 「¬Safe」与「Violation」是两个不同的结论。本仓库以后陈述「不安全」时，应当陈述 `Violation`（带见证），而不是 `¬Safe`；二者只在上表条件下一致。
3. 「Safe ∨ Violation」（每个系统非此即彼）对所有系统恰好是 LEM，对 nat 可判定类恰好是 LPO。因此不能预设所有系统的安全性可判定。

## 4. PF05：证明状态与语义真值（重点审查项之一）

四个概念，以可靠（`Sound`）的对象系统为前提：

```
否定可证明 ⇒ 语义为假 ⇒ 不可证明 ⇒ 每个燃料下搜索都失败
```

依次为 `PFProof.sound_neg_false`、`PFProof.sound_false_unprovable`、`PFProof.unprovable_search_fails`。每一步都不可反向，反例：

| 分离 | 定理 |
| --- | --- |
| 某个燃料下搜索失败，但公式可证 | `PFProof.failure_not_unprovability`、`PFProof.single_failure_not_unprovable` |
| 不可证明，但语义为真 | `PFProof.unprovable_not_false` |
| 语义为假，但否定不可证明 | `PFProof.false_not_neg_provable` |
| 不可证明的「安全」公式，系统实际安全、没有违反 | `PFProof.unprovable_safe_not_violation`、`PFProof.unprovable_safe_not_implies_violation` |

重合的条件：

- Sound + Complete：可证 ⇔ 为真，不可证 ⇔ 为假，为假 ⇔ 否定可证（`PFProof.sound_complete_iff`、`PFProof.sound_complete_unprovable_iff`、`PFProof.sound_complete_false_iff_neg`）。
- Sound + NegComplete：蕴含 Complete（`PFProof.sound_negcomplete_complete`），且语义可判定（`PFProof.sound_negcomplete_sem_dec`）。在 Sound + Complete 下，NegComplete 恰好等价于语义可判定（`PFProof.sound_complete_negcomplete_iff_dec`）。
- 搜索可靠且完备：存在燃料成功 ⇔ 可证，所有燃料失败 ⇔ 不可证（`PFProof.search_success_iff`、`PFProof.search_fail_all_iff`）。「所有燃料都失败」是无穷多次观察的结论，任何有限次失败都达不到它。
- 对象系统里证出「¬Safe」只给出元逻辑中的 ¬Safe（`PFProof.safety_neg_provable_not_safe`）；要得到带见证的 Violation 还需要 DNE（`PFProof.safety_neg_provable_violation`），与 PF04 一致。

## 5. PF06–PF08：判定器（重点审查项：完备性定义）

判定器作用在一个族 `PFDecide.Fam`（索引、系统、性质）上，`d : Idx → bool` 是全函数（终止由构造保证）；可能不终止的验证用燃料过程 `v : nat → Idx → option bool` 建模。

可靠性有三种不同强度，必须区分：

| 定义 | 含义 |
| --- | --- |
| `PFDecide.SoundSafe` | `d i = true` ⇒ Safe |
| `PFDecide.SoundNeg` | `d i = false` ⇒ ¬Safe（「不安全」只是安全的否定） |
| `PFDecide.SoundViol` | `d i = false` ⇒ Violation（「不安全」带有违反轨迹） |

完备性：`PFDecide.CompleteSafe`（Safe ⇒ true）、`PFDecide.CompleteViol`（Violation ⇒ false）；燃料版本为「存在燃料」的形式，另有 `PFDecide.Terminates` 与 `PFDecide.Monotone`。

结论：

- 两值情况下 CompleteSafe ⇔ SoundNeg（`PFDecide.completesafe_iff_soundneg`），SoundSafe ⇒ CompleteViol（`PFDecide.soundsafe_completeviol`），SoundViol ⇒ SoundNeg（`PFDecide.soundviol_soundneg`）。
- PF08 等价定理：SoundSafe + CompleteSafe ⇒ `d i = true ⇔ Safe` 且 `d i = false ⇔ ¬Safe`（`PFDecide.sound_complete_iff`）；SoundSafe + SoundViol ⇒ 另加 `d i = false ⇔ Violation`、Safe ∨ Violation、¬Safe ⇒ Violation（`PFDecide.sound_both_iff`、`PFDecide.sound_both_not_safe_viol`），并自动完备（`PFDecide.sound_both_complete`）。
- 可靠且完备的判定器存在 ⇒ 族内每个成员的安全性可判定（`PFDecide.decider_dec`），不需要经典公理。燃料过程可靠且终止也给出同样的结论（`PFDecide.fuel_total`、`PFDecide.fuel_dec`、`PFDecide.fuel_sound_term_complete`）。
- 可靠与完备互不蕴含：`PFDecide.sound_not_complete`、`PFDecide.complete_not_sound`。永不回答的过程可靠但不终止：`PFDecide.never_sound_not_terminating`。

**完备性定义的一个关键区别。** 在 nat 可判定性质的族 `PFDecide.seq_fam` 上：

- SoundSafe + SoundViol 的判定器存在 ⇒ LPO（`PFDecide.seq_sound_both_lpo`；燃料版本 `PFDecide.seq_fuel_lpo`）；
- SoundSafe + CompleteSafe 的判定器存在 ⇒ 只能得到 WLPO（`PFDecide.seq_sound_complete_wlpo`），再加 MP 才得到 LPO（`PFDecide.wlpo_mp_lpo`）。

即「判定安全与否」与「判定安全或给出违反见证」是两个不同强度的问题，差距正好是 Markov 原则。最终目标里的 `Verify(M) = Violated ⇔ ¬Safe` 应当区分这两种读法。另外，这两条结论说明不能构造出对所有系统都可靠且完备的判定器；我们不证明 LPO 为假（它与 Rocq 相容），只证明它是代价。

**可判定的范围（PF-RQ3）。**

- 有限轨迹集合 + 可判定性质：`forallb` 判定器在两个方向上都可靠且完备（`PFDecide.list_dec_soundsafe`、`PFDecide.list_dec_completesafe`、`PFDecide.list_dec_soundviol`、`PFDecide.list_dec_completeviol`、`PFDecide.list_total`）。
- 有限分支迁移系统 `PFDecide.FLTS` 上的有界观察：`SafeUpTo k`（长度 ≤ k 的轨迹）可判定，失败时给出见证（`PFDecide.dec_upto_spec`、`PFDecide.dec_upto_false_witness`、`PFDecide.upto_total`）；Safe ⇔ ∀k, SafeUpTo k（`PFDecide.safe_iff_all_upto`）。
- 有界结论不能推广：对每个 k 都有系统在所有 j ≤ k 上 SafeUpTo，但存在违反（`PFDecide.upto_not_safe`）。
- `PFDecide.FLTS` 的轨迹与 `PFTrace.lts_sys` 的一致（`PFDecide.flts_lts_allows`）。

## 6. PF09：三值结果

`PFVerdict.Verdict` = `VSafe | VViolated | VUnknown`。可靠性 `PFVerdict.VSound`：VSafe ⇒ Safe，VViolated ⇒ Violation。

- 可靠的验证器不会在违反的系统上答 VSafe，也不会在安全的系统上答 VViolated（`PFVerdict.vsound_no_safe_on_viol`、`PFVerdict.vsound_no_viol_on_safe`）。
- **Unknown 不是不安全。** 恒答 VUnknown 的验证器总是可靠（`PFVerdict.const_unknown_sound`）；同一个可靠验证器可以在一个安全系统和一个违反系统上都答 VUnknown（`PFVerdict.unknown_on_both`）；VUnknown 既不蕴含 ¬Safe，也不蕴含 Violation，也不蕴含 Safe（`PFVerdict.unknown_not_imp_not_safe`、`PFVerdict.unknown_not_imp_viol`、`PFVerdict.unknown_not_imp_safe`）。
- 信息序 `PFVerdict.vle`（VUnknown 在最下，VSafe 与 VViolated 不可比）：把结果降为 VUnknown 保持可靠（`PFVerdict.vsound_lower`）；两个可靠验证器从不冲突，合并仍可靠（`PFVerdict.vsound_no_conflict`、`PFVerdict.vjoin_sound`）。
- 可靠 + 完备（`PFVerdict.VComplete`）：VSafe ⇔ Safe，VViolated ⇔ Violation，VUnknown ⇔ ¬Safe ∧ ¬Violation（`PFVerdict.vsound_complete_iff`）；构造地，结果不是 VUnknown ⇔ Safe ∨ Violation（`PFVerdict.vsound_complete_definite_iff`）。只有在显式的 LEM 前提下才能排除 VUnknown（`PFVerdict.vsound_complete_lem_no_unknown`）；没有 LEM 时能证的只是 VUnknown ⇒ ¬(Safe ∨ Violation)（`PFVerdict.vsound_complete_unknown_nn`）。
- 燃料过程：每个燃料下的结果都可靠（`PFVerdict.vat_sound`）；单调时确定的结果在更多燃料下保持（`PFVerdict.vat_persist`、`PFVerdict.vat_monotone_vle`）；某个燃料下的 VUnknown 不提供信息，之后既可能变成 VSafe 也可能变成 VViolated（`PFVerdict.unknown_at_fuel_uninformative`）。
- 带见证的结果 `PFVerdict.WVerdict`：VViolated 携带轨迹，因而可靠性不需要额外前提（`PFVerdict.wviolated_sound`、`PFVerdict.wsound_forget`）。

## 7. PF10：逻辑依赖与理论边界

**依赖汇总。** 151 条结论全部闭合，没有公理。显式依赖经典原则的定理：

| 原则 | 出现的位置 |
| --- | --- |
| LEM | `PFDual.lem_safe_iff_not_violation`、`PFDual.lem_not_safe_iff_violation`、`PFVerdict.lem_safe_or_viol`、`PFVerdict.vsound_complete_lem_no_unknown`；`PFDual.calib_dichotomy_lem` 的一边 |
| DNE | `PFDual.dne_dualities`、`PFProof.safety_neg_provable_violation`；`PFDual.calib_not_violation_safe_dne`、`PFDual.calib_not_safe_violation_dne` 的一边 |
| WLEM | `PFDual.calib_weak_dichotomy_wlem` 的一边 |
| MP | `PFDecide.wlpo_mp_lpo`、`PFDecide.seq_sound_complete_mp_lpo`；`PFDual.calib_not_safe_violation_mp` 的一边 |
| LPO / WLPO | 作为结论出现（判定器存在的代价）：`PFDecide.seq_sound_both_lpo`、`PFDecide.seq_sound_complete_wlpo`、`PFDecide.seq_fuel_lpo`、`PFDual.calib_dichotomy_lpo`、`PFDecide.lpo_iff_seq_total` |

**本阶段回答了什么。**

1. 「证不出安全」不推出「不安全」，这在三个独立的地方都失败：证明尝试有限（`PFProof.single_failure_not_unprovable`）、对象系统不完备（`PFProof.unprovable_not_false`）、¬Safe 不给出违反见证（PF04）。
2. 使它们重合的条件可以精确写出：搜索可靠完备、对象系统可靠完备（且否定完备 ⇔ 语义可判定）、在所考虑的族上有可靠的两向判定器。在这些条件下，「判定器答 Safe ⇔ Safe」「答 Violated ⇔ Violation」都是构造性定理，不需要任何经典原则（`PFDecide.sound_both_iff`、`PFVerdict.vsound_complete_iff`）。
3. 这些条件是有代价的：对 nat 上可判定性质的全体，构造一个这样的判定器等价于假设 LPO。所以可判定性只能在受限的族（有限轨迹、有界观察）上建立，范围受限的结论不能直接推广（`PFDecide.upto_not_safe`）。

**本阶段没有回答的（下一阶段）。**

- PF-RQ4：模型与现实之间的双向保证（`Safe(M) ⇒ Safe(R)` 需要过近似，`Violation(M) ⇒ Violation(R)` 需要欠近似）。`PFTrace.safe_antitone` 与 `PFTrace.violation_monotone` 是同一轨迹空间中的最小形式，还没有抽象映射、观察语义和性质保持的定义。
- PF-RQ5：候选模型集合上的三值结论（全部安全、全部违反、未知），以及候选集合非空、覆盖真实系统这两个前提。PF09 的 `vjoin` 与信息序可以作为它的基础。
- 与 fv-http 的连接：把 SD 的走私定义、Profile 模型套进 `Sys` 与 `Fam`，检查哪些已有的见证（`*_smuggles`、`*_witness`）是 `Violation` 意义上的证伪，哪些只是 ¬Safe。
- 即使证明了真实系统违反某个形式化性质，现实危害仍取决于性质的定义与环境假设；本阶段不处理危害程度。
