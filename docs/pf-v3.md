# 证明与证伪（PF）：第三阶段报告（PF21–PF30）一致性与非空性

问题：PF-II 用 `Entails D Q := ∀w, Facts D w → Q w` 表示部分证明状态已经给出的保证。如果没有任何世界满足 `Facts D`，那么对任何 `Q` 都有 `Entails D Q`，包括安全结论和它的否定。本阶段研究证明状态的一致性、非空性和证据合并，作为进入模型到现实迁移之前的一层。同时完成 PF-II 审查提出的两处修订（PF-F01、PF-F02，见 [`pf-v2.md`](pf-v2.md) 中标为「第三阶段更正」的段落）。

证明在 `theories/PFCons.v`，检查由 `scripts/check-pf.sh` 完成：PF01–PF30 共 350 条结论闭合，无公理，无经典库。本阶段的经典原则只以 DNE 作为等价式一边的形式出现（`PFCons.cons_sat_dne`、`PFCons.lvl_notsafe_violation_dne`、`PFCons.forgetx_violation_upgrade_dne`）。

## 1. 对象

- **一般证据状态。** `PFCons.Ev F` 是关于世界的一组断言，`PFCons.FactsE` 要求每条断言成立。和 PF-II 的路线状态不同，它可以同时含有 A 与 ¬A，用来研究冲突和合并。
- **嵌入。** `PFCons.ev_of` 把路线状态嵌入为证据状态：已证义务 ↦ 该义务，已否定义务 ↦ 它的否定。事实、保证、正确性都对应相等（`PFCons.ev_of_facts`、`PFCons.ev_of_entails`、`PFCons.ev_of_valid`），所以下面关于证据状态的结论都适用于 PF-II 的状态。
- **合并。** `PFCons.mergeE` 是断言的并（列表连接）。路线状态的合并 `PFCons.pmerge` 是部分函数：同一义务一边已证、一边已否定时没有结果（`PFCons.pmerge_none_iff`），否则事实恰好是两边事实的合取（`PFCons.pmerge_facts`）。

## 2. PF21–PF23：可满足性、一致性、空真蕴含（验收定理 1）

- 可满足 `PFCons.SatE`：存在满足全部事实的世界。一致 `PFCons.ConsE`：不蕴含 False。
- **可满足排除任意结论**：`PFCons.sat_cons`、`PFCons.sat_not_entails_false`（路线状态：`PFCons.sat_not_entails_false_route`），构造性。
- **逆命题。** 构造地只有「一致 ⇔ ¬¬可满足」（`PFCons.cons_iff_nn_sat`）。「一致 ⇒ 可满足」对所有框架恰好等价于 DNE（`PFCons.cons_sat_dne`）。世界有限且断言可判定时，它构造地成立（`PFCons.cons_sat_finite`）。这与 PF04 的结构相同：从「不会矛盾」得到「存在具体的世界」，需要的原则与从 ¬Safe 得到违反见证相同。
- **空真蕴含**：不可满足的状态蕴含一切，并且「蕴含一切」恰好刻画不可满足（`PFCons.unsat_entails_all`、`PFCons.entails_all_iff_unsat`、`PFCons.entails_false_iff_unsat`）。同时声称 A 与 ¬A 的状态同时蕴含目标与目标的否定（`PFCons.contra_unsat`、`PFCons.contra_entails_goal_and_neg`、`PFCons.pf23_example`）；路线状态同样如此（`PFCons.unsat_route_goal_and_neg`、`PFCons.route_entails_all_iff_unsat`）。

## 3. PF24–PF25：非空保证与有效性桥

- 非空保证 `PFCons.NVEntails E Q := SatE E ∧ EntailsE E Q`。
  - 非空保证有一个见证世界（`PFCons.nv_witness`）；
  - 非空保证不会被同一状态的另一个保证否定（`PFCons.nv_not_contradicted`）；
  - 不可满足 ⇔ 存在一对互相矛盾的保证（`PFCons.unsat_iff_contradictory`）。
  - 这几条都是构造性的。
- **有效性桥。**
  - 对实际世界正确的状态必然可满足（`PFCons.validE_sat`、`PFCons.valid_sat`）。它的保证既非空，又在实际世界成立（`PFCons.valid_nv`、`PFCons.valid_nv_route`）。
  - 反方向不成立：可满足的状态可以在实际世界是错的（`PFCons.sat_not_valid`、`PFCons.sat_not_valid_route`）。
  - 所以可满足性只是一致性条件，不是正确性条件。正确性仍然需要每条已证义务都有真正的证明（PF-II 的 `Valid`）。

## 4. PF26–PF27：证据合并与联合一致（验收定理 2、3）

**合并是信息序上的最小上界。**

- 合并保留两边的保证（`PFCons.merge_entails_l`、`PFCons.merge_entails_r`）。
- 合并是上界（`PFCons.merge_upper`），并且是最小的（`PFCons.merge_least`）。
- 路线状态的部分合并同样是最小上界（`PFCons.pmerge_lub`）。
- 证据状态上的信息序与 PF-II 一致（`PFCons.info_le_ev_of`）。

**共同有效的证据可以安全合并。**

- 两个状态在同一世界都正确时，合并后仍正确并且可满足（`PFCons.merge_valid`、`PFCons.merge_valid_sat`）。
- 路线状态在这种情况下一定不冲突，合并有结果且正确（`PFCons.pmerge_valid`）。
- 适用条件是「同一个世界」：分别正确于不同世界的状态不在这条定理的范围内。

**分别可满足不保证联合可满足。** 三种形式：

| 形式 | 定理 |
| --- | --- |
| 一般存在性 | `PFCons.pf27_sat_not_joint` |
| 直接冲突：同一义务一边已证一边已否定，`pmerge` 没有结果，合并后不可满足 | `PFCons.pf27_direct_conflict` |
| 间接冲突：两个不同义务（w = true 与 w = false）分别证明，合并有结果，没有义务层面的冲突，但在框架中联合不可满足 | `PFCons.pf27_indirect_conflict`、`PFCons.st2_both_unsat` |
| 两两可满足不推出三者联合可满足（x、y、¬(x ∧ y)） | `PFCons.pf27_pairwise_not_joint` |

间接冲突说明：只检查「同一义务没有矛盾的状态」不足以保证一致，一致性是关于框架的语义性质。

## 5. PF28：信息增长与语义崩溃（验收定理 4）

- 不可满足的状态是信息序的最大元，并且「是最大元」恰好刻画不可满足（`PFCons.unsat_top`、`PFCons.top_iff_unsat`、`PFCons.unsat_top_route`）。它严格高于每一个可满足的状态（`PFCons.unsat_above_sat`）。
- 具体实例 `PFCons.pf28_decided_top`：路线的两个义务 w = true、w = false 都标为已证。这个状态满足以下全部：
  - 语法上完全决定；
  - 语义上不可满足；
  - 是信息最大元，严格高于所有可满足状态；
  - `PFInfo.forget` 给出 `VSafe`；
  - 对任何世界都不正确。
  - `PFInfo.forget_sound` 要求状态正确，所以这个 `VSafe` 不传递任何保证。
- **为什么它不是研究进展。** 信息序只比较排除了多少世界，不检查排除的是否包括实际世界。可信的进展应当用以下两种序之一：
  - 保持一致的进展 `PFCons.ProgE`：信息增加，且新状态可满足；
  - 有效的进展 `PFCons.ProgV`：信息增加，且新状态对实际世界正确。

  两者都不会到达不可满足的最大元（`PFCons.progE_not_top`、`PFCons.progV_progE`）。可满足性向下封闭（`PFCons.sat_down`、`PFCons.sat_down_route`），正确性也是（`PFCons.valid_downE`）。合并共同有效的证据是有效进展（`PFCons.merge_valid_progress`）。

## 6. PF29：条件性保证的非空性（验收定理 5）

- 前件与事实不相容时，条件性保证对任何结论都成立，包括 Q 与 ¬Q（`PFCons.cond_vacuous`、`PFCons.cond_vacuous_both`）。「对一切结论成立」恰好刻画这种不相容（`PFCons.cond_all_iff`）。
- 加上非空条件 `∃w, Facts D w ∧ A w` 后：
  - 有一个满足事实、前件和结论的见证世界（`PFCons.cond_nv_witness`）；
  - 不会同时有 A ⇒ ¬Q（`PFCons.cond_nv_not_contra`）；
  - 条件性保证恰好是「把 A 作为一条新断言」后的非空保证（`PFCons.cond_iff_add`、`PFCons.sat_add_iff`、`PFCons.cond_nv_iff`）。
- **对 PF-II 的重要补充。** PF15 的保证「剩余义务 ⇒ 目标」在任何义务被否定之后都是空真的：剩余义务包含被否定的义务，所以与事实相容的世界里前件都不成立（`PFCons.refuted_residual_vacuous`、`PFCons.refuted_residual_all`）。它非空，当且仅当没有被否定的义务，并且路线的全部义务在框架中联合可满足（`PFCons.residual_nv_route_iff`）。所以 PF-II 中「部分证明给出条件性保证」应当读作：在没有义务被否定、路线本身可满足时，才是有内容的保证。

## 7. PF-F02：三级保证

`PFCons.Lvl` 有三级：`LSafe`（Safe）、`LNotSafe`（¬Safe，安全命题被否定）、`LViolation`（存在违反轨迹）。

- `LViolation` ⇒ `LNotSafe`（`PFCons.lvl_violation_notsafe`）；反方向对所有系统恰好是 DNE（`PFCons.lvl_notsafe_violation_dne`）。
- `LSafe` 排除另外两级（`PFCons.lvl_safe_excludes`）。

各接口中 `VViolated` 的承诺：

| 接口 | 前提 | `VViolated` 承诺 | 定理 |
| --- | --- | --- | --- |
| `PFVerdict.VSound`（三值验证器） | 验证器可靠 | `Violation`（带见证） | `PFCons.vsound_violated_level` |
| `PFDecide.SoundViol`（两值判定器的 false） | 判定器违反方向可靠 | `Violation` | `PFDecide.sound_both_iff` |
| `PFDecide.SoundNeg` | 只要求 false ⇒ ¬Safe | ¬Safe | `PFDecide.soundviol_soundneg` |
| `PFInfo.forgetx`（路线状态压缩） | 路线精确、状态正确 | 只有 ¬Safe | `PFCons.forgetx_violated_level` |
| `PFInfo.forgetx` 升级为 `Violation` | 对所有精确路线 | 恰好等价于 DNE | `PFCons.forgetx_violation_upgrade_dne` |
| `PFInfo.forgetx` | 每个被否定的义务都被某条允许轨迹「是好的」蕴含 | `Violation`（不需要精确） | `PFCons.forgetx_violated_violation` |

所以一个报告里的「Violated」在不同接口中强度不同。只有带见证的接口给出可以独立复核的违反；路线压缩给出的只是安全命题被否定。

## 8. PF30：可信保证的逻辑条件与限制

一个部分证明状态的保证要被当作可信的，需要依次满足：

| 条件 | 作用 | 定理 |
| --- | --- | --- |
| 正确（对实际世界） | 保证在实际世界成立 | `PFOblig.entails_sound`、`PFCons.valid_nv` |
| 可满足 | 排除空真；由正确推出，反之不然 | `PFCons.valid_sat`、`PFCons.sat_not_valid` |
| 条件性保证的前件与事实相容 | 排除条件性的空真 | `PFCons.cond_nv_iff` |
| 没有义务被否定，路线联合可满足 | 「剩余义务 ⇒ 目标」有内容 | `PFCons.residual_nv_route_iff` |
| 合并的证据对同一世界正确 | 合并后仍正确、可满足 | `PFCons.merge_valid`、`PFCons.pmerge_valid` |
| 用保持一致或有效的进展衡量 | 信息最多的状态可以是崩溃的状态 | `PFCons.pf28_decided_top`、`PFCons.progE_not_top` |
| 报告「违反」时写明级别 | ¬Safe 与 Violation 之间差一个 DNE | `PFCons.forgetx_violation_upgrade_dne` |

**限制。**

1. 可满足性本身不可构造地判定：从一致推出存在世界恰好需要 DNE。在有限、可判定的框架之外，「一致」只能以 ¬¬ 的形式使用。
2. 正确性 `Valid` 是关于实际世界的，理论内无法检查；它由「每个已证义务都有闭合的证明」担保。本阶段只说明，没有正确性时可满足性是最低要求。
3. 本阶段的世界仍然是模型。可信保证的条件都是关于模型的；从模型到真实系统的迁移是 PF-IV。

**下一阶段（PF-IV）。** 模型与现实之间的语义迁移：过近似保持 Safe，欠近似保持 Violation；把真实系统看作候选世界集合中的一个，以本阶段的可满足性与正确性为前提，研究候选集合上的三值结论。
