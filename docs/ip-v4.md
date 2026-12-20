# 意图保持（IP）：第三阶段 A 报告（IP31–IP40）：非对称提升与相对矩形闭包

> **IP v1.0 — Frozen**（IP-VI-B）：本报告是冻结基线的一部分，原文保留；总结、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)。

问题：IP-II-B 证明了精确提升的充要条件 `IPFLift.flifts_iff`：族非空、整体独立、等价关系可判定时，`FLifts ⇔ FThin`。协议转换常常只要求一个方向：输出不引入输入没有的联合意图（可靠性），或者输入的联合意图都留在输出中（完备性）。本阶段回答主人的两个猜想：

> (1) 在适当条件下，`FSoundLifts(S, x) ⇔ FRect(S, x)`。
> (2) 对字段之间有依赖的意图空间，`FSoundLifts(R) ⇔ R = RelRect_V(R)`，其中 `RelRect_V(R) = V ∩ Π_i π_i(R)`。

回答：

- 猜想 (2) **成立，且不需要任何前提**（不需要独立性、可判定性，连族非空都不需要）：`IPRelRect.fsound_relrect_iff`；带显式可实现性约束 V 的形式 `IPRelRect.fsound_v_iff` 同样无前提。这个结论接近定义展开，第 6 节如实说明哪些部分是展开、哪些不是。
- 猜想 (1) 在**族非空且整体独立**时成立，**不需要可判定性**：`IPAsym.fsound_lifts_iff`。独立时相对闭包就是绝对闭包（`IPRelRect.relrect_frect_iff`）；不独立时 `FRect` 严格强于 `FRelRect`（XOR 族上的全集消息，第 9 节）。
- 完备性的对偶在**目标侧**：输出 y 能从所有输入接受完备性 ⇔ y 满足 `FRelRect`（`IPDual.fcomplete_into_iff`，无前提）。源侧的完备性提升几乎是退化的：族整体独立、可判定且有两个不同的非平凡位置时，只有无意义的消息满足它（`IPDual.fcomplete_degenerate_iff`）。

所有结论都限定在形式化模型及其明确前提之内。新文件只依赖 IP 文件与 Stdlib，不依赖任何 HTTP 定义。

## 0. 结论摘要

| 保持目标 | 量化方式 | 结构条件 | 定理 | 前提 |
| --- | --- | --- | --- | --- |
| 精确 | 固定输入 x，对所有输出 y | `IPFLift.FThin`（x） | `IPFLift.flifts_iff` | 族非空、整体独立、可判定（充分性只需族非空） |
| 可靠 | 固定输入 x，对所有输出 y | `IPRelRect.FRelRect`（x） | `IPRelRect.fsound_relrect_iff` | 无 |
| 可靠 | 同上 | `IPFamily.FRect`（x） | `IPAsym.fsound_lifts_iff` | 族非空、整体独立 |
| 完备 | 固定输出 y，对所有输入 x（目标侧） | `FRelRect`（y） | `IPDual.fcomplete_into_iff` | 无 |
| 完备 | 同上 | `FRect`（y） | `IPDual.fcomplete_into_frect` | 族非空、整体独立 |
| 完备 | 固定输入 x，对所有输出 y（源侧） | `IPDual.FNoEscape`（x） | `IPDual.fcomplete_lifts_iff` | 可判定；独立且两个非平凡位置时只剩无意义消息（`IPDual.fcomplete_degenerate_iff`） |
| 可靠 | 固定输出 y，对所有输入 x（目标侧） | `FNoEscape`（y） | `IPDual.fsound_from_iff` | 可判定 |

规律：条件总是落在**包含关系较大的一侧**的那条消息上。可靠性 `Seen(y) ⊆ Seen(x)` 中较大的一侧是输入，完备性 `Seen(x) ⊆ Seen(y)` 中较大的一侧是输出；条件落在较大一侧时是关联结构条件（相对矩形），落在较小一侧时是关于观察者几何的退化条件。

## 1. 文件与检查

| 文件 | 内容 |
| --- | --- |
| `theories/IPAsym.v` | IP31–IP34：四种非对称提升；族去关联 `fdec`；`FRect` 的充分性、整体独立下的必要性、充要条件、二元一致性、转换形式 |
| `theories/IPRelRect.v` | IP35–IP36：相对矩形闭包 `FRelRect`、带约束 V 的 `FRelRectV`；无前提的可靠性充要条件；与 `FRect`、`FThin`、`FLifts` 的关系；退化情形 |
| `theories/IPDual.v` | IP37–IP38：目标侧与源侧完备性；`FPinned`、`FNoEscape`；源侧退化定理；精确与可靠、完备的关系与量词顺序 |
| `theories/IPInstance4.v` | IP39–IP40：严格分离实例（独立族、XOR、重复成员、空解释、空族、奇偶、钉住例、约束 V），总表与非空实例 |

检查由 `scripts/check-ip.sh` 完成：所有 IP 文件中的 `Theorem`、`Lemma`、`Corollary`、`Example`（共 416 条，其中本阶段 87 条）在 `Print Assumptions` 下闭合；无 `Admitted`、公理、经典库、外延库；除 `IPBridge.v` 外只依赖 IP 文件；本文与前三份 IP 文档引用的名字都存在。新文件只引入 Stdlib 的 `List`、`Setoid`、`Arith`、`Bool`。

## 2. IP31：四种非对称提升与量化方式

与 `IPFLift.FLifts` 一样，固定一条消息，对所有目标空间（`Type`）、解释与另一侧的消息量化，只把 `IEq` 换成一个方向的 `ISub`：

```
FSoundLifts   Os S x := ∀ M2 S2 y, (∀ O ∈ Os, ISub S2 S O y x) → ISub S2 S (obs_meets Os) y x
FCompleteLifts Os S x := ∀ M2 S2 y, (∀ O ∈ Os, ISub S S2 O x y) → ISub S S2 (obs_meets Os) x y
FCompleteInto Os S y := ∀ M1 S1 x, (∀ O ∈ Os, ISub S1 S O x y) → ISub S1 S (obs_meets Os) x y
FSoundFrom    Os S y := ∀ M1 S1 x, (∀ O ∈ Os, ISub S S1 O y x) → ISub S S1 (obs_meets Os) y x
```

- `IPAsym.FSoundLifts`（源侧可靠）：对每个输出，若每个成员在输出中看到的都在输入中看到过，则联合观察者也如此。
- `IPAsym.FCompleteLifts`（源侧完备）：对每个输出，若输入的每个成员观察都留在输出中，则联合观察也留下。
- `IPAsym.FCompleteInto`（目标侧完备）：固定输出 y，对每个成员观察都被 y 覆盖的输入，联合观察也被覆盖。
- `IPAsym.FSoundFrom`（目标侧可靠）：固定输出 y，对每个在成员上覆盖 y 的输入，在联合上也覆盖 y。

**四个其实只是固定消息 w 的两个性质**：「成员上在 w 之下 ⇒ 联合上在 w 之下」（`FSoundLifts w` 与 `FCompleteInto w`），「成员上在 w 之上 ⇒ 联合上在 w 之上」（`FCompleteLifts w` 与 `FSoundFrom w`）。`IPAsym.fcomplete_into_sound`、`IPAsym.fsound_from_complete` 是这两个恒等式（只是约束变量改名，定义上相同）。可靠与完备的区别只在于固定的那条消息站在包含关系的哪一侧。主人要求区分源侧与目标侧量化（IP37），结论是：源侧可靠 = 目标侧完备，源侧完备 = 目标侧可靠。

## 3. 族去关联

`IPAsym.fdec Os S x c := ∀ O ∈ Os, Seen S O x c`：c 的每个分量都在 x 中被观察到（各成员的见证可以是 x 的不同意图）。它是 IP-II `IPJoint.sdec` 的族形式（`IPAsym.sdec_fdec`），也正是主人的 `Π_i π_i(R)`（在全部意图可实现时）。

- `IPAsym.fdec_comp`：去关联后每个成员的观察不变；`IPAsym.fdec_comp_sub`：其中「不多于 x」的方向。
- `IPAsym.fdec_complete`：x 的联合观察包含于去关联的联合观察。

## 4. IP32：`FRect` 的充分性

**定理** `IPAsym.frect_sound`：`Os ≠ [] → FRect S Os x → FSoundLifts Os S x`。不需要独立性与可判定性；证明就是 IP-II 的 `IPFamily.isub_frect` 以输出为左侧、输入为右侧。

族非空不能去掉：`IPAsym.fsound_nil`：`FSoundLifts [] S x ⇔ (I → Interpretable S x)`。`FRect` 带守卫 `Interpretable S x →`，所以每条无意义消息都是 `FRect`，包括空族时；而空族下可靠性提升要求 x 有意义（输出只要有意义，在 `obs_total` 下就看到了一切）。实例：`IPInstance4.empty_asym`（`Void` 在空族下 `FRect` 而不 `FRelRect`）。

## 5. IP33–IP34：整体独立下的必要性与充要条件

**定理** `IPAsym.fsound_frect`：`FIndep Os → FSoundLifts Os S x → FRect S Os x`。**不需要可判定性**。

证明按主人的提示：见证输出是 x 在去关联解释 `fdec Os S` 下，它的成员观察都包含于 x 的（`fdec_comp_sub`），所以可靠性提升给出：去关联的联合观察包含于 x 的。对任意一组「每个成员选 x 的一个意图」，`FIndep` 给出一个意图在每个位置上与所选意图等价，它属于去关联消息，于是（在联合观察者下）属于 x。`IPAsym.fdec_frect` 单独陈述了「去关联不增加联合意图 ⇒ 矩形」这一步（需要 `FIndep`）。与 IP-II 精确提升的必要性（需要可判定性，用来把「没有 2×2 网格」变成析取）不同，这里只需要构造一个意图，所以不需要判定。

**定理** `IPAsym.fsound_lifts_iff`：`Os ≠ [] → FIndep Os → (FSoundLifts Os S x ↔ FRect S Os x)`。

**二元一致性**：
- `IPAsym.fsound_two`：`Indep O1 O2 → (FSoundLifts [O1; O2] S x ↔ JRect O1 O2 S x)`。IP18 的精确版本需要可判定，这里不需要。
- `IPAsym.rect_in_sound_via_family`：由 `frect_sound` 重新推出 IP-II 的 `IPRect.rect_in_sound`（前提相同）。

**转换形式**：`IPAsym.ip_sound_lift_iff`：在定义域 D 上，对所有目标与所有转换，成员可靠 ⇒ 联合可靠，当且仅当 D 中每个输入满足 `FSoundLifts`；`IPAsym.ip_sound_lift_frect`：族非空且整体独立时，当且仅当 D 中每个输入是 `FRect`。

## 6. IP35–IP36：相对矩形闭包

### 6.1 定义

主人的定义 `RelRect_V(R) = V ∩ Π_i π_i(R)`，R 为 x 的联合观察，V 为可实现的联合观察。在本模型中，每个意图 `c : I` 都是可实现的：字段之间的依赖由意图空间 I 与观察者本身承载（例如 XOR 观察者 `IPFDep.X3` 由两个坐标决定）。所以无约束形式是

```
FRelRect Os S x := ∀ c, (∀ O ∈ Os, Seen S O x c) → Seen S (obs_meets Os) x c
```

即「每个分量都在 x 中被观察到的意图，都在 x 中被联合观察到」（`IPRelRect.FRelRect`）。它恰好是 `R = RelRect(R)`：`IPRelRect.relrect_fdec_exact`：`FRelRect ⇔ x 与其去关联在联合观察者下等价`。

带显式可实现性谓词 `V : I → Prop` 的形式 `IPRelRect.FRelRectV V` 只要求 V 中的意图；对应的提升性质 `IPRelRect.FSoundLiftsV V` 只对意图都落在 V 中的目标量化（目标格式只能表达 V 中的意图，例如字段之间有定义域约束的协议）。

- `IPRelRect.relrect_v_true`：V 取全体时就是 `FRelRect`；`IPRelRect.fsound_v_true` 同理。
- `IPRelRect.relrect_v_mono`：V 越小（约束越多），满足条件的消息越多；`IPRelRect.relrect_v_all`：`FRelRect` 对一切 V 成立。
- `IPRelRect.relrect_v_self`：V 必须事先固定；如果从 x 本身取 V（取 x 的联合观察），条件就空真了。这是一个使用上的警示，不是缺陷。

### 6.2 定理

**定理** `IPRelRect.fsound_relrect_iff`：对任意族（包括空族），`FSoundLifts Os S x ↔ FRelRect Os S x`。**无前提**。

**定理** `IPRelRect.fsound_v_iff`：对任意 V 与任意族，`FSoundLiftsV V Os S x ↔ FRelRectV V Os S x`。**无前提**。

主人的猜想成立，而且是在不假设独立性时成立的，这正是 IP35–IP36 的目标：可靠性方向不需要整体独立。

### 6.3 如实评估：哪些是定义展开

- 充分性是展开：输出的意图 k 的每个分量都在 x 中，`FRelRect` 把它放进 x 的联合观察。
- 必要性只用一个见证：去关联消息本身（unit 上的消息，其意图是 V 中每个分量都在 x 中被观察到的 c），它的分量都包含于 x 的。所以这个等价接近定义性：`FRelRect` 就是「对去关联这一个目标的可靠性提升」，定理说这一个目标是最坏情形。
- 不是展开的部分：`FRelRect` 只涉及 S x、观察者与 V，不提目标空间、目标解释、输出、`ISub`，也不对格式量化；它可以在 x 的意图上逐点检查。它与绝对条件 `FRect` 的比较（下一节）以及它与精确提升的关系（第 8 节）才是本阶段的实质内容。

### 6.4 与 `FRect`、`FThin`、`FLifts` 的关系

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| `FRect ⇒ FRelRect` | `IPRelRect.frect_relrect` | 族非空 |
| `FRelRect ⇒ FRect` | `IPRelRect.relrect_frect` | 整体独立 |
| `FRelRect ⇔ FRect` | `IPRelRect.relrect_frect_iff` | 族非空、整体独立 |
| `FThin ⇒ FRect` | `IPRelRect.fthin_frect` | 无（IP-II `IPRect.thin_rect` 沿列表迭代，构造性） |
| `FThin ⇒ FRelRect` | `IPRelRect.fthin_relrect` | 族非空 |
| `FLifts ⇒ FSoundLifts`、`FLifts ⇒ FRelRect` | `IPRelRect.flifts_sound`、`IPRelRect.flifts_relrect` | 无 |
| 二元：`FRelRect [O1;O2] ⇔ JRect` | `IPRelRect.relrect_two` | 独立 |

`flifts_sound` 的证明：对可靠的输出 y，取 y 与 x 的并（y 的解释加上 x 的意图），它的每个成员观察恰好等于 x 的，精确提升给出联合等价，于是 y 的联合观察包含于 x 的。

不独立时 `FRelRect` 严格弱于 `FRect`：见第 9 节 XOR 与重复成员。

### 6.5 退化情形

- 空族：`IPRelRect.relrect_nil`：`FRelRect [] S x ⇔ (I → Interpretable S x)`，与 `IPAsym.fsound_nil` 一致。
- 单元素族总是 `FRelRect`（`IPRelRect.relrect_single`）。
- 只依赖成员集合（`IPRelRect.relrect_members`），所以重复成员不改变它（`IPRelRect.relrect_dup`）；这一点与 `FRect`、`FThin`（依赖位置）不同，而与 `FLifts`（`IPFLift.flifts_members`）一致。
- 族非空时，无意义消息与无歧义消息都是 `FRelRect`（`IPRelRect.relrect_uninterp`、`IPRelRect.unamb_relrect`）。

## 7. IP37：完备性的对偶，源侧与目标侧

### 7.1 目标侧（真正的对偶）

**定理** `IPDual.fcomplete_into_iff`：`FCompleteInto Os S y ↔ FRelRect Os S y`，无前提。
**定理** `IPDual.fcomplete_into_frect`：族非空、整体独立时 `FCompleteInto Os S y ↔ FRect S Os y`。
`IPDual.rect_out_complete_via_family` 由此重新推出 IP-II 的 `IPRect.rect_out_complete`。

即：输出 y 能从每个成员上被它覆盖的输入接受完备性，当且仅当 y 是相对矩形的。这与第 6 节是同一个定理（第 2 节的恒等式）。

### 7.2 源侧（几乎退化）

源侧完备性 `FCompleteLifts x` 与 x 内部的关联无关，而与观察者在 x 的意图处的几何有关：

- `IPDual.FPinned Os S x`：在 x 的每个意图 k 处，有一个成员 O「钉住」k 的联合类：与 k 对 O 等价 ⇒ 与 k 联合等价。
- `IPDual.FNoEscape Os S x`：在 x 的任何意图 k 处，不是每个成员都有「逃逸」（一个与 k 对该成员等价、但与 k 联合不等价的意图）。

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| `FPinned ⇒ FCompleteLifts` | `IPDual.pinned_complete` | 无 |
| `FPinned ⇒ FNoEscape` | `IPDual.pinned_noescape` | 无 |
| `FCompleteLifts ⇔ FNoEscape` | `IPDual.fcomplete_lifts_iff`（`IPDual.complete_noescape`、`IPDual.noescape_complete`） | 成员等价关系可判定 |
| 目标侧可靠 `FSoundFrom ⇔ FNoEscape` | `IPDual.fsound_from_iff` | 可判定 |
| 退化：只有无意义消息满足源侧完备性 | `IPDual.fcomplete_degenerate`、`IPDual.fcomplete_degenerate_iff` | 整体独立、可判定、两个不同位置的观察者都非平凡 |
| 有一个成员比其余都细时，一切消息满足 | `IPDual.fcomplete_finest`、`IPDual.fcomplete_single` | — |
| 无意义消息总满足；空族恰好只有无意义消息满足 | `IPDual.fcomplete_uninterp`、`IPDual.fcomplete_nil` | — |

必要性的见证输出：所有与 k 联合不等价的意图组成的消息。退化定理的直观：独立时，对 k 的每个成员 O，都能找一个意图在 O（以及除某个非平凡位置外的所有位置）上与 k 一致、在那个非平凡位置上与 k 不同；有两个非平凡位置保证每个成员都能找到一个不同于自己的位置。所以「对所有输出量化的完备性提升」不是有用的设计目标，有用的是目标侧的形式。

## 8. IP38：精确、可靠、完备之间的关系与量词顺序

```
FLifts x                      : ∀ y, (成员 y ⊆ x ∧ 成员 x ⊆ y) ⇒ (联合 y ⊆ x ∧ 联合 x ⊆ y)
FSoundLifts x ∧ FCompleteLifts x : (∀ y, 成员 y ⊆ x ⇒ 联合 y ⊆ x) ∧ (∀ y, 成员 x ⊆ y ⇒ 联合 x ⊆ y)
```

- 后者推出前者（`IPAsym.fsound_complete_flifts`），而且**严格更强**：`Line`（三比特上只有一个维度有歧义）精确提升，但不满足源侧完备性提升（`IPInstance4.line_asym`）。所以对单个转换成立的「精确 = 可靠 ∧ 完备」（`IPPreserve.ip_exact_iff`）在提升性质上不成立：量词 ∀y 不能分配到合取的两边，因为精确提升的每一半都可以同时使用两个成员包含作前提。
- 在固定前提处拆开（`IPDual.flifts_split`）：`FLifts ⇔ FSoundEq ∧ FCompleteEq`，两半都只对成员观察相等的目标量化。两半**不对称**：
  - `IPDual.fsound_eq_iff`：`FSoundEq ⇔ FSoundLifts`。可靠的一半限制到成员相等的目标时什么也没有失去（并上 x 的技巧）。因此 `IPDual.flifts_sound_completeeq`：`FLifts ⇔ FSoundLifts ∧ FCompleteEq`，以及 `FLifts ⇒ FSoundLifts`（`IPRelRect.flifts_sound`）。
  - 完备的一半 `FCompleteEq` 严格弱于 `FCompleteLifts`（`IPDual.fcomplete_completeeq`；`Line` 满足前者不满足后者），因为对完备性没有相应的「交」技巧（观察的交不是交的观察）。
- 所以精确提升超出可靠提升的全部内容都在 `FCompleteEq` 中：`Plane` 可靠提升而不精确提升，于是不满足 `FCompleteEq`（`IPInstance4.plane_asym`）。
- 在族非空、整体独立、可判定时（`IPDual.exact_sound_chain`）：`FLifts ⇔ FThin ⇒ FRect ⇔ FRelRect ⇔ FSoundLifts`，且 `FLifts ⇒ FSoundLifts`。

## 9. IP39：严格分离实例

| 实例 | 族 | 成立 | 不成立 | 定理 |
| --- | --- | --- | --- | --- |
| `Line` = {(0,0,c)} | 三比特坐标族 `IPInstance3.pfam`（整体独立、可判定） | `FThin`、`FLifts`、`FRect`、`FRelRect`、`FSoundLifts`、`FCompleteEq` | `FCompleteLifts`、`FNoEscape` | `IPInstance4.line_asym` |
| `Plane` = {(0,b,c)} | 同上 | `FRect`、`FRelRect`、`FSoundLifts`、`FCompleteInto` | `FThin`、`FLifts`、`FCompleteEq` | `IPInstance4.plane_asym` |
| 奇偶 | 同上 | 每对坐标上 `FSoundLifts` | 整族 `FSoundLifts`、`FRelRect` | `IPInstance4.parity_sound` |
| `Full`（四点） | XOR 族 `IPFDep.xfam`（两两独立、非整体独立） | `FRelRect`、`FSoundLifts` | `FRect`、`FLifts`、`FThin`；精确提升的反例是 `stri`（除 (1,0) 外三点） | `IPInstance4.xor_full` |
| 对角 | XOR 族 | `FRelRect`、`FLifts` | `FRect`、`FThin` | `IPInstance4.xor_diag` |
| `stri` | XOR 族 | — | `FRelRect`、`FSoundLifts` | `IPInstance4.xor_tri` |
| 任意消息 / `Full` | 重复成员 `[OA; OA]` | 一切消息 `FRelRect`、`FCompleteLifts`；`Full` 精确提升 | `Full` 不 `FRect`、不 `FThin` | `IPInstance4.dup_asym` |
| `Void`（无意义） | `pfam` / 空族 | `pfam`：`FRect`、`FRelRect`、`FSoundLifts`、`FCompleteLifts`；空族：`FRect`、`FCompleteLifts` | 空族：`FRelRect` | `IPInstance4.empty_asym` |
| `Line` | 空族 | `FRelRect` | `FCompleteLifts` | `IPInstance4.empty_asym` |
| 对角 | 钉住族 `IPInstance4.qfam`（两个观察者各钉住对角的一点） | `FPinned`、`FCompleteLifts` | `FRelRect`、`FSoundLifts` | `IPInstance4.pinned_case` |
| 对角 | 坐标对 `[OA; OB]`，约束 V = 「两坐标相等」 | `FRelRectV V`、`FSoundLiftsV V` | `FRelRect`、`FSoundLifts` | `IPInstance4.v_case` |

XOR 族上的 `Full` 值得注意：一条包含全部意图的消息当然不会被任何输出「多说」，可靠性提升平凡成立；可是它不是 `FRect`，因为 `FRect` 要求任意组合「OA 取第一个意图的值、OB 取第二个的、X3 取第三个的」都被实现，而三个字段之间的函数依赖使这种组合可能根本不存在。这说明非独立族上 `FRect` 是错误的条件，相对闭包才是正确的；与精确提升对比：`Full` 不精确提升，对角精确提升，两者都可靠提升。

**严格包含关系**（`IPInstance4.strict_asym`）：

```
FThin ⊊ FRect                      （Plane；FThin ⇒ FRect 无前提）
FRect ⊆ FRelRect（族非空），独立时相等；不独立时严格（XOR 上的 Full；[OA; OA] 上的 Full）
FLifts ⊊ FSoundLifts = FRelRect     （Plane）
FThin ⊊ FLifts（族非空，不独立时严格；对角在 XOR 族上）
FSoundLifts ∧ FCompleteLifts ⊊ FLifts（Line）
FCompleteLifts ⊄ FSoundLifts         （钉住例）； FSoundLifts ⊄ FCompleteLifts（Line）
FCompleteLifts ⊊ FCompleteEq          （Line）
FRelRect ⊊ FRelRectV V                （对角，V = 两坐标相等）
```

`IPInstance4.ip4_nonvacuous`：`FRelRect`、`FSoundLifts`、`FCompleteInto`、`FCompleteLifts`、`FPinned`、`FNoEscape`、`FRelRectV`、`FSoundLiftsV` 每个都在有意义的消息上有成立与不成立的实例。

## 10. IP40：总表

`IPInstance4.asym_table` 把下列结论收在一个定理里，对任意意图空间、族、解释与消息：

| 内容 | 前提 |
| --- | --- |
| `FLifts ⇔ FThin`；`FThin ⇒ FLifts` | 族非空、整体独立、可判定；后者只需族非空 |
| `FSoundLifts ⇔ FRelRect` | 无 |
| `FSoundLifts ⇔ FRect`；`FRect ⇒ FSoundLifts` | 族非空、整体独立；后者只需族非空 |
| `FCompleteInto ⇔ FRelRect` | 无 |
| `FCompleteLifts ⇔ FNoEscape`；`FPinned ⇒ FCompleteLifts` | 可判定；后者无 |
| `FSoundLifts ∧ FCompleteLifts ⇒ FLifts ⇒ FSoundLifts`；`FLifts ⇔ FSoundLifts ∧ FCompleteEq` | 无 |

## 11. 定理表

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `IPAsym.fcomplete_into_sound`、`IPAsym.fsound_from_complete` | 四种非对称提升只是两个性质（改名） | — |
| `IPAsym.fdec_comp`、`IPAsym.fdec_complete`、`IPAsym.sdec_fdec` | 族去关联：成员观察不变，联合观察不减；二元时是 `sdec` | — |
| `IPAsym.frect_sound` | `FRect ⇒ FSoundLifts` | 族非空 |
| `IPAsym.fsound_nil` | 空族的可靠性提升 ⇔ 意图空间有居民时 x 有意义 | — |
| `IPAsym.fsound_frect`、`IPAsym.fdec_frect` | `FSoundLifts ⇒ FRect` | 整体独立（不需可判定） |
| `IPAsym.fsound_lifts_iff`、`IPAsym.fsound_two`、`IPAsym.rect_in_sound_via_family` | 充要条件；二元一致 | 族非空、整体独立 |
| `IPAsym.ip_sound_lift_iff`、`IPAsym.ip_sound_lift_frect` | 转换形式 | 后者：族非空、整体独立 |
| `IPRelRect.fsound_relrect_iff`、`IPRelRect.fsound_v_iff` | 可靠性提升 ⇔ 相对矩形 | 无 |
| `IPRelRect.relrect_fdec_exact` | 相对矩形 ⇔ R = RelRect(R) | — |
| `IPRelRect.relrect_v_true`、`IPRelRect.relrect_v_mono`、`IPRelRect.relrect_v_all`、`IPRelRect.relrect_v_self` | V 的作用 | — |
| `IPRelRect.frect_relrect`、`IPRelRect.relrect_frect`、`IPRelRect.relrect_frect_iff` | 相对与绝对闭包 | 族非空 / 整体独立 |
| `IPRelRect.fthin_frect`、`IPRelRect.fthin_relrect` | 细 ⇒ 矩形 ⇒ 相对矩形 | 无 / 族非空 |
| `IPRelRect.flifts_sound`、`IPRelRect.flifts_relrect` | 精确提升 ⇒ 可靠提升 | 无 |
| `IPRelRect.relrect_nil`、`IPRelRect.relrect_single`、`IPRelRect.relrect_members`、`IPRelRect.relrect_dup`、`IPRelRect.relrect_two` | 退化情形、成员集合、二元 | — |
| `IPDual.fcomplete_into_iff`、`IPDual.fcomplete_into_frect`、`IPDual.rect_out_complete_via_family` | 目标侧完备 ⇔ 相对矩形 | 无 / 族非空、整体独立 |
| `IPDual.pinned_complete`、`IPDual.fcomplete_lifts_iff`、`IPDual.fsound_from_iff` | 源侧完备、目标侧可靠 ⇔ 无逃逸 | 可判定 |
| `IPDual.fcomplete_degenerate`、`IPDual.fcomplete_degenerate_iff` | 源侧完备只剩无意义消息 | 整体独立、可判定、两个非平凡位置 |
| `IPDual.fcomplete_finest`、`IPDual.fcomplete_single`、`IPDual.fcomplete_nil`、`IPDual.fcomplete_uninterp` | 源侧完备的退化情形 | — |
| `IPDual.flifts_split`、`IPDual.fsound_eq_iff`、`IPDual.flifts_sound_completeeq`、`IPDual.fcomplete_completeeq` | 精确提升的两半，不对称 | — |
| `IPDual.exact_sound_chain` | 独立情形的完整图景 | 族非空、整体独立、可判定 |
| `IPInstance4.strict_asym`、`IPInstance4.asym_table`、`IPInstance4.ip4_nonvacuous` | 严格包含、总表、非空实例 | — |

## 12. 假设审计

- 无公理、`Admitted`、`Parameter`；无经典逻辑、函数外延、命题外延、证明无关（`scripts/check-ip.sh`）。
- 前提都是定理的显式假设：
  - 族非空：`IPAsym.frect_sound`、`IPRelRect.frect_relrect`、`IPRelRect.fthin_relrect` 及由它们得到的充要条件（`IPAsym.fsound_nil`、`IPRelRect.relrect_nil` 说明必要）。核心定理 `IPRelRect.fsound_relrect_iff` 不需要。
  - 整体独立 `FIndep`：只在把相对闭包换成绝对闭包时需要（`IPAsym.fsound_frect`、`IPRelRect.relrect_frect`），以及源侧完备的退化定理。
  - 可判定 `ODec`：只在源侧完备性（`IPDual.complete_noescape`、`IPDual.noescape_complete`、`IPDual.fcomplete_degenerate`）中；可靠性方向与目标侧完备性方向完全不需要。
- 提升性质对 `Type` 中的目标空间量化；所有必要性证明只用 `unit`、原消息空间作目标。
- IP-I、IP-II、IP-II-B 的 Rocq 文件未修改；SD 文件未修改；新文件不依赖 `IPBridge.v`。

## 13. 限制

- `FRelRect` 的无前提充要条件接近定义展开（第 6.3 节）；它的价值在于把一个对所有目标格式量化的性质化成只看输入意图集合的条件，并且在独立时与 `FRect` 一致、不独立时给出正确的（更弱的）条件。
- 可实现性约束 V 是在意图层面、而不是在观察类层面给出的；~~对不在联合观察者下饱和的 V，条件依赖于代表元的选择。~~ **更正（IP-III-B，见 `docs/ip-v5.md`）**：删去的一句过强。某个具体意图是否属于 V 可以依赖代表元，但整个条件只依赖 V 覆盖了哪些联合观察等价类：`IPSat.relrect_sat_iff` 证明 `FRelRectV V ⇔ FRelRectV (SatV (obs_meets Os) V)`，无前提（`Seen` 在观察等价下饱和，联合观察者比每个成员都细）；`IPSat.fsound_sat_iff` 对可靠性提升 `FSoundLiftsV` 给出同样结论，`IPSat.relrect_sat_eq` 说明饱和相同的两个约束给出相同的条件。饱和必须在联合观察者下进行：只在单个成员下饱和会改变条件（`IPInstance5.sat_member_changes`）。V 应当由目标格式事先给定，从消息本身取 V 会使条件空真（`IPRelRect.relrect_v_self`）。
- 源侧完备性的刻画 `FNoEscape` 需要可判定；没有可判定时只有 `FPinned` 的充分性。
- `FCompleteEq`（精确提升的完备一半）在独立时是否等价于 `FThin` 没有证明（见下节）。
- 只研究有限族与单消息的静态转换；授权改写（允许某些字段改变）、多消息、具体 H2/H3→H1 翻译不在本阶段。

## 14. IP-III-B 的开放问题（授权改写与语义关联）

1. （IP-III-B 已部分回答，见 `docs/ip-v5.md`：受保护族 P、授权关系 A、逐字段与联合授权 `IPAuthJoint.fauth_lifts_iff`。）授权改写：允许改写维度集合 W 时，保持要求变为「W 以外的维度精确、W 内的维度可靠（或任意）、W 与 W 以外的关联可靠」。能否把本文的相对闭包推广为「对 W 以外的联合观察者精确、对整族可靠」的混合提升，并给出输入侧的结构条件。
2. `FCompleteEq` 的结构刻画：独立、可判定时它是否就是 `FThin`（二元情形 IP18 的必要性证明所用的见证正是完备方向的反例，但同时用到了矩形性）。
3. 非对称观察者：用偏序（而不是等价关系）表示「输出可以比输入更具体」，看本文的 `Seen`、`ISub` 与相对闭包如何推广。
4. 约束 V 的来源：在 H2/H3→H1 翻译中，V 应当是 H1 可表达的意图集合（例如伪首部到请求行的约束、多个同名字段的合并规则），这需要 IP-V 的具体解释。
