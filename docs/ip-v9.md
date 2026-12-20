# 意图保持（IP）：第四阶段 D 报告（IP81–IP90）：资源敏感的意图保持与统一表达

> **IP v1.0 — Frozen**（IP-VI-B）：本报告是冻结基线的一部分，原文保留；总结、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)。

问题：IP-IV-B 在 `WellAnchored`、同一内容类型、两端列表长度匹配下证明了 `RequestIntegrity ⇔ OExcl ∧ IdASound`（`IPSDBridge.ri_identity_min`）。`IdASound` 是带身份意图上的 IP-III-B 授权可靠性；残留的 `OExcl`（来源排他）之所以落在意图保持之外，是因为集合语义不记录一个输入见证被使用了几次。改变保持的语义——每个输入至多被使用一次——能否把来源排他性变成保持性质的一部分？

回答（限定在形式化模型与明确前提之内）：

- **能，在 SD 的单段请求完整性上是精确等价。** 定义资源敏感的授权可靠性 `IPLinear.LinearSound Q X Y R`：存在一个从输出位置到输入位置的**单射** `f`，每个输出 `j` 都在归属关系内（`R (f j) j`），且内容授权（`Q X[f j] Y[j]`）；不要求每个输入都被使用（保留合法拒绝）。在 `WellAnchored` 与两端列表长度匹配下，`RequestIntegrity ⇔ LinearSound Pol X Y OriginP`（`IPLinearBridge.ri_linear`）。定义里**没有** `OExcl`：排他性来自匹配的单射性与 `WellAnchored` 给出的来源唯一性（`IPSDBridge.wa_ounique`）。两端内容类型可以不同；若同一类型，它也恰是带身份意图上、把 `∃` 换成单射见证选择的 IP-III-B 授权可靠性 `IPLinear.IdLSound`（`IPLinearBridge.ri_linear_ident`、`IPLinear.idlsound_linear`）。三个前提各有反例（第 6 节）。
- **陷阱成立，并且是唯一的障碍。** 存在合法单射匹配不意味着实际归属排他：两个输出各以两个输入为候选（完整 2×2 归属）时匹配存在，`OExcl` 与 `OUnique` 都不成立（`IPLinear.linear_trap`，SD 实例 `IPInstance9.ri_trap_sd`）。有 `OUnique` 时匹配被迫等于来源函数，单射性恰是输出范围内的排他：`OUnique ⇒ (LinearSound ⇔ OExclIn (length Y) ∧ SrcAuth)`（`IPLinear.linear_unique_iff_in`，无界条件）；再加 `DstIn (length Y)`（归属的目标都是真实出现）才得到负责人写的 `LinearSound ⇔ OExcl ∧ IdASound`（`IPLinear.linear_unique_iff`）；没有 `DstIn` 时界外归属破坏 `OExcl` 而不影响 `LinearSound`（`IPLinear.linear_needs_dstin`）。不加 `OUnique` 时的精确刻画：`LinearSound` ⇔ 归属中含有一个良构的部分单射子归属，其上 `IdASound`（`IPLinear.linear_sub_iff`），即授权归属图上存在饱和输出的匹配（`IPLinear.linear_amatch`，Hall 型条件；Hall 定理本身未证明）。
- **不需要 `WellAnchored` 时的边界。** 只保留长度前提：`RequestIntegrity ⇔ Exclusive (hr Hn) ∧ O3Unique Origin3 ∧ LinearSound Pol X Y OriginP`（`IPLinearBridge.ri_linear_general`）。来源排他已在线性部分内；剩下两项在外：`O3Unique`（SD 的双重唯一）**不是**资源性质——任何匹配性质在归属上向上封闭，唯一性向下封闭（`IPLinear.linear_mono`、`IPSeqIntent.ounique_antimono`）；`Exclusive` **是**资源性质，但资源是最后一跳读方报文的**锚点**，不是归属的位置：`Exclusive ⇔ 存在锚点到读方位置的单射分配`（`IPLinearBridge.exclusive_amatch`），于是 `RequestIntegrity ⇔ 锚点匹配 ∧ O3Unique ∧ LinearSound`（`IPLinearBridge.ri_resource`），三项各不可去（`IPInstance9.ri_resource_needs_unique`、`IPInstance9.ri_resource_needs_anchor`），并且三元归属上任何「唯一性 ∧ 线性可靠性」都不能刻画 `RequestIntegrity`（`IPInstance9.ri_not_linear3`）。把写方出现（`hw` 中的位置）作资源时，锚点排他恰在写方「位置-锚点单射」（⇔ `WellAnchored ∧ NoDup`）下可表达（`IPLinearBridge.exclusive_wocc_iff`、`IPLinearBridge.wposexcl_iff`），而这时 `ri_linear` 本来就成立。
- **完备、精确、组合、多重集。** 资源敏感的完备（每个输入匹配一个不同的输出）是逆关系上的线性可靠（`IPLinear.complete_flip`）；精确（匹配到输入上是满的）⇔ 线性可靠 ∧ 长度相等（`IPLinear.linear_exact_iff`），有 `OUnique` 时 ⇔ `Bij ∧ PairsIn`（`IPLinear.exact_unique_iff`），再加保序 ⇔ IP-IV-A 的 `IdPres ∧ PairsIn`（`IPLinear.exact_idpres`）。线性可靠沿共享中间列表无条件组合，匹配取函数复合，中间见证就是实际中间出现（`IPLinearComp.linear_acomp`、`IPLinearComp.lmatch_acomp_via`、`IPLinearComp.linear_N`）。`Q = eq` 时线性可靠推出内容的多重集包含（`IPMultiset.linear_msub`），多重集包含恰是「忘掉归属」的线性可靠（`IPMultiset.msub_iff`）；它不表达消息身份（`IPMultiset.msub_not_identity`）。

所有新抽象文件只依赖 IP 文件与 Stdlib；SD 依赖集中在两个新桥接文件 `theories/IPLinearBridge.v`、`theories/IPInstance9.v`，已加入 `scripts/check-ip.sh` 的桥接白名单。**SD 文件未修改**（`scripts/check-sd.sh` 通过）。

## 0. 结论摘要

| 问题 | 回答 | 定理 | 前提 |
| --- | --- | --- | --- |
| 线性可靠 ⇒ 普通授权可靠 | 成立 | `IPLinear.linear_srcauth`、`IPLinear.linear_idsound`、`IPLinear.lasound_asound` | 无 |
| 线性可靠 ⇒ 输出数 ≤ 输入数 | 成立（匹配上的鸽巢） | `IPLinear.linear_le`、`IPLinear.injon_le` | 无 |
| `OExcl ∧ IdASound` ⇒ 线性可靠 | 成立，构造性（有限选择，无需可判定） | `IPLinear.excl_linear`、`IPLinear.exclin_linear`、`IPLinear.fin_choice` | 无（只用输出范围内的排他） |
| 线性可靠 ⇒ `OExcl` | 否（陷阱） | `IPLinear.linear_trap`、`IPInstance9.ri_trap_sd` | — |
| 有唯一性时的精确关系 | `LinearSound ⇔ OExclIn (length Y) ∧ SrcAuth`；加 `DstIn` 后 `⇔ OExcl ∧ IdASound` | `IPLinear.linear_unique_iff_in`、`IPLinear.linear_unique_iff` | `OUnique`（+ `DstIn`） |
| `DstIn` 必要吗 | 对全关系上的 `OExcl` 必要 | `IPLinear.linear_needs_dstin` | — |
| 无唯一性时的刻画 | 存在良构部分单射子归属，其上 `IdASound`；等价于授权归属图的饱和匹配 | `IPLinear.linear_sub_iff`、`IPLinear.linear_amatch`、`IPLinear.lmatch_amatch` | 无 |
| 带身份意图形式 | `IdLSound`（单射见证选择的 `ASound`）⇔ `LinearSound` | `IPLinear.idlsound_linear` | 同一内容类型 |
| `RequestIntegrity ⇔ LinearSound` | 成立 | `IPLinearBridge.ri_linear`、`IPLinearBridge.ri_linear_ident`、`IPLinearBridge.ri_exact` | `WellAnchored`、两个长度 |
| 不要 `WellAnchored` | `⇔ Exclusive ∧ O3Unique ∧ LinearSound`；`Exclusive ⇔` 锚点匹配 | `IPLinearBridge.ri_linear_general`、`IPLinearBridge.ri_resource`、`IPLinearBridge.exclusive_amatch` | 两个长度 |
| 锚点排他由写方出现表达 | 在 `HopSI` 与写方位置-锚点单射（⇔ `WellAnchored ∧ NoDup`）下 | `IPLinearBridge.exclusive_wocc_iff`、`IPLinearBridge.wposexcl_iff` | 各有反例 |
| 完备 / 精确 | 完备 = 逆向线性可靠；精确 ⇔ 可靠 ∧ 长度相等 ⇔ 可靠 ∧ 完备 | `IPLinear.complete_flip`、`IPLinear.linear_exact_iff`、`IPLinear.exact_sound_complete` | 无 |
| 精确与双射、身份保持 | `OUnique ∧ AttrWF` 下 ⇔ `Bij ∧ PairsIn`；加保序 ⇔ `IdPres ∧ PairsIn` | `IPLinear.exact_unique_iff`、`IPLinear.exact_idpres`、`IPLinear.exact_sub_iff` | `OUnique`、`AttrWF`（、`OrderPres`） |
| 顺序组合 | 无条件（共享中间列表） | `IPLinearComp.linear_acomp`、`IPLinearComp.idlsound_acomp`、`IPLinearComp.complete_acomp`、`IPLinearComp.exact_acomp`、`IPLinearComp.linear_N` | 中间一致（反例 `IPLinearComp.linear_acomp_needs_agree`） |
| 端到端 ⇒ 逐段 | 否 | `IPLinearComp.linear_not_reflect` | — |
| 多重集包含 | `= ∃ R, LinearSound eq`；置换 `= LinearExact eq`（全关系） | `IPMultiset.msub_iff`、`IPMultiset.perm_exact` | 内容可判定相等（仅定义多重集计数用） |
| 多重集包含表达身份吗 | 否 | `IPMultiset.msub_not_identity`、`IPMultiset.msub_not_attributional` | — |

## 1. 文件与检查

| 文件 | 类别 | 内容 |
| --- | --- | --- |
| `theories/IPLinear.v` | 抽象 | IP82–IP84、IP86：`InjOn`、`AMatch`、`LMatch`、`LinearSound`、`AuthEdge`、`LASound`、`IdLSound`、`OExclIn`、`LinearComplete`、`LinearExact`；与普通可靠性、计数、`OExcl`、`OUnique`、`DstIn` 的精确关系；陷阱；子归属刻画；完备、精确与 `Bij`、`IdPres` |
| `theories/IPLinearComp.v` | 抽象 | IP87：匹配的复合、带身份意图形式的组合、完备与精确的组合、中间一致性、逆命题反例、n 段 |
| `theories/IPMultiset.v` | 抽象 | IP88：计数定义的多重集包含 `MSub`；与位置匹配的精确关系；置换与精确匹配；内容重数与消息身份 |
| `theories/IPLinearBridge.v` | 桥接 | IP85、IP89：`RequestIntegrity ⇔ LinearSound`；不要 `WellAnchored` 的三分解；锚点与写方出现作资源 |
| `theories/IPInstance9.v` | 桥接 | IP90：SD 上的陷阱、前提极小性、锚点与写方出现的反例、非空实例 |

`scripts/check-ip.sh`：所有 IP 文件中的 `Theorem`、`Lemma`、`Corollary`、`Example`（共 989 条，其中本阶段 100 条）在 `Print Assumptions` 下闭合；无 `Admitted`、公理、经典库、外延库；桥接白名单为 `IPBridge.v`、`IPAuthBridge.v`、`IPSDBridge.v`、`IPInstance7.v`、`IPMultiBridge.v`、`IPInstance8.v`、`IPLinearBridge.v`、`IPInstance9.v`；`docs/ip-v1.md` 到本文引用的名字都存在。

## 2. IP81：审计

| 已有对象 | 文件 | 提供什么 | 本阶段如何使用 |
| --- | --- | --- | --- |
| `AttrAuth R A` | `IPSeqIntent` | 带身份意图 `(位置, 意图)` 上的授权：位置由归属授权，意图由 `A` 授权 | `IdLSound` 用同一个授权，只把见证从 `∃` 换成单射选择 |
| `IdASound Q X Y R` | `IPSeqIntent` | `ASound (AttrAuth R Q)`；恰是共享见证 `SrcAuth`（`IPSeqIntent.idsound_srcauth`） | 线性可靠的「集合版」；`IPLinear.linear_idsound` |
| `OExcl`、`OUnique`、`DstIn`、`SrcIn` | `IPSeq`、`IPOrigin3` | 排他、唯一、目标有效、来源有效，各自独立 | 精确关系中的前提；新增 `OExclIn m R`（只在 `m` 以内的输出上排他） |
| `ri_identity_min` | `IPSDBridge` | `WellAnchored`、同类型、长度下 `RequestIntegrity ⇔ OExcl ∧ IdASound` | `ri_linear` 的起点（实际复用的是异类型的 `IPSDBridge.ri_lists_min`） |
| `wa_ounique` | `IPSDBridge` | `WellAnchored ⇒ OUnique OriginP` | 匹配被唯一性固定 |
| `origin3_dst` | `IPSDBridge` | 最终位置总是有效（`DstIn`） | SD 上 `DstIn` 自动成立 |
| `srcs_list`、`inj_le`、`origin_le` | `IPSeq` | 构造性来源列表与鸽巢 | `IPLinear.injon_le`；本阶段另写不需要上界的 `IPLinear.fin_choice` |
| `origin_fun`、`bij_funs`、`funs_bij`、`fgraph` | `IPSeqCount` | 唯一 + 存在 ⇒ 来源函数；双射 ⇔ 互逆函数 | 匹配的图就是 `fgraph` 形状的部分单射（`IPLinear.linear_sub_iff`） |
| `idsound_mono`、`ounique_antimono`、`oexcl_antimono` | `IPSeqIntent` | 可靠性向上封闭，唯一与排他向下封闭 | 解释为什么 `O3Unique` 不能成为资源性质 |
| `ri_not_attributional` | `IPInstance7` | `Exclusive` 不能由三元归属的外延性质表达 | `IPInstance9.ri_not_linear3` |
| `acomp`、`mcomp`、`rcomp`、`polN`、`acompN` | `IPAttrComp`、`IPSeqRIComp`、`IPAuthComp`、`IPPathN` | IP-IV-C 的复合 | IP87 直接复用 |

## 3. IP82：定义

```
InjOn m f        := ∀ j j' < m, f j = f j' → j = j'
AMatch m R f     := InjOn m f ∧ ∀ j < m, R (f j) j
LMatch Q X Y R f := InjOn |Y| f ∧ ∀ j y, Y[j] = y → ∃ x, X[f j] = x ∧ R (f j) j ∧ Q x y
LinearSound Q X Y R := ∃ f, LMatch Q X Y R f
```

- `f` 是 `nat → nat`，单射性只要求在输出范围内，来源上界由 `X[f j]` 存在给出（与 `IPSeq` 一致，不用 `Fin`）。
- 不要求覆盖：输入可以不被任何输出使用（合法拒绝，`IPLinear.linear_not_complete`）。
- `AuthEdge Q X Y R i j := R i j ∧ ∃ x y, X[i] = x ∧ Y[j] = y ∧ Q x y` 是授权归属图；`LMatch` 恰是它的 `AMatch`（`IPLinear.lmatch_amatch`），所以线性可靠是一个纯二部图匹配问题。
- 意图形式：`LASound A S1 S2 x y := ∃ g, (∀ k ∈ S2 y, g k ∈ S1 x ∧ A (g k) k) ∧ g 在 S2 y 上单射`——IP-III-B 的 `ASound` 把 `∀k ∃i` 换成单射见证选择。`IdLSound Q X Y R := LASound (AttrAuth R Q) (SeqSem (sself C)) (SeqSem (sself C)) X Y`。`IPLinear.idlsound_linear`：`IdLSound ⇔ LinearSound`。所以线性可靠**字面上**是带身份意图集合上的一种意图保持性质，只是见证要求不重复使用。

## 4. IP83

- `IPLinear.lasound_asound`、`IPLinear.linear_srcauth`、`IPLinear.linear_idsound`、`IPLinear.idlsound_idasound`：线性可靠推出普通（共享见证）授权可靠。
- `IPLinear.linear_le`：`length Y ≤ length X`（由 `IPLinear.injon_le`，即 `IPSeq.inj_le` 应用于匹配的图）。
- `IPLinear.linear_mono`、`IPLinear.linear_qmono`：对归属与策略都向上封闭。这一点决定了第 5 节的陷阱：任何「存在匹配」的性质都看不见没被选中的边。
- 严格性：`IPLinear.idsound_not_linear`（`[true] → [true; true]` 复制：普通可靠成立，线性可靠不成立）。

## 5. IP84：陷阱与它的解决

**陷阱**（`IPLinear.linear_trap`）：`X = Y = [true; true]`，`R = r_full2`（两个输出各以两个输入为来源）。恒等匹配合法，`LinearSound`、`IdASound`、`AttrWF`、`OExists`、`OCover` 都成立，`OExcl` 与 `OUnique` 都不成立。SD 上的同一形状：`IPInstance9.ri_trap_sd`（最后一跳两个读方报文共享锚点 0、各被两个写方拥有，`OriginP` 恰是 `r_full2`），`RequestIntegrity` 不成立。

**精确关系：**

| 方向 | 定理 | 前提 |
| --- | --- | --- |
| `OExclIn (length Y) R ∧ SrcAuth ⇒ LinearSound` | `IPLinear.exclin_linear` | 无（同类型时 `IPLinear.excl_linear`：`OExcl ∧ IdASound ⇒ LinearSound`） |
| `LinearSound ⇒ OExclIn (length Y) R` | `IPLinear.linear_exclin` | `OUnique` |
| `LinearSound ⇔ OExclIn (length Y) R ∧ SrcAuth` | `IPLinear.linear_unique_iff_in` | `OUnique` |
| `LinearSound ⇔ OExcl ∧ IdASound` | `IPLinear.linear_unique_iff` | `OUnique`、`DstIn (length Y)` |
| `AttrWF ∧ OExists ∧ OExcl ∧ PairsIn ⇔ LinearSound`（两种内容类型） | `IPLinear.linear_lists_iff` | `OUnique`、`DstIn (length Y)` |
| `LinearSound ⇔ ∃ R' ⊆ R, AttrWF ∧ OUnique R' ∧ OExcl R' ∧ IdASound R'` | `IPLinear.linear_sub_iff` | 无 |

关于界：

- **来源界不需要**：有 `OUnique` 时，归属里任何来源都等于匹配选中的那个，而它在 `X` 内（`IPLinear.srcauth_wf`）。
- **目标界需要**（负责人提示的「界外归属」）：`r_fork` 把输入 0 同时归属到输出 0 和（界外的）输出 1；在 `X = Y = [true]` 上 `LinearSound`、`OUnique`、`OExclIn 1` 都成立，`OExcl` 不成立（`IPLinear.linear_needs_dstin`）。所以负责人写的 `OUnique ⇒ (LinearSound ⇔ OExcl ∧ IdASound)` 需要补上 `DstIn (length Y)`；只看界内输出时用 `OExclIn`，则不需要任何界。SD 上 `DstIn` 自动成立（`IPSDBridge.origin3_dst`）。
- **`OUnique` 需要**：陷阱（`IPLinear.linear_needs_unique`）。

无 `OUnique` 时，`IPLinear.linear_amatch` 把问题化为授权归属图上饱和所有输出的匹配。由 Hall 婚配定理，它等价于：任意 `k` 个输出至少有 `k` 个授权来源。本阶段**没有**证明 Hall 定理，只给出子归属刻画；`IPLinear.amatch_unique_iff` 是唯一性下的退化情形（匹配 ⇔ 存在 ∧ 界内排他）。

## 6. IP85：`RequestIntegrity ⇔ LinearSound`

```
ri_linear : WellAnchored (hw Hn) → |X| = |hr H0| → |Y| = |hr Hn| →
  (RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol ⇔ LinearSound Pol X Y (OriginP Hn s))
```

证明：`IPSDBridge.ri_lists_min` 给出 `AttrWF ∧ OExists ∧ OExcl ∧ PairsIn`；`IPSDBridge.wa_ounique` 给出 `OUnique`，`IPSDBridge.origin3_dst` 给出 `DstIn`；`IPLinear.linear_lists_iff` 完成。`LinearSound` 的定义里没有 `OExcl`，也没有 `RequestIntegrity` 的任何成分；排他性是由匹配的单射性在唯一性下**推出**的（`IPLinear.linear_exclin`）。

变体：同一内容类型时 `⇔ IdLSound`（`IPLinearBridge.ri_linear_ident`）；两跳长度相等时 `⇔ LinearExact`（`IPLinearBridge.ri_exact`）。

**前提的必要性：**

| 前提 | 去掉后 | 反例 |
| --- | --- | --- |
| `WellAnchored (hw Hn)` | `LinearSound` 成立、`RequestIntegrity` 不成立（两个写方标识指向同一锚点，双重唯一失败） | `IPInstance9.ri_linear_needs_wa`（复用 `IPInstance7.ri_identity_needs_wa`）；陷阱形状 `IPInstance9.ri_trap_sd` |
| `length X = length (hr H0)` | 同上（来源超出源跳） | `IPInstance9.ri_linear_needs_lx` |
| `length Y = length (hr Hn)` | 同上（`Y = []` 时线性可靠空真） | `IPInstance9.ri_linear_needs_ly` |
| 同一内容类型 | **不需要**（`ri_linear` 对 `CA`、`CF` 成立）；只有意图形式 `IdLSound` 需要共享意图空间 | — |
| `DstIn` | SD 上自动成立 | `IPSDBridge.origin3_dst` |

`LinearSound` 本身的每一部分也是必要的：内容授权失败（`IPInstance7.policy_needed`）与来源复用（`IPInstance7.oexcl_needed`）都使 `RequestIntegrity` 失败，由 `IPLinearBridge.ri_linear`（两例都在 `WellAnchored` 的 `Hna` 上）`LinearSound` 同时失败。非空：`IPInstance9.ip9_nonvacuous`。

## 7. IP86：资源敏感的完备与精确

```
LinearComplete Q X Y R := ∃ g, InjOn |X| g ∧ ∀ i x, X[i] = x → ∃ y, Y[g i] = y ∧ R i (g i) ∧ Q x y
LinearExact Q X Y R    := ∃ f, LMatch Q X Y R f ∧ ∀ i < |X|, ∃ j < |Y|, f j = i
```

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| 完备是逆关系、逆策略上的线性可靠（定义展开） | `IPLinear.complete_flip` | — |
| 完备 ⇒ `|X| ≤ |Y|` | `IPLinear.complete_le` | — |
| 有限集合到自身的单射是满射 | `IPLinear.injon_onto` | — |
| 精确 ⇔ 线性可靠 ∧ `|Y| = |X|` | `IPLinear.linear_exact_iff` | — |
| 精确 ⇔ 线性可靠 ∧ 完备（两个匹配可以不同） | `IPLinear.exact_sound_complete`、`IPLinear.exact_complete`、`IPLinear.sound_complete_exact` | — |
| 完备 ⇔ `OUnique` ∧ 输入侧共享见证 | `IPLinear.complete_excl_iff` | `OExcl`、来源界（`linear_unique_iff_in` 的对偶） |
| 精确 ⇔ `Bij ∧ PairsIn` | `IPLinear.exact_unique_iff` | `OUnique`、`AttrWF` |
| 精确 ⇔ 某个 `Bij` 子归属上 `PairsIn` | `IPLinear.exact_sub_iff` | — |
| 精确 ⇔ `IdPres ∧ PairsIn`；`Q = eq` 时 `X = Y` | `IPLinear.exact_idpres`、`IPLinear.exact_eq_order` | `OUnique`、`AttrWF`、`OrderPres` |

单射 / 满射 / 双射与计数、来源性质的对应：单射匹配（可靠）↔ `m ≤ n`，在唯一性下 ↔ `OExcl`；逆向单射（完备）↔ `n ≤ m`，在排他性下 ↔ `OUnique` 与 `OCover` 一侧；双射（精确）↔ `m = n` ↔ `Bij`（唯一性下）。见证：`IPLinear.linear_not_complete`（合法拒绝：可靠、不完备、不覆盖）、`IPLinear.complete_not_sound`、`IPLinear.exact_swap`（精确、双射、不保序、`X ≠ Y`）、`IPLinear.linear_nonvacuous`。

## 8. IP87：顺序组合

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| 匹配取函数复合 `k ↦ f (g k)`，组合为 `acomp R1 R2`、`mcomp Q1 Q2` 上的匹配 | `IPLinearComp.lmatch_acomp`、`IPLinearComp.linear_acomp` | 共享中间列表 `Y`，无其他 |
| 组合的中间见证是实际中间出现 `Y[g k]`（IP-IV-C 的层次 3） | `IPLinearComp.lmatch_acomp_via` | 同上 |
| 意图形式（`rcomp`）组合 | `IPLinearComp.lasound_comp`、`IPLinearComp.idlsound_acomp` | 无（`IPAuthComp.asound_comp`、`IPSeqRIComp.idasound_acomp` 的线性版） |
| 完备、精确组合 | `IPLinearComp.complete_acomp`、`IPLinearComp.exact_acomp` | 无 |
| 中间读法不同时经 `Bm` 组合为 `mcomp Q1 (mcomp Bm Q2)` | `IPLinearComp.linear_acomp_agree` | 中间长度相等、逐位置 `Bm` |
| 中间不一致时不组合 | `IPLinearComp.linear_acomp_needs_agree` | — |
| 端到端不给出逐段 | `IPLinearComp.linear_not_reflect`（复制后合并，端到端是单点恒等） | — |
| n 段 | `IPLinearComp.linear_N`、`IPLinearComp.exact_N`（策略 `IPSeqRIComp.polN`，归属 `IPPathN.acompN`） | 逐段 |

单射性的组合只需 `f` 在 `g` 能到达的中间位置上单射，而这些位置都是 `Y` 的真实出现，所以不需要中间界；这与 IP-IV-C 中存在性需要中间界（`IPAttrComp.acomp_exists_needs_bound`）不同，原因是 `LMatch` 已经把每个输出的来源绑定到真实出现。唯一性在复合下封闭（`IPAttrComp.acomp_unique`），所以逐段在唯一性下的 `OExcl ∧ IdASound` 与线性可靠的组合一致（对照 `IPSeqRIComp.idform_acomp`）。

## 9. IP88：位置匹配与多重集包含

多重集包含用计数定义：`MSub dec Y X := ∀ c, count_occ dec Y c ≤ count_occ dec X c`，内容上的可判定相等 `dec` 是定义的参数（不是公理），只在这里使用。

| 结论 | 定理 |
| --- | --- |
| `LinearSound eq X Y R ⇒ MSub dec Y X`（对任何 `R`） | `IPMultiset.linear_msub`（`IPMultiset.posof`、`IPMultiset.posof_count`：内容 `c` 的位置被匹配单射地送到 `X` 中 `c` 的位置） |
| `MSub dec Y X ⇒ ∃ Z, Permutation (Y ++ Z) X` | `IPMultiset.msub_perm` |
| `MSub dec Y X ⇔ LinearSound eq X Y (全关系) ⇔ ∃ R, LinearSound eq X Y R` | `IPMultiset.msub_iff_true`、`IPMultiset.msub_iff`、`IPMultiset.perm_linear` |
| `Permutation X Y ⇔ LinearExact eq X Y (全关系)`（不需要可判定） | `IPMultiset.perm_exact` |
| 内容重数不是消息身份 | `IPMultiset.msub_not_identity`：`[false; true] → [true; false]`，两个多重集相等，交换归属下精确匹配存在；但实际归属是恒等（双射、保序），它既不线性可靠也不可靠 |
| 不能由内容推断 | `IPMultiset.msub_not_attributional`：多重集包含不等价于「对一切 `R` 的 `LinearSound eq X Y R`」 |
| 同内容、不同身份 | `IPMultiset.content_two_identities`：`[true; true] → [true]` 转发第一条与转发第二条都线性可靠，归属不同，多重集相同 |
| 集合语义丢失重数 | `IPMultiset.idsound_not_msub`：复制 `[true] → [true; true]` 普通可靠，多重集包含不成立 |

因此：多重集包含是线性可靠**忘掉归属**后的投影；它记录内容的重数，不记录哪条消息变成了哪条消息。

## 10. IP89：锚点层排他性与无条件统一的边界

不假设 `WellAnchored`：

```
ri_linear_general : |X| = |hr H0| → |Y| = |hr Hn| →
  (RequestIntegrity ⇔ Exclusive (hr Hn) ∧ O3Unique (Origin3 Hn s) ∧ LinearSound Pol X Y (OriginP Hn s))
```

三部分的性质不同：

1. **来源排他**——在 `LinearSound` 内，是归属位置上的资源（每个源提交至多被一个最终提交使用）。
2. **`Exclusive (hr Hn)`**——也是资源性质，但资源是锚点。`AnchorAttr H a p`：位置 `p` 的读方报文锚点为 `a`。它唯一、存在（`IPLinearBridge.anchorattr_unique`、`IPLinearBridge.anchorattr_exists`），`Exclusive ⇔ OExcl AnchorAttr`（`IPLinearBridge.exclusive_oexcl`）⇔ 存在锚点到读方位置的单射分配（`IPLinearBridge.exclusive_amatch`，`IPLinear.amatch_unique_iff` 的实例）。于是 `RequestIntegrity ⇔ 锚点匹配 ∧ O3Unique ∧ LinearSound`（`IPLinearBridge.ri_resource`）。**如实评估**：每个读方只有一个锚点，匹配被迫等于锚点投影，`exclusive_amatch` 接近定义展开；它的意义是指出资源在哪里——最后一跳读方的锚点，而不是归属的位置：三元归属上任何「`O3Unique` ∧ 线性可靠」都不能刻画 `RequestIntegrity`（`IPInstance9.ri_not_linear3`，由 `IPInstance7.ri_not_attributional`）。
3. **`O3Unique`**——不是资源性质。任何匹配性质对归属向上封闭（`IPLinear.linear_mono`），唯一性向下封闭（`IPSeqIntent.ounique_antimono`）；陷阱说明匹配看不见没被选中的边。

三部分各不可去：`IPInstance9.ri_resource_needs_unique`（`Hdup`：锚点匹配与线性可靠成立，双重唯一失败）、`IPInstance9.ri_resource_needs_anchor`（`Hx`：双重唯一与线性可靠成立，没有锚点匹配）、`IPInstance7.policy_needed`/`IPInstance7.oexcl_needed`（`Hna` 良锚定，经 `ri_linear` 线性可靠失败）。

**写方出现作资源。** `WOcc H k p`：读方 `p` 由 `hw H` 中第 `k` 个写方拥有。

| 结论 | 定理 | 前提 | 反例 |
| --- | --- | --- | --- |
| `Exclusive ⇒` 写方出现到读方的单射分配 | `IPLinearBridge.exclusive_wocc` | `HopSI` | `IPInstance9.wocc_needs_si`（无写方：`Exclusive` 成立，无分配） |
| 单射分配 ⇒ `Exclusive` | `IPLinearBridge.wocc_exclusive` | `WPosExcl`（不同写方位置锚点不同） | `IPInstance9.wocc_needs_wa`（`Hx`）、`IPInstance9.wocc_needs_nodup`（同一写方列两次） |
| `WPosExcl ⇔ WellAnchored ∧ NoDup` | `IPLinearBridge.wposexcl_iff` | — | — |

结论：写方出现能承载锚点资源，**恰好**在写方良锚定（且不重复）时；而这时 `ri_linear` 已经不需要锚点维度。

**无条件统一的边界（精确表述）：**

- 有 `WellAnchored`：`RequestIntegrity` 是**单一**的资源敏感授权保持性质（`IPLinearBridge.ri_linear`）。
- 没有 `WellAnchored`：`RequestIntegrity` = 归属上的资源敏感保持 ∧ 读方锚点上的资源敏感排他 ∧ 写方身份的唯一性；第三项不能写成资源性质，第二项不能写成归属的性质。要无条件地得到单一性质，意图空间必须携带锚点，且必须有一个非单调（向下封闭）的成分。

## 11. IP-IV 总结（IP-IV-A 到 IP-IV-D）

| 阶段 | 意图/归属层次 | 主结果 | 可表达的完整性部分 |
| --- | --- | --- | --- |
| IP-IV-A | 位置、出现、二元归属 | 四个来源性质独立；构造性计数；双射且保序 ⇒ 恒等；数量与身份不能由内容关系表达（`IPSeqBridge.idpres_not_relational`） | 内容（沿归属）、计数 |
| IP-IV-B | 三元归属、带身份意图 | `CommitSemIntegrity ⇔ SeqCSI⁺`、`RequestIntegrity ⇔ Exclusive ∧ SeqRI`（无前提）；`WellAnchored` 下 `⇔ OExcl ∧ IdASound` | 内容、存在、有效性写成意图保持；唯一与排他是结构条件 |
| IP-IV-C | 多跳归属、精确组合 | `Path` 恰是 IP 多跳路径；逐跳完整性组合；实际 ⊊ 关系复合 ⊊ `seq` | 多跳链上同上 |
| IP-IV-D | 资源敏感（单射见证） | `WellAnchored` 下 `RequestIntegrity ⇔ LinearSound`；一般地 `⇔ 锚点匹配 ∧ O3Unique ∧ LinearSound` | 排他也写成保持性质（单射见证）；只剩写方唯一性与锚点 |

从内容关系到带身份、限制来源复用的授权意图保持，每一步都由「上一层无法表达的东西」驱动：

| 抽象方式 | 不能一般恢复的信息 | 依据 |
| --- | --- | --- |
| 内容关系（诱导关系） | 消息数量、身份、归属 | `IPSeqBridge.count_not_relational`、`IPSeqBridge.idpres_not_relational` |
| 集合语义的授权可靠（`IdASound`） | 见证的使用次数（来源排他） | `IPSeqIntent.idsound_not_excl`、`IPLinear.idsound_not_linear`、`IPMultiset.idsound_not_msub` |
| 内容多重集包含 | 消息身份与归属 | `IPMultiset.msub_not_identity`、`IPMultiset.content_two_identities` |
| 存在单射匹配（线性可靠） | 未被选中的边（唯一性、全关系排他） | `IPLinear.linear_trap` |
| 二元归属 | 写方标识唯一性 | `IPOrigin3.proj_loses`、`IPInstance7.proj_loss_sd` |
| 三元端到端归属 | 中间路径唯一性、锚点结构（`Exclusive`） | `IPPathN.pathunique_not_e3`、`IPInstance7.ri_not_attributional`、`IPInstance9.ri_not_linear3` |

## 12. 定理表（新增）

| 定理 | 内容 |
| --- | --- |
| `IPLinear.fin_choice`、`IPLinear.nth_lt`、`IPLinear.lt_nth`、`IPLinear.lmatch_amatch`、`IPLinear.linear_amatch`、`IPLinear.seqsem_self`、`IPLinear.idlsound_linear` | IP82 |
| `IPLinear.lasound_asound`、`IPLinear.linear_srcauth`、`IPLinear.linear_idsound`、`IPLinear.idlsound_idasound`、`IPLinear.injon_le`、`IPLinear.linear_le`、`IPLinear.linear_mono`、`IPLinear.linear_qmono` | IP83 |
| `IPLinear.oexcl_in`、`IPLinear.exclin_dstin`、`IPLinear.exclin_linear`、`IPLinear.excl_linear`、`IPLinear.linear_exclin`、`IPLinear.linear_unique_iff_in`、`IPLinear.linear_unique_iff`、`IPLinear.srcauth_wf`、`IPLinear.linear_lists_iff`、`IPLinear.linear_trap`、`IPLinear.linear_needs_unique`、`IPLinear.linear_needs_dstin`、`IPLinear.idsound_not_linear`、`IPLinear.linear_sub_iff`、`IPLinear.amatch_unique_iff` | IP84 |
| `IPLinear.complete_flip`、`IPLinear.complete_le`、`IPLinear.injon_onto`、`IPLinear.linear_exact_iff`、`IPLinear.exact_complete`、`IPLinear.sound_complete_exact`、`IPLinear.exact_sound_complete`、`IPLinear.complete_excl_iff`、`IPLinear.exact_unique_iff`、`IPLinear.exact_sub_iff`、`IPLinear.exact_idpres`、`IPLinear.exact_eq_order`、`IPLinear.linear_not_complete`、`IPLinear.complete_not_sound`、`IPLinear.exact_swap`、`IPLinear.linear_nonvacuous` | IP86 |
| `IPLinearComp.lmatch_acomp`、`IPLinearComp.linear_acomp`、`IPLinearComp.lmatch_acomp_via`、`IPLinearComp.lasound_comp`、`IPLinearComp.idlsound_acomp`、`IPLinearComp.complete_acomp`、`IPLinearComp.exact_acomp`、`IPLinearComp.linear_acomp_agree`、`IPLinearComp.linear_acomp_needs_agree`、`IPLinearComp.linear_not_reflect`、`IPLinearComp.linear_N`、`IPLinearComp.exact_N` | IP87 |
| `IPMultiset.in_posof`、`IPMultiset.filter_map_S`、`IPMultiset.posof_count`、`IPMultiset.linear_msub`、`IPMultiset.msub_perm`、`IPMultiset.perm_linear`、`IPMultiset.msub_iff_true`、`IPMultiset.msub_iff`、`IPMultiset.perm_exact`、`IPMultiset.msub_not_identity`、`IPMultiset.msub_not_attributional`、`IPMultiset.content_two_identities`、`IPMultiset.idsound_not_msub` | IP88 |
| `IPLinearBridge.ri_linear`、`IPLinearBridge.ri_linear_ident`、`IPLinearBridge.ri_exact` | IP85 |
| `IPLinearBridge.ri_linear_general`、`IPLinearBridge.anchorattr_unique`、`IPLinearBridge.anchorattr_exists`、`IPLinearBridge.anchorattr_dst`、`IPLinearBridge.exclusive_oexcl`、`IPLinearBridge.exclusive_amatch`、`IPLinearBridge.ri_resource`、`IPLinearBridge.wposexcl_iff`、`IPLinearBridge.exclusive_wocc`、`IPLinearBridge.wocc_exclusive`、`IPLinearBridge.exclusive_wocc_iff` | IP89 |
| `IPInstance9.own_hdup2`、`IPInstance9.originp_hdup2`、`IPInstance9.not_excl_two`、`IPInstance9.ri_trap_sd`、`IPInstance9.ri_linear_needs_wa`、`IPInstance9.ri_linear_needs_lx`、`IPInstance9.ri_linear_needs_ly`、`IPInstance9.ri_resource_needs_unique`、`IPInstance9.ri_resource_needs_anchor`、`IPInstance9.ri_not_linear3`、`IPInstance9.owns_fu1`、`IPInstance9.wocc_needs_wa`、`IPInstance9.wocc_needs_nodup`、`IPInstance9.wocc_needs_si`、`IPInstance9.ip9_nonvacuous` | IP90 |

## 13. 假设审计与如实评估

- 无公理、`Admitted`、`Parameter`；无经典逻辑、函数外延、命题外延、证明无关（`scripts/check-ip.sh`）。SD 文件未修改，已有定理陈述未修改（`scripts/check-sd.sh`）。`Stdlib` 的 `Permutation_nth_error`、`NoDup_length_incl`、`count_occ` 引理都在 `Print Assumptions` 下闭合。
- **没有平凡等价。** `LinearSound` 不含 `OExcl`、`OUnique` 或 `RequestIntegrity` 的任何成分；它向上单调，而 `OExcl` 向下单调，二者的等价只在唯一性下成立，且陷阱说明唯一性不可去。`ri_linear` 的证明经过 `IPLinear.linear_exclin`：排他由单射性与唯一性推出。
- **不要求所有输入都被消费**：`LinearSound` 不含覆盖；合法拒绝见 `IPLinear.linear_not_complete`；完备与精确单独定义。
- **不把多重集包含当成身份**：第 9 节。可判定相等只出现在 `MSub` 的参数里。
- **哪些接近定义展开**：`IPLinear.complete_flip`（`reflexivity`）、`IPLinear.lmatch_amatch`、`IPLinear.idlsound_linear`（意图形式与位置形式的搬运，但要处理意图到位置的单射性传递）、`IPLinearBridge.exclusive_oexcl`、`IPLinearBridge.exclusive_amatch`（锚点匹配被迫等于锚点投影）、`IPLinearBridge.ri_resource`（`ri_linear_general` 的改写）。有内容的是：`IPLinear.exclin_linear`（有限选择构造匹配）、`IPLinear.linear_exclin` 与陷阱、`DstIn` 的必要性、`IPLinear.linear_sub_iff`、`IPLinear.injon_onto` 与 `IPLinear.linear_exact_iff`、`IPLinear.exact_unique_iff`、`IPLinearBridge.ri_linear`（前提极小）、`IPLinearBridge.ri_linear_general`、`IPMultiset.linear_msub` 与 `IPMultiset.msub_perm`、`IPMultiset.perm_exact`、写方出现的刻画与三个反例。
- 前提审计：
  - `OUnique`（`linear_unique_iff`）：`IPLinear.linear_needs_unique`；
  - `DstIn`：`IPLinear.linear_needs_dstin`；
  - `WellAnchored`、两个长度（`ri_linear`）：`IPInstance9.ri_linear_needs_wa`、`IPInstance9.ri_linear_needs_lx`、`IPInstance9.ri_linear_needs_ly`；
  - 同一内容类型：`ri_linear` 不需要，只是 `IdLSound` 的意图空间要求（显式说明，无反例需要）；
  - `ri_resource` 的三部分：`IPInstance9.ri_resource_needs_unique`、`IPInstance9.ri_resource_needs_anchor`、`IPInstance7.policy_needed`；
  - `HopSI`、`WPosExcl`：`IPInstance9.wocc_needs_si`、`IPInstance9.wocc_needs_wa`、`IPInstance9.wocc_needs_nodup`；
  - 中间一致（组合）：`IPLinearComp.linear_acomp_needs_agree`；
  - 可判定相等（`MSub`）：只用于定义计数，`IPMultiset.perm_exact` 不需要。
- 反例都是一到两个报文的小模型；SD 侧复用 `IPInstance7` 的 `Hdup`、`H0u`、`s0`、`s1`，`SDAudit` 的 `H0a`、`Hna`，`SDConsolidate` 的 `Hx`、`s2`、`c0r`、`cf_good`。

## 14. 限制

- 资源只计「至多一次」（单射）；没有一般的多重集/线性逻辑框架，也没有带权或可重复使用 `k` 次的资源。
- Hall 型刻画只给出「存在饱和匹配」与「存在部分单射子归属」两种形式，Hall 婚配定理本身未形式化。
- 无条件统一不成立：没有 `WellAnchored` 时，写方唯一性（`O3Unique`）不是资源性质，锚点排他不是归属的性质；锚点匹配的刻画接近定义。
- 只处理单段 SD 请求完整性；多跳链上 `ri_linear` 的形式由 IP-IV-C 的 `IPMultiBridge.chain_ri` 与 `IPLinearComp.linear_N` 合起来给出，但没有单独陈述 SD 多跳链上的 `LinearSound` 版本，也没有处理中间跳的 `Exclusive`/`WellAnchored`（`IPInstance8.mid_writer_loss`）。
- 仍然只有有限序列与静态归属；没有连接状态、调度与时间（ES 分支）。尚未应用到具体的 H2/H3→H1 翻译。

## 15. 开放问题

**IP-V：HTTP 协议转换实例化。**

1. 在 H2/H3→H1 翻译上实例化 `LinearSound`：伪首部、字段与正文作为消息内容，DATA 帧/流与 HTTP/1.1 消息之间的归属；检查翻译器的匹配是否唯一（对应 `WellAnchored`），从而 `RequestIntegrity ⇔ LinearSound`。
2. 把 `IPMultiBridge.chain_ri` 与 `IPLinearComp.linear_N` 合并为真实链（HTTP/1.1 前端 → nginx → HTTP/2/3 后端）上的资源敏感保持，并检查各跳 `AFixes`。
3. 协议转换中的合并与拆分（一个 H2 流对应多个 H1 消息或相反）超出单射匹配；需要多对一或一对多的资源模型。

**IP-VI：主线统一与闭合。**

4. 用锚点作为意图分量（`AnchorAttr`）把 `Exclusive` 正式纳入带身份意图空间，给出不需要 `WellAnchored` 的单一性质与 `O3Unique` 的最小非单调补充。
5. Hall 定理的构造性形式化，使无唯一性时的线性可靠有可判定的组合判据。
6. IP 与 SD 主线定理的整体对照表与闭合检查。
