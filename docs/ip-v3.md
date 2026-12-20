# 意图保持（IP）：第二阶段 B 报告（IP21–IP30）：有限观察者族的完整刻画

> **IP v1.0 — Frozen**（IP-VI-B）：本报告是冻结基线的一部分，原文保留；总结、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)。

问题：IP-II 对两个观察者证明了 `IPLift.lifts_iff`：在独立、等价关系可判定的前提下，输入 x 对所有目标都能把逐项保持提升为联合保持，当且仅当 x 是「细」的（`IPRect.JThin`，歧义只在一个字段上）。n 个观察者时，奇偶例（`IPFamily.parity_pairwise`、`IPFamily.parity_not_joint`）说明所有两两联合观察都保持也不推出整体保持。本阶段回答主人提出的猜想：

> n 个相互独立的观察者，在适当的可判定性条件下，FLifts(S, x) ⇔ 至多一个观察维度有歧义。

回答：**成立**，并且「至多一个维度有歧义」可以取构造性的两两形式（任意两个不同位置满足 `JThin`），这时充分性不需要任何前提，必要性需要整体独立与可判定；两两独立不够。

所有结论都限定在形式化模型及其明确前提之内。新文件只依赖 IP-I/IP-II 文件与 Stdlib，不依赖任何 HTTP 定义。

## 0. 结论摘要

1. **有限族提升** `IPFLift.FLifts Os S x`：对任何目标空间、解释与输出 y，族中每个成员下的意图等价都推出 `obs_meets Os` 下的意图等价。两个成员时就是 `IPLift.Lifts`（`IPFLift.flifts_two`）。
2. **两两 JThin 推出整体提升，无需独立性与可判定性**（`IPFLift.fthin_flifts`，族非空）。这正是 IP-II 第 13 节中被过强表述的那个问题：奇偶例说明「两两联合保持 ⇏ 整体保持」，但「两两 `JThin` ⇒ 整体提升」成立。奇偶消息本身不是两两细的（`IPInstance3.parity_not_fthin`），与 `IPFamily.parity_not_joint` 一致。
3. **必要性**（`IPFLift.flifts_thin`）：族整体独立（`IPFLift.FIndep`）且成员的等价关系可判定时，`FLifts ⇒ FThin`。
4. **充要条件** `IPFLift.flifts_iff`：族非空、整体独立、可判定 ⇒（`FLifts ⇔ FThin`）。存在形式（存在一个位置，其余位置都无歧义）在每个成员「歧义可判定」的额外前提下也等价（`IPFLift.flifts_iff_one`）；否定形式（没有两个不同位置都有歧义）在同样前提下等价（`IPFLift.flifts_iff_notwo`）。等价地，n 元提升由二元提升决定：整体提升 ⇔ 任意两个不同位置二元提升（`IPFLift.flifts_iff_lifts`）。
5. **二元退化与 IP18 一致**：`IPFLift.fthin_two`、`IPFLift.findep_two`、`IPFLift.flifts_two`，以及由 `flifts_iff` 重新推出 `IPLift.lifts_iff`（`IPFLift.lifts_iff_via_family`）。
6. **独立性的边界**（`theories/IPFDep.v`）：整体独立 = 每个位置与其余位置之交独立（`IPFDep.findep_iff_split`），必要性只用到这一点；两两独立不够（XOR 族：`IPFDep.xor_boundary`）；重复或冗余成员下 `FLifts` 不变而 `FThin` 改变（`IPFDep.dup_boundary`、`IPFDep.flifts_drop`）。
7. **空族**：`FLifts []` 成立当且仅当意图空间为空（`IPFLift.flifts_nil`），而 `FThin []` 恒成立，所以族非空的前提不能去掉。

## 1. 文件与检查

| 文件 | 内容 |
| --- | --- |
| `theories/IPFLift.v` | IP21–IP27：`FLifts`、`FIndep`、`PIndep`、`Amb`、`FThin`、`FNoTwo`、`FOne`；三种形式的关系与构造性前提；充分性、必要性、充要条件、二元退化 |
| `theories/IPFDep.v` | IP28：分裂独立与整体独立等价；XOR 族（两两独立而非整体独立）；重复与冗余成员 |
| `theories/IPInstance3.v` | IP29：三比特族上的实例（一个维度有歧义 / 两个维度有歧义 / 奇偶）、退化情形、非空实例汇总 |

检查由 `scripts/check-ip.sh` 完成（IP-I、IP-II、IP-II-B 一起）：所有 IP 文件中的 `Theorem`、`Lemma`、`Corollary`、`Example`（共 329 条，其中本阶段 66 条）在 `Print Assumptions` 下闭合；无 `Admitted`、公理、经典库、外延库；除 `IPBridge.v` 外只依赖 IP 文件；本文与 `docs/ip-v1.md`、`docs/ip-v2.md` 引用的名字都存在。新文件只引入 Stdlib 的 `List`、`Setoid`、`Arith`、`Lia`、`Bool`。

## 2. IP21：有限族提升

族是观察者列表 `Os`，其联合观察者是 `IPFamily.obs_meets Os`（空表为 `obs_total`）。列表中的**位置**是「维度」：两个位置放着同一个观察者时算两个维度。

```
FLifts Os S x := ∀ M2 (S2 : Sem M2 I) y,
  (∀ O, In O Os → IEq S S2 O x y) → IEq S S2 (obs_meets Os) x y
```

它与 `IPLift.Lifts` 同构，只依赖成员集合（`IPFLift.flifts_members`）。

## 3. IP22：整体独立与两两独立

- `IPFLift.FIndep Os`（整体独立）：对任意选择函数 `f : nat → I`，存在一个意图 c，在每个位置 m 上与 `f m` 对该位置的观察者等价。即每种「每个维度各选一个类」的组合都被某个意图实现。用选择函数而不是意图列表，避免了列表长度对齐。
- `IPFLift.PIndep Os`（两两独立）：任意两个不同位置是 `IPJoint.Indep`。
- `IPFLift.findep_pindep`：整体 ⇒ 两两。反方向不成立：XOR 族 `[OA; OB; X3]`（两个坐标及其异或）两两独立（`IPFDep.xor_pindep`），不整体独立（`IPFDep.xor_not_findep`）。
- `IPFLift.findep_cons`：`FIndep (O :: Os) ⇔ Indep O (obs_meets Os) ∧ FIndep Os`，即整体独立是「头与尾之交独立」的迭代。
- `IPFLift.findep_split`：整体独立时，每个位置与其余所有位置之交独立；`IPFDep.findep_iff_split`：这个「分裂独立」`IPFDep.SIndep` 恰好就是整体独立。

## 4. IP23–IP24：「至多一个维度有歧义」的三种形式

设 `Unamb1 O S x`（`IPLift.Unamb1`）：x 的任意两个意图对 O 等价；`IPFLift.Amb O S x`：存在 x 的两个意图，O 区分它们（存在形式的「有歧义」）。

| 形式 | 定义 | 性质 |
| --- | --- | --- |
| 两两形式 `IPFLift.FThin` | 任意两个不同位置 i ≠ j，`JThin Oi Oj S x` | 正面、构造性；本文的主定义 |
| 否定形式 `IPFLift.FNoTwo` | 任意两个不同位置，不都 `Amb` | 经典读法「没有两个有歧义的维度」 |
| 存在形式 `IPFLift.FOne` | 存在 k，所有 j ≠ k 的位置 `Unamb1` | 「除一个维度外其余都无歧义」；k 不要求落在列表内，所以没有歧义维度的族与空族也满足 |

关系及其所需前提：

| 蕴含 | 定理 | 前提 |
| --- | --- | --- |
| `FOne ⇒ FThin` | `IPFLift.fone_fthin` | 无 |
| `FThin ⇒ FNoTwo` | `IPFLift.fthin_notwo` | 无 |
| `FNoTwo ⇒ FThin` | `IPFLift.notwo_fthin` | 成员等价关系可判定（`IPFLift.ODec`） |
| `FThin ⇒ FOne` | `IPFLift.fthin_fone` | 每个成员歧义可判定，取信息性的形式 `Amb O S x ∨ Unamb1 O S x`（`IPFLift.AmbDec`）；不需要等价关系可判定 |

说明：

- 主人提醒的区别在这里精确化了。「不存在两个有歧义的维度」与「存在一个维度，其余全部无歧义」之间隔着两种不同的判定：前者到两两形式需要逐对判定等价关系（把「不可能两者都不等价」变成析取）；两两形式到存在形式需要逐维判定**歧义**（找到第一个有歧义的维度）。
- 「维度 j 有歧义」是对 S x 的存在量化，`Unamb1` 是对 S x 的全称量化；等价关系可判定并不给出 `AmbDec`（S x 无穷时要检查无穷多对）。S x 能被有限列表枚举时，等价关系可判定确实给出 `AmbDec`（`IPFLift.ambdec_finite`；实例 `IPInstance3.ambdec_line`）。我们没有形式化「没有 `AmbDec` 时 `FThin ⇒ FOne` 不可证」这一元定理（构造性不可证性不能在 Rocq 内部陈述为定理），只给出所用前提。
- `IPFLift.fthin_cons`：`FThin (O :: Os) ⇔ (∀ O' ∈ Os, JThin O O') ∧ FThin Os`，两两形式的归纳刻画；`JThin` 是对称的（`IPFLift.jthin_sym`），所以只需看每对的一个顺序。

## 5. IP25：充分性（不需要独立性与可判定性）

**定理** `IPFLift.fthin_flifts`：`Os ≠ [] → FThin Os S x → FLifts Os S x`。

证明是对列表的归纳，每一步都是二元的：

1. `IPFLift.thin_meets`：头 O 与尾部每个成员两两细，则 O 与尾部之交细。对四个意图 k1..k4，逐个尾部成员 O' 取 `JThin O O'` 的析取：只要有一个给出 k1 ~O k2 就完成；否则每个都给出 k3 ~O' k4，合起来就是 k3 与 k4 在尾部之交下等价。这是对有限列表的归纳，构造性。
2. 对头 O 与尾部之交用 IP-II 的 `IPRect.thin_l_lift`；尾部之交下的等价来自归纳假设。
3. 归纳到空尾部时，需要的是 `obs_total` 下的等价，即「x 有意义 ⇔ y 有意义」；把它作为归纳中携带的不变量（`IPFLift.fthin_ieq`），在族非空时由第一个成员的等价给出（`IPIntent.ieq_interp`）。

所以「两两细」可以沿着二元分裂迭代，而奇偶例说明「两两联合保持」不能：前者是输入本身的性质，每一步都能交给二元定理；后者是一对消息的性质，二元定理在每一步都缺少输入侧的条件。

族非空不能去掉：`IPFLift.flifts_nil`：`FLifts [] S x ⇔ (I → False)`。单元素族总能提升（`IPFLift.flifts_single`），也总是两两细（`IPFLift.fthin_single`）。无意义消息两两细（`IPFLift.fthin_uninterp`），因此在非空族下提升。

## 6. IP26：必要性

**定理** `IPFLift.flifts_thin`：`FIndep Os → ODec Os → FLifts Os S x → FThin Os S x`。

证明：取不同位置 i ≠ j。在位置 i 处把列表切开，`Os = l1 ++ Oi :: l2`（`length l1 = i`），令 R = `obs_meets (l1 ++ l2)`（其余所有位置之交）。

1. `IPFLift.flifts_lifts`、`IPFLift.flifts_split_lifts`：族提升推出 Oi 对 R 的二元提升。理由：Oi 与 R 下分别等价推出每个成员下等价（每个成员要么是 Oi，要么比 R 粗），而族之交与 `obs_meet Oi R` 是同一个观察者。这一步无前提。
2. `IPFLift.findep_split`：Oi 与 R 独立。
3. `IPFLift.meets_dec`：可判定观察者的有限交可判定。
4. `IPLift.lifts_thin`：得到 `JThin Oi R`。
5. `IPFLift.jthin_finer_r`：Oj 是 R 的成员，R 比 Oj 细，所以 `JThin Oi Oj`。

必要性用到的独立性恰好是「每个位置与其余位置之交独立」（`IPFDep.flifts_thin_split`），而它与整体独立等价（`IPFDep.findep_iff_split`），所以前提没有被放宽，也没有多用。

## 7. IP27：充要条件与二元退化

**定理** `IPFLift.flifts_iff`：

```
Os ≠ [] → FIndep Os → ODec Os → (FLifts Os S x ↔ FThin Os S x)
```

| 方向 | 定理 | 前提 |
| --- | --- | --- |
| `FThin ⇒ FLifts` | `IPFLift.fthin_flifts` | 族非空 |
| `FLifts ⇒ FThin` | `IPFLift.flifts_thin` | 整体独立、成员等价关系可判定 |
| `FLifts ⇔ FOne` | `IPFLift.flifts_iff_one` | 同上，另加 `AmbDec` |
| `FLifts ⇔ FNoTwo` | `IPFLift.flifts_iff_notwo` | 同 `flifts_iff` |
| `FLifts ⇔` 任意两个不同位置二元提升 | `IPFLift.flifts_iff_lifts` | 同 `flifts_iff` |
| 任意两个不同位置二元提升 `⇒ FLifts` | `IPFLift.plifts_flifts` | 族非空、两两独立、可判定 |

第五行的意义：在整体独立的族上，n 元的提升性质完全由二元提升性质决定；三阶关联（奇偶）只出现在消息对上，不出现在「输入对所有目标都能提升」这一性质上。

**二元退化**：`IPFamily.meets_pair`（`obs_meets [O1; O2]` 与 `obs_meet O1 O2` 是等价的观察者），`IPFLift.flifts_two`（`FLifts [O1;O2] ⇔ Lifts O1 O2`），`IPFLift.fthin_two`（`FThin [O1;O2] ⇔ JThin O1 O2`），`IPFLift.findep_two`（`FIndep [O1;O2] ⇔ Indep O1 O2`）。由此 `IPFLift.lifts_iff_via_family` 从 `flifts_iff` 重新推出 IP18 的 `IPLift.lifts_iff`，前提完全相同。

**为什么不是循环定义。** `FThin` 只涉及 S x 与族中两两观察者，一次检查 x 的四个意图，不提输出、目标格式、`Seen` 或 `IEq`；`FLifts` 对所有目标空间、解释与输出量化。定理说这个局部条件等价于那个全称性质，并且指出关联丢失的唯一来源是两个**不同**维度同时有歧义。

## 8. IP28：非独立观察者的边界

| 情形 | 结论 | 定理 |
| --- | --- | --- |
| 任意非空族 | 充分性 `FThin ⇒ FLifts` 仍成立 | `IPFLift.fthin_flifts` |
| XOR 族（两两独立、非整体独立） | 对角消息 `Diag`（`IPRect.sshape`）在两个坐标上都有歧义（不 `FThin`），却对整个族提升：异或类（= 0）加上一个坐标决定了另一个坐标。它对 `OA`、`OB` 这一对不提升，所以两两独立下族提升也不推出两两提升 | `IPFDep.xor_boundary`、`IPFDep.xor_diag_flifts`、`IPFDep.xor_diag_not_fthin`、`IPFDep.xor_diag_not_lifts` |
| 重复成员 `[O; O]` | 每条消息都提升；`[OA; OA]` 上 `Full` 两个位置都有歧义，不 `FThin`；连两两独立都不成立 | `IPFDep.dup_flifts`、`IPFDep.dup_boundary` |
| 冗余成员（某成员比另一成员粗） | 删去较粗的成员，`FLifts` 不变；删去后充要条件可以重新适用 | `IPFDep.flifts_drop`、`IPFDep.refined_boundary` |

结论：

- `FLifts` 是成员**集合**的性质，`FThin` 是**位置**的性质；两者只在维度彼此独立时一致。重复成员说明「两个有歧义的位置」可能携带同一份信息，这时它们不是两个维度。
- 必要性需要的是整体独立的全部（等价地，分裂独立），两两独立不够：XOR 族给出具体反例，其中 `FLifts` 成立而 `FThin` 不成立，各成员的等价关系可判定、族非空。
- 非独立族上提升的充要条件（例如约束意图空间上的刻画）没有解决，见第 13 节。

## 9. IP29：退化情形与非空实例

运行例：三比特 `IPFamily.bits`，坐标观察者 `IPFamily.P1`、`IPFamily.P2`、`IPFamily.P3`，族 `IPInstance3.pfam`。它整体独立（`IPInstance3.pfam_findep`），等价关系可判定（`IPInstance3.pfam_odec`）。消息 `IPInstance3.s3`：

| 消息 | 意图集合 | 结论 | 定理 |
| --- | --- | --- | --- |
| `Line` | {(0,0,c)}，只有第三维有歧义 | `FOne`、`FThin`、提升 | `IPInstance3.line_case` |
| `Plane` | {(0,b,c)}，两个维度有歧义 | 不 `FThin`、不 `FOne`、不 `FNoTwo`、不提升；显式见证：`PDiag` = {(0,b,b)} 三个坐标的观察都相同，联合观察不同 | `IPInstance3.plane_case`、`IPInstance3.plane_comp`、`IPInstance3.plane_not_joint` |
| 奇偶 | 偶 / 奇校验的四个点 | 不两两细（对 P1、P2 不细），所以不提升；对每对坐标却是矩形的 | `IPInstance3.parity_not_fthin`、`IPInstance3.parity_not_flifts`、`IPFamily.parity_pair_rect` |

退化情形（`IPInstance3.degenerate_cases`）：

| 情形 | 结论 |
| --- | --- |
| 空族 | `FThin []`、`FIndep []`、`ODec []` 成立，`FLifts []` 在有居民的意图空间上不成立（`IPFLift.flifts_nil`）：充要条件需要族非空 |
| 单元素族 `[P3]` | `Cube`（全部八点）在唯一维度上有歧义，仍提升且 `FThin` |
| 无意义消息 `Void` | `FThin` 且（族非空时）提升 |
| 重复观察者 `[OA; OA]` | 提升而不 `FThin`（`IPFDep.dup_boundary`） |

`IPInstance3.ip3_nonvacuous`：`FLifts`、`FThin`、`FOne`、`FNoTwo`（`Line` 成立，`Plane` 不成立），`FIndep`（`pfam` 成立，XOR 族不成立），`PIndep`（XOR 族成立，`[OA; OA]` 不成立），`Amb`（`Line` 上 P3 成立，P1 不成立），每个都有成立与不成立的实例，都在有意义的消息上。

## 10. 三种「两两」性质的比较

| 命题 | 结论 | 依据 |
| --- | --- | --- |
| 所有单字段保持 ⇒ 整体保持 | 一般不成立 | `IPJoint.indep_loss`、`IPInstance3.plane_case` |
| 所有字段对的联合保持 ⇒ 整体保持 | 一般不成立（n = 3） | `IPFamily.parity_pairwise`、`IPFamily.parity_not_joint` |
| 所有不同位置的字段对满足 `JThin` ⇒ 整体提升 | **成立**，只需族非空，不需要独立性与可判定性 | `IPFLift.fthin_flifts` |
| 整体提升 ⇒ 所有不同位置的字段对满足 `JThin` | 在整体独立、可判定下成立；两两独立下不成立 | `IPFLift.flifts_thin`、`IPFDep.xor_boundary` |

前两行是关于**一对消息**的命题（转换前后的观察），第三、四行是关于**输入本身**、对所有目标量化的命题。奇偶例只说明前者；它与第三行不矛盾，因为奇偶消息不是两两细的。

## 11. 定理表

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `IPFLift.findep_pindep`、`IPFLift.findep_cons`、`IPFLift.findep_split` | 整体独立 ⇒ 两两独立；整体独立是迭代的二元独立；每个位置与其余之交独立 | — |
| `IPFLift.fone_fthin`、`IPFLift.fthin_notwo` | 存在形式 ⇒ 两两形式 ⇒ 否定形式 | — |
| `IPFLift.notwo_fthin` | 否定形式 ⇒ 两两形式 | 等价关系可判定 |
| `IPFLift.fthin_fone` | 两两形式 ⇒ 存在形式 | 歧义可判定 `AmbDec` |
| `IPFLift.ambdec_finite` | 有限消息上等价关系可判定给出 `AmbDec` | 有限枚举、可判定 |
| `IPFLift.fthin_flifts` | 两两细 ⇒ 族提升 | 族非空 |
| `IPFLift.flifts_thin` | 族提升 ⇒ 两两细 | 整体独立、可判定 |
| `IPFLift.flifts_iff`、`IPFLift.flifts_iff_one`、`IPFLift.flifts_iff_notwo` | 充要条件（三种形式） | 族非空、整体独立、可判定（存在形式另加 `AmbDec`） |
| `IPFLift.flifts_iff_lifts`、`IPFLift.plifts_flifts` | 族提升 ⇔ 两两二元提升 | 同上；从两两到族只需两两独立 |
| `IPFLift.flifts_two`、`IPFLift.fthin_two`、`IPFLift.findep_two`、`IPFLift.lifts_iff_via_family` | 二元退化与 IP18 一致 | — |
| `IPFLift.flifts_nil`、`IPFLift.flifts_single`、`IPFLift.flifts_members` | 空族、单元素族、只依赖成员集合 | — |
| `IPFDep.findep_iff_split`、`IPFDep.flifts_thin_split` | 分裂独立 = 整体独立；必要性只用分裂独立 | — |
| `IPFDep.xor_boundary` | 两两独立不足以得到必要性 | — |
| `IPFDep.dup_boundary`、`IPFDep.flifts_drop`、`IPFDep.refined_boundary` | 重复与冗余成员 | — |
| `IPInstance3.line_case`、`IPInstance3.plane_case`、`IPInstance3.parity_not_fthin` | 三比特实例 | — |
| `IPInstance3.degenerate_cases`、`IPInstance3.ip3_nonvacuous` | 退化情形与非空实例 | — |

## 12. 假设审计

- 无公理、`Admitted`、`Parameter`；无经典逻辑、函数外延、命题外延、证明无关（`scripts/check-ip.sh`）。`Lia` 只用于列表位置的算术。
- 前提都是定理的显式假设，不是全局公理：
  - 族非空：`IPFLift.fthin_flifts`、`IPFLift.flifts_iff` 及其变体（`IPFLift.flifts_nil` 说明必要）。
  - 整体独立 `FIndep`：`IPFLift.flifts_thin`、`IPFLift.flifts_iff` 及其变体（`IPFDep.xor_boundary` 说明两两独立不够；`IPFDep.dup_boundary` 说明不独立时可能失败）。
  - 成员等价关系可判定 `ODec`：`IPFLift.flifts_thin`（经 `IPLift.lifts_thin`）、`IPFLift.notwo_fthin`。
  - 歧义可判定 `AmbDec`：只在 `IPFLift.fthin_fone`、`IPFLift.flifts_iff_one`。
- `FLifts` 对 `Type` 中的目标空间量化；必要性的证明经 `IPLift.lifts_thin` 只用 `unit` 与原消息空间作目标。
- IP-I、IP-II 的 Rocq 文件未修改；SD 文件未修改；新文件不依赖 `IPBridge.v`。

## 13. 限制

- 观察者族是给定的；理论不说明具体协议中哪些字段应当作为维度，也不说明字段之间是否独立。字段之间有约束时（例如 XOR 那样的函数依赖，或某字段只在另一字段取某值时有定义），只剩充分性方向。
- 非独立族上提升的充要条件没有解决；`IPFDep.flifts_drop` 只处理「一个成员比另一个成员粗」这种冗余，XOR 那样由多个成员共同决定的依赖没有一般刻画。
- 两两形式与存在形式的等价在没有 `AmbDec` 时是否可证，没有形式化（元定理）。
- 只研究有限族（列表）；无穷族与依赖类型的字段没有涉及。
- 所有结论都是关于单条消息对单条消息的静态转换；多消息、状态与边界仍在 IP 之外（`docs/ip-v1.md` 第 8 节）；没有应用到具体的 H2/H3→H1 翻译。

## 14. IP30：对 IP-II 文档的更正

`docs/ip-v2.md` 第 13 节原写「IP18 的充要条件尚未推广到 n ≥ 3（奇偶例说明它不能由两两条件得到）」。这一句过强：奇偶例只证明了**两两联合保持**（一对消息的性质）不推出整体保持，并没有排除**两两 `JThin`**（输入的性质，对所有目标量化）推出整体提升；两者的量化范围不同。本阶段证明了后者成立（`IPFLift.fthin_flifts`），并在整体独立下得到 n 元充要条件（`IPFLift.flifts_iff`）。第 9 节「二元理论不能逐对迭代」一句也作了同样的限定，第 14 节第 3 个开放问题标为已解决。原文保留并加注更正，未删除。

## 15. IP-III 的开放问题（授权改写与非对称意图保持）

1. 非对称提升：IP-II 的单侧矩形给出单向包含（`IPRect.rect_in_sound`）。对族，「输入两两细」给出精确提升；只要求可靠性（不发明联合意图）时，输入侧的最弱条件是什么，是否是「族矩形」`IPFamily.FRect`。
2. 授权改写：允许改写维度集合 W 中的字段时，W 以外的维度与 W 之间的关联应当如何保持；能否表述为对 `obs_meets`（W 以外）与每个 W 内维度的二元条件，用本文的分裂方法处理。
3. 非独立族：字段之间有函数依赖（XOR）或定义域依赖时，提升的充要条件；先约化掉冗余成员（`IPFDep.flifts_drop`）是否足够，XOR 说明不够。
4. 这些条件在 H2/H3→H1 翻译中的实例：伪首部与首部字段、多个同名字段之间的关联（IP-V）。
