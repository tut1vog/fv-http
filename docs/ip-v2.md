# 意图保持（IP）：第二阶段报告（IP11–IP20）：观察者组合与语义关联

> **IP v1.0 — Frozen**（IP-VI-B）：本报告是冻结基线的一部分，原文保留；总结、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)。

问题：IP-I 的 `IPRefine.meet_not_ieq` 说明，在非确定解释下，对两个观察者（两个字段）分别保持意图，并不推出对它们的交（联合观察）保持意图。转换前的意图集合 {(0,0),(1,1)} 与转换后的 {(0,1),(1,0)} 在每个字段上的取值集合都是 {0,1}，但字段之间的关联完全改变。本阶段回答：在什么附加条件下，逐项保持可以提升为联合保持？这个条件能否写成一个可以独立检查、不是原命题改写的结构性条件？推广到有限个观察者时又如何？

所有结论都限定在形式化模型及其明确前提之内。所有文件不依赖任何 HTTP 定义，只依赖 IP-I 文件与 Stdlib。

## 0. 结论摘要

1. **联合观察就是交观察者下的观察。** 消息 x 的联合观察 `IPJoint.JSeen` 是 (O1-类, O2-类) 对的集合；它的两个投影恰是 O1、O2 下的观察（`IPJoint.jproj_l`、`IPJoint.jproj_r`），联合观察相等恰是 `obs_meet O1 O2` 下的意图等价（`IPJoint.jeq_meet`）。因此「联合保持」不是新的保持概念，而是 IP-I 的 `IEq` 取交观察者。
2. **联合保持推出逐项保持**（`IPJoint.jeq_comp`，转换形式 `IPJoint.ip_exact_meet_comp` 等），反之不成立。
3. **关联丢失是一般现象。** 只要两个观察者独立（`IPJoint.Indep`：每个 O1-类与每个 O2-类相交）且都不平凡，就存在逐项相同、联合不同的两条消息（`IPJoint.indep_loss`）；任一观察者平凡时不会丢失（`IPJoint.total_l_lift`）。去相关化 `IPJoint.sdec` 对每个观察者不可见（`IPJoint.sdec_comp`），不丢失联合意图（`IPJoint.sdec_complete`），是否发明联合意图恰由矩形性决定（`IPRect.sdec_exact_iff`）。
4. **矩形闭包。** `IPRect.JRect`：消息的任意两个意图 k、k′，存在一个意图在 O1 上同 k、在 O2 上同 k′；等价于联合观察等于其投影之积（`IPRect.jrect_iff`）。两边都矩形时逐项保持 ⇔ 联合保持（`IPRect.rect_lift_iff`）。矩形类是使投影决定联合观察的极大类（`IPRect.rect_maximal`）。
5. **单侧条件（IP16）。** 单侧矩形只恢复一个方向：输入矩形 ⇒ 不发明联合意图（可靠，`IPRect.rect_in_sound`），输出矩形 ⇒ 不丢失联合意图（完备，`IPRect.rect_out_complete`），不能得到精确（`IPRect.one_rect_not_exact`）。**单侧无歧义就足够**得到精确的联合保持（`IPRect.unamb_l_lift`），IP-I 的 `meet_ieq_unamb` 要求两侧；原因是更弱的单侧条件「细」（`IPRect.JThin`）已经足够（`IPRect.thin_l_lift`）。
6. **充要条件（IP18）。** 在观察者独立且等价关系可判定的前提下：对输入 x，「对任何目标格式、任何解释、任何输出，逐项保持都推出联合保持」⇔ x 是细的（`IPLift.lifts_iff`）；转换形式 `IPLift.lift_iff_thin`。细：x 的任意四个意图 k1、k2、k3、k4，要么 k1、k2 在 O1 上相同，要么 k3、k4 在 O2 上相同；经典地说，就是 x 的歧义只出现在一个字段上。独立性不能去掉（`IPLift.lifts_needs_indep`）。
7. **条件格**（IP17）：无歧义 ⊊ 交无歧义 ⊊ 细 ⊊ 矩形，每个包含都有严格性反例（`IPLift.strict_chain`）；成对条件的链与严格性见 `IPLift.jpair_strict`。
8. **有限族（IP19）。** 族矩形 `IPFamily.FRect` 下逐项保持推出联合保持（`IPFamily.frect_lift`，族非空）。n = 3 时，所有两两联合观察都保持也不推出整体联合保持（奇偶例：`IPFamily.parity_pairwise`、`IPFamily.parity_not_joint`），两两矩形也不推出族矩形（`IPFamily.parity_pair_rect`、`IPFamily.parity_not_frect`）。（奇偶例只涉及一对消息上的条件；输入侧的两两 `JThin` 推出整体提升，见 `docs/ip-v3.md` 的 `IPFLift.fthin_flifts`。）

## 1. 文件与检查

| 文件 | 内容 |
| --- | --- |
| `theories/IPJoint.v` | IP11–IP13：联合观察、投影、联合保持 ⇔ 交观察者保持、联合推出逐项、独立性、去相关化、关联丢失定理 |
| `theories/IPRect.v` | IP14–IP16：矩形闭包与矩形性、矩形极大性、矩形下的提升、单侧矩形与单侧细/无歧义；运行例 `IPRect.sshape` |
| `theories/IPLift.v` | IP17–IP18：条件格与严格性、充要条件 `IPLift.lifts_iff`、转换形式、独立性必要的反例 |
| `theories/IPFamily.v` | IP19：有限观察者族、族矩形、族上的提升、三比特奇偶例 |
| `theories/IPInstance2.v` | IP20：关系读法（主人的 R、S ⊆ A×B 表述）、退化情形、非空实例汇总 |

检查由 `scripts/check-ip.sh` 完成（IP-I 与 IP-II 一起）：所有 IP 文件中的 `Theorem`、`Lemma`、`Corollary`、`Example`（共 263 条，其中 IP-II 110 条）在 `Print Assumptions` 下闭合；无 `Admitted`、公理、经典库、外延库；除 `IPBridge.v` 外只依赖 IP 文件；本文与 `docs/ip-v1.md` 引用的名字都存在。IP-II 新文件只引入 Stdlib 的 `Setoid`、`Bool`、`List`。

## 2. IP11–IP12：联合观察及其投影

固定意图空间 I 上的两个观察者 O1、O2（两个「字段」）。

- `IPJoint.JSeen S x i j := ∃k, S x k ∧ k ~₁ i ∧ k ~₂ j`：由 x 的同一个意图同时实现的 (O1-类, O2-类) 对，用代表元 i、j 表示。它在两个坐标上分别对 O1、O2 饱和（`IPJoint.jseen_sat`）。
- 投影 `IPJoint.JProjL`、`IPJoint.JProjR` 恰是 `Seen S O1 x`、`Seen S O2 x`（`IPJoint.jproj_l`、`IPJoint.jproj_r`）；对角线是 `obs_meet` 下的观察（`IPJoint.jseen_diag`）。
- `IPJoint.JEq`、`IPJoint.JSub`：联合观察的相等与包含。`IPJoint.jeq_meet`：`JEq ⇔ IEq (obs_meet O1 O2)`；`IPJoint.jsub_meet`：`JSub ⇔ ISub (obs_meet O1 O2)`。这样 IP11 完全复用 IP-I 的 `Observer`、`obs_meet`、`Seen`、`IEq`，二元关系只是为了把投影写出来。
- `IPJoint.CompEq`：逐项保持，即 O1 与 O2 下分别意图等价。

IP12：`IPJoint.jeq_proj_l`、`IPJoint.jeq_proj_r`、`IPJoint.jeq_comp`（消息对），`IPJoint.jsub_proj_l`、`IPJoint.jsub_proj_r`（包含），`IPJoint.ip_exact_meet_comp`、`IPJoint.ip_sound_meet_comp`、`IPJoint.ip_complete_meet_comp`（转换，三种保证）。

## 3. IP13：关联信息的丢失

- **独立性** `IPJoint.Indep O1 O2`：任意 k、k′，存在 c 在 O1 上同 k、在 O2 上同 k′。乘积空间的两个坐标核是独立的（`IPJoint.jpair_indep`）；平凡观察者与任何观察者独立（`IPInstance2.total_indep`）；两个相同的非平凡观察者不独立（`IPLift.lifts_needs_indep`）。
- **一般的丢失定理** `IPJoint.indep_loss`：O1、O2 独立，且存在 a ≁₁ a′、b ≁₂ b′，则存在一个解释与两条消息，逐项等价而联合不等价。构造正是 IP-I 例子的抽象形式：{(a,b),(a′,b′)} 对 {(a,b′),(a′,b)}。IP-I 的 `meet_not_ieq` 是它在 bool×bool 上的实例，同一个例子在运行例中为 `IPRect.diag_anti_loss`。
- **非平凡性不能去掉**：`IPJoint.total_l_lift`、`IPJoint.total_r_lift`，一个观察者平凡时逐项即联合。
- **去相关化** `IPJoint.sdec S`：把 x 的意图集合换成「O1 上像 x 的某个意图、O2 上像 x 的另一个意图」的全体。它逐项不可见（`IPJoint.sdec_comp`），不丢失联合意图（`IPJoint.sdec_complete`）；它发明联合意图当且仅当 x 不是矩形的（`IPRect.sdec_exact_iff`，需要独立性）。所以「逐项检查」能看到的只是 x 的去相关化：关联信息恰是 x 与其去相关化的差。

## 4. IP14：矩形闭包

- `IPRect.JRClo S x i j := Seen S O1 x i ∧ Seen S O2 x j`：投影之积。它包含联合观察（`IPRect.jseen_rclo`），投影不变（`IPRect.rclo_proj_l`、`IPRect.rclo_proj_r`）。
- `IPRect.JRect S x`：∀ k k′ ∈ S x，∃ c ∈ S x，c ~₁ k ∧ c ~₂ k′。只涉及 S x 与两个观察者。`IPRect.jrect_iff`：矩形 ⇔ 联合观察 = 矩形闭包，即主人表述中的 R = π_A(R) × π_B(R)。关系读法下逐字是这个等式（`IPInstance2.rect_jrect`）。
- 简单情形：无意义消息（空关系）是矩形的（`IPRect.uninterp_rect`），无歧义消息是矩形的（`IPRect.unamb_rect`），确定解释是矩形的（`IPRect.fsem_rect`）。
- **极大性** `IPRect.rect_maximal`：独立观察者下，任何非矩形消息的去相关化是矩形的（`IPRect.sdec_rect`）、逐项相同、联合不同。于是：在所有矩形观察上，投影决定联合观察（IP15）；向这个类加入任何一个非矩形观察，投影就不再决定联合观察。

## 5. IP15：两侧矩形

核心引理 `IPRect.isub_rect`：O1、O2 下 x 的观察分别包含于 y 的，且 y 矩形，则联合观察包含。由此：

- `IPRect.rect_lift`：两侧矩形，逐项保持 ⇒ 联合保持；`IPRect.rect_lift_iff`：两侧矩形时二者等价。
- 转换形式：`IPRect.ip_exact_rect`（每对的输入与输出矩形），`IPRect.ip_sound_rect`（只需输入矩形），`IPRect.ip_complete_rect`（只需输出矩形）。

## 6. IP16：单侧条件

| 条件 | 得到 | 定理 |
| --- | --- | --- |
| 输入矩形 + 逐项保持 | 输出不发明联合意图（交观察者下的 `IPSound`） | `IPRect.rect_in_sound` |
| 输出矩形 + 逐项保持 | 输出不丢失联合意图（交观察者下的 `IPComplete`） | `IPRect.rect_out_complete` |
| 单侧矩形 | 一般得不到精确 | `IPRect.one_rect_not_exact`：`Full`（四点全集，矩形）与 `Diag` 逐项相同；`Diag ⊆ Full` 而 `Full ⊄ Diag` |
| 单侧无歧义 + 逐项保持 | 精确的联合保持 | `IPRect.unamb_l_lift`、`IPRect.unamb_r_lift` |
| 单侧细 + 逐项保持 | 精确的联合保持 | `IPRect.thin_l_lift`、`IPRect.thin_r_lift` |

单侧无歧义之所以够，是因为「细」能沿逐项等价从一侧传到另一侧（`IPRect.thin_transfer`），而细蕴含矩形（`IPRect.thin_rect`）。直观上：若 x 的所有意图在字段 A 上相同，则 y 的字段 A 也只有这一个值，y 的意图集合由它的字段 B 投影唯一决定。

## 7. IP17：条件格与严格包含

**单条消息上的条件**（固定 O1、O2）：

```
Unambiguous ⊊ MUnamb ⊊ JThin ⊊ JRect
                 =         ⊇
         Unamb1 ∧ Unamb2   Unamb1 ∨ Unamb2
```

- `IPLift.unamb_munamb`、`IPLift.munamb_thin`、`IPRect.thin_rect`：各个蕴含；`IPLift.munamb_iff`：交无歧义 = 两个字段各自无歧义；`IPLift.unamb1_thin`、`IPLift.unamb2_thin`：任一字段无歧义即细。
- 严格性 `IPLift.strict_chain`（运行例 `IPRect.sshape`：`Pt` 一点、`Row` 第一坐标固定、`Full` 四点、`Diag` 对角、`Anti` 反对角）：`Row` 细而非交无歧义；`Full` 矩形而非细；观察者取 `OA` 与 `obs_total` 时 `Row` 交无歧义而有歧义。
- 构造性说明：「细」是逐点的析取。经典逻辑下它等价于 `Unamb1 ∨ Unamb2`（某个字段只有一个值）；本文只证明了 `Unamb1 ∨ Unamb2 ⇒ JThin` 这个构造性方向，反方向需要排中律，未形式化。

**一对消息上的条件**（假定逐项等价）：

```
两侧无歧义 ⇒ 单侧无歧义 ⇒ 单侧细 ⇒ 两侧矩形 ⇒ 联合等价
                                     单侧矩形 ⇒ 只得一个方向的包含
```

- `IPLift.thin_pair_rect`：逐项等价时，单侧细推出两侧都细，因而两侧矩形。
- 严格性 `IPLift.jpair_strict`：(`Row`,`Row`) 细而两侧都有歧义；(`Full`,`Full`) 两侧矩形而都不细；(`Diag`,`Diag`) 联合等价而都不矩形（所以对一对给定的消息，矩形性不是必要条件）；(`Full`,`Diag`) 单侧矩形、逐项等价、联合不等价。

## 8. IP18：充要条件

**为什么不在一对消息上找充要条件。** 对固定的 x、y，在逐项等价的前提下，「联合等价」的任何充要条件都必须同时提到 x 和 y 的联合结构（(`Diag`,`Diag`) 与 (`Diag`,`Anti`) 的投影完全相同，区别只在联合观察本身），因此只能是联合等价的改写。有解释力的问题是：**输入 x 本身满足什么条件，才使得无论转换输出什么、目标格式如何解释，逐项保持都推出联合保持？**

- `IPLift.Lifts S1 x`：对任何目标消息空间 M2、任何解释 S2、任何 y，`CompEq x y ⇒ IEq (obs_meet O1 O2) x y`。（`IPLift.LiftsInto` 是输出侧的版本，与之等价：`IPLift.liftsinto_iff`。）
- `IPRect.JThin S1 x`：∀ k1 k2 k3 k4 ∈ S1 x，k1 ~₁ k2 ∨ k3 ~₂ k4。

**定理** `IPLift.lifts_iff`：若 O1、O2 独立，且 ~₁、~₂ 可判定（以 `∀ i j, oeq O i j ∨ ¬ oeq O i j` 作为显式前提），则 `Lifts S1 x ⇔ JThin S1 x`。

证明的各部分与所需前提：

| 方向 | 定理 | 前提 | 证据 |
| --- | --- | --- | --- |
| 细 ⇒ 提升 | `IPLift.thin_lifts` | 无 | 细沿逐项等价传递，然后用两侧矩形 |
| 提升 ⇒ 矩形 | `IPLift.lifts_rect` | 独立 | 取 x 的去相关化作输出 |
| 提升 ⇒ 无 2×2 网格 | `IPLift.lifts_nogrid` | 独立 | 若 k1 ≁₁ k2、k3 ≁₂ k4，取「x 去掉网格的一个角 (k1 的 O1 类, k4 的 O2 类)」作输出：逐项相同，联合不同。只去掉一个角使构造无需判定 |
| 无网格 ⇒ 细 | `IPLift.lifts_thin` | 可判定 | 把「不可能两者都不等价」变成析取 |
| 独立性必要 | `IPLift.lifts_needs_indep` | — | bool 上两个恒等观察者：每条消息都提升，{true,false} 不细 |

**转换形式** `IPLift.lift_iff_thin`：在 D 上，「对任何目标、任何解释、任何转换 T，T 在 D 上对 O1、O2 分别精确保持 ⇒ 对交精确保持」⇔ D 中每个输入都是细的（同样的前提）。

**关系读法**（主人的核心数学问题，`theories/IPInstance2.v`）：消息即关系 R ⊆ A×B（`IPInstance2.srel`），观察者是两个坐标核。逐项保持就是投影相等（`IPInstance2.margeq_comp`），联合保持就是关系相等（`IPInstance2.req_meet`）。`IPInstance2.rel_det_iff`：A、B 上的相等可判定时，R 被它的投影在**所有**关系中唯一决定（`IPInstance2.MargDet`）⇔ `IPInstance2.Thin R`，即 R 的任意四个点中前两个的 A 坐标相同或后两个的 B 坐标相同（经典地：π_A(R) 或 π_B(R) 至多一个元素，此时 R 必为矩形）。`IPInstance2.rel_thin_det` 是不需要可判定性的方向；`IPInstance2.rel_rect_lift` 是两侧矩形的情形。

**为什么这不是循环定义。**

1. `JThin S1 x` 只是集合 S1 x 和两个等价关系上的一阶性质，不提输出、目标格式、转换、`Seen` 或 `IEq`；它一次只检查 x 的四个意图，可以在不知道任何转换的情况下独立判定。而 `Lifts` 对所有目标空间、所有解释、所有输出量化。定理的内容正是：这个局部条件等价于那个全称性质。
2. 它有解释力：它指出关联丢失的唯一来源是 x 在两个字段上**同时**有歧义（一个 2×2 网格）；只要歧义局限在一个字段里，任何逐项检查都足以保证联合保持。
3. 它与矩形性严格不同（`Full` 矩形而不细），说明矩形闭包只是两侧都满足时的充分条件；单侧推理需要更强的细，而细也正是单侧所需的最弱条件（必要性）。
4. 前提是显式的：独立性有反例说明必要，可判定性只用在「无网格 ⇒ 细」一步，构造性地我们证明的是 `Lifts ⇒ JRect ∧ 无网格`。

## 9. IP19：有限观察者族

- `IPFamily.obs_meets Os`：列表中观察者的交，空表为 `obs_total`（`IPFamily.meets_oeq`）；两个元素时就是 `obs_meet`（`IPFamily.meets_pair`）。
- `IPFamily.meets_proj`：族的联合保持推出每个成员的保持（IP12 的族形式）。
- `IPFamily.FRect S Os x`：对每个成员各选 x 的一个意图（与 Os 对齐的列表），存在 x 的一个意图与每个选择在相应成员下等价。两个成员时就是 `JRect`（`IPFamily.frect_pair`）；无歧义与无意义消息满足它（`IPFamily.unamb_frect`、`IPFamily.uninterp_frect`）。为使无意义消息不被错误地排除，定义以「x 有意义」为前提（空族的积是单点集）。
- **IP15 的族形式** `IPFamily.isub_frect`、`IPFamily.frect_lift`：族非空、两侧族矩形、每个成员逐项保持 ⇒ 族的联合保持。空族必须排除：此时前提为空而结论是 `obs_total` 下的等价（`IPFamily.frect_lift_nil_fails`）。
- **n = 3 的奇偶例**：意图是三个比特，观察者是三个坐标核 `IPFamily.P1`、`IPFamily.P2`、`IPFamily.P3`；消息 false、true 分别表示偶校验与奇校验的意图集合（`IPFamily.parity`）。
  - 每一对坐标的联合观察都相同（`IPFamily.parity_pairwise`），每个坐标也相同（`IPFamily.parity_components`）；
  - 三个坐标的联合观察不同（`IPFamily.parity_not_joint`）；
  - 每条消息对每一对坐标都是矩形的（`IPFamily.parity_pair_rect`），对整个族不是（`IPFamily.parity_not_frect`）。
  
  所以「两两保持关联」不推出「整体保持关联」，「两两矩形」也不推出「族矩形」：三阶关联对任何两个字段都不可见。关于一对消息的二元条件（联合保持、矩形）不能逐对迭代，只能对一个成员与其余成员之交（例如 O1 与 `obs_meet O2 O3`）这样的二分迭代，而奇偶例对这种二分也不是矩形的（`IPFamily.parity_not_split_rect`）。

  **更正（IP-II-B，见 `docs/ip-v3.md`）**：原文此处写「二元理论不能逐对迭代」，过强。上述反例只涉及一对消息上的条件。输入侧的条件「细」可以逐对迭代：任意两个不同位置都满足 `JThin` 时，族提升成立，不需要独立性（`IPFLift.fthin_flifts`）；奇偶消息不是两两细的（`IPInstance3.parity_not_fthin`）。

## 10. 退化情形

| 情形 | 结论 | 定理 |
| --- | --- | --- |
| 无意义消息（空意图集，空关系） | 矩形、细、族矩形，因此平凡地提升 | `IPInstance2.ip2_degenerate`、`IPRect.uninterp_rect`、`IPRect.uninterp_thin`、`IPFamily.uninterp_frect`、`IPInstance2.rel_empty` |
| 无意义与有意义消息之间 | IP-I 已证明任何观察者下都不等价（`IPIntent.ieq_interp`），所以逐项等价的两条消息同为有意义或同为无意义 | — |
| 一个观察者平凡（`obs_total`） | 每条消息都细，逐项即联合；平凡观察者与任何观察者独立 | `IPInstance2.total_thin`、`IPInstance2.total_indep`、`IPJoint.total_l_lift` |
| 观察者不独立 | 充要条件失效，提升可能由意图空间本身强制 | `IPLift.lifts_needs_indep` |
| 空观察者族 | 族上的提升定理需要非空前提 | `IPFamily.frect_lift_nil_fails` |
| 非空性 | 每个核心定义都在有意义的消息上有成立与不成立的实例 | `IPInstance2.ip2_nonvacuous` |

`IPInstance2.ip2_nonvacuous` 汇总：`CompEq`（`Full`/`Diag` 成立，`Pt`/`Full` 不成立）、联合 `IEq`、`JRect`、`JThin`、`MUnamb`、`Indep`、`Lifts`（`Row` 成立，`Full` 不成立）、`FRect`、关系层的 `Rect`、`Thin`、`MargDet`，每个都有成立与不成立的实例，没有一个依赖空关系或无意义消息。

## 11. 定理表

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `IPJoint.jeq_meet` | 联合观察相等 ⇔ 交观察者下意图等价 | — |
| `IPJoint.jeq_comp` | 联合保持 ⇒ 逐项保持 | — |
| `IPJoint.indep_loss` | 独立且非平凡的两个观察者下必有关联丢失 | 独立、非平凡 |
| `IPRect.jrect_iff` | 矩形 ⇔ 联合观察 = 投影之积 | — |
| `IPRect.sdec_exact_iff`、`IPRect.rect_maximal` | 去相关化精确 ⇔ 矩形；矩形类极大 | 独立 |
| `IPRect.isub_rect`、`IPRect.rect_lift` | 两侧矩形：逐项 ⇒ 联合 | — |
| `IPRect.rect_in_sound`、`IPRect.rect_out_complete`、`IPRect.one_rect_not_exact` | 单侧矩形只得一个方向 | — |
| `IPRect.unamb_l_lift`、`IPRect.thin_l_lift` | 单侧无歧义 / 单侧细：逐项 ⇒ 联合 | — |
| `IPLift.strict_chain`、`IPLift.jpair_strict` | 条件格的严格包含 | — |
| `IPLift.lifts_iff`、`IPLift.lift_iff_thin` | 充要条件：提升 ⇔ 细 | 独立、可判定 |
| `IPLift.lifts_needs_indep` | 独立性不能去掉 | — |
| `IPFamily.frect_lift` | 族矩形：逐项 ⇒ 族联合 | 族非空 |
| `IPFamily.parity_pairwise`、`IPFamily.parity_not_joint` | 两两保持 ⇏ 整体保持（n = 3） | — |
| `IPInstance2.rel_det_iff` | 关系被投影唯一决定 ⇔ 细 | A、B 相等可判定 |
| `IPInstance2.ip2_nonvacuous` | 非空实例汇总 | — |

## 12. 假设审计

- 无公理、`Admitted`、`Parameter`；无经典逻辑、函数外延、命题外延、证明无关（`scripts/check-ip.sh`）。
- 需要前提的定理及其前提：`IPJoint.indep_loss`（独立、两个观察者非平凡）；`IPRect.sdec_rect`、`IPRect.sdec_exact_iff` 的「⇒」方向、`IPRect.rect_maximal`、`IPLift.lifts_rect`、`IPLift.lifts_nogrid`（独立）；`IPLift.lifts_thin`、`IPLift.lifts_iff`、`IPLift.lift_iff_thin`（独立 + 两个等价关系可判定，作为显式前提而不是公理）；`IPInstance2.rel_det_iff`（A、B 上相等可判定）；`IPFamily.isub_frect`、`IPFamily.frect_lift`（族非空）。每个前提都有说明不能省去的反例或说明它只用在哪一步。
- `Lifts` 对 `Type` 中的目标空间量化；必要性的证明只用 `unit` 与原消息空间作目标，所以把 `Lifts` 中的目标限制到包含这两个空间的任何类，充要条件仍然成立。
- IP-I 文件未修改；SD 文件未修改；IP-II 文件不依赖桥接文件 `IPBridge.v`，也不依赖任何非 IP 模块。

## 13. 限制

- 观察者对是给定的；理论不说明一个具体协议中哪些「字段」应当作为观察者。独立性对乘积结构的意图空间成立，对字段之间有约束的意图空间（例如字段 B 只在字段 A 取某值时有定义）可能不成立，此时充要条件只剩充分性方向。
- 细与 `Unamb1 ∨ Unamb2` 的等价、提升 ⇒ 细在不可判定观察者下的情形，只给出了构造性可证的部分。
- 有限族只推广了 IP12 与 IP15；IP18 的充要条件尚未推广到 n ≥ 3。~~（奇偶例说明它不能由两两条件得到）~~ **更正（IP-II-B）**：括号中的说法过强。奇偶例证明的是「两两联合保持 ⇏ 整体保持」（一对消息的性质），没有排除「两两 `JThin` ⇒ 整体提升」（输入的性质，对所有目标量化），两者量化范围不同。IP-II-B 证明了后者（`IPFLift.fthin_flifts`），并在整体独立、可判定下给出 n 元充要条件 `IPFLift.flifts_iff`，见 `docs/ip-v3.md`。
- 所有结论都是关于单条消息对单条消息的静态转换；多消息、状态与边界仍在 IP 之外（见 `docs/ip-v1.md` 第 8 节）。
- 本阶段未应用到具体的 H2/H3→H1 翻译。

## 14. IP-III 的开放问题（授权改写与非对称意图保持）

1. 偏序观察者：允许输出比输入「更具体」或经授权改写某些字段（SD 的 `HopSpec.auth`），不对称的保持与 `ISub` 的关系；IP-II 已经说明单侧矩形恰好给出一个方向的联合包含，这是非对称保持的一个自然来源。
2. 授权改写与关联：只允许改写字段 B 时，字段 A 与 B 之间的关联应当如何保持（例如「改写 B 时不得改变 A 与 B 的对应」），能否表述为相对于一个观察者对的条件。
3. 族上的充要条件：n ≥ 3 时，把「细」推广为「除一个字段外其余字段都无歧义」是否仍然是充要的，独立性需要怎样推广。**已在 IP-II-B 解决**：在族非空、整体独立、可判定下，族提升 ⇔ 任意两个不同位置 `JThin`（`IPFLift.flifts_iff`），存在形式在歧义可判定时等价（`IPFLift.flifts_iff_one`）；两两独立不够（`IPFDep.xor_boundary`）。见 `docs/ip-v3.md`。
4. 非独立观察者：在字段有约束的意图空间上，提升的充要条件是什么。
5. 这些条件在 H2/H3→H1 翻译中的实例：伪首部与首部字段之间、多个同名字段之间的关联（IP-V）。
