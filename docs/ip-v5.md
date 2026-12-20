# 意图保持（IP）：第三阶段 B 报告（IP41–IP50）：授权改写与语义关联

> **IP v1.0 — Frozen**（IP-VI-B）：本报告是冻结基线的一部分，原文保留；总结、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)。

问题：代理做协议转换时，可能依法改写部分字段（例如改写版本、加入 `Via`、规范化 `Host`、去掉逐跳首部）。这时不能再要求输出与输入意图等价，而要说明：一次转换**只实施了被授权的语义变化**，并且**没有破坏受保护的语义及其关联**。本阶段把观察者分为受保护族 P 与可改写族 W，引入授权关系 A，回答：

1. 授权可靠、完备、精确如何定义，它们与 IP-I 的 `ISub`、`IEq` 是什么关系（恒等授权退化）；
2. 授权只改变 W 时，可靠与精确分别对 P 给出什么；
3. 逐字段授权什么时候推出联合授权（关联丢失与结构条件）；
4. 授权的顺序组合；
5. 与 SD 现有的 `HopSpec.auth`、`Conforms`、`seq`、`EConf` 的精确对应。

另外修正上一轮 `docs/ip-v4.md` 第 13 节关于约束 V 的一句表述（IP41）。

所有结论都限定在形式化模型及其明确前提之内。抽象文件只依赖 IP 文件与 Stdlib；与 SD 的对应在桥接文件 `theories/IPAuthBridge.v` 中，它与 `IPBridge.v` 一起登记在 `scripts/check-ip.sh` 的桥接白名单里，不修改任何 SD 文件。

## 0. 结论摘要

| 问题 | 回答 | 定理 | 前提 |
| --- | --- | --- | --- |
| 相对闭包是否依赖 V 的代表元 | 不依赖：只依赖 V 在联合观察者下的饱和 | `IPSat.relrect_sat_iff`、`IPSat.fsound_sat_iff` | 无 |
| A = O 的等价关系时 | 授权可靠 = `ISub`（输出 ⊆ 输入），授权完备 = 反向 `ISub`，授权精确 = `IEq` | `IPAuth.asound_oeq`、`IPAuth.acomplete_oeq`、`IPAuth.aexact_oeq` | 无 |
| 授权可靠何时处处等于 `ISub` | 当且仅当 A 与 `oeq O` 是同一关系 | `IPAuth.asound_isub_char` | — |
| A 只改变 P 以外的维度 | 授权可靠 ⇒ P 上 `ISub`；授权精确 ⇒ P 上 `IEq`；反之不成立 | `IPAuth.isub_of_asound`、`IPAuth.ieq_of_aexact`、`IPAuth.afixes_iff` | A 固定 P（`AFixes`），可逐点减弱 |
| 逐字段授权 ⇒ 联合授权 | 对一切相容的逐字段授权与一切输出成立，当且仅当输入是 `FRect` | `IPAuthJoint.fauth_lifts_iff` | 族非空；不需独立、不需可判定 |
| 顺序组合 | 两段分别被 A1、A2 授权 ⇒ 组合被关系复合 A1;A2 授权；单一策略封闭 ⇔ 传递 | `IPAuthComp.asound_comp`、`IPAuthComp.atrans_iff` | 无 |
| SD 的 `Conforms` | 恰是「P = [`obs_preserve keep`] 上等价 ∧ `auth` 授权可靠」 | `IPAuthBridge.conforms_apres` | 无 |
| SD 的 `seq` | 是关系复合加保留集之交；严格弱于两跳链 | `IPAuthBridge.conforms_seq_iff`、`IPAuthBridge.seq_not_chain` | — |
| SD 的 `EConf` | 是单见证的授权可靠；解码有歧义时严格强于「`EPol` ∧ 授权可靠」 | `IPAuthBridge.econf_asound`、`IPAuthBridge.econf_not_split` | — |

## 1. 文件与检查

| 文件 | 内容 |
| --- | --- |
| `theories/IPSat.v` | IP41：约束 V 的饱和 `SatV`；相对闭包与可靠性提升的饱和不变性 |
| `theories/IPAuth.v` | IP42–IP46：P/W 分解；授权关系、`AFixes`、`AResp`；授权可靠、完备、精确及其转换形式；`APres`、`ASoundP`；恒等授权退化；受保护维度保持 |
| `theories/IPAuthJoint.v` | IP47：逐字段授权与联合授权；关联丢失反例；`FAuthLifts ⇔ FRect` |
| `theories/IPAuthComp.v` | IP48：关系复合；传递性；中间消息的两种读法 |
| `theories/IPAuthBridge.v` | IP49：`Conforms`、`seq`、`EConf` 的 IP 表述（桥接文件，导入 SD） |
| `theories/IPInstance5.v` | IP50：非空实例、严格分离、退化情形 |

检查由 `scripts/check-ip.sh` 完成：所有 IP 文件中的 `Theorem`、`Lemma`、`Corollary`、`Example`（共 549 条，其中本阶段 133 条）在 `Print Assumptions` 下闭合；无 `Admitted`、公理、经典库、外延库；除桥接白名单中的 `IPBridge.v`、`IPAuthBridge.v` 外只依赖 IP 文件；本文与前四份 IP 文档引用的名字都存在。

## 2. IP41：约束 V 的饱和（对 ip-v4 的更正）

`docs/ip-v4.md` 第 13 节原写「对不在联合观察者下饱和的 V，条件依赖于代表元的选择」。这一句过强，已在原处加注更正、保留原文。

定义 `IPSat.SatV O V i := ∃ j, V j ∧ i ~_O j`（V 在 O 下的饱和）。基本性质：`IPSat.sat_incl`、`IPSat.sat_mono`、`IPSat.sat_sat`（饱和集是饱和的）、`IPSat.sat_idem`、`IPSat.sat_finer`、`IPSat.sat_saturated`、`IPSat.sat_eq_obs`。

**定理** `IPSat.relrect_sat_iff`：对任意 V、族、解释与消息，

```
FRelRectV V Os S x  ⇔  FRelRectV (SatV (obs_meets Os) V) Os S x
```

无前提。证明正是主人预计的：c 在饱和中，则 c 与 V 中某个 j 联合等价；联合观察者比每个成员细，所以每个成员在 x 中看到 c 就看到 j；`FRelRectV V` 把 j 放进 x 的联合观察，`Seen` 的饱和性（`IPIntent.seen_sat`）再把 c 带回来。

- `IPSat.relrect_sat_eq`：联合饱和相同的两个约束给出相同的条件。具体意图是否属于 V 可以依赖代表元（`IPInstance5.sat_unsaturated`：(1,0) 在 Vdiag 对 [OA] 的饱和中而不在 Vdiag 中），条件本身不依赖。
- `IPSat.fsound_sat_iff`、`IPSat.fsound_sat_eq`：对可靠性提升 `IPRelRect.FSoundLiftsV` 同样成立。这一点不那么显然，因为 `FSoundLiftsV V` 只对意图落在 V 本身（而不是其饱和）中的目标量化；它经由 `IPRelRect.fsound_v_iff` 得到。
- 饱和必须在**联合**观察者下：只在单个成员 OA 下饱和 Vdiag 得到全体意图，条件就变成不带约束的 `FRelRect`，对角消息不再满足（`IPInstance5.sat_member_changes`）。

## 3. IP42–IP44：定义

### 3.1 受保护族与可改写族（IP42）

观察者族分成受保护族 P 与可改写族 W，整个族是 `P ++ W`：

- `IPAuth.meets_app`：`obs_meets (P ++ W)` 联合等价 ⇔ 在 `obs_meets P` 与 `obs_meets W` 下都等价；`IPAuth.meets_app_finer_l`、`IPAuth.meets_app_finer_r`。
- P = []：`obs_meets []` 是 `obs_total`，什么也不保护（`IPAuth.meets_nil_total`）；W = []：整个族受保护（`IPInstance5.degenerate_auth` 中的两个分解等式）。

### 3.2 授权关系（IP43）

`IPAuth.Auth I := I → I → Prop`，`A i j` 表示允许把意图 i 改写成 j。**不要求**自反、对称或传递：等价关系就是观察者，而「加一个 `Via` 条目」「把版本降到 1.1」这类改写不对称。与观察者的两种关系：

- `IPAuth.AFixes O A`：A 不改变 O 看得到的东西（A ⊆ `oeq O`）；`IPAuth.afixes_meets`：固定 P 当且仅当固定 P 的每个成员；`IPAuth.afixes_finer`。
- `IPAuth.AResp O A`：A 两侧都与 `oeq O` 相容（是 O 等价类之间的关系）。`IPAuth.asat O A` 是包含 A 的最小相容关系（`IPAuth.asat_incl`、`IPAuth.asat_resp`、`IPAuth.asat_least`）；`IPAuth.oeq_resp`、`IPAuth.oeq_fixes`。

### 3.3 授权可靠、完备、精确（IP44）

主人的定义，作用于 x 在 S1 下与 y 在 S2 下的意图集合：

```
ASound    A S1 S2 x y := ∀ j ∈ S2 y, ∃ i ∈ S1 x, A i j      （输出的每个意图都从输入的某个意图授权得到）
AComplete A S1 S2 x y := ∀ i ∈ S1 x, ∃ j ∈ S2 y, A i j      （输入的每个意图都有授权的像）
AExact    := ASound ∧ AComplete                              （IPAuth.aexact_iff，定义性）
```

即 `IPAuth.ASound`、`IPAuth.AComplete`、`IPAuth.AExact`；转换形式 `IPAuth.TASound`、`IPAuth.TAComplete`、`IPAuth.TAExact`（关系 T 的每一对；`IPAuth.taexact_iff`、`IPAuth.tasound_sub`）。与保护结合有两种形式：

```
APres  P A S1 S2 x y := IEq S1 S2 (obs_meets P) x y ∧ ASound A S1 S2 x y          （两个见证可以不同）
ASoundP P A S1 S2 x y := ASound (λ i j. A i j ∧ i ~_{obs_meets P} j) S1 S2 x y   （同一个见证既授权又保护）
```

`IPAuth.APres` 正是 SD `Conforms` 的形状（第 8 节）；`IPAuth.TAPres` 是转换形式。

## 4. IP45：恒等与退化授权

**A = 观察者的等价关系。**

| 授权 | 等于 | 定理 |
| --- | --- | --- |
| `ASound (oeq O) S1 S2 x y` | `ISub S2 S1 O y x`（输出 ⊆ 输入，即 `IPPreserve.IPSound` 的方向） | `IPAuth.asound_oeq` |
| `AComplete (oeq O) S1 S2 x y` | `ISub S1 S2 O x y` | `IPAuth.acomplete_oeq` |
| `AExact (oeq O) S1 S2 x y` | `IEq S1 S2 O x y` | `IPAuth.aexact_oeq` |
| 转换形式 | `IPSound`、`IPComplete`、`IPExact` | `IPAuth.tasound_oeq`、`IPAuth.tacomplete_oeq`、`IPAuth.taexact_oeq` |
| A = `eq` | `obs_eq` 下的 `ISub`；精确 = 解释相等 | `IPAuth.asound_eq`、`IPAuth.aexact_eq` |

除 O 是观察者（用到 `oeq` 的对称性）外不需要任何条件。**所需的观察等价条件恰好是**：`IPAuth.asound_isub_char`：对一切解释与消息 `ASound A ⇔ ISub` 在 O 下成立，当且仅当 A 与 `oeq O` 是同一个关系（必要性用 unit 上的单点消息 `IPAuth.sone` 作见证）。两半分别是 `IPAuth.asound_of_isub`（`oeq O ⊆ A` 时 `ISub ⇒ ASound A`）与 IP46 的 `IPAuth.isub_of_asound`（`A ⊆ oeq O` 时反过来）。

**全授权与空授权。**

- `IPAuth.asound_total`、`IPAuth.acomplete_total`：A 关联一切时只剩「一侧有意义则另一侧也有意义」；`IPAuth.aexact_total`：授权精确 = `obs_total` 下的 `IEq`。全授权就是不保护，这是空真的，必须明确指出。
- `IPAuth.asound_empty`：空授权的授权可靠只对无意义输出成立；`IPAuth.aexact_empty`：授权精确只对两侧都无意义成立。
- 空解释（无意义消息）：`IPAuth.asound_uninterp`（无意义输出对任何 A 都授权可靠）、`IPAuth.acomplete_uninterp`；`IPAuth.asound_interp`、`IPAuth.acomplete_interp`：有意义性的传递方向。所以与 IP-I 的 `IPAccept` 一样，实际使用时应同时要求输入有意义并被接受。
- `IPAuth.apres_nil`：P = [] 时 `APres` 只是「两侧同时有意义」加授权可靠；`IPAuth.apres_max`：A 取固定 P 的最大授权 `oeq (obs_meets P)` 时，`APres` 就是 P 上的 `IEq`。

单调性：`IPAuth.asound_mono`、`IPAuth.acomplete_mono`、`IPAuth.aexact_mono`（授权越宽越容易满足）。

## 5. IP46：受保护维度保持

**定理**（A 固定 O，O 可取 `obs_meets P`）：

| 结论 | 定理 |
| --- | --- |
| `AFixes O A → ASound A S1 S2 x y → ISub S2 S1 O y x`（P 上可靠） | `IPAuth.isub_of_asound`、族形式 `IPAuth.protected_sound` |
| `AFixes O A → AComplete A … → ISub S1 S2 O x y` | `IPAuth.isub_of_acomplete` |
| `AFixes O A → AExact A … → IEq S1 S2 O x y`（P 上精确） | `IPAuth.ieq_of_aexact`、`IPAuth.protected_exact`（得到 `APres`）、`IPAuth.tprotected_exact`（转换形式） |

区分可靠与精确：授权可靠只给 P 上的包含，不给等价（`IPInstance5.fixes_sound_not_exact`：A = `eq` 固定一切，Full → Pt 授权可靠，P 上不等价）。

反方向不成立：P 上等价不推出改写被授权（`IPInstance5.isub_not_asound`）。

**假设能否减弱。**

- 一致地不能：`IPAuth.afixes_iff`：「对一切解释与消息，`ASound A ⇒` O 下 `ISub`」当且仅当 `AFixes O A`。
- 逐点可以：`IPAuth.isub_of_asound_on`、`IPAuth.ieq_of_aexact_on` 只要求 A 在 x、y 实际携带的意图对上固定 O（主人问的「只在可实现部分固定 P」）。

**单见证与分离见证。** `IPAuth.asoundp_apres`：`ASoundP` 推出 P 上 `ISub` 与 `ASound A`；`IPAuth.apres_asoundp`：输入无歧义时反之亦然；`IPInstance5.apres_not_asoundp`：输入有歧义时不成立——输入可能意指 (0,0) 或 (1,1)，输出 (0,0) 由 (1,1) 授权，却在 P = [OB] 上与 (0,0) 一致，没有一个读法同时满足两者。这是授权层面的关联丢失：授权与保护各自成立，但由输入的不同读法分别支撑。

## 6. IP47：逐字段授权与联合授权

逐字段授权是与族 `Os` 对齐的授权列表 `As`；`IPAuthJoint.FieldResp Os As`：第 f 个授权与第 f 个观察者两侧相容（是该字段取值之间的关系）。联合授权是乘积 `IPAuthJoint.AProd As i j := 每个 A_f i j`。逐字段可靠 `IPAuthJoint.PerField`：每个 `A_f` 分别授权可靠。

- **联合 ⇒ 逐字段**，无前提：`IPAuthJoint.aprod_perfield`（完备性：`IPAuthJoint.aprod_perfield_c`）。
- **关联丢失反例** `IPAuthJoint.field_corr_loss`：`As = [oeq OA; oeq OB]`（「输出的每个字段取输入中该字段出现过的值」，即主人说的逐字段授权），对角 {(0,0),(1,1)} 改写为反对角 {(0,1),(1,0)}：逐字段授权可靠，联合不授权可靠。「两个字段相等」这一关联丢失了，尽管每个字段的变化都被授权。
- **结构充分条件** `IPAuthJoint.frect_fauth`：族非空、输入 `FRect`（IP-II 的绝对矩形），则对一切相容的逐字段授权与一切输出，逐字段授权可靠 ⇒ 联合授权可靠。完备方向 `IPAuthJoint.frect_fauth_c`：要求输出 `FRect`。转换形式 `IPAuthJoint.tfauth`。
- **充要条件** `IPAuthJoint.fauth_lifts_iff`：族非空时

  ```
  FAuthLifts Os S x  ⇔  FRect S Os x
  ```

  其中 `IPAuthJoint.FAuthLifts` 对一切相容的逐字段授权、一切目标格式与输出量化。不需要独立性，不需要可判定性。条件不是循环的：`FRect` 只涉及 `S x` 与观察者。必要性的见证：对 x 的任一组逐位置选择 k_f，取 `A_f i _ := i ~_f k_f`（与输出无关、两侧相容），以及 unit 上的单点输出。`IPAuthJoint.fauth_nil`：空族时性质变成「有意义的输出需要有意义的输入」，`FRect`（带有意义性守卫）看不到这一点，所以族非空不能去掉。

**与 IP-III-A 的比较。** `IPAuthJoint.fauth_sound`：`FAuthLifts ⇒ FSoundLifts`（取 `A_f := oeq O_f`，`IPAuthJoint.aprod_oeq`）；`IPAuthJoint.fauth_sound_iff`、`IPAuthJoint.fauth_relrect_iff`：族非空且整体独立时三者相同。不独立时 `FAuthLifts` 严格更强：

- XOR 族上的全集消息可靠性提升，而不满足授权提升（`IPInstance5.xor_auth`）；
- 重复字段 [OA; OA] 上，同一字段的两条不同策略（「来自首字段为 0 的意图」「来自首字段为 1 的意图」）各自授权可靠，联合不可能（`IPInstance5.dup_auth`）。

原因：可靠性提升中逐字段见证与输出意图在该字段上**等价**，所以输出意图本身就是相对闭包需要的公共点；授权只是该字段取值之间的**关系**，逐字段见证不必与输出意图等价，于是需要在输入内部找公共见证，这正是绝对矩形 `FRect`。也就是说，在授权方向上，IP-III-A「相对闭包免除独立性」的结论不再成立。

## 7. IP48：顺序组合

`IPAuthComp.rcomp A1 A2 i k := ∃ j, A1 i j ∧ A2 j k`（关系复合）。

- `IPAuthComp.asound_comp`、`IPAuthComp.acomplete_comp`、`IPAuthComp.aexact_comp`：中间消息按同一解释读时，两段分别被 A1、A2 授权，则组合被 `rcomp A1 A2` 授权；转换形式 `IPAuthComp.tasound_comp`、`IPAuthComp.tacomplete_comp`、`IPAuthComp.taexact_comp`（`IPCompose.comp`）。无前提。
- `IPAuthComp.rcomp_oeq`、`IPAuthComp.tasound_comp_oeq`：A = `oeq O` 时复合仍是 `oeq O`，重新得到 IP-I 的 `IPCompose.ip_sound_comp`。

**关系复合与单一策略的传递性要区分。** 每一跳都用同一策略 A 时，组合被 A 本身授权需要 `rcomp A A ⊆ A`：

- `IPAuthComp.asound_trans`、`IPAuthComp.aexact_trans`：A 传递（`IPAuthComp.ATrans`）则封闭；`IPAuthComp.tasound_iter`：迭代 n 次还需要 A 自反（`IPAuthComp.ARefl`），因为零次是恒等。
- `IPAuthComp.atrans_iff`：「对一切解释与消息，两段 A 授权 ⇒ 组合 A 授权」当且仅当 A 传递。
- `IPInstance5.step_not_closed`：非传递策略「计数加 1」授权每一段，不授权组合（组合需要「加 2」，即 `rcomp step step`）。

**中间消息的两种读法**（对应 `IPCompose.ip_exact_comp_agree`）：第一段按 S2 读中间消息，第二段按 S2'。`IPAuthComp.asound_comp_agree`：若第二种读法由第一种经 B 授权，则组合被 `A1;B;A2` 授权；`IPAuthComp.asound_comp_sub`：B = `eq` 即「第二个读者看到的意图第一个读者都有」；完备方向需要反向包含（`IPAuthComp.acomplete_comp_sub`）。`IPAuthComp.asound_comp_needs_agree`：没有这一条件时，两段各按自己的读法被 `eq` 授权，组合不被授权（读者不一致的抽象形式）。

## 8. IP49：与 SD 的 `HopSpec`、`Conforms` 的对应

SD 的定义（`SDAudit`）：`HopSpec := { keep; auth }`，`Conforms P a c := Preserve (keep P) a c ∧ auth P a c`，`seq P Q := { keep := keep P && keep Q; auth := auth P ; auth Q }`（关系复合）。规范解释 `IPBridge.sreq`（请求就是自己的意图，单点、确定），`IPBridge.obs_preserve k` 是 `Preserve k` 作为观察者。

**单点上三种授权保证都是关系本身**：`IPAuthBridge.asound_sreq`、`IPAuthBridge.acomplete_sreq`、`IPAuthBridge.aexact_sreq`：`ASound A sreq sreq a c ⇔ A a c`，完备、精确同理。

**`Conforms`。**

```
Conforms P a c ⇔ APres [obs_preserve (keep P)] (auth P) sreq sreq a c                    （IPAuthBridge.conforms_apres）
              ⇔ IEq sreq sreq (obs_preserve (keep P)) a c ∧ AExact (auth P) sreq sreq a c （IPAuthBridge.conforms_ieq_aexact）
              ⇔ ASoundP [obs_preserve (keep P)] (auth P) sreq sreq a c                    （IPAuthBridge.conforms_asoundp）
```

即一个 `HopSpec` 是（受保护族 P = [`obs_preserve keep`]，授权 A = `auth`）这一对。SD 并不要求 `auth` 固定保留字段（`AFixes`），而是取交；`IPAuthBridge.conforms_fixed`：`auth P` 固定保留字段时，`Conforms P` 就是 `auth P` 本身。`IPAuthBridge.tconforms_iff`：转换的每一对都 `Conforms` 当且仅当 `TAPres`。

**`seq`。**

- `IPAuthBridge.conforms_seq_iff`：`Conforms (seq P Q) a c` ⇔ 在保留集之交上 `IEq` ∧ 对 `rcomp (auth P) (auth Q)` 授权可靠。（定义展开。）
- `IPAuthBridge.conforms_seq_ip`：用 `IPAuthComp.asound_comp` 与 `SDSemPolicy.preserve_meet` 重新推出 SD 的 `SDAudit.conforms_seq`（两跳链 ⇒ `seq`）。
- 反方向不成立：`IPAuthBridge.seq_not_chain` 给出 `hp_post`（任何请求可改写为 POST）、`hp_get`（任何请求可改写为 GET）、`a = c = r_get`：`Conforms (seq hp_post hp_get) r_get r_get` 成立，但不存在中间请求 b 使 `Conforms hp_post r_get b ∧ Conforms hp_get b r_get`——复合授权经过的中间请求违反了第一跳的 `Preserve`（方法改变）。所以 `seq` 是两跳链的**过近似**：它忘记了中间一跳的 `Preserve`，正如 IP48 的关系复合忘记了中间消息。SD 中 `chain_spec` 由 `conforms_seq` 推出（只用了正确的方向），结论不受影响；但不能把 `Conforms (chain_spec …)` 当作每一跳都 `Conforms` 的刻画。

**`EConf` 与 `EPol`（非确定解码）。** `SDChainInt.EConf Dec P e c := ∃ rin, Dec e rin ∧ Conforms P rin c`。

- `IPAuthBridge.econf_asound`：`EConf Dec P e c ⇔ ASound (Conforms P) Dec sreq e c`；`IPAuthBridge.econf_asoundp`：即单见证形式 `ASoundP`。
- `IPAuthBridge.econf_split`：它推出 `EPol`（`Preserve` 部分，按 `IPBridge.epol_sound` 就是 `ISub`）与 `ASound (auth P)` 分别成立；`IPAuthBridge.econf_split_unamb`：解码无歧义时反之亦然；`IPAuthBridge.econf_not_split`：对有歧义的解码 `IPBridge.Damb`（GET 或 POST）不成立——一个解码在保留字段上一致，另一个解码授权改写。这是第 5 节单见证/分离见证区别在 SD 中的实例。
- `IPAuthBridge.econf_exact`：解码有意义且无歧义时，`EConf` 就是精确形式 `AExact (Conforms P)`（每个解码都 `Conforms`）；`IPAuthBridge.econf_not_exact`：`Damb` 将二者分开，与 `IPBridge.epol_not_exact` 分开 `EPol` 与 `IEq` 一致。所以 SD 的端到端策略是**授权可靠性**，不是授权精确性。
- `IPAuthBridge.econf_chain`：SD168 的链 `chain_spec` 是实例。

SD 的 `CompSpec.rewrites`（`rw_content`、`rw_auth`、`rw_field`）是按字段给出的授权关系，`rw_none` 是相等；本阶段没有为它写桥接定理，它对应第 6 节的逐字段授权（每个字段一个关系），关联丢失的结论同样适用于它（只是抽象层面的对应，未形式化）。

## 9. IP50：严格分离与非空实例

| 分离 | 实例 | 定理 |
| --- | --- | --- |
| 授权可靠 ⊄ 授权完备 | Full → Pt，A = `eq` | `IPInstance5.asound_not_complete` |
| 授权完备 ⊄ 授权可靠 | Pt → Full | `IPInstance5.acomplete_not_sound` |
| 授权精确 ⇏ 一一对应 | 输入意图 {0}，输出 {0, 1}，`from_false`（意图层面：一个输入意图有两个授权的像；不涉及消息） | `IPInstance5.aexact_not_bijective` |
| 授权精确 ⇏ 消息数量保持 | ~~一条输入消息变成两条输出消息，每对都授权精确~~ **更正（IP-IV-A，见 `docs/ip-v6.md`）**：授权精确的关系可以是一对多（一条输入消息与两条不同输出消息都相关，每对都授权精确）；这是关系中的两个**可能**输出，不是一次执行**实际**产生了两条输出。执行层面的版本见 `IPSeqAuth.seq_duplicates` | `IPInstance5.taexact_duplicates` |
| 授权精确 ⇏ 来源保持 | ~~两条不同输入合并成一条输出~~ **更正（IP-IV-A）**：授权精确的关系可以是多对一（两条不同输入消息与同一输出消息都相关）；不是一次执行实际消费了两条输入。执行层面的版本见 `IPSeqAuth.seq_merges` | `IPInstance5.taexact_merges` |
| 授权可靠 ⇏ P 上精确 | A = `eq` 固定一切 | `IPInstance5.fixes_sound_not_exact` |
| P 上精确 ⇏ 授权 | 空授权 | `IPInstance5.isub_not_asound` |
| 分离见证 ⇏ 单见证 | 有歧义输入 Diag | `IPInstance5.apres_not_asoundp` |
| 逐字段 ⇏ 联合 | Diag → Anti | `IPAuthJoint.field_corr_loss` |
| 可靠提升 ⇏ 授权提升 | XOR 族的 Full；重复字段 | `IPInstance5.xor_auth`、`IPInstance5.dup_auth` |
| 单一非传递策略不封闭 | 「加 1」 | `IPInstance5.step_not_closed` |
| `seq` ⇏ 两跳链 | `hp_post`、`hp_get` | `IPAuthBridge.seq_not_chain` |
| `EPol` ∧ 授权可靠 ⇏ `EConf` | 有歧义解码 | `IPAuthBridge.econf_not_split` |
| 只在单个成员下饱和改变条件 | Vdiag 在 OA 下饱和 | `IPInstance5.sat_member_changes` |

**授权精确不给出什么。** 授权精确只说两个意图集合之间的两半 Egli–Milner 关系，不说一一对应（一个输入意图可以有多个授权的像），~~不说消息数量（一条消息可以变成两条），不说来源（两条消息可以合并）~~ **更正（IP-IV-A）**：上面三个定理只证明授权精确的**关系**可以一对多、多对一（关系中的两个可能输出或两个可能输入），没有证明同一次执行中真的产生了两条输出消息或消费了两条输入消息；关系层面本来就无法陈述后者。执行层面的证明在 IP-IV-A：`IPSeqAuth.seq_duplicates`（一次执行，一条输入、两条不同输出，每个归属对都授权精确）、`IPSeqAuth.seq_merges`（两条输入、一条输出）、`IPInstance6.dup_realised`（该执行诱导的关系正是授权精确的关系），以及「内容授权 ⇏ 数量保持」`IPSeqAuth.auth_not_count`。也不说消息边界。这些是边界性质，留给 IP-IV 与 SD（`IPBridge.csi_not_relational` 已说明 SD 的 `Boundary` 部分不是诱导关系的性质）。

**退化情形**（`IPInstance5.degenerate_auth`）：空解释、空授权、全授权、P = []、W = [] 一并列出。

**非空实例**（`IPInstance5.ip5_nonvacuous`）：`ASound`、`AComplete`、`AExact`、`APres`、`ASoundP`、`AFixes`、`AResp`、`ATrans`、`FAuthLifts` 每个都在有意义的消息上有成立与不成立的实例；另有 `IPInstance5.full_auth`（Full 在 [OA; OB] 上满足 `FAuthLifts`）。

## 10. 定理表

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `IPSat.relrect_sat_iff`、`IPSat.relrect_sat_eq`、`IPSat.fsound_sat_iff`、`IPSat.fsound_sat_eq` | 相对闭包只依赖 V 的联合饱和 | 无 |
| `IPAuth.meets_app`、`IPAuth.meets_single` | P/W 分解 | — |
| `IPAuth.asat_resp`、`IPAuth.asat_least`、`IPAuth.afixes_meets` | 授权与观察者 | — |
| `IPAuth.asound_oeq`、`IPAuth.acomplete_oeq`、`IPAuth.aexact_oeq`、`IPAuth.asound_isub_char` | 恒等授权退化；精确条件 | 无 |
| `IPAuth.asound_total`、`IPAuth.aexact_total`、`IPAuth.asound_empty`、`IPAuth.aexact_empty`、`IPAuth.apres_nil`、`IPAuth.apres_max` | 全授权、空授权、无保护、最大授权 | — |
| `IPAuth.isub_of_asound`、`IPAuth.ieq_of_aexact`、`IPAuth.protected_exact`、`IPAuth.afixes_iff`、`IPAuth.isub_of_asound_on` | 受保护维度保持 | A 固定 P（可逐点） |
| `IPAuth.asoundp_apres`、`IPAuth.apres_asoundp` | 单见证与分离见证 | 后者：输入无歧义 |
| `IPAuthJoint.aprod_perfield`、`IPAuthJoint.frect_fauth`、`IPAuthJoint.fauth_frect`、`IPAuthJoint.fauth_lifts_iff`、`IPAuthJoint.frect_fauth_c` | 逐字段与联合 | 族非空 |
| `IPAuthJoint.fauth_sound`、`IPAuthJoint.fauth_sound_iff`、`IPAuthJoint.fauth_relrect_iff` | 与可靠性提升比较 | 后两者：族非空、整体独立 |
| `IPAuthComp.asound_comp`、`IPAuthComp.aexact_comp`、`IPAuthComp.taexact_comp`、`IPAuthComp.tasound_comp_oeq` | 关系复合 | 无 |
| `IPAuthComp.asound_trans`、`IPAuthComp.tasound_iter`、`IPAuthComp.atrans_iff` | 单一策略：传递性 | 迭代还需自反 |
| `IPAuthComp.asound_comp_agree`、`IPAuthComp.asound_comp_sub`、`IPAuthComp.asound_comp_needs_agree` | 中间消息的读法 | — |
| `IPAuthBridge.conforms_apres`、`IPAuthBridge.conforms_ieq_aexact`、`IPAuthBridge.conforms_asoundp`、`IPAuthBridge.conforms_fixed`、`IPAuthBridge.tconforms_iff` | `Conforms` | — |
| `IPAuthBridge.conforms_seq_iff`、`IPAuthBridge.conforms_seq_ip`、`IPAuthBridge.seq_not_chain` | `seq` | — |
| `IPAuthBridge.econf_asound`、`IPAuthBridge.econf_split`、`IPAuthBridge.econf_split_unamb`、`IPAuthBridge.econf_exact`、`IPAuthBridge.econf_not_split`、`IPAuthBridge.econf_not_exact` | `EConf`、`EPol` | 解码无歧义 / 有意义 |
| `IPInstance5.ip5_nonvacuous`、`IPInstance5.degenerate_auth` | 非空实例、退化情形 | — |

## 11. 假设审计

- 无公理、`Admitted`、`Parameter`；无经典逻辑、函数外延、命题外延、证明无关（`scripts/check-ip.sh`）。
- 前提都是定理的显式假设：
  - A 固定 P（`AFixes`）：只在 IP46 中，且 `IPAuth.afixes_iff` 说明一致地不能去掉，`IPAuth.isub_of_asound_on` 给出逐点形式。
  - 族非空：IP47 的充分性与充要条件（`IPAuthJoint.fauth_nil` 说明必要）。
  - 整体独立：只在把 `FAuthLifts` 与 IP-III-A 的 `FSoundLifts` / `FRelRect` 比较时（`IPAuthJoint.fauth_sound_iff`）；IP47 的充要条件本身不需要。
  - 可判定：本阶段任何定理都不需要。
  - 传递、自反：只在单一策略的封闭性（IP48）。
  - 输入无歧义：只在单见证与分离见证的等价（`IPAuth.apres_asoundp`、`IPAuthBridge.econf_split_unamb`、`IPAuthBridge.econf_exact`）。
- 「对一切目标」的性质（`FAuthLifts`、`IPAuth.asound_isub_char`、`IPAuth.afixes_iff`、`IPAuthComp.atrans_iff`）对 `Type` 中的目标空间量化；必要性证明只用 unit 上的单点消息。
- 前四阶段的 Rocq 文件未修改；SD 文件未修改；抽象新文件不依赖 `IPBridge.v` 或 `IPAuthBridge.v`。

## 12. 哪些是定义展开（如实评估）

- IP41 的饱和不变性证明很短，但不是定义展开：它用到 `Seen` 的饱和性与「联合观察者比每个成员细」。
- IP44–IP45 的定义与退化定理大多是展开：`AExact` 就是两半，`ASound (oeq O)` 就是 `isub_lift` 的形状。有内容的是精确条件 `IPAuth.asound_isub_char` 与 `IPAuth.afixes_iff`（说明假设不能一致地减弱）。
- IP46 的保持定理是一行单调性；有内容的是可靠与精确的区分、单见证与分离见证在有歧义输入上的分离。
- IP47 的 `IPAuthJoint.fauth_lifts_iff` 是本阶段的主要非平凡结论：逐字段授权提升的条件是绝对矩形 `FRect`，不是 IP-III-A 的相对矩形；不独立时二者严格不同。必要性的见证授权与输出无关，这一点在第 6 节已说明。
- IP48 的组合定理是展开；有内容的是 `IPAuthComp.atrans_iff`（单一策略恰好需要传递性）与读法不一致的反例。
- IP49 中 `Conforms`、`seq`、`EConf` 的对应是展开（单点解释下三种保证都退化为关系本身）；有内容的是两个分离：`seq` 严格弱于两跳链，`EConf` 在有歧义解码下严格强于「`EPol` ∧ 授权可靠」。

## 13. 限制

- 授权关系作用在意图上，不作用在观察类上；`AResp` 与 `asat` 给出了从意图关系到类关系的桥，但逐字段授权要求相容（`FieldResp`）。
- 只研究单消息的静态转换；授权精确不涉及一一对应、数量、来源、边界（第 9 节）。
- 逐字段授权的充要条件对**一切**相容授权量化；对一个固定的授权列表，充要条件依赖于具体关系，没有一般刻画。
- `CompSpec.rewrites` 与逐字段授权的对应只在文字层面说明，没有桥接定理。
- 没有处理具体的 H2/H3→H1 翻译；P、W、A 的具体选取留给 IP-V。

## 14. 开放问题（IP-IV：多消息意图与边界理论）

1. **多消息意图。** 把 `Sem M I` 推广到消息序列（或带边界的字节流）到意图序列的解释，使「一条变两条」「两条并一条」成为可陈述的性质；授权精确与边界保持之间的关系（第 9 节的三个分离是起点）。
2. **边界的 IP 刻画。** `IPBridge.csi_not_relational` 说明边界不是诱导关系的性质；需要在 IP 中引入以消息位置为对象的观察者，看 SD 的 `Boundary` 能否成为某个多消息观察者下的保持。
3. **`seq` 的精确版本。** 第 8 节说明 `seq` 是两跳链的过近似；是否应在 SD 层面增加一个保留中间 `Preserve` 的组合（关系 `Conforms P ; Conforms Q`），以及链级定理是否需要它。
4. **`FCompleteEq` 的结构刻画**（主人要求登记）：精确提升 `FLifts ⇔ FSoundLifts ∧ FCompleteEq`（`IPDual.flifts_sound_completeeq`）中完备一半 `FCompleteEq` 的输入侧结构条件仍未知；在整体独立、可判定时它是否等价于 `FThin`。
5. **固定授权列表的逐字段提升条件**：对给定的 `As`（而不是一切相容授权），逐字段 ⇒ 联合的输入侧充要条件。
6. **授权的偏序结构**：用偏序观察者表示「输出可以比输入更具体」，与授权关系统一。
