# 意图保持（IP）：第一阶段报告（IP01–IP10）

> **IP v1.0 — Frozen**（IP-VI-B）：本报告是冻结基线的一部分，原文保留；总结、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)。

问题：一个请求经过解析、转换、规范化和重新序列化之后，如何证明它仍然表达原始发送者的协议意图？本阶段建立与协议无关的数学基础：解释、观察者、意图等价、三种保持保证、组合、观察者精化，以及它们与原始相等、规范化相等、字段语义相等的关系。除桥接文件 `theories/IPBridge.v` 外，所有文件不依赖任何 HTTP 定义；桥接文件回答 `CommitSemIntegrity` 能否作为 IP 实例。

所有结论都限定在形式化模型及其明确前提之内。本文的「意图」只是一个类型 `I` 和一个解释关系，它与真实发送者心中意图的对应不在理论之内，是外部义务。

## 0. 结论摘要

1. **定义。** 消息空间 `M`、意图空间 `I`、解释 `S : M → I → Prop`（一条消息可以有零个、一个或多个意图）、观察者 `O`（意图上的等价关系）。观察到的意义 ⟦x⟧_O 是与 x 的某个意图 O-等价的意图全体（`IPIntent.Seen`）。意图等价 `IPIntent.IEq` 是两个 ⟦·⟧ 的集合相等，`IPIntent.ISub` 是包含；二者都允许两边属于不同的消息空间（跨协议）。
2. **三种保证**（`IPPreserve.IPExact`、`IPPreserve.IPSound`、`IPPreserve.IPComplete`）：等价、不发明意图（⟦y⟧ ⊆ ⟦x⟧）、不丢失意图（⟦x⟧ ⊆ ⟦y⟧）；精确 = 可靠 ∧ 完备（`IPPreserve.ip_exact_iff`）。函数版本就是关系版本在函数图上的情形（`IPPreserve.ipf_exact_graph` 等）。
3. **三者单独都可能空真**：全部拒绝的转换、只输出无意义消息的转换、输入无意义的转换都满足其中某些保证（第 6 节）。因此「在 D 上保持意图」用带守卫的 `IPPreserve.IPAccept`：D 中的输入有意义、被接受、且所有输出等价；它在非空 D 上必然给出一对实际相关的意图（`IPPreserve.ipaccept_witness`）。
4. **组合。** 中间空间用同一个解释时，三种保证都无条件组合（`IPCompose.ip_exact_comp` 等）；接受性需要值域条件（`IPCompose.ipaccept_comp`，反例 `IPCompose.ipaccept_comp_needs_range`）。两段各自用自己的解释读中间消息时，组合需要两种读法在中间消息上等价，并且对精确的两段这一条件是充要的（`IPCompose.ip_exact_comp_agree_iff`）；缺少它就会出现「每个组件按自己的读法都正确，整体不正确」（`IPCompose.ip_exact_comp_needs_agree`），这正是读方分歧的抽象形状。
5. **精化。** 更细的观察者下的保持蕴含更粗的观察者下的保持（`IPRefine.ip_exact_finer` 等），反之不成立（`IPRefine.finer_converse_fails`）。精化序恰好就是保持序（`IPRefine.finer_iff_ip`）。在非确定解释下，分别对两个观察者保持并不推出对它们的交保持（`IPRefine.meet_not_ieq`）；解释无歧义时可以（`IPRefine.meet_ieq_unamb`）。
6. **与 SD 的关系（主人问题）。** `CommitSemIntegrity Pol` 恰好分解为「边界部分」与「内容部分」（`IPBridge.csi_decompose`）。内容部分是 IP 实例：`Pol = Preserve k` 时是精确保持（`IPBridge.csi_preserve_exact`），`Pol = EPol Dec k` 时是**可靠性**保持（`IPBridge.csi_epol_sound`），只有当解码在 `Preserve k` 意义下确定时才是精确保持（`IPBridge.csi_epol_exact`、反例 `IPBridge.epol_not_exact`）；SD 实际使用的解码 `Dec2`、`Dec3` 是函数，所以在它们上面是精确保持（`IPBridge.dec2_exact`、`IPBridge.dec3_exact`）。边界部分**不是** IP 性质：没有任何只依赖诱导转换关系的性质能等价于 `CommitSemIntegrity`（`IPBridge.csi_not_relational`）。所以 `CommitSemIntegrity` 不是 IP 的实例，而是「边界唯一性 ∧ IP 内容保持」。

## 1. 文件与检查

| 文件 | 内容 |
| --- | --- |
| `theories/IPIntent.v` | IP02–IP04：解释 `Sem`、观察者 `Observer`、观察到的意义 `Seen`、意图等价 `IEq` 与包含 `ISub` |
| `theories/IPPreserve.v` | IP05–IP06：三种保证、函数与部分函数版本、拒绝、带守卫的 `IPAccept`、退化情形、恒等转换 |
| `theories/IPCompose.v` | IP07：顺序组合、中间解释的一致条件、值域条件、反例 |
| `theories/IPRefine.v` | IP08：观察者精化、单调性、逆命题反例、交观察者、退化观察者的刻画 |
| `theories/IPRelate.v` | IP09（抽象）：与原始相等、规范化相等、字段语义的关系 |
| `theories/IPBridge.v` | IP01、IP09（SD）：SD 的策略作为观察者，`EPol`、`CommitSemIntegrity`、`RequestIntegrity` 的 IP 分解。唯一依赖 SD 的 IP 文件，不修改任何 SD 文件 |
| `theories/IPInstance.v` | IP10：一个小型跨协议模型上每个核心定义的成立与不成立实例 |

检查由 `scripts/check-ip.sh`（CI 的 audit 矩阵）完成：

- IP 文件中所有 `Theorem`、`Lemma`、`Corollary`、`Example`（153 条）在 `Print Assumptions` 下闭合；
- 不含 `Admitted`、`admit`、`Abort`、`Axiom`、`Parameter` 等，不引入经典逻辑、函数外延、命题外延、证明无关等库；
- 除 `theories/IPBridge.v` 外，IP 文件只依赖 Stdlib 和彼此；
- 本文引用的每个「文件.名字」都在对应文件中存在。

抽象文件只引入 Stdlib 的 `Setoid`（对 `iff` 的重写）和 `List`，都不含公理；桥接文件另外引入 SD 已经使用的 Stdlib 模块。

## 2. IP01：对现有定义的审计

| 现有对象 | 位置 | 在 IP 中的角色 | 处理 |
| --- | --- | --- | --- |
| `Preserve k a c` | `SDSemPolicy` | 请求上的等价关系（`preserve_refl/sym/trans`） | 复用为观察者 `IPBridge.obs_preserve`；它恰好是规范解释下的意图等价（`IPBridge.preserve_ieq`） |
| `preserve_mono` | `SDSemPolicy` | 字段集合缩小时 `Preserve` 变弱 | 读作观察者精化（`IPBridge.preserve_mono_finer`），是 IP08 的实例 |
| `fnorm`、`trim_req`、`req_sim` | `SDSemPolicy`、`H2Chain`、`SpRun` | 规范化与读方关系 | 作为转换实例：`IPBridge.trim_ip`、`IPBridge.sim_ip` |
| `PreserveRaw`、`PreserveSem I` | `SDAudit`、`SDConsolidate` | 原始与字段语义两级等价 | 复用为观察者 `IPBridge.obs_raw`、`IPBridge.obs_sem`（新证明其等价关系性质 `IPBridge.psem_refl` 等，不改动原定义） |
| `norm_not_sem`、`sem_not_norm` | `SDConsolidate` | 规范化与字段语义互不蕴含 | 复用为观察者互不精化的证据（`IPBridge.norm_sem_incomparable`） |
| `EPol Dec k` | `SDSemPolicy` | 解码后的端到端策略 | 证明它是 IP 可靠性包含（`IPBridge.epol_sound`） |
| `dec2_unique`、`dec3_unique` | `SDAudit` | 解码是函数 | 用来把可靠性升级为精确保持（`IPBridge.dec2_exact`） |
| `CommitSemIntegrity`、`integrity_mono` | `SDSemPolicy` | 每个最终提交有唯一来源，且内容在策略内 | 分解为边界部分与 IP 内容部分（第 8 节） |
| `RequestIntegrity`、`ri_general` | `SDAudit`、`SDConsolidate` | `Exclusive ∧ E2EExclusive ∧ CommitSemIntegrity` | 分解（`IPBridge.ri_epol`） |
| `HopSI`、`E2EExclusive`、`Own` | `SDTrans`、`SDTransMulti` | 边界与来源结构 | 不在 IP 中重建，只通过 `CommitSemIntegrity` 的边界部分出现 |
| `corruption_strict` | `SDConsolidate` | 边界完整、内容违反 | 复用为 IP 违反的具体实例（`IPBridge.corruption_ip`） |
| `graph_insufficient`、`const_fwd_violates` | `SDSemPolicy` | 函数图关系不给出策略 | IP 中对应「转换的自身图」与「意图保持」是不同的东西；常量中间节点不保持意图（`IPBridge.const_not_ip`） |

IP 不重复的内容：请求完整性理论（边界、排他、来源、生命周期）、HTTP 读写契约、具体执行。IP 新增的是 SD 没有的抽象层：解释可以为空或有歧义、观察者是参数、保证分三种、跨消息空间、组合与精化的一般定理。

## 3. IP02–IP04：解释、观察者、意图等价

- `IPIntent.Sem M I := M → I → Prop`。`IPIntent.Interpretable S x`：x 至少有一个意图。`IPIntent.Unambiguous S x`：至多一个。确定解释 `IPIntent.fsem f`，部分确定解释 `IPIntent.psem f`（`None` 即无意图，`IPIntent.psem_interpretable`）。
- `IPIntent.Observer I`：意图上的等价关系 `oeq`。实例：最细 `IPIntent.obs_eq`、最粗（退化）`IPIntent.obs_total`、投影的核 `IPIntent.obs_ker f`、交 `IPIntent.obs_meet`。选等价关系而不是投影 `I → V`，是因为「每个选中字段都一致」这类观察（如 `Preserve k`）用投影表达需要函数外延，而用等价关系不需要；精化也就成为关系的包含。
- ⟦x⟧_O = `IPIntent.Seen S O x`，在 O 下闭合（`IPIntent.seen_sat`）；最细观察者下它就是 `S x`（`IPIntent.seen_eq`），退化观察者下它只取决于 x 是否有意义（`IPIntent.seen_total`）。
- `IPIntent.IEq S1 S2 O x y`（x : M1，y : M2）与 `IPIntent.ISub`。等价关系三性质：`IPIntent.ieq_refl`（同一空间、同一解释）、`IPIntent.ieq_sym`（交换两个空间）、`IPIntent.ieq_trans`（经过第三个空间）。它们对任意关系 O 都成立，因为 `IEq` 是集合相等；观察者的等价性质用在 `IPIntent.isub_lift`、`IPIntent.ieq_lift`（每个意图在另一边有 O-等价的意图，两个方向，即 Egli–Milner 提升）和 IP08。
- 确定解释下，意图等价就是两个意图 O-等价（`IPIntent.ieq_fsem`）；最细观察者下就是解释相同（`IPIntent.ieq_eq`）。

## 4. IP05–IP06：保持意图

| 定义 | 含义 |
| --- | --- |
| `IPPreserve.IPExact S1 S2 O T` | T 的每一对 (x, y)：⟦x⟧ = ⟦y⟧ |
| `IPPreserve.IPSound S1 S2 O T` | ⟦y⟧ ⊆ ⟦x⟧：输出不含输入没有的意图 |
| `IPPreserve.IPComplete S1 S2 O T` | ⟦x⟧ ⊆ ⟦y⟧：输入的意图在输出中都在 |
| `IPPreserve.IPExactF`、`IPSoundF`、`IPCompleteF` | 确定转换 f；就是关系版本在 `IPPreserve.graph f` 上（`IPPreserve.ipf_exact_graph`、`IPPreserve.ipf_sound_graph`、`IPPreserve.ipf_complete_graph`） |
| `IPPreserve.IPExactP` | 可能拒绝的确定转换 `M1 → option M2`，`None` 是显式的拒绝结果；就是 `IPPreserve.pgraph` 上的关系版本（`IPPreserve.ipp_exact_graph`），全函数是从不拒绝的情形（`IPPreserve.ipf_exact_partial`） |
| `IPPreserve.IPOn D T` | 只看输入在 D 中的对 |
| `IPPreserve.IPAccept D T` | D 中的输入有意义、被接受（`IPPreserve.Accepts`）、且 `IPOn D T` |

前三者只约束被接受的对，因而对转换的子关系封闭（`IPPreserve.ip_exact_sub` 等）。「保持所接受的」与「接受并保持」的区别：全部拒绝的部分函数满足 `IPExactP`（`IPPreserve.ipp_reject_all`），但在任何非空 D 上不满足 `IPAccept`（`IPPreserve.ipaccept_reject_all`）。`IPAccept` 对函数和部分函数的展开：`IPPreserve.ipaccept_graph`、`IPPreserve.ipaccept_pgraph`。

精确保持对无意义输入的行为是确定的：无意义输入只能变成无意义输出，有意义输入只能变成有意义输出（`IPPreserve.exact_no_meaning_in`、`IPPreserve.exact_keeps_meaning`）。因此对无意义输入的合理处理是拒绝或输出同样无意义的消息，二者都不违反 `IPExact`；`IPAccept` 的 D 可以选为 `Interpretable S1`（`IPPreserve.ipaccept_interp`）。

IP06：恒等转换在三种保证下都保持意图（`IPPreserve.ip_id_exact`、`IPPreserve.ip_id_sound`、`IPPreserve.ip_id_complete`、`IPPreserve.ipf_id_exact`）；它在 D 上「接受并保持」当且仅当 D 中每条消息都有意义（`IPPreserve.ipaccept_id`）。

## 5. IP07：组合

`IPCompose.comp T U x z := ∃ y, T x y ∧ U y z`，函数时就是复合（`IPCompose.graph_comp`）。

| 结论 | 前提 |
| --- | --- |
| `IPCompose.ip_exact_comp`、`IPCompose.ip_sound_comp`、`IPCompose.ip_complete_comp`、`IPCompose.ipf_exact_comp` | 两段用同一个中间解释 S2、同一个观察者；无其他前提 |
| `IPCompose.ip_exact_iter` | 同一空间上同一转换 n 次 |
| `IPCompose.ipaccept_comp` | 第一段在 D 上的输出落在第二段的定义域 D' 内；缺少时的反例 `IPCompose.ipaccept_comp_needs_range` |
| `IPCompose.ip_exact_comp_agree` | 两段分别用 S2、S2' 读中间消息：要求第一段的每个输出在 S2 与 S2' 下等价；对精确的两段这是充要条件（`IPCompose.ip_exact_comp_agree_iff`），缺少时的反例 `IPCompose.ip_exact_comp_needs_agree` |
| `IPRefine.ip_exact_comp_coarser` | 两段对不同的观察者精确：对二者共同的任何粗化观察者精确 |

反方向：整体精确不推出每一段精确（`IPCompose.comp_not_reflect`）；一段可靠、一段完备，组合既不可靠也不完备（`IPCompose.sound_complete_comp_neither`）。

## 6. IP08：观察者精化

`IPRefine.Finer O1 O2`：O1 不能区分的，O2 也不能区分（O1 至少看到 O2 看到的）。它是预序（`IPRefine.finer_refl`、`IPRefine.finer_trans`），最小元 `obs_eq`（`IPRefine.finer_eq`），最大元 `obs_total`（`IPRefine.finer_total`），`obs_meet` 是下确界（`IPRefine.meet_glb`）。

- 成立的方向：`IPRefine.isub_finer`、`IPRefine.ieq_finer`、`IPRefine.ip_exact_finer`、`IPRefine.ip_sound_finer`、`IPRefine.ip_complete_finer`、`IPRefine.ipaccept_finer`。证明只用到细观察者的自反性与粗观察者的传递性。
- 逆命题不成立：`IPRefine.finer_converse_fails`（bool 上取反对退化观察者保持，对最细观察者不保持）。
- 精化序就是保持序：`IPRefine.finer_iff_ip`（在规范解释 `IPRefine.sself` 下，O1 比 O2 细，当且仅当对 O1 精确的每个转换对 O2 也精确）。
- 观察者在非确定解释下不能按分量合并：`IPRefine.meet_not_ieq` 给出两个消息，意图集合 {(0,0),(1,1)} 与 {(0,1),(1,0)}，每个分量上的观察都相同，成对观察不同；解释无歧义时可以合并（`IPRefine.meet_ieq_unamb`）。这说明「逐字段保持」推不出「整体保持」，除非每条消息的意图是确定的。

## 7. IP09：与原始相等、规范化相等、字段语义的关系

抽象层（`theories/IPRelate.v`）：

| 关系 | 结论 |
| --- | --- |
| 原始相等 ⇒ 意图等价 | `IPRelate.raw_ieq`；反之不成立 `IPRelate.ieq_not_raw`。原始相等只在同一个消息空间内有定义，跨协议时只有意图等价有类型 |
| 「某个计算值相等」都是意图等价 | `IPRelate.ker_ieq`：σ x = σ y ⇔ 在确定解释 `fsem σ` 与最细观察者下等价。原始（σ 为恒等）、规范化（σ 为规范化函数）、字段语义（σ 为字段读取）三级是同一个概念在不同解释下的实例 |
| 意图等价是使解释不变的最大关系 | `IPRelate.ieq_largest` |
| 规范化函数保持意图 ⇔ 解释在规范化下不变 | `IPRelate.norm_ip_iff`（最细观察者），`IPRelate.norm_ip`（任意观察者） |
| 规范化相等 ⇒ 意图等价 | 需要 `IPRelate.NormInv`（`IPRelate.normeq_ieq`）；反例 `IPRelate.normeq_not_ieq` |
| 意图等价 ⇒ 规范化相等 | 需要 `IPRelate.Canonical`（`IPRelate.ieq_normeq`）；反例 `IPRelate.ieq_not_normeq`；二者都成立时等价（`IPRelate.norm_char`） |
| 「保持规范形式」的转换与 IP | `IPRelate.normpres_ip`（在 `NormInv` 下）；一般互不蕴含（`IPRelate.normpres_not_ip`、`IPRelate.ip_not_normpres`） |
| 字段语义 | 解释经字段视图分解（`IPRelate.Factors`）时，消息的意图等价就是字段视图的意图等价（`IPRelate.factor_ieq`），字段视图相同即意图等价（`IPRelate.field_ieq`）；解释读取了视图丢掉的部分时不成立（`IPRelate.field_not_factor`） |

SD 层（`theories/IPBridge.v`）：三级字段等价是三个观察者。原始精化规范化（`IPBridge.raw_finer`），规范化在 I 经 `fnorm` 分解时精化字段语义（`IPBridge.norm_sem_finer`）。对 SD167 的 `Itrim`、`Ilower`，两个方向的精化都不成立（`IPBridge.norm_sem_incomparable`），并且每个方向都有一个单对转换对其中一个观察者保持而对另一个不保持（`IPBridge.norm_sem_ip_split`）。所以 SD 的「规范化与字段语义互不蕴含」就是 IP08 中精化逆命题失败的一个实例。

## 8. `CommitSemIntegrity` 是否是 IP 的实例

设一个配置（源跳 `H0`、最后一跳 `Hn`、来源映射 `s`、源内容 `c0`、最终提交 `cf`）。定义：

- `IPBridge.LinkT`：配置诱导的转换，源内容 a 与最终提交 c 相关，当且仅当存在最后一跳的读方报文 p、它的归属写方 j、来源 i 使 `c0 i = Some a`、`cf p = Some c`；
- `IPBridge.Boundary`：平凡策略下的 `CommitSemIntegrity`，即每个最终提交有唯一来源、两边内容都存在。

结论：

1. **分解**（`IPBridge.csi_decompose`）：`CommitSemIntegrity Pol` ⇔ `Boundary` ∧ `LinkT` 的每一对都在 `Pol` 中。（唯一性保证每个最终提交恰有一个链接，所以「存在一个链接满足 Pol」与「所有链接满足 Pol」一致。）
2. **`Preserve k`**（`IPBridge.csi_preserve_exact`）：内容部分恰是 `IPExact sreq sreq (obs_preserve k) LinkT`，即规范解释下的精确意图保持。
3. **`EPol Dec k`**（`IPBridge.csi_epol_sound`）：内容部分恰是 `IPSound Dec sreq (obs_preserve k) LinkT`：源按解码解释，最终提交按自身解释，最终提交的意图都在源的意图之中。这是可靠性，不是精确保持：解码有歧义时，`EPol` 成立而精确保持不成立（`IPBridge.epol_not_exact`）。当每个源的解码两两 `Preserve k`-等价时二者一致（`IPBridge.epol_exact`、`IPBridge.csi_epol_exact`）。SD 实际用的 `Dec2`、`Dec3` 是函数（`SDAudit.dec2_unique`），所以在 SD 的端到端定理里内容部分是精确保持（`IPBridge.dec2_exact`、`IPBridge.dec3_exact`）。
4. **`RequestIntegrity`**（`IPBridge.ri_epol`）：= 结构部分（`Exclusive`、`E2EExclusive`、`Boundary`）∧ `LinkT` 的 IP 可靠性。
5. **边界部分不是 IP 性质**（`IPBridge.csi_not_relational`）：对 `LinkT` 的任何外延不变的性质 P，「`CommitSemIntegrity` ⇔ P(`LinkT`)」不对所有最后一跳成立。证明用两个 `LinkT` 都为空的配置：空跳满足 `Boundary`，`SDAudit` 的 `Hna`（无来源）不满足。IP 的三种保证都只约束转换中出现的对，对空关系总成立（`IPPreserve.ip_empty`），而 `Boundary` 是存在性与唯一性要求。
6. **任何策略都可以平凡地写成 IP 可靠性**（`IPBridge.csi_any_sound`）：把源直接用策略本身解释、观察者取最细即可。因此「是 IP 的实例」本身不说明什么；有内容的是第 2、3 条使用的解释（解码 `Dec`）与观察者（`Preserve k`）是独立有意义的对象，并且精确与可靠的区别由解码是否确定决定。
7. **SD 的严格包含反例**（`IPBridge.corruption_ip`）：`SDConsolidate.corruption_strict` 中，好提交与坏提交的 `Boundary` 都成立，好提交的 `LinkT` 精确保持意图，坏提交的不保持。

回答：`CommitSemIntegrity` **不是** IP 的实例。它恰好是「边界唯一性」与「IP 内容保持」的合取；后者对 `Preserve` 是精确保持，对 `EPol` 是可靠性保持（解码确定时为精确保持）；前者不能由任何只依赖转换关系的性质表达。

## 9. 退化情形的处理

| 情形 | 结论 | 处理 |
| --- | --- | --- |
| 解释为空的消息 | 所有无意义消息彼此等价，且包含于任何消息（`IPIntent.uninterp_ieq`、`IPIntent.uninterp_isub`） | 等价关系从不连接有意义与无意义的消息（`IPIntent.ieq_interp`）；`IPAccept` 要求 D 中的输入有意义 |
| 转换到无意义的输出 | 满足可靠性（`IPPreserve.sound_into_junk`）；两边都无意义时满足精确保持（`IPPreserve.exact_junk`） | 可靠性单独不能作为保持的结论；`IPAccept` 下不可能（`IPInstance.junk_sound_only`） |
| 输出「意味一切」 | 满足完备性（`IPPreserve.complete_into_all`） | 完备性单独不能作为保持的结论 |
| 转换拒绝 | 空关系与全拒绝部分函数满足三种保证（`IPPreserve.ip_empty`、`IPPreserve.ipp_reject_all`） | 区分「保持所接受的」（`IPExact`、`IPExactP`）与「接受并保持」（`IPAccept`）；后者在非空 D 上排除拒绝（`IPPreserve.ipaccept_rejects`、`IPPreserve.ipaccept_reject_all`、`IPPreserve.ipaccept_empty`） |
| 退化观察者 | `obs_total` 下等价只剩「同有意义或同无意义」（`IPRefine.total_ieq`），任何接受且不产生无意义输出的转换都「接受并保持」（`IPRefine.total_ipaccept`）；一个观察者使所有转换都精确，当且仅当它关联所有意图（`IPRefine.degenerate_iff`）；常函数的核就是这样的观察者（`IPRefine.ker_const_total`） | 结论必须写明观察者；比较观察者用 `Finer` |
| 非空性 | `IPAccept` 在非空 D 上给出实际相关的意图对（`IPPreserve.ipaccept_witness`） | 每个核心定义的成立与不成立实例见第 10 节 |

## 10. IP10：非空实例

`theories/IPInstance.v` 是一个与 HTTP 无关的小型跨协议模型：源消息 `nat × bool`（操作码与标志）表示自身；目标消息 `list nat` 由 `IPInstance.rd` 读取，`[m; 0]`、`[m; 1]` 是两种标志，`[m; 2]` 有歧义，其余无意义。

| 转换 | 结论 |
| --- | --- |
| `IPInstance.enc` | 接受一切并精确保持（`IPInstance.enc_accept`），与反向解码组合往返精确（`IPInstance.enc_roundtrip`，用 IP07） |
| `IPInstance.drop` | 只看操作码的观察者下精确，最细观察者下不精确（`IPInstance.drop_observer`） |
| `IPInstance.amb` | 完备不可靠（`IPInstance.amb_complete_not_sound`） |
| `IPInstance.junk` | 可靠不完备，在任何单点 D 上都不「接受并保持」（`IPInstance.junk_sound_only`） |
| `IPInstance.penc` | 保持所接受的；在标志为假的输入上接受并保持；在全部输入上不接受（`IPInstance.penc_reject`） |

`IPInstance.ip_nonvacuous` 汇总：`Interpretable`、`IEq`、`ISub`、`IPExactF`、`IPCompleteF`、`IPSoundF`、`IPAccept`、`Finer` 各自有成立与不成立的实例，都不是靠空转换或无意义消息得到的。其他非空实例：`IPIntent.ieq_nonvacuous`；SD 层的 `IPBridge.corruption_ip`、`IPBridge.trim_ip`、`IPBridge.const_not_ip`。

## 11. 假设审计

- 没有公理、`Admitted`、`Parameter`；没有经典逻辑、函数外延、命题外延（`scripts/check-ip.sh`）。
- 抽象定理的前提都写在陈述中。需要额外条件的定理及其条件：`IPCompose.ipaccept_comp`（值域）、`IPCompose.ip_exact_comp_agree`（中间读法一致）、`IPRefine.meet_ieq_unamb`（无歧义）、`IPRelate.normeq_ieq`（`NormInv`）、`IPRelate.ieq_normeq`（`Canonical`）、`IPRelate.factor_ieq`（`Factors`）、`IPBridge.epol_exact` 与 `IPBridge.csi_epol_exact`（解码确定到 `Preserve k`）。每个条件都有说明它不能省去的反例。
- 观察者被定义为等价关系（`Observer` 记录带自反、对称、传递的证明）。单调性用到细观察者的自反与粗观察者的传递；`IEq` 的等价关系三性质不依赖观察者的性质。
- 桥接文件只做导入和陈述，SD 中的定义与证明未改动；`IPBridge.obs_sem` 等需要的等价性质是新证明的引理。
- 桥接定理里的 `Boundary`、`LinkT` 是新定义的组合，不是对 SD 定义的修改；`Boundary` 就是 `CommitSemIntegrity` 取平凡策略。

## 12. 限制

- 意图空间与解释是参数。理论不说明某个具体协议的「发送者意图」应该是什么；选定解释是外部的建模决定，IP 只说明在这个选择下什么被保持。
- 观察者是意图上的等价关系；不能表达不对称的观察（例如「输出可以比输入更具体」的偏序观察）。不对称的需求目前只能用 `ISub` 表达。
- 转换是静态的消息关系，没有状态、连接、时间或多条消息之间的交互（如一条消息被拆成两条、两条被合并）；这些在 SD 的边界部分中出现，正好是 IP 不能表达的部分（第 8 节第 5 条）。
- 本阶段没有把 IP 应用到具体的 H2→H1、H3→H1 翻译上；与 SD 的连接只到 `CommitSemIntegrity`、`EPol`、`Preserve` 这一层。
- 结论限定于形式化模型及其明确假设；不涉及任何真实软件。

## 13. IP-II 的开放问题

1. 具体的协议转换：在 H2→H1、H3→H1 的翻译模型上定义解释（伪首部、字段、正文），证明或否定 IP，区分可靠性与精确保持。
2. 多消息转换：一条消息对多条、多条对一条时的意图保持，以及它与 SD 边界部分的关系；能否把 `Boundary` 写成一种「数量意图」的保持。
3. 偏序观察者：允许授权改写（SD156 的 `HopSpec.auth`）的不对称保持概念，与 `Conforms` 的关系。
4. 解释的分歧：两个组件对同一中间消息的不同解释（IP07 的一致条件）与读方分歧、走私的形式关系。
5. 观察者的组合：在非确定解释下，从逐字段的保持恢复整体保持需要的最弱条件（IP08 给出无歧义是充分的）。
