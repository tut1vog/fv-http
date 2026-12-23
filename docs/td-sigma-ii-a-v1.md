# TD-Σ-II-A：异构理论族的第一个原型

本文是 TD-Σ 第二阶段第一轮 TD-Σ-II-A 的研究报告，对应任务 TDS11–TDS20，以及两次交叉评审的整改 TDS-F01–TDS-F05（TD-Σ-I）与 TDS-F06–TDS-F10（TD-Σ-II-A）。定理在 `theories/TSFamily.v`（与协议无关）与 `theories/TSProto.v`（D1 上的原型），全部不含公理。登记在 `evidence/td-sigma/ii-a.json`，由 `scripts/check-td-sigma.py` 检查（`make check-td-sigma`）。

本轮没有修改 TD-α v1.0 与 JDC 1.2，没有接触 EB 封存材料，没有重新计算 EV/EVAL 的历史结果，也没有按历史类别或预期答案设计适用关系。LR-III-B 的 `LRHet` 在本轮期间尚未合入，本轮的定理不依赖它（它后来随 #567 合入，第 12 节的外部工具已改记为 MERGED）。

## 0. 结论

1. **局部理论有了最低的数学接口，异构的子理论可以合法地共同存在。** 一个局部理论由研究域、自己的观察和它所说的话组成。所说的话是关系，不是函数：理论可以不回答，判定也不必可计算（TDS11）。带标签的不交并按标签调用原理论，原有判定不增也不减（命题 Σ-A，TDS12）。
2. **局部保守不推出整体保守（命题 Σ-B）。** 在固定的公共语义、固定的适用关系（AppDom）与当前聚合方式下，扩展后的子理论都可靠时，增加子理论不会减少已有的确定回答（`TSFamily.sound_conservative`）。三个合成反例说明一般保证在什么情况下会失效：结论整体会变（无回答变为回答）；去掉可靠性后可能出现矛盾；改用「取第一个适用的理论」的选择方式，即使可靠扩展也会丢掉回答。反例不说明每个含不可靠子理论的扩展都会失败，也不说明其他聚合方式都会失败。矛盾的归因是 Conflict ⇒ ¬(AppDom ∧ AllSound)（`TSFamily.conflict_blame`），所以理论可靠性与适用关系要一起审查（TDS13）。
3. **D1 原型归约到 T1（命题 Σ-C 在这里成立）。** SM-D1、TS-SD、TS-T1、TS-TDB 组成的原型中，三个子理论都可靠，没有矛盾（TDS16）。对 Q-CROSS、Q-END 与来源三类问题，理论族的回答就是 T1 的回答（`TSProto.union_is_t1`）。三者在同一条执行上的积，区分的执行与 T1 完全相同（`TSProto.product_t1`）（TDS17）。三者保留的信息有差异：关系表严格少于 T1（`TDBeta.table_below_t1`）。但相对于 T1，联合观察没有增加信息；对这三类问题，T1 与 TD-β 的回答能力相同。因此 TD-β 是相对 T1 严格更粗、对这些任务仍然充分的公共抽象实例（`TSProto.tb_coarser`，CMP-06），本轮不声称它最小。SD 的载体能表达 Q-END，SD 的判定却不说。
4. **TD-α 的系统保证可以单向接到执行层。** TD-α v1.0 的保证推出系统的每条执行都合法、SD 安全且没有 Q-END（`TSProto.alpha_sd`）。合法性由保证推出，不是假设（`TSProto.alpha_legal`）。SO-03 已关闭。逆方向分项登记（BR-1 至 BR-4）：单独的 SD 安全推不出没有 Q-END（REFUTED）；系统的全部执行性质能否推出语言合同保证，本轮没有建立（OPEN，SO-19）（TDS18）。
5. **综合评价：组织价值已经得到，D1 上没有解释能力增益。** SO-11 列出的贡献中，统一接口、结论比较、冲突解释与增加子理论的成本四项已达到，证明复用部分达到，解释能力增益在 D1 原型上没有达到（TDS20）。要检验互补覆盖，下一步应把理论族扩到子理论的回答区域互不包含的地方（SO-17），或者在 D1 上加入 T1 的判定回答不了的任务（SO-18）。

## 1. 交叉评审整改（TDS-F01–TDS-F10）

| 编号 | 整改 | 依据 |
|---|---|---|
| TDS-F01 | H4、H5 的统计改为：全部资产中没有 ESTABLISHED 项，适用这两层的资产全部为 OPEN；写明 independent_evaluations 为空的含义 | `docs/td-sigma-v1.md`、`evidence/td-sigma/evidence-levels.json` |
| TDS-F02 | TR-22 改为 NOT_COMPARABLE，登记关系类型的含义，与 jdc-contract/1.2 一致 | `evidence/td-sigma/relations.json`、`docs/jdc-contract-v1.md` |
| TDS-F03 | TR-17 与 SO-03 改用 TD-α v1.0 的正式保证链；本轮由 TDS18 证明单向桥接 | `TDAlphaEntry.decideAlpha_sound`、`TDAlphaReach.guarR_sound`、`JDCarrier.cross_sd`、`TSProto.alpha_sd` |
| TDS-F04 | H5 须指明与对象、版本、任务相符的独立评价登记；LV-3、LV-4 同时检查历史类别；增加回归测试 | `scripts/check-td-sigma.py`、`scripts/test_check_td_sigma.py` |
| TDS-F05 | H2 作为 H3、H4 的必要前提登记为 LV-7，只适用于完整局部理论与语义模块；LV-2 只检查评分 | `evidence/td-sigma/evidence-levels.json`、`scripts/check-td-sigma.py` |
| TDS-F06 | 保守扩展的表述收窄：反例只说明去掉某一前提后一般保证会失效，不说明每个含不可靠子理论的扩展或每种其他聚合都会失败；冲突归因改为 Conflict ⇒ ¬(AppDom ∧ AllSound)，同时审查可靠性与适用关系 | `TSFamily.conflict_blame`、`TSFamily.sound_conservative` |
| TDS-F07 | TD-α 逆方向分四项登记（bridge）：两项 PROVED，单独 SD 安全推出无 Q-END 为 REFUTED，完整执行性质推出语言合同保证为 OPEN（SO-19）；TR-17 的旧描述已清理 | `TSProto.alpha_legal`、`TSProto.alpha_sd`、`JDCarrier.sd_verdict_not_end` |
| TDS-F08 | 区分三件事：信息严格包含（关系表严格少于 T1）、联合信息无增益（积等于 T1）、指定任务回答等价；登记 TD-β 为相对 T1 严格更粗、对三类问题仍充分的公共抽象实例，不声称最小 | `TSProto.tb_coarser`、`TSProto.product_t1`、`TDBeta.table_below_t1` |
| TDS-F09 | 删除由 Prop 推出不可计算的表述：D1 上 SD 的回答可由 cross_sd 与 qcrossb_spec 从合法执行算出；只给一般 SD 载体时的有效判定另行研究 | `JDCarrier.cross_sd`、`JDDomain.qcrossb_spec`、`TSProto.sd_qc_complete` |
| TDS-F10 | 检查器：比较项须齐全且各引用定理、编号不重复；矩阵格唯一；引用可写嵌套模块名（模块.子模块.名字），顶层名不接受嵌在子模块里的声明 | `scripts/check-td-sigma.py`、`scripts/test_check_td_sigma.py` |

TDS-F01–F05 修改了 TD-Σ-I 报告与登记，见 [td-sigma-v1.md](td-sigma-v1.md) 第 12 节；TDS-F06–F10 修改了本报告、TSFamily、TSProto、登记与检查脚本。

## 2. 局部理论的最低接口（TDS11）

`TSFamily.theory` 是一个记录，有四个字段：研究域 `dom`、观察空间 `O`、观察 `alpha : X → O`，以及所说的话 `says q o b`，意思是「在观察 o 上，问题 q 的答案是 b」。这里的 X 是公共对象，Q 是共同问题，`Truth` 给出它们的意义。

- **所说的话是关系，不是函数。** 理论可以什么都不说（`Answers` 不成立）。判定也不要求写成布尔函数：SD 的判定写成载体上的命题，同样可以放进这个接口。写成命题不等于不可计算。在 D1 上，SD 的回答可以经 `JDCarrier.cross_sd` 与 `JDDomain.qcrossb_spec` 从合法执行算出；只给一般 SD 载体时能否有效判定，是另一个问题。
- **可靠与完整分开。** `Sound` 指在研究域上所说的都为真。`Complete` 指在研究域上总有回答。
- **P_i 只通过它给出的观察使用。** TD-Σ-I 登记中的载体 P_i（`carrier`）没有单独的数学角色；接口里只有它给出的观察 O_i（`alpha`）。这一点与 LR-III-B 的用语一致。

## 3. 带标签的不交并（TDS12，命题 Σ-A）

`Sig` 是各观察空间的带标签不交并，`emb i` 是第 i 个自然嵌入。

- `emb_label`、`emb_apart`：标签区分理论，不同理论的观察嵌入后互不相同。
- `emb_inj`：标签相等可判定时，每个嵌入都是单射。
- `says_emb`（Σ-A）：嵌入后的观察上，不交并所说的就是原理论所说的，不多也不少。
- `sound_emb`：因此局部可靠性原样保留。

不交并不新增任何回答。它的作用是让不同类型的观察共同存在，并按标签调用原有判定。

## 4. 保守扩展（TDS13，命题 Σ-B）

`Conservative l l'` 指理论列表 l 的每个确定回答都仍是 l' 的确定回答。

- `sound_conservative`：若 l ⊆ l'，适用关系满足 AppDom，且 l' 的子理论都可靠，扩展就是保守的。这是在固定公共语义、固定适用关系与当前聚合方式下的结论。证明依赖两点：矛盾单独登记，以及满足 AppDom 的可靠理论之间不会产生矛盾。
- `conflict_blame`：矛盾推出 ¬(AppDom ∧ AllSound)。即使每个理论在自己的研究域中都可靠，适用关系把理论用到研究域之外时，仍然可能出现矛盾。所以矛盾不能直接归咎于某个子理论。
- 局部保持与整体保持的区别，由三个纯合成反例给出（`TSFamily.Synthetic`）：
  - `TSFamily.Synthetic.cons_changes`：两个子理论都可靠，扩展前没有回答，扩展后有了回答。确定回答得到保持，但整体结论不是不变量。
  - `TSFamily.Synthetic.unsound_breaks`：加入一个不可靠的子理论，原来的回答变成矛盾。所以去掉可靠性后，一般保证会失效。这并不说明每个含不可靠子理论的扩展都会破坏保守性；例如，不可靠理论若只在旧理论不回答的地方出错，旧回答仍然保持。
  - `TSFamily.Synthetic.first_breaks`：改用「第一个适用的理论回答」这种选择方式。加入一个可靠但不回答的子理论后，原来的回答消失了，而每个子理论的局部判定都没有改变。所以聚合方式也是前提的一部分，按顺序选择会破坏整体保守。这并不说明其他聚合方式都会失败。

## 5. 适用关系（TDS14）

`app : I → X → bool` 是可判定的关系，不是函数：一个对象可以有几个适用的理论，也可以没有。结果分四种（与 LR 的 LE-13 一致）：

- `NotApplicable`：没有理论适用。
- `NoAnswer`：有理论适用，但都不回答。
- `Answer`：唯一的回答。
- `Conflict`：矛盾。

`sound_answer` 与 `sound_no_conflict`：适用的理论都可靠时，回答为真，且没有矛盾。`says_perm`：结果只依赖理论的集合，与顺序无关。`blind_same`：只由声明的事实计算的适用关系，会给事实相同的两个对象同样的理论，不论它们的答案是什么。这是适用关系「看不到答案」的数学形式。原型的适用关系是「每条合法执行都适用」，它的独立依据只是 D1 的定义。

## 6. 原型（TDS15）

公共载体是 SM-D1：D1 的合法执行（`TSProto.lexec`）。问题有三类：Q-CROSS、Q-END，以及来源，即读方第 k 条报文是否取了写方第 j 条报文的字节（`TDBeta.origin`）。

| 资产 | Rocq | 观察 | 所说的话 |
|---|---|---|---|
| TS-SD | `TSProto.sdT` | SD v1.0 载体 sd_hop | SDsafe 的真假，只对 Q-CROSS |
| TS-T1 | `TSProto.t1T` | t1_obs：写方报文与读方的起点和报文终点 | t1_cross、t1_end，以及由关系表算出的来源 |
| TS-TDB | `TSProto.tbT` | 关系表 table | 由表读出两个目标与来源 |

系统级理论 TS-TDA 与 TS-T2 不放入同一种内部类型：TS-TDA 经第 9 节的桥接接到执行层，TS-T2 本轮没有连接。

## 7. 共同问题上的一致（TDS16）

`fam_sound`：三个子理论在每个问题上都可靠，适用域是 D1 的合法执行。由此 `fam_no_conflict` 给出没有矛盾，`fam_agree` 给出两者都回答时回答相同。SD 的可靠性来自 `JDCarrier.cross_sd`，T1 的来自 `JCLocal.t1_exact`，关系表的来自 `TDBeta.table_cross`、`table_end` 与 `table_origin`。

## 8. 单理论、不交并与积（TDS17，命题 Σ-C）

| 编号 | 比较 | 结果 | 依据 |
|---|---|---|---|
| CMP-01 | 联合信息：积 (sd_hop, t1_obs, table) 与 t1_obs 区分的执行相同，联合观察相对 T1 没有增加信息 | NO_INFORMATION_GAIN | `TSProto.product_t1`、`TSProto.sd_factor` |
| CMP-02 | 回答：理论族在每个问题上的回答就是 T1 的回答；SD 只回答 Q-CROSS | NO_ANSWER_GAIN | `TSProto.union_is_t1`、`TSProto.sd_silent` |
| CMP-03 | 表示：关系表只依赖位置的先后（换成任何保序的位置不变），T1 观察依赖位置本身；关系表不可续算 | REPRESENTATION_DIFFERENCE | `TDBeta.tab_order`、`TDBeta.table_not_ext` |
| CMP-04 | 判定与观察分离：SD 的载体能表达 Q-END，SD 的判定不说 | VERDICT_DIFFERENCE | `JDCarrier.end_hop`、`TSProto.sd_silent` |
| CMP-05 | 系统级与执行级：TD-α 的保证推出每条系统执行合法、SD 安全且没有 Q-END；逆方向按 bridge 分项登记 | ONE_WAY_BRIDGE | `TSProto.alpha_sd`、`TSProto.alpha_legal` |
| CMP-06 | 信息严格包含与任务等价：关系表严格少于 T1，却对三类问题仍可靠且完整；TD-β 是相对 T1 严格更粗、对这些任务充分的公共抽象实例（不声称最小） | STRICT_COARSER_SUFFICIENT | `TSProto.tb_coarser`、`TDBeta.table_below_t1` |

- **三件事要分开。** 第一是信息的严格包含：关系表严格少于 T1（`TDBeta.table_below_t1`）。第二是联合信息没有增益：在 D1 上，SD 的载体与关系表都是 T1 观察的函数（`sd_factor`、`tb_factor`），所以三者的积在同一条执行上区分的执行，与 T1 一个完全相同（`product_t1`）。第三是指定任务上的回答等价：对三类问题，T1 与关系表都可靠且完整。
- **TD-β 的严格归约价值。** 由此，关系表是相对 T1 严格更粗、对这三类问题仍然充分的观察（`tb_coarser`，CMP-06）。这是 TD-Σ-IV 可以直接继承的一个公共抽象实例。它是否最小，没有证明。
- **回答。** T1 与关系表在三类问题上都可靠且完整（`t1_complete`、`tb_complete`）。SD 只回答 Q-CROSS（`sd_qc_complete`、`sd_silent`）。理论族在每条合法执行、每个问题上的回答，恰好就是 T1 的回答（`union_is_t1`）。所以命题 Σ-C 在这里成立，取 T_k = T1。
- **还有哪些差别。** 除了信息量，三者在判定与表示上也不同。SD 的载体上有一个谓词恰好表达 Q-END（`JDCarrier.end_hop`），但 SD v1.0 的判定不说它。关系表只依赖位置的先后，换成任何保序的位置都不变（`TDBeta.tab_order`），但它不可续算（`TDBeta.table_not_ext`）。这些差别是否构成解释上的价值，取决于任务里有没有这些问题。本轮的三类问题里没有，所以登记为 SO-18。
- **不交并与积。** 原型的结论按执行聚合，每个对象上把所有适用理论的话放在一起看，保留了「同一条执行」这一身份。只保存各理论在系统上的结论集合会丢失关联（XT-2），本轮没有这样做。

## 9. TD-α 正式保证到执行性质（TDS18）

- `alpha_legal`：GuarR F W R 与 Sys W R e 推出 Legal e。写方满足语言（Lang 推出每条报文非空），读方在范围内（InScope 推出 Valid），再由 `JCComp.sys_legal` 得到。所以评审写出的条件 Legal(e) 是推出的，不是假设。
- `alpha_sd`：在同样的前提下，SDsafe(sd_hop e) 成立，且没有 Q-END。`entry_sd`：由 `decideAlpha` 返回 Guaranteed 得到同样的结论。`alpha_t1`：用 T1 的话说，就是两个目标都不发生。
- **逆方向分项登记。** 量词与前提不同的命题要分开：

| 编号 | 命题 | 状态 | 依据 |
|---|---|---|---|
| BR-1 | TD-α 保证推出系统的每条执行合法 | PROVED | `TSProto.alpha_legal` |
| BR-2 | TD-α 保证推出系统的每条执行 SD 安全且没有 Q-END | PROVED | `TSProto.alpha_sd`、`TSProto.entry_sd` |
| BR-3 | 单独的 SD 安全推出没有 Q-END | REFUTED | `JDCarrier.sd_verdict_not_end` |
| BR-4 | 系统的每条执行都合法、SD 安全且没有 Q-END，推出固定语言合同的保证 GuarR(L_α, W, R) | OPEN | SO-19 |

`JDCarrier.sd_verdict_not_end` 只说明单条执行上的 SD 安全推不出没有 Q-END（BR-3）。它不涉及 BR-4：BR-4 的量词在系统的全部执行上，前提是这些执行都合法、SD 安全且没有 Q-END，结论是固定语言合同的保证。BR-4 本轮没有证据，登记为 SO-19。这里不称两者等价。

## 10. 可恢复性矩阵（TDS19）

每一格分两项登记：子理论所说的话能否回答，以及它的观察能否决定答案。

| 资产 | QC（所说的话）| QC（观察） | QE（所说的话）| QE（观察） | QO（所说的话）| QO（观察） |
|---|---|---|---|---|---|---|
| TS-SD | ANSWERS | ANSWERS | NOT_ANSWERED | EXPRESSIBLE | NOT_ANSWERED | OPEN |
| TS-T1 | ANSWERS | ANSWERS | ANSWERS | ANSWERS | ANSWERS | ANSWERS |
| TS-TDB | ANSWERS | ANSWERS | ANSWERS | ANSWERS | ANSWERS | ANSWERS |
| SM-TDCTX | NOT_ANSWERED | ANSWERS | NOT_ANSWERED | ANSWERS | NOT_ANSWERED | NOT_RECOVERABLE |

ANSWERS：子理论所说的话回答该问题（可靠且完整）；EXPRESSIBLE：观察上有一个谓词恰好表达它，但子理论不说；NOT_ANSWERED：子理论不说，观察上是否可表达另行登记；NOT_RECOVERABLE：观察不决定它；OPEN：没有证明。SM-TDCTX（联合观察）不在理论族中，只作对照：它保留两个答案，但不决定来源（`TDBeta.joint_no_origin`）。SD 载体能否决定来源登记为 OPEN：载体是 T1 观察的函数，但反方向没有证明。

## 11. 综合评价（TDS20）

| 编号 | 贡献 | 状态 | 说明 |
|---|---|---|---|
| CT-1 | 统一接口 | ACHIEVED | 一个接口容纳三种观察与两种判定形式（命题与布尔），不要求共同内部类型 |
| CT-2 | 结论比较 | ACHIEVED | 共同问题上的回答可以比较，且一致 |
| CT-3 | 冲突解释 | ACHIEVED | 矛盾推出「适用关系把理论用到研究域之外，或有子理论不可靠」：Conflict ⇒ ¬(AppDom ∧ AllSound)；须同时审查理论可靠性与适用关系 |
| CT-4 | 增加子理论的成本 | ACHIEVED | 可靠且矛盾单列时，增加子理论不减少已有的确定回答；按顺序选择时不成立 |
| CT-5 | 新的证明复用 | PARTIAL | TD-α 的保证、cross_sd 与 sys_legal 接成执行级结论，Legal 不再是假设；这是已有定理的组合，没有新的推理规则 |
| CT-6 | 解释能力增益 | NOT_ACHIEVED | 在 D1 与这三个问题上，理论族可以归约到 T1：没有新增回答，也没有新增信息 |

- **信息损失。** 原型没有丢失任何子理论的信息。不交并保留各自的观察，积与 T1 区分相同。在这三类问题上，只保留 T1 就够了，而且更粗的关系表也够了（CMP-06）。但不建议删掉另外两个理论。SD 的判定与 TD-α 和其他链上结论相连（第 9 节），关系表有位置无关的表示，这两点在本轮的任务之外，能否算作解释价值，还要在 SO-18 中检验。
- **独立性。** 适用关系不看答案（`blind_same`，原型中对所有合法执行都适用）。子理论的标签来自协议与数学定义，没有用到历史类别。原型没有接触任何历史材料，所以 H3–H5 没有变化。
- **是否扩大理论族。** D1 原型：三个子理论在 D1 与 {Q-CROSS, Q-END, 来源} 上归约到 T1。这是成功的研究结果：差异在判定与表示，不在信息。下一步要检验互补覆盖，应把理论族扩到子理论的适用域互不包含的地方（TS-H2、TS-RESP、TS-BROWSER 在 D1 之外，SO-13），或者加入 D1 上不能由 T1 回答的任务（例如机制解释、可续算、组合）。不建议把 17 项理论一次并入。对应的后续义务是 SO-02、SO-06、SO-13、SO-17、SO-18。

## 12. 与 LR-III-B 的关系

| 编号 | 来源 | 名称 | 用途 | 状态 |
|---|---|---|---|---|
| XT-1 | LRHet（PR #567，用户评审通过，已合入 main） | `LRHet.covered_decides`、`LRHet.parts_complete`、`LRHet.ask_order`、`LRHet.ask_more` | 部分理论的互补覆盖：每个对象有某个可靠理论回答即可判定，不要求任何子理论完整。D1 原型中 T1 已完整，用不到；扩大理论族到 D1 之外时是主要工具 | MERGED |
| XT-2 | LRHet（PR #567，用户评审通过，已合入 main） | `LRHet.http_correlation`、`LRHet.each_joint_iff`、`LRHet.red_images`、`LRHet.tuple_exact` | 系统级的关联：只保存各理论的结论会丢失同一执行上同时成立的信息。原型的结论按执行聚合，保留了执行的身份 | MERGED |
| XT-3 | LRHet（PR #567，用户评审通过，已合入 main） | `LRHet.keeps_split`、`LRHet.lost_forever`、`LRHet.http_origin_lost`、`LRHet.keeps_trans` | 公共抽象：先列出须保留的问题；丢失的信息不能由后续抽象恢复。保留原始子理论，以后可以回到原始表示重新提取 | MERGED |
| XT-4 | LRHet（PR #567，用户评审通过，已合入 main） | `LRHet.EncodesPattern`、`LRHet.pattern_not_single`、`LRHet.realizable_iff` | 标签审计（单个标签与标签集合两种编码）与共同对象的实现性；标签检查通过不等于证据独立 | MERGED |

本轮的定理都不依赖这些名字。登记中它们只出现在 `external_tools` 里，检查脚本拒绝在其他地方引用它们。用户在 LR-III-B 评审中把 SO-16 裁决为「理论工具已交付，具体实例化仍开放」，登记状态为 TOOLS_DELIVERED。

## 13. 限制

- 原型只有一个研究域（D1）、三类问题和三个子理论。Σ-C 的正面结论不推出在其他研究域或其他任务上成立。
- 原型里理论族的结果在命题层面陈述，没有给出统一的判定算法。T1 与关系表的判定是布尔函数，SD 的回答在 D1 上可以经合法执行算出；只给一般 SD 载体时的有效判定没有研究。
- 不交并与保守扩展的结论是一般的，但只在合成例子与 D1 原型上实例化。其余 14 项完整局部理论的接口与适用关系没有写出（SO-01、SO-02 为 PARTIAL）。
- SD 载体能否决定来源没有证明（矩阵中的 OPEN）。
- 本轮没有历史解释能力的评价。原型的价值是数学上的，不是历史证据上的。

## 14. 检查

```
make check-td-sigma
python3 scripts/test_check_td_sigma.py
```

II-A 部分的检查：任务与整改齐全；比较项按编号齐全，每种结果至少出现一次，每项都引用 Rocq 定理；桥接各项的状态与依据一致，OPEN 须指向义务；命题与 ANSWERS、EXPRESSIBLE、NOT_RECOVERABLE 的格子须引用 Rocq 定理；原型的每个成员对每个问题恰有一个格子；引用可以写嵌套模块名（如 `TSFamily.Synthetic.first_breaks`），顶层名不接受嵌在子模块里的声明；未合入的外部定理只能出现在 `external_tools` 中；义务的状态与 `resolution` 一致，PROVED 须引用定理；本报告提到全部编号。
