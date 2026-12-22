# TD-IV-C：可达历史、解释充分性与组件对应（TD-F28–F33，TD61–TD70）

本轮按 TD-IV-B 交叉评审（以 PR 549、合并提交 f707034 为基线）实施 TD-F28 至 TD-F33、JDC-R1-F07 与 TD61 至 TD70。不增加语言，不冻结 TD-α，不修改 JDC 契约，不进入历史评价，不宣布 TD-α 优于任何现有理论。

定理在 `theories/TDAlphaEntry.v`（TD-F30 至 TD-F32）与 `theories/TDAlphaReach.v`（TD61 至 TD67、TD-F33），全部不含公理。登记在 `evidence/td/alpha.json`（`fix_mapping`、`claims_status`、`reach_levels`、`explanation_matrix`、`iv_obligations`）与 `evidence/td/concepts.json`。标注：[证明] 有 Rocq 定理；[检查] 由脚本检查；[决策] 是定义上的选择；[论证] 是没有形式化的说理。

## 0. 结论

1. TD-α 有了固定语言族的专用判定入口 `TDAlphaEntry.decideAlpha`：五项证据按语言命名；入口自动沿 GenMsg ⊆ RfcMsg 推导缺少的确立证据，并报告原始证据、推导证据及来源、逐语言结果与联合结果。保证恰是三种合法的证据组合（`TDAlphaEntry.decideAlpha_iff`），推出 L_alpha 上的统一保证（`TDAlphaEntry.decideAlpha_guar`）。[证明]
2. 可达历史合同 `TDAlphaReach.HReadsR` 只在读方自己运行可达的位置上提要求。对 Valid、Tight 的有状态读方与 `Lang M`，它**恰好**等价于与 M 的全部写方组合都安全（`TDAlphaReach.reach_exact`），严格弱于全历史合同（`TDAlphaReach.reach_strict`）。可达性只由读方自己的步骤定义，不经过目标。[证明]
3. 四种可达性中，语言级与环境级有直接的跨写方复用依据；写方级与执行级不再自动获得同样的复用保证，更一般的替换与复用能力没有建立（TD-V 修订，TD-F38）。写方级恰是系统安全（`TDAlphaReach.reach_writer`），执行级恰是一条执行的安全（`TDAlphaReach.reach_exec`），都已不是组件合同。这是 JDC-R1-F07 要求的能力权衡。[证明]
4. 四种结局中，Finished 与「是否 Parted」可由执行记录恢复，Parted 的完整元组没有证明可以恢复（TD-V 修订，TD-F37）；Refused 与 Closed 只恢复位置，不恢复种类（`TDAlphaReach.finished_record`、`TDAlphaReach.stop_position`、`TDAlphaMulti.same_record`）。T₁ 的观察与 TD-β 的关系表同样分不出拒绝与关闭（`TDAlphaReach.t1_same`）：TD-α 能区分，只是因为它的解释另外用了组件描述。[证明]
5. 有状态读方的条件归责成立：一方合同已确立时，分歧否定另一方的合同（`TDAlphaReach.blame_reader_reach`、`TDAlphaReach.blame_writer_reach`）；两方都没有依据时不归责。TD-F24 闭合。[证明]
6. 对照 IV-II-FINAL 的独立语义，TD-α 的组件表示义务 15 项中，没有一项 PROVED：CONDITIONAL、UNKNOWN、UNREPRESENTED 各 5 项（第 7 节）。[检查]

## 1. 整改（TD-F28 至 TD-F33）

| 编号 | 问题 | 处理 |
| --- | --- | --- |
| TD-F28 | 弱排中律的结论被扩大 | 下表分条登记；td-iv-b-v1.md 第 0、6 节、CS-10、CS-11、`concepts.json` 的 complexity.域识别都已改 |
| TD-F29 | 无法表示被说成终局 | td-iv-b-v1.md 第 2 节改正；`TDAlphaEntry.one_refuted`：单个语言被否定时，另一语言仍给出保证 |
| TD-F30 | 固定语言族没有被入口强制 | `TDAlphaEntry.AlphaEvidence`：恰好五项，按语言命名；`decideAlpha`、`reportAlpha` 的输出按语言命名，不依赖输入顺序 |
| TD-F31 | 证据转换与联合判定没有闭环 | 采用评审建议的第一种语义：入口自动推导。`TDAlphaEntry.derived_needed`：只看原始记录两个语言都未决，入口推导后保证 |
| TD-F32 | 保持确立与证据补全混用 | `TDAlphaEntry.ACompletes` 是逐项的严格补全（`TDAlphaDef.Completes`）；`TDAlphaEntry.completes_preserve` 证明它推出保持确立，后者仍是 `TDAlphaMulti.decideF_stable` 的较弱条件 |
| TD-F33 | 非退化性与解释登记不够精确 | 第 5 节的四层；`concepts.json` C2 改为「读方认定的报文长度」 |

**TD-F28 的分条登记。**

| 命题 | 状态 |
| --- | --- |
| 对任意写方集合在逻辑上可判定共同语言是否存在，推出弱排中律 | PROVED（`TDAlphaMulti.guarF_dec_wlem`） |
| 弱排中律推出上述逻辑可判定性 | 没有证明 |
| 存在统一的可执行判定算法 | 没有证明 |
| 不存在统一的可执行判定算法 | 没有证明 |
| 有限编码组件类上的可判定性 | OPEN |
| WritesAll、ReadsAll、InScope 各自不可判定 | 没有证明 |

`guarF_dec_wlem` 是构造逻辑中的限制性定理，不能当作计算不可判定性定理使用。证据聚合函数总会终止（CS-20），与上表无关。[决策]

**TD-F29 的分类。** 在 `TDAlphaDef.Completes` 下：ESTABLISHED 保持确立；REFUTED 终局；OUT_OF_SCOPE 在本版本内终局；UNKNOWN 与 UNREPRESENTED 都可补全。`TDAlphaEntry.decideAlpha_final` 只针对公共的范围证据：它终局时永远未决。单个语言的合同被否定，只终结那一项。[证明]

**TD-F31 的三层输出。** `reportAlpha` 给出 `raw`（五项原始状态）、`derived`（GenMsg 读方与 RfcMsg 写方的推导状态及来源 Raw、Derived、Missing）、`by_gen`、`by_rfc`、`joint`。入口只推导确立：写方的 GenMsg 推到 RfcMsg，读方的 RfcMsg 推到 GenMsg（`TDAlphaDef.guar_mono`）。否定、域外与无法表示不跨语言推导，各项保留自己的原始状态。[决策]

**TD-F32：Out 与 Unrep 在 `TDAlphaMulti` 的转换中原样继承的依据。** 无法表示说的是组件还没有合法表示，与语言无关；域外说的是组件不满足候选的域条件（读方 Valid、Tight），也与语言无关。所以两者在换语言时不变。新入口不做这种继承，只推导确立。[论证]

## 2. 可达历史（TD61）

`TDAlphaReach.Visits hr s p`：读方 hr 在输入 s 上从 0 开始自己读，每一步不关闭并取走 c 个字节，到第 p 个字节时将要再读一步。它只由读方自己的步骤归纳定义，不含写方、报文边界，也不含目标；评审提出的「可达性不能通过目标安全谓词定义」由此满足。`TDAlphaReach.visits_det`：Valid 时可达位置构成一条链。[证明]

## 3. 可达历史合同（TD62、TD63）

`HReadsR M hr`：对 M 的报文 hs、x、ts，若读方能到达 hs 之后的位置，则在那里要么拒绝，要么认定的报文终点恰是 x 的终点。

| 定理 | 结论 | 前提 |
| --- | --- | --- |
| `TDAlphaReach.reach_exact` | HReadsR M hr ⇔ 对每个 Writes M w，hsys w hr 上 Q-CROSS 与 Q-END 都不发生 | Lang M；hr 的每个状态 Valid、Tight |
| `TDAlphaReach.hreads_reach`、`TDAlphaReach.reach_strict` | 全历史合同推出可达历史合同，反之不成立 | 反例在 Counted 上 |
| `TDAlphaReach.reach_stateless` | 无状态读方上等于 `TDContract.Reads` | Lang M，Valid，Tight |

所以评审要求审查的命题 ReachReads(M, r) ⇔ ∀w∈M*, Safe(w, r) 成立，前提是 Lang M（报文非空）、读方每个状态 Valid 与 Tight，关闭语义按 `TDAlphaDef.hsys`：关闭之后读方不再读，不提要求。`TDAlphaReach.reach_on_exact` 把 M* 换成任意的报文序列集合 P，只要 P 中每个序列 WOk，同样恰好等价于 P 上的安全。[证明]

**与已有理论的对照（来自 LR 线程的归类，未机械化）。** HReadsR 对应假设-保证合同 (A, G) 的饱和形式：A 是输入由 M* 组成，G 是第一处报文起点的正确切分；Visits 把义务限制在读方可达的状态上，与「在可达状态上陈述不变式」同一思路，M* 作为写方全体相当于最一般环境。归纳结构与 Abadi–Lamport 的组合规则相似，但这里没有循环依赖。`reach_on_exact` 说明精确性来自「环境集合加可达性」，与语言结构无关，所以新意不宜放在精确性本身。[论证]

## 4. 四种可达性与证明复用（TD64，JDC-R1-F07）

`ReachOn P hr` 是对报文序列集合 P 的同一要求。登记在 `reach_levels`。

| 可达性 | 对象 | 等价于 | 复用 | 定理 |
| --- | --- | --- | --- | --- |
| 语言级 | M* | 与 M 的全部写方组合都安全 | 每个读方证明一次 | `TDAlphaReach.reach_lang`、`reach_exact` |
| 环境级 | 登记的 E ⊆ M* | 与 E 中写方组合都安全 | 语言级证明直接复用（`reach_env_reuse`）；E 要作为环境假设登记；可以接受语言级不接受的读方（`reach_env_strict`） | `TDAlphaReach.reach_on_exact` |
| 写方级 | 指定写方集合 W | 系统 (W, R) 安全 | 没有：已是组合级性质 | `TDAlphaReach.reach_writer` |
| 执行级 | 一条执行 | 这条执行安全 | 没有：退化为事后执行评价 | `TDAlphaReach.reach_exec` |

所以评审第一节第 3 点的表格有了数学回答：对所有语言内输入可达时保持组件独立性；对指定环境可达时，环境是要登记的假设；对指定写方可达时，等价于组合的安全；对具体执行可达时，等价于这条执行的安全。等价本身不排除其他形式的复用，例如行为集合之间另有包含证明时（TD-V 修订，TD-F38）。[证明]

## 5. 非退化的四层（TD-F33）

| 层 | 定义 | 定理 |
| --- | --- | --- |
| 存在合法执行 | `∃ e, Sys W R e` | `TDAlphaMulti.sys_inhabited`：等价于 W、R 都非空 |
| 至少一次非空完整读取 | `TDAlphaMulti.NonDeg` | `TDAlphaMulti.nondeg_example`；拒绝一切的读方不满足（`TDAlphaMulti.refuser_degenerate`） |
| 对指定正常语言的全部输入不拒绝、不分歧 | `TDAlphaReach.NoRefusalOrDivergence N W R`（TD-V 改名，TD-F36；原名 ReadsThrough）：R 的每个读方对 W 中每个 N 序列，结局是 Finished 或 Closed | `TDAlphaReach.rfc_through`：语法的宽松读方读通 RfcMsg；`TDAlphaReach.refuser_not_through` |
| 实际业务功能正确 | 不定义 | 域外 |

第三层允许 Closed：读方读完一条后自己关闭不是拒绝。它比第二层强在全称，但不推出第二层（全部输出都可以是关闭）。[决策]

## 6. 解释充分性（TD65 至 TD67）

**TD65 可恢复性。** 执行记录指 `sys w r`。

| 结局 | 从执行记录与报文条数 | 定理 |
| --- | --- | --- |
| Finished | 可以：没有 Q-END，且读方记录的读取次数等于报文条数 | `TDAlphaReach.finished_record` |
| Parted | 是否发生可以：恰是 Q-END；完整元组 (j, n, m) 的恢复没有证明（OPEN，CS-38） | `TDAlphaMulti.parted_record` |
| Refused j、Closed j | 位置 j 可以：等于读取次数；种类不可以 | `TDAlphaReach.stop_position`、`TDAlphaMulti.same_record` |

前提都是 WOk、Valid、Tight。拒绝与关闭的区分只能来自组件描述（读方的关闭标志与 None），不在执行记录中。[证明]

**TD66 条件归责。**

| 已确立 | 看到 Parted | 结论 | 定理 |
| --- | --- | --- | --- |
| 写方合同（WritesAll M W）与读方范围 | 是 | 读方的可达历史合同、全历史合同、读方族合同都被否定 | `TDAlphaReach.blame_reader_reach` |
| 读方可达历史合同与 Valid、Tight | 是 | 这条写方序列不在 M* 中 | `TDAlphaReach.blame_writer_reach` |
| 都没有 | 是 | 不归责：读方满足合同而分歧来自写方 | `TDAlphaReach.no_blame_without_writer` |

**TD67 比较矩阵。** 登记在 `explanation_matrix`。「输入」一栏说明各候选用了什么：TD-α 的解释用组件描述 r 与写方报文 w，T₁ 与 TD-β 只用一条执行。按评审要求，附加输入不算抽象本身的表达优势。

| 问题 | TD-α | T₁ | TD-β |
| --- | --- | --- | --- |
| Q-END | Tight 读方上由 Parted 恢复（输入 r、w） | 由观察判定（`JCLocal.t1_exact`） | 由关系表判定（`TDBeta.table_end`） |
| Q-CROSS | 解释给不出，要另有执行观察（`TDAlphaDef.diverge_not_cross`） | 由观察判定 | 由关系表判定（`TDBeta.table_cross`） |
| 第一处分歧 | 位置与两个长度（`TDAlphaDef.explain_diverge`，输入 r、w） | OPEN | OPEN |
| 报文来源 | 结局不决定来源（`TDAlphaReach.explain_not_origin`） | 由观察决定（`TDBeta.table_below_t1`、`TDBeta.table_origin`） | 由关系表决定 |
| 拒绝与关闭 | 只有用组件描述时区分 | 分不出（`TDAlphaReach.t1_same`） | 分不出 |
| 合同证据缺失原因 | `TDAlphaDef.reasons` | 不适用 | 不适用 |

不可恢复的部分：TD-α 的执行级结局恢复不了 Q-CROSS 与来源；三者的执行记录都恢复不了拒绝与关闭的区别。[证明]

## 7. 组件表示义务与 IV 证据（TD68、TD69）

对照 docs/iv-final.md（IV-II-FINAL，nginx 1.31.10 的独立单请求语义）。登记在 `iv_obligations`，状态只用 PROVED、CONDITIONAL、UNKNOWN、UNREPRESENTED。本轮只审查既有证明能支持什么，不扩大实施范围；HAProxy 的语义（IV-III-A）未合并，不使用。

| 编号 | 义务 | IV 的依据 | 状态 |
| --- | --- | --- | --- |
| IO-01 | 读方是函数 bytes → option (m, c, k) | `WRun` 是关系；运行的存在与确定未证明（N8u2） | UNREPRESENTED |
| IO-02 | 字节表示 | IV 用 list Z；`StreamOk` 限定是字节，没有转换引理 | UNKNOWN |
| IO-03 | 一条请求的报文终点 m | 被接受的请求给出剩余字节 | CONDITIONAL |
| IO-04 | 是否关闭 k | `KaRun` | CONDITIONAL |
| IO-05 | 第二条及以后的请求（有历史的读方） | 流水线不在独立语义内 | UNREPRESENTED |
| IO-06 | Valid | 没有对应定理 | UNKNOWN |
| IO-07 | Tight | 需要下一条请求的起点 | UNREPRESENTED |
| IO-08 | ReadsAll GenMsg | 独立语义上没有证明 | UNKNOWN |
| IO-09 | 写方合同 | 转发与响应不在范围内 | UNREPRESENTED |
| IO-10 | Refused 与 Closed 的区分 | `OUnknown` 中可能有拒绝（N8u3） | UNKNOWN |
| IO-11 | EA-1 | 连接模型不在独立语义内 | UNKNOWN |
| IO-12 | EA-2 | `contracts_refine`：Done 时每条以已读字节开头的流上有结局一致的 `WRun` | CONDITIONAL |
| IO-13 | EA-3 | 配置固定时成立 | CONDITIONAL |
| IO-14 | EA-4 | 配置改变结果；R 须按配置列出 | CONDITIONAL |
| IO-15 | InScope | 由 IO-06、IO-07 决定 | UNREPRESENTED |

合计：CONDITIONAL 5 项（IO-03、IO-04、IO-12、IO-13、IO-14），UNKNOWN 5 项（IO-02、IO-06、IO-08、IO-10、IO-11），UNREPRESENTED 5 项（IO-01、IO-05、IO-07、IO-09、IO-15）。

结论：现有实现证据只支持单请求的报文终点与关闭判定（有条件），以及 EA-2 到 EA-4（有条件）。TD-α 需要的读方函数、Tight、多请求与写方都没有表示。[检查]

## 8. 综合评审与冻结准备（TD70）

| 冻结前条件 | 状态 |
| --- | --- |
| 固定数学定义 | 满足：L_alpha、`GuarF`、`HReadsR` |
| 固定多语言判定接口 | 满足：`TDAlphaEntry.decideAlpha`、`reportAlpha`（TD-F30、TD-F31） |
| 可靠性证明 | 满足 |
| 已知不完备性明确 | 满足：`finite_langs_incomplete`、`alpha_incomplete` |
| 有状态合同精确性边界 | 满足：`reach_exact` 与四种可达性 |
| 解释信息来源明确 | 满足：第 6 节 |
| 实现对应义务明确 | 满足为「明确」，不满足为「成立」：第 7 节 15 项 |
| JDC 契约对齐 | 需要最终复核 |
| 历史评价 | 不作为数学冻结的前提 |

TD-α 的定位：一套共享组件证明、有严格系统保证、有已证明覆盖限制的系统级合同理论。在不能给出保证时，它能独立给出的解释是：哪一项证据缺失及其状态；执行中第一处分歧的位置与两个长度；有一方依据时的归责。它给不出 Q-CROSS、报文来源与拒绝和关闭的区别（后者只在用组件描述时）。这些是否足够，是冻结后独立评价的问题，不在本轮判断。[论证]

## 9. 新增的主张登记

`claims_status` 新增 CS-24 至 CS-32，并更新 CS-13、CS-15、CS-16。

| 编号 | 主张 | 状态 |
| --- | --- | --- |
| CS-24、CS-25 | 判定入口的可靠性与恰当性；严格补全下稳定与终局 | PROVED |
| CS-26、CS-27 | 可达历史合同的精确性；严格弱于全历史合同 | PROVED |
| CS-28 | 四种可达性 | PROVED |
| CS-29 | 四种结局的可恢复性 | PROVED |
| CS-30 | 有状态读方的条件归责 | PROVED |
| CS-31 | T₁ 与 TD-β 分不出拒绝与关闭 | PROVED |
| CS-32 | nginx 读方满足某一语言的读方合同 | OPEN，G-IMPL |

## 10. 局限

- 全部结论在 D1 的一写一读模型中；有限族不完整只在合成读方上证明。
- 可达历史合同的精确性要求读方每个状态 Valid、Tight；关闭后的行为不在要求中。
- 第一处分歧对 T₁ 与 TD-β 是否可恢复没有定理（OPEN）。
- 组件表示义务没有一项 PROVED；本轮没有证明任何真实组件满足 TD-α 的合同。

## 11. 检查

- `theories/TDAlphaEntry.v`、`theories/TDAlphaReach.v`：34 条主要定理 `Print Assumptions` 全部为 Closed under the global context。
- `make check-td`：新增 `reach_levels`、`explanation_matrix`、`iv_obligations` 三张登记表；整改编号到 TD-F33；TD61–TD70 的命名检查。
- `make check-td-measure`：TD-α 的闭包加上 `TDAlphaEntry`、`TDAlphaReach`，仍不含目标与判定。
