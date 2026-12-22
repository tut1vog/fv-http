# TD-IV-A：TD-α 的数学定义（TD-F15–F20，TD41–TD50）

2026-12-22。本轮回答：**TD-α 能否从「一个报文序列、一个读方」上的合同，提升为关于组件全部行为的、证据与判定分层的正式定义？**

TD-α 仍是 TD 的内部概念，不登记为 T₃，不冻结，不进入历史评价。研究域 D1、目标 Q-CROSS 与 Q-END 不变。全部工作停留在抽象数学模型，没有真实组件的证明。新增 `theories/TDAlphaDef.v`，补充 `theories/TDLayer.v`、`theories/TDBeta.v`，都不含公理。登记见 [`evidence/td/alpha.json`](../evidence/td/alpha.json)。

标记同前：**[证明]**、**[观察]**、**[决策]**、**[未决]**。

## 0. 结论

1. **提升成立，但只到「组件全部可能输出」这一层，而且是有条件的。** 写方是一个报文序列的集合，读方是一族带状态的读方；两边各自对同一个语言满足合同，则系统的每条执行上两个目标都不发生（`TDAlphaDef.lift`）。[证明] 这些集合是否覆盖真实组件的全部行为，是组件语义的义务，本轮没有任何真实组件的证明。真实部署还要求第 2 节的四条环境假设。
2. **带状态的读方使合同变成充分而不必要。** 合同询问读方在每个「由语言报文组成的已读前缀」之后怎样做，包括它实际永远到不了的状态。一个读完一条就关闭的读方与该语言的每个写方都安全，却不满足合同（`TDAlphaDef.hreads_not_needed`）。[证明] 无状态读方仍然精确（`TDContract.contract_exact`）。
3. **证据与判定分开了。** 事实是命题；证据是它的证明、它的否定的证明，或者三种「没有」：未知、域外、未表示。判定只有在三项事实都有证明时给出「保证」（`TDAlphaDef.decide_sound`）。补全证据不会推翻保证；被否定或域外的一项让判定永远未决（`TDAlphaDef.decide_stable`、`TDAlphaDef.decide_final`）。合同被否定不说明系统不安全（`TDAlphaDef.refuted_safe_w`、`TDAlphaDef.refuted_safe_r`）。[证明]
4. **在一个语言之内，保证可以任意配对；跨两个语言不行。** 同一语言下被保证的写方与读方可以自由组合（`TDAlphaDef.guar_rect`），这就是证明复用。两个固定语言互不包含对方的保证（`TDAlphaDef.lang_tradeoff`）；各自被保证的组件，跨语言组合可以真的不安全（`TDAlphaDef.cross_lang_unsafe`）。[证明] 所以「统一语言」不是措辞，而是保证成立的前提。
5. **解释能力仍有限。** 未决时，执行层能区分读完、拒绝、提前关闭与分歧四种情形（`TDAlphaDef.explain`）。分歧位置给出 Q-END 与联合安全，但给不出 Q-CROSS（`TDAlphaDef.diverge_not_cross`）。它提供了两个答案之外的信息，却不是两个答案的严格精化。[证明] 这些额外信息是否满足历史解释要求，没有评价。

验收第 6 条要求如实记录失败：在统一语言下，TD-α 对抽象模型给出了非平凡的系统级保证；对真实组件，它能否给出任何保证，仍然未知。

## 1. 对 TD-III-A 的整改（TD-F15 至 TD-F20）

| 编号 | 改动 |
| --- | --- |
| TD-F15 | 保证分四层（第 3 节）；`td-iii-a-v1.md` 第 4 节「对这对组件的全部执行」改为「对给定的写方报文序列与读方」，并指向本文 |
| TD-F16 | 证据状态层五个值，与判定分开（第 5 节） |
| TD-F17 | NG-3 改为部分成立；四项主张分开陈述（第 7 节） |
| TD-F18 | 关系表的不可复合在同一串字节的三种切分上也成立（`TDBeta.no_compose_chain`）；「已研究的两种关系分别退化」不再写成「每一种」 |
| TD-F19 | 增加覆盖条件 `TDLayer.Covers`；没有它 `Computes` 可以空真（`TDLayer.computes_vacuous`）；覆盖之下不同描述给出同一结果（`TDLayer.computes_consistent`）；合成语言的覆盖 `TDLayer.dsl_covers`，填充字节的前提写进证据等级汇总 |
| TD-F20 | 「恰好取走这一条」改为「认定的报文终点恰好是这一条的终点」；消费终点只在继续读时由 Tight 约束。执行层的四种结局分开（第 6 节） |

## 2. 数学对象、研究域与环境（TD41）

| 对象 | 定义 | 说明 |
| --- | --- | --- |
| 报文语言 | `TDAlpha.RfcMsg`、`TDAlpha.GenMsg` | 只用这两个，事先固定（第 8 节） |
| 写方组件 | 报文序列的集合 W | 组件可能写出的全部序列 |
| 读方 | `TDAlphaDef.hdesc`：由已消费的字节与剩余字节决定下一步 | 比 `JCComp.rdesc` 宽；无状态读方是特例（`TDAlphaDef.stateless`） |
| 读方组件 | 读方的集合 R | 配置与选择的全部可能 |
| 系统 | `TDAlphaDef.Sys W R`：W 中任一写方与 R 中任一读方的执行 | 一条连接 |
| 研究域 | 读方每个状态都 Valid 且 Tight（`TDAlphaDef.InScope`）；写方报文非空（由语言保证） | D1 的子域 RD-2 |

`TDAlphaDef.fix_hist` 说明，读方在输入的第 p 个字节处收到的状态正是前 p 个字节。

**环境假设**（登记为 EA-1 至 EA-4）：

| 编号 | 假设 | 去掉之后 |
| --- | --- | --- |
| EA-1 | 一条连接，一写一读；读方收到的字节恰是写出的字节，次序不变 | 代理改写、丢失与重排不在模型中 |
| EA-2 | 读方一次看到全部剩余字节 | 需要前缀稳定性一类的证明，才能用到增量读取 |
| EA-3 | 读方的状态只是已消费的字节 | 依赖时间或其他连接的读方要另建模 |
| EA-4 | 读方的选择在一次执行中固定，R 列出全部可能 | 执行中改变选择的读方不在 R 中 |

## 3. 保证的四个层次（TD42，TD-F15）

| 层次 | 量词 | 状态 | 依据 |
| --- | --- | --- | --- |
| GL-1 | 一个报文序列，一个读方 | 证明 | `TDContract.contract_sound`、`TDAlphaDef.hsafe` |
| GL-2 | 满足合同的任意报文序列；读方族中任一读方 | 证明 | `TDContract.contract_exact`、`TDAlphaDef.lift` |
| GL-3 | 组件的全部可能输出 | **有条件** | `TDAlphaDef.lift`；条件是 W、R 覆盖组件的真实行为 |
| GL-4 | 真实部署的全部合法执行 | **未决** | 还需 EA-1 至 EA-4，以及部署的执行都落在 `Sys W R` 中 |

从 GL-2 到 GL-3，数学上没有新内容：`lift` 对任意集合成立。新增的是义务：说清 W 与 R 是什么，并证明它们覆盖了组件。这一步属于组件语义（IV 一类的工作），不属于 TD-α 本身。[决策]

## 4. 提升条件（TD43）

| 合同 | 定义 |
| --- | --- |
| 写方 | `TDAlphaDef.WritesAll M W`：W 中每个序列的每条报文都在 M 中 |
| 读方 | `TDAlphaDef.HReads M hr`：在任一由 M 的报文组成的已读前缀之后，在 M 的报文起点，后面也是 M 的报文时，读方要么拒绝，要么认定的报文终点恰好是这一条的终点 |
| 读方组件 | `TDAlphaDef.ReadsAll M R`：R 的每个成员满足上一行 |

| 定理 | 内容 |
| --- | --- |
| `TDAlphaDef.lift` | 语言非空、R 在域内、双方满足合同，则 `Sys W R` 的每条执行上两个目标都不发生 |
| `TDAlphaDef.lift_can` | 同一结论，写成 `JDSystem.Can` 的形式：系统不能产生任何一个目标 |
| `TDAlphaDef.hreads_stateless_iff` | 无状态读方上，`HReads` 就是原来的 `Reads` |
| `TDAlphaDef.hreads_not_needed` | 带状态时，`HReads` 不必要 |

最后一条的原因：合同按组件陈述，不知道对方会让读方到达哪些状态，只能询问所有可能的已读前缀。要让它精确，就得把「可达状态」放进合同，而可达性取决于读方自己与语言，不取决于对方。这是下一步可以研究的收紧，本轮登记为已知的不精确。[观察]

## 5. 事实、证据与判定（TD45、TD46，TD-F16）

三个事实：写方合同 `WritesAll M W`，读方合同 `ReadsAll M R`，域条件 `InScope R`。

每个事实的证据 `TDAlphaDef.evid` 取五种之一：

| 状态 | 含义 | 补全证据时 |
| --- | --- | --- |
| ESTABLISHED | 有证明 | 不变 |
| REFUTED | 有否定的证明。它否定的是合同，不是系统安全 | 不变 |
| UNKNOWN | 尚未检查或证据不足 | 可以补为任何状态 |
| OUT_OF_SCOPE | 读方不在域内 | 本版本内不变 |
| UNREPRESENTED | 还没有组件的描述，无法陈述事实 | 有了描述后可以补为任何状态 |

ESTABLISHED 与 REFUTED 携带证明，所以同一事实不可能同时有两者（`TDAlphaDef.evid_consistent`）。

判定 `TDAlphaDef.decide`：三项都 ESTABLISHED 时为「保证」，否则「未决」。

| 性质 | 定理 |
| --- | --- |
| 保证可靠 | `TDAlphaDef.decide_sound` |
| 补全证据不推翻保证 | `TDAlphaDef.decide_stable` |
| 有一项 REFUTED 或 OUT_OF_SCOPE，任何补全都未决 | `TDAlphaDef.decide_final` |
| 未决时总能列出原因：哪一项、什么状态 | `TDAlphaDef.reasons_nil` |
| 写方合同与读方合同都被否定，系统仍安全 | `TDAlphaDef.refuted_safe_w` |
| 只有读方合同被否定，系统仍安全 | `TDAlphaDef.refuted_safe_r` |

「补全」只指填入原来缺的证据。修订已有证据或修改理论属于 `jdc-contract/1.1` 第 7 节的其他三类，不受这些定理保护。

## 6. 未决时的解释输出与统一接口（TD48、TD49，TD-F20）

合同层的解释是 `reasons`：哪一项事实不是 ESTABLISHED，是哪种状态。它区分了证据不足、合同不成立与域外三种情形。

执行层给出一条执行时，`TDAlphaDef.explain` 沿写方的报文说明读方怎样读：

| 结局 | 含义 | 安全 | 读取完成情况 |
| --- | --- | --- | --- |
| Finished | 逐条读完，报文终点都一致 | 两个目标都不发生 | 全部读完 |
| Refused i | 在第 i 条拒绝 | 不发生 | 第 i 条起没有读完 |
| Closed i | 读完一条后关闭，第 i 条起没有读 | 不发生 | 第 i 条起没有读完 |
| Parted i n m | 第 i 条长 n，读方认定 m | Q-END 发生；Q-CROSS 另判 | — |

`Parted` 恰好就是 `TDAlpha.diverge` 的结果（`TDAlphaDef.explain_diverge`）。前三种在 TD-III-A 中都记为「没有分歧」，现在分开。

（TD-IV-B 修订，TD-F22）最后一列原名「服务」。`Finished` 只说明读方识别了每条报文且报文终点一致，不是正常服务；读取完成、系统非空与正常服务的区分见 docs/td-iv-b-v1.md 第 5 节。

**接口的分工。**

| | 合同层 | 执行层 |
| --- | --- | --- |
| 对象 | W、R 与它们的证据 | 一条执行 |
| 能给出 | 保证（全部执行），或未决及原因 | 这一条执行的结局；在 Tight 读方上 `Parted` 给出 Q-END；Q-CROSS 要额外的观察依据，没有时为未知（TD-IV-B 修订，见 docs/td-iv-b-v1.md 第 7 节） |
| 不能给出 | 不安全 | 对所有执行安全 |
| 关系 | 保证时，执行层永远不会看到 `Parted`（`TDAlphaDef.guaranteed_no_part`） | 写方合同已证而看到 `Parted`，就得到读方合同不成立的具体证据（`TDAlpha.blame_reader`） |

**保证不推出读取完成。** 拒绝一切的读方满足任何合同，执行层看到的是 `Refused 0`（`TDAlphaDef.refuse_all`）。所以 TD-α 的输出必须同时报告结局，不能只报告「保证」。[决策]

## 7. 解释能力的四项主张（TD-F17）

| 主张 | 状态 | 依据 |
| --- | --- | --- |
| 提供两个答案之外的信息 | 证明，限合成语言 | `TDAlpha.answers_no_place` |
| 严格精化两个答案 | **否**：分歧位置给出 Q-END（`TDAlphaDef.diverge_end`）与联合安全，给不出 Q-CROSS | `TDAlphaDef.diverge_not_cross` |
| 对两个固定语言成立 | 未证明：例子用的是合成语言 Counted | — |
| 在历史评价中有解释价值 | 未评价 | — |

要恢复两个答案，执行层须另用 T₁ 的观察或关系表；分歧位置是附加信息，不是替代。

## 8. 两个语言与 RFC 转写的对应（TD44）

两个语言都直接用项目的 RFC 关系 `Spec.Req` 定义，要求读完后没有剩余。

| 项 | RFC | RfcMsg | GenMsg |
| --- | --- | --- | --- |
| 许可选择 | RFC 9112、9110 中接收方的 MAY、SHOULD 与二选一，共 24 个决策点（[`traceability.md`](traceability.md)） | 包含 | 不包含 |
| 字段名与冒号之间的空白 | §5.1：服务器必须拒绝 | 排除 | 排除 |
| 请求前的空行 | §2.2：服务器应当忽略 | **空行算进这条报文**（`TDAlphaDef.rfc_empty_line`） | 不包含 |
| 单独的 LF | §2.2：可以当作行结束 | 包含 | 不包含（`TDAlphaDef.gen_strict`） |
| 分块编码 | §7.1 | 包含 | 包含（`TDAlphaDef.gen_chunked`） |
| 实现上限 | 413、414、431 | 不影响：按上限拒绝满足读方合同 | 同左 |
| 关闭连接 | §9.6 | 不限制；关闭后的报文不读 | 同左 |
| 范围之外 | 响应方向、HTTP/2、HTTP/3、代理改写 | 不包含 | 不包含 |

**适用限制。** 第一，转写本身的忠实性来自项目早期的 RFC 工作（`Main.spec_sound`、`Ambiguity.req_unique` 等）与差分测试，不是本轮核对的；本轮只核对两个语言用的是哪一部分。第二，「请求前的空行」一项值得注意：RfcMsg 把空行算作下一条报文的开头，而不是上一条的结尾。读方若把空行算进上一条，就不满足 RfcMsg 的合同。这不是转写的错误，而是这个语言的一个选择，以后核对真实读方时要记住。第三，两个语言之外不新增语言（验收第 2 条）。

## 9. 语言、合同强弱与保证范围（TD47）

| 定理 | 内容 |
| --- | --- |
| `TDAlphaDef.guar_mono` | 语言变大：写方合同变弱，读方合同变强 |
| `TDAlphaDef.gen_strict` | GenMsg 严格包含于 RfcMsg |
| `TDAlphaDef.guar_rect` | 同一语言下被保证的写方与读方可以任意配对 |
| `TDAlphaDef.lang_tradeoff` | 有 RfcMsg 保证而 GenMsg 不保证的组合，也有反过来的 |
| `TDAlphaDef.cross_lang_unsafe` | 一个写方满足 RfcMsg，一个读方满足 GenMsg，组合违反 Q-END |

第三条说的就是证明复用：每个组件证明一次，组合不再证明，但前提是双方用同一个语言。第五条说明这个前提不是形式要求：写方合同按 RfcMsg 证明、读方合同按 GenMsg 证明，两边各自都对，组合却可以不安全。[证明]

所以选择语言是真实的权衡：GenMsg 对读方要求低，适合严格的读方；RfcMsg 对写方要求低，适合宽松的写方。每一次合同组合推理必须具有兼容的共同语言依据：写方与读方的合同要按同一个语言成立。（TD-IV-B 修订，TD-F26；原文为「一个系统只能选一个」，固定语言族上的联合判定见 docs/td-iv-b-v1.md 第 2 节。）

## 10. 按契约的完整性审查（TD50）

按 `jdc-contract/1.1` 填写的草案在 `evidence/td/concepts.json` 的 TD-α 一项，本轮更新了 C1、C3、NG-3 与定义闭包。

| 验收要求 | 对应 | 结论 |
| --- | --- | --- |
| 系统级量词完整 | 第 3、4 节：W、R 是集合，GL-3、GL-4 单列为有条件与未决 | 满足 |
| 语言独立 | 第 8 节：只用两个固定语言 | 满足 |
| 证据语义明确 | 第 5 节：事实、证据、判定分开；执行事实在第 6 节 | 满足 |
| 解释能力独立审查 | 第 7 节四项分列 | 满足；结论是部分 |
| 实现独立 | 全部是抽象模型 | 满足 |
| 允许失败 | 第 0 节最后一段；第 4 节的不精确 | 已记录 |

**下一阶段应先做的两件事。** 一，把「可达状态」放进读方合同，使带状态的读方也精确（第 4 节）。二，选一个已有独立语义的真实读方（例如 [`iv-v8.md`](iv-v8.md) 的 nginx 语义，带其适用条件），判断它在两个语言上的证据状态，即使结果是 REFUTED 或 UNREPRESENTED。第二件事决定 TD-α 对真实系统是否有用。[决策]

## 11. 局限

- 没有任何真实组件的 W、R 或合同证明。
- 一写一读、一条连接、一次看到全部剩余字节（EA-1 至 EA-4）。
- 带状态读方的合同不精确（`TDAlphaDef.hreads_not_needed`）。
- `TDAlphaDef.diverge_not_cross`、`TDAlphaDef.refuted_safe_w` 用合成语言；`TDAlphaDef.lang_tradeoff`、`TDAlphaDef.cross_lang_unsafe` 用一个人为构造的严格读方。
- 没有评价任何历史材料。

## 12. 检查

`make check-td` 核对登记、引用、四个保证层次、五个证据状态与 RFC 对应表；`make check-td-measure` 展开 TD-α 新根的定义闭包，核对它只落在登记的模块中且不含目标。
