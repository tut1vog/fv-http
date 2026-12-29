# SD-2.0-VI 整改：以来源身份陈述的 HTTP/1.1 公开接口（SD2-F19 至 F27）

**状态：已验收（2026-12-29），`TRPublic.InStep` 为 HTTP/1.1 首选的安全证明接口；SD2-F29（第十二节）待评审。** `InStep` 不成立不等于失步。 本文承接 [`sd2-vi.md`](sd2-vi.md)。SD 2.0 保持候选；这里的接口也是候选，不是稳定基线。这里没有对任何真实软件下结论。

## 一、结论

1. **条件 `TRActual.InStep` 恰好等于“统一核心成立，并且来历已知”**（`TRPublic.public_is`）。原来反向结论所需的 `TRFound.Placed` 不再需要。剩下的执行条件只有一项：上行没有丢弃内容（`Straight_`）。
2. **响应边界改为比较实际作出的承诺。** 关闭定界的截断响应不再误报（`TRCommitEx.cut_fine`）。
3. **标准执行并不总满足响应边界一致。** 一个充分条件是：请求的分界符合 HF 的 `Framings`，且客户端没有丢弃内容（`TRStandard.ends_standard`）。去掉前一条就有可达反例（`TRBlindEx.blind_ends`）。
4. **`TRPublic` 是新的引用入口**，陈述中没有 `own`。`TRFace` 保留为旧接口。
5. **代理的来源声明是可信前提，连接上的执行规则不能代替它。** 把转发的响应声明为自产，在这套语义中发现不了（`TRTrust.unlabel_step`）。

## 二、响应边界：谁作出了承诺（F25）

生成的长度不是通信事实。`TRHop.Commits` 只根据到某一时刻为止实际写出的内容，确定服务端对一条响应承诺到哪里。

| 情形 | 承诺 | 构造子 |
| --- | --- | --- |
| 已写出一部分 | 这些属于这条响应 | `C_sent` |
| 能自定界，还没写完 | 后面还有 | `C_more` |
| 对服务端所答的方法自定界，已写完 | 到此完整 | `C_done` |
| 已写出的部分对该方法以关闭定界，服务端已关闭 | 到关闭处完整 | `C_shut` |

“能自定界”（`TRHop.Framed`）指存在某个请求方法，按它读这段八位组能自己确定终点。

`TRHop.Ends_` 随之修订：起点与是否最终响应必须相同；能自定界时终点必须相同；其他响应，客户端不得在已写出的内容之前结束。

| 执行 | 结论 | 依据 |
| --- | --- | --- |
| 关闭定界，生成 5 个八位组，写出 3 个后正常关闭 | 核心成立 | `TRCommitEx.cut_fine` |
| 声明长度 5，写出 3 个后关闭，客户端放弃 | 核心成立 | `TRCommitEx.short_left` |
| 声明长度 5，写出 3 个，客户端当作完整 | 核心不成立 | `TRCommitEx.short_claimed` |
| HEAD 按 GET 作答（原来的反例） | 核心仍不成立 | `TRCommitEx.head_still` |

第三行陈述的是给定的事件序列，不是说标准客户端会这样做。生成长度仍可以查到（`TRCommitEx.cut_generated`），只是不再作为承诺。

## 三、标准执行是否满足响应边界一致（F21）

**不总满足。** `TRStandard.ends_standard`：HF-X 单条连接的执行，若满足 `Framings` 且客户端没有丢弃内容，则 `Ends_` 成立。它不另外假定请求边界、响应归属或协议状态正确。

`TRBlindEx.blind_ends` 是一次可达执行，两端都符合 HF 的 Should 域：

- 服务端拒绝了一个 HEAD 请求，因为没有读到方法，按有正文的方式作答；客户端按 HEAD 读取，在头部之后停止。
- 请求边界、协议状态、响应次序都正确，客户端也没有丢弃内容，但响应终点不同，核心不成立。

所以响应边界一致必须是独立的必要条件，不能由标准性或其他各项推出。它已经包含在 `InStep` 中。这两个条件是充分条件；没有证明它们必要。

## 四、反向结论不再需要 `Placed`（F19、F22）

`Placed` 原有三部分，分别处理如下。

| 部分 | 处理 |
| --- | --- |
| 代理持有的其他请求不在同一位置 | 对满足 `TROnePlace.Moves` 的读取规则已证明（`TROnePlace.held_one`）；标准规则满足它（`TROnePlace.moves_std`） |
| 响应所交付的请求已被读到 | 不再要求：`InStep` 只检查写在已读到的请求位置上的响应 |
| 所依据的上行响应已对应某个请求 | 由 `Known` 表达 |

`Known` 不能去掉。`TRLinkedEx.idle_passed` 中，源站在空闲时自行发出 408，代理把它交给了客户端的请求。这条响应已知不答复任何请求，`Known` 与 `InStep` 都不成立；按 SD-2.0-X-B2 修订后的 `k_cross`，核心也不成立（修订前核心成立）。真正的来源未知，指执行中既没有它答复的请求，也没有“没有请求”这一事实；此时核心不报告矛盾（`TRCommon.unknown_free`），所以仍需要 `Known`。

一般情形是 `TRLinked.linked_or_stray`：被转交的上行响应，或能连到一个请求，或登记为没有请求的响应。因此事实提取不会漏掉第三种情形。

结论分三种，不能合并：

| 结论 | 条件 |
| --- | --- |
| 安全 | 核心成立且来历已知，即 `InStep` |
| 失步 | 核心不成立，即 `ActualDesync` |
| 没有矛盾，但来历缺失 | 核心成立而 `Known` 不成立 |

`Wrongly_filed`（响应所答的上行请求，是为别的客户端请求或为代理自己发出的）推出 `InStep` 不成立，也推出“核心与 `Known` 同时成立”不成立（`TRPublic.public_wrong`）。由它推出 `ActualDesync` 也不再需要 `Placed`，只要求每条连接都没有丢弃内容（`TRWrong.wrong_out`，SD-2.0-VII 补入）。

## 五、公开接口（F20、F27）

| 定理 | 内容 | 执行条件 |
| --- | --- | --- |
| `TRPublic.public_step` | `InStep` 的完整展开 | 无 |
| `TRPublic.public_is` | `InStep` 等价于核心与 `Known` | 上行没有丢弃内容 |
| `TRPublic.public_core` | `InStep` 推出没有事实失步 | 无 |
| `TRPublic.public_right` | 客户端读取的每条响应的端到端归属与来源 | `InStep`；下行没有丢弃内容 |
| `TRPublic.public_wrong` | 错误归属必被识别 | 每条连接都没有丢弃内容 |
| `TRPublic.public_stays` | 事实失步不可撤销 | 无 |
| `TRPublic.public_old` | 旧接口的结论何时可用 | `Secure`、`Agreed`、`Fresh` 同时成立 |

共同的基本前提：一条下游、任意多条上游 HTTP/1.1 连接，任意代理程序；上下行的请求读取规则满足 `QABound.Solid`，下行另满足 `TRStand.Stops` 与 `TROnePlace.Moves`；代理的来源声明属实（见第六节）。标准规则满足这些读取条件。

`public_right` 说明：客户端为请求 `i` 读取的每一段，都从一条响应的起点开始；能自定界时到它的终点，否则到已写出的全部内容；内容逐个八位组相同；所在位置就是客户端第 `i` 个请求；来源是下一节前三种之一。它不要求上行响应已经读完。

**旧接口单独的 `Secure` 不是安全结论。** 完整前提是 `Secure`、`Agreed`（每条连接响应边界一致且没有丢弃内容）、`Fresh`（`own` 与所用编号隔离，状态码不小于 100），以及上面的基本前提。

## 六、来源的可信边界（F23）

`TRTrust.Source_of` 把每条交付的响应归入五种之一；至多一种成立（`source_one`），至少一种成立以双重否定陈述（`source_all`）。

| 来源 | 含义 | 依据 |
| --- | --- | --- |
| `SelfMade` | 代理自产 | 代理声明 |
| `Substitute` | 代替某条上行响应的新表示 | 代理声明 |
| `AnswerTo` | 由答复某个请求的上行响应制成 | 执行记录 |
| `Unrooted` | 上行响应不答复任何请求 | 执行记录 |
| `Unclear` | 有请求，但查不到发出原因 | 执行记录 |

**“真正自产”与“使用了上行响应却声明为自产”，执行语义不能区分。** 任一执行都有一个对应的执行：所有连接上的事件完全相同，但代理程序允许任意自产，全部响应都声明为自产（`TRTrust.unlabel_run`、`TRTrust.unlabel_conns`）。只要各条连接本身正确，后者就满足 `InStep`（`TRTrust.unlabel_step`）。例如把响应还错的执行 `tale 1`，改用虚假声明后就被接受（`TRPublicEx.boast_stays`）。

这不表示后者安全。它说明 `InStep` 的保证止于声明属实之处，具体说是代理程序的 `g_own` 与 `g_instead`（`TRTrust.declared`）。如果程序不允许自产与替代，每条响应都一定来自某条上行响应（`TRTrust.honest`）。真实实现要引用这些结论，必须另行证明声明属实。

## 七、观察判定（F16 的补充）

`TRObserve` 增加了 `Invalid`：没有任何执行符合这一观察。它与 `Certified`、`Detected`、`Unsettled` 互斥（`TRObserve.invalid_apart`）。

**客户端丢弃过内容的执行登记为 OPEN（表达能力缺口）**，不算 `Unsettled`：没有证明它们不可区分。

## 八、固定的正反执行（F24）

| 执行 | 判定 | 依据 |
| --- | --- | --- |
| 还对的响应 `tale 0` | 安全 | `TRPublicEx.right_stays` |
| 未读完即转发，转对 `prompt` | 安全；旧接口不给出 `Secure` | `TRPublicEx.prompt_stays` |
| 未读完即转发，转错 `early` | 失步 | `TRPublicEx.early_stays` |
| 还错的响应 `tale 1` | 失步 | `TRPublicEx.crossed_stays` |
| 代理自己请求的响应交给客户端 `borrowed` | 失步；旧接口在 `own = 0` 时给出 `Secure` | `TRPublicEx.borrowed_stays` |
| 源站自行发出的 408 被转交 | 不是事实失步，也不满足 `InStep` | `TRPublicEx.idle_stays` |
| 四次响应终点执行与上文第三行的事件序列 | 两次成立，其余不成立 | `TRPublicEx.ends_stay` |
| 虚假声明自产 | 被接受：可信边界 | `TRPublicEx.boast_stays` |

## 九、统一核心各定理的范围（F26）

- `TRCommon.core_common` 只对应 `k_line` 一项，不是各项整体。
- `TRCommon.core_hops` 要求单条连接的事实不含制作关系。
- `k_life` 现在只表示同一事务在同一条线上的最终性。它是否应当跨流、跨连接，留给 SD-2.0-VII。

本次没有修改 `TRCommon.Core`。

## 十、三个问题

| 修改 | 可靠性 | 识别能力 | 证据效率 |
| --- | --- | --- | --- |
| 承诺取代生成长度 | 接受的结论仍由核心推出 | 消除 `cut_short` 的误报；`head_get` 与提前宣告完整仍被识别 | 只用实际写出的内容与关闭 |
| `InStep` 取代 `Fair` 作公开条件 | `public_core`、`public_right` 成立 | 与“核心加 `Known`”完全一致 | 不再要求 `Placed`；不要求读完 |
| 来源分为五种 | 来源缺失不再等于自产 | `idle_passed` 由修订后的核心识别 | 自产与替代仍需外部证据 |

## 十一、没有证明的内容

- `Framings` 与 `Straight_` 对响应边界一致是否必要。
- 客户端丢弃过内容的执行；跳过响应（`XcSkip`）的具体见证。
- `InStep` 对任意执行的判定算法。`TRCheck.fairb_right` 只是充分检查。
- 代理声明的真实性。
- 核心能否反过来推出下行的 `Living` 与 `Consistent`。
- HTTP/3 与跨版本组合，分别属于 SD-2.0-VIII、IX。HTTP/2 实例见 [`sd2-vii.md`](sd2-vii.md)。

## 十二、承诺时机的审计与收窄（SD2-F28、F29）

原则：每一项通信承诺在作出的时刻，都要有实际执行中的依据。

**`C_more` 保留。** 固定服务端正在答复的请求方法，自定界响应的任何未写完部分都不是一条完整的响应；服务端无论接着写什么，只要写成一条响应，都必须超过已写出的部分（`TRBind.none_whole`、`TRBind.always_more`、`TRBind.more_run`）。承诺“还有”不是承诺“会写完”：写到一半放弃仍不算失步（`TRCommitEx.short_left`）。

**`C_done` 与 `C_shut` 已收窄。** 原来 `C_done` 允许任意方法，会让没有内容、对实际方法以关闭定界的响应借用 HEAD 的定界规则，提前登记终点。现在两者都使用服务端作答时的方法。登记完整终点，当且仅当下列之一成立（`TRBind.whole_when`）：

- 响应对该方法自定界，并且已经写完；
- 服务端已经关闭，并且已写出的部分对该方法是一条以关闭定界的响应。

| 情形 | 登记完整终点的时机 | 依据 |
| --- | --- | --- |
| HEAD 响应 | 消息头写完 | `TRBindEx.head_now` |
| 明确声明长度为零 | 消息头写完 | `TRBindEx.none_now` |
| 关闭定界、正文为空 | 关闭时，之前不登记 | `TRBindEx.bare_open`、`TRBindEx.bare_shut` |
| 关闭定界，一般情形 | 关闭时，之前不登记 | `TRBind.no_end_yet`、`TRBind.end_then` |
| 自定界响应尚未写完 | 不登记，关闭后也不登记 | `TRBind.not_all` |

第二条同时去掉了另一种过早的登记：消息头还没写完就关闭时，写出的部分不是一条响应，不再登记终点。

**方法取自哪里。** `TRSettled.Settled` 只读服务端自己在作答之前的事件，不使用客户端发送的请求：

- 提前响应使用服务端已读到消息头的那个请求的方法；
- 其他响应使用服务端登记的取用结果；
- 无法识别方法的拒绝响应，使用服务端在拒绝时假定的方法。HF 只允许它假定 HEAD 与 CONNECT 以外的方法，或由已收到内容确定的方法；在前一类中选哪一个都不影响定界（`TRBind.unknown_alike`）。

每条响应恰好有一个这样的方法（`TRBind.settled_there`、`TRBind.settled_one`）。这些定理对任意请求读取规则成立，不限于标准执行。

**对已有结论的影响。** 单条连接上核心成立的充要条件一字未改（`TRHop.hop_is`），所以对读取规则满足 `QABound.Solid` 的任意执行，判定与修订前相同；改变的是登记终点的时机。

| 要求 | 结果 |
| --- | --- |
| F25 四条回归 | 保持，`TRCommitEx` 未改 |
| `blind_ends`、`public_is`、`public_right`、`via_is` | 陈述与证明都未改，重新编译通过 |
| 已发生的矛盾不可修复 | `TRHop.hop_stays` 保持 |

## 十三、整改对照

| 编号 | 结果 |
| --- | --- |
| F19 | `Placed` 逐部分审计，反向结论不再使用它 |
| F20 | `TRPublic` 建立，`TRFace` 标为旧接口并保留 |
| F21 | 响应边界一致进入 `InStep`；标准执行不总满足，给出充分条件与可达反例 |
| F22 | 提取完整性由 `linked_or_stray` 给出；`Known` 必须保留 |
| F23 | 五种来源；自产与替代的可信边界明确 |
| F24 | 正反执行固定在 `TRPublicEx` |
| F25 | 承诺取代生成长度，回归已补入 |
| F26 | 解释已收紧；`k_life` 的作用域转入 VII |
| F27 | 旧接口的全部前提已写入 `TRFace`、`public_old` 与本文 |
| F28 | 已裁决：`C_more` 保留 |
| F29 | `C_done` 与 `C_shut` 已收窄，六项要求都满足，待评审 |
