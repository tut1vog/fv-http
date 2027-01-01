# FS-V-D　SD 2.2 与 HF 的共同依赖（FS95）

**状态：用户评审 A−（2027-01-01），三项整改已完成，见 [`fs-final.md` 第十节](fs-final.md#rework)。** 按 [FS-V-B](fs-v-b.md) 评审第五节的验收要求完成，对应 FS-SD-I5，登记为 [FS-V-D](research-goals.md#fs-v-d)。最终交付与冻结记录（FS96）见 [`fs-final.md`](fs-final.md)。[SD 2.2](sd2-2.md) 与 HF 的定义都没有改动，没有发现需要修改它们的反例。总裁决不变。

## 一、问题与结论

HF 的服务器用 `HFOctets.RspOctets rstrict` 写响应，SD 2.2 用同一个关系判断响应在哪里结束、是否完整。这个关系若有错误，两边会一起错。**哪些错误能够实际改变安全裁决？**

**对给定的单条 HTTP/1.1 连接，响应文法至多通过一条满足特定关闭条件的响应影响裁决。** 只有下面三件事同时发生时，它才参与判定：

1. 服务器已经关闭；
2. 客户端恰好在已写出内容的末尾结束了一条响应；
3. 服务器为这条响应生成的内容还有没写出的部分。

代理组合中有多条连接，每条 HTTP/1.1 连接各自至多有一条这样的响应，所以一次联合执行可能涉及**多条不同连接**上的候选响应（`FSGrammarNine.final_ends`）。

**设“生成的内容有自己的终点”（`TRHop.Framed`）以及生成的文本、状态码等事实都已经正确。** 这时，在这条响应上能改变裁决的错误只有两种：

- 弄错响应是否本来就没有内容。它由请求方法决定；方法是 CONNECT 时，还取决于状态码是否为 2xx；
- 弄错已写出的部分是否恰好到头部为止。

长度字段、分块编码与其他字段的解释，在这一步不再参与。它们仍然影响 `Framed` 是否成立，见[第三节的可信前提](#trust)。

| 验收项 | 结果 | 主要定理 |
| --- | --- | --- |
| FS95-A 影响范围 | 每条 HTTP/1.1 连接精确到至多一条响应；九种代理组合按连接分别计算 | `FSGrammar.by_split`、`FSGrammar.off_close`、`FSGrammarNine.final_ends` |
| FS95-B 三项对照 | HEAD 正常完成、HEAD 只写头部后关闭、普通响应截断，裁决分别为没有失步、没有失步、失步 | `FSGrammarEx.three_apart` |
| FS95-C 独立的判断 | 只用方法、状态码与第一个空行，不展开 `RspOctets`，与 SD 2.2 逐项相同 | `FSGrammar.whole_is`、`FSGrammar.blank_deeds` |
| FS95-D `closed_head` | 补充完整性事实后误报消失，真实截断仍判为失步。在原有其他适用条件下，不再需要 `FactBack.Cut_there` | `FactWhole.states_whole`、`FactWhole.closed_fixed`、`FactWhole.short_kept` |
| FS95-E 证据清单 | 三项，注明充分性与必要性的范围 | [第五节](#evidence) |

证明在 `theories/FSGrammar.v`、`theories/FSGrammarNine.v`、`theories/FSGrammarEx.v` 与 `implementations/whole/FactWhole.v`，不依赖公理，没有未完成的证明。

<a id="grammar"></a>
## 二、影响范围（FS95-A）

已有的 `FSEnd21.split21` 说明更换“是否完整”的判断只影响 `Edge`，但它固定了 `TRHop.Framed`（生成的内容是否有自己的终点），也没有覆盖 `Pending`。这里去掉这两项限制。

设 `Fr` 是对“有自己的终点”的**任意**规定，`J` 是对“是否完整”的**任意**判断。`FSGrammar.Bare` 只由实际发生的动作定义：请求与响应写到哪里，双方读到哪里，为谁生成，被谁使用。

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| 用 `Fr` 与 `J` 判出失步 ⇔ `Bare`，或者第一节那条响应被判为放弃（`FSGrammar.Given_up`） | `FSGrammar.by_split` | 任意 `Solid` 规则，`RRun` 的执行 |
| 一条连接上，这样的响应至多一条 | `FSGrammar.one_response` | 同上 |
| SD 2.2 失步 ⇔ `Bare` 或 `Given_up` | `FSGrammar.bare_exact` | 标准读取规则 |
| 同上，另加 `FSPledge.Misbound` | `FSGrammar.bare_split` | 任意 `Solid` 规则 |
| 没有那条响应时，三种状态都只由动作决定 | `FSGrammar.off_close` | 标准读取规则 |
| 有那条响应而 `Bare` 不成立时，SD 2.2 失步 ⇔ 它有自己的终点并且被判为放弃 | `FSGrammar.close_asks` | 标准读取规则 |
| 九种代理组合：失步 ⇔ 动作本身失步，或下游连接有被判为放弃的那条响应，或**某条上游连接**有。各条连接分别计算 | `FSGrammarNine.final_ends`、`FSGrammarNine.final_off` | `JRun` 与 `Goods`，标准读取规则 |

表中 `FSGrammar.close_asks` 一行说明这个判断在那里不可缺少：没有其他错误时，裁决就是它的答案。

**HF 自己的客户端**只在一种情形下会使这条响应被判为放弃：它把这条响应当作**另一个编号**的请求的响应（`FSGrammar.std_cut_other`）。在 HF 的执行中，这一项总是伴随着一次请求对应错误。

<a id="three"></a>
## 三、不展开 `RspOctets` 的判断与三项对照（FS95-B、FS95-C）

`FSGrammar.whole_is`：设服务器生成的内容有自己的终点，已写出的是它的真前缀。对请求方法 m，已写出的部分完整，当且仅当

- m 的响应没有内容：m 是 HEAD，或者 m 是 CONNECT 且状态码为 2xx；
- **并且**已写出的部分恰好在第一个空行处结束。

条文依据是 RFC 9112 §6.3 第 1、2 项。第二条由 `FSGrammar.head_len` 计算，它只认识 CR 与 LF 两个八位组。由此得到判断 `FSGrammar.by_blank`。它的定义不引用 `RspOctets`（由[脚本](#list)核对）。用它代替 `by_request`，提取出的每一项动作都相同（`FSGrammar.blank_deeds`），三种状态因此不变（`FSGrammar.blank_verdict`）。

**三项对照**（`FSGrammarEx.three_apart`，都用 `by_blank` 判断）

| 情形 | 执行 | 是否有第一节的那条响应 | 失步 |
| --- | --- | --- | --- |
| HEAD 正常完成 | `FSGrammarEx.served`：生成的内容就是头部，写完后关闭 | 否，不需要判断 | 没有 |
| HEAD 只写头部后关闭 | `FSHead.head8s`：生成的内容带正文，只写出头部 | 是，判为完整 | 没有 |
| 普通响应真实截断 | `FSEndEx.trunc`：GET 的五个八位组只写出三个，客户端当作完整 | 是，判为放弃 | **有** |

前两条是 HF 的执行（`FSGrammarEx.served_run`、`FSGrammarEx.judge_decides`）。第三条的客户端不是 HF 的客户端：HF 的客户端不会把截断的响应当作完整。

**反向对照**

| 错误 | 后果 | 定理 |
| --- | --- | --- |
| 方法取错：把 HEAD 当作 GET | 第二条误报为失步 | `FSGrammarEx.judge_decides` |
| 写出多少都算完整，或者认为没有内容有自己的终点 | 第三条漏报 | `FSGrammarEx.loose_misses` |

<a id="trust"></a>
**剩余的可信前提。** 三个问题须分开：给定执行后，响应是否完整，已能在上述前提下独立判断。下面两项没有独立核查：

- **“生成的内容有自己的终点”仍由 `TRHop.Framed` 表达，它引用 `RspOctets`。** 它只在那一条响应上被问到。生成的内容若没有自己的终点，关闭就是它的正常结束，不算放弃。
- **文法仍然决定哪些执行存在。** 服务器能生成什么、客户端读到哪里算结束，都由 HF 的文法规定。文法有误会改变执行域，由 HF 的条文审查负责。即使 SD 与 HF 完全分开，也不能由此证明 HF 的执行域忠实于 RFC。

没有发现实际的语义反例，这两项作为可信前提保留，不阻塞冻结。

<a id="closed"></a>
## 四、`closed_head` 的误报能否消除（FS95-D）

[FS-V-B](fs-v-b.md) 中，`FactBack.acct` 构造的记录不说明已写出的部分对请求的方法是否完整，所以 `head8s` 在记录上判为失步，而 SD 2.2 判为 `Safe`。原定理用前提 `FactBack.Cut_there` 排除了这类执行。

**补充这一项事实后，误报消失。在原有其他适用条件下，不再需要通过 `Cut_there` 排除已经写出的部分对请求方法而言完整的执行。**

| 结论 | 定理 |
| --- | --- |
| 新的事实对应 `FactWhole.SeenW`：记录可以说明某条响应在写停处已经完整。原来的 `FactSame.Seen22` 是它的特例 | `FactWhole.seen_w` |
| 满足它时，三种状态分别等价 | `FactWhole.states_whole` |
| 记录按 `by_blank` 填写这项事实时，三种状态分别等价，前提见下 | `FactWhole.blank_states` |
| `head8s`：原来的记录判为失步，补充后判为 `Safe`，与 SD 2.2 一致 | `FactWhole.closed_fixed` |
| `trunc`：补充后仍判为失步 | `FactWhole.short_kept` |

`FactWhole.blank_states` 的其他前提：

- 标准读取规则，执行可达（`RRun`）；
- 服务器中途关闭时，所答请求已经开始，方法可以取得（`FactWhole.Method_there`）；
- 响应的生成登记依次进行（`Made_in_turn`），客户端的使用与它自己的归档一致；
- 每条生成的响应都有自己的终点（`TRHop.Framed`）；
- 没有相关的协议切换。

所以它**没有**说任意实现、任意响应历史都已完成对应。

这些记录由 HF 的执行构造，用来说明接口需要什么事实，**不是**某个实现已经提供了它。`SeenW` 本身不提任何实现，DELTA 可以用自己的程序记录去满足它。结论只涉及 `IVPair.ConnSide.conn_side` 这条读出路径。

<a id="evidence"></a>
## 五、DELTA 的最小实用证据清单（FS95-E）

只有当服务器在一条响应的中途关闭，而客户端恰好在写停处结束这条响应时，才需要下列事实。其他情形不需要。

| 事实 | 用途 |
| --- | --- |
| 1. 生成的内容有没有自己的终点 | 没有时，关闭就是正常结束 |
| 2. 实际请求的方法，以及响应的状态码 | 判断这条响应是否本来就没有内容 |
| 3. 已写出的部分是否恰好到第一个空行 | 判断头部是否恰好写完 |

实现可以直接提供“对请求的方法是否完整”，不必分别提供第 2、3 项。

| 强度 | 范围 |
| --- | --- |
| **充分** | 在 `SeenW` 的其余事实都对应时，三种状态等价（`FactWhole.states_whole`、`FactWhole.blank_states`） |
| **必要** | 在那条响应上，没有其他错误时，“有终点并且不完整”恰好就是裁决（`FSGrammar.close_asks`）。所以任何正确的接口都必须能回答它 |
| **没有证明** | 把它拆成上述三项，是不是表示上最省的拆法 |

其他情形下的证据要求见 [`fs-final.md`](fs-final.md#to-delta)。

<a id="list"></a>
## 六、依赖清单

清单由 `scripts/sd2-deps.py` 从 Rocq 提取：对 SD 2.2 的每个组成部分，列出它的定义实际引用的全部常量，包括间接引用。脚本同时核对下表，任何一项不符就报错。手工列举可能漏掉经由其他定义引用的依赖，这种方式不会。

| 组成部分 | 引用响应文法 | 引用请求承诺 | 其他要点 |
| --- | --- | --- | --- |
| 组合判定 `FSFinalNine.Final_viol` | 是 | 是 | 也引用 `Opened`、`Begun`、`Early`、`SentF` |
| HTTP/1.1 单连接 `FSCandState.Viol` | 是 | 是 | 不引用 HTTP/3 的定义 |
| 未定的边界 `FSCandState.Unsettled` | 是 | 否 | |
| 去掉承诺后的判定 `FSPledge.Desync0` | 是 | 否 | 与上面一致（`FSPledge.free_exact`） |
| **只由动作得到的 `FSGrammar.Bare`** | **否** | **否** | |
| 代替的判断 `FSGrammar.by_blank` | 否 | 否 | |
| HTTP/2 一侧 `TRSides.side2` | 否 | 否 | 帧标记消息结束 |
| HTTP/3 一侧 `FSH3Side.side3o` | 否 | 否 | 引用 `Opened`，不引用 `Begun`。`Begun` 只经由“上游请求替谁发送”进入组合判定 |

这个脚本不在 CI 中运行，也没有增加冻结登记。修改第七节列出的定义时运行它，几秒钟即可完成。

<a id="four"></a>
## 七、四项重点依赖

四项都不是“只改变执行准入”的参数：它们决定从执行中读出什么事实。RFC 解释与合规条件才只改变准入（[FS-V-A 第五节](fs-v-a.md)）。

| | 甲　`Pledged`、`Bound_in` | 乙　`Whole_for`、`Framed`、`by_request` | 丙　`Opened`、`Begun` | 丁　`Early`、`SentF` |
| --- | --- | --- | --- | --- |
| **含义** | 服务器是否已承诺请求的边界 | HTTP/1.1 响应的有效终点 | HTTP/3 的请求从何时起存在，消息从何时开始 | 代理转交响应时，是否已建立上游请求的绑定 |
| **修改后只影响准入吗** | 否 | 否。同一个文法另外也决定 HF 的执行域，那一部分只影响准入 | 否 | 否 |
| **改变提取的事实吗** | 是：服务器整体取走的区间 | 是：响应的终点，以及它是完整还是放弃 | 是：请求是否存在，响应是否有来源 | 是：上游请求替谁发送 |
| **可能改变最终判定吗** | 标准读取规则下不会。非标准规则下会，当且仅当 `Misbound ∧ ¬Desync0` | 只在第二节那条响应上会 | 会 | 会，仅当上游是 HTTP/3 |
| **已证明不受影响的范围** | `FSPledge.free_states`、`FSPledgeNine.final_free_states` | `FSGrammar.off_close`、`FSGrammarNine.final_off`、`FSGrammar.blank_verdict` | 没有 HTTP/3 时（`FSFinalNine.final_rc`）；每条请求流都以消息帧开始时（`FSFinalNine.final_headed`） | 上游不是 HTTP/3 时（`FSTakeNine.timeless`、`FSTakeNine.early_h3`）；只增加取材时，安全结论可以迁移（`FSTakeNine.take_safe`） |
| **会改变的见证** | `FSPledge.free_not_all` | `FSGrammarEx.judge_decides`、`FSGrammarEx.loose_misses` | `FSFinalEx.gap_fixed`、`FSFinalEx.newly_seen` | `FSTakeEx.moment_matters`、`FSFinalEx.soon_seen` |

**甲的间接依赖值得注意。** `Pledged` 对所有后续执行量化，所以 HF 的任何执行规则改变，都可能改变承诺。标准读取规则下这不影响判定，但前提是 `FSPledge.pledge_asked` 仍能证明。

### 修改时重新运行什么

所有定理都在 `dune build` 中检查，编译失败会直接暴露被破坏的证明。下表列出需要**人工复核陈述是否仍然说同一件事**的部分。

| 修改 | 必须重新证明 | 必须重新核对的见证 |
| --- | --- | --- |
| 甲 | `FSPledge.pledge_asked`、`FSPledge.free_exact`、`FSPledge.free_split`、`FSPledgeNine.final_free_states`、`FSVerdictH1.config_kept` | `FSPledgeEx.held_stands`、`FSPledge.free_not_all`、`FSVerdictH1.reader_changes`、`FSCandEx.waits_both` |
| 乙 | `FSGrammar.bare_exact`、`FSGrammar.whole_is`、`FSGrammar.blank_deeds`、`FSGrammarNine.final_ends`、`FSEnd21.split21`、`FactWhole.states_whole` | `FSGrammarEx.three_apart`、`FSGrammarEx.judge_decides`、`FSGrammarEx.loose_misses`、`FactWhole.closed_fixed`、`FactWhole.short_kept`、`FSFinalHist.final_changed`、`FSFinalHist.final_viol_kept`、`FSFinalHist.final_safe_kept` |
| 丙 | `FSFinalNine.final_split`、`FSFinalNine.final_headed`、`FSH3Side.arrived_opened` | `FSFinalEx.gap_fixed`、`FSFinalEx.crossed_seen`、`FSFinalEx.newly_seen`、`FSThree22.h3_three` |
| 丁 | `FSTake.early_by`、`FSTakeNine.take_viol`、`FSTakeNine.timeless` | `FSFinalEx.soon_seen`、`FSFinalEx.relayed_fixed`、`FSTakeEx.moment_matters`、`FSTakeEx.nine_takings` |
| 任意一项 | `FSFinalNine.final_exact`、`FSFinalNine.final_stays`、`scripts/sd2-deps.py` | `FSFinalHist.nine_final` |

修改时要写明属于哪一种：准入改变、事实改变、判定改变。文件内容标识相同，不能代替这项判断。

## 八、四个基本问题

- **新的 HTTP 安全知识。** 一条 HTTP/1.1 连接是否失步，几乎总是由双方实际的读写、来源与使用决定，不取决于响应的消息语法。例外只有一种：服务器在响应中途关闭，而客户端恰好停在那里。此时关键是请求方法，以及头部是否恰好写完。
- **适用范围。** SD 2.2 的标准模型，包括九种代理组合。第四节的对应定理适用于单条 HTTP/1.1 连接。不针对具体软件。
- **证据性质。** 第二至五节是数学证明，没有公理。第六节的清单由 Rocq 输出，文字归类由人工完成。没有源码审查，也没有实验。
- **可能直接改变结论的假设。** 第三节列出的两项可信前提；实现的读取规则不标准时，要另加 `FSPledge.Misbound`。

成果归类：可观察性与证据边界。

## 九、与独立性评审附件的核对

| 附件的要求 | 处理 |
| --- | --- |
| 第 3 节 C：先核对方法归属与 `Edge` 子域 | 第二、三节。比附件更强：`Framed` 也可以任意替换，三种状态与九种组合都覆盖 |
| 第 3 节 C：不开发第二套通用解析器 | 没有开发。`by_blank` 只找第一个空行 |
| 第 5 节：列出四项依赖的底层定义 | 第六、七节 |
| 第 5 节：变更时检查是否实际影响裁决，不以文件哈希代替 | 第七节的复核表 |

附件说“排除 `Edge` 后，任意两个判断的违反谓词等价”。这里把条件进一步缩小：除了 `Edge` 描述的停止位置，还要求服务器**已经关闭**。服务器没有关闭时，无论怎样判断，都不会因此判为失步。
