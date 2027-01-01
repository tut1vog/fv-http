# FS-IV　HTTP/1.1 与 HTTP/2 提前响应的行为合规（FS61–FS70）

**状态：已提交，等待评审。** 登记为 [FS-S11](research-goals.md#fs-work)，来自 PR 1110 评审第六节。HTTP/3 的对应工作见 [FS-III-A 第五节](fs-iii-a.md#五提前响应的独立性fs48)。冻结的 SD 与 HF 都没有改动，总裁决不变。HTTP/1.1 上这项义务的分类[待用户裁决](#ruling)。

**本阶段得到什么**

1. 三个版本都有了“提前响应不依赖未收到内容”的定义。共用的只是比较方法（`theories/FSEarly.v`），每个版本的可见历史按自己的事件分别定义。
2. **尚未收到**与**已经收到但没有读取**是两件事。前者不得影响响应；后者可以影响，服务器仍然独立（`FSH1Early.unread_counts`、`FSH2Early.cross_stream`）。
3. **HTTP/1.1 上，独立性改变了合规执行域。** 按正式的 HEAD 解释（H₁-发送），有的合规连接不可能来自“既独立、又总是合规”的服务器（`FSH1Early.hex_not_blind`）。这样的服务器能产生的连接有精确刻画（`FSH1Early.blind_exact`）。
4. **HTTP/2 与 HTTP/3 上，独立性不改变单条连接的合规执行域。** 每条合规连接都来自某个独立且总是合规的服务器（`FSH2Seen.conf_served2`、`FSH3Serve.conf_served`），加上 HTTP/2 的消息规则也一样（`FSH2Seen.message_exact`）。
5. 正式解释下已有的失步结论不是服务器偷看未到达的内容造成的（`FSH1Early.formal_no_blind`）。
6. HTTP/1.1 的现有事件有一处建模陷阱：`XsHead` 在内容到达之前就写出了整个请求。只按事件名字比较，会把偷看的服务器判为独立（`FSH1Early.label_leak`）。可见历史已去掉这部分内容。

## 一、三个版本的规范依据（FS61）

| 版本 | 条文 | 内容 | 力度 |
| --- | --- | --- | --- |
| HTTP/2 | [9113 §8.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.1) | “A server can send a complete response prior to the client sending an entire request if the response does not depend on any portion of the request that has not been sent and received.” | 允许，并写明条件 |
| HTTP/2 | [9113 §8.1.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.1.1) | “A server MAY generate a final response before receiving an entire request when the response does not depend on the remainder of the request being correct.” | MAY，条件是不依赖其余部分**正确** |
| HTTP/3 | [9114 §4.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1) | 与 9113 §8.1 的同一句话 | 允许，并写明条件 |
| HTTP/1.1 | [9110 §10.1.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-10.1.1) | 收到 100-continue 期望时，源站 MUST 立即给出最终状态码，“if that status can be determined by examining just the method, target URI, and header fields”，否则立即给出 100 | 只说明这一种情形 |
| HTTP/1.1 | 同上 | 读完内容之前就给出最终状态码的服务器，SHOULD 说明会关闭连接还是继续读取 | 承认提前响应，没有谈依赖关系 |
| HTTP/1.1 | [9112 §9.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.3) | 服务器 MUST 读完请求内容，或者在响应后关闭连接 | 处理提前响应的后果 |
| HTTP/1.1 | [9112 §9.3.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.3.2) | 响应 MUST 按收到请求的次序发出 | 关联方式 |

**共同点。** 三个版本都允许在收完请求之前作答，也都没有规定服务器必须读取已经到达的内容。

**差异。**

| 问题 | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- |
| 有没有“不依赖未收到部分”的明文 | **没有** | 有 | 有 |
| 什么算“已收到” | 连接字节流上已到达的前缀 | 同左，所有流共用一个前缀 | 每条流各有自己的前缀 |
| 作答前是否必须已有请求头部 | 不一定：408、400 与超时可以在头部之前 | 是（`FSH2Msg.knows_request`） | 取决于 [D8](fs-i-a.md#rulings) |
| 提前响应之后怎样处理其余内容 | 读完或关闭 | 可以重置该流 | 可以中止读取该流 |

两条 9113 条文的条件不同：§8.1 说不依赖**内容**，§8.1.1 说不依赖**是否正确**。后者更弱，由前者推出，本文形式化的是前者。

<a id="ruling"></a>
**待裁决：HTTP/1.1 的分类。** 条文没有对应的句子，所以 HTTP/1.1 的独立性是本项目的语义解释。建议登记为 **Admissible，主解释**，理由如下：

- 服务器只能通过已到达的字节知道请求，依赖未到达内容的服务器必须另有信息来源，而条文没有描述这样的来源。
- 它不是 Required，因为没有条文可以引用。
- 分类不影响本文的任何定理。它只决定 SK 在 HTTP/1.1 上使用第五节的哪一个执行域。

## 二、可见历史怎样定义

三个版本的共同要求只有这些：服务器自己的动作、它看到了什么、哪些条目是它自己的动作（`FSEarly.Lawful`）。具体内容各版本分别给出。

| | HTTP/1.1（`FSH1Seen.seen1`） | HTTP/2（`FSH2Seen.seen2`） | HTTP/3（`FSH3Early.seen`） |
| --- | --- | --- | --- |
| 到达的字节 | `XsArrive`，不论是否已读 | `Came`，不论是否已凑成帧或已读 | 每条流的 `Came` |
| 输入结束 | `XsEnd` | `Closed2` | `Over_` |
| 自己的动作 | 接受请求、读头部、读内容、放弃内容、作答、写出、切换协议、关闭 | 说、写、读、拒绝、停止、离开 | 同类动作，以及交给应用与生成响应 |
| 不在其中 | 客户端已写出而没有到达的字节；**事件中提前写出的请求内容** | 客户端已生成或已写出而没有到达的帧 | 同 HTTP/2 |

**请求内容的四种状态。**

| 状态 | 是否可见 | 是否可以影响响应 |
| --- | --- | --- |
| 客户端还没有发送，或已发送而没有到达 | 否 | 不可以 |
| 已到达，没有任何动作读取它 | **是** | 可以 |
| 已读取，没有交给应用 | 是 | 可以 |
| 应用已经处理 | 是 | 可以 |

只凭自己做过的动作（包括读到了什么）决定的服务器必定独立（`FSEarly.read_independent`），反过来不成立（`FSEarly.arrived_counts`）。例如服务器看到接收缓冲区中已有的内容而提前作答，是允许的。

**HTTP/1.1 的建模陷阱。** `XsHead i q` 在读完头部时就写出整个请求 `q`，包括可能没有到达的内容，而它的条件只约束头部。因此：

- 可见历史把它换成只含头部的版本（`FSH1Seen.shown`），`XsDrop` 同样处理。
- `FSH1Early.label_leak` 说明不这样做的后果：有一个服务器，它的动作完全由自己的事件决定，却仍然依赖客户端还没有发出的内容。
- 这不影响已有定理。`FSLocal.sevs` 在它们之中用来陈述单条执行上的规则，没有用来陈述独立性。

**可见历史是否足够。** 两次执行有相同的可见历史时，服务器的状态相同，下一步可以做的动作也相同：

| 版本 | 状态 | 动作 |
| --- | --- | --- |
| HTTP/1.1 | `FSH1Seen.same_state`、`FSH1Seen.came_all` | `FSH1Seen.acts_local` |
| HTTP/2 | `FSH2Seen.came_all2`、`FSH2Seen.own_seen` | `FSH2Seen.acts_local2` |
| HTTP/3 | `FSH3Early.known_` | `FSH3Early.acts_local` |

HTTP/1.1 的一点限制：接受整个请求与放弃内容这两种动作会写出请求内容，所以要求两边提前写出的内容相同。作答、写出与关闭没有这个限制。

## 三、独立性与反例（FS63、FS66）

`FSEarly.Independent`：可见历史相同时，服务器可以做的动作相同。它等价于“动作由可见历史与动作之间的一个固定关系给出”（`FSEarly.independent_iff`）。应用状态、策略与时钟都在这个关系里，比较两次执行时保持不变。

| 结论 | 定理 |
| --- | --- |
| 可见历史相同的两次执行中，任意一串动作要么都可以做，要么都不可以 | `FSEarly.same_acts`；HTTP/2 见 `FSH2Early.same_streams` |
| 服务器看不到的事情不影响它的动作 | `FSEarly.unseen_same` |
| 服务器没有自由选择时，两次执行的可见历史的第一处差别，至少有一边是到达的内容或输入结束，不会两边都是服务器的动作 | `FSEarly.first_difference` |
| 独立性不是单条执行的性质，所以不能从一条连接上看出来 | `FSH1Early.no_trace_property1`、`FSH2Early.no_trace_property2`、`FSH3Peek.no_trace_property` |

**HTTP/1.1 的见证。** 客户端发出 POST，头部已到达，内容没有到达。

| 执行 | 说明 | 定理 |
| --- | --- | --- |
| 两种内容，服务器都提前作答 | 可见历史相同，在所有解释与等级下合规，独立的服务器在两边的做法相同 | `FSH1Early.early_pair` |
| 只有在客户端将要发送某种内容时才作答 | 满足服务器的基本条件，不独立 | `FSH1Early.peeks_dependent` |
| 两种内容都已到达但没有读取，服务器作出不同的选择 | 独立 | `FSH1Early.unread_counts` |

**HTTP/2 的多流条件。** 所有流共用一个字节前缀，切口可以落在任意一帧之中。见证中有两个 POST，分别在流 1 与流 3 上；两者的头部都已读到，流 1 的内容只到达了帧头和一个字节。

| 问题 | 结论 | 定理 |
| --- | --- | --- |
| 两条流上没有到达的部分各有两种可能，服务器先答流 3 再答流 1 | 四种执行的可见历史相同，都合规，消息也合格，独立的服务器做法相同 | `FSH2Early.early_streams` |
| 在流 3 上作答时偷看流 3 没有到达的内容 | 不独立 | `FSH2Early.peeks2_dependent` |
| 在流 3 上作答时参考流 1 **已到达、没有读取**的内容 | 独立 | `FSH2Early.cross_stream` |

**独立性不等于流隔离。** 最后一行说明，参考其他流上已到达的内容不违反独立性。响应是否符合本流的请求，由消息规则约束（`FSH2Msg.Answers`）；响应是否为本流的请求而作，由来源约束（`TRMade2.Own_source`）。三者要分别证明。

<a id="decisions"></a>
## 四、正常响应、拒绝与超时（FS64）

HTTP/1.1 服务器的每个响应，都对应它此前作出的一个决定。决定时有什么依据，由下面的定理给出。

| 决定 | 作出时已经到达 | 定理 | 独立性是否适用 |
| --- | --- | --- | --- |
| 正常响应 | 整个请求 | `FSH1Seen.WholeRequest` | 适用。后面的流水线请求可能没有到达 |
| 提前响应 | 完整的头部 | `FSH1Seen.early_kind` | 适用，是本阶段的主要对象 |
| 拒绝（400、413、请求中途的 408 等） | 请求已经开始，并且已到达的字节允许这个状态码 | `FSH1Seen.Refusing` | 适用。方法可能没有到齐，见第五节 |
| 空闲 408 | 没有请求的任何内容，并且配置允许超时 | `FSH1Seen.Waiting` | 适用，但触发它的是时间 |

`FSH1Seen.answered_kind` 说明，`XsAnswer` 生成的每个响应都属于第一、三、四行中的一种；提前响应由 `FSH1Seen.early_kind` 处理。协议切换没有单独讨论。

**时间。** 模型没有时钟。超时是否发生由配置 `k_late` 与已到达的字节决定，时钟属于“可见历史与动作之间的关系”。因此：

- 两次执行的可见历史相同，只说明服务器**可以**作出相同的选择，不说明它会同时超时。
- 服务器因超时作出 408，不是依赖未到达的内容。
- 客户端稍后是否会发送请求，不得影响这个 408 的内容。

**决定、生成与发送是三个时刻。** 决定之后到达的字节在生成与发送时都可见。S₂ 的三种读法（决定时、生成时、发送时）都是可见历史的函数（`FSH1Seen.conf_blind`），选择哪一种不影响独立性。

HTTP/2 没有前三行的区别：服务器总是已经读到请求头部（`FSH2Msg.knows_request`）。

## 五、与连接合规、消息合规的关系（FS67、FS68）

四层互不代替：

| 层次 | 说的是 | 定义 |
| --- | --- | --- |
| 连接合规 | 一条连接 | `FSInterp.Conf`、`FSH2Conf.Conf`、`FSH3Conf.Conf` |
| 消息合规 | 一条连接上的消息 | HTTP/2 见 `FSH2Msg.Answers` |
| 服务器行为合规 | 一个服务器的全部执行 | `FSEarly.Good`：独立，并且每次执行都履行服务器的义务 |
| 来源与使用 | 端点内部的登记 | 不在本阶段 |

**服务器的义务能否自己检查，决定了独立性是否改变执行域。** 下面的一般结论适用于任何不会被到达的内容破坏的义务（`FSEarly.Stable`）：独立并且总是履行义务的服务器，它们的全部执行恰好是这样的执行：每一时刻，所有看起来相同的执行都履行义务（`FSEarly.served_only`、`FSEarly.served`）。

| 版本与解释 | 服务器的义务能否只凭可见历史判断 | 执行域 | 定理 |
| --- | --- | --- | --- |
| HTTP/1.1，H₀ 或 H₂ | 能 | 与 `Conf` 相同 | `FSH1Early.known_blind` |
| HTTP/1.1，H₁-发送（正式解释） | **不能**，取决于客户端实际的方法 | **严格小于** `Conf`，严格大于 H₂ | `FSH1Early.blind_strict` |
| HTTP/2 | 能 | 与 `Conf` 相同 | `FSH2Seen.end_exact` |
| HTTP/2 加消息规则 | 能 | 与 `Conf` 加消息规则相同 | `FSH2Seen.message_exact` |
| HTTP/3 | 能 | 与 `Conf` 相同 | `FSH3Serve.conf_served` |

HTTP/3 一行只含连接规则。[FS-III-B](https://github.com/tut1vog/fv-http/pull/1110) 的 `SentR` 与 H₁ 同类，预计会有与 HTTP/1.1 相同的差别，本阶段没有证明。

**HTTP/1.1 的差别从哪里来。** 服务器只收到 `HE` 两个字节就作出带内容的 408：

- 客户端的方法其实是 `HEX` 时，这条连接合规；是 `HEAD` 时不合规。
- 服务器在两边看到的完全相同，所以总是合规的独立服务器不能这样作答。
- 单看 `HEX` 的那条连接，它满足全部规则，却只是碰巧合规（`FSH1Early.hex_not_blind`）。

履行义务的做法不只有“不知道方法就不带内容”（H₂）一种。写出头部后停下也可以（`FSH1Early.head8s_blind`）。

**对照与非空性。**

| 结论 | 定理 |
| --- | --- |
| HTTP/1.1：每种解释与等级下，都有提前响应、完整的请求与响应，以及同时容许“没有失步”与“失步”两种登记的连接，它们都来自总是合规的独立服务器 | `FSH1Early.blind_used` |
| HTTP/1.1：每种正式解释下，SD 2.0 的失步也出现在这样的连接上 | `FSH1Early.formal_no_blind` |
| HTTP/2：第三节的四条提前响应连接，来自独立、没有自由选择、连接与消息都总是合规的服务器 | `FSH2Early.early_served` |

因此 [FS-I-B](fs-i-b.md) 的两项结论在加上独立性之后仍然成立：正式解释下有失步；合规不蕴含来源与使用正确。

<a id="sk"></a>
## 六、给 SK 的接口（FS69）

`theories/FSServer.v` 让 SK 直接对服务器陈述结论。

| 版本 | “所有总是合规的独立服务器的每条连接都满足 P” | 等价于 |
| --- | --- | --- |
| HTTP/1.1 | `FSServer.Servers1` | 所有 `FSH1Early.Blind` 的连接都满足 P（`FSServer.servers1_is`） |
| HTTP/2 | `FSServer.Two.Servers2`、`FSServer.Two.ServersM` | 所有合规连接都满足 P（`FSServer.Two.servers2_is`、`FSServer.Two.servers2_msg`） |
| HTTP/3 | `FSServer.Three.Servers3` | 同上（`FSServer.Three.servers3_is`） |

使用方法：

- **证明单条连接的性质时，不需要引入服务器。** 对 `Conf` 证明的结论可以直接用于服务器（`FSServer.within_servers1`）。
- **在 HTTP/1.1 上给出反例时，要检查它是否在 `Blind` 中。** 不在其中的反例只是碰巧合规的连接，不能说明某个服务器有问题（`FSServer.servers1_more`）。
- 比较两次执行的结论必须对服务器陈述，用 `FSEarly.same_acts` 与 `FSEarly.first_difference`。
- 三个版本共用一套定义：`FSServer.Three.view3_lawful`、`FSServer.Three.serving3`、`FSServer.Three.independent3` 说明原有的 HTTP/3 定义就是这套定义。

本阶段没有给出新的 SK 裁决。

<a id="delivery"></a>
## 七、三版本交付清单的更新（FS70）

FS-III-B 的统一交付表中，下面两行改为：

| 层次 | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- |
| **服务器行为合规** | `FSH1Early.Kept`；可见历史 `FSH1Seen.view1` | `FSH2Seen.Kept2`，加消息规则 `FSH2Seen.KeptM`；可见历史 `FSH2Seen.view2` | `FSH3Serve.Good`；可见历史 `FSServer.Three.view3` |
| **它与连接合规的关系** | 正式解释下执行域变小，为 `FSH1Early.Blind` | 不变 | 不变（只含连接规则） |

**仍未形式化**：复用的合法条件（RFC 9111，P1，暂缓）；HTTP/1.1 的其他消息语义；推送、CONNECT 与 0-RTT。

**建议闭合 FS-IV。** FS61 至 FS70 都已完成。剩下一项不需要新证明的裁决，即第一节中 HTTP/1.1 的分类。

## 八、四个问题

**获得了什么新的 HTTP 安全知识。** 提前响应的独立性在三个版本上的作用不同。HTTP/2 上，它对单条连接没有额外约束，因为作答时方法总是已知。HTTP/1.1 上，服务器可以在方法到齐之前拒绝请求，于是“总是履行 HEAD 义务”要求它在所有可能的后续下都履行，能产生的连接因此变少。已有的失步结论不受影响。

**适用于哪些现实软件、版本、配置和行为。** 结论说的是直连的服务器，不涉及具体软件、版本或配置。用于实现时，要证明实现模型的动作由可见历史决定。实现若从其他途径得知请求的内容（例如前一跳另行传递的信息），该途径不在模型中。

**哪些经过证明，哪些依赖其他依据。** 写明定理名的结论都由 Rocq 证明，没有公理。条文与定义的对应依靠人工审查，HTTP/1.1 的分类等待用户裁决。没有做实验，也没有审查实现源码。

**未证明的假设会不会改变结论。** 有三处：

1. HTTP/1.1 的分类若定为不采用，SK 在 HTTP/1.1 上使用 `Conf`，不使用 `Blind`。已有裁决不变。
2. 时间不在可见历史中。关于“服务器会不会在同一时刻超时”的问题，本文没有结论。
3. HTTP/3 加上 `SentR` 之后的执行域没有证明。若它与 HTTP/1.1 一样变小，第六节 HTTP/3 一行要相应修改；只含连接规则的结论不变。
