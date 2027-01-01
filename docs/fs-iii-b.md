# FS-III-B　HTTP/3 的消息语义、请求关联与端点责任（FS53–FS60）

**状态：已闭合（2027-01-01）。** 评审为 A−，裁决是四项整改后闭合 FS-III。FS-F14 至 FS-F17 已整改，见[第十一节](#fs-f14-17)。登记为 [FS-S6 的消息部分与 FS-S7 的 HTTP/3 部分](research-goals.md#fs-work)，连接部分见 [FS-III-A](fs-iii-a.md)，HTTP/2 的对应工作见 [FS-II](fs-ii.md)。冻结的 SD 与 HF 都没有改动，总裁决不变。**HSD-H3-G5 已裁决：`Read_out` 为 Required，见[第五节](#g5)。**

**本阶段得到什么**

1. HTTP/3 有了包含消息规则与完成义务的合规定义 `FSH3Full.FullMessageConf21`。加上它仍不足以保证响应归属：同一条满足全部已建模规则的连接上，来源或使用任一项出错都会失步。
2. “请求何时存在”与“服务器何时可以作答”分别定义，只用定理联系。允许作答不给响应任何来源（`FSH3Ident.allowed_not_made`）。
3. 消息何时可以宣告完整已有定论：流已结束并且已经读完（`FSH3Done.Read_out`）。不加这项义务时，没有失步，当且仅当没有 `Astray`，并且所有完整声明都没有落空（`FSH3Done.done_exact`）。**读够 `Content-Length` 不等于消息完整**（`FSH3Full.length_not_whole`）。
4. 正式接口建立在 [SD 2.2](sd2-2.md) 上：失步的判定、充分条件与没有未定的结束位置都已证明（`FSThree22.full22_verdict`、`FSThree22.full22_safe`）。SD 2.1 只保留历史对应。[FS-III-A 发现的误判](fs-iii-a.md#七接到-sd-21fs52)不再出现（`FSH3Entry.next_ahead`）。
5. 三个版本用同一个接口交付 SD 2.2，由 Rocq 检查（`theories/FSThree22.v`）。每个版本都直接给出了同一条连接上的三种登记：正确、只有来源错误、只有使用错误。准确的范围是：在允许任意内部来源与使用登记的合规执行域上，没有只看连接的性质能恰好挑出没有失步的执行（`FSThree22.h1_blind`、`FSThree22.h2_blind`、`FSThree22.h3_blind`）。它不说明[这几件事](#blind-scope)。
6. 服务器提前响应的独立性只在 HTTP/3 上形式化，HTTP/1.1 与 HTTP/2 没有对应定义。这是三版本之间目前最明显的缺口，见[第八节](#delivery)。

## 一、请求身份与流（FS53）

| 时刻 | 定义 | 谁的事实 | 谁使用 |
| --- | --- | --- | --- |
| StreamCreated | `FSH3Ident.Created`：客户端用过编号不小于它的请求流（[9000 §3.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-3.2)） | 传输层 | G-流 |
| RequestStarted | `FSJoinGap.Opened`：客户端在该流上写出了任意一个完整的帧 | 客户端 | SD 2.2 |
| RequestArrived | `FSH3Local.arrived`：该流有字节到达 | 服务器 | G-字节 |
| MessageStarted | `TRMade3.Begun`：客户端写出了 HEADERS 或 DATA 帧 | 客户端 | SD 2.1 |
| MethodKnown | `FSH3Msg.Knows`：服务器读到并解码了头部 | 服务器 | G-解码、消息规则 |

- **已证的蕴含。** MessageStarted ⇒ RequestStarted ⇒ StreamCreated；RequestArrived ⇒ RequestStarted；MethodKnown ⇒ RequestArrived 与 MessageStarted（`FSJoinGap.begun_opened`、`FSH3Ident.opened_created`、`FSH3Ident.arrived_opened`、`FSH3Ident.knows_arrived`、`FSH3Ident.knows_begun`）。
- **其余方向有反例。** `FSH3Ident.moments_apart` 用合规连接分开了 StreamCreated 与 RequestStarted、RequestStarted 与 RequestArrived 或 MessageStarted、RequestArrived 与 MessageStarted、RequestArrived 与 MethodKnown。

**SD 判断请求何时存在，FS 判断服务器何时获准响应。** 两者由下面的定理联系：

| 结论 | 定理 |
| --- | --- |
| G-字节 及更窄的读法下，服务器写出响应时，该流的请求已经存在 | `FSH3Ident.byte_opened` |
| 因此客户端使用的每个字节，都在一个已经存在的请求的流上 | `FSH3Ident.used_opened` |
| G-流 下不成立：流已创建而客户端什么都没写时，服务器已可以作答 | `FSH3Ident.stream_unopened` |
| 允许作答不决定来源：同一条合规连接上，流 0 的响应可以是为请求 0、为请求 4 或不为任何请求而作，只有第一种没有失步 | `FSH3Ident.allowed_not_made` |

**表达限制。** 一次写出是一个完整的帧，只写出半个帧的客户端无法表示。所以上面的结论不覆盖任意的字节前缀；只到达半个帧可以表示。

## 二、消息合规（FS54）

`MessageConf21 q p v r cfg t` 是 `FSH3Use.Conf21` 加上三项：

| 义务 | 角色 | 内容 |
| --- | --- | --- |
| `FSH3Msg.Asks` | 客户端 | 每个请求流上的帧是一个合格请求的开头；结束写出后是完整的合格请求 |
| `FSH3Msg.Shaped` | 服务器 | 每个响应流上的帧，是对某个方法的合格响应的开头；结束后完整 |
| `FSH3Msg.Answers` | 服务器 | 该方法就是本流请求的方法 |

合格与否沿用 HF 的 `HFH3Frames.accepted`，包括帧的次序、伪头部、字段名与取值、`Content-Length` 与内容长度、不得有内容的响应（[9114 §4.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1)、[§4.1.2](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1.2)）。还没有写完的消息只要求能继续写成合格消息，所以义务对执行的每个开头成立（`FSH3Msg.asks_front`、`FSH3Msg.shaped_front`、`FSH3Msg.answers_front`）。

**方法何时有约束力。** G-字节 允许服务器不知道方法就作答，所以 HTTP/1.1 的 H₀、H₁、H₂ 在这里重新出现，分类沿用 [D9 与 HEAD 的裁决](fs-i-a.md#rulings)：

| 参数 `q` | 含义 | 对应 | 分类 |
| --- | --- | --- | --- |
| `KnownR` | 服务器已解码出方法时才受约束 | H₀ | Unresolved |
| `SentR` | 总以客户端实际发出的方法为准 | H₁ | Admissible，主解释 |
| `CautiousR` | 不知道方法时，只写对任何方法都合格的内容 | H₂ | Policy |

- 三者依次包含（`FSH3Msg.cautious_sent`、`FSH3Msg.sent_known`）。服务器总等到得知方法才作答时，三者相同（`FSH3Msg.learned_same`）。
- 前两者确实不同：服务器只收到 HEAD 请求的前几个字节就写出内容，满足 `KnownR`，不满足 `SentR`（`FSH3Entry.blind_apart`）。HTTP/2 没有这种情况。
- 服务器解码出的方法就是客户端发出的方法（`FSH3Msg.method_same`）。

**一端能独立证明什么。** `Asks`、`Shaped`、`KnownR`、`CautiousR` 只看一端自己的事件，分别证明后可以合成（`FSH3Entry.msg_ends`）。`SentR` 涉及两端，实现可以改证 `CautiousR` 再得到它（`FSH3Entry.cautious_ends`）。

`MessageConf21` 不含完成义务。加上第五节裁决的 `Read_out`，就是正式入口 `FSH3Full.FullMessageConf21`。

**非空。** 每个等级、每种作答读法、每个 `q` 下，都有两次请求、两次响应的合规连接，来源与使用正确，没有失步（`FSH3Entry.msg_there`）。它确实比 `Conf21` 窄（`FSH3Entry.msg_proper`）。

## 三、协议关联与客户端使用（FS55）

| 要表达的事实 | 定义 | 从哪里来 |
| --- | --- | --- |
| 流 `i` 上的响应属于流 `i` 的请求 | `FSH3Resp.stream_map`，满足 `FSH3Resp.Per_stream` | 连接本身（9114 §4.1） |
| 客户端按某个关联使用每个字节 | `FSH3Resp.Uses_by` | **端点的实际使用证据**，连接给不出 |

`TRMade3.By_stream` 等价于“存在一个按流的关联，客户端照它使用”（`FSH3Resp.stream_split`），也等价于照流映射使用（`FSH3Resp.stream_by_map`）。这是逻辑分解，不是前提的减弱。执行不记录客户端实际采用的关联，所以它仍是端点前提，由 DELTA 或 IV 提供。

## 四、来源、响应语义与复用（FS56、FS58）

**消息正确与来源正确互不蕴含。**

| 方向 | 定理 |
| --- | --- |
| 写完的响应，是对本流请求的方法的合格响应 | `FSH3Entry.msg_answers` |
| 全部消息规则都满足，客户端按流使用，仍因来源属于另一个请求而失步 | `FSH3Entry.msg_source` |
| 全部消息规则都满足，来源正确，仍因客户端用错请求而失步 | `FSH3Entry.msg_use` |
| 来源与使用都正确、没有失步，响应却不合格（只有 DATA，没有 HEADERS） | `FSH3Entry.fine_but_ill` |

所以 `FSH3Entry.msg_answers` 说的是响应的形式符合请求的方法，不说明内容是为它产生的。客户端按流使用时，失步只取决于来源（`FSH3Resp.astray_server`）；来源正确时，只取决于使用（`FSH3Resp.astray_client`）。

**复用。** 量词与整改后的 [FS-II 第六节](fs-ii.md#六语义来源与复用fs42)对齐，每条结论都是对任意执行、单个响应说的：

| 结论 | 定理 |
| --- | --- |
| 响应 `k` 正确地用于请求 `n`，当且仅当它的来源是 `n`，并且生成时 `n` 已经开始 | `FSH3Reuse.use_exact` |
| `k` 的字节用于 `n` 而来源不是 `n`，就有失步 | `FSH3Reuse.other_source` |
| 只改 `k` 的来源，不影响连接、使用、字节归属与其他响应 | `FSH3Reuse.retag_same` |
| 原来没有失步时，改动后有失步，当且仅当 `k` 有字节用于新来源以外的请求 | `FSH3Reuse.retag_exact` |
| 来源登记为内容最初所属的请求，并且有字节用于另一个请求：必有失步 | `FSH3Reuse.content_strays` |
| 同上，但响应没有被使用：可以没有失步 | `FSH3Reuse.content_unused` |
| 来源登记为本流的请求，生成时请求已开始，按流使用，声明没有落空：必无失步 | `FSH3Reuse.recipient_fine` |

复用是否合法（RFC 9111 §4）没有接入，各实现采用哪一种登记约定也没有核对。

**§2.4 的例外。** [9110 §2.4](https://www.rfc-editor.org/rfc/rfc9110.html#section-2.4) 允许接收方认定对端实现有误时不按语义处理。用参数 `ex` 标出这样的流，不按流的使用必定落在其中（`FSH3Resp.exempt_marked`）。这类执行存在，并且有失步（`FSH3Resp.exempt_seen`），因此它是适用范围的说明，不是安全的理由。

<a id="g5"></a>
## 五、何时可以宣告消息完整（FS57，HSD-H3-G5）

**五件事分别建模。**

| 事件 | 定义 | 需要的条件 |
| --- | --- | --- |
| 开始处理部分消息 | `FSH3Done.Started` | 无。条文建议这样做 |
| 应用已经取得所需内容 | `FSH3Done.Enough E`，`E` 由应用任意决定 | 无。它看不出流是否结束（`FSH3Done.enough_apart`） |
| HTTP 层宣告消息完整 | `FSH3Done.Declared`，即 `CDone` | 见下 |
| 传输层确认流结束 | `FSH3Done.Told`，即 `CEnd` | 它推出写方已写出 FIN，并且全部内容已读到（`FSH3Done.told_read`） |
| 流被重置或放弃 | `FSH3Done.Dropped` | 无 |

前两件事与重置都可以在没有宣告完整时发生，宣告与确认也互不蕴含（`FSH3Done.acts_apart`）。从不宣告完整的连接不需要任何附加条件（`FSH3Done.undeclared21`）。

**宣告时的三级条件，由强到弱。**

| 条件 | 内容 | 读方自己能否确认 |
| --- | --- | --- |
| `HFXH3End.Prompted` | 宣告之前，传输层已告知流结束 | 能 |
| `FSH3Done.Read_out` | 宣告时写方已写出 FIN，并且全部内容已读到 | 不能单凭本地状态确认；得到传输层通知时成立 |
| `TRJust.Unmet` | 宣告的内容就是最终的全部内容，写方也没有放弃 | **不能**，取决于以后 |

前一级推出后一级，反过来都有合规的反例（`FSH3Done.told_out`、`FSH3Done.told_strict`、`FSH3Done.out_unmet`、`FSH3Done.out_strict`）。

### 裁决之前的四个问题

**1. 不满足 `Prompted` 的执行是否违反消息完成规则？** 要分情况，不能一概而论。条文中有关的是这三处：

- [9110 §6.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-6.1)：“A message is considered "complete" when all of the octets indicated by its framing are available.”
- [9114 §4.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1)：“When a stream is closed, this indicates the end of the final HTTP message.”
- 同一段：“endpoints SHOULD begin processing partial HTTP messages once enough of the message has been received to make progress.”

| 执行 | 宣告时的情况 | 对照条文 |
| --- | --- | --- |
| `FSH3Done.quiet_end` | FIN 已写出，全部已读，没有记录传输层通知 | 已经完整，不违反 |
| `FSH3Done.lucky_end` | 全部内容已读，写方随后才写出 FIN | 宣告时还不完整，结果碰巧相符 |
| `FSH3Done.cut_end` | 同上，随后写方重置了流 | 宣告不实，有失步 |
| `FSH3Done.more_end` | 只读到头部，随后内容才到 | 宣告不实，有失步 |
| `FSH3Done.all_come` | 内容与 FIN 都已到达，但还没有读完 | 宣告的范围小于完整消息，有失步 |

后四种与“完整”的定义不符。条文没有用 MUST NOT 禁止“提前宣告”，只给出了定义。按下面的裁决，它们违反完成义务；`Conf21` 与 `MessageConf21` 不检查这一项，所以仍包含它们（`FSH3Use.hasty_conf`）。

**2. `Prompted` 是否恰好对应 RFC？** 不是。它比定义多要求一项：传输层通知作为单独的事件先发生。`quiet_end` 满足 §6.1 的定义而不满足 `Prompted`。

**3. 有没有更弱而仍忠实于条文的条件？** 有，是 `Read_out`。它逐项对应 §6.1 与 §4.1：结束已经确定，所指示的字节都已取得。它也是不依赖以后事件的条件：

- 满足它时，这条流上以后无论发生什么，宣告都不会落空（`FSH3Done.read_out_keeps`）。
- 在写方写出 FIN 之前宣告，只要写方还能重置该流，就**总有**一种合规的后续产生失步，与来源和使用无关（`FSH3Done.hasty_breaks`）。

更弱的 `Unmet` 是失步的精确条件，但它取决于以后的事件，不能写成对读方的要求。

**4. 加入消息合规后，`conf21_verdict` 是否不再需要这项前提？** 仍然需要，消息规则不能代替它。`FSH3Entry.msg_done` 给出两条满足全部消息规则、但提前宣告的连接：响应的 `Content-Length` 是 3，客户端恰好读到 3 个字节后宣告完整；随后服务器重置该流（`FSH3Entry.len_cut`），或者发送合格的尾部字段（`FSH3Entry.len_more`）。两种情形下，每一种来源与使用都有失步。判定形式是 `FSH3Entry.msg_exact`（精确条件）与 `FSH3Entry.msg_verdict`（以 `Read_out` 为前提）。裁决之后，这项前提进入合规定义（`FSH3Full.full_verdict`）。原来的 `FSH3Use.conf21_verdict` 没有改动。

### 裁决（2027-01-01）：`Read_out` 为 Required

| 条件 | 裁决 | 用途 |
| --- | --- | --- |
| `FSH3Done.Read_out` | **Required，联合执行上的语义义务** | 写入正式合规入口 `FSH3Full.FullMessageConf21` |
| `HFXH3End.Prompted` | 充分条件，**实现策略** | 读方可以只凭自己的事件检查（`FSH3Full.prompted_ends`、`FSH3Full.prompted_full`） |
| `TRJust.Unmet` | SD 的精确判定条件 | 不作为端点的合规义务：`lucky_end` 满足它，但宣告时读方没有正确的依据 |

裁决的三点限定：

1. **`Read_out` 不是读方凭本地状态就能判断的条件。** 它包含写方的 `XFin`。`quiet_end` 与 `lucky_end` 中，两端各自做过和看到的完全相同，前者满足 `Read_out`，后者不满足（`FSH3Full.read_out_unseen`）。因此把两端各自的本地检查合在一起，也无法恰好得到它（`FSH3Full.read_out_not_local`）。它与 HTTP/1.1 的 HEAD 义务 `HeadJoint` 同属联合执行上的义务。
2. **不要求实现产生一个明确的 `CEnd` 事件。** 走这条路只是最直接的证明方法。
3. 条文只定义了“完整”，没有规定内部的宣告动作。把 `CDone` 当作“认定消息完整”是模型的解释，由裁决确认，不是定理。

**正式入口** `FullMessageConf21` 是 `MessageConf21` 加上 `Read_out`。原来的 `MessageConf21` 保留，用来说明缺少这项义务时会怎样。

| 结论 | 定理 |
| --- | --- |
| 失步就是 `Astray`，不需要附加前提 | `FSH3Full.full_verdict` |
| 来源及时且属于本流、按流使用，就没有失步 | `FSH3Full.full_answers` |
| 正确、来源错误、使用错误三种执行都在其中 | `FSH3Full.full_there`、`FSH3Full.full_source`、`FSH3Full.full_use` |
| `len_cut`、`len_more`、`lucky_end` 满足其他全部规则，但不在其中 | `FSH3Full.full_out_of` |
| `quiet_end` 在其中，而不满足 `Prompted` | `FSH3Full.full_quiet` |
| 单调性、全部正式解释、两端分别证明后合成 | `FSH3Full.full_mono`、`FSH3Full.full_all_formal`、`FSH3Full.full_ends` |

**`len_cut` 与 `len_more` 是违反完成义务的对照执行。** 它们说明缺少这项义务会发生什么，不再是“双方完全合规仍会失步”的证据。

### `Content-Length` 不能决定 HTTP/3 消息是否完整

ReceivedContentLength = DeclaredContentLength 不能推出 MessageComplete。下面三条连接上，响应的 `Content-Length` 都是 3，客户端读到的字节完全相同，消息格式也都合格（`FSH3Full.length_not_whole`）：

| 执行 | 之后发生的事 | 宣告时消息是否完整 |
| --- | --- | --- |
| `FSH3Full.len_whole_` | 服务器写出 FIN，客户端随后宣告 | 完整 |
| `FSH3Entry.len_cut` | 客户端先宣告，服务器重置该流 | 不完整 |
| `FSH3Entry.len_more` | 客户端先宣告，服务器发送合格的尾部字段 | 不完整 |

这项结论只看连接，与来源怎样登记无关。可供 SK 单独整理。

<a id="fin-reset"></a>
### FIN 与 RESET_STREAM 的规范对应（FS-F15）

**条文允许什么。** 写方在“Data Sent”状态（FIN 已发出）仍可发送 RESET_STREAM（[9000 §3.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-3.1)）。读方可能在收齐全部数据之后才收到它，此时“An implementation is free to manage this situation as it chooses”（[§3.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-3.2)）。HTTP/3 另有规定：“Clients MUST NOT discard complete responses as a result of having their request terminated abruptly”（[9114 §4.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1)）；收到完整响应后流被取消，客户端 MAY 忽略取消并使用响应；只收到部分响应时，SHOULD NOT 使用（[§4.1.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1.1)）。

| 问题 | 回答 |
| --- | --- |
| 写方发出 FIN 与读方收到 FIN 是不是同一事件 | 不是。模型的 `XFin` 是写方写出，**读方收到 FIN 没有单独的事件** |
| FIN 之后再 RESET，会不会改变已经完成的消息 | 不会。已经读完并宣告的消息保持完整，宣告不落空（`FSH3Full.reset_late`、`FSH3Done.read_out_keeps`） |
| RESET 在宣告之前到来，但全部内容已经读完 | 可以宣告完整，有没有 `CEnd` 都一样（`FSH3Full.reset_after_fin`）。模型允许宣告，不强制；放弃也合规，与 §3.2 一致 |
| FIN 已写出、RESET 随后写出，而读方还没有读完 | 不能宣告完整。宣告违反 `Read_out`，并且有失步（`FSH3Full.fin_reset_part`） |
| 没有 FIN，只有 RESET | 永远不能宣告完整（`FSH3Full.reset_first`） |

**模型中各项怎样处理。**

| 项 | 处理 |
| --- | --- |
| `XReset` | 写方的事件，FIN 之后仍可发生。此后不再有字节到达，已到达的字节仍可读出 |
| `TRJust.Gone` | 有 RESET 并且没有 FIN。先 FIN 后 RESET 不算写方放弃了消息 |
| `CEnd` | 要求写方已写出 FIN、全部内容已读到。之后有没有 RESET 不影响 |
| `Read_out` | 同样只看写方的 FIN 与已读内容 |
| `FSH3Done.read_out_keeps` | 对以后的任何事件成立，包括 RESET |

**登记的抽象限制。** QUIC 的接收状态没有展开，以下情形无法区分，相关结论不应超出这个范围：

1. 读方已读完全部字节，写方的 FIN 已发出但没有送达，读方只收到 RESET。模型把它与“FIN 已送达”视为同一条连接，`Read_out` 成立。真实的读方此时没有依据知道消息已经完整，按 §4.1.1 SHOULD NOT 使用。**这正是 `Read_out` 只能作为联合义务的原因**；等待 FIN 的实现满足 `Prompted`，不受影响。
2. RESET 已写出但还没有到达读方。模型从写出时刻起就不再有新字节到达，而 §3.2 允许剩余数据在 RESET 之后到达。被排除的只是这种到达次序，没有得出它安全或不安全的结论。
3. RESET 携带的 Final Size 与错误码、读方对 RESET 的压制或延迟通知，没有进入模型。

## 六、正式接口：SD 2.2（FS59）

[SD 2.2](sd2-2.md) 已冻结，是当前正式的安全定义。HTTP/3 的正式入口是 `FSThree22.FullMessageConf22`，判定是 `FSH3Side.side3o`。它的适用域与第五节的 `FullMessageConf21` 相同：适用域只规定哪些执行合规，不含失步定义，两个版本的差别只在判定。

| 结论 | 定理 |
| --- | --- |
| 在正式入口上，失步就是 `FSJoinGap.Astray_open`，不需要附加前提 | `FSThree22.full22_verdict` |
| 在正式入口上，响应生成时请求已经存在，来源属于本流，按流使用：没有失步，也没有未定的结束位置 | `FSThree22.full22_safe` |
| 不含完成义务时：没有失步，当且仅当没有 `Astray_open`，并且声明没有落空（`Unmet`） | `FSThree22.final3_exact` |
| 未知帧先到、服务器随即作答的连接：SD 2.1 判为失步，这里没有来源错误 | `FSH3Entry.next_ahead` |

- **来源的时间条件变弱了。** 只要求生成响应时请求已经存在（`FSH3Entry.Timely_open`），不再要求 HEADERS 或 DATA 帧已经写出。
- **SD 2.2 对连接的要求由合规推出。** 它要求宣告完整之后，不再从同一条流读到内容（`TRExact3.Done_then`，属于 `Good3`）。完成义务 `Read_out` 推出它（`FSThree22.out_then`），`Good3` 的其余两项由两端合规推出（`FSThree22.out_good`）。违反完成义务的执行可以不满足它，例如 `FSH3Done.more_end`，所以 `final3_exact` 以它为前提。

**SD 2.1 只保留历史对应。** `FSH3Entry.msg_exact`、`msg_verdict`、`MsgWithin21` 等仍然成立，结论归属 SD 2.1。引用它们时按 [SD 2.2 的迁移规则](sd2-2.md)处理：

| 历史结论 | 单条 HTTP/3 连接 | 经过代理 |
| --- | --- | --- |
| 没有失步 | 满足 `Done_then` 时可以继承（`FSThree22.final3_old`）。写成 `Safe` 还要排除未定的结束位置，有 `Read_out` 时已经排除（`FSThree22.out_closed`） | 客户端一侧是 HTTP/3 时，须另外排除 `Newly_`，不能无条件继承（`FSFinalNine.final_split`） |
| 有失步 | 须排除 `FSJoinGap.Ahead`。每个响应都在请求消息开始之后生成时，它不出现（`FSThree22.timely_ahead`） | 须排除 `Some_edge` 与 `Some_ahead`（`FSFinalNine.final_kept`） |

## 七、两端的责任

| 义务 | 角色 | 能否只由这一端证明 | 连接能否看出 |
| --- | --- | --- | --- |
| 连接规则 `EndConf` | 各自 | 能 | 能 |
| `Asks` | 客户端 | 能 | 能 |
| `Shaped`、`KnownR`、`CautiousR` | 服务器 | 能 | 能 |
| `SentR` | 服务器，涉及实际方法 | 不能直接证明，可由 `CautiousR` 得到 | 能 |
| 提前响应的独立性 `FSH3Serve.Good` | 服务器 | 能，要对全部执行证明 | **不能** |
| 来源 `Timely_open`、`Own_stream` | 服务器 | 能，需要内部证据 | **不能** |
| 使用 `By_stream` | 客户端 | 能，需要内部证据 | **不能** |
| 完成义务 `Read_out`（Required） | 联合执行，由宣告方履行 | 不能直接证明，可由 `Prompted` 得到 | 能 |

<a id="delivery"></a>
## 八、三个版本的统一交付（FS60）

`theories/FSThree.v` 用 `delivery` 列出 SK 需要的各项，`Delivers` 说明已经证明了什么。SD 2.2 的三个正式实例在 `theories/FSThree22.v`，`FSThree` 中的 SD 2.1 实例只保留历史对应。各版本保留自己的执行与定义，没有强求相同的内部结构。

| 层次 | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- |
| **连接合规** | `FSInterp.Conf`；各端 `FSInterp.Conforms`，HEAD 义务 `FSInterp.HeadJoint` | `FSH2Conf.Conf`；各端 `FSH2Conf.EndConf` | `FSH3Conf.Conf`；各端 `FSH3Local.EndConf` |
| **消息合规** | 没有单独的定义。分帧与按方法的成帧已在 HF 的步骤中，方法与字段的其他语义没有形式化 | `FSH2Msg.Asks`、`FSH2Msg.Answers` | `FSH3Msg.Asks`、`FSH3Msg.Shaped`、`FSH3Msg.Answers` |
| **服务器行为合规** | **没有形式化**。只有单条执行上的作答时机（S₀、S₁、S₂） | **没有形式化**。作答前已读到请求头部（`FSH2Msg.knows_request`），但不依赖未到达内容这一点没有写成跨执行的性质 | `FSH3Early.Independent`、`FSH3Serve.Good` |
| **事务证据：来源** | `TRMade1.Made_in_turn` | `TRMade2.Grounded2`、`TRMade2.Own_source` | `FSH3Entry.Timely_open`、`HXMade3.Own_stream` |
| **事务证据：协议关联** | 按次序，由 `FSInterp.ClientConf` 推出；两端计数一致（`Counted_alike`）**要另外证明** | 流映射 `FSH2Resp.stream_map` | 流映射 `FSH3Resp.stream_map` |
| **事务证据：实际使用** | `TRMade1.Used_as_filed` | `TRMade2.By_filing` | `TRMade3.By_stream` |
| **事务证据：合法复用** | **没有形式化** | 登记约定的后果 `theories/FSH2Reuse.v`；合法条件没有形式化 | 登记约定的后果 `theories/FSH3Reuse.v`；合法条件没有形式化 |
| **完成义务** | 响应的边界由成帧决定，结束位置是否已定由 SD 2.2 的 `Unsettled` 处理 | 由 END_STREAM 确定，合规连接不会落空（`FSThree.h2_quiet`） | `FSH3Done.Read_out`，Required |
| **适用域（执行）** | `FSUse.Conf21` | `FSH2Entry.MessageConf21` | `FSThree22.FullMessageConf22` |
| **SD 2.2 判定（正式）** | `FSCandSide.side22`，`FSThree22.h1_final` | 沿用冻结定义，`FSThree22.h2_final` | `FSH3Side.side3o`，`FSThree22.h3_final` |
| **三种登记的见证（SD 2.2）** | `FSThree22.h1_three` | `FSThree22.h2_three` | `FSThree22.h3_three` |
| **连接不能恰好判定失步** | `FSThree22.h1_blind` | `FSThree22.h2_blind` | `FSThree22.h3_blind` |
| **上一行的范围** | 允许任意来源与使用登记的合规域，[不说明其他事](#blind-scope) | 同左 | 同左 |
| **没有未定的结束位置** | **要另外证明**：`FSCandState.Unsettled` 不成立（`FSThree22.h1_safe`） | 由合规推出（`FSThree22.h2_safe`） | 由合规推出（`FSThree22.h3_safe`） |
| **SD 2.1 判定（历史）** | `FSThree.h1_delivers` | `FSThree.h2_delivers` | `FSThree.h3_delivers` |

**每项性质的依据**

| 依据 | 内容 |
| --- | --- |
| 由 RFC 语义得到，已证明 | 两端对单元、字段与方法的理解一致；协议关联；HTTP/2 合规连接本身不显示失步（`FSThree.h2_quiet`） |
| 由端点提供证据 | 来源；实际使用；HTTP/3 的完成义务 `Read_out`，可由 `Prompted` 证明；HTTP/3 服务器的独立性 |
| 还没有形式化 | HTTP/1.1 与 HTTP/2 服务器行为的跨执行独立性；复用的合法条件；HTTP/1.1 的其他消息语义；推送、CONNECT 与 0-RTT |

**共同定理**（`FSThree22.h1_final`、`FSThree22.h2_final`、`FSThree22.h3_final`，各自的全部等级与读法）

| 字段 | 内容 |
| --- | --- |
| `d_verdict` | SD 2.2 失步，当且仅当连接本身显示失步，或者字节被用于错误的请求 |
| `d_own` | 来源正确、使用正确、两端计数一致，就没有字节被用于错误的请求 |
| `d_open` | 存在一条满足全部规则的连接，同时有三种执行：全部正确；只有来源错误；只有使用错误 |

由此得到两个对三版本都适用的结论：充分条件 `FSThree.safe_from`，以及 `FSThree.conn_blind`。两者对满足 `Delivers` 的任何实例成立；SD 2.2 的实例用上表的见证重新证明，没有直接继承 SD 2.1 的实例。其中 HTTP/1.1 一项借助 `FSCandSide.old_new`：在这条连接上没有 `Edge`，所以三种登记的判定可以逐个确定。

<a id="blind-scope"></a>
**`conn_blind` 的范围（FS-F16）。** 设 `E` 是合规执行域，内部的来源与使用可以任意登记，`π(e)` 是执行 `e` 的连接。定理证明的是：不存在性质 `P`，使得对 `E` 中每个 `e`，`P(π(e))` 当且仅当 `e` 没有失步。它**没有**证明：

- 某个具体实现的安全性无法从连接信息判断；
- 加入独立的实现约束之后，仍然不存在这样的判断；
- RFC 本身允许错误的内部来源或使用。条文对来源的要求是 [R-语义](fs-i-a.md#assoc)，它只是不能从连接上看出来。

三个实例中的判定就是 `FSFinalNine` 对各版本采用的判定（`FSThree22.h1_side`、`FSThree22.h2_side`、`FSThree22.h3_side`）。**这里给出的是登记层结论。** 真实事务归属安全还要求登记忠实反映程序行为，由实现另外证明，见 [SD 2.2 第三节](sd2-2.md)。

**经过代理时**，两侧每条连接都没有失步，余下的失步就只来自代理：取用的内容所属的上游请求不是替这个客户端请求发送的，或者取用得太早（`FSThree22.relay_rest`，九种组合）。前者的排除条件是协议转换的规则，归 FS-S9。

**差别集中在“连接本身是否显示失步”一项。** HTTP/2 上不会；HTTP/3 上当且仅当声明落空（`FSThree.h3_quiet`），正式入口中的连接不会（`FSThree22.h3f_quiet`）；只满足其他规则、提前宣告的连接会（`FSThree.h3_open`）；HTTP/1.1 取决于空闲 408 的读法与响应的结束位置（SD 2.1 上的已有结果是 `FSUse.formal_no`、`HSDSd21.s21_rest`，迁移时按第六节的规则处理，HTTP/1.1 的差异项是 `Edge`）。

`h2_delivers` 与 `h3_delivers` 取基本的字段检查参数；`d_verdict` 与 `d_own` 对任意参数成立（`FSThree.h2_laws`、`FSThree.h3_laws`）。

## 九、四个问题

**获得了什么新的 HTTP 安全知识。** 第一，在 HTTP/3 上，读够 `Content-Length` 所说的字节不能说明消息已经完整，必须等到流结束；提前认定完整时，总存在使它落空的合规后续。第二，三个版本有同一个结构性结论：遵守全部已建模的线上规则不足以保证响应归属，缺少的是来源与使用两项内部证据。第三，HTTP/3 的提前响应带来了 HTTP/1.1 已有的 HEAD 问题，HTTP/2 没有。

**适用于哪些现实软件、版本、配置和行为。** 结论说的是直连的两端，不涉及具体软件、版本或配置。用于实现时，要证明它的一端满足第七节中对应的义务。

**哪些经过证明，哪些依赖其他依据。** 写明定理名的结论都由 Rocq 证明，没有公理。条文与定义的对应依靠人工审查，分类来自用户裁决。没有做实验，也没有审查实现源码。

**未证明的假设会不会改变结论。** 有四处：

1. 读方收到 FIN 没有单独的事件，见[第五节的抽象限制](#fin-reset)。`Read_out` 因此是联合义务；用于实现时，要证明 `Prompted` 或直接证明联合执行满足它。
2. 各实现的来源登记采用哪一种约定，会改变涉及复用的裁决。
3. 本文的结论属于 SD 2.2 的登记层。登记若不忠实反映程序行为，结论不能用于该程序。
4. 半个帧的写出、推送、CONNECT、0-RTT 与错误码没有进入模型，对使用它们的连接没有结论。消息规则不约束方法为 CONNECT 的请求与响应的对应。

## 十、对现有登记的影响

- **FS-III（FS43–FS60）闭合。** FS-S6 完成，范围不含推送、隧道与 0-RTT。HSD-H3-G5 已裁决，`Read_out` 为 Required。
- FS-S7 的规范义务部分在 HTTP/2 与 HTTP/3 上都已完成。复用的合法条件（RFC 9111）没有形式化。
- FS-S8 的三个单连接版本有了统一接口。代理与协议转换归 FS-S9。
- HSD-H3-08 由 `MessageConf21` 处理，`Conf` 本身不变。
- SK-Q6-O1 现在有了判断所需的定义与见证，裁决由 SK 作出，本文不改动。

<a id="fs-f14-17"></a>
## 十一、评审整改（FS-F14 至 FS-F17）

| 编号 | 要求 | 结果 |
| --- | --- | --- |
| FS-F14 | 落实 G5 裁决，建立带完成义务的正式入口 | 已整改。[第五节](#g5)，`theories/FSH3Full.v`：`full_verdict`、`full_there`、`full_source`、`full_use`、`full_out_of`、`full_quiet` |
| FS-F15 | 核对 FIN 与 RESET 同 RFC 9000 的对应 | 已整改。[FIN 与 RESET_STREAM 一节](#fin-reset)，`reset_late`、`reset_after_fin`、`fin_reset_part`、`reset_first`；无法表达的情形已登记为抽象限制 |
| FS-F16 | 收紧 `conn_blind` 的结论范围 | 已整改。摘要、[第八节](#delivery)的交付表与[范围说明](#blind-scope)，以及 `theories/FSThree.v` 的说明 |
| FS-F17 | 接入 SD 2.2 正式接口，三个版本重新给出三种登记的见证 | 已整改。[第六节](#六正式接口sd-22fs59)与[第八节](#delivery)，`theories/FSThree22.v`：`FullMessageConf22`、`full22_verdict`、`full22_safe`；每个版本各有 `*_three`（三种登记的见证）、`*_final`、`*_blind`、`*_safe`。SD 2.1 的接口保留 |

复核命令：`dune build theories/FSH3Full.vo theories/FSThree22.vo theories/FSH3Ident.vo theories/FSH3Reuse.vo`。
