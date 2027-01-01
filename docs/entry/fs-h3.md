<!-- entry results-main 2035 -->

- **HTTP/3 的连接合规与四种作答时刻已进入联合执行（FS-III-A，已闭合）。** 客户端与服务器各有只看自己事件的合规定义，两端分别合规即可推出双方对单元与字段的理解一致，包括 SETTINGS 尚未读到的部分执行（`FSH3Conf.conf_consistent`）。服务器何时可以作答的四种候选严格嵌套（`FSH3Runs.timing_chain`）。“提前响应不依赖未收到的内容”写成两条执行的比较，并证明它不能写成单条执行的性质（`FSH3Early.independent_iff`、`FSH3Peek.no_trace_property`），所以只看一条连接无法判断服务器是否遵守它。合规仍不保证响应归属（`FSH3Use.conf21_open`）。客户端先发送未知类型的帧时，只要客户端使用了响应，SD 2.1 就会把一类合规且无歧义的提前响应判为失步（`FSH3Use.ahead_astray`），即使服务器满足上述独立性（`FSH3Serve.ahead_served`），这是定义与读法不相容，不是协议缺陷。见[报告](fs-iii-a.md)。

<!-- entry theorems-lines 4535 -->
## HTTP/3 的连接合规与提前响应（FS-III-A）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSH3Conf.conf_front`、`FSH3Conf.ends_conf` | 合规对执行的开头封闭；两端分别合规即可合成 | 无 |
| `FSH3Conf.conf_consistent`、`FSH3Conf.conf_sound` | 读到的单元与字段就是对端写出的 | 两端合规 |
| `FSH3Conf.conf_fit` | 合规执行属于 `HSH3Fit.H3Fit` | 两端都已读到 SETTINGS |
| `FSH3Runs.conf_exact`、`FSH3Runs.conf_exact_sets`、`FSH3Runs.timing_chain` | 各种等级与读法之间的包含关系完全确定；四种读法严格嵌套 | 无 |
| `FSH3Runs.there_is` | 完整的请求、响应、GOAWAY 与关闭存在 | 每种等级与读法 |
| `FSH3Src.up_`、`FSH3Src.read_iff` | 任何连接可带任何来源；G-读取 恰好是存在“本流且已读到”的来源登记 | 后者要求在 G-字节 下合规 |
| `FSH3Stage.moments_nest`、`FSH3Peek.moments_apart` | 打开、到达、读取、解码、应用处理依次蕴含，并且互不相同 | 服务器合规 |
| `FSH3Early.acts_local`、`FSH3Early.duty_blind` | 服务器可做的动作与合规的动作只取决于它的局部可见历史 | 两次传输执行 |
| `FSH3Early.independent_iff` | 独立的服务器恰好是由可见历史与动作的关系给出的服务器 | 服务器对开头与他方事件封闭 |
| `FSH3Early.not_come_blind`、`FSH3Early.not_sent_blind` | 未到达、未发送的内容不影响响应决定 | 服务器独立 |
| `FSH3Peek.peeks_dependent`、`FSH3Peek.no_trace_property` | 有不独立的服务器；独立性不是单条执行的性质 | 无 |
| `FSH3Serve.conf_served`、`FSH3Serve.ahead_served` | 每条合规连接都来自某个独立且每个动作都合规的服务器；SD 2.1 多报的那条连接也是 | 服务器一端合规 |
| `FSH3Order.sets_exact`、`FSH3Order.order_exact` | 本端 SETTINGS 先于消息帧这项限制去掉了哪些执行；读法与等级的包含关系不受它影响 | 无 |
| `FSH3Use.conf21_verdict`、`FSH3Use.conf21_open` | 合规连接上 SD 2.1 的失步就是 `Astray`；合规不蕴含没有失步 | 前者要求 `Prompted` |
| `FSH3Use.timely_fine`、`FSH3Use.read_fine`、`FSH3Use.ahead_astray` | 来源及时、属于本流、按流使用时没有失步；G-读取 下总有这样的来源，G-字节 下不一定 | 见陈述 |

<!-- entry limitations-scope 4215 -->
- **HTTP/3 的连接合规（FS-III-A）**：没有服务器推送、CONNECT、0-RTT 与错误码，连接合规不检查消息内帧的次序与消息格式（带消息格式的入口见 FS-III-B）。FIN、RESET 与 STOP_SENDING 没有到达事件，客户端只写出半个帧的情形无法表示。SHOULD 等级只检查关闭前的 GOAWAY。本端 SETTINGS 先于消息帧写出是执行域限制，条文没有直接规定这个次序，去掉它不影响已有结论（`FSH3Order.sets_exact`）。完整的见证只用静态表。连接合规不含宣告消息完整的义务（HSD-H3-G5 裁决后由 `FSH3Full.FullMessageConf21` 加入），所以 `FSH3Use.conf21_verdict` 以 `Prompted` 为前提。提前响应的独立性是服务器的义务，不在连接合规之内，各实现都要单独证明。在 G-字节 与 G-流 下，SD 2.1 对只收到未知帧时的作答判为失步，这样的判定不能当作协议缺陷。见 [`fs-iii-a.md`](fs-iii-a.md)。

<!-- entry roadmap-done 2817 -->
| FS-III-A：HTTP/3 的连接合规与多解释 | 客户端与服务器的合规入口、四种作答时刻、提前响应的独立性、SD 2.1 接口 | [报告](fs-iii-a.md) |

<!-- entry architecture-relations 7855 -->
| HTTP/3 每一端的合规 → 联合执行 → SD 2.1 | 已证：两端分别合规即可合成（`FSH3Conf.ends_conf`），SD 2.1 的判定另需 `Prompted` | `theories/FSH3Local.v`、`theories/FSH3Conf.v`、`theories/FSH3Runs.v`、`theories/FSH3Src.v`、`theories/FSH3Use.v`、`theories/FSH3Order.v` | 消息格式、推送与隧道 |
| HTTP/3 服务器的局部可见历史 → 提前响应的独立性 | 已证：独立性等价于由可见历史决定动作（`FSH3Early.independent_iff`） | `theories/FSH3Stage.v`、`theories/FSH3Early.v`、`theories/FSH3Peek.v`、`theories/FSH3Serve.v` | 对端 RESET 与 STOP_SENDING 的到达 |

<!-- entry guide-paths 9265 -->
- 想知道 HTTP/3 服务器可以多早作答、为什么“不依赖未收到的内容”不能从一条连接上看出来：读 [`fs-iii-a.md`](fs-iii-a.md)，定义在 `theories/FSH3Early.v`，反例在 `theories/FSH3Peek.v`。

<!-- entry results-main 2036 -->

- **HTTP/3 满足全部已建模的连接与消息规则，仍不保证响应归属；“已读够 `Content-Length`”也不等于消息已经完整（FS-III-B）。** 合规定义 `FSH3Full.FullMessageConf21` 包含消息规则与完成义务：宣告消息完整时，流必须已经结束并且已经读完（`FSH3Done.Read_out`，HSD-H3-G5 裁决为 Required）。在它上面，SD 2.2 失步就是有字节被用于错误的请求（`FSThree22.full22_verdict`）。读方在写方结束流之前宣告完整时，总有合规的后续使它失步（`FSH3Done.hasty_breaks`），长度相符也不例外（`FSH3Full.length_not_whole`）。这项义务涉及两端，读方单凭本地状态不能判断（`FSH3Full.read_out_not_local`）；等到传输层告知流结束再宣告，就能满足它（`FSH3Full.prompted_full`）。见[报告](fs-iii-b.md)。
- **三个 HTTP 版本以同一个接口交付给组合证明（FS-III-B）。** HTTP/1.1、HTTP/2、HTTP/3 各有一条满足全部已建模规则的连接，同时有正确、来源错误、使用错误三种执行（`FSThree22.h1_final`、`FSThree22.h2_final`、`FSThree22.h3_final`，判定采用 SD 2.2），所以在允许任意内部来源与使用登记的合规执行域上，没有只看连接的性质能恰好挑出没有失步的执行（`FSThree22.h1_blind`、`FSThree22.h2_blind`、`FSThree22.h3_blind`）。这不是说某个具体实现的安全性无法判断，也不是说 RFC 允许错误的来源或使用。服务器提前响应的独立性见 [FS-IV](fs-iv.md) 与 [FS-IV-B](fs-iv-b.md)。

<!-- entry theorems-lines 4536 -->
## HTTP/3 的消息语义、完成条件与三版本接口（FS-III-B）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSH3Ident.moments_apart`、`FSH3Ident.arrived_opened`、`FSH3Ident.knows_begun` | 流创建、请求开始、请求到达、消息开始、方法已知五个时刻的蕴含与分离 | 见陈述 |
| `FSH3Ident.byte_opened`、`FSH3Ident.allowed_not_made` | G-字节 下服务器作答时请求已存在；允许作答不决定来源 | 连接合规 |
| `FSH3Msg.cautious_sent`、`FSH3Msg.sent_known`、`FSH3Entry.blind_apart` | 方法约束的三种读法依次包含；前两种在 G-字节 下不同 | 两端理解一致 |
| `FSH3Msg.method_same`、`FSH3Entry.msg_answers` | 服务器解码出的方法就是客户端发出的；写完的响应是对该方法的合格响应 | 消息合规，方法不是 CONNECT |
| `FSH3Entry.msg_there`、`FSH3Entry.msg_source`、`FSH3Entry.msg_use` | 消息合规下有正确的执行，也有只因来源或只因使用出错的失步 | 每个等级、读法与规则 |
| `FSH3Entry.msg_ends`、`FSH3Entry.cautious_ends` | 每一端分别证明后可以合成 | 见陈述 |
| `FSH3Done.done_exact`、`FSH3Done.unmet_exact` | 没有失步 ⇔ 没有 `Astray` 且声明没有落空；后者就是连接本身不显示失步 | 两端理解一致 |
| `FSH3Done.told_out`、`FSH3Done.out_unmet`、`FSH3Done.told_strict`、`FSH3Done.out_strict` | 三级完成条件严格嵌套 | 见陈述 |
| `FSH3Done.hasty_breaks`、`FSH3Done.read_out_keeps` | 过早宣告总有使它落空的合规后续；已读完之后宣告不会落空 | 见陈述 |
| `FSH3Entry.msg_done`、`FSH3Full.length_not_whole` | 长度相符、消息格式合格，违反完成义务的两条连接必然失步；读到相同字节而流已结束的连接是完整的 | 无 |
| `FSH3Full.full_verdict`、`FSH3Full.full_there`、`FSH3Full.full_source`、`FSH3Full.full_use`、`FSH3Full.full_out_of` | 带完成义务的正式入口：失步就是 `Astray`；三种执行都在其中，提前宣告的不在 | 每个等级、读法与规则 |
| `FSH3Full.read_out_not_local`、`FSH3Full.prompted_ends`、`FSH3Full.prompted_full` | 完成义务不能由两端的本地检查恰好得到；`Prompted` 可以，并且足够 | 见陈述 |
| `FSH3Full.reset_after_fin`、`FSH3Full.fin_reset_part`、`FSH3Full.reset_first` | FIN 之后再 RESET：已读完的消息仍完整，没有读完的不完整 | 见陈述 |
| `FSH3Resp.stream_split`、`FSH3Resp.exempt_marked` | `By_stream` 分解为协议关联与实际使用；§2.4 的例外落在标明的流上 | 无 |
| `FSH3Reuse.use_exact`、`FSH3Reuse.retag_exact`、`FSH3Reuse.content_strays`、`FSH3Reuse.recipient_fine` | 单个响应的来源登记与失步的关系 | 见陈述 |
| `FSThree22.full22_verdict`、`FSThree22.full22_safe`、`FSThree22.final3_exact` | HTTP/3 正式入口上 SD 2.2 失步就是来源或使用错误；端点证据齐全时没有失步，也没有未定的结束位置；不含完成义务时的精确条件 | 最后一项要求 `Done_then` |
| `FSThree22.final3_old`、`FSThree22.timely_ahead`、`FSH3Entry.next_ahead` | 与 SD 2.1 的差异；SD 2.1 误判的连接没有来源错误 | 见陈述 |
| `FSThree22.h1_final`、`FSThree22.h2_final`、`FSThree22.h3_final`、`FSThree.safe_from`、`FSThree.conn_blind` | 三个版本在 SD 2.2 上的共同接口与两个共同结论 | `conn_blind` 的范围是允许任意来源与使用登记的合规域 |
| `FSThree22.h1_three`、`FSThree22.h2_three`、`FSThree22.h3_three`、`FSThree22.h1_blind`、`FSThree22.h2_blind`、`FSThree22.h3_blind` | 每个版本同一条连接上的三种登记，直接按 SD 2.2 判定；因此连接不能恰好判定失步 | 同上 |
| `FSThree22.h1_safe`、`FSThree22.h2_safe`、`FSThree22.h3_safe` | 端点证据齐全时的登记层安全 | HTTP/1.1 另需没有未定的结束位置 |
| `FSThree22.relay_rest` | 九种代理组合中，各连接都没有失步时，余下的失步只来自代理 | 见陈述 |
| `FSThree.h1_delivers`、`FSThree.h2_delivers`、`FSThree.h3_delivers` | SD 2.1 上的同一接口，保留历史对应 | 无 |
| `FSThree.h2_quiet`、`FSThree.h3_quiet`、`FSThree.h3_open` | 连接本身是否显示失步：HTTP/2 不会，HTTP/3 取决于完整声明 | 连接合规 |

<!-- entry limitations-scope 4216 -->
- **HTTP/3 的消息语义与三版本接口（FS-III-B）**：没有推送、CONNECT、0-RTT 与错误码；只写出半个帧的客户端无法表示，结论不覆盖任意字节前缀。来源（`Timely_open`、`Own_stream`）与使用（`By_stream`）仍是端点前提，要由实现提供证据。完成义务 `FSH3Done.Read_out` 属于联合执行，包含写方的 FIN，实现要证明 `Prompted` 或直接证明联合执行满足它。读方收到 FIN 或 RESET 没有单独的事件：FIN 已发出而未送达、读方只收到 RESET 的情形，与 FIN 已送达无法区分；RESET 之后才到达的数据也无法表示。`FSThree.conn_blind` 只对允许任意来源与使用登记的合规域成立，不对具体实现下结论。复用的合法条件（RFC 9111）没有形式化。服务器提前响应的独立性在 HTTP/1.1 与 HTTP/2 上没有对应定义。这里的结论属于登记层，登记与程序实际行为的对应由实现另外证明。见 [`fs-iii-b.md`](fs-iii-b.md)。

<!-- entry roadmap-done 2818 -->
| FS-III-B：HTTP/3 的消息语义、请求关联与三版本接口 | 消息合规入口、完成义务（HSD-H3-G5 已裁决）、SD 2.2 正式接口与三版本统一交付；下一步是 FS-S9 | [报告](fs-iii-b.md) |

<!-- entry architecture-relations 7856 -->
| HTTP/3 消息规则 → 联合执行 → SD 2.2 | 已证：失步的精确条件（`FSThree22.full22_verdict`），来源与使用由端点提供 | `theories/FSH3Msg.v`、`theories/FSH3Done.v`、`theories/FSH3Ident.v`、`theories/FSH3Resp.v`、`theories/FSH3Reuse.v`、`theories/FSH3Entry.v`、`theories/FSH3Full.v` | FIN 与 RESET 的到达，复用的合法条件 |
| HTTP/1.1、HTTP/2、HTTP/3 的合规 → 统一接口 → SK | 已证：三个版本在 SD 2.2 上都满足 `FSThree.Delivers` | `theories/FSThree.v`、`theories/FSThree22.v` | HTTP/1.1 与 HTTP/2 的提前响应独立性 |

<!-- entry guide-paths 9266 -->
- 想知道 HTTP/3 读方何时可以认定消息完整：读 [`fs-iii-b.md` 第五节](fs-iii-b.md#g5)，证明在 `theories/FSH3Done.v` 与 `theories/FSH3Full.v`。
- 想从任一 HTTP 版本的合规开始证明组合安全：从 `theories/FSThree22.v` 与 [`fs-iii-b.md` 第八节](fs-iii-b.md#delivery)开始。
