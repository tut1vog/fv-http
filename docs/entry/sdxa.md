<!-- 历史失步重新验证 SD-2.0-X-A：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1497 -->
- **历史失步重新验证 SD-2.0-X-A。** 47 个历史单元按四个独立维度登记：来源是否确立失步、证据强度、执行语义能写出多少、核心的结果。全部按定稿的失步定义核验。独立确认为失步的 22 个单元中，22 个的机制都使核心不成立，且都有实际报文的可达执行；没有确立误判或漏判。它们归为 13 种机制，12 种由核心的 `k_line` 识别，一种由 `k_answer` 识别，其余四项没有历史证据，所以不能当作召回率。各机制也都推出独立的失步定义，证明不引用核心（`TRHistDesync.length_unread_d`、`TRHistDesync.two_ends_d`、`TRHistDesync.head_length_d`）。两项都有不可删除的证据：有的执行只违反 `k_line`（`TRHistPart.only_line`）；PH-42 的执行只违反 `k_answer`，且独立定义判为归属失步（`TRHistOrder.order_desync`），这一结果已在正式的来源提取上重新锁定（`TRHistMade.made_alone`）。另有两项由现实的通信错误说明必要：`k_stray`（`TRNeed.stray_only`）与 `k_out`（`TRNeed.out_only`，服务端的作答规则须放宽）。`k_life` 在已声明的执行域内由其余五项推出（`TRLife.less_order`、`TRLife.less2`、`TRLife.less3`），去掉它的五项在三种协议的连接上仍与没有失步等价（`TRFive.five1`、`TRFive.five2`、`TRFive.five3`），所以不能称六项核心不可约；是否删除待用户裁决。历史机制只用报文的起止与读取位置陈述，不引用核心（`TRHistMech.length_unread`、`TRHistMech.pause`、`TRHistMech.head_length`、`TRHistMech.read_past`、`TRHistMech.inside`）；HTTP/2 前端与忽略长度的后端也有可达执行（`TRHistH2.h2_zero`）。只改变服务端读到的请求内容而方法不变时，核心在任意事件序列上不受影响（`TRHistView.view_sound`）。请求可以按任何规则写出之后，触发报文不合规的机制也有了可达执行，其中四个从 HTTP/2 帧开始（`TRHistAny.two_ends`、`TRHistAnyH2.wrong_length`）。写出方只写合规报文时，按任何宽松程度读取的一方都读到同一个结束位置（`TRHistOut.no_reader_differs`）。见 [`sd2-x-a.md`](sd2-x-a.md) 与总评价 [`sd2-x-a-report.md`](sd2-x-a-report.md)。

<!-- entry roadmap-done 2298 -->
| 历史失步重新验证 SD-2.0-X-A | 评估方法已通过验收：四维登记、按定稿的失步定义核验 47 项、混淆矩阵、历史机制的谓词与违反核心的定理、可达执行、写不出的机制、关键定理的固定类型 | `theories/TRHistMech.v`、`theories/TRHistOut.v`、`theories/TRHistEx.v`、`theories/TRHistH2.v`、`theories/TRHistView.v`、`theories/TRHistPart.v`、`theories/TRHistAny.v`、`theories/TRHistAnyEx.v`、`theories/TRHistAnyH2.v`、`theories/TRHistOrder.v`、`theories/TRHistDesync.v`、`theories/TRHistRsp.v`、`theories/TRNeed.v`、`theories/TRLife.v`、`theories/TRTwice.v`、`theories/TRHistMade.v`、`theories/TRFive.v`、`theories/TRFiveVia.v`、`theories/TRRelock.v`、`theories/TRHistSame.v`、`theories/TRHistCover.v`、`theories/TRHistLock.v`、[`sd2-x-a.md`](sd2-x-a.md) |

<!-- entry limitations-scope 3797 -->

- **历史失步重新验证（SD-2.0-X-A）**：历史资料到机制陈述的忠实性靠逐条事实核对，不在 Rocq 中。PH-43 中两种分帧字段并存的执行要求客户端读完后保留连接，标准读取方会关闭连接；只带长度字段的执行不需要这一点。没有单元写到其他用户受到的影响。单个服务端打乱响应次序只在放宽次序的执行中写得出，而且要按生成事件取响应来源（`TRMade.Sourced_`）；由写出次序推出来源时，核心看不出这种失步（`TRHistOrder.place_blind`）。逐项检查只针对代表性执行：`k_line` 与 `k_answer` 有必要性的证据，其余四项没有历史证据。服务端读到长度并等待时是否已经形成边界承诺，历史来源没有说明。`k_life` 的冗余在 HTTP/3 上要求 `TRFive.five3` 的前提；HTTP/2 与 HTTP/3 的事实提取把最终头部之后的内容都算作同一条响应，所以看不到一个流上有两个最终响应。缓存用存入的响应答复后来的请求也写不出，PH-16 因此未决。

<!-- entry theorems-lines 3897 -->

## 历史失步重新验证 SD-2.0-X-A

见 [`sd2-x-a.md`](sd2-x-a.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TRHistMech.other_end` | 服务端读取的请求与写出的请求起点相同、结束不同，则核心不成立 | 任意读取规则的执行 |
| `TRHistMech.length_unread`、`TRHistMech.pause`、`TRHistMech.radix`、`TRHistMech.coding_unknown` | 内容被当作下一个请求、暂停后继续、长度按八进制读取、编码名称不认识：核心不成立 | 同上 |
| `TRHistMech.over_read`、`TRHistMech.read_short` | 响应读过了下一个响应的开头，或一个响应被读作两个：核心不成立 | 任意事件序列 |
| `TRHistOut.no_reader_differs`、`TRHistOut.no_reader_waits` | 按 `Spec` 的任何宽松程度读出一个请求，得到的都是写出的那个的结束位置 | 任意读取规则的执行 |
| `TRHistOut.one_framing`、`TRHistOut.one_length` | 写出的请求不同时带编码与长度，也不带两个长度 | 同上 |
| `TRHistOut.given_whole`、`TRHistOut.answers_in_turn` | 响应同样如此；服务端按次序作答 | 同上 |
| `TRHistMech.inside`、`TRHistMech.beyond` | 服务端在报文中间结束并从那里开始读下一个请求，或越过报文的结束：核心不成立 | 任意读取规则的执行 |
| `TRHistAny.two_ends`、`TRHistAny.two_in_one` | 写出方与服务端按各自的读法得到不同的结束位置，或一个请求被读作两个：核心不成立 | 任意写出规则与读取规则的执行 |
| `TRHistAnyH2.wrong_length`、`TRHistAnyH2.wrong_coding`、`TRHistAnyH2.too_long`、`TRHistAnyH2.line_in_path` | 从 HTTP/2 帧开始，前端照抄错误的长度、编码或路径：可达，且上游连接的核心不成立 | 具体执行 |
| `TRHistPart.only_line` | 八个历史机制的执行只违反 `k_line`，删去它其余五项都成立 | 具体执行 |
| `TRHistPart.queue_answer` | 服务端把一个请求读成两个，此后客户端得到为别的请求产生的响应：`k_answer` 不成立；`k_line` 同时不成立，其余四项成立（`TRHistPart.queue_line`、`TRHistPart.queue_five`） | 具体执行 |
| `TRHistOrder.credited`、`TRHistOrder.credited_d` | 为一个请求生成的响应归给另一个请求：核心不成立，且按独立定义是归属失步 | 任意执行；响应来源取自生成事件，两端对该请求的起点一致 |
| `TRHistOrder.order_desync` | 打乱响应次序的四个执行可达，是失步，且只违反 `k_answer` | 具体执行，服务端可按任意次序作答 |
| `TRHistOrder.turn_core`、`TRHistOrder.order_fine` | 按次序交付时，无论先处理哪个请求，核心都成立，也没有失步 | 具体执行 |
| `TRHistDesync.two_ends_d`、`TRHistDesync.two_in_one_d`、`TRHistDesync.length_unread_d`、`TRHistDesync.pause_d`、`TRHistDesync.radix_d` | 历史机制使请求的边界不一致：按独立定义是失步 | 任意规则的执行 |
| `TRHistDesync.head_length_d`、`TRHistDesync.interim_open_d`、`TRHistDesync.read_past_d`、`TRHistDesync.second_inside_d` | 历史机制使响应的边界不一致：同上 | 任意事件序列 |
| `TRHistDesync.waits_fine`、`TRHistDesync.view_fine` | 单纯等待、把同样的八位组读成另一个请求：不是失步 | 具体执行 |
| `TRHistDesync.view_d` | 把服务端读到的请求换成方法相同的任何请求，是否失步不变 | 任意事件序列 |
| `TRHistRsp.unframed`、`TRHistRsp.unframed_d` | 网关原样写出的响应被客户端按其字段提前结束，余下的当作下一个响应：核心不成立，且是失步 | 任意事件序列 |
| `TRHistRsp.zero_run`、`TRHistRsp.taken_for_next` | 长度为 0 而内容是另一个响应：标准读取规则下可达，内容被算作第二个请求的响应 | 具体执行，网关不检查分帧字段 |
| `TRNeed.stray_run`、`TRNeed.stray_only`、`TRNeed.stray_desync` | 服务端主动给出的 408 被客户端当作在途请求的响应：标准规则下可达，是归属失步，且只违反 `k_stray` | 具体执行 |
| `TRNeed.out_run`、`TRNeed.out_only`、`TRNeed.out_desync` | 对 CONNECT 的 200 之后只有客户端离开 HTTP：可达，是状态失步，且只违反 `k_out` | 具体执行，服务端可把任何最终响应当作普通响应写出 |
| `TRNeed.life_always` | 单条 HTTP/1.1 连接上 `k_life` 总成立 | 任意规则的执行 |
| `TRNeed.unread_fine`、`TRNeed.open_fine` | 408 到达而尚未被当作响应、两端都离开 HTTP：核心成立，不是失步 | 具体执行 |
| `TRLife.less_order`、`TRLife.less2`、`TRLife.less3` | 六项核心与去掉 `k_life` 的五项等价 | 分别为 HTTP/1.1 的执行（任意规则与次序）、HTTP/2 的任意事件序列、HTTP/3 且客户端读到的帧不为空 |
| `TRLife.life_joined`、`TRLife.life_whole` | 各跳的 `k_life` 成立，则代理组合的整体成立 | 任意两种版本的组合 |
| `TRLife.twice_life` | 脱离执行时，其余五项推不出 `k_life` | 一组抽象事实，不来自任何执行 |
| `TRTwice.five_enough`、`TRHistMade.five_enough_u` | 去掉 `k_life` 的五项成立，就没有失步；不限制一个请求有几个最终响应 | 每个已发生的行为都有相应的声明（`TRTwice.Backed`）；没有逐个证明各协议的提取满足它 |
| `TRFive.five1`、`TRFive.five2`、`TRFive.five3` | 五项成立当且仅当没有失步，失步包括无来源的消费 | 分别为 HTTP/1.1、HTTP/2、HTTP/3 的单条连接；HTTP/1.1 要求规则满足 `TRMade.Plain_`，HTTP/3 要求 `TRExact3.exact3` 的三项前提 |
| `TRFiveVia.six_whole`、`TRFiveVia.six_nine`、`TRFiveVia.six_made` | 代理组合上，五项核心与加上 `Life` 的六项等价 | 每条连接上 `k_line` 推出 `Life`；九种版本组合（HTTP/3 一侧要求读到的帧不为空）与按任意次序作答的上游 |
| `TRFiveDomain.told_exact`、`TRFiveDomain.each_needed` | 五项核心成立当且仅当没有失步；对每一项都有一个执行，独立定义判为失步，且仅违反这一项 | 同一个执行域：HTTP/1.1 代理，上游的规则、配置与次序固定，代理怎样转交不作限制；来源取自生成事件，计入边界承诺 |
| `TRFiveDomain.proxy_in` | 对指定的客户端与服务端配置，HF 标准的 HTTP/1.1 代理执行都可嵌入上述执行域，八位组与各报文的来源不变 | 下游 `cl2`、`px`，上游 `cx`、`origin2`；没有覆盖任意配置 |
| `TRHistMade.made_alone`、`TRHistMade.made_fine` | PH-42 的四个执行在正式的来源提取上是失步，仅违反 `k_answer`；三个对照没有失步 | 具体执行 |
| `TRHistMade.all_sourced`、`TRHistMade.order_u_same` | HTTP/1.1 连接上没有无来源的单位，所以 D(e) 的修订不改变那里的判定 | 读取规则满足 `Solid`，写出的报文不为空 |
| `TRTwice.twice_calm` | 一个请求有两个最终响应、两端完全一致：`k_life` 不成立，其余五项成立，没有失步 | 一组具体的事实与行为，不来自现有的执行 |
| `TRRelock.relock_line`、`TRRelock.relock_answer`、`TRRelock.relock_stray`、`TRRelock.relock_out` | 加上服务端的边界承诺之后，四个见证仍各自仅违反一项 | 任意读取规则；后三个的执行里没有承诺 |
| `TRHistOrder.no_judge_once` | 两个执行使用同一条次序规则，事件与终态也相同，仍然一个是失步、另一个不是 | 规则为每个请求至多回答一次；判定可以是任意命题 |
| `TRHistSame.same_length`、`TRHistSame.same_pieces`、`TRHistSame.same_trailer`、`TRHistSame.same_head` | 与失步执行相同的客户端与八位组，由读法一致的服务端读取：可达，核心成立，没有失步 | 具体执行，到服务端取走请求为止 |
| `TRHistSame.settled_fine` | 服务端取走的都是请求的开头、当作整条的正是整个请求，则核心成立且没有失步 | 只写出并取走过请求的事件序列 |
| `TRHistCover.meant_split`、`TRHistCover.meant_short`、`TRHistCover.meant_pieces`、`TRHistCover.meant_long`、`TRHistCover.late_answer` | 其余六个触发报文不合规的单元的对照：可达，核心成立，没有失步，加上边界承诺后也如此 | 具体执行；前四个的服务端按写出方的方式确定结束位置，只是逻辑上的对照 |
| `TRHistCover.cover_core`、`TRHistCover.cover_calm` | 在 `Like` 规定的事件结构、分段长度及服务端请求边界不变时，替换请求内容不改变 `Core (Wire t)` 与 `Desync (deeds1 t)` 的判定 | HTTP/1.1 单条连接，满足 `Like` 的两个事件序列；不包括带边界承诺的 `deeds_` |
| `TRHistOrder.source_kept` | 每个写出的响应都保留一条来源事实，包括请求正文读完之前给出的响应 | 任意规则与任意次序的执行 |
| `TRHistOrder.same_seen`、`TRHistOrder.no_judge` | 两端事件与终态相同的两个执行，一个是归属失步，另一个不是；只看这些的判定不可能对全部执行正确 | 具体执行；判定可以是任意命题 |
| `TRHistView.view_sound` | 把服务端读到的请求换成方法相同的任何请求，核心成立与否不变 | 任意事件序列 |
| `TRHistEx.view_core` | 服务端把同样的八位组读成另一个 GET 请求并作答，核心成立 | 具体执行，任意的另一个请求 |
| `TRHistEx.waits_core` | 服务端读到长度并等待内容，而报文已经结束，核心成立；单纯等待不算失步 | 具体执行 |
| `TRHistH2.h2_zero` | HTTP/2 客户端、合规降级、忽略长度的后端：可达，且上游连接的核心不成立 | 具体执行 |
