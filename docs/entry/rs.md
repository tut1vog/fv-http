<!-- 参考实现与统一安全定义的对应 RS：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1496 -->
- **参考实现与 HCC-X 的对应 RS（RS01–RS10）。** REF 的三个封闭系统投影到冻结的 HCC-X v0.1。任意可达执行都不被判为违反：HTTP/1.1 连同代理的两跳与转发关联（`RSTwo.closed_two`），HTTP/2（`RSH2.h2_agrees`），HTTP/3（`RSH3.h3_agrees`）。完成且目标有身份的执行判为 Safe（`RSVerdict.closed_safe`、`RSH2.h2_fulfils`、`RSH3.h3_fulfils`），已证明缺少完整性事实的执行判为 Gap（`RSVerdict.stands_open`、`RSH2.h2_open`、`RSH3.h3_open`）；其他执行要用精确判据另行判定。投影不以无违反为前提，调换归属会被判为冲突，内容相同也不例外（`RSEx.crossed`）。一条源站正确拒绝残缺请求的执行，在 HCC-X 示例抽取下为 Viol，在本投影下为 Gap（`RSEx.cut_head_apart`）；SD-II 线裁定采用本投影的登记方式。见 [`rs-v1.md`](rs-v1.md)。
- **HTTP/1.1 的安全结论与状态码 RS-II（RS11–RS20）。** 封闭系统两跳的裁决有不提状态码的精确判据：每个请求在它走过的每一跳上都走完则为 Safe，否则为 Gap（`RSWhole.closed_exact`）。除十二个例外状态码以外，收到符合条件的最终响应足以建立 Safe。例外集合中的状态码需要进一步检查通信事实，其中 502 已证明不能单独决定裁决。（`RSStatus.told_safe`、`RSStatusEx.near_same`）不存在只看用户与代理两处的全部状态和事件、又能对每条执行正确裁决的函数（`RSStatusEx.no_near_verdict`）。见 [`rs-ii-v1.md`](rs-ii-v1.md)。
- **对应历史与裁决稳定性 RS-III（RS21–RS30）。** 对 HTTP/1.1 封闭系统的同一次执行，只要求八位组一致、行为被 HF 允许的历史可以得到不同裁决（`RSTwoWays.two_ways`）。历史再与程序自己读完的请求一致，就称为忠实；忠实历史总存在，同一次执行的忠实历史裁决相同，且由一个只看执行、可判定的条件决定（`RSFaithful.faithful_exists`、`RSFaithful.verdict_stable`、`RSFaithful.faithful_exact`）。见 [`rs-iii-v1.md`](rs-iii-v1.md)。
- **对 SD-TR 的独立验证 RS-IV（RS31–RS40）。** 把 HTTP/1.1 封闭系统的执行翻译成 SD-TR-I（`e468f383`）的提交序列。事务机能走完，当且仅当每个给出答复的源站都已读完请求（`RSCommit.follows_iff`）。在源站不提前答复的限定域内，用户与代理的记录足以判定事务是否了结；这没有证明记录本身能识别源站是否提前答复。域内 HCC-X 判 Safe 的执行 SD-TR 也判 Safe（`RSApart.patient_verdict`、`RSApart.hcc_safe_sound`）。源站提前答复的两条可达执行为 `¬OK`，但响应没有错配（`RSApart.hasty_reached`）：候选在首轮的域外过严，SD-TR 线将提出扩展方案（RS-T1）。见 [`rs-iv-v1.md`](rs-iv-v1.md)。
- **近端记录能否判定事务性质 RS-V（RS41–RS50）。** 源站可能提前答复时，用户与代理的记录不足以判定 SD-TR-I 的 `OK`：两条可达执行记录相同，一条满足，另一条不满足（`RSBlind.blind_pair`）。不足只出现在代理没有读到答复的连接上，每条补一位源站事实就够（`RSBlind.bits_enough`）。改用 SD-TR 的提前答复候选后，每条可达执行都被接受，同样的记录就足够（`RSEarly.early_follows`、`RSEarly.early_enough`）。见 [`rs-v.md`](rs-v.md)。
- **独立归属事实与候选回归 RS-VI（RS51–RS60）。** 判定首轮的 `OK`，在用户与代理的记录之外只需补全局一位，且不能更少（`RSBit.one_bit_enough`、`RSBit.one_bit_least`）。REF 用户收到的每条最终响应都属于它的请求，这一事实的定义不使用任何候选（`RSRight.rightful_all`）。REF 的执行整理成回归接口，候选须接受全部正确历史并拒绝错配（`RSRegress.regression`、`RSRegress.early_passes`）；恒答“是”的判定只能通过前一项，通过两项也不等于候选充分。见 [`rs-vi.md`](rs-vi.md)。
- **`Judge` 在参考实现上成立（SD-TR-IV 的 TR33、TR34，REF 一侧）。** REF 的 HTTP/1.1 可达执行，都有登记属实的 SD-TR 状态与之对应，并满足 `Judge`、`Right` 与 `BoundaryOK`；对应的执行由 REF 历史构造，登记属实是结论，不再是假设；读取量与写出量任取，因此覆盖实际取值，尚无逐事件相等的投影定理（`RSGround.ground_run`、`RSJudge.ground_all`）。提前的 413、残缺请求的 400 与三条 502 都重新检查过（`RSJudge.judge_again`）。这只说明规约不误拒 REF。见 [`rs-judge.md`](rs-judge.md)。

<!-- entry theorems-lines 3896 -->

## 参考实现与 HCC-X 的对应 RS（RS01–RS10）

见 [`rs-v1.md`](rs-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RSExact.request_exact`、`RSExact.response_exact` | 严格 profile 接受的八位组，任何 profile 读出的消息都与它相同；不涉及剩余字节、连接状态与后续执行 | 无 |
| `RSTwo.closed_two` | HTTP/1.1 封闭系统的每条执行，存在与其历史对应的代理与源站状态，使两跳观察良构且没有任何一类 `TConflict` | 用户的连接从头开始 |
| `RSRelay.closed_agrees` | 每条 HTTP/1.1 连接无冲突，裁决等价于每个请求都走完 | 同上 |
| `RSConv.asked_on`、`RSConv.answered_on` | 参考代理的转发满足冻结的 `XTwo.fwd1` | 请求已读入并转发 |
| `RSTwo.replaced_so` | 登记为已替换的上游响应，确由代理的规则拒绝、由代理自己的最终响应顶替，且没有被转发 | 代理账目为 `Linked` |
| `RSVerdict.closed_safe` | HTTP/1.1 两跳观察为 `TSafe` | 每个请求得到 2xx，目标有身份且为 origin-form，代理没有多开连接 |
| `RSVerdict.stands_open` | 任一跳有交换没有走完即为 `TGap` | 同 `closed_two` |
| `RSH2.h2_agrees`、`RSH2.h2_verdict`、`RSH2.h2_fulfils` | HTTP/2 封闭系统无冲突，裁决的等价条件，完成即 `SafeHF` | 完成的结论需要目标有身份 |
| `RSH3.h3_agrees`、`RSH3.h3_verdict`、`RSH3.h3_fulfils` | HTTP/3 封闭系统，同上 | 同上 |
| `RSEx.refused_viol`、`RSEx.cut_head_apart` | 被拒绝并已答复的消息在 `XOneH13.h1obs` 下为 Viol；同一条可达执行在本投影下为 Gap | 无 |
| `RSEx.refused_read`、`RSEx.idle_unread` | 被拒绝的消息登记为读到过、内容未知的请求；没有请求来源的 408 不登记为请求 | 后者是 HF 的执行，不属于 REF |
| `RSWhole.closed_exact` | HTTP/1.1 两跳为 `TSafe` 当且仅当每个请求在每一跳上走完，否则为 `TGap`；存在性结论 | 用户的连接从头开始 |
| `RSStatus.told_safe` | 每个请求收到的最终状态码不在 `RSStatus.untold` 的 12 个之内，则为 `TSafe` | 同上，且目标有身份、为 origin-form |
| `RSFate.closed_kept`、`RSFate.joint_kept` | 用完的上游连接恰有三种结局：转发、由 502 顶替、没有最终响应而答 502 | 后者允许对端为任意 HF 机器 |
| `RSStatus.answered_how` | 服务器的最终响应对应完整读取、已拒绝或只凭请求头作答的请求 | 服务器不会空闲超时 |
| `RSStatus.answers_asked`、`RSStatus.own_answers` | 每条响应都有读到过的请求；代理自产响应属于代理读到的请求，不会与转发的混淆 | 封闭系统 |
| `RSStatusEx.near_same` | 两条可达执行，用户与代理的状态和事件全同，同为 502；前者的每组对应历史为 `TGap`，后者的每组为 `TSafe` | 对应历史满足 `stands` 与 `Kept` |
| `RSStatusEx.no_near_verdict` | 没有只依赖用户与代理所知的函数，能对每条可达执行说对裁决 | 无 |
| `RSTwoWays.two_ways` | 同一条可达执行，两组满足 `stands` 与 `Kept` 的历史，一组 `TSafe`，一组 `TGap` | 无 |
| `RSFaithful.faithful_exists` | 每条 HTTP/1.1 可达执行有忠实历史 | 用户的连接从头开始 |
| `RSFaithful.faithful_exact`、`RSFaithful.verdict_stable` | 忠实历史为 `TSafe` 当且仅当执行满足 `Settled`，否则为 `TGap`；两组忠实历史裁决相同 | 历史忠实 |
| `RSFaithful.always_decided` | 每条可达执行，要么所有忠实历史都为 `TSafe`，要么都为 `TGap` | 用户的连接从头开始 |
| `RSUnique.same_requests`、`RSUnique.same_responses`、`RSUnique.same_sources` | 两组忠实历史中，代理读完的请求、对它们的响应及每条响应的来源相同 | 同一执行 |
| `RSFacts.took_whole`、`RSFacts.same_octets` | 源站已读完请求时，它读到的是代理发送的全部八位组；代理读到的是源站要写的全部八位组 | HTTP/1.1 封闭系统；后者要求代理已读到响应 |
| `RSCommit.follows_iff` | SD-TR 的事务机能走完一个提交序列，当且仅当其中给出答复的源站都已读完请求 | 序列合乎因果、提交属于该执行；SD-TR-I，`e468f383` |
| `RSCommit.relay_needs_take` | 通过事务机的序列若转发过响应，就含有一次源站读取 | 无 |
| `RSApart.patient_verdict` | SD-TR 的观察裁决为 Safe 当且仅当双方已了结，否则为等待中的 Gap | 限定域：源站不提前答复，域内每条执行都满足 `OK`；观察为用户与代理的记录 |
| `RSApart.unseen_runs` | 源站自己的动作不改变用户与代理的状态时，前后两条执行可取同一个代理历史，`near_run` 相同 | 封闭系统可达 |
| `RSCommit.stops_aside` | 删去所有停止提交，事务机的结果与 `OK` 都不变 | 无 |
| `RSApart.hcc_exactly` | HCC-X 判 Safe 当且仅当双方已了结，并且每个请求在代理与每个源站处都读完、目标可识别 | 历史忠实 |
| `RSApart.hcc_safe_sound` | HCC-X 判 Safe 的执行，SD-TR 判 Safe | 历史忠实 |
| `RSApart.hasty_reached` | 两条可达执行：HCC-X 为 `TGap`，SD-TR 为 `¬OK`，响应交给了正确的请求 | 每组忠实历史与每个不遗漏的序列 |
| `RSApart.told_compared`、`RSApart.lost_compared` | HCC-X 分别给出 Safe 与 Gap 之处，SD-TR 都为 Safe | 无 |
| `RSBlind.blind_pair`、`RSBlind.near_no_judge` | 两条可达且已了结的执行，用户与代理的记录相同，SD-TR-I 的 `OK` 不同；没有只看这份记录的正确判定 | 源站可以提前答复 |
| `RSBlind.heard_tells` | 代理读到答复时，答复的内容说明源站是否读完了请求 | REF 源站的措辞，不是 HTTP 的要求 |
| `RSBlind.bits_enough` | 对没有读到答复的每条上游连接补一位源站事实，近端记录就足以判定 `OK` 与是否了结 | HTTP/1.1 封闭系统 |
| `RSEarly.all_octets` | 代理读到的是源站要写的全部八位组，源站没有读完请求时也成立 | 代理已读到响应 |
| `RSEarly.early_follows`、`RSEarly.early_exists` | 提前答复候选接受每条可达执行的每个历史，不遗漏的历史存在 | 历史合乎因果；候选为 `TREarly`，尚未冻结 |
| `RSEarly.early_verdict` | 在提前答复候选下，近端裁决为 Safe 当且仅当双方已了结，否则为等待中的 Gap | 观察为用户与代理的记录 |
| `RSBit.one_bit_enough`、`RSBit.one_bit_least` | 近端记录加全局一位足以判定 `OK` 与是否了结；取值恒定的补充都不够 | 源站可以提前答复 |
| `RSBit.one_unheard` | 代理没有读到响应的上游连接至多一条 | 代理历史满足 `Kept` |
| `RSBit.yes_as_good` | 任何在域内恒真的判定，裁决都与提前答复候选相同 | 域内执行全部正确 |
| `RSRight.rightful_all` | 用户收到的每条最终响应，要么由同一请求的上游响应转发而来，要么是代理自己的答复 | 无；定义不使用候选 |
| `RSRight.source_seen`、`RSRight.made_fixed` | 最终响应能区分转发与代理自己的答复，不区分自产与替换；代理自己的答复是固定的 11 条 | 无 |
| `RSRight.answered_within` | 源站作答前任意时刻读到的八位组，都是该连接上那个请求的前缀 | 每条连接一个请求 |
| `RSRight.placed_unsent` | 可达执行中 `Place` 已登记，代理却没有写出任何八位组：它是提前登记 | 无 |
| `RSRegress.regression`、`RSRegress.early_passes` | 沿规定的步骤保持成立的裁决接受 REF 的全部历史；提前答复候选通过接受与拒绝两项检验 | 每条连接一个请求；拒绝一项只覆盖一种错配，通过两项不等于候选充分 |
| `RSJudge.ground_all`、`RSJudge.shows_judge` | 每条可达执行的每个历史都有登记属实的状态，满足 `Judge`、`Right`、`BoundaryOK` | HTTP/1.1 封闭系统；作答时的读取数量与写出数量任取 |
| `RSJudge.one_begun` | 每条上游连接上，源站至多有一个已读完、已拒绝或已开始的请求 | 每条连接一个请求 |
| `RSJudge.on_stream` | 用户收到最终响应的流上，转发的内容只带本请求的标记，代理自己的答复不带标记 | 用户收到了最终响应 |
| `RSJudge.judge_again`、`RSJudge.unread_again`、`RSJudge.told_whole_again` | 提前答复、残缺请求、502，以及已选定而没有写出的 417，用 `Judge` 重新检查 | 具体可达执行 |

<!-- entry limitations-scope 3796 -->

- **参考实现与 HCC-X 的对应 RS**：结论针对 Rocq 中的 REF 封闭系统，两端都是 REF 程序。观察中的 `FromHF` 是投影写上的标签。HTTP/1.1 两跳有不提状态码的精确判据；裁决唯一要求历史忠实，即与程序自己读完的请求一致，仅满足 HF 允许的行为不够（RS-P5）；请求被拒绝、只凭请求头作答，或源站在连接丢失前没有读到请求时为 Gap，其中一些不会随继续执行而消除（RS-P1、RS-P2）。HTTP/2、HTTP/3 只有一跳。被拒绝的消息应当怎样登记，HCC-X v0.1 没有规定，不同登记会改变裁决；SD-II 线裁定按读到过、内容未知的请求登记（RS-O1）。与 SD-TR 的比较只针对首轮定义和响应归属；REF 的代理不会错配，所以它是正向材料，不检验 SD-TR 能否发现错配；源站可能提前答复时，用户与代理的记录不足以判定首轮的 `OK`，对提前答复候选则足够（RS-L15、RS-L17、RS-L20）；每条上游连接只有一个请求，不涉及连接复用（RS-L19、RS-L24）；`Judge` 与 `BoundaryOK` 在 REF 上成立，只说明它们不误拒正确执行（RS-L26 到 RS-L28）；登记为交付不表示用户已收到响应。没有任何请求时 Safe 不含内容（`RSEx.nothing_asked`）。

<!-- entry roadmap-done 2297 -->
| 参考实现与 HCC-X 的对应 RS（RS01–RS10，即用户原表 X66–X75） | 三个封闭系统的统一投影、无冲突、完成执行的 Safe、缺少完整性事实的执行的 Gap 分类。后续：SD-II 登记被拒绝消息的登记方式并处理截断的消息（RS-O1），HF-X 支持 HTTP/2、HTTP/3 后接上交换表（RS-O2） | [`rs-v1.md`](rs-v1.md) |
| HTTP/1.1 的安全结论与状态码 RS-II（RS11–RS20） | 两跳裁决的精确判据，哪些状态码足以推出 Safe，上游响应的处置，Gap 的执行见证。后续：SD-II 决定确知未读的请求与只凭请求头的答复怎样了结（RS-P1、RS-P2） | [`rs-ii-v1.md`](rs-ii-v1.md) |
| 对应历史与裁决稳定性 RS-III（RS21–RS30） | 忠实历史的定义与存在，裁决唯一，只看执行的可判定判据，以及不忠实时裁决不唯一的见证。后续：SD-II 决定抽取规则怎样登记读取时机与没有送出的请求（RS-P5、RS-P6） | [`rs-iii-v1.md`](rs-iii-v1.md) |
| 对 SD-TR 的独立验证 RS-IV（RS31–RS40） | REF 执行对接 SD-TR 事务机，能走完的充分必要条件，417、502、400、413 见证，两个候选的裁决比较。后续：SD-TR 线扩展到提前答复与多条上游连接，确认 HTTP/1.1 的了结条件（RS-T1 到 RS-T3） | [`rs-iv-v1.md`](rs-iv-v1.md) |
| 近端记录能否判定事务性质 RS-V（RS41–RS50） | 记录不足的见证与裁决，补哪些源站事实就足够，用提前答复候选重新检验全部可达执行。后续：候选冻结后确认结论（RS-L20） | [`rs-v.md`](rs-v.md) |
| 独立归属事实与候选回归 RS-VI（RS51–RS60） | 补充信息的上下界，不依赖候选的归属事实，登记与实际动作的核对，候选回归接口。观察信息、独立执行事实与回归接口三组成果已冻结，RS 暂停主动扩展。后续：满足重启条件时继续，例如 SD-TR 的新候选、HCC-X v0.2 或 REF 的连接复用 | [`rs-vi.md`](rs-vi.md) |
| `Judge` 在 REF 上的重新检查（TR33、TR34 的 REF 一侧） | 登记属实由具体执行证明，归属与请求边界在全部可达执行上成立，提前答复与 502 重新检查。后续：HTTP/2、HTTP/3 与连接复用不在范围内，等待重启条件 | [`rs-judge.md`](rs-judge.md) |

<!-- entry architecture-relations 7356 -->
| REF 封闭系统 → HCC-X v0.1 | 已证：三个协议的任意可达执行无冲突，满足充分条件的执行为 Safe。投影不以裁决为前提；REF、HF-X 与 HCC-X 都不依赖它 | `theories/RSLedger.v`、`theories/RSTwo.v`、`theories/RSVerdict.v`、`theories/RSH2.v`、`theories/RSH3.v`、`theories/RSEx.v`、`theories/RSWhole.v`、`theories/RSStatus.v`、`theories/RSFaithful.v` | 被拒绝消息按 SD-II 线的裁定登记 |
| REF 封闭系统（HTTP/1.1）→ SD-TR-I | 已证：源站不提前答复的执行都能由事务机走完，提前答复的不能；SD-TR 的提前答复候选、`Judge` 与 `BoundaryOK` 都接受全部可达执行。SD-TR 的定义不依赖它 | `theories/RSFacts.v`、`theories/RSCommit.v`、`theories/RSApart.v`、`theories/RSBlind.v`、`theories/RSEarly.v`、`theories/RSRight.v`、`theories/RSRegress.v`、`theories/RSGround.v`、`theories/RSJudge.v` | SD-TR 的参考规约为 `Judge` 与 `BoundaryOK`；`Judge` 以写出为准，选定不表示已写出或已收到（RS-L25） |

<!-- entry guide-paths 8621 -->
- 想知道已证符合规约的实现在统一安全定义下怎样裁决：读 [`rs-v1.md`](rs-v1.md)。先读 `theories/RSLedger.v` 的 `book`、`observed` 与 `Linked`，再读 `theories/RSH1.v` 或 `theories/RSH3.v` 中两本账的定义，最后读 `theories/RSEx.v` 的 `cut_head_apart`。状态码与裁决的关系读 [`rs-ii-v1.md`](rs-ii-v1.md) 与 `theories/RSStatusEx.v`。历史怎样才算忠实、裁决为何唯一，读 [`rs-iii-v1.md`](rs-iii-v1.md) 与 `theories/RSFaithful.v`。同一批执行在 HCC-X 与 SD-TR 下的裁决有何不同，读 [`rs-iv-v1.md`](rs-iv-v1.md) 与 `theories/RSApart.v`。只有用户与代理的记录时能判定什么，读 [`rs-v.md`](rs-v.md) 与 `theories/RSBlind.v`。要用 REF 检验新的候选，读 [`rs-vi.md`](rs-vi.md) 与 `theories/RSRegress.v`。登记怎样由执行证明属实，读 [`rs-judge.md`](rs-judge.md) 与 `theories/RSGround.v` 的 `Mirror`。
