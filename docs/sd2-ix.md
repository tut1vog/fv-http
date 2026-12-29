# SD-2.0-IX：跨版本组合

**状态：代码完成，待验收（2026-12-29）。** 第一部分是与版本无关的组合定理；第二部分把它接到 HF-X 新增的上游接口（`HFXBack.BRun`）上，九种组合都有完整代理执行。统一核心 `TRCommon.Core` 没有修改，SD 2.0 保持候选。这里没有对任何真实软件下结论。

## 一、结论

1. **代理的安全条件与两侧的版本都无关。** 对连接只要求五条性质，对代理只要求三种记录。满足它们时，核心成立且来历已知，当且仅当两侧连接各自一致，并且每条响应都取自“答复了为同一请求而发的上游请求”的响应（`TRCross.cross_is`）。
2. **每个版本只证明一次。** HTTP/1.1、HTTP/2、HTTP/3 的连接各自满足这五条性质（`TRTalk.talk1`、`TRTalk.talk2`、`TRTalk.talk3`），之后放在下游或上游都可以。九种组合共用一份定理与一份证明（`TRTalk.nine_step`、`TRTalk.nine_wrong`、`TRTalk.nine_right`）。
3. **九种组合都有正反对照。** 三个版本各取一次可达的连接执行，任意两个相配：归属正确的记录满足核心，四种错误记录都不满足，而每条连接单独看都是一致的（`TRNineEx.nine_fine`、`TRNineEx.nine_bad`）。
4. **原有结论不变，并且少了一个前提。** 现有的 HTTP/1.1 上游执行是一个特例（`TRCrossH1.all_whole`、`TRCrossH1.step_same`）；充要条件不再要求上游没有丢弃内容（`TRCrossH1.pr_is`、`TRCrossH1.pr_exact`）。与旧接口的等价仍然需要相关条件（`TRCrossH1.step_same`、`TRCrossH1.step11`、`TRBackH1.eleven_is`），所以旧接口的适用限制没有全部消失。
5. **九种组合都在完整代理执行上成立。** HF-X 的上游接口给出的记录满足组合定理的全部要求，不增加对代理程序的任何假设（`TRBack.run_down`、`TRBack.run_up`、`TRBack.run_held`）；九种组合因此共用同一组定理（`TRBackKinds.pairs_is` 等）。
6. **九种组合各有正反可达执行，且从连接上分不出来。** 每条响应取自各自的请求时在步，任何一条取错时核心不成立，而所有连接上的事件逐个相同（`TRBackEx.nine_played`、`TRBackEx.nine_blind`）。因此仅凭连接上的报文不能判断归属，来源记录不可省去。

## 二、`TRGate` 中的 HTTP/1.1 上游假设（SD2-81）

| 位置 | 假设 | 处理 |
| --- | --- | --- |
| `TRGate.All` | 上游每条连接的事实是 `TRHop.Wire` | 换成任意一组事实 |
| `TRGate.CausedBy` | 响应答复谁，由它的首个八位组所依的请求八位组与请求的序号得出 | 改为连接自己的事实：这条响应答复那个位置上的请求（`TRCross.For_`） |
| `TRGate.Made_of` | 请求的位置是八位组序号；响应由连接与首个八位组指明 | 改为连接加该连接内的位置；位置的含义由版本决定 |
| `TRGate.Up_ok` | 上游一致等于四项 HTTP/1.1 条件 | 改为该连接满足核心 |
| `TRNumber.Straight_` | 客户端没有跳过响应 | 只用于找出手中响应的起点，不再需要 |
| `HFXProxy.PRun` | 上游的状态、事件和取用响应的规则写死为 HTTP/1.1 | 由 HF 补齐，见第三节 |

前五项是证明方式的限制。最后一项是执行语义的缺口，HF-X-IX 已补齐。

## 三、由 HF 补齐的执行语义，以及对接

`HFXProxy.PRun` 的下游经 `front` 参数化，上游固定为 HTTP/1.1。HF-X-IX 增加了与它对称的 `HFXBack.back`、由两侧组成的执行 `HFXBack.BRun`，以及三个上游实例；其中 HTTP/1.1 与原来的 `PRun` 是同一套执行（`HFXBackH1.into_b`、`HFXBackH1.out_of_b`）。

对接只需对每一侧单独回答一组问题：

| 一侧 | 要求 | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- | --- |
| 下游 `TRBack.Down_ok` | 连接满足第四节的五条性质；请求的位置唯一；持有的请求确实在那里；响应答复的是它被给予的请求 | `TRBackKinds.down1_ok` | `TRBackKinds.down2_ok` | `TRBackKinds.down3_ok` |
| 上游 `TRBack.Up_ok_` | 连接满足五条性质；请求开始处是请求的位置；不同位置不混同；一处只开始一个请求 | `TRBackKinds.up1_ok` | `TRBackKinds.up2_ok` | `TRBackKinds.up3_ok` |

三种记录直接从执行的事件读出：`TRBack.SentB` 是每个上游请求为谁而发，`TRBack.GivenB` 是每条已经写出的下游响应取自手中的哪一条。请求先收到、后转发，响应先取用、后给出，是执行的规则，不是假设（`TRBack.run_right`）。

**手中的响应答复哪个请求**：

| 上游 | 结论 |
| --- | --- |
| HTTP/1.1 | 由八位组序号得出，与 `TRGate.CausedBy` 一致（`TRCrossH1.caused_for`） |
| HTTP/2 | 答复它所在流的请求（`TRBackKinds.for_two`），而且来源总是已知（`TRBackKinds.two_known`） |
| HTTP/3 | 两端读法一致时，答复它所在流的请求（`TRBackKinds.for_three`）。服务端可以在没有请求的流上作答；按 SD-2.0-X-B2 修订后的提取，这条响应登记为没有请求，被用作答复即为失步（`TRBackKinds.three_unasked`、`TRBackKinds.pairs_astray`）；HF 给出了这样的连接执行（`HFXBackEx.unasked`） |

## 四、版本无关的接口（SD2-82）

**连接一侧**（`TRCross.Talk`），上游与下游相同：

| 性质 | 含义 |
| --- | --- |
| `t_plain` | 单条连接的事实不含制作关系 |
| `t_asks` | 被答复的是请求 |
| `t_way` | 请求本身不是答复 |
| `t_one` | 一条响应至多答复一个请求 |
| `t_last` | 请求是最终消息 |

**代理的记录**，三种：

| 记录 | 含义 | 要求 |
| --- | --- | --- |
| `Asked i a` | 收到的请求 `i` 从 `a` 开始 | 一个请求一个位置；为之发出过上游请求的，位置不与别的请求共用 |
| `Sent c q o` | 在上游连接 `c` 的 `q` 处开始的请求，为 `o` 而发 | 每处只有一个来源；来源是下游请求时，它确实收到过。没有记录的请求，来源就是未知，不算错误 |
| `Given m i src` | 从 `m` 开始的下游响应给请求 `i`，取自 `src` | 下游连接一致时，`m` 处的响应答复的正是请求 `i` |

完整陈述见 `TRCross.Log_down`、`TRCross.Log_up`、`TRCross.Held`。它们不包含“选对了响应”这一类要求。来源 `o` 是代理自己或某个下游请求，两者类型不同（`TROrigin.Origin`）。上游位置带有连接编号，所以两条连接上相同的流编号不会混淆。

**定理**：

| 定理 | 内容 |
| --- | --- |
| `TRCross.cross_is` | 充要条件：核心成立且来历已知 |
| `TRCross.cross_exact` | 核心单独成立，恰好是以下四项同时成立：下游连接各自一致，每条上游连接各自一致，没有响应被查明属于别的请求，最终响应的种类与来源一致 |
| `TRCross.cross_wrong` | 响应所答复的上游请求是为别的请求或代理自己发出的，核心不成立 |
| `TRCross.cross_twice` | 同一条上游响应给了两个请求，且答复对象可查，核心不成立 |
| `TRCross.cross_unknown` | 查不到答复对象时不在步；核心若成立，来历仍未知 |
| `TRCross.cross_right` | 代理响应的跨跳因果归属：给请求 `i` 的响应，取自答复了为 `i` 而发的请求的那条响应 |

`cross_right` 说的是代理给出的响应。客户端实际读到什么，由下游连接满足核心得出。

## 五、三个版本（SD2-83 至 85）

| 版本 | 位置 | 性质 | 前提 |
| --- | --- | --- | --- |
| HTTP/1.1 | 方向上的八位组序号 | `TRTalk.talk1` | 无 |
| HTTP/2 | 流编号与流上的起点 | `TRTalk.talk2` | 事件是 HF-X 的执行 |
| HTTP/3 | 流编号与流上的起点 | `TRTalk.talk3` | 无 |

都不假设对端合规或两端读法一致；读法不一致时，是该连接自己的核心不成立。

**HTTP/1.1 上游保持原有结论（SD2-83）。** 对任意满足 `TRGate.Front_ok` 的下游，也就是已有的 HTTP/2、HTTP/3 下游，HF-X 的执行给出上面三种记录（`TRCrossH1.pr_down`、`TRCrossH1.pr_up`、`TRCrossH1.pr_held`），新旧两套事实相同（`TRCrossH1.all_whole`），安全条件等价（`TRCrossH1.step_same`）。两侧都是 HTTP/1.1 时，公开接口 `TRActual.InStep` 与一般条件也等价（`TRCrossH1.side11`、`TRCrossH1.step11`）。两个等价都要求上游没有丢弃内容。

## 六、组合、身份与独立终止（SD2-86 至 89）

`TRNine.Sample` 是一条一致的、承载了两次交换的连接。两侧各取任意一条，上游可以有任意多条连接：

> 整体在步，当且仅当每条响应取自一个为同一请求而发的请求的答复；此时核心单独成立也与之等价（`TRNine.routes`）。

三个版本的见证都是可达的连接执行（`TRNineEx.sample_on`）。九种组合的对照（`TRNineEx.nine_routes`、`TRNineEx.nine_fine`、`TRNineEx.nine_bad`）：

| 记录 | 结论 |
| --- | --- |
| 两个请求在同一条上游连接上，各得其所 | 核心成立 |
| 两个请求在两条上游连接的同一位置，各得其所 | 核心成立 |
| 同一条连接上的两条响应互换 | 核心不成立 |
| 取了另一条连接上同一位置、同一流编号的响应 | 核心不成立 |
| 一条响应给了两个请求 | 核心不成立 |
| 把代理自己发出的请求所得的响应给了客户端 | 核心不成立 |

**流式转发与独立终止（SD2-88）。** 归属不要求任何一侧已经完整。每个版本另有一次执行，其中一条响应中断或尚未写完：HTTP/1.1 是第二条响应只写出一部分，HTTP/2 是流 1 被重置而流 3 正常结束，HTTP/3 是流 0 被重置而流 4 正常结束。下游与上游是否中断可以分别选择，上表的结论全部不变（同一组定理，对 `TRNineEx.course` 的任意取值成立）。

上游中断而下游仍正常结束，是内容完整性问题，不是失步，与 SD2-F33 的裁决一致。HTTP/1.1 的一条响应不能单独取消，只能连同连接一起结束；这是协议的差别，不影响定理。

**上游版本混用。** 同一个代理的各条上游连接可以是不同版本，充要条件与错误识别不变（`TRTalk.mixed_step`、`TRTalk.mixed_wrong`），每条连接是否一致仍按它自己的版本判断（`TRTalk.mixed_each`）。

**完整执行中的独立终止。** 第三节的定理对任意执行成立，不要求任何一侧读完或正常结束，所以一侧重置后另一侧继续的执行也在其中。HF 给出了这样的执行：上游在响应中途重置而客户端仍得到完整响应（`HFXBackEx.h2_reset`），客户端重置而上游继续到结束（`HFXBackEx.client_gone`）。

## 七、覆盖矩阵（SD2-90）

| 下游＼上游 | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- |
| HTTP/1.1 | 完整执行 | 完整执行 | 完整执行 |
| HTTP/2 | 完整执行 | 完整执行 | 完整执行 |
| HTTP/3 | 完整执行 | 完整执行 | 完整执行 |

九格都有下列结果，出自同一组定理：

| 内容 | 定理 |
| --- | --- |
| 核心成立且来历已知的充要条件 | `TRBackKinds.pairs_is` |
| 核心单独成立的充要条件 | `TRBackKinds.pairs_exact` |
| 取自别人的响应，核心不成立 | `TRBackKinds.pairs_wrong` |
| 一条上游响应给了两个请求，核心不成立 | `TRBackKinds.pairs_twice` |
| 来源未知时不在步；核心若成立，来历仍未知 | `TRBackKinds.pairs_unknown` |
| 代理响应的跨跳因果归属（范围见下） | `TRBackKinds.pairs_right` |
| 正反可达执行，连接完全相同 | `TRBackEx.nine_played`、`TRBackEx.nine_blind` |

两侧都是 HTTP/1.1 时，这里的条件与公开接口 `TRActual.InStep` 等价，前提是上游没有丢弃内容（`TRBackH1.eleven_is`）。

## 八、剩余假设与没有证明的内容

- 每条连接满足核心是条件的一部分，不是结论；各版本何时满足它，见 VI 至 VIII 的报告。HTTP/3 需要两端读法一致，它可由 HF-X 的两端规则推出，但执行本身允许不一致。
- `pairs_right` 说的是代理已经给出的响应：它能追溯到下游请求、对应的上游请求、上游响应，以及代理持有的请求记录。它没有直接量化客户端实际读取的每个八位组，结论中也没有列出完整的事件先后。完整的客户端交付保证还要结合各版本的读取对应定理。
- `nine_played` 的执行只有一条上游连接，两次交换都完整。跨连接取用、误用代理自己的请求、一侧中断，在九种组合上有一般定理和第六节的记录级对照，没有逐一构造代理执行。
- 见证用的是允许任何选择的程序，说明 HF-X 的规则不排除取错；它不说明某个实现会这样做。
- `HFXBack.BRun` 的一次执行中，各条上游连接使用同一个版本。混用版本只有以记录为前提的定理（`TRTalk.mixed_step`）。
- 代理的来源声明是可信前提，与 [`sd2-vi-2.md`](sd2-vi-2.md) 第六节相同。
- 内容是否完整（SD2-F33）与“流已结束”的事件（SD2-F32）不影响这里的归属结论。
- CONNECT 隧道、服务端推送与 QUIC 传输的范围与 [`sd2-vii.md`](sd2-vii.md)、[`sd2-viii.md`](sd2-viii.md) 相同。
- 多级代理的一般结论仍是 `TRCommon.core_through`，没有对九种组合分别给出多级见证。

### 受 SD2-F34 至 F37 影响的定理

见 [`sd2-justified.md`](sd2-justified.md)。本阶段的定理都只谈归属，证明不变，但引用时须注意：

| 定理 | 影响 |
| --- | --- |
| `TRCross.cross_is`、`TRTalk.nine_step`、`TRBackKinds.pairs_is` | 等价于 `Core` 与 `Known`，不包含“宣告完整时有依据”。HTTP/3 下游的过早宣告不会被它们排除 |
| `TRBackKinds.pairs_right`、`TRCross.cross_right` | 归属结论不变；不说明任何一方判断消息完整时有依据 |
| `TRBackKinds.pairs_wrong`、`TRBackKinds.pairs_twice` | 不受影响，核心不成立仍是失步 |
| `TRBackEx.nine_played` | 是在步的见证，没有证明满足 `Secure⁺`；满足它的见证是 `TRSecure.nine_secure` |

`TRJustVia.secure3_is` 与 `TRJustVia.secure1_is` 以 HTTP/1.1 上游为前提；九种组合的统一条件见 [`sd2-origin.md`](sd2-origin.md)。

**解码时刻的对应（SD2-F35 的接入部分）。** HF-X 只允许代理用取用之前已解码的字段。这样取用的 HTTP/3 响应，以同一起点出现在 `TRConn3` 的响应区间中（`TRBackKinds.begins_place`），不要求消息格式合规；两端读法一致时，它在取用时与此后的任何时刻都是连接事实中的一条响应（`TRBackKinds.shown_answers3`）。反方向没有证明，也不需要：响应头之前就有内容时，`TRConn3` 有区间而 HF-X 没有可见的响应。`HFXBackH3.Decoded_on` 只说明所用字段已经解码，不说明代理知道的全部字段；这里没有把它当作后者使用。

## 九、对两个问题的回答

| 问题 | 现状 |
| --- | --- |
| 协议无关性能否同时覆盖代理上下游 | 能。九种组合在完整代理执行上用同一组定理，统一核心没有修改 |
| 实际实现的事件与来源能否忠实映射 | 由 IV-XII 负责。这里把它需要给出的内容减少到三种记录，与版本无关 |

| 标准 | 答复 |
| --- | --- |
| 可靠性 | 条件成立时，代理给出的响应有跨跳因果归属（`TRCross.cross_right`、`TRBackKinds.pairs_right`） |
| 识别能力 | 互换、跨连接、重复提交、误用代理自己的请求，四种错误在九种组合中都能识别 |
| 证据效率 | 不要求读完响应，不要求任何一侧结束，不再要求上游没有丢弃内容 |

## 十、任务对照

| 编号 | 结果 |
| --- | --- |
| SD2-81 | 第二节；执行语义的缺口由 HF-X-IX 补齐 |
| SD2-82 | `TRCross` |
| SD2-83 | `TRCrossH1`、`TRTalk.talk1`、`TRBackH1.eleven_is` |
| SD2-84 | `TRTalk.talk2`、`TRBackKinds.up2_ok`、`TRBackKinds.for_two` |
| SD2-85 | `TRTalk.talk3`、`TRBackKinds.up3_ok`、`TRBackKinds.for_three` |
| SD2-86 | `TRTalk.talk_any`、`TRTalk.mixed_step`、`TRBackKinds.pairs_is` |
| SD2-87 | `TRCross.cross_twice`、`TRNineEx.nine_bad`、`TRBackKinds.pairs_twice` |
| SD2-88 | `TRNineEx.course`，第六节 |
| SD2-89 | `TRCross.cross_right`、`TRBackKinds.pairs_right`、`TRBackEx.nine_played` |
| SD2-90 | 第七、八节 |
