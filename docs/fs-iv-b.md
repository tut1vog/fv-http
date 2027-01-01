# FS-IV-B　HTTP/3 消息层与服务器行为的对应（FS71–FS76）

**状态：评审为 A−，两项文档整改已完成（2027-01-01），合入后 FS-IV 整体闭合。** 整改见[第八节](#fs-f22-23)。来自 PR 1112 评审，登记为 [FS-S11](research-goals.md#fs-work)。它补上 [FS-IV](fs-iv.md) 留下的一项：HTTP/3 加上消息规则与完成义务之后，“既独立、又总是合规”的服务器能产生哪些执行。冻结的 SD 与 HF 都没有改动，总裁决不变。

**本阶段得到什么**

1. **HTTP/3 加上消息规则与完成义务后，执行域严格变小。** 这与只含连接规则时的结论不同（`FSH3Serve.conf_served`）。变小有两个互不相关的原因，适用范围不同，都已精确刻画。
2. **第一个原因是请求何时结束，三种方法规则下都存在。** 服务器只有得知流已结束，才能总是正确地宣告请求完整（`FSH3Duty.bound_told`）。严格性的见证采用 `base3` 与 `plain`（`FSH3DutyEx.declared_apart`）。
3. **第二个原因是请求方法，只出现在 `SentR` 下。** 已到达的信息还不能区分 GET 与 HEAD 时，带内容的响应只有碰巧才合规（`FSH3DutyEx.by_chance`，作答时刻不晚于 G-字节）。`KnownR` 与 `CautiousR` 没有这项限制。它与 HTTP/1.1 的 HEAD 问题相同。
4. **已到达而没有读取的方法可以算作可知。** 条件是服务器只靠自己的合规动作就能得到它；服务器不必先解码再作答（`FSH3Duty.arrived_bound`、`FSH3DutyEx.arrived_enough`）。
5. **来源登记是服务器自己的动作，可以单独成为一项义务。** 加上它与客户端的按流使用，SD 2.2 下就没有失步，也没有未定的结束位置（`FSH3DutyEx.serving_safe`）。只有消息义务与独立性不够（`FSH3DutyEx.duty_not_enough`）。

<a id="duty"></a>
## 一、服务器的义务（FS71）

`FSH3Duty.Duty3` 说的是：只要客户端合规（连接规则与 `Asks`），服务器就履行下面四项。`FSH3Duty.Kept3` 是独立并且在每次执行中都履行它的服务器。

| 义务 | 定义 | 来自 |
| --- | --- | --- |
| 每个动作都符合连接规则 | `FSH3Duty.Acts_conf` | FS-III-A |
| 响应的消息格式 | `FSH3Msg.Shaped` | FS-III-B |
| 响应与请求方法对应，三种规则 `KnownR`、`SentR`、`CautiousR` | `FSH3Msg.Answers` | FS-III-B |
| 宣告请求完整时，流已结束并且已经读完 | `FSH3Duty.Out_of`，即 `FSH3Done.Read_out` 中服务器的一半 | HSD-H3-G5，Required |

后续到达的内容不会破坏这些义务（`FSH3Duty.duty3_stable`），所以可以使用 `theories/FSEarly.v` 的共用结论，没有另建独立性理论。

## 二、哪些义务服务器自己就能检查（FS72）

“能”的意思是：两次执行在服务器看来相同，则一次履行了义务，另一次也履行。

| 义务 | 能否 | 依据 |
| --- | --- | --- |
| 连接规则 | 能 | `FSH3Duty.acts_same` |
| `Shaped` | 能 | `FSH3Duty.shaped_same` |
| `Answers`，`KnownR` 或 `CautiousR` | 能 | `FSH3Duty.answers_same` |
| `Answers`，`SentR` | **不能**，取决于客户端实际的方法 | `FSH3DutyEx.by_chance` |
| `Read_out` | **不能**，取决于客户端是否已经写出 FIN | `FSH3DutyEx.declared_apart` |

QPACK 动态表、流的编号与 RESET 不需要单独处理：它们只影响服务器能否解码，而解码是服务器的动作，只取决于可见历史（`FSServer.Three.view3_lawful`）。

<a id="domain"></a>
## 三、独立服务器的执行域（FS73）

**双向定理**（`FSH3Duty.kept_exact`）。对执行上的任何性质 P，下面两句话等价：

- `Kept3` 中每个服务器的每个正式合规执行都满足 P；
- 每个正式合规、并且满足 `FSH3Duty.Bound` 的执行都满足 P。

`Bound` 说的是：执行的每一时刻，所有在服务器看来相同的执行都履行义务。即使要求服务器没有任何自由选择，等价仍然成立。P 可以涉及来源与使用，因为它们都在执行中。

**`Bound` 的精确内容**

| 方法规则 | `Bound` 等价于 | 与 `FullMessageConf22` 的关系 | 定理 |
| --- | --- | --- | --- |
| `KnownR`、`CautiousR` | 服务器先收到流结束的通知，再宣告请求完整（`FSH3Full.Told_first`） | 严格更小 | `FSH3Duty.bound_local` |
| `SentR` | 上一条，并且每一时刻的响应对请求仍可能取的每个方法都正确 | 严格更小 | `FSH3Duty.bound_split` |

两个原因的适用范围不同：

| 原因 | 适用的方法规则 | 见证的范围 |
| --- | --- | --- |
| 结束通知 | 三种都适用 | `FSH3DutyEx.declared_apart`、`FSH3DutyEx.serversm3_more`：每种规则、等级与作答时刻，字段检查参数取 `base3`，配置取 `plain` |
| 方法不确定 | 只有 `SentR` | `FSH3DutyEx.by_chance`：同样取 `base3` 与 `plain`，并要求作答时刻不晚于 G-字节。G-解码 是否自动排除这一原因，没有单独证明 |

**`SentR` 下的两个充分条件。** 两者都要求先得到结束通知再宣告请求完整（`Told_first`）。

| 定理 | 完整前提 |
| --- | --- |
| `FSH3Duty.cautious_bound` | 执行在 `CautiousR` 下正式合规；`Told_first` |
| `FSH3Duty.arrived_bound` | 执行在 `SentR` 下正式合规；`Told_first`；对执行的每个前缀和每条请求流，只要服务器已经在这条流上作答（`FSH3Duty.Answered`），就满足 `FSH3Duty.Could_know` |

- `Answered` 指服务器已经在这条流上写出消息帧，**或者已经发出 FIN**。
- `Could_know` 指从这个前缀出发，服务器**只靠自己的动作**（例如读取与解码）就能得到请求方法，中间不需要客户端再做任何事，也不需要再有内容到达，并且做完之后服务器一端仍然符合连接规则。服务器不必真的执行这些动作。
- 只知道“字节已经到达”不够。例如字段块引用的动态表条目还没有到达时，服务器不能只靠自己的动作得到方法。

**完成义务这一项应当怎样理解。** HSD-H3-G5 的裁决没有改变：一条执行只要满足 `Read_out` 就合规，不要求其中有 `CEnd` 事件。这里说的是另一个层次。服务器若要在**所有**执行中都履行 `Read_out`，就必须有宣告的依据；模型中，FIN 到达服务器只由 `CEnd` 表示，没有别的事件。所以没有 `CEnd` 就宣告的执行可以合规，但产生它的独立服务器在另一次看起来相同的执行中会违反义务。这一结果依赖模型对 FIN 的表示，见[第七节](#questions)。

**三个版本的对照**

| | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- |
| 只含连接规则 | 正式解释下严格变小（`FSH1Early.blind_strict`） | 不变（`FSH2Seen.end_exact`） | 不变（`FSH3Serve.conf_served`） |
| 加上消息规则 | 没有单独的消息规则 | 不变（`FSH2Seen.message_exact`） | 严格变小（`FSH3Duty.bound_split`） |
| 原因 | 方法到齐之前就可以拒绝请求 | 作答前已经读到请求头部 | 方法没有到齐就可以作答；FIN 与最后的字节分开到达 |

## 四、见证（FS74）

每条见证都满足全部连接规则、消息规则与完成义务，只在“独立服务器能否产生”上不同。

| 见证 | 执行 | 结论 |
| --- | --- | --- |
| `FSH3DutyEx.filed_apart` | 两个请求都读完，两个响应都正常完成 | 独立服务器可以产生，来源与使用的三种登记都可以 |
| `FSH3DutyEx.early_kept` | POST 的头部已解码，内容还没有到达，服务器已经写完响应 | 独立服务器可以产生。内容将是哪一种，服务器看到的都相同 |
| `FSH3DutyEx.arrived_enough` | GET 全部到达，服务器没有读取就作答 | 在 `SentR` 下可以产生；`CautiousR` 不成立 |
| `FSH3DutyEx.by_chance` | GET 只到达四个字节，服务器作出带内容的响应 | 在 `SentR` 下不能产生。请求若是 HEAD，服务器看到的完全相同 |
| `FSH3DutyEx.declared_apart` | 服务器读完 GET，没有得到结束通知就宣告完整；另一条先得到通知 | 前者不能产生，后者可以 |

`by_chance` 与 `arrived_enough` 要求作答时刻的读法不晚于 G-字节。前者中方法没有到达，后者中方法已到达而没有读取，两者的结论不同。

<a id="source"></a>
## 五、来源登记与 SD 2.2（FS75）

**执行域与判定。** SD 2.2 的正式入口 `FSThree22.FullMessageConf22` 就是这里的合规执行，判定 `FSThree22.full22_verdict` 在较小的执行域上继续成立。

**来源登记怎样与服务器行为组合。** 生成一个响应，以及把响应的帧写到流上，都是服务器的动作，属于可见历史。所以来源错误不违反独立性，也不违反[第一节](#duty)的义务：同一条连接上，来源正确与来源错误的执行各由一个独立服务器产生（`FSH3DutyEx.duty_not_enough`）。

`FSH3Duty.Filed` 是一项可以加上的义务：某条流有字节到达之后，才为它的请求生成响应；响应只写到这条流上。评审裁定它是**额外的服务器端点义务**：不归为 RFC Required，也不声称它是没有失步的必要条件。

| 结论 | 定理 |
| --- | --- |
| 它只取决于可见历史；同时履行它的独立服务器，执行域恰好再加上这一条件 | `FSH3Duty.filed_exact` |
| 它推出 `Own_stream` 与 `Timely_open` | `FSH3Duty.filed_fine` |
| 来源正确与使用错误的见证满足它，来源错误的见证不满足 | `FSH3DutyEx.filed_apart` |
| 正式合规的执行，加上 `Filed` 与客户端按流使用：没有失步，也没有未定的结束位置 | `FSH3DutyEx.filed_safe` |
| 上一条对服务器陈述的形式 | `FSH3DutyEx.serving_safe` |
| 提前响应的见证也没有失步 | `FSH3DutyEx.early_safe` |

**独立性不是这项安全结论的前提。** `filed_safe` 只用到单条执行的三项条件，`serving_safe` 直接由它得到，没有用到 `Kept3`。两者分工不同：独立性限定哪些执行能由始终合规的服务器产生；`Filed` 与 `By_stream` 提供事务归属的保证。SK 应优先引用前提更弱的 `filed_safe`，需要讨论服务器整体行为时再引用 `serving_safe`。

客户端的使用 `By_stream` 不是服务器的动作，仍要由客户端另外证明。登记是否忠实反映程序行为，由实现证明。

## 六、三版本交付的更新（FS76）

| 层次 | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- |
| **服务器行为合规** | `FSH1Early.Kept` | `FSH2Seen.Kept2`，加消息规则 `FSH2Seen.KeptM` | `FSH3Serve.Good`，加消息规则与完成义务 `FSH3Duty.Kept3` |
| **给 SK 的接口** | `FSServer.Servers1` | `FSServer.Two.Servers2`、`FSServer.Two.ServersM` | `FSServer.Three.Servers3`、`FSH3Duty.ServersM3` |
| **等价的执行域** | `FSH1Early.Blind` | `FSH2Conf.Conf`，消息规则另加 | 连接规则：`FSH3Conf.Conf`；加上消息与完成：`Bound` 的正式合规执行（`FSH3Duty.servers3_msg`、`FSH3Duty.servers3_known`） |
| **来源登记** | 执行域不含来源 | 执行域不含来源 | 已包含在执行中（`FSH3Duty.filed_exact`） |

<a id="sk"></a>
**HTTP/3 的安全研究分别报告三个执行域**

| 执行域 | 研究问题 | 现有结论 |
| --- | --- | --- |
| `FullMessageConf22` | 所有单条合规执行是否安全 | 否（`FSThree22.h3_three`） |
| `FullMessageConf22` 加 `Bound` | 独立且始终合规的服务器是否安全 | 否（`FSH3DutyEx.duty_not_enough`） |
| `FullMessageConf22` 加 `Filed` 与 `By_stream`，可以同时要求 `Bound` | 端点履行额外的归属义务后是否安全 | 是（`FSH3DutyEx.filed_safe`） |

前两项的否定结论指普遍的安全保证不成立，不是说其中每个执行都有失步。

SK 的使用方法：

- **对全部正式合规执行证明的结论，可以直接用于服务器**（`FSH3Duty.within_servers3`）。
- **反方向不成立。** 只对 `ServersM3` 证明的结论，不能推广到全部合规执行。
- **提出 HTTP/3 反例时，必须检查它是否满足 `Bound`。** 只在第一个执行域中的反例，不能作为第二个执行域的否定证据。`FSThree22.h3_three` 的三条见证都满足（`FSH3DutyEx.filed_apart`）。

**仍未形式化**：复用的合法条件（RFC 9111，P1，暂缓）；推送、CONNECT 与 0-RTT。FS-IV 随本阶段闭合，不再追加研究轮次；FS-V（SD 独立性核查）继续进行，SD 2.2 保持冻结。

<a id="questions"></a>
## 七、四个问题

**获得了什么新的 HTTP 安全知识。** 第一，无论采用哪种方法规则，HTTP/3 服务器都要等到流结束的通知，才能总是正确地宣告请求完整。只凭“已读到的内容刚好完整”就宣告，在另一次看起来相同的执行中会出错。第二，按 `SentR` 解释时，服务器还要对请求当前仍可能取的每个方法都作出正确的响应；方法可以确定时，只需对这个方法正确。`KnownR` 与 `CautiousR` 没有第二项限制。HTTP/2 在已建模的规则下没有这两个问题。

**适用于哪些现实软件、版本、配置和行为。** 结论说的是直连的 HTTP/3 服务器，不涉及具体软件、版本或配置。用于实现时，要证明实现模型的动作由可见历史决定，并履行第一节的义务。

**哪些经过证明，哪些依赖其他依据。** 写明定理名的结论都由 Rocq 证明，没有公理。条文与定义的对应依靠人工审查，`Read_out` 与独立性的分类是用户裁决。没有做实验，也没有审查实现源码。

**未证明的假设会不会改变结论。** 有四处：

1. FIN 到达服务器只由 `CEnd` 表示，而 `CEnd` 要求内容已经读完。若实现以其他途径得知流已结束，要把它对应到 `CEnd`，否则本文关于宣告的限制不适用。DELTA 引入其他能够可靠获知流结束的机制时，应重新检查这项对应。
2. 服务器没有模型以外的途径得知未到达的内容。假设不成立时，只有对全部合规执行证明的结论仍然适用。
3. `SentR` 下，没有单独证明 G-解码 读法是否自动排除第二个原因。使用时按 `CautiousR` 或 `FSH3Duty.arrived_bound` 检查。
4. 见证只用 QPACK 静态表。一般定理不受此限制。

<a id="fs-f22-23"></a>
## 八、评审整改（FS-F22、FS-F23）

评审中的编号是 FS-F20 与 FS-F21。这两个编号已由 [FS-V-A](fs-v-a.md) 使用，这里登记为 FS-F22 与 FS-F23。

| 编号 | 评审编号 | 要求 | 处理 |
| --- | --- | --- | --- |
| FS-F22 | FS-F20 | 补全 `SentR` 充分条件的前提 | [第三节](#domain)列出 `arrived_bound` 的全部前提，并说明 `Answered` 与 `Could_know` 的含义 |
| FS-F23 | FS-F21 | 收紧执行域缩小的适用范围 | 摘要、[第三节](#domain)与[第七节](#questions)区分两个原因各自适用的方法规则，并写明见证的范围 |

同时按评审写入 `Filed` 的分类（[第五节](#source)）与给 SK 的三个执行域（[第六节](#sk)）。评审维持 HSD-H3-G5 的原裁决：`Read_out` 为 Required；`Told_first` 是当前模型中服务器行为合规的推论；`CEnd` 不是新的规范义务。整改只改说明，没有改动定义或定理。
