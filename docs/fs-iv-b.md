# FS-IV-B　HTTP/3 消息层与服务器行为的对应（FS71–FS76）

**状态：完成，待评审。** 来自 PR 1112 评审，登记为 [FS-S11](research-goals.md#fs-work)。它补上 [FS-IV](fs-iv.md) 留下的一项：HTTP/3 加上消息规则与完成义务之后，“既独立、又总是合规”的服务器能产生哪些执行。冻结的 SD 与 HF 都没有改动，总裁决不变。

**本阶段得到什么**

1. **HTTP/3 加上消息规则与完成义务后，执行域严格变小。** 这与只含连接规则时的结论不同（`FSH3Serve.conf_served`）。变小有两个互不相关的原因，都已精确刻画。
2. **第一个原因是请求何时结束。** 服务器只有得知流已结束，才能总是正确地宣告请求完整。任何一种方法规则下都是如此（`FSH3Duty.bound_told`、`FSH3DutyEx.declared_apart`）。
3. **第二个原因是请求方法，只出现在 `SentR` 下。** 服务器在方法到齐之前就作出带内容的响应，只有碰巧才合规（`FSH3DutyEx.by_chance`）。这与 HTTP/1.1 的 HEAD 问题相同。
4. **已到达而没有读取的方法算作可知。** 服务器不必先解码再作答（`FSH3Duty.arrived_bound`、`FSH3DutyEx.arrived_enough`）。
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

严格性由 `FSH3DutyEx.declared_apart` 与 `FSH3DutyEx.serversm3_more` 给出，对每种规则、等级与作答时刻成立。

**`SentR` 下的两个充分条件**

- 执行满足 `CautiousR`，并且先得到结束通知再宣告（`FSH3Duty.cautious_bound`）；
- 服务器在请求流上写出内容时，只用已经到达的字节就可以解码出方法（`FSH3Duty.arrived_bound`）。它可以还没有这样做。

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

**来源登记怎样与服务器行为组合。** 生成一个响应，以及把响应的帧写到流上，都是服务器的动作，属于可见历史。所以来源错误不违反独立性，也不违反第一节的义务：同一条连接上，来源正确与来源错误的执行各由一个独立服务器产生（`FSH3DutyEx.duty_not_enough`）。

`FSH3Duty.Filed` 是一项可以加上的义务：某条流有字节到达之后，才为它的请求生成响应；响应只写到这条流上。

| 结论 | 定理 |
| --- | --- |
| 它只取决于可见历史；同时履行它的独立服务器，执行域恰好再加上这一条件 | `FSH3Duty.filed_exact` |
| 它推出 `Own_stream` 与 `Timely_open` | `FSH3Duty.filed_fine` |
| 来源正确与使用错误的见证满足它，来源错误的见证不满足 | `FSH3DutyEx.filed_apart` |
| 加上客户端按流使用：没有失步，也没有未定的结束位置 | `FSH3DutyEx.filed_safe`、`FSH3DutyEx.serving_safe` |
| 提前响应的见证也没有失步 | `FSH3DutyEx.early_safe` |

客户端的使用 `By_stream` 不是服务器的动作，仍要由客户端另外证明。登记是否忠实反映程序行为，由实现证明。

## 六、三版本交付的更新（FS76）

| 层次 | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- |
| **服务器行为合规** | `FSH1Early.Kept` | `FSH2Seen.Kept2`，加消息规则 `FSH2Seen.KeptM` | `FSH3Serve.Good`，加消息规则与完成义务 `FSH3Duty.Kept3` |
| **给 SK 的接口** | `FSServer.Servers1` | `FSServer.Two.Servers2`、`FSServer.Two.ServersM` | `FSServer.Three.Servers3`、`FSH3Duty.ServersM3` |
| **等价的执行域** | `FSH1Early.Blind` | `FSH2Conf.Conf`，消息规则另加 | 连接规则：`FSH3Conf.Conf`；加上消息与完成：`Bound` 的正式合规执行（`FSH3Duty.servers3_msg`、`FSH3Duty.servers3_known`） |
| **来源登记** | 执行域不含来源 | 执行域不含来源 | 已包含在执行中（`FSH3Duty.filed_exact`） |

SK 的使用方法：

- **对全部正式合规执行证明的结论，可以直接用于服务器**（`FSH3Duty.within_servers3`）。
- **反方向不成立。** 只对 `ServersM3` 证明的结论，不能推广到全部合规执行。
- **给出反例时，先检查它是否满足 `Bound`。** 不满足时，它只说明合规执行域，不说明总是合规的服务器。`FSThree22.h3_three` 的三条见证都满足（`FSH3DutyEx.filed_apart`）。

**仍未形式化**：复用的合法条件（RFC 9111，P1，暂缓）；推送、CONNECT 与 0-RTT。FS 在本阶段之后按需维护。

<a id="questions"></a>
## 七、四个问题

**获得了什么新的 HTTP 安全知识。** HTTP/3 服务器只凭自己看到的内容，不足以在任何时候都遵守消息规则。它要么等到方法可以解码，要么只作出对每个方法都正确的响应；宣告请求完整则必须等到流结束的通知。只凭“已读到的内容刚好完整”就宣告，在另一次看起来相同的执行中会出错。HTTP/2 在已建模的规则下没有这两个问题。

**适用于哪些现实软件、版本、配置和行为。** 结论说的是直连的 HTTP/3 服务器，不涉及具体软件、版本或配置。用于实现时，要证明实现模型的动作由可见历史决定，并履行第一节的义务。

**哪些经过证明，哪些依赖其他依据。** 写明定理名的结论都由 Rocq 证明，没有公理。条文与定义的对应依靠人工审查，`Read_out` 与独立性的分类是用户裁决。没有做实验，也没有审查实现源码。

**未证明的假设会不会改变结论。** 有四处：

1. FIN 到达服务器只由 `CEnd` 表示，而 `CEnd` 要求内容已经读完。若实现以其他途径得知流已结束，要把它对应到 `CEnd`，否则本文关于宣告的限制不适用。
2. 服务器没有模型以外的途径得知未到达的内容。假设不成立时，只有对全部合规执行证明的结论仍然适用。
3. `SentR` 下，没有单独证明 G-解码 读法是否自动排除第二个原因。使用时按 `CautiousR` 或 `FSH3Duty.arrived_bound` 检查。
4. 见证只用 QPACK 静态表。一般定理不受此限制。
