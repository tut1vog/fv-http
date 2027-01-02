# FS-VI-B　HTTP/3 推送与 SD 2.3 候选扩展（FS107 至 FS116）

**状态：已闭合（2027-01-01）。** 用户评审为 A−，三项整改见[第十三节](#rework)。用户接受 HTTP/2 与 HTTP/3 的统一设计，认可 `RUse` 为候选主解释（[D13](fs-i-a.md#d13)），并把推送流的发送顺序登记为 Unresolved（[D14](fs-i-a.md#d14)）。正式统一的判据由 [FS-VI-C](research-goals.md#fs-vi-c) 完成。本阶段登记为 [FS-VI-B](research-goals.md#fs-vi-b)，承接 [FS-VI-A](fs-vi-a.md#h3)，支撑 SK-Q7 的 `BL-H3/1`。[SD 2.2](sd2-2.md)、五项安全核心、抽象失步定义与 HF 都没有改动，总裁决不变。

**本文关于推送的安全判定，都使用 SD 2.3 的候选事实提取，不是正式版本的裁决。** SD 2.3 没有发布。证明在 `theories/FSH3Push*.v` 与 `theories/FSPush23Use.v`，不依赖公理，没有未完成的证明。

## 一、结论与建议

| 问题 | 结论 |
| --- | --- |
| HTTP/3 推送能否进入正式的合规域 | 能。连接层为 `FSH3PushConf.PushConf`，完整消息层为 `FSH3PushMsg.FullPushConf`。没有推送时与原合规域一致，见[第七节](#old) |
| 用什么标识被承诺的请求 | Push ID，范围是一条 HTTP/3 连接。请求流编号、推送流编号和父请求都不是这个身份的一部分 |
| 同一个 Push ID 被多次承诺 | 是同一个事务的多个关联，不产生多个事务 |
| 承诺须在什么时刻之前存在 | 客户端使用响应之前（`RUse`）。用户裁定为候选主解释（[D13](fs-i-a.md#d13)） |
| 推送流先到、承诺后到，是否失步 | 到达本身不是。没有使用的内容没有归属可判；承诺存在之后再使用，不会因为先到而出错 |
| 先使用、后补承诺，能否修复 | 不能。失步不可撤销 |
| 三种状态是否够用 | 够用，不需要改变 `Pending` 的含义，也不需要提出版本级裁决，见[第六节](#pending) |
| SD 2.3 能否对两个协议版本采用同一种设计 | 设计已验证，用户已接受，见[第九节](#design)。**正式统一的判据还没有建立**：HTTP/2 的候选目前仍以发送时刻为界 |
| 服务器能否先发推送流、后发承诺 | **Unresolved**（F-H3-5，[D14](fs-i-a.md#d14)）：RFC 9114 是否允许，证据不足。两种顺序都已建模，候选的定义不依赖答案 |

<a id="audit"></a>
## 二、RFC 9114 推送条文审计（FS107）

分类沿用 [FS 的四类](fs-final.md#rfc)。依据是对 RFC 9114 原文的人工阅读。

| 规则 | 条文 | 分类 | 形式化 |
| --- | --- | --- | --- |
| 每次推送有唯一的 Push ID，从 0 到 `MAX_PUSH_ID` | §4.6、§7.2.5 | Required | `FSH3PushConf.promise_rules` |
| 客户端发出 `MAX_PUSH_ID` 之前，服务器不能推送 | §4.6、§7.2.7 | Required | 同上 |
| 只有客户端发送 `MAX_PUSH_ID`，且不得减小 | §7.2.7 | Required | `FSH3PushConf.push_ok` |
| `PUSH_PROMISE` 在请求流上发送，可以夹在响应的帧之间 | §4.1、§7.2.5 | Required | `FSH3PushConf.promise_rules` |
| 同一 Push ID 在多条请求流上承诺时，字段的名、值与顺序相同 | §4.6 | Required | `FSH3PushConf.told_same_` |
| 推送流以类型 1 和 Push ID 开头，之后才是帧 | §6.2.2 | Required | `FSH3PushConf.head_rules`、`FSH3PushConf.frame_after_id` |
| 每个 Push ID 只在一条推送流的开头出现 | §6.2.2 | Required | `FSH3PushConf.one_stream` |
| 推送流携带对被承诺请求的一个响应，不含 `PUSH_PROMISE` | §4.1、§6.2.2 | Required | `FSH3PushMsg.Pushed_fits` |
| 被承诺的请求安全、可缓存、没有正文与尾部，服务器对 `:authority` 有权威 | §4.6 | Required | `FSH3PushMsg.Promises3` |
| 客户端不得使用对不合规承诺的响应 | §4.6 | Required | `FSH3PushMsg.Heeds3` |
| `CANCEL_PUSH` 在控制流上。服务器只对已承诺的 Push ID 发送；客户端可以因乱序先读到它、后读到承诺 | §7.2.3 | Required | `FSH3PushMsg.cancel_rules` |
| 客户端只对已读到承诺的 Push ID 发送 `CANCEL_PUSH` | §7.2.3 | 条文只要求服务器对从未承诺的编号报错。模型取较严的一侧，是对客户端的收窄 | 同上 |
| 服务器读到取消之后，不再打开推送流 | §7.2.3，陈述句，没有规范性用词 | 模型归入 SHOULD 级别 | `FSH3Push23Ex.cancel_levels` |
| 读到 GOAWAY 之后不得承诺新的推送 | §5.2 | Required，条文直接写明“承诺” | `FSH3Push23Ex.bye_apart` |
| 推送流的字段段与承诺的字段段共用每个方向的 QPACK 上下文 | RFC 9204 §2.1、§4.4.1 | Required | `FSH3PushConf.sections_alike` |
| 承诺先于引用该资源的 HEADERS 或 DATA | §4.6，SHOULD | 没有写入：要看正文里引用了什么 | 无 |
| 承诺先于它的推送流 | 没有找到明文的 MUST | **Unresolved**，见下 | `FSH3PushConf.order` 的参数 |
| 长时间没有承诺时，客户端放弃推送流 | §4.6，SHOULD | 没有写入，属于活性 | 无 |

**与 HTTP/2 不同，GOAWAY 没有解释分歧。** §5.2 直接禁止“promise new pushes”，所以 [D12](fs-i-a.md#d12) 的两种解释在 HTTP/3 上不出现。已经承诺的推送可以继续完成。

<a id="order"></a>
### F-H3-5：承诺与推送流的发送顺序（D14，Unresolved）

需要分开三件事：

| 陈述 | 状态 |
| --- | --- |
| 推送流的数据可以先于承诺**到达** | RFC 明确支持。§4.6：“Due to reordering, push stream data can arrive before the corresponding PUSH_PROMISE frame.” |
| 没有要求承诺先**发送**的明文 MUST | 人工审查没有找到。§4.6 的 SHOULD 针对引用该资源的响应帧，不针对推送流 |
| RFC 明确允许服务器先发送推送流，再发送承诺 | **证据不足。** 本文不这样主张 |

反方证据也来自 §4.6：“The push ID is **then** included with the push stream that ultimately fulfills those promises.” 这句话把推送流描述为履行已有的承诺，而先到达的原因只归于 “reordering”。它描述的是通常过程，没有规范性用词，也不足以单独构成禁止。

处理方式：`FSH3PushConf.order` 有 `PromiseFirst` 与 `AnyOrder` 两个取值，本文的定理对两者都成立，或者写明需要哪一个。**候选的失步定义不含这个参数**，所以答案只决定哪些执行算合规，不改变任何一条执行的判定。F-H3-5 因此不阻碍候选设计，用户裁定它维持 Unresolved，也不必在版本发布前选定唯一解释（[D14](fs-i-a.md#d14)）。

**引用规则（用户裁定）：**

- 在 `AnyOrder` 上证明的普遍安全结论，可以用于 `PromiseFirst`。
- 只在 `PromiseFirst` 上成立的结论，须写明这个条件。
- 只存在于 `AnyOrder` 的违反见证，不能作为“RFC 允许失步”的证据。

<a id="identity"></a>
## 三、推送事务的身份（FS108）

| 概念 | 由什么给出 | 在候选中的作用 |
| --- | --- | --- |
| Request Stream ID | 客户端打开的双向流 | 客户端请求的身份，`TReq` |
| Push ID | `PUSH_PROMISE` 与推送流开头的编号 | 被承诺请求的身份，`TPush` |
| Push Stream ID | 服务器打开的单向流 | 只是承载响应的位置，`FSH3Push.Push_lane` |
| Promise Association | 哪条请求流上承诺了哪个 Push ID | 只是关系，`FSH3Push.Promised_on` |

- **一条推送流只有一个 Push ID**（`FSH3Push.one_push_id`），对所有执行成立。**一个 Push ID 只在一条推送流上**（`FSH3PushConf.one_stream`），要求合规。
- **多个关联不产生多个事务。** 每个 Push ID 在事实提取中只有一个被承诺的请求，不论承诺了多少次。实例 `FSH3Push23Ex.twice_one`：两条请求流承诺同一个 Push ID，只有一条推送流，判定为安全。
- **解码后的字段相同。** 两次承诺都被解码时，客户端得到的字段一致（`FSH3PushConf.told_same_`），并且就是服务器写下的字段（`FSH3PushConf.told_fields`）。
- **父请求的信息没有丢失。** `Promised_on` 保留了承诺所在的请求流，供以后的授权与缓存研究使用。它不参与归属判定。

**不合规的身份冲突不在这里解决。** 两条推送流使用同一个 Push ID，或同一 Push ID 的字段不同，都违反 RFC。候选在这些执行上仍有定义，但没有论证判定是否可信。这就是 F-H3-3，按用户裁定归入 [SD23-O1](fs-vi-a.md#sd23-o1)，作为独立义务保留，由 FS-VI-C 处理。

<a id="run"></a>
## 四、合规执行、乱序与 QPACK（FS109、FS110）

| 层次 | 内容 | 定义 |
| --- | --- | --- |
| 执行 | 传输、QPACK，加上响应的创建、写入归属与客户端的使用 | `FSH3Push.QRun` |
| 连接层合规 | 帧、流、Push ID、GOAWAY、QPACK | `FSH3PushConf.PushConf` |
| 判定所需的最小条件 | 连接层合规，解码标注正确，已送达的内容读完 | `FSH3PushMsg.Linked` |
| 完整消息层 | 再加请求、承诺与响应的消息规则 | `FSH3PushMsg.FullPushConf` |

| 性质 | 定理 |
| --- | --- |
| 合规执行的每个前缀仍然合规 | `FSH3PushConf.push_front`、`FSH3PushMsg.full_push_front` |
| 客户端读到的单元就是服务器写下的单元，推送流与承诺也在内 | `FSH3PushConf.units_alike` |
| 不论各条流以什么顺序到达，解码结果就是写入者的原意，可以使用动态表 | `FSH3PushConf.sections_alike` |
| 读到的承诺确实由服务器写出 | `FSH3PushConf.told_promised` |

SK 请求的 F-H3-1（推送流的帧结构，两端读法一致）与 F-H3-2（`HeaderFirst`、`OnceHeader`、`SameFields`）原来是假设，现在由协议合规推出，对应的定理见[第十节](#rest)。

**各种情形都有完整的执行**（`theories/FSH3Push23Ex.v`）：

| 情形 | 执行 | 候选的判定 |
| --- | --- | --- |
| 正常推送 | `usual_` | 安全 |
| 推送流先写、先到，读到承诺之后才使用 | `ahead_` | 安全，只在 `AnyOrder` 下合规 |
| 承诺已发出，客户端没有读到就使用 | `blind_` | 安全；`RTold` 判失步 |
| 还没有任何承诺就使用 | `rash_` | 失步 |
| 重复承诺同一 Push ID | `twice_` | 安全 |
| 两个推送并发，使用正确与用错 | `pair_` | 安全与失步各一 |
| 客户端取消，服务器不再推送或仍然推送 | `cancel_`、`cancel_late` | 安全 |
| 服务器中途重置推送流 | `reset_` | 安全 |
| 把父请求的响应写进推送流 | `wrong_` | 失步 |
| GOAWAY 之后完成已有的推送 | `bye_` | 安全 |

判定见 `FSH3Push23Ex.outcomes`，连接层合规见 `FSH3Push23Ex.these_linked` 与 `FSH3Push23Ex.loose_linked`。其中七条还满足完整消息层（`FSH3PushMsgEx.spoken_full`），包括 `ahead_`。

**客户端的几个阶段不能混为一谈：**

| 阶段 | 含义 | 候选是否要求 |
| --- | --- | --- |
| Received | 读到 `PUSH_PROMISE` 帧与 Push ID（`FSH3Push.Told`） | `RUse` 不要求，`RTold` 要求 |
| Decoded | 得到完整的请求字段，可能因 QPACK 阻塞而推迟（`FSH3PushConf.Decoded_promise`） | 不要求 |
| Validated | 确认承诺可用，例如安全、可缓存、有权威 | 不要求。合规域以 `Heeds3` 表达 |

读到承诺帧不等于知道被承诺的请求是什么。`FSH3Push23Ex.waits_here` 给出已读到而没有解码的执行。**后两个阶段没有写进安全定义**，这是用户的裁定。

<a id="when"></a>
## 五、承诺与响应的时刻（FS111）

一次推送涉及六个时刻：服务器建立身份、发送承诺、发送响应，客户端读到承诺、解码承诺、使用响应。四种读法选择其中不同的时刻作为界限：

| 读法 | 承诺须在此之前写出 | 采用情况（用户裁定） |
| --- | --- | --- |
| `RUse` | 客户端使用响应 | **候选主解释** |
| `RTold` | 客户端使用响应，而且客户端已读到承诺 | 保留，作为更强的客户端工程保证 |
| `RSend` | 响应字节写出 | 保留，作为发送顺序的对照 |
| `RMake` | 响应创建 | 不采用，只作更强的服务器策略对照 |
| `EverAstray`（REver） | 任何时刻，事后补上也算 | 拒绝 |

**精确关系，对全部登记执行成立，不要求合规：**

- `RMake` 比 `RSend` 严，`RSend` 比 `RUse` 严，`RTold` 比 `RUse` 严（`FSH3Push23.astray_chain`）。每一步多判的部分恰好是什么，分别由 `FSH3Push23.make_exact`、`FSH3Push23.send_exact`、`FSH3Push23.told_exact` 给出。
- `RSend` 与 `RTold` 互不包含（`FSH3Push23Ex.told_send_apart`）：一个谈服务器，一个谈客户端。
- **`RUse` 不是任意选的。** 它判为归属错误，当且仅当执行的某个前缀按“任何承诺都算”的最宽读法已经出错（`FSH3Push23.use_is`）。所以它恰好是最宽读法加上“不能事后修复”，没有附加别的要求。
- 最宽读法本身不可用：`FSH3Push23Ex.late_promise` 的执行先使用、后承诺，补发承诺之后，最宽读法把错误抹掉了，`RUse` 没有。

**什么条件保证安全。** 下面四项同时成立，再加 1 与 2 之一，执行就是安全的（`FSH3PushMsg.linked_safe`）：

| 前提 | 内容 | 由谁承担 |
| --- | --- | --- |
| `Linked` | 连接层合规，解码标注正确，已送达的内容读完 | 两端共同 |
| `Filed` | 响应按它所属的请求或 Push ID 写入对应的流 | 服务器 |
| `Timely_open_` | 只为已经开始到达的请求创建响应 | 服务器 |
| `By_lane` | 客户端把流上的内容用于该流对应的请求或 Push ID | 客户端 |


1. 客户端读到承诺之后才使用（`Waits`），此时服务器的发送顺序无关紧要；
2. 服务器先发承诺（`PromiseFirst`），此时客户端不等待也安全。

因此在上述前提下，**不论 F-H3-5 的答案是什么，等待承诺的客户端都有保证**。服务器先发响应、客户端又不等待时，这条定理不给出保证，但这不等于必然失步。

时序责任可以由服务器承担，也可以由客户端承担。这两种条件是否必要，没有证明，可由 SK 继续研究。

<a id="sd23"></a>
## 六、SD 2.3 候选（FS112、FS113）

候选由 `FSH3Push23.Viol23`、`FSH3Push23.Pending23`、`FSH3Push23.Safe23` 组成，事实提取为 `FSH3Push.side23`。

| 性质 | 适用范围 | 依据 |
| --- | --- | --- |
| 冻结的五项核心成立，当且仅当没有失步 | 全部登记执行，四种读法 | `FSH3Push.exact23` |
| 三种状态互斥 | 全部登记执行 | `FSH3Push23.apart23` |
| 内容用出之后，归属是否正确就固定了 | 全部登记执行，四种读法 | `FSH3Push23.fixed_use`、`FSH3Push23.astray_stays` |
| 完整的失步不可撤销 | 两端读法一致的执行（`Good3`），合规时自动满足 | `FSH3Push23.viol_stays`、`FSH3PushMsg.push_good` |
| 失步恰好是归属错误，没有别的来源 | `FSH3PushMsg.Linked` | `FSH3PushMsg.push_verdict` |
| 没有 `Pending` | `FSH3PushMsg.Linked` | `FSH3PushMsg.push_settled_` |
| 满足组合框架对一条连接的全部要求 | 四种读法 | `FSH3Push.lawful23` |
| 代理的客户端一侧使用推送时，组合判定与不可撤销性 | 上游满足同样的要求 | `FSH3Push23.relay23h_exact`、`FSH3Push23.relay23h_stays` |

<a id="pending"></a>
### `Pending` 的含义不需要改变

`Pending` 在 SD 2.2 中表示消息的结束位置还没有定下来。推送带来三种新的情形，逐一检查的结果是：

| 情形 | 归类 | 理由 |
| --- | --- | --- |
| 推送流已到，承诺没有到（`FSH3Push23.Waiting`） | 这一状态本身不是失步，也不是 `Pending` | 没有使用的内容没有归属可判 |
| 承诺已读到，客户端还不能核实其内容（`FSH3Push23.Unproved`） | 这一状态本身不是失步，也不是 `Pending` | 身份已经由 Push ID 确定，缺的是字段内容，不是归属 |
| 内容已经使用，当时没有承诺 | 失步 | 归属错误已经发生，不能撤销 |

**证明到什么程度：**

- 一条流上**还没有使用任何内容**时，这条流不产生归属错误（`FSH3Push23.waiting_silent`）。这个前提须单独给出：`Waiting` 只说推送流已被看到、有消息内容、没有读到承诺，没有排除客户端已经用掉其中一部分。
- 所以 `Waiting` 与 `Unproved` 都**不能推出没有失步**，同一执行中可以已经有别的违反。
- 两种状态与安全可以共存，`FSH3Push23Ex.waits_here` 各给出一个实例。这是存在性证据，不是普遍结论。
- 解码与使用都不改变消息是否未结束（`FSH3Push23.decode_silent`、`FSH3Push23.take_silent`）。

**不把等待算作 `Pending` 的理由。** `Pending` 提醒的是：不变的字节以后可能被读成另一种结果。等待承诺时，字节的边界与 Push ID 都已确定，缺少的是客户端是否、何时使用，这是尚未发生的行为。若算作 `Pending`，同一个词会有两种含义，SD 2.2 的已有结论也需要重新解释。

**“安全”因此不表示客户端已经具备使用条件。** 需要说明这一点时，应同时报告 `Waiting` 或 `Unproved`。它们是与判定正交的客户端状态，不是第四种判定。当前前缀判为安全，也不保证客户端下一步的使用仍然安全。

**`RUse` 的限制。** 服务器已发出承诺、客户端还没有收到就使用，可能判为安全（`FSH3Push23Ex.outcomes` 中的 `blind_`）。这只说明归属正确，没有证明客户端已经正确解码承诺、验证请求合法、确认资源与本地请求匹配，或者有权使用这份内容。

<a id="old"></a>
## 七、旧版本的保守性（FS114）

SD 2.2 的登记执行须先满足 `FSH3Push23.No_stray_frame`，才能原样作为候选的登记执行（`FSH3Push23.new_run`、`FSH3Push23.new_same`）：服务器没有在推送流这类单向流上写出未登记来源的 HEADERS 或 DATA。合规域上自动满足。下表不含不满足这一条的旧执行。

| 执行 | 关系 | 依据 |
| --- | --- | --- |
| SD 2.2 的正式 HTTP/3 合规域 | 属于新的合规域，失步等价，两边都没有未结束的消息 | `FSH3PushOld.full_new` |
| 新合规域中没有推送的执行 | 属于原合规域，失步等价 | `FSH3PushOld.full_old` |
| 不要求合规，但两端读法一致，且服务器单向流上没有消息帧（`Bare_uni`） | 三种状态分别等价 | `FSH3PushOld.old_viol`、`FSH3PushOld.old_safe` |
| 任意登记执行 | 归属错误恰好分成两部分：SD 2.2 已有的，与推送的 | `FSH3Push23.split22` |
| 服务器单向流上有 HEADERS 或 DATA，而没有推送合规 | **没有证明等价。** SD 2.2 不看那里，候选会看 | 无 |

与 HTTP/2 不同，这里没有出现第三部分（`FSPush23.Clash`）：Push ID 不是流编号，不会与客户端的请求重名。

<a id="server"></a>
## 八、服务器行为对应（FS115）

服务器能看到的是：到达的字节、流的结束，以及自己的动作（`FSH3PushServe.viewq`）。

| 层次 | 服务器的责任 | 精确对应 | 安全保证 |
| --- | --- | --- | --- |
| 连接层 | `FSH3PushServe.ConnEnd` | `FSH3PushServe.conn_servers`、`FSH3PushServe.conn_served` | `FSH3PushServe.conn_server_safe` |
| 完整消息层 | `FSH3PushServe.MsgEnd` | `FSH3PushServe.msg_servers`、`FSH3PushServe.msg_served`、`FSH3PushServe.full_servers` | `FSH3PushServe.server_safe` |

“精确对应”是指：一个结论对始终守规则的独立服务器的全部合规执行成立，当且仅当它对合规域中的全部执行成立。

- **客户端是否读到承诺，服务器看不见**（`FSH3PushServe.client_unseen`，实例 `FSH3Push23Ex.told_unseen`）。所以服务器无法从自己的可见历史判断 `RTold` 是否满足。
- **在本文比较的两种充分条件中，服务器能独立实施的是先发承诺。** 等待读到承诺再使用，需要客户端履行。没有证明服务器不存在别的可行保证。
- **“读完已送达的内容”是外加的共同执行条件**（`Read_out`），不属于任何一端。`full_servers` 与两条安全保证都把它写成单独的前提，不归给服务器。
- **消息层的全部结论都限于 `qr <> SentR`**：响应所绑定的方法须是服务器能够知道的。
- 两条安全保证还要求客户端遵守自己的规则、按流使用（`By_lane`），以及第五节的 1 或 2。
- 保证不是空的：`FSH3PushMsgEx.usual_served` 与 `FSH3PushMsgEx.ahead_served` 各给出一个满足全部责任的服务器与它的安全执行，后者只在 `AnyOrder` 下。

<a id="design"></a>
## 九、跨版本设计评审（FS116）

| 项目 | HTTP/2 | HTTP/3 | SD 2.3 的统一设计 |
| --- | --- | --- | --- |
| 客户端请求的身份 | 流编号 | 流编号 | 客户端自己的流 |
| 被承诺请求的身份 | 被承诺的流编号 | Push ID | **承诺中给出的编号** |
| 响应所在的流 | 与身份相同 | 与身份不同 | 位置与身份分开表达 |
| 重复承诺 | 不允许 | 允许，同一事务 | 每个身份只有一个请求 |
| 承诺先于响应 | 由同一条有序连接保证 | 没有明文要求（F-H3-5） | 属于协议规则，不写进失步的含义 |
| 归属的时刻 | 现有候选取发送时 | 使用时 | **使用时（`RUse`）** |
| 五项核心与 `Pending` | 不变 | 不变 | 不变 |

**把 HTTP/2 也改为使用时，在合规域内不改变判定。** 在合规且客户端按流使用（`By_filing`）的执行上，两种时刻完全相同（`FSPush23Use.same_use2`、`FSPush23Use.verdict_use2`）。这个范围之外，使用时刻判为归属错误的，发送时刻也判（`FSPush23Use.astray_use2`），反方向没有证明，差异的精确范围待 FS-VI-C 给出。HTTP/3 上，连接合规、服务器先发承诺、客户端按流使用时，两种时刻也相同（`FSPush23Use.same_use3`）。

**统一的是设计，不是正式判据。** HTTP/2 的 `FSPush23.Viol23` 现在仍是发送时刻的版本，`FSPush23Use.UAstray` 只是使用时刻的对照谓词。把 HTTP/2 正式切换到 `RUse`，并建立跨版本的统一入口，是 FS-VI-C 的任务（FS117、FS119）。

**用户已接受：SD 2.3 采用上表最后一列的统一设计，仍属方案 B。** 只扩展登记与事实提取，不改变核心与三种状态。本阶段没有发现需要版本级裁决的情形。是否冻结与发布，在 FS-VI-C 完成之后由 FS 评审，再由用户决定。

<a id="rest"></a>
## 十、剩余义务与没有覆盖的内容

**SK 提出的五项义务：**

| 编号 | 内容 | 本阶段结果 |
| --- | --- | --- |
| F-H3-1 | 推送流的帧结构，两端读法一致 | 已证：`FSH3PushConf.units_alike`、`FSH3PushMsg.wc_sound` |
| F-H3-2 | Push ID 先于帧；只用一次；字段相同 | 已证：`FSH3PushConf.frame_after_id`、`FSH3PushConf.one_stream`、`FSH3PushConf.told_same_` |
| F-H3-3 | 不合规的身份冲突 | 本阶段**没有解决**，归入 SD23-O1（P0）。2027-01-02 随 SD23-O1 闭合，处理方案见 [FS-VI-C](fs-vi-c.md#conflict) |
| F-H3-4 | 归属的时刻 | 已闭合：`RUse` 为候选主解释，依据见[第五节](#when)与[第九节](#design) |
| F-H3-5 | 承诺与推送流的发送顺序 | **Unresolved**（D14），两种顺序都已覆盖，见[第二节](#order) |

**限制：**

- HTTP/2 的正式候选仍以发送时刻为界。合规域之外，它与使用时刻的差异没有精确刻画（FS119）。
- 没有推送的一般旧执行须满足 `No_stray_frame`，才能直接对应到候选（FS120）。
- 推送流的编号由参数给出（哪些服务器单向流是推送流），不从字节推断。
- 代理转发推送时，还没有承诺的推送字节在 `RUse` 与 `RTold` 下暂时没有来源，所以代理提前取用它们的执行没有完整的组合语义（FS125）。代理怎样处理承诺，没有建模。
- 客户端放弃等待、取消不合规承诺属于活性，有限执行上不表达。
- “服务器应用了请求”不是单独的事件，只记录它创建的响应。
- 具体执行只使用 QPACK 静态表。动态表由一般定理覆盖。
- 推送内容的存储、匹配与复用由 SK-Q7-E3 承接。
- 来源登记是否如实反映真实服务器，仍是对应假设。

SK 一侧的定义迁移到这里的正式定义，由 SK 承接，不在本阶段。

## 十一、四个问题

- **获得了什么新的安全知识。** HTTP/3 推送的乱序到达本身不破坏归属，在承诺存在之前使用才会。在 `Linked`、`Filed`、`Timely_open_`、`By_lane` 都成立时，客户端等待承诺，或服务器先发承诺，有一项就够。服务器看不到客户端是否读到承诺，所以在这两种充分条件中，它能独立实施的是先发承诺。
- **适用于哪些现实行为。** 启用推送的 HTTP/3 直连，包括乱序、并发、重复承诺、取消、重置与 GOAWAY。没有核对任何具体软件、版本或配置。
- **哪些经过证明，哪些依赖其他依据。** 写明定理名的结论有机器检查的证明。条文分类、F-H3-5 的证据评估、`Pending` 不应扩展的理由来自人工审查，读法的选择是用户裁定。
- **未证的假设能否改变结论。** F-H3-5 只影响哪些执行算合规，不影响判定。F-H3-3 可能改变合规域之外的判定，引用候选时须注明合规前提。来源登记不如实时，判定只对登记成立。

## 十二、检查

在 `nix develop`（Rocq 9.3.0）中编译全部十个文件，并在评审前对主要定理运行 `Print Assumptions`，结果都是 “Closed under the global context”。完整检查以 GitHub 上同一提交的运行为准。

<a id="rework"></a>
## 十三、评审整改（FS-F33 至 FS-F35）

评审中的编号是 FS-F31 至 FS-F33。FS-F31 与 FS-F32 已由 [FS-VI-A](fs-vi-a.md#rework) 使用，这里依次登记为 FS-F33 至 FS-F35。三项都只修改文档与注释，没有改动定义或证明。

| 编号 | 评审编号 | 要求 | 处理 |
| --- | --- | --- | --- |
| FS-F33 | FS-F31 | 修正等待状态的证明强度 | [第六节](#pending)写明 `waiting_silent` 的前提是没有使用，`Waiting` 与 `Unproved` 都不能推出没有失步，`waits_here` 只是存在性证据 |
| FS-F34 | FS-F32 | 补齐安全保证的前提，收紧服务器可见性的结论 | [第五节](#when)列出四项前提；[第八节](#server)改为“两种充分条件中能独立实施的”，并写明 `qr <> SentR` 与 `Read_out`；入口文档同步 |
| FS-F35 | FS-F33 | 区分统一设计与正式统一判据 | [第九节](#design)写明 HTTP/2 仍是发送时刻的版本，正式统一由 FS-VI-C 完成；[第十节](#rest)登记四项限制 |
