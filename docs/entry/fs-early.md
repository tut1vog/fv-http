<!-- entry results-main 2040 -->

- **三个版本的提前响应都有了跨执行的独立性定义（FS-IV，闭合）。** “不依赖未收到的内容”按各版本自己的可见历史陈述，已到达而没有读取的内容算作已收到（`FSH1Early.unread_counts`、`FSH2Early.cross_stream`）。HTTP/2 与 HTTP/3 上，每条合规连接都来自某个独立且总是合规的服务器，独立性不改变单条连接的合规执行域（`FSH2Seen.end_exact`、`FSH3Serve.conf_served`）。HTTP/1.1 按正式的 HEAD 解释则会变小：服务器在方法到齐之前作答时，有的连接只是碰巧合规（`FSH1Early.blind_exact`、`FSH1Early.hex_not_blind`）。正式解释下已有的失步不是服务器偷看未到达的内容造成的（`FSH1Early.formal_no_blind`）。HTTP/1.1 没有对应的明文，这项义务已裁定为 Admissible，主解释（[D11](fs-i-a.md#d11)），较宽的 `FSInterp.Conf` 保留。见[报告](fs-iv.md)。
- **HTTP/3 加上消息规则与完成义务后，总是合规的独立服务器只能产生一部分合规执行（FS-IV-B）。** 原因有两个，并已精确刻画：服务器得知流已结束，才能总是正确地宣告请求完整（`FSH3Duty.bound_told`）；按 `SentR` 解释时，已到达的信息还不能确定方法就作出带内容的响应，只有碰巧才合规（`FSH3DutyEx.by_chance`）。前一个原因适用于三种方法规则，后一个只属于 `SentR`。方法已到达而没有读取，但服务器只靠自己的动作就能得到时，可以算作可知（`FSH3Duty.arrived_bound`）。来源登记不受这些义务约束；把它另列为服务器的义务，再加上客户端按流使用，SD 2.2 下就没有失步（`FSH3DutyEx.filed_safe`）；只有独立性与消息义务不够（`FSH3DutyEx.duty_not_enough`）。见[报告](fs-iv-b.md)。

<!-- entry theorems-lines 4540 -->
## 提前响应的独立性（FS-IV）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSEarly.independent_iff`、`FSEarly.same_acts`、`FSEarly.first_difference` | 独立的服务器恰好由可见历史与动作的关系给出；可见历史相同则允许的动作相同；没有自由选择时，第一处差别是到达的内容 | 可见历史满足 `FSEarly.Lawful` |
| `FSEarly.served_only`、`FSEarly.served`、`FSEarly.over_exact` | 独立并总是履行某项义务的服务器，恰好产生“每一时刻、所有看起来相同的执行都履行义务”的执行 | 到达的内容不破坏义务 |
| `FSH1Seen.acts_local`、`FSH1Seen.conf_blind` | HTTP/1.1 服务器可做的动作与自己的合规只取决于可见历史 | 接受请求与放弃内容要求请求内容相同 |
| `FSH1Seen.answered_kind`、`FSH1Seen.early_kind` | 每个响应作出决定时已经到达了什么 | HF 运行 |
| `FSH1Early.early_pair`、`FSH1Early.peeks_dependent`、`FSH1Early.label_leak`、`FSH1Early.unread_counts` | 提前响应的合规见证；偷看的服务器；只按事件名字比较会漏判；已到达而没有读取的内容可以影响响应 | 无 |
| `FSH1Early.blind_exact`、`FSH1Early.blind_strict`、`FSH1Early.blind_used` | 总是合规的独立服务器的连接域，以及它与 `Conf`、H₂ 的严格关系；非空 | 每种等级与解释；严格性针对 H₁-发送 |
| `FSH2Seen.acts_local2`、`FSH2Seen.end_exact`、`FSH2Seen.message_exact` | HTTP/2 服务器可做的动作只取决于可见历史；独立性不改变单条连接的合规域 | 后两项分别对连接规则与消息规则 |
| `FSH2Early.early_streams`、`FSH2Early.cross_stream`、`FSH2Early.early_served` | 两条流上的提前响应见证；参考其他流已到达的内容仍然独立；见证来自总是合规的独立服务器 | 无 |
| `FSServer.servers1_is`、`FSServer.Two.servers2_is`、`FSServer.Three.servers3_is` | 对所有总是合规的独立服务器陈述的结论，等价于哪个连接域上的结论 | 单条连接的性质 |
| `FSH3Duty.kept_exact`、`FSH3Duty.bound_local`、`FSH3Duty.bound_split` | HTTP/3 加上消息规则与完成义务后，独立服务器的执行域及其精确内容 | 客户端合规；第二项要求方法规则不是 `SentR` |
| `FSH3DutyEx.by_chance`、`FSH3DutyEx.declared_apart`、`FSH3DutyEx.early_kept`、`FSH3DutyEx.arrived_enough` | 两种碰巧合规、提前响应、已到达而没有读取的见证 | 第一项与第四项要求作答时刻不晚于 G-字节 |
| `FSH3Duty.filed_exact`、`FSH3DutyEx.filed_safe`、`FSH3DutyEx.serving_safe`、`FSH3DutyEx.duty_not_enough` | 来源登记怎样与服务器行为组合；SD 2.2 下的充分条件；缺少来源义务时不够 | 第二、三项要求客户端按流使用 |

<!-- entry limitations-scope 4220 -->
- **提前响应的独立性（FS-IV）**：它是服务器的义务，要对实现模型的全部执行证明，不能从一条连接上看出来。它约束允许的动作，不约束实际的选择。HTTP/1.1 没有对应的条文，它是主解释（Admissible）；只对 `FSH1Early.Blind` 证明的结论不能推广到 `FSInterp.Conf`。时间与超时调度、随机选择的概率、外部应用状态的演化都没有形式化，所以对“两次执行会不会同时超时”没有结论。服务器从连接以外得知请求内容的情形不在模型中。HTTP/3 只含连接规则时执行域不变；加上消息规则与完成义务后，只对 `FSH3Duty.Bound` 证明的结论不能推广到全部合规执行。其中关于宣告请求完整的限制，依赖模型以 `CEnd` 表示 FIN 到达。见 [`fs-iv.md`](fs-iv.md) 与 [`fs-iv-b.md`](fs-iv-b.md)。

<!-- entry roadmap-done 2819 -->
| FS-IV：HTTP/1.1 与 HTTP/2 提前响应的行为合规 | 两个版本的可见历史与独立性、与连接和消息合规的关系、给 SK 的服务器量化接口；闭合 | [报告](fs-iv.md) |
| FS-IV-B：HTTP/3 消息层与服务器行为的对应 | 加上消息规则与完成义务后的执行域、来源登记的组合、SD 2.2 接口；闭合 | [报告](fs-iv-b.md) |

<!-- entry architecture-relations 7860 -->
| 服务器的可见历史 → 提前响应的独立性 → 合规执行域 | 已证：HTTP/2 的单条连接域不变，HTTP/3 只含连接规则时不变、加上消息规则与完成义务后变为 `FSH3Duty.Bound`，HTTP/1.1 在 H₁-发送 下变为 `FSH1Early.Blind` | `theories/FSEarly.v`、`theories/FSH1Seen.v`、`theories/FSH1Early.v`、`theories/FSH2Seen.v`、`theories/FSH2Early.v`、`theories/FSServer.v`、`theories/FSH3Duty.v` | 具体实现满足独立性 |

<!-- entry guide-paths 9270 -->
- 想知道服务器提前作答时可以参考什么、为什么“没有收到”与“没有读取”不同，以及这项要求何时改变合规执行域：读 [`fs-iv.md`](fs-iv.md)，共用的定义在 `theories/FSEarly.v`，给 SK 的接口在 `theories/FSServer.v`。HTTP/3 加上消息规则后的结论读 [`fs-iv-b.md`](fs-iv-b.md)。
