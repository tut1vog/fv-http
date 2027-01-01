<!-- entry results-main 2035 -->

- **HTTP/3 的连接合规与四种作答时刻已进入联合执行（FS-III-A，已评审，整改完成）。** 客户端与服务器各有只看自己事件的合规定义，两端分别合规即可推出双方对单元与字段的理解一致，包括 SETTINGS 尚未读到的部分执行（`FSH3Conf.conf_consistent`）。服务器何时可以作答的四种候选严格嵌套（`FSH3Runs.timing_chain`）。“提前响应不依赖未收到的内容”写成两条执行的比较，并证明它不能写成单条执行的性质（`FSH3Early.independent_iff`、`FSH3Peek.no_trace_property`），所以只看一条连接无法判断服务器是否遵守它。合规仍不保证响应归属（`FSH3Use.conf21_open`）。客户端先发送未知类型的帧时，只要客户端使用了响应，SD 2.1 就会把一类合规且无歧义的提前响应判为失步（`FSH3Use.ahead_astray`），即使服务器满足上述独立性（`FSH3Serve.ahead_served`），这是定义与读法不相容，不是协议缺陷。见[报告](fs-iii-a.md)。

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
- **HTTP/3 的连接合规（FS-III-A）**：没有服务器推送、CONNECT、0-RTT 与错误码，不检查消息内帧的次序与消息格式。FIN、RESET 与 STOP_SENDING 没有到达事件，客户端只写出半个帧的情形无法表示。SHOULD 等级只检查关闭前的 GOAWAY。本端 SETTINGS 先于消息帧写出是执行域限制，条文没有直接规定这个次序，去掉它不影响已有结论（`FSH3Order.sets_exact`）。完整的见证只用静态表。何时可以宣布消息完整仍未裁决（HSD-H3-G5），所以 `FSH3Use.conf21_verdict` 以 `Prompted` 为前提。提前响应的独立性是服务器的义务，不在连接合规之内，各实现都要单独证明。在 G-字节 与 G-流 下，SD 2.1 对只收到未知帧时的作答判为失步，这样的判定不能当作协议缺陷。见 [`fs-iii-a.md`](fs-iii-a.md)。

<!-- entry roadmap-done 2817 -->
| FS-III-A：HTTP/3 的连接合规与多解释 | 客户端与服务器的合规入口、四种作答时刻、提前响应的独立性、SD 2.1 接口；下一步是 FS-III-B | [报告](fs-iii-a.md) |

<!-- entry architecture-relations 7855 -->
| HTTP/3 每一端的合规 → 联合执行 → SD 2.1 | 已证：两端分别合规即可合成（`FSH3Conf.ends_conf`），SD 2.1 的判定另需 `Prompted` | `theories/FSH3Local.v`、`theories/FSH3Conf.v`、`theories/FSH3Runs.v`、`theories/FSH3Src.v`、`theories/FSH3Use.v`、`theories/FSH3Order.v` | 消息格式、推送与隧道 |
| HTTP/3 服务器的局部可见历史 → 提前响应的独立性 | 已证：独立性等价于由可见历史决定动作（`FSH3Early.independent_iff`） | `theories/FSH3Stage.v`、`theories/FSH3Early.v`、`theories/FSH3Peek.v`、`theories/FSH3Serve.v` | 对端 RESET 与 STOP_SENDING 的到达 |

<!-- entry guide-paths 9265 -->
- 想知道 HTTP/3 服务器可以多早作答、为什么“不依赖未收到的内容”不能从一条连接上看出来：读 [`fs-iii-a.md`](fs-iii-a.md)，定义在 `theories/FSH3Early.v`，反例在 `theories/FSH3Peek.v`。
