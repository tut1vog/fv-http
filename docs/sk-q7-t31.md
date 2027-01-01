# SK-Q7-T31 至 T40　HTTP/3 直连的无失步保证

**状态：已评审（2027-01-01），数学 A，安全知识 K2；SK-Q7-F11 至 F13 的文档整改已完成（[第十三节](#fixes)）。** S3-A 闭合，不安排 S3-B。 属于 [SK-Q7](research-goals.md#q7)，基线 `BL-H3/1`，判据 `SD-2.2`，是 S3-A。SD 2.2 与 FS 的冻结定义没有改动。证明在 `theories/SKH3Duty.v`，不依赖公理，没有未完成的证明。开工基准是 [S2-B](sk-q7-t25.md) 的提交。

## 一、问题与结论

客户端与服务器直连，双方都遵守 HTTP/3 规范。HTTP/3 的流身份与消息合规规则，能否保证服务器对请求的响应在事务语义上具有正确来源？独立服务器的可达性限制能否排除已有的否定见证？

**无条件裁决：OPEN。** 合规（加上完成义务 `Read_out`，不能只凭连接合规）已经排除了全部边界与次序上的失步，任何前缀都不会停在未定状态。剩下的失步只能来自两项端点责任，再加一项绑定时机；三者都不是 RFC 的 Required，也没有哪条条文要求或描述违反它们的行为（[第五节](#wit)）。独立服务器的可达域**没有**排除任何一条现有的否定见证（[第六节](#bound)）。

**本阶段最重要的发现：本轮审查的提前作答见证中，有独立 RFC 解释依据的那一条，SD 2.2 不判为失步。** 客户端先写出一个未知类型的完整帧，服务器在只收到它的一部分字节时就在这条流上作答。这条执行在 SD 2.1 下是失步（`FSH3Use.ahead_there`），在 SD 2.2 下不是，而且每个前缀都是 `Safe`（`SKH3Duty.ahead_split`）。原因是 SD 2.2 对 HTTP/3 按**流是否已被打开**（客户端写出过任一完整帧，含未知类型帧）判定，而不是按请求消息是否已经开始。这条见证的解释依据与证据边界见[第七节](#opened)：它说明的是两个判据在这条执行上的裁决差异，不是一份已经通过全部 RFC 合规验证的服务器行为，也不是 HTTP/3 全部提前响应机制的穷尽结论。其余的 SD 2.2 否定见证同样只是自由来源登记与自由绑定时机的产物，按 S2-B 的经验不再投入多轮元理论研究。

**判定只需要连接规则与完成义务。** `SKH3Duty.conf22_verdict`：合规执行加上 `Read_out`，失步当且仅当 `FSJoinGap.Astray_open`。`FSThree22.full22_verdict` 还要求消息规则（`Asks`、`Shaped`、`Answers`），这里证明它们不是必需的。

**条件保证成立，而且前提比现有的弱。** 三项条件：响应只绑定到已经打开的流（`FSH3Entry.Timely_open`）、服务器把每个响应的帧写在它被绑定到的流上（`HXMade3.Own_stream`）、客户端按流使用（`TRMade3.By_stream`）。它们覆盖三种方法规则、两端的两级、全部作答时刻解释与每个有限前缀，结论是 `Safe`（`SKH3Duty.open_safe`、`SKH3Duty.servers_safe3`）。`FSH3DutyEx.filed_safe` 要求的 `FSH3Duty.Filed` 严格更强（`SKH3Duty.filed_weaker`、`SKH3Duty.filed_strict`）。

| 执行域 | 本轮的结论 |
| --- | --- |
| `FullMessageConf22` | 失步当且仅当 `Astray_open`（`SKH3Duty.conf22_verdict`，不需要消息规则）。没有普遍的安全保证（`FSThree22.h3_three`）；没有未定状态（`SKH3Duty.never_pending3`）；失步不撤销（`SKH3Duty.viol_stays3`） |
| `FullMessageConf22` 加 `Bound` | **结论不变**。现有的三条否定见证都属于独立服务器的可达域（`FSH3DutyEx.filed_apart`、`SKH3Duty.bound_early`），`Bound` 没有排除任何一条 |
| `FullMessageConf22` 加 `Filed` 与 `By_stream` | 安全（`FSH3DutyEx.filed_safe`）。但这组前提不是最弱的：`Timely_open` + `Own_stream` + `By_stream` 就够（`SKH3Duty.open_safe`），而且不要求消息规则 |

每格对三种方法规则（`KnownR`、`SentR`、`CautiousR`）、两端的 MUST 与 SHOULD 两级、以及每种作答时刻解释都相同。G-字节是正式解释，上面的定理对 `r` 全称量化，因此也覆盖仍未决的 G-流。只有 `ahead_split` 的见证固定在 G-字节上。

<a id="domain"></a>
## 二、研究域的冻结（T31）

- **基线。** `BL-H3/1`：RFC 9110、RFC 9114，传输层 RFC 9000；客户端与服务器直连，一条连接。不含服务器推送、CONNECT 隧道、0-RTT 与缓存复用（[FS 合规域](fs-final.md#domains)）。
- **判据。** `SD-2.2`，三种状态按[定义](research-goals.md#sd22)。本文把它们写成 `SKH3Duty.Viol3`、`Pending3`、`Safe3`：`Viol3` 就是直连判据 `FSFinalNine.sideF_of` 取 `Http3`（`SKH3Duty.viol3_side`，与 `FSThree22.h3_side` 相同），未定的边界是 `FSJoinState.Open_end`。
- **执行域。** `FSThree22.FullMessageConf22` 即 `FSH3Full.FullMessageConf21`：一条合规连接的执行 `TRMade3.WRun`，加消息规则与完成义务 `FSH3Done.Read_out`。HSD-H3-G5 的裁决不变，`Read_out` 保留为 Required。
- **解释。** 作答时刻的三种读法中，G-字节（`ByteG`）是正式解释，G-流（`StreamG`）未决，G-读与 G-解码是策略（`FSH3Use.Formal`、`FSH3Use.Settled`）。方法绑定的三种规则都覆盖。两端的等级都覆盖。
- **接口。** 服务器层用 `FSH3Duty.ServersM3`（`FSH3Duty.servers3_msg`）。按 [FS-IV-B](fs-iv-b.md#sk) 的要求，`Bound`（独立服务器的可达范围）与 `Filed`（额外的端点责任）分别陈述，不混为同一个安全前提。

## 三、条件定理的分解（T32）

| 原前提或结论 | 现在的情况 | 定理 |
| --- | --- | --- |
| 判定需要消息规则 | 不需要。连接规则加 `Read_out` 就给出“失步 ⟺ `Astray_open`” | `SKH3Duty.conf22_verdict`（原 `FSThree22.full22_verdict`） |
| 没有未定的边界 | 由合规与 `Read_out` 推出，每个前缀都成立 | `SKH3Duty.never_pending3` |
| `Filed` | 严格强于所需。它推出 `Timely_open` 与 `Own_stream`，反过来不成立 | `SKH3Duty.filed_weaker`、`SKH3Duty.filed_strict` |
| 条件保证的前提 | `Timely_open`、`Own_stream`、`By_stream`，不要求消息规则，不要求 `Bound` | `SKH3Duty.open_safe`、`SKH3Duty.servers_safe3` |
| 失步的充要条件 | 固定两项内容契约后，失步恰好是“用到了一个被绑定到尚未打开的流的响应内容” | `SKH3Duty.viol_exact3` |

**`Filed` 与三项条件的差别在于“到达”与“写出”。** `Filed` 要求服务器在**这条流的字节已经到达服务器**之后才创建并绑定响应（`FSH3Duty.Rule_` 的 `k_in j v <> []`）；`Timely_open` 只要求**客户端已经在这条流上写出过一个完整帧**。`SKH3Duty.mid3` 是两者之间的执行：客户端已经写出两个请求，服务器还没有收到任何字节，响应在这时绑定。它满足三项条件、每个前缀都是 `Safe`，但不满足 `Filed`（`SKH3Duty.filed_strict`）。所以 SK 引用 `open_safe`，只有在要求服务器本地可核对时才引用 `Filed`。

**这与 HTTP/2 的工程区别相同。** `Timely_open` 是联合执行上的条件，服务器一般不能只凭自身状态核对客户端何时写出；`Filed` 可以（它只看服务器的可见历史，`FSH3Duty.filed_exact`）。数学条件更弱不等于工程接口更好。

## 四、前缀保证（T33）

| 状态 | 保持关系 | 定理 |
| --- | --- | --- |
| `Viol3` | 前缀失步则整条执行失步（反之不然） | `SKH3Duty.viol_stays3` |
| `Pending3` | 永远不出现：合规加 `Read_out` 时没有未定的边界 | `SKH3Duty.never_pending3` |
| `Safe3` | 整条执行没有失步时，每个前缀都是 `Safe3` | `SKH3Duty.prefix_safe3` |

所以每个前缀不是 `Safe3` 就是 `Viol3`。这与 HTTP/2 相同（`SKH2Duty.never_pending`），与 HTTP/1.1 不同：HTTP/1.1 的条件保证里有满足全部条件的 `Pending` 实例（`SKH1Duty.used_pending`）。三条定理的前提只有合规与 `Read_out`，不含来源与使用的条件。

<a id="wit"></a>
## 五、否定见证的审计（T34）

合规执行上的每一次 SD 2.2 失步都至少违反下面一项（由 `SKH3Duty.conf22_verdict` 与 `viol_exact3`）：

| 违反 | 见证 | FS 的分类 | 有没有独立的行为依据 |
| --- | --- | --- | --- |
| 响应的帧写在它不是为之生成的流上（`Own_stream`） | `FSH3Use.wrong_source`（`FSThree22.h3_three`） | D9 的 R-实例，Unresolved | 没有。条文不决定来源登记 |
| 客户端把流 i 的内容用于别的请求（`By_stream`） | `FSH3Use.wrong_use`（同上） | D10：应用层的使用为 Policy | 没有。这是应用程序的错误 |
| 响应被绑定到一条尚未打开的流（`Timely_open`） | `SKH3Duty.early3` | 没有对应的分类 | 没有。`TRMade3` 的 `MR_make` 只要求来源是一个请求流号 |

**`early3` 是本阶段新增的见证。** 连接取 `FSH3Runs.full_`（两个请求，两个响应），登记按时间顺序：

1. SETTINGS 交换之后、客户端打开任何请求流之前，服务器就创建了两个响应，分别绑定到流 0、流 4；
2. 客户端在流 0、流 4 上发出请求，服务器读到它们；
3. 服务器把响应写在各自的流上；
4. 客户端按流使用两个响应。

它对三种方法规则、两端每个等级、每种作答时刻解释都满足 `FullMessageConf22`，满足 `Own_stream` 与 `By_stream`，内容被用到，不满足 `Timely_open`，因而失步（`SKH3Duty.early_record`）。**它不计作 NO**：`MR_make` 允许这种提前登记，和 HTTP/2 的 `SKH2Duty.timing_needed` 是同一种模型自由度。`SKH3Duty.rebind3` 给出对照：`early3` 与 `FSH3Use.right_` 的连接相同、每个响应的来源登记相同、客户端的使用相同，只差绑定时刻，一个失步，一个每个前缀都是 `Safe`。

**HTTP/3 现有的两条否定见证与 HTTP/2 的完全同类。** `wrong_source` 与 `wrong_use` 都只是自由的来源与使用登记。按 S2-B 的经验，这里不再为它们安排元理论研究轮次。

<a id="bound"></a>
## 六、`Bound` 的审计（T35）

`Bound` 描述独立并且总是合规的服务器的可达范围。按 `FSH3Duty.bound_local`，在 `KnownR` 与 `CautiousR` 下它等价于 `FSH3Full.Told_first`（服务器先收到流结束的通知，再宣告请求完整）；`SentR` 下还要求每一时刻的响应对请求仍可能取的每个方法都正确（`FSH3Duty.bound_split`）。

**它排除了哪些执行：** 只排除与**宣告请求完整的时机**有关的执行（`FSH3DutyEx.declared_apart`），以及 `SentR` 下方法尚不确定就作出带内容响应的执行（`FSH3DutyEx.by_chance`）。

**它没有排除任何一条 SD 2.2 的否定见证：**

| 见证 | 是否在 `Bound` 中 | 定理 |
| --- | --- | --- |
| `wrong_source` | 是 | `FSH3DutyEx.filed_apart` |
| `wrong_use` | 是 | 同上 |
| `early3` | 是 | `SKH3Duty.bound_early` |

所以第二个执行域（`FullMessageConf22` 加 `Bound`）上的裁决与第一个相同。来源登记、使用登记与绑定时机都属于服务器或客户端的可见动作，不违反独立性，也不违反消息义务（`FSH3DutyEx.duty_not_enough`）。**条件保证不以 `Bound` 为前提**：`SKH3Duty.open_safe` 只用单条执行的三项条件，`servers_safe3` 由它直接得到。

## 七、请求开始时间（T36）

`FSJoinGap.Opened j c` 的形式化内容是：客户端在流 j 上写出过至少一个完整帧。`SKH3Duty.opened_frame` 把它写成显式形式：`Opened j c` 当且仅当执行里有一个 `XSay AtClient j` 事件。

<a id="opened"></a>
**`Opened` 是 SD 2.2 使用的正式判定事实，不是传输层或语义层的概念（SK-Q7-F12）。** 它由“客户端写出过一个完整帧”这一个事件确定，下面四件事各自独立，不能互相代替：

| 事实 | 与 `Opened` 的关系 |
| --- | --- |
| QUIC 传输层的流状态（RFC 9000） | 另一回事。本研究不按 QUIC 的流状态定义 `Opened`，也没有证明两者对应 |
| 服务器是否收到了这个完整帧 | 另一回事。`Opened` 只看客户端写出；到达与否由 `XArrive` 表示，是 `FSH3Duty.Filed` 关心的事 |
| 服务器是否看到了请求 HEADERS | 另一回事。服务器可能一个字节都没读 |
| 请求消息在语义上是否已经开始 | 另一回事，那是 `TRMade3.Begun`（写出过一个消息帧） |

特别是**半帧到达**：客户端已经写出完整帧与服务器只收到其中一部分字节可以同时成立；此时 `Opened` 成立，`Filed` 不成立。

| 区分 | 是否使流“已打开” |
| --- | --- |
| 客户端写出一个 HEADERS 或 DATA 帧（消息帧） | 是。这同时也使请求“已开始”（`TRMade3.Begun`） |
| 客户端写出一个**未知类型**的完整帧 | 是，但请求尚未开始 |
| 只有字节到达（`XArrive`），没有写出任何帧 | 否。`Opened` 只看客户端写出的事件，不看到达 |
| 帧写出了而只到达了一部分（半帧） | 已打开。到达多少不影响 `Opened`，只影响 `Filed` |

**两个判据在这里分开。** SD 2.1 的失步用 `Begun`（`TRMade3.Astray`），SD 2.2 用 `Opened`（`Astray_open`），差集是 `FSJoinGap.Ahead`：响应绑定到一条已打开、但请求尚未开始的流（`FSThree22.final3_old`）。`FSH3Use.ahead_` 正是这种执行：客户端先发未知类型帧，服务器在只收到它的两个字节时作答。结论（`SKH3Duty.ahead_split`）：

**`ahead_split` 的证据范围（SK-Q7-F13）。** 定理直接用的前提是 `FSH3Use.Conf21 v ByteG plain ahead_x` 与 `Read_out (conn ahead_x)`，不是 `FullMessageConf22`，也不是 `Bound`：

| 性质 | 状态 |
| --- | --- |
| `Conf21`（连接合规，G-字节） | 已证明（`SKH3Duty.ahead_split`，经 `FSH3Use.ahead_conf`） |
| `Read_out`（完成义务） | 已证明 |
| `Timely_open` | 已证明 |
| `Own_stream`、`By_stream` | 已证明 |
| `Timely`（请求消息已开始） | 不成立，已证明 |
| SD 2.1（`Desync_plus`） | 失步，已证明 |
| SD 2.2（`Viol3`） | 不失步，每个前缀 `Safe3`，已证明 |
| 完整消息合规（`Asks`、`Shaped`、`Answers`） | **本轮未由该定理给出** |
| 独立服务器层的适用性（`Bound`、`ServersM3`） | **本轮未由该定理给出** |

所以这条见证说明的是：**在现有的连接合规解释与完成义务下，两个判据在这条执行上给出不同的裁决。** 它没有说明这是一个已经通过全部 RFC 合规验证的服务器行为。最后两项没有补证，也不为它安排新的研究轮次（用户裁定）。

**这一点为什么重要，以及它的解释边界（SK-Q7-F11）。** HTTP/3 和 HTTP/2 一样，剩下的失步都落在端点登记上；但 HTTP/3 多出一类执行：请求流上先出现可以忽略的帧，服务器在请求 HEADERS 到达之前就作答。在本轮审查的提前作答见证中，未知类型帧先于请求 HEADERS 出现的这一条具有独立的 RFC 解释依据，FS 冻结的 G-字节解释接纳它（D8 裁定至少一个字节时作答为 Admissible，`FSH3Use.ahead_conf`）。RFC 9114 §4.1 有条件地允许在请求尚未全部发送完成时给出完整响应（前提是响应不依赖尚未发送和接收的请求部分），§4.1、§9 允许使用并要求忽略未知类型帧。下面几件事必须分开看：

| 行为 | 判断 |
| --- | --- |
| 客户端先发送未知类型帧 | 有条文依据 |
| 服务器忽略未知帧的语义 | RFC 明确要求 |
| 服务器在请求未全部收到时作答 | 有条件允许 |
| 服务器仅收到未知帧、尚未收到请求 HEADERS 时作答 | 当前冻结解释接纳，条文本身没有逐项确认 |
| 服务器根据未知帧的内容决定响应 | **不能**由上述条文推出 |

“提前作答”与“根据未知帧作答”不是一回事：服务器可以在观察到流上有活动之后产生一个不依赖请求内容的响应，但不能把未知帧当作具有已知请求语义的消息。本文也不声称这是 HTTP/3 全部可能的提前响应机制的穷尽清单。

因此**不建议**把 HTTP/1.1、HTTP/2 的 `Begun` 规则移用到 HTTP/3 的 SD 2.2 判定：流身份与请求消息身份在 HTTP/3 中确实不同（请求流上可能先出现可以忽略的扩展帧），而这条见证里没有出现响应被交付到另一条流、客户端使用了另一事务的内容、消息边界被错误解释或未经授权的数据交付，所以收紧判据目前缺乏独立的安全依据。三个版本也不必为形式统一而采用同一条件：HTTP/2 的 `Bound_begun` 本身也只是额外的充分条件，不是冻结 SD 定义里的强制执行规则。FS 的冻结定义不需要修改。

## 八、两端的责任（T37、T38）

**由规范与执行规则推出，不再假设：**

- **消息边界与次序。** 每条流上的响应以 FIN 结束，双方读到的都是对方写出的前缀（`FSThree22.sound_way`、`out_then`），所以没有边界失步；加上 `Read_out` 就没有未定的边界（`FSThree22.out_closed`）。
- **客户端只为自己已经开始的请求使用内容。** `TRMade3.W_take` 要求使用发生时客户端已经开始这个请求，`SKH3Duty.used_begun` 把它提成定理：`Takes t i p n` 蕴涵 `Begun n (conn t)`。所以“把内容用于一个根本不存在的请求”不在执行域内；客户端一侧剩下的只是**用错已有请求**。
- **按流归档。** 客户端使用的字节一定是它在这条流上读到的（`TRMade3.take_heard`）。这是协议层的关联，Required。

**剩下的责任：**

| 条件 | 谁兑现，何时 | 限制什么 | 来源 | 检查方法 |
| --- | --- | --- | --- | --- |
| `By_stream` | 客户端程序，使用内容时 | 从流 i 读到的内容只用于流 i 上的请求 | 客户端接口契约。D10 把应用层的使用列为 Policy | 检查读取接口是否按流句柄交付，调用者是否只读自己的流 |
| `Own_stream` | 服务器框架，写出帧时 | 响应 k 的帧只写在它被绑定到的流上 | 来源解释假设。对应 D9 的 R-实例，Unresolved | 检查输出缓冲是否按流分开，处理实例是否只持有自己的流 |
| `Timely_open` | 服务器，绑定响应时 | 只绑定到客户端已经打开的流 | 执行模型未要求，RFC 也没有规定绑定时机 | 服务器一侧的充分形式是 `Filed`：这条流有字节到达之后才创建响应；只看可见历史 |

**`Own_stream` 与 `Filed` 的分工。** `Filed` 同时给出 `Own_stream` 与 `Timely_open`（`FSH3Duty.filed_fine`），并且服务器自己就能核对；它是**额外的端点义务**，不归为 RFC Required，也没有被证明是无失步的必要条件。必要的只有 `viol_exact3` 给出的那条界线。

## 九、条件保证与非空实例（T39）

- **充分性。** 合规、`Read_out` 与三项条件，每个前缀都是 `Safe3`：`SKH3Duty.open_safe`；服务器层是 `SKH3Duty.servers_safe3`。
- **必要性（在固定两项内容契约的范围内）。** 固定 `Own_stream` 与 `By_stream`，失步**恰好**是：用到了某个响应的内容，而这个响应被绑定到它自己的流时，客户端还没有在这条流上写出任何帧（`SKH3Duty.viol_exact3`）。所以在这个范围内，绑定时机的责任对被用到的内容不能去掉。没有证明三项条件在逻辑上彼此独立。
- **条件不是空的。** `SKH3Duty.right_safe3`：`FSH3Use.right_` 对三种方法规则、每种解释与两端每个等级都满足 `FullMessageConf22`、三项条件，两个响应的正文都被用到（`Takes`），每个前缀都是 `Safe3`。
- **覆盖。** 正式解释：定理对 `r` 全称量化；合规等级：对 `v` 全称量化；方法规则：对 `q` 全称量化；实际使用：`right_`、`early3`、`mid3` 的登记都含 `WTake` 事件。
- **没有做到的非空性。** HTTP/1.1 证明了每条合规连接都有满足全部条件的登记（`SKH1Duty.make_there`），HTTP/2 证明了服务器一侧的对应结论（`SKH2Bind.every_conn`）。HTTP/3 只有上面这些具体实例，没有证明对应的一般结论。

## 十、裁决与剩余义务（T40）

| 项目 | 结论 |
| --- | --- |
| 数学质量 | A：声明范围内证明完整，不依赖公理 |
| 安全知识 | K2：判定、前缀保持与失步的精确条件已证；SD 2.1 与 SD 2.2 在未知类型帧上的分界已证，解释依据与证据边界见[第七节](#opened)；条件是否被真实程序兑现没有核对 |
| 目标进度 | S3-A 闭合。HTTP/3 的 P0 部分完成：条件保证覆盖三种方法规则、两级、两个层次与每个有限前缀；无条件裁决未定 |

**执行层的裁决：OPEN。** 按 [S2-A 的裁决标准](sk-q7-t15.md#left)：

- **无条件 YES** 需要目标域全部执行满足判据，或由正式的协议义务推出足够的安全条件。两条都不满足：`By_stream` 是应用契约，R-实例是 Unresolved，绑定时机没有规定；推送、CONNECT、0-RTT 与缓存复用未覆盖。
- **无条件 NO** 需要一条具有独立行为依据、符合目标解释与合规等级的违反执行。现有的三条见证都只说明登记与绑定在模型中是自由的；本轮审查到的、有独立 RFC 解释依据的那条执行（未知类型帧之后作答）在 SD 2.2 下**不是**失步。独立服务器的可达性与来源登记的忠实性仍是两个不同的问题，不能据此直接判 NO。

**服务器层的裁决：同样 OPEN，而且与执行层一致。** 三条否定见证都属于 `Bound`（[第六节](#bound)），所以限制为独立服务器不改变裁决；条件保证在服务器层成立（`servers_safe3`）。

**剩余义务（登记为 SK-Q7-O3）：** HTTP/3 响应的来源登记（D9 的 R-实例）与客户端使用仍是端点责任；绑定时机没有协议依据可循；目标域内的服务器推送、CONNECT 隧道、0-RTT 与缓存复用没有覆盖。不安排专门轮次；按 S2-B 的经验，只有出现新的协议证据时才重新启动。

**FS 维护需求：无。** 冻结定义不需要修改。特别是不要把 `Begun` 规则移用到 HTTP/3 的 SD 2.2 判定（第七节）。

**适用范围。** 只有客户端与服务器直连的一条连接，不含推送、CONNECT 隧道、0-RTT 与缓存复用。没有在真实软件上验证。

## 十一、四个问题

- **研究对象。** 双方都合规的 HTTP/3 连接，在三种方法规则、作答时刻的各种解释与两端的两个等级下，内容会不会用错。
- **发现。**
  - 判定只需要连接规则与完成义务，不需要消息规则；任何时刻都不会停在未定状态，失步不会撤销。
  - 剩下的失步恰好分成三类：服务器按流写出、客户端按流使用、不把响应绑定到尚未打开的流。前两项满足时，失步恰好是第三项在被用到的内容上被违反。
  - SD 2.1 与 SD 2.2 在“未知类型帧已写出、请求尚未开始”这一点上分界。本轮审查的提前作答见证中，有独立 RFC 解释依据的那一条，SD 2.2 不判为失步；`Opened` 是判定事实，与 QUIC 的流状态、到达、是否看到 HEADERS 和消息语义起点都分开。
  - 独立服务器的可达域只限制宣告请求完整的时机（以及 `SentR` 下的方法不确定），与事务归属无关，没有排除任何一条否定见证。
  - `Filed` 严格强于安全所需的条件；SK 应引用前提更弱的 `open_safe`。
- **现实影响。**
  - 事务归属的正确性落在实现内部：客户端库的按流交付接口、服务器框架的响应与流的绑定。
  - 客户端把内容用于一个尚未开始的请求，在模型里根本不可能；需要防的是用错已有的请求。
  - 预先准备可复用的内容不是问题；要避免的是在流被打开之前就把响应与这条流绑定。
  - 尚未证明存在跨用户影响、请求走私，或 RFC 必须修改的设计缺陷。
- **改变了哪些认识或工程决策。** 下面是充分的策略，不是 RFC 的新增强制义务。
  - 对于已确认满足本研究合规语义并履行完成义务的 HTTP/3 执行，响应边界与次序不再构成额外的 SD 2.2 证明义务；实际实现是否正确处理流状态、FIN 与消息次序仍须另行验证。
  - 工程上优先使用服务器本地可核对的 `Filed`（收到该流的字节后才创建响应，并只写在这条流上）；理论保证使用更弱的三项条件。
  - 在这条见证的范围内，未知类型帧不构成事务归属错误：按 SD 2.2，服务器在只收到未知帧时作答不判为失步。但“提前作答”与“根据未知帧的内容作答”要分开，后者不能由条文推出。若某个实现需要更严的保证，应当自己采用 `Filed` 或 `Grounded`，不要指望协议给出。

## 十二、检查

本地在 `nix develop`（Rocq 9.3.0）中编译 `theories/SKH3Duty.v` 及其依赖，并对第一至九节引用的本文定理（`conf22_verdict`、`never_pending3`、`viol_stays3`、`prefix_safe3`、`open_safe`、`viol_exact3`、`used_begun`、`opened_frame`、`early_record`、`bound_early`、`filed_weaker`、`filed_strict`、`servers_safe3`、`rebind3`、`right_safe3`、`ahead_split`）运行 `Print Assumptions`，结果都是 “Closed under the global context”。完整检查以 GitHub 上同一提交的运行为准。

<a id="fixes"></a>
## 十三、评审整改（SK-Q7-F11 至 F13）

| 编号 | 要求 | 处理 |
| --- | --- | --- |
| SK-Q7-F11 | 收紧未知类型帧的 RFC 解释，不把“唯一”推广为穷尽性结论 | 第一节与[第七节](#opened)改写：只说“本轮审查的提前作答见证中，有独立 RFC 解释依据的那一条”，并逐项区分五种行为，写明“提前作答”与“根据未知帧作答”不是一回事 |
| SK-Q7-F12 | 区分模型中的流打开与 QUIC 的流状态 | [第七节](#opened)新增一段与一张表：`Opened` 是 SD 2.2 的正式判定事实，与 QUIC 流状态、是否到达、是否看到 HEADERS、消息语义起点分别处理；半帧到达时 `Opened` 成立而 `Filed` 不成立 |
| SK-Q7-F13 | 补充 `ahead_split` 的证据范围 | [第七节](#opened)的见证表列出已证明的七项，并标明完整消息合规与独立服务器层的适用性本轮未由该定理给出。两项不补证，也不启动新的研究轮次 |

整改只改说明，没有改动定义或定理；`theories/SKH3Duty.v` 只改了文件头注释中对应的表述。评审同时裁定：不修改 HTTP/3 的 SD 2.2 判据，不重启 FS，不安排 S3-B；剩余义务 SK-Q7-O3 保留。
