# SK-Q7-T82 至 T91　HTTP/3 推送的服务器层、客户端知情与登记存在性

**状态：有条件通过（2027-01-02 评审），本版完成 SK-Q7-F27 至 F30 整改，见第十二节。** 属于 [SK-Q7](research-goals.md#q7)，是 [SK-Q7-E2](research-goals.md#q7e) 的第二部分（E2-B），接续 [SK-Q7-T72](sk-q7-t72.md)（E2-A，已评审、已合入），做法对照 HTTP/2 的 [SK-Q7-T62](sk-q7-t62.md)（E1-B）。证明在 `theories/SKH3PushServe.v` 与 `theories/SKH3PushServeEx.v`，不依赖公理，没有未完成的证明。HF、HF-X、FS 与 SD 2.2 的冻结定义没有改动。

**所用判据。** 与 E2-A 相同，全部结论使用 SK 的候选接口（`SKH3Push.tx`、`QRun`、`QAstray`），不是 SD 2.2 的正式裁决，也不引用 [FS-VI-B](fs-vi-b.md) 的正式定义，FS 定义一处未改。主解释按评审裁决取 `RUse`，FS-VI-B 评审已正式认可它为 SD 2.3 候选主解释（[D13](fs-i-a.md#d13)）。承诺与推送流的发送顺序维持 Unresolved（F-H3-5，[D14](fs-i-a.md#d14)），本文按 D14 的引用规则标明：对任意顺序成立的结论直接适用于 PromiseFirst，只在 PromiseFirst 下成立的结论带上条件，只在任意顺序下出现的失步不作为 RFC 允许失步的证据。向正式定义的迁移留给 E2-C，核对项见第十节。结论已迁移到 SD 2.3 的正式接口，见 [SK-Q7-E2-C](sk-q7-e2-c.md)。

## 一、结论

1. **四种解释构成偏序，`RUse` 最宽。** 在 `Sound3` 下，`RUse` 的失步都是 `RSend` 与 `RTold` 的失步，`RSend` 的失步都是 `RMake` 的失步（`SKH3PushServe.astray_order`）。所以在任何一种解释下安全的执行，在 `RUse` 下也安全（`SKH3PushServe.use_weakest`）。三处包含都是严格的，`RSend` 与 `RTold` 不可比较，所以这是偏序而不是一条链（`SKH3PushServeEx.made_early_split`、`SKH3PushServeEx.send_told_apart`），与 FS-VI-B 的结论一致。
2. **服务器的责任逐步可查，只看自己做过的事。** 在 `RUse`、`RTold` 下，服务器只需两条：为客户端请求创建响应之前已读到该请求的消息帧，每帧登记为所在流的事务的响应。推送响应的创建时刻与发送顺序都不是服务器责任（`SKH3PushServe.serves3_iff`、`serves3_step`、`serves3_act`）。
3. **`ToldFirst` 保证事务身份已经存在、客户端已获知 Push ID，但不保证客户端已经拿到被承诺的请求，更不保证它已经核对过可否使用。** 三层分别定义为 `Recv3`（读到承诺帧）、`Known3`（字段已解码）、`Vetted3`（字段通过客户端检查），后者推出前者，反过来都不成立，而且每一种反例在 `RUse`、`RTold` 下都没有失步（第四节）。
4. **推送的时序责任可以由任一端承担。** `RUse` 下，客户端先读承诺再使用（`ToldFirst`），或者服务器先发承诺再发推送响应（`PromiseSent`），两者各自足够（`SKH3PushServe.serves3_safe`、`SKH3PushServe.server_carries`）。后者属于 PromiseFirst 研究域内的条件结论（D14，见第六节）。
5. **独立服务器层的条件保证成立**，是 `SKH3Duty.servers_safe3` 带推送的推广（`SKH3PushServe.push_servers_safe3`）；没有推送时，新保证给回 `TRMade3.Astray` 意义下没有失步（`SKH3PushServe.old_again3`），由此也推出 SD 2.2 的 `Astray_open` 意义下没有失步（`SKH3PushServe.old_again_open`）。候选接口的普通请求起点 `Begun` 比 SD 2.2 的 `Opened` 严，两者不等价（F27，见第五节）。
6. **与 HTTP/2 不同，并非每条合规的 HTTP/3 连接都有满足当前候选服务器责任的登记。** 有这样的登记，当且仅当服务器只在读到请求流上的消息帧之后才在该流上作答（`AnswerAfter`），严格解释下还要先发承诺（`SKH3PushServe.every_conn3`）。FS 合规的 `FSH3Use.ahead_`（未知类型帧之后、请求之前作答）没有这样的登记（`SKH3PushServeEx.ahead_no_record`）。这只说明当前责任 `Serves3` 排除了 `ahead_`，不说明它有事务失步：SD 2.2 下同一连接每个前缀安全（`SKH3Duty.ahead_split`），当前责任可能严格强于所需（F28，第六节）。
7. **客户端一侧的登记存在性不靠空真。** 使用资格 `Elig` 只由客户端读到的内容和它对承诺的知情程度定义；任取资格内的一部分内容，都有一份登记恰好使用它们，每个前缀没有失步（`SKH3PushServe.every_use3`）。仍在等待承诺的推送数据没有资格，承诺已读到的推送数据有资格。

| 裁决对象 | 结果 |
| --- | --- |
| `BL-H3/1` 的无条件命题 | **OPEN**，不变 |
| 四种解释的关系（偏序） | `V_RUse ⊆ V_RSend ⊆ V_RMake`，`V_RUse ⊆ V_RTold`，都严格；`RSend`、`RTold` 互不包含 |
| `ToldFirst` 的含义 | 身份存在（`RUse`）与身份已知（`RTold`）；不含请求语义与使用资格 |
| 带推送的独立服务器 | 条件保证成立，每个前缀（`push_servers_safe3`） |
| 满足 `Serves3` 的服务器登记 | 恰好在 `AnswerAfter`（严格解释另加 `PromiseBefore`）的连接上存在；存在合规连接不满足。这是对当前候选服务器责任的刻画，不是对事务安全的刻画（F28） |
| 客户端登记存在性 | 任取有资格的内容都成立，资格独立定义，推送内容不被整体排除 |
| 完整实例 | 带有效请求与响应字段、QPACK 可解码、客户端解码并核对后使用；去掉推送部分后 FS 合规 |

## 二、时刻解释（T82）

按评审裁决，`SKH3PushServe.main3 = RUse`，`strong3 = RTold`，`RSend`、`RMake` 保留作对照，`REver` 不采用。

| 定理 | 内容 |
| --- | --- |
| `sent_before_use` | 一个字节被使用之前已经发出：用到它的时刻在发出它的时刻之后 |
| `send_use`、`told_use` | 在 `RSend` 或 `RTold` 下正确的使用，在 `RUse` 下也正确 |
| `astray_order` | 由上两条与 E2-A 的 `make_send` 得到违反集合的三处包含 |
| `use_weakest` | 任何解释下没有失步，`RUse` 下也没有 |

严格性的实例：

| 实例 | `RMake` | `RSend` | `RUse` | `RTold` |
| --- | --- | --- | --- | --- |
| `made_early`：响应在承诺之前创建、之后发送 | 失步 | 安全 | 安全 | 安全 |
| `SKH3PushEx.data_first`：推送流先于承诺发送 | 失步 | 失步 | 安全 | 安全 |
| `SKH3PushEx.used_early`：承诺已发出未到达，客户端先用 | 安全 | 安全 | 安全 | 失步 |

## 三、服务器的局部责任（T83）

`SKH3PushServe.sok r` 是服务器每一步的检查，`Serves3 r` 要求每一步都通过：

| 时刻 | 条件 | 依据 |
| --- | --- | --- |
| 为客户端流 i 创建响应 | 已读到 i 上的消息帧 | 服务器的读取 |
| 为 Push ID p 创建响应 | `RMake`：已发出 p 的承诺；其余：无 | 服务器的发送 |
| 在流 s 上发出消息帧 | 所属响应登记为 s 的事务（请求流为自身请求，推送流为流头的 Push ID）；`RSend` 下，推送流还要求已发出承诺 | 服务器自己的登记与发送 |

- 逐步核对，只用这一步之前的历史（`serves3_step`）；只依赖服务器自己的动作，过滤掉其余事件不改变结论（`serves3_act`）。
- 与 E2-A 整条执行上的条件等价：`OwnTx`、`TimelyReq` 加上所选解释的推送责任（`serves3_iff`）。两种较晚解释对服务器的要求相同，也最少（`serves3_late`）。
- 条件保证：加上候选协议义务 `Joint3`（`Sound3`、`HeaderFirst`）与客户端责任 `Client3`（按流使用；较晚解释下先读承诺），每个前缀没有失步（`serves3_safe`）。
- 服务器代为承担：服务器满足 `Serves3 RSend` 时，客户端只需按流使用，`RUse` 下每个前缀就没有失步（`server_carries`）。服务器能独立实施的是“先发承诺”，“先读承诺再使用”需要客户端履行。

## 四、客户端知道什么（T84）

F24 要求分开的三个层次：

| 层次 | 定义 | 依据的事件 |
| --- | --- | --- |
| Received（`Recv3`） | 读到带该 Push ID 的 PUSH_PROMISE 帧，即 `Told3` | `XRead AtClient i _ (UFrame (FPromise p _))` |
| Decoded（`Known3 c p fs`） | 该承诺帧（按其在流上读到的单元序号）所在的字段节已由解码器交出字段 `fs` | `XDec AtClient (Deliver s fs _) j`，`stream s = i` |
| Validated（`Vetted3 ok`） | 解码得到的字段通过客户端的检查 `ok`（§4.6：可缓存、安全、不带内容、服务器有权威） | 由参数 `ok` 表示，不固定具体检查 |

`UsesAfter L` 表示每次使用推送内容时客户端已具有 `L`。`ToldFirst` 就是 `UsesAfter Recv3`（`told_first_uses`）。

**评审提出的三种性质，分别裁决：**

| 性质 | `ToldFirst` 是否保证 | 依据 |
| --- | --- | --- |
| 事务身份已经存在（承诺已发出） | 是，需 `Sound3` | `told_gives`、`SKH3Push.told_first_said` |
| 客户端已获知身份（Push ID） | 是，按定义 | `told_first_uses` |
| 客户端已拥有判断能否使用的全部必要信息 | **否** | `SKH3PushServeEx.blocked_not_known`：承诺已读到、字段未解码，内容已被使用，`RUse`、`RTold` 下没有失步。这是已读未解码的抽象实例：执行中只是没有解码事件，没有建模动态表依赖确实造成了阻塞（F29） |

- 层次之间：`Known3` 推出 `Recv3`（`known_recv`），`Vetted3` 推出 `Known3`（`vetted_known`），所以 `UsesAfter Vetted3` 与 `UsesAfter Known3` 都推出 `ToldFirst`（`vetted_first_told`、`known_first_told`），前文的安全保证对更谨慎的客户端同样适用。
- 解码到的字段就是被承诺的请求：在候选义务 `DecodesTrue`（客户端解码所得即服务器放入承诺的字段，F-H3-6 的 QPACK 对应）与 `SameFields` 下，`Known3 c p fs` 推出 p 的被承诺请求就是 `fs`，与取哪个父请求上的承诺无关（`known_request`）。
- 解码了但不合格：`SKH3PushServeEx.known_not_vetted`，承诺字段是 POST，客户端解码后仍使用了推送内容，`RUse`、`RTold` 下没有失步，但不满足 `UsesAfter Vetted3`。§4.6 对这样的响应规定 MUST NOT 使用；这是客户端的责任，候选裁决看不到它。`SKH3PushServeEx.vetted_use` 是 GET 字段、核对后使用的对照。实例中的检查 `ok_get` 只看 `:method` 是否为 GET，不是 §4.6 的完整使用资格（可缓存、安全、不带内容、服务器有权威）；完整资格归 E3（F29）。

**结论。** 当前 SD 的事务归属只回答“内容是否用于它的事务”，`RUse` 下这个事务在使用时已经存在即可；`RTold` 再要求客户端知道 Push ID。客户端是否拿到了请求语义、是否核对过使用资格，是两项独立的客户端责任，不进入归属判定。把 `ToldFirst` 解释为“客户端已经知道被承诺的请求”过强，这与 F24 的整改一致。两个附加层次没有加入 SD 定义。

## 五、独立服务器（T85、T86）

- **执行域。** `SKH3PushServe.viewq` 是带推送的服务器视图：服务器看到到达自己的字节、被告知的流结束，以及自己的动作（写、读、解码、结束、创建响应、决定一帧属于哪个响应）；客户端的写、读、解码与使用都看不到。它满足 `FSEarly.Lawful`（`viewq_lawful`），与 `FSH3Early.seen` 同样划分可见性。
- **可达性。** `QKept r B`：服务器独立，且每条执行都满足 `Serves3 r`。对这样的全部服务器成立的结论，恰好是对全部满足 `Serves3 r` 的执行成立的结论；只取没有选择余地的服务器也一样（`qservers_exact`）。每条满足条件的执行都是某个这样的服务器的执行（`qserved`）。
- **条件保证。** `push_servers_safe3`：`QKept r` 的服务器，在 `Joint3` 与 `Client3 r` 下，每个前缀没有失步。这是 `SKH3Duty.servers_safe3` 带推送的推广：后者针对 SD 2.2 的无推送执行与 `Timely_open`，这里针对候选执行与 `TimelyReq`。`send_servers_use`：`QKept RSend` 的服务器，客户端只需按流使用，`RUse` 下每个前缀没有失步。
- **无推送回归。** `old_again3`：无推送的登记执行 `TRMade3.WRun`，非请求流上没有消息帧（`Pushless3`）时，`HeaderFirst` 自动成立，客户端没有推送可用，新定理给出每个前缀的 `~TRMade3.Astray`。这个判据以 `Begun` 为普通请求的起点，是 SD 2.1 在 `Read_out` 下的判据，不是 SD 2.2 的正式判据 `FSJoinGap.Astray_open`（起点 `Opened`）。`Astray_open` 推出 `Astray`（`open_old`），所以 `old_again_open` 给出每个前缀的 `~Astray_open`；反向不成立（`SKH3Duty.ahead_split`）。

## 六、服务器登记的存在性（T87）

**构造。** `bindc` 在服务器写出每个消息帧时，为所在流的事务创建一个响应并登记（`bindc_under`、`bindc_run`）。

**精确刻画。** 对任一运行中的连接 c，下面两者等价（`every_conn3`）：

- 存在登记 rt，传输就是 c，且满足 `Serves3 r`；
- `AnswerAfter c`（服务器只在读到请求流上的消息帧之后才在该流上写消息帧），并且在严格解释（`RMake`、`RSend`）下 `PromiseBefore c`（推送流的消息帧之前已发出该 Push ID 的承诺）。

必要性由 `serves_answer`、`serves_promise` 给出，充分性由 `bindc_serves` 给出；`push_every_conn3` 另给出这份登记属于某个独立、没有选择余地的服务器。

**与 HTTP/2 的差别。** HTTP/2 中每条合规连接都有这样的登记（`SKH2PushServe.push_every_conn`），因为流状态机推出“先读到请求再作答”。HTTP/3 的合规不推出 `AnswerAfter`：`FSH3Use.ahead_` 合规（`FSH3Use.ahead_conf`），服务器在只到达了一个未知类型帧时就作答，它没有满足服务器责任的登记（`SKH3PushServeEx.ahead_no_record`）。该差别与推送无关，推送本身没有增加服务器登记的前提（较晚解释下）。

**安全含义（SK-Q7-F28 更正）。** `ahead_` 不满足当前候选服务器责任，因此不存在满足该责任的登记；这只说明 `Serves3` 排除了这条连接。它**不说明**这条连接的响应一经使用就失步：`Serves3` 含 `TimelyReq`，普通请求以 `Begun` 起算，而 SD 2.2 以 `Opened` 起算，既有的 `SKH3Duty.ahead_split` 已经证明同一连接（`ahead_x`）有按流登记，在 SD 2.2 下每个前缀 `Safe3`（SD 2.1 下失步）。所以当前责任可能严格强于事务安全所需的条件。此前本节写作“这样的连接如果响应被使用，任何按流登记都是失步”，对 SD 2.2 不成立，已删除。`every_conn3` 与 `ahead_no_record` 作为对当前服务器契约的精确刻画保留；HTTP/3 是否确有 HTTP/2 没有的登记存在性限制，还是差异只来自候选接口沿用的 `Begun`，由 E2-C 在正式判据下回答。

**按 D14 的使用规则。** 较晚解释下的存在性只需 `AnswerAfter`，在 AnyOrder 域上成立。严格解释另需 `PromiseBefore`，只在 PromiseFirst 域上成立，结论须带这一条件；`server_carries` 同样是 PromiseFirst 域上的条件结论。`data_first` 之类只在 AnyOrder 中存在的失步见证，不作为 RFC 允许失步的证据。

## 七、客户端登记的存在性（T88）

评审要求：使用资格须独立定义，且不能通过排除全部推送内容得到空真；HTTP/3 中已经持有的数据可能仍在等待承诺。

**资格。** `Elig lb c s pos n`：客户端已读到 s 上位置 pos 的消息字节；s 的事务（按客户端读到的内容）是 n；若 n 是推送 p，客户端对 p 已具有 `lb`（例如 `told_b`：已读到承诺；也可取更强的解码层次）。资格只看客户端读到的内容与知情程度，不看裁决。

**定理** `every_use3`：对运行中的连接 c，客户端仍在连接中，`AnswerAfter`、`Sound3`、`HeaderFirst` 成立，`lb` 推出 `Told3` 时，任取一部分 U，登记 `record3 lb U c`：

- 传输就是 c，是候选执行；
- 客户端使用的恰好是 U 中有资格的字节（两个方向都成立）；
- 每个字节用于它所在流的事务（`ByTx`），每次推送使用时客户端已具有 `lb`；
- 服务器满足 `Serves3 main3`；两种较晚解释下每个前缀没有失步。

**非空。** U 取全部时，客户端使用它持有的全部有资格内容，包括承诺已读到的推送数据。仍在等待承诺的推送数据被排除，这由资格本身决定：使用它会违反 `ToldFirst`，并在 `RTold` 下失步（`SKH3PushEx.used_early_told`）。在 `RUse` 下，承诺已发出但尚未到达的数据即使被使用也不算失步，但客户端无法知道这一点，所以它不属于客户端可以据以行动的资格。T90 的完整实例中，被使用的内容包括推送响应的 HEADERS 与 DATA（`full3_all`）。

## 八、混合执行与适用性（T89）

`SKH3PushServeEx.mixed_safe` 是一条连接：

| 流 | 情形 |
| --- | --- |
| 0 | 客户端请求，被承诺 Push 0、Push 1 的父请求；响应被使用 |
| 4 | 客户端请求，被承诺 Push 0（第二个父请求）、Push 2 的父请求 |
| 3 | Push 0 的推送流；数据先于任何承诺被读出（`mixed_early`），之后使用 |
| 7 | Push 1 的推送流；客户端发出 CANCEL_PUSH，数据照样到达，读出后放弃读取，不使用 |
| 11 | Push 2 的推送流；承诺已读到，字段没有解码（已读未解码的抽象情形，可代表 QPACK 阻塞，但没有建模动态表依赖），内容被使用 |

四种解释下每个前缀都没有失步；服务器满足 `Serves3 RMake`，客户端满足 `Client3 RTold`；两个父请求都在；它不满足 `UsesAfter Known3`。

**适用性：**

| 行为 | 条件保证是否适用 | 说明 |
| --- | --- | --- |
| 普通请求 | 是 | `TimelyReq`、`OwnTx`、`ByTx` |
| 多父承诺 | 是 | 身份只取 Push ID（`SKH3Push.stands_blind`）；字段一致由 `SameFields` 承担 |
| 推送数据先到达、先读出 | 是 | 客户端只约束使用 |
| 取消 | 是 | 取消、放弃读取不进入判定 |
| 已读未解码（可代表 QPACK 阻塞） | 是，但只到 Received | 归属安全不受影响；请求语义与使用资格未知，属于客户端责任（第四节）。实际 QPACK 阻塞的协议对应归 F-H3-6 |

## 九、完整实例与保守性（T90）

`SKH3PushServeEx` 的 `fullc` 是一条连接，按片段拼成：`s1`（控制流与客户端请求）、`p1`（MAX_PUSH_ID）、`s2`（服务器读请求、解码、发响应头）、`p2`（PUSH_PROMISE）、`s3`（响应数据、客户端读响应头并解码）、`p3`（客户端读承诺并解码；推送流 7 的类型、Push ID、响应头、数据与结束；客户端读出并解码）、`s4`（客户端读响应数据）。

| 检查 | 结果 |
| --- | --- |
| 帧的字节 | 各帧带实际编码：响应 HEADERS、DATA 与 TRVia3Ex 相同；PUSH_PROMISE 为类型 0x05、长度、Push ID 0 与 QPACK 字段节 |
| 字段 | 承诺字段节解码为 `GET /b`（`full_fields`），它是 HF 接受的请求头（`pushed_accepted`，即 `FSH3Entry.ask_right`）；推送响应字段节解码为 `:status 200` |
| 传输与候选义务 | `CRun`；`Sound3`、`HeaderFirst`、`OnceHeader`、`SameFields`、`AnswerAfter`、`PromiseBefore` 都由计算判定 |
| 登记 | `full3 = record3 told_b (全部) fullc`，客户端使用持有的全部内容，包括推送流上的字节 |
| 客户端知情 | 每次推送使用时都满足 `Vetted3 ok_get`（只检查方法为 GET，不是完整的推送使用资格），承诺已解码为被承诺的请求（`Known3`、`Promise_said`） |
| 裁决 | 四种解释下每个前缀都没有失步；服务器满足每种解释的 `Serves3`（`full3_all`） |
| 无推送回归 | 去掉 `p1`、`p2`、`p3` 得到 `full0`，它在全部等级与时序读法下满足 FS 的 `Conf`（`full0_conf`、`full0_strip`） |

这是 T80 缺的完整实例，但仍不是 FS 意义上的推送合规证明：FS-VI-B 的正式推送合规域（`FSH3PushConf`）已经合入，但本文不引用它，由 E2-C 迁移时核对这个实例在正式合规域中。无推送回归另有 E2-A 的 `old_same3` 与本文的 `old_again3`。

## 十、阶段报告（T91）

**协议保证：**

- 推送事务有独立于流的身份（Push ID），一个 Push ID 一条推送流（§6.2.2），重复承诺字段相同（§4.6）；
- 协议不保证承诺先于推送流发送或到达（F-H3-5 / D14，Unresolved）。

**工程责任：**

| 责任 | 归属 | 可否逐步核对 | 依据 |
| --- | --- | --- | --- |
| 为客户端请求作答之前已读到请求的消息帧 | 服务器 | 能，服务器历史 | `TimelyReq`，候选充分条件；HTTP/3 合规不推出（`ahead_no_record`），对 SD 2.2 的事务安全未证明是必要的（F28） |
| 每帧登记为所在流的事务 | 服务器 | 能 | `OwnTx`；登记如实是对应假设 |
| 推送响应的创建时刻 | 无（`RUse`、`RTold`） | — | `serves3_late` |
| 按流使用 | 客户端 | 能 | `ByTx` |
| 先读承诺再使用（`RTold`；`RUse` 下可由服务器的先发承诺代替） | 客户端或服务器 | 各自能 | `serves3_safe`、`server_carries` |
| 解码承诺、核对使用资格 | 客户端 | 能 | §4.6 MUST NOT；不进入归属判定（第四节） |

**对应假设：** 登记如实反映响应由哪个请求的处理产生；客户端的使用事件如实反映它把内容用于哪个事务；`ok` 反映客户端实际执行的检查。

**FS 剩余义务（登记为需求，不改 FS 定义）：**

| 编号 | 需求 |
| --- | --- |
| F-H3-6 | `DecodesTrue`：客户端从承诺解码所得即服务器放入承诺的字段。需由 QPACK 合规推出，才能把 `Known3` 解读为“已知被承诺的请求”；实际 QPACK 阻塞（动态表依赖导致解码等待）的协议对应也归入这里（F29）。**批准，P0** |
| F-H3-8（新） | `AnswerAfter` 与 HTTP/3 合规的关系：合规不推出它（`ahead_no_record`）。**裁决：不把 `AnswerAfter` 提升为 RFC 合规义务，也不排除提前响应的使用**；改为审查以 `Opened` 为起点时最弱的可用服务器责任及其登记存在性（E2-C 的 T97、T98）。没有独立 RFC 依据时，不得靠加强合规定义解决 |
| F-H3-9（新） | **批准，E2-C 主责。** 正式推送合规域（`FSH3PushConf`）中，T90 完整实例合规；`Joint3` 由正式合规推出（F-H3-1、F-H3-2 已由 FS-VI-B 证明，见 [FS-VI-B 第十节](fs-vi-b.md#rest)，候选到正式的迁移由 E2-C 承接） |

**迁移前提（E2-C）：** 正式合规执行映射到候选执行；映射保持响应来源、使用事实与前缀判定；独立服务器的可见历史与 `Serves3` 在映射下保持；两个存在性定理与完整实例在正式接口下重新成立。

**四个问题：**

- **获得了什么新的安全知识。** 四种时刻解释构成偏序：三处包含都严格，`RSend` 与 `RTold` 不可比较，`RUse` 最宽。`ToldFirst` 只保证事务已经存在、客户端已知 Push ID，不保证客户端已有请求语义或使用资格，后两者是独立的客户端责任。推送的时序责任可以由服务器（先发承诺）或客户端（先读承诺）任一方承担。满足当前候选服务器责任 `Serves3` 的登记恰在 `AnswerAfter` 的连接上存在，这是精确的；HTTP/3 合规不推出 `AnswerAfter`，而 HTTP/2 推出。这说明当前责任排除了部分合规连接，但没有说明这些连接有事务失步：SD 2.2 对其中的 `ahead_` 连接已给出每个前缀安全的登记（`SKH3Duty.ahead_split`），所以当前责任可能严格强于事务安全所需（F28）。
- **适用于哪些现实行为。** 启用推送的 HTTP/3 直连：承诺与推送流的任意发送顺序（较晚解释）、数据先到、多父请求、取消、已读未解码（抽象，可代表 QPACK 阻塞）、与普通请求并存。没有核对任何具体软件、版本或配置。
- **哪些经过证明，哪些依赖其他依据。** 引用的定理都有机器检查的证明。条文分类来自对 RFC 9114 的人工阅读。`Sound3`、`HeaderFirst`、`OnceHeader`、`SameFields`、`DecodesTrue` 是候选协议义务；登记如实是对应假设；`ok` 是客户端检查的参数。
- **未证的假设能否改变结论。** 能。`DecodesTrue` 不成立时，`Known3` 不再说明客户端知道被承诺的请求；登记不如实时保证不适用；若正式裁决选择 PromiseFirst 之外的域，严格解释下的存在性条件 `PromiseBefore` 仍须单独满足。候选接口沿用 `Begun` 作为普通请求的起点；改用 SD 2.2 的 `Opened` 后，服务器责任可能可以弱于 `TimelyReq`，登记存在的条件也可能改变，这由 E2-C（T96–T98）在正式判据下重新证明。

**没有覆盖：** 推送内容的存储、匹配与跨事务复用（E3）；代理转发或终止推送；MAX_PUSH_ID 上限；具体软件。

## 十一、检查

在 `nix develop`（Rocq 9.3.0）中编译两个文件，并对主要定理（整改新增 `open_old`、`old_again_open`）运行 `Print Assumptions`，结果都是 “Closed under the global context”。完整检查以 GitHub 上同一提交的运行为准。

## 十二、评审整改（2027-01-02）

PR 1140 评审有条件通过（T82、T83 为 A，T87 的数学成果为 A，T90、T91 需整改）。本节列出整改。

| 编号 | 要求 | 整改 |
| --- | --- | --- |
| SK-Q7-F27【阻塞】 | 修正 SD 2.2 保守性陈述 | `old_same3` 对应 `TRMade3.Astray`，`old_again3` 给出 `~Astray`，SD 2.2 的正式 HTTP/3 判据是 `FSJoinGap.Astray_open`，候选接口对普通请求的起点（`Begun`）与 SD 2.2（`Opened`）不同。新增 `SKH3PushServe.open_old`（`Astray_open` 推出 `Astray`）与 `old_again_open`（无推送时给出 SD 2.2 的 `~Astray_open`），反向由 `SKH3Duty.ahead_split` 否定。E2-A 报告第六节、本文第一节与第五节、入口文档已改 |
| SK-Q7-F28【阻塞】 | 修正 `AnswerAfter` 的安全含义 | 删除“`ahead_` 的响应一经使用就失步”的陈述，改为：`ahead_` 不满足当前候选服务器责任，因此没有满足该责任的登记；SD 2.2 已给出这条连接的安全登记，当前责任可能严格强于事务安全所需。`ahead_no_record` 保留。见第一节、第六节、第十节 |
| SK-Q7-F29 | 收紧 QPACK 与使用资格实例的陈述 | `blocked_not_known` 与 Push 2 改称已读未解码的抽象实例；实际 QPACK 阻塞的协议对应归 F-H3-6；`ok_get` 只检查 GET，完整使用资格归 E3。见第四节、第八节、第九节 |
| SK-Q7-F30 | 修正时刻解释关系的文字 | 四种解释改称偏序：`V_RUse ⊊ V_RSend ⊊ V_RMake`，`V_RUse ⊊ V_RTold`，`RSend` 与 `RTold` 不可比较 |

**FS 需求裁决（评审第五节）：** F-H3-6 批准，P0；F-H3-8 改为审查 `Opened` 下最弱的可用服务器责任，不加强 RFC 合规；F-H3-9 批准，E2-C 主责；SD 2.3 暂不需要直接修改抽象核心；D14 保持 Unresolved，PromiseFirst 与 AnyOrder 两个域分别核对。已写入第十节的表。

**后续（2027-01-02）：** F-H3-6、F-H3-8、F-H3-9 已由 [SK-Q7-E2-C](sk-q7-e2-c.md) 关闭；其中实际 QPACK 阻塞与恢复的行为归 E4，解码后的使用资格归 E3。

**登记给 E2-C 的差距：** 独立服务器 `QKept` 量化的是始终履行 `Serves3` 的服务器，与正式协议合规服务器的量化域如何结合待核对；`every_use3` 把使用事件集中追加在连接历史末尾，且要求客户端仍在连接中，尚未证明任意逐步发生的使用历史能按原时刻登记、客户端关闭前的使用能在扩展历史中原样保留，也没有证明真实客户端的使用都满足 `Elig`。普通请求起点 `Begun` 与 `Opened` 的差异、弱于 `TimelyReq` 的服务器责任与正式判据下的登记存在性，是 E2-C 的 T96 至 T98。
