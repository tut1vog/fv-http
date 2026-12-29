# IV-XII-A：独立于安全定义的实现执行语义（IV941–IV950）

> **状态：完成，结果 B。** 用户于 2026-12-29 批准启动，同日裁决取 B，并要求四项整改（IV-XII-F01 至 F04），见[第一次评审与整改](#review)。下一阶段是 [IV-XII-B](iv-xii-b.md)（响应执行语义，IV951–IV960）；本文登记的 IV-O428、IV-O430 已在其中解决，IV-O427、IV-O429 部分解决。
>
> **目标。** 为 HAProxy 与 nginx 建立以 HF-X 为基础的差分执行模型，忠实给出执行事实。去同步（SD）的判定只使用这些事实，不参与它们的证明。
>
> **一句话结论。** IV-X 组合模型的一次运行中，客户端到 HAProxy、HAProxy 到 nginx 两条连接，各有一条带读取进度的 HF-X 执行，请求与响应两个方向都在内；程序继续运行时，这两条执行从原来的位置一起延伸，已建立的跨跳关联不变（`DeltaBoth.two_on`）。这不要求状态静止，但要求运行避开 HF-X 没有事件的三种延伸。

代码在 `implementations/delta/`，检查脚本是 `scripts/check-iv-xi.sh`。结论都在函数模型上，不是关于 C 程序的结论；没有向真实程序发送过任何字节。

## 四个问题

### 1. 新覆盖了哪些具体实现行为

此前 IV-XI 只覆盖静止状态，QA-IV 只覆盖客户端到 HAProxy 的请求方向。本阶段新增：

| 行为 | 定理 |
| --- | --- |
| nginx 分段读取 HAProxy 转发的请求，读到请求行、头部或正文的一半；正文交给处理程序、逐段读取或丢弃 | `DeltaNgx.reach_on`、`DeltaNgx.hand_head`、`DeltaUp.fits_t` |
| nginx 在正文到齐之前生成响应（提前响应），之后读完或丢弃正文 | `DeltaUp.goes_on`；具体状态见 `DeltaBothWit.both_early` |
| nginx 的响应只写出一部分；HAProxy 只收到其中一部分 | `DeltaNgx.texts_out`、`DeltaUp.up_shows` |
| HAProxy 在请求没有读完时转发 `100 Continue` 与最终响应 | `DeltaDown.led_t`、`DeltaDown.down_shows` |
| 客户端收到响应的一部分，读取其中若干个 | `DeltaDown.reads_t`、`DeltaBoth.read_pairs` |
| 连接复用；最后一个响应带 `Connection: close` | `DeltaDown.says_d`、`DeltaNgx.closing_last` |
| HAProxy 的一个最终响应取自哪个流对象、该对象中的内容由哪一步读入（可达状态上的见证） | `DeltaWhose.origin_right` |

### 2. 实际复用了哪些标准语义规则或定理

见 [IV944](#iv944)。连接的事件规则 `HFXRun.XStep` 原样使用，没有增加或替换任何一条；对应中没有定义新的连接转换关系。

### 3. 新增或消除了哪些可信前提

- **没有新增可信前提，也没有公理。** IV-X 的可信前提原样保留（[IV922](iv-x-final.md#iv922)、[IV923](iv-x-final.md#iv923)），头部停止的合同 IV-O411 仍是客户端一侧的前提。
- **没有消除可信前提。** 消除的是陈述上的限制：对应不再要求两跳静止（IV-O422、IV-O423 在单条连接的两个方向与两跳并列上解决，见 [IV950](#iv950)）。
- **新增了定理的条件**，它们是范围限制，不是信任：`DeltaUp.Stays`、`DeltaUp.Followable`、`DeltaDown.DFollowable`，以及域 `Env2` 在途中每个状态都成立（`DeltaTexts.wait_on`）。

### 4. 如果明天更换 SD 定义，哪些证明需要重做

**没有。** `DeltaBoth.two_on`、`DeltaBoth.linked`、`DeltaBoth.declared_actual`、`DeltaUp.up_shows`、`DeltaDown.down_shows` 的全部依赖中，没有 SD-2.0 的任何常量（`theories/TR*`），也没有陈述中出现 HCC v1 或 HCC-X 判定的 IV-X 常量。这由 `scripts/check-iv-xi.sh` 检查，不只是说明。

需要重做的只会是以后把这些事实接到某个定义上的证明，本阶段没有做这种连接。IV-XI 的 `DeltaFinal.state_safe` 与 QA-IV 的 `DeltaFollow.follow_facts` 属于这一类，它们不在本阶段的主线上。

<a id="iv941"></a>
## IV941：已有成果的审计

| 成果 | 处理 | 原因 |
| --- | --- | --- |
| `QAPace.Paced`（QA） | 复用 | 带读取进度的 HF-X 执行，对任何连接都成立 |
| `DeltaFollow.count_fits`、`count_before`、`steps_ahead`（QA-IV） | 复用 | HAProxy 在请求方向的计数与单调性 |
| `DeltaLead.lead`（QA-IV） | 不够用，另写 `DeltaDuo.lead` | 只含请求事件，不能容纳响应 |
| `DeltaText` 的文本定理（IV-XI） | 复用 | 每一种响应文本按严格语法读成哪个响应 |
| `DeltaLife.shut_last`（IV-XI） | 复用 | 声明关闭的响应是最后一个 |
| `DeltaCover`、`DeltaFinal`（IV-XI） | 不用于主线 | 只对静止状态成立 |
| `DeltaFinal.state_safe` | 不使用 | 安全结论，按用户要求不能用来证明执行对应 |
| `DeltaFollow.hap_cuts`（`Cut_right`） | 不用于实例身份 | 只给出内容相等；身份一律用编号与位置 |
| `TRPairs.HopB`（SD-2.0） | 不使用 | 执行中没有响应读取时是空真 |

<a id="iv942"></a>
## IV942：冻结的执行域与可信前提

**执行域** $D_{XII}$ 与 IV-X 相同，没有扩大：HAProxy 与 nginx 的 HTTP/1.1 函数模型，一条客户端连接、一条上游连接；`HccTwoSeen.trun` 可达并满足 `HccTwoFirst.Env2`。流式行为只含 IV-X 已有的部分：正文分段到达与转发、提前响应、丢弃正文。不含缓存、重试、多连接池、其他协议版本、HAProxy 自己生成的响应。

定理另有的条件，全部是对一次运行的限制：

| 条件 | 内容 | 用在 |
| --- | --- | --- |
| `us = []` | 客户端只写所给的请求 | 客户端连接、两跳合起来 |
| `DeltaUp.Stays` | HAProxy 转发的请求都不带 `Connection: close` | 上游连接 |
| `DeltaUp.Followable`、`DeltaDown.DFollowable` | 运行没有走到 HF-X 没有事件的三种延伸，见 [IV949](#iv949) | 延伸定理；单个状态的存在性（`up_start`、`down_start`）不需要 |
| `DeltaTexts.wait_on` | `Env2` 在途中每个状态都成立 | 延伸定理 |

**研究对象没有缩小，主定理的适用范围比它小。** 延伸定理只对满足上表全部条件的运行成立，其中 `Stays` 与“途中每个状态都满足 `Env2`”是实质限制。被排除的运行仍在 $D_{XII}$ 之内，它们登记为缺口（IV-O426、IV-O429），不算作已覆盖。

<a id="iv943"></a>
## IV943：差分清单

R 是标准允许的选择，D 是与标准条款不同的行为，E 是标准没有记录、由实现执行给出的信息。IV-XI 的清单（[IV931 第五节](iv-xi.md#iv931)）继续有效，下表是本阶段用到或新增的。

| 编号 | 实现 | 行为 | 对应的处理 |
| --- | --- | --- | --- |
| R4 | nginx | 正文没有到齐就生成最终响应 | HF-X 的 `XsEarly`；`DeltaDuo.lead` 自动选用 |
| R5 | nginx | 响应之后读完并丢弃正文，然后复用连接 | 响应之后的 `XsTake` |
| R6 | HAProxy | 读到 nginx 的 1xx 就转发，不等最终响应 | 每个 1xx 是独立的响应事件 |
| R7 | 两者 | 任意分段写出与到达 | `XsWrite`、`XcArrive` 等按计数取段 |
| D1、D2 | HAProxy | 不加 `Via`，不更新 `Max-Forwards` | 同 IV-XI，只涉及内容，不影响本阶段的计数与身份 |
| D6 | nginx | 声明关闭之后仍读完正文 | HF-X 没有事件（`DeltaMute.shut_silent`）；登记为 IV-O426 |
| D7 | HAProxy | 对方声明关闭之后，仍可能继续写请求 | HF-X 没有事件（`DeltaMute.closed_silent`）；登记为 IV-O426 |
| D8 | nginx、HAProxy | 请求已经读完，此时单独发出 1xx，最终响应还没有 | HF-X 只允许 1xx 与最终响应一起生成（`DeltaMute.late_interim`）；登记为 IV-O426 |
| E4 | HAProxy | 每个写出的响应取自第几个读入的响应 | 有可达状态上的来源见证：`DeltaWhose.origin_right` |
| E5 | HAProxy | 每条上游消息由第几个客户端请求生成 | 从执行推出：`HccWhose.Forwarded`、`DeltaWhose.whose_stays` |
| E6 | nginx、HAProxy | 正在读的消息读到哪里 | `DeltaNgx.reached`、`HapTaken`；放进 `QAPace` 的进度，不改 HF-X |

D6–D8 称为“不同”，只是说 HF-X 的执行中没有对应事件。它们不等于不符合 RFC，也不等于实现有缺陷。

<a id="iv944"></a>
## IV944：实际复用的规则与定理

| 层 | 复用的内容 | 用在哪里 |
| --- | --- | --- |
| HF 语法 | `HFOctets.ReqOctets`、`RspOctets`，`Mono.Req_mono`，`Response.Resp_mono` | 每条消息的文本 |
| HF 连接 | `HFServerConn.Took`、`HFClientConn`、`HFPersist.ReqPersists` | 状态与持久条件 |
| HF-X | `HFXRun.XStep`、`XRun` 的十种事件：`XcStart`、`XcWrite`、`XsArrive`、`XsTake`、`XsHead`、`XsAnswer`、`XsEarly`、`XsWrite`、`XcArrive`、`XcRead` | `DeltaDuo.lead` 的每一步 |
| HF-X 实例 | `HFXInst.begun`、`takes`、`gens`、`reads_in` | 编号与位置 |
| QA | `QAPace.Paced`、`pace_std`、`pace_run`、`pace_place` | 读取进度 |
| IV-X 事实 | `HccXSafe.matches`、`ans_text`，`HccTwoFirst.delivered`、`client_events`，`HccWhose.whose`，`HapNums.apart` | 实现一侧；都不是判定 |

`DeltaDuo`、`DeltaEnds`、`DeltaMute` 不加载任何实现，可以用于第二个实例。`DeltaDuo` 有 774 行，是复用标准语义的主要代价；它只需写一次，两条连接都用它。

<a id="iv945"></a>
## IV945 与 IV946：读写进度的对应

一条连接在一个状态下的位置由九个计数给出（`DeltaDuo.duo`）：客户端写出多少字节，服务端收到多少，读完几个请求，是否在读正文，正在读到哪里；生成几个响应，写出多少，对方收到多少，读完几个。

| 连接 | 计数 | 对应 | 显示的事实 |
| --- | --- | --- | --- |
| 客户端 → HAProxy | `DeltaDown.down_count` | `down_start`、`down_on`、`down_fork` | `down_shows` |
| HAProxy → nginx | `DeltaUp.up_count` | `up_start`、`up_on`、`up_fork` | `up_shows` |

`up_shows` 与 `down_shows` 给出：两个方向上写出与到达的字节、读完的请求数、每个响应的请求编号与文本、每次读取的编号、是否最终与区间，都等于程序自己的记录。

消息列表随运行只增不改（`DeltaTexts.texts_on`、`DeltaUp.lists_on`、`DeltaDown.wrote_on`）：后来的状态不会改变此前任何一条消息的文本。

**内部步骤。** 若干步不改变任何计数时，对应零个事件：同一条执行也是后一状态的执行（`DeltaUp.up_still`、`DeltaDown.down_still`），所以上述事实全部不变。这里不需要 `Followable`。

<a id="iv947"></a>
## IV947：五类消息终点

| 名称 | 定义 | 能否未确定 |
| --- | --- | --- |
| `GeneratedEnd` | `DeltaEnds.generated_end`：生成的文本的终点 | 否 |
| `WrittenThrough` | `written_through`：已经写到哪里 | 否 |
| `CommittedEnd` | `Committed`：已写出的字节使发送方对哪个终点负责 | 是 |
| `ReadThrough` | `read_through`：对方读到哪里 | 否 |
| `ConfirmedEnd` | `Confirmed`：对方按协议认定的终点 | 是 |

**证据等级。** 三个层次要分开：

| 层次 | 当前证据 |
| --- | --- |
| HF-X 上五类终点的定义与性质 | 已建立（`DeltaEnds`，与实现无关） |
| IV-X 的实现记录能给出的终点事实 | 部分建立，见下表 |
| 与 SD 最新的 `TRHop.Commits` 的形式化等价 | 尚未证明，下面只有人工核对 |

| 名称 | 在 IV-X 的运行上由什么给出 |
| --- | --- |
| `GeneratedEnd`、`WrittenThrough` | 两条连接都有：等于实现的记录（`up_shows`、`down_shows`） |
| `CommittedEnd` | 只有 HF-X 上的定义；没有单独的实现定理。域内的响应都有长度或没有正文 |
| `ReadThrough` | **HF-X 重放状态中的读取位置。** 实现记录只给出整个响应读完时的位置；它不代表 HAProxy 或客户端解析响应时的任意中间位置（IV-O427） |
| `ConfirmedEnd` | 只对已经读完的响应有实现依据，同上 |

- 次序：读到 ≤ 写到 ≤ 生成（`ends_order`）；`Committed` 与 `Confirmed` 至多一个值（`committed_one`、`confirmed_one`）。
- 有长度或按状态没有正文时，头部写完就有 `CommittedEnd`，此后不变，并等于生成的终点（`declared_head`、`declared_generated`、`declared_kept`）。
- 以关闭定界时，关闭之前没有 `CommittedEnd`；关闭之后是写停的位置，可以小于生成的终点（`DeltaEndsEx.none_declared`、`five_ends`）。`five_ends` 就是 SD2-F25 的例子 `HFXOctetsEx.cut_short`：五类终点在同一条执行上分开。它只作为接口的回归，IV-X 的域没有为它扩大。

**与 SD-TR 的对齐。** SD-TR 在 PR 941 中的定义是 `TRHop.Commits`。用户在 PR 943 的评审中要求收窄其中的 `C_done`（SD2-F29）：以关闭定界的响应，在观察到关闭时才登记完整终点；不能借用另一个方法的定界规则。PR 946 已按此改写 `Commits` 并合入：`C_done` 与 `C_shut` 都要求 `TRSettled.Settled t g m`，即 `m` 是服务端作答时所依据的方法；`C_shut` 只看已写出的部分。本阶段的证明没有引用 `TRHop`、`TRSettled` 或 `TRBind`，不受这次改写影响。核对结果：

- `Committed` 已经符合这两点。它没有“存在某个方法”的量词，方法是显式参数；以关闭定界、正文为空时，也要等到关闭。
- 方法的来源：上游连接的 `says_t` 与客户端连接的 `says_d` 用的都是服务端作答的那个请求的方法。提前响应时，头部已经读完（`XsHead`），所以服务端知道方法。IV-X 的域里没有无法识别方法的拒绝响应。
- **一处含义不同，使用时要注意。** 有长度而没有写完时，`Committed` 已有值，它是发送方负责的位置，不表示消息已经完整；是否写到那里由 `written_through` 单独给出。SD 的“完整终点”应取两者相等。
- `DeltaEnds.C_shut` 以发送方的关闭事件为准，不是接收方观察到关闭。IV-X 的模型没有记录 HAProxy 观察到 nginx 关闭，见 IV-O427，没有在观察层补上。
- `TRBind.more_run` 只针对标准执行。本阶段没有引用它。以后若替换读取规则，须重新验证它的前提；这里的两条连接用的仍是标准的 `XRun`。

<a id="iv948"></a>
## IV948：实例身份与因果来源

**身份。** 实例由编号与位置确定，不由内容确定。事件只追加，第几个事件是不变的名字（`DeltaWhose.events_on`）；它对应的客户端请求、上游消息与 nginx 事件在以后每个状态都相同（`whose_stays`）；两个响应由位置分开，不论内容是否相同（`apart_stay`、`DeltaBoth.two_apart`）。`DeltaBothWit.both_twins` 是实现运行上的例子：两个最终响应字节完全相同，编号、请求与来源都不同，而且第 1 个不能与第 3 个关联。

**`DeclaredOrigin(E) = ActualOrigin(E)`。** 用户在 PR 941 的评审中要求：代理声明的来源等于实际来源，并且经由状态转换、对象关联与数据依赖建立。

- 声明的来源：HAProxy 的事件记录 `l_W` 中，每个写出的响应标出的读入事件编号。
- 实际的来源：`DeltaWhose.Carried a m c`，即内容 `c` 是由某一步从上游连接读入、放进流对象 `a` 的第 `m` 个事件，此后一直在该对象中。**定义没有提到记录 `l_W`。**
- 定理 `origin_right`：对每个最终响应，存在从可达状态出发的一步（`Written`）。这一步在写出记录上恰好追加该事件，从当前流对象中取出内容，而该内容正是由记录所标的事件读入的；到这一步为止的写出记录是最终记录的前缀。`DeltaBoth.declared_actual` 把它放在组合运行上。
- `origin_only`：在给定的状态与流对象上，来源只有一个。

**这是可达状态上的来源见证，不是给定执行历史上的因果溯源。** 可达性 `slog` 是命题，不保留经过的步骤，所以陈述中没有说见证的那一步就是某次给定运行中的一步，也没有说读入的那一步在同一段历史中。证明沿归纳找到的正是这样的步骤，但陈述没有保留。这一条登记为 IV-O430，由 IV957 承接。

在这个意义上，等式**对最终响应成立**。没有做到的：

| 缺口 | 内容 |
| --- | --- |
| 给定历史 | 见证的步骤属于所给运行的同一条转换历史（IV-O430） |
| 1xx | 来源由流对象中等待队列的次序给出（`HccWhose.whose`），还没有写成与 `Carried` 同样的数据依赖（IV-O428） |
| HAProxy 自己的响应 | 域 `Env2` 排除了它（`e2_src`）；`Written` 的定义已包含“没有来源”一种，但没有可达的例子 |
| 请求方向 | 有编号对应与内容对应（`HccWhose.Forwarded`），来自附着步骤；没有另写数据依赖形式 |

**负向对照保留。** 对调转发记录之后：IV-X 的观察违反安全（`DeltaChain.chain_covered`）；线上相同的两条 HF-X 执行，一条安全、一条违反（`DeltaWit.crossed_run`）。所以跨跳关联必须来自实现执行。本阶段的模型没有丢失它：`DeltaBoth.Link` 中的关联取自 `l_W` 与 `n_att`，再给出两条执行中对应的响应实例；只看两条执行本身得不到它。PR 941 的 `unlabel_run` 从另一侧说明了同一点：从网络上不能检验声明的来源。

<a id="iv949"></a>
## IV949：非静止的双向延伸

`Pair t d u`：`d` 与 `u` 分别是客户端连接与上游连接的 HF-X 执行，计数与消息等于实现状态 `t` 的。证明的是（`DeltaBoth.two_on`，客户端只写所给的请求，即 `us = []`）：

$$
\begin{aligned}
&\mathsf{TRun}(t)\land \mathsf{Env2}(t)\land \mathsf{Pair}(t,d,u)\\
&\land\ \mathsf{wait\_on}(t,t')\land \mathsf{Both\_follow}(t,t')\\
&\Longrightarrow\ \exists d',u',\ \mathsf{Pair}(t',\ d\mathbin{+\!\!+}d',\ u\mathbin{+\!\!+}u')
\end{aligned}
$$

- `wait_on t t'`：从 `t` 走到 `t'`，途中每个状态都满足 `Env2`。
- `Both_follow t t'`：`Stays t'`、`Followable t t'` 与 `DFollowable t t'`。它们是对给定起点与终点的条件。跨越若干中间状态的延伸成立，不表示每个中间状态都有对应的执行。要得到逐步的对应，须对每一步分别验证这些条件。

`d` 与 `u` 在前提中给定，结论中的执行以它们开头，所以不能在知道结果之后另选执行。对任何这样的一对都成立，因此同一对可以延伸到不同的未来（`up_fork`、`down_fork`、`DeltaBoth.two_fork`）。

**四种合法的未来**（`DeltaForkEx.four_futures`）。前缀固定：客户端写出头部与五个正文字节中的两个，服务端读到这里并返回 100，客户端已读到 100。从同一条执行出发：

| 未来 | 内容 |
| --- | --- |
| 正常完成 | 正文到齐，请求读完，然后响应 |
| 丢弃正文 | 提前响应，客户端读完响应，之后剩余正文到达并被读走 |
| 连接复用 | 在上一种之后，同样的请求再来一次，得到自己的响应 |
| 连接关闭 | 提前响应并声明关闭；此后任何延伸都没有新的请求与响应 |

**这个例子在 HF-X 层**，只有消息文本取自实现模型；它不是实现运行上的四种未来。

**实现运行上的例子**（`DeltaBothWit`）。`both_early` 是非静止的状态：nginx 已经响应，HAProxy 已经转发，正文还在客户端。它有一对执行，并从这一对出发延伸到客户端读 0、1、2 个响应的三种状态。`both_reused` 有五种延伸。**这些例子中移动的只是客户端**，没有给出 HAProxy 或 nginx 移动一步的具体例子，见 IV-O429。

**三种 HF-X 不能跟随的延伸**（`DeltaMute`）。这是不可能性定理，与从哪条执行开始、以后怎样继续都无关：

| 定理 | 内容 |
| --- | --- |
| `shut_silent` | 服务端生成了声明关闭的响应之后，不再有读完请求的事件 |
| `closed_silent` | 客户端读到这样的响应之后，不再有写出的事件 |
| `late_interim` | 请求读完之后，1xx 只能与最终响应一起生成 |

`Followable` 与 `DFollowable` 排除的正是这三种。第三种只要求终点状态：1xx 后面已有最终响应时，途中经过这种状态不受影响。

**两跳合起来**（`DeltaBoth.two_on`）。同一次运行，两条执行一起延伸，每个已写出的响应在两条执行中的实例与它们之间的关联都不变。它**不是**一条联合执行：HF-X 没有跨两条连接的事件，这里没有陈述两条连接上的事件谁先谁后（IV-O425）。

<a id="iv950"></a>
## IV950：阶段验收

### 等级

**自评 B。** 若干方向的一般对应定理成立，联合执行仍有明确缺口。

| A 的要求 | 结果 |
| --- | --- |
| 冻结域内 | 不完全：延伸定理要求 `Stays`、`Followable`、`DFollowable`，域内有不满足它们的运行 |
| 双向 | 是，两条连接都是 |
| 两跳 | 两条执行并列延伸、关联保持；没有跨连接的先后 |
| 非静止 | 是 |
| 保留事实 | 是，限于 IV-X 模型记录的事实 |

同时有 C 的成分：HF-X 缺少三种事件，IV-X 模型缺少两种进度。这些是具体的接口需要，不影响已有定理。没有出现 D：没有复制实现语义，对应中没有新的连接转换关系。

### 缺口

| 编号 | 内容 | 类别 | 建议承接 |
| --- | --- | --- | --- |
| IV-O425 | 两条连接上的事件没有共同的先后；没有写成 `HFXProxy.PRun` 的一条代理执行。难点是 `XcStart` 在开始时就要给出整个请求，而 HAProxy 没有读完就开始转发 | 执行模型 | IV，下一阶段 |
| IV-O426 | HF-X 没有三种事件：声明关闭后读完请求；读到关闭声明后仍写出；请求读完后单独生成 1xx | 标准语义的接口 | QA 按需维护，或在差分层以显式规则补充 |
| IV-O427 | IV-X 没有记录：HAProxy 与客户端读响应读到一半的位置（IV-O417b）；HAProxy 何时观察到 nginx 关闭；HAProxy 生成与写出响应是同一步。没有用观察层补填 | 实现模型 | IV，响应方向建模 |
| IV-O428 | 1xx 的来源只由队列次序给出 | 实现模型 | IV |
| IV-O429 | 延伸定理要求途中每个状态都在域内；`Stays` 排除了 HAProxy 在最后一个请求上加 `Connection: close`。没有程序移动一步的具体例子 | 证明 | IV |
| IV-O430 | 最终响应的来源见证没有联系到给定的执行历史 | 证明 | IV957 |

已有编号的变化：IV-O422 与 IV-O423 中“响应方向、上行连接”两部分解决，条件见上；“两跳联合的先后”改由 IV-O425 登记。

### 与安全定义的连接

本阶段没有做连接。以后对接 HTTP/1.1 时优先使用 SD-TR 的公开接口 `TRPublic.InStep`（PR 941）。两点提醒：

- `¬InStep` 不能推出已经发生去同步。来源未知与事实上的错误归属是两回事。
- `InStep` 需要的响应读取事实中，客户端一侧读完的响应已由 `down_shows` 给出，读到一半的没有（IV-O427）。

用户的处理决定：IV-O422、IV-O423 部分解决；IV-O425 暂缓，IV-XII-B 之后优先评估；IV-O426 保留开放，暂不重启 QA，三种行为也不直接认定为标准偏离；IV-O427、IV-O428 是 IV-XII-B 的主任务；IV-O429 优先补实现步骤的见证，其他条件继续开放。

<a id="review"></a>
### 第一次评审与整改

用户在 2026-12-29 审阅提交 `f19ced74` 后取 B，并要求合入前处理四项：

| 编号 | 要求 | 处理 |
| --- | --- | --- |
| IV-XII-F01 | 收紧来源等式的表述 | `Written` 增加“写出记录恰好追加这一个事件”；[IV948](#iv948) 改为可达状态上的见证；历史上的对应登记为 IV-O430，交给 IV957 |
| IV-XII-F02 | 补全延伸定理的条件 | [IV949](#iv949) 的公式与 `two_on` 一致；[IV942](#iv942) 写明适用范围小于研究对象 |
| IV-XII-F03 | 标明五类终点的证据等级 | [IV947](#iv947) 的两张表 |
| IV-XII-F04 | 保留四种未来的证据边界 | 本文、入口文档与 PR 摘要都写明；IV-O429 保留 |

### 下一阶段的建议

建议的下一步是**响应方向的实现建模**：在 HAProxy 模型中记录读响应的进度与观察到关闭的时刻，并把 1xx 的来源写成数据依赖（IV-O427、IV-O428）。理由是 SD 目前最依赖的正是这些事实，而它们缺在实现模型里，不能由证明补出。IV-O426 可以同时作为具体需要交给 QA。IV-O425 的代价最大，建议在前两项之后再定。
