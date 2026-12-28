# RT-III-C：Gap 原因的穷尽与两层裁决

RT-III-B（[`rt-iii-b.md`](rt-iii-b.md)）给出已证明的充分终止条件，并对四条 Gap 见证归因。本轮（RT51–RT60）回答剩下的问题：一次合法结束的执行，判 Safe 还需要什么，已知的 Gap 原因是否穷尽。答案是：在按 `RTSettled.desk` 的条件运行的正确代理上，**恰好有四类原因，没有第五类**。HCC-X v0.1、HCC v1、`RTAbortObs.observed_cut` 以及 RT-I 至 RT-III-B 的定理陈述都没有改动。本轮已由用户验收，RT-III 闭合；RT 的重启条件见第八节末。

## 一、结论

适用范围是 `RTSettled.At`（按代理的动作条件运行）与 `RTSettled.RightDesk`（代理的选择正确），任意数目的请求，任意的切分、动作顺序、流重置和源站关闭。

| 问题 | 判定 | 依据 |
| --- | --- | --- |
| 判 Safe 的充要条件 | 执行已结束，且四类原因都不成立 | `RTOver.safe_exactly` |
| 判 Gap 的充要条件 | 执行没有结束，或四类原因之一成立 | `RTOver.gap_exactly` |
| 合法结束的执行都判 Safe | NO，四类原因各有见证 | `RTOverEx.four_end`、`RTOverEx.options_end` |
| 已知的 Gap 原因穷尽这个域内的完整性缺口（RT-F15） | YES | `RTOver.over_gap` |
| 结束后的 Gap 会因后续动作消失 | NO | `RTOver.over_gap_stays` |
| 丢弃过的响应之后还会被使用 | NO | `RTOver.not_used_again` |
| 重置、丢弃或关闭会使错误归属消失 | NO，对任意代理成立 | `RTOver.wrong_stays` |

RT-III-A 列出三类原因，RT-II 列出一类目标限制。本轮证明它们合起来就是全部，但其中两类原来的条件不是精确的条件，见第三节。

## 二、合法结束（RT51）

`RTOver.Over` 只谈执行的状态：

| 条件 | 含义 |
| --- | --- |
| `ov_client`、`ov_gate` | 每条有请求的流，在客户端和代理两端都已结束：两个方向都到结尾，或该端见到了重置 |
| `ov_arrived` | 客户端写完的请求没有仍在途中的 |
| `ov_upstream` | 每个上游请求都有响应，或代理已读到连接结束 |
| `ov_requests` | 代理对读完的每个请求都有决定：已转发、已确定自己的回答，或已放弃 |
| `ov_responses` | 代理对读到的每条上游响应都已使用或丢弃 |

**`Over` 的含义是：当前已经开始的通信义务都已结清**（RT-F20）。它描述执行的当前截面，不表示所有预定的请求都已发出，也不表示系统不能再动作；客户端之后仍可开始新的请求，执行随之可以重新变为未结束。

它不提观察，也不提 HCC-X 的任何条件。它也不是 `TComplete` 的展开：四条 Gap 见证的执行都满足它（`cancel_unsent` 需先有放弃动作），而观察仍不完整。它是否成立可以由状态计算（`RTOverEx.over_dec`）。

只重置流而没有放弃动作的 `cancel_unsent` 没有结束（`RTOverEx.unsent_not_over`），因为代理仍可能转发这个请求。这与 RT-III-B 的结论一致：放弃必须是一个事实，不能由重置推出。

## 三、逐项判定（RT52–RT56）

| 原因 | 精确条件 | 与先前条件的差别 |
| --- | --- | --- |
| 截断的消息 `RTOver.Cut` | 某一端有已开始而未到结尾的消息 | 与 RT-III-A 相同 |
| 没有答完的请求 `RTOver.Unserved` | 代理读完、没有转发、也没有写完回答 | 不一定有放弃动作。`RTOverEx.refused_unsent_end`：代理已决定回 503，写出之前流被重置，仍是 Gap |
| 从未读取的请求 `RTOver.Untaken` | 已**整条**写出而源站没有读取 | RT-III-A 的 `untaken_gap` 要求没有剩余字节，过强。`RTOverEx.closed_second_end`：第一条整条写出未读取，第二条只写了一部分，仍是 Gap |
| 目标没有身份 `RTOver.Unnamed` | 客户端写完的请求，目标被读作整个服务器 | RT-II 的 `known_targets` 排除所有以两个斜线开头的 OPTIONS 目标，过宽。`OPTIONS //x` 是 Gap，`OPTIONS //x/y` 判 Safe（`RTOverEx.options_end`） |

只写出一部分的上游请求不是缺口：写方以 `Aborted` 结束，HCC-X v0.1 有它的位置。

前三类来自消息没有完成或没有被消费，第四类来自目标身份。每一类都有只含它自己的见证，所以没有一类可以由其他三类代替。

四类是穷尽的分类，不是互斥的分类（RT-F21）：没有证明同一次执行不能同时有几类原因。`Untaken` 中的“未读取”指源站的状态中还没有登记这个请求（`s_log`），不表示源站没有收到它的任何字节。

前三类与 O-RT-3、4、5 对应；第四类是目标身份定义的覆盖问题，一并交给 SD-II。

## 四、第一层裁决：冻结的 HCC-X v0.1（RT57）

对任意 `At ∧ RightDesk` 的状态 `s`：

    TSafe(观察(s))  ⟺  Over(s) ∧ ¬Cut(s) ∧ ¬Unserved(s) ∧ ¬Untaken(s) ∧ ¬Unnamed(s)

评审要求的 `C` 就是后四个否定。它们是关于执行的事实，各自说明 v0.1 的一处范围或定义限制。这里得到的是充要条件，所以 `C` 不能再减弱。

无冲突与完整性仍然分开证明：无冲突不需要 `Over` 或 `C`（`RTSettled.desk_consistent`），完整性由 `RTOver.complete_exactly` 给出。

结束之后，Gap 不会再变成 Safe（`RTOver.over_gap_stays`）。反过来，永久的 Gap 是否必然已经结束，没有证明。

## 五、第二层裁决：交给 SD-II 的回归材料（RT58–RT59）

本线没有修改 HCC-X，也没有给出候选版本的定义。以下是后续版本要逐条说明的执行。“独立依据”一列只引用执行的事实。

### 1. 十二次合法中止

八次 Safe（`RTOverEx.eight_end`）：都已结束，四类原因都不成立。后续版本应保持 Safe。

`closed_after`、`closed_between`、`cancel_sent`、`cancel_settled`、`cancel_late`、`closed_early`、`closed_reset`、`closed_half`

四次 Gap（`RTOverEx.four_end`）：都已结束，每次恰好有一类原因。

| 执行 | 原因 | 改变裁决所需的独立依据 | 需求 |
| --- | --- | --- | --- |
| `cancel_half` | 截断的请求 | 写方和读方都见到重置（`RTStages.cut_exactly`），且记录中有这条未完成的消息（`RTCut.cuts_true`） | O-RT-3 |
| `cancel_reading` | 截断的响应 | 同上；响应的中止已有位置，只缺读到多少 | O-RT-3 |
| `cancel_unsent`，之后放弃 | 没有答完的请求 | 代理的放弃动作（`RTSettled.left_stays`）。没有这个动作时必须保持 Gap（`RTCutEx.unsent_recovers`） | O-RT-4 |
| `closed_untaken` | 从未读取的请求 | 源站的状态（`RTStages.never_taken`）。只有代理一侧的证据时必须保持 Gap（`RTAbortEx.gateway_cannot_say`） | O-RT-5 |

本轮新增三次 Gap，各自说明一类原因的边界：`refused_unsent`、`closed_second`、`OPTIONS //x`。`refused_unsent` 说明只为放弃动作设一个位置不够：代理已有决定，只是回答没有写出。

### 2. 必须保持的反面

| 执行 | 事实 | 后续版本不得 |
| --- | --- | --- |
| `RTAbortEx.misrouted_viol` | 取消第一条流，把它的响应交给第二条流 | 判为非 Viol。在代理动作条件下的同一次执行见 `RTOverEx.misrouted_mispaired` |
| `RTCutEx.dropped_early` | 丢弃时流还没有重置 | 把后来的重置当作丢弃时的依据 |
| `RTCutEx.dropped_twice` | 同一条响应丢弃两次 | 当作两个独立的处置 |
| `RTCutEx.dropped_and_replaced` | 同一条响应既放弃又替换 | 任选一个处置而不说明 |
| `RTCutEx.half_forgotten` | 不记录截断的请求，却声明该方向完整 | 由遗漏得到 Safe |
| `RTCutEx.untaken_if_aborted` | 把写方的 `Ended` 改成 `Aborted` | 由改写写方的记录得到 Safe |

中间三条不在 `RTSettled.desk` 的执行中。它们说明后续版本若直接接受 RT-III-A 的系统，需要自己检查时刻和唯一性。

### 3. 对后续版本的五个条件

`RTOverEx.Keeps` 把评审的验收限制写成对“观察与两个判定”的条件：

1. 正确代理的执行不判冲突。
2. 已结束且没有四类原因的执行仍判 Safe。
3. 没有结束的执行不判 Safe。
4. 错误归属的响应写完后仍判冲突。
5. 有截断消息的执行与没有的执行，观察不同。

v0.1 满足这五条（`RTOverEx.frozen_keeps`），所以它们不是空的要求。满足它们的任何版本，只能在**已结束且有四类原因之一**的执行上把裁决从 Gap 改为 Safe（`RTOverEx.may_change`）。`RTCut.observed_over` 无论配什么判定都不满足第 5 条（`RTOverEx.left_out_fails`）。

`ke_wrong` 只约束**已经写完**的错误归属响应（RT-F22）。`frozen_keeps` 中的 `V` 取 `TConflict J21`；后续版本若使用独立的 `Viol` 谓词，要同时检查良构性与冲突之间的关系，因为 v0.1 的 `TViol` 还要求观察良构。

这五条是必要的检查，不是充分的验收标准。例如，一个版本可以保留截断标志，同时把已结束的 Gap 全部判为 Safe，五条都不能排除它。所以每一处新增的 Safe，还要由 SD-II 回答：

1. 新增的终止事实由哪个参与方提供？
2. 它能否从该参与方自身的执行历史推出？
3. 是否保留了已经发生的写入、读取和归属事实？
4. 为什么这些事实足以解除原来的完整性义务？

五条也没有写入“不得要求一端声明只有另一端知道的事实”，这一条由 `untaken_if_aborted` 与 `gateway_cannot_say` 两个对照人工核对。

## 六、部分消息记录不得掩盖冲突（RT-F18）

| 负面对照 | 现有依据 |
| --- | --- |
| 错误归属不会因流重置而消失 | `RTOver.wrong_shows`、`RTOver.wrong_stays`：对任意代理、此后任意执行成立 |
| 已完整回传的响应不能同时登记为放弃 | `RTSettled.one_fate`，要求代理正确；丢弃后不再使用见 `RTOver.not_used_again`，不要求代理正确 |
| 未完成的请求不能当作完整请求通过 | `RTAbortObs.cut_message_gap`；把部分内容当作完整消息的后果见 `RTCutEx.part_as_whole` |
| 放弃记录不能覆盖已转发的事实 | `RTSettled.left_stays`：放弃过的请求始终没有转发 |

这些结论针对 v0.1 的观察和本线的执行系统。后续版本加入新记录后，需要重新核对。

## 七、两个执行域（RT-F16）

| 域 | 前提 | 含义 | 主要定理 |
| --- | --- | --- | --- |
| 不中断的执行 | `RTSys.Exec`、`RTProxy.CorrectProxy` | RT-II 的系统，HTTP/2 一跳是 REF 的字节层次运行 | `RTRight.right_consistent`、`RTRight.right_safe` |
| 甲 | `RTAbort.Run`、`RTAbortObs.CorrectAbort` | RT-III-A 的系统。条件只对被观察的状态检查，对执行前缀不保持 | `RTAbortObs.abort_consistent`、`RTAbortObs.cut_message_gap`、`RTAbortObs.unserved_gap`、`RTAbortObs.untaken_gap`、`RTCut.cut_gap_stays`、`RTCut.unserved_gap_stays`、`RTCut.untaken_gap_stays` |
| 乙 | `RTSettled.At`、`RTSettled.RightDesk` | 每个动作执行时检查，另有放弃动作 | `RTSettled.desk_consistent`、`RTSettled.used_once`、`RTSettled.one_fate`、`RTSettled.left_gap`、`RTOver.safe_exactly`、`RTOver.gap_exactly`、`RTOver.over_gap_stays` |

乙的每次执行都是甲的执行（`RTSettled.desk_run`、`RTSettled.desk_correct`），反过来不成立（`RTCutEx.dropped_early`）。所以甲的定理都适用于乙，**穷尽性只对乙成立**。RT 以后以乙为主要的域，甲的定理保留。

另有几条不需要代理正确：`RTStages.stages`、`RTStages.cut_exactly`、`RTOver.wrong_stays` 对任意 `Run` 成立；`RTSettled.drop_in_time`、`RTSettled.left_stays`、`RTOver.not_used_again` 只要求动作条件。

## 八、限制

- **RT-III-C-L1** 穷尽性限于域乙与 `observed_cut`：一个客户端、一个代理、一条上游连接，没有 1xx、Expect、重试、缓存、连接池和流式转发。换一个系统或观察，需要重新证明。
- **RT-III-C-L2**（RT-F17）`RTStages.cut_exactly` 只在当前的帧层次系统中成立。除流重置外，这个系统没有其他结束 HTTP/2 消息的方式。“不会再写”说的是可达的延伸，不含公平性或进展。加入 GOAWAY 或 HTTP/2 连接失败后，必须重新检查这条定理以及 `Over` 与四类原因。
- **RT-III-C-L3** 没有证明每次执行最终会结束，也没有证明能够结束。`safe_exactly` 说的是已达到的状态。
- **RT-III-C-L4** `Keeps` 只约束裁决的变化范围，不保证某个候选版本正确，也没有证明 v0.1 之外的版本存在。
- **RT-III-C-L5** RT-III-A 的 L1、L3、L4、L5 仍然适用。HTTP/2 一跳没有与字节层次建立精化关系；代理是模型，没有证明任何实现满足 `RightDesk` 或记录放弃动作。

RT-III 闭合后不启动 RT-IV。O-RT-3、O-RT-4、O-RT-5 与目标身份问题由 SD-II 处理。HCC-X 的新候选可用，或 HF-X 提供可以替换 RT 局部终止语义的公共接口时，RT 重启，先验证现有定理能否迁移。

## 九、给审查者的线索

以下是审查重点的提示，不表示已知某个实现有这些问题。

- 代理自己生成的回答没有写完时，核对日志是否仍记录了这个请求的去向。
- 上游连接上排有多个请求时，核对连接关闭后每个请求分别按“已读取”还是“未读取”处理，而不是只看最后一个。
- `OPTIONS` 的路径以两个斜线开头时，核对各组件把它读作路径还是整个服务器。

所有定理不依赖公理。源码为 `theories/RTOver.v`、`theories/RTOverEx.v`。
