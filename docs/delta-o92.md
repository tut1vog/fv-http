# DELTA-O92：其余旧实例在最新模型中的核对

**状态：已关闭。评审 A−，O92-F01、F02 已整改（2027-01-02）。**

> 九个旧实例的状态与次序在最新模型中都存在，没有一个被新的约束排除。其中六个含有 nginx 主动关闭连接的步骤，在给定的计时器顺序下，可以排除客户端保持连接超时这一解释，实际原因没有给出。两个关闭依赖时间或对端：`may_end` 补上了经过 5 秒、由计时器触发的执行；`refused_by_origin` 补上了 nginx 先关闭、源站随后关闭的执行，原来“源站先关闭”的次序不再解释为现实中立即可达。

本阶段是支撑工作，归入“可观察性与证据边界”。对应义务是 [DELTA-O92](research-goals.md)，范围是用户 2027-01-02 的两次裁决：`ServeTwo.may_end`、`OuterTwo`、`ChunkTwo`、`RefuseTwo`、`PoolTwo`，最终验证使用包含 [DELTA-O93](delta-o93.md) 与 [DELTA-O95](delta-o95.md) 的模型，每个有独立研究意义的实例给出一种结果。对应基线是 [`BL-NGX-NGX/1`](research-goals.md#baselines)，拓扑不变。两端都是 nginx 1.31.10 的函数模型。没有运行过真实软件，没有使用公理，**没有新的安全结论**。

<a id="verdict"></a>
## 一、裁决

“最新模型”指 `CacheWorld.qhist`：传输与观察、异常生命周期与时钟、时间与次数上限、缓存连接的淘汰与选择都在其中，上限与时长取默认值（`dcaps`）。

| 旧实例 | 它说明的事 | 新定理 | 结果 |
| --- | --- | --- | --- |
| `PoolTwo.two_clients` | 两个客户端先后使用同一条上游连接 | `OldTwo.two_clients_kept` | 2：更准确的条件下保留 |
| `RefuseTwo.beside_a_refusal` | nginx 自己拒绝一个请求，夹在两者之间 | `OldTwo.beside_a_refusal_kept` | 2 |
| `RefuseTwo.refused_by_origin` | 源站拒绝第二个客户端的请求，并关闭连接 | `OldTwo.refused_by_origin_kept`、`OldTwo.refused_closed_kept` | 2；关闭次序另有收紧，[第四节](#origin) |
| `ChunkTwo.chunks_beside` | 分块正文与另一个没有收完的正文并行 | `OldTwo.chunks_beside_kept` | 2 |
| `OuterTwo.outside_beside` | 任意字节的客户端：坏分块、过大、过多分帧、尾部字段、没有版本、三种含义 | `OldTwo.outside_beside_kept` | 2 |
| `OuterTwo.meant_else` | 同样的字节，客户端另有含义 | `OldTwo.meant_else_kept` | 2 |
| `OuterTwo.hundred_beside` | 正文未到时先写 100 | `OldTwo.hundred_beside_kept` | 1：保留 |
| `OuterTwo.loose_through` | 严格发送方不会写的请求，经代理到达源站 | `OldTwo.loose_through_kept` | 1：保留 |
| `ServeTwo.may_end` | 已经回答的请求永远不会读完 | `OldEnd.end_by_timer` | 2：在计时器到期的条件下保留，[第三节](#timer) |

没有实例得到第 3 种结果（整体撤回）。撤回的只有一条解释：`refused_by_origin` 中源站在 nginx 读到 400 之前就已关闭，不能再理解为不经过时间就会发生。

- **旧定理的陈述一字未改。** 前八个新定理逐字重复旧陈述，再加一项 `OldOne.Kept_in`：旧执行的每个时刻在新执行中都有对应的时刻，次序不变，客户端、代理与源站的状态相同。
- **没有单独核对的。** `ChunkTwo.bad_beside` 只是代理一侧的执行，已由 `outside_beside` 的客户端 3 取代；`ChunkTwo.chunks_told` 是 `chunks_beside` 上的推论。`TryTwo.retry_beside` 与 `ServeTwo.serve_beside` 已由 [DELTA-O91](delta-o91.md) 在传输层中处理，不在本次裁决的范围内，没有在含上限与缓存次序的模型中重新核对；进入的充分条件是 `CapOld.old_enters` 与 `CacheOld.line_enters`。

<a id="enter"></a>
## 二、怎样进入

`TcpLift.lift` 要求最后状态中没有任何一端察觉过结束，也没有一端处于延迟关闭。nginx 拒绝请求以后会延迟关闭，所以含拒绝的旧实例原来进不去。缓存的规则又加上一条：有空闲连接时不得另外新建（`CacheOld.Fair`）。这里放宽前提，没有放宽模型：

- **延迟关闭时不再写出。** 每个可达状态中，处于延迟关闭的 nginx 一端没有剩余输出，也不再产生新的输出（`OldKept.tight_all`）。因此关闭方向不会丢失写出的内容。
- **新的前提。** 最后状态中，客户端没有察觉过结束，nginx 没有发现客户端离开（`OldKept.Untroubled`）；凡以连接结束为界的响应正文，都在源站关闭之后、全部读完才结束（`OldKept.Settled`）。
- **缓存的次序。** 这些实例至多建立过一条上游连接，所以没有“取用哪一条”的问题，也不会因缓存已满而淘汰。剩下的一条规则是空闲连接不能没有原因就关闭。实例中上游连接要么到最后仍然打开，要么在关闭之前，使用它的响应就已决定用完即关闭（`OldOne.Well_shut`）；因此它从来没有在空闲时关闭，每一步都满足缓存的规则（`OldOne.one_fair`）。
- **结论。** 满足前提，并且次数在默认上限之内的旧执行，都在最新模型中（`OldOne.one_kept`；任意上限与后续步骤见 `OldOne.one_enters`）。

这些实例远在上限之内：每条客户端连接至多两个请求，每条上游连接至多两次尝试，至多一条上游连接。多条上游连接之间的选择由这些实例说明不了，见 [DELTA-O95](delta-o95.md) 的 `CacheTwo.full_cache`。

**`Kept_in` 没有说明的事。** 新执行全部发生在时刻 0，记录中没有计时器原因，关闭的原因记为“其他”。所以它说明上限与新规则不排除这个次序，不说明步骤之间可以经过多久，也不说明关闭的真实原因。后两点在下面两节补上。

<a id="timer"></a>
## 三、依赖时间的关闭

### `may_end`：回答以后正文一直不到

旧定理只说源站可以走关闭这一步。没有说别的端处于什么状态，也没有原因。源码中的原因是丢弃正文的计时器：每次等待 5 秒，总共 30 秒。这需要时间，所以时刻 0 的执行不能说明它。

`OldEnd.end_by_timer` 是从初始状态开始的一个完整执行，使用默认时长与默认上限：

| 时刻 | 状态 |
| --- | --- |
| 0 | 客户端 1 的 `POST` 由 nginx 完整写出，正文最后一个字节没有到达源站。源站已回答，客户端 1 已收到完整响应，连接回到缓存。源站的丢弃计时器期限为 5000 毫秒 |
| 5000 | 期间没有任何程序动作。源站的 worker 读取时钟，计时器到期 |
| 5000 | 源站处理计时器并关闭，记录为 `NtShut (Up 0) (ReTimer TmDrain)`。请求已回答，永远不会读完（`OriginRequestAbandoned`）；nginx 还没有察觉，缓存中的连接仍然打开 |

每一步源站都处于 `return 200` 配置的执行中。没有执行能在不到 1 秒（扣除 300 毫秒的计时器误差）时出现计时器原因（`LifeTime.timed_late`），所以这一项不能由 `timeless` 得到。

### 客户端 0 的连接为什么关闭

`two_clients`、`beside_a_refusal`、`refused_by_origin`、`chunks_beside`、`outside_beside` 与 `meant_else` 都以同一段开始：客户端 0 收到响应以后，nginx 关闭它的连接，而上游连接留在缓存中。

这**不是** `keepalive_timeout` 到期。客户端一侧是 75 秒，上游一侧是 60 秒，同一个 worker 先处理期限较早的计时器。若 75 秒的计时器触发，同一 worker 每条仍然空闲的上游连接必定晚至少 15 秒才开始空闲（`OldEnd.keep_gap_75`、`OldEnd.not_by_keep_75`）。**适用参数：**`keepalive_timeout` 为 75 秒，上游空闲时长为 60 秒；65 秒得到 5 秒，[DELTA-D3-B](delta-d3-b.md#timeout) 给出带参数的一般形式（`OldEnd.keep_gap`、`OldEnd.not_by_keep`）。这些实例中，上游连接先归还，客户端的响应后结束。

在给定的计时器顺序下，可以排除客户端保持连接超时这一解释。连接资源不足（`worker_connections`，见 [DELTA-O93 第九节](delta-o93.md)）是源码阅读支持的一种候选原因。当前模型没有表达资源占用情况，尚未证明该原因在这些实例中可达，也没有排除其他原因。

**实例要说明的事不依赖这次关闭**：客户端 0 的连接保持打开时，另一个客户端同样复用它用过的上游连接，已有更早各层中的实例（`LifeTwo.late_answer` 带时间，`TcpTwo.kept_one` 在传输层）。这两个实例没有在含缓存次序的模型中重新核对。

<a id="origin"></a>
## 四、`refused_by_origin`：源站何时关闭

旧实例中，源站写出 400 以后进入延迟关闭，并在 nginx 读到 400 **之前**关闭。延迟关闭的源站只在三种情形下关闭：对端已关闭，计时器到期，或 worker 结束。前者在这个次序中没有发生，后两者需要时间或异常。`OldTwo.refused_by_origin_kept` 只说明规则不排除这个次序，所以**撤回“它会立即发生”的解释**。

`OldTwo.refused_closed_kept` 给出没有这个问题的执行：

1. 源站写出 400，进入延迟关闭；
2. nginx 读完 400，关闭这条上游连接，客户端 1 收到响应；
3. 连接结束的通知到达源站，源站随后关闭，记录为 `NtShut (Up 0) RePeer`。

旧实例关于归属的每一项都保留：两次尝试分别属于客户端 0 与客户端 1，400 由源站对第二次尝试作出，客户端 1 得到的正是它，nginx 在此之前不知道拒绝，连接最后两端都已关闭。

<a id="limits"></a>
## 五、没有证明的内容

- **安全结论。** 没有失步、归属与边界一致都没有证明（DELTA-O70、O72-B、O73）。[SK-Q2、SK-Q3、SK-Q4](research-goals.md#verdicts) 的 `BL-NGX-NGX/1` 仍为 OPEN。
- **程序中的可达性。** 这些是模型的执行，字节、次序与丢失由我们选定。规则是源码的人工转写。
- **步骤之间的时长。** 除 `end_by_timer` 外，新执行都在时刻 0。没有证明插入任意间隔以后它们仍然成立；空闲超过 60 秒的上游连接就会被关闭。
- **客户端 0 的连接为什么关闭。** 没有给出带原因的执行，只排除了 `keepalive_timeout`。连接资源不足只是候选原因，可达性没有证明。
- **延迟关闭中的拒绝。** `outside_beside` 中被拒绝的三个客户端，最后状态停在延迟关闭，没有写出它们怎样关闭。关闭的规则与时长见 [DELTA-O93 第五节](delta-o93.md#drain)。`beside_a_refusal` 中客户端 2 的连接也已关闭，原因没有单独给出。
- **默认配置之外。** `hundred_beside` 使用测试 `Expect` 的代理（`cdh`），`loose_through` 对任意接收规则成立。两者的时长与上限仍取默认值。
- **不是全部旧执行。** `OldOne.one_kept` 有前提。客户端已察觉结束、次数超过上限，或建立过多条上游连接的旧执行不在其中；后者须逐步检查 `CacheOld.line_enters` 的条件。
- **后来各层的实例。** `TcpTwo`、`LifeTwo`、`CapTwo`、`TcpOld` 中的实例不在裁决的范围内，没有迁移到含缓存次序的模型。它们在各自的层中仍然成立；引用时须注明属于哪一层。

<a id="cite"></a>
### D2-FINAL 的引用纪律

按 2027-01-02 的评审意见（O92-F02）：

| 旧实例 | 已核对到的模型 |
| --- | --- |
| 第一节的九个实例 | 最新模型 `CacheWorld.qhist` |
| `TryTwo.retry_beside`、`ServeTwo.serve_beside`（[DELTA-O91](delta-o91.md)，`TcpOld`）；`TcpTwo` 的实例 | 传输层 `TcpWorld.lhist` |
| `LifeTwo` 的实例 | 生命周期与时钟 `LifeWorld.thist` |
| `CapTwo` 的实例 | 时间与次数上限 `CapWorld.chist` |

- **作为最新模型中的存在性证据引用**后三行的实例，必须先补齐迁移证明。
- **只作为历史阶段成果引用**时，标明所属模型即可。
- `OldOne.Kept_in` 只保留程序状态及其先后，时刻映射是非严格单调的，执行发生在时刻 0。它不能单独证明原执行的实际耗时或关闭原因。

<a id="four"></a>
## 六、四个基本问题

1. **新的安全知识。** 连接复用与拒绝交错的旧结论不依赖“连接可以无限久地保留”或“关闭可以没有原因”。一个已经回答的请求，在默认配置下最短 5 秒没有新数据就会被源站放弃，而此时代理的缓存可能仍认为连接可用：这个窗口真实存在于模型中，代理随后取用这条连接就会遇到失败。
2. **适用范围。** nginx 1.31.10 作代理与源站，基线配置，单个源站地址，HTTP/1.1，默认时长与上限。
3. **证明与依据。** 列出定理名的结论由 Rocq 证明。源站关闭的三种情形、`worker_connections` 的作用是人工阅读与已有报告的记录，没有机器检查，也没有做实验。
4. **哪些假设可能改变结论。** 若延迟关闭的规则与源码不符，第三、四节的时刻会改变。若源站的丢弃计时器被持续到来的数据刷新，`may_end` 最迟在 30 秒的总时间用完后发生。归属的结论不受这些影响。

## 七、文件与复核

| 文件 | 内容 |
| --- | --- |
| `implementations/pair/OldKept.v` | 放宽后进入传输层的条件 |
| `implementations/pair/OldOne.v` | 只有一条上游连接的执行满足缓存的规则，进入最新模型 |
| `implementations/pair/OldTwo.v` | 八个实例在最新模型中的定理；`refused_by_origin` 的关闭次序 |
| `implementations/pair/OldEnd.v` | `may_end` 的带时间执行；`keepalive_timeout` 与空闲上游连接 |
| `implementations/pair/Near.v` | 两个小定义，供旧实例补充最后状态的事实 |
| `implementations/pair/TcpLift.v` | 单步进入的一般形式（`mild_step`），原定理成为推论 |
| `PoolTwo.v`、`RefuseTwo.v`、`ChunkTwo.v`、`OuterSides.v`、`OuterTwo.v`、`ServeTwo.v`、`TryTwo.v` | 旧实例，陈述不变，另给出最后状态的事实 |

复核：`bash scripts/check-iv-pair.sh`、`python3 scripts/check-readme-theorems.py`。实际结果与未跑的项目写在 PR 中，以同一提交的 GitHub 完整检查为准。
