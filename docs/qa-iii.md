# QA-III：SD 所需的语义接口

**状态：评审通过，阶段闭合。QA31–QA39 接受，QA40 限定通过。QA39 的引用在 SD 线的 SD2-48 中，已合入（PR 931，提交 `31e47aae`）。** QA-F17–F20 的修订已写入本文。 用户在 QA-II-B 之后调整了 QA 的方向：只维护两个接口，即支持局部差分的通信执行，以及从执行到 SD 历史的对应。原计划的 QA-II-C 至 QA-II-E 和一般组合性研究已撤销，QA31–QA40 改用本文的编号。

证明在 `theories/QARefuse.v`、`theories/QARecv.v` 与 `theories/QAPace.v`，不含公理和未完成的证明。没有修改 HF、HF-X、IV、SD 的任何定义，没有另造 SD 判定器。

## 三个问题

| 问题 | 本批的回答 |
| --- | --- |
| **Delta**：哪些此前无法表达的实现行为现在可以表达？ | 新增两类。接收方把响应的结束读到别处（`QARecv.any_end`）；服务端停在一个请求的中间，可以说出检查和消费了多少（`QAPace.any_hand`）。另外，放错位置的拒绝不需要新接口，QA-II 的请求读取规则已能写出（`QARefuse.refused_twice`）。都是抽象执行，不是实现证据 |
| **SD**：哪些此前受阻的证明现在可以完成？ | SD2-48：任意代理程序、任意交错、下行一条加任意条上行连接的执行，SD 的安全判定可以化为逐条连接的事实加代理自身的归还条件（SD 线的 `TRPairs.whole_safe`、`TRPairs.whole_boundary`）。它直接建立在 `QAPair.Pair` 上，见[第四节](#qa39)。本阶段新增的 `QARecv` 与 `QAPace` 还没有 SD 证明使用 |
| **阻碍**：哪些下游证明仍受语义限制？ | 见[遗留缺口](#gaps) |

## 一、拒绝请求（QA31、QA32）

同一份执行有两种记法。`QATold` 把被拒绝的内容记为跳过，不算请求；SD-TR 的 `TRLine` 把它记为一个已开始、没有完整取走的请求。下面说明两者何时分歧。

设规则同时满足 `QABound.Solid` 与 `TRLine.Orderly`。

- `QARefuse.framed_cutting`：SD 的边界条件，等价于 QA 的边界条件（`Cutting`）加上 `Turned`。`Turned` 指每个涉及内容的拒绝都从某个请求的起点开始，并且不越过这个请求。
- **没有拒绝时两者一致**（`QARefuse.no_refusal`）。更一般地，两者相差的恰好是 `Turned`（`QARefuse.both_turned`）。
- **标准规则下永远一致**，而且都成立（`QARefuse.turned_std`、`QARefuse.both_std`）。
- **放宽规则后会分歧**（`QARefuse.refused_twice`）：规则每次拒绝一个八位组，第二次拒绝从请求中间开始。按 QA 的记法没有边界错误，按 SD 的记法有。

所以在标准语义上，选哪种记法不影响结论。在偏差规则上，SD 的记法看到得更多，今后以它为准。`QATold` 的边界定理保留，但只在没有拒绝或拒绝都放对的执行上代表 SD 的 `Boundary`。

**零字节拒绝**：执行事件记录的消费量一直是 0（`XsTake` 的起止相同），借用一个八位组的是 `TRLine` 的历史编码。如实记账由 SD 线在 SD2-45 完成，QA 不重复。QA 这边的事实是：`Marked` 只把这个位置当作拒绝所针对的地方，不主张那里有内容被消费。

**位置标记不是消费量（QA-F18）。** 同一个零字节拒绝，两处记下的长度不同：

| 记录 | 起点 | 长度 | 含义 |
| --- | --- | --- | --- |
| `QARefuse.marks1` | 拒绝所针对的位置 | 1 | 位置标记：说明拒绝针对的是从这里开始的内容。它不是消费量，不能当作消费量引用 |
| `TRBook.enter`（`bk_got`） | 同上 | 0 | 实际消费量 |

读完头部、还没有取走的请求也是这样：`marks1` 记 1，`TRBook` 记 0。拒绝越过了内容时，两处的长度相同，都是实际越过的量。需要消费量时只引用 `TRBook`。

## 二、跳过、拒绝、放弃与未完成（QA33）

HF-X 的事件已经区分这些情形，不需要新的语义，因此没有新增定义。对应如下，供 SD 与 IV 引用。

| 情形 | 事件 | 请求内容的读取位置 |
| --- | --- | --- |
| 完整取走 | `XsTake`，条目为 `Took` | 移到请求末尾 |
| 拒绝 | `XsTake`，条目为 `Refused` | 不动；或越过整个请求后继续读 |
| 空闲超时 | `XsTake`，条目为 `Idled` | 不动，不针对任何请求 |
| 跳过被拒绝请求的内容 | `XsPass`，起止不同 | 移到该请求末尾 |
| 读完头部后放弃 | `XsDrop` | 不动，此后不再读 |
| 未完成 | 有 `XsHead`，之后没有 `XsTake` 或 `XsDrop` | 停在请求起点 |
| 代理跳过一个响应 | `XcSkip` | 属于响应方向 |
| 不属于任何请求的响应内容 | `XcExtra` | 属于响应方向 |

表中的读取位置指标准规则。读完头部之后，HF-X 不能再记一次拒绝：此时提前返回错误状态写作 `XsEarly`，之后可以放弃。正文中途消费了多少不在 HF-X 的事件里，由[第五节](#pace)的扩展给出。

## 三、从代理执行到事务历史（QA38，由 SD 线完成）

SD 线在 SD2-48 中直接从 `QAPair.Pair` 逐个事件造出联合历史（`TRPairs.tell`），上行与下行都包括在内，并证明了它与每条连接的事件一致。

QA 这边原来写了一份只含上行连接的投影，范围更小，SD 没有用到，因此撤回，不进入仓库。需要的能力由 QA-II-B 已有的定理提供。

`TRPairs.whole_boundary` 用 `QATold.boundary_up`，与“默认只看上行”的裁决一致。

<a id="qa39"></a>
## 四、SD 的实际引用（QA39）

以下由 SD 线在自己的证明里引用，不是 QA 的例子。

版本固定在 PR 931 的合入提交 `31e47aae`（QA-F17）。引用处是 `theories/TRPairs.v`。

| 文件 | 被引用的 QA 定义与定理 |
| --- | --- |
| `QAPair` | `QAPair.Pair`、`QAPair.qa_pair_up`、`QAPair.qa_pair_down`、`QAPair.qa_pair_each`、`QAPair.begun_recorded`，以及记录与前缀的引理 |
| `QABound` | `QABound.Solid`、`QABound.Cutting`、`QABound.reached_run` |
| `QATold` | `QATold.Told_as`、`QATold.boundary_up` |
| `QAKeep` | `QAKeep.begun_num`、`QAKeep.mades_lie` |

**没有被 SD2-48 使用的接口（QA-F20）：**

| 接口 | 目前的使用方 | 登记的需求方 |
| --- | --- | --- |
| `QARecv` | 没有 | SD 的响应结束条件 `TREnd.EndGrounded`。SD 明确需要时再接上，在此之前不扩展 |
| `QAPace` | QA-IV：`DeltaPart.part_run`、`DeltaAwait.await_cover`、`DeltaFollow.follow_on`（IV-O422、IV-O423） | SD 没有需求 |

由此完成的 SD 结论：

- `TRPairs.whole_safe`：整个代理执行安全，当且仅当每条上行连接各自满足三个条件，并且代理只把为某个交换读到的响应还给那个交换，再加下行的两个条件。
- `TRPairs.whole_boundary`：安全蕴含 SD 的 `Boundary`。
- 见证用到 `QAPair.qa_pair_std` 与 `QADiffer` 的偏差规则。

SD 线接下来的 SD2-F06 至 F08 会改动 `SafeE`、`SafeW` 与 `TRPairs` 的陈述（见 [`sd2-v.md`](sd2-v.md)）。它们建立在上表的 QA 定理之上，表中的陈述不改。

## 五、响应的读取规则与实际边界（QA34、QA35）

使用方：SD 的响应结束条件 `TREnd.EndGrounded`。HF-X 的任何执行都满足它，所以在 HF-X 上它没有东西可查。

`QARecv.RRun` 把网关读响应的规则也变成参数（`QARecv.krule`）：取哪些八位组作为响应，跳过哪些。状态、事件和其余规则都是 HF-X 的。

- **保守性**：规则取标准值时，执行与 `QARead.Run` 相同（`QARecv.recv_std`），两侧都取标准值时与 HF-X 相同（`QARecv.recv_hf`）。代理的组合执行就是 `QAPair.Joint` 换了上行关系，标准时与 `QAPair.Pair` 相同（`QARecv.qa_pair_recv_std`），投影仍成立（`QARecv.qa_pair_recv_up`）。没有重做代理层的结构定理。
- **实际边界**：每个响应从上一个结束处开始，不越过已到达的内容（`QARecv.heard_next`、`QARecv.heard_there`）。起止位置在 `XcRead`、`XcSkip` 事件里，`TREnd.Declares` 直接读取，不需要另加事实。
- **偏差**：凡是 HF 的网关能读出一个响应的地方，换一个规则就可以让它在已到达内容里的任何别处结束，这时 `TREnd.BadEnd` 成立（`QARecv.any_end`）。

响应归给哪个请求仍按 HF 的顺序，规则不能改变它。改变归属的偏差目前没有需求方，不做。

<a id="pace"></a>
## 六、请求读到一半的进度（QA36）

使用方：IV-O422。HF-X 用一个事件取走整个请求，中间没有位置（`QAStage.body_atomic`），所以实现停在请求中间时没有对应（`DeltaFinal.part_front`、`DeltaFinal.part_back`）。

`QAPace.Paced` 在 `QARead.Run` 的事件之间插入两种步骤：

| 步骤 | 含义 | 条件 |
| --- | --- | --- |
| `Looked z` | 检查到 `z` | 正在等一个请求或它的正文；不超过已到达的内容；不超过服务端自己认定的消息末尾 |
| `Eaten z` | 消费到 `z` | 头部已经读完；不超过已检查的位置 |

两种位置分开，是因为 IV-XI 的两个实现量不是同一种东西：`HapTaken.taking` 在头部阶段记的是解析器看到哪里，在正文阶段记的才是取走了多少。

- **擦除与提升**：去掉这些步骤就是原执行，每条原执行也都可以提升（`QAPace.pace_erase`、`QAPace.pace_lift`），对任意读取规则成立。
- **次序**：已取走 ≤ 已消费 ≤ 已检查 ≤ 已到达（`QAPace.pace_order`）。
- **标准规则下不妨碍任何事件**：加入进度之后，原来能发生的事件仍都能发生（`QAPace.pace_std`）。
- **位置不能任意填写**：越过起点的部分必定落在客户端写出的下一个请求之内，内容就是那个请求的开头（`QAPace.pace_place`、`QAPace.pace_octets`）。
- **该有的位置都有**：这个请求内、已到达内容内的任何位置都能达到（`QAPace.any_hand`），反过来，得到的位置都满足这两条（`QAPace.hand_place`）。

所以进度的表达能力障碍已经消除。这还不等于 IV-XI 的非静止状态已经对应：请求没有转发完、响应没有写完时，其余各项观察是否也能相等，由 QA-IV 检验。

原执行里没有的行为，这个扩展也不会带来：HF-X 不允许读完头部后再登记一次拒绝，加入进度后仍不允许。

## 七、响应实例与生成来源（QA37，取消新开发）

已有定理满足需求，直接引用：

| 需要的事实 | 已有定理 |
| --- | --- |
| 每条响应实例唯一，归属于一个条目 | `QAKeep.gens_key`、`QAKeep.one_final` |
| 收到的每个八位组由哪次写出产生 | `QAKeep.octet_origin` |
| 代理给出的响应来自它自己的生成记录 | `QAPair.qa_pair_answers` |
| 转发的响应追溯到上行请求，再追溯到下行请求 | `QAPair.traced` |

这些定理的上行侧读取规则是标准的。上行改用 `QARecv` 的规则时，`QAPair.traced` 没有重新证明；有需求方时再做。

## 八、接口验收（QA40）

QA 对外维护两个接口。范围都是 HTTP/1.1 实例，单代理，一条下行连接，任意条上行连接。

| 接口 | 入口 | 标准情形的保证 | 使用方 |
| --- | --- | --- | --- |
| 支持局部差分的通信执行 | `QAPair.Pair`（请求读取）、`QARecv.PairR`（响应读取）、`QAPace.Paced`（读取进度） | `QAPair.qa_pair_std`、`QARecv.qa_pair_recv_std`、`QAPace.pace_erase` | `QAPair` 由 SD2-48 使用；`QAPace` 由 [QA-IV](qa-iv.md) 使用；`QARecv` 还没有使用方 |
| 从执行到事务历史 | `QATold.Told_as`、`QATold.boundary_up` | 边界分量等价，规则须取走非空内容（`QABound.Solid`） | SD2-48；完整历史由 SD 线的 `TRPairs.tell` 给出 |

**验收结论：限定通过（用户裁决）。** 请求读取与历史这两部分已由 SD 实际使用，通过。`QAPace` 由 QA-IV 使用，通过。`QARecv` 的定理成立，但没有下游证明用过它，只登记为可用。

协议版本：SD 2.0 仍是候选，上面的 SD 结论是它的 HTTP/1.1 实例。HTTP/2 与 HTTP/3 的实例化由 SD 与 HS 承接，QA 不做。

<a id="gaps"></a>
## 九、遗留缺口

| 缺口 | 需求方 | 处理 |
| --- | --- | --- |
| SD2-48 的代理执行仍用标准的响应读取规则，还没有接上 `QARecv` | SD 响应解释 | SD 需要时把上行关系换成 `QARecv.PairR` |
| 读取进度只覆盖服务端读请求，不覆盖网关读响应 | 暂无 | QA-IV 查明 IV-X 的观察不记录响应读到哪里，不需要它。有需求方时再做 |
| 进度步骤加在单条连接上，没有写进代理的联合执行 | IV-O423 | QA-IV 把它用在客户端到 HAProxy 的连接上，沿实现的执行延伸。两跳联合的事件先后仍开放 |
| 没有证明任何真实实现的偏差读取可以写成这里的规则 | IV | QA-IV 检验的是标准读取规则加进度，没有检验偏差规则 |
