<!-- 语义适用性审查 QA：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1498 -->
- **语义适用性审查 QA-I：现有执行语义保留了什么、丢了什么。** 对任意代理程序、任意交错与任意前缀，两跳 HTTP/1.1 的观察判为 Safe 时，没有八位组被交付给错误的请求；这一性质只用执行陈述，不引用判定器（`QASound.safe_sound`、`QASound.safe_prefixes`）。反方向不成立：观察不记录写出了多少，所以没有任何判定能等价于错误交付（`QABlind.no_judge`），`Viol` 也可能早于任何写出（`QABlind.viol_early`）。HF-X 的连接规则使两端对请求边界的看法必然相同（`QAFrame.takes_whole`），因此读错边界的实现没有对应的执行（`QAFrame.no_cover`），差分必须换掉连接规则。见 [`qa-i.md`](qa-i.md)。
- **语义适用性审查 QA-II-A：请求读取规则可以局部替换。** `QARead.Run` 以读取规则为参数，状态、事件与其余规则沿用 HF-X。规则取标准值时，执行与 HF-X 完全相同（`QARead.run_std`）；规则取错请求长度时，出现 HF-X 没有的边界读错的执行（`QADiffer.off_shown`、`QADiffer.cut_shown`），并与 SD-TR 的独立系统 `TRCut` 一致（`QADiffer.framed_core`）。八位组来源、通信因果与消息身份对任意规则成立（`QAKeep`）。范围是单条 HTTP/1.1 连接。见 [`qa-ii-a.md`](qa-ii-a.md)。
- **语义适用性审查 QA-II-B：读取规则的偏差进入代理的组合执行，边界事实传到 SD-2.0。** `QAPair.Pair` 让下游与上游各用一个请求读取规则；两侧取标准规则时与 `HFXProxy.PRun` 完全相同（`QAPair.qa_pair_std`），每条连接的投影是它自己规则下的合法执行（`QAPair.qa_pair_down`、`QAPair.qa_pair_up`）。“各连接的请求边界都正确”只用事件与区间陈述，它等价于对应历史的 `TRJoint.Boundary`，不经过 `TRCut`（`QATold.boundary_all`）。边界正确不表示读到的请求内容正确（`QAPairEx.read_otherwise`）。见 [`qa-ii-b.md`](qa-ii-b.md)。
- **语义适用性审查 QA-III：SD 所需的语义接口。** 拒绝请求的两种记法在标准规则下结论相同，在偏差规则下可以不同（`QARefuse.both_std`、`QARefuse.refused_twice`）。响应的读取规则也可以替换：规则取标准值时执行与 HF-X 相同，换一个规则可以读错响应的结束（`QARecv.recv_hf`、`QARecv.any_end`）。服务端停在请求中间时，检查与消费的位置有了对应，擦去后仍是原执行（`QAPace.any_hand`、`QAPace.pace_erase`）。见 [`qa-iii.md`](qa-iii.md)。
- **语义适用性审查 QA-IV：非静止的实现状态有了对应，并随实现的执行延伸。** IV-X 的 HAProxy 与 nginx 组合模型中，客户端到 HAProxy 的请求方向，任意可达状态都有一条带读取进度的 HF-X 执行，进度等于 HAProxy 自己的计数，实现继续运行时同一条执行随之延伸（`DeltaFollow.follow_start`、`DeltaFollow.follow_on`、`DeltaFollow.follow_shows`）。SD-2.0 的单连接事实因此成立，并能传回函数模型：HAProxy 读走的每一段，内容等于客户端某个请求的内容，正在读的一段是某个请求的开头（`DeltaFollow.hap_cuts`）。整个两跳观察只在前面的往返都已完成时对应（`DeltaAwait.await_cover`）。见 [`qa-iv.md`](qa-iv.md)。

<!-- entry roadmap-done 2299 -->
| 语义适用性审查 QA-I | 评审通过，阶段闭合：QA01–QA10、QA-F01–F08；不重构 HF 与 HF-X | `theories/QAFrame.v`、`theories/QAFinal.v`、`theories/QAStage.v`、`theories/QACross.v`、`theories/QABlind.v`、`theories/QASound.v`、`theories/QASync.v`、[`qa-i.md`](qa-i.md) |
| 语义适用性审查 QA-IV | 评审通过，QA 正式闭合并冻结：QA41–QA50、QA-F17–F20，QA-FINAL 裁决为结果 B；转入按需维护 | `implementations/delta/DeltaPart.v`、`implementations/delta/DeltaAwait.v`、`implementations/delta/DeltaLead.v`、`implementations/delta/DeltaBack.v`、`implementations/delta/DeltaOnward.v`、`implementations/delta/DeltaFollow.v`、[`qa-iv.md`](qa-iv.md) |
| 语义适用性审查 QA-III | 评审通过：QA31–QA39 接受，QA40 限定通过 | `theories/QARefuse.v`、`theories/QARecv.v`、`theories/QAPace.v`、[`qa-iii.md`](qa-iii.md) |
| 语义适用性审查 QA-II-B | 评审通过：QA21–QA30、QA-F09–F12，裁决为限定 A | `theories/QAPair.v`、`theories/QABound.v`、`theories/QATold.v`、`theories/QAPairEx.v`、[`qa-ii-b.md`](qa-ii-b.md) |
| 语义适用性审查 QA-II-A | 评审通过：QA11–QA20，裁决为限定 A | `theories/QARead.v`、`theories/QAKeep.v`、`theories/QADiffer.v`、[`qa-ii-a.md`](qa-ii-a.md) |

<!-- entry limitations-scope 3798 -->

- **语义适用性审查 QA-I**：`QASound.safe_sound` 只涉及响应内容的错误交付，不涉及请求边界、响应结束与内容改写；两跳都是 HTTP/1.1，用 HCC-X v0.1 的两跳判定，每次只取 0 号上游连接。审计查明的缺口：HF-X 的读取规则没有参数，读错请求边界的实现无法表达（单条连接上已由 QA-II-A 追加参数化的执行）；HF-X 没有正文内的读取位置；观察不记录写出量与到达量。见 [`qa-i.md`](qa-i.md#remaining)。
- **语义适用性审查 QA-II-A**：只有 HTTP/1.1 的单条连接，只替换请求的读取，结构性质也只对这一类规则成立；正文内的读取位置没有解决；非标准规则是抽象的，没有证明某个实现的读取可以写成这样的规则。见 [`qa-ii-a.md`](qa-ii-a.md#limits)。
- **语义适用性审查 QA-II-B**：两跳都是 HTTP/1.1，响应的读取仍是标准规则；与 SD-2.0 的对应只涉及 `Boundary`，要求规则取走非空内容，被拒绝与被跳过的内容不计入；没有证明任意执行有忠实的 `Core2` 历史，也没有把边界错误与错误交付联系起来。见 [`qa-ii-b.md`](qa-ii-b.md#limits)。
- **语义适用性审查 QA-III**：响应读取规则是抽象的，没有实现对应，也没有下游证明用过；读取进度只有单条连接上服务端读请求的一侧，在一个实现模型上检验过（QA-IV）。见 [`qa-iii.md`](qa-iii.md#gaps)。
- **语义适用性审查 QA-IV**：只有 IV-XI 的一个实例。任意可达状态的对应只覆盖客户端到 HAProxy 的请求方向，不含响应、上行连接与两跳联合的先后；整个两跳观察要求前面的往返都已完成、连接仍打开，而且只多出一个请求。所得的边界结论以 IV 自己的位置定理为前提，不是对它们的独立确认；它只说内容相等，不说是同一序号的请求。对应的执行没有响应事件，所以 `HopB` 成立不说明响应归属已经验证。没有推出 SD-2.0 的整体安全（`TRPairs.SafeW`）。见 [`qa-iv.md`](qa-iv.md#gaps)。

<!-- entry architecture-relations 7358 -->
| HF-X 的代理执行 → HCC-X v0.1 的两跳观察 → 错误交付（QA） | 已证单向：判为 Safe 时任意时刻都没有错误交付（`QASound.safe_sound`、`QASound.safe_prefixes`）；双向已否定（`QABlind.no_judge`） | `theories/QASound.v`、`theories/QACross.v`、`theories/QABlind.v` | 两跳都是 HTTP/1.1；任意代理程序与交错 |
| 读错请求边界的执行 → HF-X（QA） | 已否定：保留这一事实的对应不存在（`QAFrame.no_cover`、`QAFrame.no_program`） | `theories/QAFrame.v` | HTTP/1.1；不改连接规则时 |
| 以读取规则为参数的连接执行 ↔ HF-X（QA） | 已证双向相等，规则取标准值时（`QARead.run_std`）；任意规则下另有结构性质 | `theories/QARead.v`、`theories/QAKeep.v`、`theories/QADiffer.v` | HTTP/1.1 单条连接 |
| 两侧以读取规则为参数的代理执行 ↔ HF-X 的代理执行（QA） | 已证双向相等，两侧取标准规则时（`QAPair.qa_pair_std`） | `theories/QAPair.v` | 两跳 HTTP/1.1；任意代理程序与交错 |
| 以读取规则为参数的代理执行 → SD-2.0 的历史（QA） | 边界分量已证等价（`QATold.boundary_all`、`QATold.boundary_up`）；其余分量没有对应 | `theories/QABound.v`、`theories/QATold.v`、`theories/QAPairEx.v` | 同上；规则取走非空内容 |
| 带读取进度的连接执行 → 以读取规则为参数的执行（QA） | 已证：擦去进度就是原执行，原执行都可提升（`QAPace.pace_erase`、`QAPace.pace_lift`）；标准规则下不妨碍任何事件（`QAPace.pace_std`） | `theories/QAPace.v` | HTTP/1.1 单条连接，服务端读请求 |
| IV-X 的执行 → HF-X 单连接执行加读取进度，沿执行延伸（QA-IV） | 一般定理，客户端到 HAProxy 的请求方向，任意可达状态（`DeltaFollow.follow_on`、`DeltaFollow.follow_shows`） | `implementations/delta/DeltaLead.v`、`implementations/delta/DeltaOnward.v`、`implementations/delta/DeltaFollow.v` | 同 IV-X-E1，客户端只写所给的请求；不含响应 |
| IV-X 的两跳执行 → HF-X 代理执行加显式差分与读取进度（QA-IV） | 一般定理，限于前面的往返都已完成、下一个请求只到了一部分的状态 | `implementations/delta/DeltaPart.v`、`implementations/delta/DeltaAwait.v`（`DeltaAwait.await_cover`） | 同 IV-X-E1，另加前面的交换都不要求关闭连接 |

<!-- entry theorems-lines 3898 -->

## 语义适用性审查 QA

见 [`qa-i.md`](qa-i.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `QAFrame.takes_whole`、`QAFrame.never_misframed` | 服务端取走的每个请求恰好是客户端同一序号的请求的全部八位组 | HF-X 任意 HTTP/1.1 连接执行，任意配置 |
| `QAFrame.no_cover`、`QAFrame.no_program` | 读错边界的执行没有保留这一事实的 HF-X 历史，换代理程序也没有 | 同上 |
| `QAFinal.final_once` | 每个请求至多生成一条最终响应 | HF-X 任意 HTTP/1.1 连接执行 |
| `QAStage.body_atomic` | 读完头部之后，读取位置只随取走整个请求而改变 | 同上 |
| `QAStage.arrival_no_take` | 把已到达的内容当作部分读取会误判协议允许的执行 | 具体执行 |
| `QASound.safe_sound`、`QASound.safe_prefixes` | 观察判为 Safe 时，此刻与此前都没有错误交付 | 两跳 HTTP/1.1，任意代理程序、任意交错 |
| `QABlind.no_judge` | 没有关于两跳观察的判定等价于错误交付 | 具体执行 |
| `QABlind.viol_early`、`QABlind.viol_undone` | `Viol` 可以早于任何写出，也可以在后续执行中不再成立 | 具体执行，HCC-X v0.1 |
| `QASync.six_settled` | `Sync2` 的六项由执行决定，其中五项恒成立（`QASync.five_free`） | SD-TR 首轮两跳域 |
| `QARead.run_std` | 读取规则取标准值时，参数化执行与 HF-X 的执行相同，不多也不少 | HTTP/1.1 单条连接，任意配置 |
| `QARead.every_rule` | 对最宽的规则成立，等价于对每个规则成立 | 同上 |
| `QAKeep.octet_origin`、`QAKeep.span_once`、`QAKeep.gens_key`、`QAKeep.one_final` | 八位组来源唯一且先写后到，不被读两次；响应实例唯一；每个条目至多一条最终响应 | 任意读取规则 |
| `QADiffer.off_shown`、`QADiffer.cut_shown` | 长度取错时有边界读错的执行，HF-X 没有这条执行 | 抽象规则 |
| `QADiffer.framed_core`、`QADiffer.framed_core2` | 边界没有读错，当且仅当 SD-TR 的 `Core`（或不含代理提交的 `Core2`）成立 | `TRCut` 的系统，执行与历史走到同一处 |
| `QAPair.qa_pair_std` | 两侧取标准规则时，代理的参数化执行与 `HFXProxy.PRun` 相同 | 两跳 HTTP/1.1，任意代理程序、任意交错 |
| `QAPair.qa_pair_down`、`QAPair.qa_pair_up` | 每条连接的投影是它自己规则下的合法执行 | 任意两个请求读取规则 |
| `QAPair.traced` | 给出的响应可以追溯到上游的请求与它的来源登记 | 同上 |
| `QABound.look_enough` | 观察相同，则边界事实的成立与否相同，前缀也包括在内 | 同上 |
| `QABound.cuts_std` | HF-X 的代理执行中，每条连接的请求边界都正确 | 两跳 HTTP/1.1 |
| `QATold.boundary_events`、`QATold.boundary_all` | 对应的历史满足 `Boundary`，当且仅当每条连接的请求边界都正确 | 规则取走非空内容（`QABound.Solid`） |
| `QAPairEx.both_sides` | 下游、上游、双方的长度偏差都有组合执行，各自只影响所在的连接 | 抽象规则，具体代理程序 |
| `QAPairEx.read_otherwise` | 边界与八位组来源都正确，读到的请求仍可以不同 | 具体执行，抽象规则 |
| `QARefuse.framed_cutting` | SD 的边界条件等价于 QA 的边界条件加上“拒绝都放在请求起点且不越界” | `Solid` 且 `TRLine.Orderly` 的规则 |
| `QARefuse.turned_std`、`QARefuse.refused_twice` | 标准规则下拒绝总是放对；放宽规则后两种记法的结论可以不同 | HF-X 任意执行；具体执行，抽象规则 |
| `QARecv.recv_hf`、`QARecv.any_end` | 响应读取规则取标准值时与 HF-X 相同；HF 能读出响应的地方，换一个规则可以在已到达内容的任何别处结束，`TREnd.BadEnd` 成立 | HTTP/1.1 单条连接；抽象规则 |
| `QAPace.pace_octets`、`QAPace.any_hand` | 服务端停在请求中间时，越过的内容是客户端写出的那个请求的开头；其中任何已到达的位置都可达 | HF-X 任意执行加进度步骤 |
| `DeltaPart.part_run` | 一串已完成且保持连接的往返，加上下一个请求的任意开头，有 HF-X 代理执行与读取进度，观察恰好如此 | 不涉及实现；两侧角色愿意保持连接 |
| `DeltaAwait.await_cover` | IV-X 的这类状态有一条 HF-X 加差分的执行，两跳观察与它的完全相等 | `HccTwoFirst.Env2`；前面的往返都已完成（`DeltaCover.Rested`），连接仍打开（`DeltaAwait.Open`），客户端恰好多开始一个请求 |
| `DeltaLead.lead` | 写出、到达、取走、是否过了头部、位置这五个计数只要不倒退，一条带进度的执行就能延伸到后一组计数 | 不涉及实现；请求都能保持连接 |
| `DeltaLead.own_down` | 只含请求方向事件的 HF-X 执行满足 SD-2.0 的三个单连接条件 | 同上 |
| `DeltaBack.straight_back` | 满足差分条款 `Straight` 的代理执行满足 SD-2.0 的归还条件 `TRPairs.GivenBack` | HF-X 代理执行，任意代理程序 |
| `DeltaFollow.follow_on`、`DeltaFollow.follow_shows` | 实现继续运行时，同一条执行延伸到后一状态；写出、到达、已读请求与正在读的位置都等于 HAProxy 自己的计数 | `HccTwoFirst.Env2`，客户端只写所给的请求；不要求静止 |
| `DeltaFollow.hap_cuts`、`DeltaFollow.hap_keeps` | HAProxy 读走的每一段，内容等于客户端某个请求的内容（不说序号相同），正在读的一段是某个请求的开头；已读的分界以后不变 | 同上 |
