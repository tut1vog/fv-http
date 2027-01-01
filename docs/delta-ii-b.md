# DELTA-II-B：nginx 接 nginx 的连续事务

本阶段回答：nginx 代理在同一条上游连接上连续处理多个事务时，消息实例、连接状态与事务之间的因果关系是否保持一致？

在第一节的执行域内是。有一个两事务的见证，并有三条一般定理：每个请求与每条响应都不会丢失；连接被再次使用时，前一个事务已经结算并且与后一个分开；写给客户端的响应能一路追溯到它回答的那个客户端请求。DELTA-II-A 的两个方向的一致性在连接复用的执行中继续成立。

结论是两个函数模型之间的，不是关于 C 程序的，也不是 SD 2.0 的安全结论。没有运行过真实软件。代码在 `implementations/models/`，检查脚本仍是 `scripts/check-delta-i.sh`。

**裁决：A，用户已验收。** F05–F08 关闭。见[第九节](#delta30)。后续分两个方向：DELTA-II-C 提取完整通信事实，DELTA-III 逐步解除本阶段的执行域限制。

## 一、执行域

与 [`delta-ii-a.md`](delta-ii-a.md#delta11) 相同：两侧都是 nginx 1.31.10，一条客户端连接，一条上游连接，`Content-Length` 定界。没有加入分块响应、多个上游服务器或其他软件。

域写成一个定义 `ReuseAgree.Domain`：联合执行可达（`RespAgree.sized_origin`），并且 `ReqAgree.Reach` 成立。`ReuseAgree.domain_front` 与 `ReuseAgree.domain_all` 证明它对执行的前缀封闭：终点在域内，途中的每个状态就都在域内。

函数合同（`ReqAgree.Contracts`、`RespAgree.Expecting`）与 II-A 相同，没有新的前提。**允许复用连接的规则没有加强**：`NgxProxy.PReuse` 只要求连接打开、已收到的字节都已用完。前一个事务是否结算，由执行推出。

<a id="delta21"></a>
## 二、生命周期语义审计（DELTA21）

对照 `release-1.31.10`（提交 `6c42faed`）的源码逐条检查。行号属于 `src/http/ngx_http_upstream.c`（简写 U）、`src/http/modules/ngx_http_upstream_keepalive_module.c`（K）、`src/http/modules/ngx_http_proxy_module.c`（P）。这是人工审查，不是证明。

| 环节 | 源码 | 模型 | 比较 |
| --- | --- | --- | --- |
| 建立连接 | U 1579–1750 `ngx_http_upstream_connect` | `NgxProxy.PConnect` | 相同；连接失败见第七节 |
| 取用缓存连接 | K 205–274：按地址取出一条，不检查是否有新到的数据 | `NgxProxy.PReuse` | 模型取任意一条打开的空闲连接，更宽 |
| 写请求 | U 2170–2284 | `NgxProxy.PWrite` | 任意分段。响应可以在请求写完之前到达 |
| 一次响应结束后能否保持 | P 2033–2040、2097–2115、2197–2202：响应按定界读完，并且没有关闭声明，`u->keepalive` 才为 1 | `NgxProxy.TDone` 的关闭标记 | 相同 |
| 多余的字节 | P 2145–2156、2185–2195：超出长度时 `u->keepalive` 为 0 | `NgxProxy.PKeep` 要求没有余下的字节 | 有正文的响应相同；没有正文的响应见 DELTA-O19 |
| 放回缓存 | K 278–384：没有失败、没有超过次数与时间上限、请求已写完（`request_body_sent`）、没有读事件待处理 | `NgxProxy.PKeep`；其余情形由 `NgxProxy.PClose` 覆盖 | 上限（1000 次、1 小时）没有计数，关闭随时可以发生，更宽 |
| 空闲连接 | K 396–435：有数据或对方关闭时关闭；60 秒超时 | `NgxProxy.PIdle` | 随时可以关闭，更宽。事件先后没有建模（DELTA-O7） |
| 重试 | U 4613–4769 | `NgxProxy.PRetry` | **审计中修正**，见下 |
| 客户端断开 | U 1372 起、4785–4955 | `NgxProxy.PDrop`、`NgxProxy.PAbort` | 相同 |

**审计发现一（已修正）。** 模型原来规定 `POST`、`LOCK`、`PATCH` 在缓存连接上失败后一律不重试。源码只在 `u->request_sent` 为 1 时才这样限制（U 4701–4705）；取用连接后、写请求之前就发现连接已坏（U 2185–2188）时，这些方法也会重试。`NgxProxy.PRetry` 现在允许一个字节都没有写出时的重试。这是放宽，所有已有定理不改陈述仍然成立。

**审计发现二（登记为 DELTA-O19）。** 对没有正文的响应（`HEAD`、204、304），源码在写出头部之后直接结束（U 3322–3332、3496–3499），已随头部读入缓冲区的多余字节不会被检查。模型的 `NgxProxy.PKeep` 要求没有余下的字节，所以比程序窄（后来由 [`delta-iii-a.md`](delta-iii-a.md#delta45) 的 `NgxProxy.PLeave` 补上）。对 nginx 源站这没有影响：`ReuseAgree.done_clean` 证明，在执行域内代理用完一条响应时，它之后没有任何字节。

<a id="delta22"></a>
## 三、两个事务的见证（DELTA22、DELTA23、F07）

`PairTwo.two_exchanges` 是一次联合执行。客户端先发 `HEAD`，收到响应后在同一条连接上发带两字节正文的 `POST`。代理为第一个事务建立上游连接，为第二个取用同一条。

| 时刻 | 状态 |
| --- | --- |
| `PairTwo.Between` | 第一个事务完成。上游连接打开、无事务；两侧的请求对象都已释放，连接保持 |
| `PairTwo.Again` | 第二个请求已登记在同一条上游连接上（通过 `NgxProxy.PReuse`），还没有写出 |
| `PairTwo.Both` | 两个事务都完成。这条连接上有两个请求、两条读完的响应；双方读到的方法依次是 `HEAD`、`POST` |

两个事务在三处不同：方法、请求有没有正文、响应有没有正文。

**正常的 `HEAD`（F07）。** 两侧从请求行读出的方法确实是 `HEAD`。源站的响应写明 `Content-Length: 5`，头部之后没有字节（`PairTwo.head_response`）。代理按 `HEAD` 的规则在头部末尾结束读取，把连接放回缓存，随后的 `POST` 在这条连接上正常完成，它的响应有五字节正文。

`PairTwo.two_fit` 说明三个时刻都在执行域内，并给出一般定理在这里的结论：两个方向的一致性、第一个事务已结算、两个事务分开、两条下游响应各自的因果链。

<a id="delta24"></a>
## 四、生命周期守恒（DELTA24、DELTA25）

**逻辑请求与上游尝试是两种东西。** 逻辑请求是客户端连接上第几个被读完整的请求；上游尝试是某条上游连接上第几次写出的请求。一个逻辑请求可以有零次、一次或多次尝试。

| 定理 | 结论 |
| --- | --- |
| `NgxProxyLife.request_conserved` | 代理读完整的每个请求，恰好处于一种状态：完成（给出了完整的最终响应）、进行中、放弃（连接已关闭，或响应被截断） |
| `ReuseAgree.origin_conserved` | 源站读完整的每个请求同样如此 |
| `NgxProxyLife.attempt_conserved` | 每次尝试恰好是已答复、进行中、已丢弃之一；一条连接上除最后一次之外都已答复 |
| `NgxProxyLife.completed_stays`、`NgxProxyLife.abandoned_stays`、`NgxProxyLife.answered_stays`、`NgxProxyLife.dropped_stays` | 终态不再改变 |
| `NgxProxyLife.answered_once` | 一个逻辑请求的所有尝试中，至多一次得到最终响应 |
| `ReuseAgree.response_conserved` | 源站给出的每条响应，对应的尝试在代理一侧恰好是上面三种之一 |

三种状态都由模型实际记录的字段定义，记录不会被删除：关闭、截断、重试都保留原来的尝试与响应。还没有读完整的请求不在计数内，由第六节描述。

**响应的各个阶段。** `ReuseAgree.stages` 在上游连接上给出四个位置，依次不增：

$$\text{代理已读}\le\text{已到达}\le\text{源站已写出}\le\text{源站已生成}。$$

“已转发”由下游响应的来源记录 `NgxProxy.p_src` 表示：`NgxProxyLife.passed_once` 说代理读到的每条最终响应恰好转发一次，`NgxProxyLife.source_whole` 说下游响应完整当且仅当上游响应已读到结尾。“已放弃”是尝试被丢弃或下游响应被截断。

“完成”说的是响应已完整生成，不表示客户端已经收到：模型没有客户端角色，写出后是否到达客户端不在其中。

<a id="delta26"></a>
## 五、连接复用（DELTA26）

设事务 $i$ 与 $m$ 在同一条上游连接上，$i<m$。`ReuseAgree.reuse_settled` 证明：只要 $m$ 已经在这条连接上，就有

- `ReuseAgree.Settled`：请求 $i$ 已全部写出；源站为请求 $i$ 给出了完整的最终响应，已全部写出，代理已从第一个字节读到最后一个；
- `ReuseAgree.Separated`：两个方向上，$m$ 的字节都从 $i$ 的字节之后开始；源站的响应 $m$ 不是给请求 $i$ 的。

复用的那一刻还能说得更多。`ReuseAgree.reuse_moment`：连接上没有未读的字节，也没有在途的字节，源站给出的响应与已有的请求一样多，之前的每个事务都已结算。`ReuseAgree.idle_quiet` 对任何打开而无事务的连接给出同样的结论。`ReuseAgree.settled_stays`：结算之后不再改变。

因此 NP11（取用时不检查新到的数据）在 nginx 接 nginx 中不会造成错位：不会有这样的数据。这是源站行为的结论，换一个源站要重新证明。

**具体缺口（DELTA-O20）。** 结算**不**包括源站已读完请求 $i$。源站可以在读完正文之前回答（NO1），代理读完响应并写完请求后就可以复用连接，这时源站可能还没有读到请求 $i$ 的末尾。这不影响边界：请求 $m$ 的起点由 `ReqAgree.request_agree` 与 `ReuseAgree.Separated` 保证。

<a id="delta27"></a>
## 六、部分读取与下游因果（DELTA27、DELTA28）

**读到一半的消息。** II-A 只比较读完的消息。现在：

| 定理 | 结论 |
| --- | --- |
| `PartRead.part_response` | 代理正在读响应 $n$ 时，已用的字节就是源站响应 $n$ 的前面一部分；代理算出的余下长度就是真正余下的长度 |
| `PartRead.part_request` | 源站正在读请求 $n$ 时，已用的字节就是代理请求 $n$ 的前面一部分，没有越过它的末尾 |
| `PartRead.part_handed` | 请求已交给处理函数、正文没有读完时，同样的结论，不需要另外的条件 |

`PartRead.part_request` 在头部还没有读完时需要条件 `PartRead.Goes_on`：源站没有拒绝这个请求，也没有按分块读。在域内这应当总是成立，但没有证明（DELTA-O21）。

**从客户端请求到客户端响应。** `PassOn.passed_on`：下游响应 $i$ 若来自上游响应 $m$，就有记录 `PassOn.Chain`，其中每一环都从各角色自己的状态读出：

1. 代理读完整的客户端请求；
2. 代理由它写出的上游请求 $m$；
3. 源站的请求 $m$，若已读完，与第 2 项相同；
4. 源站为它给出的响应 $m$；
5. 代理读到的响应 $m$，边界相同；
6. 写给客户端的响应：状态码、原因短语与正文都是第 4 项的，字段是第 4 项中没有隐藏的字段加上 nginx 自己写的（`PassOn.Relays`）；它回答的正是第 1 项。

响应没有写完时，已写出的是它的前面一部分。`PassOn.passed_same`：之后的步骤不会改变归属与内容。`PassOn.passed_apart`：两个客户端请求不会由同一条上游响应回答。

代理自己生成的响应单独记录，来源为空：`PassOn.own_made` 说它是完整的，状态码不小于 400，没有上游来源。

<a id="delta29"></a>
## 七、非正常终止与连接去向（DELTA29）

| 情形 | 模型步骤 | 尝试 | 逻辑请求 | 上游连接 |
| --- | --- | --- | --- | --- |
| 响应以连接关闭结束 | `NgxProxy.PEof` | 已答复 | 完成 | 关闭。nginx 源站不给出这种响应 |
| 响应读到一半，上游断开或出错 | `NgxProxy.PCut` | 丢弃 | 放弃：下游响应被截断，不再保持客户端连接 | 关闭 |
| 读到头部之前失败，不能重试 | `NgxProxy.PFail` | 丢弃 | 完成：代理自己的错误响应 | 关闭 |
| 缓存连接在读到头部之前失败，可以重试 | `NgxProxy.PRetry` | 丢弃，随后有新的尝试 | 进行中 | 旧连接关闭，另用一条 |
| 没有得到连接 | `NgxProxy.PNone` | 没有 | 完成：代理自己的错误响应 | 无 |
| 响应读完，但不能保持 | `NgxProxy.PClose` | 已答复 | 由下游响应决定 | 关闭 |
| 空闲连接被关闭 | `NgxProxy.PIdle` | 都已答复 | 不变 | 关闭 |
| 客户端连接关闭 | `NgxSide.NShut`，之后 `NgxProxy.PDrop`、`NgxProxy.PAbort` | 进行中的丢弃 | 未答复的为放弃 | 使用中的关闭，空闲的不受影响 |
| 源站关闭连接，请求没有读完 | 源站的 `NgxSide.NShut` | 由代理一侧的步骤决定 | 源站保留已读部分的记录 | 源站不再读写 |

每一行都包含在第四节的守恒定理中，因为那些定理对任意可达状态成立。关闭的连接不会再被使用：`NgxProxy.PReuse` 要求连接打开，没有步骤会重新打开它。

剩余的限制：

- 重试之后的尝试在另一条上游连接上，而端口只有一条连接能收到字节（DELTA-O9）。`NgxProxyLife` 的定理覆盖它，与源站的对应不覆盖；
- 源站先关闭、代理后写出的情形，模型允许代理继续写，网络也继续送达；源站不再读取。没有建模连接复位；
- 超时只表现为“随时可以关闭”，没有时刻。

## 八、三条一般定理

| 任务书的陈述 | 定理 | 条件 |
| --- | --- | --- |
| `Accepted = Completed ⊎ Active ⊎ Abandoned` | `NgxProxyLife.request_conserved`、`NgxProxyLife.attempt_conserved`、`ReuseAgree.origin_conserved` | 只需角色自己的执行 |
| `Reuse(c,i,j) ⇒ Settled(c,i) ∧ Separated(c,i,j)` | `ReuseAgree.reuse_settled` | `ReuseAgree.Domain`、函数合同 |
| 因果链 | `PassOn.passed_on` | 同上 |

<a id="delta30"></a>
## 九、总验收与交接（DELTA30）

| 分级要求（A） | 结论 |
| --- | --- |
| 多事务复用见证 | `PairTwo.two_exchanges`、`PairTwo.two_fit` |
| 生命周期守恒的一般定理 | 见第四节 |
| 事务隔离的一般定理 | `ReuseAgree.reuse_settled` |
| 下游因果的一般定理 | `PassOn.passed_on` |
| 公理 | 全部封闭，无 `Admitted` |

用户裁决 **A**。A 只表示在第一节的域内，两个函数模型的连续事务保持一致。

### 能否进入完整通信事实的提取

可以开始，限于 nginx 接 nginx 与本域。IV 提出的需求现状如下：

| 编号 | 需求 | 现状 |
| --- | --- | --- |
| R1 | 下游响应的一般对应 | `PassOn.passed_on`、`PassOn.passed_same`、`PassOn.passed_apart`、`PassOn.own_made` |
| R2、R3 | 响应与请求的部分读取 | `PartRead.part_response`、`PartRead.part_request`、`PartRead.part_handed`；余 DELTA-O21 |
| R4 | 复用时没有多余字节 | `ReuseAgree.reuse_moment`、`ReuseAgree.idle_quiet`、`ReuseAgree.done_clean` |
| R5 | 关闭时未完成的请求保留记录 | `NgxProxyLife.abandoned_stays`、`NgxProxyLife.dropped_stays`、`ReuseAgree.origin_conserved` |
| R6 | 区分逻辑请求与尝试 | `NgxProxyLife.request_conserved`、`NgxProxyLife.attempt_conserved`、`NgxProxyLife.answered_once` |
| R7 | 对前缀封闭的统一执行域 | `ReuseAgree.Domain`、`ReuseAgree.domain_front`、`ReuseAgree.domain_all` |

仍然缺少的：每个字节生成的时刻与定界决定的时刻；执行历史（而不只是状态）的提取；到 SD 2.0 观察的映射。这些属于 II-C 或 IV，本阶段没有开始。

### 源站模型的候选扩展

nginx 源站的语义由 DELTA 维护，IV 引用。IV 的 HAProxy 接 nginx 研究可能需要下面三项。它们都不在本阶段内，用户已全部批准：

1. 源站拒绝请求时的响应（400、414 等）：DELTA48；
2. 304 响应：DELTA49；
3. 处理函数之后对分块请求正文的控制（与 DELTA-O5 重叠）：DELTA-III-B。

<a id="delta-ii-b-open"></a>
### 没有覆盖的部分

本阶段关闭 DELTA-O17（按已证明的转发关系）；DELTA-O18 关闭，剩余条件转入 DELTA-O21；关闭DELTA-O15 中关于同一条连接的部分。DELTA-O7 仍然开放，但在 nginx 接 nginx 中不影响结论。新增：

| 编号 | 内容 |
| --- | --- |
| DELTA-O19 | 已由 [`delta-iii-a.md`](delta-iii-a.md#delta45) 关闭（`NgxProxy.PLeave`）。原内容：没有正文的响应之后若有多余字节，模型不允许保持连接，源码不检查。在本域内不会发生（`ReuseAgree.done_clean`） |
| DELTA-O20 | 已由 [`delta-iii-a.md`](delta-iii-a.md#delta46) 关闭：角色各自的结束状态分开定义（`RoleEnds`、`NgxEnds`）。原内容：事务结算时，源站可能还没有读完那个请求。“最终会读完”不成立，也不要求 |
| DELTA-O21 | 已由 [`delta-iii-a.md`](delta-iii-a.md#delta47) 关闭：`PartAll.part_every` 不需要这个条件。源站的解析器会不会拒绝，改登记为 DELTA-O31。原内容：源站在头部没有读完时不会拒绝代理的请求，这一点没有证明，是 `PartRead.part_request` 的条件 |
| DELTA-O22 | 重试后在另一条上游连接上的尝试，与源站的对应没有结论（受 DELTA-O9 限制）。联合执行中的对应见 [DELTA-D2-B](delta-d2-b.md)，已关闭（2027-01-01） |
| DELTA-O23 | 响应写给客户端之后是否到达、客户端如何读取，本阶段没有模型。**只在限定域内关闭**：IV-XV 在 `ClientRun.Domain_w` 内补上了协议客户端，见 [`iv-xv.md`](iv-xv.md)；域外仍开放 |

按裁决，O19、O20、O21 优先处理，归 DELTA-III-A，已关闭；O22 在建立多连接执行之后处理；O23 由 IV 主责，已由 IV-XV 在限定域内关闭。

`PassOn.Chain` 的第 3 环是条件式的：只有源站已经读完请求 $m$ 时，才说它与代理的请求相同。提前响应时，源站正在处理的请求由 `PartRead.part_handed` 描述，两者还没有合成一条因果事实，留给 DELTA36。
