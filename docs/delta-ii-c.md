# DELTA-II-C：完整通信事实提取

本阶段回答：对 nginx 代理接 nginx 源站的每一次执行，能否只从两个角色模型的状态，说出通信中发生了什么、何时发生、什么由什么引起，并把它交给 SD 2.0？

在 DELTA-II-B 的执行域内能。每个事实都从某一时刻的状态直接读出；执行延长时，已有的事实不变；事实之间的因果与先后由定理给出。到 SD 2.0 的映射已写好，并在一次两事务的执行上给出完整的非空结果。

**本阶段不证明安全。** DELTA 提供事实及其正确性；五条核心（`Core`）、行为有据（`Backed`）与没有失步（`Desync`）的证明由 IV 完成。结论是关于两个函数模型的，不是关于 C 程序的。没有运行过真实软件。代码在 `implementations/models/`，检查脚本仍是 `scripts/check-delta-i.sh`。

**自评：A，待用户验收。** 见[第九节](#delta40)。

## 一、范围

执行域仍是 `ReuseAgree.Domain`，函数合同与 [`delta-ii-b.md`](delta-ii-b.md) 相同，没有新的前提。本阶段没有修改角色模型；使用的是 [`delta-iii-a.md`](delta-iii-a.md) 扩展之后的模型，含 `NgxProxy.PLeave` 与 204、304。只有一类结论另需条件：请求头部没有读完时，关于已取用字节的结论（`PairFacts.got_is_put_req`、`PairFacts.lined_up`、`PairFacts.octet_moments`）要求 `PartRead.Goes_on`（见第八节，DELTA-O31）。

域的限制没有因为本阶段而减少，解除它们是 DELTA-III 的工作。

<a id="delta31"></a>
## 二、事实接口（DELTA31）

`CommFacts.cfact` 是冻结的接口，不提任何实现，也不提任何安全判定。一条线（`line`）是一条连接的一个方向，位置从这条线的开头数起。

| 事实 | 含义 |
| --- | --- |
| `Generated`、`Written`、`Delivered`、`Arrived` | 一条线上至少有这么多字节：写方已生成、已写到连接上、网络已送到、读方程序已收到 |
| `Consumed l p` | 位置 `p` 的字节被读方作为某条消息的一部分取用 |
| `Dropped l p` | 位置 `p` 的字节已被读方移走，但不属于任何消息 |
| `Put l i a z g fin` | 写方把第 `i` 条消息放在 `a` 到 `z`；`g` 是还在写、已完整、已放弃；`fin` 表示最终消息 |
| `Got l i a z g fin` | 读方为第 `i` 条消息取用了 `a` 到 `z`；`g` 含义相同 |
| `Decided l i a z` | 读方认定第 `i` 条消息在 `z` 结束。这是定界决定，不表示已经读到那里 |
| `Answer c i j` | 连接 `c` 的服务器给出第 `i` 条响应时，正处理请求 `j` |
| `Paired c i j` | 连接 `c` 的客户端把第 `i` 条响应当作请求 `j` 的答复 |
| `Behalf k j n` | 上游连接 `k` 的请求 `j` 由客户端请求 `n` 生成 |
| `Source i k m`、`SelfMade i` | 下游第 `i` 条响应由上游响应 `m` 生成，或由代理自己生成 |
| `Shuts l` | 这个方向的写方已关闭 |

写方与读方的编号各自独立，二者是否指同一条消息由定理说明，不在接口里假定。

`PairFacts.says` 从联合状态读出这些事实，`PairFacts.says_dec` 说明每一条都可以判定。

**取用与丢弃分开（DELTA-F10）。** `Consumed` 只由消息的区间定义（`PairFacts.in_msg_is`）：字节在某条 `Got` 的起点与终点之间才算。缓冲区位置 `u_used` 的增长本身不产生取用事实。`PairFacts.away_split`：代理从上游连接移走的每个字节，恰好是取用与丢弃之一，对任意状态成立。源站与代理在滞留关闭时读掉的字节（`NgxSide.Lost`，DELTA-O11）同样以 `Dropped` 给出；它们位于 `Arrived` 所计的字节之后。

这两种事实与 [`delta-iii-a.md`](delta-iii-a.md) 的字节分类是同一回事（`joint/PairOctets.v`）：

- `consumed_read`、`dropped_is`：代理的任意执行中，上游连接上的 `Consumed`、`Dropped` 等同于 `NgxProxyOctets.OctetRead`、`OctetDropped`；
- `side_lost`：服务器一侧的 `Dropped` 等同于 `NgxOctets.SideDropped`；
- `away_stays`：上游连接上，取用与丢弃一旦成立就一直成立；
- `none_lost`、`away_consumed`：执行域内，代理没有丢弃响应的任何字节，它移走的每个字节都属于某条响应。

因此 DELTA-F10 在事实层已经完成。`none_lost` 只对执行域中的源站成立：源站在没有请求时也写响应的话，`PLeave` 会丢弃字节，事实层会如实给出 `Dropped`。

<a id="delta32"></a>
## 三、执行历史与保持（DELTA32、DELTA38）

状态只说明现在，事实还需要时刻。`Hist.jo_hist` 把一次执行写成各时刻的状态 `h 0`、…、`h M`。

| 定理 | 结论 |
| --- | --- |
| `Hist.run_hist`、`Hist.hist_run` | 可达状态恰好是某个历史的最后一个状态，没有增减执行 |
| `Hist.hist_proxy`、`Hist.hist_origin` | 联合历史投影到每个角色，每一步是这个角色的一步或不动 |
| `Hist.since_some`、`Hist.since_one`、`Hist.since_same` | 出现过的事实有唯一的首次时刻，历史延长后不变 |
| `PairFacts.says_grows`、`PairFacts.lasting_along` | `CommFacts.Lasting` 所列的事实一旦成立就一直成立 |
| `PairFacts.fact_kept` | 任何曾经成立的事实，在更长的历史中仍然曾经成立 |

下面几种事实没有列为持久：定界决定、没有写完或读完的消息，以及取用与丢弃（取用与丢弃在上游连接上的保持另由 `PairOctets.away_stays` 给出）。对它们使用“曾经成立”与首次时刻，见 `Hist.Known`、`Hist.Since`。

<a id="delta34"></a>
## 四、字节与定界的时刻（DELTA34、DELTA35）

对代理与源站之间的连接，两个方向：

| 定理 | 结论 |
| --- | --- |
| `PairFacts.sent_up`、`PairFacts.lined_up` | 任意时刻，已移走 ≤ 已到达 ≤ 已送到 ≤ 已写出 ≤ 已生成 |
| `PairFacts.octet_moments` | 一个被取用的字节，五个首次时刻都存在，并且依次不减 |
| `PairFacts.got_is_put_req`、`PairFacts.got_is_put_resp` | 读方取用的区间是写方同序号消息的前面一部分；读完时边界相同 |
| `PairFacts.decided_right` | 读方一旦作出定界决定，就与写方的边界相同 |
| `PairFacts.resp_decided_by_head`、`PairFacts.req_decided_by_hand` | 决定由哪一步作出：响应是读出头部的那一步，请求是交给处理函数的那一步 |
| `PairFacts.decided_moment` | 决定不晚于读完，两个时刻分开记录，途中的决定从不改变 |

**定界决定早于读完。** 响应的 `Content-Length` 读出后，结尾就已确定，正文可以很久以后才到。两者混为一个时刻会丢失提前响应与截断的信息。

<a id="delta33"></a>
## 五、消息身份与因果（DELTA33、DELTA36）

| 定理 | 结论 |
| --- | --- |
| `PairCause.start_one`、`PairCause.spans_apart` | 一条线上的消息由序号确定：起点始终不变，不同消息没有公共字节 |
| `PairCause.gave_cause` | 源站只要给出了响应 `m`，它就正处理请求 `m`，已对这个请求作出正确的定界决定，请求由客户端请求 `n` 生成，而 `n` 已被代理读完 |
| `PairCause.passed_cause`、`PairCause.own_cause`、`PairCause.all_caused` | 下游每条最终响应，或者有完整的因果链，或者由代理自己生成，没有遗漏 |
| `PairCause.cause_moments` | 链上各环的首次时刻依次不减：读完客户端请求、生成上游请求、源站的定界决定、源站的响应、代理的配对、下游响应 |
| `PairCause.body_read`、`PairCause.body_consumed` | 下游响应中的正文字节，代理已经作为源站那条响应的一部分取用，不只是移过了缓冲区位置 |
| `PairCause.answer_there`、`PairCause.gave_got`、`PairCause.passed_got` | 最终响应所回答的请求确实存在于给出它的服务器：已经读完，或处理函数正持有它；经过上游连接的，还有具体位置 |
| `PairCause.request_fate` | 代理读完的请求在每个时刻恰好是完成、进行中、放弃之一；完成与放弃是终态，不再改变 |

**提前响应的因果链已经补全。** DELTA-II-B 的 `PassOn.Chain` 第 3 环是条件式的：源站读完了请求，才说两侧相同。`PairCause.gave_cause` 没有这个条件：源站在正文没有读完、甚至永远不会读完时给出响应，它的定界决定也已经作出并且正确，已取用的部分是代理那条请求的前面一部分。这一条不需要 `PartRead.Goes_on`，因为此时请求已交给处理函数。

它不表示源站最终会读完请求，这一点按 DELTA-O20 的裁决不作要求。

**实例存在性（DELTA-F09）。** 事实层只从实际的记录取得请求实例：`Got`、`Put`、`Behalf` 各来自一条记录，不会为尚未出现的编号给出事实；`PairCause.request_fate` 以请求已读完为前提；`Answer` 中的请求编号由上表最后一行说明实例存在。代理写出一个请求，不会推出源站已有这个实例：前者是 `Put`，后者是 `Got`，两者的对应由 `PairFacts.got_is_put_req` 从读方出发给出。`NgxEnds` 中按编号分类的定义由 DELTA-III 整改，本阶段没有使用。

<a id="delta37"></a>
## 六、中止、截断与关闭（DELTA37）

| 定理 | 结论 |
| --- | --- |
| `PairStop.shut_quiet`、`PairStop.shut_for_ever` | 一方关闭之后，这个方向不再有新的生成、写出或消息 |
| `PairStop.broken_stays` | 关闭时没有写完的消息，永远没有写完 |
| `PairStop.whole_was_written` | 读方当作完整的消息，在写方那里也完整，并且每个字节都已写出 |
| `PairStop.broken_never_whole`、`PairStop.part_never_whole` | 没有写完的消息，读方在任何时刻都不会当作完整；放弃读取的响应以后也不会变成读完 |
| `PairStop.given_up_from` | 下游响应被截断时，它来自一条代理没有读完的上游响应，那条上游连接已由代理关闭 |
| `PairStop.own_whole` | 代理自己生成的响应总是完整生成的 |

模型不说明关闭的原因：超时、出错与主动关闭都表现为同一个步骤。客户端一侧何时关闭也没有模型。

<a id="delta39"></a>
## 七、SD 2.0 映射（DELTA39）

只有 `joint/PairSD.v` 与见证 `joint/PairSDWit.v` 引用 SD 2.0。其他证明不依赖它们，检查脚本确认这一点。

- `PairSD.Said` 给出 `TRCommon.fact`，`PairSD.Did` 给出 `TRDesync.deed`，两者各自从 `cfact` 取得，不互相引用；
- `PairSD.Took_D`、`PairSD.Unsent_D` 给出字节级的取用与“没有来源的字节”；
- 写方的声明不超过已写出的部分。已写完的为 `Whole`，还在继续的为 `Part`，放弃的、或关闭前没有写完的为 `Broken`；
- 交换的名字 `PairSD.xid` 由连接与请求序号组成，不同的交换名字不同（`PairSD.xid_one`）。

| 定理 | 结论 |
| --- | --- |
| `PairSD.facts_d_kept`、`PairSD.deeds_d_kept` | 历史延长时，已有的事实与行为都保留 |
| `PairSD.none_unsent` | 代理与源站之间，读方没有收到过写方没有生成的字节 |
| `PairSD.exchange_told` | 任何完整通过的交换，每一环都出现在事实与行为之中 |
| `PairSDWit.two_told`、`PairSDWit.two_units` | 在 `HEAD` 之后接 `POST` 的执行上，两个交换的声明、归属、转发、结束与字节取用全部非空，位置具体给出 |

`Decided` 没有映射成 SD 2.0 的声明：SD 2.0 没有表示“已决定、未读到”的事实。它保留在 `cfact` 中，需要时由 IV 直接使用。

模型没有离开 HTTP 的步骤（101 与 `CONNECT` 隧道在模型之外），所以每条最终响应的 `Exits` 都是“没有离开”。这是模型范围，不是已证明的默认配置性质。

## 八、没有覆盖的部分

没有新的登记项。与事实提取直接有关的：

| 内容 | 编号 |
| --- | --- |
| 客户端自己的消息边界没有模型：只有代理读到的客户端请求，没有客户端“写了哪几条”的事实，`Asked` 也没有下游连接的一份 | DELTA-O23 |
| 客户端如何读取响应没有模型：下游响应没有 `Got`、`Paired`、`Used` | DELTA-O23 |
| 请求头部没有读完时，已取用的字节与代理的请求相符，这里仍以 `PartRead.Goes_on` 为条件。`PartAll.part_every` 已去掉部分读取本身的这个条件，事实层还没有改用它 | DELTA-O21 已关闭；余下的是源站会不会拒绝，DELTA-O31 |
| 第二条及以后的上游连接上，源站一侧没有事实，`PairFacts.says` 对它们只给出代理一侧 | DELTA-O9、DELTA-O22 |
| 正在进行的事实不持久，要用首次时刻或“曾经成立” | 接口的性质，不是缺口 |

因此本阶段的映射对**上游连接**是双方的，对**下游连接**只有代理一方。对下游连接的失步判断，要先由 IV 或 HF-X 补上客户端。

<a id="delta40"></a>
## 九、验收与 IV 交接（DELTA40）

| 任务 | 结论 |
| --- | --- |
| DELTA31 | `CommFacts.cfact`、`PairFacts.says`、`PairFacts.away_split` |
| DELTA32 | `Hist.run_hist`、`Hist.hist_run` 与两个投影 |
| DELTA33 | `PairCause.start_one`、`PairCause.spans_apart`、`PairCause.request_fate` |
| DELTA34 | `PairFacts.octet_moments` |
| DELTA35 | `PairFacts.decided_moment`、`PairFacts.decided_right` |
| DELTA36 | `PairCause.gave_cause`、`PairCause.passed_cause`、`PairCause.cause_moments` |
| DELTA37 | `PairStop.shut_for_ever`、`PairStop.broken_never_whole`、`PairStop.given_up_from` |
| DELTA38 | `PairFacts.lasting_along`、`PairFacts.fact_kept`、`PairSD.facts_d_kept` |
| DELTA39 | `PairSD.exchange_told`、`PairSDWit.two_told` |
| DELTA-F09 | `PairCause.answer_there`、`PairCause.gave_got`、`PairCause.passed_got` |
| DELTA-F10 | `PairFacts.away_split`、`PairOctets.dropped_is`、`PairOctets.none_lost` |
| 公理 | 全部封闭，无 `Admitted` |

### 交给 IV 的接口

IV 从 `PairSD.Facts_D`、`PairSD.Deeds_D` 出发。证明各项义务时可直接使用：

| SD 2.0 的条款 | DELTA 提供的依据 | IV 还需补充 |
| --- | --- | --- |
| `k_line` | 上游：`PairFacts.got_is_put_req`、`PairFacts.got_is_put_resp`、`PairCause.start_one`、`PairCause.spans_apart`、`PairStop.broken_never_whole` | 声明之间的逐对比较；下游的客户端声明 |
| `k_answer` | `PairCause.gave_cause`、`PairCause.passed_cause` | 下游的客户端请求名 |
| `k_cross` | `PairCause.passed_cause`、`PairCause.all_caused`；`PassOn.passed_apart` | 无已知缺口 |
| `k_stray` | 映射不产生 `Stray`；`PairSD.none_unsent`；代理在上游连接上没有丢弃字节：`PairOctets.none_lost` | 执行域之外 `Dropped` 可以成立，映射到时要增加规则 |
| `k_out` | 映射只产生“没有离开” | 101 与隧道进入模型后要重做 |
| `Backed` 的各项 | `PairSD.Did` 的每条规则，在 `PairSD.Said` 中都有取自相同事实的规则；`Got` 总伴有 `Paired`、`Put` 总伴有 `Answer`，由 `PairFacts.says` 的定义直接得到 | 逐项证明，DELTA 没有证明这一项 |

使用上的约定：`cfact`、`PairFacts.says`、`PairSD.Said`、`PairSD.Did` 的含义冻结。IV 若发现缺少某种事实，由 DELTA 增加构造子，不在 IV 另写一份。DELTA-III 继续扩大模型时，由 DELTA 重新证明本阶段的定理，陈述不变或只放宽条件；DELTA-III-A 的扩大已经接入。
