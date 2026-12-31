# DELTA-II-C：已建模角色与执行域内的通信事实提取

本阶段回答：对 nginx 代理接 nginx 源站的每一次执行，能否只从两个角色模型的状态，说出通信中发生了什么、何时发生、什么由什么引起，并把它交给 SD 2.0？

在 DELTA-II-B 的执行域内能。每个事实都从某一时刻的状态直接读出；执行延长时，已有的事实不变；事实之间的因果与先后由定理给出。到 SD 2.0 的映射已写好，并在一次两事务的执行上给出完整的非空结果。

**本阶段不证明安全。** DELTA 提供事实及其正确性；五条核心（`Core`）、行为有据（`Backed`）与没有失步（`Desync`）的证明由 IV 完成。结论是关于两个函数模型的，不是关于 C 程序的。没有运行过真实软件。代码在 `implementations/models/`，检查脚本仍是 `scripts/check-delta-i.sh`。

**用户裁决：A，DELTA-II 阶段性闭合。** 裁决关闭 DELTA-F10，关闭 DELTA-F09 中属于本阶段的部分，批准向 IV 交接，并新增 DELTA-F13 至 F15；整改见[第十节](#f13)。复核后，F13、F15 与 F14 的 DELTA 部分关闭，**DELTA-II 正式闭合**；通信事实到 SD 2.0 的覆盖移交 IV，已由 IV-XV 完成。验收见[第九节](#delta40)。

本报告说的“提取”只指已经建模的两个角色在 `ReuseAgree.Domain` 内的执行，不指默认配置下的全部行为。逐项的覆盖见[第十节的行为覆盖表](#f15)。

## 一、范围

执行域仍是 `ReuseAgree.Domain`，函数合同与 [`delta-ii-b.md`](delta-ii-b.md) 相同，没有新的前提。本阶段没有修改角色模型；使用的是 [`delta-iii-a.md`](delta-iii-a.md) 扩展之后的模型，含 `NgxProxy.PLeave` 与 204、304。关于已取用字节的结论（`PairFacts.got_is_put_req`、`PairFacts.lined_up`、`PairFacts.octet_moments`）同样只以执行域为前提；原先另加的条件已按 DELTA-F13 去掉。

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
| `Quit l i` | 读方不会再继续读第 `i` 条消息，而它没有读完：拒绝了它，或者正在关闭（DELTA-F14 新增） |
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

下面几种事实没有列为持久：定界决定、`Quit`、没有写完或读完的消息，以及取用与丢弃（取用与丢弃在上游连接上的保持另由 `PairOctets.away_stays` 给出）。对它们使用“曾经成立”与首次时刻，见 `Hist.Known`、`Hist.Since`。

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

**提前响应的因果链已经补全。** DELTA-II-B 的 `PassOn.Chain` 第 3 环是条件式的：源站读完了请求，才说两侧相同。`PairCause.gave_cause` 没有这个条件：源站在正文没有读完、甚至永远不会读完时给出响应，它的定界决定也已经作出并且正确，已取用的部分是代理那条请求的前面一部分。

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

只有 `joint/PairSD.v` 与见证 `joint/PairSDWit.v` 引用 SD 2.0（DELTA-III-C2 起，规则在 `joint/BodySD.v` 中，`PairSD` 使用它）。其他证明不依赖它们，检查脚本确认这一点。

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
| 客户端自己的消息边界没有模型：只有代理读到的客户端请求，没有客户端“写了哪几条”的事实，`Asked` 也没有下游连接的一份 | DELTA-O23，限定域内已由 IV-XV 补上，见下 |
| 客户端如何读取响应没有模型：下游响应没有 `Got`、`Paired`、`Used` | 同上 |
| 源站拒绝或中断一条请求的那一步里，解析器看过多远没有记录 | 模型状态没有保留，见第十节 |
| 源站会不会拒绝代理写出的合法请求 | DELTA-O31，与上一行无关 |
| 第二条及以后的上游连接上，源站一侧没有事实，`PairFacts.says` 对它们只给出代理一侧 | DELTA-O9、DELTA-O22 |
| 正在进行的事实不持久，要用首次时刻或“曾经成立” | 接口的性质，不是缺口 |

因此本阶段的映射对**上游连接**是双方的，对**下游连接**只有代理一方。对下游连接的失步判断需要客户端，本阶段没有。

**DELTA-O23 只在限定域内关闭。** IV-XV（[`iv-xv.md`](iv-xv.md)）在 `implementations/pair/` 中加入了独立的 HF 协议客户端，由它自己的执行得到下游的消息边界、响应读取与归属，并证明整条链路没有 SD 2.0 的失步（`WholeSafe.whole_safe`）。这个域是 `ClientRun.Domain_w`：现在就是 `ReuseAgree.Domain`。IV-XV 冻结时它还带有客户端发出的字节数上限，组合的步骤还以代理的正文计数不溢出为条件，两者都已消除（DELTA-O13-C、IV-O600）。域外的客户端行为仍没有模型，例如不合协议的客户端、多条客户端连接（DELTA-O35）；具体浏览器或客户端库的默认行为也没有。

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
| DELTA-F13 | `PairFacts.octet_moments`、`PairAll.stop_seen`、`PairAll.stop_facts` |
| DELTA-F14（DELTA 部分） | `PairAll.nothing_silent` 等，见第十节 |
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

使用上的约定：`cfact`、`PairFacts.says`、`PairSD.Said`、`PairSD.Did` 的现有含义冻结，只通过新增构造子和保守扩展适配后续行为。IV 若发现缺少某种事实，由 DELTA 增加构造子，不在 IV 另写一份。DELTA-III 继续扩大模型时，由 DELTA 重新证明本阶段的定理，陈述不变或只放宽条件。DELTA-III-A 的扩大只接入了一部分，见[行为覆盖表](#f15)。

<a id="f13"></a>
## 十、验收后的整改（DELTA-F13 至 F15）

### DELTA-F13：读取事实不再以“源站继续读”为前提

`Reads_on` 已删除。`PairFacts.got_is_put_req`、`PairFacts.lined_up`、`PairFacts.consumed_arrived`、`PairFacts.octet_moments` 只以执行域为前提，源站已经拒绝或中断请求时同样成立。

- `PairFacts.half_on`：状态里还有未读完请求的位置，就说明这条请求没有中断。所以一条未读完的 `Got` 本身已经带有原来的条件，可以直接用 `PartAll.part_now`。
- `PairAll.stop_seen`：最后一个状态里请求已中断时，历史中有一个中断之前的最后时刻，此后一直中断。此后源站没有再收下字节，也没有再读完请求。
- `PairAll.stop_facts`：中断之前取用的区间是历史中曾经成立的事实，它是代理那条请求的前面一部分；取用任何字节的首次时刻都不晚于中断之前的那个时刻。

**缺少的历史事实只有一种。** 中断之后，状态不再保留解析位置，所以最后一个状态里没有这条请求的 `Got`，使用者要看历史（`Hist.Known`），不能只看最后一个状态。拒绝发生的那一步里，解析器又看过多少字节，模型没有记录；这些字节不算作取用。按裁决，这一点归入 DELTA-III-B 的拒绝生命周期，不重新打开 DELTA-F13 与 DELTA-O21。

这与 DELTA-O31 是两个问题。O31 问源站会不会拒绝；这里说明拒绝发生之后，此前读取的字节仍能解释。

### DELTA-F14：实现的通信行为都有事实（DELTA 的部分）

`joint/PairAll.v` 从角色的状态出发，证明每条记录、每个字节都有对应的 `cfact`。它不提 SD 2.0。

| 行为 | 定理 |
| --- | --- |
| 已生成的每个字节都属于一条 `Put`：下游响应、上游响应、每条上游连接的请求 | `PairAll.put_there` |
| 源站取用位置之前的每个字节都属于一条 `Got`；代理从上游移走的字节见 `PairOctets.away_consumed` | `PairAll.taken_there` |
| 读完的请求；部分读取的请求；不会再读完的请求（`Quit`） | `PairAll.requests_told`、`PairAll.at_hand` |
| 完整、未写完、已放弃的响应，它回答哪个请求；下游最终响应的来源，或由代理自己生成 | `PairAll.responses_told` |
| 每次上游尝试，不论请求是否写完；写到哪里由 `Written` 给出 | `PairAll.attempts_told` |
| 读完、未读完、已放弃的上游响应，它属于哪个请求 | `PairAll.readings_told` |
| 一步之后没有新的事实，下面所列的状态分量就没有变化 | `PairAll.nothing_silent` |
| `Quit` 之后，这条消息永远不会被当作读完 | `PairAll.quit_never_whole` |

**`PairAll.nothing_silent` 的范围。** 它列出的分量是：两侧收到的字节、已写出的字节、读完的请求、响应的条数与总长度，下游响应的来源，每条上游连接上的请求、写出、收到、读取的条数与关闭。没有新事实时，这些分量都不变。它没有证明每个实现动作的全部语义效果都被完整记录；各类记录与事实的对应由表中其他定理逐项给出。

有两个例外，裁决如下：

| 例外 | 裁决 |
| --- | --- |
| 已打开、尚未使用的连接没有事实 | 接受；连接池建模时重新核对 |
| HTTP/0.9 形式的请求没有 `Got`（`NgxEnds.Nine`） | 保留在 DELTA-O34，由 DELTA-III-B 处理 |

**移交 IV 的部分。** `cfact` 到 SD 2.0 观察的覆盖，包括 `Quit` 怎样进入覆盖证明，以及哪些事实有依据地不产生 SD 行为。这一部分已由 IV-XV 完成，DELTA-F14 全部关闭，见 [`iv-xv.md`](iv-xv.md)。

`cfact` 到 `PairSD.Said`、`PairSD.Did` 没有遗漏的一般定理、`Backed` 与核心由 IV 证明。

<a id="f15"></a>
### DELTA-F15：行为覆盖表

| 行为 | 在模型中 | 在 II-C 的事实中 |
| --- | --- | --- |
| 以 `Content-Length` 定界或没有正文的请求 | 是 | 已接入 |
| 以 `Content-Length` 定界的响应，`HEAD` 的响应 | 是 | 已接入 |
| 204、304 | 是 | 已接入 |
| 提前响应 | 是 | 已接入 |
| `PLeave`：没有正文的响应之后留下连接、清空缓冲区 | 是 | 已接入；执行域内没有实际丢弃（`PairOctets.none_lost`） |
| 同一上游连接上的多个事务 | 是 | 已接入 |
| 部分读取、中断的转发、放弃的响应、代理自己的错误响应 | 是 | 已接入（`joint/PairAll.v`） |
| 源站中断读取 | 是 | 已接入，用 `Quit`；拒绝那一步看过的字节没有记录 |
| 源站拒绝之后的错误响应 | 只在 `NgxRefuse` 的扩展源站中 | **没有接入**：II-C 的联合执行用 `sized_origin`，不含这一步。DELTA-O32 |
| 代理拒绝客户端请求时的错误响应 | 否 | 没有。DELTA-O34 |
| HTTP/0.9 形式的请求 | 只有源站一侧的拒绝模型含它的响应 | **没有完整映射**：这样的请求没有 `Got`。DELTA-O34 |
| 分块的请求正文与响应正文 | 否 | 没有。请求正文的模型见 [`delta-iii-c.md`](delta-iii-c.md)，事实见 [`delta-iii-c2.md`](delta-iii-c2.md)；响应正文为 DELTA-O16 |
| 1xx 响应 | 服务器一侧只有 100，代理能读 103 | 代理给客户端的 100 有事实；上游连接上，执行域内的响应都是最终响应。DELTA-O16 |
| 第二条及以后的上游连接 | 代理一侧 | **只有代理一侧的事实**。DELTA-O9、DELTA-O22 |
| 多条客户端连接、跨连接的连接池 | 否 | 没有。DELTA-O35 |
| 客户端自己的消息边界与响应读取 | 否 | II-C 没有；IV-XV 在限定域内用协议客户端补上（DELTA-O23 限定域内关闭，见第八节） |
| 101、`CONNECT` 隧道 | 否 | 没有；映射中的“没有离开”只是模型范围 |
