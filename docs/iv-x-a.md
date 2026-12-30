# IV-X-A：请求转发记录与 `FwdC` 的对应（IV501–IV530）

> 在写明的执行域与可信前提下，HAProxy 函数模型的一次执行，自身就记下了哪个客户端请求成为后端连接上的第几个消息。用这份记录作 SD-II 的 `fq`，以“代理的对应关系” `FwdCorr` 作 `fwdok`，`RHop2.FwdC` 的前三项对**任意有限个**请求成立，已附着而没有发送、只发送了一部分、发送了而没有被读取的请求都在内。证明不使用任何服务器的执行。第四项（响应的转发）没有涉及。流的调度规则（IV-O390）仍是前提，其中两条规则是前三项中两项的实现依据，见 [IV529](#iv529)。

新文件都在 `implementations/lifecycle/`：`HapFwdRec.v`（A1）、`HapFwdObs.v`（A2）、`HapFwdC.v`（A3）、`HapFwdRules.v`（IV-O390 的责任）、`HapFwdHops.v`（与 nginx 的同一次执行、见证）。没有修改 HF、HS、SD-II 或 IV-IX-FINAL 的任何定义与陈述，没有新增可信前提。

**这不是** HAProxy 的 C 代码满足 `FwdC` 的证明，不是 `HCC2` 成立的证明，也不涉及多客户端连接池、重试、响应与真实部署。

## 验收问题

1. **消除了哪些尚未证明的假设？** `FwdC` 的前三项不再需要作为关于 HAProxy 的假设给出，由 `HapFwdRec.Bound` 推出（`HapFwdC.req_fwdc`）。`Known2` 中关于两个写方的部分也由定理给出（`HapFwdC.known_rest`）。IV-O390 没有消除。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 与 IV-VIII-C 的 HAProxy 一侧相同：IV-O380 到 IV-O385、IV-O387、IV-O388、IV-O390 与 IV-VII-C 的读取前提。主定理不使用 IV-O389（传输）与 nginx 的任何前提；只有 `HapFwdHops.hops_fwdc` 使用。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 没有新增的协议义务。`FwdC` 是 SD-II 对中间节点自身记录的一致性要求，不是 RFC 条文。它所用的单个请求的对应关系（方法、目标、正文与端到端字段不变，RFC 9110 §7.7、§7.6.1 的一部分）已在 IV-VIII、IV-IX 证明，本轮把它们放到有序号的转发记录上。

<a id="iv530"></a>
## IV530：六个关口问题

| 问题 | 回答 |
| --- | --- |
| 1. `fq` 能否完全由 HAProxy 自身的执行记录构造？ | 能。`HapFwdRec.fwds` 是 `x_who` 的函数，只有 `XTake` 会增加它，在消息的任何字节写出之前就已确定。`x_who` 是模型中的记录，它与 C 代码中流和连接的指针相符属于 IV-O387、IV-O390 |
| 2. `FwdC` 的前三项在哪个范围内成立？ | 一条客户端连接、一条后端连接，[执行域](#premises)与 IV-VIII-C 的 HAProxy 一侧相同；`fwdok` 取 `FwdCorr`；`fq` 与上游写方记录在同一个数 `j` 处截取，`j` 可以是不大于已附着数的任何数 |
| 3. 是否适用于任意有限个请求？ | 是。没有“两个请求”的限制，两个只出现在与 nginx 的执行对接时（IV527） |
| 4. 未完成的请求是否与 SD-II 的写方记录定义兼容？ | 兼容。写方记录中的区间是整段预定文本的位置，SD-II 的 `CompatRI` 允许读方的部分读取停在区间之内。条件是两份记录一起截取，见 [IV518](#iv518) |
| 5. `fwdok` 的三个候选分别需要哪些条件？ | 相等要求转发的每个请求的`kept` 选出的字段名本来就是小写，并且没有别的改写；`FwdReq` 在 `Via` 中没有该代理时从不成立；`FwdCorr` 无需附加条件，见 [IV528](#iv528) |
| 6. 哪些可以直接交给 SD-II，哪些仍依赖 IV-O390 等前提？ | 见 [IV529](#iv529) 与 [移交](#handover) |

**三部分已经连接成功。** `HapFwdC.fwdc_iff`：在这样的观察上，`FwdC FwdCorr` 恰好等价于它的第四项，即响应的转发关系。

## IV501、IV502：引用的版本与编号

| 对象 | 版本 |
| --- | --- |
| `RHop2.FwdC`、`RHop2.HCC2`、`RHop2.Known2`、`RHccI.iobs` | SD-II-R-II，`theories/RHop2.v` 与 `theories/RHccI.v`（提交 `fb72fbb`），见 [`sd-ii-r-v2.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/sd-ii-r-v2.md) |
| `HapToNgxFinal.request_direction`、`HapToNgx.Hops` | IV-IX-FINAL，见 [`iv-ix-final.md`](iv-ix-final.md) |

| SD-II 的编号 | 本线的对象 |
| --- | --- |
| 客户端请求 `(c, i)` | 客户端连接 `c` 上第 `i` 个读完的请求，即 `HapOrigin.ends` 的第 `i` 项，从 0 开始。`c` 是参数，因为执行域只有一条客户端连接 |
| 上游请求 `k` | 后端连接上第 `k` 个附着的消息，即 `b_log` 的第 `k` 项 |
| `fq` 中的 `((c, i), k)` | `x_who` 的第 `k` 项是 `i` |

编号只由事件的次序决定，不由内容决定。

## A1：转发记录（IV503–IV510）

`HapFwdRec.fwds c s` 列出 `((c, n), k)`，其中 `n` 是 `x_who s` 的第 `k` 项。

| 任务 | 定理 | 内容 |
| --- | --- | --- |
| IV503、IV504 | `HapFwdRec.fwds_step`、`HapFwdRec.fwds_more` | 附着使记录恰好增加一项，同时没有任何字节进入缓冲区或被发送；其他步骤不改变记录；记录只增不减。所以服务器后来读到什么不能影响它 |
| IV505 | `HapFwdRec.fwds_log` | 记录的项数等于附着的消息数，次序相同 |
| IV506 | `HapFwdRec.fwds_from`、`HapFwdRec.fwds_decided`、`HapFwdRec.fwds_source` | 每个附着的消息都有一项；这个消息是 D 对该序号的记录的决定，并来自客户端写出的该序号的请求 |
| IV507 | `HapFwdRec.fwds_one` | 每个上游请求只有一个来源 |
| IV508 | `HapFwdRec.fwds_once`、`HapFwdRec.fwds_order` | 不重复，次序相同。这两条另行交给 SD-II，不是 `FwdC` 的内容 |
| IV509 | `HapFwdRec.fates` | 每个读完的请求恰好处于四种状态之一：附着在这条连接上；流仍未结束；D 没有交出；D 交出了但去了别处。后三种都不在记录中 |
| IV510 | `HapFwdHops.twins` | 两个内容相同的 POST，两个相同的消息，记录是 `((0,0),0)` 与 `((0,1),1)` |

**独立性。** `HapFwdRec.v` 与 `HapFwdObs.v` 不加载 nginx 的任何文件，也不加载 SD-II；`scripts/check-iv-life.sh` 检查这一点。脚本还检查传递依赖（IV-F137）：主定理与两份记录的定义、陈述和证明所引用的全部常量中，没有一个来自 nginx 的模型、桥接文件或两跳的组合文件；A1 与 A2 的结果也不引用 SD-II 的定义。这里说的是**引用**，不是**加载**：`HapOrigin` 所在的文件经由共用的接口仍会加载 nginx 的一些文件。

**两种独立性（IV-F132）。** `fq` 独立于 nginx 的读取结果。它与上游请求的值**不是**互相独立的两份证据：`HapFwdObs.val` 也用 `x_who` 中的序号找到 HAProxy 的读取记录，再由 `fwd_request` 算出值。序号与值共享同一个来源编号。值与实际文本的联系由 `HapFwdObs.up_text` 给出：消息自己的文本按严格语法读出的正是这个值。

## A2：写方观察（IV511–IV520）

<a id="iv511"></a>
**IV511：`iobs` 的字段。** `iw` 是写方写出的消息（区间与值），`ir`、`ip` 是读方完成的读取与未完成的一次读取，`ig` 是读方写的响应，`ic` 是写方取得的响应。前三项与请求有关，后两项只与响应有关。`FwdC` 只读取 `iw`、`fq` 与 `fr`。

**IV512–IV515：两份写方记录。**

- `HapFwdObs.client_w`：客户端的请求，区间是 `ser q` 在客户端字节中的位置（`HapFwdObs.client_text`、`HapFwdObs.client_seq`）。
- `HapFwdObs.up_w`：每个附着的消息一项。区间是它的文本在全部文本中的位置；值是 `HapFwdObs.val`，由 HAProxy 自己的第 `n` 个记录算出，不用客户端的请求列表，也不用服务器。`HapFwdObs.up_text` 证明这个值就是严格语法从该区间的字节读出的请求，后面跟着什么都不影响。区间有序、不相交、不为空（`HapFwdObs.up_seq`）。

**IV516、IV517：什么算一个上游写方请求。** 从附着到被读取有五个事件，得到的数目依次不增：

| 事件 | 数目 | 是否由 HAProxy 自己知道 |
| --- | --- | --- |
| 附着（`x_who`、`b_log`） | `HapFwdObs.by_stream` | 是 |
| 开始进入输出缓冲区（`b_put`） | `HapFwdObs.by_buffer` | 是 |
| 开始被内核接受（`b_sent`） | `HapFwdObs.by_kernel` | 是 |
| 到达服务器（`t_rcv`） | 不在主定理中 | 否（IV-O389） |
| 服务器接受（`s_log`） | 不在主定理中 | 否 |

`HapFwdObs.cuts_order` 给出前三个数的次序。`HapFwdObs.Phase` 区分一个消息的三种状态：全部发送、只发送了一个真前缀、没有开始；`HapFwdObs.sent_phase` 与 `HapFwdObs.kernel_phase` 证明分类完整，并且只有最后一个已开始的消息可以是部分的。`HapFwdHops.three_cuts` 是一次执行：第一个消息全部在缓冲区中、只发送了 30 个字节，第二个已经附着而没有任何字节写出。

<a id="iv518"></a>
**IV-F135：三个不同的概念。** 下面三个概念不能合并，尤其不能把写方记录中的一项读作“已经完整发送的消息”：

| 概念 | 含义 |
| --- | --- |
| `HapFwdObs.by_kernel` | 有多少个消息已有字节被内核接受，决定哪些消息进入写方记录 |
| `HapFwdObs.place` | 消息**完整写出时**的区间，即 `up_w` 中的区间 |
| `b_sent` | 内核已经接受的字节 |

最后一个已开始的消息只发送了一部分时，它的区间末端大于 `b_sent` 的长度。

**IV518、IV519：截取。** 主定理对每个 `j` 成立，但 `fq` 与写方记录必须用同一个 `j`。`HapFwdC.cut_together` 是充要的：以 `j` 截取写方记录、以 `j'` 截取 `fq`，前三项成立当且仅当 `j = j'`。

- 写方记录只含已发送的消息，而 `fq` 仍含全部附着的消息，则第一项不成立：那一项的上游值不存在。
- `fq` 更短，则第三项不成立。

所以 `fq` 必须限于被观察的写方记录。这个限制由 HAProxy 自己的记录计算，不参考服务器接受了什么。发送了而没有被读取的请求保留它的一项；服务器在它中间停下，或者从未读到它，都不改变 `FwdC`。

**建议取 `by_kernel`。** 它是第一个能在连接上产生字节的事件。取 `by_stream` 时，写方记录会包含没有任何字节发出的消息；SD-II 的定义允许这样做（读方少读不是冲突），但它不再是对连接的观察。

<a id="iv520"></a>
**IV520：`Known2` 与 `ObsWF`。** `HapFwdC.known_rest` 是充要的。它与 `HapFwdC.hcc2_rest` 使用比 `HapFwdC.Shows` **更窄**的客户端观察（IV-F134）：只有一条客户端连接（`cs e2 = [o]`），并且客户端的写方记录恰好是 HAProxy 读完的请求（`iw o = Some (client_w qs)`），没有 `Shows` 允许的后缀。在这个范围内，写方记录与转发记录给定之后，`Known2` 恰好还要求 `HapFwdC.Rest` 的四项。

| 条件 | 状态 |
| --- | --- |
| 两个写方的记录存在，区间有序、不相交、不为空 | 已证 |
| `re_reads`：两个读方各自的读取区间有序、不相交、不为空 | HAProxy 在客户端连接上的读取区间由 `HapOrigin.read_span_at` 给出，与 `client_w` 的区间相同；nginx 只有两个请求的结果。尚未写成 `iobs` |
| `re_answers`、`re_client`、`re_server`：响应的区间与编号 | 没有。没有响应模型 |

没有用虚构的空响应历史填补这些未知。`HapFwdC.Shows` 只限定请求方向的三个字段，对其他字段不作任何说明；`HapFwdC.shows_any` 证明无论其他字段是什么，都有这样的观察。因此主定理可以用于任何满足相应条件的完整观察。

## A3：与 `FwdC` 的对应（IV521–IV528）

`HapFwdC.ReqFwdC` 是 `FwdC` 的前三项，`HapFwdC.RelayC` 是第四项，`HapFwdC.fwdc_split` 只是把原定义分开：

```text
FwdC R e  ⟺  ReqFwdC R e ∧ RelayC e
```

**IV526：主定理 `HapFwdC.req_fwdc`。**

```text
  HapOrigin 执行域的一次执行，状态 s
  ∧ Bound s                              由 xrun（IV-O390）推出
  ∧ Shows c j e2                         e2 含客户端的写入、前 j 个消息、前 j 项记录
  ∧ j ≤ 已附着的消息数
  ⟹ ReqFwdC FwdCorr e2
```

三项分别是：值存在且满足 `FwdCorr`（IV522、IV523），来源唯一（IV524），每个上游请求都有来源（IV525）。`HapFwdC.hcc2_rest`：在 [IV520](#iv520) 的较窄观察上，再加上那里的剩余条件，`HCC2` 等价于每一跳各自的 `HCCI` 与 `RelayC`。

<a id="premises"></a>
**引用条件。** `IncOk`、`QuietOk`、`InitOk`、`HeadReads`，缓冲区容量上界，以及 `HapToNgx.Hops` 中客户端连接的八个字段（`ho_plain` 到 `ho_flags`）与 `HapFwdRec.Bound`。不需要 `ho_net`、`ho_short` 与 nginx 的任何字段。

<a id="iv527"></a>
**IV527：同一次执行。** `HapFwdHops.hops_fwdc`：对 `HapToNgx.Hops` 的每次执行，`request_direction` 给出的 `m1`、`m2`、`q1`、`q2`、`a1`、`a2` 与 HF 运行，恰好是转发记录的前两项：序号相同，客户端的值相同，上游的值就是 HF 的服务器取走的两个请求。第三个及以后的消息仍在两份记录中。`HapFwdHops.two_begun`：至少有两个消息已经开始被内核接受，这由 nginx 的两次接受推出，不是截取记录的理由。

<a id="iv528"></a>
**IV528：三种 `fwdok`。** `HapFwdC.relation_iff`：对任何关系 `T`，`ReqFwdC T` 成立当且仅当 `T` 对每一对成立。选择 `fwdok` 只影响第一项。

| 关系 | 保证什么 | 遗漏什么 | 在本执行域中 |
| --- | --- | --- | --- |
| 相等 | 所有字段逐字节相同 | 没有遗漏，但排除了合法的改写 | 有一个 `HapForward.kept` 选出的字段，名称不是小写时，不成立（`HapFwdC.equal_not`）。对 `Connection` 等不被选出的字段没有这样的结论。`HapFwdHops.equal_case` 是成立的例子，请求本来就写作 `host: a` |
| `HapForward.FwdCorr` | 方法、目标、版本、正文相同；**`HapForward.kept` 选出的字段**按序相同，名称小写；没有 `Transfer-Encoding` 与 trailer | 不被 `kept` 选出的字段：`Connection`、`Upgrade`、`TE` 与带下划线的名称（`HapFwdC.corr_omits`）。`kept` 不等于“端到端字段”：带下划线的字段可以是端到端的，`Connection` 点名的字段是逐跳的却被选出。也不说明 `Via`、`Max-Forwards` 是否按代理规则更新 | 总是成立 |
| `HFProxy.FwdReq` | HF 的 18 项代理义务 | 不是关于实现做了什么的关系，而是关于应当做什么 | 客户端请求的 `Via` 中没有该代理时从不成立（`HapFwdC.rules_never`）；其余条件见 `HapRules.forward_iff` |

`HapFwdHops.twins_seen` 在同一次执行上给出三个结果：`FwdCorr` 成立，相等与 `FwdReq` 都不成立。

供 SD-II 决定时参考：相等会把每个写作 `Host` 的普通请求判为冲突；`FwdReq` 会把“代理没有遵守转发规则”与“转发记录不一致”合成一个判断，任何不加 `Via` 的代理都会被判为冲突。`FwdCorr` 把两者分开，但它对遗漏的字段不作判断，用它得到的 `FwdC` 不表示代理符合 HF。

<a id="iv529"></a>
## IV529：可信前提，IV-O390 的责任

本轮的结论只通过 `HapFwdRec.Bound` 使用 IV-O390（次序与不重复除外）。`Bound` 有两部分：后端连接有自己的 `HapBack` 运行；每个附着的消息是 D 对随它记下的那个序号的决定。`HapFwdRules.lstep` 把规则逐条关闭：

**这两个反例说明的是实现对应失效，不是候选谓词失效（IV-F133）。** `HapFwdRules.mixed_wrong` 给出编号与实际附着的消息不一致的执行；上游的值也由这个编号算出，所以它没有给出 `~ ReqFwdC FwdCorr`，而是 `up_text` 不再成立。`HapFwdRules.strange_uncovered` 给出没有来源记录的附着消息；要成为 SD-II 观察上的覆盖违反，还需要一份含有该消息的写方观察。

| 规则 | 关闭之后 | 承担的责任 |
| --- | --- | --- |
| `XBack`：没有其他来源的附着 | `HapFwdRules.strange_uncovered`：有一个附着的消息没有来源记录 | 来源覆盖（第三项的实现依据） |
| `XRead`：流由它所带序号的记录产生 | `HapFwdRules.mixed_wrong`：一个 GET 的消息记在 POST 的序号下，由该序号的记录算出的值不再是这个消息的内容 | 内容对应（第一项的实现依据） |
| `XTake`：附着之后流已用完 | `HapFwdRules.loose_bound` 仍给出 `Bound`，前三项不受影响；`HapFwdRules.again_twice`：一个请求有两个消息 | 不承担。只承担不重复 |
| `XNot`、`XAway` | 只是允许的情况 | 不承担 |
| 第二项（来源唯一） | 每次附着只记一个序号 | 不依赖任何一条规则，由记录的形式保证 |

因此必须这样引用：**编号层面的关联是 IV-O390 的假设，不是本轮从 C 代码得到的结论。** 由定理得到的是：该序号的记录是客户端写出的该序号请求的完整读取（`HapOrigin.reads_records`），该消息的文本恰好是一个请求，两者满足 `FwdCorr`，并且未完成的写出不破坏对应。

其他前提：

| 前提 | 是否支持 `FwdC` 的关联 |
| --- | --- |
| IV-O380 标志字 | 只用于值的对应 |
| IV-O381、IV-O382 D 与 W 是函数模型 | 只用于值与文本 |
| IV-O383a 到 IV-O383d 没有改写与重复 | 前端与后端之间没有改写，用于值的对应 |
| IV-O387 后端连接的函数模型 | 用于文本的排列与截取 |
| IV-O389 传输 | 主定理不使用 |

没有前提提到 `FwdC`、`HCC2`、`FwdCorr` 或服务器的读取。

<a id="handover"></a>
## 移交 SD-II

| 内容 | 引用 | 状态 |
| --- | --- | --- |
| `fq` 可以由代理自身的附着记录得到，不需要看下游的读取 | `HapFwdRec.fwds_step`、`HapFwdRec.fwds_more` | 模型上已证 |
| 前三项在 `FwdCorr` 下成立，任意有限个请求 | `HapFwdC.req_fwdc` | 条件：IV-O390 等 |
| `fq` 与上游写方记录必须在同一处截取 | `HapFwdC.cut_together` | 已证。这是对观察的要求，建议写入接口说明 |
| 不重复与次序是独立的结论 | `HapFwdRec.fwds_once`、`HapFwdRec.fwds_order`、`HapFwdRules.again_twice` | 重试时前三项仍可成立而不重复不成立，所以不应放进一般定义 |
| 剩余条件的准确形式 | `HapFwdC.known_rest`、`HapFwdC.hcc2_rest` | 已证 |

**与 SD-II-R-III 的关系。** R-III 正在另一分支上，不修改 `RHop2.v`，所以本轮的引用不受影响。它把来源唯一移出核心，把覆盖改为由完整性标记 `fqc` 与代理自发请求的列表 `fo` 决定的观察条件。这不改变本轮的任何结论，但改变它们的含义：

- 第一项仍是对值的判断，`req_fwdc` 直接适用。
- 第二项的结论仍成立，但不再是核心定义所要求的。
- 第三项说明这份 `fq` 相对于同一截取处是完整的，在 IV-O390 之下支持 `fqc` 为真、`fo` 为空。它依赖 `XBack`；不能证明附着路径已全部覆盖时，应置 `fqc` 为假。连接池由多个客户端共享时，其他客户端的消息应当带着它们自己的连接号进入 `fq`，不应进入 `fo`；`HapFwdRules.strange_uncovered` 就是缺少这一步的情况。

本轮没有对 R-III 的定义证明任何定理，它合入 main 后可以另加适配。

## 是否进入 IV-X-B

**建议进入，先只做请求方向。** `HapFwdC.hcc2_rest` 说明，除 [IV520](#iv520) 的剩余条件外，还缺的恰好是每一跳的 `HCCI` 与 `RelayC`。每一跳的 `HCCI` 又分为请求的对齐与解释（读方的 `ir`、`ip` 对照写方），以及响应的实例。

| 部分 | 已有的基础 | 判断 |
| --- | --- | --- |
| 第一跳的请求对齐：HAProxy 的读取对照客户端的写入 | `HapOrigin.read_span_at`、`HapOrigin.reads_records`，任意有限个请求 | 可以直接做 |
| 第二跳的请求对齐：nginx 的读取对照 HAProxy 的写入 | `HapToNgx.boundaries`、`HapToNgx.content`，两个请求 | 可以做，限于 nginx 接受的两个请求，其余消息由 `HCCI` 允许的“没有读到”覆盖 |
| `HCCI` 的响应部分与 `RelayC` | 没有 | 需要最小响应归属模型 |

**是否另建最小响应归属模型：有必要，但应在 IV-X-B 之后单独立项。** 没有它，`FwdC` 的第四项与 `HCC2` 永远只能是条件。SD-II 中“每个用户收到上一个用户的响应”一类的失败只出现在第四项，请求方向的结论对它没有说明。这个模型只需要三种事件：后端连接上响应的开始与结束属于当前附着的消息；响应交给哪个流；流的响应写到客户端连接的哪个请求。它不需要响应的完整语法与缓存。

**裁决（2026-12-27）：** 核心证明通过，批准进入 IV-X-B，只做请求方向（IV531–IV560）。最小响应归属模型（IV-X-C）等待 IV560 的裁决。IV-X-B 默认使用 `by_kernel` 的截取。

## 评审整改（IV-F132–IV-F137）

| 编号 | 整改 |
| --- | --- |
| IV-F132 | A1 之后说明两种独立性：`fq` 独立于 nginx 的读取，上游的值与 `fq` 共享来源编号 |
| IV-F133 | [IV529](#iv529) 与源码注释区分实现对应失效与候选谓词失效 |
| IV-F134 | [IV520](#iv520) 写明 `known_rest`、`hcc2_rest` 的观察比 `Shows` 窄 |
| IV-F135 | A2 区分 `by_kernel`、`place` 与 `b_sent` |
| IV-F136 | [IV528](#iv528) 把相等与 `FwdCorr` 的描述限于 `kept` 选出的字段 |
| IV-F137 | 结果数的下限改为实际的 859；直接加载检查之外，增加对引用常量的传递依赖检查 |

没有修改任何定理的陈述与前提。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `HapFwdC.req_fwdc`、`HapFwdC.fwdc_iff` | `FwdC` 的前三项；`FwdC` 等价于第四项 |
| `HapFwdC.fwdc_split` | 拆分原定义，无条件 |
| `HapFwdC.relation_iff`、`HapFwdC.equal_iff`、`HapFwdC.equal_not`、`HapFwdC.rules_never` | 三种关系的条件 |
| `HapFwdC.cut_together` | 两份记录必须一起截取 |
| `HapFwdC.known_rest`、`HapFwdC.hcc2_rest` | `Known2` 与 `HCC2` 的剩余条件 |
| `HapFwdRec.fwds_step`、`HapFwdRec.fwds_source`、`HapFwdRec.fates` | 记录的产生、来源与未转发的请求 |
| `HapFwdObs.up_text`、`HapFwdObs.up_seq`、`HapFwdObs.kernel_phase` | 上游写方记录 |
| `HapFwdRules.loose_bound`、`HapFwdRules.strange_uncovered`、`HapFwdRules.mixed_wrong`、`HapFwdRules.again_twice` | IV-O390 各条规则的责任 |
| `HapFwdHops.hops_fwdc` | 与 IV-IX-FINAL 的同一次执行 |

引用时必须注明：HAProxy 的函数模型；一条客户端连接与一条后端连接；没有配置规则；HTTP/1.1，origin-form 或 `*` 目标，无正文或完整定长正文；请求方向；SD-II-R-II 的定义；编号层面的关联来自 IV-O390。
