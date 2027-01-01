# DELTA-IV-B3：实现需要提供哪些证明，才能应用单连接定理

选题 B 的第三阶段。[DELTA-IV-B2](delta-iv-b2.md) 证明了：一条连接的两份历史满足若干条件时，SD 2.1 判它没有失步。本阶段问：

> 一个真实实现的模型要证明什么，才能使用这个定理？已有的 nginx + nginx 模型证明得了吗？

SD 2.1 的定义没有改动，两个 nginx 模型也没有改动。没有运行过真实软件。

用户评审（2026-12-31，提交 `f796085`）：A。整改 DELTA-F37 见第一节“通用接口”，DELTA-F38 见第一节“前提一览”。DELTA-O43、DELTA-O44 在当前范围内关闭，见第十节。

## 一、结论

| 问题 | 回答 | 定理 |
| --- | --- | --- |
| 实现要证明什么 | 两件事：五项义务，以及每个可达状态都有对应的执行。都只说实现自己的状态与记录，不提归属正确，也不提没有失步 | `ConnDuty.Duties`、`ConnBook.runs` |
| 证明之后得到什么 | 每个可达状态都对应一份 `ConnRun.crun` 历史；用实现自己的来源记录构成的 SD 2.1 连接与这份历史的连接在两个方向上相同，并且没有失步 | `ConnDuty.impl_conn` |
| nginx + nginx 满足吗 | 满足，两件事都由两个模型推出 | `NgxReal.nginx_duties`、`NgxBook.dom_runs`，合起来是 `NgxReal.nginx_real` |
| B1、B2 的假设还剩几条 | 对这个组合，两端边界一致（O43、O44）、代理守序、源站的 `begun` 与 `once`、`Same_words` 都不再是前提 | `NgxBook.nginx_book`、`NgxBook.nginx_same`、`NgxBook.nginx_conn_safe` |
| 能否换成别的实现 | 通用部分不提任何实现，换一个实现时重新证明五项义务与执行对应即可。目前只对 nginx + nginx 证明过 | `implementations/models/attribution/` |

一句话概括：在下述适用域内，nginx 代理到 nginx 源站的第一条上游连接没有 SD 2.1 失步，请求与响应的边界一致是证明出来的，不是假设。

### 通用接口：五项义务与执行对应（DELTA-F37）

`ConnDuty.impl_conn` 有两个前提，缺一不可：

| 要证明的 | 内容 | nginx + nginx 的证明 |
| --- | --- | --- |
| 五项义务 `ConnDuty.Duties` | 见下表 | `NgxReal.nginx_duties` |
| 执行对应 `ConnBook.runs` | 每个可达状态，都从一个什么都还没有显示的初始状态出发，经过始终留在可达范围内的步骤得到 | `NgxBook.dom_runs` |

$$\mathrm{Duties}(I)\ \wedge\ (\forall j,\ \mathrm{Reachable}_I(j)\Rightarrow \mathrm{Runs}_I(j))\ \Longrightarrow\ \forall j,\ \mathrm{Reachable}_I(j)\Rightarrow \neg\,\mathrm{DesyncOn}_I(j)$$

执行对应不在 `Duties` 的任何一项里。若“可达”是用状态的条件写成的，而不是由步骤生成的，它就可能不成立。这时 `impl_conn` 对没有对应执行的状态什么也不说。接入新的实现时必须单独证明这一项。

| 五项义务 | 含义 |
| --- | --- |
| `du_keeps` | 每一步或者不改变状态所显示的内容，或者按 `ConnBook.Move` 增加内容，并保持 `ConnBook.Good` |
| `du_cuts` | 两端对消息边界一致 |
| `du_takes` | 实现登记的取用，与状态所显示的取用一致 |
| `du_for` | 实现登记的来源，与状态所显示的来源一致 |
| `du_none` | 实现没有登记过没有来源的内容 |

### 前提一览（DELTA-F38）

没有公理不等于没有前提。nginx + nginx 单连接结论仍然依赖的模型前提：

| 保留的前提 | 内容 |
| --- | --- |
| `Contracts`（两侧各一份） | 解析代码的局部合同，来自源码审查 |
| `Expecting` | 源站只在请求带 `Expect` 字段时才走等待 100 的分支 |
| 上游主机名不为空 | 对配置的要求 |
| `BodyPair.BodyDomain` | 执行的范围：单个客户端、第一条上游连接，送往上游的请求满足 `ChunkPass.Sent` |
| 函数模型与 C 源码的对应 | 不在定理之内，仍是已登记的可信前提 |

不再是前提、已由两个模型推出的安全条件：

| 已消除的安全前提 | 原登记 |
| --- | --- |
| 两端对请求边界一致 | DELTA-O43 |
| 两端对最终响应的边界一致，包括中止 | DELTA-O44 |
| 代理守序；源站满足 `begun`、`once` | B1、B2 |
| 两端读法逐段相同 | `Same_words` |
| 来源标记真实 | DELTA-O46 的一部分 |

### 适用域

| 项目 | 范围 |
| --- | --- |
| 软件 | 两个 nginx 1.31.10 的函数模型（`NgxProxyChunk.nginx_proxy_body`、`NgxChunk.nginx_body`），与 DELTA-III-C2 相同 |
| 执行 | `BodyPair.BodyDomain` 的每个可达状态：单个客户端，任意多个依次进行的请求，客户端正文可以是定长或分块，两侧都可以拒绝请求。由分块得到的正文长度小于 $2^{63}$。原来还要求送往上游的请求带版本、能由严格的发送方写出，已由 [DELTA-III-D](delta-iii-d.md) 去掉 |
| 连接 | 代理与源站之间的第一条连接。更多连接、连接池与多个客户端不在内 |
| 前提 | 与已有的 nginx + nginx 定理相同：两侧解析代码的局部合同（`Contracts`）、上游主机名不为空、源站只在请求带 `Expect` 字段时才走等待 100 的分支（`Expecting`） |
| 单位 | 八位组。第 m 个单位就是线路上的第 m 个八位组 |

模型与 C 源码的对应没有在本阶段加强，仍是 IV 与 DELTA 前几阶段登记的可信前提。

## 二、O43：请求方向的三项义务（B3-01）

SD 2.1 在请求方向没有消息失步，当且仅当下列三项成立（`LineDuty.request_duties`，由通用的 `LineDuty.fit_duties` 得到）：

| 义务 | 含义 |
| --- | --- |
| `req_kept` | 代理写出的终点，源站读过它之后仍要承认它是终点 |
| `req_real` | 源站找到的终点，在代理继续写下去时必须是代理写出的终点 |
| `req_cut` | 代理已经放弃连接时，源站在最后一个单位上找到的终点也必须是真的 |

三项互不蕴含：任取两项都推不出请求方向相合，各有反例（`LineDuty.duties_apart`）。

用户列出的三个对应关系分别落在：

| 对应 | 结果 |
| --- | --- |
| 请求终点 | 上面三项 |
| 请求起点 | 不是另外的义务。由 `req_kept` 与 `req_real` 推出，编号也随之一致（`LineDuty.request_starts`） |
| 头部终点 | 独立的义务 `req_head`。SD 2.1 的边界判断看不到它。终点标记相同再加上它，等于两端请求逐段相同（`LineDuty.same_requests`） |

## 三、O44：响应方向的义务（B3-02、B3-06）

| 对应 | 结果 |
| --- | --- |
| 最终响应终点 | `resp_kept` 与 `resp_real`，形式与请求方向相同 |
| 中止 | `resp_cut`：源站中途关闭时，代理不能把最后一个单位当作响应的终点 |
| 三项合起来 | 等于 SD 2.1 在响应方向没有消息失步（`LineDuty.response_duties`） |
| 响应单位的顺序 | 不是另外的义务。由前两项推出：第 m 个单位之前的最终响应个数，两端相同（`LineDuty.response_order`） |

### 中间响应（DELTA-O50）

- 把中间响应的单位一律改记为最终响应的非终点部分，SD 2.1 的判断不变（`LineDuty.mute_same`）。所以这项区别确实在 SD 2.1 的这个映射之外，不是漏证。
- 需要区分时，应当另外证明 `inter_ok`：代理把一个单位看作中间响应，当且仅当源站把它写成中间响应。它不能由没有失步推出，`LineDuty.hint_taken` 是反例。
- `inter_ok` 加上响应方向相合，除最后一个已取用的单位外，两端看到的种类逐项相同（`LineDuty.same_kinds`）。
- 若实现证明的是连中间响应的终点也算在内的边界一致，再加 `inter_ok`，就能得到 SD 2.1 需要的响应方向相合（`LineDuty.full_line`）。
- 在 nginx + nginx 的适用域内，这条连接上没有中间响应的单位（`NgxBook.nginx_no_inter`），因此这个问题不出现。

**对 SD 2.2，结论不同**（[FS-V-B](fs-v-b.md#五delta-o50三个问题)）：SD 2.2 把中间响应的终点也算作响应边界，丢失这项区别会改变它的判断（`FactO50.lost`）。补上 `inter_ok` 后判断一致（`FactO50.enough`）；它是充分条件，没有证明是最弱的。

O50 已[拆为四项](fs-v-b.md#o50)：A 至 C 关闭，O50-D（会转发中间响应的实现接入及对应证明）开放。

## 四、`Same_words` 能减弱到什么程度（B3-05）

**对回答唯一的源站**（`once`），`Same_words` 本来就不需要。nginx + nginx 属于这一类，而且逐段相同是证明出来的：源站读到的是代理写出的前一段，代理取用的是源站写出的前一段（`NgxBook.nginx_same`）。

**对较弱的源站**，B2 留下的问题有了部分答案：

| 命题 | 状态 |
| --- | --- |
| 边界相合，加上头部终点一致，再加代理的复用规则，足以保证安全 | **不成立**，`WeakCases.heads_not_enough`，见证 `WeakCases.end_apart` |
| 边界相合，加上 `bare_read`，足以保证安全 | 已证明，`WeakReads.reads_safe` |
| 边界相合、头部终点一致、复用规则，再加 `end_now`，足以保证安全 | 已证明，`WeakReads.heads_safe` |
| `bare_read` 严格弱于 `Same_words` 加复用规则 | 已证明：后者推出前者（`WeakReads.same_bare`）；`WeakCases.less_enough` 中两端对头部终点看法不同、逐段相同不成立，但 `bare_read` 成立，没有失步 |
| `bare_read` 是必要条件 | 尚未证明，登记为 DELTA-O51 |

- `bare_read`：在源站读成有正文的请求之后，代理没有再发请求。B1 的复用规则说的是代理**写出**了什么，`bare_read` 说的是源站**读到**了什么。
- `end_now`：代理写出的请求终点，后面还有内容时，源站读到那里就承认它。
- 反例 `end_apart`：源站把终点读成头部结束、还有正文，但还没有读下一个单位，所以 SD 2.1 尚不判边界失步。这时源站再给出一个响应，代理把它用于下一个请求。

由此，边界相合加头部终点一致**既不足够，在个别执行上也不需要**。可以消除的是 `Same_words` 对中间响应、最后一个单位、以及代理一侧头部终点的要求。

## 五、已有的 nginx 模型提供了什么（B3-03）

| 义务 | nginx 模型中的依据 | 本阶段补上的部分 |
| --- | --- | --- |
| 源站读到的请求在代理写出的位置上，终点相同 | 已有：DELTA-III-C2 的请求对应（`body_linked`、`PairPlace`） | 换成按八位组计数的前一段，`NgxOwn.own_front` |
| 头部终点相同 | 已有定理只比较整个请求 | 新证明：源站找到的头部终点就是代理写出的头部终点，`NgxHeads.life_head` |
| 正在读取、尚未读完的请求 | 已有：部分读取的位置 | 与已完成的请求接成一条线，`NgxOwn.own` |
| 源站拒绝请求 | 已有：拒绝之后停止读取 | 新证明：拒绝时至少读到了该请求的一个八位组，`NgxOwn.refused_got`。没有这一条，400 响应就会成为来源缺失 |
| 代理取用的是源站写出的响应 | 已有：响应对应与部分读取 | 接成一条线，包括已关闭的连接，`NgxFront.got_front` |
| 响应编号、每个请求一个最终响应 | 已有：`GivenTo` | 换成 `begun` 与 `once` 的条件，`NgxBook.view_good` |
| 每一步只增加内容，且先后合规 | 只有逐项的结果 | 新证明：每一步或者不改变连接的外观，或者是一个 `ConnBook.Move`，`NgxBook.step_view` |
| 来源记录 | 已有：`BodyFacts.jsays` 中的 `Put`、`Got`、`Paired`、`Answer` | 证明它与状态所示一致，`NgxReal.nginx_duties` |

## 六、从状态到历史（B3-04）

`ConnBook.snap` 记录一个状态对一条连接所能显示的内容：代理写出的单位、源站读到的单位、源站写出的响应单位、代理取用的单位、两端是否关闭。两端各用自己的标记。

- `ConnBook.Good`：一个状态要满足的条件。`ConnBook.Move`：一步要满足的条件。
- `ConnBook.book_run`：每个状态满足 `Good`、每一步是 `Move` 的执行，都有一份 `crun` 历史，逐单位对应，终点恰好是当前状态所显示的内容。
- 历史中的代理是 `ConnBook.turned`，源站是 `ConnBook.made_once`。`ConnBook.turned_all` 证明每个守序代理的历史都属于 `turned`，所以这里没有为 nginx 特制规则。
- `NgxBook.nginx_book`：nginx + nginx 的每个可达状态都有这样的历史。

三点说明：

- 响应单位到达代理的时刻，在历史中取为它被取用的时刻。状态记录不能给出更早的时刻。到达而未取用的内容不影响判断（`ConnSafe.unused_free`）。
- 源站拒绝请求后，状态没有说明它看了该请求的多少内容。历史只记它读到该请求的第一个八位组。
- 代理会丢弃无正文响应之后多余的内容。面对任意源站，这会破坏守序；在这个域中，源站不会写出这种内容，所以不发生。这是由两个模型一起得到的结论，不是 nginx 代理单独的性质。

## 七、来源不是由历史挑选的（B3-07）

`crun` 历史是存在性的结论，因此要排除一种可能：选了一份碰巧正确的历史。`ConnReal.side_from` 说明，实现只要给出自己的三种记录，SD 2.1 的连接就由这些记录决定：

| 记录 | nginx + nginx 中的内容 |
| --- | --- |
| 某八位组被用于请求 n | 代理读到的响应包含它，并且代理把这个响应配给自己的请求 n（`NgxReal.nx_takes`） |
| 某八位组为从 q 开始的请求产生 | 源站写出的响应包含它，源站在处理第 n 个请求时给出这个响应，代理的第 n 个请求从 q 开始（`NgxReal.nx_for`） |
| 某八位组没有来源 | 源站给出它时，对应的请求不是代理写出的（`NgxReal.nx_none`） |

`NgxReal.nginx_real`：用这些记录构成的连接，与历史的 `made_for`、`used_for` 在两个方向上相同，并且没有失步。`NgxReal.nginx_source` 进一步给出内容：代理用于请求 n 的每个八位组，都属于源站对第 n 个请求的响应，响应的文字也是由代理的第 n 个请求得到的。

接到 SD 2.1 的统一来源义务 `TRLinkReal.Registers`：`ConnDuty.impl_registers` 说明，中间方的每条上游连接都是这样得到时，其中的 `rg_up` 由 `ConnDuty.impl_conn` 提供。`rg_dn`、`rg_sent`、`rg_known`、`rg_took` 仍须另外证明，见第十节。

## 八、与已有 nginx + nginx 安全证明的兼容性（B3-08）

| 比较 | 结果 | 定理 |
| --- | --- | --- |
| 两个结论同时成立 | IV-XV 上游连接定理的每个状态，按原定义没有 SD 2.0 失步，按新接口也没有 SD 2.1 失步 | `NgxBoth.nginx_both` |
| 消息边界 | 原证明中这条连接上读完的消息、完整写出的消息，都在新接口中，位置相同 | `NgxBoth.nginx_told`、`NgxReal.old_got`、`NgxReal.old_put` |
| 响应取用 | 新接口中每个被取用的八位组，在原证明中也被用于相同编号的请求 | `NgxBoth.nginx_told` |

消息边界只证明了一个方向：原证明的事实都在新接口中。新接口另外还有未读完的消息、分块正文与拒绝，原证明的域不包括这些。

两个证明互不引用：新定理没有使用 `PairSafe`，由 `scripts/check-iv-conn.sh` 检查。它们共用同一套模型与 DELTA 的对应定理，所以不是两次独立的模型验证。

## 九、给选题 A 的单连接定理（B3-09）

| 用途 | 定理 |
| --- | --- |
| 任意实现，由五项义务与执行对应得到一条连接没有失步 | `ConnDuty.impl_conn` |
| nginx + nginx 的一条连接 | `NgxBook.nginx_conn_safe`，带实现记录的版本是 `NgxReal.nginx_real` |
| 接到中间方的来源义务与整体结论 | `ConnDuty.impl_registers`、`ConnDuty.impl_safe` |

`impl_safe` 的前提包括一份包含各条连接的共同历史（`TRLink` 的 `JRun`）。单连接定理没有给出它。因此不能把第一节的结论推广为连接池的安全性，也不能对每条连接分别使用本定理之后直接合并。选题 A 的 nginx 连接池证明走的是另一条路线，直接连接到 SD 2.1 的八位组接口，不依赖本节。

## 十、已消除的前提与剩余缺口（B3-10）

### 对 nginx + nginx 单连接已消除

| 原来的前提 | 来自 | 现在 |
| --- | --- | --- |
| 两端对请求边界一致 | DELTA-O43 | 由模型推出 |
| 两端对最终响应终点一致，包括中止 | DELTA-O44 | 由模型推出。模型的源站总是给出长度，见下表 |
| 代理守序 | B1、B2 | 由两个模型的联合执行推出 |
| 源站满足 `begun`、`once` | B1、B2 | 同上 |
| 两端读法逐段相同 | `Same_words` | 由模型推出 |
| 来源标记真实 | DELTA-O46 的一部分 | 由实现记录给出，不由历史挑选 |
| 单位是抽象的 | B2 的限定 | 每个单位是一个八位组 |

### 登记（用户裁决，2026-12-31）

| 编号 | 状态 |
| --- | --- |
| DELTA-O43 请求边界一致 | 在 nginx + nginx 的当前单连接域内关闭 |
| DELTA-O44 响应边界一致 | 在当前覆盖范围内关闭 |
| DELTA-O50 中间响应 | 2027-01-01 [拆分](fs-v-b.md#o50)：O50-A 至 O50-C 关闭，O50-D 开放 |
| DELTA-O51 较弱源站的最弱条件 | P2，暂缓 |
| DELTA-O52 多条连接的共同历史与 `Registers` 的其余四项 | 在当前单连接域内完成，由 [B4](delta-iv-b4.md) 证明；多条连接的部分继续开放 |
| 五项义务各自是否必要 | 暂不研究 |

### 剩余

| 缺口 | 会不会改变结论 | 登记 |
| --- | --- | --- |
| nginx 以外的实现没有证明五项义务与执行对应，包括 Node.js 与 Tomcat | 会。边界一致对它们仍是假设 | DELTA-O46 |
| 以关闭定界的响应 | 可能。不在两个模型的这个域内，不属于 O44 已关闭的范围 | DELTA-O46 |
| 会转发中间响应的实现 | 不改变 SD 2.1 的判断，会改变 SD 2.2 的判断（[FS-V-B](fs-v-b.md)） | DELTA-O50-D |
| 较弱源站的最弱条件，`bare_read` 是否必要 | 不影响已证的结论 | DELTA-O51 |
| 多条连接的共同历史，以及 `Registers` 的其余四项 | 会。没有它们就没有中间方的整体结论 | DELTA-O52 |
| 使用流水线的代理 | 会 | DELTA-O45 |
| 函数模型与 C 源码的对应 | 可能 | 已有的可信前提，没有新增 |

五项义务与执行对应合起来是充分条件。没有证明它们各自是必要的。

## 十一、四个问题

1. **新的安全知识。** 请求起点与响应顺序不需要单独核对，核对终点就够了；头部终点与中间响应必须单独核对，因为消息边界一致不能说明它们一致。对会重复回答的源站，头部终点一致仍然不够，关键是源站是否及时承认请求已经结束。源站拒绝请求时，必须确认它确实开始读了那个请求，否则拒绝响应没有来源。
2. **适用范围。** 通用部分适用于 HTTP/1.1 的一条上游连接、守序代理、每个请求只给一个最终响应的源站。具体结论限于第一节的适用域。
3. **证明与依据。** 本文的定理都经过证明，没有公理。nginx 模型与源码的对应仍依据已登记的合同与源码审查，本阶段没有改变。
4. **哪些假设可能改变结论。** 见第十节。

**不能由本阶段得出的结论：** 没有得出部署中的 nginx 没有失步；没有得出连接池或多客户端的安全性；没有得出 Node.js 或 Tomcat 的任何新结论。

## 十二、文件

通用部分在 `implementations/models/attribution/`（库 `DMAttr`，不提任何实现）：

| 文件 | 内容 |
| --- | --- |
| `LineDuty.v` | 两个方向的义务，中间响应 |
| `WeakReads.v`、`WeakCases.v` | 较弱源站的较弱条件与反例 |
| `ConnBook.v`、`ConnUnits.v` | 从状态到历史；把消息拆成单位 |
| `ConnReal.v`、`ConnDuty.v` | 由实现记录得到 SD 2.1 的连接；五项义务与一般定理 |

nginx 部分在 `implementations/conn/`（库 `IVConn`）：

| 文件 | 内容 |
| --- | --- |
| `HandLen.v`、`NgxHeads.v` | 源站取走的长度；头部终点 |
| `NgxView.v`、`NgxFront.v`、`NgxOwn.v` | 状态显示的内容；响应与请求两个方向的前一段 |
| `NgxBook.v` | 逐步保持，单连接定理 |
| `NgxReal.v`、`NgxBoth.v` | 实现记录与来源；与 IV-XV 的比较 |

先读 `ConnDuty.v` 与 `NgxBook.v` 的开头和定理陈述。检查脚本是 `scripts/check-delta-i.sh` 与 `scripts/check-iv-conn.sh`。
