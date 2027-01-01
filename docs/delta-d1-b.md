# DELTA-D1-B：多个客户端的分块请求语义

> 客户端可以用分块发送正文，代理边读边解码，读完以后才以定长写给源站。这三件事各有自己的记录，多个客户端共享连接池时也能从执行的每个时刻分别读出，不能由其中一件推断另一件。

本阶段是支撑工作，归入“可观察性与证据边界”。实例是 nginx 1.31.10 作代理、nginx 作源站，都是函数模型。没有运行过真实软件，没有使用公理。任务编号 D1-11 至 D1-20。验收依据是《DELTA 推进计划与验收标准》（2027-01-01）与同日对 [DELTA-D1-A](delta-d1-a.md)、DELTA-O66-A 的评审意见。本阶段叠加在 D1-A 之上，不改动它的结论。

对应基线是 [`BL-NGX-NGX/1`](research-goals.md#baselines)，源站是只有 `return 200` 的最小角色。

**本阶段不声称扩大后的执行没有失步，也不声称所有正文都一致。** 有关义务单独登记（[第八节](#open)）。

<a id="four"></a>
## 一、四件不同的事

| 事 | 从哪里读出 | 依据与配置 |
| --- | --- | --- |
| 客户端发送了分块正文 | 客户端自己的事件 `w_ev` 与已交给连接的字节 `c_out`。定义 `ChunkFacts.Began` | 客户端按严格文法发请求，分块与定长都可以（RFC 9112 6、7.1） |
| 代理读到并解码了哪些正文 | 正文未完时是请求对象中的读取器状态（`ChunkFacts.In_body`），读完后是已完成的请求 `s_lives` | `client_max_body_size` 默认 1 MiB，`ngx_http_request_body_chunked_filter` |
| 代理向上游写了什么 | 连接上的尝试 `u_att` 的文本，与实际写出的字节 `u_wire`。定义 `ChunkFacts.Attempt` | `proxy_request_buffering on`（默认）：读完才生成上游请求。`ngx_http_proxy_create_request` 写 `Content-Length` 与解码后的内容 |
| 源站读到了什么正文 | 源站自己的已完成请求 | 源站独立的读取规则，不引用代理的记录 |

**上游格式没有由客户端的格式推断。** 上游请求是定长，来自代理写出函数的规则（`NgxProxy.up_len`、`NgxProxy.up_text`），对定长与分块的客户端请求是同一条规则。模型中的源站保留了读分块正文的全部步骤；在这个组合中它们从不发生，这是定理 `ChunkWorld.no_origin_chunk`，不是限制。

关闭 `proxy_request_buffering` 时，nginx 可以边读边向上游写分块。这不是默认配置，属于配置差分，没有建模。

## 二、复用与新增（D1-11 至 D1-14）

| 内容 | 已有（单客户端） | 本阶段 |
| --- | --- | --- |
| 分块的读取、等待、读完、丢弃、拒绝 | `NgxChunk.chunk` | 沿用，没有新的规则 |
| 代理在分块执行中的全部步骤 | `NgxProxyChunk.pbody` | 沿用 |
| 源站在分块执行中的全部步骤 | `NgxChunk.body_step` | 沿用 |
| 内容字节与编码字节的区分 | `NgxContent`、`NgxBodies` | 沿用 |
| 共享连接池上的分块正文 | 没有 | `PoolChunk.brun`、`PoolChunk.chunks_on` |
| 多客户端、代理、多个源站的共同历史 | D1-A 的 `RefuseWorld.phist_r`，不含分块 | `ChunkWorld.phist_c` |
| 四处正文之间的对应 | 单客户端的 `ChunkPass.body_kept` | `ChunkFacts.client_read`、`ChunkFacts.proxy_wrote`、`ChunkFacts.origin_read`、`ChunkFacts.one_body` |

已有的单客户端语义见 [DELTA-III-C](delta-iii-c.md) 与 [DELTA-III-C2](delta-iii-c2.md)。

## 三、共同历史（D1-17）

`ChunkWorld.phist_c` 是逐步的执行，一步是某个客户端、代理替某个客户端、或某条连接对面的源站做一步。它不是与拒绝模型并列的另一套：

| 关系 | 定理 |
| --- | --- |
| D1-A 的每个执行都是 `phist_c` 的执行，状态相同 | `ChunkWorld.phist_chunks` |
| 新模型的一步，要么是 D1-A 的步骤，要么是某个客户端一侧或某个源站的分块步骤 | `ChunkWorld.step_kinds_c` |
| 在下面的条件 `Sendable` 之内，新的步骤只出现在代理的客户端一侧，不改动连接、源站、客户端的状态与事件 | `ChunkWorld.new_is_proxy` |
| 代理替一个客户端读分块正文时，不改动任何上游连接、借出记录与其他客户端 | `PoolChunk.chunk_apart` |

所以拒绝、丢弃、HTTP/0.9 形式、连接的借出与归还，都与分块正文处在同一个执行中。机制前提仍只有 `PoolView.Alone`，没有新的前提。

<a id="conditions"></a>
**条件 `Sendable`。** 它说代理为之借出连接的每个请求都能转发，而且来自分块的内容长度小于 $2^{63}$（`ChunkWorld.Sendable`）。第一部分由模型推出，只要求配置的上游名字能写进字段行，第二部分只约束分块的内容（`ChunkWorld.sendable_sized`）。因此它归结为客户端消息的性质：每条消息的内容短于 $2^{63}$ 字节即可（`ChunkFacts.sendable_told`）。这就是已登记的 DELTA-O41，本阶段没有新增条件。默认的 1 MiB 上限在读取器中有对应规则（`CutLarge`），由它推出这个条件仍属 DELTA-O41。

<a id="records"></a>
## 四、差分记录

共同范围：nginx `release-1.31.10`（`6c42faed`），`BL-NGX-NGX/1` 的配置。B 是 `src/http/ngx_http_request_body.c`，P 是 `src/http/modules/ngx_http_proxy_module.c`，U 是 `src/http/ngx_http_upstream.c`。编号接 [D1-A 的 DR-6](delta-d1-a.md#records)。已有审查只到函数，本轮没有重新审查行号。

**DR-7　代理接收分块正文（D1-11）**

| 项 | 内容 |
| --- | --- |
| 角色及配置 | nginx 代理，`client_max_body_size` 1 MiB |
| 标准规则 | 接收方必须能解析分块编码（RFC 9112 7.1） |
| 实现选择或替换 | 复用标准规则，解析器带两处已登记的文法偏离（`Deviation.XChunked`）；可以分任意多次读取 |
| 源码位置 | B `ngx_http_request_body_chunked_filter`；`ngx_http_parse_chunked` |
| 转移定义 | `NgxChunk.chunk`，代理中为 `NgxProxyChunk.YChunk`，池中为 `PoolChunk.chunks_on` |
| 可达证据 | `ChunkTwo.chunks_beside` 的客户端 1、2 |
| 可提取事实 | 已解码的内容、每个内容字节在连接上的位置、这是客户端的第几个请求、消息从哪里开始（`ChunkFacts.mid_body`） |
| 未决假设 | 读取循环与 C 程序的对应是阅读依据；解析器本身有函数证明 |

**DR-8　缓冲后转换为定长（D1-12、D1-13）**

| 项 | 内容 |
| --- | --- |
| 角色及配置 | nginx 代理，`proxy_request_buffering on`，`proxy_http_version 1.1`，都是 1.31.10 的默认值 |
| 标准规则 | 传输编码只属于一段连接，中间方可以改变（RFC 9112 6.1） |
| 实现选择或替换 | 允许范围内的选择：正文读完以前不借用上游连接；写 `Content-Length` 与解码后的内容，不写 `Transfer-Encoding` |
| 源码位置 | U `ngx_http_upstream_init`（读完后进入）；P `ngx_http_proxy_create_request` |
| 转移定义 | `NgxProxy.PStart`（要求正文已读完）、`NgxProxy.up_text`、`NgxProxy.PWrite` |
| 可达证据 | `ChunkTwo.chunks_beside` 的第三个时刻：上游请求已经写出，源站还没有读到 |
| 可提取事实 | 写出的文本、它属于哪个客户端的哪个请求、实际写出的字节（`ChunkFacts.proxy_wrote`、`ChunkFacts.attempt_known`、`u_wire`） |
| 未决假设 | 内容长度小于 $2^{63}$（DELTA-O41） |

**DR-9　终止块与 trailer（D1-14）**

| 项 | 内容 |
| --- | --- |
| 角色及配置 | 同 DR-8 |
| 标准规则 | 分块正文以长度为 0 的块、trailer 段与空行结束；接收方可以丢弃 trailer 字段（RFC 9112 7.1.2、RFC 9110 6.5.1） |
| 实现选择或替换 | 允许范围内的选择：越过 trailer，不保存也不转发 |
| 源码位置 | `ngx_http_parse_chunked` 的 trailer 状态；P `ngx_http_proxy_create_request` |
| 转移定义 | 分块解码到达终点 `NgxContent.DFin`；trailer 字节不是内容字节 |
| 可达证据 | 终止块见 `ChunkTwo.chunks_beside` 的客户端 1，trailer 段为空。**没有 trailer 非空的实例** |
| 可提取事实 | 请求在连接上的终点含终止块（`ChunkReads.IsMessage`）；代理写出的与源站读到的请求都没有 trailer（`ChunkFacts.proxy_wrote`、`ChunkFacts.origin_read`） |
| 未决假设 | 同 DR-7 |

**DR-10　拒绝正在读取的正文（D1-15）**

| 项 | 内容 |
| --- | --- |
| 角色及配置 | nginx 代理，默认上限 |
| 标准规则 | 内容过大可以答 413（RFC 9110 15.5.14），格式错误可以答 400 |
| 实现选择或替换 | 允许范围内的选择：内容超过 1 MiB 给 413；编码开销过大或格式错误给 400；之后关闭 |
| 源码位置 | B `ngx_http_request_body_chunked_filter` |
| 转移定义 | `NgxChunk.CRefuse` 的 `CutLarge`、`CutFrames`、`CutBad`，池中为 `PoolChunk.Cuts` |
| 可达证据 | 代理一层：`ChunkTwo.bad_beside`，在多客户端实例终点的连接池上，另一个客户端的块长度不合法，状态 400。**联合执行中没有实例**，见下文 |
| 可提取事实 | 拒绝的状态；没有为它借用连接，没有写出它的任何字节，以后也不会（`PoolChunk.cut_unsent`）；答复是相应的错误页（`PoolChunk.cut_answer`） |
| 未决假设 | 规则是阅读依据，允许拒绝不表示一定拒绝 |

**DR-11　正文未完时中止（D1-15）**

| 项 | 内容 |
| --- | --- |
| 角色及配置 | nginx 代理 |
| 标准规则 | 正文没有收完的请求是不完整的（RFC 9112 8）；服务器可以先答复再关闭 |
| 实现选择或替换 | 复用标准规则：客户端离开或连接关闭时，读取停止，不向上游发送 |
| 源码位置 | B `ngx_http_read_client_request_body_handler` |
| 转移定义 | `NgxSide` 的 `NGone`、`NShut` 等，与定长正文相同 |
| 可达证据 | 停在正文中间的时刻见 `ChunkTwo.chunks_beside` 的客户端 2；客户端离开以后的状态见单个代理的 `ChunkRun.half_proxy` |
| 可提取事实 | 停止以后，已到达而没有取用的内容保持等待（`NgxBodies.abandoned_stays_pending`）；没有上游请求（`PoolChunk.stopped_unsent`） |
| 未决假设 | 超时的时刻没有建模 |

**DR-12　分块正文与连接处置（D1-17）**

| 项 | 内容 |
| --- | --- |
| 角色及配置 | nginx 代理，默认的上游连接缓存 |
| 标准规则 | 持久连接（RFC 9112 9.3） |
| 实现选择或替换 | 复用标准规则。由 DR-8，读取正文的客户端不占用上游连接，别的客户端可以照常取用 |
| 源码位置 | 取用与放回同 [D1-A 的 DR-5](delta-d1-a.md#records) |
| 转移定义 | `NgxProxy.PReuse`、`NgxProxy.PKeep`；`PoolChunk.chunk_apart` |
| 可达证据 | `ChunkTwo.chunks_beside`：客户端 2 停在正文中间，客户端 1 使用客户端 0 用过的连接 |
| 可提取事实 | 借出记录 `PoolLoans.loans`；每次借出对应已读完的请求（`PoolChunk.body_loans`、`PoolChunk.reading_loan`） |
| 未决假设 | `PoolView.Alone` |

**拒绝正文在联合执行中是否可达。** 联合执行的客户端按严格文法发请求，所以格式错误的正文（`CutBad`）预期不可达，没有证明。超过 1 MiB 的正文与很碎的分块都符合严格文法，`CutLarge`、`CutFrames` 预期可达，没有构造实例，因为需要兆字节级的具体计算。两者合并登记为 DELTA-O71。按评审意见，这里以代理一层的独立实现依据代替：`ChunkTwo.bad_beside` 的前提只是连接池的状态，不含客户端的规则。

<a id="identity"></a>
## 五、正文与事务身份（D1-16）

| 定理 | 内容 | 条件 |
| --- | --- | --- |
| `ChunkFacts.client_read` | 代理读完的客户端 k 的第 i 个请求，就是 k 发出的第 i 个请求：起点、长度与内容都相同，不论定长还是分块 | 函数模型的合同 |
| `ChunkFacts.proxy_wrote` | 代理为它写出的上游请求没有 `Transfer-Encoding`，没有 trailer，正文就是那份内容 | 另加上游名字非空、`Sendable` |
| `ChunkFacts.origin_read` | 源站在一条连接上读完的第 j 个请求，是代理在那里写出的第 j 个，边界与内容都相同，并给出客户端与它的请求 | 同上 |
| `ChunkFacts.one_body` | 从源站读到的请求，经借出记录的第 j 项，回到客户端、请求次序与客户端发出的内容 | 同上 |
| `PoolChunk.lent_content` | 每个上游请求的正文，是客户端连接上全部内容位置的字节 | 只要求池的执行 |
| `ChunkWorld.made_known_c`、`ChunkWorld.made_one_c`、`ChunkWorld.fact_stays_c` | D1-A 的“每个最终响应恰好有一个产生者，以后不变”在含分块的执行中仍成立 | 无 |

`one_body` 说的是已经由源站读完的请求，所以它不是“所有正文都一致”的结论：停在中途的正文不在其中，响应正文也不在其中。

<a id="partial"></a>
## 六、有限前缀与来源事实（D1-18、D1-19）

`ChunkFacts.mid_body` 对代理正在读的分块正文，从当时的状态给出：

- 已解码的内容，等于起点到当前读取位置之间的内容字节；
- 它是客户端的第几个请求，消息从连接的哪里开始；
- 没有为它借用任何连接，没有写出它的任何字节；
- 如果此时已有对它的最终响应，产生者是代理自己。

它不使用 `Sendable`，也不引用以后的步骤。`ChunkFacts.moment_body` 说明执行的任意前段仍是执行，停在那里时这些事实照样成立。

已到达的内容在每个时刻恰好是三类之一：已处理、等待、已丢弃（`NgxBodies.content_conserved`，对池中的每个客户端由 `PoolChunk.body_side` 适用）。没有到达的字节不属于任何一类，不能记成“等待”。

| 需要的事实 | 产生它的步骤 | 读取定义 |
| --- | --- | --- |
| 客户端已发送到哪里 | 客户端写出 | `c_out`；尚未写出的是 `c_left` |
| 代理收到、解码到哪里 | 读取、`NgxChunk.chunk` | 收到的是 `s_got`；解码位置是读取器的 `stands_k`；取用的区间在 `s_octs` |
| 正文内容取自哪里 | 读取器取用 | `NgxContent.ContentBytes`、`NgxContent.ContentOrigin` |
| 代理实际写出到哪里 | `NgxProxy.PWrite` | `u_wire`。`a_text` 是要写的文本，不能代替已写出的部分 |
| 替谁写出 | 借出连接 | `PoolLoans.loans`，含义由 `PoolChunk.body_loans` 给出 |
| 源站读到哪里 | 源站读取 | 源站的 `s_got`、`s_lives` |
| 正文未完 | 任意时刻 | `ChunkFacts.In_body`；源站没有对应请求 |

## 七、非空执行（D1-18）

`ChunkTwo.chunks_beside` 是从初始状态开始的一个 `phist_c` 执行，三个客户端，一条上游连接：

| 时刻 | 状态 |
| --- | --- |
| 1 | 客户端 0 的 `HEAD` 已得到响应，连接空闲 |
| 2 | 客户端 2 的分块 `POST` 写出 66 字节中的 59 个。代理解码了 1 个内容字节，另 1 个已到达、等待。连接仍然空闲 |
| 3 | 客户端 1 的同样的 `POST` 已读完，上游请求已用定长写在客户端 0 用过的连接上，源站只读完一个请求，客户端 1 没有响应。客户端 2 不变 |
| 4 | 源站作答，客户端 1 读完响应，连接放回。借出记录是 `[(0, 0); (1, 0)]`。客户端 2 仍停在正文中间 |

评审要求的四项：

| 要求 | 实例 |
| --- | --- |
| 正常完成的分块交换 | 客户端 1，时刻 4 |
| 正文处理尚未完成的有限前缀 | 客户端 2，时刻 2 至 4 |
| 与多客户端连接生命周期共存 | 同一个执行 |
| 读写位置、事务身份与正文来源的提取 | `ChunkTwo.chunks_told`：把第五、六节的一般定理用在时刻 4，前提全部满足 |

`ChunkTwo.bad_beside` 是代理一层的执行，见 DR-10。

<a id="sd22"></a>
## 八、SD 2.2 的六项接口与剩余覆盖（D1-19、D1-20）

只核对本轮新行为涉及的部分，四栏含义同 [D1-A 第七节](delta-d1-a.md#sd22)。最后一栏不是本轮的验收内容。

| 接口 | 表达 | 提取 | 实例 | 一般对应 |
| --- | --- | --- | --- | --- |
| `FSTake.Registers22` | 能。D1-A 登记的缺口已由 DELTA-O66-A 解决（[FS-S12](fs-s12.md)），见[下文](#many)。分块本身没有带来新的缺口 | 能。替谁发送：`PoolChunk.body_loans`；响应取自哪里：`RefuseWorld.made_by`，由 `ChunkWorld.made_for_c` 对到借用 | 有 | 未证，DELTA-O70 |
| `FactConn.Own_tags` | 能 | 能。源站为第几个请求作答取自它自己的计数，由 `ChunkFacts.origin_read` 对到客户端的请求 | 有 | 未证，DELTA-O70 |
| `LineDuty.inter_ok` | 能 | 能。读正文时代理可以写 `100 Continue`（`NgxSide.NHundred`），记录为中间响应，与最终响应分开 | 没有含 100 的实例，只在空的情形上满足 | 未证，DELTA-O70 |
| `FactWhole.SeenW` | 能 | 能。停在正文中间时，方法已在请求对象中 | 有，方法是 `HEAD` 与 `POST` | 未证，DELTA-O70 |
| `FSTake.r_soon` | 不涉及 | 两段都是 HTTP/1.1，恒不成立 | 不涉及 | 不涉及 |
| `FSPledge.Misbound` | 能 | 能。正文未完的请求不在 `s_lives` 中，没有终点；读完的请求给出起点与长度（`ChunkFacts.client_read`） | 有，两种情形在同一执行 | 未证，DELTA-O70。分块解析有文法偏离，不能直接引用标准规则下的结论 |

**E1 至 E5**（[FS-S10-C](fs-s10-c.md)）：

| 事实 | 本轮的状态 |
| --- | --- |
| E1 响应编号所指的请求就是生成它时所在的请求 | 可提取。正文未完时给出的最终响应，编号是已读完的请求数（`ChunkFacts.mid_body`）。到 `FSCandAsk.Numbered` 的对应待证 |
| E2 没有 `Method_open` | 本轮的新行为不涉及：读正文时方法已经读完。整个执行仍待证，原因同 D1-A |
| E3 没有 `Ill_formed` 的响应 | 待证，原因同 D1-A |
| E4 代理自产与转发可以区分 | 已证：`ChunkWorld.made_one_c` |
| E5 读取规则满足 `Solid` | 待证。D1-A 引用的 `RefuseRun.refusing_solid` 没有对分块正文的读取核对过 |

<a id="many"></a>
**多客户端的对接依据。** DELTA-O66-A 的结论是 SD 2.2 原有的组合结构够用，只需取多客户端的实例：`FSManyNine`（[FS-S12](fs-s12.md)），实现侧的对应关系是 `FSManyNine.ManyRegisters`。本文按它的陈述核对，模型没有加载它。它要求保留的四项，在 `phist_c` 中都直接存在：

| 需要同时保留 | 本模型中的事实 |
| --- | --- |
| 上游请求代表哪个客户端的哪个请求 | `PoolLoans.loans` 的每一项就是（客户端，请求次序），没有压缩成单个客户端 |
| 源站为哪个请求生成响应 | 源站自己的编号，连同这条连接的全部历史 |
| 代理实际从哪个响应取材 | `RefuseWorld.made_by`；逐字节的说明在含分块的执行中仍成立，分块步骤本身不向客户端写任何字节（`ChunkFacts.each_octet_c`） |
| 客户端实际用于哪个请求 | 每个客户端自己的 `w_ev`、`w_cl` |

`ManyRegisters` 推出每个客户端视角的 `Registers22`，反方向没有证明（[单向性](fs-s12.md#oneway)），所以 DELTA-O70 须直接证明整体的对应，不能逐个客户端分别证明后合并。本轮没有发现新的接口缺口。

<a id="o52"></a>
### DELTA-O52 的剩余覆盖（D1-20）

DELTA-O52 的剩余部分原文是“把分块的上游请求纳入多客户端执行”。核对结果分两条：

1. **客户端的分块请求已纳入。** 代理把它转换后发给源站，整个过程在 `phist_c` 中。
2. **分块的上游请求在默认配置下不可达。** 在 `Sendable` 之内，源站从不进入分块读取（`ChunkWorld.no_origin_chunk`），因为代理总是写定长。源站的分块步骤仍留在模型中，供会转发分块的代理（HAProxy）使用。

所以执行语义的覆盖在 DELTA-O41 的条件之内已经补齐。**这不改变裁决**：含拒绝、含分块的执行都还没有安全结论，见 DELTA-O66-B 与 DELTA-O70。

<a id="open"></a>
### 登记的义务

正式条目在[目标登记](research-goals.md#obligations)。

| 义务 | 内容 | 性质 |
| --- | --- | --- |
| DELTA-O70 | `phist_c` 的每个执行满足 SD 2.2 各接口的一般对应，并由此得到归属与边界的裁决。包含分块读取规则的 `Solid` | 证明，P1。目标是 `ManyRegisters`（DELTA-O66-A），没有其他 FS 依赖 |
| DELTA-O71 | 联合执行中拒绝正在读取的分块正文：`CutLarge`、`CutFrames` 的实例，以及严格客户端不会触发 `CutBad` 的证明 | 评审拆为 P0、P0、P1；前两项已由 [DELTA-D2-A](delta-d2-a.md#o71) 完成 |
| DELTA-O41（已有） | 由默认的 1 MiB 上限推出分块内容长度小于 $2^{63}$ | 证明，P1 |
| DELTA-O42（已有） | 没有读完的分块正文。本轮给出了代理一侧的起点、已解码内容与没有上游请求；块长度过大时拒绝的时刻、C 程序的对应仍缺 | 部分推进 |

仍不在模型内：任意字节的客户端（DELTA-O61）、非默认的 `proxy_request_buffering off` 与 `client_max_body_size`（配置差分，第三阶段）、分块的响应正文的新增覆盖（不是本轮内容）、C 程序与函数模型的对应（IV-O606，暂停）。

## 九、四个基本问题

1. **新的安全知识。** 代理缓冲正文时，一个客户端停在正文中间不占用共享连接，也不留下任何上游字节；另一个客户端同时复用这条连接，事务身份不受影响。源站读到的定长请求，可以一路对回到客户端用分块发送的那个请求。
2. **适用范围。** nginx 1.31.10 作代理与源站，默认的请求缓冲，HTTP/1.1，配置了 `upstream` 连接缓存，客户端与连接数量没有上限，客户端按严格文法发请求，分块内容短于 $2^{63}$ 字节。
3. **证明与依据。** 列出定理名的结论由 Rocq 证明。读取循环、上限、错误页、写出函数的选择、`Alone`，来自源码阅读。没有做实验。
4. **哪些假设可能改变结论。** 关闭请求缓冲会改变第一节的第三行，也会使“停在正文中间没有上游字节”不成立。`Alone` 若不成立，归属没有依据。DELTA-O41 若不成立，只影响超长的内容。

## 十、评审问题

| 问题 | 回答 |
| --- | --- |
| 新增了哪些真实行为 | 多客户端共享连接池时：分块正文的逐步读取与等待、转换为定长、正文未完时的停止与拒绝，与已有的拒绝和连接复用共存 |
| 源码依据是否充分 | 沿用 DELTA-III-C 已评审的规则，没有新增程序行为的假设。依据以阅读为主，强度见第四节 |
| 能否独立地与其他角色组合 | 代理一层（`PoolChunk`）不提源站；源站使用独立的 `NgxChunk.body_step`，可以读分块；两者只在 `ChunkWorld` 中通过字节相连。`no_origin_chunk` 与 `origin_read` 是 nginx 接 nginx 的结论 |
| 同一执行与它的前缀能否恢复事实 | 能，见第六节 |
| 目标域还缺什么 | 第八节末尾的各项，以及到 `ManyRegisters` 的对应（DELTA-O70） |

总裁决不变：[SK-Q3、SK-Q4](research-goals.md#verdicts) 的 `BL-NGX-NGX/1` 仍为 OPEN。

## 十一、文件与复核

| 文件 | 内容 |
| --- | --- |
| `implementations/pair/PoolChunk.v` | 共享连接池的代理读分块正文：不改动连接，借出记录，停止与拒绝 |
| `implementations/pair/ChunkWorld.v` | 多个客户端、代理与多个源站的共同历史；嵌入；条件 `Sendable` |
| `implementations/pair/ChunkFacts.v` | 四处正文的事实与对应；正文中间的时刻 |
| `implementations/pair/ChunkTwo.v` | 实例 |

为重用而放宽的已有引理（陈述只变一般，原有结论作为推论保留）：`PoolMade`、`RefuseWorld` 的若干引理，`PoolRefuse.sight_wide`，`PoolLinked` 的三条按步引理，`NgxProxyChunk.life_content`，`ChunkPass.side_made`，`NgxChunkNormal` 的实例引理。

复核：`bash scripts/check-iv-pair.sh`（新增两项独立性检查）、`python3 scripts/check-readme-theorems.py`。实际结果与未跑的项目写在 PR 中，以同一提交的 GitHub 完整检查为准。
