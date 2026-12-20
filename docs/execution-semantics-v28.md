# ES-VI-E2-A：流式转发与前缀语义（ES271–ES280）

ES-VI-E1 到 E1-C（[`execution-semantics-v25.md`](execution-semantics-v25.md) 到 [`execution-semantics-v27.md`](execution-semantics-v27.md)）都在完整缓冲下工作：HTTP/2 一侧先交付完整请求，再翻译、再提交到后端。E1-C 的审阅指出了它留下的边界：具体后端提交与 ES250 派发事件之间没有逐步的时间对应，提交时请求尚未完整的情况没有覆盖。本轮把接收、翻译、写入重叠起来，研究尚未完成的执行前缀能给出哪些保证。

核心问题：请求还没有接收完整时，已经写给后端的内容与请求最终完成后的翻译结果是否一致？

本轮的做法：
- 通用模型参数化在请求验证与翻译上，翻译合同（`Mono`、`PrefixC`、`CompleteC`）是独立定义的前提，不写进状态，也不预设所有翻译满足；
- 证明一类翻译（首部决定的翻译，`HDet`）满足合同，并在 HTTP/2 → HTTP/1.1 的具体翻译上实例化；
- 给出不满足合同的具体翻译，其中包括 ES250 的 HTTP 实例所用的翻译 `t_base`；
- 五个执行事实分开建模，只要求正常完成路径上的最终等价；中止留给 E2-B；
- 不要求流式执行逐步投影到 ES250，而是证明完成后的观察等价，并说明哪些步骤可以隐藏。

新文件：
- `theories/ESStream.v`：通用流式联合执行、合同、不变量与主定理（ES271–ES278、ES280，INV161–INV169）；
- `theories/ESStreamH2.v`：HTTP/2 → HTTP/1.1 实例、分离结果、非空实例与边界见证（ES273、ES274、ES277、ES279，INV170）。

ES01–ES270、INV01–INV160 与 IP v1.0 都没有改动。不变量见 [`inv-v17.md`](inv-v17.md)。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES271 流式联合状态 | 每个请求一条记录：验证过的首部、已接收的正文、已翻译的字节、已写入的字节、最终请求、提交标志、后端连接。每条后端连接记录按分配顺序排列的请求；连接上的字节是这些请求已写入字节的拼接 | `ESStream.rq`、`ESStream.sst`、`ESStream.s0`、`ESStream.cstream` |
| ES272 五类事实与八种事件 | 开始接收（`EStart`）、首部验证（`EHead`）、正文到达（`EData`）、翻译（`EConv`）、开始写入（`EAssign`，选定后端连接）、写入（`EWrite`）、完整接收并验证（`EEnd`）、后端提交（`ECommit`）。五个事实分别是记录存在、首部已验证、已分配连接、最终请求存在、提交标志。它们之间只有“提交 ⇒ 完整 ⇒ 首部已验证 ⇒ 已开始”与“开始写入 ⇒ 首部已验证”这几条蕴含，其余都不成立（ES279） | `ESStream.sev`、`ESStream.sstep`、`ESStream.facts_order` |
| ES273 部分请求与合法完成 | 部分请求是（首部，已接收的正文）。合法完成是首部相同、正文延长它的已验证请求（`PComp`）。实例中，首部验证 `hv` 是 `H2Msg.project` 加上只读首部段的守卫，最终验证 `fin` 加上尾部段守卫与 content-length 检查。先首部验证再最终验证，恰好等于整条消息上的 `H2Msg.accept`；每个被接受的消息都通过了首部验证 | `ESStream.PComp`、`ESStream.FinC`、`ESStreamH2.hv`、`ESStreamH2.fin`、`ESStreamH2.fin_accept`、`ESStreamH2.accept_head` |
| ES274 前缀翻译与增量写入 | 完整翻译 `Tf`、部分翻译 `Tp`。翻译合同：`Mono`（部分翻译随正文单调）；`PrefixC`（p ≼ q ⇒ Tp(p) ≼ Tf(q)）；`CompleteC`（正文完整时两者相等）。`EConv` 把部分翻译更新为 `Tp h (已接收正文)`，`EWrite` 只能写已翻译的部分 | `ESStream.Mono`、`ESStream.PrefixC`、`ESStream.CompleteC`、`ESStream.sstep` |
| ES275 三种进度 | 已写入 ≼ 已翻译 ≼ Tp(首部, 已接收)；请求完整后，已翻译与已写入都 ≼ Tf(最终请求) | `ESStream.progress` |
| ES276 原始身份与派发身份 | 原始身份是请求键；派发身份是（后端连接，连接上的位置）。每个请求至多在一条连接上的一个位置，派发身份一旦确定就不变 | `ESStream.disp`、`ESStream.disp_unique`、`ESStream.disp_inj`、`ESStream.disp_stable` |
| ES277 输出单调 | 首部决定的翻译（`Tf q = 首部字节 ++ 正文`）满足三条合同。每一步、每条有限执行都只延长每条后端连接上的字节。实例：content-length 原样复制且尾部段不并入首部时，`serialize` 是首部决定的。分离：content-length 由数据计算（`t_base`，ES250 的 HTTP 实例所用）或尾部段并入首部（`t_merge`）时，任何满足 `PrefixC` 的部分翻译在请求完成之前都到不了首部块的末尾，更不能包含正文字节 | `ESStream.hdet_contract`、`ESStream.prefix_completion`、`ESStream.cstream_step`、`ESStream.cstream_run`、`ESStreamH2.hdet_verbatim`、`ESStreamH2.verbatim_contract`、`ESStreamH2.base_not_prefixc`、`ESStreamH2.merge_not_prefixc` |
| ES278 正常完成时的条件等价 | 已提交请求写入的字节就是它的完整翻译，且最终请求是首部与已接收正文的合法完成。完整但未提交的请求总能通过“翻译、写完、提交”三步完成。一条连接上的请求都已提交时，连接上的字节等于完整缓冲对同一提交序列的输出；两个这样的状态只要提交序列与最终请求相同，观察就相同。完整缓冲是流式执行的特例，在完成前不写任何字节 | `ESStream.commit_full`、`ESStream.finish`、`ESStream.cstream_done`、`ESStream.obs_equiv`、`ESStream.fb_is_stream`、`ESStream.fb_no_early` |
| ES279 请求未完成时已开始写入的实例 | POST /a（content-length 2）在完整之前，首部与一个正文字节已写到后端连接 0；GET /b 晚开始，却先完成并在连接 1 上提交；随后 POST 完整（尚未提交），最后写入的字节恰是完整缓冲的 `serialize t_verbatim q1`，q1 是 `accept` 对整条消息给出的请求 | `ESStreamH2.es279` |
| ES280 主定理 | 在翻译合同下，对初始状态出发的每条有限执行：不变量；五个事实的顺序；三种进度；每条连接上每个字节的来源；派发身份唯一；正常完成时写入等于完整翻译且总能完成；连接上全部提交时等于完整缓冲输出；任何后续执行只延长已接收正文、已写入字节与连接字节，已提交的请求不再改变，派发身份不变。实例：`t_verbatim` 一类的翻译 | `ESStream.Concl280`、`ESStream.es280`、`ESStreamH2.es280_h2` |

边界见证：`ESStreamH2.stream_outruns`（第 5 节）。INV161–INV170 见 [`inv-v17.md`](inv-v17.md)。

## 1. 五个执行事实

| 事实 | 状态中的表示 | 由哪个事件建立 |
| --- | --- | --- |
| 请求已开始接收 | `s_rq s i` 有记录 | `EStart` |
| 首部已验证 | `r_h = Some h` | `EHead`（`hv` 接受首部段） |
| 后端已开始写入 | `r_be = Some b` | `EAssign`（连接 `b` 上所有已分配请求都已提交） |
| 请求已完整接收并验证 | `r_q = Some q` | `EEnd`（`fin` 接受） |
| 后端已完成请求提交 | `r_cm = true` | `ECommit`（已写入 = `Tf q`） |

`facts_order` 只给出必要的蕴含。`es279` 证明“开始写入但未完整”“完整但未提交”都可达，所以这些事实不能合并成一个完成标志。

## 2. 翻译合同与适用条件

`PrefixC` 是本轮要求的核心性质 p ≼ q ⇒ T_partial(p) ≼ T_full(q)。它是关于翻译的独立前提，不由模型自动给出：

- 充分条件：首部决定（`HDet`），即完整翻译是“只依赖首部的字节”后接正文。`hdet_contract` 由它推出三条合同。
- 具体实例：`serialize t` 在 `tp_body t = BfClVerbatim` 且 `tp_trailers t ≠ TrMergeIfSafe` 时首部决定（`hdet_verbatim`），例如 `t_verbatim`。
- 不满足的具体翻译：
  - `t_base`（content-length 由数据计算）：完成 "a" 与 "aa" 在 content-length 的数字处分歧，任何同时是两者前缀的输出都停在首部块之内（`base_no_stream`、`base_not_prefixc`）。
  - `t_merge`（尾部段并入首部）：有无尾部段的两个完成在首部块内分歧（`merge_not_prefixc`）。

分块编码（`BfChunked`）没有在本轮建模：`serialize` 的分块形式是一个块，流式的分块输出按 DATA 边界分块，两者字节不同，只可能在后端读出的观察层相等。这一项登记在第 6 节。

## 3. 与完整缓冲和 ES250 的关系

ES250 要求完整交付后才提交，流式执行有 ES250 无法逐步表示的中间状态。本轮不做逐步投影，而是：

- **可以隐藏的内部步骤**：`EData`、`EConv`、部分 `EWrite`，以及请求完成之前的任何写入进度。
- **必须保持的可观察事件**：每条后端连接上的提交序列、每个已提交请求的最终请求、派发身份（连接与位置）、连接上的最终字节。
- **完成后的观察等价**：`cstream_done` 与 `obs_equiv`：一条连接上的请求都已提交时，它的字节只由提交序列与最终请求决定，等于完整缓冲的输出。
- **完整缓冲是特例**：`fb_is_stream`、`fb_no_early`。
- **与 ES250 的条件对应**（INV170，`ESStreamH2.inv170`）：在 `t_verbatim` 一类翻译下，已提交请求写入的字节就是 `serialize t (accept p fs [b] tr)`，即完整缓冲翻译 `accept` 给出的请求。ES250 的 HTTP 实例用 `t_base`，它不满足 `PrefixC`，所以 ES250 只与“正文在完成前不写”的执行对应。

## 4. 主要证明

- `sinv_step`：按事件分八种情况。`EConv` 用 `Mono`：旧的翻译是某个已接收前缀的翻译，新的翻译是整个已接收正文的翻译，所以已写入仍是已翻译的前缀。`EEnd` 用 `FinC`：最终请求的首部与正文就是记录中的首部与已接收正文。`EAssign` 要求连接空闲，因此每条连接上除最后一个外的请求都已提交（`CnInv`）。
- `step_mono`：每一步只改一个请求的记录（`ev_id`），只给一条连接追加一个尚未写入的请求；记录上的已接收正文、已写入字节只延长，已提交的记录不变。
- `cstream_step`：连接上除最后一个外的请求已提交、不再改变，最后一个只延长，所以连接字节只延长（`fm_prefix`）。
- `finish`：`CompleteC` 使翻译整个正文得到 `Tf q`；已写入是它的前缀，写完剩下的长度后就可以提交。

## 5. 边界：写入超前于最终验证

`stream_outruns`：首部声明 content-length 2，到达三个正文字节，前端把翻译出的首部与三个字节都写给后端。此时：
- 连接 0 上的字节是 `hb tv q1 ++ "hix"`；
- 对这个首部段，`accept` 可能给出的任何请求的翻译都不以这些字节为前缀；
- 任何尾部段下最终验证都失败，请求永远不会完成。

本轮的正常完成结论不受影响（这个请求不会完成），但它说明：在流式执行中，最终验证（content-length、尾部段）发生在字节已经写出之后。已写字节如何处理、连接能否继续使用，属于 E2-B。

## 6. 证明状态与剩余义务

| 义务 | 状态 | 说明 |
| --- | --- | --- |
| 前缀保持的适用条件 | 已证（充分条件与两类反例） | 首部决定是充分条件；`t_base`、`t_merge` 不满足 |
| 正常完成时与完整缓冲等价 | 已证 | `commit_full`、`finish`、`cstream_done`、`obs_equiv` |
| 中止：已写前缀与连接复用 | 未做 | E2-B，复用 `ESAbort`、`ESClose`；`stream_outruns` 是起点 |
| 写入时检查可完成性（例如增量的 content-length 检查） | 未做 | 现在的模型允许写出没有合法完成的部分请求的翻译 |
| 分块编码的流式输出 | 未做 | 只能在后端读出的观察层与完整缓冲比较 |
| 与 ES250 的逐步对应 | 不声称 | 只有完成后的观察等价与完整缓冲特例 |
| 与字节级 HTTP/2 帧、流量控制的连接 | 未做 | `EData` 是任意字节块，没有与 `ESBi` 的 DATA 帧、窗口相连 |
| 提前响应 | 未做 | E2-C |
| 一条后端连接上的流水线 | 不建模 | 连接在当前请求提交前不分配给下一个请求 |

## 7. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **最终验证晚于写出**（`stream_outruns`）。流式转发的前端若只在 END_STREAM 时检查 content-length，就可能已经把超过声明长度的正文写给后端；多出的字节在后端看来是下一条请求的开头。实现是否在写出每个 DATA 之前检查累计长度，是检查的切入点。
- **按数据计算 content-length 的翻译不能流式**（`base_not_prefixc`）。如果实现在收齐正文之前就写出了 content-length，那么它写出的值不是由数据计算的，而是来自别处（客户端的 content-length 或猜测），这正是两种翻译分歧的地方。
- **尾部段并入首部不能流式**（`merge_not_prefixc`）。首部已经写出后到达的尾部段，要么被丢弃，要么以别的形式发送；实现在流式与缓冲两种模式下对尾部段的处理可能不同。
- **首部验证通过不等于请求有效**（`accept_head` 只有一个方向）。开始写入只要求首部验证；尾部段的字段检查与 content-length 一致性在结束时才做。
- **完成顺序不是开始顺序**（`es279`）。后开始的请求可以先完成、先提交；按开始顺序配对响应的实现与模型不一致。

## 8. 限制

- 通用模型的正文是任意字节块，没有与 HTTP/2 帧、HPACK、流量控制相连；
- 一个请求只有一种翻译；一条后端连接一次只承载一个未提交的请求；
- 只覆盖正常完成路径；中止、拒绝后的连接状态不在本轮；
- 首部决定只是 `PrefixC` 的充分条件；
- 实例的翻译是 `H2Trans.serialize`，不是 ES250 HTTP 实例所用的 nginx 转发 `fwd_of`；与 ES250 的对应是条件性的（第 3 节）；
- 只有安全性，没有活性（`finish` 只说完成总是可行）；
- 只在模型中证明，没有在任何实现上运行。

## 9. 后续

| 阶段 | 方向 |
| --- | --- |
| ES-VI-E2-B | 部分写入、中止与连接生命周期：已写前缀的处理、连接能否复用、写入时的可完成性检查 |
| ES-VI-E2-C | 提前响应与完整缓冲模型的条件等价 |
| ES-VI-E3 | HTTP/1.1 响应 → HTTP/2 流的反向映射 |
| ES-VI-F | 双向跨协议端到端 |
| ES-F | 总结、假设审计、冻结 |
