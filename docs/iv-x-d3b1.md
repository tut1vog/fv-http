# IV-X-D3-B1：定长请求的流式转发（IV741–IV770）

> HAProxy 可以在客户端的请求还没有到齐时，先向 nginx 写出它的头部和已经取得的正文。写出的字节来自当前这个请求，内容与次序不变，是由程序步骤推出的定理。客户端等到上游的 `100 Continue` 之后才发送正文的执行，在固定配置下能够构造出来。

- **IV770 的建议是结果 A，限于[下面冻结的执行域](#iv750)。** 定长请求的流式来源、内容与次序由模型推出，并且接上了 IV-X-D3-A 的 100 响应执行。等待裁决。
- **前缀关系不是前提。** `B_w(t) ⪯ B_r(t)` 没有写进任何一条步骤规则，它由 `HapFeedOut.body_prefix` 证明（[IV751–IV760](#iv751)）。
- **IV768 的见证成立，没有假设转发结果。** `HccFeedWit.waits_run` 中，100 到达客户端时，客户端还没有发出第二个请求的任何正文字节（[IV768](#iv768)）。
- **IV-O384 缩小，没有完全消除。** 有三处剩余最重要：请求未到齐时的 HCC 观察还没有构造（IV-O415）；nginx 模型不能在“正文后到”的请求之后继续使用同一条连接（IV-O416）；流式步骤本身是源码阅读得到的新前提 IV-O414（[IV769](#iv769)）。
- HCC v1、HF、HS 与 SD-II 的定义没有改动。

新文件在 `implementations/lifecycle/`：`HapFeed.v`（流式模型、投影、嵌入），`HapFeedOut.v`（写出的内容），`HapFeedSrc.v`（写出的来源），`HccFeed.v`（客户端、HAProxy 与 nginx 的时序，接到 HCC v1），`HccFeedWit.v`（见证）。

## 验收问题

1. **消除了哪些尚未证明的假设？** 在执行域内，“HAProxy 收到完整请求之后才开始转发”（IV-O384）不再是模型的限制。没有移出其他编号前提。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV749](#iv749)。比 IV-X-D3-A 多一条 IV-O414，并且 IV-O380 要用到正在到达的请求上。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 是 RFC 9112 §6 的消息正文与长度规则在流式转发中的安全性部分：对用 `Content-Length` 定界的请求，HAProxy 在正文到齐之前写给 nginx 的字节，始终是对应于该客户端请求的一条合法请求消息的开头，正文既没有改动，也没有与其他请求混在一起。没有证明正文最终会全部写出，这是活性。

与之相关的还有 RFC 9110 §10.1.1：代理收到带 `100-continue` 的完整头部后，应当立即给出最终状态，或者开始向下一跳转发请求行与头部。本轮只证明模型允许第二种做法并且能走到 100 返回（[IV768](#iv768)），没有证明 HAProxy 一定这样做。

## IV741：IV-O384 在现有定理中的依赖

| 位置 | 依赖 | 本轮的处理 |
| --- | --- | --- |
| `HapHtx.rec_of`、`HapHtx.D` | 只在解析状态为 `MDone` 时给出记录；`body_whole_b` 要求正文长度等于声明长度 | 增加 `HapFeed.so_far`：头部读完就给出消息，正文是已有的部分，没有结束标志。请求到齐时它就是 `D` |
| `HapBack.BAttach` | 流附着到后端连接时带着全部块，`hx_eom` 为真 | 步骤不变。附着时可以是部分消息，之后由 `CMore` 追加 |
| `HapOrigin.XRead`、`HapPtr.PRead` | 查询的是一个**固定的、已经完成的**客户端侧执行，因此没有“写出时正文还没到”这种时刻 | 两侧状态放进同一个步骤关系 `HapFeed.sstep` |
| `HapFwdRec`、`HapFwdObs`、`HapFwdRules`、`HapPartial.Ahead` | 建立在上面的执行上 | 不改，经投影使用 |
| `HapInterim`、`HccInterim` 与依赖它们的 HCC 定理 | 同上 | 不改，经 `HccFeed.to_interim` 使用 |

## IV742：三个时刻

三个时刻在 HAProxy 3.5.0 的源码中是分开的：

| 时刻 | 源码 | 模型 |
| --- | --- | --- |
| 请求头部被接受 | `mux_h1.c` 的 `h1_process_demux`：头部解析完就创建流，不要求正文 | `HapDemux.XLeave`，状态 `MData` 或 `MDone` |
| 决定转发 | `http_ana.c`：没有分析器等待正文。`http_wait_for_request_body` 只由 `option http-buffer-request` 或提到正文的规则启用 | `CRead` 之后的 `PTake` |
| 正文完成 | `h1_htx.c` 的 `h1_parse_msg_data`：取得最后一个字节时才设置结束标志 | `MDone`，消息的 `hx_eom` 才为真 |

写出一侧，`h1_process_mux` 在没有结束标志时停在 `H1_MSG_DATA`，等有新的块再继续。

## IV743–IV748：步骤

`HapFeed.sst` 包含客户端连接（已读完的请求、正在读的请求）与 `HapInterim` 的全部状态。

| 任务 | 步骤 | 内容 |
| --- | --- | --- |
| IV743 | `HapFeed.front`、`HapInterim.qst` | 请求侧缓冲区与通道的状态 |
| IV744 | `CWait`、`CMore` | 正文的一段到达：流还在等连接，或已经有连接 |
| IV745 | `CRead`、`COther` | 用头部和已有的正文建立流，然后写出头部 |
| IV746 | `COther` | 写出当前已有的块，粒度任意 |
| IV748 | `CMore` 的条件 | 新的一段交给两侧连接都指向的那个流 |

`CMore` 只规定新字节接在尚未写出的块之后。它不提到已经写出了什么，也不提到这些字节属于哪个请求。

**IV747：四种字节分开。** 对正在到达的正文：

| 字节 | 在模型中的位置 |
| --- | --- |
| 已收到 | `HapFeedSrc.had` |
| 已检查并交给流的正文，即 `B_r` | `d_data` |
| 写进后端输出缓冲区的正文，即 `B_w` | `HapFeedOut.body_put`，来自 `s_put` |
| 内核已经接受 | `b_sent`，是写入内容的前缀（`HapFeedOut.sent_order`） |

nginx 收到的是最后一项的前缀，它读取的又是所收到内容的前缀（`HccFeed.causal`）。

**源码与模型的两处差别。** `CRead` 不检查流对象是否已经建立，因此容许的执行比程序多。HAProxy 的零拷贝转发 `h1_fastfwd` 直接把正文放进服务器侧的输出缓冲区，模型把它写成“到达”与“写出”两步。

<a id="iv749"></a>
## IV749：前提

| 前提 | 内容 | 直接假设来源或内容正确？ | 去掉之后 |
| --- | --- | --- | --- |
| **IV-O414（新增）** | HAProxy 的流式步骤是 `HapFeed.sstep` | 否。规则只说新字节接在未写出的块之后，不含请求内容的比较，也不含前缀关系 | `HapFeed.embedding` 仍说明整体缓冲后转发的旧执行可以使用旧定理 |
| IV-O380（范围扩大） | 标志位与请求头部一致。这里也用于正在到达的请求（`HapFeedSrc.FlagsSeen`） | 否 | `B_w ⪯ B_r` 在 HAProxy 的状态内仍需要头部良好这一条件（`HapFeedOut.Goods`）；与客户端请求的对应不再成立 |

IV-O414 由源码阅读支持，没有 C 合同，也没有对真实程序的运行比较。IV-X-D3-A 的其他前提不变，见 [`iv-x-d3a.md`](iv-x-d3a.md)。

<a id="iv750"></a>
## IV750：执行域

- 客户端的请求用 `Content-Length` 定界，没有 Transfer-Encoding，不是 CONNECT；HAProxy 不改写正文。
- 一条客户端连接、一条后端连接，没有重试。
- 关于部分正文的定理要求正文还有剩余字节。`Content-Length: 0` 不属于这种情况，HAProxy 在头部结束时就设置结束标志。
- 接到 HCC v1 的定理要求 nginx 恰好接受两个请求，两个请求都已到齐，并且 100 由 nginx 生成。
- 不包括：分块正文、提前的最终响应、异常关闭、流在正文到齐前分离。

<a id="iv751"></a>
## IV751–IV760：内容与来源

以下条件下，请求 `q` 的正文还在到达，它的流已经有后端连接。

| 要求 | 定理 |
| --- | --- |
| `B_w(t) ⪯ B_r(t)` | `HapFeedOut.body_prefix` |
| 写出的正文来自当前请求：`B_r(t)` 是客户端第 n 个请求正文的前缀，n 是该连接上已完成的请求数 | `HapFeedSrc.feed_source`、`HapFeedOut.attached_now` |
| 分段写出不改变次序：后端连接上写入的内容，是先前各请求的完整文本，再加上“头部与 `B_r`”的一个前缀 | `HapFeedOut.now_put` |
| 已写出的内容不被后续步骤修改 | `HapFeedOut.put_grows` |
| 正常完成时，写出的正文等于收到的正文 | `HapFeedOut.body_all`、`HapFeedOut.end_put` |
| 同一后端连接上，先前的消息按请求次序排列 | `HapFeedOut.now_put` 中的 `Earlier` |
| 正文到齐之前，写出方不会结束这条消息 | `HapFeedOut.not_done` |
| 整体缓冲后转发的旧执行可以嵌入 | `HapFeed.embedding` |

**前缀关系是怎样得到的。** 部分执行可以按两种方式补齐，这两种方式从下一个正文字节开始就不同。旧定理对两种补齐分别成立，同一段已写出的内容因此是两个文本的共同前缀，也就不可能超出已经取得的正文。证明中只用到模型的步骤。

`HapFeedSrc.feed_source` 还说明，写出的内容是某条合法请求 `a` 的字节的真前缀，并且 `FwdCorr q a`。HAProxy 此时没有见到 `q` 的结尾。`a` 是关于已写出内容的陈述，不是程序掌握的信息。

## IV761–IV766：与已有模型的连接

| 任务 | 结论 | 定理 |
| --- | --- | --- |
| IV761–IV763 | 请求到齐时，流式执行就是 `HapInterim` 的执行，客户端侧相同，事件、消息与字节也相同，因此 D、W、R 的定理都适用 | `HapFeed.projection` |
| IV764、IV765 | HAProxy 还没有收齐请求时，nginx 已读的内容是先前消息加上当前请求 `a` 的一个前缀。nginx 正在读取的区间在这些字节之内 | `HccFeed.feed_ngx`、`HccFeed.feed_partial` |
| IV766 | 两个请求到齐后，执行满足 `HccInterim.IJoint`，含 100 的观察由 HCC v1 判定 | `HccFeed.to_interim`、`HccFeed.feed_observed` |

`HccFeed.grun` 是客户端、HAProxy 与 nginx 的同一条时间线。每个接收方只能取得发送方当时已经给出的字节。客户端何时发送由一个策略决定，策略可以依赖它已经收到的内容。

`feed_partial` 针对第三个请求在两侧都未读完的情况，它的前提没有构造具体见证。`feed_ngx` 的前提有见证（`HccFeedWit.waits_arriving`）。

## IV767：先写头部，再取得正文

`HccFeedWit.waits_run` 的时刻 `g1`：第二个请求的头部已经由 HAProxy 写出，并被 nginx 读完。HAProxy 与 nginx 都没有它的正文，因为客户端还没有发送。

<a id="iv768"></a>
## IV768：等到上游的 100 再发送正文

客户端的策略 `Waits` 规定：第一个响应之后出现 `100 Continue`，才能发送第二个请求的正文。

| 时刻 | 客户端已发送 | HAProxy | nginx | 客户端已收到 |
| --- | --- | --- | --- | --- |
| `g1` | 第一个请求，第二个请求的头部 | 头部已写出，正文为空 | 读完头部 | 第一个响应 |
| `g2` | 同上 | 100 已回传，正文为空 | 100 已写出，等待正文 | 加上 100 |
| `g3` | 加上正文 | 正文为空 | 同上 | 同上 |
| `g4` | 同上 | 正文已写出，最终响应已回传 | 读完正文，已回答 | 加上最终响应 |

- **这对该客户端是必然的。** `HccFeedWit.body_waits` 对使用这个策略的每个执行成立：HAProxy 只要取得了第二个请求的任何正文字节，100 就已经交给了客户端。因此，要求请求到齐才转发的模型到不了 `g2`。后一句是由前一句得到的论证，没有另外写成定理。
- **判定。** `g4` 上，客户端读取 0 到 3 个响应事件的四种观察都是 HCC v1 的 `Safe`（`HccFeedWit.waits_safe`）。
- **没有额外假设。** 见证中的每一步都由步骤规则给出，100 由 nginx 对该请求的 `Expect` 字段的检查产生。它们是函数模型的运行，没有向真实程序发送任何内容。

第一个请求没有 `Expect`，它的正文与头部一起到达。这个次序是有意选择的，原因见下一节第 2 项。

<a id="iv769"></a>
## IV769：IV-O384 的剩余范围

IV-O415 与 IV-O416 是新登记的开放义务，不是前提。

| 编号 | 剩余 | 性质 |
| --- | --- | --- |
| 1（IV-O415） | **请求未到齐时的 HCC 观察没有构造。** HCC v1 的转发记录引用整条已写的消息，看上去能够表达这种时刻，但没有证明。现有判定只用于两个请求都到齐之后。同样，请求未到齐时 100 的归属没有单独的定理；执行进行到请求到齐后，由投影得到 | 观察的构造尚缺 |
| 2（IV-O416） | **nginx 模型不能在“正文后到”的请求之后继续使用连接。** `NgxJoint.JKeep` 要求正文与头部一起在缓冲区中（`SpecBodyEnd.kept_in`）。流式转发时，正文后到是常见情况 | nginx 侧的模型范围，继承自先前阶段 |
| 3 | 流式步骤与 C 代码的对应（IV-O414） | 可信前提 |
| 4 | 零拷贝路径只以两步表示；HAProxy 缓冲区写满时的停顿没有单独陈述 | 模型粒度 |
| 5 | 分块正文、提前的最终响应、异常关闭、重试、多个后端连接 | 按任务要求排除 |
| 6 | 正文最终会到达或写出 | 活性，没有证明 |

IV-X-D3-A 中“执行域不包括客户端等到 100 才发送正文”这一限制，在本轮的执行域内已经消除。

## IV770：裁决建议

| 结果 | 是否符合 |
| --- | --- |
| **A** 来源、内容与次序由模型推出，并接入 100 响应执行 | **符合，限于 [IV750](#iv750) 的执行域** |
| B 仍需独立的跨阶段关联前提 | 不符合：没有这样的前提 |
| C HCC 的观察接口无法承接 | 不符合：到齐后的执行可以承接。未到齐的时刻尚未证明，也没有发现不能表达的反例 |
| D 抽象没有实际依据 | 不符合：步骤有源码依据，但没有 C 合同 |

建议取 A，并认可 IV-O415、IV-O416 两项登记。**下一步建议先处理 IV-O416，再进入 IV-X-D3-B2**：提前的最终响应会让“正文后到”的情况更多，nginx 侧的连接复用需要先覆盖它。

<a id="limits"></a>
## 限制

- [`iv-x-d3a.md`](iv-x-d3a.md)、[`iv-x-d2.md`](iv-x-d2.md) 与 [`iv-x-d1.md`](iv-x-d1.md) 中的其他限制保留。
- 只有安全性，没有生成完整性与活性。
- 见证是一次具体的执行，不说明真实程序采用同样的写出粒度。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `HapFeed.projection`、`HapFeed.embedding` | 与整体缓冲后转发的执行互相转换；前者要求当前请求到齐 |
| `HapFeedOut.now_put`、`HapFeedOut.body_prefix`、`HapFeedOut.not_done` | 正文到达途中写出的内容 |
| `HapFeedOut.end_put`、`HapFeedOut.body_all` | 正文到齐后写出的内容 |
| `HapFeedOut.put_grows`、`HapFeedOut.sent_order` | 已写出的内容不变；内核接受的是写入内容的前缀 |
| `HapFeedSrc.feed_source` | 写出的字节与客户端请求的对应 |
| `HccFeed.causal`、`HccFeed.feed_ngx`、`HccFeed.feed_partial` | 三方时序；nginx 已读的内容 |
| `HccFeed.to_interim`、`HccFeed.feed_observed` | 接到 IV-X-D3-A 与 HCC v1 |
| `HccFeedWit.waits_run`、`HccFeedWit.body_waits`、`HccFeedWit.waits_safe` | 等待 100 的客户端 |

引用时必须注明：HCC v1 的固定提交；函数模型；[IV750](#iv750) 的执行域与 [IV749](#iv749) 的前提。引用 `Safe` 只得到该观察上的 `¬F`，要对执行本身下结论，还需要观察忠实于执行等条件（SD-II 的 F210）。
