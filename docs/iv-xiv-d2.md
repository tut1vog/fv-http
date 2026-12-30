# IV-XIV-D2-A：分块请求经 HAProxy 转发到 nginx（IV1053–IV1062）

**结果（用户评审：A，限定于 D2-A 的实现对应目标，2026-12-30；裁决见 [`iv-xiv-d2b.md`](iv-xiv-d2b.md)）。** HAProxy 3.5.0 边读边转发一个分块请求、nginx 1.31.10 读取它，这一过程有了两个程序各自的执行模型。在函数模型上：

1. **nginx 把这个请求读完时，HAProxy 已经写完它，并且结束在同一个位置**（`DeltaChunkRun.read_whole`）。这由两个程序各自的步骤推出，没有作为前提。它就是 `lg_took` 在这个请求上的内容。
2. 对执行域内的每条历史，HAProxy 到 nginx 一跳，以及转发与回传的归属，没有 SD 2.0 失步（`DeltaChunkSafe.chunk_no_desync`）。客户端到 HAProxy 的请求方向仍不作结论，与 IV-XIV-B 相同。
3. nginx 只收到一部分、末尾还没有决定的状态可达，并且从同一状态既可以读完，也可以被放弃（`DeltaChunkWit.both_ways`）。

**最重要的限制：在模型中，分块请求是它所在连接上的最后一个请求。** 它后面的请求、它的响应（包括请求没到齐时的提前响应）都没有步骤。请求走私关心的正是“后面的请求从哪里开始”，所以第 2 条不能理解为分块请求之后的连接也是安全的。见[留下的限制](#left)。后面的请求由 [D2-B](iv-xiv-d2b.md) 处理。

IV-XIII、IV-XIV-B 的定理与冻结的 SD 2.0 没有改动。仍然不能宣称默认配置的真实部署不存在请求走私。

<a id="iv1053"></a>
## IV1053：两个程序怎样处理分块请求

下表由阅读源码得到，没有对 C 代码证明，也没有运行真实程序。

| 事项 | HAProxy 3.5.0（`src/mux_h1.c`） | 在模型中 |
| --- | --- | --- |
| 读入 | 拆掉客户端的分块，只留内容与 trailer（`h1_handle_data`、`h1_handle_trailers`） | `HapDemux`，IV-III 已有 |
| 头部 | `Transfer-Encoding` 只写一次 `chunked`，去掉 `Content-Length`，按需要加自己的 `Connection`（`h1_make_headers`、`h1_make_eoh`） | `DeltaChunkHead.chunk_head` |
| 分块大小 | 自己重新决定。大小可以在内容到达之前写出（`sd->kop`）；零拷贝路径会在大小前补零（`h1_prepend_chunk_size`） | `C_size`：任意十六进制写法 |
| 内容 | 一个分块可以分多次写，缓冲区满时停在任意位置 | `C_oct` |
| 分块末尾 | CRLF 可以留到下一次写（`H1_MSG_CHUNK_CRLF`） | `C_cr` |
| 末块与 trailer | 知道消息已结束时才写 `0`，然后写 trailer，再写空行（`h1_make_data`、`h1_make_trailers`）；不写分块扩展 | `C_zero`、`C_tlr`、`C_over` |
| 出错 | 实际内容多于或少于已声明的分块时停止，不写末块 | 放弃，可以在任何时刻发生 |

| 事项 | nginx 1.31.10 | 在模型中 |
| --- | --- | --- |
| 解析 | `ngx_http_parse_chunked`，正文过滤器与丢弃正文的路径都用它 | `SpecBodyCaller.KStep`，C 级合同已有 |
| 读到一部分 | 返回 `NGX_AGAIN`，留在原来的状态等更多字节 | `CS_see`，位置是保守允许的，见 [IV-F38](iv-xiv-d2b.md#f38) |
| 读完 | 返回 `NGX_DONE`，之后的字节留在缓冲区 | `CS_took`，剩余字节由 `DeltaChunkNgx.ngx_then` 说明 |
| 格式错误 | 400 | 没有步骤（COV-10） |
| 限制 | 只在读取正文的路径上：累计超过 1 MiB 回 413；分块的额外开销过大回 400。丢弃正文的路径没有这两项检查 | 没有步骤（COV-10） |

默认配置的静态文件处理程序不读取正文，而是丢弃（`ngx_http_discard_request_body`）。正文没到齐时，它可以先写响应。所以**提前响应在默认配置下可达**，这是下一步必须覆盖的行为。

## IV1054：HAProxy 写出的内容

| 结论 | 定理 |
| --- | --- |
| 写到 `XDone` 时，正文是严格语法的分块正文，内容与 trailer 就是交出的那些 | `DeltaChunkOut.out_whole` |
| 写到 `XDone` 之前，任何前段都没有末尾 | `DeltaChunkOut.no_end_before`、`DeltaChunkMsg.no_req_before` |
| 写到 `XDone` 之后，符合语法的读取方只能停在这个位置 | `DeltaChunkOut.one_end`、`DeltaChunkMsg.req_one_end` |
| 头部加正文合起来恰好是一个请求 | `DeltaChunkHead.chunk_message` |

头部来自 HAProxy 自己读到的记录，客户端可以写任意字节（`DeltaChunkRead.chunk_good`）。

## IV1055：三种字节分开

| 字节 | 位置 |
| --- | --- |
| 客户端写入的线路字节，带客户端自己的分块 | HAProxy 的读取缓冲区 |
| 正文内容与 trailer | `d_data`、`d_tlrs` |
| HAProxy 写给 nginx 的线路字节，带 HAProxy 自己的分块 | `ch_text` |

只有内容与 trailer 从第一种传到第三种，两侧的长度与分块位置没有对应关系。`DeltaChunkContent.follows`：交出的内容始终是已读内容的前段，写出末块之后等于全部。`DeltaChunkContent.content_same`：nginx 读完时，HAProxy 也已把客户端的请求读到末尾，两者的方法、目标、内容与 trailer 一致，字段在 `NgxHF.Corresponds` 的范围内对应。

## IV1056、IV1057：nginx 的读取，与各个位置的对应

`DeltaChunkNgx.ngx_done`：HAProxy 写出的字节任意切断之后交给 nginx，如果 nginx 接受了一个请求，那么 HAProxy 已在 `XDone`，全部字节已经到达，没有剩余。`ngx_not_yet` 是反面：末尾没有决定，或还有字节没到，nginx 就没有读完。

nginx 一侧使用原有的调用者模型 `NgxHF.Accepts`，任意读取次数与缓冲区移动都在内，没有另写一份。

<a id="iv1058"></a>
## IV1058：正常完成与放弃（含 IV-F34、IV-F35）

**放弃有两个时刻，D1 报告中“放弃之后不变”的说法过强，已改正。**

| 时刻 | 此后不变的 | 仍可以变的 | 定理 |
| --- | --- | --- | --- |
| 不再生成（`ch_up`，`Under` 的 `u`） | 已生成的位置 | 已写出的位置：缓冲区里的字节可以继续发出 | `DeltaPend.given_up`、`DeltaPendTab.up_rests` |
| 关闭发送方向（`ch_cl`，`Ab`） | 已生成与已写出的位置 | 已消费的位置 | `DeltaPend.closed_sends_none`、`DeltaChunkSafe.c_stop` |

IV-F35 的统一定理是 `DeltaPend.four_places`，对具体实现是 `DeltaChunkSafe.c_places`：

$$ConsumedEnd\le WrittenEnd\le GeneratedEnd\le FinalEnd$$

最后一项只在末尾已经决定时才有。一个时刻只有一个发送进度，这在表的层面由构造成立。

`DeltaChunkRun.step_goes` 逐步说明：已写的文本只在后面增加；写完或放弃生成之后不再增加；关闭之后不再发送。

## IV1059、IV1060：事实提取，`Sound_w` 与 `On_w`

- `DeltaChunkRun.tab_c`、`way_c`：从状态得到两张表与进行中的请求。末尾决定之前是 `Under`，写完之后是 `FPut`。
- `DeltaChunkRun.sound_c`、`on_c`：每个可达状态满足 `Sound_w`，每一步满足 `On_w`。
- `DeltaChunkSafe.c_laid`：由此得到 `Laid_g` 的全部条款，包括 `lg_took`。

**提取没有遗漏**（`DeltaChunkAll`）。每条从程序状态出发：

| 状态中的内容 | 定理 |
| --- | --- |
| 发往 nginx 的每个字节、两个方向响应的每个字节，都在某条已登记的消息中 | `c_octet` |
| 分块请求已写出的部分是一条消息，状态是打开、写完或截断 | `chunk_put` |
| nginx 读到的部分或全部 | `chunk_half`、`chunk_took` |
| 它是为客户端的哪个请求转发的 | `chunk_behalf` |
| 其余行为与 IV-XIV-B 相同 | `low_wide`、`deeds_up`、`took_up` |

<a id="iv1061"></a>
## IV1061：非静止的联合见证

客户端写出头部与一个 5 字节的分块，此后没有更多字节。到达的状态是：

| 位置 | 字节数 |
| --- | --- |
| HAProxy 已生成 | 78 |
| 已写出 | 76 |
| 已到达 nginx | 74 |
| nginx 已取用 | 72，停在分块内部 |

此时没有程序知道总长，也没有总长的事实（`DeltaChunkWit.no_length`）。从这**同一个状态**继续：

| 后续 | 结果 |
| --- | --- |
| 客户端写出末块 | HAProxy 写完，nginx 读完整个请求，83 个字节 |
| HAProxy 放弃 | 剩下的 2 个字节在放弃之后仍然写出，然后关闭；登记为在 78 处截断，此后没有总长。放弃到关闭之间也登记了更短的截断，见 [IV-F37](iv-xiv-d2b.md#f37) |

`DeltaChunkWit.both_ways` 给出两条历史、它们登记的行为，以及都没有失步。这是函数模型上的运行，没有向真实程序发送数据。

## 执行域的扩展

记 $\mathcal E_1$ 为 IV-XIV-B 的 `DeltaAnySafe.Wide`，$\mathcal E_2$ 为 `DeltaChunkSafe.Cwide`。

| 要求 | 定理 |
| --- | --- |
| $\mathcal E_1\subseteq\mathcal E_2$ | `DeltaChunkSafe.c_embeds` |
| 有可达的 $e\in\mathcal E_2\setminus\mathcal E_1$ | `DeltaChunkWit.both_ways`：$\mathcal E_1$ 没有转发分块请求的状态 |
| 原有历史上，行为、消费与缺少来源的字节逐项等价 | `c_deeds_before`、`c_took_before`、`c_unsent_before` |
| 安全性独立判断 | `chunk_no_desync`；每个状态的条件 `Here_c` 不含消息边界、来源或安全性质 |

`Here_c` 对分块请求只加两条：目标与 `Host` 符合 RFC 语法（与 COV-51 相同，HAProxy 不检查），以及消息长度在 nginx 的数值范围内（COV-41）。

<a id="premises"></a>
## `no_desync_g` 的全部前提（IV-F36）

D1 的摘要没有列全。`DeltaPend.no_desync_g` 对任意一对实现成立，前提共四项：

| 前提 | 内容 | 在本阶段由什么得到 |
| --- | --- | --- |
| `Laid_g` | 事实的 24 个条款 | `DeltaChunkSafe.c_laid` |
| `Ask` | 对请求的部分读取，不超过已写出与已生成的位置 | `c_ask` |
| `Rsp` | 对响应的部分读取，不超过已写出的响应 | `c_rsp` |
| `Stop` | 一方关闭发送方向之后，不再写出请求字节。**总长已知而中途放弃的请求也依赖它** | `c_stop` |

四项都是需要对每个实现证明的条件，不是可以假定的性质。

<a id="sd2"></a>
## SD 2.0 的适用域与来源前提

SD-2.1-A 正在审查“由读取顺序或流号推断响应来源”是否忠实。本研究线继续以冻结的 SD 2.0 为基线，适用范围是：

- 适用于 HTTP/1.1，一条客户端连接，一条上游连接。HTTP/2 与 HTTP/3 的结论不能由此推出。
- **请求的来源**（`Behalf`）取自 HAProxy 建立上游请求时记录的客户端请求编号，不由位置推断。
- **响应的来源**（`Made_at`、`Passed`）取自两个程序的生成与转发步骤：nginx 的响应由处理该请求的步骤写出；HAProxy 的响应取自它附着的流。不使用“写出时已读过哪个请求”。
- 每条响应登记一个来源。模型中 nginx 的一条响应由同一个请求的处理写出，HAProxy 的一条响应至多转发自一条上游响应；没有研究不同部分来源不同的响应。
- 这些来源是函数模型的事实。C 代码确实如此执行仍是可信前提。
- 分块请求本身还没有响应，本阶段没有新增响应来源的结论。

<a id="left"></a>
## 留下的限制

它们都是没有完成的覆盖义务，不是最终假设。

| 编号 | 限制 | 归入 |
| --- | --- | --- |
| IV-O452 | 分块请求是连接上的最后一个请求。后面的请求、它的响应与提前响应都没有步骤 | [D2-B](iv-xiv-d2b.md)，已证明，待评审 |
| IV-O453 | 对 nginx 的每次读取，用从这个请求开头开始的调用者模型判断。还没有与 nginx 在保持的连接上的生命周期（`NgxLate`）接上 | [D2-B](iv-xiv-d2b.md)，已证明，待评审 |
| IV-O454 | 客户端写入的分块线路字节与 HAProxy 读出的内容，没有对照严格语法。`HapHF` 的参考定理不含分块 | D2-B 之后的独立子阶段（建议） |
| IV-O455 | nginx 读到一部分时，没有说明它得到的是哪些内容字节。DELTA-III-C 的 `NgxWire` 可以用于这里 | D2-B 之后的独立子阶段（建议） |
| IV-O456 | HAProxy 分块写出的步骤由阅读源码得到，没有 C 级证明 | G，与 IV-O450 的模型部分对应 |
| COV-09、COV-16 | 客户端的分块格式错误或中途关闭时，HAProxy 写给客户端的 400，以及 nginx 看到连接关闭之后的行为 | C、E |
| COV-10 | nginx 的 400 与 413 | C |

开始转发分块请求时，要求它前面的请求与响应都已结束（`DeltaChunkRun.Begins`）；HTTP/1.0 的分块请求、`CONNECT`、`Upgrade`、absolute-form 仍在域外（`DeltaChunkRead.chunk_dom`，COV-02、COV-04 到 COV-06）。

HAProxy 放弃转发的时刻不受约束，比实际代码允许的更多，所以这一处是放宽。

<a id="iv1062"></a>
## IV1062：验收，与 `lg_took` 的剩余义务

| 要求 | 状态 |
| --- | --- |
| 两个程序的分块处理 | 完成，由阅读源码得到 |
| HAProxy 写出模型 | 完成 |
| 三种字节分开 | 完成 |
| nginx 的读取与完成 | 读取与完成的位置完成；**完成之后的控制没有接上**（IV-O453） |
| 位置的对应与不变量 | 完成 |
| 事实提取，`Sound_w`、`On_w` | 完成 |
| 非静止的双程序见证 | 完成 |

`lg_took` 的情况：

| 部分 | 状态 |
| --- | --- |
| 一个分块请求，任意分块、任意切断、任意读取次数 | 已由两个程序的步骤证明 |
| 总长已知的请求（IV-XIV-B 的域） | 已证明，含在同一定理中 |
| 分块请求之后的请求，从 nginx 缓冲区中间开始 | 没有做，IV-O452 与 IV-O453 |
| 正文没读完就写响应，再丢弃剩余正文 | 没有做，IV-O452 |

所以 **IV-O450 只完成一部分**：写出模型、`Sound_w` 与 `On_w` 已有，连接继续使用时的 `lg_took` 在 D2-B。

全部定理没有公理。前提沿用 IV-XIV-B，包括解析器标志位的 IV-O444；见证所用的解析器满足全部前提。

## IV-XIV-D1 的评审裁决（2026-12-30，PR 1016）

| 事项 | 裁决 |
| --- | --- |
| IV1052 | **A，限定于通用事实表示与证明复用目标** |
| IV-O445 | 通用部分关闭，具体实现部分转入 IV-O450 |
| IV-O450 | D2 的 P0 |
| IV-O451 | 保持开放，在与 DELTA 共用事实之前解决。暂不合并 `Under` 与 `CommFacts.Put` |
| IV-F34 | 区分不再生成与关闭发送方向，见 [IV1058](#iv1058) |
| IV-F35 | 四个位置的统一定理，已证 |
| IV-F36 | 列全 `no_desync_g` 的前提，见[上](#premises) |
| 后续 | 批准 IV1053–IV1062；D2-B 完成 `lg_took` 与域的扩展验收，之后才是响应方向的分块（D2-C） |
