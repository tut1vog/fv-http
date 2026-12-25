# IV-VIII-B2：后端连接上的排列 R（IV395–IV412）

IV-VIII-B1 说明 HAProxy 写出的 `o1`、`o2` 可以原样作为 nginx 的输入，但“连接上的字节正好是 `o1 ++ o2 ++ …`”是前提。本轮为 HAProxy 3.5.0 的一条后端连接建立函数模型，并从模型推出这个排列。

**得到的结论。**

```text
HapBackConn.hap_sent
  从新连接开始的任意有限运行                                     HapBack.brun
  ∧ 每个附着的消息都是 D 对一个已读完的客户端请求的决定             HapBackConn.Sourced
    ⟹ 存在 m 与 p：
       内核接受的字节 = o1 ++ … ++ om ++ p                       HapBackConn.Arranged
       p 为空，或者是 o(m+1) 的非空真前缀
       每个 oi 不为空，由严格语法恰好读成请求 ai，后续字节任意
       ser_ok ai，并且 ai 对应客户端请求 qi
```

`o_i` 是 `HapEmit.W` 对第 `i` 个附着的流给出的文本，次序是附着的次序。对进入输出缓冲区的全部字节，同一结论是 `HapBackConn.hap_put`。

**没有得到的结论。**

- 连接模型是读源码得到的函数模型，与 C 代码的对应没有机器证明（IV-O387）。
- 没有说每个客户端请求都会被发送，也没有说只发送一次。
- 内核接受不等于服务器收到（IV-O389）。
- 还没有与 nginx 的执行组合。那是 IV-VIII-C，由[关口](#iv412)裁决。

## 每轮三问

1. **消除了哪些尚未证明的假设？** `hap_ngx_two` 的“输入字节按次序首尾相接”不再是独立的假设，现在由连接模型推出，剩余的是模型与 C 的对应以及传输前提。IV-O383d 缩小，见 [IV411](#iv411)。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 新增 IV-O387 到 IV-O389，见 [IV411](#iv411)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 在函数模型上，HAProxy 作为持久连接的客户端，发出的请求首尾相接，互不交错，中间没有多余的字节；一个请求没有写完时，不会在同一连接上开始下一个（RFC 9112 §9.3 要求持久连接上的消息自行确定长度）。这不包括响应与请求的配对，也不是完整的代理符合性。

<a id="iv395"></a>
## IV395–IV396：状态与可观察事件

`HapBack.bst`，对应 `src/mux_h1.c` 的 `struct h1c`：

| 分量 | 源码 | 说明 |
| --- | --- | --- |
| `b_ph` | `h1c->state` | `IDLE`、`RUNNING`、`CLOSING`、`CLOSED` |
| `b_cur` | `h1c->h1s` | 当前的流：消息、连接选项、写到哪里、已写出的字节 |
| `b_buf` | `h1c->obuf` | 输出缓冲区 |
| `b_err` | `H1C_F_ERR_PENDING`、`H1C_F_ERROR` | 已登记错误 |
| `b_put`、`b_sent`、`b_lost`、`b_log` | 无 | 历史记录。没有步骤读取它们 |

事件与步骤：

| 事件 | 源码 | 条件与效果 |
| --- | --- | --- |
| `EAttach` | `h1_init`、`h1_attach` 4866、`h1c_bck_stream_new` 1056 | 状态为 `IDLE`，没有错误。缓冲区可以不为空 |
| `EPut` | `h1_snd_buf` 5133、`h1_process_mux` 3794 | 没有错误；在缓冲区末尾增加一段（`HapEmit.wstep`） |
| `ESent` | `h1_send` 4296 | 没有错误；从缓冲区开头取走一段 |
| `EErr`、`EDrop` | `h1_send` 中的 `b_reset`、`h1_release` 1492 | 登记错误或放弃连接；缓冲区清空 |
| `EShut` | `h1_shut` 4961 | 连接将被关闭，流仍在 |
| `EDetach` | `h1_detach` 4923、`h1s_destroy` 1090 | 流结束；满足 `keeps` 时回到 `IDLE`，否则关闭 |
| `EClose` | `h1s_finish_detach` 1200、空闲连接的清理 | 空闲连接被关闭 |
| `EFin` | `h1_shutw_conn` 4987 | 缓冲区已空，关闭写方向 |

定义中没有提到“消息首尾相接”“完整”或任何语法，检查脚本禁止它提到 `ser`、`Req` 与 HF 对应。

## IV397–IV398：三个层次的字节

| 层次 | 模型 | 含义 |
| --- | --- | --- |
| 生成的文本 | `HapBackConn.text`（`HapEmit.W`） | 一个流如果写完，会写出的全部字节。代码中没有一处同时保存它 |
| 进入缓冲区 | `b_put` | `h1_make_*` 直接写入 `obuf` 的字节。源码没有单独的“已生成、尚未进入缓冲区”的存放处 |
| 实际发送 | `b_sent` | 内核接受的字节 |
| 服务器收到 | 不在模型中 | 前提 IV-O389 |

## IV399–IV402：写出、分离、复用与附着

复用条件 `HapBack.keeps` 逐项来自 `h1s_destroy`：

| 源码条件 | 模型 |
| --- | --- |
| `!(EOS、ERR_PENDING、ERROR、ABRT…)`、`h1_is_alive` | `b_err = false`，状态为 `RUNNING`；读方向的部分归入 `rs_kal` |
| `!short_clen`：请求方向没有欠写的长度 | `w_curr = 0`，或消息没有正文 |
| `H1S_F_WANT_KAL` | `w_want_clo = false`，以及响应方面的 `rs_kal` |
| `req.state == DONE` | `w_ph = PDone` |
| `res.state == DONE`，响应没有欠读的长度 | `rs_done` |

响应没有建模，只作为两个布尔值输入。定理对它们的任意取值成立。

**“缓冲区已空”不是复用条件。** 响应可以在请求的最后一部分离开缓冲区之前结束，这时连接回到 `IDLE`，下一个流可以附着。`HapBackWit.idle_unsent` 是这样的状态。排列仍然成立，因为下一个流只在缓冲区末尾增加字节。

`h1_attach` 自己不检查状态是否为 `IDLE`，只检查错误标志。`IDLE` 由调用者保证：`be_reuse_connection` 在附着前要求 `h1_avail_streams` 不为 0。这一点归入 IV-O387。

## IV403–IV407：排列

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| IV403、IV404 | `HapBackConn.order` | `b_put = b_sent ++ b_lost ++ b_buf`；没有错误时 `b_lost` 为空 |
| IV405 | `HapBackConn.put_whole` | 连接空闲时，进入缓冲区的字节正好是全部文本相接；有流附着时，它之前的请求全部完整 |
| IV406 | `HapBackConn.put_whole`、`HapBackConn.put_arranged` | 只有最后一个请求可能不完整，并且只贡献一个前缀 |
| IV407 | `HapBackConn.sent_arranged` | HAProxy 版本的 W1：实际发送的字节是若干完整文本，再加至多一个真前缀 |

“完成”由代码自己的状态 `H1_MSG_DONE` 判断。`HapBackConn.run_done` 证明这个状态只在消息的最后一个块写出后到达，所以“代码认为写完”推出“文本已全部写出”。

与 nginx 写方的 W1（`SpecUpstream.w1`，IV173）相比：形式相同，但 nginx 一侧以 MI3-P1 为前提，其中“只有前一次写完才有下一次”是假设；这里它由 `h1s_destroy` 的条件推出。

`HapBackWit.keeps_needed` 说明这个条件不能省略：不完整的 `o1` 后接 `o2` 不是排列。这是直接写出的字节，模型的运行不会到达。

<a id="iv408"></a>
## IV408：来源对应

`HapBackConn.Source x q a`：消息 `x` 是 `D` 对 HAProxy 保存的记录的结果，记录来自完整读完客户端请求 `q`。`HapBackConn.source_text` 用 IV-VIII-A 的 `forward_octets` 得到它的文本、`ReqOctets strict`、`ser_ok a` 与 `FwdCorr q a`。

`HapBackConn.hap_sent_two` 把排列写成 B1 的接口所要求的形式：两个请求已完整发送时，`b_sent = o1 ++ o2 ++ 后续`。

不同的流可以来自不同的客户端连接，各自带有自己的连接选项。

<a id="iv409"></a>
## IV409：三种结束

| 情况 | 结论 | 不能推出 |
| --- | --- | --- |
| 正常关闭写方向（`EFin`，没有错误） | `HapBackConn.fin_sent`：进入缓冲区的字节全部发送 | 最后一个请求完整。`HapBackWit.normal_end` 是反例：流被中途放弃，缓冲区送完后正常关闭 |
| 出错或放弃连接 | `HapBackConn.err_stops`：之后不再发送任何字节，也不再附着 | 哪些字节已被服务器处理 |
| 运行停在中间 | 排列同样成立；`HapBackConn.sent_grows`：已发送的字节只增加 | 之后会继续发送 |

传输环境是单独的前提 IV-O389。在它之下，`HapBackConn.received_arranged` 给出服务器收到的字节也有同样的排列。

<a id="iv410"></a>
## IV410：见证

| 定理 | 运行 |
| --- | --- |
| `HapBackWit.two_and_part` | POST、GET、POST 依次附着在一条连接上。前两个完整发送，第三个发送 40 字节后连接出错，缓冲区中还有字节被丢弃。`hap_sent` 的全部前提同时成立 |
| `HapBackWit.idle_unsent` | 上述运行的中间状态：第一个请求已全部进入缓冲区但没有全部发送，连接已可复用 |
| `HapBackWit.normal_end` | 第二个请求写到一半被放弃，连接正常关闭 |

三个运行由可计算的函数得到，每一步都证明是模型的步骤（`HapBackWit.play_run`）。它们是函数模型的运行，不是真实 HAProxy 的运行，也不是漏洞线索。

<a id="iv411"></a>
## IV411：新增可信前提

**IV-O387：连接模型。** 在配置 `φ` 下，`h1c` 的输出方向只按 `HapBack.bstep` 变化。依据：

| 需要相信的内容 | 源码依据 |
| --- | --- |
| 只有 `h1_make_*` 向后端连接的 `obuf` 增加字节，并且总在末尾 | `obuf` 的全部写入处。`h1_send_error` 只用于前端连接；`h1_nego_ff` 由“没有零拷贝转发”排除（IV-O383c） |
| 错误之后不再增加、不再发送 | `h1_snd_buf` 与 `h1_send` 开头的检查，`h1_attach` 的检查 |
| 附着时状态为 `IDLE`，没有其他流 | `h1_avail_streams`，`be_reuse_connection` |
| 环形缓冲区的操作等于列表的首尾操作 | `b_del`、`b_add`、`b_slow_realign` |
| 连接不会同时被两个线程使用 | 空闲连接表的锁。并发不在本项目范围内 |

**IV-O388：连接上的每个流都在 D 的执行域内。** 后端连接由整个服务器的连接池共享，所以这是关于配置的条件：

| 可能的其他写入者 | 排除条件 |
| --- | --- |
| 健康检查复用连接池（`tcpcheck.c` 1678） | 没有 `check-reuse-pool` |
| 前端为 HTTP/2、HTTP/3 的请求，`httpclient`、Lua 等产生的请求 | 使用这个服务器的前端只有 HTTP/1.1，没有这类 applet |
| CONNECT | `D` 的执行域 |
| 101 之后的隧道数据 | `D` 的执行域没有协议升级，而请求没有升级标志时 `http_wait_for_response` 拒绝 101（`http_ana.c` 1657），流随即结束。复用器自己不检查这一点：`h1_process_demux` 对任何 101 都切换到隧道状态（`mux_h1.c` 2333）。隧道状态不是 `DONE`，所以这条连接不会再被复用 |

**IV-O389：传输。** 服务器收到的字节是内核接受的字节的一个前缀（TCP）。这不是 HAProxy 的性质。

**IV-O383d 缩小后的内容。** 原来是“没有重试、重新分配、重复转发或额外的字节”。

| 原内容 | 现在 |
| --- | --- |
| 重试、重新分配 | 排列不再需要它。重试的请求是一次新的附着，同一连接上只有前一个流写完才能发生 |
| 重复转发 | 排列不需要它。“每个客户端请求至多转发一次”本来就没有声称 |
| 请求之前的额外字节 | 仍需要：没有 `send-proxy`、SOCKS4 |

IV-O380 到 IV-O383c、IV-O384 到 IV-O386 不变，见 [IV381](iv-viii-a.md#iv381)。

<a id="iv412"></a>
## IV412：组合前验收

| 问题 | 结果 |
| --- | --- |
| R 的核心目标是否达到 | 是，函数模型上，对任意有限运行与任意多个请求 |
| 缓冲区与实际发送是否分开陈述 | 是：`hap_put`、`hap_sent`；收到的字节另有前提 |
| 排列是否直接写进模型 | 否。模型只有单步条件；反例 `keeps_needed` 说明条件起作用 |
| 能否接到 B1 的接口 | 能。`hap_sent_two` 给出 `hap_ngx_two` 的输入形式 |
| 是否发现必须停止的问题 | 没有 |

**进入 IV-VIII-C 后需要做的事：**

1. 用 IV-O389 把 `b_sent` 与 nginx 的输入字节联系起来，并组合 `hap_sent_two` 与 `hap_ngx_two`。
2. 选择陈述的范围。`hap_ngx_two` 只处理两个请求；nginx 一侧的任意多个请求还没有定理。
3. 明确保留的前提：nginx 接受两个请求、第一个请求的正文已在缓冲区中、IV-O380 到 IV-O389。

组合得到的结论仍是两个实现各自的模型加上显式前提，不是对真实部署的断言。

**建议：** 进入 IV-VIII-C，范围限定为两个请求，先不推广 nginx 到任意多个请求。是否进入由用户裁决。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `HapBackConn.hap_sent`、`HapBackConn.hap_put` | R：排列、每个请求的合法读取与来源 |
| `HapBackConn.hap_sent_two` | 写成 `o1 ++ o2 ++ 后续`，供组合使用 |
| `HapBackConn.sent_arranged`、`HapBackConn.put_arranged` | 只要求每个消息有文本，不涉及来源 |
| `HapBackConn.put_whole`、`HapBackConn.order` | 完整请求与字节次序 |
| `HapBackConn.fin_sent`、`HapBackConn.err_stops`、`HapBackConn.sent_grows` | 结束方式 |
| `HapBackConn.received_arranged` | 在 IV-O389 之下服务器收到的字节 |

引用时必须注明：连接模型是函数模型（IV-O387），连接池中的流都在执行域内（IV-O388），以及 IV-VIII-A 的前提。
