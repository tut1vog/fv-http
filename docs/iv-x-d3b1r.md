# IV-X-D3-B1-R：正文晚到后的 nginx 连接复用（IV771–IV800）

> nginx 读完头部之后，定长请求的正文才到达；读完正文、回答之后，同一条连接可以接着处理下一个请求。下一个请求恰好从上一个请求的结尾开始，这是由程序步骤推出的定理。还构造了一个执行：两个请求都等到各自的 `100 Continue` 之后才发送正文，并且用同一条后端连接。

- **IV800 的裁决是结果 A，限于[下面冻结的执行域](#iv780)。**
- **剩余字节的对应不是前提。** `R_0 ++ D = M ++ R_1` 由正文读取步骤与已有的 C 合同推出（[IV781–IV790](#iv781)）。`NgxJoint.JKeep` 的相等条件没有删除，旧的步骤原样保留。
- **双等待见证成立。** `HccLateWit.both_wait` 在同一次执行中给出两个请求、两个 100、两个最终响应，各事件的归属由这次执行推出（[IV797](#iv797)）。
- **新增一条可信前提 IV-O418。** nginx 的正文读取函数按 `NgxLate.rstep` 操作两个缓冲区，依据是源码阅读，没有 C 合同（[IV779](#iv779)）。
- **IV-O416 在执行域内解决。** 分块正文、正文到齐之前就回答的情况不在内（[IV799](#iv799)）。
- HCC v1、HF、HS 与 SD-II 的定义没有改动。

新文件在 `implementations/lifecycle/`：`NgxLate.v`（正文读取与两个程序状态），`NgxLateRun.v`（复用步骤，与旧执行的对应），`NgxLateNext.v`（字节交接），`HccLate.v`（三方时序，接到 HCC v1），`HccLateWit.v`（见证）。

## 验收问题

1. **消除了哪些尚未证明的假设？** 在执行域内，“nginx 复用连接之前，正文必须与头部一起在缓冲区中”（IV-O416，即 `SpecBodyEnd.kept_in`）不再是模型的限制。没有移出其他编号前提。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** IV-X-D3-B1 的全部前提，加上 IV-O418。见 [IV779](#iv779)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 是 RFC 9112 §9.3 的一条：服务器在持久连接上必须读完整个请求正文，否则剩余数据会被误当作下一个请求。本轮证明，对用 `Content-Length` 定界的请求，即使正文在头部之后才到达，nginx 的函数模型在复用连接时也已经读完整个正文；正文的字节不会进入下一个请求，下一个请求的字节也不会丢失。没有证明 nginx 最终会读到正文，这是活性。

## IV771：依赖盘点

| 位置 | 依赖 | 本轮的处理 |
| --- | --- | --- |
| `SpecBodyEnd.kept_in` | 头部结束时，整个正文已经在 `r->header_in` 中 | 定义不变。晚到的正文不使用它 |
| `NgxExit.ExitAt` | 只描述头部结束时的缓冲区与正文长度，不要求正文已到 | 直接沿用 |
| `NgxJoint.JKeep` | 要求头部结束与正文结束之间没有读取：两个状态的 `got` 相等 | 保留。另加步骤 `NgxLateRun.KLate` |
| `NgxJoint`、`NgxInterim`、`NgxPartial`、`HccFeed` 的定理 | 建立在 `JKeep` 上 | 定理不改，经 `NgxLateRun.brought` 使用 |

`HccFeed.v` 中四个结论改为只依赖 `HccFeed.Causal`（`ngx_of`、`partial_of`、`interim_of`、`observed_of`）。原来的四个定理是它们的推论，陈述不变。

## IV772：两个程序状态

| 状态 | 含义 | 模型 |
| --- | --- | --- |
| `s0` | 头部处理结束，正文还没有交给读取函数 | `ExitAt s0 x` |
| `s` | 正文结束，请求已被接受 | `accepted s` |

两者之间可以有任意多次读取。旧模型的 `JKeep` 要求这段时间没有读取，相当于把两个状态的缓冲区视为同一个。

<a id="iv773"></a>
## IV773：新增输入的来源

新增输入有两段，记号要分开（IV-F190）：

| 记号 | 范围 | 模型 |
| --- | --- | --- |
| `D_head` | 请求对象开始到头部处理结束（`s0`）之间读到的字节 | 旧模型已有 |
| `D_body` | `s0` 到正文结束（`s`）之间读到的字节 | `s0` 与 `s` 的 `got` 之差；`NgxLateRun.KLate` 与 `NgxLate.LateHand` 中的 `d` |
| `D = D_head ++ D_body` | 请求对象开始到请求结束之间的全部新增输入 | `NgxLateNext.exchange` 中的 `D`，由 `l_te l = l_tb l ++ D` 确定 |

本轮新处理的是 `D_body` 非空的情形。

- 在 nginx 一侧，每次读取都由 `NgxJoint.JReq` 记入 `j_got`。
- 在三方时序中，`HccLate.KNgx` 要求 `j_got` 始终是连接上已有字节的前缀。这些字节由 HAProxy 写出（`HccLate.KNet`）。
- `D` 不与任何请求的内容比较，也不由 nginx 最终得到的请求反向选取。

## IV774、IV775：正文读取与两个缓冲区

nginx 1.31.10 的 `ngx_http_request_body.c` 中有两条路径，模型 `NgxLate.rstep` 用同一组步骤表示它们：

| 步骤 | 含义 | `ngx_http_read_discarded_request_body` | `ngx_http_do_read_client_request_body` |
| --- | --- | --- | --- |
| `RIn` | 先把 `r->header_in` 中的剩余字节交给正文过滤器一次 | 由 `ngx_http_discard_request_body` 完成 | 由 `ngx_http_read_client_request_body` 完成 |
| `RRecv` | 正文还有剩余时，从连接读入正文缓冲区 | 栈上的缓冲区 | `rb->buf`，包括它位于 `header_in` 尾部的情形 |
| `RTake` | 过滤器从正文缓冲区取走属于正文的部分 | 同左 | 同左 |

`NgxLate.reader_exact`：头部结束时缓冲区中的字节，加上读到的字节，等于取走的正文，再加上两个缓冲区中剩下的字节。取走的长度等于正文长度减去尚缺的长度。

**C 代码中的上界。** 两条路径都把每次 `recv` 的长度限制在正文尚缺的长度之内。加上这一上界（`rstep true`），`NgxLate.reader_tight` 说明：只要正文有一部分是后来读到的，正文结束时两个缓冲区都是空的，下一个请求的字节仍在内核中。

两种读取要分开引用（IV-F191）：

| 结论 | 使用的读取 |
| --- | --- |
| `NgxLate.LateHand`、`NgxLate.no_lag`、`NgxLateNext.exchange` 等一般交接定理 | `rrun false`，没有上界，因此覆盖有上界的读取（`NgxLate.rrun_wide`） |
| `NgxLate.reader_tight`：没有额外预读 | `rrun true`，带有 C 代码中的上界 |
| 双等待见证的正文读取 `HccLateWit.reader1` | 本身满足 `rrun true`，再经 `rrun_wide` 使用一般定理 |
| `HccLateWit.read_ahead` | 只满足 `rrun false` |

所以主要见证不依赖放宽上界。关于真实程序的结论仍以 IV-O418 的源码对应为条件。

## IV776–IV778：交接

| 任务 | 内容 | 依据 |
| --- | --- | --- |
| IV776 | 正文结束时调用 `ngx_http_copy_pipelined_header`，然后 `ngx_http_set_keepalive` | 已有的 C 合同 `SpecBodyEnd.copied_ok`（`BodyModel.copied_model`） |
| IV777 | 当前请求对象在 `KLate` 中释放，下一个对象由 `JNew` 建立；两者的开始状态分别记录 | `NgxLateNext.begun` |
| IV778 | 下一个请求从交接后的 `header_in->pos` 开始解析 | `NgxHand` 的 `BLater`，沿用 |

`NgxLate.LateHand` 把正文读取的终态与 `copied_ok` 的输入对上：合同的两个输入就是两个缓冲区中剩下的字节。它不提到下一个请求。

<a id="iv779"></a>
## IV779：可信前提

| 前提 | 内容 | 直接假设请求边界或剩余字节正确？ | 去掉之后 | 依据 |
| --- | --- | --- | --- | --- |
| **IV-O418（新增）** | 正文晚到时，nginx 的读取函数按 `NgxLate.rstep` 操作两个缓冲区，结束时以它们调用 `ngx_http_copy_pipelined_header` | 否。步骤只说过滤器取走多少字节，不提到下一个请求，也不说剩下的是什么 | 与头部一起到达的正文仍按旧定理处理；正文晚到之后的复用不再有结论 | 源码阅读，没有 C 合同 |
| IV-O413（明确一部分） | nginx 对 `Expect` 的检查只取决于请求的字段（假设 `Xf`） | 否 | 含 100 的执行不能转到旧模型 | 源码阅读；见证使用的检查函数已证明满足它（`HccLateWit.asks_same`） |

三个追问，对 IV-O418：它没有直接假设响应来源正确，没有直接假设回传对象正确，也没有假设 `R_0 ++ D = M ++ R_1`。这个等式是定理 `NgxLateNext.exchange`。

IV-X-D3-B1 的前提不变，见 [`iv-x-d3b1.md`](iv-x-d3b1.md)。

<a id="iv780"></a>
## IV780：执行域

- 请求用 `Content-Length` 定界，没有 Transfer-Encoding。
- 一条客户端连接，一条后端连接，没有重试。
- nginx 在读完正文之后才生成最终响应（IV-O402）。
- 接到 HCC v1 的定理要求 nginx 恰好接受两个请求，并且两个请求都已到齐。
- 不包括：分块正文、提前的最终响应、异常关闭。

<a id="iv781"></a>
## IV781–IV790：消息边界与字节交接

`R_0` 是请求开始时缓冲区中的字节，`D = D_head ++ D_body` 是从请求开始到请求结束读到的全部字节（[IV773](#iv773)），`M` 是这个请求的消息，`R_1` 是下一个请求开始时缓冲区中的字节。

| 要求 | 定理 |
| --- | --- |
| `R_0 ++ D = M ++ R_1`，即 `R_0 ++ D_head ++ D_body = M ++ R_1` | `NgxLateNext.exchange` |
| 正文完成的位置就是请求结束的位置 | `NgxLateNext.exchange`：接受的位置是 `M` 的末尾 |
| 下一个请求从上一个请求结束的位置开始 | `NgxLateNext.exchange`：下一个对象从 `R_1` 开始，中间没有其他读取 |
| `M` 是连接上那个合法请求的完整文本 | `NgxLateNext.exchange_text` |
| 已消费的正文不会重新进入下一个请求 | 由上面两条得到：`R_1` 在 `M` 之后 |
| 已预读的下一个请求的字节得到保留 | `NgxLateNext.exchange_text`：下一个请求的文本以 `R_1` 开头 |
| 交接时已经取得的完整字节序列 `R_0 ++ D` 相同，分段方式就不改变交接结果 | `NgxLateNext.same_next`、`NgxLate.reader_same` |
| 旧的“同时到达”执行仍可表示 | `NgxLateRun.old_runs`、`HccLate.old_grun` |

**`same_next` 的条件（IV-F192）。** 它要求两个执行在交接时已经取得的完整字节序列相同。它不说明任意网络分段下缓冲区的剩余量都相同：如果一次执行在交接前多读到下一个请求的一些字节，`R_1` 就更长。那时成立的是 `exchange_text`，两种 `R_1` 都是后续输入的前缀。

**证明的途径。** `NgxLate.no_lag` 说明：正文晚到的执行所到达的终态，也能由另一个执行到达，那个执行在头部结束之前就读到了相同的字节。旧定理用在后者上。证明中需要的缓冲区事实来自 `reader_exact` 与 `copied_ok`，没有把 `kept_ok` 当作前提。

## IV791–IV795：接回已有模型

| 任务 | 结论 | 定理 |
| --- | --- | --- |
| IV791、IV793 | 每个新执行旁边有一个旧模型的执行，两者的响应与编号、读写的字节、当前请求对象、各请求的开始与结束都相同，只有已完成请求的“头部结束”状态不同 | `NgxLateRun.brought` |
| IV792 | nginx 未完成读取的区间，结论与先前相同 | `NgxLateNext.late_ip`、`NgxLateNext.late_begun` |
| IV794 | 三方时序中，每个接收方只有发送方已给出的字节；先前的执行都在内 | `HccLate.late_order`、`HccLate.old_grun` |
| IV795 | 两个请求到齐后，观察由冻结的 HCC v1 判定 | `HccLate.late_observed` |

**旁边的那个执行不符合真实的时间次序。** 它在 100 发出之前就读到了正文，只用来取得当前状态上的结论。关于先后的结论（`late_order` 与见证）直接在新的执行上证明，没有从它转移过来。

## IV796–IV798：见证

IV796 是 `both_wait` 的前半段（到 `a3`）：第一个请求的正文晚到，之后 nginx 在同一条连接上等待下一个请求。

<a id="iv797"></a>
### IV797：两个请求都等待各自的 100

两个请求是相同的 `POST`，都带 `Expect: 100-continue`。客户端的策略 `Waits2` 规定：HAProxy 的输出中有对应的 100，才能发送正文。

| 时刻 | 客户端已发送 | nginx | HAProxy 给客户端的输出 |
| --- | --- | --- | --- |
| `a1` | 头部 1 | 读完头部 1 | 空 |
| `a2` | 头部 1 | 100 已写出，等待正文 1 | 100 |
| `a3` | 加上正文 1 | 已回答请求 1，同一条连接等待下一个请求 | 100，最终响应 1 |
| `b1` | 加上头部 2 | 读完头部 2 | 同上 |
| `b2` | 同上 | 第二个 100 已写出，等待正文 2 | 加上第二个 100 |
| `b3` | 加上正文 2 | 已回答请求 2 | 加上最终响应 2 |

- **两个正文确实晚到。** 两个请求在头部结束之后都读到了 5 个字节（`Late_life`），因此旧的 `JKeep` 不适用。
- **归属来自同一次执行。** `b3` 上，nginx 的四个事件依次是请求 0 的 100 与最终响应、请求 1 的 100 与最终响应；HAProxy 写给客户端的四个事件各自指向其中一个（`HccLateWit.both_safe` 中的 `E5` 与 `W5`）。两个请求与两组响应的文本完全相同，归属不可能由内容得出。
- **这对该客户端是必然的。** `HccLateWit.both_order` 对使用这个策略的每个执行成立：HAProxy 有第一个正文的字节时，输出已有第一个 100；有第二个正文的字节时，输出已有第一个响应与第二个 100。
- **判定。** 对 `b3` 的同一份输出取客户端的五个读取位置（0 到 4 个响应事件），得到的五种观察都是 HCC v1 的 `Safe`。它们是同一终态的五种观察，不是五条执行。
- 客户端的接收与解析仍然没有单独建模（IV-O417）。

### IV798：正文完成时已有下一个请求的字节

| 情形 | C 代码中是否出现 | 见证 |
| --- | --- | --- |
| 整个正文与下一个请求的开头都在头部缓冲区中 | 出现 | 旧步骤 `JKeep`，`HccInterimWit.twice_joint`：第二个请求的 20 个字节已预读 |
| 正文晚到，同一次读取还带来下一个请求的字节 | 定长正文不出现，读取长度有上界（`NgxLate.reader_tight`） | `HccLateWit.read_ahead`：在没有上界的模型中，5 字节正文与 20 个后续字节一起读到，下一个请求从这 20 个字节开始 |

第二行的见证说明定理的这一部分不是空的，不说明真实的 nginx 有这种执行。它只涉及 nginx 一侧。

<a id="iv799"></a>
## IV799：IV-O416 的剩余范围

IV-O416 在 [IV780](#iv780) 的执行域内解决。两条定长读取路径都由同一组步骤表示，没有另留一条。

| 剩余 | 性质 |
| --- | --- |
| `NgxLate.rstep` 与 C 代码的对应（IV-O418） | 可信前提，源码阅读 |
| 整个正文已在头部缓冲区中，并由 `ngx_http_read_client_request_body` 处理：它直接返回，不调用 `ngx_http_copy_pipelined_header`。已有的 C 合同证明的是 `ngx_http_discard_request_body` | 不属于正文晚到。继承自先前阶段，源码阅读 |
| 分块正文 | 按任务要求排除。`ExitAt` 要求请求不是分块的 |
| nginx 在正文到齐之前就回答，之后继续丢弃正文 | IV-O402，属于提前的最终响应阶段 |
| `HccLate.late_partial` 针对第三个请求在两侧都未读完的情况 | 前提没有构造具体见证 |
| 正文最终会到达 | 活性，没有证明 |

IV-O415 与 IV-O417 不变。

## IV800：裁决

| 结果 | 是否符合 |
| --- | --- |
| **A** 正文晚到后的交接正确性由模型推出，双等待见证成立，并接回已有判定 | **符合，限于 [IV780](#iv780) 的执行域** |
| B 仍需独立的剩余字节对应合同 | 不符合：所需的 `copied_ok` 已有 C 证明，等式是定理 |
| C 现有安全观察无法表达 | 不符合：`late_observed` 与 `both_safe` 使用未改动的 HCC v1 |
| D 必须先补充更底层的实现语义 | 不符合：步骤有源码依据，但 IV-O418 没有 C 合同 |

**裁决：结果 A，限于 [IV780](#iv780) 的执行域。** IV-O416 在该执行域内关闭。IV798 接受分层处理的结果。下一步是 IV-X-D3-B2-A（IV801–IV830），研究提前的最终响应。

IV-O418 作为函数模型的可信前提接受，暂不要求 C 合同。它的可信范围是：

| 内容 | 证据 |
| --- | --- |
| `rstep` 的字节守恒 | 机器证明 |
| 两种正文读取路径满足 `rstep` | 源码阅读 |
| 正文终态与复制函数输入的对应 | 源码阅读支持的模型前提 |
| `copied_ok` | 已有 C 合同证明 |
| 完整请求与下一个请求的交接 | 函数模型上的机器证明 |

合入前的整改：

| 编号 | 整改 |
| --- | --- |
| IV-F190 | 区分请求开始后的全部新增输入 `D` 与头部结束后的新增输入 `D_body` |
| IV-F191 | 写明一般交接定理使用 `rrun false`，没有额外预读的结论使用 `rrun true`，`reader1` 满足后者 |
| IV-F192 | 写明 `same_next` 要求交接时已经取得的完整字节序列相同 |

`NgxLateRun.brought` 给出的执行不保持原始时间次序。依赖实际先后的性质，不能通过它或任何调整事件次序的转换来证明；后续阶段同样适用。

<a id="limits"></a>
## 限制

- [`iv-x-d3b1.md`](iv-x-d3b1.md) 与 [`iv-x-d3a.md`](iv-x-d3a.md) 中的其他限制保留。
- 只有安全性，没有生成完整性与活性。不涉及一般的内存安全与对象释放安全。
- 见证是函数模型的运行，没有向真实程序发送任何内容。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `NgxLate.reader_exact`、`NgxLate.reader_tight`、`NgxLate.reader_same` | 正文读取的字节守恒；上界；与分段无关 |
| `NgxLate.no_lag` | 晚到的执行与先读到的执行到达同一终态 |
| `NgxLateRun.brought`、`NgxLateRun.old_runs` | 与 `NgxInterim` 执行的对应，不是时序等价 |
| `NgxLateNext.exchange`、`NgxLateNext.exchange_text`、`NgxLateNext.same_next` | 请求边界与下一个请求的开始 |
| `HccLate.late_order`、`HccLate.late_ngx`、`HccLate.late_partial` | 三方时序；nginx 已读的内容 |
| `HccLate.late_interim`、`HccLate.late_observed` | 接到 IV-X-D3-A 与 HCC v1 |
| `HccLateWit.both_wait`、`HccLateWit.both_order`、`HccLateWit.both_safe` | 两个请求都等待各自的 100 |
| `HccLateWit.read_ahead` | 正文与下一个请求的字节一起读到 |

引用时必须注明：HCC v1 的固定提交；函数模型；[IV780](#iv780) 的执行域与 [IV779](#iv779) 的前提。引用 `Safe` 只得到该观察上的 `¬F`，要对执行本身下结论，还需要观察忠实于执行等条件（SD-II 的 F210）。
