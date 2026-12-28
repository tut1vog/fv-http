# IV-X-D3-B2-A：提前最终响应（IV801–IV830）

> **状态：已验收，结果 C，其中两个子域达到 A（用户 2026-12-28 裁决）。** 评审整改 IV-F193–IV-F198 已并入正文，见[整改记录](#fixes)。后续阶段见 [`iv-x-d3b2b.md`](iv-x-d3b2b.md)。

> nginx 可以在请求正文到齐之前就写出最终响应。本轮在函数模型中证明：这个响应仍属于当前请求；正文的每个字节要么被处理，要么被丢弃，要么没有记录；只有整个正文都被取走之后，连接才会交给下一个请求。HCC v1 能承接两个请求都已写完的情形，但不能表达请求还没有写完时的响应，也没有地方记录剩余正文的去向。

- **结果是 C，其中两类情形达到 A。** 实现一侧的证据由程序模型推出；安全定义只能承接其中一部分（[IV830](#iv830)）。
- **达到 A 的两类情形：** HAProxy 已经把两个请求都写完，只有 nginx 还没读完第二个；以及所有正文都已读完的执行。
- **停在 C 的情形：** 响应已经出现，而请求的写方（客户端或 HAProxy）还没有写完这个请求。对 HCC v1 来说，如实的记录没有一种能判为 `Safe`，而“只列出已写完的消息，并声明列表完整”这种记录会被判为 `Viol`（[IV829](#iv829)）。
- **新增可信前提**：IV-O419、IV-O420a、IV-O420b（[IV809](#iv809)）。
- HCC v1、HCC-X1、HF、HS 与 SD-II 的定义没有改动，也没有为得到 `Safe` 调整模型。

新文件在 `implementations/lifecycle/`：`NgxEarly.v`（提前响应的步骤与归属），`NgxFate.v`（决定连接去向的字段，正文字节的记录），`NgxEarlyNext.v`（下一个请求的开始，已读的区间），`HccLess.v`（关于 HCC v1 记录的事实），`HccEarly.v`（三方时序，接到 HCC v1），`HccEarlyWit.v` 与 `HccEarlyTwo.v`（见证）。

## 验收问题

1. **消除了哪些尚未证明的假设？** 在[执行域](#iv810)内，“nginx 在读完正文之后才生成最终响应”（IV-O402）不再需要。没有移出其他编号前提。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** IV-X-D3-B1-R 的全部前提，加上 IV-O419、IV-O420a 与 IV-O420b。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** RFC 9112 §9.3：服务器必须读完整个请求正文，否则在发送响应之后关闭连接，不然剩余数据会被误当作下一个请求。本轮证明，即使最终响应早于正文，nginx 的函数模型在复用连接时也已经取走整个正文；没有取完时，连接不会交给下一个请求（`NgxFate.reuse_done`、`NgxFate.no_reuse_early`）。结论以 IV-O419 与 IV-O420b 为条件。没有证明正文最终会读完，也没有证明连接最终会关闭，这两点是活性。

## IV801：IV-O402 的依赖盘点

| 位置 | 依赖 | 本轮的处理 |
| --- | --- | --- |
| `NgxJoint.JHead` | 响应开始时 `o_left = false`，即正文已经结束 | 保留。另加步骤 `NgxEarly.EHead` |
| `NgxInterim`、`NgxLateRun`、`NgxLateNext` 的定理 | 建立在 `JHead` 上 | 不改。经 `NgxEarly.beside_inv` 与 `NgxEarly.settled` 使用 |
| 响应中的请求方法 | 由已接受的请求读出 | 提前响应时还没有已接受的请求，改由请求行留下的字段读出（`NgxEarly.Meth`） |
| `HccFeed.Done`、`HccLate.late_observed` | nginx 恰好接受两个请求 | 不改。提前的情形另有 `HccEarly.early_observed` |
| HAProxy 的步骤 `HapFeed.sstep` | 不依赖。请求还在转发时，它已经允许响应通过 | 直接沿用 |

## IV802：现有定义的表达能力

| 定义 | 能否表达提前的最终响应 |
| --- | --- |
| HF | `HFExpect` 与 `HFExpectConn`（HF131–HF140）已有提前响应与随后关闭连接的规则。没有逐字节的正文去向。本轮没有把 nginx 的提前响应执行接到这些定义 |
| HCC v1 | 读方未读完时能表达：`ip` 给出已读的区间。写方未写完时不能（[IV829](#iv829)）。没有剩余正文去向的字段 |
| HCC-X1（`XOneH1B`） | 有未完成的读取 `bp` 与“写方记录是否完整”的标志。含未完成读取的观察一律不是 `Safe`（`XOneH1B.partial_not_safe`） |

## IV803、IV804：区分的状态

| 状态 | 模型 |
| --- | --- |
| 正文未完成 | `o_left = true` |
| 请求已交给处理器 | `o_hand = true` |
| 最终响应已经开始 | `o_sent = true` |
| 响应提前 | `NgxEarly.early`：以上三项同时成立 |
| 处理器读取正文，或丢弃正文 | `NgxFate.how`：`Processed`、`Discarded`，由处理器调用的函数决定 |

处理与丢弃使用同一组读取步骤，区别只是 nginx 调用了哪个函数。模型不根据响应内容判断。

<a id="iv805"></a>
## IV805–IV807：nginx 的局部函数模型

依据是 nginx 1.31.10 的 `ngx_http_request.c` 与 `ngx_http_request_body.c`。`NgxFate.ctl` 保存 `ngx_http_finalize_connection` 与正文读取函数所看的字段：

| 字段 | C 代码 |
| --- | --- |
| `k_cnt` | `r->main->count` |
| `k_call` | 处理器对正文函数的调用是否已经返回 |
| `k_disc`、`k_read` | `r->discard_body`、`r->reading_body` |
| `k_gone` | `recv` 返回 0 或错误 |
| `k_resp`、`k_open` | 还没有发生的 `ngx_http_finalize_request` 调用：响应一次，丢弃正文的处理函数一次 |

三个时刻分别建模：

| 时刻 | 模型 |
| --- | --- |
| 响应结束 | `o_sent = true`，输出已经写完 |
| 请求处理结束 | `k_end = true`：引用计数为 1 时的 `ngx_http_finalize_connection` |
| 连接交给下一个请求 | `XKeep`；另外的出口是关闭 `XShut` 与延迟关闭 `XLinger` |

**源码阅读中的一个事实。** `ngx_http_finalize_connection` 与 `ngx_http_set_keepalive` 都不检查正文还剩多少字节。复用是否安全，取决于引用计数、`discard_body`、`reading_body` 这几个字段，以及每个处理器在结束请求之前都调用过读取或丢弃正文的函数。后一条是前提 IV-O419。

## IV808：事件记录

`NgxFate.fev` 按连接上的字节位置记录：

| 任务中的事件 | 本轮的记录 |
| --- | --- |
| Received | `FCame`：从内核读到 |
| Examined | 定长正文的过滤器只计数，不检查字节的值；没有单独的事件，与下面两项同时发生 |
| Processed | `FTook n Processed`：为请求 `n` 取走，交给正常处理 |
| Discarded | `FTook n Discarded`：为请求 `n` 取走并丢弃 |
| Pending | 不是事件。没有记录就是待定 |
| Closed | `FShut`；延迟关闭期间读掉的字节是 `FLost`，不属于任何请求。本阶段没有证明 `FLost` 的区间对应实际收到的字节，不能单独作为完整的生命周期证据；IV845 补上了这一联系（`HccOctets.lost_came`） |

关闭连接不会把待定的字节改记为丢弃。

<a id="iv809"></a>
## IV809：新增可信前提

| 前提 | 内容 | 直接假设响应来源正确？ | 直接假设回传对象正确？ | 去掉之后 | 依据 |
| --- | --- | --- | --- | --- | --- |
| **IV-O419** | 经过审查的处理器路径，在结束请求之前调用过读取正文或丢弃正文的函数 | 否 | 否 | 连接没有带着未处理正文交接之前，归属与“没有记录就是待定”仍成立；交接之后归属没有证明，复用时正文已读完也不再成立，`HccEarlyWit.no_duty` 是反例 | 源码阅读，只限于审查过的路径：静态文件、`return`、特殊响应、autoindex、flv、mp4、gzip_static、stub_status、memcached 与 413。不推广到其他配置或扩展模块 |
| **IV-O420a**（传输环境） | 出现终止性输入之后，这条连接不会再给出任何字节。终止性输入是读到 EOF，或 nginx 判定为终止的读取错误，不包括 `NGX_AGAIN` | 否 | 否 | 见下 | 内核接口的一般性质 |
| **IV-O420b**（程序控制） | nginx 不会把已经判定输入终止的连接交给下一个请求（模型中 `XKeep` 与 `XRaw` 要求 `k_gone k = false`） | 否 | 否 | 见下 | 源码阅读：`ngx_http_finalize_connection` 在 `read->eof` 时关闭。它不检查 `c->error`，这时可能仍设置长连接；由 IV-O420a，这样的连接上不会再形成请求，下一次读取时关闭 |

各条都不提到响应属于谁，也不假设正文已经读完。`ngx_http_read_discarded_request_body` 在读到 EOF 或错误时也返回 `NGX_OK`，所以没有 IV-O420b 就不能排除带着未读正文继续使用连接。`NgxFate.xstep` 本身仍是由源码阅读得到的函数模型，没有 C 合同。

`HccEarlyWit.no_duty` 是去掉 IV-O419 的模型中的一次运行：响应写出，连接继续使用，交接给下一请求的缓冲区仍包含上一请求的 5 个未处理的正文字节，而没有任何记录说明这些字节被处理或丢弃。下面三件事要分开：

| 陈述 | 状态 |
| --- | --- |
| 没有 IV-O419 时，模型允许这个反例 | 已证明 |
| nginx 的所有自带处理器都满足 IV-O419 | 没有一般定理，只审查了上面列出的路径 |
| 真实 nginx 存在不安全的执行 | 没有证明 |

它给出的线索是：审查其他处理器时，应当检查这一调用。

<a id="iv810"></a>
## IV810：执行域

- HTTP/1.1，请求用 `Content-Length` 定界，没有 Transfer-Encoding。
- 一条客户端连接，一条后端连接，没有重试。
- 提前的最终响应只由 nginx 生成，HAProxy 回传。HAProxy 不自行生成响应。
- 接到 HCC v1 的定理要求：nginx 已完成一个请求，第二个请求在处理器中，HAProxy 已写完两个请求。
- 不包括：分块正文、HTTP/2 与 HTTP/3、处理器以外的内部跳转。

<a id="iv811"></a>
## IV811–IV820：响应与剩余正文

### 目标一：响应归属

| 结论 | 定理 |
| --- | --- |
| 每个最终响应要么属于一个已完成的请求，要么是最后一个事件，属于处理器手中的当前请求，编号与文本都由它决定 | `NgxEarly.attributed` |
| 正文结束后，它就是那个已完成请求的响应 | `NgxEarly.attributed_after` |
| 每个请求至多一个最终响应 | `NgxEarly.early_counted` |

归属来自请求对象与编号，没有比较内容，也没有用正文作依据。

### 目标二：剩余正文的去向

| 情形 | 结论 | 定理 |
| --- | --- | --- |
| 请求已完成 | 正文的每个字节都为这个请求取走，并且全部是处理，或者全部是丢弃 | `NgxFate.fate_past` |
| 请求未完成 | 读取位置之前的字节已经取走；从读取位置起的字节既没有处理，也没有丢弃 | `NgxFate.fate_open` |
| 连接已关闭 | 之后不会再取走任何字节，待定的字节保持待定 | `NgxFate.shut_stays` |

第二行在连接关闭后同样成立，所以去向无法确定的情况保留了下来。

### 目标三：连接复用的条件

`NgxFate.reuse_done`：如果执行释放了当前请求对象，并让连接等待下一个请求，那么此时正文已经结束，响应已经写完，正文的每个字节都有去向。它的推论 `NgxFate.no_reuse_early` 说明，提前响应的状态不能直接复用连接。下一个请求从哪里开始，由 `NgxEarlyNext.early_exchange` 给出，它直接使用 IV800 的交接定理 `NgxLateNext.exchange`。

**关于先后的说明。** `NgxEarly.settled` 说明正文结束之后的状态也能由旧模型的一次执行到达。那次执行可能在正文之后才写出响应，所以它只用于当前状态上的结论。关于先后的结论（`NgxFate` 的全部定理、`HccEarly.early_order` 与见证）都直接在新的执行上证明。

<a id="iv821"></a>
## IV821–IV825：见证

`HccEarlyWit.early_runs` 是客户端、HAProxy 与 nginx 的执行。请求是带 `Expect: 100-continue`、正文 5 个字节的 `POST`。nginx 的处理器调用丢弃函数，该函数先写出 100，发现没有正文，然后处理器写出最终响应。

| 任务 | 时刻 | 客户端已发送 | nginx | 正文的记录 |
| --- | --- | --- | --- | --- |
| IV821 | `a` | 只有头部 | 100 与最终响应都已写出并回传，正文还缺 5 个字节 | 空 |
| IV822 | `b`，接在 `a` 之后 | 加上正文 | 丢弃了正文，没有新的响应 | 5 个字节都是 `Discarded`，属于请求 0 |
| IV823 | `d`，接在 `a` 之后 | 只有头部 | 读取失败，连接关闭 | 只有 `FShut`；5 个字节没有去向 |
| IV824 | `c`、`c'`，接在 `b` 之后 | 同 `b` | 连接保留，然后建立下一个请求对象 | 加上 `FKept 0` |

IV825 的请求、响应与生命周期记录就是定理中的 `x_e`（响应事件）、`x_f`（字节记录）与 `j_lives`（已完成的请求）。这些执行来自函数模型，没有向真实程序发送任何内容。

## IV826–IV828：安全观察

### IV827：HCC v1 能承接的情形

`HccEarly.early_observed`：nginx 已完成第一个请求，第二个请求的正文还没有读完，它的响应可以已经写出；HAProxy 已写完两个请求。这时用 HCC v1 原有的字段作记录，nginx 的第二次读取记为未完成的区间 `ip`。记录良构、一致，请求目标都能识别时是 `Safe`。

`HccEarlyTwo.early_two_safe` 给出具体状态：第二个请求的响应已经回传给客户端，nginx 还有 5 个正文字节没读。对同一份输出取五个客户端读取位置，得到的五种观察都是 `Safe`。这个状态由 `HccLateWit` 的执行片段组合而成，满足 `HccEarly.EOrder`，本阶段没有给出一次从头到尾的 `egrun`；IV841 补上（`HccEarlyRun.run_safe`）。

**这个 `Safe` 不说明剩余正文的去向。** 记录只说 nginx 读到了哪里。

### IV826：IV-O415 所缺的观察

写方还没有写完请求 `k`，而请求 `k` 的响应已经存在，例如见证的时刻 `a`。HCC v1 的写方记录 `iw` 是“已写消息的完整列表”，或者“没有记录”。

| 记录的写法 | HCC v1 的结果 | 定理 |
| --- | --- | --- |
| 只列出已写完的消息 | 良构的记录判为 `Viol` | `HccLess.unfinished_viol` |
| 不给出写方的列表 | 其他部分不变时判为 `Gap` | `HccLess.less_Gap`，具体见 `HccEarlyTwo.early_two_safe` |
| 列出这条消息，但正文内容写成未知 | 不完整，不能是 `Safe` | `HccLess.content_unknown` |

`HccLess.safe_needs_message` 把它们合在一起：如果一个 `Safe` 的记录中有编号 `k` 的响应，写方的列表就必须含有多于 `k` 条内容已知的完整消息。所以请求未写完时，如实的记录不可能是 `Safe`。第一行的 `Viol` 不对应程序的错误，它来自记录格式的含义。

**适用条件。** `HccLess.unfinished_viol` 与 `HccLess.safe_needs_message` 都要求上游一侧的每个响应都对应某个请求，也就是没有连接级响应（记录中不出现编号为 `None` 的响应）。本阶段的执行满足这一条。判为 `Viol` 还要求观察良构，并且写方的列表按“已写消息的完整列表”理解。

### IV828：与 HCC-X1 对照

`XOneH1B` 可以标明写方的记录不完整，因此不必采用会被判为违规的那种写法。它也能表达未完成的读取和被中止的交换。但含有未完成读取的观察一律不是 `Safe`（`XOneH1B.partial_not_safe`），它自己的提前响应例子 `XOneH1Ex.h1b_early` 是 `HGap`，理由与本轮一致：观察没有说明剩余正文变成了什么。本阶段没有从 IV 的执行构造 HCC-X1 的观察，所以时刻 `a` 与 `d` 在 HCC-X1 中得到什么结果，本阶段的状态是**待验证**。后续阶段已经构造这些观察并给出判定，见 [`iv-x-d3b2b.md`](iv-x-d3b2b.md)。

<a id="iv829"></a>
## IV829：实现证据与安全定义之间的缺口

| 编号 | 实现一侧已有的证据 | HCC v1 | HCC-X1 |
| --- | --- | --- | --- |
| 1 | 响应属于一个还没有写完的请求（`NgxEarly.attributed`） | 不能表达“正在写第 `k` 条消息” | 可以标明写方记录不完整；具体结果在本阶段待验证 |
| 2 | 每个正文字节是处理、丢弃还是待定（`NgxFate.fate_past`、`NgxFate.fate_open`） | 没有字段 | 没有字段。未完成的读取总是阻止 `Safe` |
| 3 | 复用时前一个正文已经全部取走（`NgxFate.reuse_done`） | 由下一次读取的开始位置间接体现 | 由边界条件间接体现 |
| 4 | 关闭之后待定的字节永远待定（`NgxFate.shut_stays`） | 没有字段 | 有中止状态，但不能与未完成的读取一起给出 `Safe` |

这些缺口交给 SD-II 判断。IV 一侧能提供的证据是：响应的归属、每个字节的记录、连接是复用还是关闭。是否应当把“响应已完成、剩余正文未读、连接已关闭”判为安全，是安全定义的问题；协议是否保证它，是 HS 的问题。本文不提出具体的定义修改。

<a id="iv830"></a>
## IV830：裁决

**用户裁决：通过，取结果 C，两个子域达到 A。** 下表是提交时的依据。

| 结果 | 是否符合 |
| --- | --- |
| A 归属与生命周期由程序模型推出，现有安全观察能够承接 | 部分符合：两个请求都已写完，或者所有正文都已读完 |
| B 实现结论仍依赖独立的生命周期或交接合同 | 不符合：归属与去向是定理。IV-O419 是对处理器的要求，不是交接合同；但复用的结论确实以它为条件 |
| **C 实现证据充分，安全定义无法表达或无法完成判定** | **符合：请求未写完时（[IV829](#iv829) 第 1、2、4 行）** |
| D 程序模型不足以建立执行 | 不符合：四种执行都已构造 |

随裁决确定：

1. IV-O402 在 [IV810](#iv810) 的执行域内关闭。
2. IV-O415 拆为两项。**IV-O415a**（安全定义的接口需求）：表达写方正在写的请求、响应与未写完请求的关联、剩余正文的去向，转交 SD-II。**IV-O415b**（跨程序归属的证明）：未完成请求的响应从 nginx 到 HAProxy 再到客户端的归属，留在 IV，见 [`iv-x-d3b2b.md`](iv-x-d3b2b.md)。IV 不自行修改 HCC v1。
3. 接受 IV-O419，作为已审查处理器路径的合同；有条件接受 IV-O420，并拆为 IV-O420a 与 IV-O420b。

IV-O417 保持暂缓。

<a id="fixes"></a>
## 评审整改

| 编号 | 整改 |
| --- | --- |
| IV-F193 | IV-O419 限于审查过的处理器路径；`no_duty` 的结论改为缓冲区仍包含未处理正文；分开“模型允许”“一般定理”“真实执行” |
| IV-F194 | IV-O420 拆为传输环境 IV-O420a 与程序控制 IV-O420b，后者单独给出源码依据；写明 `NGX_AGAIN` 不是终止 |
| IV-F195 | 写明 `FLost` 在本阶段没有联系到实际收到的字节 |
| IV-F196 | 写明 HCC v1 的不可能性定理要求没有连接级响应，以及判为 `Viol` 的条件 |
| IV-F197 | HCC-X1 在 IV 具体执行上的结果降为待验证 |
| IV-F198 | IV-O415 拆为 IV-O415a 与 IV-O415b |

<a id="limits"></a>
## 限制

- [`iv-x-d3b1r.md`](iv-x-d3b1r.md) 中的其他限制保留。
- 请求未写完时，HAProxy 回传的响应属于哪个客户端请求，本阶段只有见证中的具体执行；一般定理见 IV840（`HccWhose.whose`）。已写完的情形由 `HccEarly.early_observed` 给出。
- 带缓冲的正文读取不产生提前响应；不带缓冲的读取可以产生，nginx 这时把 `keepalive` 清零，模型中是 `k_read`。没有为它单独构造见证。
- `NgxEarlyNext.finish` 说明剩余正文到达之后执行可以继续到结束，不说明程序一定会走到那里。
- 只有安全性，没有活性。不涉及一般的内存安全。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `NgxEarly.attributed`、`NgxEarly.attributed_after`、`NgxEarly.early_counted` | 提前响应的归属与个数 |
| `NgxEarly.late_runs`、`NgxEarly.beside_inv`、`NgxEarly.settled` | 与 `NgxLateRun` 执行的对应，不保持时间次序 |
| `NgxFate.fate_past`、`NgxFate.fate_open`、`NgxFate.shut_stays` | 正文字节的去向 |
| `NgxFate.reuse_done`、`NgxFate.no_reuse_early` | 连接复用的条件 |
| `NgxEarlyNext.early_exchange`、`NgxEarlyNext.second_ip` | 下一个请求的开始；第二个请求已读的区间 |
| `HccEarly.early_order`、`HccEarly.early_observed` | 三方时序；接到 HCC v1 |
| `HccLess.less_Safe`、`HccLess.less_Gap`、`HccLess.unfinished_viol`、`HccLess.safe_needs_message` | HCC v1 对较少信息的记录的判定 |
| `HccEarlyWit.early_runs`、`HccEarlyWit.no_duty` | 四种执行；没有 IV-O419 时的反例 |
| `HccEarlyTwo.early_two`、`HccEarlyTwo.early_two_safe` | 第二个请求提前响应时的状态与判定 |

引用时必须注明：HCC v1 的固定提交；函数模型；[IV810](#iv810) 的执行域与 [IV809](#iv809) 的前提。引用 `Safe` 只得到该观察上的 `¬F`，要对执行本身下结论，还需要观察忠实于执行等条件（SD-II 的 F210）。
