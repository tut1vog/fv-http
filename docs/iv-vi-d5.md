# IV-VI-D5：解析器出口与下一请求入口的实现对应（IV251–IV260）

IV-VI-D2 至 D4 证明了 nginx 三段 C 代码：新请求的初始化、缓冲区交接、正文结束。它们与解析器的合同之间还隔着几项人工写出的对应条件。

**结论：** 对一个普通缓冲区中的定长正文请求，两个请求的定理不再以 `NgxBody.InPlace` 为前提（`NgxExit.two_exit`、`ConnHS.ngx_two_exit`）。`InPlace` 中的三项条件现在这样处理：

| `InPlace` 的条件 | 现在 |
| --- | --- |
| A 处 `pos` 之后的字节，就是空行之后已收到的字节 | 由头部解析出口的字节对应 `SpecJoin.ExitRep` 推出；从请求行与头部的 VST 合同出发，`SemEntry.entry_to_exit` 给出 `ExitRep` |
| 此后没有再从连接读入字节 | 换成**存在性结论**：正文已完整位于缓冲区（`SpecBodyEnd.kept_in`，由 C 合同给出），所以存在一条不再读取就完成正文的调用者语义运行（`NgxExit.body_inside`），两个请求的定理使用这一条。没有证明所有符合入口条件的运行都不再读取（IV-F75） |
| `content_length_n` 就是解析出的长度 | 仍是前提，写在 `NgxExit.ExitAt` 中 |

请求不必从缓冲区开头开始：`NgxExit.request_next` 从任意起点出发，到达下一个请求的起点，前后使用同一种陈述。各结论的范围不同，见[引用清单](#cite)。有一个具体见证：前一个请求占 27 字节，本请求的头部在 27 到 74，正文 `abc` 在 74 到 77，下一个请求从 77 开始（`ExitWit.joined`）。

这些结论**没有**在一个内核里组合成对 nginx 二进制或整个程序的定理。两个 C 证明单元与调用者语义之间按同一份记录对接，“两边看到的是同一块内存”仍是前提，见 [IV260](#iv260)。IV-O204-1 继续保持开放。

## 验收问题

1. **消除了哪些尚未证明的假设？**
   - `NgxBody.InPlace` 不再是两个请求定理的前提，换成头部出口的对应 `ExitAt`。正文范围与正文之后的字节由推导得到；“没有再读入字节”换成存在一条不再读取的运行（IV-F75）。
   - `HeldLine` 与请求行出口此前只在缓冲区偏移 0 处陈述（`SemCaller.line_steps`），现在在任意起点成立（`SemEntry.line_exit_at`）。
   - 头部循环开始时的内存对应（`HRel`）由请求行出口推出（`SemEntry.buf_hrel`），此前是 `SemCaller.head_steps` 的前提。它仍以 `SameReq` 为条件，跨结构体的内存对应没有消除，见 [IV260](#iv260)。
   - 请求行循环不变式所需的整个缓冲区的字节、`pos`、`last` 与容量条件，由 `ngx_http_set_keepalive` 的 C 证明给出（`NextBuf.keep_buffer`、`Verif_process_line_new.line_inv_next`），此前只知道 `pos` 之后的字节。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV260](#iv260)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 没有新增协议义务。它把已有的一条消息边界结论推进到两端的解析器：持久连接上，`Content-Length` 为 `n` 的请求，其正文恰好是空行之后的 `n` 个字节，下一个请求从它们之后开始（RFC 9112 §6.2、§6.3、§9.3.2）。此前正文起点与下一次解析的起点都是人工条件；现在它们由头部解析出口和请求行循环的不变式连接。范围限于正文已在缓冲区中、nginx 用丢弃函数处理正文的情形。

<a id="iv251"></a>
## IV251：内存与字段的对应

| C 中的位置 | IV-VI-D2 至 D4 的记录 | 请求行单元（VST） | 头部单元（VST） | 调用者语义 |
| --- | --- | --- | --- | --- |
| `header_in->start` 到 `last` 的字节 | `kp_parsed`、`hd_before` | `q_cts` 的前 `q_last` 项 | `b_bs` | `cbuf`、`hbuf` |
| `pos - start` | `kp_head`、`hd_used` | `q_pos` | `b_pos` | `c_p0`、`h_pos`，空行之后是 `k + 1` |
| `last - start` | 字节的长度 | `q_last` | `b_last` | 已收到的长度 |
| `end - start` | `nb_cap` | `x_cap` | `b_cap` | 不出现 |
| `content_length_n` | `kp_body` | 不出现 | 不出现，由 `ngx_http_process_request_header` 写入 | `rq_cl` |
| 解析状态与指针 | `SpecRequestInit` | `x_P`，经 `LineInit` | `r->state` 为 0 | `fresh` |

**字节的比较范围。** nginx 在头部字段的冒号与行尾处写入 NUL，所以内存中的字节与收到的字节在头部内部不同。`ExitRep` 因此只要求从最后一个空行开始两者相同。正文与下一个请求都在这个范围内。

<a id="iv252"></a>
## IV252：`NextEntry` 与 `line_inv_new` 的前提差异

| `line_inv_new` 的要求 | `Handoff.NextEntry` | 本轮 |
| --- | --- | --- |
| 解析字段为初值 | 有 | 直接使用 |
| `pos` 与 `last` | 有 | 直接使用 |
| `pos` 之前的字节 | 没有 | `NextBuf.BufAt`：从 `start` 开始的全部字节 |
| `last <= end`，容量为正 | 没有 | `NextBuf.buf_model` |
| 容量不超过 `Int64.max_signed` | 没有 | 前提 `en_max` |
| `c->error`、`rev->ready`、`rev->timer_set` 是 0 或 1 | 没有 | 前提 `en_err`、`en_rdy`、`en_ts`。三者在 C 中都是一位的位域 |
| `headers_in.server` 是一个长度与指针 | 没有 | 前提 `en_srv` |

`NextBuf` 只覆盖连接自己的缓冲区（`hc->busy` 为空），这是本轮选定的普通缓冲区场景。大缓冲区路径仍然只有 IV-VI-D3 的 `NextEntry`。

<a id="iv253"></a>
## IV253、IV254：下一请求的解析入口

`NextBuf.keep_buffer` 说，`ngx_http_set_keepalive` 的每次返回，要么调用了 `ngx_http_close_connection`，要么 `NextEntry` 与 `BufAt` 同时成立：缓冲区从 `start` 到 `last` 的字节、`pos` 与 `end` 都与调用时相同。

`Verif_process_line_new.line_inv_next` 接着说，如果请求行循环的状态与这份记录相符（`AtEntry`），循环不变式就在前一个请求结束的偏移处成立，解析器的输入恰好是 `hd_next`。

消除的是模型不变式的独立假设。`AtEntry` 本身仍要求容量、`pos`、`last` 与缓冲区内容相符，`LineInit` 成立，所以两种内存表示之间的对应仍由人工提供（IV-F77）。

<a id="iv255"></a>
## IV255、IV256：非零起点

`SemEntry.line_exit_at` 把请求行循环的合同接到调用者语义，起点是任意的 `p0`。它给出运行、`HeldLine`，以及出口处缓冲区与解析位置的对应。`headers_in.server` 的长度取自出口处的内存，这与 `SemCaller` 相同。推广只需要一处新的模型论证：`SpecJoin.line_from`，即分段解析与从 `p0` 一次解析相同。

`NgxExit.request_next` 使用 IV-VI-D1 的 `NgxEntry.entry_refines`：从缓冲区中间开始的请求，对应从自己的字节开头开始的单请求运行；它结束后，下一个请求以同样的形式开始，字段满足 `Fresh`。因此同一个定理可以用于再下一个请求，但任意数量请求的归纳没有陈述。

实现语义 1.0 的文件没有修改。新文件 [`SemEntry.v`](../implementations/nginx/e2e/SemEntry.v) 登记为适配层，不进入 1.0 的基线。

<a id="iv257"></a>
## IV257、IV258：头部出口到正文入口

链条如下，每一步的前提都写在定理中：

1. `SemEntry.buf_hrel`：请求行出口的内存满足头部循环的入口关系。
2. `SemEntry.head_exit`：头部循环的合同到达空行时，调用者语义处于同一个位置，空行起的字节与内存相同（`ExitRep`）。
3. `SemEntry.entry_to_exit`：以上合并，从请求行的入口直到空行。
4. `NgxExit.prh_step`、`NgxExit.prh_exit`：空行到正文入口之间的一次调用，见下（IV-F76）。
5. `NgxExit.exit_in_place`、`NgxExit.two_exit`：由 `ExitAt` 与 `ngx_http_discard_request_body` 的 C 合同推出 `InPlace` 与 `TwoBody`。

**空行到正文入口（IV-F76）。** `entry_to_exit` 停在 `PPrh`，即调用 `ngx_http_process_request_header` 之前；`ExitAt` 从 `PClose` 开始，即调用成功返回之后。两者之间现在由定理连接：

| 内容 | 来源 |
| --- | --- |
| 从 `PPrh h k` 到 `PClose h k` | `NgxExit.prh_step`；条件是这次调用在请求的记录上有答案（`PCall`），且返回 `NGX_OK`。`NgxExit.prh_only` 说明没有别的途径到达 |
| `ExitRep` 保持 | 调用者语义中 `h`、`k` 不变。C 内存中这次调用不改写缓冲区，是前提 |
| 语义中的长度与分块标志 | 这次调用的答案 `out_content_length_n`、`out_chunked`，由该函数的合同 `PrhCallC` 决定（M04，`Verif_prh_header`） |
| 正文函数入口处的 `content_length_n` | 等于上一行的长度，是两个 C 单元之间的字段对应，前提 |
| 不是分块编码 | 适用范围 |

`NgxExit.prh_exit` 由这些条件得到 `ExitAt`；`SemEntry.entry_to_close` 从请求行入口一直到 `PClose`。

<a id="iv259"></a>
## IV259：组合见证

| 偏移 | 内容 |
| --- | --- |
| 0 到 27 | 前一个 `GET` 请求，含 nginx 写入的 NUL |
| 27 到 74 | `POST / HTTP/1.1`、`Host: a`、`Content-Length: 3`、空行 |
| 74 到 77 | `abc` |
| 77 到 82 | `GET /`，下一个请求的开头 |

| 层 | 定理 | 内容 |
| --- | --- | --- |
| C | `BodyWit.kept_run`、`BodyWit.buf_run` | 两个 C 函数依次在这段内存上执行；返回后 `pos` 在 77，整个缓冲区不变 |
| 调用者语义 | `ExitWit.to_empty` | 从偏移 27 运行到空行，`ExitAt` 对同一份记录成立 |
| 组合 | `ExitWit.joined` | 正文是 `abc`，下一个请求从 `GET /` 开始 |

两层使用同一份字节 [`SpecJoinWit.v`](../implementations/nginx/model/SpecJoinWit.v)。C 一侧仍是小分配器与逐字节 `memcpy` 的模型程序，**不是 nginx 的真实运行**。请求行与头部的两个 VST 合同没有在这段内存上具体执行。

<a id="iv260"></a>
## IV260：尚未连接的前提

| 类别 | 前提 | 出现在 |
| --- | --- | --- |
| 内存对应 | 头部单元出口的内存就是 `ngx_http_discard_request_body` 入口的内存（`BR` 与 `ExitAt` 使用同一份记录） | `NgxExit.TwoExit` |
| 内存对应 | `ngx_http_process_request_header` 不改写缓冲区 | `NgxExit.prh_exit` 中的 `ExitRep` |
| 字段 | 正文函数入口处的 `content_length_n` 等于头部处理的答案 | `NgxExit.ExitAt`、`NgxExit.prh_exit` |
| 跨阶段内存 | 正文处理返回后到 `ngx_http_set_keepalive` 之前相关内存不变 | `BodyEnd.Held`（IV-VI-D4） |
| 控制路径 | 头部处理之后调用 `ngx_http_discard_request_body`；决定保持连接；事件循环调用 `ngx_http_process_request_line` | 没有陈述为定理 |
| 环境 | `Alloc`、`Callees`、`BodyFns`、`Unit` 与区域互不相交 | IV-VI-D2 至 D4 |
| 执行 | 部分正确性：只谈返回的调用 | 全部 C 定理 |
| 组合 | 两套工具链的结论按记录对接，没有在同一个内核里代入 | `BR_model`、`BR_in`、`IR_model` |
| 平台 | 默认配置、LP64、kqueue | IV-VI-D2 至 D4 |

**两组跨结构体的内存对应（IV-F77）。** 它们仍是人工条件，逐项如下：

| 条件 | 要求 | 由它推出 |
| --- | --- | --- |
| `Verif_process_line_new.AtEntry`：`ngx_http_set_keepalive` 返回的记录与请求行循环的状态 | 容量；`pos` 与 `last`；缓冲区内容，每个字节在 0 到 255；解析字段满足 `LineInit`；容量不超过 `Int64.max_signed`；三个标志是 0 或 1；`headers_in.server` 的形状 | `line_inv` |
| `SemEntry.SameReq`：请求行与头部两个单元的结构体副本 | `pos`、`last`、缓冲区内容与剩余空间；`r->state` 为 0 | `HRel` |

所以 `line_inv` 与 `HRel` 不再是独立假设，但这**不是**内存表示的精化证明。

**没有覆盖：** 完整事件循环、分块正文过滤器、真实内存分配器、响应处理、连接策略、大缓冲区的整块字节对应、正文未完全到达的请求、由应用读取的正文、HAProxy。

**检查。** 拉取请求不运行 VST 工具链的构建（[`ci.md`](ci.md)），合入 main 之后才运行。`ngx_http_create_request-proof` 已在本地用同一版本的工具链完整构建并审计，38 条陈述都没有未声明的公理。`ngx_http_process_request_line-proof` 同样在本地完整构建并审计，41 条陈述。`SemEntry.v` 在本地只逐个证明检查了本文件，它依赖的 C 函数证明没有重新编译，只使用其陈述；端到端的完整构建与公理审计由 main 上的 `e2e/nginx` 完成。`scripts/check-iv-life.sh` 检查 178 条定理没有公理，`NgxExit.v` 不加载 HTTP 理论。`scripts/check-iv-layers.py` 确认实现语义 1.0 的基线没有变化。

<a id="cite"></a>
## 引用清单

三个组合结论的强度不同（IV-F78）：

| 结论 | 范围 |
| --- | --- |
| `NgxExit.request_next` | 任意非零起点的**一个**请求，以及下一请求的入口 |
| `ConnHS.ngx_two_exit` | **两个**请求的条件性结论，第一个请求从缓冲区开头开始；第一个请求的完成状态是存在量化的 |
| `ExitWit.joined` | 一个具体见证：非零起点、非空正文、下一请求的开头。下一请求没有读完 |

`ExitWit.joined` 中的 `w_calls` 只含一条具体记录，合同对它的成立由计算得到；C 一侧另行证明这条记录可以由模型程序的执行产生。这**不**表示已经建立两个完整请求的 C 执行。

| 需要 | 引用 | 前提 |
| --- | --- | --- |
| 保持连接返回后整个缓冲区不变 | `NextBuf.keep_buffer`、`NextBuf.buf_model` | `Alloc`、`Callees`、`KeepBuf` |
| 下一请求的请求行循环不变式 | `Verif_process_line_new.line_inv_next` | `nextbuf_ok`、`AtEntry` |
| 任意起点的请求行出口 | `SemEntry.line_exit_at` | `line_inv`、请求行循环的后置条件、监听端口的服务器配置 `HR` |
| 从请求行入口到空行，含内存对应 | `SemEntry.entry_to_exit` | 另加 `SameReq`、两个合同的执行记录 |
| 头部处理成功返回后到达正文入口 | `NgxExit.prh_step`、`NgxExit.prh_exit`、`SemEntry.entry_to_close` | `PCall` 的答案为 `NGX_OK`；字段对应 |
| 正文完整在缓冲区时，存在不再读取的完成运行，后面就是下一个请求 | `NgxExit.exit_in_place`、`NgxExit.exit_ends` | `kept_ok`、`kept_in`、`ExitAt` |
| 任意起点的一个请求，以及下一个请求的起点 | `NgxExit.request_next` | 同上，`InitRep` |
| 两个请求，不再以 `InPlace` 为前提 | `NgxExit.two_exit`、`ConnHS.ngx_two_exit` | `IR_model`、`BR_model`、`BR_in`、`TwoExit`；后者另需 `Calls`、`ser_ok`、`Short` |
| 前提可以同时成立 | `BodyWit.kept_run`、`BodyWit.buf_run`、`ExitWit.joined` | 模型程序 |

## 下一步

IV-VI-D6：把以上定理汇总为一条 nginx 双请求实现定理，并把 [IV260](#iv260) 的前提冻结为清单。之后不再深入 nginx 内部，转入 IV-VI-E 与 HF-III 的连接级语义对应。
