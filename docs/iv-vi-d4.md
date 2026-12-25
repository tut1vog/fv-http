# IV-VI-D4：请求正文结束与跨请求剩余字节的连续性（IV241–IV250）

IV-VI-D3 证明了 `ngx_http_set_keepalive` 把缓冲区里没消费的字节交给下一个请求，但仍然假设 `Left`：调用它的时候，这些字节就是上一个请求的解析没有消费的那些。

**结论：** 在两类路径上，`Left` 不再是前提，而是由 nginx 1.31.10 的 C 源码推出。

- **正文就在解析头部的缓冲区里**（没有正文，或 `Content-Length` 正文已全部到达，由 `ngx_http_discard_request_body` 跳过）。在[写明的前提](#premises)下，`BodyEnd.body_handoff` 证明

      skipn k w_keep = skipn p w_parse,   p = h + cl

  左侧是进入 `ngx_http_set_keepalive` 时的缓冲区与 `pos`；右侧是请求头解析完成时的缓冲区与消费位置，`h` 是已消费的头部，`cl` 是正文长度。
- **正文读进了独立缓冲区**。`BodyEnd.copy_handoff` 证明，从 `ngx_http_copy_pipelined_header` 的调用开始，保持连接时看到的恰好是 `header_in` 原有的未读字节接上正文之后多读的字节。

没有任何前提比较这两个位置的字节。有一次正文为 `abc` 的具体执行（`BodyWit.kept_run`），所以第一条不是空真。

IV-O204-1 **继续保持开放**。两类路径各自还有一个到 HTTP 解析结果的对应条件，见 [IV249](#iv249)；分块正文等路径没有覆盖，见 [IV250](#iv250)。

## 验收问题

1. **消除了哪些尚未证明的假设？**
   - 在上述两类路径上，`NgxHand.Left` 由 C 定理与更小的条件推出（`NgxBody.body_left`）。更小的条件只谈头部解析器或正文读取器**自己结束时**的状态，不谈 `ngx_http_set_keepalive`。
   - `ngx_http_copy_pipelined_header` 更换缓冲区时字节不丢失、不改变，此前是源码审查。
   - IV-F69：`ngx_http_set_keepalive` 的另一分支现在有同一次执行上的调用证据（`Handoff.Closes`），此前只知道有某次关闭函数的调用以同样的内存返回。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [C 定理的前提](#premises) 与 [IV250](#iv250)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 没有新增协议义务。它为消息边界规则补上了正文这一段的 C 级依据：`Content-Length` 正文恰好占 `cl` 个字节，下一个消息从它之后开始（RFC 9112 §6.2、§6.3；流水线见 §9.3.2）。范围限于正文已在缓冲区中的情形。

<a id="iv241"></a>
## IV241：两个观察位置

| 位置 | 定义 | 内容 |
| --- | --- | --- |
| A，请求头解析完成 | `BodyEnd.BodyEntry` | 调用 `ngx_http_discard_request_body(r)` 的时刻。`r->header_in` 存着 `w`，`pos` 在前 `h` 个字节之后；`content_length_n` 是 `cl`；正文没有读过，也没有丢弃过 |
| A′，正文读完 | `BodyEnd.CopyEntry` | 调用 `ngx_http_copy_pipelined_header(r, buf)` 的时刻。`header_in` 还有未读的 `z`，`buf` 在正文之后还有 `u` |
| B，保持连接 | `Handoff.KeepEntry`（IV-VI-D3） | 调用 `ngx_http_set_keepalive(r)` 的时刻。缓冲区存着 `w'`，`pos` 在前 `k` 个字节之后 |

IV-VI-D3 的 `Left` 就是 A 与 B 之间的关系。

<a id="iv242"></a>
## IV242：从正文结束到 `ngx_http_set_keepalive`

行号属于 1.31.10 的 `src/http/`。

| 步骤 | 位置 | 对 `header_in` 的影响 | 处理 |
| --- | --- | --- | --- |
| 丢弃正文 | `ngx_http_request_body.c` 633，过滤器 848 | 正文在缓冲区内时，`pos` 前移 `cl` | **已证明**（`BodyRun.discard_runs`） |
| 正文超出缓冲区时继续丢弃 | 785 | 读入栈上的缓冲区，最后经 837 行复制多读的字节 | 只审计 |
| 读取正文 | 32，295 | 预读的部分前移 `pos`；其余读入 `rb->buf` | 只审计；分块过滤器另有合同（M19） |
| 多读的字节复制回来 | 467 | 见 [IV246](#iv246) | **已证明**（`CopyRun`） |
| 响应、日志与请求收尾 | 从处理函数到 `ngx_http_request.c` 2999 | 审计没有发现写入：`r->header_in` 只在 `ngx_http_request.c` 607、1736、1818 与 `ngx_http_request_body.c` 530 赋值 | 前提 `BodyEnd.Held` |
| 调用 `ngx_http_set_keepalive` | `ngx_http_request.c` 3050、3059 | 只在引用计数为 1、没有读到连接末尾、没有在读正文、`r->keepalive` 为真时到达 | 控制路径前提 |

`Held` 只说：从正文结束到 B，没有代码写 `r->header_in`、该缓冲区的 `pos` 与 `last`、以及两者之间的字节。它列出位置，不提内容。

<a id="iv243"></a>
## IV243：正文的四种情形

| 情形 | 剩余字节在哪里 | 本轮 |
| --- | --- | --- |
| 没有正文 | `header_in`，`pos` 不动 | 经过 `ngx_http_discard_request_body` 时**已证明**；只经过 `ngx_http_read_client_request_body` 时只审计 |
| 定长正文 | 全部在 `header_in` 中：`pos` 前移 `cl` | 由 `ngx_http_discard_request_body` 跳过时**已证明**；由应用读取时只审计 |
| 定长正文，超出缓冲区 | nginx 按剩余长度读取，不会多读；下一个请求不在缓冲区里 | 没有字节需要交接 |
| 分块正文 | `header_in` 内由过滤器前移 `pos`；独立缓冲区中可能多读 | 从 `ngx_http_copy_pipelined_header` 开始**已证明**；过滤器在 `header_in` 内的移动没有接上 |

独立缓冲区有多读的字节时，`header_in` 应当已经读空：`ngx_http_read_client_request_body` 先用完预读的字节，才会分配新缓冲区。这一点是审计。它对换缓冲区的两条路径是必要的条件（`z = []`）：nginx 换缓冲区时不复制 `header_in` 的剩余部分。在空间足够的路径上，定理允许 `z` 不为空。

<a id="iv244"></a>
## IV244：剩余字节的统一表示

`BodyEnd.Unread ge m r u`：在内存 `m` 中，C 表达式 `r->header_in->pos` 与 `r->header_in->last` 之间的字节是 `u`。

它不提缓冲区从哪里开始、`pos` 是多少、是哪一个缓冲区，所以能够比较 A 与 B 两个不同的缓冲区。`unread_det` 证明 `u` 由内存唯一决定。验收等式就是这样得到的：两边都是同一块内存的 `Unread`。

<a id="iv245"></a>
## IV245：正文在 `header_in` 中

`BodyRun.discard_runs` 证明 `ngx_http_discard_request_body` 的每次返回都是 `NGX_OK`，`pos` 前移 `max(0, cl)`，字节不变，`content_length_n` 减为 0。它调用的 `ngx_http_test_expect` 与 `ngx_http_discard_request_body_filter` 都是真实的函数体。

`BodyEnd.body_left` 用 `Unread` 陈述，`BodyEnd.body_handoff` 加上 `Held` 与 `KeepEntry` 得到验收等式，`BodyEnd.body_next` 再接上 IV-VI-D3：执行要么调用了 `ngx_http_close_connection`，要么下一次解析读到 `skipn (h + cl) w`。

<a id="iv246"></a>
## IV246–IV248：`ngx_http_copy_pipelined_header`

合同是 `BodyEnd.copy_left`：返回值是 `-1`，或者返回 0 且 `Unread` 等于 `z ++ u`。函数体没有任何部分作为假设，外部只有分配器与 `memcpy`。

| 编号 | 路径 | 条件 | 定理 |
| --- | --- | --- | --- |
| IV246 | 没有多读，或就是同一个缓冲区 | `buf == b` 或 `n == 0` | `CE_none` |
| IV247 | `header_in` 有空间 | `n <= b->end - b->last` | `CopyRun.room_runs` |
| IV248 | 换成 `hc->free` 的第一个缓冲区 | 空间不够，`hc->free` 不空 | `CopyRun.free_runs` |
| IV248 | 新分配一个缓冲区 | 空间不够，`hc->free` 为空 | `CopyRun.new_runs` |

换缓冲区之后，新缓冲区的链节位于 `hc->busy` 的首位，这正是 IV-VI-D3 大缓冲区路径的入口条件，两条换缓冲区路径的具体执行都一直走到 `ngx_http_set_keepalive` 返回。

审计附注：多读的字节超过 `large_client_header_buffers.size` 时函数返回 `NGX_ERROR`。定理把它归入返回值 `-1` 的分支，不谈之后的处理。

**见证。** `BodyWit.v` 在模型程序中执行两次调用。

| 执行 | 内容 | 下一次解析读到 |
| --- | --- | --- |
| `BodyWit.kept_run` | 缓冲区为 CR LF（已消费）、`abc`、`GET /`，`Content-Length` 为 3 | `GET /` |
| `BodyWit.copied_runs`，三条路径 | 独立缓冲区在正文后多读 `GET /` 或 `GET /abc` | 多读的字节 |

模型程序使用小分配器、逐字节循环的 `memcpy` 和什么都不写的外部函数。`BodyWit.memcpy_ok` 证明这个循环满足合同。**不是 nginx 的真实运行。**

<a id="iv249"></a>
## IV249：接回 `NgxHand.Left`

共用的记录是 [`SpecBodyEnd.v`](../implementations/nginx/model/SpecBodyEnd.v)，`BodyModel.kept_model` 与 `BodyModel.copied_model` 是它的合同。`NgxBody.body_left` 由合同推出 `Left`，`NgxBody.two_body` 与 `ConnHS.ngx_two_body` 给出两个请求的结论，前提中不再有 `Left`。

正文长度的部分在调用者语义上证明：`NgxBody.close_pos` 说，非分块请求的结束位置恰好是空行之后再加 `max(0, cl)`。

`Left` 换成了什么：

| 路径 | 仍需说明的条件 | 性质 |
| --- | --- | --- |
| `NgxBody.InPlace` | A 处 `pos` 之后的字节，就是空行之后已收到的字节；`content_length_n` 就是解析出的长度；此后没有再从连接读入字节 | 头部解析器出口与 C 内存的对应 |
| `NgxBody.Copied` | A′ 处两个缓冲区剩下的字节，就是语义中正文之后的字节 | 正文读取器出口与 C 内存的对应 |

第二条较强：它包含了正文过滤器的结论。

**IV-F71 的边界。** `NgxHand.hand_whole` 从交接记录确定 `K`，即 `K ++ hd_next = hd_before`。这条记录与上一个请求真实解析的联系，在这里由 `Left` 的推导给出，限于上表两类路径。`InitRep`、`HR_model` 一类的合同参数与 `start_in` 仍是跨层对应条件，两个工具链仍按同一份记录对接，没有在同一个内核里代入。`impl-closure-map.tsv` 中 M26、M27 因此标为 `manual`。

<a id="premises"></a>
## C 定理的前提

| 前提 | 内容 |
| --- | --- |
| `InitRun.Unit`、`ReqMem.Alloc`、`KeepRun.Callees`、`Handoff.KeepEntry` | 与 [IV-VI-D3](iv-vi-d3.md#premises) 相同；`Alloc` 的一处改动见下表 |
| `BodyRun.BodyFns` | 两个被调函数的真实函数体，以及 `ngx_event_del_timer` 的写入位置（与 `Callees` 相同） |
| `CopyRun.CopyFns` | 两个被调函数的真实函数体，以及 `memcpy` 的 C 标准含义：两段内存不相交时，目标得到源的字节，其他位置不变 |
| `BodyEnd.BodyEntry` | A 处：主请求，非分块，没有 `Expect`，正文没有读过或丢弃过，**完整的正文已在缓冲区中**；各内存区域互不相交 |
| `BodyEnd.CopyEntry` | A′ 处：四种情形之一成立；换缓冲区时 `header_in` 已读空；各内存区域互不相交 |
| `BodyEnd.Held` | 从正文结束到 B，没有代码写 `Unread` 读取的位置 |
| 版本、配置、ABI 与部分正确性 | 与 IV-VI-D3 相同 |

**可信前提的变化**

| 轮次 | 前提 | 变化 | 原因 |
| --- | --- | --- | --- |
| IV-VI-D3 | `Alloc.al_ready_store` | **新增** | 调用者写自己的区域后，分配器仍然可用。旧请求释放后还要再分配，所以需要它。此前的报告没有单独登记（IV-F70） |
| IV-VI-D4 | `Alloc.al_palloc` | **加强** | `ngx_palloc` 的结果是 `NULL` 或一块新的、不相交的区域。此前只说原有区域不变。新分配缓冲区的路径需要它 |
| IV-VI-D4 | `CopyFns` 中的 `memcpy` | **新增** | C 标准库函数 |
| IV-VI-D4 | `Held` | **新增** | 见 [IV242](#iv242) |
| IV-VI-D4 | `NgxHand.Left` | 在两类路径上**消除**，换成较小的出口条件 | 见 [IV249](#iv249) |

<a id="iv250"></a>
## IV250：IV-O204-1 的状态

**各正文路径的覆盖**

| 正文 | 到正文结束 | 正文结束到 B | 上一请求的解析结果对应 A 或 A′ | `ngx_http_set_keepalive` 之后 |
| --- | --- | --- | --- | --- |
| 没有正文，经丢弃函数 | **已证明** | 前提 `Held` | 前提 `InPlace` | **已证明**（IV-VI-D3） |
| 没有正文，只经读取函数 | 只审计 | 前提 | 前提 | 同上 |
| 定长，在缓冲区中，被丢弃 | **已证明** | 前提 `Held` | 前提 `InPlace` | 同上 |
| 定长，在缓冲区中，由应用读取 | 只审计 | 前提 | 前提 | 同上 |
| 分块，读入独立缓冲区 | 复制部分**已证明**，过滤器是前提 | 前提 `Held` | 前提 `Copied` | 同上 |
| 分块，全部在 `header_in` 中 | 没有连接 | 前提 | 前提 | 同上 |
| 丢弃时超出缓冲区 | 只审计 | 前提 | 前提 | 同上 |

最后一列都不包括 `ngx_http_close_connection` 的分支，也不包括没有剩余字节的情形。

**总体状态**

| 部分 | 状态 |
| --- | --- |
| 缓冲区起点、初始字段、`ngx_http_set_keepalive` 的交接 | 已证明（IV-VI-D1 至 D3） |
| 上一请求结束到 `ngx_http_set_keepalive` 的剩余字节 | **两类路径已证明**，以 `Held` 与出口对应为条件 |
| 解析器出口与 C 内存的对应、`HeldLine` 的非零起点、`NextEntry` 接到解析入口 | 没有连接，IV-VI-D5 |
| 汇总为一条双请求的实现级符合性定理 | IV-VI-D6 |
| 决定保持连接并调用到 `ngx_http_set_keepalive`，返回后的事件循环 | 前提，未安排 |
| `Alloc`、`Callees`、`memcpy` 对真实函数成立 | 前提，未安排 |

IV-O204-1 再次缩小，没有闭合。HAProxy 的 IV-O205-1 没有变化。

**没有覆盖：** 完整的事件循环、内存池、终止性、并发、响应处理、其他配置、HAProxy。

**检查。** 拉取请求不运行 VST 工具链的构建（[`ci.md`](ci.md)），合入 main 之后才运行。`ngx_http_create_request-proof` 已在本地用同一版本的工具链完整构建并审计，33 条陈述都没有未声明的公理。`scripts/check-iv-life.sh` 检查 `NgxBody.v` 没有公理，也不加载 HTTP 理论。

<a id="cite"></a>
## 引用清单

| 需要 | 引用 | 前提 |
| --- | --- | --- |
| 正文在 `header_in` 中时，保持连接看到的就是正文之后的字节 | `BodyEnd.body_handoff` | `Unit`、`Alloc`、`BodyFns`、`BodyEntry`、`Held`、`KeepEntry` |
| 同上，直到下一次解析的入口 | `BodyEnd.body_next` | 另加 `Callees`；结论含调用 `ngx_http_close_connection` 的分支 |
| 正文在独立缓冲区中的对应结论 | `BodyEnd.copy_handoff`、`BodyEnd.copy_next` | `CopyFns`、`CopyEntry` 代替 `BodyFns`、`BodyEntry` |
| 比较两个时刻或两个缓冲区的未读字节 | `BodyEnd.Unread`、`BodyEnd.unread_det` | 无 |
| 前提可以同时成立 | `BodyWit.kept_run`、`BodyWit.copied_runs` | 模型程序 |
| 由 C 合同得到 `Left` | `NgxBody.body_left` | `BR_model`、`CR_model`；`InPlace` 或 `Copied` |
| 两个请求，不再以 `Left` 为前提 | `NgxBody.two_body`、`ConnHS.ngx_two_body` | `IR_model`、`BR_model`、`CR_model`、`TwoBody`；后者另需 `Calls`、`ser_ok`、`Short` |

## 下一步

IV-VI-D5：把 `NextEntry`、`HeldLine` 与实际的解析入口接起来，同时处理 `InPlace` 所需的解析器出口对应。
