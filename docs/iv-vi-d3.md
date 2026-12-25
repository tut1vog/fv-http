# IV-VI-D3：nginx 跨请求缓冲区交接（IV231–IV240）

IV-VI-D2 之后，两个请求的定理仍然直接假设：后一个请求从前一个请求剩下的字节开始。此前这只有人工审查：读 `ngx_http_set_keepalive` 的源码，看到 `b->pos` 与 `b->last` 之间的字节没有被改动。

**结论：** 这一步现在由机器证明，普通缓冲区与大缓冲区两条路径都覆盖。对 nginx 1.31.10 发布源码中的完整函数 `ngx_http_set_keepalive`，在[写明的前提](#premises)下，如果调用时缓冲区里还有没消费的字节，那么**每一次返回的调用，要么在这次执行中调用了 `ngx_http_close_connection`，要么后一次 HTTP 解析的入口读到的恰好是这些字节，并且新请求的字段都是初值**（`Handoff.keep_handoff`）：

    NextBuffer = drop(Consumed, PreviousInput)

结论用 C 表达式的读值陈述，从 `ngx_http_process_request_line` 的参数 `rev` 开始：`c = rev->data`，`r = c->data`，再到 `r->header_in->pos` 与 `r->header_in->last` 之间的每个字节。

统一的表述：在外部函数满足指定内存保持合同的条件下，证明 `ngx_http_set_keepalive` 的两条有剩余字节路径保持缓冲区内容及请求初始字段。

**第一个分支的含义（IV-F69，由 IV-VI-D4 修正）。** 本报告最初写作“已经关闭连接”，说得过强。`Handoff.Closes` 的准确内容是：在这一次执行的状态序列中，有一次对 `ngx_http_close_connection(c)` 的调用并且它返回了，整个执行结束时的内存就是它返回时的内存。证明随 IV-VI-D4 加强，原来只说存在某次这样的调用，现在说的是同一次执行上的调用。`HandRun` 排除的恰好是满足 `Closes` 的执行，不多也不少。由此**不能**推出操作系统已经关闭连接，也不能推出此后没有别的处理：`ngx_http_close_connection` 没有合同。

IV-O204-1 **继续保持开放**：前一个请求的剩余字节确实停在这个缓冲区里、正文使用独立缓冲区、连接选择复用、事件循环把控制权交给下一个处理函数，都还是前提。

## 验收问题

1. **消除了哪些尚未证明的假设？** 三项人工审查变为机器证明，都限于 `ngx_http_set_keepalive` 有剩余字节的路径：
   - 从这个函数的入口到返回，剩余字节不变，并由新请求的 `header_in` 指向；使用大缓冲区时也一样；
   - 新请求创建之后，到 `ngx_http_set_keepalive` 返回为止，D2 证明的初始字段没有被改写；
   - 事件的处理函数被设为 `ngx_http_process_request_line`，从 `rev` 出发能找到这个新请求。

   `ReuseInit` 中“后一个状态从剩余字节开始”由此不再是单独的假设，换成 `Left`，见 [IV239](#iv239)。
2. **哪些新定理可以直接引用？** 见 [引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [C 定理的前提](#premises) 与 [IV240](#iv240)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 没有新增协议义务。它为已有的一条给出了 C 级依据：流水线中的后一个消息，从前一个消息的末尾开始，字节不丢失、不重复、不改变（RFC 9112 §6.3 的消息边界与 §9.3.2 的流水线）。此前 `ConnHS.ngx_two_init` 把这一步写在前提里，`ConnHS.ngx_two_hand` 改为引用 C 函数的合同。它不涉及响应次序。

<a id="iv231"></a>
## IV231：两个观察位置

| 位置 | 定义 | 内容 |
| --- | --- | --- |
| 前一个请求结束 | `Handoff.KeepEntry` | 调用 `ngx_http_set_keepalive(r)` 的时刻。缓冲区 `r->header_in` 存着字节 `w`，`pos` 在前 `k` 个字节之后，`last` 在末尾，`k` 小于 `w` 的长度 |
| 后一个请求入口 | `Handoff.NextEntry` | 函数返回的时刻。`rev->handler` 是 `ngx_http_process_request_line`；从 `rev` 按源码的取法读到新请求、它的初始字段、`pos` 到 `last` 的字节 |

第二个位置选在返回时，而不是 `ngx_http_process_request_line` 的第一条语句：两者之间是事件循环，本轮不展开。`next_det` 证明 `NextEntry` 读出的字节与字段由内存唯一决定，所以它不会同时容许两种答案。

<a id="iv232"></a>
## IV232：`ngx_http_set_keepalive` 的路径审计

行号是 1.31.10 的 `src/http/ngx_http_request.c`，函数从 3352 行开始。

| 步骤 | 对缓冲区与新请求的影响 | 处理 |
| --- | --- | --- |
| `b = r->header_in`，比较 `b->pos < b->last` | 只读 | 已证明 |
| `b != c->buffer`：遍历 `hc->busy` | 其他大缓冲区清空并移到 `hc->free`；`b` 的链节被释放，再取回，成为 `hc->busy` 的唯一一项 | 已证明 |
| `ngx_alloc_chain_link` | 取回刚释放的链节，不会分配，因此也不会失败 | 已证明 |
| `r->keepalive = 0`、`ngx_http_free_request(r, 0)` | 旧请求与它的内存池释放 | 前提：写入位置 |
| `c->data = hc`、`ngx_handle_read_event` | 失败时调用 `ngx_http_close_connection` | 前提：写入位置；失败的分支已证明 |
| `ngx_http_create_request(c)` | 新请求；`header_in` 取自 `hc->busy` 或 `c->buffer` | 已证明（扩展 D2） |
| `r->pipeline`、`c->data`、`c->sent`、`c->destroyed`、`c->pipeline` | 写新请求与连接的其他字段；`pipeline` 与已证明的字段在同一个位域单元 | 已证明 |
| `ngx_del_timer` | 只在 `timer_set` 时调用 | 前提：写入位置 |
| `rev->handler`、`ngx_post_event` | 设置处理函数，挂到队列末尾 | 已证明 |

审计没有发现改动剩余字节的写入。

<a id="iv233"></a>
## IV233：三条路径

| 路径 | 条件 | 本轮 |
| --- | --- | --- |
| 普通缓冲区 | `pos < last`，`b == c->buffer`，`hc->busy` 是 `NULL` | **已证明**，`KeepRun.pick_own` |
| 大缓冲区 | `pos < last`，`b != c->buffer`，`b` 属于 `hc->busy` 中恰好一个链节 | **已证明**，`KeepRun.pick_large` |
| 没有剩余字节 | `pos == last` | 只审计：释放或清空缓冲区，处理函数是 `ngx_http_keepalive_handler`。没有字节需要交接，下一个请求从新读到的字节开始 |

普通缓冲区路径中，`hc->busy` 是 `NULL` 是必要的条件：`ngx_http_create_request` 优先取 `hc->busy` 中的缓冲区。如果 `b == c->buffer` 而 `hc->busy` 不空，新请求会指向另一个缓冲区。1.31.10 的 HTTP/1.x 代码只在三处改变 `r->header_in`：`ngx_http_alloc_large_header_buffer` 的两处与 `ngx_http_copy_pipelined_header` 的一处，每次都同时把新缓冲区放在 `hc->busy` 的首位。所以两者应当一致；这一点是人工审查，不是定理。

<a id="iv234"></a>
## IV234：缓冲区的表示

`KeepRun.c_buf` 只有两块内存：`ngx_buf_t` 本身（`pos`、`last` 两个指针），以及从某个起点开始的字节 `w`。没有提到 `start`、`end` 与容量，证明不需要它们。

证明在一张“互不相交的区域，每个区域带着少量已知字段”的清单上进行（`Cells.v`）。每条写入落在一个区域内，其他区域的内容不变；清单由入口处的 `KeepEntry` 给出。

<a id="iv235"></a>
## IV235–IV237：剩余字节、`header_in` 与初始字段

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| IV235 | 从 `pos` 到 `last` 的字节在返回时与调用时相同，等于 `skipn k w` | `Handoff.keep_handoff` 的 `ne_bytes` |
| IV236 | 新请求的 `header_in` 就是选定的缓冲区 | `InitRun.alloc_runs`（按 `Src` 给出来源）、`CreateRun.create_runs` |
| IV237 | D2 的初始字段保持到 `ngx_http_set_keepalive` 返回 | `Handoff.keep_handoff` 的 `ne_init` |

三项来自同一条执行（`KeepRun.keep_runs`），所以可以同时使用：字节、缓冲区与字段属于**同一块返回时的内存**。D2 只在 `ngx_http_create_request` 返回时给出字段。

D2 的陈述没有改变。`ngx_http_create_request` 的证明推广为同时给出 `header_in` 的来源，并说明调用者的其他区域不变。

<a id="iv238"></a>
## IV238：大缓冲区路径

可以复用，并已完成。从 `r->keepalive = 0` 到返回的证明（`KeepRun.rest_runs`）只要求“`ngx_http_create_request` 会找到缓冲区 `b`”，两条路径各自证明这一点。大缓冲区路径另外需要对 `hc->busy` 的循环做归纳，链表长度任意。

额外的条件是：链表的各节、各缓冲区互不相交，`b` 恰好在其中一个链节里。

**结论不是空真。** `HandWit.v` 给出两次具体执行，一条路径一次，缓冲区内容都是已消费的 CR LF 加上 `GET /`（`HandWit.hand_paths`、`HandWit.hand_run`）。执行由 D2 的解释器算出，解释器增加了循环。其中被调用的外部函数是满足合同的空函数，分配器是小模型；**不是 nginx 的真实运行**。

<a id="iv239"></a>
## IV239：接回 `ReuseInit`

共用的记录是 [`SpecHandoff.v`](../implementations/nginx/model/SpecHandoff.v)：调用前的字节、已消费的个数、返回后的字节、新请求的字段。`Handoff.hand_model` 证明任何一次这样的执行都满足

    hd_next = skipn hd_used hd_before  且  hd_init = new_request

`NgxHand.hand_reuse` 由它得到 `ReuseInit`，`NgxHand.two_hand` 与 `ConnHS.ngx_two_hand` 得到两个请求的结论。

| `ReuseInit` 的要求 | 现在的依据 |
| --- | --- |
| 初始字段 | C 证明，来自同一条执行 |
| 后一个请求从剩余字节开始 | C 证明，加上前提 `Left` |
| 缓冲区前面的字节 `K` | 不再是任意的：它就是同一个缓冲区中已消费的部分（`NgxHand.hand_whole`） |
| 前一个请求正常完成，`rq_keep` 不为 0 | **外部前提** |

`Left` 说：进入 `ngx_http_set_keepalive` 时缓冲区里 `pos` 之后的字节，就是第一个请求的解析停下时没有消费的字节。这是评审同意暂时保留的假设，也是 IV-VI-D4 的内容。审计找到了它的一个具体起点：正文读完后，`ngx_http_copy_pipelined_header`（`src/http/ngx_http_request_body.c`）把独立缓冲区里多读的字节复制回 `header_in`，必要时换到一个大缓冲区。

**组合的强度。** C 定理与两个请求的定理仍由两个工具链编译，按同一个记录和同一条合同陈述对接，没有在同一个内核里代入：`HR` 是参数，`HandRun` 是它应当取的关系。`impl-closure-map.tsv` 中 M25 因此标为 `manual`。`InitRep` 仍是模型字段与 C 记录之间的对应条件，与 D2 相同。

**`K` 的边界（IV-F71）。** `hand_whole` 说 `K ++ hd_next = hd_before`，所以 `K` 由交接记录确定。这条记录与前一个请求真实解析之间的联系仍然需要 `Left`。`Left`、`InitRep`、`HR_model` 与 `start_in` 都是跨层对应条件。IV-VI-D4 在两类正文路径上推出了 `Left`，条件各不相同，见 [`iv-vi-d4.md`](iv-vi-d4.md#iv249)。

<a id="premises"></a>
## C 定理的前提

| 前提 | 内容 |
| --- | --- |
| `InitRun.Unit`、`ReqMem.Alloc` | 与 D2 相同，见 [`iv-vi-d2.md`](iv-vi-d2.md#premises)。`Alloc` **新增**一条 `al_ready_store`：调用者写自己的区域后，分配器仍然可用。可信前提的变化汇总在 [`iv-vi-d4.md`](iv-vi-d4.md#premises) |
| `KeepRun.Callees` | 四个外部函数的绑定，以及其中三个的**写入位置**，见下 |
| `Handoff.KeepEntry` | 调用时还有剩余字节；两条路径之一的条件；连接、日志、日志上下文、两个事件、`ngx_http_connection_t`、旧请求、缓冲区、字节与事件队列的首尾互不相交，并在地址空间之内；指针字段互相指对 |
| 版本、配置与 ABI | nginx 1.31.10；没有 SSL、realip、DAV、stub status 与调试日志；macOS、AArch64、LP64，使用 kqueue |
| 调用已经返回 | 部分正确性 |

`KeepRun.Callees` 只写函数可以改哪里，**不写结果是什么值**：

| 函数 | 允许写入调用者的哪些位置 |
| --- | --- |
| `ngx_http_free_request` | 日志的 `action`、日志上下文、连接末尾的标志；旧请求不再可用 |
| `ngx_handle_read_event` | `rev` 中 `data` 以外的部分 |
| `ngx_event_del_timer` | 同上，以及 `wev` 中的定时器节点 |
| `ngx_http_close_connection` | 没有要求。经过它的执行只得到 `Closes`：它被调用并返回，结束时的内存就是它返回时的内存 |

因此缓冲区的字节与 `pos`、`last` 不被改动，对这三个函数而言是合同，对其余代码是证明。

一处有意的收窄：如果事件队列末尾的事件正好是这个连接自己的 `rev` 或 `wev`，`KeepEntry` 不成立（`KeepRun.Tail` 要求末尾在队列头或一块独立的内存）。

<a id="iv240"></a>
## IV240：IV-O204-1 的状态

**各路径的覆盖**

| 从前一个请求到后一个请求 | 普通缓冲区 | 大缓冲区 | 没有剩余字节 | 正文用独立缓冲区 |
| --- | --- | --- | --- | --- |
| 解析停止后，剩余字节仍在 `r->header_in` | 前提 `Left` | 前提 `Left` | 不适用 | 尚未审计 |
| `ngx_http_set_keepalive` 保持剩余字节 | **已证明** | **已证明** | 只审计 | 尚未审计 |
| 新请求的 `header_in` 指向该缓冲区 | **已证明** | **已证明** | 只审计 | 尚未审计 |
| 初始字段保持到函数返回 | **已证明** | **已证明** | 没有证明 | 没有证明 |
| 事件循环调用 `ngx_http_process_request_line(rev)` | 前提 | 前提 | 没有证明 | 没有证明 |
| 从该入口继续的解析 | 条件性：`NgxEntry.entry_refines` | 同左 | 同左 | 同左 |

**总体状态**

| 部分 | 状态 | 依据 |
| --- | --- | --- |
| 任意缓冲区起点、`headers_in.server` 无关 | 已证明 | IV-VI-D1 |
| 初始字段与解析状态 | 已证明，到 `ngx_http_set_keepalive` 返回为止 | IV-VI-D2、`keep_handoff` |
| 跨请求剩余字节的交接 | **已证明**，限于有剩余字节的两条路径与[前提](#premises) | `keep_handoff` |
| 双请求内容与消费位置 | 有条件地证明 | `ConnHS.ngx_two_hand` |
| 第一个请求结束到 `ngx_http_set_keepalive` 之间的剩余字节（`Left`） | 前提 | IV-VI-D4 |
| 正文使用独立缓冲区时的剩余字节 | 本轮尚未审计 | 见 [`iv-vi-d4.md`](iv-vi-d4.md) |
| `HeldLine` 的非零起点、返回的内存对应到解析入口的状态 | 已由 IV-VI-D5 连接，同一块内存仍是前提 | [IV-VI-D5](iv-vi-d5.md) |
| 决定保持连接，并调用到 `ngx_http_set_keepalive` | 前提 | 未安排 |
| 返回后到处理函数执行之间内存不变，事件标志（如 `timedout`）正常 | 前提 | 未安排 |
| `Alloc`、`Callees` 对真实函数成立 | 前提 | 未安排 |

IV-O204-1 再次缩小，没有闭合。HAProxy 的 IV-O205-1 没有变化。

**成本。** 新增约 1200 行 Rocq，另外推广了 D2 的约 300 行。可用于其他函数的是区域清单 `Cells.v`（约 250 行）。D2 的估计“困难在内容”成立：主要工作是大缓冲区的链表，不是缓冲区本身。

**没有覆盖：** 连接策略、响应处理、内存池、事件循环、调用一定返回、并发、其他配置、HAProxy。

**检查。** 拉取请求不运行 VST 工具链的构建（[`ci.md`](ci.md)），合入 main 之后才运行。`ngx_http_create_request-proof` 已在本地用同一版本的工具链完整构建并审计，18 条陈述都没有未声明的公理。`scripts/check-iv-life.sh` 检查 `NgxHand.v` 没有公理，也不加载 HTTP 理论。

<a id="cite"></a>
## 引用清单

| 需要 | 引用 | 前提 |
| --- | --- | --- |
| `ngx_http_set_keepalive` 返回时，下一次解析读到的字节与字段 | `Handoff.keep_handoff` | [全部前提](#premises)；结论含调用 `ngx_http_close_connection` 的分支（`Closes`） |
| 同一结论，写成记录 | `Handoff.hand_model` | 已在 `HandRun` 中，它排除 `Closes` 的执行 |
| `ngx_http_create_request` 返回的请求用哪个缓冲区 | `CreateRun.create_runs` | `Unit`、`Alloc`、`Entry`、`Src` |
| 两条路径各有一次执行 | `HandWit.hand_paths` | 模型程序 |
| 由交接得到 `ReuseInit` | `NgxHand.hand_reuse` | `HR_model`；`HandInit`（含 `Left`、`InitRep` 与正常完成） |
| 两个请求，字段与剩余字节都来自 C 函数 | `NgxHand.two_hand`、`ConnHS.ngx_two_hand` | `IR_model`、`HR_model`、`TwoHand`；后者另需 `Calls`、`ser_ok`、`Short` |
| 在一组不相交区域上推进 C 语句 | `Cells.st_frame` 等 | 无 |

## 下一步

[IV-VI-D4](iv-vi-d4.md) 在两类正文路径上把 `Left` 变成推导结论。把 `NextEntry` 接到请求行解析的入口条件属于 IV-VI-D5。
