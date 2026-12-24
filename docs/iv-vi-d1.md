# IV-VI-D1：后续请求的入口（IV211–IV220）

IV-VI-C 用条件 `NgxReuse.Reuse` 描述 nginx 怎样从一个请求走到下一个。它要求后一个请求从缓冲区的**开头**开始。真实的 nginx 不是这样：流水线中的请求从 `b->pos` 开始，前面还留着上一个请求的字节。两者一致，此前只有人工审查（`source-map.tsv` S05）和一条登记的缺口（[`impl-closure.md`](impl-closure.md) 的“流水线中的后续请求”）。

**结论：**

- 从缓冲区中间开始的请求，每一步都对应从开头开始的请求的一步：读取、解析器调用、缓冲区变化、函数调用与答案都相同，结束时显示的请求也相同。这对从入口到请求结束的全过程成立，包括头部与正文；
- 因此 `Reuse` 的两项要求被去掉：缓冲区从未用的字节开始，以及 `headers_in.server` 的长度为 0。新的条件是 `NgxEntry.ReuseIn`；
- nginx 复用连接时确实到达 `ReuseIn` 描述的状态，**仍然没有证明**。IV-O204-1 缩小了，没有闭合。

新文件是 [`implementations/lifecycle/NgxEntry.v`](../implementations/lifecycle/NgxEntry.v)；`ConnHS.v` 与 `ConnWit.v` 各增加了接回 IV-VI-C 的定理与见证。没有修改冻结的定义，没有给调用者添加步骤，没有新增 C 合同。

## 验收问题

1. **消除了哪些尚未证明的假设？** 两项，都在 `Reuse` 中：
   - “从 `b->pos` 开始与从缓冲区开头开始没有可观察的区别”。此前依靠人工审查，现在是定理（`NgxEntry.entry_refines`、`NgxEntry.shows_same`）；
   - “新请求的 `headers_in.server` 长度为 0”。现在证明没有步骤在写它之前读它（`NgxEntry.srv_unread`）。
2. **哪些新定理可以直接引用？** 见 [引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV220](#iv220)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 没有新的协议义务。它使 IV-VI-C 的那一条（RFC 9112 §6.3 与 §9.3：后一个消息从前一个的末尾开始，按自己的内容读取）在更弱的条件下成立：第二个请求可以从缓冲区的任意位置开始（`ConnHS.ngx_two_in`）。

<a id="iv211"></a>
## IV211：两种初始状态

| | 首个请求 `IVNgxCaller.start r` | 后续请求 `NgxEntry.start_in K r` |
| --- | --- | --- |
| 缓冲区内容 | `r` | `K ++ r`，`K` 任意 |
| `b->pos` | 0 | `|K|` |
| 解析状态 | 初值 | 初值 |
| 请求的字段 | `Fresh` | `Zeroed`：同 `Fresh`，但不要求 `headers_in.server` |

`K` 不受限制，所以下面几种情形都在内：上一个请求留在 `c->buffer` 里的字节；上一个请求用过的大缓冲区；把剩余字节搬到别处之后的缓冲区。`K` 为空时两种状态相同（`NgxEntry.start_in_nil`）。

<a id="iv212"></a>
## IV212：`Fresh` 各字段

| 字段 | 要求的值 | 谁先读它 | 现有依据 |
| --- | --- | --- | --- |
| `headers_in.server` 的长度 | 0 | Host 检查先写它，之后才读 | **不再需要**（`srv_unread`） |
| 请求行的指针、`http_version`、方法 | 没有要求 | 请求行解析成功时一起写入 | `Fresh` 本来就不约束 |
| 头部字段与 `connection_type` | 空 | 头部处理函数（重复检查）、保持连接的决定 | 人工审查：请求结构体清零 |
| `content_length_n` | -1 | 头部整理、正文 | 人工审查：`ngx_http_alloc_request` 赋值 |
| `chunked` | 0 | 头部整理、正文 | 人工审查：清零 |
| `keep_alive_n` | -1 | 头部整理 | 人工审查：`ngx_http_alloc_request` 赋值 |
| `r->keepalive` | 0 | 保持连接的决定，请求提前结束时 | 人工审查：清零 |
| 解析状态、解析指针与标志 | 初值 | 请求行解析 | 从字段条件到不变式是 VST 证明（`line_inv_init`）；字段条件本身是人工审查 |

其余五个字段的值确实会被读到，不能用同样的办法去掉。它们需要 `ngx_http_create_request` 与 `ngx_http_alloc_request` 的合同，两者都没有 VST 证明。

<a id="iv213"></a>
## IV213–IV214：非零起点的请求行

现有的 VST 证明已经支持非零起点，不需要改动：`line_inv_init` 对任意 `p0` 建立不变式，`run_headers_stream` 从 `Cfg w 0 p0 PNull p0 fresh` 开始给出循环的步骤。缺的是与调用者语义的连接，因为调用者只从 0 开始。

`NgxEntry.entry_line` 以 `run_headers_stream` 给出的那种步骤为前提，得到：

- 它是调用者从 `start_in` 开始的运行；
- 存在一个从 0 开始、只看 `p0` 之后字节的循环，最后一次调用返回相同的结果码与版本；
- 两者的 `b->pos` 相差一个固定的偏移 `j`，指向流中的同一个字节。

`j` 在使用最初的缓冲区时等于 `|K|`，缓冲区被清空或请求行被搬到新缓冲区之后是 0。

这条定理与 VST 结论之间按陈述对接：两者使用同一份模型文件 `SpecLineCaller.v`，但由两个工具链编译，没有在同一个内核里组合。

<a id="iv215"></a>
## IV215：剩余字节的内容

`NgxEntry.srel_got`：在每一个状态，已读的字节恰好是 `K` 接上对应运行的已读字节。没有字节丢失、改变或重复。适用于语义描述的全部缓冲区操作：追加、清空、搬移。

它从 `start_in` 开始计算。两个请求**之间**怎样处理缓冲区，不在内。

<a id="iv216"></a>
## IV216–IV217：入口的精化

| 定理 | 内容 |
| --- | --- |
| `NgxEntry.sim_step` | 一步对应一步，保持关系 `srel` |
| `NgxEntry.entry_refines` | 从 `start_in K r` 出发的每个运行，对应从 `start r` 出发的一个运行 |
| `NgxEntry.shows_same`、`NgxEntry.entry_shows` | 结束时程序显示的结果相同：方法、target、版本、头部、正文、保持连接的决定、剩余字节 |

`srel` 中各部分的强度：请求的字段、已存的头部行、已调用的函数及其答案**相等**；缓冲区中的位置与请求行的指针相差同一个偏移，指向相同的字节；结束的方式相同，结束位置相差 `|K|`。提前结束（读取失败、容量上限等）也一一对应。

方向是从真实的起点到规范的起点，这正是引用单请求定理需要的方向。反方向没有陈述。

<a id="iv218"></a>
## IV218：见证

| 见证 | 内容 |
| --- | --- |
| `ConnWit.inside_run` | GET 从偏移 56 开始，前面是 POST 的 56 个字节；请求行的指针从 56 开始，直到结束都用同一个缓冲区 |
| `ConnWit.moved_run` | 同样的起点，缓冲区满，请求行被搬到新缓冲区，指针从 0 开始 |
| `ConnWit.two_inside` | 两个请求连在一起，满足 `ReuseIn` 而**不满足** `Reuse`；第二个请求的内容与 HF 一致 |

见证中 `headers_in.server` 的初值取 7，说明它确实不需要为 0。都是模型内的运行。

<a id="iv219"></a>
## IV219：接回 `Reuse`

`ReuseIn K s s'` 与 `Reuse` 相比：

| 要求 | `Reuse` | `ReuseIn` |
| --- | --- | --- |
| 前一个请求正常完成，`rq_keep` 不为 0 | 需要 | 需要 |
| `b->pos` 到 `b->last` 是第一个请求剩下的字节 | 需要 | 需要 |
| `b->pos` 之前没有字节 | 需要 | **不需要** |
| `headers_in.server` 长度为 0 | 需要 | **不需要** |
| 其余五个字段与解析状态是初值 | 需要 | 需要 |

`NgxEntry.reuse_is_in`：满足 `Reuse` 就满足 `ReuseIn`。`NgxEntry.two_in` 从 `ReuseIn` 得到 IV-VI-C 的两个请求；`ConnHS.ngx_two_in` 是 `ConnHS.ngx_two` 在新条件下的形式，结论中的内容直接从程序自己的状态读出。两次提交与 `ProcOrigin` 陈述在去掉 `K` 的对应状态上，因为 `K` 不属于第二个请求读到的流。

表述与 IV-F63 相同：在客户端按请求划分逻辑写入、实现满足 `ReuseIn` 且两个请求均被接受的条件下，两个解析完成事件分别对应两次不同的逻辑写入，并满足 `ProcOrigin`。

<a id="iv220"></a>
## IV220：剩余合同与下一阶段的成本

IV-O204-1 剩余的内容：

| 剩余内容 | 涉及的函数 | 性质 | 成本估计 |
| --- | --- | --- | --- |
| 五个字段与解析状态是初值 | `ngx_http_create_request`、`ngx_http_alloc_request` | 初始化 | 较低。直线代码，主要是内存分配与清零的合同；依赖模块上下文与变量数组的分配 |
| `b->pos` 到 `b->last` 的字节原样交给下一个请求，`r->header_in` 指向正确的缓冲区 | `ngx_http_set_keepalive`、`ngx_http_create_request` | 缓冲区交接 | 中等。有普通缓冲区与大缓冲区两条路径，还有空闲链表 |
| 完成的请求走保持连接的路径 | `ngx_http_finalize_connection` | 策略 | 中等。读配置、引用计数与延迟关闭 |
| 决定之后 `r->keepalive` 没有被清零 | 见 `keepalive-writes.tsv` | 策略 | 高。涉及响应路径上的多个模块 |
| 缓冲区没有剩余时的下一次读取 | `ngx_http_keepalive_handler` | 读取 | 中等 |
| 正文读取期间多读的字节怎样回到 `header_in` | 正文读取函数 | 缓冲区交接 | 未审计。调用者语义让正文与头部使用同一个缓冲区，真实代码可以另用缓冲区 |

此外，端到端的 `SemCaller.line_steps` 仍只从 `p0 = 0` 陈述。`entry_line` 连接了循环的步骤，请求交给头部处理时的内存对应（`HeldLine`）还没有推广到 `p0 > 0`。这需要在 VST 工具链中修改，不新增 C 合同。

**没有覆盖：** 响应、连接关闭、超时；保持连接的决定是否符合 `Spec.persistent`（已知有偏差，见 [`iv-vi-c.md`](iv-vi-c.md) 的 IV209）；三个及以上的请求；HAProxy。

**检查。** `scripts/check-iv-life.sh`：`NgxEntry.v` 不加载 HTTP 理论，没有新的步骤关系，全部结论没有公理。

<a id="cite"></a>
## 引用清单

| 需要 | 引用 | 前提 |
| --- | --- | --- |
| 缓冲区中间开始的请求对应一个普通的单请求运行 | `NgxEntry.entry_refines` | `Fresh`；起点是 `start_in` |
| 结束时显示的结果相同 | `NgxEntry.entry_shows` | 同上；流由 0 到 255 的字节组成 |
| 请求行循环，从 C 合同给出的起点 | `NgxEntry.entry_line` | `run_headers_stream` 形式的步骤 |
| 初始的 `headers_in.server` 无关 | `NgxEntry.srv_unread` | 无 |
| 两个请求，较弱的复用条件 | `NgxEntry.two_in`、`ConnHS.ngx_two_in` | `ReuseIn`（没有证明）；后者另需 `Calls`、`ser_ok`、`Short` |

引用时必须写明 `ReuseIn` 没有证明。

## 下一步

建议先做初始化：`ngx_http_alloc_request` 与 `ngx_http_create_request` 中五个字段的合同。它成本最低，能把五个字段从人工审查变为机器证明。之后是 `ngx_http_set_keepalive` 的缓冲区交接。
