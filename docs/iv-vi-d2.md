# IV-VI-D2：nginx 请求初始化的实现级证明（IV221–IV230）

IV-VI-D1 之后，两个请求的定理还要求后一个请求的五个字段与解析状态是初值。此前这只有人工审查：读 `ngx_http_alloc_request` 的源码，看到结构体被清零，几个字段被赋值。

**结论：** 这一项现在由机器证明。对 nginx 1.31.10 发布源码中的 `ngx_http_create_request`，在[写明的前提](#premises)下，**每一次返回的调用，要么返回 `NULL`，要么返回一个各字段都是初值的请求**（`CreateRun.create_request_init`）。证明覆盖完整函数，不是代码片段。

nginx 复用连接时确实到达 `ReuseIn` 描述的状态**仍然没有完全证明**：本轮结束时，剩余字节的交接与保持连接的路径还缺合同。前者已由 IV-VI-D3 给出（[`iv-vi-d3.md`](iv-vi-d3.md)）。

## 验收问题

1. **消除了哪些尚未证明的假设？** 三项人工审查变为机器证明，都限于函数返回时，或在字段满足 `LineInit` 时；返回的内存怎样对应到解析入口仍是前提（见 [组合的强度](#strength)）：
   - 新请求的 `connection_type`、头部字段指针、`content_length_n`、`chunked`、`keep_alive_n`、`r->keepalive` 是初值；
   - 请求行解析状态、解析标志与 12 个解析指针是初值；
   - `line_inv_init` 中关于解析器字段的前提（VST 单元中的条件）。

   新增的是一个外部合同 `ReqMem.Alloc`，只描述分配与清零，不提任何结构体或字段。
2. **哪些新定理可以直接引用？** 见 [引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV229](#iv229) 与 [IV230](#iv230)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 没有新的协议义务。它消除了 IV-VI-C、IV-VI-D1 中那一条（RFC 9112 §6.3 与 §9.3：后一个消息从前一个的末尾开始，按自己的内容读取）所依赖的一项可信前提：后一个请求不带着前一个请求的消息长度、传输编码、连接选项或解析状态开始。`ConnHS.ngx_two_init` 是去掉这项前提后的形式。

<a id="iv221"></a>
## IV221：最小证明义务

记录 [`SpecRequestInit.v`](../implementations/nginx/model/SpecRequestInit.v) 列出后续代码先读后写的字段，`new_request` 是它们的初值。

| 字段 | 初值 | 使用者 |
| --- | --- | --- |
| `headers_in.server.len` | 0 | `Fresh`（`Zeroed` 不要求） |
| `headers_in` 的 26 个头部指针 | `NULL` | `Zeroed`：没有已存的头部 |
| `headers_in.connection_type` | 0 | `Zeroed` |
| `headers_in.content_length_n` | -1 | `Zeroed` |
| `headers_in.chunked` | 0 | `Zeroed` |
| `headers_in.keep_alive_n` | -1 | `Zeroed` |
| `r->keepalive` | 0 | `Zeroed` |
| `method`、`http_version` | 1、1000 | `line_inv` |
| `state`、四个 URI 标志、`http_minor`、`http_major` | 0 | `line_inv` |
| 12 个解析指针 | `NULL` | `line_inv` |

26 个头部指针对应默认配置。没有启用的 realip 与 DAV 模块另有 5 个，不在结构体里。

<a id="iv222"></a>
## IV222：赋值路径

行号是 1.31.10 的 `src/http/ngx_http_request.c`。

| 字段 | 写入的位置 |
| --- | --- |
| `content_length_n`、`keep_alive_n` | 656、657 行，赋值 -1 |
| `method`、`http_version` | 653、654 行，赋值 |
| 其余全部 | 没有赋值，只来自 589 行的 `ngx_pcalloc` |

同一函数后面还有四次分配（两个 `ngx_list_init`、`r->ctx`、`r->variables`），以及对 `r` 其他字段的约 20 次写入，其中 `http_state` 与四个 URI 标志是同一个 32 位单元里的位域。证明需要的正是：这些写入与分配都不改变上表的字段。`ngx_http_create_request` 之后还写连接的日志与日志上下文，它们在别的内存区域。

<a id="iv223"></a>
## IV223：复用与方法

| 现有部分 | 能否复用 |
| --- | --- |
| VST 单元中的 `ngx_http_request_t` | 不能。它们是裁剪过的结构体，位域写成整数；VST 2.17 不支持位域左值 |
| `ngx_http_handler` 单元（IV-II-A）的方法 | 能。从发布源码逐字切出函数与完整结构体，直接在 CompCert 的 Clight 小步语义上证明；`ClightDet.v` 原样使用 |
| `line_inv_init`、`run_headers_stream` | 能，不需要改动 |
| `NgxEntry.Zeroed`、`ReuseIn` | 能，不需要改动 |

完整函数的成本没有明显高于预估，所以没有退到代码片段。

[`extract.sh`](../implementations/nginx/clight/ngx_http_create_request-proof/extract.sh) 切出 `ngx_http_create_request`、`ngx_http_alloc_request`、`ngx_list_init`、用到的宏和全部结构体，函数体一行不改，并核对 17 个源文件的 SHA-256。

结论的形式是部分正确性：讨论所有**返回**的调用，不证明调用一定返回。

<a id="iv224"></a>
## IV224：分配与清零的外部合同

`ReqMem.Alloc` 是对 `ngx_create_pool`、`ngx_palloc`、`ngx_pcalloc` 的要求：

| 要求 | 内容 |
| --- | --- |
| 调用者的内存不变 | 三个函数都不改变属于调用者的区域的字节 |
| 新区域 | `ngx_pcalloc` 返回 `NULL`，或一个与调用者已有区域不相交的区域，8 字节对齐，不越过地址空间 |
| 清零 | `ngx_pcalloc` 返回的区域每个字节都是 0 |
| 稳定 | 调用者写自己的区域，不破坏分配器的状态 |

合同以“区域”和“字节”陈述，**没有提到请求结构体或任何字段**。字段是 0 或 `NULL` 是从字节与结构体布局证明出来的。`ngx_palloc.c` 是否满足它没有证明。`ngx_destroy_pool` 只在返回 `NULL` 的路径上调用，不需要合同。

<a id="iv225"></a>
## IV225–IV227：字段的初始化

证明分两步：

- `InitRun.alloc_runs`：沿 `ngx_http_alloc_request` 逐条语句执行。清零给出全部字段的初值，之后每次写入或保留它们（在同一结构体的其他偏移，或同一单元的其他位），或写入 653–657 行的值；
- `CreateRun.create_request_init`：接上 `ngx_http_create_request` 的其余部分，并用 C 表达式读回。结论是 `r->headers_in.chunked` 这样的表达式的值，不是偏移处的字节。

三组字段（IV225 头部与 `connection_type`，IV226 三个长度与编码字段，IV227 `r->keepalive` 与解析状态）由同一个定理给出，因为它们经过同一条执行。

`CreateRun.init_model`：从这样的调用读出的记录只能是 `SpecRequestInit.new_request`。

**结论不是空真。** 部分正确性的定理在没有调用返回时也成立，所以另外证明了一次执行：

- `InitWit.slot_alloc`：一个用 Clight 写成的小分配器满足 `Alloc`，所以合同没有矛盾；
- `InitWit.wit_run`：使用这个分配器，`ngx_http_create_request` 从程序的初始内存出发，确实返回一个请求；
- `InitWit.init_run_exact`：因此在这个程序上，`InitRun` 恰好是 `new_request`。

这次执行由一个 Clight 解释器算出，解释器相对 CompCert 语义的可靠性已证明（`ClightExec.exec_sound`）。小分配器是模型，不是 nginx 的分配器。

<a id="iv228"></a>
## IV228：连接到 `Zeroed` 与 `line_inv_init`

| 目标 | 定理 | 说明 |
| --- | --- | --- |
| `Zeroed` | `NgxInit.init_fresh`、`NgxInit.fresh_zeroed` | 由 `new_request` 得到的模型字段满足 `Fresh`，因此满足 `Zeroed` |
| `line_inv_init` | `Verif_process_line_new.line_inv_new` | 解析器字段由 `new_request` 给出时，对任意偏移 `p0` 得到循环不变式 |

`line_inv_new` 仍保留的前提是缓冲区内容与边界、连接与事件的三个标志，以及 `server` 字段的形状，都不是解析器的初始状态。

C 定理也给出 `headers_in.server.len = 0`，所以对 nginx 而言 `Fresh` 的六项全部成立，不必依赖 `srv_unread`。

<a id="strength"></a>
**组合的强度。** 分四项，不能合并成一句“C 初始化已接到解析器”：

| 内容 | 状态 |
| --- | --- |
| C 函数返回时，内存中的字段是初值 | 已证明（`CreateRun.create_request_init`） |
| 解析器字段满足 `LineInit new_request` 时有循环不变式；模型字段满足 `InitRep new_request` 时有 `Fresh` | 已证明（`line_inv_new`、`init_fresh`） |
| 同一次 C 执行返回的那块内存，就是后续解析入口的状态 | **没有证明** |
| `ngx_two_init` 的两项前提 `IR_model` 与 `TwoInit` 对真实执行成立 | **没有证明** |

`InitRep new_request q` 与 `Fresh q` 等价（`init_fresh`、`rep_fresh`），所以 `InitRep` 本身没有带来新的信息：它写明模型字段与 C 记录怎样对应，而对应成立是前提。`NgxInit` 中的 `IR` 是参数，`CreateRun.init_model` 是它应当取的合同，但两者没有在同一个内核里代入。本轮的进展是给初始字段提供了独立的 C 级依据，不是从 C 执行到上层结论的完整证明。

原因是三个部分由不同的工具链编译：C 证明与 `line_inv_new` 在 Rocq 9.1.1 的两个单元里，`NgxInit` 在 Rocq 9.3 里。它们共用文件 `SpecRequestInit.v`，各单元的结构体定义不同，字段按名字对应。`impl-closure-map.tsv` 因此把 M24 标为 `manual`。

<a id="iv229"></a>
## IV229：接回 `ReuseIn`

`NgxInit.ReuseInit` 把 `ReuseIn` 中的 `Zeroed` 换成“字段来自一次 `ngx_http_create_request` 调用的结果”。`NgxInit.reuse_init` 由它与前提 `IR_model`（C 合同的陈述）得到 `ReuseIn`，`NgxInit.two_init` 与 `ConnHS.ngx_two_init` 得到两个请求的结论，前提同样包括 `IR_model` 与 `TwoInit`，见[组合的强度](#strength)。结论中的位置有两种坐标，换算见 [`iv-vi-d1.md`](iv-vi-d1.md#offsets)。

| `ReuseIn` 的要求 | 现在的依据 |
| --- | --- |
| 五个字段是初值 | 函数返回时：C 证明，[全部前提](#premises)见下；返回的内存对应到上层状态：`InitRep`，前提 |
| 解析状态是初值 | C 证明，同上 |
| `headers_in.server` | 不要求（IV-VI-D1）；C 证明也给出 0 |
| 缓冲区可以从任意位置开始 | 已证明（IV-VI-D1） |
| 前一个请求正常完成，`rq_keep` 不为 0 | **外部前提** |
| `b->pos` 到 `b->last` 恰好是剩下的字节 | **外部前提** |
| 连接确实走保持连接的路径，并为后一个请求调用这个函数 | **外部前提** |

<a id="premises"></a>
**C 定理的全部前提。** 本文其他地方提到 C 证明时，都以这五项为准：

| 前提 | 内容 |
| --- | --- |
| `InitRun.Unit` | 全局环境：结构体定义是切出的那一份；`ngx_create_pool`、`ngx_palloc`、`ngx_pcalloc`、`ngx_destroy_pool`、`ngx_list_init`、`ngx_http_alloc_request` 这些名字绑定到相应的函数，后两个绑定到切出的函数体 |
| `ReqMem.Alloc` | 分配器合同，见 [IV224](#iv224) |
| `CreateRun.Entry` | 分配器可用；连接（224 字节）、它的日志（80 字节）与日志上下文（24 字节）属于调用者，在地址空间之内，两两不相交；`c->log` 指向该日志，`log->data` 指向该上下文 |
| 版本、配置与 ABI | nginx 1.31.10；没有编译 SSL、realip、DAV 与 stub status 的代码；CompCert 3.18，`arm64-macosx`，LP64 |
| 调用已经返回 | 部分正确性 |

字段的偏移、位域的位置与结构体的大小（请求 1344 字节）都来自这一个平台与配置（`result.json` 登记为 macOS、AArch64、LP64）。**不能**把布局的结论直接用到其他平台或其他编译选项；换一种构建需要重新运行切取与证明。

还有一段靠人工审查：结论成立于 `ngx_http_create_request` **返回的时刻**。从返回到解析器第一次读取之间，调用它的函数（`ngx_http_wait_request_handler`、`ngx_http_set_keepalive`）没有改写这些字段，没有证明。

<a id="iv230"></a>
## IV230：IV-O204-1 的状态

| 部分 | 状态 | 依据 |
| --- | --- | --- |
| 任意缓冲区起点 | 已证明 | `NgxEntry.entry_refines` |
| `headers_in.server` 初值无关 | 已证明，限于调用者语义 | `NgxEntry.srv_unread` |
| 双请求内容与消费位置 | 有条件地证明 | `ConnHS.ngx_two_in`、`ConnHS.ngx_two_init` |
| 五个字段的初始化 | **已证明**，限于函数返回时，[五项前提](#premises) | `CreateRun.create_request_init` |
| 解析状态的初始化 | **已证明**，同上 | 同上，`Verif_process_line_new.line_inv_new` |
| 返回之后到第一次读取之间字段不变 | 流水线请求已证明到 `ngx_http_set_keepalive` 返回为止 | [IV-VI-D3](iv-vi-d3.md) |
| 返回的内存对应到解析入口的状态 | 整个缓冲区与 `pos` 已由 [IV-VI-D5](iv-vi-d5.md) 给出，同一块内存仍是前提 | [组合的强度](#strength) |
| 跨请求剩余字节的交接 | 已由 IV-VI-D3 证明，限于有剩余字节的路径 | [IV-VI-D3](iv-vi-d3.md) |
| 正文使用独立缓冲区时的剩余字节 | 尚未审计 | IV-VI-D4 |
| `HeldLine` 的非零起点 | 已由 IV-VI-D5 证明 | [IV-VI-D5](iv-vi-d5.md#iv255) |
| 实际保持连接的控制路径 | 没有证明 | 见 IV-VI-D1 的成本表 |

IV-O204-1 再次缩小，没有闭合。

**成本。** 新单元约 2100 行 Rocq。其中可用于其他函数的是执行规则 `RunTo.v`、区域与分配合同 `ReqMem.v`、解释器 `ClightExec.v`，共约 900 行；其余是这两个函数专用的。下一项 `ngx_http_set_keepalive` 可以直接使用前一部分。它的困难在内容：有普通缓冲区与大缓冲区两条路径、空闲链表，以及复用同一块内存。

**没有覆盖：** `ngx_palloc.c` 的实现、调用一定返回、并发、日志系统、其他配置、HAProxy。

**检查。** 拉取请求不运行 VST 工具链的构建（[`ci.md`](ci.md)），合入 main 之后才运行。两个有改动的单元已在本地用同一版本的工具链完整构建并审计：`ngx_http_create_request-proof` 8 条陈述，`ngx_http_process_request_line-proof` 40 条，都没有未声明的公理。`scripts/check-iv-life.sh` 检查 `NgxInit.v` 没有公理，也不加载 HTTP 理论。

<a id="cite"></a>
## 引用清单

| 需要 | 引用 | 前提 |
| --- | --- | --- |
| `ngx_http_create_request` 返回的请求，各字段的值 | `CreateRun.create_request_init` | [全部五项](#premises)：`Unit`、`Alloc`、`Entry`、固定的版本配置与 ABI、调用已返回 |
| 同一结论，写成关系 | `CreateRun.init_model` | 同上；`Unit`、`Alloc`、`Entry` 与返回已在 `InitRun` 中 |
| 初始字段满足调用者语义的 `Fresh` | `NgxInit.init_fresh` | 字段满足 `InitRep`；真实返回的内存满足它没有证明 |
| 请求行循环的不变式，任意偏移 | `Verif_process_line_new.line_inv_new` | 解析器字段满足 `LineInit`；缓冲区、连接与事件的条件 |
| 两个请求，字段来自 C 函数 | `NgxInit.two_init`、`ConnHS.ngx_two_init` | `IR_model`、`TwoInit`（含 `InitRep` 与剩余的三项外部前提）；后者另需 `Calls`、`ser_ok`、`Short` |
| 在已知内存上执行一个 Clight 函数 | `ClightExec.run_returns` | 没有 `switch`、`goto` 与内存中的局部变量（循环由 IV-VI-D3 加入） |

## 下一步

IV-VI-D3：`ngx_http_set_keepalive` 与 `r->header_in` 的缓冲区交接。
