# PC-III-B-FINAL：nginx 1.31.10 源码符合性审计（PC81–PC90）

这份审计把 PC-III-B3 的实现侧连接模型 `PCNgxConn.IStep`（[`pc.md`](pc.md) PC71–PC80）对到 nginx 1.31.10 的真实 C 源码。它是**人工审查**：读源码，逐个函数写出它对应的 `IStep` 构造子，以及对不上的地方。这里没有新的机器证明，没有新的抽象层，也不做整程序 C 验证或 EX-III。

审计的结论是条件性的（PC90）。N5、N6、N7 从 open 变为 review（已经人工读过），N13 仍是 open。审计找到七处对不上的地方（FA–FG），其中五处登记为定理的边界（N17、N18），一处说明 N15 比源码的检查更强，一处是方向正确的过近似。

机器检查：[`scripts/check-pc-source-map.py`](../scripts/check-pc-source-map.py) 检查三张表的结构和双向一致；设了 `NGINX_SRC` 时，再核对每个文件的 sha256 和每个函数所在的行。

## PC81：版本、构建与配置

| 项 | 固定值 |
| --- | --- |
| 版本 | nginx 1.31.10，github.com/nginx/nginx 的 tag `release-1.31.10`，提交 `6c42faed5ed3b296074dfe59dea3d9312118702f`；发布包 sha256 `a9b690957fca84abdae8a9b52d66b1bb459282d7f01fe4b94b498ed8e977bdb3` |
| 取源码 | `implementations/nginx/tools/nginx-src.sh`（同一 tag；`tools/nginx-src.sha256` 固定其中三个文件） |
| 文件指纹 | [`implementations/nginx/pc-source/fingerprints.tsv`](../implementations/nginx/pc-source/fingerprints.tsv)：审计读到的 10 个文件及其 sha256 |
| `ngx_http_parse.c` 与 1.31.9 | 同一文件（sha256 `170f53ff…a89199c`，两个 tag 下相同，本轮核对）。所以 `parse_header_line` 用 1.31.9 的 VST 结果（M03、M09）对 1.31.10 仍然成立 |
| 构建选项 | CI 的配置行：`--with-http_ssl_module --with-http_v2_module --with-http_v3_module --without-http_rewrite_module --without-http_gzip_module`，不加 `--with-debug`。只要监听端口不启用 ssl、http2、quic，审计的路径与这些模块无关（C2） |

适用的配置：

| 编号 | 条件 | 来源 |
| --- | --- | --- |
| C1 | T9：只配 `proxy_pass`（无 URI、无变量）；`proxy_request_buffering on`；`proxy_http_version 1.1`；`underscores_in_headers off`；`ignore_invalid_headers on`；不允许 CONNECT | [`impl-refinement.md`](impl-refinement.md) T9、N11 |
| C2 | 监听端口没有 `ssl`、`http2`、`quic`、`proxy_protocol`：`ngx_http_init_connection` 只装 `ngx_http_wait_request_handler`，HTTP/2 前言检查不进 | 本轮（S02、S03） |
| C3 | `client_max_body_size`、`max_headers`、`large_client_header_buffers` 任意；超限时是结束连接，按 N16、N17 观察 | 本轮（FB、FD） |

## PC82：函数 ↔ 控制流阶段 ↔ `IStep` 构造子

两个方向各一张表：

- [`source-map.tsv`](../implementations/nginx/pc-source/source-map.tsv)：40 行，每行是一个 C 函数（文件、行号、函数名）、它所在的阶段（init、recv、line、header、request、body、forward、close）、对应的 `IStep` 构造子、审计项（N5、N6、N7、N13、N16）、函数体上已有的机器证据（VST 单元 M..、合同链接 CL..），以及对应关系本身的状态（review 或 open）。
- [`istep-basis.tsv`](../implementations/nginx/pc-source/istep-basis.tsv)：`IInit` 和 `IStep` 的 24 个构造子，每个都给出源码依据（哪几行）或抽象理由。

| 构造子 | 依据 |
| --- | --- |
| `IInit` | S01 `ngx_event_accept`、S02 `ngx_http_init_connection` |
| `SWrite`、`SAbort` | 抽象：客户端写请求、半途关闭，是客户端的行为，不是 nginx 代码 |
| `SNet` | 抽象：内核让更多字节可读（TCP 交付，环境 E5） |
| `SRecv` | S03、S04 `ngx_unix_recv`、S08 `ngx_http_read_request_header`、S25、S37 |
| `SLine`、`SLineDone`、`SRejLine`、`SAcc09`、`SLimitLine` | S06 `ngx_http_process_request_line`、S07 `ngx_http_parse_request_line`、S09 `ngx_http_alloc_large_header_buffer` |
| `SRejHost` | S06、S12 `ngx_http_validate_host` |
| `SHdr`、`SRejHdr`、`SLimitHdr` | S13 `ngx_http_process_request_headers`、S14 `ngx_http_parse_header_line`、S09 |
| `SRejHand` | S13，处理函数 S15、S16 |
| `SHdrDoneK`、`SHdrDoneL`、`SRejPrh` | S18 `ngx_http_process_request_header` |
| `SBodyK`、`SRejBody`、`SAccK` | S27 `ngx_http_request_body_chunked_filter`、S28 `ngx_http_parse_chunked` |
| `SBodyL`、`SAccL` | S26 `ngx_http_request_body_length_filter` |
| `SAccNone` | S23 `ngx_http_read_client_request_body`（无请求体） |
| 三个 `SAcc*` 的写出与保持连接 | S29–S31 上游，S30 `ngx_http_proxy_create_request`，S35 `ngx_http_finalize_connection`，S36 `ngx_http_set_keepalive` |
| `SClose` | 超时、客户端关闭、错误后关闭、lingering close、`ngx_http_close_connection`（15 行） |

## PC83：连接初始化（N5）

`ngx_event_accept` 建立 `ngx_connection_t`，把读事件交给 `ngx_http_init_connection`。后者选默认 server，把 `rev->handler` 设成 `ngx_http_wait_request_handler`。在 C2 下没有别的处理函数。此时没有读任何字节，也没有请求对象：对应 `IInit` 的空缓冲区、请求行调用方的初始状态（`CL.Cfg [] 0 0 RL.PNull 0 RL.fresh`）。`ngx_http_create_request` 在收到第一批字节之后才建请求，没有可观察的效果。

结论：N5 由 open 变为 review。

## PC84：内部调度与缓冲区（N6）

逐个读过以下这些步骤，它们或是 `IStep` 的静默步，或不改变 `IStep` 的状态：

- 解析器调用返回 `NGX_AGAIN` 后等待：`SLine`、`SHdr`、`SBodyK`、`SBodyL`（调用方的 `LStep`、`HStep`、`KStep`），`c_w` 不变；
- `ngx_http_alloc_large_header_buffer` 把半行搬到大缓冲区：调用方的搬移步，同一字节流；
- 请求行交给头部（`SLineDone`）、头部交给请求体（`SHdrDoneK`、`SHdrDoneL`）；
- `ngx_http_process_request`、`ngx_http_handler`、各 phase、`ngx_http_proxy_handler`：没有可观察的效果；
- 请求体的预读部分（`header_in` 里头部之后的字节）先进过滤器：请求体调用方从 `HSC.hbuf` 的 `kh + 1` 开始，正是这一点；
- keep-alive 后的流水线剩余字节成为下一个请求的缓冲区（`nextph r c`），大缓冲区还回空闲链；
- 事件循环、定时器、内存分配与释放（`ngx_pfree`）不改变 `IStep` 的状态。

FE：`Expect: 100-continue` 会向客户端写一个中间响应。给客户端的响应不在 `CNStep` 的观察里，所以这是静默步。

结论：N6 由 open 变为 review。

## PC85：接收、请求处理与提交（N7）

`recv` 是 `SRecv`。拒绝都走 `ngx_http_finalize_request` 加错误码，`ngx_http_handler` 之前 `r->keepalive` 为 0，所以拒绝之后都关闭连接（`closen`）。提交是 `ngx_http_proxy_create_request` 写出的字节（M06，`ImplConn.cwrite_k`），在 `proxy_request_buffering on` 下，请求体读完才写出。保持连接由 `ngx_http_handler` 设的 `r->keepalive`（`CloseR`）和参数 `early`（keepalive_requests、超时、退出）决定。

四处 C 的拒绝在 `IStep` 里没有对应的拒绝步，只能由 `SClose` 匹配，观察为 `NClose` 而不是 `NMid`（登记为 N17）。这四种情况都没有转发。

## PC86：结束连接与资源上限的观察契约

| 情况 | C 的行为 | `IStep` | 观察 |
| --- | --- | --- | --- |
| 请求行超过大缓冲区 | `alloc_large_header_buffer` DECLINED，414，关闭 | `SLimitLine`（参数 `full`） | `NClose`（N16） |
| 头部行超过大缓冲区 | DECLINED，494（状态行 400），lingering close | `SLimitHdr` | `NClose`（N16） |
| 头部行数超过 `max_headers` | 494，关闭 | 无专门的步，`SClose`（FB） | `NClose`（N17） |
| 请求体超过 `client_max_body_size` | 413，关闭（`special_response` 清 keepalive） | 无专门的步，`SClose`（FD） | `NClose`（N17） |
| 客户端关闭、超时 | 关闭 | `SClose` | `NClose` |
| 响应之后关闭 | `ngx_http_finalize_connection` | `SAcc*` 的 `c = true` | `NFwd q true` |
| lingering close | 读掉并丢弃客户端字节 | `closen` 之后是 `PDead`，`n_closed` 为真 | 不再有观察 |

`limit_close_state`、`close_state`（PC-F14）证明的是：上限结束后的状态就是 `NLClose` 给出的状态。它们不证明「在上限处结束」和「关闭」是同一种协议行为。上限处 C 会先发响应再关闭，这一点在观察里被丢掉，这是 N16 登记的观察选择。它在链上是否足够，由 P3 判断。

## PC87：环境条件的来源、范围与保持（N13）

| 编号 | 条件 | 来源 | 范围 | 保持 |
| --- | --- | --- | --- | --- |
| E1 | 已提交请求都 `Fwdable`（N10） | 客户端选择；nginx 本身会接受、转发 absolute-form 等不满足的请求 | 单独的 nginx 与链上 | 模型里机器证明（`conn_envback`，N13m）；对 C 程序没有证明 |
| E2 | 连接累计收到的字节 ≤ `MAXOFF - 9`（N15） | `ngx_http_parse_chunked` 的大小检查（`ngx_http_parse.c:2410`）是**每个 chunk** 的；N15 约束整条连接，是充分条件，比源码的检查强 | 单独与链上 | 模型里机器证明；C 程序会收超过这个量的字节，那样的运行在定理外 |
| E3 | 配置 C1–C3（N11） | 部署 | 单独与链上 | 不变 |
| E4 | 每次转发都完整到达上游（T10，N18） | 上游与网络 | 单独与链上 | 见 FF：上游失败时 nginx 回 502/504，保持客户端连接，但没有转发，`IStep` 没有对应的步 |
| E5 | socket 是字节流，`recv` 返回内核已有字节的前缀 | 内核 | 单独与链上 | `SNet`、`SRecv` 的定义 |
| E6 | 何时提前关闭（keepalive_requests、超时、退出） | 配置与时间 | 单独与链上 | 参数 `early`，任意 |

N13（C 程序停在 `Env` 里）仍是 open：E1 和 E2 在 C 程序上没有证明，E4 是新登记的前提。

## 审计找到的不一致

| 编号 | 位置 | 内容 | 处理 |
| --- | --- | --- | --- |
| FA | S10、S11 `ngx_http_process_request_uri`、`ngx_http_parse_complex_uri` | 复杂 URI 解析失败（例如 `/../` 越过根）回 400；`IStep` 没有这个拒绝 | N17：由 `SClose` 匹配，观察为关闭 |
| FB | S13 `ngx_http_process_request_headers` | 头部行数超过 `max_headers` 回 494；`IStep` 没有这个上限步 | N17 |
| FC | S13、S15、S16 头部处理函数 | 处理函数（Host、重复的唯一头部）在那一行就拒绝；`IStep` 在头部结束时才用 `HandR` 拒绝。头部没读完时，C 已拒绝，`IStep` 只能 `SClose` | N17 |
| FD | S21、S27 `client_max_body_size` | 413；`IStep` 没有这个上限步 | N17 |
| FE | S24 `ngx_http_test_expect` | `100 Continue` 写给客户端 | 静默步，不在观察中（N6） |
| FF | S29、S32 上游失败 | 502/504 且保持客户端连接，没有转发；`IStep` 无对应步 | N18：运行在定理外 |
| FG | S35 `ngx_http_finalize_connection` | C 在上游响应结束后才读下一个请求；`IStep` 允许更早 | 过近似，方向是 C ⊆ `IStep` 需要的，不需处理 |

## PC88：已有证明与源码清单的链接

| 证据 | 覆盖的源码行 | 它证明了什么 | 它不证明什么 |
| --- | --- | --- | --- |
| VST 单元 M01、M10 | S07 | `ngx_http_parse_request_line` 的函数体符合 `RL.parse`（跨读取） | 函数之间的调度 |
| M13、CL03、CL06、CL07a、CL08a | S06、S08、S09 | `ngx_http_process_request_line` 的函数体、它对被调函数的合同链接 | 事件循环如何调用它 |
| M02 | S12、S16 | `ngx_http_validate_host` | — |
| M03、M09 | S14 | `ngx_http_parse_header_line`（1.31.9 的结果，文件相同） | — |
| M12、M18、CL04、CL07b、CL08b | S13 | 头部循环：读取、搬移、存行、`max_headers` 的计数 | FC 的时机差别 |
| M11、M07、M04 | S15、S17、S18 | 唯一头部、Connection、`process_request_header` | — |
| M14、M15 | S08、S09 | `read_request_header`、`alloc_large_header_buffer` | — |
| M05、M16、M19、CL05 | S26、S27、S28 | chunked 与定长过滤器、`parse_chunked` | `client_max_body_size`（FD） |
| M06 | S30 | 写给上游的字节 | 写出是否到达（E4） |
| EX（[`ex.md`](ex.md)） | S07 | 由 VST 可靠性得到的 `parse_request_line` 执行安全与部分正确性 | 其他函数；EX-III 不做 |
| CH01–CH09（[`impl-closure.md`](impl-closure.md)） | S06、S13、S23、S26、S27 | 请求行 → 头部 → 请求体的交接，在纯层上（`CallerHandoff`） | 真实事件循环里的交接 |
| CL03–CL08 | S06、S08、S09、S13、S27 | 调用方证明中的被调合同由被调方的函数体证明满足 | 程序级以外的链接 |
| UL01–UL10 | 上面所有 VST 行 | 结构体布局统一到 `ngx_http_shim.h`；与真实 nginx 布局的对应是可信基（UL04） | — |
| N5m、N6m、N7m、N13m、N14、N14w | 所有行的 `IStep` 一侧 | `IStep` 对 `CNStep` 的 Evidence、非空的见证运行 | C 与 `IStep` 的对应 |

函数体有机器证明，不等于函数与 `IStep` 构造子的对应有机器证明。`source-map.tsv` 里对应关系的状态只有 review 和 open 两种，检查器拒绝 machine。

## PC89：四类证据

N12（nginx 1.31.10 符合前端 Profile）依赖的 42 行，按类别：

| 类别 | 行数 | 行 |
| --- | --- | --- |
| 机器证明 | 21 | G1 G3 N1 N2 N3 N8 N8a–N8g N8l N8m N8p N5m N6m N7m N13m N14 |
| 人工审查 | 9 | N5 N6 N7（本轮）、N8h、N8o1–N8o5 |
| 经验检查 | 1 | N9（手抄的 nginx 函数与源码的差分测试） |
| 未覆盖义务 | 11 | 未处理（open）：N13、N8n；作为前提登记（assumption）：N10、N11、N15、N16、N17、N18、N8i、N8j、N8k |

IV-II-A 之后（[`iv-v2.md`](iv-v2.md)）：N8k 改为机器证明，并拆出 N8k1（机器证明）与 N8k2、N8k3（人工审查）；上表是 PC 完成时的记录，当前状态以 [`pc-evidence.tsv`](pc-evidence.tsv) 为准。

源码清单 40 行：对应关系 review 36 行、open 4 行（S10、S11 是 FA，S29、S32 是 FF）。`IStep` 的 25 个构造子（含 `IInit`）：22 个有源码依据，3 个（`SWrite`、`SAbort`、`SNet`）是环境，给了理由。

## PC90：nginx 符合性的条件性结论

> 在 nginx 1.31.10（PC81 的版本与文件指纹）、配置 C1–C3 下，若
> 1. C 程序的每一步按 `source-map.tsv` 对应到 `PCNgxConn.IStep` 的步（N5、N6、N7：人工审查）；
> 2. C 程序停在 `Env` 里：已提交请求 `Fwdable`、连接累计收到的字节 ≤ `MAXOFF - 9`（N13：open；N10、N15：前提）；
> 3. 上游接受每一次转发（N18：前提）；
> 4. 五个局部关系是函数模型（N8 族：大部分机器证明，其余审查或前提）；
>
> 那么 nginx 的可观察行为符合 nginx 组件 Profile（`PCNgxConn.ngx_conn_profile` 加 `PCEvidNginx.ngx_impl_profile`，机器证明）。观察按 `lab`：上限处结束（N16）和四种无对应拒绝步的拒绝（N17）都观察为关闭。

这个结论的机器证明部分是第 4 条和「那么」之后；第 1 至 3 条不是机器证明，而且不会因为这次审计变成机器证明。到这里，nginx 方向停止：剩下的是 C 与 `IStep` 对应的机器化（需要整程序验证，不做）和 E1、E2 在 C 上的证明。下一阶段转向 HAProxy（PC-III-C）。
