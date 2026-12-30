# IV-XIV-A：HAProxy + nginx 默认配置覆盖审计（IV1016–IV1025）

**本阶段不证明新的安全结论。** 它回答：IV-XIII 冻结的定理覆盖了默认配置下的哪些执行，还缺什么，按什么次序补。

最终目标由用户在 2026-12-30 给定：

$$\mathcal E_{default}=\mathrm{Exec}(\text{HAProxy}_{default}\parallel\text{nginx}_{default}),\qquad \forall e\in\mathcal E_{default},\ \neg\mathrm{Desync}_{SD2}(e)。$$

IV-XIII 证明的是其中一个子集 $\mathcal E_0$。安全结论不预设一定成立。

用户已在 2026-12-30 裁决：五项建议全部批准，启动 IV-XIV-B（[IV1025](#iv1025)）。

**主要结论**

1. 默认配置下可达、而当前定理没有覆盖的行为有五大类：任意客户端输入与拒绝、分块与 HTTP/1.0 请求、中止与超时、多条连接与连接池、客户端一侧的明文 HTTP/2。
2. **明文监听口默认接受 HTTP/2。** HAProxy 的 HTTP/1 复用器读到 HTTP/2 前言就切换协议，不需要写任何选项。所以 HTTP/2 不能以“没有配置”为由排除。HTTP/3 与 TLS 需要改编译选项与配置，在基线之外。
3. nginx 用自带的配置文件时，不产生分块响应与以关闭定界的响应。IV-O438 在这个基线下由“模型缺口”变为“实现不产生”。304 则可达，必须补。
4. **有一个可能使最终命题不成立的候选**：HAProxy 的首请求空闲超时 408。按 SD 2.0 的现有规则，它与在途请求相遇时构成归属失步。`timeout client` 已裁定为必要部署配置，所以它在目标域内（[IV1023](#iv1023)）。
5. SD 2.0 没有规定“任意字节的客户端”写出了哪些消息。这影响第一轮扩展；已裁定采用丙（[IV1023](#iv1023)）。

证据全部来自阅读源码与 Rocq 模型。没有运行 HAProxy 或 nginx，也没有向真实程序发送数据。

<a id="iv1016"></a>
## IV1016：冻结的目标与默认配置

| 项目 | HAProxy | nginx |
| --- | --- | --- |
| 版本 | 3.5.0，提交 `cf7df90c5e5f6e0629cfe1626be938c5739a8385` | 1.31.10，标签 `release-1.31.10`，提交 `6c42faed5ed3b296074dfe59dea3d9312118702f` |
| 角色 | 前端代理 | 源站 |
| 构建 | `make TARGET=linux-glibc`，不加其他选项 | `./configure && make`，不加其他选项 |
| 构建带来的范围 | 默认清单（`Makefile:424`）没有 `USE_OPENSSL`、`USE_QUIC` | `auto/options:64-66`：`HTTP_SSL=NO`、`HTTP_V2=NO`、`HTTP_V3=NO` |
| 环境 | Linux，glibc，TCP；两个程序都在正常运行期间，不含重载与退出 | 同左 |

配置分三层：

| 层 | HAProxy | nginx |
| --- | --- | --- |
| 一，软件默认值 | 下表 | 自带的 `conf/nginx.conf` 与其余指令的默认值 |
| 二，必要部署配置 | `mode http`；一个 `frontend`，`bind` 一个明文 TCP 端口；一个 `backend`，一个 `server` 指向 nginx | **没有**：自带的文件已监听 80 端口并提供 `html/` 下的文件 |
| 三，额外配置 | 没有 | 没有 |
| 待定 | `timeout connect/client/server`：不写也能启动，只有警告（`proxy.c:2614`） | — |

- HAProxy 没有自带的默认配置文件，`mode` 的默认值又是 `tcp`（`proxy.c:1805`），所以第二层不可能为空。
- `html/` 下有哪些文件是内容，不是配置，不作限制。
- 这个 nginx 基线比 [DELTA-I](delta-i.md#delta01) 的 Minimal Deployment（`return 200`）更接近“软件及其默认配置”，本文件采用它。`proxy_pass`、`autoindex`、`gzip`、SSI、FastCGI 等是第三层。

**影响 HTTP 行为的默认值**

| 程序 | 项目 | 默认值 | 依据 |
| --- | --- | --- | --- |
| HAProxy | 明文连接上由前言切换到 HTTP/2 | 打开 | `mux_h1.c:4398-4417`；手册 `option disable-h2-upgrade`、`tune.h2.fe.enabled` |
| HAProxy | HTTP/2 每条连接的并发流 | 100 | `mux_h2.c:502` |
| HAProxy | `http-reuse` | `safe`：会话的第一个请求用新连接，之后的请求可以取用池中任何空闲连接 | `proxy.c:1806`，`backend.c:1739` |
| HAProxy | 空闲连接数、跨线程取用 | 不限；打开 | 手册 `pool-max-conn`、`tune.idle-pool.shared` |
| HAProxy | 线程数 | 可用 CPU 数 | 手册 `nbthread` |
| HAProxy | 重试 | 3 次，只在连接没有建立时 | `defaults.h:289`，`backend.c:2855`，手册 `retry-on` |
| HAProxy | `option abortonclose` | HTTP 后端默认打开 | `proxy.h:168-185`，手册同名条目 |
| HAProxy | 头部上限 | 缓冲区 16384，留 1024；101 个字段 | `defaults.h` |
| HAProxy | 服务器一侧的协议 | HTTP/1，除非写 `proto` 或 `alpn` | 手册 `tune.h2.fe.enabled` 末段 |
| nginx | 头部缓冲区 | 1k，最多四个 8k；最多 1000 个字段 | `ngx_http_core_module.c:3628-3641` |
| nginx | 请求正文上限 | 1 MiB，超过时回 413 | 同上 `:3931` |
| nginx | 连接保持 | 65 秒，每条连接 1000 个请求 | `conf/nginx.conf`，同上 `:3994` |
| nginx | 滞留关闭 | 打开，30 秒与 5 秒 | 同上 `:3996-4000` |
| nginx | 带下划线等的字段名 | 忽略 | 同上 `:3643-3649` |

<a id="iv1017"></a>
## IV1017：当前执行域的全部限制

冻结的定理 `DeltaNoDesync.haproxy_nginx_sd2_no_desync` 的条件是 `DeltaFlowJoint.SDom`。逐层展开：`SDom` → `HccTwoFirst.Env2` → `HccXSafe.Env` → `HccWhose.Scene` → `HapMany.Plain`、`HccView.Dom`。除此之外，还检查了状态的类型、转换规则、函数合同、HF-X 对应、行为提取与辅助引理。

类别采用用户给定的八种：

| 类别 | 含义 | 处理 |
| --- | --- | --- |
| CONFIG | 目标配置明确排除 | 保留，给出配置依据 |
| IMPL | 实现本身不产生 | 给出实现证据 |
| MODEL | 实现会产生，模型没有表达 | 补充实现语义 |
| BRIDGE | 模型已有，对应没有证明 | 补充对应证明 |
| PROOF | 模型与对应都有，安全证明没有做 | 补充证明 |
| SD | 冻结的定义不能充分表达 | 提交 SD 维护评估 |
| ENV | 只能由外部环境保证 | 写成部署前提 |
| UNKNOWN | 还没有确定 | 保留为开放问题 |

“可达”指默认配置下真实程序能不能产生。编号 COV 只在 IV-XIV 使用。

<a id="input"></a>
### 客户端输入

| 编号 | 限制 | 位置 | 可达 | 类别 |
| --- | --- | --- | --- | --- |
| COV-01 | 客户端写出的是事先给定的合法请求序列 `qs` 的前缀 | 显式：`sc_writes`、`Plain` 的 `ser_ok` | 是 | PROOF |
| COV-02 | 只有 HTTP/1.1，没有 HTTP/1.0 | 显式：`ser_ok`；隐式：`HapHtx.in_dom` 对其他版本给出 `DOutside` | 是 | MODEL |
| COV-03 | 没有分块正文与 trailer | 显式：`Plain`；隐式：`HapHtx.in_dom`，以及 `NgxFate.XHandler` 的 `by_length` | 是 | MODEL：两个程序的读取一侧已含分块，转发与 nginx 的后续控制没有 |
| COV-04 | 没有 `CONNECT` | 显式：`Plain`；隐式：`in_dom` | 是 | MODEL |
| COV-05 | 没有带 `Upgrade` 的请求 | 显式：`dom_name`；隐式：`in_dom` | 是 | MODEL |
| COV-06 | 目标只有 origin-form：absolute-form 不在转发模型中 | 隐式：`HapHtx.plain_target` | 是 | MODEL |
| COV-07 | 目标不是 `*` | 显式：`Dom` 的 `IdentT`（HCC v1 没有它的身份） | 是 | PROOF |
| COV-08 | 字段名只含字母、数字与 `-`，不是 `Connection`、`TE` | 显式：`dom_name` | 是 | PROOF |
| COV-09 | HAProxy 没有拒绝：停在 `DGo` 或 `DBlk` | 显式：`sc_live`。解析模型有 `DRefuse`、`DLimit`、`DCut`，之后没有任何步骤 | 是 | MODEL |
| COV-10 | nginx 没有拒绝 HAProxy 写来的请求 | 显式：`sc_going`；隐式：`NgxJoint.JHead` 要求请求已被接受 | 是 | MODEL |

### 响应

| 编号 | 限制 | 位置 | 可达 | 类别 |
| --- | --- | --- | --- | --- |
| COV-11 | HAProxy 不自己生成响应 | 显式：`e2_src`。模型的 `HapPtr.POwn` 允许，但只在已有流时，内容任意 | 是 | PROOF；解析阶段拒绝时没有流，这一部分是 MODEL |
| COV-12 | nginx 不给出 304 | 隐式：`NgxRespText.nresp_ok` | 是 | MODEL |
| COV-13 | nginx 不给出 204，不给出 100 以外的 1xx | 同上，`NgxFate.I1Hundred` | 否，见 [IV1019](#iv1019) | IMPL |
| COV-14 | nginx 的响应都带 `Content-Length`，没有分块与以关闭定界的响应（IV-O438） | 隐式：`NgxRespText.ngx_text` | 否，304 除外 | IMPL |
| COV-15 | nginx 的响应字段是 HAProxy 会原样转发的（DELTA-F2） | 隐式：`nresp_ok` 的 `plain_field` | — | BRIDGE：须证明 nginx 实际写出的字段都满足 |

### 连接与生命周期

| 编号 | 限制 | 位置 | 可达 | 类别 |
| --- | --- | --- | --- | --- |
| COV-16 | 客户端不会在请求没写完时关闭发送方向，HAProxy 也不会因此中止上游的请求（IV-O442） | 隐式：没有这样的步骤，也没有相应的事实 | 是 | MODEL；与实现无关的一层已有 `DeltaGiveUp.no_desync_up` |
| COV-17 | 客户端写完请求后关闭发送方向，不会传到上游 | 隐式：没有步骤。`abortonclose` 默认打开，实际会传过去 | 是 | MODEL |
| COV-18 | 没有超时引起的响应（408、504）与关闭 | 隐式：没有步骤 | 取决于超时配置 | MODEL |
| COV-19 | 连接总能建立：没有重试与 503 | 隐式：没有步骤 | 是 | MODEL |
| COV-20 | 上游在响应头部到齐之前关闭：没有 502，也没有复用连接上的静默关闭 | 隐式：`RplyStream.SCut` 要求已开始转发 | 是 | MODEL |
| COV-21 | 连接出错只用输出一侧的 `HapBack.BErr` 表示 | 隐式 | 是 | MODEL |
| COV-22 | HAProxy 转发的请求不带 `Connection: close` | 显式：`sd_stays`（IV-O429） | 是 | PROOF |
| COV-23 | 没有 IV-O426 的三种与 IV-O435 的两种行为 | 显式：`sd_down`、`sd_up` | 是 | BRIDGE：HF-X 没有对应的事件 |
| COV-24 | 一步内部经过的状态也都在域内 | 显式：`sd_wait` | — | PROOF |
| COV-25 | 历史从没有响应正在转发的状态开始 | 显式：`sd_start` | — | 对从程序初态开始的历史不是限制 |
| COV-26 | 当前请求处于三种形状之一；客户端还有一个计划中的请求 | 显式：`sc_hand`、`sc_here` | 是 | PROOF：证明上的条件 |

### 并发与协议

| 编号 | 限制 | 位置 | 可达 | 类别 |
| --- | --- | --- | --- | --- |
| COV-27 | 只有一条客户端连接 | 隐式：状态 `sst`、`pst` 只有一条 | 是 | MODEL |
| COV-28 | 只有一条上游连接（IV-O441） | 隐式：`p_back` 只有一个；`DeltaFact.conn` 只有 `Front`、`Back`；`DeltaFactTR.who` | 是 | MODEL |
| COV-29 | 没有连接池 | 隐式：同上 | 是 | MODEL |
| COV-30 | 一条连接上的操作不会被其他线程打断；跨线程取用保持连接的状态 | 隐式：每个步骤都是原子的 | — | UNKNOWN |
| COV-31 | nginx 的各条连接互不影响 | 隐式：只有一条连接 | — | BRIDGE |
| COV-32 | 客户端不使用 HTTP/2 | 隐式：HAProxy 模型没有 HTTP/2 | 是 | MODEL |
| COV-33 | 没有 TLS 与 HTTP/3 | 隐式 | 否：没有编译，也没有监听 | CONFIG |
| COV-34 | 上游不使用 HTTP/2 | 隐式 | 否：HAProxy 须写 `proto h2`；nginx 没有编译该模块 | CONFIG |
| COV-35 | 没有 HTTP/0.9 | 隐式 | 否：HAProxy 只接受 1.0 与 1.1（`h1_htx.c:53-66`），写给 nginx 的也只有这两种 | IMPL |
| COV-36 | 没有缓存、压缩与改写规则 | 显式：IV-O383a–d | 否：都须配置 | CONFIG |

### 合同、数值与环境

| 编号 | 限制 | 位置 | 可达 | 类别 |
| --- | --- | --- | --- | --- |
| COV-37 | 解析标志位的含义（IV-O380） | 显式：`sc_flags` | — | BRIDGE |
| COV-38 | HAProxy 解析函数的合同 | 显式：`IncOk`、`QuietOk`、`InitOk`、`HeadReads`、`HeadStops` | — | BRIDGE，见 [IV1022](#iv1022) |
| COV-39 | nginx 被调函数的合同 | 显式：`Calls`、`IR`、`BR`、`CR`、`Expects` | — | BRIDGE |
| COV-40 | 缓冲区 `cap` 不超过 $2^{31}-1$，最初收到的字节不超过 `cap` | 显式：`Hcap`、`sc_fit` | — | IMPL：默认是 16384 |
| COV-41 | 一条连接上的总字节数不超过约 $2^{63}$ | 显式：`sc_short` | 形式上是 | ENV |
| COV-42 | 收到的字节是写出字节的前缀 | 显式：IV-O389、IV-O403 | — | ENV：TCP |
| COV-43 | 两跳共用解释目标的参数（IV-O405） | 显式：`cx` | — | ENV |
| COV-44 | 内存分配不失败；运行期间不重载、不退出 | 隐式：没有步骤 | 是 | ENV；分配失败引起的 500 与关闭并入 COV-09、COV-21 |
| COV-45 | 客户端按 RFC 9112 读取响应 | 显式：客户端模型 `HccClient` | — | ENV：不是这两个程序的行为 |

### 行为提取

| 编号 | 限制 | 位置 | 类别 |
| --- | --- | --- | --- |
| COV-46 | 客户端写出了哪些消息，由 `qs` 给出；任意字节时没有定义 | 隐式：`FPut Front`，`Unsent` | SD |
| COV-47 | 请求编号只为两条连接设计；多个客户端时，编号相同会被当作同一请求 | 隐式：`who` | PROOF：编号须保持单射 |
| COV-48 | HAProxy 自产的响应、被放弃的请求没有对应的事实 | 隐式：`DeltaFact.ifact` | MODEL |
| COV-49 | 三类部分读取没有具体见证（IV-F26） | [IV1013](iv-xiii-final.md) | PROOF |

**进入 `SDom` 之前就已经不可表达的**是标为“隐式”的各项，其中影响最大的是 COV-27 到 COV-29、COV-32，以及 `HapHtx.D` 的结果 `DOutside`。`DOutside` 只表示模型不说，不能读作“HAProxy 会拒绝”，也不能读作“不会发生”。

<a id="iv1018"></a>
## IV1018：任意输入与合法客户端之间的差距

用户的目标是：客户端可以提供任意字节，由实现决定接受、拒绝、消费或关闭。现状分三段：

| 段 | 对任意字节是否已有模型 | 缺口 |
| --- | --- | --- |
| HAProxy 读取 | **基本已有。** `HapDemux` 的每一步都从任意字节开始，结局有接受、等待与四种失败；含分块与 trailer | 失败之后没有步骤（COV-09） |
| HAProxy 转发 | 只对 `in_dom` 的请求给出结果 | COV-02 到 COV-06 |
| 定理 | 只对 `qs` 的前缀 | COV-01、COV-46 |

所以第一段的模型可以沿用，主要工作在后两段。IV-XIII 的证明在下列位置使用了“客户端合法”：

| 位置 | 用法 | 换成任意字节后 |
| --- | --- | --- |
| `HapMany.one` 一类 | HAProxy 读到的正是客户端写出的请求 `q` | 改为：HAProxy 读到的是它接受的那一段字节。写给 nginx 的内容由这一段决定，不再经过 `q` |
| `HapFwdRec`、`HapWire.Of_q` | 写给 nginx 的请求对应 `q` | 改为对应 HAProxy 持有的记录 |
| `Laid` 的 `ld_ask`、`ld_first`、`ld_took` | 前一跳的请求依次相接 | 后一跳不受影响；前一跳见 COV-46 |

HAProxy 默认接受、而严格文法不接受的请求也属于这一项，例如只用 LF 结尾的行。它们须由“HAProxy 接受了什么”来刻画，不能再由文法刻画。

**写给 nginx 的消息必须重新证明合法。** 现在“HAProxy 写出的是严格文法下的请求”由客户端合法推出。对任意输入，它必须只由 HAProxy 的检查与改写推出。这是第一轮扩展的核心引理。如果某个被接受的请求使它不成立，就必须直接研究 nginx 怎样读这段字节，不能把它加成前提。

<a id="iv1019"></a>
## IV1019：HTTP 版本、消息定界与协议转换

### 版本

| 版本 | 客户端到 HAProxy | HAProxy 到 nginx |
| --- | --- | --- |
| HTTP/0.9 | 不接受（IMPL，COV-35） | 不会写出 |
| HTTP/1.0 | **可达**，接受 | **可达**：版本照原样写出（`h1_format_htx_reqline`，`h1_htx.c:1101-1108`） |
| HTTP/1.1 | 可达 | 可达 |
| HTTP/2 | **可达**：明文，由前言切换（COV-32） | 不可达（COV-34） |
| HTTP/3 | 不可达（COV-33） | 不可达 |

协议转换因此有一种：HTTP/2 到 HTTP/1.1。

如果部署改用 TLS 监听口，ALPN 的默认值是 `h2,http/1.1`，协议集合不变，另加 TLS。它需要编译选项与证书，本文件放在基线之外。

### 请求的定界

| 形式 | HAProxy 默认的处理 | nginx 默认的处理 | 当前定理 |
| --- | --- | --- | --- |
| 没有正文 | 接受 | 接受 | 覆盖 |
| 一个 `Content-Length` | 接受 | 接受，超过 1 MiB 回 413 | 覆盖；413 是提前的最终响应 |
| `Transfer-Encoding: chunked` | 接受，解码后重新分块 | 接受 | COV-03 |
| 两者都有 | 删去 `Content-Length`，响应后关闭（`h1.c:1376-1388`） | 只看到分块 | COV-03 |
| HTTP/1.0 带分块 | 接受，响应后关闭（`h1.c:1391`） | 回 400 并关闭（`ngx_http_request.c`，`ngx_http_process_request_header`） | COV-02、COV-10 |
| HTTP/1.0 的 `GET`、`HEAD`、`DELETE` 带正文 | 回 413（`mux_h1.c:2073-2092`） | — | COV-09 |
| `chunked` 以外的编码 | 回 422（`mux_h1.c:2094-2110`） | — | COV-09 |
| 从 HTTP/2 来，没有 `content-length` 而有正文 | 写成分块（`h1_make_eoh` 中的 `H1_MF_CHNK`，`mux_h1.c:2968-2992`） | 接受 | COV-32 |
| `CONNECT` | 不带正文转发 | 回 405 | COV-04 |

### 响应的定界

nginx 自带配置下能给出的响应，以及长度怎样写出：

| 来源 | 状态码 | 定界 | 依据 |
| --- | --- | --- | --- |
| 静态文件 | 200 | `Content-Length` | `ngx_http_static_module.c`：`content_length_n = of.size` |
| 部分内容 | 206 | `Content-Length`，多段时也算出总长 | `ngx_http_range_filter_module.c:471`、`:597` |
| 条件请求 | 304 | **没有正文也没有长度** | `ngx_http_not_modified_filter_module.c:94-97` |
| 目录、错误与其余 | 301、4xx、5xx | `Content-Length` | `ngx_http_send_special_response` |
| `Expect` | 100 | 没有正文 | `ngx_http_test_expect` |

`ngx_http_chunked_header_filter` 只在长度未知时使用分块或关闭定界。会清掉长度的 `gzip`、`gunzip`、SSI、`sub`、`addition`、`charset` 过滤器在自带配置下都没有启用；范围过滤器清掉长度之后回 416，走最后一类。所以 COV-14 是 IMPL。**这是源码阅读，不是证明**；把 nginx 的处理器换成任意程序时，它重新变为 MODEL。

`index` 与 `error_page` 会触发内部重定向（`ngx_http_index_module.c`、`ngx_http_send_error_page`）。它们不替换主请求对象，与 IV-O410 一致，但提前响应的审查（IV-O419）没有覆盖这两条路径，列入 [IV1024](#iv1024)。

HAProxy 自己的响应都是固定文本，带 `Content-length` 与 `Connection: close`（`http.c:198` 起）。

<a id="iv1020"></a>
## IV1020：拒绝、中止、关闭与事务生命周期

| 行为 | 真实程序默认怎样做 | 模型 | 编号 |
| --- | --- | --- | --- |
| HAProxy 解析失败 | 回 400、413、422、431 等，关闭连接，不转发 | 停在失败状态 | COV-09、COV-11 |
| HAProxy 在请求已部分转发之后发现错误，如分块格式错 | 中止上游，尚未写出响应时回 400（`http_request_forward_body`） | 没有 | COV-09、COV-16 |
| nginx 拒绝请求 | 回 400、413、414 等。400、413、414、500、501 不保持连接（`ngx_http_special_response_handler`） | 没有 400 一类；提前的最终响应有 | COV-10 |
| 客户端在请求没写完时关闭 | HAProxy 中止上游，尚未写出响应时回 400 | 没有 | COV-16 |
| 客户端写完后关闭发送方向 | HAProxy 默认也关闭上游的发送方向 | 没有 | COV-17 |
| 响应先结束，请求正文还在到达 | HAProxy 继续读完并丢弃（`H1_CS_DRAINING`，`mux_h1.c:4936`） | 由 `HapFeed.CQuiet` 表示；没有逐行核对过 | COV-50 |
| nginx 提前响应后丢弃正文、滞留关闭、随时关闭 | 有 | 有：`NgxFate`、`NgxJoint.JClose` | 覆盖 |
| 上游在响应中途关闭 | 已写出的部分留下，关闭客户端连接 | 有：`RplyStream.SCut` | 覆盖 |
| 上游在响应之前关闭 | 新连接回 502；复用的连接上静默关闭（`abort_keep_alive`） | 没有 | COV-20 |
| 连接建立失败 | 重试至多 3 次，再回 503。**此时没有写出过请求的字节** | 没有 | COV-19 |
| 请求已写出后重试 | **默认不会**：`TX_L7_RETRY` 须由 `retry-on` 打开 | 没有 | 不需要（CONFIG） |
| 空闲超时 | nginx 静默关闭；HAProxy 见 [IV1023](#408) | nginx 有；HAProxy 没有 | COV-18 |

COV-50（BRIDGE）是本节新增的一项：`H1_CS_DRAINING` 与模型的对应没有核对。

<a id="iv1021"></a>
## IV1021：并发、多路复用、连接池与跨连接

默认配置下，下面的情形都可达，而当前模型都不能表示：

1. 多条客户端连接同时存在。
2. 一条客户端连接先后使用不同的上游连接：nginx 关闭了旧连接，或空闲连接已被别的会话取走。
3. **一条上游连接先后承载不同客户端的请求。** `http-reuse safe` 只要求会话的第一个请求使用新连接。以后的请求可以取用池中任何空闲连接，包括别的客户端用过的。
4. 一条 HTTP/2 客户端连接上最多 100 条流同时进行，各自取用一条上游连接。

第 3 项是跨用户影响的必要条件，也是当前定理与部署结论之间最重要的一段距离。单条连接的定理不能直接推出它：须证明一条连接放回池中时，没有残留的请求字节，也没有未读的响应字节。`HapBack.keeps` 已经给出放回的条件，定理 `HapPtr` 的不变式也用到它，但结论是对固定的一个客户端陈述的。

**需要先改的是编号方式。** 事实里的连接应当是任意标识，请求的编号应当对（连接，序号）单射（COV-28、COV-47）。这一处修改影响后面所有的扩展，建议在第一轮之初完成。冻结的定理与文件不动，新文件给出推广与投影。

HTTP/1.1 客户端连接上的流水线请求已在模型中：HAProxy 逐个处理。

线程的影响（COV-30）没有研究。HAProxy 让一条连接在同一时刻只属于一个线程，跨线程取用经过加锁；要把它写成“每一步原子”的依据，还需要逐处阅读。

<a id="iv1022"></a>
## IV1022：函数模型与实际程序的对应证据

冻结的定理关于函数模型，不引用任何 C 证明（[IV923](iv-x-final.md#iv923)）。三类证据：

| 部分 | 源码对应证明 | 人工合同或源码阅读 | 没有建模 |
| --- | --- | --- | --- |
| HAProxy 读取请求 | 头部标签机、分块大小行、`Content-Length`、正文循环 | H8k1、H8f 为没有证明的函数合同；H8k2、H8k4、H8k5、`At` 为阅读 | 失败之后的处理 |
| HAProxy 改写与写出 | 无 | IV-O381、O382、O383a–d、O414 | HTTP/1.0、分块、absolute-form、升级 |
| HAProxy 的流、通道、上游连接 | 无 | IV-O387、O394、O395、O407–O409 | 连接池、多条连接、重试、中止、超时 |
| HAProxy 处理响应 | 无 | IV-O399a、b，O412，O432 | 304；自产响应的内容 |
| HAProxy 的 HTTP/2 | 无 | 无 | 全部。仓库中 `theories/HapH2.v` 等是解析与翻译的 Profile，没有连接状态，不能当作执行模型 |
| nginx 读取请求 | 请求行、头部、Host、头部整理、保持连接的判定、请求创建与缓冲区交接 | 分派与两套工具链的对接；IV-O418 | 拒绝之后的响应 |
| nginx 的正文与响应 | 正文函数有 VST 合同，分块也已在调用者模型 `IVNgxCaller` 中 | IV-O400、O401a、c，O406、O410、O413、O419、O420b | 分块请求在处理器之后的控制步骤；304；拒绝；`index` 与 `error_page` 的路径 |
| 传输与客户端 | — | 假设 | — |

所以 M2（模型与源码的对应）目前主要靠阅读。扩大执行域时新写的步骤也会如此，每一轮都须给出“步骤—源码位置”表，并单独列出新增的可信前提。

<a id="iv1023"></a>
## IV1023：SD 2.0 对目标执行的适用性

| 行为 | 能否表达 | 说明 |
| --- | --- | --- |
| 分块、以关闭定界、没有正文的响应 | 能 | 一条消息占一段单位，与定界方式无关 |
| 自产响应 | 能 | 没有 `Passed`，不会因此判为归属失步；为哪个请求产生由 `Made_at` 给出 |
| 没写完就放弃的请求、中断的响应 | 能 | `Put … Cut`；IV 一侧的规则已有（`DeltaGiveUp`） |
| 拒绝 | 能 | 拒绝不是取用一条消息，不登记 `Got`；读到一半的部分按部分读取登记 |
| 多条连接、连接池 | 能 | 线的类型是参数。**编号须单射**（COV-47）：`Asked` 与 `Used` 的编号不带连接，两个客户端都用 0 号时，互换的响应不会被识别 |
| HTTP/2 | 能 | 每条流每个方向一条线；提取规则 `TRFreeTwo.deeds2` 以 HF-X 为输入，须另写从 HAProxy 状态出发的提取 |
| 升级与隧道 | 能 | `Then_` 与 `D_state` |
| 任意字节的客户端 | **不能直接用** | 见下 |

IV 的路线用 `TRHistMade.five_enough_u`，它对任意事实集合成立，不要求执行属于 `HFXBack.BRun`。所以冻结文件中“单客户端、九种组合”的范围不限制 IV。

<a id="ghost"></a>
### 任意字节的客户端写出了哪些消息（COV-46，已裁定）

SD 2.0 把读方的取用与写方的消息相比较。写方是 HAProxy 或 nginx 时，消息由程序的状态给出。写方是任意客户端时，只有字节，没有消息。三种做法：

| 做法 | 后果 |
| --- | --- |
| 甲：不登记任何消息 | 任何被接受的请求都成为“没有来源的消费”，结论没有意义 |
| 乙：按严格文法划分 | HAProxy 接受一个不合文法的请求就算失步。这把协议合规混入了失步的定义，而 SD 2.0 明确不判断合规 |
| 丙：第一跳的请求方向只对合法客户端下结论；其余全部对任意客户端下结论 | 后一跳的四类失步与无来源消费、转发与回传的归属，都不依赖客户端的划分。“客户端请求”用 HAProxy 自己取用的那一段字节来指称 |

**建议丙。** 它不修改冻结的定义，只规定 IV 提取哪些行为：对任意客户端，不登记客户端的 `Put`、`Asked`、`Used`；对合法客户端，仍然是 IV-XIII 的完整结论。报告必须同时写出两条结论，不能只说“没有失步”。用户已批准这一解释。

<a id="408"></a>
### 可能使最终命题不成立的候选：首请求空闲超时的 408

| 项目 | 内容 |
| --- | --- |
| 实现 | 客户端连接建立后没有发来任何字节，超过时限，HAProxy 写出 408 并关闭（`h1_timeout_task`、`h1_handle_req_tout`，`mux_h1.c`）。第一个请求之后的空闲超时不写任何内容 |
| 时限 | 默认没有 `timeout http-request`，使用 `timeout client`；两者都没有时不会超时（`h1_refresh_timeout`） |
| 判定 | 这个 408 没有为任何请求产生。客户端的请求若已在途中，会把它当作答复。按 [`sd2-desync.md`](sd2-desync.md) 第三节，这是归属失步，该文件已用同一情形作例子（`TRKindEx.idle_astray`） |
| 性质 | 协议允许的竞争，RFC 9112 第 9.2 节规定客户端照此关联。它只影响发出请求的那条连接自己，不构成本项目所说的请求走私线索 |
| 状态 | **源码阅读得到的候选，没有建模，没有证明可达** |

如果确认，字面上的 $\forall e\in\mathcal E_{default},\neg\mathrm{Desync}_{SD2}(e)$ 就不成立。届时应当如实给出可达见证，并把定理写成“除这一类之外没有失步”，而不是把超时从执行域中去掉。本文件不预先选择，列入 E 阶段，优先核对。

nginx 没有同样的情形：它在读请求行或头部时超时，直接关闭连接，不写响应（`ngx_http_request.c:1130`、`:1420`）。

<a id="iv1024"></a>
## IV1024：覆盖义务与证明复用

### 义务清单

| 阶段 | 义务 | 编号 | 依赖 |
| --- | --- | --- | --- |
| 准备 | 连接为任意标识，编号单射；自产响应与被放弃请求的事实 | COV-28（事实层）、47、48 | 无 |
| B | 任意字节的客户端；HAProxy 的拒绝与自产错误响应；字段名；`Connection`；`*` | COV-01、07、08、09、11、22、24、26、46 | 准备；COV-46（已裁定） |
| C | nginx 的拒绝；304；502、503；重试；`index` 与 `error_page` 的路径 | COV-10、12、15、19、20 | B |
| D | 分块与 trailer；HTTP/1.0；absolute-form；`CONNECT`；`Upgrade` | COV-02 到 COV-06 | B |
| E | 中止、半关闭、出错、超时；丢弃剩余正文；IV-O426 与 IV-O435 的五种行为 | COV-16 到 COV-18、21、23、50 | B；408 可以先单独核对 |
| F | 多条客户端连接、多条上游连接、连接池、线程 | COV-27 到 COV-31 | C、E：放回池中的条件涉及所有结束方式 |
| V（新增） | 客户端一侧的 HTTP/2 及其到 HTTP/1.1 的转换 | COV-32 | D、F |
| G | 模型与源码的对应 | COV-15、31、37 到 COV-39、50 | 每轮随做 |
| 任意时刻 | 三类部分读取的见证 | COV-49 | 无 |

不需要扩展的：CONFIG 的 COV-33、34、36，IMPL 的 COV-13、14、35、40，ENV 的 COV-41 到 COV-45。它们写入最终定理的前提。IMPL 各项目前靠阅读，G 阶段须补证据。

原计划没有 HTTP/2 的阶段。审计确认它在默认配置下可达，所以增加 V。

### 证明复用

| 资产 | 用在扩展之后 | 改动 |
| --- | --- | --- |
| `theories/TR*`、`five_enough_u` | 直接使用 | 无 |
| `DeltaReuse.no_desync_any`、`DeltaGiveUp.no_desync_up` | 直接使用 | 连接标识推广 |
| `DeltaFact.ifact`、`DeltaFactTR` | 推广后使用 | 准备阶段 |
| `HapDemux` 及其 C 对应 | 直接使用：输入本来就是任意字节，含分块 | 失败之后的步骤 |
| `HapPtr`、`HapFeed`、`RplyStream` | 扩展后使用 | 自产响应、中止、多条连接 |
| `HapHtx`、`HapEmit` | 扩展后使用 | 分块、HTTP/1.0、absolute-form |
| `NgxFate`、`NgxEarly`、`NgxClose` | 扩展后使用 | 拒绝、304、分块正文（`by_length`） |
| `HapMany`、`HapWire`、`HccClient` | 只用于合法客户端的那一条结论 | — |
| `DeltaFlowJoint` 与 HF-X 的联合执行 | **建议不再沿用**，见下 | — |

**`Laid` 应当改为直接由程序的不变式推出。** IV-XIII 经由 HF-X 的联合执行得到 `Laid`。HF-X 没有 IV-O426、IV-O435 的事件，也没有任意字节的客户端，沿这条路会把 HF-X 的表达范围变成执行域的限制（COV-23）。而 `DeltaReuse.no_desync_any` 只要求 `Laid`，它的 18 个条款都是字节次序的陈述，可以直接从 `HapWire`、`NgxSpans`、`HapSpans` 一类的定理得到。这个判断还没有用证明验证，第一轮应当最先检验它。

### 每轮扩展的验收内容

按用户的四条要求：$\mathcal E_0\subseteq\mathcal E_1$ 有机器证明；有可达见证 $e\in\mathcal E_1\setminus\mathcal E_0$；$Obs_0(e)\equiv Obs_1(\iota(e))$；安全结论独立证明，不把要证的性质写进执行域。冻结的 `haproxy_nginx_sd2_no_desync` 应当成为新定理的推论，或保持并存并说明原因。

<a id="iv1025"></a>
## IV1025：建议与裁决

### 建议的第一轮：IV-XIV-B，任意输入与 HAProxy 的拒绝

$\mathcal E_1$：一条客户端连接上，客户端按任意次序写出**任意字节**，HAProxy 逐个读取。

- 被接受、并且属于当前转发模型的请求，照常转发。
- 被拒绝时，HAProxy 写出自己的错误响应并关闭；已转发的请求继续完成。
- 被接受、但当前转发模型不能表达的请求（分块、HTTP/1.0 等），本轮仍在域外。这是写明的阶段性限制，由 D 解除。

先做它的理由：

1. 用户把它列为 P0，而且它改变定理的性质：从“合法客户端”变为“不对客户端作假设”。
2. 读取一侧的模型已经接受任意字节，主要是证明工作。
3. 后面各轮都要建立在“HAProxy 接受了什么”之上；先做 D，会按合法客户端再证一遍，然后重做。
4. 没有拒绝，任意输入没有意义，所以把 C 中 HAProxy 拒绝的一半并入。

次序：准备（连接标识）→ 检验 `Laid` 的直接证明 → 核心引理（HAProxy 写给 nginx 的必为合法请求）→ 拒绝的步骤与事实 → 总定理 → 可达见证与投影。

之后建议 D → C → E → F → V，G 每轮随做，408 的核对随时可以提前。

### 用户裁决（2026-12-30，全部批准）

| 事项 | 裁决 |
| --- | --- |
| 一，第一轮扩展 | IV-XIV-B，范围如上 |
| 二，任意字节的客户端怎样登记行为（COV-46） | 丙：后一跳与转发、回传的归属对任意客户端成立；第一跳的请求方向只对合法客户端陈述 |
| 三，nginx 的默认配置 | 自带的 `conf/nginx.conf`；任意处理器留作基线之外的加强 |
| 四，`timeout client/server/connect` 是否算必要部署配置 | 算：手册要求设置，缺少时有警告。因此 408 与 504 在目标域内 |
| 五，TLS 与 HTTP/3 | 基线之外；协议集合中保留明文的 HTTP/1.0、1.1 与 HTTP/2 |

### 跨分支协作

| 分支 | 需要 |
| --- | --- |
| DELTA | nginx 源站的拒绝与 304、分块请求正文只维护一份。双方已同意：由 DELTA 的共享源站模型承接，IV 引用；HAProxy 的执行语义由 IV 维护。时间在 DELTA-II-B 之后，具体范围由用户在 DELTA 的下一份任务书中定；IV 最早第二轮需要 |
| SD 维护 | 知悉第二项的解释；确认 408 按现有规则判定。都不需要修改冻结的定义 |
| HF / HF-X | 若 `Laid` 能直接证明，没有新的需求 |
| HS、QA | 没有 |

### 完成情况

| 项目 | 结果 |
| --- | --- |
| 版本、构建、拓扑与三层配置 | 完成，[IV1016](#iv1016) |
| 显式与隐式限制逐项分类 | 完成，50 项，[IV1017](#iv1017) 与 [IV1020](#iv1020) |
| 输入、版本与定界、生命周期、并发 | 完成，[IV1018](#iv1018) 到 [IV1021](#iv1021) |
| 模型对应与 SD 适用性 | 完成，[IV1022](#iv1022)、[IV1023](#iv1023) |
| 义务与复用 | 完成，[IV1024](#iv1024) |
| IV-F26 的三个见证 | **没有做**，留作 COV-49 |

**审计本身的限度。** 清单由人工阅读得到，没有机器检查它完整。它没有逐行读完两个程序，HTTP/2 复用器只读了入口、请求转换与默认值。以后发现的新限制按同样的编号追加。
