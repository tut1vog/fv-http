# IV-VII-FINAL：HAProxy 连接级结论的冻结与闭合（IV351–IV362）

> 在写明的执行域与可信前提下，HAProxy 3.5.0 在一条前端连接上读取的任意正有限个请求，与客户端写出的内容和边界一致；连接的保持符合 HF 的持久连接条件；读取没有 HS 意义下的链式走私。这是关于**给定的调用者语义执行**的定理，不是关于任意 HAProxy C 执行的定理，也不涉及 HAProxy 转发出去的请求。

本轮冻结 IV-VII-A 至 IV-VII-D 的结果，没有新增定理，没有扩大证明对象，也没有修改冻结的 1.0 定义。

- [IV351](#iv351)：核心定理与引用接口
- [IV352](#iv352)：执行域限制
- [IV353](#iv353)：没有证明的函数合同与跨构建依赖
- [IV354](#iv354)：`Conn`、`ConnM`、`Exe`、`ExeM`
- [IV355](#iv355)：协议符合性与边界安全的分离
- [IV356](#iv356)：nginx 与 HAProxy 的实际证明范围
- [IV357–IV358](#iv357)：HS 可以复用什么，哪些事件可以交给 SD-II
- [IV359](#iv359)：公共接口与回归
- [IV360](#iv360)：HAProxy 到 nginx 的组合缺少什么
- [IV361](#iv361)：下一阶段的工作量、依赖与优先级
- [IV362](#iv362)：检查与阶段闭合

## 验收问题

**1. 消除了哪些未经证明的假设？** 本轮没有。整个 IV-VII 消除或缩小的是：

| 原来的假设 | 现在 |
| --- | --- |
| `HeadRead`：头部阶段与参考读法一致（IV-O190-1） | 关闭。上层只需要更弱的 `HeadReads`；标签机满足它是定理，条件是 `CcRead`（H8k1）与 `PostRead`（H8f） |
| `HReuse`：复用后的状态是新请求加剩余字节（IV-O205-1） | 由代码路径的函数模型推出，剩下更小的 IV-O300-1 |
| 每次复用都有连接模式的历史（IV-O310-1） | 在 `ConnM` 上关闭 |
| 后面还有请求的请求满足 `ReqPersists` | 结论（`HapServer.kept_reqs_persist`），前提中有 IV-O300-2 |
| 客户端的运行 | 剩余输入是后续请求的开头时由文本构造；其他情形仍是前提 |

**2. 哪些定理可以被引用？** 见 [IV351](#iv351)。

**3. 到真实程序还剩哪些可信前提？** 见 [IV353](#iv353)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 本轮没有新增。IV-VII 整个阶段证明的是两条：

- RFC 9112 §9.3：HAProxy 在一条连接上继续读取下一个请求时，前一个请求允许持久连接；
- RFC 9112 §6.3 与 §9.3：每个请求的长度按消息自身的定界确定，下一个请求恰好从它之后开始。

两者都限于请求方向与 [IV352](#iv352) 的执行域。

<a id="iv351"></a>
## IV351：核心定理与引用接口

以下名称与陈述从本轮起冻结。后续工作只引用，不修改；需要更强的结论时另立定理。

| 层次 | 引用 | 结论 | 对执行的前提 |
| --- | --- | --- | --- |
| 内容与边界 | `HapMany.hap_conn` | 每个请求的内容、消费位置，HS 的执行与 `ProcOrigin` | `Conn`、`HeadReads` |
| 协议符合性 | `HapServer.hap_conform` | 上述内容，加上 `ReqPersists` 与 HF 的服务器运行 | `ConnM`、`HeadReads`、`HeadFlags` |
| 边界安全，经过 HF | `HapSafe.hap_safe` | 实现的观察等于一条 `JRun` 的观察，没有链式走私；完成的请求都已完整写出 | `ExeM`、`HeadReads`、`HeadFlags`；客户端的运行与文本 |
| 同上，客户端由定理给出 | `HapSafe.hap_safe_texts` | 同上 | 同上，但客户端的运行不再是前提；换成下面的四个条件 |
| 边界安全，直接 | `HapSafe.hap_safe_direct` | 没有链式走私 | `Exe`、`HeadReads`；给定写方划分 |

各行另有共同的前提：`IncOk`、`QuietOk`、`InitOk`、缓冲区大小、每个请求满足 `Plain`、最后一个请求已完成。

**`hap_safe_texts` 的客户端条件（IV-F103）。** 只有合法的序列化不够，四个条件都需要：

1. `c_persist c = true`：客户端的配置支持持久连接；
2. 后续请求 `qs2` 都满足 `ser_ok`；
3. `Wrote (map ser qs2)`：`q1, …, qn` 与 `qs2` 的文本依次相接，以 HAProxy 收到的全部字节开头，也就是写方的文本覆盖了收到的字节；
4. 有剩余输入时，从最后一个完成的请求开始，除最后写出的请求以外都没有说 `close`（`Goes`）。

配套的引用：

| 需要 | 引用 |
| --- | --- |
| 标签机的头部读法与标志 | `HeadMain.mach_reads`、`HeadMain.mach_flags`、`HeadInc.mach_inc_reads`、`HeadInc.mach_inc_flags`、`HeadInc.mach_premises` |
| 复用由代码路径推出 | `HapReuse.reuse_derived`、`HapNext.next_start` |
| 继续读取的必要条件；模型中不能继续的条件 | `HapMode.goes_on`、`HapMany.conn_allowed`、`HapMode.stops` |
| 与实现无关的客户端、联合运行与观察 | `ConnSafe.client_covers`、`ConnSafe.joint`、`ConnSafe.obs_same`、`ConnSafe.places_safe`、`ConnSafe.persist_needed` |
| 非空见证 | `ConnWit.HapC.posts_conn`、`HeadTwo.two_on_machine`、`HapServerWit.three_requests`、`HapSafeWit.closed_safe`、`HapSafeWit.ahead_safe` |
| 分离的见证 | `HapSafeWit.mode_free`、`HapHFConn.old_client` |

单个请求的接口见 [`iv-hap-final.md`](iv-hap-final.md)，没有变化。

<a id="iv352"></a>
## IV352：执行域限制

| 限制 | 来源 | 影响的结论 |
| --- | --- | --- |
| HAProxy 3.5.0，x86-64，`mode http`，明文 TCP，没有放宽违规的选项 | H15 | 全部 |
| 前端连接，请求方向；没有响应的内容、转发与后端连接 | IV307 | 全部 |
| 请求满足 `ser_ok`：HTTP/1.1，字段写成 `名称:值`（`ser_field`，冒号后没有空格；写成 `名称: 值` 的字节不在 `ser` 的像里），正文只能是定长或没有 | `Plain` | 全部 |
| 没有 Transfer-Encoding，不是 CONNECT，没有 trailer | `Plain`；CONNECT 上标签机与参考读法不同（`HeadCon.connect_differs`） | 全部 |
| 没有就地改写（`Connection`、`Upgrade` 的值） | `QuietOk` | 全部 |
| 给定的执行中每个请求都已完成；请求数为正 | 定理前提 | 全部 |
| 客户端按 `ser q1, …, ser qn` 写出，后面任意 | 写方划分 | 全部；直接路线中是给定的 |
| 缓冲区不超过 `2^31 - 1` 字节 | 配置 | 全部 |
| 有限运行，部分正确性 | H8h3 | 全部 |
| 不含：分配失败、连接错误、隧道、升级、剩余字节以 HTTP/2 前言开头、`accept-unsafe-violations-in-http-request` | IV296–IV298 | 复用 |
| 剩余输入不是后续请求的开头时，客户端的运行是前提 | IV338 | `hap_safe` |
| 最后一个请求说了 `close` 而仍有剩余输入时，没有这样的客户端（`HapSafe.no_client`） | IV-F97 | `hap_safe` 不适用，`hap_safe_direct` 仍适用 |
| SD 1.0 | — | 边界安全 |

**角色。** 主定理对任意 HF 配置成立，包括代理，因为请求都是 HTTP/1.1。HTTP/1.0 带 `keep-alive` 时，请求侧判定与代理的持久条件有差异（`HapHFConn.old_client`）；没有给出实际发生复用的执行，因此没有证明 HAProxy 违反 §9.3。

<a id="iv353"></a>
## IV353：没有证明的函数合同与跨构建依赖

| 编号 | 内容 | 类别 | 直接路线 | HF 路线 |
| --- | --- | --- | --- | --- |
| H8k1（`CcRead`） | 五个字段值函数的结果；加强版本还包含 `Connection` 的两个标志。`Content-Length` 函数另有 C 的部分正确性证明（H8d），但它不足以推出这里的合同 | 函数合同，未证明 | 旧版，证据见下 | 加强后的版本 |
| H8f（`PostRead`） | 解析之后的检查 | 函数合同，未证明 | 需要 | 需要 |
| H8k2 | `h1_headers_to_hdr_list` 从函数入口到标签机的起点 | 函数合同，未证明 | 需要 | 需要 |
| H8k5 | 等待之后的恢复调用 | 读源码 | 需要 | 需要 |
| H8k4 | `h1_process_demux` 的循环就是 `DStep` | 读源码 | 需要 | 需要 |
| `At` | 读出的字段就是语义的状态 | 读源码 | 需要 | 需要 |
| IV-O300-1 | `h1s_destroy`、空闲时的接收、`h1s_new` 与 `h1m_init_req` 的函数模型 | 读源码 | 需要 | 需要 |
| IV-O300-2 | 连接模式的函数模型，并且写入位置列举完整 | 读源码 | 不需要 | 需要 |
| 其余单请求前提 | H8k6–H8k8、H9 等，见 [`iv-hap-final.md`](iv-hap-final.md) 与 [`pc-evidence.tsv`](pc-evidence.tsv) | 混合 | 不变 | 不变 |
| 到达 | 客户端的字节按次序、无丢失地到达 | 环境 | 需要 | 需要 |

**跨构建依赖。** 三处结论在不同的 Rocq 环境中检查：

| 边界 | 两边共用 | 没有的东西 |
| --- | --- | --- |
| VST 的 C 证明与标签机、语义 | 同一组模型文件 | 一条同时引用两者的定理 |
| 标签机（`haproxy/h1`）与上层定理（`implementations/lifecycle`） | 同一份 `HeadSpec.v`、`HapNext.v` | 把 `mach_inc_reads` 代入 `hap_safe` 的单一定理 |
| 当前版本与 PR 682 的版本 | 冻结的提交 `12100f5` | 当前源码中以旧版 H8k1 推出 `HeadReads` 的定理 |

第三行是 IV-F99 的内容：`hap_safe_direct` 只要求 `HeadReads`。旧版 H8k1 足以在标签机上得到它，证据是 `12100f5` 中的 `HeadMain.mach_reads`；当前版本的同名定理以加强后的 H8k1 为前提。见 [IV348](iv-vii-d.md#iv348)。

<a id="iv354"></a>
## IV354：`Conn`、`ConnM`、`Exe`、`ExeM`

| 名称 | 是什么 | 多出的信息 |
| --- | --- | --- |
| `HapMany.Conn` | 一条连接：调用者的步骤、分离、等待、新流 | — |
| `HapServer.ConnM` | 同上，每次复用带上一段模式变化，其结果等于流的标志 | 连接模式的证据 |
| `HapSafe.Exe` | `Conn` 写成数据：起点、各请求的步骤与终点 | 把关系中的见证写成记录 |
| `HapSafe.ExeM` | `ConnM` 写成数据 | 同上，加连接模式的证据 |

| 关系 | 状态 | 依据 |
| --- | --- | --- |
| `ConnM` 推出 `Conn` | 已证 | `HapServer.connm_conn` |
| 每条 `Conn` 都有模式变化使 `ConnM` 成立 | **为假**，模型反例 | `HapSafeWit.mode_free` |
| `Exe` 与 `Conn` 互相给出 | 已证 | `HapSafe.log_conn`、`HapSafe.conn_log` |
| `ExeM` 与 `ConnM` 互相给出 | 已证 | `HapSafe.log_connm`、`HapSafe.connm_log` |
| `Conn` 足以得到直接的边界安全 | 已证，在当前执行域中 | `HapSafe.hap_safe_direct` |
| `Conn` 足以得到 HF 的持久连接符合性 | **为假**，同一反例 | `HapSafeWit.mode_free` |

反例只说明 `Conn` 这个较弱的调用者模型允许这样的执行。它违反 IV-O300-2，**不是**关于真实 HAProxy 行为的论断。

<a id="iv355"></a>
## IV355：协议符合性与边界安全的分离

| 问题 | nginx | HAProxy |
| --- | --- | --- |
| 持久连接符合性能否由实现条件推出 | 不能，`ReqPersists false q1` 是必要的独立前提 | 能，前提中有连接模式的函数模型 |
| 边界安全是否需要它 | 不需要（`NgxTwoSafe.ngx_two_safe_direct`） | 不需要（`HapSafe.hap_safe_direct`） |
| 不符合而边界安全的见证 | `SafeWit.dev_safe`，nginx 函数模型中的执行 | `HapSafeWit.mode_free`，调用者语义中的执行 |
| 安全性质是否可以失败 | `SafeWit.obs_can_fail` | `HapSafeWit.obs_can_fail` |

结论是：在这两个执行域中，持久连接义务**不是**请求边界安全的必要条件。这个结论限于一跳、请求方向与 HS 的链式走私性质，不推广到其他义务、响应的对应或组合系统。它也不表示持久连接义务没有安全意义：说了 `close` 的客户端之后的字节来自哪里，在有代理的系统中是另一个问题。

<a id="iv356"></a>
## IV356：nginx 与 HAProxy 的实际证明范围

| 项目 | nginx 1.31.10（IV-VI） | HAProxy 3.5.0（IV-VII） |
| --- | --- | --- |
| 请求数 | 恰好两个 | 任意正有限个 |
| 第一个请求的正文 | 没有，或定长且已全部在缓冲区中 | 定长，可以分多次到达 |
| 第二个及以后的请求 | 任何被接受的运行 | 同第一个 |
| 复用路径的依据 | `ngx_http_create_request`、`ngx_http_set_keepalive` 等由 **C 源码证明**，各段以合同连接 | **函数模型**，读源码得到（IV-O300-1） |
| 头部读法的依据 | 循环合同到语义；单次解析调用的 C 证明 | 标签机上的定理，条件为 H8k1、H8f |
| 执行与 C 的对应 | 前提（`TwoRepr` 等） | 前提（`At`、H8k4） |
| 多个 `Connection` 行 | 后一行覆盖前一行，持久条件可能不成立 | 标志合并，任一行有 `close` 就关闭 |
| 客户端的 FIN | 未覆盖 | 覆盖 |
| HF 的角色 | 非代理 | HTTP/1.1 下任意 |
| 写方 | 请求组装由 C 证明；发送以 MI3-P1 为前提，只到分段（IV-V-B） | 没有 |

两列各有强弱：nginx 的复用路径更接近 C，HAProxy 的执行域更宽。这不是对两个软件安全性的比较。

<a id="iv357"></a>
## IV357：HS 可以直接复用的证据

| 证据 | 引用 | HS 中的用途 | 限制 |
| --- | --- | --- | --- |
| 服务器端的一条合法运行 | `HapServer.hap_server`、`HapServer.hap_conform` | 任何以 `SRun` 为前提的定理 | 运行没有回答任何请求，不能用于需要响应的定理 |
| 两端的联合运行 | `HapSafe.hap_safe`、`ConnSafe.joint` | 任何以 `JRun` 为前提的定理 | 同上 |
| 观察的相等 | `ConnSafe.obs_same` | 把 `conn_obs` 上的结论写成实现位置上的结论 | 服务器须依次取走给定文本 |
| 完整写出 | `HapSafe.hap_safe` 中的 `Written` | `conn_obs_out` 一侧的结论 | 只对完成的请求 |
| HS 的单方执行 | `HapMany.hap_conn` 中的 `OReach`、`ProcOrigin` | 以 HS 接收状态陈述的性质 | 存在性结论，不是逐步模拟 |
| 持久条件的必要性 | `ConnSafe.persist_needed` | 判断一个实现执行是否有 HF 运行 | 只对取走多个请求的运行 |

不能复用于 HS 的：响应归属（`StrictAttrib`、`RequestAttrib` 等）、拒绝之后的行为、多连接。HAProxy 一侧没有这些事件的语义。

<a id="iv358"></a>
## IV358：可以交给 SD-II 的实现事件

这里只列出语义中已经存在、含义直接来自源码的事件。没有为适配任何定义增加事件；是否采用由 SD-II 决定。

| 事件 | 依据 | 含义 |
| --- | --- | --- |
| 请求读完，读取区间 | `HapSafe.reads_at` | 第 `i` 次读取的起点与终点 |
| 已收到但没有读取的字节 | `HapSafe.reads_at` 中的剩余部分 | 预读；不表示这些字节被放弃 |
| 等待期间到达的字节 | `Exe` 中各请求之后的等待 | 归入下一个请求 |
| 继续读取 | `Next`，`HapMode.goes_on` | 走到新的流；必要条件已知 |
| 模型中不能继续 | `HapMode.stops` | 给定 `At` 与 `History` 时没有 `Next` |
| 模式变为关闭而响应没有说明 | `HapMode.stops_unsaid` | 模式函数层的见证：响应中可观察的信号不能决定读方是否继续 |
| 见到客户端的 FIN | `d_eos` | 对端不再发送 |

**不能交给 SD-II 的：** 响应的写出与归属；拒绝；`H1_CS_DRAINING`（分离时请求还没有读完，继续读取并丢弃其余部分）；连接的关闭时刻。前三项在 C 中存在，但没有语义，不应从现有定理推断。特别地，“剩余字节没有读取”与“剩余字节被丢弃”是两个事件，目前只有前者。

<a id="iv359"></a>
## IV359：公共接口与回归

两个实现共用的部分都在 `ConnSafe.v`：客户端、联合运行、观察与位置的安全。它不提任何一个实现；nginx 一侧的 `NgxTwoSafe` 与 HAProxy 一侧的 `HapSafe` 都引用它。单请求的公共引用方式见 [`iv-iv.md`](iv-iv.md)，由 `scripts/check-iv-clients.sh` 检查。

| 核对 | 结果 |
| --- | --- |
| nginx 的 `ngx_two_safe`、`ngx_two_safe_drained`、`ngx_two_safe_direct`、`accepted_written` | 陈述与提取前逐字相同，前提也相同（[IV331](iv-vii-d.md#iv331)） |
| FIN 的扩展 | 只在 `ConnSafe.joint`；`NgxTwoSafe.joint` 仍是没有 FIN 的特例 |
| `HapMany.v`、`HapServer.v`、标签机的桥接文件 | IV-VII-D 与本轮没有改动 |
| 冻结的 1.0 基线（两个实现） | 分层检查通过，文件与版本没有变化 |

两个执行记录（`NgxTwo.exec` 与 `HapSafe.exec`）没有合并。它们的字段对应不同的 C 状态，合并只会产生一层没有使用者的抽象。

<a id="iv360"></a>
## IV360：HAProxy 到 nginx 的组合缺少什么

目标是这样一条链：

```text
客户端 ──字节──▶ HAProxy 前端 ──保存 a_i──▶ 决定转发 q_i' ──后端写出──▶ 字节 ──▶ nginx 读取
        已有（IV-VII）            缺少 D            缺少 W、R        环境     已有（IV-VI）
```

以下关于 HAProxy 源码的描述来自阅读 3.5.0 的 `src/mux_h1.c`、`src/http_ana.c` 与 `src/h1_htx.c`，不是定理。

### 问题一：保存的请求与决定转发的请求之间，最少需要哪些语义？

最少三件事，每件一个关系：

| 名称 | 内容 | 对应的 C |
| --- | --- | --- |
| **D**（决定） | 在固定配置 `φ` 下，保存的请求 `a_i` 得到 HTX 消息 `h_i`：起始行、字段的**有序列表**、长度标志与正文 | `http_process_req_common`、`http_process_request` |
| **W**（写出） | `h_i` 写成的字节是 `ser q_i'`，或它的一个开头 | `h1_make_reqline`、`h1_make_headers`、`h1_make_eoh`、`h1_make_data` |
| **R**（排列） | 一条后端连接上的字节是各次写出依次相接，只有最后一个可以没有写完 | `h1s_destroy`、`h1_attach`、`h1_send` |

现有的 `Holds` 不足以作为 D 的起点。它只按名称比较字段的值，没有字段的次序，也不陈述 HAProxy 会改写的字段（`Connection`、长度字段等）。写出的字节依赖这些内容，所以 D 应当从 HAProxy 保存的原始记录（起始行、字段列表、标志、正文）出发，`Holds` 只用来把结论接回客户端的 `q_i`。

源码中与边界直接有关、因而不能省略的行为：

- 长度字段由标志重新决定：没有正文也没有长度字段的请求写出时不增加长度字段；分析阶段删除了长度字段时，请求会写成 `content-length: 0` 并跳过正文；
- `Connection` 由后端的连接模式重新生成；
- `te` 只保留 `trailers`，否则删除；
- 可以另外加上服务器名称字段等由配置产生的字段。

规则、cookie、缓存、压缩与过滤器都可以由固定配置排除，写成 `φ` 的条件。另外两项也应由 `φ` 排除：`retry-on` 的重试（同一个请求可能在两条后端连接上各写一次），以及正文的零拷贝转发（`h1_nego_ff` 绕过 `h1_make_data`）。

### 问题二：能否先在固定配置、单一后端连接下建立条件性写方合同？

**可以，并且是合适的第一步。** 理由有三条：

1. **R 大部分可以沿用已有的函数模型。** 后端连接回到空闲状态用的是同一个 `h1s_destroy`：请求与响应都处于完成状态，没有写短的长度，连接没有错误，并且模式仍为保持。所以只要前一个请求还没有完整放进输出缓冲区，这个函数就不会把连接留给下一个请求；没有发出的字节留在同一个输出缓冲区的前面，次序不变。发送出错时缓冲区被清空，连接同时标为错误。后端分离后的规则与前端不同（有剩余响应数据时直接关闭），需要另写一个函数模型，不能引用 `HapNext`。
2. **结论的形状已经有了。** nginx 写方的 `SpecUpstream.w1` 就是“各个请求依次相接，最后至多一个没有写完”。它的前提 `Sends` 绑定了 nginx 的组装关系，不能直接引用；可以仿照它陈述 HAProxy 的版本，证明只用到每个请求的文本不为空。
3. **每个后端 HTTP/1 连接同时只有一个流**（`h1_avail_streams`），所以不需要多路复用的语义。

建议的合同形式如下，其中 `φ` 固定配置，`out` 是一条后端连接已写出的字节：

```text
D(φ)：a_i 保存的记录  ⟹  h_i，且 ser_ok q_i'，方法、target、正文与端到端字段同 a_i
W   ：h_i 写成的字节总是 ser q_i' 的开头；完成时恰好是 ser q_i'
R   ：out = ser q_1' ++ … ++ ser q_m' ++ (ser q_{m+1}' 的一个开头)
```

写出过程的 C 证明不在其中：D、W、R 与 IV-O300-1 一样是读源码得到的函数模型，需要登记为新的可信义务。所以这是**条件性**写方合同，不能写成“HAProxy 的写方已经符合”。

### 问题三：HF 已有的代理联合执行能否直接承接这些证据？

**不能直接承接。** 有四个具体的不匹配：

| HF 的要求 | HAProxy 的情形 | 处理 |
| --- | --- | --- |
| `HFProxyRun.PRun` 把一次下游交换与一次上游交换相连 | 一条连接上有任意多个请求 | 每个请求各有一条运行，或在 HF 中另立多请求的代理运行；后者属于 HF 的工作 |
| `HFProxy.FwdReq` 要求转发的请求带有代理自己的 `Via` 成员（`fq_via`） | 在 `src` 与 `include` 中没有找到写出 `Via` 的代码，只有压缩表中的名称 | 登记为**待验证的符合性问题**：如果写出的请求确实没有自己的 `Via` 成员，`fq_via` 就不成立。目前只有文本检索，没有转发的函数模型，也没有定理，不能登记为已证的不成立 |
| `FwdReq` 要求对适用的方法减小 `Max-Forwards`（`fq_max`） | 同样没有找到处理它的代码 | 同上，待验证 |
| `PRun` 包含响应的转发 | HAProxy 没有响应的语义 | 没有响应步骤的 `PRun` 可能存在，但只得到不完整的运行 |

第二、三行是读源码得到的**符合性线索**，不是关于边界的问题，也没有在真实软件上核实。RFC 9110 §7.6.3 对代理以及网关的入站请求要求 `Via`；是否把它登记为 HAProxy 的偏差，应由另一轮带证据地判断。它再次说明协议符合性与边界安全应当分开陈述。

更合适的承接者有两个：

- **逐连接的 HF。** HAProxy 到 nginx 的这一跳本身就是一条 HF 连接：HAProxy 是客户端，nginx 是服务器。这里不需要 `FwdReq`。W 与 R 只提供写出的字节与它们的排列。直接路线 `ngx_two_safe_direct` 只要求写方划分，W 与 R 可以给出。HF 路线 `ngx_two_safe` 还要求 `ConnSafe.Client`，它不能只由字节得到，需要另外建立 HAProxy 作为客户端的合法运行（`KRun`）、每次复用的持久条件，以及 FIN 的条件（IV-F104）。
- **与中间方无关的组合框架。** `MidChain.v` 以中间方的读法、写法与策略为参数，`HapChain.v` 已用手写的 HAProxy 模型实例化，得到整条链的结论。它要求读方是一个函数，现有的实现证据是关系；手写模型 `hap_fwd_req` 总在末尾写出长度字段，与上面读到的源码不同。所以它适合作为**结论的样板**，不能直接当作实现证据的接收者。

### 组合结论应当是什么

```text
nginx 从第二跳读取的第 j 个请求
  = HAProxy 在这条后端连接上完整写出的第 j 个请求 q_{σ(j)}'
  = φ 下由 HAProxy 从客户端读取的第 σ(j) 个请求 q_{σ(j)} 得到的请求
```

单一客户端连接、单一后端连接时，`σ` 就是次序本身。多个客户端共用一条后端连接时，`σ` 还要给出来自哪条前端连接，那时才需要连接池的语义。nginx 的定理目前限于恰好两个请求，所以第一版组合也限于两个转发的请求。

<a id="iv361"></a>
## IV361：下一阶段的工作量、依赖与优先级

行数是 Rocq 的增量，参照本阶段文件的规模估计，没有做过试点。

| 顺序 | 工作 | 依赖 | 估计行数 | 不确定性 |
| --- | --- | --- | --- | --- |
| 1 | 固定配置 `φ`；D 与 W 的函数模型，写成 HTX 块上的函数；`ser_ok q_i'` | IV-VII 的保存记录 | 600–1200 | 中：长度字段的分支较多 |
| 2 | R：后端连接的函数模型，写方分段定理 | 1 | 300–700 | 低 |
| 3 | 组合：两个请求经 HAProxy 到 nginx，内容、边界与来源 | 1、2，IV-VI-F | 400–900 | 中：nginx 要求第一个请求的正文已在缓冲区中 |
| 4 | 两跳的 HF 与 HS 陈述；与 `HapChain` 的手写模型对照 | 3 | 300–800 | 中 |
| 5 | 多个前端连接共用一条后端连接 | 2、3 | 500–1500 | 高：需要连接池的语义 |
| 6 | W 的 C 证明 | HTX 的内存布局 | 3000–9000 | 高 |

**建议。**

- 如果启动 IV-VIII，先做 1 到 3，在第 1 项之后设一次关口：D 与 W 的可信义务如果不能写成几条容易审查的函数模型，就停下重新评估。
- 第 4 项在第 3 项之后再决定；第 5、6 项暂不投入。第 6 项需要 HTX 的内存语义，正是应当避免的通用 C 验证扩张。
- 现有的开放义务中，H8k1 的 `Connection` 部分收益最高：它同时出现在 HF 路线与 D 的字段处理中。它是可选的，不阻塞第 1 项。
- HTTP/1.0、分块编码、响应都不进入第一版。

**风险。** 最大的风险是把函数模型写成目标结论的改写。D 的陈述应当只提 HTX 块与标志，“写出的字节是 `ser q_i'`”必须是定理。

这一节只是评估。IV-VIII 没有启动，由用户决定。

<a id="iv362"></a>
## IV362：检查与阶段闭合

| 检查 | 结果 |
| --- | --- |
| `scripts/check-iv-life.sh` | 365 条定理没有公理 |
| `scripts/check-iv-hf.sh` | 81 条定理没有公理 |
| 分层、`pc-evidence`、`pc-cross-build` | 通过 |
| `haproxy/main`、`haproxy/h1` 的完整构建（IV-F93） | PR 682 的输入已在 [运行 51774042638](https://github.com/tut1vog/fv-http/actions/runs/51774042638) 通过；PR 688 的输入见 [运行 51781640499](https://github.com/tut1vog/fv-http/actions/runs/51781640499)：`haproxy/main` 与 `haproxy/h1` 均通过，后者的假设检查覆盖 110 条引理，只含 CompCert 参数与经典公理（IV-F105） |

本轮没有改动证明文件，前两行沿用 IV-VII-D 的结果。

**阶段状态：**

| 对象 | 状态 |
| --- | --- |
| 前端连接、请求方向、多请求的内容与边界 | `CONDITIONAL`，前提见 [IV353](#iv353) |
| 持久连接的符合性 | `CONDITIONAL`，另需 IV-O300-2 |
| 请求边界安全（SD 1.0） | `CONDITIONAL`，两条路线 |
| 响应、拒绝、分块编码、CONNECT、HTTP/1.0 的复用执行 | `OPEN` |
| 转发、后端写出、连接池，HAProxy 到 nginx 的组合 | `OPEN`，最小语义见 [IV360](#iv360) |

IV-VII 在此闭合。之后不再主动加深 HAProxy 前端的证明；剩余义务由使用者按需要重新打开。

<a id="cite"></a>
## 引用清单

引用定理时使用 [IV351](#iv351) 的表。引用反面结论时，使用 [IV354](#iv354) 与 [IV355](#iv355) 的表述，并注明它们是模型中的见证。各轮的细节见 [`iv-vii-a.md`](iv-vii-a.md)、[`iv-vii-c.md`](iv-vii-c.md) 与 [`iv-vii-d.md`](iv-vii-d.md)。
