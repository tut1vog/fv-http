# IV-VI-A：nginx 与 HAProxy 的单请求消息符合 HF（IV181–IV190）

IV-VI 比较三样东西：HF 规定的消息，实现语义接受的请求，以及两者之间的对应。这一轮只做一条连接上的第一个请求。

**结论：** 对同一串字节，如果 HF 从中读出请求 `q`，并且 nginx 接受了它，那么 nginx 保存的方法、版本、request-target、保留的字段与正文就是 `q` 的，nginx 接着读的位置也是 HF 规定的下一个消息的起点（`NgxHF.request_same`、`NgxHF.message_same`）。在第一轮的子域内，两者是同一个 HF 请求（`NgxHF.first_same`）。HAProxy 有对应的条件定理，另需一条没有对 C 代码证明的前提（`HapHF.hap_same`、`HapHF.hap_plain_same`）。

没有修改 HF、nginx、HAProxy 的任何定义。新文件都在单独的一层 [`implementations/conformance/`](../implementations/conformance/)。

## 验收问题

1. **消除了哪些尚未证明的假设？** 一条：“nginx 接受的请求与 HF 从同一串字节读出的请求是同一个”，不必再假设，在单次调用的合同 `Calls` 之下是定理。对 HAProxy，这条假设缩小为“完成的头部调用按 `head_dec` 读头部”（`HapHF.HeadRead`）；正文、trailer 阶段与剩余字节不需要另外假设。
2. **哪些新定理可以直接引用？** 见 [引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV190](#iv190) 的前提表。

**本轮究竟证明了哪一条 HTTP 协议义务？** 接收方对请求的读法，条件是接收方接受了它：

| 义务 | nginx | HAProxy |
| --- | --- | --- |
| RFC 9112 §3：方法、request-target、版本 | 已证 | 有条件 |
| RFC 9112 §6.3：正文是哪些字节，下一个消息从哪里开始 | 已证，含定长、无正文与 chunked | 有条件，定长与无正文 |
| RFC 9110 §5.1、§5.3、§5.5：实现保留的字段，经 HF 的空白规范化后，内容与次序一致 | 已证，只对 nginx 保留的字段名 | 有条件，只对 HAProxy 不改写的字段；值不需要规范化 |
| RFC 9110 §7.1：从实现的观察重建的 HF 目标 URI 一致 | 已证 | 有条件 |

最有分量的是第二行：正文的边界错了，后面的消息就全错。

后两行的范围要读准（IV-F56）：

- **目标 URI。** 两个请求用的是同一个 HF 函数 `target_of` 与同一个环境。定理说的是：把实现保存的方法、target 与 Host 交给这个函数，得到的 URI 与 `q` 的相同。它不涉及 nginx 内部对 URI 的规范化、虚拟服务器的选择与资源路由，所以不能说“nginx 实际访问的就是这个目标”。
- **字段。** nginx 保存的值先经过 `trimmed` 去掉两端空白，再与 HF 的值比较。不能说“nginx 保存的值与 HF 的逐字节相同”，`NgxHFWitness.keeps_tab` 就是反例。

两个实现的证据强度不同，不能登记为同一级：

| 证据 | nginx | HAProxy |
| --- | --- | --- |
| 从实现的观察构造 HF 请求 | 已证 | 已证 |
| 请求行与字段的对应 | 已证，在 `Calls` 之下 | 依赖 `HeadRead` |
| 正文与消费边界的对应 | 已证，含 chunked | 有条件，不含 Transfer-Encoding |
| 抽象消息的对应 | 已证，在 `Calls` 之下 | 有条件 |
| 见证所用的阶段 | nginx 单次调用的函数模型 | 参考模型的头部阶段，不是标签机 |
| 完整 C 程序的符合性 | 未证明 | 未证明 |

<a id="iv181"></a>
## IV181：版本与子域

| 对象 | 版本 |
| --- | --- |
| HF | main 的 `502aa51`：HF-I 与 HF-II-A、HF-II-B（[`hf-ii-b-v1.md`](hf-ii-b-v1.md)）。不使用未合入的 HF-II-C、HF-II-D |
| nginx | 1.31.10，实现语义 1.0（`implementations/nginx/iv-baseline.tsv`），默认配置 |
| HAProxy | 3.5.0，实现语义 1.0（`implementations/haproxy/iv-baseline.tsv`） |

第一个子域 `NgxHF.First`：HTTP/1.1，GET 或 POST，origin-form，没有 Transfer-Encoding，没有 Upgrade，没有 trailer，字段名只含字母、数字与连字符。正文没有或定长。

总定理的范围比子域大：nginx 一侧不限方法、target 形式与正文编码；子域只用来得到“同一个请求”。

<a id="iv182"></a>
## IV182–IV184：表示与映射

| 部分 | nginx | HAProxy |
| --- | --- | --- |
| 字节 | C 的整数；`NgxHF.enc_dec`：接受的请求中每一部分转换后再转回来，不变 | 与 HF 是同一个类型，不需要转换 |
| 版本 | `major * 1000 + minor` 拆成两个数 | 保存的字节按 HF 的 `version_of` 拆成两个数 |
| 方法、target、正文 | 保存的字节，原样 | 保存的字节，原样 |
| 字段 | 保存的名与值，次序不变；`ngx_reads` 再去掉值两端的空白 | 保存的名与值，次序不变 |

映射 `ngx_request`、`hap_request` 只有实现的观察作参数。它们不接受输入字节，也不接受 HF 的读法，所以结论不可能藏在映射里。

去掉两端空白是 RFC 9110 §5.5 对字段值的定义，`NgxHF.ows_free_takes` 证明它就是 HF 的读法 `HFField.Takes`。这一步不能省：nginx 只去掉空格，会把开头的制表符留在值里（`NgxHFWitness.keeps_tab`）。

<a id="iv185"></a>
## IV185–IV187：对应

`NgxHF.Corresponds q a` 逐项列出：方法、target、版本、正文相等；字段等于 `q` 中 nginx 保留的字段，名、值、次序都相同；trailer 为空。三条分开的定理是 `control_same`、`fields_same`、`body_same`。

两处不相等是实现的行为，不是映射的损失：

- nginx 默认丢弃名字含有其他字符的字段，例如 `x_a`。RFC 9110 允许这样的名字。`NgxHFWitness.drops_name` 是具体的请求：HF 读得出，nginx 接受，字段不见了；
- nginx 读过 trailer 后不保存。

<a id="iv188"></a>
## IV188：nginx 总定理

`NgxHF.message_same`：

- 前提：HF 从 `x` 读出 `q`，剩下 `y`；nginx 从 `x` 接受了 `r` 与正文，剩下 `rest`；`q` 在服务器环境 `cx` 中的抽象消息是 `mq`；
- 结论：nginx 的请求在同一环境中也有抽象消息；它的控制数据（方法与目标 URI）、版本、正文与 `mq` 相同；保留的字段名上，值的序列相同；`rest` 就是 `y`。

“接受”指 `WRun` 的任意一次运行，字节分几次到达都可以。“HF 读出”指 `Reader` 中的任意 Profile，`strict` 是其中之一。

`NgxHF.client_means` 从客户端说起：客户端按 HF 为一个 URI 发出请求，nginx 接受它，那么 nginx 的消息就是客户端的意思（`HFMessage.Means`）。

### 方向

证明的是：HF 读出 `q`，并且 nginx 接受，则两者对应。

没有证明，而且不加条件就不成立的是：nginx 接受的，HF 都读得出。`NgxHFWitness.accepts_more` 给出 nginx 的实现语义接受、`Req p` 对任何 `p` 都读不出的字节（Host 的值是 `a%zz`）。

这个结果登记为**实现语义与 HF 的请求读取关系之间的覆盖差异**（IV-F57），不是“nginx 不符合协议”。它没有回答三个问题：

- 完整的 RFC 是否允许接收方这样做；
- HF 中接收方的许可关系是否完整；
- 真实的 C 程序是否也接受这些字节。

读不出（`Req` 不成立）与不许可是两件事。这一条已交给 HF 研究线列入语义复核清单。

也没有证明 nginx 接受 HF 读得出的每个请求。服务器可以拒绝合法的请求，HF 不要求接受。

<a id="iv189"></a>
## IV189：HAProxy 条件定理

`HapHF.hap_same` 与 `HapHF.hap_message` 是 HAProxy 的对应定理，条件比 nginx 多：

| 条件 | 性质 |
| --- | --- |
| `HeadRead`：完成的头部调用，消费长度、正文方式、起始行与字段如 `head_dec` 所说 | **没有对 C 代码证明**（H8e、H8f） |
| `QuietReports`：等待时没有改写缓冲区，也没有撤销已完成的头部 | 域的限制；有改写时头部段不保证是原始字节 |
| 没有 Transfer-Encoding，恰好一个 Host | 域的限制 |

HAProxy 会改写 Connection 与 Upgrade，重写 Content-Length，并丢弃名字含下划线的字段，所以字段的结论只对其余的名字。`hap_plain_same`：没有这些情形时，两者是同一个 HF 请求。

没有 Transfer-Encoding 的请求不会进入 trailer 阶段，这一点是证明出来的（`HapHF.head_kind`），所以 `HeadRead` 不涉及 trailer。`HeadRead` 也不提标志位：C 代码设置的标志比参考模型多。

`HapHFWitness.same_as_code` 在两个输入上算出 `head_dec` 的结果。它们与标签机已证的运行 `MachFinal.no_body`、`MachFinal.counted` 的起始行、字段、正文方式和长度一致。这只是两个点上的比较，由人对照两次构建的结果，不能代替对 `HeadRead` 的证明。

<a id="iv190"></a>
## IV190：审计

### 非空性

| 见证 | 内容 |
| --- | --- |
| `NgxHFWitness.get_witness`、`NgxHFWitness.post_witness` | 一个 GET 与一个带 5 字节正文的 POST，后面都接着别的字节。`first_same` 的前提全部成立，结论是具体的值 |
| `HapHFWitness.get_witness`、`HapHFWitness.post_witness` | 同样两个请求；POST 的正文分两次到达。`hap_plain_same` 的前提全部成立，但头部阶段 `CI` 由参考模型 `cand_head` 构造，不是标签机 |
| `NgxHFWitness.once_run` | 不只这两个：`once` 可以计算出结果的任意输入，都有一次 nginx 的运行 |

这些是模型内的见证，nginx 的单次调用取函数模型。没有在真实程序上运行。

对 HAProxy，三件事要分开（IV-F55）：

| 问题 | 状态 |
| --- | --- |
| 条件定理非空：它的前提可以同时成立 | 已证，用参考头部阶段（`HapHFWitness.get_witness`、`HapHFWitness.post_witness`） |
| 实现阶段非空：标签机有完成的运行 | 已证，在另一次构建中（`MachFinal.no_body`、`MachFinal.counted`），陈述不涉及 HF |
| 两者之间：标签机满足 `HeadRead`，所以条件定理适用于它的运行 | **没有机器证明**。`same_as_code` 只计算参考模型一侧，与标签机的结果靠人对照 |

所以这些见证不说明 HAProxy 的标签机满足条件定理的前提。

> **IV-VII-A 更新：** 第三行已由 `HeadMain.mach_reads` 给出，前提是字段值函数与解析后检查的合同。原来的 `HeadRead` 过强，CONNECT 上有反例；`HapHF` 的定理现在以 `HeadSpec.HeadReads` 为前提。见 [`iv-vii-a.md`](iv-vii-a.md)。

第三行登记为独立的开放证明义务 **IV-O190-1**：标签机的头部阶段满足 `HeadRead`。注意事项：

- `HeadRead` 对所有完成的头部调用量化。它对标签机是否过强还没有确认，标签机的字段解析与后续检查又是参数。证明之前应先审查这个陈述，需要时限制到 `hap_same` 用到的调用；
- 它与 H8e、H8f 不同：那两条说的是 C 代码到标签机及其后的检查，这一条说的是标签机到参考读法；
- 按评审决定，专项暂缓。IV-VI-B 不依赖它。

### 剩余前提

| 前提 | 用在哪里 | 状态 |
| --- | --- | --- |
| `Calls`：nginx 单次调用的合同 | nginx 的全部定理 | 由 VST 合同得到（`SemLink.calls_c`），散列表内容等条件见 [`iv-final.md`](iv-final.md) |
| nginx 的调用者就是 `WRun` 的形状 | 落到 C 程序时 | N8h 等，见 [`iv-final.md`](iv-final.md) |
| 输入短于约 2^63 字节 | nginx 的全部定理 | 域的限制 |
| `IncOk`、`QuietOk` | HAProxy 的全部定理 | 标签机上已证（`MachFinal`），落到 C 仍靠 H8k1、H8k2、H8k4 等，见 [`iv-hap-final.md`](iv-hap-final.md) |
| `HeadRead` | HAProxy 的全部定理 | 没有证明，见 IV-O190-1 |

### 没有覆盖的义务

- 接受的存在：没有“合法请求都被接受”；
- 反方向，即 nginx 接受的 HF 都读得出：已有反例，见上文的覆盖差异。“HF 是否许可”没有研究；
- nginx 内部的 URI 规范化、虚拟服务器选择与资源路由；
- trailer 的内容；nginx 丢弃的字段；HAProxy 改写的字段；
- 同一连接上的第二个请求、响应、转发出去的请求；
- 处理事件、连接保持与关闭：见 [`iv-vi-b.md`](iv-vi-b.md)。

### 独立性

- `scripts/check-iv-hf.sh` 检查没有别的文件加载这一层：两份实现语义不依赖 HF，HF 也不依赖实现；
- 这一层不加载 HS、SD-II、PES、TD 与 Profile 的文件；
- nginx 的参考解析器 `NgxReq` 只在证明里作中间步骤。检查脚本确认，除引理 `read_by_model` 外，`NgxHF` 的陈述都不提到它；
- HAProxy 一侧没有这样独立：`HeadRead` 用手写模型 `head_dec` 陈述；
- 全部结论对全局环境封闭，没有公理。

<a id="cite"></a>
## 引用清单

| 需要 | 引用 |
| --- | --- |
| nginx 与 HF 的请求对应，下一个消息的起点相同 | `NgxHF.request_same` |
| 分开的三部分 | `NgxHF.control_same`、`NgxHF.fields_same`、`NgxHF.body_same` |
| 抽象消息对应 | `NgxHF.message_same` |
| 同一个 HF 请求 | `NgxHF.plain_same`、`NgxHF.first_same` |
| 从客户端的意思到 nginx 的消息 | `NgxHF.client_means` |
| HAProxy，都以 `HeadRead` 为前提 | `HapHF.hap_same`、`HapHF.hap_message`、`HapHF.hap_plain_same`、`HapHF.hap_client_means` |

HS、SD-II 引用时应写明方向与 `Calls`。不能据此得出“nginx 只接受合法请求”。

## 下一步

IV-VI-A 已闭合（PR 643）。处理事件与连接生命周期见 IV-VI-B（[`iv-vi-b.md`](iv-vi-b.md)）。IV-O190-1 另立专项，暂缓。
