# IV-X-C2：响应的生成、输出与客户端读取（IV591–IV610、IV621–IV629）

> 在写明的执行域与源码阅读前提之下，nginx 控制模型的响应与它接受的请求按序逐一对应，这一点由请求对象与写出事件推出，不再是服务器接口的假设。HAProxy 写给客户端的字节是读到的响应的函数。按 RFC 9112 读取的客户端，从这些字节读回 nginx 生成的状态码、正文与字段，并停在下一个响应开始的地方。

- **消除的假设**：IV-X-C1 的 `HapRespSrc.Served`（IV-O397a）与 `HapRespObs.sr_after`（IV-O397b）不再是前提。`NgxServed.history_ngx`、`NgxServed.wf4_ngx`、`NgxServed.cons4_ngx` 给出相同的 `HCC2`、`WF4`、`Cons4`。
- **换成的前提**：nginx 控制模型的步骤（IV-O401）、内容处理器的契约（IV-O400）、正文结束后才回答的执行域（IV-O402）、网络按序传输（IV-O403）。
- **两条分开陈述的结论**：消息一致性是 `NgxServed.history_ngx`，它的观察不包含内容；内容保持是 `NgxToClient.relayed_read`，它是**条件性**的，因为 `hap_text` 按定义写出读到的正文，正文经过 HAProxy 内部通道不变是前提 IV-O399b。

范围是正常、定长、单个最终响应，两个请求。**这不是** nginx 或 HAProxy 响应路径 C 代码的证明：可以说 nginx 的控制模型满足响应来源与次序的性质，不能说 nginx 的 C 执行已经满足。**没有**证明 nginx 一定会生成响应，**没有**证明生成的内容对目标资源是正确的。

新文件都在 `implementations/lifecycle/`：`NgxRespGen.v`（nginx 控制模型）、`RespText.v`（响应文本与两种读法）、`NgxRespText.v`（nginx 的响应文本）、`NgxServed.v`（接入 IV-X-C1）、`HapRespOut.v`（HAProxy 的输出）、`NgxToClient.v`（端到端与客户端读取），见证在 `NgxRespGenWit.v` 与 `NgxToClientWit.v`。没有修改 HF、HS、SD-II 或已有的 IV 定义与陈述。

HCC v1 的对接（IV611–IV620、IV630 的最终关口）不在本报告的结论内，见[后续](#next)。

## 验收问题

1. **消除了哪些尚未证明的假设？** IV-O397a 中“按序逐一对应”“每个文本是一个最终响应”“为 HAProxy 记得的方法生成”，以及 IV-O397b 的数量约束。对按次序读取的 RFC 客户端，IV-O398 的“取得前 `c` 个”也由字节推出。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** `HapToNgx.Hops` 的全部前提，IV-O393 到 IV-O396，加上下面的 [IV600 表](#iv600)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 都是函数模型上的结论：

- RFC 9112 §9.3.2：服务器按收到请求的次序发送响应。`NgxRespGen.gen_order` 对 nginx 的响应生成给出这一点，`NgxRespGen.gen_step` 对每一个生成事件给出它在请求接受之后。
- RFC 9110 §7.6.1 与 §8.6：转发的响应保持端到端字段与内容长度。`HapRespOut.put_kept` 与 `HapRespOut.put_length` 对 HAProxy 给出除 Connection、Content-Length、Transfer-Encoding 之外全部字段的名、值与次序。

## 主定理

```text
生成（IV596–IV598）  nrun ngx greq T n
   ⟹ 第 i 个响应的对象就是读完第 i 个请求的对象，这个对象没有别的响应
   ∧ 响应的数目 ≤ 已接受请求的数目 ≤ greq

接入（IV599）  HapToNgx.Hops ∧ yrun（同一组请求）∧ Holds ds ∧ nrun ngx |ds| (answers_of ds) n ∧ Wire n y
   ⟹ Served y (made n)

端到端（IV624）  再加上 zrun y z，且客户端已收到 z 的前缀 w，它包含第 j 个写出的响应
   ⟹ 客户端以请求 j 的方法在该处读取，得到 nginx 持有消息 m 时生成的响应的
      状态码、正文、去掉 Connection 的全部字段（小写名，原次序），并停在下一个响应开始处；
      m 是为请求 j 转发的那个消息
```

<a id="iv591"></a>
## C2-A：nginx 响应生成（IV591–IV600）

**IV591：拆分。** `Served` 与 `sr_after` 实际包含四件不同的事：

| 部分 | 结果 | 定理 |
| --- | --- | --- |
| 文本与请求的前缀按序逐一对应 | 已证 | `NgxServed.made_numbers`，来自 `NgxRespGen.gen_source` |
| 每个文本单独读取时恰好是一个最终响应，方法相同 | 已证 | `NgxRespText.ngx_reads`、`NgxServed.log_method` |
| 响应不多于已接受的请求 | 已证 | `NgxRespGen.gen_bound`、`NgxServed.made_bound` |
| 到达 HAProxy 的字节是文本的前缀 | 一半已证：内核取走的字节是文本的前缀（`NgxRespGen.gen_octets`）；网络部分保留为 IV-O403 | `NgxServed.served_made` |

**IV592：已有的状态能推出什么。** `IVNgxCaller` 的执行停在请求结束处，状态里有 `r->keepalive`，没有任何响应字段，**不能**推出响应的存在、数目或次序。它能提供的是：接受了两个请求，每个请求在 nginx 中的值，以及两个请求的先后。本轮从中使用了 `NgxReads.Holds` 与 `NgxReads.holds_values`，响应部分按源码另建了控制模型。

**IV593、IV594：身份与事件。** 模型只保留代码自己的字段：

| 状态 | 代码 |
| --- | --- |
| `n_obj` | `c->data`，当前请求对象，同一时间至多一个。模型中身份不重复使用，这比真实地址更强 |
| `n_hand` | 已经调用 `ngx_http_handler` |
| `n_left` | 正文没有读完或丢弃完：`r->discard_body`、`r->reading_body` 与大于 1 的 `r->count` |
| `n_sent` | `r->header_sent` |
| `n_out`、`n_rest` | `r->out` 中尚未被内核取走的部分；处理器尚未交出的部分 |

`n_own`、`n_acc`、`n_gen` 是历史记录：创建过的对象、已接受请求的对象、已开始的响应及其对象。

**编号从哪里来（IV-F151）。** 生成响应的步骤 `NHead` 带有一个序号 `i`，条件是 `nth_error (n_own s) i = Some sid`：用当前对象的身份在创建历史中查出它是第几个对象。这个序号只用来选定处理器可以生成的文本 `T i u`，而 `NgxServed.answers_of` 用同一个 `i` 取 nginx 为该请求保存的值 `nth_error ds i`。步骤没有取“已接受了几个”或“已生成了几个”，也没有要求它们与 `i` 相同。**对象序号、接受序号与响应序号一致，是 `NgxRespGen.gen_source` 与 `NgxRespGen.gen_order` 的结论**；第 `i` 个对象持有既有执行中的第 `i` 个请求，则仍是前提 IV-O401b。

四条规则可以各自关闭：

| 规则 | 依据 | 关闭后 |
| --- | --- | --- |
| `g_once` 头部只发送一次 | `ngx_http_header_filter`、`ngx_http_send_header` 检查 `r->header_sent` | `NgxRespGenWit.made_twice`：一个请求两个响应 |
| `g_drain` 输出取完才进入下一个请求 | `ngx_http_finalize_request` 检查 `r->buffered` 与 `c->buffered` | `NgxRespGenWit.lost`：丢失响应的字节 |
| `g_full` 处理器交出了完整的响应 | **代码不检查**，是内容处理器的契约 IV-O400 | `NgxRespGenWit.none_made`：线路上的第一个响应属于第二个请求 |
| `g_wait` 正文结束后才开始回答 | **代码一般不保证**，静态文件与 `return` 可以在丢弃正文时回答，是执行域 IV-O402 | `NgxRespGenWit.early`：响应先于请求的接受，这是 nginx 的正常行为 |

这些反例是函数模型的执行，不是真实 nginx 的行为。

**IV595 到 IV598。** `NgxRespGen.gen_step` 是逐事件的：每次开始一个响应时，该对象的请求已经在此之前被接受。IV-X-C1 的 `sr_after` 只是最终状态上的数量约束。没有 `g_wait` 时仍有 `NgxRespGen.gen_bound_early`：至多多出一个，就是当前对象的响应。

**IV599：接入。** `NgxServed.answers_of` 规定处理器可以生成哪些文本：任何满足 `NgxRespText.nresp_ok` 的响应，按 nginx 头部过滤器的形式写出，使用 nginx 自己为该请求保存的方法。HAProxy 记得的方法与它相同是 `NgxServed.log_method`，不是前提。

`nresp_ok` 的限制：状态码 200 到 599，不含 204 与 304；有 Content-Length；其余字段不涉及定界与连接，字段名不含下划线；长度不超过 64 位。

<a id="iv600"></a>
**IV600：前提审计。**

| 编号 | 内容 | 依据 | 直接假设响应来源正确？ | 直接假设回传对象正确？ | 去掉之后 |
| --- | --- | --- | --- | --- | --- |
| IV-O397a | 服务器按序生成 | — | — | — | **已由定理取代**，剩余部分是 IV-O400 到 IV-O403 |
| IV-O397b | 不超前回答 | — | — | — | **已由定理取代**，并加强为逐事件的次序 |
| IV-O400 处理器的契约 | 连接继续使用之前，处理器为该请求交出一个完整的响应，内容的长度等于它声明的长度 | 内容处理器的约定；nginx 核心不检查 | 部分：它排除“没有响应”与“长度不符”，没有说响应属于哪个请求 | 否 | `none_made`：编号错开一位 |
| IV-O401a 响应控制步骤 | `nstep` 的步骤与源码对应 | 阅读 nginx 1.31.10 源码；没有 C 合同，没有函数级对应证明 | 否：响应与对象的对应由步骤推出 | 否 | 没有 C2-A 的结论 |
| IV-O401b 对象与既有请求执行 | 第 `i` 个对象持有 `IVNgxCaller` 执行中第 `i` 个被接受的请求 | 源码阅读；两套模型只以请求列表、数量与方法相连 | 部分：请求与对象的对应在这里 | 否 | 响应只对应到对象，不对应到请求的值 |
| IV-O401c 响应文本 | `ngx_text` 与头部过滤器的实际输出对应 | 源码阅读 | 否 | 否 | 没有文本与读取的结论 |
| IV-O402 正文结束后才回答 | 限制执行域，不是程序性质 | 研究范围排除提前响应 | 否 | 否 | 只剩 `gen_bound_early` |
| IV-O403 网络 | HAProxy 收到的是 nginx 内核取走的字节的前缀 | TCP 的按序传输 | 否 | 否 | 没有 `ar_in` |

**两套 nginx 模型的组合强度（IV-F152）。** `NgxServed` 的前提是 `Holds K t ds`、`nrun ngx (length ds) (answers_of ds) n` 与 `Wire n y`。这是请求执行与响应控制的**条件性组合**：请求的个数与每个请求的值取自已有的执行 `t`，响应的步骤取自新的控制模型。**没有**证明两者逐步对应，**没有**统一的 nginx C 执行轨迹，新模型中接受请求的步骤也没有与 `IVNgxCaller` 的某一步对应起来。这三处缺口就是 IV-O401a、IV-O401b、IV-O401c。

**IV-O400 的作用范围（IV-F153）。** 它包含两部分：连接复用之前当前处理器已经交出完整的响应（规则 `g_full`，保证序号不因缺少响应而错位）；声明的长度与实际内容对应（保证文本可以正确解析）。`g_full` 约束的是继续复用时必须满足的状态，不要求处理器最终一定生成响应。`nresp_ok` 规定了一组合法的响应文本，`answers_of` 把这个限制交给生成模型，所以**不能**由此声称任意 nginx 内容处理器都会正确地给出 Content-Length。对 HEAD，`ngx_body` 是空的，Content-Length 描述的是相应表示的长度（RFC 9110 §8.6），不是本次传输的正文长度；对其他方法，在本执行域内两者相等。

<a id="iv601"></a>
## C2-B：HAProxy 的响应输出（IV601–IV610）

`HapRespOut.hap_text` 是写出的文本，以读到的响应、读到的原因短语和“是否保持连接”这一选择为参数。`HapRespOut.Out_ok` 是它与源码一致的执行域：服务器与客户端都是 HTTP/1.1，有 Content-Length，默认配置。

**必须保持的（IV605、IV607、IV608）**

| 内容 | 定理 |
| --- | --- |
| 状态码与正文 | `HapRespOut.put_status` |
| 除 Connection、Content-Length、Transfer-Encoding 外全部字段的名（不分大小写）、值与次序；不需要执行域 | `HapRespOut.put_kept`、`HapRespOut.put_values` |
| Content-Length 的值 | `HapRespOut.put_length` |
| 任何按 RFC 9112 读取的客户端都读回一个响应，并停在文本末尾 | `HapRespOut.put_client`、`HapRespOut.put_status` |

**可以改变的（IV602）**

| 变换 | 依据 |
| --- | --- |
| 字段名变为小写 | HTX 保存小写名；`HapRespOut.put_fields_ok` |
| nginx 的 Connection 去掉；不保持连接时在末尾加一个 `connection: close` | `h1_make_headers`、`h1_update_res_conn_value`；`HapRespOut.put_fields_ok` 证明字段的变化只有这些 |
| 原因短语为空时使用标准短语 | `h1_format_htx_stline`、`http_get_reason`；`HapRespOut.std_reason` |

所以输出的字节与服务器的字节一般不同（`NgxToClientWit.put_differs`），本轮也不要求它们相同。

**没有建模的**：响应规则与过滤器、压缩、缓存、`h1-case-adjust`、分块与读到关闭为止的输出、HTTP/1.0、协议升级、1xx、204、trailer、HAProxy 自己生成的响应的内容。

**IV604、IV609：字节与区间。** `HapRespOut.zrun` 是带有输出字节的 `HapRelay.yrun`。它是 `yrun` 的**受限精化**：写出回传响应的步骤必须满足 `t = hap_text ka why r`，区间长度等于文本长度。三种陈述要分开（IV-F154）：

- 已证：`zrun y z` 推出 `yrun y`（`HapRespOut.z_run`）；
- 没有证明：任意 `yrun` 都有满足规定的输出字节。`yrun` 允许任意的区间长度，所以一般不成立；
- 没有证明：真实 HAProxy 的输出执行能够嵌入 `zrun`。这是 IV-O399a 与 IV-O399b，保持开放。

在 `zrun` 上：`HapRespOut.z_len`：IV-X-C1 的区间就是这些字节的位置。`HapRespOut.z_at`：回传的响应所在区间恰好是它的文本。HAProxy 自己生成的响应的字节保持任意。

**IV610：证据缺口的更新。**

| 编号 | IV-X-C1 | 现在 |
| --- | --- | --- |
| IV-O399a 内容与字段变换 | 没有模型 | 函数模型，由阅读 HAProxy 3.5.0 源码得到；没有 C 合同 |
| IV-O399b 字节与区间长度 | 长度任意 | 状态行与字段：由函数计算。正文：模型写出读到的正文，它经过通道、缓冲区或快速转发路径时保持不变仍是前提，因此所有内容保持的结论都是条件性的 |
| IV-O399c 客户端读取的内容 | 没有证据 | 对按 RFC 9112 读取的客户端已证（下节） |

<a id="iv621"></a>
## C2-D：同一次执行（IV621–IV629）

| 任务 | 定理 |
| --- | --- |
| IV621 请求、生成、读取、输出在同一次执行上 | `NgxToClient` 的全部前提以同一个 `HapToNgx.hops` 与同一个 `y` 陈述 |
| IV622、IV623 请求来源、生成来源与回传 | `NgxServed.relayed_made`、`NgxToClient.relayed_octets`：方法在客户端、HAProxy、nginx 三处相同 |
| IV624 内容保持 | `NgxToClient.relayed_read` |
| IV625、IV626 客户端接口 | `NgxToClient.client_places`、`NgxToClient.took_ok` |
| IV627 两组正例 | `NgxToClientWit.both_ways` |

**IV625、IV626：需要最小的客户端读取模型，已经给出。** `NgxToClient.cl_places` 用已有的 RFC 读法 `spec_resp`，按次序为每个请求读一个响应。如果前 `c` 个响应都是回传的并且已经到达，它找到的位置恰好是 HAProxy 写出它们的位置，因此 IV-X-C1 的 `sr_took` 由字节推出。

**它不是完整的客户端连接执行（IV-F155）。** `spec_resp` 的第三个返回值说明这个响应之后连接是否继续，`cl_places` 没有使用它；`hap_text` 的参数 `ka` 也没有绑定到连接的生命周期。所以这里的结论是“按给定的方法序列依次解析这些字节”的结果，**不能**据此声称合规客户端会读完它们：收到带 `connection: close` 的响应之后，客户端不应再读下一个。以前一个响应的关闭决定约束后续读取，见 [`iv-x-c2-hcc.md`](iv-x-c2-hcc.md) 的 `HccLife.client_goes`。

IV-O398 缩小为：**真实的客户端按 RFC 9112 读取，并按次序对应请求。** HAProxy 自己生成的响应没有文本模型，所以这条结论要求前 `c` 个都是回传的。

**IV627。** 客户端写出两个相同的 POST，nginx 回答的正文各自取 `hi` 或 `ho`，四种组合都成立。正文相同与不同的两类执行，在 SD-II 的观察中区间与编号逐项相同（`NgxToClientWit.sizes`），`HCC2` 都成立，但客户端读到的内容不同（`NgxToClientWit.other_content`）。所以 **`HCC2` 的观察不能唯一确定正文内容**，内容需要 `relayed_read` 单独陈述。这组见证没有证明“`HCC2` 不蕴含内容完整性”（IV-F156）：两类执行各自都保持了自己的正文。要证明严格的不蕴含，需要一个满足 `HCC2` 而正文没有保持的扩展观察，本轮没有给出。

**字段的两种陈述（IV-F157）。** `NgxToClient.relayed_read` 对关系式 `Resp rstrict` 给出响应的明确字段列表；对计算式 `spec_resp`（任何 profile）只给出状态码、原因短语、正文与剩余字节。计算式的字段由推论 `NgxToClient.relayed_fields` 给出：对 `rstrict`，字段等于同一个列表，至多相差值内部连续空格的数目（`SpRun.fs_sim`）。

**IV628：剩余责任。**

| 编号 | 状态 |
| --- | --- |
| IV-O390 流与附着 | 前提，源码阅读，不变 |
| IV-O391、IV-O392 未完成的读取 | 证据缺口，不变 |
| IV-O393 到 IV-O395 响应的流、通道与复用 | 前提，源码阅读，不变；IV-O393 仍是承重的前提 |
| IV-O396 执行域 | 不变 |
| IV-O397a、IV-O397b | 由定理取代，见 [IV600](#iv600) |
| IV-O398 | 缩小为真实客户端按 RFC 9112 读取，并且不在“关闭”之后继续读 |
| IV-O399a、IV-O399b | 函数模型；正文经过通道不变仍是前提 |
| IV-O399c | 对 RFC 客户端已证 |

<a id="next"></a>
## 后续

HCC v1 已于 2026-12-27 批准冻结，入口是 `theories/HCCv1.v`（PR #762）。对接 IV611–IV620、覆盖表 IV629 与最终关口 IV630 见 [`iv-x-c2-hcc.md`](iv-x-c2-hcc.md)。**本报告的 `HCC2` 与 `Cons4` 不是 HCC v1 的结论。**

对 HCC v1 有用而现在已经具备的证据：状态码、关联方法、最终角色与正文长度，在 nginx 写出、HAProxy 读取、HAProxy 写出、RFC 客户端读取四处都由执行推出。

**评审整改（IV-F151 到 IV-F157）**：编号的来源、两套 nginx 模型的组合强度、IV-O400 的范围、`zrun` 的规范约束、客户端读取与关闭、内容完整性的措辞、计算式读法的字段。除新增推论 `NgxToClient.relayed_fields` 外没有改动任何定理。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `NgxRespGen.gen_source`、`NgxRespGen.gen_order`、`NgxRespGen.gen_step`、`NgxRespGen.gen_bound` | nginx 的响应来源、次序、逐事件先后与数量 |
| `NgxRespGen.gen_octets` | 内核取走的字节是响应文本的前缀 |
| `NgxRespText.ngx_reads`、`NgxRespText.ngx_client` | nginx 的响应文本由 HAProxy、由 RFC 客户端如何读取 |
| `NgxServed.served_made`、`NgxServed.relayed_made` | 服务器接口成立；回传的响应是 nginx 持有该请求时生成的 |
| `NgxServed.history_ngx`、`NgxServed.wf4_ngx`、`NgxServed.cons4_ngx` | 不含服务器接口的 `HCC2`、`WF4`、`Cons4` |
| `HapRespOut.put_kept`、`HapRespOut.put_length`、`HapRespOut.put_client`、`HapRespOut.put_status`、`HapRespOut.put_fields_ok` | HAProxy 输出保持与改变的内容 |
| `HapRespOut.z_at`、`HapRespOut.z_len` | 写出的字节与区间 |
| `NgxToClient.relayed_octets`、`NgxToClient.relayed_read`、`NgxToClient.relayed_fields` | 从 nginx 的响应到客户端的读取；计算式读法的字段 |
| `NgxToClient.client_places`、`NgxToClient.took_ok` | 按序读取的 RFC 客户端 |
| `NgxToClientWit.both_ways`、`NgxToClientWit.sizes`、`NgxToClientWit.other_content` | 全部前提同时成立的见证；内容相同与不同 |
| `NgxRespGenWit.made_twice`、`NgxRespGenWit.none_made`、`NgxRespGenWit.lost`、`NgxRespGenWit.early` | 每条规则关闭后的执行 |

引用时必须注明：nginx 1.31.10 与 HAProxy 3.5.0 的函数模型，由源码阅读得到；两个请求；一条客户端连接与一条后端连接；HTTP/1.1；定长的单个最终响应；nginx 在正文结束后回答；没有响应规则、压缩与缓存；没有响应会被生成的结论。
