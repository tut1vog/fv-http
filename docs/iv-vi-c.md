# IV-VI-C：同一连接上的两个请求（IV201–IV210）

IV-VI-B 只谈连接上的首个请求，`ProcOrigin` 中区分不同提交的部分因此是空真的（IV-F58）。这一轮只解决一个问题：从一个请求走到两个，限于第一个请求正常完成、连接允许复用的情形。

**结论：**

- 两份实现语义都只描述一个请求。连接怎样从一个请求走到下一个，由 nginx 的 `ngx_http_set_keepalive` 等函数与 HAProxy 的 `h1s_finish_detach` 等函数决定，**它们都没有合同**，只有人工审查；
- 我们把这样的合同应当给出的内容写成一个条件：nginx 是 `NgxReuse.Reuse`，HAProxy 是 `HapReuse.HReuse`。在客户端按请求划分逻辑写入、实现满足这个条件、并且两个请求都被接受时，两个请求各自保持消息内容与消费位置，两个解析完成事件（HS 的 `KCommit`）分别对应两次不同的逻辑写入，并满足 `ProcOrigin`，它不再空真；
- 真实的 nginx 与 HAProxy 满足这个条件，**没有证明**，登记为开放义务 IV-O204-1、IV-O205-1。所以这不是关于真实连接执行两个请求的结论。

没有修改冻结的定义，没有给两份语义添加步骤。新文件是 [`implementations/lifecycle/`](../implementations/lifecycle/) 中的 `NgxReuse.v`、`HapReuse.v`、`ConnHS.v`、`ConnWit.v`。

## 验收问题

1. **消除了哪些尚未证明的假设？** 一条，有条件：第二个请求被接受之后，它的内容与消费位置符合 HF。这由单请求的定理推出，不需要另外假设。它依赖的三项前提没有消除：连续的字节流、复用时保存剩余字节、第二个请求收到足够的输入，见 [四项义务](#four)（IV-F62）。
2. **哪些新定理可以直接引用？** 见 [引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** IV-VI-B 的全部前提，加上 IV-O204-1、IV-O205-1，见 [IV208](#iv208)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** RFC 9112 §9.3 与 §6.3 合起来对接收方的要求：持久连接上，第二个消息从第一个消息的末尾开始，按它自己的内容读取。**以复用条件为前提**：

| 部分 | nginx | HAProxy |
| --- | --- | --- |
| 第一个请求之后的字节，次序不变地成为第二个请求的输入 | 有条件（`NgxReuse.two_runs`） | 有条件（`HapReuse.next_input_quiet`；有改写时见 `HapReuse.next_input`） |
| 两个请求的方法、target、版本、正文与保留的字段都与客户端写出的一致 | 有条件（`ConnHS.ngx_two`） | 有条件，另需 `HeadRead`（`ConnHS.hap_two`） |

没有证明的相关义务：响应与请求次序一致（§9.3.2）；何时必须关闭、何时可以保持（§9.3、§9.6）；第一个请求出错后不再处理后面的字节。

<a id="iv201"></a>
## IV201：现有语义中的复用与结束信息

| 信息 | nginx | HAProxy |
| --- | --- | --- |
| 请求读完，末尾在哪里 | 有：`EAcc` 的位置 | 有：`DBlk`，缓冲区里剩下的字节 |
| 是否保持连接的决定 | 有：`rq_keep`，由 `ngx_http_handler` 决定 | **没有**。`h1_set_cli_conn_mode` 不在语义内 |
| 决定之后又改为关闭 | **没有**。`keepalive-writes.tsv` 列出全部赋值，只作审查 | **没有** |
| 响应已写完 | **没有** | **没有** |
| 剩余字节交给下一个请求 | **没有**步骤 | **没有**步骤 |
| 请求状态重新初始化 | 只有初值的定义 `IVNgxReqState.Fresh` | 只有初值的定义 `HapDemux.dst0` |

<a id="iv202"></a>
## IV202：哪些状态能作为下一个请求的起点

**nginx。** 条件 `Reuse` 要求：前一个状态是 `EAcc`，`rq_keep` 不为 0；后一个状态是全新的请求与解析器，缓冲区恰好是已读字节中第一个请求没有用掉的部分。

保持连接的决定不够。`NgxReuse.keep_ends`：`rq_keep` 不为 0 而请求已经结束时，它可能是被接受，也可能是 chunked 正文出错，或在决定之后中断。`ConnWit.NgxC.kept_unfinished` 是具体的运行：已决定保持，正文没有读完请求就结束了，这个状态没有合法的下一个请求。

反过来，`rq_keep` 不为 0 也只是必要条件。决定之后还有许多语句会把它清零，例如配置的请求数上限、上游失败。这些都不在语义里。

**HAProxy。** 条件 `HReuse` 要求：请求已读完，最后一次调用已返回，对端没有关闭；新请求从初始状态 `dst0` 开始，缓冲区不变（`HapReuse.reuse_start`）。是否允许保持连接在语义中没有对应的量，只能属于 IV-O205-1。

<a id="iv203"></a>
## IV203：剩余输入保持

- `NgxReuse.reuse_input`、`NgxReuse.two_runs`：第二个请求的输入，就是连接的字节流去掉第一个请求的 `pos` 个字节；已在缓冲区里的先读。两个请求各自都是单请求调用者的运行，所以单请求的定理对两者都适用；
- `HapReuse.next_input`：第一个请求用掉 `n` 个字节，第二个请求的输入长度恰好是其余的长度；改写的范围 `m` 不超过 `n` 时，内容也恰好是原始输入去掉前 `n` 个字节。`m` 来自等待与撤销的历史（IV-F59）；
- `HapReuse.next_input_quiet`：没有改写与撤销时，内容无条件相同，并且去掉的 `n` 个字节就是第一个请求用掉的。

两个运行允许不同的缓冲区余量（`cap`、`cap2`）：HAProxy 在第一个请求之前的余量更小。

<a id="iv204"></a>
## IV204：nginx 重新初始化缺少的合同（IV-O204-1）

要证明的是：nginx 在正常完成、保持连接时从 `s` 走到 `s'`，则 `Reuse s s'`。需要：

| 内容 | 涉及的函数 | 现状 |
| --- | --- | --- |
| 完成的请求走保持连接的路径，不走延迟关闭或关闭 | `ngx_http_finalize_connection` | 人工审查（`source-map.tsv` S35） |
| 决定之后 `r->keepalive` 没有被清零，否则不复用 | 见 `keepalive-writes.tsv` | 赋值表与审查（N8k3） |
| `b->pos` 到 `b->last` 的字节原样成为下一个请求的缓冲区，包括使用大缓冲区时 | `ngx_http_set_keepalive` | 人工审查（S36） |
| 新请求的字段是初值，解析状态清零 | `ngx_http_create_request`、`ngx_http_alloc_request` | 人工审查（S05、N8i4） |
| 流水线中的请求从缓冲区的偏移 `p0 > 0` 开始，而语义从 0 开始；两者一致 | `ngx_http_process_request_line` | VST 不变式允许 `p0 > 0`，但没有接到调用者（[`impl-closure.md`](impl-closure.md) 的“流水线中的后续请求”）。IV-VI-D1 已证明两者一致 |
| 缓冲区没有剩余时，下一次读取得到流中接下来的字节 | `ngx_http_keepalive_handler` | 人工审查（S37） |

<a id="iv205"></a>
## IV205：HAProxy 重新初始化缺少的合同（IV-O205-1）

> **IV-VII-A 更新：** `HReuse` 现在由下表函数的模型推出（`HapReuse.reuse_derived`），两个请求的定理有不以它为前提的版本（`ConnHS.hap_two_next`）。剩余义务是 IV-O300-1、IV-O300-2。见 [`iv-vii-a.md`](iv-vii-a.md)。

要证明的是：HAProxy 在正常完成、保持连接时从 `x` 走到 `x'`，则 `HReuse x x'`。需要：

| 内容 | 涉及的函数 | 现状 |
| --- | --- | --- |
| 从版本与 Connection 决定保持或关闭 | `h1_set_cli_conn_mode` | 人工审查（`source-map.tsv` S34） |
| 响应完成后分离流，保留连接，`ibuf` 剩余的字节属于下一个请求 | `h1s_finish_detach` | 人工审查（S35） |
| 新的 `h1s` 与 `h1m` 是初始状态 | `h1s_new`、`h1m_init_req` | 只有初值的定义，没有合同 |
| 两个请求之间到达的字节只追加在缓冲区末尾 | `h1_recv` | 请求读完之后已在语义内（`HapLife.complete_keeps`）；分离之后是人工审查（S06） |
| 对端在两个请求之间关闭 | `h1_recv`、`h1_process` | 不在 `HReuse` 内，本轮不处理 |

<a id="iv206"></a>
## IV206：运行见证

| 见证 | 内容 |
| --- | --- |
| `ConnWit.NgxC.two_requests` | 客户端先写 56 字节的 POST，再写一个 GET。nginx 第一次读取停在 GET 中间：第一个请求完成时，缓冲区里已有 GET 的 9 个字节。第二个请求从这 9 个字节开始，再读其余的 |
| `ConnWit.HapC.two_requests` | HAProxy 上同样的形状：第二个请求先等待，再收到其余字节 |
| `ConnWit.NgxC.kept_unfinished` | 已决定保持连接，但没有合法的下一个请求 |

都是模型内的运行。两个请求之间的那一步，是我们选择了满足 `Reuse`、`HReuse` 的后一个状态，不是从程序得到的。HAProxy 的头部阶段取参考模型。

<a id="iv207"></a>
## IV207：两个请求的内容、位置与来源

`ConnHS.ngx_two`、`ConnHS.hap_two` 的结论：

1. 第一个请求停在 `|ser q1|`，第二个停在再过 `|ser q2|` 处；
2. 实现保存的两个请求分别与 `q1`、`q2` 对应（IV-VI-A 的 `Corresponds`、`HapCorresponds`）；
3. HS 中有两次提交，区间是 `[0, |q1|)` 与 `[|q1|, |q1|+|q2|)`；
4. `SFDiscard.ProcOrigin` 成立。两次提交的来源是写入 0 与写入 1（`ConnHS.two_sources`），所以“不同的提交来自不同的写入”在这里有实际内容。

**写入是逻辑写入（IV-F63）。** `ws = ser q1 :: ser q2 :: later` 是环境给定的划分：客户端的每个请求算一次写入。结论把实现接受的结果与这个划分对应起来，不说明底层的发送调用恰好有两次，也不说明网络怎样分段；实现的读取可以任意切分。

`ConnHS.own_writes` 对任意多次提交成立：只要每个区间恰好是客户端的一次逻辑写入，`ProcOrigin` 就成立。

与 HS 的对应仍要区分强度（IV-F61）：

| 性质 | nginx | HAProxy |
| --- | --- | --- |
| 第二个请求的每一步都有 HS 的步骤序列 | 已证，有条件（`LifeHS.ngx_sim_at`、`LifeHS.ngx_star_at`） | 未证明 |
| 从第一个请求完成的状态，HS 能走到第二个完成的状态 | 已证，有条件 | 已证，有条件（`LifeHS.hap_star_at`） |
| 复用本身在 HS 中没有动作 | 是 `Reuse` 与映射的结果（`ConnHS.reuse_silent`），不是关于 nginx 的结论 | 同左 |

提交（`KCommit`）仍然指“请求读取完成”。应用处理了几次、按什么次序处理，都没有建立。

<a id="iv208"></a>
## IV208：跨请求的可信前提

| 前提 | 用在哪里 | 状态 |
| --- | --- | --- |
| `Reuse`：nginx 复用时两个状态的关系 | `NgxReuse.reuse_input`、`NgxReuse.two_runs`、`ConnHS.ngx_two` | **没有证明**，IV-O204-1 |
| `HReuse`：HAProxy 的同一关系 | `ConnHS.hap_two`；`HapReuse.next_input` 两条把第二次运行的起始缓冲区取为第一次剩下的，是同一前提 | **没有证明**，IV-O205-1 |
| 两个请求使用同一组单次调用合同 `Calls` 与配置 | `ConnHS.ngx_two` | 选择。虚拟服务器改变配置的情形不在内 |
| `ser_ok q1`、`ser_ok q2`；`Short` | 两条客户端定理；后者只有 nginx | 域的限制 |
| 客户端先写 `ser q1`，再写 `ser q2`，按请求划分为逻辑写入；实现读到的是这个字节流，次序不变、没有缺失 | 同上 | 环境前提 |
| `HeadRead`、`QuietOk`、静默的运行、没有 Transfer-Encoding，对两个请求都要求 | `ConnHS.hap_two` | IV-O190-1，暂缓 |
| HAProxy 的每个请求都已完整收到 | `ConnHS.hap_two`；`ConnHS.hap_two_stream` 中只是两个长度条件 | 域的限制，同 IV-VI-B |
| 实现已写出第一个响应 | 没有用到，也没有陈述 | 语义无法观察 |

<a id="four"></a>
### 第二个请求的四项义务（IV-F62）

“第二个请求读到的就是客户端写出的第二个请求”包含四件事，只有最后一件由本轮证明：

| 义务 | nginx | HAProxy |
| --- | --- | --- |
| 连接提供连续、完整的字节流 | 前提：`NgxReuse.Two` 的最后一项，写明第二次运行读到的是流中接下来的字节 | 前提：`xs ws = b ++ …` |
| 复用时保存剩余字节 | 前提：`Reuse`，IV-O204-1 | 前提：`HReuse`，IV-O205-1 |
| 第二个请求收到足够的输入 | 由“第二个请求被接受”给出 | 前提：`hap_two_stream` 中是长度条件 |
| 第二次接受的内容与消费位置符合 HF | **已证**（`ConnHS.ngx_two`） | **已证**，另需 `HeadRead`（`ConnHS.hap_two`） |

`ConnHS.hap_two` 把第二次运行的输入直接写成 `ser q2 ++ y2`。`ConnHS.hap_two_stream` 去掉了这个形式：由总输入的连续性、第一个请求的剩余输入与两个长度条件推出它。

`LifeHS` 的单请求定理改由带起点的一般形式推出（`LifeHS.ngx_sim_at`、`LifeHS.hap_star_at`），原有陈述不变。

<a id="iv209"></a>
## IV209：现有接口能否复用

| 接口 | 能否复用 | 说明 |
| --- | --- | --- |
| HS 的 `KStep`、`OStep` | 能 | 允许同一连接上多次提交，不需要修改 |
| `SFDiscard.ProcOrigin`、`SFDiscard.ospans` | 能 | 直接用于两次提交 |
| HF 的读关系与 IV-VI-A 的对应 | 能 | 对第二个请求的字节原样适用 |
| HS 的响应事件 | 不能对应 | HS 不要求先回答再提交下一个请求，所以没有回答也不影响可达性；实现实际上先响应再解析下一个，这个次序没有陈述 |
| 保持连接的决定 | HF 一侧已有，HS 没有 | `Spec.persistent` 是 RFC 9112 §9.3 对非代理服务器的规定。HS 只有连接是否打开，没有“是否允许复用” |

**已有定义的范围（IV-F64）。** 本报告的初稿要求 HF 提供“由版本与 Connection 决定连接是否持久的函数”，这是错的：`Spec.persistent` 已经是这个函数。它以次版本号与全部 Connection 字段的选项为输入：有 `close` 则不持久；次版本不小于 1 则持久；否则只有带 `keep-alive` 才持久。它的范围是非代理的服务器，主版本为 1，只看请求。

nginx 的决定也已经与它比较过（`theories/NgxConn.v`，与本层的 `NgxReuse.v` 无关）：没有 Connection 字段时两者相同（`NgxConn.ngx_keep_no_conn`）；只有一行并含 `close` 时 nginx 关闭（`NgxConn.ngx_keep_close_one`）；先一行 `close`、后一行 `keep-alive` 时 nginx 保持连接，与 §9.6 不符（`NgxConn.ngx_conn_dev_two_lines`）。所以 `rq_keep` 不为 0 **不能**推出 `Spec.persistent`，本轮的定理也不排除这种本应关闭的连接。

**实现策略与协议义务分开：**

| 内容 | 性质 |
| --- | --- |
| nginx 与 HAProxy 先完成响应，再解析下一个请求 | 这两个实现的串行策略，不是协议要求 |
| 客户端不等响应就发送后面的请求；服务器可以提前读取，安全方法的请求还可以并行处理 | 协议允许（RFC 9112 §9.3.2） |
| 响应按请求到达的次序发出 | 协议义务（同上） |
| 收到 `close` 后不再处理后面的请求 | 协议义务（§9.6） |

因此“响应已完成”不是读取下一个消息的条件，HS 允许先提交后回答也符合协议。

向 HF-III-C 提出的增量需求，本轮不等待：

1. `Spec.persistent` 范围之外的部分：代理收到 HTTP/1.0 的 `keep-alive`，以及响应一侧的 `close`；
2. 收到 `close` 或发出 `close` 之后，后面的字节不得作为请求处理；
3. 响应次序的约束，不附带串行处理的要求；
4. 一段字节流读作**一串**消息的关系，包括出错之后怎样停止。

HAProxy 的保持决定要与 `Spec.persistent` 比较，还需要 `h1_set_cli_conn_mode` 的语义。

<a id="iv210"></a>
## IV210：适用范围与剩余义务

**适用范围：** 恰好两个相继的请求；第一个正常完成；两个都被接受；两份语义各自的配置不变。

**没有覆盖：**

- 真实程序的复用（IV-O204-1、IV-O205-1）；
- 响应、响应与请求的次序、超时与请求数上限；
- 第一个请求被拒绝或中断之后，对后续字节的处理；
- 跳读（MI-4 仍为 UNSUPPORTED）。如果实现在两个请求之间读掉字节，它就不满足 `Reuse`，本轮的定理不适用，也不排除这种情形；
- 三个及以上请求的运行。`own_writes` 与带起点的模拟是一般的，但没有写出归纳；
- nginx 与 HAProxy 组成的链路。

**独立性。** `scripts/check-iv-life.sh` 检查：`NgxReuse` 与 `HapReuse` 不加载 HTTP 理论；这一层没有另立步骤关系，`Reuse` 与 `HReuse` 是状态之间的条件，不是新增的步骤；全部结论没有公理。

<a id="cite"></a>
## 引用清单

| 需要 | 引用 | 前提 |
| --- | --- | --- |
| nginx：决定保持连接之后请求可能怎样结束 | `NgxReuse.keep_handed`、`NgxReuse.keep_ends` | 无 |
| nginx：两个请求各是一次单请求运行，第二个在剩余字节上 | `NgxReuse.two_runs` | `Reuse` |
| HAProxy：第二个请求的输入 | `HapReuse.next_input`、`HapReuse.next_input_quiet` | `IncOk` 等；第二次运行从剩下的缓冲区开始 |
| 两个请求的内容、位置、两次提交与 `ProcOrigin` | `ConnHS.ngx_two` | `Reuse`、`Calls`、`ser_ok`、`Short` |
| 同上，HAProxy | `ConnHS.hap_two` | `HReuse`、`HeadRead`、`QuietOk`、`ser_ok`、静默的运行、没有 Transfer-Encoding |
| 同上，第二次输入的内容由总输入推出 | `ConnHS.hap_two_stream` | 同上，另有两个长度条件 |
| 任意多次提交的来源性质 | `ConnHS.own_writes` | 每个区间是一次逻辑写入；任意多个请求的执行没有证明 |

引用时必须写明 `Reuse` 或 `HReuse` 没有证明。建议的表述：在客户端按请求划分逻辑写入、实现满足复用合同且两个请求均被接受的条件下，两个解析完成事件分别对应两次不同的逻辑写入，并满足 `ProcOrigin`。不能说“已证明 nginx 或 HAProxy 在同一连接上正确处理两个请求”。

## 下一步

建议先补 IV-O204-1：nginx 一侧需要的函数最少，VST 不变式已允许缓冲区偏移不为 0。评审后已决定优先 IV-O204-1，见 IV-VI-D1（[`iv-vi-d1.md`](iv-vi-d1.md)），它已去掉 `Reuse` 的两项要求。
