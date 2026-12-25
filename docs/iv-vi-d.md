# IV-VI-D 总报告：nginx 双请求实现符合性定理与可信前提冻结（IV-VI-D6，IV261–IV270）

IV-VI-D1 至 D5 分别证明了请求初始化、缓冲区交接、正文结束与解析入口。本轮把它们汇总成一条关于两个请求的定理，写清它对什么执行成立，并把剩余的可信前提冻结为清单。这是 IV-VI-D 的最后一轮，此后不再深入 nginx 内部。

**结论：** `NgxTwoHS.ngx_two_requests`。对调用者语义中**每一个**给定的双请求执行 `e`，如果 `e` 与 C 函数的记录相符，被调函数满足各自的合同，那么：

| 目标 | 定理中的字段 |
| --- | --- |
| `Corresponds(q1, r1)`、`Corresponds(q2, r2)` | `tc_req1`、`tc_req2`：nginx 得到的两个请求，在 `NgxHF.Corresponds` 的观察范围内与客户端写出的两个相同，见[下文](#observe) |
| `BoundaryPreserved(e)` | `tc_end1`、`tc_end2`：每个请求恰好在客户端写出的末尾结束；剩余字节也在 `tc_req1`、`tc_req2` 中 |
| `ProcOrigin(e)` | `tc_proc`：HS 中的两次提交各自恰好覆盖一次写出 |

**这是“执行给定后证明结果正确”，还是“构造一条满足要求的执行”？** 两层的答案不同：

| 层 | 得到的是哪一种 |
| --- | --- |
| 调用者语义 | **前者。** 两段运行都是给定的，定理对所有这样的运行成立，不是存在性结论。证明中另外构造了一条不再读取的运行，只用来与给定的运行比较结束位置 |
| C 代码到调用者语义 | **只有后者，而且是分段的。** 请求行与头部的 VST 合同只说明，对记录下的 C 执行**存在**对应的调用者运行（`SemEntry.entry_to_exit`）。初始化、正文结束与保持连接的 C 证明给出记录，`TwoRepr` 把记录与给定的运行对上，这一步是前提 |

<a id="observe"></a>
**`Corresponds` 比较什么（IV-F80）。** 方法、目标、版本与正文相同；字段的名称、值与次序相同，但只比较 nginx 保留的字段（名称只含字母、数字与连字符）；nginx 读取并丢弃 trailer。所以它不是完整请求记录的相等，那需要额外条件，例如 `NgxHF.Plain`。

**连续执行的版本（IV-F79）。** `NgxTwoHS.ngx_two_requests_continuous` 另加一个条件 `NgxTwo.Continuous`：第一段运行在正文入口之后没有再读入字节。此时：

- 两段输入在连接上首尾相接（`tj_input`）；
- 第一段剩余的字节就是第二段的初始输入（`tj_rest`）；
- HS 从第一个请求结束的状态继续走到第二个请求结束的状态，不再另有条件（`tj_hs`）。

IV-VI-E 引用这个版本。

所以本定理**不是**“nginx 程序的任意一次执行都符合”。没有一次给定的 C 执行同时贯穿两个请求。

## 验收问题

1. **消除了哪些尚未证明的假设？**
   - 第一个请求的完成状态不再是存在量化的。`ConnHS.ngx_two_exit` 只说存在某个完成状态；现在结束状态由执行给定。
   - 第一个请求不再要求从缓冲区开头开始，可以接在任意已消费的字节之后。
   - “保持连接的回答不为 0”不再单独对入口状态假设，从给定的执行中读出（`NgxTwo.kept_answer`）。
   - 第二个请求从第一个的末尾开始，是推导结论。前提只说第二段运行读入的字节接在正文入口处已收到的字节之后（`te_in2`），不提第一个请求在哪里结束。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV269](#iv269)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 没有新增协议义务。它把一条已有义务陈述成对给定执行的定理：持久连接上，接收者按 RFC 9112 §6.3 确定第一个消息的长度，第二个消息从它之后开始，按自己的内容读取（§6.2、§9.3、§9.3.2）。

<a id="iv261"></a>
## IV261：适用范围

| 项目 | 固定为 |
| --- | --- |
| 版本 | nginx 1.31.10，C 函数从发布源码中逐字切出 |
| 配置 | `Q.conf_default`；LP64；事件模块为 kqueue。C 证明的配置见 [D2](iv-vi-d2.md#premises)、[D3](iv-vi-d3.md#premises)、[D4](iv-vi-d4.md#premises) |
| 客户端 | 依次写出 `ser q1`、`ser q2`，之后任意。两者满足 `ser_ok`，总长度满足 `Short`（约 2^63 以内） |
| 第一个请求 | 没有正文，或定长正文已全部在连接自己的缓冲区中并由 `ngx_http_discard_request_body` 跳过；不是分块编码 |
| 第二个请求 | 任何被接受的运行，可以继续从连接读取，运行没有额外的正文路径限制。客户端写出的请求仍须满足 `ser_ok`：HTTP/1.1，没有 Transfer-Encoding 与 trailer，正文只能是定长或没有 |
| 起点 | 第一个请求前可以有任意已消费的字节 `e_k0` |
| 结果 | 两个请求都被接受，nginx 决定保持连接 |

**量化方向。** 一般定理陈述的形式是：

```text
对所有 q1 q2 later e x：
  ser_ok q1，ser_ok q2，Short(全部字节)，Calls(被调函数合同)，
  TwoExec(全部字节, e)，TwoRepr(x, e)
  ⟹ TwoConform(q1, q2, later, e)
```

`e` 与 C 记录 `x` 都在前提一侧。定理是条件性的，也只谈部分正确性：没有说 nginx 一定接受，也没有说执行一定结束。

`tc_proc` 中有一项另有条件（`tc_cont`）：只有第一个请求在正文入口之后没有再读入字节时，才得到 HS 从第一个请求结束的状态**继续走到**第二个请求结束的状态。没有这个条件时，两个状态各自可达，来源结论 `ProcOrigin` 仍然成立。`ngx_two_requests_continuous` 把这个条件移到前提中。

<a id="iv262"></a>
## IV262：共享记录与调用合同

执行记录 [`NgxTwo.exec`](../implementations/lifecycle/NgxTwo.v) 只列出状态，没有新的步骤关系。三个时刻的字段如下：

| 时刻 | 给定的执行 | C 记录 | 对应条件 |
| --- | --- | --- | --- |
| 第一个请求创建 | `e_q1` | `SpecRequestInit.req_init` | `tr_new` |
| 正文入口 | `e_s0` | `kp_parsed`、`kp_head`、`kp_body` | `tr_exit`（`NgxExit.ExitAt`） |
| 第一个请求结束 | `e_s1` | 不需要 | 无 |
| 第二个请求的解析入口 | `e_k`、`e_r` | `hd_used` 之前的字节、`hd_next` | `tr_used`、`tr_rest` |
| 第二个请求创建 | `e_q2` | `hd_init` | `tr_next` |

使用的 C 合同只有三条，都已在 `ngx_http_create_request-proof` 中证明：`CreateRun.init_model`（`IR`）、`BodyModel.kept_model` 与 `BodyModel.kept_inside`（`BR`）。

<a id="iv263"></a>
## IV263–IV265：各段的连接

| 段 | 由什么连接 | 剩余条件 |
| --- | --- | --- |
| 请求行入口到空行（IV263） | `SemEntry.entry_to_exit`，任意起点 | `SameReq`、两个合同的执行记录 |
| 空行到正文入口（IV263） | `NgxExit.prh_step`、`SemEntry.entry_to_close`。`NgxExit.prh_only` 说明没有别的途径 | 头部整理返回 `NGX_OK`；`content_length_n` 等于其答案 |
| 正文入口到结束，再到保持连接（IV264） | `BodyEnd.body_handoff`；在给定执行上是 `NgxTwo.kept_answer`、`NgxTwo.request_here` | `Held` |
| 下一请求的字段（IV265） | `CreateRun.create_request_init`，经 `tr_next` | `InitRep` |
| 下一请求的缓冲区与解析入口（IV265） | `NextBuf.keep_buffer`、`Verif_process_line_new.line_inv_next` | `AtEntry` |

最后一行的循环不变式没有进入主定理的证明项。它说明第二段运行的入口在 C 一侧可以满足，两边仍按同一份记录对接。

<a id="iv266"></a>
## IV266、IV267：主定理

证明分三步：

1. 给定的第一段运行去掉前面的 `e_k0`，成为一条从自己的字节开头开始的单请求运行（`NgxEntry.entry_refines`）。单请求定理给出内容与结束位置。
2. 从同一个正文入口另有一条不再读取的运行，它的剩余字节就是 C 记录中的 `hd_next`（`NgxTwo.request_here`）。两条运行读的是同一段客户端字节，所以结束位置相同。
3. 第二段运行因此从第一个请求的末尾开始，再次使用单请求定理与 `ConnHS.ngx_two_in`。

`ProcOrigin` 使用 `SFDiscard` 已有的定义，HS 与 HF 的定义都没有修改。`NgxTwo.v` 不加载 HTTP 理论，执行的陈述不受安全定义影响。

<a id="iv268"></a>
## IV268：两个完整请求均被接受的见证

客户端写出一个带正文 `abc` 的 `POST` 与一个 `GET`。`POST` 在缓冲区中从偏移 26 开始，正文在 71 到 74；`GET` 的前五个字节已随第一个请求到达，其余在第一个请求结束之后读入。

| 层 | 定理 | 证据的性质 |
| --- | --- | --- |
| 字节：原始输入 | `TwoWit.same_bytes` | C 见证中到达的字节与客户端的 `ser` 输出相同，由计算得到 |
| 字节：解析后的内存 | `TwoWit.same_tail` | 头部区域**不同**，nginx 已把部分字节改写为 NUL；从空行（偏移 69）开始，包括正文与下一个请求的开头，与到达的字节相同 |
| C | `BodyWit.kept_run`、`BodyWit.buf_run` | CompCert Clight 语义中的一次执行，覆盖正文丢弃与保持连接两个函数，使用模型分配器。**不是 nginx 的真实运行** |
| 调用者语义 | `TwoWit.two_exec` | 两个请求从入口到被接受的完整运行，被调函数是函数模型 |
| 主定理 | `TwoWit.two_accepted` | 全部前提同时成立，包括 `Continuous`，因此连续执行版本的结论成立 |

这个见证说明主定理不是空真。它**不**说明存在一次贯穿两个请求的 C 执行：请求行与头部的 VST 合同没有在这段内存上具体执行。

<a id="iv269"></a>
## IV269：冻结的可信前提

以下是 IV-VI-D 结束时的完整清单。以后引用主定理时，以此为准。

**一、C 合同：C 证明中对外部函数的要求，与仍是合同的被调函数**

| 编号 | 前提 | 内容 |
| --- | --- | --- |
| C1 | `ReqMem.Alloc` | 内存池的创建与分配。`ngx_palloc`：返回 `NULL`，或返回一块新区域，与调用者的区域不相交，**内容不作保证**。`ngx_pcalloc`：另外保证八字节对齐，且每个字节为 0 |
| C2 | `KeepRun.Callees` | `ngx_http_free_request`、`ngx_handle_read_event`、`ngx_event_del_timer` 只写指定位置 |
| C3 | `BodyRun.BodyFns` | 正文丢弃使用的函数就是单元中的那些，定时器删除只写指定位置 |
| C4 | `InitRun.Unit` | 链接后的符号指向上述函数 |
| C5 | `Calls` | 主机名检查、头部处理函数、头部整理、目标分段、保持连接的决定。各自的证明状态见 [`impl-closure.md`](impl-closure.md) |
| C6 | `BodyEntry` | 正文丢弃函数的入口：主请求；非分块；没有 `Expect`；正文未曾读取或丢弃；正文完整位于 `header_in` 中，即头部长度加正文长度不超过已收到的字节；各结构体互不相交，指针在界内 |
| C7 | `KeepEntry` | 保持连接函数的入口：连接、事件、缓冲区与请求的字段取值，区域互不相交，指针在界内 |

**二、跨层对应：不同证明之间“说的是同一件事”**

| 编号 | 前提 | 内容 |
| --- | --- | --- |
| R1 | `TwoRepr` | 给定执行的状态与 C 记录相符，逐字段见 [IV262](#iv262)。这是**按记录的对应**，没有证明这些状态与记录来自同一条完整的 C 执行 |
| R2 | `ExitAt` 中的 `content_length_n` | 正文函数入口处的值等于头部整理的答案 |
| R3 | `ExitRep` 跨过头部整理 | `ngx_http_process_request_header` 不改写缓冲区 |
| R4 | `SemEntry.SameReq` | 请求行与头部两个单元的结构体副本相符 |
| R5 | `Verif_process_line_new.AtEntry` | 保持连接返回的内存与请求行循环的状态相符 |
| R6 | 两套工具链 | VST 与 Clight 小步证明的结论按记录对接，没有在同一个内核里代入 |

R1、R2 与主定理的陈述直接相关。R3 至 R5 只在从 C 合同出发得到 R1 的某些字段时使用。

**三、控制路径**

| 编号 | 前提 |
| --- | --- |
| P1 | 头部处理之后，用 `ngx_http_discard_request_body` 处理正文 |
| P2 | `BodyEnd.Held`：从正文处理返回到 `ngx_http_set_keepalive` 之间，相关内存不变 |
| P3 | 响应完成后调用 `ngx_http_set_keepalive`，并且这次执行不满足 `Handoff.Closes`。`Closes` 的准确内容是：在这一次执行的状态序列中，调用了 `ngx_http_close_connection(c)` 并且它返回，整个执行结束时的内存就是它返回时的内存 |
| P4 | 事件循环随后调用 `ngx_http_process_request_line` |

**四、环境与平台**

| 编号 | 前提 |
| --- | --- |
| E1 | 每一段运行得到的字节都来自客户端写出的字节流，次序不变：`te_in1`、`te_in2`。`te_in2` 从第一个请求的正文入口起算，所以**一般定理不排除两段运行引用流中重叠的部分**。只有加上 `Continuous`，两段才首尾相接，既不重复也不遗漏（`tj_input`） |
| E2 | 只讨论已经返回的调用，不要求也不断言每次调用都返回；不谈并发与一般的内存安全 |
| E3 | 源码由 CompCert 的 Clight 语义解释，切出的函数与完整程序中的相同；实际编译器不在范围内 |
| E4 | [IV261](#iv261) 中的版本与配置 |

**没有覆盖：** 分块正文之后的下一个请求、正文未完全到达、由应用读取的正文、大缓冲区路径上的主定理、三个及以上请求、响应、超时、HTTP/2 与 HTTP/3、HAProxy。

IV-O204-1 **没有闭合**。本清单就是它剩余的全部内容，不再另外安排证明；其中任何一项以后得到证明，都可以单独替换。

<a id="iv270"></a>
## IV270：向 HF 连接语义迁移的需求

比较对象是 HF-III-C 与 HF-III-D 的服务器运行（`HFServerConn.SRun`）与两端运行（`HFConn.JRun`）。以下是需求与预期，**本轮没有证明任何一项**；前四行随后由 [IV-VI-E](iv-vi-e.md) 证明。

| HF 中的内容 | 现有实现证据 | 迁移时需要 |
| --- | --- | --- |
| `W_arrive`：字节到达 | `te_in1`、`te_in2` | 把读入的字节切分为到达步骤，应可直接完成 |
| `W_take` 得到 `Took q1`、`Took q2`，剩余输入正确 | `tc_req1`、`tc_req2`、`tc_end1`、`tc_end2` | HF 对同一段字节的读取，以及它与 `Corresponds` 的组合。IV-VI-A 已有单请求版本 |
| 第一个请求之后可以继续读取：`MayGoOn` 要求 `ReqPersists false q1` | 只有 nginx 决定保持连接 | **另加条件 `ReqPersists false q1`**，只加在迁移定理中，不收窄本轮的定理。nginx 的决定不能推出它：先一行 `close`、后一行 `keep-alive` 时 nginx 仍保持连接（`NgxConn.ngx_conn_dev_two_lines`） |
| 一步读取一个请求 | nginx 经过许多步骤 | 只在请求被接受时对应一步 `W_take`，中间步骤不对应 HF 步骤 |
| 任意数量的请求 | 两个 | 以 `NgxExit.request_next` 为归纳步骤，需要给定执行版本 |
| `W_answer`、`W_write`、`server_replies`：响应与次序 | 没有 | 响应发送的实现语义。HF 允许先读取后回答，所以只谈读取的运行不需要它 |
| `W_shut`、`close_said_closes`：关闭义务 | 没有 | 关闭路径的实现语义 |
| `Refused`、`PassedBy`、`Halted`：出错之后 | 没有，本定理只含被接受的请求 | 拒绝路径的单独定理 |
| `JRun` 与 `conn_exchange` | 没有 | 客户端一侧与响应。`HSJoint.hs_conn_no` 以 `JRun` 为前提，因此 IV-VI-F 也依赖这一项 |

**对 IV-VI-E 的建议：** 先做前四行，得到“nginx 的双请求读取是 `SRun` 的一条只读取、不回答的前缀”。它只需要现有证据与一个关于 `q1` 的条件。响应、关闭与拒绝在得到实现证据之前，应明确列为不支持。

## D1 至 D6 的结果

| 轮次 | 结果 | 报告 |
| --- | --- | --- |
| D1 | 从缓冲区中间开始的请求对应单请求运行 | [`iv-vi-d1.md`](iv-vi-d1.md) |
| D2 | 新请求的字段是初值，C 证明 | [`iv-vi-d2.md`](iv-vi-d2.md) |
| D3 | 保持连接时剩余字节的交接，C 证明 | [`iv-vi-d3.md`](iv-vi-d3.md) |
| D4 | 正文结束到保持连接的剩余字节，C 证明 | [`iv-vi-d4.md`](iv-vi-d4.md) |
| D5 | 解析器出口与下一请求的解析入口 | [`iv-vi-d5.md`](iv-vi-d5.md) |
| D6 | 对给定执行的双请求主定理、见证与前提清单 | 本报告 |

**评审整改（IV-F79 至 IV-F82）。** F79：增加连续执行版本，并修正 E1；F80：写明 `Corresponds` 的观察范围与 `ser_ok` 的限制；F81：区分原始输入与解析后的内存，增加 `TwoWit.same_tail`；F82：补充 C1、C6、C7、R1、P3、E2 的准确内容。清单自此冻结。

**检查。** `scripts/check-iv-life.sh` 检查 192 条定理没有公理，`NgxTwo.v` 不加载 HTTP 理论。见证的字节有改动（冒号后不再有空格，与 `ser` 的输出一致），`ngx_http_create_request-proof` 因此在本地重新完整构建并审计，38 条陈述都没有未声明的公理。拉取请求不运行 VST 工具链的构建（[`ci.md`](ci.md)），合入 main 之后才运行。实现语义 1.0 的基线没有变化。

<a id="cite"></a>
## 引用清单

| 需要 | 引用 | 前提 |
| --- | --- | --- |
| 两个请求的内容、边界与来源，对给定的执行 | `NgxTwoHS.ngx_two_requests` | `TwoExec`、`TwoRepr`、`Calls`、`IRm`、`BRm`、`BRi`、`ser_ok`、`Short` |
| 两段输入首尾相接的执行，HS 连续（IV-VI-E 使用） | `NgxTwoHS.ngx_two_requests_continuous` | 同上，另加 `Continuous` |
| 从正文入口到接受，保持连接的回答不变 | `NgxTwo.kept_answer` | 给定的运行 |
| 同一入口处不再读取的完成运行，其后是下一请求的入口 | `NgxTwo.request_here` | `kept_ok`、`kept_in`、`ExitAt`、`InitRep` |
| 前提可以同时成立，两个请求都被接受 | `TwoWit.two_exec`、`TwoWit.two_accepted` | 函数模型 |

## 下一步

把以上证据对应到 HF 的连接级义务，见 [`iv-vi-e.md`](iv-vi-e.md)。HS 性质的转移由 IV-VI-F 处理。
