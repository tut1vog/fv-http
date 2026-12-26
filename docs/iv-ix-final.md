# IV-IX-FINAL：HAProxy 到 nginx 请求方向的冻结与闭合（IV487–IV500）

> 在写明的执行域与可信前提下，一条客户端连接上的请求经 HAProxy 3.5.0 读取、转发，由 nginx 1.31.10 接受其中两个。nginx 接受的每个请求与客户端的一个请求内容对应，边界是 HAProxy 实际文本的边界，来源唯一且次序保持；两跳各有一条 HF 连接运行，并各自没有 SD 1.0 意义下的链式走私。HAProxy 函数模型的转发与 HF 的 18 项代理义务已逐项分类，其中 4 项有差异。这些定理是关于两个**函数模型**的给定执行的，不是关于任意 C 执行或真实部署的，也不涉及响应。

本轮冻结 IV-VIII 与 IV-IX 的请求方向成果，随后暂停请求方向的主动扩展。没有扩大执行域，没有新增可信前提，没有修改 HF、HS 与冻结的 1.0 定义。唯一的新文件 `implementations/lifecycle/HapToNgxFinal.v` 只合并已有结论。

## 验收问题

1. **消除了哪些尚未证明的假设？** 本轮没有。两个阶段合起来由定理取代的假设见 [IV494](#iv494) 末尾。
2. **哪些定理可以被引用？** 总陈述 `HapToNgxFinal.request_direction`，分组接口见 IV487 到 IV493。
3. **到真实程序还剩哪些可信前提？** 见 [IV494](#iv494) 与 [IV495](#iv495)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 没有新增。两个阶段在函数模型与执行域内证明的是：

- HAProxy 写出的每段文本恰好是一个合法请求，`Content-Length` 等于正文长度（RFC 9112 §2 到 §6，RFC 9110 §8.6）；
- HAProxy 复用后端连接时，此前的请求都允许保持连接（RFC 9112 §9.3）；
- 转发不改变目标的路径与查询，也不改变方法与正文（RFC 9110 §7.7）；
- 其余转发义务的状态见 [IV492](#iv492)。

<a id="total"></a>
**总陈述。** 在下面[列出的全部条件](#premises)下，存在两个客户端序号、两个客户端请求、两个 nginx 接受的请求与第二跳的一条 HF 运行，使 `HapToNgxFinal.Direction` 的各字段对**同一组**对象成立。以前各定理分别陈述存在性，引用者不能直接看出它们说的是同一组请求。

| 字段 | 内容 |
| --- | --- |
| `di_pair` | 内容对应、两段实际文本、边界 |
| `di_from1`、`di_from2`、`di_order` | 来源序号与次序 |
| `di_run`、`di_out`、`di_took` | 第二跳的 HF 运行；客户端发出的字节就是 HAProxy 发送的字节；服务器取走这两个请求 |
| `di_persists` | 第一个请求允许保持连接 |
| `di_safe` | 第二跳没有链式走私 |
| `di_sent1`、`di_sent2` | [IV492](#iv492) 的义务分类适用于这两个请求 |

<a id="premises"></a>
**引用条件（IV-F129）。** `Hops` 不是唯一的前提。引用 `request_direction` 时须给出：

| 条件 | 内容 |
| --- | --- |
| `HapInc.IncOk`、`HapInc.QuietOk`、`HapNext.InitOk`、`HeadSpec.HeadReads` | HAProxy 读取阶段的合同；到 C 代码的前提见 [IV353](iv-vii-final.md#iv353) |
| `Z.of_nat cap <= 2147483647` | HAProxy 输入缓冲区的容量上界 |
| `IR i -> i = SI.new_request` | nginx 新请求的初始化 |
| `BR x -> SE.kept_ok x`、`BR x -> SE.kept_in x` | nginx 保留的缓冲区；后者要求第一个请求的正文已在其中 |
| `Calls on V Call Disp PCall ST.TargetP KR` | nginx 被调用者的合同 |
| `HapToNgx.Hops` | 四段执行、调度规则、传输与长度条件，见 [IV413](iv-viii-c.md#iv413) |
| `c_persist c = true` | HF 客户端支持持久连接 |
| `k_proxy d = false` | HF 服务器不是代理 |

`request_direction` **只给出第二跳的 HF 运行**。第一跳的运行要引用 `HapToNgxHF.both_hops_run`，另外需要：连接模式的证据 `HapSafe.ExeM`；`HeadSpec.HeadFlags`；第一跳的一条客户端运行（`ConnSafe.Client`），其写出的文本与已发送、未发送的字节一致（`ConnSafe.TextsOf` 与 `xs vs = c_out k1 ++ c_left k1`）；HAProxy 见到连接结束时，客户端已经结束（`ConnSafe.Ended`）。

**`Direction` 没有保留的证据（IV-F130）。** 证明使用了 `HapToNgxHF.second_hop_run`，但 `Direction` 没有保留 `HapToNgxHF.Second` 的全部字段。需要下列任何一项时，应直接引用 `second_hop_run`：

| `Second` 的字段 | 内容 |
| --- | --- |
| `se_begun` | HF 客户端开始写的每个请求，各自由哪个后端消息的文本读出、对应哪个客户端请求 |
| `se_got` | 服务器收到的字节是到达字节的前缀 |
| `se_taken` | HF 服务器的运行与 nginx 执行的逐项对应（`TextTaken`） |
| `se_obs` | HF 运行的观察等于由 nginx 执行与 HAProxy 文本得到的观察 |
| `se_written` | 前两个请求已由客户端完整写出 |

两条定理各自给出存在性，不能假定它们取到同一个 `k` 与 `h`。

以下名称与陈述从本轮起冻结。后续工作只引用，不修改；需要更强的结论时另立定理。

<a id="iv487"></a>
## IV487：D、W、R 接口

| 接口 | 定义 | 可引用的定理 |
| --- | --- | --- |
| D：保存的记录决定转发什么 | `HapHtx.D` | `HapForward.record_held`、`HapForward.decides` |
| W：转发的消息写成哪些字节 | `HapEmit.W` | `HapOutput.w_request`、`HapOutput.written_prefix`、`HapOutput.written_whole` |
| D 与 W 合起来 | — | `HapForward.forward`、`HapForward.forward_octets`、`HapForward.forward_held` |
| R：一条后端连接上多个请求的排列 | `HapBack.bstep`、`HapBack.brun` | `HapBackConn.put_arranged`、`HapBackConn.sent_arranged`、`HapBackConn.received_arranged`、`HapBackConn.fin_sent`、`HapBackConn.err_stops` |

R 对任意有限个请求成立。D、W、R 的定义不提到 `ser`、`ser_ok`、`Req` 或 HF 对应，由检查脚本保证。

<a id="iv488"></a>
## IV488：实际线上文本与 `ReqOctets`

抽象内容、线上字节与消费边界分别表示，由 `HFOctets.ReqOctets strict` 联系。HAProxy 的文本不是任何请求的 `ser`（`HapOutput.w_not_ser`），所以没有做规范化。

| 结论 | 定理 |
| --- | --- |
| HAProxy 的文本恰好是一个请求，与后续字节无关 | `HapForward.forward_octets`、`HapNgx.through_octets` |
| nginx 对任意合法文本的读取与边界 | `NgxTwoHS.ngx_two_texts_continuous`、`NgxTwoSafe.text_safe_direct` |
| nginx 到 HF 的路线对任意合法文本成立 | `NgxTextHF.ngx_texts_taken`、`NgxTextHF.ngx_texts_safe` |

发送的字节与收到的字节没有默认相等：收到的是内核接受的字节的前缀（IV-O389），两个文本完整到达由 nginx 接受两个请求推出（`HapToNgx.covers`）。

<a id="iv489"></a>
## IV489：跨实现的内容与来源

| 结论 | 定理 |
| --- | --- |
| 两个请求的完整陈述 | `HapToNgx.two_requests` |
| 内容、边界 | `HapToNgx.content`、`HapToNgx.boundaries` |
| 来源存在、唯一、不重复、次序保持 | `HapToNgx.origins`、`HapToNgx.origin_unique`、`HapToNgx.origin_once`、`HapToNgx.origin_order` |
| 没有请求去往别处时，正是前两个请求 | `HapToNgx.origins_first` |
| 后端消息的来源，任意多个请求 | `HapOrigin.sourced`、`HapOrigin.run_sorted` |

来源用请求在客户端连接上的序号表示，不用内容比较。`HapToNgxWit.post_twice` 是两个完全相同的请求，来源仍然可以区分。

<a id="iv490"></a>
## IV490：后端复用推出持久条件

| 结论 | 定理 |
| --- | --- |
| 后端连接附着了下一个请求时，前一个请求满足 `ReqPersists` | `HapKeep.reused_persists` |
| 单个请求的持久条件等价于 HAProxy 没有加上 `close` | `HapKeep.persists_iff_own` |

反方向不成立：文本允许保持连接时，HAProxy 仍可能决定关闭（`HapToNgxHFWit.silent_close`）。文本允许保持、内部决定与实际复用是三件事。

<a id="iv491"></a>
## IV491：两跳的 HF 运行与 HS 安全

| 结论 | 定理 | 范围 |
| --- | --- | --- |
| 第二跳有 HF 客户端写出 HAProxy 实际发送的字节 | `HapToNgxHF.second_client` | 存在性，不是逐步精化 |
| 第二跳的联合运行，服务器取走两个请求 | `HapToNgxHF.second_hop_run` | 恰好两个 |
| 两跳各有一条运行，各自安全 | `HapToNgxHF.both_hops_run` | 两条运行并列；第一跳另需连接模式的证据 |
| 直接边界安全，不经过 HF | `HapToNgx.second_hop_safe`、`HapToNgx.both_hops_safe` | SD 1.0 |
| 前提可以同时成立 | `HapToNgxHFWit.both_twice`、`HapToNgxHFWit.both_get` | 函数模型的完整执行 |

**两跳分别安全，不足以得到端到端的来源与内容对应。** 后者由 [IV489](#iv489) 单独证明。

<a id="iv492"></a>
## IV492：18 项转发义务的最终分类

对象是 `HFProxy.FwdReq`，逐项依据见 [`iv-ix-b.md`](iv-ix-b.md)。

| 状态 | 数量 | 义务 |
| --- | --- | --- |
| PROVED | 10 | `fq_coding`、`fq_scheme`、`fq_method`、`fq_target`、`fq_version`、`fq_host_kept`、`fq_length`、`fq_auth`、`fq_body`、`fq_trailers` |
| CONDITIONAL | 3 | `fq_loop`、`fq_proxy_auth`、`fq_fields` |
| MODEL-DIFFERENCE | 4 | `fq_via`、`fq_max`、`fq_hop`、`fq_host_gone` |
| OUT-OF-DOMAIN | 1 | `fq_host` |

- `fq_coding` 与 `fq_trailers` 是空真，不能外推到分块编码与 trailer。
- `fq_host_gone` 的差异只在输入本身违规时出现：发送方把 `Host` 列为连接选项。
- `HapRules.forward_iff` 把完整的 `FwdReq` 化为七项剩余条件。配置模型以后变化时，先看这七项，但 `HapOptions.Sent` 与它依赖的 D、W 定理要对新模型重新建立。
- `HapRules.only_via` 只适用于满足 [`HapRules.Simple`](iv-ix-b.md#simple) 全部七项条件的请求与配置，并且是对补充了 `Via` 成员的请求记录的结论。

<a id="iv493"></a>
## IV493：协议符合性与边界安全的分离

| 比较 | 证据 | 说明了什么 |
| --- | --- | --- |
| 持久连接义务与边界安全 | nginx：`SafeWit.dev_safe`；HAProxy：`HapSafeWit.mode_free` | 违反持久连接义务的模型执行仍可以有边界安全 |
| 转发义务与边界安全 | `HapToNgxFinal.safe_not_forwarding` | 同一条第二跳运行中，边界安全成立，而两个请求都不满足完整的 `FwdReq` |

**结论。** 协议符合性与请求边界安全是不同的性质。逐跳验证消息边界，不能替代对中间组件转发行为的验证。

**限度。** 第二行只说明边界安全推不出**完整的** `FwdReq`；见证中缺少的是 `ViaOk`。没有逐项证明每条转发义务与边界安全逻辑独立，也没有证明这些差异会造成走私。

<a id="iv494"></a>
## IV494：IV-O380 到 IV-O390

| 编号 | 内容 | 状态与依据 | 承担的结论 |
| --- | --- | --- | --- |
| IV-O380 | 读取完成时六个标志位的含义 | 开放；读源码，可以在标签机上证明 | D 的输入 |
| IV-O381 | D 就是对应的 C 函数 | 开放；读源码 | 内容、转发义务的成立与差异 |
| IV-O382 | W 就是对应的 C 函数 | 开放；读源码 | 文本、边界、长度 |
| IV-O383a–d | 前端交出的 HTX 就是后端取到的 HTX，没有额外字节 | 开放；读源码，加配置排除 | 内容；`Via` 等差异以没有配置规则为条件 |
| IV-O384 | 流式转发 | 执行域之外，没有建模 | 无 |
| IV-O385 | absolute-form | 执行域之外，没有建模 | 无（`fq_host` 因此没有覆盖） |
| IV-O386 | 完整的代理符合性 | 请求方向的 18 项已分类；流式转发与响应方向开放 | 无 |
| IV-O387 | 后端连接的函数模型与复用条件 | 开放；读源码 | 排列、持久条件 |
| IV-O388 | 连接池中的流都在执行域内 | 配置条件 | 排列 |
| IV-O389 | 收到的字节是内核接受的字节的前缀 | 环境前提 | 第二跳 |
| IV-O390 | 流的五条调度规则 | 开放；读源码，没有任何代码层证明 | 来源的全部结论 |

**责任最集中的是 IV-O381、IV-O382 与 IV-O390。** 真实的共享连接池不满足 IV-O390 的单客户端条件。以后若补强实现证据，应先从这三条开始。

**两个阶段中由定理取代的假设：**

| 原来的假设 | 现在 |
| --- | --- |
| nginx 的输入是 `ser q1 ++ ser q2 ++ …` | HAProxy 的实际文本（`HapToNgx.two_requests`） |
| 后端连接上的字节依次相接 | 由后端连接的单步模型推出（`HapBackConn.sent_arranged`） |
| 两个文本完整到达 nginx | 由接受两个请求推出（`HapToNgx.covers`） |
| 第一个请求满足 `ReqPersists` | 由连接复用推出（`HapKeep.reused_persists`） |
| 来源的次序与不重复 | 由调度规则推出（`HapToNgx.origin_order`、`HapToNgx.origin_once`） |
| 长度字段是十进制文本 | 由拒绝前导零推出（`HapLength.length_text`） |

<a id="iv495"></a>
## IV495：证据的四个层次

| 层次 | nginx | HAProxy |
| --- | --- | --- |
| C 源码证明 | 请求创建、复用等函数的合同，见 [`iv-vi-d.md`](iv-vi-d.md) | 单请求读取的一部分，见 [IV353](iv-vii-final.md#iv353)。**D、W、R 与调度没有 C 证明** |
| 函数模型 | 调用者语义；各段以合同连接 | 读取、D、W、后端连接、流的调度 |
| 环境前提 | 字节按次序到达 | 同左；IV-O389 |
| 配置限制 | `Q.conf_default`、LP64、kqueue 事件模块 | [IV363](iv-viii-a.md#iv363) 的 `φ`：没有改写规则、过滤器、重试、零拷贝转发 |

其余沿用的前提是 IV-VI-D 的四份清单与 IV-VII 的 H8k1、H8f、H8k2、H8k4、H8k5、`At`、IV-O300-1；第一跳的 HF 运行另需 IV-O300-2。

**执行域。**

| 限制 | 影响的结论 |
| --- | --- |
| HTTP/1.1，origin-form 或 `*` 目标，无正文或完整定长正文，没有 trailer，不是 CONNECT，没有协议切换 | 全部 |
| 一条客户端连接，一条后端连接，没有其他来源的请求 | 来源、两跳 |
| nginx 接受**恰好两个**请求，第一个请求的正文在头部解析结束时已在缓冲区中 | 第二跳 |
| 只有请求方向，没有响应、拒绝与连接切换 | 全部 |

HAProxy 前端的读取、后端的排列与持久条件对任意有限个请求成立，经过 nginx 的结论只有两个。引用时要写明。

**可以说与不能说的：**

| 可以说 | 不能说 |
| --- | --- |
| 在两个函数模型与列出的前提下，请求的内容、边界与来源保持 | HAProxy 与 nginx 的组合没有请求走私 |
| 两跳各自没有 SD 1.0 意义下的链式走私，另有独立的来源与内容对应 | 两跳各自安全，因此端到端对应 |
| 没有配置规则的函数模型与 HF 的转发义务有 4 项差异 | HAProxy 不符合 RFC 9110；真实部署都没有 `Via`；这些差异会造成走私 |

<a id="iv496"></a>
## IV496：移交 HF

三项问题的裁决已登记在 [IV478](iv-ix-b.md#iv478)，由 HF 线处理。IV 的定理不等待这些调整。

| 问题 | 裁决要点 |
| --- | --- |
| `fq_length` 的十进制文本 | 强于 RFC。区分“语法合法且数值相等”与“规范十进制文本” |
| `fq_host_gone` | 把输入违规、清理义务、清理后能否转发、目标信息的重新生成分开 |
| 代理与网关 | 连接角色、中间组件类型、消息方向分别表达，不由一个布尔值承担 |

HF 若修改 `FwdReq`，受影响的只有 `HapRules.v`、`HapRulesWit.v`、`HapToNgxRules.v` 与 `HapToNgxFinal.safe_not_forwarding`。IV487 到 IV491 的结论不依赖 `FwdReq`。

<a id="iv497"></a>
## IV497：移交 HS

| 可以复用的证据 | 引用 | 限制 |
| --- | --- | --- |
| 实现文本上的一条 `JRun`，文本不是 `ser` 的像 | `HapToNgxHF.second_hop_run` | 没有响应事件，不能用于需要响应的定理 |
| 任意合法文本的双请求观察与安全 | `NgxTextHF.ngx_texts_safe`、`NgxTwoSafe.text_safe_direct` | 两个请求 |
| 由联合运行得到的边界安全 | `HapToNgxFinal.request_direction` 的 `di_safe` | SD 1.0 |
| 安全而不满足完整转发义务的运行 | `HapToNgxFinal.safe_not_forwarding` | 只涉及完整的 `FwdReq` |

第一跳的证据见 [IV357](iv-vii-final.md#iv357)。

<a id="iv498"></a>
## IV498：移交 SD-II

以下是模型中已有的事实，没有为适配任何候选定义增加事件。是否采用由 SD-II 决定。

| 主题 | 事实 | 引用 |
| --- | --- | --- |
| 内容 | 转发前后请求的保留字段、方法、目标与正文对应 | `HapToNgx.content`、`HapForward.forward` |
| 来源 | 后端消息到客户端序号的绑定；内容相同的请求可以区分 | `HapOrigin.sourced`、`HapToNgxWit.post_twice` |
| 消费 | 每个序号对应客户端字节中自己的一段；下一跳的两个边界 | `HapOrigin.spans_apart`、`HapToNgx.boundaries` |
| 写入、发送与复用 | 见[下文](#reuse)，三个事件要分开 | `HapBackConn.order`、`HapBackWit.idle_unsent` |
| 未完成的消息 | 正常关闭写方向时，最后一个请求仍可以不完整 | `HapBackConn.fin_sent`、`HapBackWit.normal_end` |
| 字段变换 | 连接选项如何改变；被点名的字段如何转发 | `HapOptions.options_out`、`HapRules.rule_named` |
| 保持连接 | 文本允许、内部决定与实际复用的区分 | `HapKeep.reused_persists`、`HapToNgxHFWit.silent_close` |

<a id="reuse"></a>
**写入、发送与复用（IV-F131）。** `HapBackWit.idle_unsent` 是一次运行到达的状态，其中三件事同时成立：

1. 当前请求已完成向输出缓冲区的写入（`b_put` 是它的全部文本）；
2. 内核尚未接受全部字节（`b_buf` 不为空）；
3. 连接已进入可复用的状态（`b_ph` 为 `CIdle`）。

它**没有**说后一个请求已经附着。附着的规则 `HapBack.BAttach` 不要求缓冲区为空；`HapBackWit.two_and_part` 给出后续请求实际附着并发送的运行，但它的陈述没有记录附着时缓冲区中还有多少字节。需要“附着时前一个请求仍有字节未发送”这一事件时，要另立见证，不能只引用这两条。三件事也都不表示字节已到达服务器。

**不能移交的：** 响应归属、提前响应、拒绝后的行为、“剩余字节被丢弃”、共享连接池中的来源。这些没有语义，不能从现有定理推断。

<a id="iv499"></a>
## IV499：响应方向的最低需求与重启条件

响应方向没有任何模型，暂缓，以后独立立项。以下是范围估计，不是已证明的内容。

| 需要建立的语义 | 最低内容 |
| --- | --- |
| nginx 产生响应 | 状态、定界方式与写出的字节；哪个响应回答哪个请求 |
| HAProxy 读取后端响应 | 响应头部与正文的读取，包括没有正文的响应、中间响应与以关闭定界的响应 |
| HAProxy 写回客户端 | 响应的转发决定与写出，对应请求方向的 D 与 W |
| 归属 | 后端响应到请求序号的绑定，对应 `HapOrigin` |
| 提前响应 | 请求没有完全写入缓冲区、或没有完全被内核接受时到达的响应，以及之后连接能否复用。现在 `HapBack.keeps` 把响应当作两个任意的布尔值 |

**响应方向的重启条件（全部满足）：**

1. HF 已区分代理与网关、连接角色与消息方向（[IV496](#iv496)）。
2. HF、HS 或 SD-II 明确提出了需要的响应归属、提前响应或部分消费性质。
3. 用户批准立项，并先做一次只涉及定长响应、单一后端连接的可行性评估。

**同样暂缓：** D 与 W 的完整 C 证明、多客户端连接池、nginx 任意数量请求、absolute-form 与分块编码、更多第三方实现。

<a id="iv500"></a>
## IV500：检查与阶段闭合

| 检查 | 结果 |
| --- | --- |
| `scripts/check-iv-life.sh` | 760 条定理没有公理 |
| `scripts/check-iv-layers.py`、`--impl haproxy` | 分层不变 |
| `scripts/check-pc-evidence.py`、`scripts/check-cross-build.py` | 通过，没有新的证据条目 |
| 入口文档与定理名检查 | 通过 |

| 对象 | 状态 |
| --- | --- |
| D、W：单个请求的转发与写出 | `CONDITIONAL`，前提 IV-O380 到 IV-O383 |
| R：后端连接的排列与持久条件 | `CONDITIONAL`，另需 IV-O387、IV-O388 |
| 两个请求从客户端到 nginx 的内容、边界与来源 | `CONDITIONAL`，全部前提见 [IV494](#iv494)、[IV495](#iv495) |
| 两跳各自的 HF 运行与 SD 1.0 边界安全 | `CONDITIONAL`，同上 |
| 18 项转发义务 | 全部已分类；完整的 `FwdReq` 在没有 `Via` 时不成立 |
| 响应方向与 [IV499](#iv499) 列出的其他方向 | `OPEN`，暂缓 |

IV-VIII 与 IV-IX 的请求方向在此闭合。用户已批准闭合，IV 全线暂停主动扩展，不安排 IV-X，只处理对冻结接口的修正与其他研究线的引用需要。以后优先考虑三种重启理由：

1. SD-II 提出需要具体实现证据的新安全性质。
2. HF、HS 对响应归属、提前响应或部分消费提出明确的实现验证需求。
3. 需要提高关键可信前提的证据等级，优先处理 IV-O381、IV-O382、IV-O390。

**评审整改（IV-F128–IV-F131）。** F128：[IV478](iv-ix-b.md#iv478) 按代理与网关、请求与响应分别写明 `Via` 的强度。F129、F130：[总陈述](#total)补全引用条件与没有保留的证据。F131：[IV498](#iv498) 分开写入、发送与复用。没有修改任何定理。

各轮的细节见 [`iv-viii-a.md`](iv-viii-a.md)、[`iv-viii-b1.md`](iv-viii-b1.md)、[`iv-viii-b2.md`](iv-viii-b2.md)、[`iv-viii-c.md`](iv-viii-c.md)、[`iv-ix-a.md`](iv-ix-a.md) 与 [`iv-ix-b.md`](iv-ix-b.md)。
