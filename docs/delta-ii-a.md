# DELTA-II-A：nginx 接 nginx 的消息对应

本阶段回答：两个独立建立的 nginx 角色模型，能否在没有预设消息解释一致的情况下，通过通信执行证明双方对消息的理解一致？

在第一节的执行域内可以。请求方向与响应方向各有一条一般定理，对任意可达的联合状态成立，不要求双方处在静止状态，也不要求两边的消息计数时刻相等。一次完整通信的见证说明这些定理不是空的。

结论是两个函数模型之间的，不是关于 C 程序的，也不是 SD 2.0 的安全结论。代码在 `implementations/models/joint/`，检查脚本是 `scripts/check-delta-i.sh`。

**裁决：A，用户已验收。** 见[第七节](#delta20)。后续是 [`delta-ii-b.md`](delta-ii-b.md)。

<a id="delta11"></a>
## 一、共同执行域（DELTA11）

版本、构建与配置沿用 [`delta-i.md`](delta-i.md#delta01)：两侧都是 nginx 1.31.10，HTTP/1.1 明文，Minimal Deployment，代理的上游只有一个服务器。联合执行就是 `Compose.jo_run`，没有写新的组合规则。

| 项目 | 范围 | 在哪里规定 |
| --- | --- | --- |
| 客户端发来的请求 | 以 `Content-Length` 定界，或没有正文；代理持有的方法、目标与字段能由严格的发送方写出，方法不是 `CONNECT` | `ReqMade.InDomain`，由 `ReqAgree.Reach` 对代理读完的每个请求要求 |
| 代理写给源站的请求 | 不另加条件，它的内容与边界由代理的执行推出 | `ReqAgree.proxy_made` |
| 源站给出的响应 | 最终响应，状态码 200 至 599；204 与 304 后来由 [`delta-iii-a.md`](delta-iii-a.md#delta49) 加入，没有长度也没有正文；其余以 `Content-Length` 定界；对 `HEAD` 不带正文 | `NgxOrigin.resp_ok`，来自源站的角色模型 |
| 临时响应 | 源站不发 100：代理写出的请求没有 `Expect`，这是证明的结论。源站模型不产生其他 1xx | `RespAgree.no_expect` |
| 连接 | 一条客户端连接，一条上游连接；上游连接上可以依次有多个请求 | `NgxProxy.up_covers`（DELTA-O9） |
| 传输 | 按序、不改动，任意分段；到达的是已写出的前面一部分 | `Compose.jo_step` |
| 数的上限 | 响应正文的长度小于 $2^{63}$，这是源站角色自己的规则。源站等待的正文末尾与一条上游连接上请求的总字节数原来也有上限，已经消除，见[第八节](#delta-o13) | `NgxOrigin.counted` |
| 初态 | 两个角色各自的初态，上游没有字节在途 | `Compose.JoInit` |

执行可以停在任何时刻。重试、关闭、丢弃、滞留关闭等步骤都没有从模型中去掉。

### 哪些是前提，哪些是结论

| 前提 | 性质 |
| --- | --- |
| `ReqAgree.Contracts`（两侧各一份） | nginx 函数的合同，与单个角色的定理相同 |
| `RespAgree.Expecting` | 源站函数的合同：只有持有 `Expect` 字段时才会考虑发 100 |
| `ReqMade.InDomain` | 客户端请求的范围。只说字符与字段行能否写出，不说消息在哪里结束，不提源站 |
| 数的上限 | 数值范围 |
| `Compose` 的步骤 | 网络次序 |

以下各项**没有**作为前提，都是证明的结论：同一条消息在同一处结束；双方的消息按序前缀对应；响应属于同一个请求；代理写出的请求被源站按原意读取。证明没有使用 SD 2.0 的定义。

**按序的前缀对应。** 设写方已给出的消息依次为 $W$，读方已读到的依次为 $R$。两个方向证明的都是

$$|R|\le|W|\ \wedge\ \forall i<|R|,\ \mathrm{Corresponds}(R_i,W_i)。$$

这不是双射：写方可能有读方还没有读到的消息，执行停在任何时刻都可以如此。只有连接空闲时两边数目才相等（[`delta-ii-b.md`](delta-ii-b.md) 的 `ReuseAgree.idle_quiet`）。

### 两个执行域的关系

两条一般定理用的联合执行原来不完全相同。请求方向 $D_{req}$ 是接 `NgxOrigin.nginx_origin` 的可达状态加 `ReqAgree.Reach`；响应方向 $D_{resp}$ 是接 `RespAgree.sized_origin` 的可达状态加同一个 `ReqAgree.Reach`。响应正文长度的范围现在是源站角色自己的规则，所以两者相同（`sized_origin` 是 `nginx_origin` 的别名，见[第八节](#delta-o13)）。`RespAgree.sized_joined` 给出

$$D_{resp}\subseteq D_{req}。$$

所以两条定理同时适用的共同执行域就是 $D_{resp}$。说“在执行域内双方一致”时指的是它。II-B 把它写成一个定义 `ReuseAgree.Domain`。

### `InDomain` 的条件从哪里来

`ReqMade.InDomain` 要求代理持有的方法、目标与字段满足 `Pair.ngx_fwd_ok`。逐条的来源：

| 条件 | 来源 | nginx 是否已保证 |
| --- | --- | --- |
| 方法是 token | HF 的严格发送方文法 | 是。`ImplScope.c_req_method_token` 在解析函数的模型上证明；还没有接到角色模型的执行上，所以仍列为条件 |
| 方法不是 `CONNECT` | 当前证明的范围；实现也有依据 | 默认配置下 nginx 拒绝它（`ngx_http_request.c` 2099–2103，`allow_connect` 关闭；`SpecPrhHeader` 的 `in_allow_connect`）。`ImplScope.c_req_method_token` 同时给出这一条，同样没有接上 |
| 目标符合 `request_target` 与严格规则 | HF 的严格发送方文法 | 否。`ImplScope.c_req_accepts_bad_target` 是反例：nginx 接受并转发 `/a{b}` |
| 字段名是 token | HF 的严格发送方文法 | 部分。nginx 忽略含其他字符的字段名（`SpecHeaderCaller.field`），保留的名字只有字母、数字与 `-`；没有接到角色模型上 |
| 字段值没有控制字符 | HF 的严格发送方文法 | 否。`ImplScope.c_req_accepts_ctl_value` 是反例。已保证的只有不含 NUL、末尾不是空格（`IVNgxAgent.value_clean`） |
| 字段值两端没有空白 | HF 的严格发送方文法 | 否。nginx 只去掉空格，不去掉制表符（`NgxHeaders.ngx_trim_sp_only_needed`） |
| `Host` 的值（`$proxy_host`）合法 | 配置 | 由 `proxy_pass` 的写法决定，与客户端无关 |
| 请求正文不是分块的 | 当前证明的范围 | 否。来自 `NgxSide.by_length`，不在 `InDomain` 里 |

来自 HF 发送方文法的三条反例说明，`InDomain` 不能整个从 nginx 推出。DELTA-O14 保持开放。

<a id="delta12"></a>
## 二、完整通信见证（DELTA12）

`PairRun.exchange` 是一次联合执行。客户端发送一个正文为两字节的 `POST`，源站以五字节的正文回答。两个模型只通过 `Compose` 连接：源站读到的就是代理写出的字节，代理读到的就是源站写出的字节。终点 `PairRun.Completed` 的每一项都由角色自己的状态与事件给出：

| 要求 | 依据 |
| --- | --- |
| 代理收到客户端请求 | 代理说请求 0 在第 47 字节结束 |
| 代理写出上游请求 | 上游连接上的字节是整个请求；代理说它由请求 0 生成，并已写完 |
| 源站读取并处理 | 源站读到的正是网络送达的字节；它说请求 0 从 0 开始、在同一处结束；处理函数取走正文（`Took 0 Processed`） |
| 源站生成并写出响应 | 源站说响应 0 是最终响应，回答请求 0，并已写完 |
| 代理读取响应 | 代理的缓冲区正是源站写出的字节，全部用完；代理说响应 0 回答上游请求 0 |
| 代理向客户端写出响应 | 代理说下游响应 0 取自上游响应 0，回答客户端请求 0，并已写完 |
| 连接 | 两侧各自记录连接保持 |

<a id="delta13"></a>
## 三、非静止见证（DELTA13）

同一次执行依次经过三个时刻，然后到达终点：

| 时刻 | 状态 |
| --- | --- |
| `PairRun.Sending` | 代理已读完客户端请求，只写出上游请求的 20 字节，其中 10 字节已到达；源站还没有处理任何字节 |
| `PairRun.Waiting` | 代理已写完请求，在等响应；源站收到全部字节，读完了头部，处理函数在等正文，没有读完任何请求 |
| `PairRun.Answering` | 源站已读完请求并给出响应，只写出 40 字节；代理收到 20 字节，还不够一个头部；客户端什么都没有收到 |

`PairRun.exchange_fits` 说明四个时刻都满足两条一般定理的全部条件，并列出定理在这些时刻的结论。

<a id="delta16"></a>
## 四、请求方向（DELTA14–DELTA16）

**写方**只用代理自己的执行。`ReqMade.made_whole` 证明代理生成的每个上游请求是严格文法下的一条完整消息，内容由它持有的客户端请求决定：方法与目标不变，隐藏的字段去掉，加上 `Host`，有长度时加上 `Content-Length` 与读到的正文。正文的字节数等于长度字段，是 `PxReads.px_body` 从代理的执行推出的。

**读方**只用源站自己的执行，它对任意一串合法请求文本成立，不知道是谁写的：`NgxReadsAs.origin_few`、`origin_place`、`origin_got`、`origin_holds`。

**一致性**是 `ReqAgree.request_agree`。对任意可达的联合状态：

1. 源站读完的请求数不超过代理已开始的请求数；
2. 源站读完的请求 $n$，开始与结束的位置和代理的请求 $n$ 相同，并且代理已经把它全部写出；
3. 方法、目标、版本与正文相同；字段也相同，除去 nginx 按名字忽略的无效字段；
4. 代理的这个请求由它读完整的一个客户端请求生成。

`ReqAgree.request_facts` 把第 2 项写成 DELTA07 的通信事实：源站说请求 $n$ 在 $e$ 结束，代理就说它的上游请求 $n$ 从同一处开始、在 $e$ 结束。

<a id="delta19"></a>
## 五、响应方向（DELTA17–DELTA19）

**写方**：`RespAgree.giving_origin`。源站的响应 $n$ 是对它的请求 $n$ 的唯一最终响应；它的文本取决于请求的方法，而这个方法由请求方向的定理得知就是代理写出的方法。

**读方**：`RespAgree.reading_step`。代理每一次读取头部、正文与结束时，位置都落在源站的响应边界上；定界由代理自己的规则（`NgxProxy.decide_head`、`NgxProxy.up_frame`）算出，`RespHead.head_read`、`RespHead.frame_len` 证明它算出的长度就是正文的长度，`HEAD` 时为零。

**一致性**是 `RespAgree.response_agree`。对任意可达的联合状态，代理在上游连接上读到的响应 $n$：

1. 就是源站给出的响应 $n$，数目不超过源站已给出的；
2. 开始的位置相同；代理已读到结尾时，结束的位置相同，并且源站已写出全部字节；
3. 双方都认为它是最终响应，回答同一个请求 $n$。

`RespAgree.response_head` 补充头部：代理在等响应时读到的头部，状态码、版本、字段与长度都是源站给出的。`RespAgree.response_facts` 是通信事实的写法。

三个时刻保持分开：源站**给出**响应（`s_resp`）、**写出**字节（`s_wire`）、代理**读到**（`u_rd` 与 `u_used`）。`PairRun.Answering` 是三者不同的例子。

## 六、检查得到的区别

- 请求方向的依赖只到请求；响应方向要用请求方向的结论，因为 `HEAD` 的响应没有正文。两条定理因此有先后，没有循环。
- `RoleRun.nginx_nginx` 只说一方读到的是另一方所写的前面一部分。消息边界一致是在此之上新证的。
- 读方定理复用了 IV 中关于 nginx 的读取证明（`NgxTwo`、`NgxLate` 等），通过 `NgxCorr` 的对应接入。角色模型本身仍不加载 IV。

<a id="delta20"></a>
## 七、验收（DELTA20）

| 分级要求 | 结论 |
| --- | --- |
| 完整通信见证 | `PairRun.exchange`，终点 `Completed` |
| 非静止见证 | 同一次执行的 `Sending`、`Waiting`、`Answering` |
| 请求方向的一般定理 | `ReqAgree.request_agree` |
| 响应方向的一般定理 | `RespAgree.response_agree` |
| 非空 | `PairRun.exchange_fits`：四个时刻满足全部前提；合同由 `cdw_contracts`、`cdo_contracts`、`cdo_expecting` 给出 |
| 公理 | 全部封闭，无 `Admitted` |

按任务书的分级为 **A**，用户已验收。A 只表示在第一节的共同执行域内双方对消息的理解一致。

### 没有覆盖的部分

DELTA-O10（没有 nginx 接 nginx 的完整见证）由本阶段关闭。[`delta-i.md`](delta-i.md#delta-open) 的其他各项仍然开放。新增：

| 编号 | 内容 |
| --- | --- |
| DELTA-O13 | 数的上限原来是前提。拆成 O13-A 至 O13-E 五项，五项都已关闭，见[第八节](#delta-o13)。以分块读取的正文另有两个条件，见 [`delta-iii-c2.md`](delta-iii-c2.md) 第八节 |
| DELTA-O14 | 已由 [DELTA-III-D](delta-iii-d.md) 在代理到源站一侧关闭。原登记：`InDomain` 排除了 nginx 会接受并转发、但严格的发送方写不出的请求。对这些请求没有结论，不能当作一致，也不能当作不一致 |
| DELTA-O15 | 只比较一条上游连接。同一条连接的复用与空闲连接上的多余字节已由 [`delta-ii-b.md`](delta-ii-b.md) 解决；重试后换到另一条连接的尝试仍没有结论（DELTA-O22） |
| DELTA-O16 | 204、304 已由 [`delta-iii-a.md`](delta-iii-a.md#delta49) 加入域内。分块、以关闭定界与 1xx 的响应仍不在，因为源站模型不产生它们 |
| DELTA-O17 | 已由 [`delta-ii-b.md`](delta-ii-b.md) 关闭（`PassOn.passed_on`）。原内容：`response_agree` 说到上游响应为止。代理写给客户端的响应与上游响应内容相同，只在见证中成立，没有一般定理 |
| DELTA-O18 | 已由 [`delta-ii-b.md`](delta-ii-b.md) 关闭（`PartRead`），余下的一点是 DELTA-O21。原内容：还没有读完的请求与响应，只知道数目与开始的位置，没有陈述已读部分的内容相同 |

### 与 IV、SD 2.0 的接口

| 需要的 | 现状 |
| --- | --- |
| 每条消息的边界与归属 | 有，两个方向 |
| 每个字节生成的时刻、定界决定的时刻 | 没有。IV-XII-F 从自己的模型提取这些，本库还没有相应的事实 |
| 联合执行到 SD 2.0 观察的映射 | 没有，属于 II-C |
| 模型到 C 程序的对应 | 与 [`delta-i.md`](delta-i.md#delta-duty) 相同，没有新增 |

<a id="delta-o13"></a>
## 八、数的上限（DELTA-O13）

用户裁决（2026-12-30）：接受部分关闭，剩余工作按编号拆开登记。

| 编号 | 义务 | 状态 |
| --- | --- | --- |
| DELTA-O13-A | 源站请求正文计数 `Small` | 关闭 |
| DELTA-O13-B | 一条上游连接上请求的总字节数 | 关闭 |
| DELTA-O13-C | 客户端请求的总字节数 | 关闭 |
| DELTA-O13-D | 源站响应正文的长度 | 关闭：范围写进源站角色 |
| DELTA-O13-E | 错误响应的长度 | 关闭：与 O13-D 同一条角色规则 |

用户裁决（2026-12-30）：O13-D、O13-E 在原执行域上通过，在 DELTA-III-C2 的联合域上等 DELTA-F30 完成后一起关闭。F30 已验收通过（`BodyPair.body_counted`，由可达与 `ChunkPass.Sent` 推出，见 [`delta-iii-c2.md`](delta-iii-c2.md)），批准关闭 O13-D 与 O13-E。IV 与独立模型的整数范围差异（DELTA-O40）仍然开放，不影响这两项的关闭。

O13-D 与 O13-E 允许保留合理的机器整数限制，但它应由实现角色的语义产生，并说明与实际实现的对应关系。

### O13-A 怎样消除的

原来的源站角色在每一步之后都要求 `NgxReadsAs.Small`：按长度读正文时，`l_d + l_p + l_rest <= MAXOFF - 9`。这个条件已经删去，也没有换成别的条件。

| 原来的使用处 | 现在的依据 |
| --- | --- |
| `NgxReadsAs.origin_hand`：处理函数手里是哪个请求 | `BodyCount.hand_klog` |
| `PartRead.half_place`：正在读的请求在哪里 | `BodyCount.ip_place`、`BodyCount.begun_read` |
| `ReadEnd.hand_end`：源站算出的正文结尾就是请求原文的结尾 | `BodyCount.whole_len` |
| `PartAll.goes_iff`：什么时候部分读取没有结论 | `PartRead.goes_of`、`NgxReadsAs.phases_origin`：源站没有拒绝请求就有结论 |
| `RespAgree.both_inv`：响应方向的不变量 | 不再携带这个条件 |

依据是 IV-O600 的方法（[`iv-xv.md`](iv-xv.md#o600)）：按长度读的正文，读取的对应根本不需要计数的上限。`WireLen.v`、`BodyCount.v` 移到 `implementations/lifecycle/`，供本库与 IV 共用，内容没有改动。`PartRead.Goes_on` 的第二部分由“长度能计数”改为“没有按分块读”，使用它的定理都已重新证明。“没有按分块读”不是新的前提，它由源站角色的执行规则推出（`NgxReadsAs.phases_origin`）。

`ReuseAgree.Domain` 与 `ClientRun.Domain_w` 引用的源站少了一个条件，原来的执行仍在域内。DELTA-II-B 至 III-B 的定理和 `WholeSafe.whole_safe` 的文字不变。

### O13-B 与 O13-C 怎样消除的

`ReqAgree.Reach` 原来要求一条上游连接上全部请求的总字节数不超过 `MAXOFF - 9`，`ClientRun.Domain_w` 对客户端发出的全部字节有同样的要求。两个条件都已删去，也没有换成别的条件。`Reach` 现在只说客户端的请求能被转发（`ReqMade.InDomain`），`Domain_w` 就是 `ReuseAgree.Domain`。

原来的条件来自 IVLife 对任意请求的读取定理。那些定理也包括分块正文，而第 $n$ 个请求的位置依赖它前面的全部请求，所以上限落在整条连接上。下面第 1 步与第 3 步是当时的做法，用到的 `BodyCount.Fits` 后来由 DELTA-F31 整个删去，见下一节。

| 步骤 | 结论 | 定理 |
| --- | --- | --- |
| 1 | 上限改为逐个请求提出，并且只对按分块读的请求提出：这个请求没有按分块读，或者从它开始的全部剩余字节在范围内。这是当时的中间条件，现在的定理不带它 | `BodyCount.whole_len`、`BodyCount.accepted_len`、`BodyCount.partial_fit` |
| 2 | 请求的起点、终点、个数与内容由第 1 步得到 | `BodyCount.begins_at`、`BodyCount.lives_le`、`BodyCount.life_ends`、`BodyCount.life_holds` |
| 3 | 当时还证明源站与代理的每个执行都满足第 1 步的条件，因为移交给处理函数的请求都按长度读。这一步已不需要 | — |
| 4 | 代理把正文长度写成十进制，需要长度小于 $10^{64}$。请求保存的长度来自 `ngx_atoof` 或者初值 $-1$，所以小于 $2^{63}$ | `PxReads.cl_step`、`PxReads.px_cl` |

- **已删除两个连接总字节数前提。旧执行域包含于新执行域，尚未证明该包含关系为严格包含。** `WholeSafe.whole_safe` 的文字没有改，改变的是它引用的执行域。
- 删除前的定义原样保留在 `implementations/pair/WholeBefore.v`（DELTA-F25）：`WholeBefore.Reach_before_O13B` 与 `WholeBefore.Domain_w_before_O13BC` 带有两个上限，`WholeBefore.domain_before_included` 证明旧域推出新域，`WholeBefore.whole_safe_before_O13BC` 由现在的 `whole_safe` 得到旧域上的安全结论。`ClientRun.domain_was` 只涉及客户端的上限，因为它引用的 `Domain` 已经是新的。
- 没有构造旧域之外、新域之内的执行。

### 分块读取的末尾检查（`SpecBodyCaller.KStep` 的审查）

`ngx_http_parse_chunked` 有两处检查块长度：读长度行的每个字符之前，要求 `ctx->size` 不大于 `NGX_MAX_OFF_T_VALUE / 16`；循环结束之后，要求它不大于 `NGX_MAX_OFF_T_VALUE - 9`（`ngx_http_parse.c` 第 2260 行与第 2410 行）。`KStep` 只有前一处，没有后一处。

结论是不需要改 `KStep`：

- 第一处检查也在结束长度的那个字符（回车、分号或空白）之前执行。所以长度行读完之后，块的长度小于 $2^{59}$（`CallerBody.small_step`、`CallerBody.small_run`）。凡是 nginx 取过数据的块，末尾检查都不会拒绝它。
- 两者只在一种情形下不同：缓冲区恰好在长度的数字中间结束，而已读的数字已经超过上限。nginx 立即拒绝，`KStep` 先等待，读到下一个字符时拒绝。这种正文在两边都不会被接受，所以不影响关于已接受请求的定理。拒绝的时刻不同，这一点没有写成定理，归入 DELTA-O42。

因此“总字节数不超过 $2^{63}-10$”对读取已接受的请求从来不是必要的，它只是证明便利：

| 定理 | 变化 |
| --- | --- |
| `CallerBody.kref_caller`、`CallerBody.body_caller_bc`、`CallerHandoff.chunked_at`、`CallerCompose.body_c_req_chunked`、`CallerCompose.callers_c_req`、`callers_accept`、`callers_model` | 删去总字节数的前提 |
| `CallerCompose.BodyLater` | 删去长度的部分，只要求后面的字节合法。使用它的 `unified_c_req`、`IDec` 等随之适用于任意长度 |
| `WireLen.wire_any`、`WireLen.request_any` | 新的一般定理：nginx 接受的请求就是 HF 读出的请求，不论正文按长度还是按分块读，都没有上限 |

#### 传递到上层（DELTA-F31）

`request_any` 代替 `request_len` 之后，上层的条件整个删去，没有换成别的条件：

| 删去的条件 | 原来约束什么 | 现在的定理 |
| --- | --- | --- |
| `BodyCount.Fits`、`BodyCount.Fit` | 按分块读的请求，从它开始的全部剩余字节 | `BodyCount.whole_len`、`BodyCount.accepted_len`、`BodyCount.ends_at`、`BodyCount.begins_at`、`BodyCount.lives_le`、`BodyCount.life_ends`、`BodyCount.life_holds`、`BodyCount.ip_place`、`BodyCount.hand_klog` |
| `NgxReadsAs.Fitting` 与两个角色满足它的证明 | 同上，对角色的状态说 | 不再需要 |
| `ChunkReads.Fitted` | 同上，对接受分块正文的读方说 | `ChunkReads.is_message`、`ChunkReads.places` |
| `ChunkPass.Countable` | 同上，对客户端的消息串说 | `ChunkPass.body_kept` |

仍然保留的：

| 条件 | 为什么 |
| --- | --- |
| `BodyCount.Goes` | 没有读完的请求：nginx 没有拒绝它，也不是正停在分块正文中间。这不是数的上限，是位置定理还不覆盖的状态（DELTA-O42） |
| `ChunkPass.Sent` 中来自分块的正文，内容长度小于 $2^{63}$ | 每一块小于 $2^{59}$ 不能推出各块之和小于 $2^{63}$。代理要把这个和写成十进制的 `Content-Length`（DELTA-O41） |
| PC 的环境条件 N15 | 涉及拒绝一侧（`PCNgxFinal.krefe_caller`，DELTA-O42） |
| `NgxHF.Short` | IV-X 等先前阶段的定理保留原来的陈述；本库与 `implementations/pair/` 的定理不再以它为前提，只在与旧执行域比较时出现（`ClientRun.domain_was`、`WholeBefore`） |

### O13-D 与 O13-E 怎样消除的

响应的长度不再是执行域或定理的前提，而是源站角色的一条规则：`NgxOrigin.counted` 说响应正文的长度小于 $2^{63}$，源站给出响应的两种步骤都带有它。一种是处理函数的响应（`NgxOrigin.OAnswer`），另一种是拒绝请求时的错误响应（`NgxRefuse.LRefuse`）。

这条规则与 nginx 1.31.10 源码的对应由人工审查：

| 事实 | 源码（`src/http/`） |
| --- | --- |
| 长度保存在 `headers_out.content_length_n`，类型是 `off_t`，即 64 位有符号整数 | `ngx_http_request.h` |
| 响应头中的 `Content-Length` 只在这个数非负时写出，所以写不出 $2^{63}$ 或更大的长度 | `ngx_http_header_filter_module.c` 第 508 至 513 行 |
| 静态文件的长度是文件大小，也是 `off_t` | `modules/ngx_http_static_module.c` 第 230 行 |
| `return` 的长度来自内存中的字符串 | `ngx_http_core_module.c` 第 1866 行 |
| 内置错误页的长度是几个静态字符串长度之和 | `ngx_http_special_response.c` 第 707 至 723 行 |

结果：

- `RespAgree.sized_step` 与 `RespAgree.sized_origin` 现在只是 `NgxOrigin.origin_step` 与 `NgxOrigin.nginx_origin` 的别名，请求方向与响应方向的定理用同一个源站。原来的 `RespAgree.sized_all` 不再需要，已删除。
- `RefusedReads.Paged` 已删除。`RefusedReads.refused_agree` 与 `BothRefuse.both_agree` 少了一个前提。
- 从源站角色中去掉的执行只有给出长度达到 $2^{63}$ 的响应的那些，按上表 nginx 没有这样的执行。`ReuseAgree.Domain` 与 `WholeSafe.whole_safe` 覆盖的执行不变，这一点有机器证明（DELTA-F28，见下）。
- 与 IV 的对应因此多出一个例外。IV 的 nginx 允许长度到 $2^{64}-1$，那是 HAProxy 的上限（DELTA-F2）。`JointCorr.iv_there` 现在的结论是：IV 的可达状态在独立模型的组合中有对应，或者 IV 的源站已经给出过长度达到 $2^{63}$ 的响应（`NgxCorr.Long`）。这比原来的结论弱，所以不能说 IV 到独立模型的完整对应已经成立；差异登记为 DELTA-O40。
- 代理自己生成的响应（`NgxProxy.own`）没有写这条规则，那里的模型比实现宽。目前没有定理需要它。

执行域中不再有关于数的上限的前提。

#### 与原来的源站等价（DELTA-F28）

旧的 `sized_step` 原样保留在 `implementations/models/joint/SizedBefore.v`，名为 `SizedBefore.sized_step_before`，长度的上限写在它自己的规则里，不引用 `NgxOrigin.counted`。以下结论都是双向的：

| 层次 | 定理 |
| --- | --- |
| 源站的一步、源站单独的执行 | `SizedBefore.step_same`、`SizedBefore.origin_same` |
| 与任意代理、任意客户端的组合：每一步、可达状态、带时刻的历史 | `SizedBefore.joint_step_same`、`SizedBefore.joint_run_same`、`SizedBefore.joint_hist_same` |
| nginx 接 nginx 的执行域 `ReuseAgree.Domain` | `SizedBefore.domain_same` |
| 加上客户端的整条链路：每一步、历史、执行域 | `WholeBefore.whole_step_same`、`WholeBefore.whole_hist_same`、`WholeBefore.domain_w_same` |

由此得到旧源站上的安全结论 `WholeBefore.whole_safe_before_O13D`。再加上 O13-B、O13-C 删去的两个上限，就是提交 0a860ac 时的执行域，对应 `WholeBefore.whole_safe_before_O13BCD`；这一步只有一个方向，即旧域包含于新域。更早的 IV-O600 与 O13-A 删去的条件不在比较之内。拒绝请求的源站（O13-E）原来的条件 `Paged` 是对状态提出的，也没有比较。
