# DELTA-III-A：解除默认配置建模的人为限制（第一批）

本阶段回答两个问题：DELTA 的模型与定理离“软件及其默认配置下的全部执行”还差什么；其中哪些现在就能去掉。

第一个问题的答案是第二、三节的清单，共 32 项。第二个问题：本阶段去掉下面几处，都改了模型或定理，不只是登记。

| 去掉的限制 | 结果 |
| --- | --- |
| 没有正文的响应之后若有多余字节，代理不保持连接（O19，与源码不符） | `NgxProxy.PLeave`：丢弃这些字节，连接照样保持 |
| 源站不给出 204、304 | `NgxOrigin.resp_ok` 含这两种；II-A、II-B 的全部一致性定理在新的响应域上重新证明 |
| 源站拒绝请求之后只能关闭，不能写错误响应；HTTP/0.9 形式的请求没有回答 | `NgxRefuse.wide`；`Refused.joint_split` 把含拒绝的联合执行归结到原来的执行 |
| `PartRead.part_request` 的前提 `Goes_on`（O21） | `PartAll.part_every`：域内每个状态都有结论，没有这个前提 |

另外把“事务结束”分成代理与源站两件事（O20，第五节）。

结论都是函数模型之间的，不是关于 C 程序的，也不是 SD 2.0 的安全结论。没有运行过真实软件。检查脚本是 `scripts/check-delta-i.sh`。

**裁决：B，用户已验收。** 见[第八节](#delta50)。拒绝与错误响应的后续见 [`delta-iii-b.md`](delta-iii-b.md)：本文中的 L06、L08、L10、L12 与 DELTA-O31、O32、O34、O36 以那里的状态为准。

<a id="delta41"></a>
## 一、长期目标（DELTA41）

固定一个实现 $I$ 的版本、构建、角色与默认配置。DELTA 的模型要覆盖它的全部真实执行：

$$\forall e\in\mathrm{Exec}_{real}(I),\ \exists m\in\mathrm{Exec}_\Delta(I),\ \mathrm{Corresponds}(e,m)。$$

研究对象不限于 HTTP/1.1、合法输入或一条连接。模型或定理中多出的每一项限制，只有三种处理：

1. **去掉**：扩展模型或定理；
2. **由实现证明**：证明默认配置下的程序到不了那里；
3. **公开登记**为没有完成的覆盖义务。

“当前的模型或技术表达不了”只能得到第三种处理，不能当作永久排除的理由。“在限定的域内已经证明”不是最终的完成标准，只是一个阶段的结果。

配置分三层：软件的默认值；让两个程序连起来所必需的部署（监听地址、`proxy_pass` 指向一个上游）；其余的额外配置。前两层是研究对象，第三层不能用来缩小范围。

$\mathrm{Corresponds}$ 的左边是 C 程序的执行。从 C 到函数模型只有一部分函数有证明，其余是人工审查，所以本目标现在一项也没有完整达到，下面的清单说的是模型这一侧的缺口。

<a id="delta43"></a>
## 二、限制的四种来源（DELTA43）

| 类 | 含义 | 处理 |
| --- | --- | --- |
| **S** 源码限制 | 默认配置下的程序自己不会这样做 | 保留。依据若只是阅读源码，标“阅读”，仍欠证明 |
| **M** 模型限制 | 程序会做，模型没有这样的步骤或状态 | 必须扩展模型 |
| **P** 证明限制 | 模型有这样的执行，定理的前提把它排除 | 必须去掉前提，或从执行推出 |
| **E** 外部环境 | 不由这个程序决定：网络、对方、操作系统 | 写成组合的条件，不属于角色模型 |

S 与 M 不能混淆：模型里没有某种行为，不说明程序没有。只有找到源码依据才写 S。

<a id="delta42"></a>
## 三、限制清单（DELTA42）

范围是 nginx 源站、nginx 代理与两者的组合。HAProxy 一侧的清单由 IV-XIV-A 给出（COV-01 至 COV-50），这里只在有对应时引用。行号属于 nginx `release-1.31.10` 的 `src/http/`。

### 请求

| 编号 | 限制 | 在哪里 | 类 | 状态 |
| --- | --- | --- | --- | --- |
| L01 | 分块的请求正文：头部能读，交给处理函数之后没有步骤 | `NgxSide.NHandler` 要求 `by_length` | M | 模型已有，见 [`delta-iii-c.md`](delta-iii-c.md)。对应 COV-03 |
| L02 | 代理转发分块的请求正文 | `NgxProxy.body_octs`、`up_head` 只用长度 | M | 模型已有，见 [`delta-iii-c.md`](delta-iii-c.md) |
| L03 | 客户端请求须能由严格的发送方写出 | `ReqMade.InDomain` | P | 代理到源站一侧已完成，见 [DELTA-III-D](delta-iii-d.md)。客户端到代理一侧登记为 DELTA-O61 |
| L04 | 一条上游连接的总字节数有 $2^{63}$ 的上限 | 已从 `ReqAgree.Reach` 删除 | P | 已消除（DELTA-O13-B 关闭），见 [`delta-ii-a.md`](delta-ii-a.md#delta-o13)。对应 COV-41。源站正文末尾的上限 `NgxReadsAs.Small` 也已消除 |
| L05 | 源站拒绝的请求没有响应 | 原来的 `NgxSide` | M | **源站一侧已去掉**，第四节。对应 COV-10 |
| L06 | 代理拒绝**客户端**的请求时没有错误响应 | `NgxProxy.PSide` 用原来的 `NgxSide.side` | M | 未完成，DELTA-O34。步骤可以直接用 `NgxRefuse.last` |
| L07 | 源站还没有读完头部时，定理要求它没有拒绝 | `PartRead.Goes_on` | P | **已去掉**，第六节 |
| L08 | `CONNECT`：默认回 405（`ngx_http_request.c` 2098–2106） | `RfPrh` 的状态由函数合同给出 | M | 源站一侧随 L05 去掉；代理一侧随 L06 |
| L09 | 正文读到中途时的拒绝（分块格式错） | `NgxRefuse` 不含 `EBody` | M | 模型已有，见 [`delta-iii-c.md`](delta-iii-c.md) |

### 协议版本与角色行为

见[第七节](#delta44)的 L10 至 L15。

### 响应

| 编号 | 限制 | 在哪里 | 类 | 状态 |
| --- | --- | --- | --- | --- |
| L16 | 源站不给出 204、304 | 原来的 `NgxOrigin.resp_ok` | M | **已去掉**，第四节。对应 COV-12、COV-13 |
| L17 | 源站的其他响应都带长度 | `NgxOrigin.len_field` | S，阅读 | 默认配置没有启用会清掉长度的过滤器。启用 `gzip`、SSI、`sub` 属于第三层配置。对应 COV-14 |
| L18 | 代理读分块、以关闭定界的上游响应：模型有，一致性定理没有用到 | `NgxProxy.TBody` 有 `FChunk`、`FEnd` | P | 接 nginx 源站时到不了（L17）；接别的源站时是义务 |
| L19 | 没有状态行的上游回答，nginx 当作 HTTP/0.9 | `NgxProxy.read_head` 给不出结果 | M | 未完成，DELTA-O6 |
| L20 | 101 与隧道 | `NgxProxy.PHead` 排除 101 | M | 未完成，DELTA-O6 |
| L21 | 没有正文的响应之后的多余字节 | 原来的 `NgxProxy.PKeep` | M，与源码不符 | **已修正**，第四节 |
| L22 | 源站响应正文小于 $2^{63}$ | `NgxOrigin.counted` | P | 前提已删除（DELTA-O13-D，已关闭）。`off_t` 的范围现在是源站角色的规则（[`delta-ii-a.md`](delta-ii-a.md#delta-o13)） |
| L23 | 过滤器写出的字段集合、次序没有固定 | `NgxOrigin.resp`、`NgxProxy.relayed` | 模型更宽 | 不缩小范围，DELTA-O8 |

### 连接与环境

| 编号 | 限制 | 在哪里 | 类 | 状态 |
| --- | --- | --- | --- | --- |
| L24 | 只有一条客户端连接 | `NgxProxy.pst` 只有一个 `p_n` | M | `NgxProxy` 自身仍如此；多客户端联合执行已由 [DELTA-V](delta-v.md) 与 [DELTA-D2-A](delta-d2-a.md) 补上，DELTA-O35。对应 COV-27 |
| L25 | 只有一条上游连接能收到字节 | `NgxProxy.up_covers` | M | 单连接端口的限制仍在；多客户端联合执行已去掉它，并给出重试后各次尝试的历史（[DELTA-D2-B](delta-d2-b.md)，DELTA-O9、O22）。对应 COV-28 |
| L26 | 连接池只在一条客户端连接之内 | 同 L24 | M | 同上；缓存的选择与淘汰见 [DELTA-O95](delta-o95.md)。默认每个上游缓存 32 条、只在同一 `location` 内共用（`ngx_http_upstream_keepalive_module.c` 550–554），所以跨客户端复用默认可达。对应 COV-29 |
| L27 | 超时没有时刻：静默关闭随时可以发生；代理的 504 由 `NgxProxy.PFail` 覆盖 | `NgxSide.NShut`、`NgxProxy.PFail` | 模型更宽 | 时刻由 [DELTA-D2-C2-B](delta-d2-c2-b.md#clock) 补上，只对多客户端联合执行 |
| L28 | 连接次数与时间上限没有计数 | `NgxProxy.PClose`、`NgxProxy.PIdle` | 模型更宽 | 上限由 [DELTA-O93](delta-o93.md) 补上，只对多客户端联合执行 |
| L29 | 客户端没有角色：只写出字节，不读响应，也没有半关闭 | `Compose.JoClient` | E 与 M | DELTA-O23，只在限定域内由 IV-XV 的协议客户端关闭（[`iv-xv.md`](iv-xv.md)），默认配置下的客户端行为未完成。半关闭在 nginx 一侧的反应是 M |
| L30 | 字节按序到达、不改动 | `Compose.jo_step` | E | 保留：TCP |
| L31 | 内存分配失败时静默结束；重载与退出没有 | `EEarly` 的 `CutMem` | E 与 M | 分配失败已在模型中；重载、退出与 worker 由 [DELTA-D2-C2-B](delta-d2-c2-b.md) 补上，只对多客户端联合执行 |
| L32 | 一步之内不会被打断 | 每个步骤 | S，阅读 | nginx 一个进程内没有抢占；多个 worker 之间不共用连接，也不共用缓存 |

三张表合计 32 项：S 四项（L14、L15、L17、L32，都只有阅读依据），保留的 E 一项（L30），模型更宽的三项（L23、L27、L28），原来就已覆盖的两项（L10、L13），本阶段去掉五项（L05、L07、L11、L16、L21），其余 17 项是没有完成或只完成一部分的覆盖义务。**没有一项是因为“表达不了”而排除的。**

<a id="delta45"></a><a id="delta48"></a><a id="delta49"></a>
## 四、模型扩展（DELTA45、DELTA48、DELTA49）

### 没有正文的响应之后的多余字节（O19）

`HEAD`、204、304 的响应，nginx 写出头部后就结束上游请求（`r->header_only`，`ngx_http_upstream.c` 3322–3332），缓冲区中剩下的字节没有任何过滤器看到，`u->keepalive` 也不会被改回 0。原来的模型要求没有剩余字节才能保持连接，漏掉了这种执行。

`NgxProxy.PLeave` 补上它：剩余字节被丢弃，连接保持。是否属于这种情形由 `NgxProxy.bare_last` 从字节判断：请求文本以 `HEAD ` 开头，或响应头部的状态码是 204、304。有正文的响应仍用 `NgxProxy.PKeep`，因为 `ngx_http_proxy_copy_filter` 遇到多余字节时会清掉 `u->keepalive`。

接 nginx 源站时这一步什么也不丢：`ReuseAgree.done_clean` 仍然成立。换成会给 `HEAD` 响应附上正文的源站，丢弃多少取决于当时到了多少，之后到达的字节会被当作下一个响应的开头。这正是原来的模型看不到的执行。

### 204 与 304

`ngx_http_header_filter` 对这两种状态设 `r->header_only`，不写长度（`ngx_http_header_filter_module.c` 230–250）。`NgxOrigin.len_field`、`NgxOrigin.resp_body` 照此定义。`NgxOrigin.unmodified` 是条件请求过滤器把一个响应变成 304 的结果：去掉 `Content-Type`、`Accept-Ranges`、`Content-Encoding` 与长度，其余字段与连接的决定不变（`NgxOrigin.unmodified_text`）。

模型不规定何时给出 304：任何请求都可以。这比程序宽。

原有定理没有增加前提。`RespHead.head_len` 的结论改为“有长度就读出长度，204 与 304 读出没有长度”，`RespHead.frame_len` 的陈述不变，`RespAgree.response_agree`、`PassOn.passed_on` 等照旧成立。

### 拒绝与错误响应

`NgxRefuse.refuses` 列出以状态码结束的九种调用，每一种都是调用者原来就有的一步（`NgxRefuse.refuses_step`），不读新的字节：

| 步骤 | 原因 | 状态 |
| --- | --- | --- |
| `RfLine` | 请求行不合法；版本不支持 | 400；505 |
| `RfLong` | 请求行超过 8192 字节 | 414 |
| `RfUri`、`RfHost` | 目标无法处理；`Host` 不合法 | 400 |
| `RfBig`、`RfMany` | 一行头部超过 8192 字节；超过 1000 个字段 | 内部是 494，写出 400 |
| `RfInval`、`RfHand` | 字段行不合法；字段处理函数拒绝，如重复的 `Host` | 400 |
| `RfPrh` | 头部整体检查：缺 `Host`、长度不合法、`Transfer-Encoding` 有问题、`CONNECT`、`TRACE` | 由函数合同给出：400、405、501 等 |

错误响应的文本是 `NgxRefuse.refusal`，三点来自源码：

- **有没有正文看解析器留下的方法。** 方法读出之前就被拒绝的请求得到正文；读到 `HEAD ` 之后被拒绝的没有正文，长度照写（`NgxRefuseNormal.refused_head`：`HEAD / HTTP/2.0` 得到没有正文的 505）；
- **请求行没有版本时，响应没有头部，只有正文**，因为头部过滤器在看方法之前就返回（`NgxRefuseNormal.refused_nine`）；
- 连接总是 `close`，之后读到的字节只被丢弃（`NgxRefuse.WDrain`）。

以 HTTP/0.9 形式被接受的请求（`GET /` 不带版本）得到没有头部的响应，由 `NgxRefuse.LNine` 表示。读错误、内存不足、超时这几种结束没有响应（`NgxRefuse.silent_ends`）。

给 IV 的各项数量：每个响应的编号、是否最终、文本在 `s_resp`，编号就是读完的请求数；拒绝时已消费到的位置是拒绝之前那个状态的 `scan`；连接的决定与正文长度在 `NgxOrigin.resp` 中。

### 联合执行

`Refused.refusing_origin` 是带拒绝的源站。对它与 nginx 代理的任意联合执行，`Refused.joint_split` 证明二者之一成立：

1. 它是原来的执行，II-A、II-B 的定理直接适用；
2. 它是原来的执行到某个状态 $j_1$，加源站的最后一个响应，加一段尾部。尾部中源站不再读入请求，不再给出响应。

所以原来的定理在 $j_1$ 全部成立，不用重证。`Refused.refused_at` 给出从之后任意状态看到的结论：源站恰好多出一个完整的最终响应，它的编号是读完的请求数 $n$；源站若已取过这个请求的字节，它就是代理的第 $n$ 个请求，停在哪里也已知；请求 $n$ 及之后的请求在源站都不会读完。

反过来，原来的每个执行也是新的执行（`Refused.old_is_wide`）。

**没有证明的两点。** 代理怎样读这个最后的响应：源站按解析器的方法决定有没有正文，代理按自己的方法决定，两者一致只对读完的请求有证明（DELTA-O32）。联合执行中代理的请求真的被拒绝，没有给出见证：现有见证都是单个角色的（`NgxRefuseNormal`）。

<a id="delta46"></a>
## 五、角色各自的生命周期（DELTA46）

“事务结束”在两个角色上不是同一件事，也不在同一时刻：

| 名称 | 含义 | 定义 |
| --- | --- | --- |
| `ProxySettled` | 代理：请求已写完，响应已从头读到尾 | `RoleEnds.ProxySettled`，就是 II-B 的 `ReuseAgree.Settled` |
| `OriginRequestCompleted` | 源站：请求已读完 | `NgxEnds.OriginRequestCompleted` |
| `OriginRequestAbandoned` | 源站：没有读完，也不会再读完 | `NgxEnds.OriginRequestAbandoned` |
| `JointTransactionClosed` | 代理已结算，并且源站有了上面两种结局之一 | `RoleEnds.JointTransactionClosed` |

证明的关系：

- `NgxEnds.one_end`：源站的每个请求恰好处于已读完、已放弃、仍开放之一；前两种一旦成立就不再改变（`NgxEnds.completed_stays`、`NgxEnds.abandoned_stays`），含拒绝的执行也是如此；
- **`ProxySettled` 推不出 `OriginRequestCompleted`。** `EarlyRun.early_answer` 是一次可达的执行：代理已结算，源站还在等两个字节的正文。从这同一个状态，一种后续是源站读完，另一种是源站关闭连接、请求被放弃；
- `RoleEnds.closed_stays`：联合事务关闭后不再改变；
- `RoleEnds.next_closes`：源站开始处理后一个请求时，前一个一定已读完。所以联合事务在源站的下一个请求处关闭，不在代理的下一个请求处。

没有要求也没有证明“源站最终会读完”：没有字节到达时它可以一直等。

<a id="delta47"></a>
## 六、部分读取（DELTA47）

`PartRead.part_request` 有前提 `Goes_on`：源站没有拒绝正在读的请求，也没有按分块读它。现在这个前提的范围是精确的，并且不再需要它就有结论：

| 定理 | 结论 |
| --- | --- |
| `PartAll.goes_iff` | 源站的任何执行中，`Goes_on` 不成立，当且仅当当前请求被拒绝或中断。分块从来不是原因 |
| `PartAll.part_now` | 只要当前请求没有被拒绝或中断，`part_request` 的全部结论成立 |
| `PartAll.part_ended` | 若已被拒绝或中断，同一执行中有一个更早的状态，那时还没有；从那时起源站没有取过新字节、没有读完新请求。所以停在代理的哪个请求、哪个位置仍然已知 |
| `PartAll.part_every` | 合起来：域内每个状态都有结论 |

原来的 `part_request` 陈述没有改动。源站的解析器会不会拒绝代理写出的请求，仍没有证明（DELTA-O31）；上面的结论不依赖它。

<a id="delta44"></a>
## 七、协议版本与角色行为（DELTA44）

逐项核对默认配置下可达的版本，看模型有没有遗漏。

| 编号 | 行为 | 默认可达 | 模型 | 类与状态 |
| --- | --- | --- | --- | --- |
| L10 | 客户端用 HTTP/1.0 访问代理 | 是 | **已覆盖。** 保持连接的决定由 `cd_keep` 的合同按版本给出；`NgxProxy.down_code` 对 1.0 的客户端不用分块，改为关闭连接；`ReqMade.InDomain` 不限制版本，转发的请求总是 1.1 | 没有 1.0 的见证，DELTA-O36 |
| L11 | 客户端用 HTTP/0.9 形式访问源站 | 是 | **本阶段加入**：`NgxRefuse.LNine` | 已去掉 |
| L12 | 客户端用 HTTP/0.9 形式访问代理 | 是 | 没有。代理会以 HTTP/1.1 转发，回给客户端时不写头部 | M，未完成，DELTA-O34 |
| L13 | 上游用 HTTP/1.0 回答 | 是 | **已覆盖**：`NgxProxy.decide_head` 读出版本，1.0 的响应之后关闭 | nginx 源站总写 1.1 |
| L14 | HTTP/2、HTTP/3 | 否 | 没有 | S，阅读：本次固定的构建（`./configure` 不加选项）不含这些模块（`auto/options`）。这只说明这一个构建，不能推广到各发行版的 nginx；HAProxy 一侧的明文 HTTP/2 是可达的，见 COV-32 |
| L15 | 101 以外的 1xx 由源站给出 | 只有 100 | `NgxSide.NHundred` | S，阅读：自带的处理函数不发 103 |

角色行为：

- **源站**：静态文件、`return` 与错误页都归为“处理函数给出一个完整响应”。范围请求的 206、416 也在内，它们带长度；
- **代理**：请求正文读完才开始上游事务，因为 `proxy_request_buffering` 默认打开；上游默认用 HTTP/1.1 并保持连接。这两点与模型一致；
- **遗漏**：代理自己拒绝客户端（L06），与客户端的 HTTP/0.9 形式（L12）。两者都在代理的客户端一侧，这是审计中发现的主要遗漏，此前没有登记过。

<a id="delta50"></a>
## 八、复核与下一批（DELTA50）

| 任务 | 结果 |
| --- | --- |
| DELTA41 | 第一节 |
| DELTA42、DELTA43 | 第二、三节，32 项 |
| DELTA44 | 第七节；发现 L06、L12 两处遗漏 |
| DELTA45 | O19 已修正 |
| DELTA46 | O20 的四种状态、它们的关系与见证 |
| DELTA47 | O21 的前提已消除 |
| DELTA48 | 源站的拒绝与错误响应；联合执行的归结定理。缺代理一侧（L06）与 DELTA-O32 |
| DELTA49 | 204、304 已加入，一致性定理保持 |
| 公理 | 全部封闭，无 `Admitted` |

用户裁决 **B**（2026-12-30）。没有取 A，是因为基础语义只加在源站一侧，联合执行中的拒绝没有见证，代理怎样读错误响应也没有一致性定理。

评审提出四项整改，随下一轮处理：

| 编号 | 内容 | 归属 |
| --- | --- | --- |
| DELTA-F09 | `NgxEnds` 的三种状态是对请求**编号**说的，不表示这个编号的请求实例已经存在。在加上实例存在的谓词之前，由它们生成通信事实时必须另证实例存在 | III-B |
| DELTA-F10 | `NgxProxy.PLeave` 使 `u_used` 增长，但丢弃的字节没有作为消息读取。**不能只凭 `u_used` 增长得出消费事实** | 本 PR 已补分类定理，见[下文](#f10)；通信事实一层由 II-C 接入 |
| DELTA-F11 | `NgxRefuse.refuses` 中有的步骤条件比源码宽，例如 `RfUri` 在那个阶段总是允许。**模型允许拒绝，不表示程序一定会拒绝。** 要逐条登记依据 | III-B |
| DELTA-F12 | 构建是否支持一个协议、配置是否启用它、实际能否协商到，是三件事，要分开记录 | III-B |

联合拒绝的见证不是必须得到肯定答案的任务：证明在精确的合同下拒绝不可达，是同等有效的结果。

<a id="f10"></a>
### 字节的分类（DELTA-F10、DELTA-O11）

消费事实的依据是读取记录 `u_rd`，不是 `u_used`。代理的每条服务器连接上，已到达的字节分三类（`NgxProxyOctets`）：

| 类别 | 定义 | 含义 |
| --- | --- | --- |
| 读作消息 | `OctetRead` | 在某条响应的记录之内。不转发的 103 也是响应 |
| 丢弃 | `OctetDropped` | 已移出缓冲区，不在任何响应之内 |
| 仍在缓冲区 | `OctetLeft` | 已到达，尚未处理 |

| 定理 | 内容 |
| --- | --- |
| `NgxProxyOctets.octet_class`、`NgxProxyOctets.read_once` | 每个已到达的字节恰好属于一类；读作消息的字节只属于一条响应 |
| `NgxProxyOctets.read_stays`、`NgxProxyOctets.dropped_stays`、`NgxProxyOctets.left_next` | 前两类不再改变，第三类只会留在原处或转入前两类 |
| `NgxProxyOctets.grown` | `u_used` 增长所越过的字节，要么读作消息，要么这一步是 `PLeave` |
| `NgxProxyOctets.drop_only`、`NgxProxyOctets.leave_drops` | 只有 `PLeave` 丢弃字节，丢弃的恰好是当时仍在缓冲区的全部字节 |
| `NgxOctets.side_class`、`NgxOctets.dropped_last` | 客户端一侧（DELTA-O11 的 `NgxSide.Lost`，以及拒绝之后读入的字节）：从连接读出的字节要么进入请求的缓冲区，要么被丢弃；一旦有字节被丢弃，此后不再有字节进入请求 |
| `Octets.none_dropped`、`Octets.came_read` | 在 `ReuseAgree.Domain` 中，代理不丢弃源站的任何字节 |

前几条对任意服务器成立，不要求对端是 nginx。两种丢弃有一个重要区别：客户端一侧丢弃之后连接不再承载请求；`PLeave` 之后连接**继续使用**，后到的字节会作为下一条响应读取。在 `Domain` 之外，这是双方对响应边界产生分歧的一个可能位置，值得分析者留意；这里没有证明它在真实软件中可达。

### 后续路线（用户裁决）

| 阶段 | 主要目标 |
| --- | --- |
| DELTA-III-B | 拒绝、错误响应与客户端协议版本：L06、L12，DELTA-O31、O32、O34、O36 |
| DELTA-III-C | 分块的请求正文：L01、L02、L09，DELTA-O33 |
| DELTA-III-D | 扩大客户端输入范围：L03，DELTA-O14 |
| DELTA-III-E | 多连接、连接池与跨连接事务：L24 至 L26，DELTA-O22、O35。默认配置下跨客户端复用是可达的，不能靠配置排除 |
| DELTA-III-F | 其余响应类型、资源上限与默认行为：L19、L20、L29 与各项上限 |

### 状态变化

DELTA-O19、DELTA-O20、DELTA-O21 关闭。DELTA-O5 中的 204、304 与 DELTA-O16 中的同样两种已覆盖，其余部分仍开放。

| 编号 | 内容 |
| --- | --- |
| DELTA-O31 | 源站的解析器不会拒绝代理写出的合法请求，没有证明。头部整体检查的合同允许拒绝，所以这需要先收紧合同 |
| DELTA-O32 | 源站拒绝代理的请求时，双方对错误响应有没有正文的判断一致，没有证明；联合执行中的拒绝没有见证 |
| DELTA-O33 | 分块的请求正文：处理函数之后的控制、转发、中途的拒绝（L01、L02、L09）。已由 [`delta-iii-c.md`](delta-iii-c.md) 完成，余下的响应方向（DELTA-O39）已由 [`delta-iii-c2.md`](delta-iii-c2.md) 完成 |
| DELTA-O34 | 代理的客户端一侧：拒绝时的错误响应、HTTP/0.9 形式的请求（L06、L12） |
| DELTA-O35 | 多条客户端连接与跨连接的连接池（L24、L26） |
| DELTA-O36 | HTTP/1.0 客户端经过代理没有具体见证（L10） |

编号从 31 开始，避开同时进行的 DELTA-II-C。
