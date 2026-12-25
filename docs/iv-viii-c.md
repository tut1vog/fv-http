# IV-VIII-C：双请求跨实现端到端语义对应（IV413–IV442）

IV-VIII-A、B 分别给出了转发决定 D、写出 W、后端连接上的排列 R，以及 nginx 对任意两个合法文本的读取。本轮把它们接成一条链：一条客户端连接上的请求，经过 HAProxy，到 nginx 在同一条连接上接受的两个请求。

**得到的结论。** 设 `HapToNgx.Hops qs us B t`（[IV413](#iv413)）成立，`o1`、`o2` 是 HAProxy 实际写出的前两个文本。

| | 定理 | 内容 |
| --- | --- | --- |
| A 内容 | `HapToNgx.content` | nginx 接受的第 `i` 个请求追溯到客户端的 `m` 号请求时，方法、目标、版本、正文相同；双方都保留的字段，值与次序相同，名称变为小写 |
| B 边界 | `HapToNgx.boundaries` | nginx 的两个请求在连接上恰好占 `[0, n1)` 与 `[n1, n1 + n2)`，其中 `n1`、`n2` 是 `o1`、`o2` 的长度 |
| C 来源 | `HapToNgx.origins`、`HapToNgx.origin_unique`、`HapToNgx.origin_once`、`HapToNgx.origin_order` | 每个接受的请求都有唯一的客户端请求序号，两个序号不同，次序保持 |
| C 来源 | `HapToNgx.origins_first` | 客户端的前两个请求都交给了这条连接时，来源恰好是第一个与第二个 |

**接收覆盖条件不再是前提。** `HapToNgx.covers` 从 nginx 接受了两个请求这一执行推出：两个文本都已完整到达，并且后端连接上至少附着了两个消息。只使用 IV-O389（收到的是已发送字节的前缀），没有把发送的字节当作收到的字节。

**没有得到的结论。**

- HAProxy 的流怎样从客户端连接到达后端连接，仍是前提（IV-O390），不是从 C 代码证明的。C 部分的结论依赖它。
- 两个实现都以各自的函数模型与语义参加组合，这不是关于真实部署的断言。
- 没有说客户端的请求一定会被 nginx 接受。响应、重试的语义、多客户端共享连接池、HF 的完整代理符合性、SD-II 都不在内。

## 每轮三问

1. **消除了哪些尚未证明的假设？** `HapBackConn.Sourced` 不再是假设，由组合执行推出（`HapOrigin.sourced`）。接收覆盖条件与“至少附着两个消息”由 nginx 的执行推出（`HapToNgx.covers`）。`HapNgx.hap_ngx_two` 的“输入是 `o1 ++ o2 ++ …`”不再是前提。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** IV-O390 由一句话改为五条可以逐条核对的规则，见 [IV417](#iv417) 与 [IV441](#iv441)。其余前提不变。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 在模型与列出的前提之内，中间节点没有改变请求的目标（RFC 9110 §7.7 禁止代理在转发时修改目标 URI 的 absolute-path 与 query），也没有改变方法与正文，并且每个转发的请求在下一跳仍是边界相同的一个请求。不包括 `Connection` 列出的字段是否应当删除、`Via` 等其他代理义务，它们仍然开放（IV-O386）。

<a id="iv413"></a>
## IV413：组合执行域

`HapToNgx.hops` 是四个执行：客户端连接 `t_front`（`HapSafe.exec`）、流的调度与后端连接 `t_mid`（`HapOrigin.xst`）、到达的字节 `t_rcv`、nginx 的双请求执行 `t_ngx`。`Hops qs us B t` 的每个字段是一个前提：

| 部分 | 字段 | 内容 |
| --- | --- | --- |
| 参数 | `qs`、`us`、`B` | HAProxy 在这条连接上读完的客户端请求；客户端随后写出的内容；开始时缓冲区中的字节 |
| 客户端连接 | `ho_exe`、`ho_start`、`ho_fit`、`ho_last`、`ho_count` | 从新连接开始的一次执行，恰好读完 `qs` 中的请求 |
| | `ho_wrote`、`ho_plain` | 到达的是客户端写出的字节的开头；每个请求 `ser_ok`，不是 CONNECT，没有 `Transfer-Encoding` |
| | `ho_flags` | 标志字的含义（IV-O380） |
| 流与后端连接 | `ho_run` | `HapOrigin.xrun`（IV-O387、IV-O390） |
| 传输 | `ho_net` | 收到的是内核接受的字节的前缀（IV-O389） |
| | `ho_short` | 全部文本的长度小于 nginx 的偏移上限，留出一个很小的固定余量 |
| nginx | `ho_two`、`ho_repr`、`ho_cont` | 输入正好是收到的字节，接受两个请求；`NgxTwo.TwoRepr`、`NgxTwo.Continuous` 与以前相同 |

`qs` 可以多于两个，客户端请求也可以没有交给这条连接。冻结范围中的“两个请求都转发给这条连接”是 `HapToNgx.origins_first` 的条件。两个请求使用同样大小的输入缓冲区 `cap`。

没有任何字段提到 `o1 ++ o2`、nginx 停在哪里，或哪个请求对应哪个请求。

## C1：来源（IV414–IV422）

**请求用序号标识。** 序号是请求在客户端连接上的次序，从 0 开始。定义与定理都不比较请求的内容，所以两个完全相同的请求仍是两个来源。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| IV414 | `HapOrigin.ends` | 从同一个 `HapSafe.exec` 取出每个请求完成时 HAProxy 保存的状态 |
| IV415、IV416 | `HapOrigin.reads_records` | 第 `n` 个状态是客户端第 `n` 个请求的完整读取，`rec_of` 给出 D 的输入 |
| IV417 | `HapOrigin.run_who`、`HapOrigin.run_back` | 每个附着的消息都是 D 对它的序号所指记录的决定；后端连接本身是 `HapBack.brun` |
| IV419 | `HapOrigin.read_span_at`、`HapOrigin.spans_apart` | 每个序号对应客户端字节中自己的一段，不同序号的两段不重叠 |
| IV420 | `HapOrigin.run_sorted`、`HapOrigin.who_before`、`HapOrigin.who_once` | 附着的序号严格递增，因此次序保持并且没有重复 |
| IV420 | `HapOrigin.first_two` | 前两个请求都没有去往别处时，前两次附着正是它们 |
| IV421 | `HapOrigin.sourced` | 推出 `HapBackConn.Sourced`，并给出每个消息的客户端请求序号 |
| IV422 | `HapToNgxWit.bound` | 两个相同的 POST，各自的来源绑定，全部由执行给出 |

“读取事件”指一个请求被读完的事件，不是一次 `recv`。一次 `recv` 可以同时带来两个请求的字节，见证中就是这样。

<a id="iv417"></a>
### IV417、IV418：IV-O390 的精确内容

`HapOrigin.xstep` 是对流的调度的假设，写成五条规则。它不是从 HAProxy 的代码证明的。

| 规则 | 内容 | 源码依据 | 承担的证明责任 |
| --- | --- | --- | --- |
| `XRead` | 前一个流已经结束，下一个读完的请求得到一个流，消息是 D 对它的记录的决定 | 前端 `h1c` 只有一个 `h1s`；前一个流分离后才由 `h1c_frt_stream_new`（`mux_h1.c` 1005、4433）建立新的 | 消息与记录的绑定；次序 |
| `XNot` | D 没有给出转发的请求不产生流 | D 的定义（IV-O381） | 无，只是允许这种情况 |
| `XTake` | 流附着到这条后端连接一次，之后不能再次附着 | 没有开启 L7 重试时，已附着的流不会回到选择连接的步骤（`do_l7_retry`，`http_ana.c` 1220，需要 `retry-on` 中 `conn-failure` 以外的值） | 不重复 |
| `XAway` | 流结束而没有使用这条连接：HAProxy 自己回答，或者去了别的连接 | 选择连接的过程（没有语义） | 无，只是允许这种情况 |
| `XBack` | 后端连接的其他步骤都不是附着 | 只有这一条客户端连接使用这条后端连接 | 没有其他来源 |

冻结范围中的“无重试、无重复转发、无重新分配、无其他来源”由 `XTake` 与 `XBack` 表达。最后一条是关于部署的条件：真实的连接池由多个客户端共享，要满足它，需要 `http-reuse never`，或者只有一个客户端。

规则没有提到后端连接上的字节、客户端请求的内容，也没有提到附着的次序。次序与不重复是由规则推出的不变量（`HapOrigin.Counts`）。

规则比代码宽松的地方：流附着后就允许读取下一个请求，而代码要等流分离。规则比代码严格的地方：消息在请求读完后才形成（IV-O384，流式转发没有建模）。

## C2：从发送到 nginx 接受（IV423–IV432）

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| IV423、IV425 | `HapToNgx.net_front` | 收到的字节是全部文本依次相接的一个前缀 |
| IV424 | `HapToNgx.source_through` | `HapBackConn.Source` 给出 `HapNgx.Through` |
| IV426 | `HapToNgx.covered_two` | 带明确覆盖条件 `HapToNgx.Covers` 的版本：收到的是 `o1 ++ o2 ++ later` |
| IV425、IV426 | `HapToNgx.covers` | 覆盖条件由 nginx 的执行推出 |
| IV427、IV428 | `HapToNgx.two_requests` | 调用 `HapNgx.hap_ngx_two`；第二个请求之后到达的字节保留为 `later` |
| IV429 | `HapToNgx.boundaries` | 结束位置等于实际文本的长度 |
| IV430、IV431 | `HapToNgx.content` | 见 C3 |

**覆盖条件怎样消去。** 按次序有三步：

1. `HapToNgx.exec_more`：nginx 在一段输入上的执行，也是它在任何更长输入上的执行，因为执行只涉及实际读到的字节。
2. 收到的字节是 HAProxy 文本序列的前缀，所以可以把输入延长成 `o1 ++ o2 ++ …`。在延长的输入上，nginx 的两个结束位置已知。
3. 同一执行只读到了实际收到的字节，所以这两个位置都在其中（`HapToNgx.two_accepted_whole`）。

附着的消息少于两个时，在后面补一个固定的小请求再用同一论证，得到矛盾。延长只出现在证明中，不表示这些字节到达过。

**字段的观察范围（IV431）。** `HapToNgx.Same` 比较的字段名满足两个条件（`HapToNgx.both_keep`）：只含字母、数字与 `-`；不是 `Connection`、`Upgrade`、`TE`、`Transfer-Encoding`。对这些字段，nginx 保存的列表等于客户端的列表，次序相同，名称改为小写。对范围外的字段没有结论。

## C3：端到端结论（IV433–IV439）

**来源的追溯。** `HapToNgx.Traced i m` 说 nginx 接受的第 `i` 个请求来自客户端的 `m` 号请求，由运行中的四条记录组成：

```text
nginx 第 i 个请求的字节 = 第 i 个附着消息的文本          readers、t_rcv
第 i 次附着的序号是 m                                   x_who
它的消息 = D（HAProxy 读完 m 号请求时的记录）            HapOrigin.Decided
HAProxy 读 m 号请求的位置 = 客户端写出它的位置           HapSafe.readers、HapOrigin.span
```

`i` 与 `m` 都从 0 开始，所以裁决中的 `Origin(AcceptedReq_1) = 1`、`Origin(AcceptedReq_2) = 2` 在这里写作 `Traced 0 0`、`Traced 1 1`。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| IV433 | `HapToNgx.content` | `Traced i m` 时，nginx 接受的请求（`HapToNgx.Takes`，从 nginx 结束时的状态读出）与 `m` 号客户端请求满足 `HapToNgx.Same` |
| IV434 | `HapToNgx.origins`、`HapToNgx.origins_first` | 两个请求都有来源；冻结范围内是 0 与 1 |
| IV435 | `HapToNgx.origin_unique`、`HapToNgx.origin_once` | 来源唯一；两个请求没有同一来源 |
| IV436 | `HapToNgx.origin_order` | 先接受的来源在前，客户端字节中的位置也在前 |
| IV437 | `HapToNgx.second_hop_safe` | 第二跳没有链式走私，写入方是 HAProxy 全部附着消息的实际文本 |
| IV438 | `HapToNgx.both_hops_safe` | 与第一跳的 `HapSafe.hap_safe_direct` 并列 |

`both_hops_safe` 只是两个结论并列。两跳各自边界安全不能推出内容与来源对应，后者由 `content` 与 `origins` 单独证明。

**见证。**

- `HapToNgxWit.post_then_get`（IV432）：一个 POST 与一个 GET，满足 `Hops` 的全部字段。GET 的前 9 个字节与 POST 一起到达；POST 的流分离时还有 60 个字节在 HAProxy 的输出缓冲区中；nginx 读第一个请求时已收到第二个的 20 个字节。
- `HapToNgxWit.post_twice`（IV439）：两个完全相同的 POST。两个消息、两段文本都相同，但 `Traced 0 m` 当且仅当 `m = 0`，`Traced 1 m` 当且仅当 `m = 1`。

两个见证都是函数模型的运行。nginx 正文结束时的记录直接写出，与 `HapNgxWit` 相同，不是 C 函数的运行结果。

<a id="iv440"></a>
## IV440：前提审查

检查每个前提是否只是把结论换了一种写法：

| 前提 | 是否含有来源或安全结论 |
| --- | --- |
| `ho_run`（IV-O390） | 含有**部分**来源内容：`XRead` 规定消息由下一个记录产生，`XTake` 规定只用一次，`XBack` 排除其他来源。它不含次序、唯一性与客户端请求的对应，这些是定理。这是来源结论中唯一没有由代码支持的部分 |
| `ho_flags`（IV-O380） | 只涉及标志字与字段的关系，不涉及边界与来源 |
| `ho_wrote` | 只说到达的字节是客户端写出的字节的开头。HAProxy 在哪里划分请求是结论 |
| `ho_net`（IV-O389） | 只说前缀。两个请求完整到达是结论 |
| `ho_two` | 说 nginx 接受了两个请求。在哪里结束、内容是什么是结论。它是执行域的条件，不表示 nginx 一定会接受 |
| `ho_repr`、`ho_cont`、`ho_short` | 与 IV-VI 相同，不涉及 HAProxy |

没有前提提到 `ser_ok` 之外的输出性质、`ChainSmuggling`、`FwdCorr` 或 `Arranged`。`ser_ok` 只要求于客户端请求。

第一跳与第二跳的写入划分是给定的：第一跳是客户端的 `ser q`，第二跳是 HAProxy 的实际文本。这与 IV-VI、IV-VII 的“直接”版本相同。

<a id="iv441"></a>
## IV441：可信前提与覆盖范围

| 前提 | 本轮的变化 |
| --- | --- |
| IV-O380 标志字 | 不变，要求对每个读完的请求成立 |
| IV-O381、IV-O382 D 与 W 的模型 | 不变 |
| IV-O383a–d 配置，没有额外字节 | 不变 |
| IV-O384 流式转发，IV-O385 absolute-form | 不变，在执行域之外 |
| IV-O386 完整代理符合性 | 不变，开放 |
| IV-O387 连接模型 | 不变 |
| IV-O388 连接池中的流都在执行域内 | 在单客户端的执行域中由 `XRead`、`XBack` 包含，仍需相同的配置条件 |
| IV-O389 传输 | 不变。接收覆盖条件不需要另列 |
| IV-O390 来源绑定 | 由“两次附着正好是两个请求的决定”改为 [IV417](#iv417) 的五条规则，次序与不重复改为定理 |
| nginx：IV-VI-D 冻结的四份清单 | 不变 |
| HAProxy 前端：IV-VII-C 的前提 | 不变。不需要连接模式的历史 |

<a id="iv442"></a>
## IV442：是否进入 HF、HS 的组合迁移阶段

**已具备的条件。** A、B、C 三组定理都已证明，前提可以同时成立，相同内容的请求能够区分。

**进入后需要处理的事：**

1. 第一跳已有 HF 客户端与 HF 服务器的联合运行（`HapSafe.hap_safe`）。第二跳需要一个 HF 客户端写出 HAProxy 的实际文本。文本不是任何 `ser q`，而 HF 的客户端是否允许这样的文本已有依据：`HFOctets.ReqOctets strict`。
2. nginx 到 HF 服务器运行的路线（`NgxTwoHF`）仍以 `ser q` 陈述，需要先像 B1 那样推广到文本。它还要求 `ReqPersists`，而 HAProxy 输出中的 `Connection` 可能与客户端的不同，需要对输出单独证明。
3. HF 的完整代理定义含有响应、`Via` 与字段删除等要求，当前没有证据。迁移只能是“每一跳各有一条 HF 连接运行，并有内容与来源对应”，不能写成完整的 HF 代理运行。

**建议：** 可以进入，第一步限定为第二跳的 HF 连接运行，不改动 HF 与 HS 的定义，不涉及 SD-II。

**裁决：** 通过，先做第二跳的 HF 连接运行。见 [`iv-ix-a.md`](iv-ix-a.md)。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `HapToNgx.content` | A：内容 |
| `HapToNgx.boundaries` | B：边界 |
| `HapToNgx.origins`、`HapToNgx.origin_unique`、`HapToNgx.origin_once`、`HapToNgx.origin_order`、`HapToNgx.origins_first` | C：来源 |
| `HapToNgx.second_hop_safe`、`HapToNgx.both_hops_safe` | SD 1.0 边界安全 |
| `HapToNgx.covers`、`HapToNgx.two_accepted_whole` | 接受两个请求推出两个文本完整到达 |
| `HapOrigin.sourced`、`HapOrigin.run_who`、`HapOrigin.run_sorted` | 后端消息的来源，任意多个请求 |

引用时必须注明：两个实现的函数模型，IV-O390 的调度规则，单客户端连接与单后端连接，请求方向，nginx 接受了两个请求。
