# IV-XIII-A：HAProxy 与 nginx 在限定执行域内没有 SD 2.0 失步（IV1001–IV1010）

> **状态：A，通过验收；IV-XIII 正式闭合**（用户 2026-12-30 裁决，见 [IV1015](iv-xiii-final.md#iv1015)）。用户于 2026-12-29 先裁决暂取 B，要求两项覆盖性整改（IV-F24、IV-F25），已在 [IV-XIII-FINAL](iv-xiii-final.md)（IV1011–IV1015）完成。上一阶段是 [IV-XII-F](iv-xii-f.md)。
>
> **目标。** 用户于 2026-12-29 确立为 fv-http 当前的最高优先级：在冻结的函数模型执行域内，证明 HAProxy + nginx 不存在 SD 2.0 失步。采用路线二，即 `TRHistMade.five_enough_u`。
>
> **一句话结论。** 对域 `SDom` 内的每一条实现历史，无论是否静止、是否完成、是否中止，从实现状态提取的行为都不构成失步（`DeltaNoDesync.haproxy_nginx_sd2_no_desync`）。核心、行为有依据、没有无来源的消费都已证明，不是前提；调用者不需要给出联合执行。
>
> **不包含的结论。** 这是关于函数模型的结论（里程碑 M1），带有[下文](#premises)的执行域与可信前提。它不是关于真实部署的 HAProxy 与 nginx 的安全结论，也没有向真实程序发送过任何字节。

代码在 `implementations/delta/`：

| 文件 | 内容 | 是否引用 SD |
| --- | --- | --- |
| `DeltaSeen.v` | 直接从实现状态读出的事实 `Seen`；没有遗漏的定理 | 否 |
| `DeltaLaid.v` | `Laid`：消息位置、读写边界、交换身份、转发来源及关闭行为满足规定的结构一致性条件；从联合执行得到 | 否 |
| `DeltaOwn.v` | 读取的事实等于读方自己的记录 | 否 |
| `DeltaFactTR.v` | 到 SD 2.0 的映射（IV-XII-F，本阶段加了一种情形） | 是 |
| `DeltaCore.v` | 五项核心、行为有依据、`Took_` 与 `Unsent_` | 是 |
| `DeltaPartial.v`、`DeltaPlaces.v`、`DeltaHalf.v` | 部分读取与消息位置，见 [IV-XIII-FINAL](iv-xiii-final.md) | 仅 `DeltaHalf.v` |
| `DeltaNoDesync.v` | 总定理，以及对 `IV_deeds` 的完整性 | 是 |
| `DeltaNoDesyncWit.v` | 回归见证 | 是 |

<a id="iv1001"></a>
## IV1001：冻结的对象

| 项目 | 冻结的内容 |
| --- | --- |
| 软件版本 | nginx 1.31.10、HAProxy 3.5.0，都是函数模型 |
| 拓扑 | 一条客户端连接，HAProxy，一条到 nginx 的连接 |
| SD 2.0 | `4f51503e525283cc3dfd6dd337d8fc85eee083ea`，用户已于 2026-12-29 验收冻结 |
| 失步的定义 | `TRUnits.Desync_u`：`TRDesync.Desync` 的四类，加上“消费了没有来源的字节” |
| 执行域 | `DeltaFlowJoint.SDom`，与 IV-XII-E、IV-XII-F 相同，本阶段**没有修改** |

<a id="domain"></a>
**执行域。** 下面的条件都写在定理的前提中，去掉任何一条，结论都没有证明：

| 条件 | 含义与排除的行为 |
| --- | --- |
| 协议范围 | HTTP/1.1；没有 HTTP/2、HTTP/3、`CONNECT`、协议升级 |
| 请求 | 客户端按次序写出任意有限多个合法请求（`HapMany.Plain`），定长或没有正文，没有 `Transfer-Encoding` 与 trailer；目标不是星号形式，且有解释身份（`IdentT`） |
| 请求的字段名 | 只含字母、数字与 `-`，且不是 `Connection`、`Upgrade`、`TE`（`HccView.dom_name`） |
| 没有拒绝请求 | HAProxy 与 nginx 都没有拒绝正在处理的请求（`sc_live`、`sc_going`）。因此**畸形请求、被拒绝的请求都不在域内** |
| 大小 | 缓冲区与总长度有上限（`sc_fit`、`sc_short`） |
| 响应 | 只有长度已知的响应与 1xx。nginx 模型总是写出 `Content-Length`，所以没有分块响应与由关闭定界的响应（IV-O438） |
| HAProxy 自己的响应 | 不出现（`e2_src`）。代理直接拒绝请求或替换响应的执行不在内 |
| 缓存、重试、连接池 | 不在模型中 |
| `sd_start` | 历史从没有响应正在转发的可达状态开始；可以是程序的初始状态 |
| `sd_env`、`sd_wait` | 每一步的途中都不离开 IV-X 的域（IV-O429） |
| `sd_stays` | HAProxy 转发的请求不带 `Connection: close` |
| `sd_down`、`sd_up` | 排除 IV-O426 的三种行为（声明关闭后读完请求、读到关闭声明后仍写出、请求读完后单独生成 1xx）与 IV-O435 的两种（关闭写方向后仍取请求、看到末尾后开始新请求） |

<a id="premises"></a>
**可信前提。** 与 IV-X 相同，没有新增。编号与性质的完整清单见 [IV922](iv-x-final.md#iv922)；流式转发的模型步骤另需 [IV-XII-D](iv-xii-d.md) 与 [IV-XII-B](iv-xii-b.md) 的源码核对（IV-O432）。在定理中它们是：

| 在定理中的形式 | 内容 |
| --- | --- |
| `IncOk`、`QuietOk`、`InitOk`、`HeadReads`、`HeadStops`，`cap ≤ 2147483647` | HAProxy 头部与正文解析函数的合同；`HeadStops` 是 IV-O411 |
| `Calls`，以及 `IR`、`BR`、`CR`、`Expects` 的条件 | nginx 被调函数、请求创建、缓冲区交接与正文复制的合同 |
| `Env2` 中的标志位、网络与配置条件 | IV-O380、收到的字节是写出字节的前缀、两跳共用解释目标的环境参数等 |

没有一条的内容是消息边界一致、响应归属正确、代理的对应关系正确、消费都有来源，或任何等价于核心的条件。

<a id="iv1002"></a>
## IV1002：IV-XII-F 的提取与冻结定义的差异

| 差异 | 处理 |
| --- | --- |
| 事实以联合执行为参数，调用者须先给出一个 | `DeltaSeen.Seen` 直接从实现状态读出；`seen_is` 证明它等于任意一个联合执行上的 `FactAt`。联合执行在证明内部找到 |
| 写方发出一部分响应后关闭，这个响应只登记为“到这里为止” | 增加 `S_cut`、`D_cut`：登记为放弃（`Broken`、`Cut`）。漏掉它会使“对方把被放弃的响应当作完整”无法被发现 |
| 没有 `Took` 与 `Unsent` | 新增，见 [IV1006](#iv1006) |
| 完整性只有部分陈述 | 见 [IV1007](#iv1007) |

`S_cut`、`D_cut` 增加了可能构成失步的行为，没有删去任何行为。

<a id="iv1003"></a>
## IV1003：总定理与依赖

`h` 是实现历史，`M` 是它的步数：

```coq
Theorem haproxy_nginx_sd2_no_desync h M :
  SDom h M -> ~ TRUnits.Desync_u (IV_deeds h M) (IV_took h M) (IV_unsent h M).
```

```text
SDom h M
  → 有一个联合执行（IV-XII-E）→ 事实满足 Laid 的结构一致性条件（DeltaLaid.laid、DeltaSeen.seen_laid）
      → 五项核心           DeltaNoDesync.iv_core
      → 行为都有依据       DeltaNoDesync.iv_backed
      → 消费都有来源       DeltaNoDesync.iv_sourced
          → With_units 的核心   DeltaNoDesync.iv_core_units
              → 没有失步        TRHistMade.five_enough_u
```

它不使用 `TRSecure.Secure_b`、`nine_facts`，也不使用 IV-X 的安全判定；检查脚本对这三点逐一检查。`Print Assumptions` 的结果是 `Closed under the global context`。

中间的 `DeltaCore.core_units` 先由五项核心与 `Backed` 得到 `Desync` 不成立，再加上 [IV1006](#iv1006) 得到带单位的核心。所以 `five_enough_u` 在这里不是新信息的来源；起作用的是五项核心、`Backed` 与消费有来源这三件事。

<a id="iv1004"></a>
## IV1004：行为集合从哪里来

`IV_facts` 与 `IV_deeds` 是对同一组实现事实的两个**独立**的映射（`DeltaFactTR.Said`、`DeltaFactTR.Did`）。`Did` 的定义不提 `Said`，也没有“在核心中有依据才登记”这样的条件。实现事实本身取自客户端、HAProxy 与 nginx 的状态，定义中没有 SD 的概念。

<a id="iv1005"></a>
## IV1005：行为都有依据

`DeltaNoDesync.iv_backed` 对域内每条历史证明 `TRTwice.Backed` 的十一项：

| 义务 | 成立的理由 |
| --- | --- |
| `b_put` | 写方放上线的每条消息，写方自己也这样声明；完成与放弃一致 |
| `b_got` | 请求由服务端声明。HAProxy 读到一半的响应由它的定界决定声明。完整读取的响应由读方声明 |
| `b_then` | 写方与读方对同一响应之后如何继续，都有声明，且都没有离开 HTTP |
| `b_asked` | 发出的请求带有它的编号 |
| `b_made` | 每个响应都登记了它所答复的请求，含正在转发的 |
| `b_used` | 消费的每个字节都在读方声明的消息内，归于同一个请求 |
| `b_passed`、`b_behalf` | 转发关系取自 HAProxy 的流对象与响应来源 |
| `b_there` | 被消费且登记了来源的响应，写方确实放上了线 |
| `b_unasked`、`b_own` | **空真或域限制带来的结论**：域内没有这两种行为，见 [IV1007](#iv1007) |

<a id="iv1006"></a>
## IV1006：消费与来源

两者的定义相互独立：

| 谓词 | 定义 | 归结到 |
| --- | --- | --- |
| `Took(l, p, n)` | 读方把线 `l` 的第 `p` 个字节用于第 `n` 个交换 | **读方自己的记录**：客户端与 HAProxy 的读取日志、nginx 的请求位置、HAProxy 当前转发到哪里、手上读到一半的消息（`took_request`、`took_response`） |
| `Unsent(l, p)` | 写方没有任何一条消息包含第 `p` 个字节 | **写方自己的输出**：等价于 `p` 不小于写方已写出的长度（`unsent_is`） |

`iv_sourced`：`SDom h M` 时，`Took(l, p, n)` 推出 `¬ Unsent(l, p)`。它由“收到的是写出的前缀”与每个写出的字节都属于一条消息得到，没有假设消费都有来源。

`DeltaCore.come_sourced` 说：**凡已到达的字节都有来源**，即使它属于还没有读完的消息。这只说明字节由对端发送，不说明它归入了正确的消息，也不说明读方认定的边界正确。这两点对部分读取的证明见 [IV1012](iv-xiii-final.md#iv1012)。

<a id="iv1007"></a>
## IV1007：没有遗漏的行为

以下定理的出发点是程序状态，结论是相应的行为在 `IV_deeds` 中。它们都不以“该行为在核心中有依据”为条件。

| 程序中发生的事 | 登记的行为 | 定理 |
| --- | --- | --- |
| 任何一个写上线的字节，两个方向、两条连接 | 属于一次 `Put`；请求有 `Asked`，响应有 `Made_at` | `deeds_octet` |
| HAProxy 或 nginx 读完一个请求 | `Got`，且每个字节都有 `Took` | `deeds_took` |
| 客户端或 HAProxy 的读取日志中的每个响应 | `Got`、`Then_`，每个字节有 `Used` 与 `Took` | `deeds_read` |
| HAProxy 向 nginx 发出的每个请求 | `Behalf`，指向客户端的请求 | `deeds_behalf` |
| HAProxy 写给客户端的每个响应 | `Passed`，按编号指向 nginx 的响应与客户端的请求 | `deeds_passed`、`passed_only`，见 [IV1011](iv-xiii-final.md#iv1011) |
| 正在转发的响应 | `Got`（部分），已转发的每个字节有 `Used` 与 `Took`；开始发送后有 `Passed` | `deeds_passing`、`deeds_passed_on` |
| 读到一半的消息 | `Got`（部分），每个字节有 `Took`，响应另有 `Used` | `deeds_halfway`、`deeds_all_read`，见 [IV1012](iv-xiii-final.md#iv1012) |

由 `deeds_octet`，每个响应都有所答复的请求，每个请求都有编号。所以 `Made_unasked` 与 `Own_ask` 没有登记，不是因为筛去了它们，而是域内没有可以登记的执行。`deeds_passed` 的条件 `p < made` 排除的只是正在转发的响应，以及还没有轮到发送的响应，它们由 `deeds_passed_on` 与 `way_waiting` 说明。

**没有作为行为登记的内容：**

| 内容 | 影响 |
| --- | --- |
| 缓冲区中读方还没有检查的字节 | 没有作出归属决定；已由 `come_sourced` 证明有来源 |
| 请求读到一半时预定的终点 | 冻结的定义中没有这种行为；生效时检验，见 [IV1012](iv-xiii-final.md#iv1012) |
| 已开始但没有发出字节的请求 | 见 [IV998](iv-xii-f.md#iv998) |
| 已决定但还没有轮到发送的响应 | 前面的输出发完时登记 `Passed`；已消费的字节在此之前就已登记 |

<a id="iv1008"></a>
## IV1008：五项核心

`DeltaNoDesync.iv_core` 的五项由 `DeltaCore` 从 `Laid` 的结构一致性条件证明：

| 条款 | 含义 | 成立的理由 | 性质 |
| --- | --- | --- | --- |
| `k_line` | 同一位置的两个声明一致 | 读方在写方开始的位置开始，在写方结束的位置结束；放弃的响应没有被完整读取（`line_iv`） | 实质结论 |
| `k_answer` | 响应归于它所答复的请求 | 写方答复的编号与读方归给的编号相同（`answer_iv`） | 实质结论 |
| `k_cross` | 响应转发给原来的请求 | HAProxy 的响应来源与请求转发出自同一个流对象（`cross_iv`） | 主要部分是实质结论；其中关于 `Stray`、`Own` 的两半是**空真或域限制带来的结论** |
| `k_stray` | 没有请求的响应不被归属 | 域内每个响应都有请求，没有 `Stray` | **空真或域限制带来的结论** |
| `k_out` | 双方对是否离开 HTTP 一致 | 域内没有 `CONNECT` 与协议升级，只有 `Exits m false` | **空真或域限制带来的结论** |

带单位的核心（`iv_core_units`）中，`k_stray` 不是空真：没有写出的每个字节都登记为没有来源，它要求没有人消费这些字节。

三个层次须分开陈述：

1. 实现模型的事实满足 SD 2.0 的核心：已证明（`iv_core`）。
2. 实现模型在域内没有失步：已证明（`haproxy_nginx_sd2_no_desync`）。
3. 真实部署的软件没有失步：**没有证明，也不是本阶段的目标**。

<a id="iv1009"></a>
## IV1009：回归见证

每个见证都是域内的具体历史，并列出实际登记的行为，说明总定理不是空真。

| 要求的执行 | 见证 | 登记的行为 |
| --- | --- | --- |
| 普通双请求 | `reused_deeds` | 两个请求分别从第 0、83 个字节开始，响应在 25–120 与 145–240 |
| 内容相同的两个响应 | 同上 | 两个最终响应逐字节相同，仍分别归于两个请求，来自 nginx 不同位置的两个响应 |
| `100 Continue` | 同上 | 0–25 是 1xx，之后同一请求继续（`Goes_on`） |
| 丢弃剩余正文并复用连接 | 同上 | nginx 读到第一个请求的最后一个字节（0–86），下一个请求从 86 开始 |
| 提前最终响应 | `early_deeds` | 客户端已读完最终响应，nginx 的请求只到达 81 个字节，登记为读到一半（0–81），没有登记为读完 |
| 流式响应正在转发 | `stream_deeds` | HAProxy 已读 25–143（部分），已转发的字节归于同一请求，下游写到 119 |
| 上游提前关闭 | 同上，另一种后续 | 下游在 119 处放弃（`Cut`），客户端没有把它当作完整响应 |

最后一行说明提取保留了提前关闭：放弃的响应登记为放弃，而不是从行为中消失。

<a id="iv1010"></a>
## IV1010：验收

**用户裁决（2026-12-29）：总定理通过，阶段暂取 B；整改复验后于 2026-12-30 升为 A。** 两项整改与最终验收见 [IV1015](iv-xiii-final.md#iv1015)。以下是整改前提交验收时的对照。行为有依据、行为完整、消费有来源三个接口都已建立。五项核心也在本阶段内证明，因此原定留给下一阶段的总定理已经完成。

| 要求 | 结果 |
| --- | --- |
| 不额外假设核心、消息边界一致、代理关联正确或执行已完成 | 满足；前提只有 [IV1001](#iv1001) 的执行域与可信前提 |
| 不需要调用者提供联合执行 | 满足 |
| 执行域与可信前提没有为取得结果而改变 | 满足；`SDom` 与 IV-XII-E 相同 |
| 行为集合独立提取且没有遗漏 | 当时有两处缺口（IV-F24、IV-F25），已由 [IV-XIII-FINAL](iv-xiii-final.md) 补上 |
| 没有公理 | 满足 |

**IV-O440：安全方向正式关闭。** 它与代理执行上的 `nine_facts` 的双向等价（路线一）不是 IV-XIII 闭合的条件。

### 限制

- **函数模型。** 结论处于 M1。模型与 C 源码的对应（M2）只有部分 C 合同，其余来自源码阅读；真实部署（M3）没有结论。默认配置下完整部署是否安全，不能由此得出。
- **执行域。** [IV1001](#domain) 排除的执行没有结论，不表示它们安全，也不表示它们不安全。客户端发送的是合法请求：故意畸形、含义有歧义的请求不在本定理的范围内。最值得以后研究的是这类请求、分块与由关闭定界的响应、HAProxy 自己生成的响应、`Connection: close`、连接池。
- **三项条款的一部分是空真。** `k_stray`、`k_out` 与 `k_cross` 的两半依赖域内没有相应行为。扩大执行域时必须重新证明。
- **失步的含义。** 只涉及 `TRUnits.Desync_u` 的五类。它不涉及缓存投毒、访问控制或其他安全问题。
- **执行会不会完成** 没有陈述。

### 开放问题

IV-O426、IV-O429、IV-O435、IV-O436、IV-O438 不变，仍是执行域的条件或限制。本阶段没有新增编号。
