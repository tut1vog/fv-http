# IV-XIII-FINAL：完整性整改与安全定理冻结（IV1011–IV1015）

> **状态：A，通过验收；IV-XIII 正式闭合，总定理冻结。** 用户于 2026-12-30 复验裁决（见 [IV1015](#iv1015)）。前一部分是 [IV-XIII-A](iv-xiii-a.md)（IV1001–IV1010）。
>
> **来由。** 用户于 2026-12-29 裁决：总定理通过，阶段暂取 B，完成两项覆盖性整改（IV-F24、IV-F25）后升为 A。
>
> **要回答的问题。** 定理说所有登记的行为都安全。实现中应当接受安全检查的行为，是否都已登记？
>
> **结果。** 两项整改都有定理，总定理对扩大后的行为集合重新证明。定理的名称与陈述不变，执行域与可信前提不变，没有新增公理。

| 文件 | 内容 | 是否引用 SD |
| --- | --- | --- |
| `DeltaPartial.v`（新） | 读方只读到一部分的消息 `Halfway`，从读方自己的状态读出；写方确实在那里写了同一交换的消息 | 否 |
| `DeltaPlaces.v`（新） | 按编号给出每条消息的位置；转发来源唯一；读取位置之前没有遗漏 | 否 |
| `DeltaHalf.v`（新） | 加入部分读取之后的核心、行为有依据与消费有来源 | 是 |
| `DeltaNoDesync.v` | 总定理与完整性定理，按扩大后的集合重证 | 是 |
| `DeltaNoDesyncWit.v` | 回归见证，`early_deeds` 加上部分读取 | 是 |

<a id="iv1011"></a>
## IV1011：响应转发的实例绑定（IV-F24）

**原来的缺口。** `deeds_passed` 的结论是“存在 `a`、`a'`、`q`，使 `Passed` 成立”，没有说这三个位置属于哪一个响应与哪一个请求。

**现在的陈述。** 位置由状态和编号算出，不再是存在量词：

| 记号 | 含义 |
| --- | --- |
| `rsp_at Front s p` | HAProxy 写给客户端的第 `p` 个响应从哪里开始；等于 HAProxy 自己的写出记录（`DeltaPlaces.rsp_own`） |
| `rsp_at Back s m` | nginx 写出的第 `m` 个响应从哪里开始；等于 HAProxy 自己的读取记录（`DeltaPlaces.rsp_back`） |
| `ask_at Front s i` | 客户端的第 `i` 个请求从哪里开始 |

设 HAProxy 的写出记录的第 `p` 项是响应 `x`，来源是 nginx 的第 `m` 个响应：

| 要求 | 定理 |
| --- | --- |
| 下游位置对应第 `p` 个响应，上游位置对应第 `m` 个响应，请求位置对应 `x` 所回答的客户端请求 `ev_no x` | `deeds_passed` |
| 上游的响应回答的是为同一个客户端请求转发的请求 | `deeds_passed` 的 `Made_at` 与 `Behalf`（转发的请求已有字节发给 nginx 时登记） |
| 请求位置上确有客户端发出的请求，且只有这一个编号 | `request_there` |
| 对这个下游位置，没有登记别的来源或别的请求 | `passed_only` |
| 两个响应，不论内容是否相同，有两个下游位置、两个来源、两个上游位置，次序一致 | `passed_apart` |

`passed_apart` 没有关于响应内容的条件，所以内容完全相同的两个响应也分别建立对应。具体例子是 `reused_deeds`：两个最终响应的 95 个字节相同，登记为 25 来自 25、回答位置 0 的请求，与 145 来自 169、回答位置 83 的请求。

**正在转发的响应。** 它还不在写出记录中，按三种情形分别陈述：

| 情形 | 条件（HAProxy 的状态） | 已登记 | 没有登记 | 定理 |
| --- | --- | --- | --- | --- |
| 已决定转发 | `st_c` 有值：已读完响应头部，来源、请求与定界都已确定 | 已消费的每个字节：`Got`（部分）、`Used`、`Took` | 见下面两行 | `way_decided` |
| 仍在缓冲 | 已决定，但前面的输出还没有发完（`begun = false`） | 同上 | `Passed`：它的字节一个也没有发出 | `way_waiting` |
| 已经开始 | 前面的输出都已发完（`begun = true`） | 同上，另有 `Passed`、`Made_at`，位置同样由编号确定 | — | `deeds_passed_on` |

已经写入缓冲、但前面的输出还没有发完的完整响应，与“仍在缓冲”相同。`passed_begun` 对两者一起说明：凡登记了 `Passed` 的下游位置，都不超过已发出的长度。等到轮到它时，`deeds_passed` 或 `deeds_passed_on` 给出登记。来源与请求在决定之后不再改变（`DeltaFlowJoint.way_fixed`、`DeltaPlaces.from_one`），因此登记较晚不会漏掉一次不同的决定。

证明复用 IV-XII-E 的来源关系（`DeltaFact.from_linked`），没有修改模型。

<a id="iv1012"></a>
## IV1012：部分读取的覆盖审计（IV-F25）

三个性质要分开。第一个不能推出后两个：

| 性质 | 定理 |
| --- | --- |
| 1. 字节由对端发送 | `DeltaCore.come_sourced`（已到达的字节）、`iv_sourced`（被消费的字节） |
| 2. 字节归入正确的消息实例 | 原来只对完整读取的消息和正在转发的响应成立；现在由 `halfway_agrees` 与总定理覆盖部分读取 |
| 3. 读方已作出的边界决定与写方一致 | 起点：`halfway_agrees`。终点：读完时由 `Got … true` 检验，见下文 |

IV-XIII-A 的报告只用第 1 条就说部分读取不会隐藏问题，这个说法不充分，已更正。

### 哪些部分读取登记为行为

冻结的 SD 2.0 对 `TRDesync.Got l a z false` 的说明是：读方把 `a` 到 `z` 的单位当作**一条消息的开头部分**。`TRUnits` 对 `Took` 的说明是：读方把某个单位当作某个交换的内容。所以判断标准是：读方是否已经认定“这些字节从 `a` 开始，属于第 `i` 个交换”。

| 读方 | 读到一半时的状态 | 已作出的决定 | 登记 |
| --- | --- | --- | --- |
| HAProxy 读请求 | `HapTaken.taking`：当前请求从 `here` 开始，解析到 `upto` | 当前请求的起点与编号 | `Got … false`，每个字节 `Took` |
| nginx 读请求 | `NgxPartial.ngx_ip`：当前请求对象已取用的范围 | 同上 | 同上 |
| HAProxy 读响应，头部还没有完整 | `reading`，已检查 `pl_up` 个字节 | 这些字节属于当前等待的请求的响应 | 同上，另有 `Used` |
| HAProxy 读响应，正在转发 | `st_c`：已消费头部与 `cu_k` 个正文字节 | 起点、请求、定界方式 | 同上（IV-XIII-A 已有） |
| 客户端读响应 | 已收到、还不足以构成完整响应的开头部分 | 起点与当前等待的请求 | `Got … false`、`Used`、`Took` |

客户端是参考读取器，它的状态没有规定检查到哪里。因此 `Halfway` 对它登记**每一个**不含完整响应的已收到前缀，模型中实际的检查位置（`pl_cli`）是其中之一（`deeds_look`）。

**这是保守覆盖，不是消费位置的重建（IV-F27）。** `HW_cli_rsp` 为同一时刻登记多个可能的已接收前缀，其中至多一个是客户端当时实际检查到的位置。定理对每一个都成立，所以多登记不会漏掉失步；但不能反过来从 `IV_deeds` 中某一条客户端的 `Got … false` 读出“客户端恰好检查到这里”。其余三个读方登记的是它们状态中的实际位置。

### 哪些不登记，依据是什么

| 部分读取 | 依据 |
| --- | --- |
| 已到达、但在读方的读取位置 `read_to` 之后的字节 | 只在缓冲区中，读方还没有检查，也没有认定属于哪条消息 |
| 由头部得出、但还没有生效的消息终点 | 冻结的定义没有“预定终点”这种行为：`Got … false` 只说开头部分。终点在生效时检验：读完时登记 `Got … true`，提前结束会触发 `DM_short`；越过终点继续取用的字节会登记到同一交换，触发 `DM_long` 或来源检查。正在转发的定长响应，它的终点在读完头部时就已固定，之后收到的内容不能改变它，由 IV-XII-F 另行证明（`DeltaFirm.firm_response`） |

所以对请求来说，本阶段**没有**证明“读到一半时预定的终点已与写方一致”，只证明它一旦生效就与写方一致。

### 没有遗漏

`DeltaPlaces.read_to` 是读方自己走到的位置：四个读方各有定义，都取自该读方的状态。定理 `deeds_all_read`：

```coq
x < read_to c w (h k) ->
  exists i a z v, IV_deeds h M (Got (c, w) a z v) /\ a <= x < z /\ IV_took h M (c, w) x (who c i)
    /\ (w = ToClient -> IV_deeds h M (Used ((c, w), x) (who c i))).
```

它对域内每条历史的每个时刻成立。反方向，`took_request` 与 `took_response` 说明 `Took` 恰好是读方自己的四种记录：读完的请求、读完的响应、正在转发的响应、手上读到一半的消息。定义中没有写方的内容。

### 提前最终响应

nginx 收到请求的头部（0–81）就给出最终响应，请求共 86 个字节，正文还在客户端。`early_deeds` 列出此刻登记的行为：

| 行为 | 说明 |
| --- | --- |
| `Got bq 0 81 false`，0–80 的每个字节 `Took` 归于第 0 个交换 | IV-XIII-A 原来没有登记这一项 |
| 没有任何 `Got bq a z true` | nginx 没有把请求当作已读完 |
| 位置 81 是 `Unsent` | 正文还没有发给 nginx，也没有被消费 |
| 响应的 `Put`、`Got`、`Made_at`、`Passed` | 归于第 0 个请求 |

随后正文到达并被丢弃时，这些字节仍归于第 0 个请求，下一个请求从 86 开始（`reused_deeds`）。这正是需要检查的归属：丢弃的正文没有被当作下一个请求的开头。

### `D_used`、`D_uses` 与 `D_took` 的覆盖

| 构造子 | 覆盖的消费 | 原来的缺口 |
| --- | --- | --- |
| `D_used` | 客户端、HAProxy 读完的响应中每个字节 | 读到一半的响应：由 `DH_used` 补上 |
| `D_uses` | HAProxy 正在转发的响应中已消费的每个字节 | 头部完整之前的字节：由 `DH_used` 补上 |
| `D_took` | HAProxy、nginx 读完的请求 | 读到一半的请求：由 `DH_got` 与 `TH_half` 补上 |

<a id="iv1013"></a>
## IV1013：行为构造子与程序行为的对照

`DeltaFactTR.Did` 有 19 个构造子，`DeltaHalf.Did_h` 另加 2 个。每一个的条件都是程序状态中的事实，没有一个提到核心或安全判定。

| 构造子 | 行为 | 程序中发生的事 | 完整性定理 |
| --- | --- | --- | --- |
| `D_put` | `Put` | 客户端、HAProxy 写出请求，含只写出一部分 | `deeds_octet` |
| `D_asked` | `Asked` | 请求的第一个字节发出 | `deeds_octet` |
| `D_took` | `Got … true` | HAProxy、nginx 读完请求 | `deeds_took` |
| `D_gave` | `Put` | nginx、HAProxy 写出完整生成的响应 | `deeds_octet` |
| `D_cut` | `Put … Cut` | 写方关闭时响应没有发完 | 没有单独的定理：规则直接取自写方已关闭（`FShut`）与没有发完两项事实 |
| `D_going` | `Put`，未完成或 `Cut` | HAProxy 正在转发的响应；上游中止时为 `Cut` | `deeds_octet`、`stream_deeds` |
| `D_gave_on`、`D_gave_over` | `Then_ false` | 写方在 1xx 之后继续，在最终响应之后结束该交换 | 规则对每个已开始发送的响应成立 |
| `D_read` | `Got … true` | 客户端、HAProxy 读完响应 | `deeds_read` |
| `D_read_on`、`D_read_over` | `Then_ true` | 读方在 1xx 之后继续，在最终响应之后结束 | `deeds_read` |
| `D_used` | `Used` | 读完的响应的每个字节 | `deeds_read` |
| `D_reads`、`D_uses` | `Got … false`、`Used` | HAProxy 正在转发的响应 | `deeds_passing`、`way_decided` |
| `D_made`、`D_made_on` | `Made_at` | 响应回答哪个请求，含正在转发的 | `deeds_octet`、`deeds_passed`、`deeds_passed_on` |
| `D_passed`、`D_passed_on` | `Passed` | HAProxy 用 nginx 的响应生成自己的响应 | `deeds_passed`、`deeds_passed_on`、`passed_only` |
| `D_behalf` | `Behalf` | HAProxy 为客户端的请求向 nginx 发出请求 | `deeds_behalf` |
| `DH_got`、`DH_used` | `Got … false`、`Used` | 四个读方手上读到一半的消息 | `deeds_halfway`、`deeds_all_read` |

反过来，冻结定义的 10 种行为中，有两种没有对应的构造子，另有一种结局没有登记：

| 行为 | 原因 | 性质 |
| --- | --- | --- |
| `Made_unasked` | 每个写出的响应都有所回答的请求（`deeds_octet`） | 已证明域内没有 |
| `Own_ask` | HAProxy 发出的每个请求都是为客户端的请求（`deeds_behalf`） | 已证明域内没有 |
| `Then_ … Leaves`（离开 HTTP） | 域内没有 `CONNECT` 与协议升级 | 域的限制 |

<a id="iv1014"></a>
## IV1014：条件与边界汇总

**执行域**：`DeltaFlowJoint.SDom`，全部条件见 [IV1001](iv-xiii-a.md#domain)，本阶段没有修改。要点是：HTTP/1.1，一条客户端连接与一条到 nginx 的连接；客户端发送合法的定长请求；两个程序都没有拒绝当前请求；响应长度已知或为 1xx；HAProxy 不自己生成响应；没有 `Connection: close`、缓存、重试与连接池。

**可信前提**：与 IV-X 相同，见 [IV1001](iv-xiii-a.md#premises) 与 [IV922](iv-x-final.md#iv922)，本阶段没有新增。它们是解析函数、nginx 被调函数与环境的合同。没有一条假设消息边界一致、响应归属正确、转发对应正确或消费都有来源。

**空真或域限制带来的结论**：

| 内容 | 状态 |
| --- | --- |
| `k_stray`（不带单位的核心） | 空真：域内没有无请求的响应。加入单位后不是空真：没有写出的字节不得被消费 |
| `k_out` | 空真：双方都没有离开 HTTP |
| `k_cross` 中关于 `Stray`、`Own` 的两半 | 空真 |
| `b_unasked`、`b_own` | 空真 |
| `DA_none`、`DA_own`、`DA_passed_none` 三种失步 | 因没有相应行为而不出现 |

用户已接受以上处理。扩大执行域时，这些条款必须重新证明。

**没有覆盖的行为**：

| 行为 | 说明 |
| --- | --- |
| 域外的执行 | 没有结论：畸形、被拒绝或含义有歧义的请求，分块消息，由关闭定界的响应，HAProxy 自己的响应，`Connection: close`，多条连接 |
| 请求读到一半时预定的终点 | 不是冻结定义中的行为，生效时检验（[IV1012](#iv1012)） |
| 缓冲区中没有检查过的字节 | 不是消费；已证明有来源 |
| 客户端已开始、但没有发出字节的请求 | 没有字节可以被误读；见 [IV998](iv-xii-f.md#iv998) |
| 客户端或 HAProxy 在请求没写完时关闭发送方向 | 模型没有这样的步骤，也没有相应的事实，不在已建模行为之内；见 [IV-O442](iv-pair-reuse.md#r5) |
| 观察到对端关闭 | 事实中有（`FSaw`、`FStop`），冻结定义没有单独的行为；它的后果通过 `Cut` 与是否登记 `Got … true` 检验 |
| 缓存投毒、访问控制等 | 不在 SD 2.0 失步的含义内 |

**见证的范围**：nginx 的部分读取与 HAProxy 正在转发的响应有具体见证（`early_deeds`、`stream_deeds`）。其余三类部分读取（HAProxy 读请求、HAProxy 读响应头部、客户端读响应）只有一般定理，没有具体见证。因此还没有分别证明这三种状态在执行域内确实能够出现，不能排除相应分支局部空真的可能（IV-F26）。

<a id="iv1015"></a>
## IV1015：冻结的安全定理

第一条实现组合的 SD 2.0 安全定理：

```coq
Theorem haproxy_nginx_sd2_no_desync h M :
  SDom h M -> ~ TRUnits.Desync_u (IV_deeds h M) (IV_took h M) (IV_unsent h M).
```

| 项目 | 冻结的内容 |
| --- | --- |
| 定理 | `DeltaNoDesync.haproxy_nginx_sd2_no_desync` |
| 实现 | HAProxy 3.5.0 与 nginx 1.31.10 的函数模型 |
| 失步的定义 | `TRUnits.Desync_u`，SD 2.0 冻结提交 `4f51503e525283cc3dfd6dd337d8fc85eee083ea` |
| 行为集合 | `IV_deeds`、`IV_took`、`IV_unsent`，含部分读取 |
| 执行域 | `DeltaFlowJoint.SDom` |
| 证明路线 | `TRHistMade.five_enough_u`；不使用 `TRSecure.Secure_b`、`nine_facts` 与 IV-X 的安全判定 |
| 公理 | 没有（`Closed under the global context`） |

冻结后，修改上表任何一项都需要新的编号与说明；只补充定理或见证不影响冻结。

**验收对照。**

| 要求 | 结果 |
| --- | --- |
| IV-F24：下游、上游与请求位置绑定到编号，相同内容的响应分别对应 | 完成，[IV1011](#iv1011) |
| IV-F24：由实现状态推出正在转发的响应的登记，并区分三种情形 | 完成，[IV1011](#iv1011) |
| IV-F25：逐项回答部分读取，区分三个性质，说明提前最终响应 | 完成，[IV1012](#iv1012) |
| 不修改执行域，不增加安全前提 | 满足 |

### 用户裁决（2026-12-30）

审阅提交 `7b2952cb`。**升为 A，IV-XIII 正式闭合。** 用户没有在本地重跑 Rocq，依据是两次成功的构建。

| 项目 | 裁决 |
| --- | --- |
| 里程碑 | HAProxy + nginx 在冻结的执行域内达到 M1 |
| IV-F24 响应转发的实例绑定 | 关闭：`deeds_passed`、`passed_only`、`passed_apart`、`deeds_passed_on`、`way_waiting` 都通过 |
| IV-F25 部分读取的覆盖 | 关闭：`iv_sourced`、`halfway_agrees`、`deeds_all_read` 通过；总定理使用扩大后的 `Said_h`、`Did_h`、`Took_h`、`Unsent_h` |
| 冻结的定理 | `DeltaNoDesync.haproxy_nginx_sd2_no_desync` |
| IV-O440 | 安全方向正式关闭。`nine_facts` 的双向等价继续暂缓 |

**批准使用的对外表述：**

> 在明确规定的 HTTP/1.1 执行域及可信前提下，HAProxy 3.5.0 与 nginx 1.31.10 的组合函数模型，对任意有限的域内执行历史，均不存在 SD 2.0 所定义的 HTTP Desync。该结论覆盖未完成执行、部分读取、流式响应转发、提前最终响应及连接复用等已建模行为。

**仍然不能宣称**默认配置的真实部署不存在请求走私。畸形请求、分块消息、代理自产响应等行为尚未覆盖，模型与源码的对应也仍包含未经机器证明的合同。

| 里程碑 | 状态 |
| --- | --- |
| M1 限定域函数模型安全 | 正式完成 |
| M2 指定版本与配置的实现安全 | 部分基础 |
| M3 实际程序端到端安全 | 未完成 |

**部分读取的证据：**

| 部分读取 | 一般定理 | 具体见证 |
| --- | --- | --- |
| HAProxy 读请求 | 有 | 无 |
| nginx 读请求 | 有 | `early_deeds` |
| HAProxy 读响应头部 | 有 | 无 |
| 客户端读响应 | 有 | 无 |

HAProxy 正在转发的响应另有见证 `stream_deeds`。

**登记的改进，不阻塞冻结，可随以后的维护完成：**

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| IV-F26 | 补齐其余三类部分读取的非空可达见证 | 开放 |
| IV-F27 | 澄清客户端部分读取采用保守覆盖的方式 | 已写入 [IV1012](#iv1012) |

下一阶段 IV-XIV 扩大 HAProxy + nginx 的执行域（用户 2026-12-30 调整），IV-XIII 的定理作为基线保持冻结。
