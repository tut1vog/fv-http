# IV-XIV-D2-C1：客户端实际接收与连接生命周期（IV1085–IV1095）

**结果（待评审）。** 按 [D2-B2 的裁决](iv-xiv-d2b2.md#ruling)处理 IV-O460。在 HAProxy 3.5.0 与 nginx 1.31.10 的函数模型上：

1. **响应的四个位置分开了。** 代理生成、实际写出、客户端收到、客户端确认，各有自己的位置，连接的两端可以在任何时刻结束。它们与连续请求、随到随转发的响应、HAProxy 的拒绝在同一个执行模型中。这个执行域内没有 SD 2.0 失步，**对客户端没有任何要求**（`DeltaRecv.recv_no_desync`）。D2-B2 的执行是其中“全部立即送达”的一种，行为逐项相同（`DeltaRecvWide.each_embeds`、`DeltaRecvWide.each_same`）。
2. **客户端按自己的读法读取收到的字节**，它的解析器可以比严格语法宽松。它读到一部分的响应，恰好是 HAProxy 写出的某一条响应的一部分，并属于客户端自己数到的那个请求（`DeltaCliRead.cli_part`）。把这些部分读取登记为客户端的消费之后，仍然没有失步（`DeltaCliRead.cli_no_desync`）。这一条有两个关于客户端一侧的前提，见[下文](#premises)。
3. **响应中途停止有了可达见证**：第一条响应已完整送达，第二条生成 40 字节、写出 27 字节、到达 7 字节，然后停止（`DeltaRecvWit.stops_half_way`、`DeltaCliReadWit.reads_in_part`）。

**三项最重要的限制：**

- 第 2 条的一个前提是：HAProxy 自己生成的响应文本，对客户端的请求方法是一条合法的最终响应。模型只知道这些文本不为空，所以这是前提，不是结论（IV-O462）。
- 登记的只有客户端的**部分**读取。客户端读完整条响应这件事，没有登记为“完整读取”（IV-O464）。
- 响应仍只有带 `Content-Length` 的一种，分块响应属于 D2-C2。

请求方向的结论没有变化。IV-XIII、IV-XIV-B、D2-A、D2-B、D2-B2 的定理与冻结的 SD 2.0 没有改动。仍然不能宣称默认配置的真实部署不存在请求走私。

<a id="places"></a>
## IV1085、IV1086：四个位置（`DeltaRecv`）

`cend` 记录 HAProxy 与客户端之间的状态，旁边仍是 D2-B2 的执行，没有第二份程序步骤。

| 内容 | 模型 | 约束 |
| --- | --- | --- |
| 生成 | `fx_out`：HAProxy 已经形成的响应字节 | 来自 D2-B2 的步骤 |
| 实际写出 | `e_sent`，步骤 `EvSend` | 不超过已生成的；关闭之后不再写出 |
| 客户端收到 | `e_got`，步骤 `EvCome` | 不超过已写出的；客户端离开之后不再收到 |
| 客户端确认 | `e_ack`，步骤 `EvAck` | 不超过已收到的 |
| HAProxy 关闭连接 | `e_shut`，步骤 `EvShut` | 程序已停止生成之后才可以。没有写出的部分可以永远不写出 |
| 客户端离开 | `e_gone`，步骤 `EvGone` | 任何时刻。之后客户端不再写请求，已在途中的程序步骤照常进行 |

停止生成（`FStop`）、停止写出（`EvShut`）与客户端停止接收（`EvGone`）是三个不同的步骤，没有合并。客户端决定写什么时，只能依据**已收到的**字节，不再依据 HAProxy 生成的字节（`jpart`）。

事实中的变化只有客户端方向的三项：写出的字节、到达的字节与关闭的时刻，由 `cut_to` 改为实际位置。`Put` 的末尾因此是**实际写出**的末尾，而不是生成的末尾。

| 结论 | 定理 |
| --- | --- |
| 四个位置的次序在每一步保持，位置只增不减 | `ends_ok`、`ends_on`、`rw_ends` |
| 事实满足 `Laid_g` | `r_laid` |
| 没有 SD 2.0 失步，对客户端没有要求 | `recv_no_desync` |
| 全部立即送达时，就是 D2-B2 的执行，事实、行为、消费与缺少来源的字节相同 | `recv_embeds`、`recv_facts`、`recv_deeds`、`recv_took`、`recv_unsent` |

**请求方向。** 这里的每个状态仍包含一个 D2-B2 的可达状态，客户端可以写任何字节（`rw_run`）。所以 `lg_took`、`lg_next`、nginx 读完的第 $n$ 个请求就是 HAProxy 写出的第 $n$ 个，以及分块正文内部的位置，都直接适用，不需要重新证明。

确认的位置目前只保持次序。没有别的结论依赖它：HAProxy 的模型不因确认而改变行为。

<a id="reads"></a>
## IV1088–IV1093：客户端自己的读取

客户端看不到 HAProxy 的编号与位置。它只有收到的字节、自己发过的请求方法 `ms`，以及自己的解析器 `rp`。`rp` 可以是 `Response` 中的任何 Profile。

| 步骤 | 内容 | 定理 |
| --- | --- | --- |
| 一条文本 | HAProxy 为 nginx 的一条响应写出的文本，不论后面接什么，按严格语法恰好是一条响应。方法是 nginx 当时读到的方法 | `DeltaCliText.text_strict`、`DeltaCliText.read_strict` |
| 每条文本 | 任意有限个请求，写给客户端的每条文本都是如此；临时响应都是 `100`；编号等于之前最终响应的条数，所以一个请求至多一条最终响应 | `DeltaCliRow.kept`、`DeltaCliRow.nos_run` |
| 方法 | nginx 读到的方法，就是 HAProxy 在这个位置写出的方法 | `DeltaCliRow.read_sent` |
| 正在传输的响应 | 把内容补到头部宣布的长度之后，同样是一条响应；已生成的是它的前段 | `DeltaCliSaid.told`、`DeltaCliSaid.row_front` |
| 客户端走到哪里 | 它站在某一条文本的开头，数出的请求与 HAProxy 相同；手里的部分属于这一条文本 | `DeltaCliWalk.walk_row`、`DeltaCliWalk.half_row` |
| 组合 | 客户端的部分读取登记为 `Got`（不完整）与逐字节的 `Used`，仍没有失步 | `DeltaCliRead.cli_part`、`DeltaCliRead.cli_no_desync` |

客户端的边界来自它自己的解析。它与 HAProxy 的边界相同是结论，不是前提。

**旧观察保持。** 登记的行为比 IV1086 多，多出的恰好是客户端的读取（`DeltaCliRead.cli_split`）：

$$\text{C\_deeds}=\text{R\_deeds}\cup\{\text{Got}(a,z,\text{不完整}),\ \text{Used}(x)\mid a\le x<z\}$$

其中 $a$、$z$ 是客户端的一次部分读取。

**与 `part_side` 的关系。** PR 1066 的裁决要求流式响应优先使用 `TRPart1.part_side`。它登记的是一条响应的前一部分：客户端得到字节 $a$ 至 $z$，不完整，并逐个使用。这里登记的内容与它相同，但使用的是 IV 沿用的 SD 2.0 行为定义，不是 `part_side` 这个定义本身：IV 的 SD 2.0 迁移尚未开始。`pledge1` 没有使用。

<a id="premises"></a>
### 两个前提

| 前提 | 含义 | 为什么需要 |
| --- | --- | --- |
| `DeltaCliSaid.Tells` | HAProxy 为请求 $i$ 发给 nginx 的消息，以客户端第 $i$ 个请求的方法开头 | 没有内容的响应由方法决定。客户端以为自己发的是 `HEAD`，而 HAProxy 读成 `GET`，两边的响应边界就不同。登记为 IV-O463 |
| `DeltaCliSaid.Own_ok` | HAProxy 自己生成的文本，对客户端的方法是一条严格合法的最终响应 | 模型中这些文本是任意非空字节。登记为 IV-O462 |

两者都不提到失步、来源或响应的边界是否一致。它们只需在历史的**最后一个状态**成立，之前的状态随之成立（`DeltaCliEnv.env_last`）。见证中两者都成立（`DeltaCliReadWit.last_env`）。

`Own_ok` 有一个值得复核的情形：HAProxy 用自己的错误响应回答 `HEAD` 请求。如果文本带有正文，客户端会把正文的字节当作下一条响应的开头。HAProxy 在这种情形写出什么，本阶段没有核对源码，也没有作出结论。

`DeltaRecv.recv_no_desync` 不需要这两个前提。

<a id="witness"></a>
## IV1087、IV1094：见证

客户端的第一个请求是分块的 `POST`，第二个是 `GET`。两条响应各 43 字节，客户端方向共 86 字节。

| 时刻 | 生成 | 写出 | 收到 | 确认 | 状态 |
| --- | --- | --- | --- | --- | --- |
| `Under_way` | 83 | 60 | 50 | 43 | 第一条响应完整送达；第二条到达 7 字节 |
| `Halted` | 83 | 60 | 50 | 43 | 客户端已离开；HAProxy 停止生成（`FStop`），连接还没有关闭。nginx 的响应已全部到达 HAProxy |
| `Closed` | 83 | 70 | 50 | 43 | 停止生成之后又写出 10 字节，然后关闭。13 字节从未写出，20 字节写出但没有到达 |

登记的行为：`Put` 在第一个时刻是 43–60、仍在进行，最后是 43–70、已截断；客户端读到 43–50，不完整。对**任何**解析器 `rp` 都是如此（`DeltaCliReadWit.half_there`）。没有失步。

D2-B2 的执行中，生成的字节都已写出（`DeltaRecvWit.all_at_once`），所以这条历史在它之外。这是函数模型上的运行，没有向真实程序发送数据。

<a id="iv1095"></a>
## IV1095：扩大后的执行域

记 $\mathcal E_4$ 为 D2-B2 的 `DeltaMixWide.Every`，$\mathcal R$ 为 `DeltaRecv.Rwide`，$\mathcal E_5=\mathcal E_2\cup\mathcal R$ 为 `DeltaRecvWide.Each`。

| 要求 | 定理 |
| --- | --- |
| $\mathcal E_4\subseteq\mathcal E_5$ | `each_embeds` |
| 有可达的历史，生成、写出与收到的位置不同，D2-B2 的连续请求域中没有 | `DeltaRecvWit.stops_half_way`、`DeltaRecvWit.all_at_once` |
| 原有历史上，行为、消费与缺少来源的字节逐项等价 | `each_same` |
| 安全性独立判断 | `each_no_desync` |

它仍是并集：D2-A 中以关闭连接为末尾的响应，没有放进连续请求。$\mathcal E_2$ 自己也允许客户端只收到一部分。这条历史也不在 $\mathcal E_2$ 中：那里的分块请求之后没有别的请求（`DeltaSeqWit.last_before`），而这条历史在分块请求之后还有一个请求。

## SD 2.1 的来源记录

本阶段的定理仍是 SD 2.0 的。为了减少以后的迁移，新增的事实都带有来源：

| SD 2.1 需要的记录 | 模型中的位置 |
| --- | --- |
| 响应从哪一次读取生成 | `wv_src`；正在传输的响应是 `n_rd` |
| HAProxy 自己的响应 | `wv_src` 为空，或 `TOwn` |
| 代理取用的上游字节 | `n_at`、`n_k` 与头部长度，已证明在 nginx 的同一条响应之内（`DeltaMixJoint.mix_ngx`） |
| 客户端实际使用的字节 | `Half` 的位置，来自客户端自己的解析 |

没有证明这些记录满足 SD 2.1 的 `Registers`，本阶段不作这个结论。

## 义务

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| IV-O460 | 客户端部分接收或丢失连接，与连续请求在同一个执行域中 | 已完成，建议关闭 |
| IV-O462（新） | HAProxy 自己生成的响应，对客户端的方法是一条严格合法的最终响应。须核对 `HEAD` 请求得到错误响应的情形 | 前提，未证明 |
| IV-O463（新） | HAProxy 发出的方法与客户端请求的方法相同。对严格语法的客户端，`DeltaClientRow.row_says` 已给出完成的请求的控制数据，两者还没有接起来 | 前提，未证明；与 IV-O459 一起处理 |
| IV-O464（新） | 客户端读完整条响应没有登记为完整读取。原因是响应已全部生成、但传输步骤还没有结束时，它在模型中仍是“正在传输” | 由 [D2-C2](iv-xiv-d2c2.md#whole) 处理，待评审 |

IV-O444、IV-O449、IV-O456、IV-O458、IV-O459、IV-O461 没有变化。以下条件沿用，仍是未完成的覆盖义务：响应方向的分块（D2-C2），HTTP/1.0（D3），以关闭连接为末尾的响应与连续请求的组合，`CONNECT`、`Upgrade`、absolute-form，一条客户端连接与一条上游连接，连接上总字节数的上限。

HAProxy 与 nginx 的步骤由阅读源码得到，C 代码确实如此执行仍是可信前提。写出、到达与确认的步骤是对传输层的抽象，不是从 TCP 实现得到的。全部定理没有公理。
