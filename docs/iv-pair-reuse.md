# 任意一对实现的安全定理与复用清单（IV-R1–IV-R6）

> **状态：留存。没有关于 nginx + nginx 的安全结论。** 这份材料写于 IV-XIII 闭合之后，当时的下一目标是 nginx + nginx。用户于 2026-12-30 调整了优先级：IV-XIV 改为扩大 HAProxy + nginx 的执行域；nginx + nginx 的差分建模由 DELTA 独立推进，安全证明排在其后。
>
> **现在仍然有用的部分。** 两条与实现无关的定理（[IV-R2](#r2)、[IV-R6](#r6)），以及对通用部分的三项限制（[IV-R5](#r5)）。它们同样用于扩大 HAProxy + nginx 的执行域。
>
> **编号。** 本文件原用 IV1016–IV1021，这些编号已分配给 IV-XIV-A 的覆盖审计，所以改为 IV-R1–IV-R6。

<a id="r1"></a>
## IV-R1：目标与分工

nginx 作代理，nginx 作源站。以下是调整之前的分工，留存备查。

| 支线 | 负责 |
| --- | --- |
| DELTA-II | 补齐 nginx 前端代理的差分语义、生命周期与双 nginx 通信见证 |
| IV | 验证模型对应、行为提取的完整性，证明组合的 SD 2.0 安全性质 |

IV 不重复建设代理模型。沿用 IV-XIII 的规则：执行域不为取得结果而修改；安全性质不作前提；行为集合的完整性独立证明；`Took` 取自读方自己的消费，`Unsent` 取自写方自己的输出。

<a id="r2"></a>
## IV-R2：与实现无关的安全定理

```coq
Theorem no_desync_any F M Pt :
  Laid F M -> (* 部分读取的请求 *) … -> (* 部分读取的响应 *) … ->
  ~ TRUnits.Desync_u (Did_h F Pt) (Took_h F Pt) (Unsent_h F Pt).
```

`DeltaReuse.no_desync_any` 对任意事实 `F` 与任意部分读取 `Pt` 成立。换一对实现时，安全部分只需要证明三个前提：

| 前提 | 含义 |
| --- | --- |
| `DeltaLaid.Laid` | 事实在线上有次序：18 个条款，见 [IV-R3](#r3) |
| 部分读取的请求 | 写方在同一起点、为同一交换写了请求，且至少写出了这么多 |
| 部分读取的响应 | 同上，响应可以已生成完，也可以正在转发 |

依赖检查用 `Print All Dependencies`：它没有用到 HAProxy、nginx 或 IV-X 的任何常量，也没有公理。`scripts/check-iv-xi.sh` 固定了这一检查。

**它没有说的。** 事实是否忠实于程序、行为有没有遗漏，不在这条定理里。给一个空的 `F`，定理照样成立。所以每个实例都必须另外证明提取的完整性，不能只引用这条定理就说实现安全。

<a id="r3"></a>
## IV-R3：复用清单

### 按证明的部分

| 部分 | 文件 | 对 nginx + nginx |
| --- | --- | --- |
| SD 2.0 的定义与 `five_enough_u` | `theories/TR*.v` | 直接使用 |
| 事实的词汇 | `DeltaFact.ifact`、`DeltaFact.going` | 直接使用；一条上游连接时够用，限制见 [IV-R5](#r5) |
| 事实到行为的映射 | `DeltaFactTR.Said`、`Did`，`DeltaHalf` 的扩展 | 直接使用 |
| 五项核心、行为有依据、消费有来源、总结论 | `DeltaCore`、`DeltaHalf`、`DeltaReuse` | 直接使用 |
| nginx 源站读取请求 | `NgxSpans`、`NgxPlace` 等，经 `NgxReadsAs` | 直接使用；DELTA-II-A 已接入 |
| nginx 代理读取客户端请求 | 同上，经 `PxReads.px_reads_as` | 实例化后使用：代理的下游一侧与源站是同一段程序 |
| 部分读取的请求 | `NgxPartial.ngx_ip` | 实例化后使用，两个 nginx 各一次 |
| 参考客户端 | `RplyPlus`、`HccClient` | 需要改接：读取规则可以沿用，输入要换成 nginx 代理写出的字节 |
| 从状态读出事实、没有遗漏 | `DeltaSeen`、`DeltaOwn`、`DeltaPartial`、`DeltaPlaces`、`DeltaNoDesync` 的 `deeds_*` | 陈述的形式沿用，证明重做 |
| 与 HF-X 的联合执行 | `DeltaFlowJoint`、`DeltaGrow` 等 | 预计不需要：IV-XIII 由它得到 `Laid`，这里打算由双向一致性直接得到 |
| HAProxy 的流、指针、改写 | `HapPtr`、`RplyStream` 等 | 不使用 |

“预计”是计划，还没有证明。

### `Laid` 的 18 个条款在 nginx + nginx 中的来源

“已有”指 DELTA-II-A 或模型的定理已给出主要内容，还需要写成本条款的形式。前后两跳分别写。

| 条款 | 内容 | 后一跳（代理与源站） | 前一跳（客户端与代理） |
| --- | --- | --- | --- |
| `ld_ask`、`ld_first`、`ld_low`、`ld_out` | 请求依次相接 | 已有：`px_wire`、`px_request` | 由客户端的执行域给出 |
| `ld_took`、`ld_next` | 读完的请求与写出的同起点同终点 | 已有：`request_agree`、`origin_place` | IV 证明：由 `px_reads_as` 实例化 |
| `ld_rsp` | 响应依次相接 | 已有：`origin_text` | 已有：`px_text` |
| `ld_way`、`ld_ways` | 正在转发的响应与已完成的不冲突 | 不涉及 | IV 证明：由 `px_grows` 一类的单调性 |
| `ld_read` | 读完的响应与写出的同起点同终点 | 已有：`response_agree` | **缺**：代理写给客户端的响应内容（DELTA-O17） |
| `ld_framed` | 已定界、正在转发的上游响应没有越过末尾 | **缺**：读到一半的位置（DELTA-O18） | 不涉及 |
| `ld_fwd`、`ld_from`、`ld_from_way` | 转发关系唯一，响应回到同一请求 | 已有：`px_paired`、`px_inv`；限一条上游连接 | 同左 |
| `ld_stays` | 生成完的响应此后不变 | 已有：`origin_grows` | 已有：`px_grows` |
| `ld_come` | 收到的是已写出的前缀 | 已有：`RoleRun.nginx_nginx` | 客户端一侧由 IV 给出 |
| `ld_shut` | 关闭之后不再写 | IV 证明：由步骤直接得到 | 同左 |
| `ld_all` | 写出的每个字节属于一条消息 | 已有：`px_wire`、`origin_text` | 已有：`px_text`；请求由执行域给出 |

引用 `response_agree` 时，执行域是 `Sized` 与 `Reach`，比请求方向的 `Joined` 与 `Reach` 小（DELTA-F08）。总定理的执行域取两者的共同部分。

<a id="r4"></a>
## IV-R4：对代理执行接口的需求

编号 R 只在本文件使用。DELTA 线已答复：R1–R7 都列入 DELTA-II-B 的计划，下面的任务号是它给出的归属，**都还没有证明**。R3 只由它做源站一侧，代理的下游一侧由 IV 证明。它不打算改动 IV 引用的字段含义与定理陈述。

| 编号 | 需要的定理或状态 | 用在哪里 | 现状与对应任务 |
| --- | --- | --- | --- |
| R1 | 下游响应写完时，是严格文法下的一条完整响应，按所答请求的方法在末尾结束；没有写完时，是它的真前缀；起点、所答请求与总长生成后不变 | 前一跳的 `ld_read`，客户端的部分读取 | 没有；DELTA-O17，DELTA28 |
| R2 | 代理等待头部时，读取起点是源站下一个响应的起点，已收到的不超过它的末尾；转发正文时，已用到的位置在该响应内 | `ld_framed`，代理的部分读取 | `RespAgree.both_inv` 给出基础，没有整理成定理；DELTA-O18，DELTA27 |
| R3 | 当前请求从写方第 n 个请求的起点开始，已读位置不超过写方已写出的部分 | 部分读取的请求 | 没有陈述；DELTA-O18，DELTA27。代理的下游一侧可由 IV 证明 |
| R4 | 开始下一个上游请求时，前一个响应已全部写出并读完，途中没有多余字节 | 连接复用时的归属 | 没有单独的结论；DELTA26 |
| R5 | 上游连接在请求没写完时关闭：状态保留是哪个请求、写到哪里 | 提取的完整性 | 由 `u_att`、`u_wire`、`u_open` 看出；DELTA24、DELTA29 |
| R6 | 逻辑请求与尝试分开编号，每次尝试指明连接与客户端请求 | 重试的归属 | `NgxProxy.att` 的 `a_no` 指回请求；DELTA24。单个代理的定理对任意多条连接成立，两端一致的定理只看第一条连接（DELTA-O15） |
| R7 | 执行域对执行的前面一部分封闭；请求与响应两个方向的条件合成一个定义 | 总定理的执行域 | `reach_less` 给出前一半；DELTA-F08 |

R1 与 R2 决定能否开始总定理。R5 与 R6 在首轮可以由执行域排除，但必须写明排除了哪些步骤。

**不需要 DELTA 做的。** IV 直接读取状态，不要求 `Facts` 增加构造子。决定作出的时刻由 IV 从历史中取，即来源记录 `p_src` 首次出现该项的一步。到 SD 2.0 行为的映射由 IV 做。

<a id="r5"></a>
## IV-R5：发现的限制与下一步

清点时发现，与实现无关的一层带有 IV-XIII 执行域的痕迹：

| 编号 | 内容 | 影响 |
| --- | --- | --- |
| IV-O441 | 事实中只有两条连接 `Front` 与 `Back`，交换的编号也只为两条连接设计 | 重试或新建上游连接时，不能表示第二条上游连接。首轮限一条上游连接；要扩大时须推广 `conn` 与 `DeltaFactTR.who` |
| IV-O442（通用部分已解决，见 [IV-R6](#r6)） | 响应有“写方关闭时没有写完”（`D_cut`），请求没有对应的规则：没写完的请求始终登记为“尚未结束” | nginx 代理可以在请求没写完时关闭上游连接。不补这条规则，“读方把被放弃的请求当作完整”就不会被检查，属于覆盖缺口 |
| IV-O443 | `DeltaReuse` 的陈述与证明不使用实现，但它的文件加载了 HAProxy 的库，因为 `ifact` 与 `Laid` 定义在 `DeltaFact.v`、`DeltaLaid.v` 中 | 不影响定理。要让 nginx + nginx 不加载 HAProxy，须把这些定义移到独立的文件 |

**IV-O442 与已冻结的 IV-XIII。** IV-XIII 的模型没有“HAProxy 或客户端在请求没写完时关闭发送方向”的步骤，也没有记录它的状态，所以这种行为不在冻结定理的已建模行为之内。定理的陈述与证明不受影响；这一边界原先没有列出，现补入 [IV1014](iv-xiii-final.md#iv1014)。

<a id="r6"></a>
## IV-R6：写方放弃没写完的请求

`DeltaGiveUp.v` 在 `Said_h`、`Did_h` 之上各加一条规则，不修改冻结的定义。设 `Ab k c` 表示：时刻 `k`，连接 `c` 上发送请求的一方已关闭发送方向。

| 条件 | 登记 |
| --- | --- |
| 请求只写出一部分，并且写方已关闭 | `Put … Cut`，到最后写出的字节为止；对应的声明是 `Broken` |

唯一新增的前提是关闭之后不再写出字节（`Stop`）。这是程序行为，不涉及安全判定。

| 定理 | 结论 |
| --- | --- |
| `DeltaGiveUp.core_up`、`DeltaGiveUp.backed_up` | 加入规则之后，五项核心与行为有依据仍然成立 |
| `DeltaGiveUp.no_desync_up` | 加入规则之后仍没有 SD 2.0 失步，对任意一对实现成立 |
| `DeltaGiveUp.up_not_read` | 被放弃的请求没有被读方当作完整请求 |

nginx + nginx 应当引用 `no_desync_up`，而不是 `no_desync_any`。`Ab` 由代理的状态给出，即上游连接已关闭（`u_open = false`）；`Stop` 与“没有漏登记”都要在实例中证明。

### 恢复 nginx + nginx 时的工作

| 工作 | 依赖 DELTA |
| --- | --- |
| 把与实现无关的定义移到独立文件（IV-O443），冻结定理的名称与陈述不变 | 否 |
| 代理读取客户端请求的位置与部分读取 | 否，使用已合入的 `PxReads` |
| 后一跳的条款 | 部分已有；`ld_framed` 等 R2 |
| 前一跳的 `ld_read`、客户端读取 | 等 R1 |
| nginx + nginx 的行为提取、完整性与总定理 | 等以上各项 |
