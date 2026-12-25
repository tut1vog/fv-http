# IV-VII-D：HS 请求安全性质迁移到 HAProxy（IV331–IV350）

[IV-VII-C](iv-vii-c.md) 给出 HAProxy 一条连接对应的 HF 服务器运行。本轮把 HS 的请求边界安全性质迁移到这条连接上，结论写在由实现构造的观察上，请求数任意有限。

**得到两层结论。**

```text
第一层，经过 HF：HapSafe.hap_safe
  ExeM(e) ∧ HeadReads ∧ HeadFlags
  ∧ Wrote more                     q1, …, qn 与其后的 more 以 e 收到的字节开头
  ∧ Client(k, arrived e)           客户端的运行写出了这些字节
  ∧ TextsOf us (c_sent k)          us 是客户端已开始的各个请求的文本
  ∧ xs us = c_out k ++ c_left k    这些文本合起来就是已写出的与待写出的字节
  ∧ (HAProxy 见到 FIN ⟹ Ended k (arrived e))
    ⟹ ∃ h, JRun(k, h) ∧ conn_obs k h = hap_obs us e ∧ ¬ ChainSmuggling(hap_obs us e, 0)

第二层，不经过 HF：HapSafe.hap_safe_direct
  Exe(e) ∧ HeadReads ∧ Wrote us    给定写方划分 ser q1, …, ser qn, us
    ⟹ ¬ ChainSmuggling(hap_obs (ser q1, …, ser qn, us) e, 0)
```

上面省略了两层共有的前提：`IncOk`、`QuietOk`、`InitOk`、缓冲区大小、请求满足 `Plain`、最后一个请求已完成。第一层对 `us` 的两个条件不能省：只有 `Client` 时，`us` 与客户端没有关系，不能得出关于任意 `us` 的结论（IV-F100）。

第二层**不需要** `ConnM`、`HeadFlags`、IV-O300-2、HF 或客户端。所以在当前执行域中，连接模式的证据可以从请求边界安全证明中移除（[IV348](#iv348)）。

**适用范围。** 与 IV-VII-C 相同：客户端与 HAProxy 前端之间的一跳，请求方向，一条连接，SD 1.0；给定的执行中每个请求都已完成；没有 CONNECT、Transfer-Encoding 与就地改写。

## 验收问题

1. **消除了哪些尚未证明的假设？**
   - 没有剩余输入时，合法客户端不是前提，而是构造出来的（`HapSafe.hap_safe_texts`）。
   - 有剩余输入时，如果剩余部分是后续请求的开头，客户端运行也由定理给出；前提只剩文本上的条件：后续请求都满足 `ser_ok`，最后一个完成的请求没有说 `close`，后续请求除最后一个外也没有说 `close`。
   - 直接证明去掉了连接模式的全部前提。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV350](#iv350)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 接收方按 RFC 9112 §6 与 §9.3 确定的请求边界读取：HAProxy 完成的每个请求，都恰好从客户端某一个请求的第一个字节开始，读取范围不超出这个请求，并且没有两个请求从同一处开始。`¬ ChainSmuggling` 是这一性质在 SD 1.0 中的形式。

<a id="iv331"></a>
## IV331–IV333：可复用的接口

`implementations/lifecycle/ConnSafe.v` 不提任何实现。`NgxTwoSafe.v` 中不依赖 nginx 的部分移入此处，IV-VI-F 引用的定理名称与陈述不变，改由这里的一般版本推出。

**nginx 的回归核对（IV-F102）。** 逐字比较提取前后（main `007cab3` 与本轮）的陈述：

| 对象 | 结果 |
| --- | --- |
| `ngx_two_safe`、`ngx_two_safe_drained`、`ngx_two_safe_direct`、`accepted_written` | 陈述相同 |
| 同一节的 22 行变量与前提 | 相同 |
| `joint`、`close_no_more`、`client_two_run`、`readers_at`、`readers_same`、`writers_same` 等其余被引用的定理 | 陈述相同 |
| 移动的定义 `Client`、`writers`、`TextsOf` | 定义相同，只改变所在文件 |
| 见证 `SafeWit.two_safe`、`ahead_safe`、`dev_safe` | 陈述与证明未改，重新检查通过 |

FIN 的扩展只在 `ConnSafe.joint` 中。`NgxTwoSafe.joint` 仍要求服务器没有见到 FIN，是一般版本的特例，所以 nginx 的结论没有被削弱，也没有因此扩大。

| 定义或定理 | 内容 |
| --- | --- |
| `Client c k x` | HF 客户端的一次运行：没有收到响应，没有见到服务器的 FIN，写出的内容以 `x` 开头 |
| `joint` | 客户端与服务器的运行合成一条 `JRun` |
| `close_no_more` | 说了 `close` 的客户端，不会在该请求之后再写；它之前可以有任意多个请求 |

**FIN 条件（PR 681）。** IV-VI-F 的 `joint` 要求服务器没有见到 FIN。这里的版本更宽：服务器可以见到 FIN，条件是客户端已经结束发送，并且写出的字节全部到达（`Ended`）。这正是 `HFConn.FinFrom` 的要求。

<a id="iv334"></a>
## IV334–IV338：客户端的运行

`client_run` 构造写出 `q1, …, qm` 与下一个请求前若干字节的客户端。只有前 `m` 个请求不能说 `close`。

`client_covers` 是一般结论：任何非空字节串，只要是一串这样的请求文本的开头，就有客户端**恰好**写出它。证明是找到切分点落在哪个请求中。

| 情形 | 客户端 | 条件 |
| --- | --- | --- |
| 没有剩余输入（IV337） | 由定理给出 | 不需要额外条件；前面各请求没有说 `close` 由 IV320 推出 |
| 剩余输入是后续请求的开头（IV338） | 由定理给出 | 后续请求都满足 `ser_ok`；最后一个完成的请求与中间各请求没有说 `close` |
| 剩余输入非空，最后一个完成的请求说了 `close` | **不存在**（`no_client`） | 对应 [IV-VII-C 的三请求见证](iv-vii-c.md#iv328) |
| 其他剩余输入 | 是前提（`hap_safe`） | 给定的客户端运行 |

前两行合为 `hap_safe_texts`，它同时处理见到与没有见到 FIN 的情形。

<a id="iv339"></a>
## IV339–IV341：由实现状态构造的观察

`HapSafe.exec` 把一条连接写成数据：每个流开始时的状态、调用者步骤、分离时的状态、等待期间到达的字节。`Log` 是它的有效性。`log_conn` 与 `conn_log` 证明它就是 `HapMany.Conn`，没有增加条件；`log_connm`、`connm_log` 对 `ConnM` 证明同样的结论。

读方的区间只由计数得到：

```text
起点 = 流开始时已收到的字节数 − 当时缓冲区的长度
终点 = 流结束时已收到的字节数 − 剩余的长度
```

定义不提 HTTP、客户端的请求、HF 或安全性质。只有完成的请求（`DBlk`）才是读方。写方是客户端依次开始的各个文本所在的区间。

**“写方”包含尚未完整写出的请求（IV-F101，与 nginx 的 IV-F87 一致）。** 观察中每个客户端已开始的文本都有一个写方，最后一个可能只写出了一部分。被 HAProxy 完成的每个请求则另有证明：它已完整写出（`Written`，见 IV345）。

这个观察确实可以失败：`HapSafeWit.obs_can_fail` 给出一个形式相同、但第二个流早一个字节开始的观察，它有链式走私。该状态是直接写出的，不是执行到达的。

<a id="iv342"></a>
## IV342–IV346：对应与迁移

1. `reads_at`：各读方恰好位于 `ser q1, …, ser qn` 的位置；收到的字节等于这些文本加剩余字节。
2. `ConnSafe.obs_same`：HS 的 `conn_obs` 由同样的位置构成。`HSJoint` 的切分点由规范自己的读取器在客户端写出的字节上计算，所以这一步是两种独立计算的相等。
3. `hap_safe`：两个观察相等，由 `HSJoint.hs_conn_no` 得到没有链式走私。
4. **完整写出（IV345）**：每个被 HAProxy 完成的请求都满足 `HSJoint.Written`，客户端写出的内容以 `ser q1 … ser qn` 开头；只含完整写出的请求的观察 `conn_obs_out` 同样安全（`hs_conn_out_no`）。

<a id="iv347"></a>
## IV347：不经过 HF 的直接证明

`hap_safe_direct` 由 `reads_at` 与 `ConnSafe.places_safe` 得到。后者只是关于区间的事实：读方就是前 `n` 个写方的区间，因此各有来源且互不重复。

它要求**给定写方的划分**。它不是关于任意输入的结论，也不排除另一个客户端对同样的字节有不同的划分；经过 HF 的版本则从客户端的运行得到划分。

<a id="iv348"></a>
## IV348：直接证明需要哪些前提

| 前提 | HF 路线 | 直接路线 |
| --- | --- | --- |
| `HeadReads`（头部读法） | 需要 | 需要 |
| `IncOk`、`QuietOk`、`InitOk` | 需要 | 需要 |
| 分离与新建流的函数模型（IV-O300-1） | 需要 | 需要：下一个流从剩余字节开始 |
| `HeadFlags`（连接标志） | 需要 | **不需要** |
| `ConnM`、连接模式的函数模型（IV-O300-2） | 需要 | **不需要**，`Conn` 足够 |
| H8k1 在 IV-VII-C 加强的部分（IV-F98） | 需要 | 上层定理**不需要**；证据来自旧版证明，见下 |
| 合法客户端 | 需要，或由文本条件构造 | 不需要 |
| 写方划分 | 由客户端的运行得到 | 给定 |

**旧版 H8k1 的证据层次（IV-F99）。** 需要区分三件事：

1. 上层定理 `hap_safe_direct` 只要求 `HeadReads`，不要求 `HeadFlags`。
2. 旧版合同足以在标签机上推出 `HeadReads`，证据是 PR 682 的冻结版本：合并提交 [`12100f5`](https://github.com/tut1vog/fv-http/blob/12100f5/implementations/haproxy/h1/bridge/HeadMain.v) 中的 `HeadMain.mach_reads` 与 `HeadInc.mach_inc_reads`，其中的 `CcRead` 不含两个连接标志。它的完整构建与假设检查见 [IV-F93 的核对](iv-vii-a.md)。
3. **当前版本**的 `mach_reads` 与 `mach_inc_reads` 使用加强后的 `CcRead`。所以引用当前标签机证明时，得到的是以加强合同为前提的 `HeadReads`；若要声明“只需旧合同”，应引用第 2 点的版本。

本轮没有为此拆分标签机证明。

这些前提确实有区别，不只是证明中没有用到。`HapSafeWit.mode_free` 给出一条连接：第一个请求说了 `close`，但流的保留标志仍为真，于是连接继续读取第二个请求。对它：

- `Conn` 成立；
- 无论怎样选择模式更新，`ConnM` 都**不成立**；
- 没有任何 HF 服务器会取走这两个请求；
- 它的观察没有链式走私。

由此得到两个结论：

1. **`Conn` 推出 `ConnM` 是假的。** IV-F94 把它记为“没有证明”，现在有反例。所以 IV-VII-C 在 `ConnM` 上陈述是必要的。
2. 违反持久连接义务，与请求边界错位，在这个模型中是两件事。

这条连接是调用者语义允许的，**不表示 HAProxy 会这样做**：真实的保留标志是否等于各次更新的结果，正是 IV-O300-2 的内容。

<a id="iv349"></a>
## IV349：见证

| 见证 | 内容 |
| --- | --- |
| `HapSafeWit.closed_safe` | 三个请求，最后一个说了 `close`；含预读与等待期间到达的字节；没有剩余输入；HAProxy 见到客户端的 FIN。客户端由定理给出 |
| `HapSafeWit.ahead_safe` | 两个完成的请求，缓冲区中还有第三个请求的 4 个字节；客户端恰好写出这些字节，并已开始第三个请求 |
| `HapSafeWit.mode_free` | 直接路线适用而 HF 路线不适用的连接 |
| `HapSafeWit.obs_can_fail` | 观察可以失败 |

前两个满足 IV-F97 要求的客户端覆盖条件。它们都是模型中的计算，没有在真实软件上运行。

<a id="iv350"></a>
## IV350：与 nginx 汇总，以及可信前提

| 项目 | nginx（IV-VI） | HAProxy（IV-VII） |
| --- | --- | --- |
| 已证的请求数 | 恰好两个 | 任意正有限个 |
| 经过 HF 的安全性质 | `ngx_two_safe`，另需 `ReqPersists false q1` | `hap_safe`，持久条件是结论 |
| 没有剩余输入 | 客户端由定理给出 | 相同 |
| 有剩余输入 | 客户端是前提 | 剩余部分是后续请求的开头时由定理给出；其他情形是前提 |
| 见到客户端的 FIN | 未覆盖 | 覆盖 |
| 直接的边界安全 | `ngx_two_safe_direct`，不需要 `ReqPersists` | `hap_safe_direct`，不需要连接模式 |
| 不符合持久连接义务而边界安全 | `SafeWit.dev_safe`：nginx 函数模型中的执行 | `mode_free`：调用者语义允许，但违反 IV-O300-2 |
| 正文 | 无正文，或定长正文已在缓冲区中 | 定长正文，可以分多次到达 |
| 服务器角色 | 非代理 | HTTP/1.1 下任意角色 |

两个实现各自得到同样的对照：请求边界安全不依赖持久连接义务的证据。两者的执行域与可信前提不同，这张表不是对两个软件安全性的比较。

**HAProxy 一侧剩余的可信前提：**

| 前提 | 直接路线 | HF 路线 |
| --- | --- | --- |
| `CcRead`（H8k1）、`PostRead`（H8f）：没有证明的函数合同 | 旧版（证据为 `12100f5`，见 [IV348](#iv348)） | 加强后的版本 |
| IV-O300-1：分离与新建流的函数模型 | 需要 | 需要 |
| IV-O300-2：连接模式的函数模型 | — | 需要 |
| H8k4、H8k5，`At` 与真实内存相符：读源码 | 需要 | 需要 |
| 标签机的定理代入上层定理：跨构建对接 | 需要 | 需要 |
| 缓冲区不超过 `2^31 - 1` 字节；字节按次序到达 | 需要 | 需要 |

本轮没有新增 C 证明，没有新增可信义务，没有修改冻结的 1.0 定义。结论关于给定的调用者语义执行，不是关于任意 C 执行的定理。没有涉及响应、转发、后端连接、多连接与 SD-II。

**下一步。** 建议进入 IV-VII-FINAL：汇总并冻结 HAProxy 的结论与可信前提。随后评估 HAProxy 到 nginx 的组合；`HapMany.Holds` 给出 HAProxy 对每个请求保存的内容，组合缺少的是从它到转发决策、后端序列化与实际写出的对应。

**检查。** `scripts/check-iv-life.sh` 检查 365 条定理没有公理，`scripts/check-iv-hf.sh` 检查 81 条。

<a id="cite"></a>
## 引用清单

| 需要 | 引用 | 前提 |
| --- | --- | --- |
| 给定客户端运行的安全性质 | `HapSafe.hap_safe` | IV-VII-C 的前提，`Wrote more`，`Client c k (arrived e)`，`TextsOf us (c_sent k)`，`xs us = c_out k ++ c_left k`；见到 FIN 时另需 `Ended` |
| 客户端由文本构造的安全性质 | `HapSafe.hap_safe_texts` | IV-VII-C 的前提，`c_persist c = true`；后续文本来自满足 `ser_ok` 的请求；有剩余输入时的 `close` 条件 |
| 不经过 HF 的安全性质 | `HapSafe.hap_safe_direct` | `Exe`、`IncOk`、`QuietOk`、`InitOk`、`HeadReads`；给定写方划分 |
| HAProxy 的读取区间 | `HapSafe.reads_at` | 同上 |
| 执行记录与 `Conn`、`ConnM` 相同 | `HapSafe.log_conn`、`conn_log`、`log_connm`、`connm_log` | 无 |
| 说了 `close` 后没有客户端能覆盖剩余输入 | `HapSafe.no_client`、`ConnSafe.close_no_more` | `ser_ok` |
| 恰好写出给定字节的客户端 | `ConnSafe.client_covers` | `c_persist c = true`；除最后一个外没有说 `close` |
| 两端运行合成一条连接运行，允许 FIN | `ConnSafe.joint` | 任意 HF 客户端与服务器运行 |
| HS 的观察等于给定位置的观察 | `ConnSafe.obs_same` | 客户端的文本，服务器的记录 |
| 任意位置的持久条件必要性 | `ConnSafe.persist_needed` | 任意 HF 服务器运行 |
| 前提可以同时成立；路线的区别 | `HapSafeWit.closed_safe`、`ahead_safe`、`mode_free` | 函数模型 |
