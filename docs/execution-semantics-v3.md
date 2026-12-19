# 执行语义 ES-III：部分写入、中止与连接关闭（ES21–ES30）

ES-II（`docs/execution-semantics-v2.md`）在每个有限异步执行上给出了全局轨迹与生命周期完整性，但第 2 跳只有完整写出：`SDTransJoint.bev` 把 `EAbort` 排除在外，请求的结局只有「写出」一种。ES-III 在同一个单连接、FIFO、无重试的模型里加入部分写入后中止、连接关闭与请求取消，并回答 ES28 提出的核心问题：SD 的边界定义和证明框架能否直接用于不完整的执行。

本阶段还收尾了 ES-II 评审留下的两处问题：轨迹的前缀稳定性（含 `h_cm` 从终态计算的影响），以及真实 H2/H3 前端上的未排空实例（ES22）。

SD v1.0、ES-I、ES-II 的定义与定理一处未改：`sd-freeze.py --check` 照旧通过，`ESBlocks`、`ESTrace`、`ESChainAsync`、`ESSync`、`ESWitness2` 及 ES-I 的文件没有改动。没有引入重试、连接复用迁移或第二条连接。

文件：
- `theories/ESPrefix.v`：ES22
- `theories/ESAbort.v`：ES23–ES27
- `theories/ESAbortChain.v`：ES28，以及 ES29 在链上的推论
- `theories/ESAbortTrace.v`：ES29
- `theories/ESWitness3.v`：ES30

检查：`scripts/check-es.sh`。它确认没有 `Admitted`、没有公理，`Print Assumptions` 全部闭合，并且本文引用的名字都存在。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| 前缀稳定性 | 执行延长时，已发出的事件、顺序和身份都不变。`h_cm` 从终态计算也一样：前端提交记录只增长，较早点用它自己的标签得到的轨迹，是较晚点用较晚标签得到的轨迹的前缀 | `ESPrefix.es_trace_prefix`、`ESPrefix.es_h2_prefix`、`ESPrefix.es_h3_prefix` |
| 真实前端的未排空实例 | 真实 nginx H2/H3 前端上有异步执行到达未排空状态：已写出 1 个请求，队列里还有 1 个，并且 `rt_ok` 成立 | `ESPrefix.es_h2_interleaved`、`ESPrefix.es_h3_interleaved` |
| 扩展模型 | 在 `AStep` 的五步上加两步：中止 `XA`（取队首，写出严格前缀后关闭）和取消 `XK`（关闭后丢弃队首并记为取消）。直接复用 `CompTrace.Step` 的 `EAbort` | `ESAbort.XStep`、`ESAbort.XRunH` |
| 守恒 | 请求级：已提交请求 = 已写出 ++ 已中止（0 或 1 个）++ 已取消 ++ 队列 ++ 未入队。字节级：线路上是已写出请求的完整字节，再加上已中止请求的一个严格前缀（如有）。两者分别证明 | `ESAbort.es_xinv`、`ESAbort.es_xconserve`、`ESAbort.es_xbytes` |
| 关闭后的队列 | 每个已提交请求恰处于五态之一；关闭后的清理只用入队和取消步，在 \|Q\| + 2\|U\| 步内终止 | `ESAbort.es_xstatus`、`ESAbort.es_cleanup` |
| 一致性 | 关闭后不再写出也不再中止，已写前缀和被中止请求固定不变；后端只收到完整写出的请求，从不收到被中止的那个 | `ESAbort.es_closed_frozen`、`ESAbort.es_x_received` |
| 保守扩展 | 每个异步执行都是扩展执行；未关闭的扩展执行就是异步执行，所以 ES-I/ES-II 的全部定理都适用。关闭状态不是任何同步执行的第 2 跳状态，FIFO 模拟止于关闭 | `ESAbort.es_x_embed`、`ESAbort.es_x_restrict`、`ESAbort.es_x_not_sync` |
| 边界安全（ES28） | 在每个扩展状态上，无论是否关闭、是否有部分写入：段定理 `SegConcl` 成立；H2/H3 链上 `ChainBoundary` 与 ¬`ChainSmuggling` 成立，前端历史和第 2 跳记录都取自这次执行。语句里没有新增前提 | `ESAbortChain.es_x_seg`、`ESAbortChain.es_h2_xboundary`、`ESAbortChain.es_h3_xboundary` |
| 显式终态（ES29） | 轨迹 `xtrace` 给每个请求一个终态事件：写出 `GFin 2 j`、中止 `GAbort 2 j`、取消 `GCancel 1 j`。终态事件存在当且仅当请求已结束，且说明是哪一种，至多一个。pending 请求有提交、无终态 | `ESAbortTrace.es_x_integrity`、`ESAbortChain.es_h2_xintegrity`、`ESAbortChain.es_h3_xintegrity` |
| 非空性（ES30） | 计数前端上的实例同时出现三种终态，以及「已关闭但队列未处理」的中间点；真实 H2/H3 前端上的实例是部分写入后中止的关闭状态，ES28 和 ES29 都在它上面成立 | `ESWitness3.es_witness3`、`ESWitness3.es_h2_xnonvacuous`、`ESWitness3.es_h3_xnonvacuous` |

## 1. ES21：中止与关闭语义的审计

`CompTrace` 里已有关闭事件，ES-I/ES-II 只是没有用它们。审计结果如下。

| 对象 | 现有语义 | ES-III 的用法 |
| --- | --- | --- |
| `EAbort w k`（`SAbort`） | 前提：`P w`、`s_fclosed = false`、`k < \|wbytes w\|`。效果：`s_tail := firstn k (wbytes w)`、`s_fclosed := true`。中间节点写出 `w` 的严格前缀后关闭自己这一侧。`k = 0` 表示一个字节都没写 | `ESAbort.XStep` 的 `XA` 原样使用 |
| `s_tail` | 线路是 `wire = carrier (s_fwd) ++ s_tail`。`s_tail` 是已写出但不完整的那段字节，不属于 `s_fwd`，后者只记完整写出 | 字节级守恒（ES24）区分 `s_fwd` 与 `s_tail` |
| `s_fclosed` | 中间节点停止写。`SWrite` 要求 `s_fclosed = false`，所以中止后这条连接不能再写 | 「中间节点停止写」这一关闭状态，等价于 `xa = Some r`（`ESAbort.XInv`） |
| `EBClose`、`s_bclosed` | 后端停止读。由 `SBClose`、`SReadRej` 或带关闭标志的 `SReadAcc` 置位。置位后 `SReadAcc` 不再发生，`s_got` 冻结 | 「后端停止读」这一关闭状态；`XB` 可在任意时刻发生，与前端关闭相互独立 |
| `s_dlv`、`s_pos` | 已投递字节数、后端已消费位置。`dlv` 之后是已写出未投递，`pos` 到 `dlv` 之间是已投递未消费 | 「已写出未消费」的数据；见 ES30 实例 |
| `CompTrace.Inv`、`trace_safe` | 对每个可达状态都成立，包括中止后的状态。`tail` 为空，或者 `fclosed` 成立且 `tail = firstn k (wbytes w)` | ES24 和 ES28 的字节级基础 |
| `SDTransJoint.bev` | 排除 `EWrite` 与 `EAbort`；ES-I/ES-II 的 `AB` 步只走后端事件 | 不改。中止另设 `XA` 步，使队列与被中止请求的身份绑定 |
| `SDMsg.Exec` | 覆盖 `Step` 的全部事件，包括 `EAbort` | ES28 的第 2 跳执行（`ESAbortChain.x_back`）直接用它 |
| `CompTrace.abort_reuse_breaks` | 反例：如果中止后还能继续写，一个忠实且稳定的读方会接受一个从未写出的请求 | ES28 的必要性依据（第 7 节） |

用户要求区分的五种关闭状态，在模型中的对应如下：

| 状态 | 模型中的表示 |
| --- | --- |
| 中间节点停止写 | `s_fclosed = true`，等价于 `xa = Some r`（被中止的请求） |
| 后端停止读 | `s_bclosed = true`，与前者独立 |
| 已写出但未消费 | 线路上 `s_pos` 之后的字节，包括被中止请求的严格前缀；`es_x_received` 说明它们不会成为后端提交 |
| 队列中未处理 | `xq`（已入队）以及 `skipn xn C`（已提交未入队） |
| 显式取消 | `xc`，只能在关闭后由 `XK` 产生 |

## 2. ES22：前缀稳定性

- `ESPrefix.es_trace_prefix`：设 `Pre hs a hs' a'`，即前一次执行的状态序列是后一次的前缀。那么 `atrace hs a` 是 `atrace hs' a'` 的前缀，`gtrace` 也一样。证明用到块序列的分解 `ESPrefix.blk_app`。
- `ESPrefix.arunh_prefix`：执行历史中的每一点本身都是一次执行，并且是 `Pre` 关系的前缀。
- 关于 `h_cm`/`cm`：H2/H3 定理的提交标签 `o = fun c => nth c (h_cm S) 0` 取自终态 `S`。`ESPrefix.gtrace_o_ext` 证明轨迹只依赖 `o` 在前端提交计数以下的取值。前端提交记录只增长，所以 `ESPrefix.es_h2_prefix` 与 `ESPrefix.es_h3_prefix` 成立：较早点用自己的标签得到的轨迹，是较晚点用较晚标签得到的轨迹的前缀。终态标签不会改写较早事件的身份。
- `ESPrefix.es_h2_interleaved`、`ESPrefix.es_h3_interleaved`：在 SD140 的真实 nginx H2/H3 前端上，异步执行到达一个状态：前端提交 2 个、写出 1 个、队列 1 个，未排空，`rt_ok` 成立。这补上了 ES-II 第 11 节列出的缺口。

## 3. ES23：扩展状态与迁移

`ESAbort.xst` 在 ES-I 的状态上加两个字段：`xa : option request`（被中止的请求）和 `xc : list request`（已取消的请求）。`ESAbort.XStep` 有七步：

- `XF`、`XC`、`XE`、`XD`、`XB`：ES-I 的 `AStep` 五步，`xa`、`xc` 不变；
- `XA`：取队首 `r`，第 2 跳走 `EAbort (fwd r) k`，置 `xa := Some r`。前提是 `xa = None`，并且 `SAbort` 的前提成立；
- `XK`：第 2 跳已关闭（`s_fclosed = true`）时，把队首移到 `xc`。

部分写入不当作没写：`XA` 之后，线路上真有 `firstn k (wbytes (fwd r))` 这些字节，并且可以被投递（ES30 的实例正是如此）。`k = 0` 是「一个字节都没写」的特例。中止后不能再写，这一点不是新加的约束，而是 `SWrite` 本来的前提。模型中没有重试：被中止或取消的请求不会再进入队列。

## 4. ES24：来源与守恒

- 请求级（`ESAbort.es_xinv`、`ESAbort.es_xconserve`）：记 `C` 为第 1 跳提交，有 `W ++ olist xa ++ xc ++ xq ++ skipn xn C = C`，并且 `s_fwd = map fwd W`。也就是说，每个已提交请求恰在一处：已写出、已中止、已取消、队列中、未入队。写出的内容就是它自己的 `fwd`。
- 字节级（`ESAbort.es_xbytes`）：未中止时 `wire = carrier (map fwd W)`；中止 `r` 时 `wire = carrier (map fwd W) ++ firstn k (wbytes (fwd r))`，其中 `k < |wbytes (fwd r)|`。

两者分开陈述：请求级守恒只看 `s_fwd`，说的是有多少请求完整写出；字节级守恒还要说明线路上多出的那段字节恰好是一个严格前缀，并且只属于被中止的那个请求。

不变式还包括：关闭当且仅当有请求被中止；关闭之前 `xc = []`。

## 5. ES25：关闭后的队列

`ESAbort.es_xstatus`：设 `w = |s_fwd|`、`na = |olist xa|`、`nc = |xc|`，则第 i 个已提交请求恰处于以下五个区间之一，并给出对应的内容：

1. `i < w`：已写出，`s_fwd` 的第 i 项是 `fwd r`；
2. `i = w` 且 `xa = Some r`：已中止，r 就是第 i 个提交；
3. `w + na ≤ i < w + na + nc`：已取消；
4. 再往后直到 `xn`：在队列中（未处理）；
5. `xn ≤ i`：已提交，未入队（未处理）。

「未处理」（区间 4、5）与「已取消」（区间 3）、「已中止」（区间 2）是不同的状态，不会混在一起。

## 6. ES26：一致性与终止

- `ESAbort.es_closed_frozen`、`ESAbort.closed_persist`：关闭之后的每一步都保持关闭；`s_fwd` 与 `xa` 不变；不会再出现写出或中止事件。
- `ESAbort.es_x_received`：后端已收到的请求与 `map view (s_fwd)` 构成 `prefix_by`，并且 `|got| ≤ |s_fwd|`。后端只收到完整写出的请求，被中止请求的前缀字节不会成为后端提交。这条用到第 2 跳读方合同（`faithful_tr`、`accept_stable`）。
- `ESAbort.es_cleanup`（终止）：从任一关闭状态出发，只用 `|Q| + 2(|C| - n)` 步入队与取消，就可以到达 `xq = []`、`xn = |C|` 的状态。在这个状态里，`xc` 是原来的 `xc ++ xq ++ skipn n C`，前端状态、第 2 跳状态和 `xa` 都不变。清理不需要丢弃任何 pending 请求，而是把它们逐个显式标记为取消。

## 7. ES27：保守扩展与 FIFO 模拟的范围

- `ESAbort.es_x_embed`：每个异步执行 `ARunH` 映射为一个扩展执行（`xa = None`、`xc = []`）。
- `ESAbort.es_x_restrict`：未关闭的扩展执行满足 `xa = None`、`xc = []`，并且就是一个 `ARunH`。所以在正常执行上，ES-I 的模拟 `es_sim`、ES-II 的 `AsyncIntegrity`、`es_h2_async`/`es_h3_async`（含 `ChainIntegrityFull`）全部原样适用。这就是保守扩展。
- `ESAbort.es_x_not_sync`：关闭状态不是任何同步 `KStep` 执行的第 2 跳状态，因为 `kinv` 给出 `s_fclosed = false`。所以 FIFO 模拟定理在关闭处止步；关闭之后的性质由 ES24–ES29 单独证明，不经过同步执行。

## 8. ES28：部分写入与关闭下的边界安全

ES28 回答的问题是：现有 SD 边界定义和证明框架能否直接用于不完整执行。结论是能，而且语句里不需要新前提。

- `ESAbortChain.x_front`：扩展执行中的前端步骤构成一次前端运行，历史为 `xfhist hs`。
- `ESAbortChain.x_back`：扩展执行中的第 2 跳步骤（含中止）构成一次 `SDMsg.Exec`，记录为 `xbhist hs`。
- `ESAbortChain.es_x_seg`：在每个扩展状态上（无论关闭与否），第 1 跳到第 2 跳的段满足 `SegConcl`：`TransSource`、`TransInj`、`HopSI`、`Exclusive`、`MidSafe`、`SemFull`。证明用 ES-I 的 `seg_prefix`，取 `k = |W|`；`W` 来自 ES24 的 `s_fwd = map fwd W`。
- `ESAbortChain.es_h2_xboundary`、`ESAbortChain.es_h3_xboundary`：在 H2/H3 链上，对每个扩展状态，前端历史取 `xfhist hs`，第 2 跳记录取 `rev (xbhist hs)`，都由这次执行决定。对第 1 跳的每个记录 `t1`，`ChainBoundary` 与 ¬`ChainSmuggling` 成立。

为什么框架能直接用：`h1hop` 的写出序列 `hw` 只由 `s_fwd` 构造。被中止请求的前缀字节在 `s_tail` 里，不算第 2 跳的写出。SD 的边界定义本来就把「写出」理解为完整写出，部分写入在线路上，但不进入写出序列。ES24 的请求级守恒保证 `s_fwd` 仍是提交序列的前缀映像，所以 ES-I 的段定理可以原样套用。

**前提清单**（全部列出，没有隐含前提）：

1. 与 ES-II 相同的前提（`ESChainAsync.es_h2_async` 的前提）：
   - 两跳读方合同：`faithful_tr`、`accept_stable`、`MsgFaithful`、无空写；
   - 链配置：`Hhost`、`Hpart`、`rt_ok`。
   - `NMono`、`Bd`、`X0`、`FInit` 由前端推出，不是额外前提。
2. 被中止的写出属于读方合同的类：`P3 (fwd r)`。它由 `SAbort` 的前提给出，在模型里，不出现在定理语句中。
3. 中止后不复用连接：`SWrite` 要求 `s_fclosed = false`，也在模型里。这条是**必要的**：`CompTrace.abort_reuse_breaks` 给出一个忠实、稳定的读方，只要前端在中止后继续写，它就会接受一个从未写出的请求，即发生走私。
4. 单连接、FIFO、无重试：由 `XStep` 的形状保证。

不保留的性质：`ChainIntegrityFull` 中的 `GlobalCoherence` 与 `CommitCover` 是对 ES-II 轨迹 `gtrace` 陈述的。关闭状态上它们没有在 `xtrace` 上重新证明（第 11 节）。在未关闭状态上，它们经 ES27 原样成立。

## 9. ES29：显式终态的生命周期完整性

`ESAbortTrace.xtrace` 沿用 ES-II 的分层计数块，层 3 改为「已结束」的请求数 `|s_fwd| + |olist xa| + |xc|`。层 3 的块 `(3, j)` 按 `ESAbortTrace.kind` 发出：

| 结局 | 事件 | 第 1 段局部投影 |
| --- | --- | --- |
| 写出 | `GStart 2 j j; GFin 2 j` | `BStart j j; BFin j` |
| 中止 | `GStart 2 j j; GAbort 2 j` | `BStart j j; BAbort j` |
| 取消 | `GCancel 1 j` | `ACancel j` |

`ESAbortTrace.kind_step`：请求一旦结束，它的结局就固定。所以前缀稳定性对 `xtrace` 同样成立（`ESAbortTrace.es_xtrace_prefix`）。

`ESAbortTrace.XIntegrity` 与 `ESAbortTrace.es_x_integrity`：在每个有限扩展执行上，

- 两段的 `LifeSafe` 成立；第 1 段的 `BReaderOK` 成立：每个后端提交都在它的 `BFin` 之后，并且没有对它的 `BAbort`，即被中止的请求永不被提交；
- `CommitOnce` 成立；
- 终态事件存在当且仅当请求已结束，并说明结局：`GFin 2 j` 当且仅当已写出，`GAbort 2 j` 当且仅当已中止，`GCancel 1 j` 当且仅当已取消；
- 每个请求至多一个终态事件（`ESAbortTrace.xterm_unique`，判据为 `ESAbortTrace.Terminal`）；
- pending 请求（`lvx 3 ≤ j < lvx 1`）有提交，没有终态。pending 请求不删除。

`ESAbortTrace.es_x_resolved`：关闭后经 ES26 的清理，每个已提交请求都恰有一个终态事件。

链上的推论 `ESAbortChain.es_h2_xintegrity`、`ESAbortChain.es_h3_xintegrity`：H2/H3 链上的扩展执行满足 `XIntegrity`，标签取前端自己的提交记录。所需的 `XBd` 由链安全推出，不是假设。

## 10. ES30：实例、依赖审计与回归

### 实例

`ESWitness3.es_witness3`：计数前端、nginx 的 `fwd_of`、RFC 后端，三个已提交请求 `[r1; r2; r1]`。执行为：三次提交、三次入队、完整写出请求 0、请求 1 只写 1 个字节后中止、投递线路上的全部字节、后端停止读。

- 在中间点 `a_ab`：
  - 线路是 `wbytes (fwd r1) ++ firstn 1 (wbytes (fwd r2))`。这一个字节非空，且 `1 < |wbytes (fwd r2)|`，所以确实是部分写入；
  - 两侧都已关闭；全部字节已投递，`s_got = []`，即已写出但未被消费；
  - 请求 2 仍在队列中：有提交，无终态（未处理）；
  - `XIntegrity` 成立，`GFin 2 0`、`GAbort 2 1` 在轨迹中。
- 一次取消之后到达 `a`：三个请求分别恰有 `GFin`、`GAbort`、`GCancel`，没有错配的终态；`a_ab` 的轨迹是 `a` 的轨迹的前缀。

`ESWitness3.es_h2_xnonvacuous`、`ESWitness3.es_h3_xnonvacuous`：在 SD140 的真实 nginx H2/H3 前端上，取 ES22 的交错执行，再对队列中的请求只写 1 个字节后中止。到达的状态已关闭、有部分写入、写出 1 个请求。在这个状态上，`es_h2_xboundary`/`es_h3_xboundary` 的结论（存在 `t1`，`ChainBoundary` 与 ¬`ChainSmuggling` 成立）、`XIntegrity`、`GFin 2 0` 与 `GAbort 2 1` 都成立。ES28 的边界定理因此不是空真。

### 依赖审计

- 无 `Admitted`、无公理；`check-es.sh` 对全部 ES 结果运行 `Print Assumptions`，均为 closed。
- 一般定理（`ESAbort`、`ESAbortTrace`）的前提：第 2 跳读方合同；`X0`、`FInit`、`NMono`；ES29 还需要 `XBd`（与 ES-II 的 `Bd` 相同，是前端性质）。执行本身（`XRunH`）是定理前提，不是 `Hypothesis`。
- 链定理（`ESAbortChain`）的前提与 ES-II 的链定理相同（第 8 节清单）。
- 实现约束的落实：
  - 部分写入不当作没写：字节级守恒和实例都显示线路上有这些字节；
  - 关闭状态逐一区分（第 1 节）；
  - pending 请求不删除，只能显式取消；
  - 不要求已提交请求在有限前缀内写出；
  - 投影不靠假设全局轨迹正确；
  - 无重试、无连接复用迁移。

### 回归

- SD 冻结：`sd-freeze.py --check` 通过；
- `check-sd.sh`、`check-es.sh` 与 `check-readme-theorems.py` 通过；
- ES-I/ES-II 的文件未改。

## 11. 未证明的义务与限制

1. **关闭状态上的 `ChainIntegrityFull`**：`GlobalCoherence` 与 `CommitCover` 没有对含 `GAbort`/`GCancel` 的 `xtrace` 重新陈述和证明。已证明的是 ES29 的 `LifeSafe`、`BReaderOK`、`CommitOnce` 和终态条款。未关闭时，ES-II 的版本经 ES27 成立。
2. **空闲连接的干净关闭**：`XA` 需要一个队首请求，因此没有「队列为空时中间节点直接关闭」这一步。`k = 0` 的中止可以表示「在下一个请求的第一个字节之前停止」，但仍然以某个请求为对象。后端侧的关闭（`EBClose`）没有这个限制。
3. **后端关闭的轨迹事件**：已写出但后端停止读、因而永不被消费的请求，在轨迹里仍记为「写出」（`GFin 2 j`）。「未被消费」可以从状态推出（`s_bclosed` 且 `|got| < |s_fwd|`），但没有单独的事件。
4. **第 1 跳记录 `t1`**：与 ES-II 相同，`t1` 未由执行历史记录，ES28 对它全称量化。
5. **活性与公平性**：没有任何定理说 pending 请求最终会写出；ES26 的终止只针对关闭后的清理。
6. **不在本阶段**：重试（ES-IV）、连接池与复用迁移（ES-V）、并发与多路复用（ES-VI）、实现调度精化（ES-VII）。
7. 本文全部结论都是模型内的证明和见证，没有在任何真实实现或环境中运行。
