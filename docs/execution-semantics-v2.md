# 执行语义 ES-II：异步全局轨迹与生命周期完整性（ES11–ES20）

ES-I（`docs/execution-semantics-v1.md`）把 `KW` 拆成前端提交、入队、出队写入三步，证明了异步执行被同步执行模拟（`ESSim.es_sim`），并在每个异步状态上得到 `ChainBoundary`。它留下两处缺口：

1. 生命周期结论（`LifeSafe`、`CommitOnce`、`CommitCover`、`ChainIntegrityFull`）只在排空状态上、经某个同步执行的 `ktrace` 成立（`ESCore.es_h2_drained_full`）；
2. `ESCore.es_h2_boundary` 中的前端历史 `hx`、第 1 跳记录 `t1`、第 2 跳记录 `t3` 都是存在量词选出来的，和产生该状态的那次异步执行没有绑定。

ES-II 给异步执行本身定义全局轨迹，把上面两处都落到「同一次异步执行的历史」上。SD v1.0 与 ES-I 的定义和定理一处未改（`sd-freeze.py --check` 照旧通过；ES-I 的五个文件没有改动）。重试、取消、超时、连接池仍不在本阶段。

文件：`theories/ESBlocks.v`（分层计数块的一般理论）、`ESTrace.v`（ES12–ES17）、`ESChainAsync.v`（ES18）、`ESSync.v`（ES19）、`ESWitness2.v`（ES20）。检查：`scripts/check-es.sh`（无 `Admitted`、无公理、`Print Assumptions` 全部闭合，本文引用的名字都存在）。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| 异步全局轨迹 | 每个带历史的异步执行 `ARunH a hs` 有轨迹 `atrace hs a`：前端提交、第 1 跳提交、入队、第 2 跳写出、后端提交五类事件，由历史中每一步各计数器越过的下标生成 | `ESTrace.atrace`、`ESTrace.gtrace` |
| 投影是否等于实际执行 | 是，且由归纳证明，不假设：前端投影等于前端实际历史 `fhist hs` 的链轨迹；第 2 跳投影等于第 2 跳实际执行的块轨迹 | `ESTrace.es_front_proj`、`ESTrace.es_back_proj` |
| 跨阶段身份 | 请求以第 1 跳提交序号 i 为身份；任一时刻 i 恰处于三态之一：已提交未入队、已入队未写出、已写出（写出的内容就是 `fwd` 第 i 个提交） | `ESTrace.es_status`、`ESTrace.es_stage` |
| 唯一与来源 | `atrace` 中每个事件只出现一次；每个写出事件之前有同一请求的入队，入队之前有提交；入队与写出按提交顺序 | `ESTrace.es_unique`、`ESTrace.es_causal`、`ESTrace.es_fifo` |
| 有限未完成执行的生命周期 | 在任意有限前缀上（不要求排空）：已完成的义务（后端提交）都有完整的前序事件；未完成的（pending）请求保留在轨迹中，有提交事件、没有写出事件 | `ESTrace.AsyncIntegrity`、`ESTrace.es_async_integrity` |
| ChainBoundary 绑定 | H2/H3 链：`hx := fhist hs`、`t3 := rev (bhist hs)`、`tr := gtrace hs a`，全是同一次执行历史的函数；对第 1 跳的每个记录 `t1`，`ChainIntegrityFull` 与 ¬`ChainSmuggling` 成立，未排空时也成立 | `ESChainAsync.es_h2_async`、`ESChainAsync.es_h3_async` |
| 与同步定理兼容 | 同步执行嵌入为异步执行后 `gtrace = ktrace`；排空时异步轨迹与到达同一状态的同步轨迹事件相同（置换）；未排空的交错执行的轨迹不是任何同步执行的轨迹 | `ESSync.es_sync_trace`、`ESSync.es_drained_perm`、`ESSync.kt_immediate`、`ESWitness2.es_witness2` |

## 1. ES11：同步执行依赖审计

逐个看任务书列出的五个对象，区分「定义依赖同步」与「证明依赖同步」。

| 对象 | 定义是否依赖同步执行 | 证明/实例化是否依赖 | 说明 |
| --- | --- | --- | --- |
| `SDTransJoint.ktrace` | **是** | 是 | 由 `KStep` 历史逐步生成，每步的块 `SDTransJoint.kev` 把第 1 跳提交 g 和第 2 跳写出 `GStart 2 g g; GFin 2 g` 放在同一个三元组里（「立即写出」）；它的第 1 段投影 `ctrace n1 n2` 用第 1 跳提交数当第 2 跳写出数，只在 `kinv` 的 `W = map f C` 下成立 |
| `SDTrans.LifeSafe` | 否 | 是 | 只要求局部轨迹中每个 `BCommit j` 之前有 `BStart j j` 与 `ACommit j`，对任意事件序都有意义；`joint_trace` 的证明用到 `ktrace` 的块结构和逐状态 `n2 ≤ n1 ≤ n0` |
| `SDTransStrong.CommitCover` | 否 | 是 | 「每个结构提交在轨迹中有事件」，与事件序无关；同步证明在终态上用 `n1 = |fwds|` |
| `SDTransMulti.CommitOnce` | 否 | 是 | 「同一 (k, p) 的提交事件至多一个」，与事件序无关 |
| `SDCore.ChainIntegrityFull` | 否（对轨迹 `tr` 参数化） | 是 | 其 `GlobalCoherence` 的 `StartSourced` 要求 `GStart 2 j i` 有 `srcw (fwds) j = Some i`；同步轨迹在 `j < n1` 时发出写出事件，靠 `kinv` 才有 `j < |fwds|` |

结论：五者中只有 `ktrace` 的**定义**依赖立即写出；其余四个是对任意轨迹的性质，依赖只在证明与实例化里。因此 ES-II 不改这四个定义，只换掉轨迹构造：给异步执行定义 `gtrace`，再对它重新证明这些性质。这也决定了 `AsyncIntegrity` 的形状（第 6 节）：复用 SD 的 `LifeSafe`、`CommitOnce`，加上 `ktrace` 中隐含、异步时必须显式写出的来源与 pending 条款。

## 2. ES12：异步全局轨迹

一般理论在 `ESBlocks`：L 个计数器 `lv k`，沿一串状态单调不减，并且逐状态成链 `lv (k+1) ≤ lv k`（`ESBlocks.Chn`、`ESBlocks.LRun`）。每一步对每个 k 发出新越过的下标块 `(k, j)`（`ESBlocks.sblk`），整串的块序列为 `ESBlocks.blk`。主要事实：块恰为 `k < L ∧ j < lv k` 的全体（`ESBlocks.blk_in`）、无重复（`ESBlocks.blk_nodup`）、同一下标低层块在高层块之前（`ESBlocks.blk_before`）、同层按下标顺序（`ESBlocks.blk_fifo`）。

异步实例在 `ESTrace`，五个计数器（`ESTrace.lv`）：

| 层 k | 计数器 | 块 (k, j) 的事件（`ESTrace.evA`） |
| --- | --- | --- |
| 0 | 前端提交数 `ncm (ax a)` | `GCommit 0 j (o j); GStart 1 j j; GFin 1 j` |
| 1 | 第 1 跳提交数 `|got (s1 (ax a))|` | `GCommit 1 j j` |
| 2 | 已入队数 `an a` | `AEnq j` |
| 3 | 第 2 跳写出数 `|fwds (ab a)|` | `GStart 2 j j; GFin 2 j` |
| 4 | 后端提交数 `|got (ab a)|` | `GCommit 2 j j` |

`ESTrace.ARunH` 是带历史的运行（每步记前状态与标签），与 ES-I 的 `ARun` 一一对应（`ESTrace.arunh_arun`、`ESTrace.arun_arunh`）。`atrace hs a = flat_map evA (blk (map fst hs ++ [a]))`；`gtrace` 去掉 `AEnq`，是 SD 事件类型 `gev` 上的轨迹（`ESTrace.gtrace_atrace`）。

计数器单调（`ESTrace.lv_mono`），链条件 `lv4 ≤ lv3 ≤ lv2 ≤ lv1 ≤ lv0` 中后三个由 ES-I 的队列不变式得到（`ESTrace.chn_of`），`lv1 ≤ lv0`（中间节点的提交数不超过前端提交数）是前端系统的性质，记为 `ESTrace.Bd`，一般定理以它为前提；H2/H3 链上由 `h2_chain_safe`/`h3_chain_safe` 对历史中每个状态推出（`ESChainAsync.h2_bd`、`ESChainAsync.h3_bd`），不是额外假设。

异步全局事件顺序**不**预设与同步相同：块按「这一步各计数器越过了哪些下标」发出，一次 `AC` 只发出第 0、1 层的块，写出块要等到以后某次 `AD`。第 7 节说明两者何时相同、何时不同。

## 3. ES13：前端投影

`ESTrace.es_front_proj`：`ARunH a hs` 推出

- `ReachH x0 StpX (ax a) (fhist hs)`：`fhist hs` 是历史中前端步（标签 `OF`）的前状态，构成前端的实际运行；
- `local 0 (gtrace hs a) = ctrace ncm ngot (fhist hs) (ax a)`：轨迹的第 0 段投影就是 SD 的链轨迹 `SDTransChain.ctrace` 作用于这段实际前端历史。

证明对 `ARunH` 归纳，每步用 `ESTrace.local0_sblk` 把这一步的块投影算成 `stepev`；非前端步的块在第 0 段投影为空。没有对全局轨迹作任何正确性假设。

## 4. ES14：后端投影

`ESTrace.es_back_proj`：`ARunH a hs` 推出

- `Exec wb3 P3 mr3 (ab a :: rev (bhist hs))`：`bhist hs` 是历史中第 2 跳步（`OH`）的前状态，构成第 2 跳的实际执行记录；
- `filter isB (local 1 (gtrace hs a)) = h2trace (bhist hs) (ab a)`：第 1 段投影中属于第 2 跳的事件（写出与后端提交）恰为第 2 跳实际执行的块轨迹 `ESTrace.h2trace`（只用第 2 跳自己的两个计数器 `|fwds|`、`|got|`）。

`isB` 去掉的是 `ACommit`，即第 1 跳提交在第 1 段的投影；它由前端产生，不属于第 2 跳的执行。

## 5. ES15–ES16：跨阶段身份、唯一性与来源

身份：请求以第 1 跳提交序号 i 标识（`ES-I` 的来源映射是恒等，`ESAsync.es_source_map`）。阶段事件：`GCommit 1 i i`（提交）、`AEnq i`（入队）、`GStart 2 i i`/`GFin 2 i`（写出）、`GCommit 2 i i`（后端提交）。

- `ESTrace.es_stage`：每类阶段事件出现当且仅当 i 小于对应计数器。
- `ESTrace.es_status`（三态）：对每个 `i < lv1`，恰有一种情况
  1. 已提交未入队：`lv2 ≤ i`，没有 `AEnq i`，没有写出事件；
  2. 已入队未写出：`lv3 ≤ i < lv2`，有 `AEnq i`，没有写出事件，且队列第 `i - lv3` 项就是第 i 个提交；
  3. 已写出：`i < lv3`，有 `AEnq i` 与 `GStart 2 i i`，第 2 跳第 i 个写出就是 `fwd` 第 i 个提交。
- `ESTrace.es_unique`：`atrace` 中每个事件只出现一次（提交唯一性的加强形式；`gev` 上的 `CommitOnce` 见 `ESTrace.es_commit_once`）。
- `ESTrace.es_causal`：写出前有入队、入队前有提交、后端提交前有写出结束。
- `ESTrace.es_fifo`：i < i' 时 i 的入队、写出分别在 i' 的之前。

pending 请求的处理：pending（情况 1、2）**留在轨迹里**，保留提交事件（以及已入队的 `AEnq`），只是没有写出与后端提交事件；没有任何结论要求它们在有限前缀内写出。来源完整性对 pending 也成立：`ESAsync.es_conserve_all` 的等式 `W ++ map f (Q ++ 未入队) = map f C` 把它们逐一算在内。

## 6. ES17：有限未完成执行的生命周期安全

`ESTrace.AsyncIntegrity hs a`（ES11 审计后确定的定义），四组条款，`tr := gtrace hs a`：

| 组 | 条款 |
| --- | --- |
| LifecycleSafety | `LifeSafe (local 0 tr)`、`LifeSafe (local 1 tr)`：每个已完成义务（`BCommit j`）之前有它的 `BStart j j` 与 `ACommit j` |
| 唯一性 | `CommitOnce tr`；`atrace` 中事件位置唯一 |
| ProvenanceIntegrity | 每个 `GStart 2 j i` 有 `i = j`、`j < lv3`，内容为 `fwd` 第 j 个提交；每个写出之前有同一 i 的 `AEnq`，每个 `AEnq` 之前有同一 i 的第 1 跳提交 |
| PendingConsistency | 守恒等式（含未入队部分）；`[lv3, lv1)` 中的请求没有写出事件；每个 `i < lv1` 都有提交事件 |

`ESTrace.es_async_integrity`：`ARunH a hs → Bd hs a → AsyncIntegrity hs a`。与任务书目标 `∀a,t. ARun(a,t) ⇒ AsyncIntegrity(a,t)` 的对应：任何 `ARun a t` 都有历史 `hs`（`ESTrace.arun_arunh`，`labels hs = t`），所以只差前端性质 `Bd`；在 H2/H3 链上它由配置前提 `rt_ok` 推出。

已完成与未完成的区分：`LifeSafe` 只对 `BCommit`（已完成义务）提要求；未完成的请求按第 5 节的三态出现在轨迹中，既不删除，也不要求完成。`CommitCover` 不放进 `AsyncIntegrity`，因为它需要具体的跳（hop）结构；它在 ES18 中对 H2/H3 的三跳给出（覆盖第 0、1 跳的全部提交，含 pending，以及第 2 跳的全部后端提交，`ESTrace.es_cover`）。

BoundaryIntegrity 一组依赖具体链，在 ES18 给出，因此完整的 `BoundaryIntegrity ∧ ProvenanceIntegrity ∧ LifecycleSafety ∧ PendingConsistency` 是 `ESChainAsync.es_h2_async` / `es_h3_async` 的结论。

## 7. ES18：ChainBoundary 绑定到同一次异步执行

`ESChainAsync.es_h2_async`：对 nginx H2 前端的任一 `ARunH a hs` 与 `rt_ok (h_ws (ax a))`，令 `S := ax a`、`hx := fhist hs`、`t3 := rev (bhist hs)`、`o c := nth c (h_cm S) 0`、`tr := gtrace hs a`，则

1. `ReachH (hinit hp) Stp S hx`，且 `local 0 tr` 是 `hx` 的链轨迹（ES13）；
2. `Exec (ab a :: t3)`，且 `tr` 的第 2 跳投影是这段执行的块轨迹（ES14）；
3. `AsyncIntegrity hs a`（ES17，`Bd` 已推出）；
4. 第 1 跳记录存在，并且对**每个**满足 `Exec (h_s2 S :: t1)` 的 `t1`：由 `hx`、`t1`、`t3` 构成的三跳满足 `ChainIntegrityFull`（生命周期部分作用于 `tr`），因而 ¬`ChainSmuggling`。

与 `ESCore.es_h2_boundary` 相比：`hx`、`t3`、`tr` 不再是存在量词，而是 `hs` 的函数；`t1` 改为全称量词（第 1 跳读方状态在前端状态 `S` 之内，异步历史不单独记录它的执行记录，任何合法记录都可以）；结论从 `ChainBoundary` 加强到 `ChainIntegrityFull`，并且不要求排空。H3 对应为 `ESChainAsync.es_h3_async`。

证明的组成：`ESSeg.es_seg`（ES-I 的段定理，未排空可用）给出第 1→2 跳的 `TransSource`/`TransInj`/`SemFull`；ES17 的 `es_life0`、`es_life1`、`es_commit_once`、`es_shapes`、`es_cover` 给出 `three_hop` 所需的轨迹前提；其余与 SD 的 `h2_joint_e2e`、`h2_joint_full` 相同。`StartSourced` 现在直接成立：写出事件按 `|fwds|` 发出（第 2 节），不再需要 `kinv`。

## 8. ES19：与同步定理的兼容与观察等价的范围

- `ESSync.es_sync_trace`：同步执行 `ReachH k0 KStep K h` 嵌入为异步执行（`KW` 变为提交、入队、写出三步，`ESSync.emb`）后，`gtrace hs (emb K) = ktrace h K`。异步轨迹是同步轨迹的保守扩展。
- `ESSync.es_sync_life`：由此，ES17 的性质作用在嵌入执行上，就给回 `joint_trace` 对 `ktrace` 的 `LifeSafe`、`CommitOnce`。
- `ESSync.es_drained_perm`：排空状态 a（任意历史到达）与到达同一状态的同步执行 h（`ESSim.es_drained_reach`），两条轨迹是同一组事件、各一次（`Permutation`），差别只在顺序。
- `ESSync.kt_immediate`：任何 `ktrace` 中，`GCommit 1 g g` 的下一个事件都是 `GStart 2 g g`（`ESSync.Imm`）。这是把两种顺序分开的性质。

观察等价的范围因此是：

| 范围 | 等价的内容 |
| --- | --- |
| 同步执行（嵌入后） | 轨迹逐位置相等 |
| 排空的异步状态 | 状态相同（ES-I `es_drained`）；轨迹事件集合相同、各一次，顺序可不同 |
| 未排空的异步状态 | 只有 ES-I 的模拟（第 2 跳状态与事件序列相同，前端为前缀）；全局轨迹一般不是任何同步执行的轨迹（ES20） |

## 9. ES20：实例

`ESWitness2.es_witness2`：ES-I 见证的同一次执行（计数前端、nginx 的 `fwd_of`、RFC 后端），带历史，取其中三个状态：

1. 已提交未入队（两次前端提交后）：`AsyncIntegrity` 成立，第 1 跳两个提交，没有入队、没有写出事件；
2. 已入队未写出（再两次入队；历史延伸上一段）：队列为两个请求，`atrace` 有 `AEnq 0`、`AEnq 1`，没有写出事件；
3. 交错后排空（写出、前端步、投递、写出、投递、两次后端读取）：`Drained`，`AsyncIntegrity`，后端提交两个请求，与同步执行轨迹为置换；但 `GCommit 1 0 0` 之后是 `GCommit 0 1 1` 而不是 `GStart 2 0 0`，所以 ¬`Imm`，这条轨迹不等于任何 `ktrace`。

`ESWitness2.es_h2_async_nonvacuous`：SD140 的 H2 联合执行嵌入后满足 `es_h2_async` 的前提（`rt_ok`、后端提交两个请求）。这是排空的实例；真实 nginx H2 前端上的**未排空**异步实例本阶段没有构造（未排空、交错的实例用的是计数前端）。

## 10. 假设审计

- 无 `Admitted`、无公理；`check-es.sh` 对全部 ES 结果跑 `Print Assumptions`，均为 closed。
- 一般定理（`ESTrace`、`ESSync`）的前提：第 2 跳读方合同 `faithful_tr`、`accept_stable`；初始状态 `X0`、`FInit`；前端计数单调 `NMono`；`Bd`（前端性质，第 2 节）。运行本身（`ARunH`）是定理前提，不是 `Hypothesis`；模拟与投影都是证明出来的。
- H2/H3 定理（`ESChainAsync`）的前提与 SD 的 `h2_joint_full` 相同：两跳读方合同（`faithful_tr`、`accept_stable`、`MsgFaithful`、无空写）、链配置（`Hhost`、`Hpart`、`rt_ok`）、策略前提 `HF`、`HR3`。`NMono`、`Bd`、`X0`、`FInit` 都由前端推出。
- 实现约束的落实：SD v1.0 与 ES-I 定义不变；投影由归纳证明；不要求已提交请求在有限前缀内写出（三态 1、2 允许任意长）；pending 请求不删除；异步事件顺序不预设与同步相同（第 8 节，ES20 有反例）；未引入重试、取消、超时、连接池。

## 11. 不覆盖的内容

- 第 1 跳的执行记录 `t1` 未由异步历史记录，ES18 对它全称量化；
- 未排空的真实 H2/H3 前端实例（见第 9 节）；
- 公平性与活性：没有任何定理说 pending 请求最终会写出；
- ES-III 起的部分写、取消、超时、关闭，ES-IV 重试，ES-V 连接池，ES-VI 并发、乱序与多路复用，ES-VII 实现调度精化。
