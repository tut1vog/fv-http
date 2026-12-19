# 执行语义 ES-I：异步 FIFO 转发（ES01–ES10）

ES 分支处理 SD v1.0 留下的两项义务：O4（执行模型只有一对一立即转发）和 O10（模型是否覆盖现实调度）。第一阶段 ES-I 只做一件事：把 `SDTransJoint.KStep` 中 `KW` 绑在一起的「前一跳提交」和「后一跳写出」拆开，中间放一个无界 FIFO 队列，然后证明已有结论能迁移多少。

本阶段**不**解决 O4、O10。它把 O4 的范围从「立即转发」扩大到「单连接、单中间节点、按序、不丢不重的异步转发」，O10 只覆盖到「这种调度下前端可以任意领先后端」。重试、取消、超时、连接池、乱序与多路复用都不在本阶段（第 7 节）。

文件：`theories/ESAsync.v`（ES02–ES04）、`ESSim.v`（ES05–ES07）、`ESSeg.v`（ES08 一般形式）、`ESCore.v`（ES08 在 H2/H3 链上）、`ESWitness.v`（ES09）。检查：`scripts/check-es.sh`（CI 的 audit 矩阵）。SD v1.0 的冻结定义一处未改，`check-es.sh` 会再跑一次 `sd-freeze.py --check`。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| 执行模拟是否成立 | 成立，方向是「异步 ⊑ 同步」：每个有限异步执行都有一个同步执行，第 2 跳状态相同、第 2 跳事件序列相同、同步前端走过的步骤是异步前端步骤的前缀 | `ESSim.es_sim` |
| 模拟是否假设 | 没有。模拟关系由两个迁移关系逐步构造（前向模拟），不在任何 `Hypothesis` 中出现；`check-es.sh` 检查这一点 | `ESSim.replay`、`ESSim.es_sim` |
| 反方向 | 每个同步执行原样是一个异步执行（标签相同），异步语义是保守扩展 | `ESSim.es_embed` |
| 队列守恒 | `W ++ map f (Q ++ 未入队) = map f C`；按位置：`W ++ Q` 的第 i 项来自第 i 个提交 | `ESAsync.es_conserve_all`、`ESAsync.es_source_map` |
| 排空时 | 异步状态本身（前端与第 2 跳）就是同步可达状态，SD 的全部联合执行定理原样适用 | `ESSim.es_drained`、`ESCore.es_h2_drained_full` |
| 未排空时 | `ChainBoundary` 与 ¬`ChainSmuggling`（SD v1.0 的链级定义）在每个异步状态成立；段级 `TransSource`、`TransInj`、`SemFull` 等也成立；`kinv` 的 `W = map f C` 与 `ktrace` 的生命周期结论不成立或不声称 | `ESCore.es_h2_boundary`、`ESSeg.es_seg`、`ESWitness.es_witness` |

## 1. ES01：现有执行模型的审计

### 1.1 三个限制落在哪里

| 限制 | 位置 | 依赖它的定义与定理 |
| --- | --- | --- |
| **立即转发**：提交 q 与写出 `fwd q` 是同一步 | `SDTransJoint.KStep` 的 `KW` | `kinv`（`fwds = map fwd (got (s1 x))`，任何时刻相等）、`lift`（前端每次提交在同一步写出）、`ktrace`（一步内先记第 1 跳提交、再记第 2 跳写出）、`joint_trace`（`n2 ≤ n1 ≤ n0` 逐状态成立）、`joint_seg`（经 `kinv` 得到第 1、2 跳长度相等） |
| **一对一**：第 j 个写出恰好来自第 j 个提交 | `KW` + `srcw`（恒等来源）、`idown`（恒等归属）、`RelF`（同位置 `c = cv3 (fwd a)`） | `joint_seg` 的 `TransSource`/`TransInj`/`SemFull`；`SDSemPolicy.one_to_one`；`SDTransJointH`、`SDChainInt`、`SDSemJoint`、`SDCoreJoint`、`SDAudit` 中经 `h2_joint_e2e`/`h3_joint_e2e` 的全部联合定理 |
| **顺序执行**：一条连接、一个写方、事件全序 | `CompTrace.Step`（单连接）；`bev` 排除第 2 跳的 `EWrite`/`EAbort` | 同上；第 2 跳不会出现中间节点的中止写（`EAbort`），也不会出现非 `KW` 的写 |

### 1.2 依赖链

`KStep` → `kfront`、`kinv`、`lift` → `joint_seg`、`joint_trace` → `h2_joint_e2e`、`h3_joint_e2e`（`SDTransJointH`）→ `h2_joint_chain_integrity`（`SDChainInt`）、`h2_joint_integrity`（`SDSemJoint`）、`h2_joint_full`（`SDCoreJoint`）及各自的非空实例（`SDAudit`、`JointRun`）。这些定理都以 `ReachH _ k0 KStep K h` 为前提，所以只要一个异步状态能被证明是某个同步可达状态，它们就原样适用（ES07）；否则要逐条看（ES08）。

### 1.3 不依赖立即转发的部分

前端自身的定理（`h2_h1_translation`、`h2_writer_exclusive`、`h2_exec_of_run` 及 H3 对应定理）只以前端运行 `ReachH (hinit hp) Stp x hx` 为前提；第 2 跳的 `h1_bridge`、`trace_safe` 只以第 2 跳的 `Reach`/`Exec` 为前提。ES08 正是利用这一点：链级边界性质按跳分解，每一跳从自己的运行得到。

## 2. ES02–ES03：异步模型

状态 `ESAsync.ast`：前端 `ax`（第 1 跳是 `s1 ax`，中间节点在第 1 跳的提交序列记为 C）、待转发 FIFO 队列 `aq`、已入队的提交数 `an`、第 2 跳状态 `ab`。初始状态 `ESAsync.a0`。

迁移 `ESAsync.AStep`，每步带标签（前端步 `OF x x'` 或第 2 跳事件 `OH e`）：

| 规则 | 含义 | 标签 |
| --- | --- | --- |
| `AF` | 前端一步，中间节点未提交 | `OF` |
| `AC` | 前端一步，中间节点在第 1 跳提交 r（前端提交；不入队、不写出） | `OF` |
| `AE` | 把第 `an` 个提交放入队尾（入队） | 无 |
| `AD` | 取队头 r，在第 2 跳写出 `fwd r`（出队写入） | `OH (EWrite (fwd r))` |
| `AB` | 第 2 跳读方的一步（投递、读、关闭），同 `KB` | `OH e` |

五条规则自由交错，队列无界，前端可以任意领先。运行 `ESAsync.ARun` 记录标签串；`ESAsync.fsteps`、`ESAsync.hevs` 分别取出前端步骤与第 2 跳事件。

## 3. ES04：队列守恒（状态性质）

`ESAsync.QInv`：存在 `Wsrc`，使 `firstn n C = Wsrc ++ Q`、`W = map fwd Wsrc`、`n ≤ |C|`。`ESAsync.es_qinv` 证明每个可达状态满足它（同时满足第 2 跳的 `HInv`：可达、无中止尾、未关闭）。推论：

- `ESAsync.es_conserve`：`W ++ map f Q = map f (firstn n C)`；
- `ESAsync.es_conserve_all`：`W ++ map f (Q ++ skipn n C) = map f C`，即任务书中的 `W ++ map f Q' = map f C`，`Q'` 为已提交未写出的全部请求；
- `ESAsync.es_source_map`：`|W| + |Q| = n ≤ |C|`，且对每个 `i < n`，`W ++ Q` 的第 i 项（写出部分取 `fwd`）就是第 i 个提交。来源映射是恒等，所以没有凭空产生、没有重复、没有乱序。这一条是按位置陈述的，不依赖 f 单射；
- `ESAsync.es_drained_inv`：排空（`ESAsync.Drained`：队列空且 `n = |C|`）时恢复 `kinv` 的 `W = map f C`。

只有 `Q = []` 不够：已提交未入队的请求仍在途（`ESWitness.es_witness` 的第一个状态）。

## 4. ES05–ES07：执行模拟（轨迹性质）

**模拟关系** `ESSim.SimR a (y, s)`：第 2 跳相同（`s = ab a`）；同步前端 y 落后，有一条前端路径 `ESSim.Path` 从 y 走到 `ax a`（每步 `ESAsync.Stp1`：前端一步至多提交一个）；y 的第 1 跳提交恰为已写出部分的来源（`got (s1 y) = firstn |W| C`）。即同步前端被「按住」，直到它的提交在第 2 跳写出。

**带标签的同步步** `ESSim.KL`，与 `KStep` 是同一个关系（`ESSim.kl_kstep`、`ESSim.kstep_kl`）；其运行 `ESSim.KRun` 与 `ReachH k0 KStep` 是同一组运行（`ESSim.krun_reachh`、`ESSim.reachh_krun`）。

**ES06** `ESSim.es_sim`：对每个有限异步运行 t 到达 a，存在同步运行 tk 到达 K，满足 `SimR a K`，且

- `hevs tk = hevs t`：第 2 跳的事件序列完全相同；
- `fsteps tk ++ pend = fsteps t`：同步前端走过的是异步前端步骤的前缀，`pend` 是尚未补上的部分。

证明是逐步构造的前向模拟：异步的 `AF`/`AC`/`AE` 在同步侧不动（前端落后，`pend` 变长）；`AB` 照搬为 `KB`；`AD` 把 `pend` 中直到「提交了被写出请求」那一步为止的前端步骤补上，前面的步骤作 `KF`，那一步作 `KW`（`ESSim.replay`）。`replay` 能找到这一步，靠的是 ES04：队头 r 恰是 C 中下标 `|W|` 的提交。`ESSim.es_sim_reach` 是 `ReachH` 形式。

需要说明的边界：这不是完整轨迹的等价。异步运行中前端事件可以出现在任意多个第 2 跳事件之前，同步运行把它们推迟到各自的写出时刻。被保持的是第 2 跳事件序列（逐项相等）和前端步骤序列（前缀）；两者之间的交错顺序不保持。

**反方向** `ESSim.es_embed`：同步运行的每一步都是异步步骤（`KF` = `AF`，`KW` = `AC` + `AE` + `AD`，`KB` = `AB`），标签串完全相同。

**ES07** `ESSim.es_drained`：排空状态下，异步状态 `(ax a, ab a)` 本身就是一个同步运行的终点，第 2 跳事件与前端步骤都完全相同（`ESSim.catchup` 把 `pend` 中剩下的不提交步骤补成 `KF`）。`ESSim.es_drained_reach` 给出 `ReachH k0 KStep` 形式，因此 `SDTransJoint`、`SDTransJointH`、`SDChainInt`、`SDSemJoint`、`SDCoreJoint` 中以 `ReachH k0 KStep` 为前提的定理全部原样适用于排空状态。

## 5. ES08：未排空时能迁移什么

| SD 结论 | 未排空异步状态 | 依据 |
| --- | --- | --- |
| 第 2 跳的任意状态性质（同步下对所有可达状态成立） | 迁移 | `ESSeg.es_transfer_state`；例：`ESSeg.es_hop2_reach` |
| 第 2 跳事件序列的任意性质 | 迁移 | `ESSeg.es_transfer_trace` |
| 前端步骤序列的性质 | 只迁移到一个前缀 | `ESSeg.es_transfer_front` |
| 段 hop 1 → hop 2：`TransSource`、`TransInj`、第 2 跳 `HopSI` 与 `Exclusive`、`MidSafe`、`SemFull`（即 `joint_seg`） | 成立（第 1 跳取在领先的异步前端） | `ESSeg.es_seg`，经 `ESSeg.seg_prefix`（只需 `W = map f (firstn k C)`） |
| 已写出部分的数目 | `|hw B2| + |Q| = n` | `ESSeg.es_written_count` |
| H2/H3 链：`ChainBoundary` 与 ¬`ChainSmuggling` | 成立（前提同 `h2_joint_full` 的配置前提 `rt_ok`，取在异步前端） | `ESCore.es_h2_boundary`、`ESCore.es_h3_boundary` |
| `kinv` 的 `W = map f C` | **不成立** | `ESWitness.es_witness` |
| `ktrace` 上的 `GlobalCoherence`、`LifeSafe`、`CommitOnce`、`CommitCover`，以及含它们的 `ChainIntegrityFull` | **不声称**（`ktrace` 把提交与写出放在同一步） | 只在排空时：`ESCore.es_h2_drained_full`、`ESCore.es_h3_drained_full` |

`es_h2_boundary` 的证明不经过模拟关系的前端部分：第 0、1 跳的边界性质只依赖前端自身的运行（`ESAsync.es_front`），第 2 跳的边界性质只依赖第 2 跳状态，而后者经 `es_sim` 是同步运行的第 2 跳。SD v1.0 的走私定义是逐跳的（`no_smuggling_iff`），所以这一分解是完整的。

归纳成一句：**逐跳的边界完整性与唯一性（SD v1.0 的走私定义）在异步 FIFO 转发下完整迁移；跨跳的同时刻对应（`kinv`）与同一轨迹上的生命周期结论只在排空时迁移。**

## 6. ES09：可达性实例

`ESWitness.es_witness`：前端是一个计数器，第 1 跳的提交是 `H2Run` 中 nginx H2 链在 HTTP/1.1 连接上提交的两个请求（取自 `JointRun.h2_joint_run`）；中间节点用 nginx 的 `ChainTrace.fwd_of` 转发；第 2 跳由 RFC 后端 `spec_full_mr strict` 读。一次运行依次为：

1. 两次前端提交，尚未入队：队列为空但未排空，`kinv` 的 `W = map f C` 不成立（`W = []`，两个提交）；
2. 连续两次入队：队列中有两个请求，第 2 跳为空；任何与之 `SimR` 相关的同步状态，前端都严格落后；
3. 交错执行：写出第一个、前端再走一步、投递、写出第二个、投递、RFC 后端两次读取；
4. 最终排空，后端提交了两个转发请求，`es_drained` 给出同一状态的同步运行。

这是模型中的见证，不在任何实现上运行。

## 7. ES10：范围、假设与未覆盖的行为

### 7.1 性质分类

| 类别 | 本阶段的结论 |
| --- | --- |
| 状态性质 | `es_qinv`、`es_conserve_all`、`es_source_map`、`es_drained_inv`、`es_seg`、`es_h2_boundary`、`es_h3_boundary`、`es_transfer_state` |
| 轨迹性质 | `es_sim`（第 2 跳事件相等、前端步骤前缀）、`es_embed`、`es_drained`、`es_transfer_trace`、`es_transfer_front` |
| 活性性质 | 只有**可能性**：`ESAsync.es_drainable`，从任意可达状态存在一段只含入队与出队写入的延续到达排空状态（前提：第 2 跳接受每个转发，即 `P3 (fwd q)`）。没有公平性假设，因此不证明「最终一定排空」 |

### 7.2 必要假设

- 与 SD 联合执行相同的读方契约（`faithful_tr`、`accept_stable`、`MsgFaithful`、非空写）和 H2/H3 链的配置前提（`Hhost`、`Hpart`、`rt_ok`），没有新增；
- 前端初始时第 1 跳无提交（`s_got (s1 x0) = []`，`kinv` 也要求它）；
- `es_drainable` 另需 `P3 (fwd q)`，与 `lift` 的前提相同。

### 7.3 未覆盖的执行行为

| 行为 | 状态 | 后续阶段 |
| --- | --- | --- |
| 部分写出、取消、超时、连接关闭后的队列处理 | 未建模（第 2 跳中间节点不中止：`bev` 排除 `EAbort`） | ES-II |
| 重试、重复提交 | 未建模；`es_source_map` 证明当前模型中不会出现重复 | ES-III |
| 多连接、连接池、跨连接调度 | 未建模（一条第 1 跳、一条第 2 跳） | ES-IV |
| 乱序、并发、多路复用 | 未建模（FIFO） | ES-V |
| 丢弃、拒绝转发（中间节点提交了但不转发） | 未建模：`AE` 必须按序取每个提交 | ES-II/III |
| 公平调度下的活性 | 未证明（只有 `es_drainable`） | ES-VI |
| 异步下的单一全局轨迹（`ktrace` 的推广）与其生命周期定理 | 未定义；排空时用同步轨迹 | ES-VI |
| 与真实实现调度的对应（O10 本体） | 外部义务，未动 | ES-VI |

### 7.4 对 O4、O10 的影响

- O4（执行模型范围）：由「一对一立即转发」扩大到「单连接 FIFO 异步转发，前端可任意领先」。仍不含重试、扇出、乱序、多连接。**未解决。**
- O10（调度覆盖）：对上述异步调度，`es_sim` 证明它们都被同步模型的执行覆盖（第 2 跳事件相同）。这是模型内的覆盖，不是对真实调度的覆盖。**未解决。**

### 7.5 回归检查

- `scripts/check-es.sh`：ES 文件无 `Admitted`/公理，每个 Theorem/Lemma/Corollary 经 `Print Assumptions` 为闭合；没有 ES 的 `Hypothesis` 提到 `SimR`、`KStep`、`KRun`、`ARun`、`Path`、`QInv`；本文引用的 `ESFile.name` 都存在；`sd-freeze.py --check` 通过（SD 冻结定义未变）。
- `scripts/check-sd.sh` 与 `scripts/check-assumptions.sh` 不受影响（未改任何 SD 文件；新文件中无 `Admitted`/公理）。
