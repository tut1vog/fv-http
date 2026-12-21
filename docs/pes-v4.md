# PES-II-C：P3 增量语义与 ES 执行的统一桥接（PES31–PES40，PES-F02）

PES-II-B（[`pes-v3.md`](pes-v3.md)）把有状态读取器放进 ES 的轨迹语义（`PESState.SExec`），证明了单跳 SD 安全。P3-II-B（[`p3-v3.md`](p3-v3.md)）在分段到达的输入上运行同一类 P3 对象（`P3Inc.IStep`、`IPath`、`IPObs`）。本阶段证明这两套语义描述的是**同一条**单连接运行。在同一条执行上，增量观察、提交顺序、消费字节与 SD 结论同时成立（`PESInc.pes39`）。

新增文件 `theories/PESInc.v`（50 条定理、引理与推论，全部闭合，`scripts/check-pes.sh`：PES 线合计 139 条）。没有修改任何冻结定义，也没有修改 `PESState`、`P3Inc`、`P3Core`、`P3Embed`。PES-F02 的稳定性定义与 P3 线程共用，放在 P3 线程负责的 `theories/P3Stable.v` 中。本文件不另立同义定义，见 PES-F02 一节。

**结论。**

```
SContract(P, prof, b) ∧ CompatB(b, L) ∧ SExec(P, L, E)
  ⇒ ∃ r0 os c. sp_init r0
             ∧ IPath P (IC r0 [] (dch E) IOpen) os c            增量路径（可停在等待中，不补 EOF）
             ∧ Corr(E, c, os)                                  同一读取器状态、缓冲区、已交付字节、提交顺序
             ∧ IPObs P (dch E) (map vw os)                      增量前缀观察
             ∧ SDSafeSt(E)                                     PESInc.pes39
```

`dch E` 是执行中后端打开期间每一步交付的字节块，按顺序排列。`Corr` 约束：P3 的状态等于读取器状态，P3 的缓冲区等于 ES 已到达未消费的字节 `avail`，所有块拼起来等于线路上已交付的前缀，接受输出的请求序列等于后端的提交序列（`accv os = s_got`），P3 运行从不处于 `IEnded`。消费字节由 `corr_consumed` 给出：已交付前缀 = 已消费前缀 ++ P3 缓冲区。

## PES31：事件与状态对照

| `P3Inc.IStep` | `PESState.SStep` | 对应 |
| --- | --- | --- |
| `I_in y`：块 `y` 到达 | `EDeliver d`：交付到 `d` | `y` = 新交付的字节（`chunk`） |
| — | `EWrite`、`EAbort`：前端写出、中止 | 线路增长，交付不变，块为空 |
| `I_read`：接受，缓冲区变为 `rest` | `SReadAcc`：提交，位置前进 | 同一输出；`avail` 变为 `rest`（PES34） |
| `I_rej`：`IFailed k` | `SReadRej`：后端关闭 | 同一输出 |
| — | `SReadMore`：读取需要更多输入 | ES 中是停顿，P3 中没有事件 |
| — | `EBClose`：后端自行关闭 | P3 运行保持打开，之后不再前进 |
| `I_end`：输入结束（只在等待时） | — | ES 没有对应事件 |

| 状态分量 | `P3Inc.icfg` | ES（`st` 与读取器状态） |
| --- | --- | --- |
| 读取器状态 | `i_st` | `SExec` 的第二分量（打开时相等） |
| 缓冲区 | `i_buf` | `avl s` |
| 待到达的块 | `i_todo` | 正向：执行之后才交付的部分，正向定理中为 `[]`；反向：未交付的部分 |
| 状态 | `i_stat` | `s_bclosed`：`IOpen` ⇒ 打开；P3 结束 ⇒ ES 关闭 |

读取器状态的迁移只有一处不同：在关闭连接的接受或拒绝之后，P3 进入 `s'`，`SExec` 保留原状态。连接已经结束，两边之后都不再读取，`Corr` 只在打开时比较读取器状态。

## PES32：增量缓冲区与 ES 可用字节

| 定义 / 定理 | 内容 |
| --- | --- |
| `PESInc.BInv` | `s_pos ≤ s_dlv ≤ |wire|`，并且未中止时 `s_tail = []`。在每个 `CompTrace.Step` 下保持（`binv_step`），不需要读取器的任何性质 |
| `PESInc.avl_len` | `|avl s| = s_dlv - s_pos` |
| `PESInc.Corr` | 正向对应关系（见上） |
| `PESInc.corr_consumed` | 打开时：已交付的块拼起来 = 线路的已消费前缀 ++ P3 缓冲区 |

## PES33：输入到达与字节交付

| 定理 | 内容 |
| --- | --- |
| `PESInc.avail_deliver`、`PESInc.deliver_facts` | 交付把新块接在 `avail` 之后，已交付前缀同样延长 |
| `PESInc.keep_facts`、`PESInc.wire_ext` | 写出与中止只延长线路，`avail` 与已交付前缀不变 |
| `PESInc.other_facts` | 不是读取的步：提交不变；连接保持打开时 `avail` 与已交付前缀按块延长 |

## PES34：接受与读取提交

| 定理 | 内容 |
| --- | --- |
| `PESInc.avail_consume`、`PESInc.consume_facts` | 读取消费 `avail` 的前缀 `pre`，留下 `rest` 时，新的 `avail` 恰是 `rest` |
| `PESInc.read_facts` | 一次读取是停顿、拒绝（关闭，提交不变）或接受（提交追加该请求的视图，关闭标志即输出的关闭标志，交付与线路不变，位置前进 `|avail| - |rest|`） |
| `PESInc.LSuffix`、`PESInc.scontract_lsuffix`、`PESInc.isuffix_lsuffix` | 前提：活状态的接受消费输入的前缀。`SContract` 推出它（良构性中的 `Suffix`），P3 的全局 `ISuffix` 也推出它 |

## PES35：等待、拒绝、关闭及 EOF 的对应范围

| 情形 | 结论 | 依据 |
| --- | --- | --- |
| 等待（`ONeedMore`） | ES 停顿；P3 不发生事件，状态、缓冲区不变 | `sim_step` 的等待分支 |
| 拒绝 | 两边同时结束：ES 关闭，P3 `IFailed k`，提交不变 | `sim_step`、`pes38` |
| 关闭连接的接受 | 两边同时结束：ES 关闭，P3 `IClosed`，提交追加该请求 | 同上 |
| 后端自行关闭 `EBClose` | ES 关闭；P3 运行保持 `IOpen` 并停在原处（前缀运行允许停下） | `Corr` 只要求「P3 结束 ⇒ ES 关闭」 |
| 输入结束 `I_end` | ES 没有对应事件；正向对应从不产生 `IEnded`，反向对应排除以 `I_end` 结束的路径 | `Corr`、`pes38` 的前提 `i_stat c <> IEnded` |
| 前端关闭、中止 | ES 中只体现为线路内容（中止的部分字节可以被交付）；P3 只看到到达的块 | `wire_ext` |

**有限前缀不补 EOF。** 正向对应使用 `IPath` 与 `IPRun`（前缀运行，可以停在任何位置），不使用以终止状态结束的 `IRun`。仍在等待中的执行前缀对应停在 `IOpen` 的增量路径。这与 P3 的 P317 一致：P3 中的 `I_end` 只在所有块到达且读取器等待时才发生，而 ES 中的后端从不读到输入结束。

## PES36、PES37：不变量与投影

| 定理 | 内容 |
| --- | --- |
| `PESInc.sim_step` | 单步模拟：`Corr` 与 `BInv` 下，一个 `SStep` 由「到达该步交付的块」与「读取的输出（如有）」两个 P3 事件匹配，`Corr` 保持 |
| `PESInc.ipath_tapp` | 还有更多块要到达时，已有的增量路径仍然成立（不含 `I_end`） |
| `PESInc.pes37` | 每个 `SExec` 都有一条从初始配置出发、以 `dch E` 为输入的 `IPath`，终点满足 `Corr` |
| `PESInc.pes37_ipobs` | 因此 `IPObs P (dch E) (map vw os)`，并且 `accv os = s_got` |
| `PESInc.ipath_iprun` | 增量路径即前缀运行 |

`pes37` 只需要 `LSuffix`，不需要任何稳定性前提，也不需要 `CompatB`：执行对应与安全性无关。

## PES38：反向模拟的成立条件与限制

```coq
Theorem pes38 P L ws xs r0 (Su : LSuffix P) : sp_init P r0 -> Forall L ws ->
  (exists z, concat xs ++ z = carrier qw_bytes ws) ->
  forall os c, IPath P (IC r0 [] xs IOpen) os c -> i_stat c <> IEnded ->
  exists h s r, SExec P L ((s, r) :: h) /\ s_fwd _ _ _ s = ws /\ ... /\ accv os = s_got _ _ _ s /\
    (i_stat c = IOpen <-> s_bclosed _ _ _ s = false) /\
    (i_stat c = IOpen -> i_st c = r /\ i_buf c = avl s) /\
    firstn (s_dlv _ _ _ s) (wireS s) ++ concat (i_todo c) = concat xs.
```

**成立条件。** 输入的块拼起来必须是某个 `L` 写出序列 `ws` 的字节的前缀；路径不能以输入结束收尾。构造方法是：前端先写出全部 `ws`，然后每个到达事件对应一次交付，每个输出对应一次读取。

**限制。**（1）`I_end` 没有 ES 对应，以输入结束收尾的路径不能反向模拟。（2）块必须来自 `L` 的写出。任意字节块在 ES 中不能出现，因为线路只含写出与中止的部分字节。（3）反向构造的执行把写出全部放在最前面，没有覆盖写出与读取交错的所有执行，正向的 `pes37` 覆盖这些执行。（4）没有关于 `EBClose` 的反向对应，因为 P3 没有这一事件。

## PES39：共同执行见证上的统一定理

| 定理 | 内容 |
| --- | --- |
| `PESInc.pes39` | 见文首：同一执行上，增量路径、对应关系、增量前缀观察与 `SDSafeSt` 同时成立 |
| `PESInc.pes39_complete` | 再加 `IStable P` 且后端仍打开：观察也是已交付字节上的完整输入前缀观察（`P3Inc.inc_psound`） |
| `PESInc.pes39_pf` | 同上，前提换成活状态上的 `PFStable`（`P3Stable.pfstable_inc_psound`），比 `IStable` 弱 |
| `PESInc.pes39_complete_via_pf` | PES-F03：`IStable` 版本是 `pes39_pf` 的推论（`P3Stable.istable_live_fstable`） |
| `PESInc.pes39_simpl` | PES-F03：P3 的有状态实现契约 `P3Contract.SImplContract P Q` 提供 `pes39_pf` 所需的 `PFStable` |

**对应的适用范围。** 缓冲区、读取器状态与已交付、已消费字节的严格对应只在后端仍打开时成立（`Corr` 的最后一项）。后端关闭后只保留提交序列相等、P3 不处于输入结束、「P3 结束 ⇒ ES 关闭」这几项。因此 `pes39` 不是完整执行的无条件等价。`pes39_pf`、`pes39_simpl` 也保留「后端打开」这一前提。

**`SImplContract` 能提供什么。** `pes39_simpl` 只用到 `SImplContract` 的第二部分：实现 `P` 自身在活状态上的前缀稳定性，它保证 `P` 的增量前缀观察是完整输入前缀观察。它不涉及 `P` 与参考对象 `Q` 之间的前缀精化，这是 P3-F03 的问题，由 P3 线程处理。

三项验收要求的落实：
- **同一条执行**：`IPath` 的输入是 `dch E`，由执行 `E` 计算得出；`SDSafeSt` 关于同一个 `E`。
- **实际消费字节、提交顺序与可观察输出**：`Corr` 中的 `i_buf c = avl s`、已交付前缀、`corr_consumed`，`accv os = s_got s`，观察为 `map vw os`。
- **有限前缀可以停在等待中**：用 `IPath`、`IPObs`，`Corr` 排除 `IEnded`。

## PES-F02：局部读取稳定性与增量迁移稳定性

| 定理 | 内容 |
| --- | --- |
| `PESState.live_accept_stable`、`PESState.live_reject_stable` | `SContract` 推出每个活状态的输出稳定性（P3 的 `OStable`） |
| `PESInc.scontract_outdet` | `SContract` 推出每个活状态输出唯一（P3 的 `OutputDet`） |
| `PESInc.pipe`、`PESInc.pipe_contract`、`PESInc.pipe_safe` | `pipe q`：状态 0 用 `spec q` 读，接受且没有剩余字节时进入状态 1（继续用 `spec q`），否则进入状态 2（`refuse_all`）。它满足 `SContract`，每个执行都 SD 安全 |
| `PESInc.pesf02_gap` | `pipe strict` 满足 `SContract` 与 `CompatB`，不满足 `IStable`；输入 `w ++ w` 分成 `[w; w]` 时可以观察到两次接受，一次到达时观察不到 |

| `PESInc.graph_graphof` | `PESState.Graph` 与 `P3Stable.GraphOf` 等价（逐字相同） |
| `PESInc.scontract_ostable` | `SContract` 推出每个活状态满足 `P3Stable.OStable` 与 `OutputDet` |
| `PESInc.pipe_not_fstable` | `pipe strict` 的初始状态是活状态，既不满足 `FStable` 也不满足 `PFStable`：后继状态 2 的未来观察不包含状态 1 的未来观察 |

**结论。** SD 安全（`pes28`）只需要每个状态内的输出稳定性。增量观察与分段无关则需要后继状态的条件（P3 的 `SStable`/`IStable`，或弱化的 `FStable`），`SContract` 不提供这类条件。`pipe` 是 HTTP 层面的见证：同一个接受输出之后，追加的字节使后继状态从「继续读取」变为「拒绝一切」，未来观察不同。

**与 P3Stable 的共用。** 状态的四种确定性（`OutputDet`、`NextDet`、`Total`、`FutureDet`）、未来观察（`FutLe`、`PFutLe`、`FutEq`）以及三档稳定性（`OStable`、`SStable`、`FStable`、`PFStable`）定义在 `P3Stable.v`（P3 线程，P3-F02、P333–P335）。`PESState.Graph` 与 `P3Stable.GraphOf` 逐字相同，`graph_outputdet` 即上面的 `scontract_outdet` 的一般形式。

## PES40：汇总

**单连接 P3–ES–SD 对应。**

```
P3 对象 P ──SContract──> 活状态读取器：PContract、prof ≤ b、Suffix、OStable、OutputDet
   │                         │
   │                         ├─ CompatB b L ──> pes28 ──> SDSafeSt(E)
   │                         │
   │                         └─ LSuffix ──> pes37 ──> IPath / IPObs on dch E, Corr(E, c, os)
   │                                                     │
   │                                  IStable 或活状态 PFStable（pes39_pf）
   │                                                     ▼
   │                                            完整输入前缀观察（pes39_complete）
   └── pes38：从增量路径（L 的写出前缀、不以 I_end 结束）构造 SExec
```

**充分、必要与等价。** `pes37` 与 `pes38` 是两个方向的模拟，但不构成等价：`pes38` 只覆盖写出全部放在最前面的执行。`pes39` 是充分条件。`pesf02_gap` 证明 `SContract` 不推出 `IStable`，也不推出分段无关性。本阶段没有证明 `FStable` 对分段无关是必要的，这部分属于 P3 线程的 P335。

**模型表达能力、模型正确性与实现一致性。** 本阶段的结论都是两个模型语义之间的对应，以及在模型中的安全性。真实实现是否按这里的增量语义运行（例如是否在部分输入上就做出决定），属于实现一致性，是外部义务。

**剩余义务。**

| 编号 | 义务 |
| --- | --- |
| PES-O12 | 已解决：`SExec` 与 P3-II-B 的增量事件、缓冲语义的对应（`pes37`、`pes38`、`pes39`）。范围见 PES35 |
| PES-O16 | 输入结束：ES 中没有后端读到 EOF 的事件；要比较 P3 的 `IEnded`，需要在 ES 中加入前端关闭后的结束读取，或在 P3 视图中区分不完整输入（P3-O12） |
| PES-O17 | 反向模拟的完整性：写出与读取交错的执行，以及包含中止部分字节的输入 |
| PES-O18 | 主要部分已解决（PES-F03）：`pes39_pf` 用活状态上的 `PFStable` 代替 `IStable`，`IStable` 版本与 `SImplContract` 版本都是推论。剩余部分：刻画哪些 `SContract` 实例满足 `PFStable`（`pipe` 不满足，`of_parser` 满足） |
| PES-O11、PES-O13–PES-O15、PES-O9、PES-O8、PES-O10、PES-O1、PES-O2、PES-O5 | 不变 |

**不说明的事。** 结论只是安全性质与语义对应。单连接、请求方向。`pipe` 是模型中的见证，不是对任何真实实现的断言。
