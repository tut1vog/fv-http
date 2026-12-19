# INV-I：统一不变量框架（INV01–INV10）

ES01–ES110 中每个执行模型都用自己的归纳证明自己的不变量：`ESAsync.es_qinv`、`ESAbort.es_xinv`、`ESClose.es_yinv`、`ESRetry.es_r_inv`、`ESRetryConc.es_zinv`、`ESPool.es_pinv`，以及 `ESRes.res_refines` 中的模拟。INV 把其中共同的部分写成一次：在任意带标签迁移系统上定义不变量、归纳性、历史性质和精化迁移，然后让已有模型只提供初态、迁移和局部证明义务。

新文件：`theories/INVCore.v`（框架，只依赖 Stdlib），`theories/INVPool.v`（`PStep` 与 `QStep` 接入框架）。ES111–ES120 的共享连接模型（`theories/ESShare.v`，见 [`execution-semantics-v12.md`](execution-semantics-v12.md)）是第一个直接在框架上写证明的新模型。SD、DA、ES 的定义都没有改动，已有证明没有重构。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| INV01 清单 | 现有九个模型的不变量都是“初态成立 + 每步保持”的同一形状；多数把历史放进状态或运行谓词里；三处用到辅助不变量，两处是模拟 | 第 1 节 |
| INV02 迁移系统 | 状态 `S`、事件 `E`、初态谓词、迁移关系；可达性 `Reach`；零步或多步 `Star` | `INVCore.Reach`、`INVCore.Star` |
| INV03 基本概念 | `Invariant`（每个可达状态成立）、`Initiated`、`Preserved`（在每个状态上保持，不论可达与否）、`IndInv`（两者）、`RelPreserved`（在另一性质成立的状态上保持） | `INVCore.Invariant`、`INVCore.IndInv`、`INVCore.RelPreserved` |
| INV04 归纳定理 | 归纳不变量是不变量；可达集合是最强的不变量，而且本身是归纳的，所以每个不变量都有一个归纳的加强；不变量不一定在任意状态上保持 | `INVCore.ind_invariant`、`INVCore.reach_strongest`、`INVCore.inv_iff_strengthen`、`INVCore.inv_not_preserved` |
| INV05 合取与弱化 | 不变量对合取、弱化封闭；归纳不变量对合取封闭，对弱化不封闭 | `INVCore.inv_and`、`INVCore.inv_weaken`、`INVCore.ind_and`、`INVCore.ind_not_weaken` |
| INV06 辅助与相对归纳 | `P ∧ J` 归纳则 `P` 是不变量；已证的不变量 `J` 可以作为保持性的前提；两个性质可以一起归纳 | `INVCore.ind_aux`、`INVCore.rel_invariant`、`INVCore.joint_invariant` |
| INV07 状态、历史、事件 | 把历史放进状态得到同一框架里的另一个迁移系统；历史不变量、事件安全恰好是它的状态不变量；状态不变量是不看历史的历史不变量；只在可达状态上检查每一步即得事件安全 | `INVCore.HReach`、`INVCore.HStep`、`INVCore.hist_iff`、`INVCore.event_iff`、`INVCore.state_as_history`、`INVCore.event_local` |
| INV08 精化迁移 | 前向模拟允许一个具体步骤对应零步（停顿）、一步或多步抽象步骤；具体可达状态都与某个抽象可达状态相关；抽象不变量经桥接条件 `R c a ∧ I_A a ⇒ I_C c` 迁移，桥接条件也可以使用具体状态的可达性 | `INVCore.FwdSim`、`INVCore.FwdSimStar`、`INVCore.fwdsim_star`、`INVCore.sim_reach`、`INVCore.sim_reach_star`、`INVCore.inv_transfer`、`INVCore.inv_transfer_reach`、`INVCore.inv_transfer_star` |
| INV09 接入已有模型 | `PStep`、`QStep` 的可达性与框架一致；`PInv` 由原来的两个引理成为归纳不变量；日志只增是事件安全；`ESRes.Sim` 是前向模拟；资源模型的三条不变量经迁移得到 | `INVPool.preach_iff`、`INVPool.qreach_iff`、`INVPool.pinv_ind`、`INVPool.pool_log_event`、`INVPool.res_log_event`、`INVPool.res_fwdsim`、`INVPool.res_ids_inv`、`INVPool.res_life_inv`、`INVPool.res_prov_inv` |
| INV10 实例与适用性 | 非空实例：玩具系统给出两条反例；共享连接模型（ES-V-C）的不变量全部用框架证明 | 第 6、7 节 |

## 1. INV01：现有不变量清单

| 模型 | 迁移 | 不变量 | 内容 | 作用域 | 证明方式 |
| --- | --- | --- | --- | --- | --- |
| 单连接 | `CompTrace.Step` | `CompTrace.Inv`、`CompTrace.JInv` | 写入满足前提；读方取到的请求是写入的前缀；位置与已读一致；中止的尾部 | 可达状态 | 读方合同下归纳（`CompTrace.trace_safe`） |
| 单连接记录 | `CompTrace.Step` | `SDH1.RecInv` | 记录的消息起点与状态一致 | 运行谓词 `RunRec` | 归纳 |
| 异步 FIFO | `ESAsync.AStep` | `ESAsync.QInv`、`ESAsync.HInv` | 队列守恒；第 2 跳可达、未中止 | 运行 `ARun` | 联合归纳（`es_qinv`），`HInv` 是 `QInv` 的辅助 |
| 部分写入 | `ESAbort.XStep` | `ESAbort.XInv` | 中止后后端只收到完整请求 | 带历史的运行 `XRunH` | 归纳，历史在运行谓词中 |
| 关闭 | `ESClose.YStep` | `ESClose.YInv`、`ESClose.DInv` | 终态与生命周期；位置不超过交付 | 带历史的运行 `YRunH` | 归纳（`yinv_step`），`DInv` 是辅助 |
| 顺序重试 | `ESRetry.RStep` | `ESRetry.RInv`、`ESRetry.SafeInv` | 尝试有来源、首次唯一、提交有来源且完整、每尝试至多一次；安全授权下逻辑请求至多一次 | 运行 `RRun` | `RInv` 归纳；`SafeInv` 相对于授权条件保持 |
| 具体重试 | `ESRetryConc.ZStep` | `ESRetryConc.ZInv` | 尝试与连接的对应；每条连接合法 | 运行 `ZRun` | 读方合同下归纳 |
| 连接池 | `ESPool.PStep` | `ESPool.PInv` | 分配单射、隔离、投影合法、生命周期、日志准确 | 可达状态 `PReach` | 归纳（`pinv_init`、`pinv_step`） |
| 资源池 | `ESRes.QStep` | `ESRes.Sim` 与经它得到的性质 | 槽位与逻辑连接对应；所有者、代次、日志 | 可达状态 `QReach` | 前向模拟（`res_sim_step`）加抽象不变量 |

共同点：

1. 形状都是“初态成立、每步保持”。区别只在可达性怎么写（可达谓词、运行谓词、带历史的运行谓词）。
2. 历史性质（ES-II 起的 `XRunH`、`YRunH`）是把历史并进运行谓词里证明的，这正是 INV07 的历史扩展系统。
3. 辅助不变量：`HInv` 辅助 `QInv`，`DInv` 辅助 `YInv`，`PInv` 中隔离辅助日志与边界。
4. 模拟：`ESSim.es_sim`（异步到同步）和 `ESRes.res_sim_step`（资源到逻辑），后者允许停顿。
5. 不是状态不变量的：`ESRetry` 的每逻辑请求至多一次依赖授权条件（事件上的条件）；ES-IV 的可靠重试是策略性质；`ESReach` 的历史类是可达集合的刻画，不是不变量。

## 2. INV02–INV04：迁移系统与归纳

`Reach` 由初态和迁移归纳生成。`Invariant I` 只在可达状态上要求 `I`；`Preserved I` 要求在每个满足 `I` 的状态上（可达与否）保持。

- `INVCore.ind_invariant`：`Initiated I ∧ Preserved I ⇒ Invariant I`。
- `INVCore.reach_strongest`：`Reach` 本身归纳，并且被每个不变量包含。
- `INVCore.inv_iff_strengthen`：`I` 是不变量，当且仅当存在归纳的 `J ⊆ I`。归纳证明方法是完备的，代价是要找到加强。
- `INVCore.inv_not_preserved`：一个从 0 出发、只能从正数走一步的系统上，`n ≠ 2` 是不变量（可达状态只有 0），但在不可达状态 1 上不保持。

## 3. INV05–INV06：组合

- `INVCore.inv_and`、`INVCore.inv_weaken`：不变量对合取、弱化封闭。
- `INVCore.ind_and`：归纳不变量对合取封闭。
- `INVCore.ind_not_weaken`：`n = 0` 是归纳不变量，蕴含 `n ≠ 2`，但 `n ≠ 2` 不是归纳的。所以可达状态上为真的命题不一定能直接归纳。
- `INVCore.ind_aux`：要证 `P`，可以证 `P ∧ J` 归纳。
- `INVCore.rel_invariant`：已知 `J` 是不变量，只需在 `J` 成立的状态上证明 `I` 的保持。共享连接模型用它把连接池的 `PInv`（经模拟迁移来的）当作已知条件来证明自己的不变量（`ESShare.share_inv`、`ESShare.pool_logmono`）。
- `INVCore.joint_invariant`：两个互相依赖的性质一起归纳。

没有一个定理把“性质是不变量”或“关系是模拟”作为假设；`scripts/check-inv.sh` 检查 INV 文件的节变量与假设中不出现这些词。

## 4. INV07：状态、历史与事件

`INVCore.HReach h s`：从初态经历史 `h`（每项是一步 `(s, e, s')`）到达 `s`。`INVCore.hreach_reach`、`INVCore.reach_hreach`：它与 `Reach` 一致。

- 历史不变量 `INVCore.HInvariant`：每个可达（历史，状态）对满足的性质；
- 事件安全 `INVCore.EventSafe Ok`：每个走过的步骤满足 `Ok`。

**统一表达。** 历史扩展系统 `INVCore.HStep` 的状态是（历史，状态），迁移是原迁移并把这一步追加到历史上。`INVCore.hist_iff`：历史不变量就是它的状态不变量；`INVCore.event_iff`：事件安全就是“历史中每一步满足 `Ok`”这个状态不变量；`INVCore.state_as_history`：状态不变量是不看历史的历史不变量。三类性质在同一个框架里，用同一套归纳与迁移定理。`INVCore.event_local`：只要在可达状态上每一步满足 `Ok`，就有事件安全。

## 5. INV08：精化下的迁移

`INVCore.FwdSim Rel`：每个具体初态与某个抽象初态相关；在可达的抽象状态上，每个具体步骤由零步或一步抽象步骤匹配，关系保持。`INVCore.FwdSimStar`：允许零步或多步（`INVCore.fwdsim_star`：前者蕴含后者）。

- `INVCore.sim_reach`、`INVCore.sim_reach_star`：每个具体可达状态与一个抽象可达状态相关。
- `INVCore.inv_transfer`：抽象不变量 `I_A` 加桥接 `Rel c a ∧ I_A a ⇒ I_C c` 得到具体不变量 `I_C`。
- `INVCore.inv_transfer_reach`、`INVCore.inv_transfer_star`：桥接可以使用具体状态的可达性。有些具体性质只由抽象状态决定不了（`ESRes.RProv` 要用提交时记录的归属，`INVPool.res_prov_inv`），这时需要这个形式。

## 6. INV09：接入 `PStep` 与 `QStep`

| 结论 | 复用的已有证明 | 新增 |
| --- | --- | --- |
| `INVPool.preach_iff`、`INVPool.qreach_iff` | — | 可达性一致 |
| `INVPool.pinv_ind`、`INVPool.pinv_invariant` | `ESPool.pinv_init`、`ESPool.pinv_step` | 无，两行 |
| `INVPool.pool_log_event`、`INVPool.res_log_event` | `ESRes.res_log_prefix` | 一步的日志引理 |
| `INVPool.res_fwdsim` | `ESRes.sim_init`、`ESRes.res_sim_step` | 无，把清除对应到停顿 |
| `INVPool.res_ids_inv`、`INVPool.res_life_inv` | `ESPool.gen_inj`、`PInv` | 两个桥接引理 `INVPool.ids_bridge`、`INVPool.life_bridge`，只用 `Sim` 与 `PInv` |
| `INVPool.res_prov_inv` | `ESPool.GlobalProvenance`、`ESRes.res_src` | 桥接 `INVPool.prov_bridge` 经 `LogRel` 读出抽象来源；具体可达性只用于“提交时记录了来源”（INV11 改写，见 [`inv-v2.md`](inv-v2.md) 第 1 节） |

`ESPool.es_pinv` 与 `INVPool.pinv_invariant` 是同一结论，后者只用两个局部义务；`ESRes.res_ids` 与 `INVPool.res_ids_inv` 也是，后者不再对资源模型做归纳，而是通过模拟从抽象不变量得到。

## 7. INV10：非空实例、依赖审计与适用性

**实例。** 玩具系统（`INVCore.toy_init`、`INVCore.toy_step`）给出 `INVCore.inv_not_preserved` 与 `INVCore.ind_not_weaken` 两条反例，说明“可达为真”“任意状态保持”“归纳”三者不同。`INVPool` 的结论都在连接池与资源池上，它们的非空运行见 `ESPoolWitness.two_conns`、`ESResWitness.cap1_generations`。共享连接模型（ES-V-C）的不变量与精化全部用框架写成：`ESShare.share_fwdsim`（多步模拟：一次派发对应前端追加和分配两步）、`ESShare.share_inv`（相对归纳）、`ESShare.pool_logmono`（相对归纳）、`ESShare.share_single`（归纳）。

**依赖审计。** `INVCore` 只依赖 Stdlib，全部结论不需要任何假设；`INVPool` 的 `res_prov_inv` 需要读方合同，其余不需要。全部结论在 `Print Assumptions` 下闭合（`scripts/check-inv.sh`，已加入 CI）。

**接入成本。**

| 模型 | 已有形状 | 接入需要 |
| --- | --- | --- |
| `PStep`、`QStep` | 可达谓词 | 一个可达性等价引理；已有的初态与一步引理直接作为义务（本轮完成） |
| `RStep`、`ZStep` | 运行谓词 `RRun`、`ZRun`（带事件序列） | 一个运行谓词与 `HReach` 的等价引理；`RInv`、`ZInv` 的已有引理直接作为义务 |
| `XStep`、`YStep` | 带历史的运行谓词 | 与 `HReach` 的等价引理；历史性质落在 `INVCore.hist_iff` 上 |
| `AStep` | 运行谓词，标签是观察列表 | 同上；`ESSim.es_sim` 改写为 `FwdSim` 需要把同步运行的状态作为抽象状态 |
| `CompTrace.Step` | 可达谓词，不变量依赖读方合同 | 合同作为节假设，`trace_safe` 的归纳步作为义务 |

每个模型的接入都是一个等价引理加若干一行的定理，不需要改动原定义。

## 8. 限制与待办

1. 第一阶段只接入了 `PStep`、`QStep` 和新的共享连接模型；其余 ES 模型的接入按上表进行，尚未完成。
2. 框架只有安全性（不变量、历史、事件）；活性、公平性没有涉及。
3. 模拟只有前向形式；反向模拟、双模拟留到之后。精化的复合与多投影已在 INV-II 建立（[`inv-v2.md`](inv-v2.md)）。
4. 不变量的分类与依赖已在 INV-II 建立（[`inv-v2.md`](inv-v2.md) 第 2、6 节）。
5. 全部结论是模型内的证明，没有在任何真实实现或环境中运行。
