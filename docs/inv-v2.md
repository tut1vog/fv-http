# INV-II：不变量分类、依赖与精化组合（INV11–INV20）

INV-I（[`inv-v1.md`](inv-v1.md)）给出了单个迁移系统上的不变量、历史与单条精化下的迁移。本轮处理多个模型之间的关系：一条性质依赖哪些性质，两段精化能否接起来，一个系统有两个抽象时它们的不变量能否一起用。目标是让 ES-V-D 的统一模型（[`execution-semantics-v13.md`](execution-semantics-v13.md)）尽量少重新证明安全性质。

新文件：`theories/INVCompose.v`（只依赖 Stdlib 与 `INVCore`）。`theories/INVPool.v` 中的 `res_prov_inv` 改写了证明（INV11），并新增 `res_amo_inv`。`INVCore` 没有改动，仍只依赖 Stdlib。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| INV11 修正 `res_prov_inv` | 桥接不再调用 `ESRes.res_safe`：经 `ESRes.LogRel` 把运行时提交对应到连接池提交，读出抽象的 `ESPool.GlobalProvenance`，用 `ESPool.Isolation` 界定请求下标；唯一的具体事实是提交时记录了来源（`ESRes.res_src`）。同法得到至多一次 | `INVPool.prov_bridge`、`INVPool.res_prov_inv`、`INVPool.amo_bridge`、`INVPool.res_amo_inv` |
| INV12 分类 | 七类：结构、身份、来源、边界、生命周期、顺序、授权；带类别的性质族；族是不变量当且仅当每个成员是；按类选取保持不变量 | `INVCompose.kind`、`INVCompose.cprop`、`INVCompose.AllK`、`INVCompose.inv_allk`、`INVCompose.inv_select` |
| INV13 关系 | 全状态蕴含、可达状态上蕴含、相对蕴含、可达状态上等价；依赖 `DependsOn I Js`：`I` 的保持需要 `Js` 在前状态成立；可达蕴含严格弱于全状态蕴含 | `INVCompose.Implies`、`INVCompose.ReachImplies`、`INVCompose.RelImplies`、`INVCompose.ReachEquiv`、`INVCompose.DependsOn`、`INVCompose.depends_inv`、`INVCompose.reach_implies_strict` |
| INV14 联合归纳与循环 | 一族性质中每个的保持可以使用全族在前状态成立（允许循环依赖）：全族都是不变量；在后状态上可以使用已证的不变量；两个性质各自在后状态上假设对方，不能得出不变量 | `INVCompose.Simultaneous`、`INVCompose.simultaneous_inv`、`INVCompose.post_dep_inv`、`INVCompose.post_cycle_unsound` |
| INV15 单步模拟复合 | 允许停顿的前向模拟可以复合；复合关系保存中间状态及其可达性 | `INVCompose.RComp`、`INVCompose.fwdsim_compose` |
| INV16 多步模拟复合 | 允许多步匹配的前向模拟可以复合；中间系统的一段运行可以提升到顶层 | `INVCompose.star_lift`、`INVCompose.fwdsim_star_compose`、`INVCompose.comp_fun` |
| INV17 多投影联合迁移 | `C ⪯ A`、`C ⪯ B`，`I_A`、`I_B` 分别是不变量，则 `I_A↑ ∧ I_B↑` 是 `C` 的不变量；桥接可以同时使用两个抽象状态 | `INVCompose.Up1`、`INVCompose.Up2`、`INVCompose.joint_transfer`、`INVCompose.joint_bridge` |
| INV18 观察相容 | 两个抽象对同一具体状态给出同一观察（`Compatible`）不是自动的；它由“各自与具体状态的某个共同观察一致”推出；相容时，一边证明的观察性质在另一边成立 | `INVCompose.Compatible`、`INVCompose.compatible_via`、`INVCompose.common_transfer`、`INVCompose.compatible_pair`、`INVCompose.proj_incompatible` |
| INV19 用 ES-V-D 验证 | 统一模型的来源、至多一次、身份唯一由两个抽象联合迁移；观察一致由复合模拟与 `compatible_via` 得到；分类不变量族一次证明 | 第 5 节 |
| INV20 汇总 | 依赖矩阵、非蕴含实例、可信基、适用范围 | 第 6–8 节 |

## 1. INV11：`res_prov_inv` 的迁移

旧证明的桥接直接取 `ESRes.res_safe` 的第一项，而 `res_safe` 本身已经包含目标 `ESRes.RProv`：逻辑上成立，但没有说明框架能够独立完成迁移。新证明：

1. 抽象不变量：`ESPool.PInv ∧ ESPool.GlobalProvenance`（`INVPool.pool_safe_inv`，来自 `ESPool.es_pool_safe`）。
2. 桥接 `INVPool.prov_bridge r z`：已知 `Sim r z`、`PInv z`、`GlobalProvenance z`，以及 `r` 的每条提交记录都有来源。对第 m 条记录 e：`LogRel` 给出连接池第 m 条 `(i, j, q)`，连接 c，`l_q e = q`，来源 g 是 c 的第 j 个请求；`GlobalProvenance` 给出该请求 x 与关系 `R q (view (fwd x))`；`Isolation` 给出 `g < p_next`；`Sim` 的前两项把 `p_reqs`、`p_next` 换回 `q_reqs`、`q_next`。
3. `INVPool.res_prov_inv`：`INVCore.inv_transfer_reach`，具体可达性只用于 `ESRes.res_src`。

`INVPool.amo_bridge` 只用 `Sim` 与 `ESPool.GlobalAMO`，`INVPool.res_amo_inv` 用 `INVCore.inv_transfer`，不需要具体可达性。

“来源已记录”（`res_src`）不能从抽象状态读出：它说的是提交那一刻连接已经分配了这个序号，抽象日志不保存这个时刻。所以它是这条迁移唯一的具体前提，而不是包装。

## 2. INV12–INV13：分类与依赖

| 类别 | 含义 | 例子 |
| --- | --- | --- |
| 结构 `KStruct` | 状态的形状与长度关系 | `ESPool.PInv` 第一项（`p_next ≤ |p_reqs|`）、`ESRes.Sim` 中槽位数为 N |
| 身份 `KIdent` | 某个键唯一确定一个对象 | `ESRes.RIds`、`ESShare.DispUnique`、`ESUnify.UAMOSub` |
| 来源 `KProv` | 每个输出能追溯到一个输入并与它相关 | `ESPool.GlobalProvenance`、`ESRes.RProv`、`ESUnify.UProv` |
| 边界 `KBound` | 单连接上的消息边界与投影合法 | `ESPool.LocalBoundary`、`ESUnify.USD`（本表原把 `ESUnify.ULocal` 列在这里，那是执行合法，INV21 已改为 `KExec`，见 [`inv-v3.md`](inv-v3.md) 第 1 节） |
| 生命周期 `KLife` | 状态标志之间的蕴含、代次关系 | `ESPool.LifecycleIntegrity`、`ESUnify.ULife` |
| 顺序 `KOrder` | 两个事件的先后 | `ESShare.ClientFIFO`、`ESUnify.UFifo` |
| 执行合法 `KExec`（INV21 新增） | 状态由合法执行到达 | `ESUnify.ULocal` |
| 语义一致 `KSem`（INV21 新增） | 读到的请求与转发的请求相关 | `ESUnify.USem` |
| 授权 `KAuth` | 一个动作被允许的条件 | `ESRetry.SafeInv` 的授权条件；ES-V-D 中没有（`ESUnify.unify_no_auth`） |

`INVCompose.inv_allk`：一族带类别的性质整体是不变量，当且仅当每个成员是；`INVCompose.inv_select`：按类选取仍是不变量。

关系：`Implies`（所有状态）⇒ `ReachImplies`（可达状态）；反之不成立（`INVCompose.reach_implies_strict`：玩具系统上 `True ⇒ n = 0` 在可达状态上成立）。`RelImplies K I J`：在 `K` 成立的可达状态上 `I ⇒ J`；`K`、`I` 是不变量则 `J` 也是（`INVCompose.rel_implies_inv`）。`ReachEquiv`：可达状态上等价的两个性质，一个是不变量另一个也是（`INVCompose.reach_equiv_inv`）。

依赖 `DependsOn I Js`：`I` 初态成立，且在 `Js` 全部成立的前状态上保持。`INVCompose.depends_inv`：`Js` 都是不变量则 `I` 是。这是 `INVCore.rel_invariant` 的多前提形式。

## 3. INV14：联合归纳与循环依赖

合法的同步归纳条件（`INVCompose.Simultaneous Is`）：每个成员初态成立；每个成员在全族成立的前状态上，经一步后成立。不要求依赖无环：`A` 的保持可以用 `B`，`B` 的保持可以用 `A`。`INVCompose.simultaneous_ind`：全族的合取是归纳不变量；`INVCompose.simultaneous_inv`：每个成员都是不变量。

后状态：使用已经证明的不变量是合法的（`INVCompose.post_dep_inv`：`I` 是不变量，`J` 在 `J s ∧ I s′` 时保持，则 `J` 是不变量）。循环地在后状态上互相假设是不合法的：`INVCompose.post_cycle_unsound` 在“从 0 起每步加一”的系统上，令 `I = J = (n = 0)`，两条“后状态上 J ⇒ I”“后状态上 I ⇒ J”平凡成立，初态也成立，但 `n = 0` 不是不变量。

规则：循环依赖只能放在前状态上；后状态上只能使用已经独立证明的不变量（无环）。

## 4. INV15–INV18：精化组合与多投影

**复合。** `INVCompose.RComp RCB RBA c a := ∃ b, Reach_B b ∧ RCB c b ∧ RBA b a`。中间状态的可达性必须保存在关系里，因为 `FwdSim` 的每一步只对可达的抽象状态要求匹配。`INVCompose.fwdsim_compose`（单步，允许停顿）与 `INVCompose.fwdsim_star_compose`（多步）都成立；后者的关键是 `INVCompose.star_lift`：中间系统的一段运行可以提升为顶层的一段运行。`INVCompose.comp_fun`：两段都是函数时，复合关系就是函数复合。

**联合迁移。** `INVCompose.joint_transfer`：两个抽象各有一条模拟和一条不变量，则具体系统上 `Up1 I_A ∧ Up2 I_B` 是不变量，其中 `Up1 I_A c := ∃ a, Reach_A a ∧ R1 c a ∧ I_A a`。`INVCompose.joint_bridge`：桥接 `R1 c a ∧ R2 c b ∧ I_A a ∧ I_B b ⇒ I_C c` 可以同时使用两个抽象状态。

**相容。** 联合迁移给出的 a、b 是分别选出的，它们对同一请求、同一身份的解释不一定一致。`INVCompose.proj_incompatible`：在“从 0 起每步加一”的系统上，恒等映射与常值 0（全是停顿）都是前向模拟，但在状态 1 上给出不同的观察。`INVCompose.Compatible`：任何可达具体状态及其两个可达抽象像观察相等。`INVCompose.compatible_via`：两边各自与某个具体观察一致即可。`INVCompose.common_transfer`：相容时，在 A 上证明的关于观察的性质在 B 的相关状态上成立。`INVCompose.compatible_pair`：每个可达具体状态都有一对观察相等的可达抽象像。

## 5. INV19：在 ES-V-D 上的使用

| 统一模型的结论 | 用到的 INV 定理 | 复用的已有结论 | 新写的部分 |
| --- | --- | --- | --- |
| `ESUnify.unify_res` | `INVCore.FwdSimStar` | `ESRes.QStep` 各构造子 | 一步对应（`ESUnify.ustep_res`） |
| `ESUnify.unify_share` | `INVCore.FwdSimStar` | `ESRes.res_sim_step`、`ESRes.sim_init` | 提升引理（`ESUnify.pother_lift`、`ESUnify.share_dispatch`） |
| `ESUnify.unify_paths` | `INVCompose.fwdsim_star_compose`、`INVCore.fwdsim_star` | `ESShare.share_fwdsim`、`INVPool.res_fwdsim` | 无 |
| `ESUnify.unify_obs`、`ESUnify.unify_obs_full` | `INVCompose.compatible_via` | `ESRes.Sim`、`ESRes.res_src` | 观察与 `Sim` 的关系（`ESUnify.sim_obs`、`ESUnify.sim_obs_full`） |
| `ESUnify.unify_safe` | `INVCompose.joint_bridge`、`INVCore.inv_and` | `ESShare.share_inv`、`INVPool.res_prov_inv`、`INVPool.res_amo_inv`、`INVPool.res_ids_inv` | 桥接十余行 |
| `ESUnify.unify_sd`、`ESUnify.unify_gen_isolation`、`ESUnify.unify_lifecycle` | `INVCore.sim_reach_star` | `ESRes.res_sd`、`ESRes.res_gen_isolation`、`ESRes.res_lifecycle` | 无 |
| `ESUnify.unify_dispatch`、`ESUnify.unify_client_order` | `INVCore.sim_reach_star` | `ESShare.share_inv`、`ESShare.share_client_order`、`ESPool.gen_inj` | 下标对齐 |
| `ESUnify.unify_classes` | `INVCompose.inv_allk` | 上面各条 | 无 |

统一模型没有一条安全性质是对 `UStep` 重新做归纳证明的。唯一对 `UStep` 做情形分析的是两条模拟本身。

“真实依赖”与“包装”的区分：`unify_safe` 的桥接同时需要两边（客户端只在 ESShare 一侧，来源与关系只在 ESRes 一侧），不是调用某个已有的目标定理；`unify_sd` 一类是直接取用一边已有的同名结论，属于迁移而非新证明，表中标为“无”。

## 6. INV20：依赖矩阵

行是性质，列是它的证明直接使用的性质（✓ 前状态或桥接中使用，● 经模拟迁移的来源）。

| 性质 \ 使用 | PInv | GlobalProvenance | GlobalAMO | Isolation | Sim/LogRel | res_src | SInv | RProv | RAMO | RIds |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `ESPool.PInv` | ✓（自身，归纳） | | | | | | | | | |
| `ESPool.GlobalProvenance` | ✓ | | | ✓ | | | | | | |
| `ESRes.RProv`（`INVPool.res_prov_inv`） | ● | ● | | ● | ✓ | ✓ | | | | |
| `ESRes.RAMO`（`INVPool.res_amo_inv`） | | ● | ● | | ✓ | | | | | |
| `ESRes.RIds`（`INVPool.res_ids_inv`） | ● | | | | ✓ | | | | | |
| `ESShare.SInv` | ●（经 `alpha`） | | | | | | ✓（自身） | | | |
| `ESUnify.UProv` | | | | | ✓ | | ● | ● | | |
| `ESUnify.UAMOSub` | | | | | | | ● | | ● | |
| `ESRes.RIds`（经 `aR`） | | | | | | | | | | ● |

依赖图无环：从 `PInv` 出发，经两条模拟到 ESRes、ESShare，再联合到统一模型。

## 7. INV20：非蕴含实例

| 实例 | 说明 |
| --- | --- |
| `INVCore.inv_not_preserved` | 不变量不一定在任意状态上保持 |
| `INVCore.ind_not_weaken` | 归纳不变量的弱化不一定归纳 |
| `INVCompose.reach_implies_strict` | 可达状态上蕴含不一定在所有状态上蕴含 |
| `INVCompose.post_cycle_unsound` | 后状态上的循环假设不给出不变量 |
| `INVCompose.proj_incompatible` | 两条模拟分别存在不保证观察相容 |
| `ESShareWitness.cross_conn_inversion`、`ESUnifyWitness.unify_cross_slot` | 来源正确、至多一次不蕴含跨连接的完成顺序 |
| `ESResWitness.w_sd_not_prov` | 每条连接 SD 安全不蕴含全局来源 |

## 8. 可信基与适用范围

**可信基。** `INVCore`、`INVCompose` 只依赖 Stdlib（`INVCompose` 另依赖 `INVCore`），没有节假设、没有公理；全部结论在 `Print Assumptions` 下闭合（`scripts/check-inv.sh`）。INV 文件的节变量与假设中不出现 `Invariant`、`FwdSim`、`Sim` 等词。`INVPool.res_prov_inv`、`INVPool.res_amo_inv` 与 ES-V-D 的来源结论依赖读方合同（`faithful_tr`、`accept_stable`），与 ES-V-A 以来相同。

**适用范围。**

1. 只有安全性；活性、公平性没有涉及。
2. 模拟只有前向形式；反向模拟、双模拟没有建立。复合与联合迁移覆盖了单步与多步两种前向模拟。
3. 相容性需要逐个模型证明（通常经 `compatible_via` 归到一个共同观察）；框架不能自动给出。
4. `inv_iff_strengthen` 说明加强总存在，但不给出找加强的方法；本轮的分类与依赖矩阵是组织已有加强的方式，不是自动推导。
5. 其余 ES 模型（`RStep`、`ZStep`、`XStep`、`YStep`、`AStep`、`CompTrace.Step`）仍未接入框架，接入成本见 [`inv-v1.md`](inv-v1.md) 第 7 节。
6. 全部结论是模型内的证明，没有在任何真实实现或环境中运行。
