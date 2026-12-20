# 执行语义 ES-V-D：共享客户端与有限资源池的统一（ES121–ES130）

ES-V-B（v11，`ESRes`）证明了有限槽位、跨代复用的资源模型精化到逻辑连接池；ES-V-C（v12，`ESShare`）证明了多客户端共享持久连接的模型精化到同一个连接池。两个模型有共同的抽象，但这不说明“客户端共享”和“槽位复用”同时存在时仍然安全：两者各自对连接池的映射，并不保证它们对同一次运行给出一致的解释。本轮建立同时包含两者的统一模型，并让它的性质尽量从两个已有模型的结论迁移而来，而不是重新证明。

新文件是 `theories/ESUnify.v`（模型、两条模拟、观察一致、性质迁移）和 `theories/ESUnifyWitness.v`（实例）。组合用的是同时建立的 INV-II 定理（`theories/INVCompose.v`，见 [`inv-v2.md`](inv-v2.md)）。SD、DA、ES01–ES120 的定义都没有改动；`ESRes.res_sim_step`、`ESShare.share_inv` 等已有证明原样复用。本轮只看请求方向：没有响应、重试、中止、多路复用、连接迁移。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| ES121 组合审计 | 两个模型的状态、事件、身份、调度只在“前端”与“资源”两部分重叠；组合义务是：两条模拟、两条路径到连接池的观察一致、身份对应、性质迁移、顺序 | 第 1 节 |
| ES122 统一状态 | 提交列表、派发列表（来自 ESShare），槽位与运行时日志（来自 ESRes）；不保存已退休连接 | `ESUnify.ust`、`ESUnify.uinit` |
| ES123 统一迁移 | 前端：提交、派发（每客户端 FIFO，派发到某槽位当前代次的打开空闲连接）；资源：打开、关闭、回收、清除；后端：释放、后端步骤、提交 | `ESUnify.UStep` |
| ES124 到 ESShare 的前向模拟 | 关系 `RS`：提交、派发相同，且 `aR u` 与 `alpha x` 满足 `ESRes.Sim`；每步由 ESShare 的零步或一步匹配 | `ESUnify.unify_share`、`ESUnify.pother_lift`、`ESUnify.share_dispatch` |
| ES125 到 ESRes 的前向模拟 | 函数 `aR`；提交是停顿，派发对应前端追加和分配两步 | `ESUnify.unify_res`、`ESUnify.ustep_res` |
| ES126 观察一致 | 经 ESShare 和经 ESRes 到连接池的两条复合模拟，在共同观察（请求序列、计数、日志中后端读到并提交的请求）上相容；读方合同下，连每条提交所归属的派发来源也一致（这是后端请求提交的来源归属，不是 HTTP 响应到客户端的归属） | `ESUnify.unify_paths`、`ESUnify.unify_obs`、`ESUnify.unify_obs_full` |
| ES127 身份对应 | 提交记录 →（槽位，代次，序号）与派发位置都唯一确定它 → 派发位置确定提交下标 →（客户端，客户端内序号）唯一确定提交下标 | `ESUnify.unify_ids` |
| ES128 性质迁移 | 客户端来源、来源唯一（至多一次）、运行时身份唯一由两边已有结论联合得到；局部 SD 安全、代次隔离、生命周期直接取自 ESRes；派发 FIFO 取自 ESShare | `ESUnify.unify_safe`、`ESUnify.unify_sd`、`ESUnify.unify_gen_isolation`、`ESUnify.unify_lifecycle`、`ESUnify.unify_dispatch` |
| ES129 顺序 | 同一客户端在同一（槽位，代次）上的两个请求按客户端顺序提交；不同槽位之间不成立 | `ESUnify.unify_client_order`、`ESUnifyWitness.unify_cross_slot` |
| ES130 实例 | 一个槽位、两个客户端、两个代次的非空运行；跨槽位顺序反转 | `ESUnifyWitness.unify_multi_gen`、`ESUnifyWitness.unify_cross_slot` |

## 1. ES121：组合审计

| 方面 | ESShare（v12） | ESRes（v11） | 统一模型 |
| --- | --- | --- | --- |
| 前端状态 | 提交 `x_sub`、派发 `x_disp` | 请求 `q_reqs`、计数 `q_next` | 提交、派发；`aR` 把派发投影为 `q_reqs`、`length` 为 `q_next` |
| 连接状态 | 逻辑连接列表，保存全部历史 | `N` 个槽位，只保存当前代次 | 槽位（同 ESRes） |
| 日志 | `(连接, 序号, 后端读到的请求)` | `lent`：槽位、代次、序号、来源、后端读到的请求 | `lent`（同 ESRes） |
| 调度 | 派发：任意客户端中最早未派发的请求 | 分配：下一个全局请求 | 派发：同 ESShare 的守卫，目标是槽位中的连接 |
| 身份 | 提交下标、客户端内序号、派发位置 | （槽位，代次，序号）、来源 | 两者都有 |
| 守卫读取 | 状态本身 | 运行时状态本身 | 前端读提交、派发和所选槽位；资源与后端只读槽位 |

组合义务：

1. 两条模拟（ES124、ES125）不能互相假设。ES125 是函数，直接；ES124 需要保存连接池级别的对应，因为统一模型不保存已退休连接，而 ESShare 保存。
2. 两条路径到连接池（经 ESShare，经 ESRes）都存在，不代表它们对同一次运行给出相同的解释（`INVCompose.proj_incompatible`）。ES126 必须单独证明相容。
3. 迁移的性质需要说明从哪一边来；有些需要两边同时给出（ES128）。
4. 模型之间的对应正确性不作为统一模型的安全假设：没有一个节假设提到 `RS`、`Sim`、`Path`。

## 2. ES122–ES123：统一模型

`ESUnify.ust` 有四个字段：`u_sub`（客户端，请求）、`u_disp`（提交下标，请求）、`u_slots`（`ESRes.slot`）、`u_log`（`ESRes.lent`）。`ESUnify.uinit` 有 `N` 个空槽位。

`ESUnify.UStep`：

- 前端：`USubmit` 追加提交；`UDispatch k g`：提交 g 未派发，同一客户端更早的提交都已派发，槽位 k 当前连接打开且空闲；写入请求，`r_reqs` 追加派发位置。
- 资源：`UOpen`（空槽位，代次加一）、`UClose`、`UReclaim`、`UWipe`，与 `ESRes.QStep` 相同，只读槽位。
- 后端：`URelease`、`UBack`、`UCommit`，与 `ESRes.QStep` 相同；提交记录的来源是连接 `r_reqs` 中对应位置的派发位置。

职责分离：派发的选择只依赖提交、派发和所选连接的状态；资源管理不读提交与派发。ghost 历史：统一模型没有额外的历史字段，退休连接的状态只出现在模拟关系的存在量词里（`RS` 中的 ESShare 状态），不影响任何守卫。

## 3. ES124–ES125：两条模拟

**ES125。** `ESUnify.aR u = QS (map snd (u_disp u)) (length (u_disp u)) (u_slots u) (u_log u)`。`ESUnify.ustep_res`：每个统一步骤对应 ESRes 的零步（提交）、一步或两步（派发 = `QFront` + `QAssign`）。`ESUnify.unify_res` 把它写成 `INVCore.FwdSimStar`；`ESUnify.unify_qreach`：每个可达统一状态的像是 ESRes 可达状态。

**ES124。** `ESUnify.RS u x`：提交相同、派发相同，并且 `ESRes.Sim (aR u) (alpha x)`。证明不重做 `ESRes.res_sim_step`：

- 对非派发步骤，`ESRes.res_sim_step` 给出连接池的一步（或停顿）；`ESUnify.match_nfa` 说明它不是前端追加或分配；`ESUnify.pother_lift` 把这样的连接池步骤提升为 ESShare 的同名步骤（ESShare 的这些步骤与连接池逐字相同）。
- 派发：先对 `QFront` 再对 `QAssign` 用 `ESRes.res_sim_step`，得到连接池的 `PFront` 与 `PAssign i`；`ESUnify.passign_inv` 取出连接 i 的守卫，加上统一模型的客户端守卫，就是 ESShare 的 `XDispatch i g`（`ESUnify.share_dispatch`）。
- `ESUnify.unify_share`：`RS` 是 `INVCore.FwdSimStar`；`ESUnify.unify_xreach`：每个可达统一状态有一个可达的 ESShare 状态与之对应。

## 4. ES126：观察一致

两条复合路径（`INVCompose.fwdsim_star_compose`）：

- `ESUnify.PathS`：统一 → ESShare（`RS`）→ 连接池（`alpha`）；
- `ESUnify.PathR`：统一 → ESRes（`aR`）→ 连接池（`ESRes.Sim`）。

`ESUnify.unify_paths`：两者都是统一模型到连接池的多步前向模拟。`ESUnify.paths_sim`：两条路径上得到的连接池状态都与 `aR u` 满足 `ESRes.Sim`。

共同观察 `ESUnify.pobs`：请求序列、计数、日志中后端读到并提交的请求序列（`Q'`，是请求而不是响应）。`ESUnify.unify_obs`：两条路径在 `pobs` 上相容（`INVCompose.Compatible`），证明经 `INVCompose.compatible_via` 归到统一模型自己的观察 `ESUnify.uobs`。加上每条提交归属的派发来源（`ESUnify.pobs_full`），需要每条提交记录都有来源，这在读方合同下成立（`ESRes.res_src`）：`ESUnify.unify_obs_full`。

相容性限定在这些共同观察上。两条路径得到的连接池状态的连接下标可以不同：ESRes 一侧的 `Sim` 不是函数，连接列表只由槽位代次决定到同构。连接下标、退休连接的内部状态都不在观察里。

## 5. ES127–ES128：身份与性质迁移

`ESUnify.unify_safe`（读方合同下）用 `INVCompose.joint_bridge` 得到三条统一不变量：

| 性质 | 含义 | ESShare 一侧 | ESRes 一侧 |
| --- | --- | --- | --- |
| `ESUnify.UProv` | 每条提交记录有来源 p，p 处的派发是某客户端的提交，读方取到的请求与它相关 | `ESShare.share_inv`（派发来自提交） | `INVPool.res_prov_inv`（来源与关系） |
| `ESUnify.UAMOSub` | 没有一个提交被两条提交记录回答 | `ESShare.share_inv`（派发不重复） | `INVPool.res_amo_inv`（来源不重复） |
| `ESRes.RIds`（经 `aR`） | （槽位，代次，序号）唯一确定提交记录 | — | `INVPool.res_ids_inv` |

客户端归属只有 ESShare 一侧知道，来源与关系只有 ESRes 一侧给出（ESShare 一侧的 `share_prov` 是关于逻辑连接下标的，统一模型没有这个下标）；`UProv` 必须两边一起用。这是本轮唯一新写的桥接证明，十余行。

`ESUnify.unify_ids`：完整的身份链。其余性质直接从一边取得：`ESUnify.unify_sd`（每个槽位当前连接的投影 SD 安全，`ESRes.res_sd`）、`ESUnify.unify_gen_isolation`（`ESRes.res_gen_isolation`）、`ESUnify.unify_lifecycle`（`ESRes.res_lifecycle`）、`ESUnify.unify_dispatch`（`ESShare.share_inv`）。

`ESUnify.unify_classes` 把这些不变量按 INV12 的类别列出并一次证明（`INVCompose.inv_allk`）；`ESUnify.unify_no_auth`：授权类为空，没有建模。INV21 修正了其中 `ESUnify.ULocal` 的类别（执行合法，不是边界安全），并单独登记边界安全与语义一致，见 [`inv-v3.md`](inv-v3.md) 第 1 节。

## 6. ES129：顺序

`ESUnify.unify_client_order`：两条提交记录在同一（槽位，代次）上，来源分别是同一客户端的提交 g < g′，则 g 的记录在前。证明：`RS` 中的 `ESRes.LogRel` 把两条记录映到连接池的同一逻辑连接（`ESPool.gen_inj`），然后用 `ESShare.share_client_order`。不需要读方合同。

边界：

| 顺序 | 结论 |
| --- | --- |
| 同一客户端的派发顺序 | 成立（`ESUnify.unify_dispatch`） |
| 同一客户端、同一（槽位，代次）的提交顺序 | 成立（`ESUnify.unify_client_order`） |
| 同一客户端、不同槽位 | 不一定（`ESUnifyWitness.unify_cross_slot`） |
| 所有客户端的统一完成顺序 | 不一定（继承 ES-V-C） |

同一槽位不同代次：旧代次只有在被清除后槽位才能重新打开，所以旧代次的提交都在新代次之前；本轮没有把它写成定理，列为待办。

## 7. ES130：实例与组合审计

- `ESUnifyWitness.unify_multi_gen`（`N = 1`）：客户端 0、1 依次提交；打开槽位 0（代次 0）；派发客户端 1 的请求，提交；关闭、回收、清除；重新打开（代次 1），派发客户端 0 的请求，提交。日志的身份是 `(0, 0, 0, Some 0)` 与 `(0, 1, 0, Some 1)`：同一槽位、不同代次、来源不同；派发是 `[(1, [6]); (0, [5])]`；槽位代次计数为 2。
- `ESUnifyWitness.unify_cross_slot`（`N = 2`）：一个客户端的两个请求在两个槽位上提交顺序相反。

**组合审计。** 统一模型的安全性质中，新写的证明只有：两条模拟（其中 ES124 的主体是提升引理，`ESRes.res_sim_step` 不重证）、观察函数与 `ESRes.Sim` 的关系、`UProv`/`UAMOSub` 的桥接、顺序的下标对齐。来源、至多一次、身份、SD、隔离、生命周期、FIFO 都由已有定理迁移得到。全部结论在 `Print Assumptions` 下闭合（`scripts/check-es.sh`）。

## 8. 限制

1. 只有请求方向；响应、重试、中止、多路复用、连接迁移都没有建模。
2. 观察一致只覆盖请求序列、计数、后端提交的请求及其派发来源；连接下标与退休连接内部状态不在观察里。
3. “授权”只指派发记录确定的来源，不涉及应用权限或响应归属。
4. 同一槽位跨代次的提交顺序未写成定理。
5. 全部结论是模型内的证明，没有在任何真实实现或环境中运行。
