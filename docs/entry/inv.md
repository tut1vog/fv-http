<!-- 统一不变量框架 INV：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry readme-results 500 -->
- **统一不变量框架（INV）。** 在任意带标签迁移系统上定义不变量、归纳性、历史与事件性质和精化迁移：归纳不变量是不变量，每个不变量都有归纳的加强（`INVCore.inv_iff_strengthen`），归纳性对弱化不封闭（`INVCore.ind_not_weaken`）；历史不变量与事件安全是历史扩展系统的状态不变量（`INVCore.hist_iff`）；抽象不变量经带停顿或多步的前向模拟迁移（`INVCore.inv_transfer_star`）。连接池、资源池与共享连接模型都接入了这个框架（`INVPool.res_fwdsim`、`ESShare.share_inv`）。第二阶段处理模型之间的组合：带停顿或多步的前向模拟可以复合（`INVCompose.fwdsim_star_compose`），一个系统的两个抽象的不变量可以联合迁移（`INVCompose.joint_bridge`），但两条模拟分别存在不保证它们的观察相容（`INVCompose.proj_incompatible`）；循环依赖只能放在前状态上（`INVCompose.simultaneous_inv`、`INVCompose.post_cycle_unsound`）。第三阶段加入事件对应（唯一归属、至多一次、有限前缀上的部分匹配）与保持观察的模拟：抽象系统上的观察迹性质迁移到具体系统，不需要具体系统的任何不变量（`INVEvent.trace_transfer`），而只保持状态的模拟不迁移迹性质（`INVEvent.state_sim_not_trace`）。第四阶段处理多段事件对应：唯一归属沿两段对应复合（`INVChain.owned_comp`），两段都至多一次时组合也至多一次（`INVChain.amo_comp`），中间层一对多（一个请求有中间响应和最终响应）时组合不再至多一次（`INVChain.amo_comp_fails`），限制到终态中间事件后恢复（`INVChain.amo_terminal`），并用于把响应的生成来源接到请求来源（`ESGen.gen_owned`）。第五阶段给事件加上位置与区间：首尾相接的区间中每个位置恰好属于一个区间，唯一、覆盖、顺序互不蕴含（`INVInterval.tiling_owned`），并经适配器得到 SD 的结构完整性（`INVInterval.tiling_si`）；至多一次沿任意长度的链成立，一对多的层限制到终态事件后也成立（`INVInterval.amo_chain_terminal`）；观察保持的模拟可以复合（`INVInterval.obsfwdsim_compose`）。第六阶段处理义务的结局：五个状态（未产生、等待、部分、完成、终止）互斥且完备，按固定方向推进，终止不蕴含完成（`INVOblig.oblig_partition`、`INVOblig.term_not_done`）；终止后没有迟到回答时状态在历史扩展下推进，否则终止的义务会被“复活”（`INVOblig.ostat_ext`、`INVOblig.ostat_revived`）；至多一个最终回答是安全性质，“所有义务都结清”不是，最终结清只能作为有限前缀上的活性义务表示（`INVOblig.final_amo_safety`、`INVOblig.settled_not_safety`、`INVOblig.next_decides`）。第七阶段把请求与响应两个方向放在同一条执行上：两阶段义务（先排队，交出后按义务状态推进）有六个状态，顺序推进且不回到排队（`INVJoint.jadv_lift`、`INVJoint.jpartition`）；联合不变量 `INVJLife.JInv` 在字节层模型的每个可达状态上成立，每类事件各自保持它，任意有限历史中每个提交的状态单调（`INVJLife.jinv`、`INVJLife.jprefix`），并作为 ES180 的第一项（`ESJointMain.es180_joint`）。第八阶段在多路复用模型上建立多流联合不变量 `INVMux.MInv`（流键与所有者唯一、Stream ID 分配、旧代次的流在终态、并发上限），它是直接的归纳不变量（`INVMux.minv`），最终响应恰在所有者完成时交付（`INVMux.final_iff`），终态的流不可复活（`INVMux.no_revival`），作为 ES190 的第一项。第九阶段在终止模型上建立含终止原因、GOAWAY 记录与排空状态的联合不变量 `INVMuxTerm.TInv`，本地与远端重置、GOAWAY 都保持流键与所有者（`INVMuxTerm.rst_owned`、`INVMuxTerm.goaway_owned`），完成的证据不丢失（`INVMuxTerm.done_stays`），作为 ES200 的第一项。第十阶段在流量控制模型上建立资源不变量 `INVFlow.FInv`（连接级、流级与初始窗口的记账守恒、取值范围、在途帧指向当前连接上的流），在七类事件下保持（`INVFlow.finv_run`），作为 ES210 的第一项。第十一阶段在帧模型上建立帧层不变量 `INVFrame.XInv`（帧与流的唯一归属、连接级字段块独占、已收帧是已发帧的前缀、消息体是已收 DATA 内容的拼接），沿任意有限执行保持（`INVFrame.xinv_run`），作为 ES220 的第一项。第十二阶段加上逐流的消息阶段条件，得到 `INVMsg.MsgInv`（`INVMsg.msginv_run`）：最终响应头到达后接收任何帧都不改变消息身份（`INVMsg.xrecv_keeps_head`），发现畸形的一步不交付（`INVMsg.malformed_no_delivery`），作为 ES230 的第一项。第十三阶段在双向执行上建立 `INVBi.BInv`（`INVBi.binv_reach`）：请求方向的字段块归属、正文顺序与窗口记账，方法一经确定不再改变（`ESBiMain.rm_run`），一步只能确定接收首部的那个流的方法（`ESBiMain.meth_isolation`），作为 ES240 的第一项。第十四阶段在跨协议联合执行上建立身份不变量 `ESXMain.XInv`（`ESXMain.x_inv`）：HTTP/1.1 提交序列恰是代理翻译记录的降级，每个派发有唯一的 HTTP/2 来源，不同 HTTP/2 流不合并，同一后端连接上派发顺序等于写出顺序（`INVX.sent_order`），作为 ES250 的第一项。第十五阶段建立跨模型对应不变量 `ESBridgeRun.RInv`：字节级执行与 ES 请求接收方的 HPACK 状态、每个流的输入与打开的字段块一致，每接受一帧都保持（`ESBridgeRun.rinit_step`），在适用范围内的每个有限前缀上成立（`ESBridgeRun.b1_prefix`），并接入 ES260。第十六阶段把它提升为到 ES240 完整状态的模拟不变量 `ESBridgeSim.Inv`：核心流生命周期、请求记录的发送方状态、窗口记账（`ESBridgeSim.inv_win`）与交付日志（`ESBridgeSim.DInv`）都由具体状态决定，在每个有限前缀上成立（`ESBridgeJoint.es266_prefix`），并接入 ES270。第十七阶段建立流式联合不变量 `ESStream.SInv`：已写入 ≼ 已翻译 ≼ 已接收前缀的翻译，连接上的字节由已提交请求的完整翻译与最后一个请求的写入组成（`ESStream.cstream_src`），每一步只延长（`ESStream.cstream_step`），在任意有限交错执行上成立（`ESStream.sinv_run`），并接入 ES280。第十八阶段在生命周期模型上建立 `ESStreamLife.LInv`：除记录与连接代的结构外，每一代满足 `BTile`（第 n 个后端提交就是第 n 个请求，区间恰是它的字节），每一步保持（`ESStreamLife.linv_step`），后端读取的一步由 `ESStreamLife.read_next` 处理；正常路径投影回 ES-VI-E2-A 的执行，ES280 对投影成立（`ESStreamLife.inv180`），并接入 ES290。第十九阶段在请求与响应的联合模型上建立 `ESStreamResp.RInv`：响应数不超过后端提交数、第 n 个响应回答第 n 个提交、投递数不超过响应数、提前响应时恰有一个写过字节而未被提交的请求，每一步保持（`ESStreamResp.rinv_step`）；响应事件不改变请求侧（`ESStreamResp.resp_no_request`），请求侧事件不改变响应事实（`ESStreamResp.rl_keeps`），复用需要两侧都完成（`ESStreamResp.reuse_both`），关闭的代两侧冻结（`ESStreamResp.closed_both`），并接入 ES300、恢复 ES290（`ESStreamResp.inv190`）。第二十阶段是跨协议响应路由的不变量 `ESXRoute.XRInv`：第 n 个转发项的流是第 n 个交出响应的路由，每一步保持（`ESXRoute.xrinv_step`），全部从请求方向的 `XInv` 与 `JInv` 推出，接入 ES310（`ESXRoute.es310`）。实际发送的不变量 `ESXResp.YInv`：每个 HTTP/2 流发出的帧恰是代理为路由到它的条目发出的帧，按顺序（`ESXResp.yinv_step`），接入 ES320。第二十三阶段是流式执行与 HTTP/2 帧执行的联合不变量 `ESXStream.ZInv`：前端请求的身份、方法、正文前缀与发送记录和 ES240 状态一致，编解码同步以发送记录为计划，每一步保持（`ESXStream.zinv_step`），接入 ES340。第二十四阶段把两条路径的不变量收拢为一个端到端结论 `ESE2E.EndToEndSafe`，在每个可达状态上成立（`ESE2E.es350_buffered`、`ESE2E.es350_streaming`），并审计全部依赖：守卫与发送条件是模型约束，合同记录 `ESE2E.E2EContracts` 的各项不提到交付、路由、提交或转换结果；流式路径上新增不变量 `ESE2EBody.VBody`：已验证请求的正文等于流已收的全部 DATA，除非流的请求已变坏（`ESE2EBody.body_reach`）。最终一轮（INV-F01–INV-F05）给出 INV01–INV240 的分类与依赖、独立归纳不变量与相对归纳、可达状态推论和模型守卫的区分、不变量与七项端到端保证的对应矩阵，审计非空性、循环依赖与全局假设，统一入口 `ESFinal.inv_final`，并冻结 INV v1.0（[`docs/inv-final.md`](docs/inv-final.md)）。

<!-- entry readme-proved 1100 -->
  - INV01–INV240、INV-F01–INV-F05（INV v1.0，已冻结）；

<!-- entry roadmap-done 1100 -->
| 统一不变量框架 INV（INV01–INV240、INV-F01–INV-F05，v1.0 已冻结） | INV-I 到 INV-XXIV、INV-FINAL 完成：归纳、组合、辅助与相对归纳、历史与事件、带停顿与多步的模拟迁移；不变量分类、依赖与同步归纳；模拟复合；多投影联合迁移与观察相容；事件对应与有限前缀上的部分匹配，保持观察的模拟与迹性质迁移；多段事件对应的复合、有限链、终止唯一与观察投影；位置与区间来源、任意链与多层终态上的至多一次、因果组合、观察模拟复合；`PStep`、`QStep`、`RStep`、`ZStep`、共享连接模型、统一模型、响应模型、生成来源模型、字节流模型已接入；义务的五个状态、终态稳定、终止传播、有限前缀上的安全与活性划分，中止关闭与字节层生命周期已接入；两阶段义务与字节层联合执行上的联合不变量，接入 ES180；HTTP/1.1 部分暂时闭合；多流联合不变量，接入 ES190；含终止原因与 GOAWAY 记录的联合不变量，接入 ES200；流量控制资源不变量，接入 ES210；帧层不变量，接入 ES220；消息语义不变量，接入 ES230；双向执行联合不变量，接入 ES240；跨协议联合身份不变量，接入 ES250；跨模型对应不变量，接入 ES260；到 ES240 完整状态的模拟不变量（生命周期、资源记账、交付日志），接入 ES270；流式联合不变量（进度单调、写入来源、已写前缀不可改、归属独立），接入 ES280；中止、后端提交与连接生命周期的联合不变量（`BTile`），接入 ES290；请求与响应生命周期的联合不变量（响应归属、两侧互不改写、复用需两侧完成、关闭的代两侧冻结），接入 ES300；跨协议响应路由的联合不变量（转发项的流是交出响应的路由，复用请求方向的 `XInv` 与 `JInv`），接入 ES310；响应转换与实际发送的联合不变量（每个流发出的帧恰是路由到它的条目的帧），接入 ES320；字段块编解码同步不变量（在途帧重放与编码器状态相关、计划由转发项唯一确定、新一代从初始状态开始），接入 ES330 并加强 ES320；流式执行与 HTTP/2 帧执行的联合不变量（请求身份、方法、正文前缀、发送记录与编解码同步），接入 ES340；端到端统一不变式（七项性质、原始提交与后端提交来源唯一、正反向身份一致、流式正常路径正文完整相等、至多一次最终交付、提前响应与跨代隔离）与依赖审计，接入 ES350；最终总结、分类、对应矩阵、审计与 INV v1.0 冻结 | [`inv-v1.md`](inv-v1.md) 到 [`inv-v24.md`](inv-v24.md)、[`inv-final.md`](inv-final.md) |

<!-- entry roadmap-coverage 1400 -->
| 统一不变量框架 INV（暂缓） | 观察决定模型接入；反向模拟与双模拟；无限执行上的活性与公平性；HTTP/2 部分随 ES-VI | — |

<!-- entry limitations-scope 1100 -->
| INV | 只有安全性（不变量、历史、事件），活性只以有限前缀上的义务表示（INV-VI），没有公平性；模拟只有前向形式（单步与多步都可复合），没有反向模拟与双模拟；观察相容需要逐个模型证明，框架不能自动给出；分类与依赖矩阵组织已有加强，不自动推导加强；事件对应只是有限前缀上的部分匹配，观察投影需要逐个模型给出；多段对应的复合只保持唯一归属，至多一次与终止唯一需要逐层条件；区间只在一维位置上，到 SD 的适配只覆盖足迹是区间的情形；接入了 `PStep`、`QStep`、`RStep`、`ZStep`、共享连接模型、统一模型、响应模型、生成来源模型与字节流模型，中止关闭的完成状态经 INV-VI 的义务状态接入（与字节层生命周期之间没有组合模型），观察决定模型未接入；多段终止传播只做两段；INV-VII 的联合不变量只在字节层联合模型上，只是任意有限前缀上的安全性质；INV-VIII 的多流不变量与 INV-IX 含终止原因的不变量与 INV-X 的流量控制不变量只在抽象多路复用模型上，INV-XI 的帧层不变量与 INV-XII 的消息语义不变量只有服务端到客户端方向，INV-XIII 的双向不变量在连接错误之后不再要求该连接的记账，INV-XIV 的跨协议身份不变量只在完整缓冲、无重试的联合执行上，INV-XV 的桥接不变量只在作用域 `Scope` 内、单向精化与 ES 请求接收语义上，INV-XVI 的模拟不变量只在 `BridgeScope` 内、单连接单槽位、请求方向事件上，INV-XVII 的流式联合不变量只在正常完成路径与抽象正文块上，INV-XVIII 与 INV-XIX 的生命周期不变量只在保守策略下、一代上一次一个未回答的请求，都没有活性，证据的可靠性依赖合同 `Honest` | [`inv-v19.md`](inv-v19.md) 第 3 节、[`inv-v18.md`](inv-v18.md) 第 3 节、[`inv-v17.md`](inv-v17.md) 第 3 节、[`inv-v16.md`](inv-v16.md) 第 3 节、[`inv-v15.md`](inv-v15.md) 第 3 节、[`inv-v14.md`](inv-v14.md) 第 3 节、[`inv-v13.md`](inv-v13.md) 第 3 节、[`inv-v12.md`](inv-v12.md) 第 3 节、[`inv-v11.md`](inv-v11.md) 第 3 节、[`inv-v10.md`](inv-v10.md) 第 3 节、[`inv-v9.md`](inv-v9.md) 第 3 节、[`inv-v8.md`](inv-v8.md) 第 3 节、[`inv-v7.md`](inv-v7.md) 第 5 节、[`inv-v6.md`](inv-v6.md) 第 8 节、[`inv-v5.md`](inv-v5.md) 第 7 节、[`inv-v4.md`](inv-v4.md) 第 8 节、[`inv-v3.md`](inv-v3.md) 第 8 节、[`inv-v2.md`](inv-v2.md) 第 8 节、[`inv-v1.md`](inv-v1.md) 第 8 节 |

<!-- entry architecture-graph 1600 -->
    INV["统一不变量框架 INV<br/>归纳、历史与事件、模拟迁移<br/>分类、依赖、模拟复合、多投影"] -->|已证：pinv_ind、res_fwdsim、share_fwdsim、unify_safe| G

<!-- entry guide-concepts 2000 -->
| 不变量框架 | `INVCore.Invariant`、`INVCore.IndInv`、`INVCore.FwdSimStar` | 可达状态上成立、任意状态上保持与归纳不同；历史与事件性质化为历史扩展系统的状态不变量；抽象不变量经模拟迁移 |

<!-- entry guide-concepts 2100 -->
| 区间来源 | `INVInterval.Tiling`、`INVInterval.tiling_owned`、`INVInterval.tiling_si` | 首尾相接的区间中每个位置恰好属于一个区间；读方区间是写方区间时就是 SD 的结构完整性 |

<!-- entry guide-concepts 2200 -->
| 多段事件对应 | `INVChain.Comp`、`INVChain.owned_comp`、`INVChain.amo_comp`、`INVChain.amo_comp_fails` | 唯一归属沿对应复合；两段都至多一次时组合至多一次，中间层一对多时不保持 |

<!-- entry guide-concepts 2300 -->
| 模拟复合与多投影 | `INVCompose.RComp`、`INVCompose.joint_bridge`、`INVCompose.Compatible` | 两段前向模拟接成一段；一个系统的两个抽象的不变量联合使用；两个抽象对同一状态给出同一观察需要单独证明 |

<!-- entry guide-paths 1000 -->
5. 统一不变量框架：[`inv-v1.md`](inv-v1.md) 到 [`inv-v24.md`](inv-v24.md)。v1 第 1 节是现有不变量清单，第 7 节是各模型接入框架的成本；v2 是分类、依赖、模拟复合与多投影，第 6 节是依赖矩阵；v3 是事件对应与观察迹迁移，第 1 节是分类修正；v4 是多段事件对应的复合与终止唯一；v5 是位置、区间来源与模拟复合；v6 是义务的终止与有限前缀上的安全与活性，第 7 节区分 `tiling_si` 的三种包含关系；v7 是两阶段义务与联合执行上的联合不变量；v8 是多路复用模型上的多流联合不变量；v9 是含终止原因与 GOAWAY 记录的联合不变量；v10 是流量控制的资源不变量；v11 是帧层不变量；v12 是消息语义不变量；v13 是双向执行联合不变量；v14 是跨协议联合执行的身份不变量；v15 是 ES 与 IP 之间的桥接不变量；v16 是到 ES240 完整状态的模拟不变量；v17 是流式联合不变量；v18 是中止、后端提交与连接生命周期的联合不变量；v19 是请求与响应生命周期的联合不变量；v20 是跨协议响应路由的联合不变量；v21 是响应转换与实际交付的联合不变量；v22 是字段块编解码同步的联合不变量；v23 是流式执行与 HTTP/2 帧执行的联合不变量；v24 是端到端统一不变式与依赖审计（第 2 节是依赖表）。最终总结 [`inv-final.md`](inv-final.md) 第 1 节是分类与依赖，第 2 节区分独立归纳、相对归纳、可达推论与模型守卫，第 3 节是与七项保证的对应矩阵，第 4 节是审计。

<!-- entry theorems-lines 800 -->

## 9. 统一不变量框架 INV（INV01–INV240、INV-F01–INV-F05）

任意带标签迁移系统上的定理（`INVCore` 只依赖 Stdlib）。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `INVCore.ind_invariant`、`INVCore.reach_strongest`、`INVCore.inv_iff_strengthen` | 归纳不变量是不变量；可达集合是最强且归纳的不变量；每个不变量有归纳加强 | — |
| `INVCore.inv_not_preserved`、`INVCore.ind_not_weaken` | 不变量不一定在任意状态上保持；归纳性对弱化不封闭 | 具体实例 |
| `INVCore.inv_and`、`INVCore.inv_weaken`、`INVCore.ind_and` | 不变量对合取、弱化封闭；归纳不变量对合取封闭 | — |
| `INVCore.ind_aux`、`INVCore.rel_invariant`、`INVCore.joint_invariant` | 辅助不变量、相对已证不变量的归纳、联合归纳 | — |
| `INVCore.hist_iff`、`INVCore.event_iff`、`INVCore.state_as_history`、`INVCore.event_local` | 历史不变量与事件安全是历史扩展系统的状态不变量；状态不变量是历史不变量的特例；逐步检查得事件安全 | — |
| `INVCore.sim_reach`、`INVCore.sim_reach_star`、`INVCore.inv_transfer`、`INVCore.inv_transfer_reach`、`INVCore.inv_transfer_star` | 带停顿或多步的前向模拟下，具体可达状态与抽象可达状态相关，抽象不变量经桥接迁移 | 模拟由局部义务证明 |
| `INVPool.pinv_ind`、`INVPool.pool_log_event`、`INVPool.res_fwdsim` | `PInv` 是归纳不变量；日志只增是事件安全；资源池到连接池的前向模拟 | 无 |
| `INVPool.res_ids_inv`、`INVPool.res_life_inv`、`INVPool.res_prov_inv`、`INVPool.res_amo_inv` | 资源池的身份、生命周期、来源、至多一次经模拟从连接池迁移；来源的桥接经 `LogRel` 读出抽象的 `GlobalProvenance`，不调用 `res_safe` | `res_prov_inv`、`res_amo_inv`：读方合同 |
| `INVCompose.inv_allk`、`INVCompose.inv_select` | 带类别的性质族是不变量当且仅当每个成员是；按类选取保持 | — |
| `INVCompose.reach_implies_inv`、`INVCompose.rel_implies_inv`、`INVCompose.reach_equiv_inv`、`INVCompose.depends_inv`、`INVCompose.reach_implies_strict` | 可达蕴含、相对蕴含、可达等价下迁移不变量；依赖的性质都是不变量则被依赖者是；可达蕴含严格弱于全状态蕴含 | 反例为具体实例 |
| `INVCompose.simultaneous_inv`、`INVCompose.post_dep_inv`、`INVCompose.post_cycle_unsound` | 前状态上的循环依赖可以同步归纳；后状态上可用已证不变量；后状态上的循环假设不成立 | 反例为具体实例 |
| `INVCompose.fwdsim_compose`、`INVCompose.fwdsim_star_compose`、`INVCompose.star_lift` | 带停顿、多步的前向模拟可以复合 | 模拟由局部义务证明 |
| `INVCompose.joint_transfer`、`INVCompose.joint_bridge` | 两个抽象的不变量在具体系统上联合成立 | — |
| `INVCompose.compatible_via`、`INVCompose.common_transfer`、`INVCompose.proj_incompatible` | 观察相容由共同的具体观察推出，相容时观察性质跨抽象迁移；两条模拟分别存在不保证相容 | 反例为具体实例 |
| `ESUnify.unify_classes`、`ESUnify.unify_kinds_apart` | 执行合法（`KExec`）、语义一致（`KSem`）、SD 边界安全（`KBound`）分开登记 | 读方合同、报文合同 |
| `INVEvent.partial_snoc`、`INVEvent.owned_mono`、`INVEvent.owned_unstable`、`INVEvent.prefix_vacuous` | 事件对应在扩展下保持的条件；条件不满足时唯一归属失去；有限前缀不要求响应 | — |
| `INVEvent.obs_trace_sim`、`INVEvent.trace_transfer`、`INVEvent.state_sim_not_trace` | 保持观察的模拟下每个具体历史有观察迹相同的抽象历史，迹性质迁移；只保持状态的模拟不迁移 | — |
| `INVChain.owned_not_complete`、`INVChain.complete_not_owned`、`INVChain.amo_not_owned` | 存在、唯一、单射、完备、因果相互独立 | 具体实例 |
| `INVChain.owned_comp`、`INVChain.amo_comp`、`INVChain.partial_comp`、`INVChain.order_comp`、`INVChain.owned_comp_many` | 两段部分对应的复合保持唯一归属；至多一次需要中间层唯一；顺序保持可复合 | — |
| `INVChain.amo_comp_fails`、`INVChain.amo_terminal`、`INVChain.amo_chain2` | 中间层一对多时组合不再至多一次（两段都至多一次时保持，见 `amo_comp`）；限制到终态中间事件后恢复；两层链上的至多一次 | 反例为具体实例 |
| `INVChain.owned_chain`、`INVChain.term_snoc`、`INVChain.term_snoc_fail` | 有限链上的唯一归属；终止唯一在扩展下的稳定与失效 | — |
| `INVChain.owned_map`、`INVChain.owned_map_not_reflect`、`INVChain.partial_trace_transfer` | 观察投影保持唯一归属但不反射；部分对应经观察模拟迁移 | — |
| `INVInterval.tiling_unique`、`INVInterval.tiling_cover`、`INVInterval.tiling_owned`、`INVInterval.tiling_order`、`INVInterval.tiling_mono` | 首尾相接的非空区间中，范围内每个位置恰好属于一个区间，区间顺序与索引一致 | — |
| `INVInterval.overlap_not_unique`、`INVInterval.disjoint_not_cover`、`INVInterval.cover_not_tiling` | 唯一、覆盖、顺序互不蕴含 | 具体实例 |
| `INVInterval.tiling_anchored`、`INVInterval.tiling_si` | 区间到 `SDGeneric` 的适配：读方区间是写方区间时得到结构完整性、排他性与唯一写方 | — |
| `INVInterval.causal_comp`、`INVInterval.causal_two_clocks` | 中间事件共用一个时钟时因果先后可组合，两个时钟时不能 | 反例为具体实例 |
| `INVInterval.amo_chain`、`INVInterval.amo_filter`、`INVInterval.amo_chain_terminal` | 至多一次沿任意长度链成立；各层限制到终态事件后，一对多的层也成立 | — |
| `INVInterval.tiling_app`、`INVInterval.tiling_prefix`、`INVInterval.tiling_shift`、`INVInterval.segs_tiling`、`INVInterval.segs_at`、`INVInterval.merge_not_reflect` | 区间序列对扩展、前缀、平移稳定；拼接中的位置属于包含它的段；粗投影不反射来源 | — |
| `INVInterval.obsfwdsim_compose`、`INVInterval.trace_transfer2` | 观察保持的前向模拟可复合，观察迹性质跨两层迁移 | 模拟由局部义务证明 |
| `INVInterval.member_owns`、`INVInterval.foot_not_owns`、`INVInterval.owns_not_member` | 区间作为列表元素的包含、字节足迹的集合包含、锚点一致且足迹包含三者不同 | 反例为具体实例 |
| `INVOblig.ostat_spec`、`INVOblig.oblig_partition`、`INVOblig.obligation_cases_dec`、`INVOblig.term_not_done` | 五个义务状态用 `Matched`、`Terminated`、`Open` 刻画，互斥且完备；终止不蕴含完成 | 关联可判定 |
| `INVOblig.lclass_adv`、`INVOblig.ostat_ext`、`INVOblig.done_ext`、`INVOblig.ostat_revived`、`INVOblig.ladv_terminal`、`INVOblig.ladv_no_return`、`INVOblig.term_done_apart` | 状态按 `ladv` 推进；终止后无迟到回答（`NoLate`）时历史扩展保持推进，否则可被复活；完成与终止是终态，不回到等待 | `ostat_ext`：`NoLate` |
| `INVOblig.pm_answer_born`、`INVOblig.pm_done_unique`、`INVOblig.settled_iff`、`INVOblig.chain_done`、`INVOblig.chain_term`、`INVOblig.chain_term_many` | 部分匹配与终止；结清当且仅当全在终态；两段链上一对一时完成与终止都传播，一对多时终止不传播 | 反例为具体实例 |
| `INVOblig.final_amo_safety`、`INVOblig.nolate_safety`、`INVOblig.nolate_mono`、`INVOblig.settled_not_safety`、`INVOblig.settle_extend`、`INVOblig.next_decides` | 至多一个最终回答、终止后无迟到回答是安全性质；结清不是安全性质；每个有限历史可延长为结清，同一前缀可延长到完成或终止 | 反例为具体实例 |
| `INVLife.rst_life`、`INVLife.adv_life`、`INVLife.close_life`、`INVLife.abort_life`、`INVLife.adv_finer`、`INVLife.bytes_life_star`、`INVLife.bytes_terminal_star`、`INVLife.bytes_term_unique` | `ESClose`/`ESAbort` 与 ES-V-H 的生命周期是通用状态的实例，沿运行按通用顺序推进；字节层至多一个最终响应是 `TermUnique` | 无 |
| `INVRetry.rauth_reach`、`INVRetry.safe_logical_amo_inv`、`INVRetry.z_safe_inv` | 重试模型接入：历史授权等价于逐步授权，逻辑至多一次是不变量，并沿抽象映射迁移到具体模型 | `z_safe_inv`：读方合同 |
| `INVJoint.jst`、`INVJoint.jadv`、`INVJoint.jclass`、`INVJoint.jadv_lift`、`INVJoint.jclass_adv`、`INVJoint.jpartition`、`INVJoint.jadv_terminal`、`INVJoint.jadv_term_done` | 两阶段义务的六个状态与推进顺序：交出前排队，交出后按 `INVOblig.lst` 推进，不回到排队；完成与终止是终态且互不可达 | 无 |
| `INVJLife.JInv`、`INVJLife.Owner`、`INVJLife.jinv_init`、`INVJLife.jinv` | 字节层联合模型上的联合不变量（派发与提交一致、六状态分类、交付唯一所有者、至多一个最终响应、排队无交付）是不变量 | 无 |
| `INVJLife.jsubmit`、`INVJLife.jdispatch`、`INVJLife.jdispatch_stopped`、`INVJLife.jgen`、`INVJLife.jread` | 提交新增排队；派发使其等待，读方已停止时直接终止；生成不改变状态；读取交付恰有一个所有者，最终响应使其完成 | 无 |
| `INVJLife.interim_owned`、`INVJLife.final_owned`、`INVJLife.jclose`、`INVJLife.jwipe`、`INVJLife.jstop` | 中间与最终响应的唯一所有者；关闭保持状态；清除与停止使该槽位请求进入终态 | 无 |
| `INVJLife.jno_revival`、`INVJLife.jprefix` | 沿任何延续终止不复活、完成保持；任意有限历史中每一步状态按 `jadv` 推进，每个状态满足 `JInv` | 无 |
| `INVMux.MInv`、`INVMux.minv_init`、`INVMux.minv_step`、`INVMux.minv`、`INVMux.minv_run` | 多流联合不变量是直接的归纳不变量 | 无 |
| `INVMux.key_unique`、`INVMux.owner_unique`、`INVMux.start_fresh` | 流键唯一、每个提交至多一个流；开流使用新键与没有流的提交 | `MInv` |
| `INVMux.step_local`、`INVMux.run_local`、`INVMux.no_revival` | 一步对一个流的影响合法且决定其新状态；单流投影是合法生命周期运行；终态的流不再有影响 | `MInv` |
| `INVMux.mstat_adv`、`INVMux.mstat_run`、`INVMux.local_isolated`、`INVMux.delivery_owner` | 提交状态按 `INVJoint.jadv` 推进；流级事件不改变其他提交；交付给所有者的客户端 | `MInv` |
| `INVMux.final_iff`、`INVMux.final_count`、`INVMux.fx_current`、`INVMux.old_terminal` | 最终响应恰在所有者完成时交付、至多一次；每个影响在存活连接的当前代次上；旧代次的流在终态 | `MInv` |
| `INVMuxTerm.TInv`、`INVMuxTerm.tinv_init`、`INVMuxTerm.tinv_step`、`INVMuxTerm.tinv`、`INVMuxTerm.tinv_run` | 含终止原因、GOAWAY 记录与排空状态的联合不变量，初态成立、每步保持、沿任意有限执行保持 | 无 |
| `INVMuxTerm.rst_owned`、`INVMuxTerm.goaway_owned`、`INVMuxTerm.gaway_mono` | 重置与 GOAWAY 保持流键表与所有者表，只改变目标流或界之上的流；GOAWAY 界按记录顺序不增 | `TInv` |
| `INVMuxTerm.evid_done`、`INVMuxTerm.evid_unproc_state`、`INVMuxTerm.evid_possible_state`、`INVMuxTerm.evid_rst_possible` | 处理证据与执行状态的对应：完成恰是 `JDone`；确定未处理是排队或终止；可能已处理是等待、部分或终止；重置的流可以只是可能已处理 | `evid_unproc_state`：`TInv` |
| `INVMuxTerm.evid_done_sound`、`INVMuxTerm.evid_unproc_sound`、`INVMuxTerm.evid_possible_open`、`INVMuxTerm.unproc_needs_contract`、`INVMuxTerm.excluded_done_no_contract` | 在协议遵守合同 `Honest` 下证据可靠；可能已处理的两种结局都满足合同；没有合同时确定未处理不可靠；界低于已完成流时没有合同 | `Honest`；`TInv` |
| `INVMuxTerm.done_stays`、`INVMuxTerm.late_evid` | 完成的证据在每一步保持；在途帧不改变证据 | `TInv` |
| `INVFlow.FInv`、`INVFlow.SlotOK`、`INVFlow.finv_init`、`INVFlow.finv_step`、`INVFlow.finv`、`INVFlow.finv_run` | 流量控制联合不变量：基础 `TInv`、窗口表与流键一致、逐槽位的记账与范围；初态成立、每类事件保持、沿任意有限执行保持 | 无 |
| `ESFlowMain.conn_accounting`、`ESFlowMain.str_accounting`、`ESFlowMain.settings_accounting`、`ESFlowMain.rcw_nonneg`、`ESFlowMain.windows_bounded` | 连接级、流级、初始窗口的记账守恒；接收方连接窗口非负；窗口范围 | `FInv` |
| `ESFlowMain.nonpos_no_data`、`ESFlowMain.recv_accounting` | 流窗口 ≤ 0 时不能发非空 DATA；接收的窗口效果与是否交付无关 | 无 |
| `INVFrame.XInv`、`INVFrame.SlotX`、`INVFrame.StrOK`、`INVFrame.xinv_init`、`INVFrame.xinv_step`、`INVFrame.xinv_run`、`INVFrame.xinv_reach` | 帧层联合不变量：`FInv`、帧队列与在途 DATA 一致、连续性、帧归属、逐流的前缀、自动机与消息体条件；初态成立、每类事件保持、沿任意有限执行保持 | 无 |
| `ESFrameMain.own_unique`、`ESFrameMain.block_exclusive`、`ESFrameMain.wire_contig`、`ESFrameMain.recv_contig` | 每个在途帧恰属于一个流；同一连接至多一个未完成字段块；接收端收到的每帧通过连续性检查 | `XInv` |
| `ESFrameMain.block_order`、`ESFrameMain.body_order`、`ESFrameMain.len_stream`、`ESFrameMain.len_inflight` | 字段块片段按发送顺序拼接；消息体是已收 DATA 内容的拼接；流量控制长度 = 消息体长度 + 填充；连接级记账用帧长度表达 | `XInv` |
| `ESFrameMain.end_only_cont`、`ESFrameMain.no_send_after_end`、`ESFrameMain.deliver_complete` | END_STREAM 之后只有 CONTINUATION；发送端终态后不能发 DATA 或 HEADERS；交付时两端都已终止、没有在途帧与未完成字段块，消息体完整 | `XInv` |
| `INVMsg.MsgInv`、`INVMsg.Phase`、`INVMsg.msginv_init`、`INVMsg.msginv_step`、`INVMsg.msginv_run`、`INVMsg.phase_consistency` | 消息语义联合不变量：`XInv` 加逐流消息阶段条件；初态成立、每步保持、沿任意有限执行保持 | 无 |
| `INVMsg.rout_mstep`、`INVMsg.rout_keeps_head`、`INVMsg.xrecv_keeps_head` | 接收端的消息更新是消息步骤；最终响应头之后消息身份不变 | `XInv` |
| `INVMsg.malformed_no_delivery`、`ESMsgMain.body_len` | 发现畸形的一步不交付；消息体长度等于已收 DATA 内容长度 | `XInv` |
| `INVBi.BInv`、`INVBi.binv_init`、`INVBi.binv_step`、`INVBi.binv_run`、`INVBi.binv_reach` | 双向联合不变量：`XInv`、键与提交一致、响应发送需方法已知、请求记录与连接的记账、字段块归属；初态成立、每步保持 | 无 |
| `ESBiMain.rm_step`、`ESBiMain.rm_run`、`ESBiMain.meth_isolation` | 请求方法确定后不变；一步只能确定接收首部的那个流的方法 | 无 |
| `ESXMain.XInv`、`ESXMain.x_inv` | INV131、INV139：跨协议联合身份不变量（`BInv`、ES180 可达与 `JInv`、提交序列 = 翻译记录、流键不重复、来源合法、派发来自翻译记录），任意有限联合前缀成立 | ES180 合同 |
| `INVX.SentOrd`、`INVX.sent_order` | INV137：同一后端连接、同一代次上，先写出的派发在更前的连接位置 | 无 |
| `ESBridgeRun.RInv`、`ESBridgeRun.rinit_inv`、`ESBridgeRun.rinit_step`、`ESBridgeRun.rrun_rel` | INV141–INV143：跨模型对应不变量，初始成立，每接受一帧保持，ES 的一步在具体的一步存在时存在 | 字段块纪律 |
| `ESBridgeRun.msg_rel` | INV144：ES 消息完整时具体输入的首部与正文 | 无 |
| `ESBridgeSim.Inv`、`ESBridgeJoint.SimR`、`ESBridgeSim.inv_init`、`ESBridgeSim.dinv_init` | INV151–INV152：到 ES240 完整状态的模拟不变量，初始成立 | 无 |
| `ESBridgeSim.inv_life`、`ESBridgeSim.inv_win`、`ESBridgeSim.post_inv` | INV154–INV156：生命周期、资源记账、交付日志 | 无 |
| `ESBridgeSim.sim_run`、`ESBridgeSim.sim_bevs` | INV159：有限帧序列上保持模拟 | `no_rst`、`rsum ≤ W`、`limit ≤ lim` |
| `ESStream.SInv`、`ESStream.sinv_init`、`ESStream.sinv_step`、`ESStream.sinv_run` | INV161、INV169：流式联合不变量，初始成立，每步保持，任意有限执行成立 | `Mono`、`FinC` |
| `ESStream.step_mono`、`ESStream.run_mono`、`ESStream.progress`、`ESStream.cstream_src` | INV162–INV167：接收与写入只延长、已提交不变、三种进度、连接字节的来源 | `Mono`、`PrefixC` |
| `ESStreamH2.inv170` | INV168、INV170：已提交写入 = `serialize t (accept …)` | `BfClVerbatim`、非 `TrMergeIfSafe` |
| `ESStreamLife.LInv`、`ESStreamLife.linv_init`、`ESStreamLife.linv_step`、`ESStreamLife.linv_run` | INV171、INV172、INV179：生命周期联合不变量（含后端提交的 `BTile`），每步保持，任意有限执行成立 | 保守策略、六条合同 |
| `ESStreamLife.read_next`、`ESStreamLife.no_reattribution`、`ESStreamLife.member_output` | INV173、INV175、INV176：下一次后端读取只能读到下一个完整请求；未完成输出不被提交；输出是完整翻译或合法翻译的真前缀 | 同上 |
| `ESStreamLife.stream_head_done`、`ESStreamLife.kill_stream`、`ESStreamLife.close_inv` | INV177、INV178：代上除最后一个外都已前端提交；中止不改变代的字节；关闭保持不变量 | 不变量 |
| `ESStreamLife.inv180`、`ESStreamLifeH2.inv180_h2` | INV180：正常路径投影为 ES-VI-E2-A 的执行，`Concl280` 对投影成立 | `cl`、翻译合同、`FinC` |
| `ESStreamResp.RInv`、`ESStreamResp.rinv_init`、`ESStreamResp.rinv_step`、`ESStreamResp.rinv_run`、`ESStreamResp.rinv_reach` | INV181、INV189：请求与响应的联合不变量，每步保持，任意有限执行成立 | 保守策略、六条合同、`EfC` |
| `ESStreamResp.deliv_owner`、`ESStreamResp.deliv_step` | INV182：投递的响应属于唯一的请求，此后不变 | 同上 |
| `ESStreamResp.resp_no_request`、`ESStreamResp.rl_keeps` | INV183–INV185：响应事件不改请求侧；请求侧事件（含中止）不改响应事实，后端提交只延长 | 无；不变量 |
| `ESStreamResp.reuse_both`、`ESStreamResp.closed_both`、`ESStreamLife.stream_frozen` | INV186、INV187：复用需要两侧完成；关闭的代两侧冻结 | 不变量 |
| `ESStreamLifeH2.ivfin2` | INV188：实例的 `IVFin` 对每个配置成立 | 无 |
| `ESStreamResp.inv190` | INV190：请求侧是 E2-B 的执行，`Concl290` 成立 | 同 INV181 |
| `ESXRoute.XRInv`、`ESXRoute.xrinv_init` | INV191：转发项的流是对应交出响应的路由 | ES250 的前提 |
| `ESXRoute.route_chain` | INV192、INV193：唯一来源提交，反向映射恢复原始流 | 同上 |
| `ESXRoute.route_interim` | INV194：信息响应保持归属 | 同上 |
| `ESXRoute.fwd_final_once` | INV195：每流至多一项最终响应 | 同上 |
| `ESStreamRoute.fwd_keeps` | INV196：转发不改变请求与响应事实 | E2-C 的前提 |
| `ESXRoute.term_no_delivery` | INV197：终止的流没有新的投递 | ES250 的前提 |
| `ESXRoute.fwd_isolation` | INV198：跨连接与跨代隔离 | 同上 |
| `ESXRoute.xrinv_reach`、`ESStreamRoute.srinv_reach` | INV199：有限执行保持不变量 | 同上 |
| `ESXRoute.es310` | INV200：接入 ES310，复用 `XInv` | 同上 |
| `ESXResp.YInv`、`ESXResp.yinv_init` | INV201：转发、发送与帧日志的联合不变量 | ES250 的前提 |
| `ESXResp.sends_run`、`ESXResp.gen_key` | INV202：发送保持提交身份与流身份 | 同上 |
| `ESRespConv.cv_status` | INV203：状态码保持 | 无 |
| `ESRespConv.kept_up` | INV204：保留字段保持 | 无 |
| `ESRespConv.cv_frames_body`、`ESXResp.deliv_source` | INV205：正文与长度保持 | ES250 的前提 |
| `ESRespConv.cv_head`、`ESRespConv.cv_none` | INV206：特殊响应遵守方法上下文 | 无 |
| `ESRespConv.cv_realize` | INV207：分帧不改变内容 | 编码与解码状态一致 |
| `ESXResp.deliv_source` | INV208：实际交付满足 ES310 路由 | ES250 的前提 |
| `ESXResp.yinv_reach` | INV209：有限执行保持不变量 | 同上 |
| `ESXResp.es320` | INV210：ES320 复用 ES230、ES240、ES310 | 同上 |
| `ESXSync.CSync`、`ESXSync.YSync` | INV211：编解码同步不变式 | ES250 的前提、契约 |
| `ESXSync.planx`、`ESXSync.itx_in`、`ESXSync.planx_some` | INV212：已编码字段块有唯一来源 | 同上 |
| `ESXSync.CSync` | INV213：在途字段块保持连接顺序 | 同上 |
| `ESXSync.rpc_app`、`ESXSync.rpc_sids` | INV214：分段重放不改变解码，DATA 不改变解码器状态 | 无 |
| `ESXSync.sid_other`、`ESXSync.csync_recv` | INV215：共享解码器不破坏字段归属 | 同上 |
| `ESXSync.csync_recv`、`ESXSync.csync_lift` | INV216：丢弃与重置路径保持必要的状态更新 | 同上 |
| `ESXSync.keys_fresh`、`ESXSync.csync_lift` | INV217：新连接代从初始状态开始 | 同上 |
| `ESXSync.es330` | INV218：交付保持状态码、正文、字段与 trailers | 同上、`info_st` |
| `ESXSync.ysync_reach` | INV219：有限执行保持不变量 | 同上 |
| `ESXSync.es330_main` | INV220：接到 ES330 并加强 ES320 | 同上 |
| `ESXStream.ZInv`、`ESXStream.zinv_init`、`ESXStream.zinv_step` | INV221：流式与 HTTP/2 帧执行的联合不变式 | ES300 的合同、ES330 的契约 |
| `ESXStream.ZCore`、`ESXStream.es332` | INV222：提交身份与流式请求身份唯一对应 | 同上 |
| `ESXStream.es333` | INV223：方法上下文一致 | 同上、`HvC` |
| `ESXStream.es334`、`ESXStream.Kept` | INV224：正文推进与 DATA 投影一致 | 同上 |
| `ESXStream.es335` | INV225：正常响应转换保持来源与语义 | 同上、`info_st` |
| `ESXStream.es336` | INV226：提前响应来源唯一且不产生伪提交 | 同上 |
| `ESXStream.es337` | INV227：流式路径上的编解码同步 | 同上 |
| `ESXStream.zabort_step`、`ESXStream.es338_abort` | INV228：重置与跨代交付隔离 | 同上 |
| `ESXStream.zinv_reach` | INV229：有限执行保持不变量 | 同上 |
| `ESXStream.es340` | INV230：接到 ES340 | 同上 |
| `ESE2E.EndToEndSafe`、`ESE2E.Safe7` | INV231：两条路径共用的端到端不变式 | 定义 |
| `ESE2E.es342_buffered`、`ESE2E.es342_streaming` | INV232：原始提交唯一 | 各路径的前提 |
| `ESE2E.es342_buffered`、`ESE2E.es342_streaming` | INV233：后端提交来源唯一 | 同上 |
| `ESE2E.deliv_bidir` | INV234：正向与反向身份一致 | 无 |
| `ESE2E.es345`、`ESE2EBody.body_reach`、`ESE2EBody.es345_body` | INV235：请求语义；流式正常路径正文完整相等，除非流的请求已变坏 | 各路径的前提 |
| `ESE2E.EndToEndSafe` | INV236：响应语义与编解码同步 | 同上 |
| `ESE2E.es347_once_buffered`、`ESE2E.es347_once_streaming` | INV237：至多一次最终交付 | 同上 |
| `ESE2E.es347_abort_streaming`、`ESE2E.es347_send_buffered` | INV238：提前响应、中止与跨代隔离 | 同上 |
| `ESE2E.es350_buffered`、`ESE2E.es350_streaming` | INV239：有限执行保持不变量 | 同上 |
| `ESE2E.es350`、`ESE2E.E2EContracts`、`ESE2EWitness.contracts` | INV240：接到 ES350，依赖审计 | `E2EContracts` |
| `ESFinal.inv_final` | INV-F：INV v1.0 统一入口，两条路径上 `YInv`、`YSync`、`ZInv`、`VBody` 在每个可达状态成立 | `E2EContracts` |
