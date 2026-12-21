<!-- entry roadmap-done 1900 -->
| 统一证明资产登记 AR-I（AR01–AR10） | 完成：现有 26 份索引与 9 个证据等级体系的盘点（`scripts/ar-audit.py`）；机器可读 Schema（`registry/schema.json`：稳定编号、全限定名、源码与版本、陈述、四维证明状态、可信前提、可计算性、保证范围、证据等级引用）；13 条研究线 31 条试点登记；30 条首次经 `rocqchk` 独立重检并逐条 `Print Assumptions` 为 Closed，VST 单元如实记为 UNKNOWN；校验器与 59 个负向测试。不新增定理，不改冻结内容 | [`ar-i.md`](ar-i.md)、[`asset-registry.md`](asset-registry.md) |
| 可信前提依赖图 AR-II（AR11–AR20）与 AR-F01、AR-F02 | 完成：CI 证据分为 `CI_VERIFIED` / `CI_REFERENCED` 并与作业名、提交、结论、检查对象绑定（`registry/evidence/ci-runs.json`、`scripts/ar-ci.py`）；机器证据带输入指纹，分 FRESH / STALE / UNKNOWN 并保留历史；统计改为生成（登记 31 条、条目所在模块 31、`rocqchk` 直接检查 30、连同依赖 1330）；依赖图（`scripts/ar-graph.py`）：证明依赖、陈述的定义展开、显式前提、语义层（`registry/graph/semantic.json`）的模型、精化与外部证据；31 条资产各自机器回答八个问题（`registry/graph/trust-base.json`）；信任不沿依赖传播。不新增定理，不改冻结内容 | [`ar-ii.md`](ar-ii.md) |
| 实证证据登记 AR-III（AR21–AR30）与 AR-F03、AR-F04 | 完成：精化关系的必要条件由证明它的条目的信任项推出，删去、替换、缩减条件都被拒绝，不完整时为 UNKNOWN（AR-F03）；8 条没有假设节点的信任项各自处置（2 关联、1 范围说明、1 已消除、4 未解决），且不能从摘要中消失（AR-F04）；外部证据登记表（`registry/evidence/external.json`、`scripts/ar-evidence.py`）：{{ar.evidence}} 条证据、{{ar.claims}} 条分层主张（形式化、模型、实现、系统）、{{ar.conflicts}} 条冲突，证据带引用指纹、适用版本、可复现状态与生命周期；主张状态与独立性由校验器计算（共同来源、派生记录、共用人工解释、模型自生成、共享未证明前提）；依赖图的证据节点改由登记表生成，更正了 AR-II 的两处证据误挂；66 个负向与性质用例（含审查后的 AR-F05 冲突解释不决定当前状态、AR-F06 派生前提的显式组合规则）。不新增定理，不改冻结内容，不做新实测 | [`ar-iii.md`](ar-iii.md) |
| 证据一致性与持续审计 AR-IV（AR31–AR40） | 完成：跨资产、前提、证据、主张与文档的全局一致性规则（`scripts/ar-delta.py check`）；从改动的源码、定义与证据反向计算受影响的资产，分证明、语义、证据三条路径传播，并分层给出证明事实、模型结论、实现对应是否需要重做；引用完整性与入口文档数目的核对；两个提交之间可信状态的比较、重跑计划与 FAIL / REVIEW / INFO 三档门禁（PR 上自动运行，只有 FAIL 让 CI 失败，主动降级不失败）；17 个组合变异用例（AR-F07 后为 24 个）；PR 级可信度变化报告。开发中实际捕获 main 上 EX 线改动使 nginx 单元的 CI 证据过期，已改引新作业。不新增定理，不改冻结内容 | [`ar-iv.md`](ar-iv.md) |
| 综合验收与冻结 AR-FINAL（AR-F07–AR-F16），AR v1.0 | 完成：条件集合的变化在状态与等级不变时也独立比较，删除或替换必要条件而没有依赖路径上有效的消除记录为 FAIL，新增条件为 REVIEW（AR-F07）；条件消除只有一套判定，状态计算、校验器与 C10、C16 共用，自由文本条件须由依据主张声明对应，跨层派生只能由实现层主张消除（AR-F15）；从资产贯穿登记、依赖图、证据登记与门禁的追溯与联合审计（`scripts/ar-final.py`，31 条资产 FAIL 0）；#415、#423 两个真实 PR 与三个反事实改动的回放全部识别；顺序无关、重复与失效证据不增强、条件保留等 6 条性质的随机测试；证据边界清单；四类研究结论（Profile 表达能力、实现一致性、ES 适用性、SD 安全性质）的登记格式与 9 条试点，级别只能计算，模型结论不会自动升级为实现保证；消费接口 ar/1（`scripts/ar-query.py`、`registry/interface.json`）与兼容性检查，七类编号不删除、不复用、不悄悄改绑，确需调整时登记只增不减、整条不可变的迁移记录（AR-F16，v1.0.1 补上结论编号的语义身份与迁移原因的不可变）；维护流程；AR v1.0 冻结声明。不新增定理，不改冻结内容，不扩大登记规模 | [`ar-final.md`](ar-final.md)、[`ar-interface.md`](ar-interface.md)、[`ar-maintenance.md`](ar-maintenance.md) |

<!-- entry roadmap-evidence 800 -->
| 证明资产登记（AR v1.0 之后） | 按维护流程登记新的研究结论与证据；可选地从 nginx-unit 作业产物读取 `audit.out` 作为 VST 单元公理维度的 CI 证据；在积累更多回放后再决定是否据重跑计划跳过长作业、是否扩大登记规模 | VST 单元的依赖、公理与陈述含义为 UNKNOWN；{{ar.unresolved_trust}} 条信任项 UNRESOLVED；{{ar.claims}} 条主张中只有 {{ar.supported_claims}} 条 SUPPORTED，系统层主张都没有部署证据；11 条实现对应假设没有机器证据 |

<!-- entry architecture-relations 6750 -->
| 证明资产登记 AR → 各研究线 | 登记（无新定理） | `registry/assets.json`、`scripts/ar-check.py`；[`asset-registry.md`](asset-registry.md)、[`ar-i.md`](ar-i.md) | 统一键（编号、全限定名、源码指针、版本）；陈述由校验器从源码重算，证据等级引用原体系并到原文件核对，不复制、不重新评级；保证范围没有「真实实现」这一取值 |
| 证明资产登记 AR-II → 各研究线 | 依赖图（无新定理） | `scripts/ar-graph.py`、`registry/graph/`；[`ar-ii.md`](ar-ii.md) | 证明与陈述依赖只取自 Rocq（`Print All Dependencies`、定义展开），模块导入不算依赖；模型、精化与假设只登记各研究线文档已写明的关系并核对原文；精化状态由证明它的登记条目计算；等级、CLOSED、外部证据与旧版本证据都不沿依赖传播 |
| 证明资产登记 AR-III → EV、规范验证、nginx 实现 | 证据登记（无新定理） | `registry/evidence/external.json`、`scripts/ar-evidence.py`；[`ar-iii.md`](ar-iii.md) | 引用 EV 冻结记录与各研究线原文并以内容指纹核对，不复制、不重新评价；与 EV 最终评价不一致只能登记冲突；证据类型不排名，只限定能支持哪一层主张；证据不改变依赖图中假设的 ASSUMED |
| 证明资产登记 AR-IV → 全部 AR 登记、CI | 持续审计（无新定理） | `scripts/ar-delta.py`；[`ar-iv.md`](ar-iv.md) | 只比较三套登记已经算出的状态，不重新评价证据；实现对应证据失效只暂停实现层保证，不撤回内核检查过的证明事实；门禁只让「声称超过依据」的变化失败 |
| 证明资产登记 AR-FINAL → P3、PES、主线、消费者 | 综合验收与接口（无新定理） | `scripts/ar-final.py`、`scripts/ar-query.py`、`registry/conclusions.json`、`registry/interface.json`；[`ar-final.md`](ar-final.md) | 四类研究结论的对应由 P3、PES 与主线建立，AR 只登记与审计；结论的级别只能计算，安全性质只经实现一致性记录取得实现层级别并取最弱依据；消费者经 ar/1 接口读取，同一主版本内只增不减 |

<!-- entry limitations-scope 3000 -->
| AR-I | 只登记 31 条（试点）、只覆盖 fv-http；前提的机械读法是语法层的，不展开定义；可计算性只机器检查必要条件；独立内核检查（`rocqchk`）与机器证据来自本地采集，CI 中由 `ar-collect.py --check` 复核；VST 单元的内核与公理状态为 UNKNOWN | [`ar-i.md`](ar-i.md) 第 6 节 |
| AR-II | 只对 31 条登记建图；定义展开止于库名字；陈述到达语义锚点不区分依赖方式；VST 单元的依赖与公理为 UNKNOWN；CI 记录的新鲜度只按作业检查对象中的文件判断（8 条没有假设节点的信任项已由 AR-F04 处置，其中 4 条仍未解决） | [`ar-ii.md`](ar-ii.md) 第 9 节 |
| AR-III | 只登记与 31 条试点有关的证据（EV 事实 5/64、评价 8/81、验证方法 4/9、nginx 差分单元 1/12）；来源独立性按发布方判断；版本按字符串比对，不解析范围；证据类型与关系是人工判断，校验器只查一致性；没有部署证据，系统层主张都不被支持 | [`ar-iii.md`](ar-iii.md) 第 12 节 |
| AR-IV | 影响分析按文件与模块名保守传播，不比较定义本体；VST 单元只经 CI 检查对象参与；重跑计划只是建议，CI 仍全量运行；声明一致性只核对固定句式的数目 | [`ar-iv.md`](ar-iv.md) 第 11 节 |
| AR-FINAL | 规模维持 31 条试点与 9 条结论记录；条件的「缩减」只能按文字变化识别为替换；已合并历史中没有条件变化与引用断裂的实例，这两类以反事实改动回放；VST 单元的依赖、公理与内核仍为 UNKNOWN（CI 日志只有允许清单比对的摘要）；AR 脚本本身没有形式化验证 | [`ar-final.md`](ar-final.md) 第 10 节 |

<!-- entry theorems-lines 2800 -->

## 26. 统一证明资产登记 AR-I（AR01–AR10）、可信前提依赖图 AR-II（AR11–AR20）、实证证据登记 AR-III（AR21–AR30）、持续审计 AR-IV（AR31–AR40）与综合验收 AR-FINAL（AR v1.0）

AR-I 不新增定理。本索引中各研究线主干结论的一部分（31 条）登记在 [`registry/assets.json`](../registry/assets.json)：每条记录全限定名、源码位置、完整陈述（含 Section 上下文与内核打印陈述）、编译 / 独立内核检查 / 公理审计三种证明状态及其机器证据、逐前提的可信基分类、可计算性与已有证据等级的引用。规则见 [`asset-registry.md`](asset-registry.md)，阶段报告见 [`ar-i.md`](ar-i.md)。

AR-II 同样不新增定理。它为这 31 条建立依赖图，并对每条给出机器答案（[`registry/graph/trust-base.json`](../registry/graph/trust-base.json)）：完整陈述；实际依赖的定义与定理；逻辑公理；显式前提；陈述展开后依赖的未证明模型与实现对应假设；其中哪些有独立证据；证据适用的版本；仍为 UNKNOWN 的项。`python3 scripts/ar-graph.py explain <编号或名字>` 打印同样的内容。阶段报告见 [`ar-ii.md`](ar-ii.md)。

AR-III 也不新增定理。精化关系 `REFINES` 的状态现在只有在必要条件（由证明它的条目的信任项推出）确认完整时才可能是 PROVED。外部证据登记在 [`registry/evidence/external.json`](../registry/evidence/external.json)，每条证据回答八个问题（来源、支持或反驳的主张、适用版本、依赖、独立性、有效性、可复核性、冲突）；主张分为形式化、模型、实现、系统四层，状态由 `scripts/ar-evidence.py` 计算，没有 PROVED 一档。例如「Pingora 0.5.0 修复了缓存命中走私」只有 Cloudflare 一个来源（SINGLE_SOURCE），「K3 就是走私」的支持都建立在同一份人工编码上（NOT_INDEPENDENT），系统层主张都不被支持。阶段报告见 [`ar-iii.md`](ar-iii.md)。

AR-IV 也不新增定理。`scripts/ar-delta.py` 把三套登记连成持续审计：改动后算出受影响的资产，并区分证明事实（内核检查过的定理不因外部证据失效而失效）、模型结论与实现对应（证据失效时暂停实现层保证）；PR 上自动生成可信度变化报告并按 FAIL / REVIEW / INFO 门禁。阶段报告见 [`ar-iv.md`](ar-iv.md)。

AR-FINAL 也不新增定理，并把登记冻结为 AR v1.0。它修正了条件集合的审计（状态与等级不变而删去必要条件现在被拒绝，除非有当前有效的消除记录），把四个阶段连成一次追溯（`python3 scripts/ar-final.py trace <编号>`），在历史 PR 上回放审计，用随机性质测试检查状态推理（顺序无关、重复与失效证据不增强、条件保留），并给出四类研究结论的登记格式：Profile 表达能力、Profile 实现一致性、ES 执行语义适用性与 SD 安全性质。结论的级别只能计算，例如 nginx 实现状态机上的无走私（`ARCN-SD-03`）是模型级结论，经 `ARCN-CONF-01` 应用到真实 nginx 时实现层级别为 UNKNOWN，因为真实 C 到规格的那一段精化仍是 UNKNOWN。消费者通过 `python3 scripts/ar-query.py` 读取。阶段报告见 [`ar-final.md`](ar-final.md)。

<!-- entry guide-paths 7900 -->

### 证明资产登记

1. [`asset-registry.md`](asset-registry.md)：登记表的字段、证明状态的四个维度（源码、编译、独立内核检查、公理审计）为什么分开、可信前提与可计算性的分类、各证据等级体系怎样原样引用。
2. [`ar-i.md`](ar-i.md)：现有索引的盘点、31 条试点、`rocqchk` 重检结果与局限。
3. [`ar-ii.md`](ar-ii.md)：依赖图的节点与边、哪些边只能来自机器证据、信任为什么不沿依赖传播、CI 证据与新鲜度规则、试点发现。
4. [`ar-iii.md`](ar-iii.md)：精化条件的完整性、信任项的处置、外部证据登记表的结构、主张分层与状态、独立性怎样计算、生命周期与冲突。
5. [`ar-iv.md`](ar-iv.md)：全局一致性规则、改动影响怎样沿证明、语义、证据三条路径传播、门禁的三档、PR 报告怎样读。
6. [`ar-final.md`](ar-final.md)：条件集合审计、四阶段追溯、历史回放、四类研究结论、证据边界、可信基、剩余局限与 AR v1.0 冻结声明；[`ar-interface.md`](ar-interface.md)：查询命令与兼容性规则；[`ar-maintenance.md`](ar-maintenance.md)：新增资产、更新证据、复核语义关系与版本迁移的流程。
7. 查一条结论时，先运行 `python3 scripts/ar-query.py asset <编号>`（或 `ar-final.py trace`）一次看到四个阶段；需要细节时运行 `python3 scripts/ar-graph.py explain <编号或名字>` 看它依赖什么、哪些前提没有证明、各假设有哪些证据；再用 `python3 scripts/ar-evidence.py explain <证据或主张编号>` 看某条证据从哪来、是否独立、是否仍有效；最后在 `registry/assets.json` 中按 `evidence_levels` 与 `indexes` 回到各研究线的原始记录。
