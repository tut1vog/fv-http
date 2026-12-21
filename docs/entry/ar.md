<!-- entry roadmap-done 1900 -->
| 统一证明资产登记 AR-I（AR01–AR10） | 完成：现有 26 份索引与 9 个证据等级体系的盘点（`scripts/ar-audit.py`）；机器可读 Schema（`registry/schema.json`：稳定编号、全限定名、源码与版本、陈述、四维证明状态、可信前提、可计算性、保证范围、证据等级引用）；13 条研究线 31 条试点登记；30 条首次经 `rocqchk` 独立重检并逐条 `Print Assumptions` 为 Closed，VST 单元如实记为 UNKNOWN；校验器与 59 个负向测试。不新增定理，不改冻结内容 | [`ar-i.md`](ar-i.md)、[`asset-registry.md`](asset-registry.md) |
| 可信前提依赖图 AR-II（AR11–AR20）与 AR-F01、AR-F02 | 完成：CI 证据分为 `CI_VERIFIED` / `CI_REFERENCED` 并与作业名、提交、结论、检查对象绑定（`registry/evidence/ci-runs.json`、`scripts/ar-ci.py`）；机器证据带输入指纹，分 FRESH / STALE / UNKNOWN 并保留历史；统计改为生成（登记 31 条、条目所在模块 31、`rocqchk` 直接检查 30、连同依赖 1330）；依赖图（`scripts/ar-graph.py`）：证明依赖、陈述的定义展开、显式前提、语义层（`registry/graph/semantic.json`）的模型、精化与外部证据；31 条资产各自机器回答八个问题（`registry/graph/trust-base.json`）；信任不沿依赖传播。不新增定理，不改冻结内容 | [`ar-ii.md`](ar-ii.md) |
| 实证证据登记 AR-III（AR21–AR30）与 AR-F03、AR-F04 | 完成：精化关系的必要条件由证明它的条目的信任项推出，删去、替换、缩减条件都被拒绝，不完整时为 UNKNOWN（AR-F03）；8 条没有假设节点的信任项各自处置（2 关联、1 范围说明、1 已消除、4 未解决），且不能从摘要中消失（AR-F04）；外部证据登记表（`registry/evidence/external.json`、`scripts/ar-evidence.py`）：33 条证据、27 条分层主张（形式化、模型、实现、系统）、2 条冲突，证据带引用指纹、适用版本、可复现状态与生命周期；主张状态与独立性由校验器计算（共同来源、派生记录、共用人工解释、模型自生成、共享未证明前提）；依赖图的证据节点改由登记表生成，更正了 AR-II 的两处证据误挂；66 个负向与性质用例（含审查后的 AR-F05 冲突解释不决定当前状态、AR-F06 派生前提的显式组合规则）。不新增定理，不改冻结内容，不做新实测 | [`ar-iii.md`](ar-iii.md) |
| 证据一致性与持续审计 AR-IV（AR31–AR40） | 完成：跨资产、前提、证据、主张与文档的全局一致性规则（`scripts/ar-delta.py check`）；从改动的源码、定义与证据反向计算受影响的资产，分证明、语义、证据三条路径传播，并分层给出证明事实、模型结论、实现对应是否需要重做；引用完整性与入口文档数目的核对；两个提交之间可信状态的比较、重跑计划与 FAIL / REVIEW / INFO 三档门禁（PR 上自动运行，只有 FAIL 让 CI 失败，主动降级不失败）；17 个组合变异用例；PR 级可信度变化报告。开发中实际捕获 main 上 EX 线改动使 nginx 单元的 CI 证据过期，已改引新作业。不新增定理，不改冻结内容 | [`ar-iv.md`](ar-iv.md) |

<!-- entry roadmap-evidence 800 -->
| 证明资产登记 AR-FINAL | 综合验收与冻结；在 nginx 单元的 CI 作业中采集 VST 结论的依赖与 `Print Assumptions`；为 SINGLE_SOURCE 与 NOT_INDEPENDENT 的主张标明缺少哪类独立来源；在历史 PR 上回放变更审计后再决定是否据此跳过长作业，再决定是否扩大登记规模 | VST 单元的依赖、公理与陈述含义为 UNKNOWN；4 条信任项 UNRESOLVED；27 条主张中只有 4 条 SUPPORTED，系统层主张都没有部署证据 |

<!-- entry architecture-relations 6750 -->
| 证明资产登记 AR → 各研究线 | 登记（无新定理） | `registry/assets.json`、`scripts/ar-check.py`；[`asset-registry.md`](asset-registry.md)、[`ar-i.md`](ar-i.md) | 统一键（编号、全限定名、源码指针、版本）；陈述由校验器从源码重算，证据等级引用原体系并到原文件核对，不复制、不重新评级；保证范围没有「真实实现」这一取值 |
| 证明资产登记 AR-II → 各研究线 | 依赖图（无新定理） | `scripts/ar-graph.py`、`registry/graph/`；[`ar-ii.md`](ar-ii.md) | 证明与陈述依赖只取自 Rocq（`Print All Dependencies`、定义展开），模块导入不算依赖；模型、精化与假设只登记各研究线文档已写明的关系并核对原文；精化状态由证明它的登记条目计算；等级、CLOSED、外部证据与旧版本证据都不沿依赖传播 |
| 证明资产登记 AR-III → EV、规范验证、nginx 实现 | 证据登记（无新定理） | `registry/evidence/external.json`、`scripts/ar-evidence.py`；[`ar-iii.md`](ar-iii.md) | 引用 EV 冻结记录与各研究线原文并以内容指纹核对，不复制、不重新评价；与 EV 最终评价不一致只能登记冲突；证据类型不排名，只限定能支持哪一层主张；证据不改变依赖图中假设的 ASSUMED |
| 证明资产登记 AR-IV → 全部 AR 登记、CI | 持续审计（无新定理） | `scripts/ar-delta.py`；[`ar-iv.md`](ar-iv.md) | 只比较三套登记已经算出的状态，不重新评价证据；实现对应证据失效只暂停实现层保证，不撤回内核检查过的证明事实；门禁只让「声称超过依据」的变化失败 |

<!-- entry limitations-scope 3000 -->
| AR-I | 只登记 31 条（试点）、只覆盖 fv-http；前提的机械读法是语法层的，不展开定义；可计算性只机器检查必要条件；独立内核检查（`rocqchk`）与机器证据来自本地采集，CI 中由 `ar-collect.py --check` 复核；VST 单元的内核与公理状态为 UNKNOWN | [`ar-i.md`](ar-i.md) 第 6 节 |
| AR-II | 只对 31 条登记建图；定义展开止于库名字；陈述到达语义锚点不区分依赖方式；VST 单元的依赖与公理为 UNKNOWN；CI 记录的新鲜度只按作业检查对象中的文件判断（8 条没有假设节点的信任项已由 AR-F04 处置，其中 4 条仍未解决） | [`ar-ii.md`](ar-ii.md) 第 9 节 |
| AR-III | 只登记与 31 条试点有关的证据（EV 事实 5/64、评价 8/81、验证方法 4/9、nginx 差分单元 1/12）；来源独立性按发布方判断；版本按字符串比对，不解析范围；证据类型与关系是人工判断，校验器只查一致性；没有部署证据，系统层主张都不被支持 | [`ar-iii.md`](ar-iii.md) 第 12 节 |
| AR-IV | 影响分析按文件与模块名保守传播，不比较定义本体；VST 单元只经 CI 检查对象参与；重跑计划只是建议，CI 仍全量运行；声明一致性只核对固定句式的数目 | [`ar-iv.md`](ar-iv.md) 第 11 节 |

<!-- entry theorems-lines 2800 -->

## 26. 统一证明资产登记 AR-I（AR01–AR10）、可信前提依赖图 AR-II（AR11–AR20）、实证证据登记 AR-III（AR21–AR30）与持续审计 AR-IV（AR31–AR40）

AR-I 不新增定理。本索引中各研究线主干结论的一部分（31 条）登记在 [`registry/assets.json`](../registry/assets.json)：每条记录全限定名、源码位置、完整陈述（含 Section 上下文与内核打印陈述）、编译 / 独立内核检查 / 公理审计三种证明状态及其机器证据、逐前提的可信基分类、可计算性与已有证据等级的引用。规则见 [`asset-registry.md`](asset-registry.md)，阶段报告见 [`ar-i.md`](ar-i.md)。

AR-II 同样不新增定理。它为这 31 条建立依赖图，并对每条给出机器答案（[`registry/graph/trust-base.json`](../registry/graph/trust-base.json)）：完整陈述；实际依赖的定义与定理；逻辑公理；显式前提；陈述展开后依赖的未证明模型与实现对应假设；其中哪些有独立证据；证据适用的版本；仍为 UNKNOWN 的项。`python3 scripts/ar-graph.py explain <编号或名字>` 打印同样的内容。阶段报告见 [`ar-ii.md`](ar-ii.md)。

AR-III 也不新增定理。精化关系 `REFINES` 的状态现在只有在必要条件（由证明它的条目的信任项推出）确认完整时才可能是 PROVED。外部证据登记在 [`registry/evidence/external.json`](../registry/evidence/external.json)，每条证据回答八个问题（来源、支持或反驳的主张、适用版本、依赖、独立性、有效性、可复核性、冲突）；主张分为形式化、模型、实现、系统四层，状态由 `scripts/ar-evidence.py` 计算，没有 PROVED 一档。例如「Pingora 0.5.0 修复了缓存命中走私」只有 Cloudflare 一个来源（SINGLE_SOURCE），「K3 就是走私」的支持都建立在同一份人工编码上（NOT_INDEPENDENT），系统层主张都不被支持。阶段报告见 [`ar-iii.md`](ar-iii.md)。

AR-IV 也不新增定理。`scripts/ar-delta.py` 把三套登记连成持续审计：改动后算出受影响的资产，并区分证明事实（内核检查过的定理不因外部证据失效而失效）、模型结论与实现对应（证据失效时暂停实现层保证）；PR 上自动生成可信度变化报告并按 FAIL / REVIEW / INFO 门禁。阶段报告见 [`ar-iv.md`](ar-iv.md)。

<!-- entry guide-paths 7900 -->

### 证明资产登记

1. [`asset-registry.md`](asset-registry.md)：登记表的字段、证明状态的四个维度（源码、编译、独立内核检查、公理审计）为什么分开、可信前提与可计算性的分类、各证据等级体系怎样原样引用。
2. [`ar-i.md`](ar-i.md)：现有索引的盘点、31 条试点、`rocqchk` 重检结果与局限。
3. [`ar-ii.md`](ar-ii.md)：依赖图的节点与边、哪些边只能来自机器证据、信任为什么不沿依赖传播、CI 证据与新鲜度规则、试点发现。
4. [`ar-iii.md`](ar-iii.md)：精化条件的完整性、信任项的处置、外部证据登记表的结构、主张分层与状态、独立性怎样计算、生命周期与冲突。
5. [`ar-iv.md`](ar-iv.md)：全局一致性规则、改动影响怎样沿证明、语义、证据三条路径传播、门禁的三档、PR 报告怎样读。
6. 查一条结论时，先运行 `python3 scripts/ar-graph.py explain <编号或名字>` 看它依赖什么、哪些前提没有证明、各假设有哪些证据；再用 `python3 scripts/ar-evidence.py explain <证据或主张编号>` 看某条证据从哪来、是否独立、是否仍有效；最后在 `registry/assets.json` 中按 `evidence_levels` 与 `indexes` 回到各研究线的原始记录。
