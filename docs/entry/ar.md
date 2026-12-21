<!-- entry roadmap-done 1900 -->
| 统一证明资产登记 AR-I（AR01–AR10） | 完成：现有 26 份索引与 9 个证据等级体系的盘点（`scripts/ar-audit.py`）；机器可读 Schema（`registry/schema.json`：稳定编号、全限定名、源码与版本、陈述、四维证明状态、可信前提、可计算性、保证范围、证据等级引用）；13 条研究线 31 条试点登记；30 条首次经 `rocqchk` 独立重检并逐条 `Print Assumptions` 为 Closed，VST 单元如实记为 UNKNOWN；校验器与 59 个负向测试。不新增定理，不改冻结内容 | [`ar-i.md`](ar-i.md)、[`asset-registry.md`](asset-registry.md) |
| 可信前提依赖图 AR-II（AR11–AR20）与 AR-F01、AR-F02 | 完成：CI 证据分为 `CI_VERIFIED` / `CI_REFERENCED` 并与作业名、提交、结论、检查对象绑定（`registry/evidence/ci-runs.json`、`scripts/ar-ci.py`）；机器证据带输入指纹，分 FRESH / STALE / UNKNOWN 并保留历史；统计改为生成（登记 31 条、条目所在模块 31、`rocqchk` 直接检查 30、连同依赖 1330）；依赖图（`scripts/ar-graph.py`）：证明依赖、陈述的定义展开、显式前提、语义层（`registry/graph/semantic.json`）的模型、精化与外部证据；31 条资产各自机器回答八个问题（`registry/graph/trust-base.json`）；信任不沿依赖传播。不新增定理，不改冻结内容 | [`ar-ii.md`](ar-ii.md) |

<!-- entry roadmap-evidence 800 -->
| 证明资产登记 AR-III | 在 nginx 单元的 CI 作业中采集 VST 结论的依赖与 `Print Assumptions`；为没有假设节点的信任项补语义记录；定下语义层的维护方式后再决定是否扩大登记规模 | VST 单元的依赖、公理与陈述含义为 UNKNOWN；8 条信任项没有假设节点，其证据与版本只能答 UNKNOWN |

<!-- entry architecture-relations 6750 -->
| 证明资产登记 AR → 各研究线 | 登记（无新定理） | `registry/assets.json`、`scripts/ar-check.py`；[`asset-registry.md`](asset-registry.md)、[`ar-i.md`](ar-i.md) | 统一键（编号、全限定名、源码指针、版本）；陈述由校验器从源码重算，证据等级引用原体系并到原文件核对，不复制、不重新评级；保证范围没有「真实实现」这一取值 |
| 证明资产登记 AR-II → 各研究线 | 依赖图（无新定理） | `scripts/ar-graph.py`、`registry/graph/`；[`ar-ii.md`](ar-ii.md) | 证明与陈述依赖只取自 Rocq（`Print All Dependencies`、定义展开），模块导入不算依赖；模型、精化与假设只登记各研究线文档已写明的关系并核对原文；精化状态由证明它的登记条目计算；等级、CLOSED、外部证据与旧版本证据都不沿依赖传播 |

<!-- entry limitations-scope 3000 -->
| AR-I | 只登记 31 条（试点）、只覆盖 fv-http；前提的机械读法是语法层的，不展开定义；可计算性只机器检查必要条件；独立内核检查（`rocqchk`）与机器证据来自本地采集，CI 中由 `ar-collect.py --check` 复核；VST 单元的内核与公理状态为 UNKNOWN | [`ar-i.md`](ar-i.md) 第 6 节 |
| AR-II | 只对 31 条登记建图；定义展开止于库名字；陈述到达语义锚点不区分依赖方式；VST 单元的依赖与公理为 UNKNOWN；8 条信任项没有假设节点；CI 记录的新鲜度只按作业检查对象中的文件判断 | [`ar-ii.md`](ar-ii.md) 第 9 节 |

<!-- entry theorems-lines 2800 -->

## 26. 统一证明资产登记 AR-I（AR01–AR10）与可信前提依赖图 AR-II（AR11–AR20）

AR-I 不新增定理。本索引中各研究线主干结论的一部分（31 条）登记在 [`registry/assets.json`](../registry/assets.json)：每条记录全限定名、源码位置、完整陈述（含 Section 上下文与内核打印陈述）、编译 / 独立内核检查 / 公理审计三种证明状态及其机器证据、逐前提的可信基分类、可计算性与已有证据等级的引用。规则见 [`asset-registry.md`](asset-registry.md)，阶段报告见 [`ar-i.md`](ar-i.md)。

AR-II 同样不新增定理。它为这 31 条建立依赖图，并对每条给出机器答案（[`registry/graph/trust-base.json`](../registry/graph/trust-base.json)）：完整陈述；实际依赖的定义与定理；逻辑公理；显式前提；陈述展开后依赖的未证明模型与实现对应假设；其中哪些有独立证据；证据适用的版本；仍为 UNKNOWN 的项。`python3 scripts/ar-graph.py explain <编号或名字>` 打印同样的内容。阶段报告见 [`ar-ii.md`](ar-ii.md)。

<!-- entry guide-paths 7900 -->

### 证明资产登记

1. [`asset-registry.md`](asset-registry.md)：登记表的字段、证明状态的四个维度（源码、编译、独立内核检查、公理审计）为什么分开、可信前提与可计算性的分类、各证据等级体系怎样原样引用。
2. [`ar-i.md`](ar-i.md)：现有索引的盘点、31 条试点、`rocqchk` 重检结果与局限。
3. [`ar-ii.md`](ar-ii.md)：依赖图的节点与边、哪些边只能来自机器证据、信任为什么不沿依赖传播、CI 证据与新鲜度规则、试点发现。
4. 查一条结论时，先运行 `python3 scripts/ar-graph.py explain <编号或名字>` 看它依赖什么、哪些前提没有证明；再在 `registry/assets.json` 中按其中的 `evidence_levels` 与 `indexes` 回到各研究线的原始记录。
