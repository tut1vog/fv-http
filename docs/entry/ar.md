<!-- entry roadmap-done 1900 -->
| 统一证明资产登记 AR-I（AR01–AR10） | 完成：现有 26 份索引与 9 个证据等级体系的盘点（`scripts/ar-audit.py`）；机器可读 Schema（`registry/schema.json`：稳定编号、全限定名、源码与版本、陈述、四维证明状态、可信前提、可计算性、保证范围、证据等级引用）；13 条研究线 31 条试点登记；30 条首次经 `rocqchk` 独立重检并逐条 `Print Assumptions` 为 Closed，VST 单元如实记为 UNKNOWN；校验器与 59 个负向测试。不新增定理，不改冻结内容 | [`ar-i.md`](ar-i.md)、[`asset-registry.md`](asset-registry.md) |

<!-- entry roadmap-evidence 800 -->
| 证明资产登记 AR-II | 批量导入冻结清单中的主陈述（ES、INV、IL、PS-III），把 `rocqchk` 推广为各研究线的常规检查，为 VST 单元采集公理审计；决定 SD-L 与 EV-SCOPE 不一致时是否在原体系中协调 | 证明状态只有「在 Print Assumptions 名单里」一种；Qed、编译、独立内核检查与公理审计未区分 |

<!-- entry architecture-relations 6750 -->
| 证明资产登记 AR → 各研究线 | 登记（无新定理） | `registry/assets.json`、`scripts/ar-check.py`；[`asset-registry.md`](asset-registry.md)、[`ar-i.md`](ar-i.md) | 统一键（编号、全限定名、源码指针、版本）；陈述由校验器从源码重算，证据等级引用原体系并到原文件核对，不复制、不重新评级；保证范围没有「真实实现」这一取值 |

<!-- entry limitations-scope 3000 -->
| AR-I | 只登记 31 条（试点）、只覆盖 fv-http；前提的机械读法是语法层的，不展开定义；可计算性只机器检查必要条件；独立内核检查（`rocqchk`）与机器证据来自本地采集，CI 中由 `ar-collect.py --check` 复核；VST 单元的内核与公理状态为 UNKNOWN | [`ar-i.md`](ar-i.md) 第 6 节 |

<!-- entry theorems-lines 2800 -->

## 26. 统一证明资产登记 AR-I（AR01–AR10）

AR-I 不新增定理。本索引中各研究线主干结论的一部分（31 条）登记在 [`registry/assets.json`](../registry/assets.json)：每条记录全限定名、源码位置、完整陈述（含 Section 上下文与内核打印陈述）、编译 / 独立内核检查 / 公理审计三种证明状态及其机器证据、逐前提的可信基分类、可计算性与已有证据等级的引用。规则见 [`asset-registry.md`](asset-registry.md)，阶段报告见 [`ar-i.md`](ar-i.md)。

<!-- entry guide-paths 7900 -->

### 证明资产登记

1. [`asset-registry.md`](asset-registry.md)：登记表的字段、证明状态的四个维度（源码、编译、独立内核检查、公理审计）为什么分开、可信前提与可计算性的分类、各证据等级体系怎样原样引用。
2. [`ar-i.md`](ar-i.md)：现有索引的盘点、31 条试点、`rocqchk` 重检结果与局限。
3. 查一条结论时，在 `registry/assets.json` 中按全限定名找到条目，再按其中的 `evidence_levels` 与 `indexes` 回到各研究线的原始记录。
