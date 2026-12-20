<!-- 请求走私定义 SD：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry readme-results 100 -->
- **与协议无关的走私定义（SD v1.0，冻结）。** 一跳走私是读方提交的请求不能归属任何写方报文，或者两次提交共用一个起点（`BoundaryViolation`）；链级走私是某一跳发生走私（`ChainSmuggling`）。这个定义在良构 HTTP/1.1 上与经典的 K3 定义等价（`SDConsolidate.h1_msg_boundary`），所以是保守扩展；它是请求完整性违反的真子类（`SDConsolidate.corruption_strict`）。总结见 [`docs/smuggling-theory-summary.md`](docs/smuggling-theory-summary.md)。

<!-- entry readme-proved 500 -->
  - SD v1.0 的 38 条核心定理；

<!-- entry roadmap-done 500 -->
| 请求走私定义 SD（SD01–SD176） | v1.0 冻结，转入维护 | [`smuggling-theory-summary.md`](smuggling-theory-summary.md) |

<!-- entry limitations-trusted 1000 -->
| SD 分支 | 读方契约、前端解码、中间节点与后端规范 | [`smuggling-trusted-base.md`](smuggling-trusted-base.md) |

<!-- entry limitations-obligations 300 -->
| O2 | SD v1.0 的定义覆盖现实中被称为走私的现象 | 部分：SD 刻画现象层；¬`HopSI` 与 RFC 9112 §11.2、PortSwigger、T-Reqs、Gudifu 的定义有条件对应（C 级），¬`Exclusive`（`DupRead`）没有外部文献支持，是规范扩展；CWE-444 更宽；对于违反既定内容保持策略的字段差异，边界完整性本身不足以保证请求内容完整性（O2.4 部分成立，策略范围见 O11）。DA 阶段已闭合，但 O2 没有全部闭合：O2.1 有条件（C 级），O2.2 已证明，O2.3 按来源开放，O2-r 待外部审阅。从 S 到各来源的包含（O2.3）是开放的解释性命题；读法是否代表作者原意需要专家审阅（O2-r，审阅规范见 [`da-external-v2.md`](da-external-v2.md) 第 8 节）。`kettle-mapping.md` 只是覆盖证据 |

<!-- entry limitations-scope 600 -->
| SD v1.0 | 生命周期需要 `ChainIntegrityFull`，`ChainIntegrity3` 不够；内容保证只到规范化层级；SD 自身的执行模型是一对一立即转发 | [`smuggling-core-v1.md`](smuggling-core-v1.md) 第 6 节 |

<!-- entry architecture-graph 1100 -->
    H["请求走私定义 SD v1.0（冻结）<br/>BoundaryViolation、ChainSmuggling"] -->|已证：h1_msg_boundary 等| I["安全性质<br/>边界、请求完整性、生命周期"]

<!-- entry architecture-relations 4600 -->
| SD v1.0 → 安全性质 | 已证 | `SDConsolidate.h1_msg_boundary`、`SDCore.no_smuggling_iff`、`SDAudit.boundary_not_integrity`、`SDConsolidate.ri_general` | 走私是请求完整性违反的真子类（`SDConsolidate.corruption_strict`） |

<!-- entry architecture-relations 4700 -->
| 组合 → 安全性质 | 已证 | `SDCoreJoint.h2_joint_full`、`SDCoreJoint.h3_joint_full`、`ImplSecure.impl_no_smuggle` | 前提是读写契约与中间节点、后端的 `HopSpec` |

<!-- entry architecture-relations 5000 -->
| 现实走私类别 → SD v1.0 | 概念（条件对应）；专家审阅待做（外部义务 O2-r） | `DAExternal.bv_iff_readings`、`DAExternal.core_readings`、`docs/da-external-v1.md`、`docs/da-external-v2.md`；`docs/kettle-mapping.md` 只是覆盖证据 | SD 刻画现象层。¬`HopSI` 与 RFC 9112 §11.2、PortSwigger、T-Reqs、Gudifu 的读法有条件对应；¬`Exclusive` 是身份唯一性扩展，无外部文献支持；CWE-444 更宽。读法是否代表作者原意不能由定理担保 |

<!-- entry architecture-frozen 500 -->
| SD v1.0 | `docs/smuggling-candidates-frozen.txt`，接口指纹在 `docs/smuggling-core-v1.md` | `scripts/check-sd.sh`、`scripts/sd-core.py --check` |

<!-- entry guide-concepts 900 -->
| 一跳走私 | `SDAudit.BoundaryViolation` | 某个读方报文不归属任何写方报文，或两个读方报文共用一个锚点 |

<!-- entry guide-concepts 1000 -->
| 链级走私 | `SDCore.ChainSmuggling` | 有限链上存在一跳 `BoundaryViolation` |

<!-- entry guide-concepts 1100 -->
| 请求完整性 | `SDAudit.RequestIntegrity` | 边界、端到端来源排他与内容保持；走私是它被违反的一种情形 |

<!-- entry guide-concepts 1200 -->
| 完整链性质 | `SDCore.ChainIntegrityFull` | 三跳链上的完整性加生命周期 |

<!-- entry guide-paths 600 -->

1. [`smuggling-theory-summary.md`](smuggling-theory-summary.md)：SD 的定义与六条主要结论，不需要读历次报告。

<!-- entry theorems-lines 500 -->

## 5. 请求走私定义 SD v1.0（冻结）

完整的 38 条清单与适用域在 [`smuggling-core-v1.md`](smuggling-core-v1.md) 第 2 节，由 `scripts/sd-core.py --check` 检查。这里只列主干。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SDSpec.smuggling_iff` | 报文违反 ⇔ 不满足冻结的 K3 定义 | 良构 H1 跳（`UWF`、`DWF`、`InRange`） |
| `SDConsolidate.h1_msg_boundary` | 良构 H1 上 K3 违反 ⇔ `BoundaryViolation`：新定义是保守扩展 | 同上 |
| `SDCore.h1_smuggling_chain` | 良构 H1 链上，链级走私 ⇔ 存在一跳违反 K3 | 每跳良构 |
| `SDCore.no_smuggling_iff` | ¬`ChainSmuggling` ⇔ 每跳 ¬`BoundaryViolation` | — |
| `SDAudit.boundary_not_integrity` | 边界违反蕴含请求完整性违反 | — |
| `SDConsolidate.corruption_strict` | 反方向不成立：走私是完整性违反的真子类 | 具体反例 |
| `SDConsolidate.ri_general` | `RequestIntegrity` ⇔ `Exclusive` ∧ `E2EExclusive` ∧ `CommitSemIntegrity` | — |
| `SDConsolidate.norm_not_sem`、`SDConsolidate.sem_not_norm` | 规范化保持与字段语义保持互不蕴含 | 具体反例 |
| `SDCore.ci3_not_life`、`SDCore.life_not_ci3` | 三跳完整性与生命周期互不蕴含 | 具体反例 |
| `SDCoreJoint.h2_joint_full`、`SDCoreJoint.h3_joint_full` | 每个可达 H2/H3 联合执行满足 `ChainIntegrityFull` 且无链级走私 | 读写契约、`rt_ok`、中间节点与后端的 `HopSpec` |
