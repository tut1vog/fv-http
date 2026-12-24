<!-- HTTP 语义完整性 SD-II：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1270 -->
- **HTTP 语义完整性 SD-II-A（SD201–SD210）：历史覆盖审查。** SD-II 要找一个在明确研究域内推出「没有语义失步」的安全性质；第一阶段只问需要保证什么。逐项审查 EVAL 冻结基准的 54 个单元（PH-46 响应头注入复审后重新纳入，PH-45、47、48 维持排除），研究范围内 47 个现象。SD 1.0 严格意义的 `COVERED` 为 0：17 个分帧类现象在写明的观察约定与提交条件下由定义直接识别（`CONDITIONAL`），缺的是由机制事实推出的对象与证据复核，不是定义；2 个响应方向现象部分识别；14 个是已确认的 `GAP`，全部落在 SD 1.0 的定义范围之外（12 个请求语义，PH-11 请求上下文，PH-42 响应归属），其中 PH-24 是 `SDConsolidate.corruption_strict` 的历史对应；14 个未决。没有发现 SD 1.0 在请求边界上的缺陷。七个初始维度保留四个：R1 边界（吸收来源）、R3 端到端语义（吸收协议转换）、R6 请求上下文独立性、R7 响应归属；生命周期降为原因维度，因为历史危害都经由边界或归属实现，而合法的提前响应与关闭需要它的自由度。SC-III 的「最后一次读取可以提前结束」在历史材料中只对应合法关闭，不升级为安全要求。`RequestIntegrity` 对 R3 部分适用（取决于内容观察与策略，PAIR 实例不含头字段），不表达 R6、R7。HS 评审移交的两项观察局限（`HSObs.keep_yes_observation_artifact`、#619 的 `HSObl.hs_abnormal_end`）已登记，要求区分合法终止。没有新增定理，没有修改任何冻结数据。见 [`sd-ii-a-v1.md`](sd-ii-a-v1.md)。

<!-- entry roadmap-done 2070 -->
| HTTP 语义完整性 SD-II-A（SD201–SD210） | 首轮完成，待交叉评审：研究范围与 PH-45–48 复审、54 个单元的历史清单与交叉引用、逐案例安全要求、SD 1.0 覆盖状态与未覆盖原因、已有增强性质、正常行为的自由度、安全要求汇总、观察局限、跨分支依赖；`make check-sd-ii` | [`sd-ii-a-v1.md`](sd-ii-a-v1.md) |

<!-- entry roadmap-coverage 2595 -->
| HTTP 语义完整性 SD-II-B 至 SD-II-FINAL | 独立安全要求的规范依据（先 R3，再 R7、R6）、已有候选的评价、候选定义、形式化与证明、历史与正常行为验证、冻结裁决。研究负责人尚未批准任何 SD 2.0 数学定义的冻结工作 | [`sd-ii-a-v1.md`](sd-ii-a-v1.md) 第 10 节 |

<!-- entry limitations-scope 3550 -->
- **HTTP 语义完整性（SD-II-A）**：覆盖状态是一人作出的研究判断，没有第二人复核；`GAP` 的论证在定义层面（SD 1.0 的判定只看报文范围，加上已有见证），没有为每个单元构造模型执行；事实都取自 EVAL 已有的提取，没有读原文。每个 `CONDITIONAL` 都相对一个显式的观察约定（C-MAP）。引用的 SC-II、SC-III、HS-IV-C3-B 定理尚未合入。见 [`sd-ii-a-v1.md`](sd-ii-a-v1.md) 第 11 节。

<!-- entry architecture-relations 7150 -->
| 历史现象 → 安全要求 → SD 1.0（SD-II-A） | 研究判断与检查程序，不是定理 | `docs/sd-ii-a-v1.md`、`evidence/sd-ii/`、`scripts/check-sd-ii.py` | 安全要求只由来源直接陈述的违反支持；`GAP` 要有独立的 G3 论证；R3、R6、R7 的定义（SD-II-B 起） |

<!-- entry guide-paths 8600 -->

### HTTP 语义完整性 SD-II

<!-- entry guide-paths 8610 -->

1. [`sd-ii-a-v1.md`](sd-ii-a-v1.md)：SD-II-A 报告。第 0 节回答六个问题，第 2 节是 54 个单元的总表，第 4 节是 SD 1.0 的覆盖与 G3 的论证，第 5 节是已有性质，第 6 节是正常行为的自由度，第 7 节是安全要求的维度，第 8 节是观察局限。逐单元的登记在 `evidence/sd-ii/coverage.json`。
