<!-- HTTP 语义完整性 SD-II：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1270 -->
- **HTTP 语义完整性 SD-II-A（SD201–SD210）：历史覆盖审查。** SD-II 要找一个在明确研究域内推出「没有语义失步」的安全性质；第一阶段只问需要保证什么。逐项审查 EVAL 冻结基准的 54 个单元（PH-46 响应头注入复审后重新纳入，PH-45、47、48 维持排除），研究范围内 47 个现象。分两层报告 SD 1.0 的覆盖。定义层面：15 个现象的违反事实推出 SD 违例，2 个（响应方向）部分推出，2 个已有反例，28 个未决。综合状态还要求忠实表示与充分证据：`COVERED` 为 0，17 个分帧类现象为 `CONDITIONAL`，这不表示 SD 1.0 识别不了经典请求走私。14 个 `GAP` 的安全违反都已确认，被违反的性质都在 SD 1.0 的定义范围之外（12 个请求语义，PH-11 请求上下文，PH-42 响应归属）；其中「SD 1.0 成立而违反发生」已逐案例确认的是 PH-11（`TwoHop.first_request_validation_bypass` 的执行）与 PH-42（`HIResp.r7_swapped`，限于抽象执行层），其余 12 个是候选。14 个未决。没有发现 SD 1.0 在请求边界上的缺陷。七个初始维度压缩为三个保留、一个候选：R1 边界（含单跳字节来源）、R3 端到端语义（协议转换作为它与 R1 的义务）、R7 响应归属，候选 R6 请求上下文独立性；端到端来源仍开放，生命周期暂列原因维度，保留成为安全义务的可能。没有提交、没有违反 SD 1.0、合法终止是三个不同的命题，分开登记。SC-III 的「最后一次读取可以提前结束」在已登记的材料中对应合法关闭，本轮不升级为安全要求。`RequestIntegrity` 对 R3 部分适用（取决于内容观察与策略，PAIR 实例不含头字段），不表达 R6、R7。HS 评审移交的两项观察局限（`HSObs.keep_yes_observation_artifact`、#619 的 `HSObl.hs_abnormal_end`）已登记，要求区分合法终止。没有新增定理，没有修改任何冻结数据。见 [`sd-ii-a-v1.md`](sd-ii-a-v1.md)。

<!-- entry results-main 1272 -->
- **HTTP 语义完整性 SD-II-B（SD211–SD220）：R3 与 R7 的候选规约。** 规范化函数、每个组件的步骤与授权、检查条件都固定在策略中，一个策略对它的全部执行负责（`HISem.Safe`）；各有解释的两个执行可以没有共同的策略（`HISem.policy_not_per_case`）。R3（消息语义完整性）要求视图对应、决定用组件自己的视图、决定保持有效；它不蕴含步骤守住授权（`HISem.r3_not_authorized`），所以候选性质是加上授权的 `HISem.R3plus`，未授权的方面因此在后续视图上不变（`HISem.r3plus_keeps`）。决定的保持有两个候选：严格版要求永久有效，有效版容许改写之后由有权的组件重新检查（`HISem.recheck_live_not_strict`），两者都不容许改写后不再检查（`HISem.sem_int_not_dec`）。`RequestIntegrity` 推不出决定的保持（`HISem.ri_not_r3`）。R7（响应归属）在客户端正确识别最终响应时等价于响应按请求次序发出（`HIResp.r7_iff_emits`），限一条 HTTP/1.1 连接。都是候选，不是冻结定义。见 [`sd-ii-b-v1.md`](sd-ii-b-v1.md)。

<!-- entry roadmap-done 2070 -->
| HTTP 语义完整性 SD-II-A（SD201–SD210） | 交叉评审有条件通过，SDII-F01–F05 已整改，待复核：研究范围与 PH-45–48 复审、54 个单元的历史清单与交叉引用、逐案例安全要求、SD 1.0 覆盖状态（定义层面与综合状态分开）与未覆盖原因、缺口的证据等级、已有增强性质、正常行为的自由度、安全要求汇总、观察局限、跨分支依赖；`make check-sd-ii` | [`sd-ii-a-v1.md`](sd-ii-a-v1.md) |

<!-- entry roadmap-done 2072 -->
| HTTP 语义完整性 SD-II-B（SD211–SD220） | 交叉评审有条件通过，SDII-F06–F10 已整改，待复核：R3-T、R3-F、R3-B 的规范依据，R3 与 R7 的候选规约及基础证明，与 `RequestIntegrity` 的差异，逐单元适用性；`make check-sd-ii-b` | [`sd-ii-b-v1.md`](sd-ii-b-v1.md) |

<!-- entry roadmap-coverage 2595 -->
| HTTP 语义完整性 SD-II-C 至 SD-II-FINAL | SD-II-C（SD221–SD230）已获批启动：固定的 HTTP 语义策略，目标、字段、内容的实例，接入现有请求类型与解析语义，响应一跳的 R1，请求响应联合事件模型，重新评价历史材料。其后是候选定义的合成、历史与正常行为验证、冻结裁决。研究负责人尚未批准任何 SD 2.0 数学定义的冻结工作 | [`sd-ii-b-v1.md`](sd-ii-b-v1.md) 第 7 节 |

<!-- entry limitations-scope 3550 -->
- **HTTP 语义完整性（SD-II-A）**：覆盖状态是一人作出的研究判断，没有第二人复核；14 个 `GAP` 中 12 个是 `CANDIDATE`：安全违反已确认，但没有建立 SD 1.0 成立而违反发生的逐案例执行；PH-11 的确认是由已有定理拼成的论证，PH-42 的确认限于抽象执行层；PH-02、PH-22 中 SD 1.0 所需的提交没有确立；事实都取自 EVAL 已有的提取，没有读原文。每个 `CONDITIONAL` 都相对一个显式的观察约定（C-MAP）。引用的 SC-II、SC-III、HS-IV-C3-B 定理尚未合入。见 [`sd-ii-a-v1.md`](sd-ii-a-v1.md) 第 11 节。

<!-- entry limitations-scope 3552 -->
- **HTTP 语义完整性（SD-II-B）**：R3、R7 是候选规约，见证在很小的抽象模型上，没有接到字节级模型，也没有证明任何实现满足它们；规范化函数还没有完整的 HTTP 实例，所以 10 个历史单元只能在给定语义参数后判为违反；决定的保持只有模型内反例，没有历史案例单独需要它；R7 没有请求与响应的联合执行，不表达等待、关闭与协议切换。见 [`sd-ii-b-v1.md`](sd-ii-b-v1.md) 第 7 节。

<!-- entry architecture-relations 7150 -->
| 历史现象 → 安全要求 → SD 1.0（SD-II-A） | 研究判断与检查程序，不是定理 | `docs/sd-ii-a-v1.md`、`evidence/sd-ii/`、`scripts/check-sd-ii.py` | 安全要求只由来源直接陈述的违反支持；`GAP` 要有独立的 G3 论证与证据等级；R3、R6、R7 的定义（SD-II-B 起） |

<!-- entry guide-paths 8600 -->

### HTTP 语义完整性 SD-II

<!-- entry guide-paths 8610 -->

1. [`sd-ii-a-v1.md`](sd-ii-a-v1.md)：SD-II-A 报告。第 0 节回答六个问题，第 2 节是 54 个单元的总表，第 4 节是 SD 1.0 的覆盖、缺口的证据等级与定义层面的覆盖，第 5 节是已有性质，第 6 节是正常行为的自由度，第 7 节是安全要求的维度，第 8 节是观察局限。逐单元的登记在 `evidence/sd-ii/coverage.json`。
2. [`sd-ii-b-v1.md`](sd-ii-b-v1.md)：SD-II-B 报告。第 1 节是规范依据，第 3 节是 R3 的规约，第 4 节是与 `RequestIntegrity` 的差异，第 5 节是 R7，第 6 节是逐单元适用性。
