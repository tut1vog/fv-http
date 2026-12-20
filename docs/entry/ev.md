<!-- 独立评价 EV：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry readme-results 900 -->
- **独立评价（EV）。** 用不由 fv-http 产生的公开材料（RFC 9112、Pingora 与 Node.js 的历史安全公告和 CVE 记录）检验其他分支的结论，并允许否定它们。每条结论分别记事实符合程度（`SUPPORTED`、`REFUTED`、`UNKNOWN`、`OUT_OF_SCOPE`）与知识创新程度（`KNOWN` 到 `EMPIRICAL`）。EV-I 的结论：五个独立案例中 SD 只能判定一例（与厂商分类一致）；当前版本的模型不能说明历史版本；fv-http 在这些案例上的贡献是两条形式化与两条统一解释，没有新的数学关系或现实知识。没有新增定理。见 [`docs/ev-v1.md`](docs/ev-v1.md)。EV-II 评价修复保证，分四层且互不自动升级（R1 厂商声明、R2 规约充分、R3 版本满足、R4 部署满足）：六个修复规约中，Pingora 的「复用前排空，否则不复用」与两条 RFC 层原则在模型中条件充分（R2 `CONDITIONAL`，条件与非空性逐条写明），llhttp 的三项单项修复 R2 为 `UNKNOWN`；所有修复版本都没有模型（R3 `NONE`），没有条目到达 R4。fv-http 对已知修复增加的是未写明的前提（如 Pingora 修复依赖上游不在停发内容后复用连接）与局部修复和整套充分条件之间的差距。见 [`docs/ev-v2.md`](docs/ev-v2.md)。EV-III 评价安全原则之间的关系：在 14 项代表性定理中，7 项把文献中分别讨论的原则统一起来（N2，例如请求完整性 = 边界一致 ∧ 逐消息语义策略，且等价于认证理论中的单射对应），1 项是检索范围内未找到等价先例的候选（N3：任意两个 RFC 可选行为不同的接收方都接受时边界相同，最接近的先例范围更窄），没有经外部专家确认的创新（N4）。见 [`docs/ev-v3.md`](docs/ev-v3.md)。EV-IV 评价 nginx 1.31.10 的实现保证：组合定理 `impl_no_smuggle` 经桥接定理依赖 nginx 函数的纯函数模型，但与 VST 证明只经同一份模型源文件相连，主定理的证明项不引用任何 VST 定理；VST 前置条件与主定理前提不在同一陈述中；67 个被调合同中 41 个没有证明，调用方循环是人工核对。R3 按四维拆分（模型满足、源码精化、版本与配置、外部合同）后为 `UNKNOWN`，部署层 `NONE`。CT-12 的先例 lean-http1 经源码审阅早于 fv-http，主张收窄为跨 profile 的共同接受一致性与前缀可比性。见 [`docs/ev-v4.md`](docs/ev-v4.md)。EV-V 做回顾性对照：同八个问题分别只用文献（B0）、加上工程源码与测试（B1）、再加上 fv-http（B2）作答。EV-V 报告的增量分布是候选理论 1、解释 3、条件保证 2、否定 1、无增量 1（实际部署），EV-VI 已更正（见下）。证明项级审计（EV-F08）确认 `impl_no_smuggle` 到达全部七条桥接定理，不到达调用方组合定理与任何 VST 常量；R3 各维度的证据改为带类型并与底层证据一致（EV-F07）。这不是受控实验。见 [`docs/ev-v5.md`](docs/ev-v5.md)。EV-VI 是最终自评，评价后 EV v1.0 闭合。它逐条核对 82 个定理登记、贡献与主张的量词、前提和结论，发现 8 处与形式陈述不符、10 处不精确，都以新版本登记更正。例如 `ILCode.rel_char` 的 `NonEmpty` 指每个码字的编码非空，不是语言非空；`Stream.stream_comparable` 是「可比」，不是「互为前缀」；Q08 中 `Hidden` 是关于读写起点的定义，不说明差异能否从网关输出中观察到。对照评价改为分维评分（表达形式、语义精确性、证据充分性、事实正确性分开，不合计，不要求单调）后，v5 的 B2 回答在四个问题上下调，Q08 的增量改为无法判定。修正后的分布是候选理论 1、解释 2、条件保证 2、否定 1、无增量 1、无法判定 1。对五个最终问题的回答：历史现象只能部分解释；已发布防御只能部分验证（模型中的条件充分性）；是否提供原创理论尚不能确定（一项 N3 候选，未经独立确认）；真实软件只在部分函数与模型层有机器检查保证，端到端未闭合；在所评价的问题上有知识增量，即数学分解、条件保证与对保证本身的审计。目前不能主张：已经确认原创理论突破、已经完整验证真实 nginx 程序、已经获得此前未知且独立确认的现实安全发现。EV-FINAL（协议 v7）只做冻结前勘误，不开启 EV-VII：`impl_no_smuggle` 说的是后端读到的第 i 个请求与客户端第 i 次写出满足 `R_chain`（不是「nginx 第 i 次转发」）；`DupRead` 是两次不同的读出提交具有相同起点；Pingora 规则的条件充分性列出 `expect_timing_safe` 的全部前提，且只是前缀性质、没有活性保证。见 [`docs/ev-v6.md`](docs/ev-v6.md)。

<!-- entry readme-conditional 400 -->
- 历史版本：实现模型都是当前版本（如 Pingora 0.9.1、Node.js 26.15.0），没有桥接证据时不能说明历史版本的行为（EV-I，[`docs/ev-v1.md`](docs/ev-v1.md)），也不能说明任何修复版本满足修复规约（EV-II 的 R3 全部为 `NONE`，[`docs/ev-v2.md`](docs/ev-v2.md)）；

<!-- entry roadmap-done 1400 -->
| 独立评价 EV（EV01–EV10） | EV-I 完成：冻结的研究协议、独立事实基准（5 个公开历史案例，24 条事实）、RFC 正常行为对照与 DA78 既有样本、19 条主张的两维评价（事实符合程度与知识创新程度）、修复声明与形式化保证的对照、五维可信基登记、`make check-ev`。结论：SUPPORTED 5、REFUTED 2（均为厂商修复声明，由厂商更正反驳）、UNKNOWN 10、OUT_OF_SCOPE 2；没有 THEORETICAL 或 EMPIRICAL | [`ev-v1.md`](ev-v1.md) |

<!-- entry roadmap-done 1500 -->
| 修复保证 EV-II（EV11–EV20，EV-F01、EV-F02） | 完成：修复声明分四类（厂商声明中没有系统保证类）；六个修复规约对到 SD/ES/IP 性质；被引用定理逐条登记范围；R1–R4 四层评价（R2 `CONDITIONAL` 3、`UNKNOWN` 3；R3 无 `CONDITIONAL`；R4 全 `NONE`）；三项非空性审计；组合与实现证据；增量价值（`FORMALIZED` 2、`EXPLANATORY` 4）。EV-F01：来源与主张逐条冻结、轮次主张快照、改写须出新版本；EV-F02：四维独立性分级。30 个变异测试 | [`ev-v2.md`](ev-v2.md) |

<!-- entry roadmap-coverage 400 -->
| 安全原则关系 EV-III（EV21–EV30，EV-F03、EV-F04） | 完成：外部知识基准（8 条原则、7 条已知关系，5 条数学陈述）；14 项代表性定理的对应审计、等价/蕴含/独立性评价与文献优先性检索；N0 1、N1 3、N2 7、N3 1（`req_unique` 跨 RFC 选项的边界一致）、内部 2、N4 0。EV-F03：定理范围、修复条目、贡献逐条冻结；EV-F04：R2、R3、R4 分别评价，系统保证由 min 组合。48 个变异测试与 1 个验收测试 | [`ev-v3.md`](ev-v3.md) |

<!-- entry roadmap-coverage 500 -->
| 实现保证 EV-IV（EV31–EV40，EV-F05、EV-F06） | 完成：冻结 nginx 1.31.10、T9 配置、源码范围与可信基；七层矩阵与十条依赖边；组合定理依赖纯函数模型（经七条桥接定理），与 VST 只经共享源文件相连；VST 前置条件与主定理前提未在同一实例上联合满足；R3a CONDITIONAL、R3b UNKNOWN、R3c CONDITIONAL、R3d UNKNOWN，R3 = UNKNOWN；部署 NONE。EV-F05：lean-http1 源码审阅，CT-12.2 收窄；EV-F06：R3 四维拆分。60 个变异测试与 1 个验收测试 | [`ev-v4.md`](ev-v4.md) |

<!-- entry roadmap-coverage 600 -->
| 增量研究价值 EV-V（EV41–EV50，EV-F07、EV-F08） | 完成：回顾性对照（B0 文献、B1 工程、B2 形式化）八个问题，B2 相对 B1：候选理论 1、解释 3、条件保证 2、否定 1、无增量 1；否定登记 6 条、成本 11 项（2 项 UNKNOWN）。EV-F07：R3 证据带类型，一项证据只服务一个维度，维度不高于底层证据；EV-F08：impl_no_smuggle 等三个根定理与七条桥接的证明项依赖由 CI 核对。91 个变异测试与 1 个验收测试 | [`ev-v5.md`](ev-v5.md) |

<!-- entry roadmap-coverage 700 -->
| 最终评价 EV-VI（EV51–EV60，EV-F09、EV-F10、EV-F11） | 完成，EV v1.0 闭合。完成内容：
- 冻结范围；
- 82 个对象逐条核对，8 处陈述错误、10 处不精确，以 rev 或 supersedes 更正；
- 创新等级只降不升（CT-13 由 N2 降为 N1）；
- 分维重评分，Q08 增量为 UNKNOWN；
- 56 条否定结果分三类；
- 七条效度威胁；
- 可复现材料与审阅包；
- 13 条对外主张（4 PUBLIC、4 CONDITIONAL、5 NOT_YET）；
- 五个最终问题的回答。

130 个变异测试与 2 个验收测试。 | [`ev-v6.md`](ev-v6.md) |

<!-- entry roadmap-coverage 800 -->
| EV-FINAL（EV-F12、EV-F13、EV-F14，协议 v7） | 完成，EV v1.0 保持 CLOSED，不开启 EV-VII。更正 `impl_no_smuggle` 的写出归属（后端第 i 个请求与客户端第 i 次写出满足 R_chain）、DupRead 的措辞（两次不同的读出提交具有相同起点）、PC-05 的全部前提与无活性保证；以 statements-7、comparison-3、final-7 取代旧文件，旧文件保持冻结。142 个变异测试与 2 个验收测试。 | [`ev-v6.md`](ev-v6.md) 第 9 节 |

<!-- entry roadmap-coverage 900 -->
| EV v1.0 之后（重新开启的条件见 `final-7.json` 的 `closure`：独立专家审阅、影响创新性判定的新文献、主线新的源码级证明连接、新的独立实现或部署证据、已有评价的实质性错误；其他分支新增定理不构成重开条件） | 第三方审阅（独立复核 EV52、独立评分 comparison-3）；网关输出的观察语义（Q08）。EV-V 留下：独立标注者与评价者、更多工程材料（其他实现的测试与设计文档）、增量价值排序的外部专家判断。EV-IV 留下：VST 与主定理的内核级连接、两组前提的联合满足、41 个无证明的被调合同与 L3 调用链接、T3/T5/T7 的机器证明、手写副本的机器检查、CompCert 配置与部署 ABI 的对应、部署证据。EV-III 留下：CT-12.2 的外部专家审阅与学术数据库检索、CT-06/07/09 统一解释的专家评价、人工复核文献引文。EV-II 留下：修复版本的模型或桥接证据（R3）、RES-31、RES-22、第三方时间戳的协议登记。EV-I 留下：登记第三方原始报告、人工复核经抓取工具读取的来源 | O2-r、O9 |

<!-- entry limitations-obligations 500 -->
| EV | 结论对历史现实的解释能力 | EV-I 部分：五个公开历史案例中，SD 只能判定 Pingora 一例（与厂商分类一致，C 级）；Node.js 四例的公告在机制层，SD 无法判定；实现模型都是当前版本，对历史版本的结论全部 `UNKNOWN` 或 `OUT_OF_SCOPE`；厂商修复声明没有任何形式化保证；没有 `THEORETICAL` 或 `EMPIRICAL` 结论（优先性未核查）。评价者不是独立专家，两处来源只经抓取工具读取。EV-II：修复保证分四层且不自动升级；Pingora 修复与两条 RFC 原则只在模型中条件充分（R2 `CONDITIONAL`），llhttp 单项修复 R2 `UNKNOWN`，所有修复版本没有模型（R3 `NONE`），没有 R4；没有活性定理；标注者与评价者不独立，协议先后只有自控的 git 历史。EV-III：14 项代表性定理中只有 1 项是检索范围内的 N3 候选（`req_unique` 的跨选项陈述），有范围更窄、日期不明的机器检查先例；检索没有用学术数据库；N 等级由同一代理评定，没有外部审阅，所以没有 N4。EV-IV：nginx 1.31.10 的组合定理与 VST 证明只经共享模型源文件相连（不是内核检查的蕴含），两组前提不在同一陈述中，41 个被调合同无证明，调用方循环人工核对，当前 main 的 `nginx-vst` 无成功记录；R3 = `UNKNOWN`，部署 `NONE`。CT-12 的先例早于 fv-http，主张已收窄。EV-V：对照只是回顾性的（三组由同一代理作答，问题不是抽样），不能推断研究人员的实际效率；部署问题上三组都没有证据。EV-VI：
- 自然语言陈述与定理之间有 18 处不符或不精确（已更正，例如 `NonEmpty` 不是语言非空、`stream_comparable` 不是互为前缀）；
- v5 的精确度评分奖励表达形式，按分维评分重评后 B2 在四个问题上下调；
- Q08（输出可观察性）没有观察语义，增量无法判定；
- 是否提供原创理论尚不能确定；
- EV 全程是同一代理的自评，没有外部审阅（`NOT_PERFORMED`）。

见 [`ev-v1.md`](ev-v1.md)、[`ev-v2.md`](ev-v2.md)、[`ev-v3.md`](ev-v3.md)、[`ev-v4.md`](ev-v4.md)、[`ev-v5.md`](ev-v5.md)、[`ev-v6.md`](ev-v6.md)、[`ev-limitations.md`](ev-limitations.md) |

<!-- entry architecture-relations 5100 -->
| 公开历史记录 → 各分支结论（独立评价 EV） | 概念（评价，不是定理）；EV-I 完成 | `docs/ev-v1.md`、`evidence/ev/`、`scripts/check-ev.py` | 事实基准只引用外部来源，冻结后与 SD/DA、实现模型、修复声明比较；独立案例中 SD 只能判定一例（`SUPPORTED`，C 级），机制层的公告无法判定（`UNKNOWN`）；模型版本与历史版本不同时只给 `UNKNOWN` 或 `OUT_OF_SCOPE`；对 DA 的外部对应没有提供独立确认（O2.1 维持 C 级） |

<!-- entry architecture-relations 5200 -->
| 修复规约 → 安全性质（EV-II 修复保证） | 概念（评价，不是定理）；EV-II 完成 | `docs/ev-v2.md`、`evidence/ev/remediation.json`、`evidence/ev/theorems.json` | 四层 R1–R4 独立评价、不自动升级；R2 只能由登记了范围的一般定理给出，且需前提可满足、正常行为被接受、排除行为有害三项非空性证据；R3 需同版本模型或桥接证据。Pingora 修复与两条 RFC 原则 R2 `CONDITIONAL`，llhttp 单项修复 `UNKNOWN`，所有修复版本 R3 `NONE`。EV-F04 起 R2、R3、R4 分别评价，系统保证由 min 组合 |

<!-- entry architecture-relations 5300 -->
| 已证定理 → 外部安全原则（EV-III 原则关系） | 概念（评价，不是定理）；EV-III 完成 | `docs/ev-v3.md`、`evidence/ev/facts-3.json`、`evidence/ev/contributions.json` | 外部知识基准（原则与文献已陈述的关系）先于评价冻结；每项贡献登记对应强度与 N0–N4 等级，N3 需完整检索记录，N4 需外部审阅；14 项中 N0 1、N1 3、N2 7、N3 1、内部 2 |

<!-- entry architecture-relations 5400 -->
| 已证定理 → nginx 1.31.10 实现（EV-IV 实现保证） | 概念（评价，不是定理）；EV-IV 完成 | `docs/ev-v4.md`、`evidence/ev/implementation.json` | 七层矩阵（RFC 规约到完整部署）与依赖链按边类型（kernel、source_scan、shared_source、manual、premise）登记；VST 与主定理之间是 shared_source，组合层因此不能 ESTABLISHED；R3 = min(R3a..R3d) = UNKNOWN |

<!-- entry architecture-relations 5500 -->
| 已证定理 → 传统研究材料（EV-V 增量研究价值） | 概念（评价，不是定理）；EV-V 完成，EV-VI 更正 | `docs/ev-v5.md`、`evidence/ev/comparison.json`、`evidence/ev/term-deps.json`、`evidence/ev/implementation-2.json` | 八个问题上 B0 文献、B1 工程、B2 形式化三组嵌套对照；增量类型逐行有独立证据；EV-F07 类型化 R3 证据，EV-F08 证明项级依赖由 CI 核对 |

<!-- entry architecture-relations 5600 -->
| 自然语言主张 → 定理陈述（EV-VI 最终评价，EV-FINAL 勘误） | 概念（评价，不是定理）；EV-VI 完成，EV-FINAL 勘误后 EV v1.0 闭合 | `docs/ev-v6.md`、`evidence/ev/statements-6.json`、`evidence/ev/statements-7.json`、`evidence/ev/comparison-3.json`、`evidence/ev/final-7.json` | 82 个定理登记、贡献与主张逐条核对量词、前提、结论（8 处陈述错误、10 处不精确，以 rev 或 supersedes 更正）；谓词名不当作已证性质，无形式依据的增量记为 UNKNOWN；对照改为分维评分，不合计、不要求单调；对外主张分 PUBLIC、CONDITIONAL、NOT_YET；EV-FINAL 更正 impl_no_smuggle 的写出归属（客户端写出，不是 nginx 转发）、DupRead 的措辞与 PC-05 的前提列表 |

<!-- entry architecture-frozen 900 -->
| EV 协议（v1、v2、v3）、事实基准（含外部知识基准）、对照、逐条来源、主张、定理范围、修复条目与贡献、各轮次的主张快照与已冻结的评价轮次 | `evidence/ev/freeze.json` | `scripts/check-ev.py` |

<!-- entry guide-paths 6100 -->

### 独立评价

<!-- entry guide-paths 6200 -->

1. [`ev-protocol.md`](ev-protocol.md)：冻结的研究协议；第 3 节是事实基准的独立性规则，第 4 节是两个评价维度（事实符合程度与知识创新程度），第 5 节是版本规则。

<!-- entry guide-paths 6300 -->
2. [`ev-v1.md`](ev-v1.md)：EV-I 阶段报告。开头的结论概要与第 10 节对五个验收问题的回答；第 7 节是 fv-http 相对原始文献增加了什么。数据在 `evidence/ev/`，由 `make check-ev` 检查。

<!-- entry guide-paths 6400 -->
3. [`ev-protocol-v2.md`](ev-protocol-v2.md)、[`ev-v2.md`](ev-v2.md)：EV-II 的协议与报告。第 1 节是 R1–R4 四层与不升级规则，第 4 节是被引用定理的确切范围，第 7 节回答「已知修复时 fv-http 还能多告诉什么」。

<!-- entry guide-paths 6500 -->
4. [`ev-protocol-v3.md`](ev-protocol-v3.md)、[`ev-v3.md`](ev-v3.md)：EV-III 的协议与报告。协议第 4 节是 N0–N4 等级与最低证据；报告开头回答「fv-http 是否证明了文献没有论证的原则关系」，第 4 节是文献优先性检索，第 6 节区分能公开主张的内容与仍需外部确认的内容。

<!-- entry guide-paths 6600 -->
5. [`ev-protocol-v4.md`](ev-protocol-v4.md)、[`ev-v4.md`](ev-v4.md)：EV-IV 的协议与报告。协议第 2 节冻结评价对象，第 3 节是依赖边类型，第 4 节是 R3a–R3d；报告开头回答「组合定理是否真正依赖 VST 成果」，第 6 节是实现保证矩阵，第 8 节是未清偿义务与允许的公开主张。
   主线对 EV-IV 的回应见 [`vst-link.md`](vst-link.md)（VL）：七个 VST 单元与组合定理在同一内核中检查（`implementations/nginx/e2e/`），合同前提由 Ltac 从 funspec 对象读出，决策的每类调用都是已证合同的实例，`Joint.nginx_c_sat` 在同一次运行上给出跨层前提的联合满足；第 5 节列出仍是合取而非蕴含的部分。

<!-- entry guide-paths 6700 -->
6. [`ev-protocol-v5.md`](ev-protocol-v5.md)、[`ev-v5.md`](ev-v5.md)：EV-V 的协议与报告。协议第 2 节是三个评价组的材料范围，第 4 节是强度与增量类型；报告第 3 节是增量知识矩阵，第 5 节是证明项级依赖。

<!-- entry guide-paths 6800 -->
7. [`ev-protocol-v6.md`](ev-protocol-v6.md)、[`ev-v6.md`](ev-v6.md)：EV-VI 的协议与报告，即最终评价；[`ev-protocol-v7.md`](ev-protocol-v7.md) 是 EV-FINAL 的冻结前勘误（报告第 9 节），之后 EV v1.0 闭合，不开启 EV-VII。
   - 协议第 3 节是陈述核对与解释边界：谓词名不是已证性质，见证只支持存在性。
   - 协议第 5 节是分维评分。
   - 报告开头回答五个最终问题，第 2 节是 18 处陈述问题，汇总块的 EV59 是对外主张清单。

<!-- entry guide-paths 6900 -->
8. [`ev-limitations.md`](ev-limitations.md)：样本、来源、方法、版本、修复保证、独立性、文献检索、实现保证、对照评价与最终评价的局限。

EV 不是新的理论，而是对其他分支结论的外部检验：一条 Rocq 定理通过，只说明形式化命题成立，不说明它对历史文献的解释正确。

<!-- entry theorems-lines 1200 -->

## 10. 独立评价 EV（EV01–EV40）

EV-I 没有新增定理。它引用的已有定理（`Ambiguity.req_unique`、`Kettle.cl0_needs_a_deviation`、`DAExternal.hidden_bv` 等）由 `scripts/check-ev.py` 核对在 `theories/` 中存在；每条结论与历史事实的对应最高只到 C 级，见 [`ev-v1.md`](ev-v1.md)。

EV-II 也没有新增定理。被引用定理的确切范围登记在 `evidence/ev/theorems.json`（量词、前提、结论、它不说什么、对真实接收方需要的模型覆盖前提），v2 轮次只能引用登记过的定理，修复充分性只能由 `general` 范围的定理给出。两处范围更正：`Ambiguity.req_unique` 说的是两个满足本仓库 `Req` 关系的结果剩余输入相同，用于真实接收方需要读法等于某个 RFC profile 的 `Req`；`Kettle.cl0_needs_a_deviation` 只对固定输入 `w_cl` 成立。修复保证的四层结论见 [`ev-v2.md`](ev-v2.md)。

EV-III 也没有新增定理。它对 14 项已有定理评价其陈述的原则关系与知识增量（N0–N4），新增 19 条范围登记。按范围区分：`SDConsolidate.corruption_strict`、`indep_integrity`、`indep_e2e`、`DAExternal.hidden_only`、`ILCode.ud_not_prefix_free`、`layer_witnesses`、`INVCore.inv_not_preserved` 是见证；`IPBridge.csi_decompose`、`IPLinearBridge.ri_linear` 在节变量上一般，后者需要 WellAnchored；`ILSD.il_sd_safe` 需要持久兼容与接受稳定。见 [`ev-v3.md`](ev-v3.md)。

EV-IV 也没有新增定理。它为 nginx 实现链新增 8 条范围登记（`ImplSecure.impl_no_smuggle`、`impl_chain_secure`、`impl_sat`、`ImplScope.impl_chain_secure_scoped`、`ImplRaw.impl_raw_secure`、`ImplConn.creach_jreach`、`BridgeReqLine.reqline_bridge`、`Verif_request_line.body_ngx_http_parse_request_line`）。按依赖区分：`impl_no_smuggle` 的证明项经桥接定理到达 `model/` 的纯函数，不引用任何 VST 定理；VST 函数体证明在另一个 Rocq 版本中编译同一份模型源文件；`impl_sat` 只在桥接层见证前提非空。见 [`ev-v4.md`](ev-v4.md)。

EV-V 也没有新增定理，也没有新增范围登记。它引用的定理都已在 `theorems.json` 中登记。证明项级审计（`scripts/ev-term-deps.py`，CI 核对）显示：`ImplSecure.impl_no_smuggle`、`impl_chain_secure`、`impl_sat` 的证明项都到达七条桥接定理与八个 NginxFV 纯函数模块，不到达 `CallerCompose` 等调用方组合定理，也不到达 VST 或 Clight 常量。见 [`ev-v5.md`](ev-v5.md) 第 5 节。

EV-VI 也没有新增定理。它逐条核对已登记的范围，更正了四条：
- `ILCode.rel_char@2`：`NonEmpty` 指每个码字的编码非空，不是语言非空；
- `ILCode.layer_witnesses@2`：同一处措辞；
- `Stream.stream_comparable@2`：结论是可比，即一个序列是另一个的前缀，不是互为前缀；
- `ImplRaw.impl_raw_secure@2`：写出全部六个合取项。

它还为 DAExternal 中已有的四条定理补登范围：
- `overread_only`、`dupread_only`：各是一个只出现一种读法的见证；
- `readings_overlap`：三种读法在同一历史中同时成立的见证；
- `hidden_overread_at`：一般定理，只对同一条读出消息，Hidden 与 Overread 互斥。

因此三种读法是穷尽的析取（需要排中律与 WellAnchored），不是互斥分类；`Hidden` 是关于读写起点的定义，不涉及网关输出的观察；`DupRead` 是两次不同的读出提交具有相同起点，不要求这个起点对应任何写出。见 [`ev-v6.md`](ev-v6.md) 第 2 节。

EV-FINAL（协议 v7）同样没有新增定理，只更正一条登记：`ImplSecure.impl_no_smuggle@2`。`ImplConn.kst` 中的 `k_fwd` 是客户端写出的请求，nginx 转发的请求是 `n_fq`；定理说的是在满足前提的 nginx 实现状态机模型中，后端读到的第 i 个请求与客户端第 i 次写出的请求满足 `R_chain req_sim hostv`。见 [`ev-v6.md`](ev-v6.md) 第 9 节。
