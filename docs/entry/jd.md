<!-- 联合设计评审 JD（第二阶段：解释充分性）：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-main 1195 -->
- **第二阶段与 JD-I：解释能力的可检验要求（JD01–JD10）。** 规定怎样评价任一 Profile 与 SD 的现实解释能力，不给 Profile v3、SD v1.0 打分，也没有新增定理。按交叉评审（JD-F01–F05）修订后共 22 项要求：空单元与格式错误被拒绝，存在性判定、表示覆盖与列全依据分开登记，有限样本上没有合并不再推出观察充分，受理失败的候选没有评分。最初的 19 项要求标明性质（证明、观察、假设、决策）；评价程序 `scripts/jd_eval.py` 不向候选透露案例、事实与标签，用 11 个合成候选演练，其中查答案、夹带真值、恒答一个值、靠排除反例取胜的都被识别。主要结论：主分母 119 条现象主张都是「能够发生」，应按系统的全部可能执行判断；表示到弱解释之间有四个隐含前提；八种不足状态不互斥，改用范围、证据、表示、判定四个轴；同一观察对应两种真值时，修订 SD 无法解决。研究负责人确定了研究域 D1（HTTP/1.1 连接上两方对有限报文序列的边界解释），把「读方是否跨过报文边界」与「结束位置是否不同」并列为主要目标，SD v1.0 的判定单独不满足后者。评价程序可重复、可证伪，但历史案例尚未编码，边界维 20 个已确定的判断全是肯定，所以**还不能**得出现实解释覆盖率；对现有候选的决定是「暂不决定」。见 [`jd-v1.md`](jd-v1.md)、[`phase-2.md`](phase-2.md)。

<!-- entry roadmap-done 1996 -->
| 联合设计评审 JD-I（JD01–JD10） | 完成：研究基线、解释对象、事实与结论的分界、解释层次、解释集合、四轴状态、独立标准登记、基准有效性审计、决策准则、19 项验收要求与 9 个未解决问题；与候选无关的评价程序和合成演练；`make check-jd`。没有对任何候选评分 | [`jd-v1.md`](jd-v1.md) |

<!-- entry roadmap-coverage 2590 -->
| 第二阶段 JD-III 至 JD-VI | 研究域 D1 与两个并列的主要目标已定，覆盖率阈值保持开放；JD-II-A、JD-II-B 已完成（JD-II-B 阶段性闭合），JD-C 比较独立候选；JD-III 审查 SD 1.0 的外部有效性；第一阶段 EVAL 已闭合，候选评价由 JD 管理，评价分执行判定（ET-VERDICT）与历史解释（ET-EXPLAIN）两种任务，解释证据分 E、E_apart、E_cond、E_cond_apart 四类（2026-12-23 裁决，契约 `jdc-contract/1.2`，见 [`jd-eb-decisions-v1.md`](jd-eb-decisions-v1.md)），46 个现象只作开发集与历史比较集，独立编码（RQ-09、RQ-12、RQ-13 的缺口）尚未开展；JD-IV 等独立编码，JD-V 按登记的规则决定，JD-VI 在封存材料上验证 | [`phase-2.md`](phase-2.md) 第 3、5、6 节 |

<!-- entry limitations-scope 3322 -->
| JD-II-A | 研究域 D1 只是一条连接上的位置；分帧转换模型没有逐个登记为写方；合并的见证是最小的合成读方；双向连接、响应读取与组合后的观察没有实例化（RO-02 至 RO-04）；系统级提升要对具体抽象系统证明违反都有真实执行对应（RO-05）；没有外部审阅 | [`jd-ii-a-v1.md`](jd-ii-a-v1.md) 第 13 节 |

<!-- entry limitations-scope 3321 -->
| JD-I | 演练只用合成材料，封存执行来自简单的随机生成器，没有错误不说明历史泛化。历史案例只试编码了 5 个，编码者就是作者。候选表示历史案例的依据，脚本只查有无，不核对内容；不检查组合是否过度近似。执行记录只含一跳的读写区间与响应归属。没有外部审阅，也没有第二编码者 | [`jd-v1.md`](jd-v1.md) 第 11 节 |

<!-- entry architecture-relations 6965 -->
| Profile 与 SD → 现实解释能力（联合设计评审 JD） | JD-I 是评价方法，不是定理，没有对候选评分；JD-II-A 是定理：Profile v3 各观察接口对两个目标的充分性 | `docs/jd-v1.md`、`docs/jd-ii-a-v1.md`、`docs/phase-2.md`、`evidence/jd/`、`theories/JD*.v`、`scripts/jd_eval.py`、`scripts/check-jd.py` | 候选不提供读取规则，不看案例与标签；事实不能既作前提又支持结论；已知 46 个现象是开发材料；有限材料上的一致不是全域结论 |

<!-- entry guide-paths 8140 -->

### 第二阶段与联合设计评审 JD

<!-- entry guide-paths 8150 -->

1. [`phase-2.md`](phase-2.md)：第二阶段的目标、职责、各阶段入口条件与评价程序。
2. [`jd-v1.md`](jd-v1.md)：JD-I 报告。先读第 0 节的结论，再读第 4 至 6 节（层次、解释集合、不足的原因）与第 9 节的决策准则。数据在 `evidence/jd/round-1/`，程序是 `scripts/jd_eval.py`。
3. [`jd-ii-a-v1.md`](jd-ii-a-v1.md)：JD-II-A 报告。第 0 节是结论与矩阵；接口清单在第 2 节，剩余义务在第 10 节。定理在 `theories/JDDomain.v`、`theories/JDCarrier.v`、`theories/JDProfile.v`、`theories/JDSystem.v`。
4. [`jd-ii-b-v1.md`](jd-ii-b-v1.md)：JD-II-B 报告。第 0 节是结论，第 10 节是系统级能力矩阵。定理在 `theories/JDLift.v`。

<!-- entry results-main 1196 -->
- **JD-II-A：Profile v3 的安全信息充分性（JD11–JD20）。** 在研究域 D1 上，两个主要目标对 Profile v3 每个观察接口的结论相同：读方单独的连接观察、不含剩余字节的增量观察、读方不固定的有序观察都不充分；写方分段加读方连接观察在完整 D1 上也不充分（关闭的接受可以丢弃字节，报文终点不在观察中），只在「读方报文终点即消费终点」的子域上充分并有封闭的判定函数，而这个子域排除了 D1 中的合法执行。SD 1.0 的判定在 D1 上等价于不跨界，但不决定结束位置是否相同，而它的载体足以表达后者：Q-END 的缺口在 SD 谓词，转交 JD-III。系统级提升要对具体抽象系统排除虚假违反（OQ-08）。本轮既不能认定 Profile v3 必须替换，也不能认定它足够。见 [`jd-ii-a-v1.md`](jd-ii-a-v1.md)。

<!-- entry results-proved 1301 -->
- JD11–JD20（JD-II-A）：研究域 D1 与两个目标的定义及判定函数；SD 1.0 载体与两个目标的对应；Profile v3 连接观察与有序观察的充分性与反例；执行级到系统级的提升条件与 LPO 下界。全部不含公理。

<!-- entry roadmap-done 1998 -->
| 联合设计评审 JD-II-A（JD11–JD20）与 JD-F01–F05 | 完成：研究域 D1 的形式登记，九个观察接口的清单，两个目标的定义、判定与 SD 对应，充分性矩阵与七项剩余义务；评价程序按交叉评审修订 | [`jd-ii-a-v1.md`](jd-ii-a-v1.md)、[`jd-v1.md`](jd-v1.md) |

<!-- entry theorems-lines 3311 -->

## 75. 联合设计评审 JD-II-A（JD11–JD20）

见 [`jd-ii-a-v1.md`](jd-ii-a-v1.md)。不修改任何冻结定义；MT 的一般结果没有重证，只做实例化。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JDDomain.qcrossb_spec`、`JDDomain.qendb_spec` | 两个目标各有与定义等价的布尔判定 | — |
| `JDDomain.end_split`、`JDDomain.cross_not_end` | 消费终点在报文终点上时，Q-END 恰是 Q-CROSS 或最后一条读到中间；一般情况下 Q-CROSS 不蕴含 Q-END | `Legal`、`GapLast` |
| `JDDomain.declared_hidden` | 记录不区分「读到此处」与「读方认为报文在此结束」 | — |
| `JDCarrier.cross_sd` | SD 1.0 判安全当且仅当不违反 Q-CROSS | D1 的执行 |
| `JDCarrier.end_hop`、`JDCarrier.sd_verdict_not_end` | SD 1.0 的载体表达 Q-END，判定不决定它 | D1 的执行 |
| `JDCarrier.trace_insufficient`、`JDCarrier.reader_trace_sufficient` | 端口轨迹对两个目标都不充分；加上读方后充分 | 带缓冲后端 |
| `JDProfile.reader_insufficient`、`JDProfile.view_insufficient` | 读方单独的连接观察、不含剩余字节的观察都不充分 | 合成读方 |
| `JDProfile.split_sufficient`、`JDProfile.split_insufficient`、`JDProfile.split_decider` | 写方分段加读方连接观察：`Exact` 下充分并可判定，否则不充分 | `Exact` |
| `JDProfile.ordered_insufficient` | Profile v3 的有序观察对两个目标都不充分 | 任意事件分类 |
| `JDSystem.over_spurious`、`JDSystem.over_right_iff`、`JDSystem.can_lpo` | 过度近似只保证「没有抽象违反则没有违反」；枚举单元上的判定蕴含 LPO | — |

<!-- entry architecture-relations 6966 -->
| D1 的执行 → Profile v3 观察与 SD 1.0 载体（JD-II-A） | 定理：`JDProfile.conn_exec`、`JDCarrier.run_exec` 把两种对象读成 D1 的执行 | `theories/JDDomain.v`、`theories/JDCarrier.v`、`theories/JDProfile.v`、`theories/JDSystem.v`、`evidence/jd/round-2/sufficiency.json` | 报文终点不在连接观察中（RO-01）；组合按设计隐藏连接（RO-04） |

<!-- entry results-main 1197 -->
- **JD-II-B：系统级解释能力与计算边界（JD21–JD30）及 JD-F06–F10。** 对一个存在性目标，系统级正确恰好是两项单向保证同时成立：真实违反都出现在抽象系统中，抽象违反都有真实对应；完整行为等价不必要。过度近似之上，系统级正确等价于后一项，JD-II-A 的逐点条件只是充分条件。上下界一致时判定精确。计算困难来自系统的表示：显式列表上可判定，只证明列表存在时只有命题层的答案，列表存在性只有双重否定时统一判定蕴含排中律，对全部合法执行的枚举统一判定蕴含 LPO，而有效枚举上肯定答案总能搜索到；这些是对整类表示的结论，HTTP 可达执行这一具体类是否可判定仍开放。研究负责人决定 JD-II-B 至此阶段性闭合。T₀ 的系统级保证多为过度近似，只支持「不会发生」，历史现象要的是「能够发生」。同时修订 JD-II-A：写方分段加读方连接观察在完整 D1 上不充分，`Exact` 是研究域的收窄，排除了关闭时丢弃剩余字节的合法执行。见 [`jd-ii-b-v1.md`](jd-ii-b-v1.md)、[`jd-ii-a-v1.md`](jd-ii-a-v1.md)。

<!-- entry results-proved 1302 -->
- JD21–JD30（JD-II-B）：单个存在性目标的系统级层次（行为等价、性质等价、两项单向保证）及其严格性；过度、不足与双向近似；有限的四种读法（显式列表、覆盖列表、已证存在、双重否定）及其分界（排中律）；枚举上的搜索。JD-F06–F07：`Exact` 排除合法执行，Exact 下 SD 对 Q-CROSS 端到端正确、对 Q-END 不正确。全部不含公理。

<!-- entry roadmap-done 1999 -->
| 联合设计评审 JD-II-B（JD21–JD30）与 JD-F06–F10 | 完成：系统级研究对象、四个层次与最弱条件、过度与不足及双向近似、有限与有效有限、判定的逻辑边界、映射回 T₀、系统级能力矩阵；JD-II-A 矩阵按研究域重分；评价程序的类型校验与执行记录投影 | [`jd-ii-b-v1.md`](jd-ii-b-v1.md) |

<!-- entry limitations-scope 3339 -->
| TD-Σ-L2-C1 第一轮独立评价 | 26 个范围内单位都不能完整实例化：冻结的读方目录只有 strict/lenient Profile 与「把 Content-Length 当作 0」一种偏差，表达不了新材料中多数读方偏差；写方目录只有 nginx 与一般的 HTTP/2 转换器。U10 的裁决因 RD-3 两句冲突而有争议。两份实例化出自同一模型，裁决方 JD/EB 也是实例化的一方 | [`jd-c1-eval-v1.md`](jd-c1-eval-v1.md) 第 9 节 |

<!-- entry limitations-scope 3323 -->
| JD-II-B | 只研究存在性目标；例子是 D1 中最小的执行，没有对真实实现证明「抽象违反都有真实对应」；LPO 与排中律是构造性逻辑对整类表示的界，不是不可判定性，HTTP 可达执行类的判定没有研究；有界 D1 的显式列表没有构造；评价记录判定不了 `Exact` | [`jd-ii-b-v1.md`](jd-ii-b-v1.md) 第 12 节 |

<!-- entry theorems-lines 3312 -->

## 76. 联合设计评审 JD-II-B（JD21–JD30）

见 [`jd-ii-b-v1.md`](jd-ii-b-v1.md)。不修改任何冻结定义；MT 的一般结果没有重证。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JDLift.propeq_iff`、`JDLift.beheq_propeq` | 存在性答案一致恰是两项单向保证；行为等价推出它 | 执行级充分 |
| `JDLift.levels_strict` | 行为等价、性质等价与两项单向保证互不可逆 | D1 上的实例 |
| `JDLift.weakest`、`JDLift.pointwise_not_needed` | 过度近似时，系统级正确等价于抽象违反都真实；逐点条件不必要 | 过度近似 |
| `JDLift.two_sided` | 上下界：下界有违反则真实有，上界无违反则真实无，一致时精确 | 下界 ⊆ 像 ⊆ 上界 |
| `JDLift.explicit_dec`、`JDLift.listed_decides` | 显式列表给出算法；只证明列表存在时只得到命题层的答案 | 目标可判定 |
| `JDLift.finite_not_decidable`、`JDLift.listed_iff_lem` | 在列表存在性只有双重否定的系统上统一判定任一目标，蕴含排中律 | Q-CROSS 或 Q-END |
| `JDLift.covered_dec`、`JDLift.can_search` | 覆盖列表上可判定；枚举上肯定答案可搜索 | 成员与目标可判定 |
| `JDProfile.exact_excludes`、`JDProfile.exact_sd_cross`、`JDProfile.exact_sd_not_end` | `Exact` 排除合法执行；其子域上 SD 对 Q-CROSS 端到端正确，对 Q-END 不正确 | Profile v3 连接观察 |

<!-- entry roadmap-coverage 2592 -->
| TD-Σ-L2-C1 的第一轮独立评价（TDL2-54 至 TDL2-58） | 完成：C1 冻结后从 183 个 CWE-444 漏洞（OSV）中抽 40 个，范围内 26 个。I/N = 0/26（95% 区间 0–0.132），M/I 没有定义，M/N = 0/26；U10 有争议，算作完整实例化时 I/N = 1/26，但它的对应是 PARTIAL，M/N 的可达上界仍是 0/26。不能确定的主要原因是 CATALOGUE 17 个（目录表达不了读方偏差 15 个、点名的写方没有模型 2 个），MATERIAL 8 个。TD 与 JD/EB 先交换散列再各自实例化，结果 25/26 一致。人员不独立，不是 EB-III | [`jd-c1-eval-v1.md`](jd-c1-eval-v1.md) 第 9 节 |

<!-- entry guide-paths 8151 -->
5. [`jd-c1-eval-v1.md`](jd-c1-eval-v1.md)：TD-Σ-L2-C1 的第一轮独立评价。开头是结论，第 9 节是结果、裁决与原因；第 2 节是评价单位与分母，第 5 节说明这一轮能说明什么。
