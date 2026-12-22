<!-- 联合设计评审 JD（第二阶段：解释充分性）：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-main 1195 -->
- **第二阶段与 JD-I：解释能力的可检验要求（JD01–JD10）。** 规定怎样评价任一 Profile 与 SD 的现实解释能力，不给 Profile v3、SD v1.0 打分，也没有新增定理。按交叉评审（JD-F01–F05）修订后共 22 项要求：空单元与格式错误被拒绝，存在性判定、表示覆盖与列全依据分开登记，有限样本上没有合并不再推出观察充分，受理失败的候选没有评分。最初的 19 项要求标明性质（证明、观察、假设、决策）；评价程序 `scripts/jd_eval.py` 不向候选透露案例、事实与标签，用 11 个合成候选演练，其中查答案、夹带真值、恒答一个值、靠排除反例取胜的都被识别。主要结论：主分母 119 条现象主张都是「能够发生」，应按系统的全部可能执行判断；表示到弱解释之间有四个隐含前提；八种不足状态不互斥，改用范围、证据、表示、判定四个轴；同一观察对应两种真值时，修订 SD 无法解决。研究负责人确定了研究域 D1（HTTP/1.1 连接上两方对有限报文序列的边界解释），把「读方是否跨过报文边界」与「结束位置是否不同」并列为主要目标，SD v1.0 的判定单独不满足后者。评价程序可重复、可证伪，但历史案例尚未编码，边界维 20 个已确定的判断全是肯定，所以**还不能**得出现实解释覆盖率；对现有候选的决定是「暂不决定」。见 [`jd-v1.md`](jd-v1.md)、[`phase-2.md`](phase-2.md)。

<!-- entry roadmap-done 1996 -->
| 联合设计评审 JD-I（JD01–JD10） | 完成：研究基线、解释对象、事实与结论的分界、解释层次、解释集合、四轴状态、独立标准登记、基准有效性审计、决策准则、19 项验收要求与 9 个未解决问题；与候选无关的评价程序和合成演练；`make check-jd`。没有对任何候选评分 | [`jd-v1.md`](jd-v1.md) |

<!-- entry roadmap-coverage 2590 -->
| 第二阶段 JD-II-B 至 JD-VI | 研究域 D1 与两个并列的主要目标已定，覆盖率阈值保持开放；JD-II-A 已完成，JD-II-B 按其矩阵处理剩余义务 RO-01 至 RO-07（优先系统级的过度近似与读方报文终点的来源）；JD-III 审查 SD 1.0 的外部有效性，两者不等 EVAL 的编码；JD-IV 等 EVAL 交付编码案例、反例与留出材料；JD-V 按登记的规则决定保留、修订或重新设计；JD-VI 在封存材料上验证冻结的候选 | [`phase-2.md`](phase-2.md) 第 3、5、6 节 |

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

<!-- entry results-main 1196 -->
- **JD-II-A：Profile v3 的安全信息充分性（JD11–JD20）。** 在研究域 D1 上，两个主要目标对 Profile v3 每个观察接口的结论相同：读方单独的连接观察、不含剩余字节的增量观察、读方不固定的有序观察都不充分；写方分段加读方连接观察在「读方报文终点即消费终点」时充分，并有封闭的判定函数，去掉条件即不充分（关闭的接受可以丢弃字节）。SD 1.0 的判定在 D1 上等价于不跨界，但不决定结束位置是否相同，而它的载体足以表达后者：Q-END 的缺口在 SD 谓词，转交 JD-III。系统级提升要对具体抽象系统排除虚假违反（OQ-08）。没有依据替换 Profile v3。见 [`jd-ii-a-v1.md`](jd-ii-a-v1.md)。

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
