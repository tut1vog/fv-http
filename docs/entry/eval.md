<!-- 理论解释能力评价 EVAL：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-main 1180 -->
- **理论解释能力评价（EVAL）。** 回答一个问题：对已公开的 HTTP desync / 请求走私研究，能否脱离具体实现，只凭 Profile 属性及其组合，通过 SD 与相关理论解释其现象。EVAL-I 只建立基准，不评分。协议、评级尺度与 Schema 先于任何基准数据合并并冻结（[`docs/eval-protocol.md`](eval-protocol.md)；交叉评审后的 v2 见 [`docs/eval-protocol-v2.md`](eval-protocol-v2.md)：外部判断分边界、数目、归属、连接、后果五维并各自绑定事实，冻结锚定合并提交，证据可靠性与充分性分开）。基准逐节穷举 27 份 A 层来源，包括 Kettle 2019–2025、CRLF 2026、九篇学术论文、Node.js 与 Pingora 公告、CVE 与 CWE/CAPEC，另登记 11 份 B 层书目。去重后主分母 D = 46 个现象，另有 4 个对照、4 个范围外现象。269 条事实只用来源原文，不含 fv-http 的用语；全文核验的 18 份来源，其引文已逐字比对；只经摘要读取的 9 份没有比对，涉及的现象按可靠性分层。边界维确定的现象与对照 20 个，数目维 12 个。已有成果只建索引：62 条定理按源码陈述登记量词、前提与结论。主分母中 23 个现象关联到全称或条件定理，10 个只有固定见证，13 个没有已有成果；这些都不是评分。七项指标全部待评价。主要依赖是执行者事先接触过 42 个现象、9 份来源只经摘要工具读取、19 个现象只出自 PortSwigger。见 [`docs/eval-v1.md`](eval-v1.md)。

<!-- entry results-main 1181 -->
- **EVAL-II：既有定理的解释能力（只评 L1、L2）。** 按协议 v3 固定评价对象（基准 `eval-benchmark-v1`、被评价对象 `db2cf1b`、62 条定理），逐条复核定理陈述（7 处与 EVAL-I 登记不同）、普遍性（全称 7、参数化 14、固定实例 34、分类计算 7）、前提依据与可满足性；72 个现象—定理对应中严格蕴含 1、条件蕴含 14、部分对应 24、仅相关 33。历史研究分类覆盖率 34–36/46，形式描述覆盖率 14–16/46。全称与参数化定理对主分母现象只给出「相关」（1 处部分对应），方向都是「满足前提时没有走私」；正面描述现象的都是固定实例或分类计算，偏差写在陈述里、没有定理层面的依据。覆盖集中在 PortSwigger 系列（只出自该系列的 19 个现象中 L2 达到 6 个，其余来源的 19 个中 2 个）。L3–L5 未评价，评价者不独立。见 [`docs/eval-v2.md`](eval-v2.md)。交叉评审后的更正轮次 `round-2b` 撤回了「严格蕴含 1」：对应细化到「现象 × 主张 × 定理」后，238 行中没有严格蕴含，PH-09 的主张 CL-071、CL-072 含响应队列的后果，定理没有给出（[`docs/eval-v2b.md`](eval-v2b.md)）。

<!-- entry results-main 1182 -->
- **EVAL-III：Profile 3.0 的表达能力。** 按协议 v4 第 5 节（[`docs/eval-protocol-v4.md`](eval-protocol-v4.md)），对 46 个主分母现象分别判定组件、组合、观察能否由 P3 冻结清单中的已有项表示，不要求 L1、L2 达到。在冻结的评价规则与已登记的资产范围内，3 个现象满足三项判据（PH-05、PH-18、PH-36），2 个证据不足，26 个本轮未找到符合条件的已有表示，15 个在声明范围之外；3–5/46 是协议评分区间，不是表达能力的上下界。三个达到的都是局部表示（角色抽象、条件替换或部分事实），都用到为来源加入的定义。组件 8–10、组合 13、观察 31（其中 9 个四维未定、凭说明达到）。没有证明任何现象不可表达；最直接可见的限制是已有 HTTP 实例与组件定义的覆盖，组合算子与观察语义是否另有限制仍开放。见 [`docs/eval-v3.md`](eval-v3.md)（交叉评审后按 EVAL-F09–F12 修订）。


<!-- entry results-main 1183 -->
- **EVAL-IV：SD v1.0 与外部判断的一致性。** 按协议 v5（[`docs/eval-protocol-v5.md`](eval-protocol-v5.md)），只在外部判断已确定、形式对象由 round-3 的组件推出、判定值由已有定理给出时比较。结果：边界维外部已确定 20 个、可比较 0 个，数目维已确定 12 个、可比较 0 个；两维一致率无定义，可比较率为 0。这不是 SD 与历史事实不一致。原因依次是：外部判断没有说明分歧处字节被读出（5），没有形式对象（边界 7、数目 2），只有按来源写出的对象（边界 6、数目 1），对象可构造而没有判定（PH-05、PH-18），数目维另有 9 个没有 SD 对应。外部判断与 SD 的对应在两维上都只有一个方向（`¬HopSI` 推出结束位置不同，反之不成立；`MTBaseline.sd_count`：下游多读报文推出违反）。`SDControls` 中按公开类别写出的配置判定全部与外部判断相合（边界 9/9，数目 1/1），只算定义一致性。外部判断中边界维没有一个 `no`，对照的边界维与数目维都未确定，所以误报无法检验。见 [`docs/eval-v4.md`](eval-v4.md)。
- **EVAL-IV 更正（EVAL-F13–F16，round-4b）。** 按协议 v6（[`docs/eval-protocol-v6.md`](eval-protocol-v6.md)），形式对象分四个证据状态登记：载体可用、对象实例化、对应现象、判定成立。PH-05、PH-18 只达到载体可用，所以「对象可构造而没有判定」的说法撤回，原因改为没有实例化。边界性质一致与完整 SD 判定一致分开计算，完整判定需要 `Exclusive` 的依据。数目相同不能检验误报，因为 `sd_count` 只有一个方向，只有 `boundary = no` 能检验。E 级分三层：边界维标签相合 9/9，其中满足 K2 的 6 个，缺少 K2 的 3 个。可比较率仍为 0：既没有证伪 SD，也没有验证 SD。见 [`docs/eval-v4b.md`](eval-v4b.md)。

<!-- entry results-main 1184 -->
- **EVAL-V：解释的独立性、条件性与普遍性。** 按协议 v7（[`docs/eval-protocol-v7.md`](eval-protocol-v7.md)），「理论解释了现象」分为三种证据等级：联合表示、条件推导（`P1 ∧ … ⇒ Q`）、独立解释，分别统计。主分母 46 个现象中，联合表示 0 个，条件推导 8 个（11 行），独立解释 0 个；L4、L5 的独立统计与连续统计都是 0。11 行推导的结论都是固定字节上读出的请求或响应，不是 SD 或另一个已命名标准的判定；14 条前提中只有 2 条登记为 I 类依据（Klein 对超时后复用连接的描述、RFC 9113 §8.1.1 对逐段转发的承认；EVAL-VI 更正：两者只说明存在或规范允许，不说明被研究的组件有这一行为），9 条只有同源依据；13 条推导定理中 6 条所用偏差为同一来源加入。没有结果泄漏，也没有由结果反推的前提。缺口都记为检索范围内未找到或模型范围之外，没有一个记为已证明的限制。21 条一般主张：formalized 2、partial 10、definitional 4、out_of_scope 5；其中 CL-003、CL-129、CL-169 的形式结果比主张更精确（`bv_excl`、`sd_count` 与 `overread_only`、`stream_comparable`）。见 [`docs/eval-v5.md`](eval-v5.md)。

<!-- entry results-main 1185 -->
- **EVAL-VI：第一阶段的综合评价（EVAL-FINAL）。** 按协议 v8（[`docs/eval-protocol-v8.md`](eval-protocol-v8.md)），对候选 T0 = (Profile v3, SD v1.0) 作最终裁决，并更正 EVAL-V 的四个问题（EVAL-F17–F20）。研究负责人的决定：T0 及其既有形式化成果没有达到 fv-http 对历史研究解释能力的预期。三个命题分开：已展示充分解释能力，否；数学上不可能达到，尚未证明（没有一个缺口是已证明的限制）；继续作为唯一研究方向，否。表示与判定分开后，JointRepresentation（载体、对象、对应）1 个（PH-36，单组件局部对应），JudgedRepresentation（再加判定）0 个；EVAL-V 报告中「没有一个现象有填好全部角色的具体对象」的说法更正。8 条 I 类依据中 5 条只说明规范允许（I-NORMATIVE），1 条只说明存在（I-EXISTENTIAL），2 条覆盖目标实例；推导前提中没有一条被确认独立。13 条推导定理的固定字节都没有与来源例子比对（`not_checked`），EVAL-V 记的 `instance = none` 是未检查。CL-111、CL-112 两行中主张的事实只满足定理前提，不由定理推出。敏感性分析：不要求判定标准时独立解释为 2（PH-08、PH-19），再按 I 类范围收紧又回到 0。第二阶段的候选无关评价要求采用 JD-I 的 RQ-01 至 RQ-19，EVAL 只提供材料；EVAL 材料达不到其中的两名编码者、正反例规模与留出材料三项。见 [`docs/eval-final.md`](eval-final.md)。

<!-- entry roadmap-done 1990 -->
| 理论解释能力评价 EVAL-I（EVAL01–EVAL10） | 完成：冻结协议 v1 与 v2（研究问题、来源途径 R1–R5、逐节穷举、评价单位与五元去重键、L0–L5 的必要证据、独立性检查 IC1–IC8、未达到原因代码、七项指标与分母；v2 增加五维外部判断、条件推导覆盖率与历史锚定）；目录 38 份来源（A 层 27、B 层 11）；现象 54 个（D = 46）、主张 180、事实 269、案例 18；已有成果索引 62 条定理；`make check-eval`。不评分 | [`eval-v1.md`](eval-v1.md) |

<!-- entry roadmap-done 1991 -->
| 理论解释能力评价 EVAL-II（EVAL11–EVAL20） | 完成：协议 v3（评价轮次、定理审计、现象—定理对应、评分范围）；`round-2/` 的评价对象、62 条定理审计、72 个对应、46 个现象的 L1、L2 判定；分类覆盖率 34–36/46，形式描述覆盖率 14–16/46；L3–L5 未评价 | [`eval-v2.md`](eval-v2.md) |

<!-- entry roadmap-done 1992 -->
| EVAL-II 更正（EVAL-F05–F08） | 完成：协议 v4（主张级对应与推出的对关系、严格与条件蕴含的规则 S1–S8、连续与独立两套指标、五类证据强度）；`round-2b/`：238 个主张级对应中没有严格蕴含，条件蕴含 13 个；覆盖率不变 | [`eval-v2b.md`](eval-v2b.md) |

<!-- entry roadmap-done 1993 -->
| 理论解释能力评价 EVAL-III（EVAL21–EVAL30） | 完成：语义空间固定为 P3 冻结清单；7 项嵌入与组合项登记；46 个现象的组件、组合、观察独立判定；可表示 3–5/46，L3 1–3/46，没有已证不可表达 | [`eval-v3.md`](eval-v3.md) |


<!-- entry roadmap-done 1994 -->
| 理论解释能力评价 EVAL-IV（EVAL31–EVAL40） | 完成：协议 v5（SD 判定对象、单向语义对应、可比较条件 K1–K4、等级 G1/G2/E、检索清单 245 条）；`round-4/`：边界 0/20、数目 0/12 可比较，一致率无定义；E 级边界 9/9、数目 1/1 相合；指出使问题可回答的三项外部工作 | [`eval-v4.md`](eval-v4.md) |
| EVAL-IV 更正（EVAL-F13–F16） | 完成：协议 v6（对象四个证据状态与组件角色、`hopsi`/`exclusive` 分别登记、两类一致性、能检验误报的否定判断、E 级三层）；`round-4b/`：PH-05、PH-18 改为没有实例化；E 级边界 9/9（K2 6，缺 K2 3）；可比较率仍为 0 | [`eval-v4b.md`](eval-v4b.md) |

<!-- entry roadmap-done 1995 -->
| 理论解释能力评价 EVAL-V（EVAL41–EVAL50） | 完成：协议 v7（三种证据等级、联合表示四部分与缺失类别、前提依据 I/S/O/none、条件推导蕴含式、循环与可满足性、L4/L5 两套统计、一般主张）；`round-5/`：联合表示 0、条件推导 8、独立解释 0；L4、L5 两套统计都为 0；一般主张 formalized 2、partial 10 | [`eval-v5.md`](eval-v5.md) |

<!-- entry roadmap-done 1996 -->
| 理论解释能力评价 EVAL-VI（EVAL51–EVAL60，EVAL-F17–F20） | 完成：协议 v8（表示与判定分开、I 类依据四种范围、推导拆分、字节检查状态、跨轮次一致性、最终能力矩阵、原因五类、依赖三种状态、敏感性口径、EQ1–EQ6、第二阶段比较基线两层）；`round-6/`：JointRepresentation 1、JudgedRepresentation 0、独立解释 0；确认独立的推导前提 0；研究负责人裁决 T0 没有达到预期；EVAL 第一阶段闭合 | [`eval-final.md`](eval-final.md) |

<!-- entry roadmap-coverage 2580 -->
| 理论解释能力评价第二阶段 | 第一阶段已闭合，T0 的评价数据不再改动。第二阶段比较候选 Ti = (Pi, SDi) 时，候选无关层采用 JD-I 的 RQ-01 至 RQ-19；EVAL 材料须先补：两名独立编码者（RQ-13）、每个目标问题正例与反例各不少于 10 个且来自至少 3 个家族（RQ-09）、候选冻结前封存的留出案例（RQ-12），以及固定字节是否取自来源例子的逐字比对 | [`eval-final.md`](eval-final.md) 第 8 节 |

<!-- entry limitations-scope 3210 -->
| EVAL-I | 只建立基准，没有评分，不说明 fv-http 能解释多少现象。评价者与理论属同一项目，执行者事先读过 fv-http 的映射文档：主分母 46 个现象中 42 个属于已接触类别，外部审阅 `NOT_PERFORMED`。9 份来源只经摘要工具读取，引文与定位没有逐字比对（可靠性 UNVERIFIED 1 个、MIXED 8 个）；外部判断五维由执行者标注，多数维度为未定；全文取得后，另 6 份来源的摘要定位被更正，并多出 2 个现象。19 个现象只有 PortSwigger 一个来源家族。B 层 11 份出处只登记书目 | [`eval-v1.md`](eval-v1.md) 第 7 节 |

<!-- entry limitations-scope 3211 -->
| EVAL-III | 只评到 L3（表示），不说明能否从 Profile 推出现象。三个维度分别选取形式对象，联合兼容性没有一般检查；三个达到的现象都是局部表示；「未找到已有表示」依赖本轮检索的完整性；组件只在已有定理给出该项读法时算达到，没有逐个检查 `theories/` 中其他实现模型；观察有 9 个凭说明达到；组件表示 6 处用到为来源加入的定义。评价者不独立 | [`eval-v3.md`](eval-v3.md) 第 5.1、6 节 |
| EVAL-II | 只评 L1、L2，不说明能否从 Profile 推出现象。审计与判定由执行 EVAL-I 的同一评价者完成，外部审阅 `NOT_PERFORMED`；脚本只检查结构、引用与规则一致，不检查判断本身。定理清单限于 EVAL-I 索引的 62 条，清单外的定理不使用。36 条组件前提中 32 条在定理层面无依据，3 条定理没有可满足性见证 | [`eval-v2.md`](eval-v2.md) 第 8 节 |


<!-- entry limitations-scope 3212 -->
| EVAL-IV | 没有一个现象可比较，所以既不支持也不否定 SD v1.0 与历史事实一致。`NONE` 只表示检索范围内没有判定值；E 级相合不是独立证据；`manifest`、`count_stated`、`direction` 是同一评价者的判断；对应依赖对来源用语的解释（O2-r 待审查）；基准中没有否定的边界判断，误报无法检验；数目相同不能检验误报（round-4b 更正）；本轮没有 `derived` 对象越过载体可用 | [`eval-v4.md`](eval-v4.md) 第 9、10 节，[`eval-v4b.md`](eval-v4b.md) 第 3、5 节 |

<!-- entry limitations-scope 3213 -->
| EVAL-V | 独立解释为 0，不说明理论不能解释这些现象：38 个现象没有推导候选是检索范围（沿用 round-2b）的结果，联合表示的缺口都记为未找到或范围之外。依据覆盖、来源特化与一般主张的读法是同一评价者的判断；固定字节是否取自来源例子没有逐字比对；判定标准按 v1 从严，只接受 SD 或另一个已命名标准；可满足性只说明前提在模型中不矛盾 | [`eval-v5.md`](eval-v5.md) 第 10 节 |

<!-- entry limitations-scope 3214 -->
| EVAL-VI | 裁决只适用于 T0 与基准 `eval-benchmark-v1`，不是对一切候选的评价；「没有达到」不等于「不可能达到」。原因归类中 retrieval 只说明检索范围内没有找到；I 类范围、推导拆分与依赖状态仍是同一评价者的判断；31 项依赖未确认，其中 13 条推导定理的固定字节没有比对；基准没有两名独立编码者、对照只有 4 个、没有留出材料，不能单独作为下一个候选的检验材料 | [`eval-final.md`](eval-final.md) 第 0、2、8 节 |

<!-- entry architecture-relations 6920 -->
| 公开走私研究 → 现有理论（理论解释能力评价 EVAL） | 概念（评价，不是定理）；EVAL-I 完成基准，EVAL-II 评定 L1、L2（round-2b 更正），EVAL-III 评定 Profile 3.0 的表示，EVAL-IV 评定 SD v1.0 与外部判断的一致性（可比较率 0），EVAL-V 评定解释的独立性（独立解释 0，条件推导 8），EVAL-VI 作综合裁决（T0 没有达到预期，第一阶段闭合） | `docs/eval-protocol.md`、`docs/eval-v1.md`、`docs/eval-v2.md`、`docs/eval-v2b.md`、`docs/eval-v3.md`、`docs/eval-v4.md`、`docs/eval-v4b.md`、`docs/eval-v5.md`、`docs/eval-final.md`、`evidence/eval/`、`scripts/check-eval.py` | 分母由来源章节决定，「没有模型」不是排除理由；事实不含 fv-http 用语；已有定理按源码陈述与散列登记，固定实例不能当作全称；分类最多支持 L1，循环论证最多 L2，L4 需要 I 类依据 |

<!-- entry architecture-frozen 1000 -->
| EVAL 协议 v1–v8 与评分规则、Schema（先合并），基准：来源、主张、事实、现象（第二步冻结），评价轮次 `round-<n>/`；各自锚定合并提交，只能追加 | `evidence/eval/freeze.json` | `scripts/check-eval.py --require-history` |

<!-- entry guide-paths 8120 -->

### 理论解释能力评价 EVAL

<!-- entry guide-paths 8130 -->

1. [`eval-protocol.md`](eval-protocol.md) 与 [`eval-protocol-v2.md`](eval-protocol-v2.md)：冻结的评价协议；v2 只写改动（五维外部判断、读取状态与可靠性、未达到原因次序、条件推导覆盖率、历史锚定）。v1 第 2 节是来源途径与逐节穷举，第 3 节是评价单位与去重键，第 5 节是 L0–L5 的必要证据，第 6 节是前提依据的 I、S、O 三类与独立性检查，第 8 节是七项指标与分母。
2. [`eval-v1.md`](eval-v1.md)：EVAL-I 报告。第 0 节是交叉评审后的修正，第 2 节是目录与全文取得后的更正，第 5 节是已有成果索引，第 6 节是验收问题的自查，第 8 节是需要研究负责人决定的事项，第 9 节是脚本生成的汇总与现象清单。
3. [`eval-protocol-v3.md`](eval-protocol-v3.md) 与 [`eval-v2.md`](eval-v2.md)：EVAL-II 的协议与报告。报告第 3 节是定理审计（陈述更正、普遍性、前提依据、可满足性、结论泄漏），第 4 节是现象—定理对应，第 5 节是 L1、L2 判定的理由，第 7 节是已经建立的结论及其适用边界，第 9 节是脚本生成的汇总与逐现象判定。
4. [`eval-protocol-v4.md`](eval-protocol-v4.md)、[`eval-v2b.md`](eval-v2b.md) 与 [`eval-v3.md`](eval-v3.md)：EVAL-II 的更正与 EVAL-III。协议 v4 第 1、2 节是主张级对应与严格、条件蕴含的规则，第 3、4 节是两套指标与证据强度，第 5 节是表示的判据；round-2b 报告第 1 节复核 PH-09；EVAL-III 报告第 2 节是嵌入与组合项审查，第 3 节是三个维度的判定，第 5 节是结论与证据边界。
5. [`eval-protocol-v5.md`](eval-protocol-v5.md) 与 [`eval-v4.md`](eval-v4.md)：EVAL-IV。协议第 1 节是 SD 的判定对象与对象来源，第 2 节是外部五维与 SD 性质的单向对应，第 3 节是可比较条件与等级，第 4 节是检索清单；报告第 4、5 节审计边界与数目判断，第 7 节是四个对照，第 9 节是结论与使问题可回答所需的工作。更正见 [`eval-protocol-v6.md`](eval-protocol-v6.md) 与 [`eval-v4b.md`](eval-v4b.md)：协议第 1 节是对象的证据状态，第 2、3 节是两类一致性与能检验误报的判断；报告第 3 节更正 `eval-v4.md` 第 9 节。
6. [`eval-protocol-v7.md`](eval-protocol-v7.md) 与 [`eval-v5.md`](eval-v5.md)：EVAL-V。协议第 0 节是三种证据等级与三条约束，第 1 节是联合表示的四部分，第 2 节是前提依据的四类，第 3 节是条件推导与独立解释的条件，第 6、7 节是 L4、L5 的两套统计；报告第 5 节列出全部条件推导的蕴含式，第 9 节是一般主张，第 10 节是结论与证据边界。
7. [`eval-protocol-v8.md`](eval-protocol-v8.md) 与 [`eval-final.md`](eval-final.md)：EVAL-VI，第一阶段的最终报告。报告第 0 节是裁决与三个命题，第 2 节回答 EQ1–EQ6，第 4 节是推导拆分，第 6 节是敏感性分析，第 8 节是第二阶段比较基线的两层与 JD-I 的对应；汇总块是最终能力矩阵。

<!-- entry theorems-lines 3300 -->

## 68. 理论解释能力评价 EVAL-I（EVAL01–EVAL10）

EVAL-I 没有新增定理。它在 `evidence/eval/prior-results.json` 中登记 62 条已有定理，每条都按源码陈述记下量词、前提、结论、是否固定实例，以及「它不说什么」。陈述散列由 `scripts/check-eval.py` 核对。登记不评分，也不表示定理能解释所关联的现象。例如：`Kettle.cl0_needs_a_deviation` 对所有 RFC profile 成立，但只在一段固定载荷上；`SDControls.ctl_p_clte` 是作者按公开类别写出的抽象配置上的计算，属于分类；`BodyDev.pair_ngx_xspec` 的前提恰好排除了 CL.0 所需的情形。见 [`eval-v1.md`](eval-v1.md) 第 5 节。

<!-- entry theorems-lines 3301 -->

## 69. 理论解释能力评价 EVAL-II（EVAL11–EVAL20）

EVAL-II 没有新增或修改定理。`evidence/eval/round-2/audit.json` 按源码陈述复核 62 条已有定理，记下普遍性、每条前提的种类与依据、可满足性见证和定理侧结论泄漏。要点：全称与参数化定理（如 `Ambiguity.req_unique`、`BodyDev.pair_ngx_xspec`、`TwoHop.two_hop_no_hv`）说明的是「满足前提时不发生」；正面描述现象的固定实例（如 `BodyDev.cl0_backend_smuggles`、`ConnState.pause_desync`、`Browser.csd_smuggles`）把偏差写在陈述里；round-2 曾登记 `NgxNgx.ngx_ngx_uri_var_smuggles` 严格蕴含来源主张，round-2b 按主张级复核后撤回（[`eval-v2b.md`](eval-v2b.md)）；`RSer.no_response_splitting_through_proxy`、`NgxFwd.ngx_fwd_dev_1xx_split`、`H2Resp.head_response_no_content` 没有登记可满足性见证。见 [`eval-v2.md`](eval-v2.md) 第 3、7 节。

<!-- entry theorems-lines 3302 -->

## 70. 理论解释能力评价 EVAL-III（EVAL21–EVAL30）

EVAL-III 没有新增或修改定理。`evidence/eval/round-3/embeddings.json` 登记表示中经过的 7 项：`P3Embed.of_parser_obs`、`P3Core.of_rel_obs`（读取器进入 P）；`P3Chain.JProf`、`P3Chain.jprof_parchain`（两跳请求链，前端固定为 nginx 读取器模型）；`P3Codec.ftb_dec`（降级链，后端只在读完整条转发时给出请求）；`P3Resp.WrP`、`P3Resp.RdP`（响应方向，写出与读取共用一个响应类型）。每项记下保持与不保持的观察。见 [`eval-v3.md`](eval-v3.md) 第 2 节。

<!-- entry theorems-lines 3303 -->

## 71. 理论解释能力评价 EVAL-IV（EVAL31–EVAL40）

EVAL-IV 没有新增或修改定理。`evidence/eval/round-4/inventory.json` 是检索清单：`theories/` 中陈述含 `BoundaryViolation`、`HopSI`、`StructIntegrity`、`Exclusive`、`SDsafe`、`NoBV` 或 `MsgViolation` 的全部 245 条定理，由 `scripts/check-eval.py --sd-inventory` 生成并核对完整。判定用到的定理链：`SDControls.ctl_*`、`wfb_spec`、`classify_sound` 与 `SDConsolidate.h1_msg_boundary`、`h1_exclusive`、`bv_excl`（配置上的 `¬HopSI` 或安全）；对应关系的依据是 `DAExternal.core_readings`（边界）与 `MTBaseline.sd_count`（数目，单向）。见 [`eval-v4.md`](eval-v4.md) 第 2、8 节。

<!-- entry theorems-lines 3304 -->

## 72. 理论解释能力评价 EVAL-V（EVAL41–EVAL50）

EVAL-V 没有新增或修改定理。条件推导沿用 round-2b 的 13 条推导定理（`BodyDev.cl0_backend_smuggles`、`ConnState.pause_desync`、`Browser.csd_smuggles` 等，另有 H2Stream 与 H2Trans 中的两个计算例子），逐条登记前提依据、结果泄漏、来源特化与可满足性。一般主张的形式对应引用 `SDConsolidate.bv_excl`、`DAExternal.dupread_only`、`MTBaseline.sd_count`、`DAExternal.overread_only`、`Stream.stream_comparable`、`SDAudit.BoundaryViolation`、`DAExternal.core_readings`、`Downgrade.TransAgree` 等已有项。见 [`eval-v5.md`](eval-v5.md) 第 5、9 节。

<!-- entry theorems-lines 3305 -->

## 73. 理论解释能力评价 EVAL-VI（EVAL51–EVAL60）

EVAL-VI 没有新增或修改定理。跨轮次一致性审计重算了 round-2b 登记的 62 条定理的陈述散列，与当前源码相同。推导拆分逐条说明定理实际推出的部分：例如 `ExpectTiming.expect_timing_safe` 推出「不跳过内容时没有走私」，没有推出出口会关闭连接；`TwoHop.two_hop_no_hv` 推出合规重新序列化之后变体不到达出口，没有推出入口会改写。见 [`eval-final.md`](eval-final.md) 第 2、4 节。
