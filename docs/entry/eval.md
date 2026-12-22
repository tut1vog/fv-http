<!-- 理论解释能力评价 EVAL：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-main 1180 -->
- **理论解释能力评价（EVAL）。** 回答一个问题：对已公开的 HTTP desync / 请求走私研究，能否脱离具体实现，只凭 Profile 属性及其组合，通过 SD 与相关理论解释其现象。EVAL-I 只建立基准，不评分。协议、评级尺度与 Schema 先于任何基准数据合并并冻结（[`docs/eval-protocol.md`](eval-protocol.md)；交叉评审后的 v2 见 [`docs/eval-protocol-v2.md`](eval-protocol-v2.md)：外部判断分边界、数目、归属、连接、后果五维并各自绑定事实，冻结锚定合并提交，证据可靠性与充分性分开）。基准逐节穷举 27 份 A 层来源，包括 Kettle 2019–2025、CRLF 2026、九篇学术论文、Node.js 与 Pingora 公告、CVE 与 CWE/CAPEC，另登记 11 份 B 层书目。去重后主分母 D = 46 个现象，另有 4 个对照、4 个范围外现象。269 条事实只用来源原文，不含 fv-http 的用语；全文核验的 18 份来源，其引文已逐字比对；只经摘要读取的 9 份没有比对，涉及的现象按可靠性分层。边界维确定的现象与对照 20 个，数目维 12 个。已有成果只建索引：62 条定理按源码陈述登记量词、前提与结论。主分母中 23 个现象关联到全称或条件定理，10 个只有固定见证，13 个没有已有成果；这些都不是评分。七项指标全部待评价。主要依赖是执行者事先接触过 42 个现象、9 份来源只经摘要工具读取、19 个现象只出自 PortSwigger。见 [`docs/eval-v1.md`](eval-v1.md)。

<!-- entry results-main 1181 -->
- **EVAL-II：既有定理的解释能力（只评 L1、L2）。** 按协议 v3 固定评价对象（基准 `eval-benchmark-v1`、被评价对象 `db2cf1b`、62 条定理），逐条复核定理陈述（7 处与 EVAL-I 登记不同）、普遍性（全称 7、参数化 14、固定实例 34、分类计算 7）、前提依据与可满足性；72 个现象—定理对应中严格蕴含 1、条件蕴含 14、部分对应 24、仅相关 33。历史研究分类覆盖率 34–36/46，形式描述覆盖率 14–16/46。全称与参数化定理对主分母现象只给出「相关」（1 处部分对应），方向都是「满足前提时没有走私」；正面描述现象的都是固定实例或分类计算，偏差写在陈述里、没有定理层面的依据。覆盖集中在 PortSwigger 系列（只出自该系列的 19 个现象中 L2 达到 6 个，其余来源的 19 个中 2 个）。L3–L5 未评价，评价者不独立。见 [`docs/eval-v2.md`](eval-v2.md)。

<!-- entry roadmap-done 1990 -->
| 理论解释能力评价 EVAL-I（EVAL01–EVAL10） | 完成：冻结协议 v1 与 v2（研究问题、来源途径 R1–R5、逐节穷举、评价单位与五元去重键、L0–L5 的必要证据、独立性检查 IC1–IC8、未达到原因代码、七项指标与分母；v2 增加五维外部判断、条件推导覆盖率与历史锚定）；目录 38 份来源（A 层 27、B 层 11）；现象 54 个（D = 46）、主张 180、事实 269、案例 18；已有成果索引 62 条定理；`make check-eval`。不评分 | [`eval-v1.md`](eval-v1.md) |

<!-- entry roadmap-done 1991 -->
| 理论解释能力评价 EVAL-II（EVAL11–EVAL20） | 完成：协议 v3（评价轮次、定理审计、现象—定理对应、评分范围）；`round-2/` 的评价对象、62 条定理审计、72 个对应、46 个现象的 L1、L2 判定；分类覆盖率 34–36/46，形式描述覆盖率 14–16/46；L3–L5 未评价 | [`eval-v2.md`](eval-v2.md) |

<!-- entry roadmap-coverage 2580 -->
| 理论解释能力评价 EVAL-III 及以后 | 研究负责人审查 EVAL-II 的判定后开始：L3–L5 与条件推导、独立推导两项覆盖率（L4 逐条查证 EVAL-II 登记为无依据的 32 条组件前提）、Profile 3.0 表达（EVAL-III）、SD 与外部判断在边界、数目两维上的一致率（EVAL-IV）、案例特化与额外假设（EVAL-V）、总评（EVAL-VI）。基准侧待办：补读 9 份只经摘要工具读取的来源全文；收录已知遗漏（gixy、websocket-smuggle、Pingora 2026、Traefik CVE-2026-71324、H3Act）；读取 B 层出处的正文。分母的任何增补都形成新的基准版本，成绩并列公布 | [`eval-v1.md`](eval-v1.md) 第 7、8 节 |

<!-- entry limitations-scope 3210 -->
| EVAL-I | 只建立基准，没有评分，不说明 fv-http 能解释多少现象。评价者与理论属同一项目，执行者事先读过 fv-http 的映射文档：主分母 46 个现象中 42 个属于已接触类别，外部审阅 `NOT_PERFORMED`。9 份来源只经摘要工具读取，引文与定位没有逐字比对（可靠性 UNVERIFIED 1 个、MIXED 8 个）；外部判断五维由执行者标注，多数维度为未定；全文取得后，另 6 份来源的摘要定位被更正，并多出 2 个现象。19 个现象只有 PortSwigger 一个来源家族。B 层 11 份出处只登记书目 | [`eval-v1.md`](eval-v1.md) 第 7 节 |

<!-- entry limitations-scope 3211 -->
| EVAL-II | 只评 L1、L2，不说明能否从 Profile 推出现象。审计与判定由执行 EVAL-I 的同一评价者完成，外部审阅 `NOT_PERFORMED`；脚本只检查结构、引用与规则一致，不检查判断本身。定理清单限于 EVAL-I 索引的 62 条，清单外的定理不使用。36 条组件前提中 32 条在定理层面无依据，3 条定理没有可满足性见证 | [`eval-v2.md`](eval-v2.md) 第 8 节 |

<!-- entry architecture-relations 6920 -->
| 公开走私研究 → 现有理论（理论解释能力评价 EVAL） | 概念（评价，不是定理）；EVAL-I 完成基准，EVAL-II 评定 L1、L2 | `docs/eval-protocol.md`、`docs/eval-v1.md`、`docs/eval-v2.md`、`evidence/eval/`、`scripts/check-eval.py` | 分母由来源章节决定，「没有模型」不是排除理由；事实不含 fv-http 用语；已有定理按源码陈述与散列登记，固定实例不能当作全称；分类最多支持 L1，循环论证最多 L2，L4 需要 I 类依据 |

<!-- entry architecture-frozen 1000 -->
| EVAL 协议 v1、v2、v3 与评分规则、Schema（先合并），基准：来源、主张、事实、现象（第二步冻结），评价轮次 `round-<n>/`；各自锚定合并提交，只能追加 | `evidence/eval/freeze.json` | `scripts/check-eval.py --require-history` |

<!-- entry guide-paths 8120 -->

### 理论解释能力评价 EVAL

<!-- entry guide-paths 8130 -->

1. [`eval-protocol.md`](eval-protocol.md) 与 [`eval-protocol-v2.md`](eval-protocol-v2.md)：冻结的评价协议；v2 只写改动（五维外部判断、读取状态与可靠性、未达到原因次序、条件推导覆盖率、历史锚定）。v1 第 2 节是来源途径与逐节穷举，第 3 节是评价单位与去重键，第 5 节是 L0–L5 的必要证据，第 6 节是前提依据的 I、S、O 三类与独立性检查，第 8 节是七项指标与分母。
2. [`eval-v1.md`](eval-v1.md)：EVAL-I 报告。第 0 节是交叉评审后的修正，第 2 节是目录与全文取得后的更正，第 5 节是已有成果索引，第 6 节是验收问题的自查，第 8 节是需要研究负责人决定的事项，第 9 节是脚本生成的汇总与现象清单。
3. [`eval-protocol-v3.md`](eval-protocol-v3.md) 与 [`eval-v2.md`](eval-v2.md)：EVAL-II 的协议与报告。报告第 3 节是定理审计（陈述更正、普遍性、前提依据、可满足性、结论泄漏），第 4 节是现象—定理对应，第 5 节是 L1、L2 判定的理由，第 7 节是已经建立的结论及其适用边界，第 9 节是脚本生成的汇总与逐现象判定。

<!-- entry theorems-lines 3300 -->

## 68. 理论解释能力评价 EVAL-I（EVAL01–EVAL10）

EVAL-I 没有新增定理。它在 `evidence/eval/prior-results.json` 中登记 62 条已有定理，每条都按源码陈述记下量词、前提、结论、是否固定实例，以及「它不说什么」。陈述散列由 `scripts/check-eval.py` 核对。登记不评分，也不表示定理能解释所关联的现象。例如：`Kettle.cl0_needs_a_deviation` 对所有 RFC profile 成立，但只在一段固定载荷上；`SDControls.ctl_p_clte` 是作者按公开类别写出的抽象配置上的计算，属于分类；`BodyDev.pair_ngx_xspec` 的前提恰好排除了 CL.0 所需的情形。见 [`eval-v1.md`](eval-v1.md) 第 5 节。

<!-- entry theorems-lines 3301 -->

## 69. 理论解释能力评价 EVAL-II（EVAL11–EVAL20）

EVAL-II 没有新增或修改定理。`evidence/eval/round-2/audit.json` 按源码陈述复核 62 条已有定理，记下普遍性、每条前提的种类与依据、可满足性见证和定理侧结论泄漏。要点：全称与参数化定理（如 `Ambiguity.req_unique`、`BodyDev.pair_ngx_xspec`、`TwoHop.two_hop_no_hv`）说明的是「满足前提时不发生」；正面描述现象的固定实例（如 `BodyDev.cl0_backend_smuggles`、`ConnState.pause_desync`、`Browser.csd_smuggles`）把偏差写在陈述里；唯一严格蕴含来源主张的是 `NgxNgx.ngx_ngx_uri_var_smuggles`；`RSer.no_response_splitting_through_proxy`、`NgxFwd.ngx_fwd_dev_1xx_split`、`H2Resp.head_response_no_content` 没有登记可满足性见证。见 [`eval-v2.md`](eval-v2.md) 第 3、7 节。
