<!-- 异构理论族 TD-Σ（TD 的第二条设计路线）：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1206 -->
- **TD-Σ-I：理论资产与证据审计（TDS01–TDS10）。** 异构理论族路线的第一轮：先允许理论异构，再研究哪些异构性可以严格消除。按最低描述规范，已有成果可登记为 32 项资产（17 项完整局部理论、5 项语义模块、7 项证明工具、3 项证据材料），一个 Rocq 模块不自动成为一个理论。证据分五层（分类、形式表示、证据对应、独立支持、独立评价）分别登记：形式表示普遍成立，证据对应最多部分成立，独立支持与独立评价在全部资产与历史类别上都没有一项成立。kettle-mapping 的「十类都有覆盖」只对应形式表示，主分母中有 7 个现象在十类之外。33 项理论关系中已证 23 项，其中 D1 上 SD 与两个目标在 Q-CROSS 上等价、在 Q-END 上分离。没有新定理，没有候选，没有读取 EB 封存材料。见 [`td-sigma-v1.md`](td-sigma-v1.md)。

<!-- entry roadmap-done 2008 -->
| 异构理论族 TD-Σ-I（TDS01–TDS10） | 交叉评审有条件通过，TDS-F01–F05 已整改：设计章程、最低描述规范、资产清单、五层证据、标签独立性、研究域与关系、退化风险，16 项交给 TD-Σ-II 的义务；`make check-td-sigma` | [`td-sigma-v1.md`](td-sigma-v1.md) |

<!-- entry limitations-scope 3332 -->
- **异构理论族审计（TD-Σ-I）**：资产的合并与现象到历史类别的归入是一人的人工判断，没有第二人核对；7 项理论关系只是论证，没有机器检查。证据层次全部取自已有记录，独立支持与独立评价的 OPEN 表示没有记录，不表示已被否定。见 [`td-sigma-v1.md`](td-sigma-v1.md) 第 11 节。

<!-- entry guide-paths 8164 -->
14. [`td-sigma-v1.md`](td-sigma-v1.md)：TD-Σ-I 报告，已有理论作为异构理论族的子理论各自能解释到哪一层。第 0 节是结论，第 3 节是资产清单，第 4、5 节是历史分类与证据层次，第 10 节是交给 TD-Σ-II 的义务。登记在 `evidence/td-sigma/`。

<!-- entry results-main 1206 -->
- **TD-Σ-II-A：异构理论族的第一个原型（TDS11–TDS20）。** 局部理论有了最低的数学接口：研究域、观察和它所说的话。所说的话是关系，可以不回答，也不要求可计算。带标签的不交并按标签调用原有判定，不增也不减。所有子理论可靠、矛盾单独登记时，增加子理论不会减少已有的确定回答；三个合成反例说明，结论整体并不保持，可靠性不能去掉，「取第一个适用的理论」这种选择方式也会丢掉回答。SM-D1、TS-SD、TS-T1、TS-TDB 组成的原型中，三者一致，在 Q-CROSS、Q-END 与来源上的回答都等于 T1 的回答，三者的积也只区分 T1 区分的执行：联合观察相对 T1 没有增加信息。关系表严格少于 T1 却对这三类问题仍然充分，是一个严格更粗的公共抽象实例。TD-α v1.0 的保证推出系统的每条执行都合法、SD 安全且没有 Q-END；逆命题没有建立。见 [`td-sigma-ii-a-v1.md`](td-sigma-ii-a-v1.md)。

<!-- entry results-proved 1311 -->
- TDS11–TDS18（TD-Σ-II-A）：局部理论接口、带标签不交并的嵌入与语义保持、可靠时的保守扩展及三个合成反例、四种结果的适用关系；D1 原型的可靠性、一致性、积与 T1 等价、理论族回答等于 T1；TD-α 正式保证到合法性、SD 安全与无 Q-END 的单向桥接。全部不含公理。

<!-- entry roadmap-done 2008 -->
| 异构理论族原型 TD-Σ-II-A（TDS11–TDS20） | 完成，交叉评审通过（整改 TDS-F06–F10）：局部理论接口、不交并、保守扩展、D1 原型、TD-α 到执行层的桥接、可恢复性矩阵与贡献登记；`make check-td-sigma` | [`td-sigma-ii-a-v1.md`](td-sigma-ii-a-v1.md) |

<!-- entry limitations-scope 3332 -->
- **异构理论族原型（TD-Σ-II-A）**：只有 D1、三类问题和三个子理论；在这里理论族归约到 T1，不推出在其他研究域或任务上成立。理论族的结果在命题层面陈述，没有统一的判定算法。TD-α 桥接的逆命题没有建立。SD 载体能否决定来源没有证明。没有历史解释能力的评价。见 [`td-sigma-ii-a-v1.md`](td-sigma-ii-a-v1.md) 第 13 节。

<!-- entry architecture-relations 6976 -->
| 局部理论接口 → 带标签不交并；D1 原型 → T1；TD-α 保证 → D1 执行（TD-Σ-II-A） | 定理：`TSFamily.says_emb`、`TSFamily.sound_conservative`、`TSProto.union_is_t1`、`TSProto.product_t1`、`TSProto.alpha_sd` | `theories/TSFamily.v`、`theories/TSProto.v`、`evidence/td-sigma/ii-a.json` | 互补覆盖（SO-17）；T1 回答不了的任务（SO-18） |

<!-- entry guide-paths 8164 -->
15. [`td-sigma-ii-a-v1.md`](td-sigma-ii-a-v1.md)：TD-Σ-II-A 报告，几套已有理论放在一起后多了什么。第 0 节是结论，第 4 节是保守扩展的反例，第 8 节说明 D1 原型为什么归约到 T1，第 10 节是可恢复性矩阵。定理从 `theories/TSFamily.v` 的 `theory` 与 `says_emb` 读起，再读 `theories/TSProto.v` 的 `union_is_t1`。

<!-- entry theorems-lines 3321 -->

## 异构理论族原型 TD-Σ-II-A（TDS11–TDS20）

见 [`td-sigma-ii-a-v1.md`](td-sigma-ii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSFamily.emb_label`、`TSFamily.emb_apart`、`TSFamily.emb_inj` | 标签区分理论；嵌入是单射 | 单射要求标签相等可判定 |
| `TSFamily.says_emb`、`TSFamily.sound_emb` | 不交并在嵌入的观察上所说的就是原理论所说的；局部可靠性保留（Σ-A） | — |
| `TSFamily.sound_no_conflict`、`TSFamily.sound_answer`、`TSFamily.says_perm`、`TSFamily.blind_same` | 适用的理论都可靠时回答为真且没有矛盾；结果与顺序无关；由声明事实计算的适用关系看不到答案 | 适用推出在研究域内 |
| `TSFamily.sound_conservative` | 增加子理论不减少已有的确定回答（Σ-B 的正面部分） | 扩展后的子理论都可靠 |
| `TSFamily.conflict_blame` | 矛盾推出适用关系越出研究域或有子理论不可靠 | — |
| `TSFamily.Synthetic.cons_changes`、`TSFamily.Synthetic.unsound_breaks`、`TSFamily.Synthetic.first_breaks` | 结论整体不保持；去掉可靠性或改用按顺序选择时，一般保证会失效 | 合成例子 |
| `TSProto.fam_sound`、`TSProto.fam_no_conflict`、`TSProto.fam_agree` | SD、T1、关系表在三类问题上可靠、不矛盾、回答一致 | D1 的合法执行 |
| `TSProto.sd_factor`、`TSProto.product_t1`、`TSProto.union_is_t1` | SD 载体与关系表是 T1 观察的函数；三者的积与 T1 区分相同；理论族的回答等于 T1 的（Σ-C） | D1 的合法执行；Q-CROSS、Q-END、来源 |
| `TSProto.tb_coarser` | 关系表严格少于 T1，对三类问题仍可靠且完整 | D1 的合法执行 |
| `TSProto.sd_qc_complete`、`TSProto.sd_silent` | SD 只回答 Q-CROSS | D1 的合法执行 |
| `TSProto.alpha_legal`、`TSProto.alpha_sd`、`TSProto.entry_sd`、`TSProto.alpha_t1` | TD-α 保证的系统，每条执行合法、SD 安全且没有 Q-END | GuarR，或 `decideAlpha` 为 Guaranteed |

<!-- entry results-main 1206 -->
- **TD-Σ v0.1：第一个异构候选理论（TDS31–TDS40）。** 原定的 TDS21–TDS30 已撤回。17 项完整局部理论逐项审阅后，12 项作为 Profile 子空间进入候选：RFC 读法对、共同接受、配对、偏差后端、浏览器前端、Expect 时机、HTTP/2 降级、响应转发、SD 载体、T1、TD-β、TD-α。P_Σ 与 S_Σ 是带标签的不交并，SD_Σ(ι_i s) := SD_i(s)；每个成员保留原理论自己的 Profile 类型、系统类型与安全谓词；有的成员共用同一类型（例如 T1 与 TD-β），冗余保留。每个成员至少有一条成员定理，证明直接调用已有定理；SD_Σ 不是常值，nginx 前端接 CL.0 偏差后端的配置由已有见证否定。成员之间登记了五条已证明的对应（偏差即配对、浏览器归约到配对、SD 与 TD-β 在 D1 上与 T1 一致、TD-α 系统落在 T1 安全集合内）。解释能力登记中，11 个历史类别有 7 类带部分数学内容，其中 6 类只有安全保证，1 类有模型中的见证；没有完整解释，没有新增现实证据。各成员的安全谓词表达不同的命题，只有 4 个成员与 Q-CROSS、Q-END 有已证明的对应。不主张异构性必要、优于 T1 或任何最小性。见 [`td-sigma-v0.1.md`](td-sigma-v0.1.md)。

<!-- entry results-proved 1311 -->
- TDS32–TDS34（TD-Σ v0.1）：异构 Profile 空间与安全谓词的嵌入等式；12 个成员各自的安全定理或反例（由已有定理直接得到）；成员之间的五条对应；SD_Σ 非常值。全部不含公理。

<!-- entry roadmap-done 2008 -->
| 异构候选 TD-Σ v0.1（TDS31–TDS40） | 交叉评审接受（整改 TDS-F11–F15），未冻结：17 项理论的审阅、12 个成员的 P_Σ、S_Σ、SD_Σ、成员定理与对应、成员清单、安全谓词登记、解释能力登记，LE-09 至 LE-17、LE-19 的采用登记；`make check-td-sigma` | [`td-sigma-v0.1.md`](td-sigma-v0.1.md) |

<!-- entry limitations-scope 3332 -->
- **异构候选（TD-Σ v0.1）**：每个成员只重述了一两条代表定理，多数历史类别的见证没有接入成员；跨成员的系统组合没有定义；适用关系与识别成本沿用 SO-02。P_Σ 是候选输入空间，元素可以是配置、行为集合、执行或观察，不是实现 Profile。解释能力登记是回溯审计，不说明历史解释成立，也不是评价。Σ-D、严格互补、最小观察与跨成员组合留作后续义务（SO-17、SO-20、SO-21、SO-22）。见 [`td-sigma-v0.1.md`](td-sigma-v0.1.md) 第 10 节。

<!-- entry architecture-relations 6976 -->
| 12 项局部理论 → 异构 Profile 空间 P_Σ 与 SD_Σ（TD-Σ v0.1） | 定理：`TSCand.SDSig_emb`、`TSCand.transfer`、`TSCand.sigma_nonuniform`、`TSCand.dev_is_pair`、`TSCand.tdb_t1`、`TSCand.tda_t1` | `theories/TSCand.v`、`evidence/td-sigma/v01.json` | 信息互补（SO-20）、最小观察（SO-21）、跨成员组合（SO-22） |

<!-- entry guide-paths 8164 -->
16. [`td-sigma-v0.1.md`](td-sigma-v0.1.md)：TD-Σ v0.1 报告，第一个有实际成员的异构候选。第 2 节是 17 项理论的审阅，第 4 节是成员清单，第 5 节是各成员安全谓词的差异，第 7 节是解释能力登记。定理从 `theories/TSCand.v` 的 `P`、`Sys`、`SD` 与 `SDSig_emb` 读起。

<!-- entry theorems-lines 3321 -->

## 异构候选 TD-Σ v0.1（TDS31–TDS40）

见 [`td-sigma-v0.1.md`](td-sigma-v0.1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSCand.SDSig_emb`、`TSCand.sysSig_emb`、`TSCand.transfer` | SD_Σ 在 ι_i 上就是 SD_i；成员的安全定理原样迁移到 P_Σ | — |
| `TSCand.rfc_safe`、`TSCand.ps_safe` | 两个 RFC 读法在共同接受处边界相同；作为消息读方共同接受唯一 | 全部 Profile 对 |
| `TSCand.compose_safe`、`TSCand.rfc_backend_safe` | 写出类落在后端忠实闭包内即不走私；合规写出接 RFC 后端安全 | — |
| `TSCand.dev_is_pair`、`TSCand.dev_refuted` | 偏差后端的系统就是配对系统；nginx 前端接 CL.0 偏差后端时安全谓词不成立 | 已有见证 |
| `TSCand.brw_safe`、`TSCand.brw_of_pair` | 浏览器的允许请求序列上，后端读出转发序列的前缀；配对安全推出浏览器系统安全 | 后端只对 POST 之外的方法忽略正文；`br_ok`；允许的非 Cors fetch |
| `TSCand.time_safe`、`TSCand.h2_safe`、`TSCand.resp_safe`、`TSCand.tda_safe` | Expect 时机、HTTP/2 降级、响应经代理、TD-α 语言对各自的安全定理 | 服务器不跳过最终响应；按数据长度写 Content-Length；序列化闸门；GuarR |
| `TSCand.sd_t1`、`TSCand.tdb_t1`、`TSCand.tda_t1` | SD 载体、TD-β、TD-α 与 T1 的对应 | D1 的合法执行 |
| `TSCand.tda_v1_safe` | TD-α v1.0 判定为 Guaranteed 时，得到 L_alpha 上的 GuarR 与原生 SysSafe | `decideAlpha` 的证据 |
| `TSCand.sigma_nonuniform` | SD_Σ 不是常值 | — |

<!-- entry results-main 1206 -->
- **TD-Σ v0.2：候选接受问题（TDS41–TDS50）。** 评价对象带声明的事实（值加证明），候选据此说明哪些成员适用、各自说什么，输出不适用、未决、确定回答或冲突四种结果之一。两个评价族：D1 执行上的 Q-CROSS、Q-END（MT1、MTDB、MSD、MTDA），两跳系统上后端是否可能读出转发前缀之外的内容（MPAIR、MDEV）。适用关系只看事实是否给出，回答已证明为真，冲突被排除；八个实例覆盖确定回答的两个方向、证据不足的未决与不适用，检查器从给出的事实算出适用成员来核对实例。四种结果是命题，输出记录只有描述；EF-PAIR 中适用成员的标签就决定回答，事实独立性仍 OPEN，它的结果不能说明独立的历史解释能力。重新审查后，v0.1 的七项 PARTIAL 中六项只有安全保证，只有 CL.0（HC-05）是模型解释，并有依据链与四项模型假设的对照。按 JDC 1.2 写了提交草案（含 TI-01 的 system 字段），C6、C7、C9 与 ET-EXPLAIN 适配程序仍缺，暂不进入预审。见 [`td-sigma-v0.2.md`](td-sigma-v0.2.md)。

<!-- entry results-proved 1311 -->
- TDS43、TDS44、TDS48（TD-Σ v0.2）：两个评价族上事实驱动的适用关系、回答的可靠性与无冲突、八个输出实例。全部不含公理。MT1 经自身的观察 `JCLocal.t1_obs` 与判定回答，由 `JCLocal.t1_exact` 对应目标（`TSEval.D1.t1_reference`）；`TSEval.Pair.prefix_label_decides` 说明 EF-PAIR 中适用标签决定回答。

<!-- entry roadmap-done 2008 -->
| 评价接口 TD-Σ v0.2（TDS41–TDS50） | 完成，待交叉评审：两个评价族、四种输出、七项 PARTIAL 的重新审查、解释依据链与假设对照、JDC 1.2 提交草案；预审 NOT_READY | [`td-sigma-v0.2.md`](td-sigma-v0.2.md) |

<!-- entry limitations-scope 3332 -->
- **评价接口（TD-Σ v0.2）**：只有 6 个成员进入评价族；事实由提交方给出，证据等级与独立性没有登记，EF-PAIR 中标签决定回答；MSD 的判断是命题而非可执行判定，MTDA 只在给定契约证据时可计算；四种结果是命题，输出记录没有实现；唯一的模型解释（HC-05）依赖一个过宽的后端假设与只在模型内成立的前端。见 [`td-sigma-v0.2.md`](td-sigma-v0.2.md) 第 10 节。

<!-- entry architecture-relations 6976 -->
| 带事实的评价对象 → TD-Σ 候选的四种输出（TD-Σ v0.2） | 定理：`TSEval.D1.d1_blind`、`TSEval.D1.d1_answer`、`TSEval.D1.d1_no_conflict`、`TSEval.Pair.prefix_answer` | `theories/TSEval.v`、`evidence/td-sigma/v02.json` | 事实的证据等级（JDC C6）；其余六个成员进入评价族 |

<!-- entry guide-paths 8164 -->
17. [`td-sigma-v0.2.md`](td-sigma-v0.2.md)：TD-Σ v0.2 报告，候选怎样接受一个问题。第 2 节是两个评价族，第 4 节是输出实例，第 5 节是七项 PARTIAL 的重新审查。定理从 `theories/TSEval.v` 的 `D1.app` 与 `D1.d1_answer` 读起。

<!-- entry theorems-lines 3321 -->

## 评价接口 TD-Σ v0.2（TDS41–TDS50）

见 [`td-sigma-v0.2.md`](td-sigma-v0.2.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSEval.D1.d1_blind`、`TSEval.Pair.prefix_blind` | 哪些成员适用只由哪些事实给出决定 | — |
| `TSEval.D1.d1_sound`、`TSEval.D1.d1_answer`、`TSEval.D1.d1_no_conflict` | D1 评价族的四个成员可靠；回答为真；没有冲突 | 事实是值加证明 |
| `TSEval.Pair.prefix_sound`、`TSEval.Pair.prefix_answer`、`TSEval.Pair.prefix_no_conflict` | 两跳评价族的两个成员可靠；回答为真；没有冲突 | 同上 |
| `TSEval.D1.skip2_out`、`TSEval.D1.close4_out`、`TSEval.D1.bare_out` | 记录上的确定回答；没有事实时不适用 | JDDomain 的示例执行 |
| `TSEval.D1.close4_sd_undecided`、`TSEval.D1.system_undecided` | 成员适用而沉默：证据不足时未决 | 只有 MSD；或 TD-α 未判为 Guaranteed |
| `TSEval.D1.system_out` | 没有执行记录时，TD-α v1.0 的 Guaranteed 判定回答两个目标都不发生 | decideAlpha 为 Guaranteed |
| `TSEval.Pair.rfc_pair_out`、`TSEval.Pair.cl0_pair_out` | 两跳问题的两个方向：RFC 后端不可能，cl0_all 偏差后端可能 | — |


<!-- entry results-main 1206 -->
- **TD-Σ v0.3：输出记录与评价准备（TDS51–TDS60）。** 候选现在在 EF-D1 上计算自己的输出：对一个问题与一个评价对象，`TSOut.Out.explain` 给出每个成员是否适用、说了什么、依据哪条定理，或为什么未决，以及执行级、系统级与整族三个判断。执行入口只收匿名执行并检查合法性，系统入口只收 TD-α 证据（仍需要运行），两类判断分开，两者都回答时不会相反（执行级可以回答而系统级未决）。计算出的判断就是 v0.2 中的结果，冲突不可达；九个完整实例由 `vm_compute` 在原始输入上算出，检查器在输入上重算目标。按 LE-27 复用 LR 的三项模型见证（PR #579），HC-04、HC-07、HC-10 由只有安全保证升为模型解释，只在模型内。C6 登记六项事实的来源、版本、等级与方向，EF-PAIR 的回答都是条件结论；C9 审计中 EF-PAIR 因参数同源、研究域在已知结论后选定、事实取得过程而不具备独立评价资格（标签决定答案本身不作否定理由）；IV 证据适用性审查完成，没有一条已证明的对应。ET-VERDICT 与 ET-EXPLAIN 分别判为 NOT_READY，不进入正式预审。见 [`td-sigma-v0.3.md`](td-sigma-v0.3.md)。

<!-- entry results-proved 1311 -->
- TDS51–TDS54（TD-Σ v0.3）：可计算的输出记录、两个入口与它们的分开，判断与 TSEval 结果的等价，无冲突，九个完整实例。全部不含公理。

<!-- entry roadmap-done 2008 -->
| 输出记录与评价准备 TD-Σ v0.3（TDS51–TDS60） | 进行中（草稿 PR）：输出记录与两个入口、完整实例、C6、C7、C9 登记、IV 对应、HC-04、HC-07、HC-10 的模型解释；ET-VERDICT、ET-EXPLAIN 都 NOT_READY | [`td-sigma-v0.3.md`](td-sigma-v0.3.md) |

<!-- entry limitations-scope 3332 -->
- **输出记录（TD-Σ v0.3）**：只覆盖 EF-D1；MSD 的判断不计算，记录不保留它的回答；系统入口是依赖运行的系统证据入口，原生系统评价没有；EF-PAIR 不具备独立评价资格，后端偏差是同源事实；IV 的组件语义与 TD-Σ 的事实之间没有已证的对应；HC-04、HC-07、HC-10 的模型解释依赖未合入的 PR #579，三个成员没有评价接口。见 [`td-sigma-v0.3.md`](td-sigma-v0.3.md) 第 11 节。

<!-- entry architecture-relations 6976 -->
| 匿名执行或 TD-α 证据 → TD-Σ 的输出记录（TD-Σ v0.3） | 定理：`TSOut.Out.explain_correct`、`TSOut.Out.explain_iff`、`TSOut.Out.exec_sys_consistent`、`TSOut.Out.explain_exec_refuses` | `theories/TSOut.v`、`evidence/td-sigma/v03.json` | 去标识化记录到 `JDDomain.exec` 的对应；MSD 的判定 |

<!-- entry guide-paths 8164 -->
18. [`td-sigma-v0.3.md`](td-sigma-v0.3.md)：TD-Σ v0.3 报告，候选怎样算出自己的输出。第 2 节是输出记录，第 4 节是完整实例，第 5、6 节是事实与独立性登记。定理从 `theories/TSOut.v` 的 `Out.explain` 与 `Out.explain_correct` 读起。

<!-- entry theorems-lines 3321 -->

## 输出记录 TD-Σ v0.3（TDS51–TDS54）

见 [`td-sigma-v0.3.md`](td-sigma-v0.3.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSOut.legalb_spec`、`TSOut.Out.explain_exec_refuses` | 合法性可判定；执行入口恰好拒绝不合法的输入 | — |
| `TSOut.Out.step_said`、`TSOut.Out.step_complete`、`TSOut.Out.sd_not_kept` | 记录中的每一个回答都是成员真正说的话；MT1、MTDB、MTDA 的回答都进入记录，MSD 的不进入 | — |
| `TSOut.Out.explain_correct`、`TSOut.Out.explain_iff` | 计算出的判断就是 TSEval.D1 的结果；从不是冲突 | — |
| `TSOut.Out.v_exec_no_sys`、`TSOut.Out.v_sys_no_rec`、`TSOut.Out.exec_sys_consistent` | 执行判断与系统判断分开计算，两者都回答时相同；`TSOut.Out.exec_without_sys`：一个回答、另一个未决是可能的 | — |
| `TSOut.Out.out_skip2` 等九个实例 | 原始输入上的完整记录 | `out_system` 等需要 decideAlpha 的判定 |

<!-- entry results-main 1206 -->
- **TD-Σ v0.4：实际候选能力与独立证据对应（TDS61–TDS70）。** 第一次接上已证明的独立组件语义：IV 的 `Leaves`（接受之后剩下的是输入的末尾）与 `Settled`（接受与到达方式无关）逐字重述在 `TSIV` 中。读方接受连成的 D1 读记录合法、执行入口接受它，这一点不用 IV（`TSIV.reads_legal`）；满足 `Leaves` 时记录中的读就是流上的接受（`TSIV.reads_bytes`）；满足 `Settled` 时同一输入上的完整记录只有一份（`TSIV.reads_unique`，不保证存在）。HAProxy 两条都有（QuietReports 的运行），nginx 只有 `Leaves`（N8u2）。接口对应是 CONDITIONAL（参数化证明加文本对应），端到端的实现对应是 OPEN。对实际组件，Q-CROSS、Q-END 的答案取决于写方报文边界，它没有独立来源，所以从独立事实到候选判断的示例结果是未决；缺的 IV 定理登记为 MI-1 至 MI-4。四项模型解释中只有 HC-05 能经候选接口表达。ET-VERDICT 的提交包（EF-D1 匿名执行判定子候选）已整理，评价方的记录经评价方自己的投影进入执行入口，补上的消费终点不改变判断（`TSET.verdict_pairs`），交 JD/JDC 预审。见 [`td-sigma-v0.4.md`](td-sigma-v0.4.md)。

<!-- entry results-proved 1311 -->
- TDS66、TDS69（TD-Σ v0.4）：接受连成的 D1 读记录合法并被执行入口接受；满足 `Leaves` 时与流的字节对应（没有它时不成立）；满足 `Settled` 时完整记录唯一；`Reads` 只覆盖读完整个输入的执行；两个由写方边界决定答案的例子。TDS-F30：评价方记录上的判断只看读的 (s, m)。全部不含公理。

<!-- entry roadmap-done 2008 -->
| 实际候选能力与独立证据 TD-Σ v0.4（TDS61–TDS70） | 完成，交叉评审有条件通过（整改 TDS-F27–F31）：IV 的 Leaves、Settled 接入 D1 记录（接口 CONDITIONAL，端到端 OPEN），示例结果未决；ET-VERDICT 提交包交 JD/JDC 预审；MI-1、MI-2 由 IV-V-A 研究 | [`td-sigma-v0.4.md`](td-sigma-v0.4.md) |

<!-- entry limitations-scope 3332 -->
- **独立证据（TD-Σ v0.4）**：IVBoth.v 不在本仓库的构建中，`Leaves`、`Settled` 是逐字重述；没有机械化代入；写方边界没有来源，对实际组件的判断未决；`Reads` 只覆盖读完整个输入的执行，记录的存在性没有证明；接受连成的记录不能表示跳过字节的读；nginx 的记录不唯一（N8u2）；定义闭包审计是文本上的。见 [`td-sigma-v0.4.md`](td-sigma-v0.4.md) 第 8 节。

<!-- entry architecture-relations 6976 -->
| IV 的接受（Leaves、Settled）→ D1 读记录 → TD-Σ 的执行入口（TD-Σ v0.4） | 定理：`TSIV.reads_legal`、`TSIV.reads_bytes`、`TSIV.reads_unique`、`TSIV.reads_explained` | `theories/TSIV.v`、`evidence/td-sigma/v04.json` | 每次接受消耗字节（MI-1）；nginx 的分段无关性（MI-2，N8u2）；写方边界（MI-3） |

<!-- entry guide-paths 8164 -->
19. [`td-sigma-v0.4.md`](td-sigma-v0.4.md)：TD-Σ v0.4 报告，独立的组件语义能让候选多说什么。第 2 节是 IV 的对应与缺的定理，第 3 节是从独立事实到判断的示例。定理从 `theories/TSIV.v` 的 `reads_legal` 读起。

<!-- entry theorems-lines 3321 -->

## 独立证据 TD-Σ v0.4（TDS66、TDS69）

见 [`td-sigma-v0.4.md`](td-sigma-v0.4.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSIV.reads_legal`、`TSIV.reads_explained` | 读方的接受连成合法的 D1 读记录，执行入口接受它 | 每次接受消耗字节；写方首尾相接写完整条流 |
| `TSIV.reads_bytes` | 第 i 条读 (s, m, c) 是流上从第 s 个字节起的接受，剩下第 c 个字节起的输入 | `Leaves`（没有它时不成立：`TSIV.jump_legal_not_bytes`） |
| `TSIV.reads_unique` | 同一输入上的两份完整记录相同 | `Settled`（只用到它蕴含的 `Determined`） |
| `TSIV.reads_scope` | `Reads` 的记录读完整个输入 | — |
| `TSET.exec_verdict`、`TSET.verdict_pairs` | 合法执行上的判断是 MT1 的回答，只看写方报文和读的 (s, m) | 执行合法 |
| `TSIV.reads_no_skip` | 这样的记录中每条读都停在消耗的末尾 | — |
| `TSIV.one_two_messages`、`TSIV.one_one_message` | 同一份读记录，写方边界不同，答案相反 | — |

<!-- entry results-main 1207 -->
- **TD-Σ v0.5：实际组件的语义对应（TDS71–TDS80）。** IV 的读方定理第一次在同一个 Rocq 内核中进入候选：`implementations/td-sigma/TSIVLink.v` 同时导入 IV 的接口与 fv-http，`ngx_leaves`、`ngx_consumes`、`ngx_settled`（nginx，前提 Calls）与 `hap_leaves`、`hap_quiet_consumes`、`hap_settled`（HAProxy，QuietReports）直接是 TSIV 前提的证明。`TSIVLink.ngx_chain`、`hap_chain`：读完一条流的接受链是这条流上唯一的完整记录，配上写方边界后执行入口的判断就是 MT1 的回答。接受链的存在与写方边界仍是前提（MI-3 S0 为 CONDITIONAL，尚未接入），所以这是参数化的条件定理，不是已经回答的现实系统实例；没有新增独立历史解释，四项模型解释的等级没有升级，增强的是三项解释前提的证据。见 [`td-sigma-v0.5.md`](td-sigma-v0.5.md)。

<!-- entry results-proved 1312 -->
- TDS72、TDS73、TDS75（TD-Σ v0.5）：`TSIVLink.chain`，以及它在 nginx 与 HAProxy 读方上的实例 `ngx_chain`、`hap_chain`，与 IV 的接口在同一内核中编译（`scripts/check-td-sigma-iv.sh`），不含公理。

<!-- entry roadmap-done 2009 -->
| 实际组件的语义对应 TD-Σ v0.5（TDS71–TDS80） | 完成，交叉评审接受（整改 TDS-F32–F36）：IV 读方定理在同一内核中进入候选；写方 S0 为 CONDITIONAL；ET-VERDICT-0.4 获 JD/JDC 有条件准入（AD-02） | [`td-sigma-v0.5.md`](td-sigma-v0.5.md) |

<!-- entry limitations-scope 3333 -->
- **同一内核的对应（TD-Σ v0.5）**：接受链的存在是前提，没有一条读完的具体字节流的实例；写方边界是前提；`scripts/check-td-sigma-iv.sh` 只在本地运行。见 [`td-sigma-v0.5.md`](td-sigma-v0.5.md) 第 7 节。

<!-- entry theorems-lines 3322 -->

## 同一内核的 IV 对应 TD-Σ v0.5（TDS72、TDS73）

见 [`td-sigma-v0.5.md`](td-sigma-v0.5.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSIVLink.chain` | 有 Leaves、Consumes、Settled 的读方：接受链与字节对应、唯一，执行入口的判断是 MT1 的回答 | 接受链读到流的末尾；写方边界 |
| `TSIVLink.ngx_chain` | 同上，nginx 的读方 | Calls；固定配置；IV 的可信前提 |
| `TSIVLink.hap_chain` | 同上，HAProxy 的读方 | IncOk、QuietOk；QuietReports |
| `TSIV.consumes_reads` | 有 Consumes 时接受链就是 Reads 记录 | — |

<!-- entry results-main 1208 -->
- **TD-Σ v0.6：第一份历史解释报告（TD-L2-I）。** 只做一项公开主张：CL.0（来源 SRC-K2022，EVAL 主张 CL-033），逐项列出主张的四个部分、事实（主张自己的事实拆成前端、后端、结果三段，结果段只作评价目标）、五项建模假设、十项数学结论、事实对应、五项附加条件的五项审查（JDC 4.4）与模型层的联合可满足性、未决部分与解释等级。新定理 `TSL2.cl0_iff_skip`：nginx 转发这一载荷后，带任意内容偏差的后端读出第二个请求，当且仅当它跳过这一请求的内容，所以 v0.2 过宽的 `cl0_all` 收紧为事实所说的那一条前提；`TSL2.skip_is_cl0`、`TSL2.w_cl_valid` 是“忽略即读成 0”“请求合规”的形式对应。前端字节接到 nginx 的 C 合同（`TSL2Link.cl0_c`，经 `BridgeProxyRequest.create_request_bridge` 与 IV-V-B 的 `body_pcr_writer`）。结论：这项主张的后果部分是 TD 内部的条件解释，不是独立解释，JDC 的 E、E_apart 不准入，E_cond 待 JDC 审查；后端忽略 Content-Length 是从同源事实接受的，而且很可能是原作者从结果推断的，前端是选出来的实例，载荷是特例，连接与发送是前提。HC-05 的 H1–H5 不变。见 [`td-sigma-v0.6.md`](td-sigma-v0.6.md)。

<!-- entry results-proved 1313 -->
- TD-Σ v0.6：`TSL2.cl0_iff_skip`、`cl0_iff_skip_sp`（后端读出两条请求当且仅当跳过这一请求的内容，含 nginx 实际写的“name: value”形式）、`skip_is_cl0`、`w_cl_valid`、`kw_valid_sp`、`kw_front`，不含公理；`TSL2Link.kin_bytes`、`cl0_c`（规格缓冲区的字节）与 `joint_model`（全部条件的模型层共同见证）在本地同一内核中检查。

<!-- entry roadmap-done 2010 -->
| 第一份历史解释报告 TD-Σ v0.6（TD-L2-I） | 完成，交叉评审有条件通过（整改 TDL2-F01–F04）：CL.0 主张的逐项报告，后果部分为条件解释；前提收紧为充要条件；前端字节接到 C 合同 | [`td-sigma-v0.6.md`](td-sigma-v0.6.md) |

<!-- entry limitations-scope 3334 -->
- **历史解释报告（TD-Σ v0.6）**：只审查了一项主张；它的事实与主张同源，机制前提是接受的，不是推出的；载荷是一个固定字节串，没有与来源逐字比对；连接上只有一条转发请求；nginx 读方给出的输入是手写模型，发送（MI3-P1）与传输是前提；联合可满足性只在模型层，真实 C 执行的存在性没有建立；`TSL2Link` 只在本地检查。见 [`td-sigma-v0.6.md`](td-sigma-v0.6.md) 第 8 节。

<!-- entry theorems-lines 3323 -->

## 历史解释报告 TD-Σ v0.6（TD-L2-I）

见 [`td-sigma-v0.6.md`](td-sigma-v0.6.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSL2.cl0_iff_skip`、`TSL2.cl0_iff_skip_sp` | nginx 转发 Kettle 载荷后，后端读出 POST（无内容）与 GET /evil 当且仅当它跳过这一请求的内容，否则读出带内容的一条 POST | 一条连接、一条转发请求、strict |
| `TSL2.skip_is_cl0` | 跳过这一请求内容的读法，等于把 Content-Length 读成 0 | 载荷 |
| `TSL2.w_cl_valid`、`TSL2.kw_valid_sp` | 客户端请求与转发请求都是一条 strict 请求 | 载荷 |
| `TSL2Link.cl0_c` | 上述结论在规格 `SpecUpstream.bufs` 为这一输入算出的字节上成立；C 代码写出这些字节靠外部 VST 合同 | 输入对应、NGX_OK、部分正确性；接到读方还要 MI3-P1 与传输 |
| `TSL2Link.joint_model` | 全部条件在模型中同时成立的一个见证 | 模型层，不是一次 C 执行 |

<!-- entry results-main 1209 -->
- **TD-L2-II-A：解释方法能否复用（TDL2-11–TDL2-20）。** 按事先固定的选择规则，从 round-6 的公开推导拆分中选出三项证据结构不同的主张：HTTP/2 降级（CL-009）、0.CL（CL-102）、nginx 带变量的 proxy_pass 注入换行（CL-070），沿用第一份报告的结构逐项登记，由同一段检查检查。L2-2、L2-4 的后果是模型内的条件解释，L2-3 只到描述（预先登记的目标就是机制的合取，主张的缓存后果不在模型内）。新增定理只有 L2-3 需要的 GET 实例（`TSL2X.get_iff_skip`、`get_rfc_all`），用的是第一份报告的偏差词汇。按 TD-L2-R1 的方法重新登记后，机制解释分别是 M3（固定实例对照）、M0、M2（按 #600 评审整改 TDL2-F05–F09），E 维度两项不充分、一项部分，三项与 SD 1.0 都只到读方观察。阶段性评价为 PARTIAL：报告方法可以复用，理论只部分复用；共同的是 HTTP/1.1 读方语义，各项的写方都是专门模型，四个见证用三种执行词汇陈述，还没有共同的定理形式。见 [`td-sigma-l2-ii-a.md`](td-sigma-l2-ii-a.md)。

<!-- entry results-proved 1314 -->
- TD-L2-II-A：`TSL2X.get_iff_skip`（一跳读出无内容的 GET，当且仅当它跳过这一请求的内容）、`get_rfc`、`get_rfc_all`、`get_hops_disagree`、`h2_progressive`，不含公理。

<!-- entry roadmap-done 2011 -->
| 评价方法修订 TD-L2-R1（TDL2-R01–R06） | 完成：D、M、E、G 四个维度，M0–M3 的准入条件，事实来源四类，与 SD 1.0 的对应登记；v0.6 重新登记为 M3（固定实例） | [`td-sigma-l2-r1.md`](td-sigma-l2-r1.md) |
| 解释方法能否复用 TD-L2-II-A（TDL2-11–TDL2-20） | 完成，待评审：三份报告，按新方法为 M3、M0、M2；阶段性评价 PARTIAL | [`td-sigma-l2-ii-a.md`](td-sigma-l2-ii-a.md) |

<!-- entry limitations-scope 3335 -->
- **解释方法的复用（TD-L2-II-A）**：只有三项主张，按规则选出，但规则本身是一人制定的；各报告的写方是为这些现象写的手写模型；三种执行词汇之间没有证明一致；共同的定理形式缺失。见 [`td-sigma-l2-ii-a.md`](td-sigma-l2-ii-a.md) 第 7、8 节。

<!-- entry theorems-lines 3324 -->

## 解释方法的复用 TD-L2-II-A

见 [`td-sigma-l2-ii-a.md`](td-sigma-l2-ii-a.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSL2X.get_iff_skip` | 带任意内容偏差的一跳，读出无内容的 GET 并留下内容，当且仅当它跳过这一请求的内容 | 固定载荷、strict |
| `TSL2X.get_rfc_all` | 所有接受这一 GET 载荷的 RFC Profile 都读出内容、不留剩余 | 固定载荷 |
| `TSL2X.h2_progressive` | 逐步转发的 HTTP/2 前端发现消息不合法时内容已转发，后端读出两条请求；截到声明长度后只读出一条 | 固定消息、lenient |

<!-- entry results-main 1210 -->
- **TD-L2-R1：评价方法修订（TDL2-R01–R06）。** 按用户的方法调整，TD-L2 不再用一个等级概括候选理论的全部能力，改为四个互相独立的维度：D（能否描述）、M（能否从组件行为推导，M0–M3）、E（组件行为的证据是否独立）、G（冻结后能否泛化，TD-L2-III 才评价）。M2、M3 要求五项不可放松的要求（组件局部性、性质独立性、非循环性、联合可满足性、范围透明）逐项通过；事实按直接观察、报告陈述、结果反推、外部假设分类，后两类只能作假设；读方观察与 SD 1.0 的对应单独登记。v0.6 重新登记为 D 通过、M3（固定实例）、E 不充分、G 未验证；它与 SD 1.0 的对应现已证明（`TSL2R.skip_sd`）。JDC 1.2 的契约与统计不变。见 [`td-sigma-l2-r1.md`](td-sigma-l2-r1.md)。

<!-- entry results-proved 1315 -->
- TD-L2-R1：`TSL2R.skip_sd`（任何跳过 v0.6 那一请求内容的后端偏差，都使 nginx 前端的 MDEV 成员系统不满足 SD）、`TSL2R.sd_contrast`，不含公理。

<!-- entry limitations-scope 3336 -->
- **新评价方法（TD-L2-R1）**：M3 只在固定实例上取得（L2-1、L2-2），依赖关系大多不是充要条件，单独一个见证不计入 M3；E 维度上三项历史机制事实都不独立；G 维度要到 TD-L2-III 冻结后才能评价。与 SD 1.0 的对应只有 v0.6 一项证明了，而且只有一个方向。见 [`td-sigma-l2-r1.md`](td-sigma-l2-r1.md)。

<!-- entry theorems-lines 3325 -->

## 评价方法修订 TD-L2-R1

见 [`td-sigma-l2-r1.md`](td-sigma-l2-r1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSL2R.skip_sd` | 跳过 v0.6 那一请求内容的任何偏差，使（nginx 前端、该后端、strict）不满足 SD | 偏差 d 跳过 POST /x 的内容 |
| `TSL2R.sd_contrast` | 同一前端下，RFC 后端满足 SD，这样的 d 不满足 | 同上 |

<!-- entry results-main 1211 -->
- **TD-L2-II-B：已有局部理论能共享多少（TDL2-21–TDL2-30）。** 不扩大案例集，比较和整理四项机制解释。三种执行函数（be_stream、Stream.stream、ngx_rd）早已是 `CompStream.mstream` 的实例；在它上面，四个见证都可以写成同一个数量陈述 `TSL2B.Excess`（读出的请求多于参考数量 n），有对照的三项同时写成 `Exact`；n 只在 L2-1、L2-4 由形式化写方得到。`TSL2B.excess_refutes` 把这一陈述接到 SD 的形状：在 ReqFwd 的写出与后端上，Excess 推出 `Refine.NoSmuggle` 不成立；由它重新得到 v0.6 的 SD 结论，并给出 L2-4 的 SD 形状反例。写方仍是三种按案例写的模型，也没有实例化规则，所以当前 TD-Σ 还不具备冻结条件。见 [`td-sigma-l2-ii-b.md`](td-sigma-l2-ii-b.md)。

<!-- entry results-proved 1316 -->
- TD-L2-II-B：`TSL2B.excess_refutes`（Excess 推出 NoSmuggle 不成立）、`l21_excess`、`l22_excess`、`l23_excess`、`l24_excess`、`l21_sd`、`l24_shape`，不含公理。

<!-- entry roadmap-done 2012 -->
| 已有局部理论能共享多少 TD-L2-II-B（TDL2-21–TDL2-30） | 完成，评审整改 TDL2-F10–F13：观察层的共同陈述与 SD 一步的一般结论已证；冻结条件未满足 | [`td-sigma-l2-ii-b.md`](td-sigma-l2-ii-b.md) |

<!-- entry limitations-scope 3337 -->
- **共同抽象（TD-L2-II-B）**：共同陈述只在观察层，丢掉了关闭标志（be_mr）、停止原因、读调度、谓词层的确切条数、顺序与请求内容，以及参考数量的来源（只有两项由写方得到）与响应方向；写方没有共享抽象；rd1 与 mstream 的一致只在实例上证明。见 [`td-sigma-l2-ii-b.md`](td-sigma-l2-ii-b.md) 第 4、6 节。

<!-- entry theorems-lines 3326 -->

## 共同陈述 TD-L2-II-B

见 [`td-sigma-l2-ii-b.md`](td-sigma-l2-ii-b.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSL2B.excess_refutes` | 读方从一组写出读出的请求多于写出的条数，则这一写方类与后端不满足 `Refine.NoSmuggle` | 写出属于该类 |
| `TSL2B.l21_excess`、`l22_excess`、`l23_excess`、`l24_excess` | 四个见证在 `CompStream.mstream` 上读出两条，对照（有的话）读出一条 | 固定实例 |
| `TSL2B.l24_shape` | 只含 L2-4 见证写出的类与 nginx 后端不满足 NoSmuggle | 固定写出 |

<!-- entry results-main 1212 -->
- **TD-L2-II-C：能否冻结的解释方法（TDL2-31–TDL2-40）。** 请求方向的解释责任边界写成规则：在范围内的是读方从一条连接上请求方向字节读出的请求，或这些字节是否合规；响应与缓存、多客户端与部署在范围之外。四项主张的每一部分都按它分类；范围只由规则决定，与推导结果分开（TD-L2-II-D 的 F15）。写出历史事实到 Profile 的实例化规则 IR-1–IR-7，并区分参数实例化与模型修改，在四项已有登记上回顾检查：规则可以一致使用，但 20 个选择点中 10 个仍由研究者决定，集中在写方与载荷（TD-L2-II-D 的 F14 按直接事实、假设、推出、默认、研究者重新分类）。`ReqFwd.qwrite` 作为写方抽象覆盖 2/4。冻结结论仍为 NO（阻塞项：写方抽象、写方选择规则）；语义对应的六个问题交给 SC。见 [`td-sigma-l2-ii-c.md`](td-sigma-l2-ii-c.md)。

<!-- entry roadmap-done 2013 -->
| 能否冻结的解释方法 TD-L2-II-C（TDL2-31–TDL2-40） | 完成：责任边界、实例化规则与回顾检查；冻结条件仍不满足 | [`td-sigma-l2-ii-c.md`](td-sigma-l2-ii-c.md) |

<!-- entry limitations-scope 3338 -->
- **实例化规则（TD-L2-II-C）**：IR-1–IR-7 是回顾性地在四项已有登记上检查的，没有在新案例上用过；写方选择（IR-1）与载荷（IR-4）不能由事实确定；规则本身由一人写出。见 [`td-sigma-l2-ii-c.md`](td-sigma-l2-ii-c.md) 第 5–8 节。

<!-- entry results-main 1213 -->
- **TD-L2-II-D：TD-Σ L2 候选冻结说明（TDL2-41–TDL2-50）。** 按评审完成 F14–F17：选择的来源分为直接事实、来源的机制假设、推出、默认与研究者；范围与解释结果分开；冻结条件分 REQUIRED 与 ADVISORY，阻塞集合由检查器算出；IR-7 分开发阶段与冻结评价阶段。把已有定义整理成候选组件目录（写明适用域、输入输出、证据等级与参数空间），区分候选定义与历史案例的固定见证，写出材料不足、证据冲突与多模型适用时的原则，允许 UNDERDETERMINED。按冻结规则重新检查四项：L2-2、L2-3 可以实例化，L2-1、L2-4 是 UNDERDETERMINED；研究者的选择从 10 个降到 4 个（都是预登记的载荷）。PR-4 改为由参数的依据类别与空间是否有限决定的五种情况（F18），比较的是预登记的观察命题；新定理 `TSL2D.l22_profiles`、`l22_tprofiles` 给出 L2-2 的完整 Profile 对照，`l22_close` 表明在 L2-2 的一个固定配置上连接字段是转折点（默认值登记为 IR-6 的建模默认）。交叉评审批准把有限候选 TD-Σ-L2-C1 冻结；冻结清单登记候选定义与登记部分的散列、开发集与版本迁移规则（F20），基线是本 PR 的合并提交。之后由 JD/EB 做泛化评价。见 [`td-sigma-l2-ii-d.md`](td-sigma-l2-ii-d.md)。

<!-- entry results-proved 1317 -->
- TD-L2-II-D：`TSL2D.l22_profiles`、`l22_tprofiles`（L2-2 的两项观察在全部 Profile 组合下成立，连接字段不加 close）、`l22_close`、`ngx_fwd_part_unused`，不含公理。

<!-- entry roadmap-done 2014 -->
| TD-Σ L2 候选冻结说明 TD-L2-II-D（TDL2-41–TDL2-50） | 完成：候选目录、参数空间、判断原则、两阶段权限与冻结清单；交叉评审批准冻结 TD-Σ-L2-C1 | [`td-sigma-l2-ii-d.md`](td-sigma-l2-ii-d.md) |

<!-- entry limitations-scope 3339 -->
- **候选 TD-Σ-L2-C1（TD-L2-II-D）**：写方目录只有一个具体组件模型（nginx）与一个一般模型（HTTP/2 转换器），未点名的 HTTP/1.1 前端与由配置算出的 nginx 写出都得到 UNDERDETERMINED；证据等级多为 MODEL；三项偏差都来自来源中的机制假设；载荷仍由研究者选取，只靠预登记约束；Excess 到 SD 的一步只对 qwrite 写方成立。PR-4 下 nginx 读方的限值没有依据，用到它的实例都是 UNDERDETERMINED。还没有泛化评价。见 [`td-sigma-l2-ii-d.md`](td-sigma-l2-ii-d.md) 第 8–9 节。

<!-- entry theorems-lines 3327 -->

## 候选冻结说明 TD-L2-II-D

见 [`td-sigma-l2-ii-d.md`](td-sigma-l2-ii-d.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TSL2D.l22_profiles` | 在固定输入及两种消息 Profile 与两种读方 Profile 的四种组合下，Excess 与 Exact 两项观察均保持成立 | 固定消息 |
| `TSL2D.l22_tprofiles` | 同一消息上，连接字段不加 `Connection: close` 的全部转换 Profile 下两项观察都成立 | 固定消息 |
| `TSL2D.l22_close` | 一个固定配置（`p_strict`、`strict`、连接字段改为 close 的 `t_base`）上 Excess 不成立 | 固定消息、固定配置 |
| `TSL2D.ngx_fwd_part_unused` | 缓冲开启时 nginx 写方不用 part 参数 | 无 |

<!-- entry results-main 1214 -->
- **TD-L2-III-A：TD-Σ-L2-C1 的独立泛化评价（TDL2-51–TDL2-60）。** C1 以 #611 的合并提交 `478a943` 为基线冻结。JD/EB 从 183 个 CWE-444 漏洞中按预登记抽出 40 个，其中 26 个在范围内。TD 与 JD/EB 各自实例化，先交换承诺散列，再按 C1 的规则文本裁决分歧。结果：I/N = 0/26，M/N = 0/26（二项区间 0–13.2%），M/I 不适用；U10 记为 DISPUTED，即使把它算作可以实例化，M/N 的可达上界仍是 0。主要原因是候选目录的表达能力（17 个，其中读方行为 15 个），其次是材料（8 个）。目标对应中只有 5/26 是 EXACT，所以即使组件都能实例化，完整解释的上限也只有约 19.2%。结论：C1 在外部评价中没有展示出跨案例解释能力。不提出 C2，C1 保留为冻结基线，TD 线暂停，等 HF 与 SD-II 的基础稳定。见 [`td-sigma-l2-iii-a.md`](td-sigma-l2-iii-a.md)。

<!-- entry roadmap-done 2015 -->
| TD-Σ-L2-C1 的独立泛化评价 TD-L2-III-A（TDL2-51–TDL2-60） | 完成：I/N = 0/26，M/N = 0/26；暂缓 C2，C1 保留为冻结基线，TD 暂停，资源转向 HF 与 SD-II | [`td-sigma-l2-iii-a.md`](td-sigma-l2-iii-a.md) |

<!-- entry limitations-scope 3341 -->
- **C1 的泛化（TD-L2-III-A）**：第一轮外部评价中 0/26 可以实例化。有两个互相独立的限制：Profile 目录表达不了多数公告中的组件行为；共同观察命题只能完整表达 5/26 的历史目标，PARTIAL 16 个，UNEXPRESSIBLE 5 个。实例化成功后的条件解释能力 M/I 没有得到评价。固定输入上的观察一致不等于组件行为的语义一致（U10）。两方在最终状态上的 κ 为 0，成功实例上的可重复性没有评价。见 [`td-sigma-l2-iii-a.md`](td-sigma-l2-iii-a.md) 第 2 节。

