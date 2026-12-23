<!-- 文献与理论定位审计 LR（第二阶段）：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1230 -->
- **LR-I：文献与理论定位审计（LR01–LR10）。** 对 36 条代表性命题逐条写出与已有理论的数学关系，并把数学、机械化与领域三种新颖性分开评价。抽象一侧基本是经典结果：充分性就是对常量的完备性，也就是数据库的视图决定性与粗糙集的可定义性；没有固定操作时，最粗的充分观察就是答案本身。RFC 报文语言是前缀码；允许拒绝时安全不需要编码条件，服务才需要。JD 的 Strong 是确定答案加「结论已知」与「解释集非空」，不等于解释力。没有一条命题有证据列为一般数学创新；跨全部 RFC 选择的分帧一致仍是领域新颖性的候选。检索是定向的，不支持「没有先例」。见 [`lr-v1.md`](lr-v1.md)。
- **LR-II-A：编码、合同与服务的理论边界（LR11–LR20，含整改 LR-F01–F10）。** 服务分三项：首条报文服务、还有报文时不关闭、完整序列服务，后者等于前两者之和。能完整服务一个报文语言的读方存在，当且仅当语言唯一可译；流式读方存在，当且仅当它是前缀码；在本模型中，允许有限前瞻不扩大可服务的语言。按声明的终点完整服务的读方，必定满足带状态的合同；要说明执行确实走到每个报文边界，还需要「声明正确且恰好消费」。分别支持两种语言，不等于支持它们在一条连接上混用。一般完备壳与最粗的稳定划分不同，给出反例与一致的充要条件。LC-31（跨选择的分帧一致）的候选陈述收窄：verilith-http 已公开发布结论高度相关的机器证明，两者的包含关系未决。见 [`lr-v2.md`](lr-v2.md)。
- **LR-II-B：与已有 HTTP 形式化工作的逻辑关系（LR21–LR30）。** Verilith 的定理以一个严格解析器为基准，`Ambiguity.req_unique` 比较任意两组 RFC 选择。两种陈述互相推出的充分条件已证明，并说明去掉任一条后规则失效，但具体实例未必需要；在手工转写的范围内，把一方代入都得不到另一方的全部实例。`req_unique` 归约为最大文法在指定观察下的语义唯一性（不是解析树意义下的无歧义），量词结构不是创新；请求方向的合规子域有自己的最大元 `lenient_req`，结论相同。它是论文的基础贡献，不作为主要的原创性支柱。整改 LR-F11–F15 已完成。见 [`lr-v3.md`](lr-v3.md)。
- **LR-III-A：抽象解释与性质保持的抽象（LR31–LR40）。** 用已有理论回答 TD、JD 的开放问题。可续算的最粗观察有了显式形式（`LRAbs.obs`，两个目标合起来，读写续接，给出剩余字节数）：它在 `joint` 上加一条合并规则，出现错误终点且越界已成定局之后只保留剩余字节数。它是否存在取决于操作族，四种情形分别登记。它不产生假告警；沿运行逐步检查是证明没有假告警的充分方法，不是必要条件。控制有限、系统自身积压有上界时，联合命题的前三项（表达、可靠与完备、可判定）在本模型上同时成立；无界时的判定性、第四项（历史解释）与真实组件的对应未决。在现有合同形式与读方全集下，RFC 语言合同的写方不能再放宽。整改 LR-F16–F20 已完成。见 [`lr-v4.md`](lr-v4.md)。
- **LR-III-B：异构理论族与公共抽象（LR41–LR50）。** 为 TD-Σ 提供数学工具，不设计候选。不交并保留原始子理论的局部结论，回答范围取并；各子理论都不完整，合起来仍可以完整。依次询问适用的子理论总是可靠，与顺序无关，每个对象都有回答且适用关系可判定时可判定。对任何问题都能造出标签就是答案的理论族，单个标签与标签集合要分别检查。各自有解释不推出有共同的解释，接口值相同也不推出，降积补不上这一差别，要保留成对观察。公共抽象可以分步提取，每步保留后面仍需要的答案；最后一步取最粗的商时，与直接提取一样粗。整改 LR-F21–F26 已完成。TD-Σ 登记的局部理论是否满足这些前提未决。
- **LR-III-C：互补性与语义整合（LR51–LR60）。** 回答「联合起来比最好的单个理论多回答了什么」。联合有严格增益，当且仅当没有一个理论包含全部回答。D1 上单条执行是否避开两个目标，T1 已经全部回答，没有增益；再问来源与合法续读之后的结果，T1 与 `joint` 联合比各自多答一个问题，而给 T1 补上消费终点就能单独做到。只要求回答这四个问题时，最粗的观察不存在；再要求判断读取是否合法并随之更新，就存在。对所有写方的安全，合同只能说「是」，执行只能说「否」，在一个合成实例上两者联合严格多于各自，但仍不完整。TD-α 的保证推出系统的每条执行合法并避开两个目标。判断相同不等于可以删去，五种冗余分别检查。联合解释分层，三个理论每两个有共同对象，不推出三个有，公共部分无环时也不行，除非投影集合相等；共同对象存在不等于历史解释成立。带操作的公共抽象可以分步提取；操作有前提时，要把可用的操作计入观察。整改 LR-F27–F31 已完成。见 [`lr-v6.md`](lr-v6.md)。
- **LR-IV-A：保持解释能力的抽象（LR61–LR70）。** 判断保持不足以保证解释保持：每个解释的判断都不变，压缩仍可能删去竞争解释使 Strong 虚假地成立，或引入没有具体对象的解释使它丢失。抽象层的解释恰好是原有解释的像、判断不变时，Weak 与 Strong 都保持；判断对应预先固定、量词取遍所有抽象判断时，这也是必要的。判断、机制、报文来源可以各自单独丢失：D1 上 `joint` 保持两个目标的 Weak 与 Strong，不保持报文来源。删去一个理论要同时比较机制、假设与判断，否则会删去竞争解释，使 Strong 虚假地成立。去掉的词汇不影响现有结论，但以后得到的事实若谈论它就用不上，因此压缩前要先列出事实的词汇。给出八步压缩检查；没有通过的部分留作局部扩展。没有使用历史案例的事实。见 [`lr-v7.md`](lr-v7.md)。
- **LR-IV-A 的应用：TD-Σ v0.1 的成员。** MBRW、MTIME、MH2 各有一条已有的模型见证落在成员自己的 Profile 空间内，与成员的安全定理只差一个参数。后端的方法表、服务器的时机表、正文分帧与偏差四组区分不能被完全遗忘：把它们区分的两个 Profile 视为相同，安全判断就不再是抽象的函数；保留参数、派生属性还是局部扩展，由 TD 决定。成员合并分三层：MPAIR 的 Profile 嵌入 MDEV 且安全谓词保持，MTDB 与 MT1 的安全谓词等价，评价接口的保持没有验证，暂不建议删除成员；沿 T1 观察合并不能覆盖 MSD 的全部 Profile；MRFC、MPS、MRESP 的判断恒真，任何抽象都「保持判断」。不说明异构本身必要，也不说明历史解释能力。见 [`lr-v8.md`](lr-v8.md)。

<!-- entry results-proved 1309 -->
- LR-I 的对应定理（`theories/LRCorr.v`）：充分性与前向、后向完备性等价；稳定的核与逆像的前向完备等价，最粗的稳定充分关系；报文语言的两级编码条件与满足首条报文服务的读方存在性等价，及其严格分离；RFC 语言是前缀码并可被流式读方服务；Profile v1、v3 的 Galois 连接形式。都是经典理论的对应，不主张是新数学。全部不含公理。
- LR-II-A 的定理（`theories/LRServe.v`）：服务的分层与两个存在性等价在完整服务上的形式；字节、报文、逐报文、逐序列四种解码延迟的蕴涵与严格分离；流式读方与 `ILOnline` 在线解码器在有限语言上的对应；完整服务推出带状态合同，及执行走到每个报文边界的条件；两个语言合同的合取不覆盖混合流；完备壳的显式形式及其与划分域一致的充要条件。都是经典理论的对应或小反例，全部不含公理。
- LR-II-B 的定理（`theories/LRBaseline.v`）：固定基准一致与任意两方一致互推的充分条件与反例；有最大元时两者等价于它在指定观察下读数唯一，`req_unique` 即 `lenient` 的读数唯一，合规子域上同样成立；任意两组选择都接受时，报文头终点与分帧投影也相同，该投影对非 CONNECT 请求说明正文怎样读取；verilith-http 报文头文法（手工转写）与 RFC 文法互不包含的见证。全部不含公理。
- LR-III-A 的定理（`theories/LRAbs.v`）：四种续接要求下最粗观察的存在与规范形；沿运行局部完备推出系统答案相同，其逆不成立的反例，只记两个答案时假告警的例子；有限控制的系统在积压上界内的判定程序，以及系统自身是否有界的判定，安全与不安全的实例各一；语言合同的写方一侧极大；从执行记录恢复 Parted 结局的元组。都是经典理论的应用，全部不含公理。
- LR-III-B 的定理（`theories/LRHet.v`）：不交并的泛性质、可靠性迁移，依次询问的判定条件与互补覆盖；单个标签与标签集合编码答案的刻画与分离；公共抽象保留答案的充要条件、分步提取的精细程度与不可恢复；共同解释与矩形性等价；接口相容与共同对象的区别；降积的含义与界限，HTTP 合法执行上关联丢失的例子；共同解释到无界搜索的归约。都是经典理论的应用，全部不含公理。
- LR-III-C 的定理（`theories/LRComp.v`）：不完整理论的四种状态；严格增益与冗余的充要条件，无冗余子族的存在，冗余不等于被支配、两个各自冗余不能同时删的反例；只说「是」与只说「否」的理论联合完整的条件，及合同与执行的实例；三层解释，两两相容不推出全局相容；D1 上写方与读方记录由总长度粘合；分步提取与直接提取在有操作时一致，部分操作下最粗观察的存在；D1 上 T1、关系表、`joint` 对四个问题的完整比较。都是标准事实的应用，全部不含公理。
- LR-IV-A 的定理（`theories/LRExpl.v`）：Weak、Strong 与溯因解释的对应；两者在抽象下保持的充要条件及两种失败；极小事实依据相同等价于对每组事实判断相同；去掉词汇后保留的结论、与后加事实的交换条件、不可区分性的刻画；相对于机制与假设的理论冗余，以及删去后 Weak、Strong 不变的两条充分条件；一族理论换成一个公共理论的检查条件；D1 上 `joint` 的实例。都是已有理论的应用，全部不含公理。
- LR-IV-A 应用的定理（`theories/LRSigma.v`）：三条已有见证在 TD-Σ 成员内的实例，四个参数的必要性，MPAIR 与 MDEV 的对应，MSD 的 Profile 超出合法执行，三个成员的判断恒真。全部不含公理，不修改 TD-Σ 的文件。

<!-- entry roadmap-done 2030 -->
| 文献与理论定位审计 LR-I（LR01–LR10） | 有条件通过，整改 LR-F01–F06 已完成：命题、文献、对应关系与新颖性的登记，四份清单；`make check-lr` | [`lr-v1.md`](lr-v1.md) |
| 编码、合同与服务的理论边界 LR-II-A（LR11–LR20） | 有条件通过，整改 LR-F07–F10 已完成：语义、蕴涵、对应、新颖性与决策的登记；下一步是核对 LC-31 与 verilith-http（LN-6）、具体操作族上的完备壳（LN-2）、可达历史合同的标准形式（LN-7） | [`lr-v2.md`](lr-v2.md) |
| 与已有 HTTP 形式化工作的逻辑关系 LR-II-B（LR21–LR30） | 有条件通过，整改 LR-F11–F15 已完成：外部定理、对应、蕴涵、可信基与 LC-31 的裁决；与 Verilith 的比较到此结束，下一步是抽象解释与操作完备性（LN-2，LR-III-A） | [`lr-v3.md`](lr-v3.md) |
| 抽象解释与性质保持的抽象 LR-III-A（LR31–LR40） | 有条件通过，整改 LR-F16–F20 已完成：词汇、对象类型、完备性、对应、适用性矩阵与给 TD、JD 的八条建议；下一步是异构理论族与公共抽象（LR-III-B） | [`lr-v4.md`](lr-v4.md) |
| 异构理论族与公共抽象 LR-III-B（LR41–LR50） | 有条件通过，整改 LR-F21–F26 已完成：研究对象、组合、公共抽象、性质保持、适用性与给 TD、JD 的六条建议；下一步是互补性与语义整合（LR-III-C，LN-13） | [`lr-v5.md`](lr-v5.md) |
| 互补性与语义整合 LR-III-C（LR51–LR60） | 有条件通过，整改 LR-F27–F31 已完成：统一语义、互补与增益、五种冗余、联合解释、渐进抽象、D1 资产的适用性与给 TD、JD 的六条建议；下一步是解释能力的保持（LR-IV-A，LN-17） | [`lr-v6.md`](lr-v6.md) |
| 保持解释能力的抽象 LR-IV-A（LR61–LR70） | 有条件通过，整改 LR-F32–F35 已完成：解释对象、保持的层次、Weak 与 Strong 的条件、事实依据、词汇压缩、解释冗余、八步检查与给 TD、JD、EB 的六条建议；通用元理论到此暂停，不开 LR-IV-B；下一步是对具体的 TD-Σ 候选做一次应用性评审（LN-18） | [`lr-v7.md`](lr-v7.md) |
| LR-IV-A 的应用：TD-Σ v0.1 | 有条件通过，整改 LR-F36–F38 已完成：逐个成员的复用、必要区分与抽象，给 TD 的四条建议已裁决。LR 阶段性闭合，等 TD-Σ 下一版候选再按需启动（LN-18） | [`lr-v8.md`](lr-v8.md) |

<!-- entry limitations-scope 3335 -->
- **理论定位（LR-I）**：检索是定向的，没有引用追踪，不能支持「没有先例」；若干来源只读了摘录或书目，编码理论的教科书只读到章节摘要；新颖性等级是单人判断，N3 只是候选。完备性对应只针对常量与过滤，不针对组合；Profile v3 的有效子类是否构成抽象域未决。见 [`lr-v1.md`](lr-v1.md) 第 12 节。
- **服务与延迟（LR-II-A）**：流都是有限的，只有一条连接；读方返回 None 时，「拒绝」与「还不够」没有区分；存在性定理说的是数学上的读方，不表示任何实现满足。由连续性得到的完备壳只是存在，没有给出有限性或可计算性。见 [`lr-v2.md`](lr-v2.md) 第 14 节。
- **与外部工作的比较（LR-II-B）**：两边配置的对应是手工核对，不构成翻译；verilith-http 只转写了报文头文法，没有运行外部证明；三个公开仓库没有读到，ironhttp 只读到自述。`req_unique` 不覆盖有偏差的接收方。见 [`lr-v3.md`](lr-v3.md) 第 13 节。
- **抽象解释（LR-III-A）**：具体域只有长度与位置，只有一条连接，不含转发链、关闭与拒绝。可判定的结论要求控制有限、系统自身积压有界、事件按长度给出；从真实组件得到这样的系统没有证明（LI-98）。积压无界时的判定性未决（LI-84）。最粗观察是执行级的结果，不等于最小的 Profile。见 [`lr-v4.md`](lr-v4.md) 第 13 节。
- **异构理论族（LR-III-B）**：定理在抽象层，只有关联与来源两处在 HTTP 执行上实例化；TD-Σ 登记的局部理论没有逐项套用（LI-128）；操作有前提时，不交并上的最粗观察未决（LI-129）；外部文献有六篇没有直接读到全文。见 [`lr-v5.md`](lr-v5.md) 第 13 节。
- **互补性（LR-III-C）**：D1 的比较只涉及四个问题，不含拒绝、关闭、时机与转发；合同与执行的配对只在合成读方上给出实例，没有在 TD-α 的 `L_alpha` 上套用；严格增益不说明没有单个理论能做到同样的事；链状结构的全局相容只证明了三个理论的情形，一般的无环条件引用文献；观察能决定答案，不说明它是好的解释。见 [`lr-v6.md`](lr-v6.md) 第 13 节。
- **解释保持（LR-IV-A）**：定理在抽象层，只有 `joint` 与报文来源在 HTTP 执行上实例化；事实依据与报文来源的关系未建立（LI-205）；其他局部理论没有登记机制与假设，没有套用（LI-204）；没有读取任何历史案例的事实，不说明现有理论实际解释了什么；极小事实依据只适用于事实增加时结论保持的情形，Weak 一般不满足，Strong 要先保证事实相容；抽象决定答案，不说明能有效算出。见 [`lr-v7.md`](lr-v7.md) 第 14 节。
- **LR-IV-A 的应用**：只检查了 MBRW、MTIME、MH2 三个成员的已有见证；成员没有登记机制与假设，删去成员只能比较判断（LI-220）；评价接口的保持没有验证（LI-221）；结果说明成员内部哪些区分必要，不说明异构本身必要，也不要求原参数完整保留。见 [`lr-v8.md`](lr-v8.md) 第 8 节。

<!-- entry architecture-relations 6978 -->
| 本仓库的概念 → 已有理论（LR-I） | 定理：`LRCorr.suff_forward`、`LRCorr.suff_backward`、`LRCorr.serves_iff_code`、`LRCorr.stream_iff_prefix`、`LRCorr.strong_iff`；其余对应见登记 | `theories/LRCorr.v`、`evidence/lr/round-1/correspondence.json` | 对继续与组合完备的壳（LN-2） |
| 读方的服务能力 → 编码条件（LR-II-A） | 定理：`LRServe.full_iff`、`LRServe.full_iff_code`、`LRServe.stream_full_iff_prefix`、`LRServe.persist_prefix`、`LRServe.hfull_reads` | `theories/LRServe.v`、`evidence/lr/round-2/implications.json` | 无穷语言上带正延迟的在线解码器；「还不够」与「拒绝」的区分 |
| `req_unique` → 已有 HTTP 形式化工作的一致性陈述（LR-II-B） | 定理：`LRBaseline.two_base`、`LRBaseline.base_pair`、`LRBaseline.two_top`、`LRBaseline.req_top`、`LRBaseline.req_framing`；与外部模型的字段对应是手工核对 | `theories/LRBaseline.v`、`evidence/lr/round-3/semantic-mapping.json` | 外部接收方模型的机械化翻译（LN-8，暂缓）；对有偏差的读方的统一陈述（LN-9，不纳入下一阶段） |
| 执行 → 可续算的最粗观察；抽象系统 → 系统答案（LR-III-A） | 定理：`LRAbs.obs_exact`、`LRAbs.normv_step`、`LRAbs.obs_no_alarm`、`LRAbs.sd_decides_all`、`LRAbs.writes_maximal` | `theories/LRAbs.v`、`evidence/lr/round-4/correspondence.json` | 字节级组件到长度事件系统的抽取（LN-10）；转发链（LN-11） |
| 多个局部理论 → 不交并、成对观察与公共抽象（LR-III-B） | 定理：`LRHet.union_sound`、`LRHet.covered_decides`、`LRHet.each_joint_iff`、`LRHet.keeps_split`、`LRHet.http_correlation` | `theories/LRHet.v`、`evidence/lr/round-5/combination.json` | 各局部理论的适用判定（SO-02） |
| 多个不完整的局部理论 → 联合的回答范围、冗余与共同对象（LR-III-C） | 定理：`LRComp.gain_iff`、`LRComp.redundant_iff`、`LRComp.d1_gain`、`LRComp.d1_one_number`、`LRComp.guar_exec`、`LRComp.contract_probe`、`LRComp.http_interface`、`LRComp.partial_coarsest` | `theories/LRComp.v`、`evidence/lr/round-6/applicability.json` | 系统级配对的剩余范围（LN-15） |
| 局部理论的解释 → 公共抽象的解释（LR-IV-A） | 定理：`LRExpl.same_explanations`、`LRExpl.every_exact`、`LRExpl.forget_exact`、`LRExpl.insep_iff`、`LRExpl.drop_iff`、`LRExpl.compress`、`LRExpl.http_joint_explains` | `theories/LRExpl.v`、`evidence/lr/round-7/preservation.json` | TD-Σ 局部理论的机制与假设登记（LN-18）；限定语言中的假设（LN-19） |
| LR-IV-A → TD-Σ v0.1 的成员 | 定理：`LRSigma.brw_pair`、`LRSigma.time_pair`、`LRSigma.h2_pair`、`LRSigma.forgets_loses`、`LRSigma.mpair_is_mdev`、`LRSigma.sd_outside`、`LRSigma.constant_members` | `theories/LRSigma.v`、`evidence/lr/round-8/sigma.json` | 成员的机制与假设登记（LN-18） |

<!-- entry guide-paths 8190 -->
15. [`lr-v1.md`](lr-v1.md)：LR-I 报告，本项目的结论与已有理论的关系。第 0 节是结论，第 3 至 8 节按理论逐项对照，第 9 节是新颖性清单与下一阶段。定理在 `theories/LRCorr.v`。续篇 [`lr-v2.md`](lr-v2.md) 讲服务、解码延迟与合同的边界，第 0 节是结论，第 4 至 7 节逐项说明，第 8 节是既有的 HTTP 形式化工作；定理在 `theories/LRServe.v`。再续 [`lr-v3.md`](lr-v3.md) 与这些工作逐条比较，第 5 节讲两种量词结构，第 8 节是 LC-31 允许的表述；定理在 `theories/LRBaseline.v`。[`lr-v4.md`](lr-v4.md) 用抽象解释回答 TD 与 JD 的开放问题，第 4、5 节是主要结果，第 8 节是建议；定理在 `theories/LRAbs.v`。[`lr-v5.md`](lr-v5.md) 讲多个局部理论怎样组织、联合评价与提取公共抽象，第 3 节讲标签何时就是答案，第 9 节区分数学与历史证据；定理在 `theories/LRHet.v`。[`lr-v6.md`](lr-v6.md) 回答多个不完整的理论联合起来多回答了什么，第 2 节讲增益，第 3 节讲冗余，第 7 节比较 D1 上的资产；定理在 `theories/LRComp.v`。[`lr-v7.md`](lr-v7.md) 讲压缩理论时怎样保留解释能力，第 4 节是 Weak 与 Strong 的条件，第 7 节是八步检查；定理在 `theories/LRExpl.v`。[`lr-v8.md`](lr-v8.md) 把这些工具用在 TD-Σ v0.1 的成员上，定理在 `theories/LRSigma.v`。

<!-- entry guide-concepts 6011 -->
| 与已有理论的对应（LR） | `LRCorr.Cl`、`LRCorr.Stable`、`LRCorr.Nerode`、`LRCorr.Code`、`LRCorr.Serves`、`LRCorr.Certain` | 观察诱导的闭包；对操作稳定的关系与右同余；报文语言的唯一可译；对每条流给出正确的首条报文；对全部相容解释都成立的结论 |
| 服务与解码延迟（LR） | `LRServe.Full`、`LRServe.GoesOn`、`LRServe.Persist`、`LRServe.BDelay`、`LRServe.WDelay` | 每条流都读完；还有报文时不关闭；成功返回不依赖输入在哪里结束；再看 n 个字节或 d 条报文就能确定当前报文 |
| 抽象解释的应用（LR） | `LRAbs.obs`、`LRAbs.Cont`、`LRAbs.LocalAt`、`LRAbs.apost`、`LRAbs.Runs` | 可续算的最粗观察；任何可用的续接之后答案都相同；一步在给定状态集合上不损失精度；最佳抽象转移；有限控制的系统在积压上界内的执行 |
| 异构理论族（LR） | `LRHet.OS`、`LRHet.pres`、`LRHet.ask`、`LRHet.CoveredAnswer`、`LRHet.EncodesPattern`、`LRHet.Keeps`、`LRHet.Rect`、`LRHet.Realizable` | 带标签的不交并；对象在各适用理论中的表示；依次询问；某个适用的理论给出回答；适用标签的集合决定答案；公共表示保留一个答案；两侧出现过的值总会同时出现；接口值相同的描述来自同一个对象 |

<!-- entry theorems-lines 3319 -->

## 文献与理论定位 LR-I（LR01–LR10）

见 [`lr-v1.md`](lr-v1.md)。这些定理把本仓库的定义与经典概念对上，不主张是新数学。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRCorr.suff_forward`、`LRCorr.suff_backward` | 观察充分，当且仅当诱导的闭包对该性质前向完备；也当且仅当对「与该性质取交」后向完备 | 第二条：集合取在可达域内 |
| `LRCorr.stable_forward`、`LRCorr.nerode_coarsest`、`LRCorr.suff_not_stable` | 核对操作稳定，当且仅当对各逆像前向完备；最粗的稳定充分关系是任意操作序列后答案相同；充分不推出稳定 | 前两条：操作在可达域内封闭 |
| `LRCorr.first_prefix_free`、`LRCorr.rfc_prefix_free` | `TDAlpha.rfc_code` 的形式等价于无前缀冲突；RFC 报文语言满足它 | 后缀任意 |
| `LRCorr.silent_reads`、`LRCorr.serves_iff_code`、`LRCorr.stream_iff_prefix` | 允许拒绝时合同对语言没有要求；存在满足首条报文服务的读方当且仅当唯一可译；其中的 Stream 读方存在当且仅当前缀码 | 后两条：无空报文，成员关系有布尔判定 |
| `LRCorr.code_no_stream`、`LRCorr.rfc_served` | 两级严格不同；RFC 语言有满足首条报文服务的 Stream 读方 | 第一条：两条报文的例子 |
| `LRCorr.writes_adjoint`、`LRCorr.covered_set` | 合同只看到写方用到的报文集合；存在覆盖合同，当且仅当读方与这些报文的任意序列都安全 | 第二条：无状态读方，Valid、Tight |
| `LRCorr.strong_iff`、`LRCorr.weak_iff`、`LRCorr.empty_certain`、`LRCorr.certain_consistent` | Strong、Weak 是确定答案与可能答案加附加条件；解释集为空时正反结论都确定，非空时不会 | — |
| `LRCorr.v1_moore`、`LRCorr.v3_galois`、`LRCorr.v3_gen` | v1 的接受语言在有限交下封闭；v3 的全部状态机与迹集合构成 Galois 连接，闭包是补全前缀 | v3：全部状态机，按迹包含排序 |

### LR-II-A：服务、延迟、合同与完备壳（LR11–LR20）

见 [`lr-v2.md`](lr-v2.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRServe.full_iff`、`LRServe.first_not_full`、`LRServe.goes_not_first` | 完整服务等于首条服务加「还有报文时不关闭」；任一单独都不够 | 反例：语言非空 |
| `LRServe.full_iff_code`、`LRServe.stream_full_iff_prefix`、`LRServe.hfull_code` | 完整服务的读方存在当且仅当唯一可译；其中的 Stream 读方存在当且仅当前缀码；状态不扩大可服务的语言 | 前两条：无空报文，成员关系有布尔判定 |
| `LRServe.persist_prefix`、`LRServe.look_iff`、`LRServe.abb_no_look` | 不用结尾信息的服务要求前缀码；所需前瞻就是语言的字节延迟；有的唯一可译语言没有有界前瞻 | 读方满足首条报文服务 |
| `LRServe.bdelay_wdelay`、`LRServe.wdelay_cdelay`、`LRServe.cdelay_pdelay`、`LRServe.pdelay_code` | 四种有限延迟依次变弱，都强于唯一可译 | 第一条：无空报文 |
| `LRServe.longs_no_byte_delay`、`LRServe.graded_delay`、`LRServe.staged_delay`、`LRServe.abb_no_delay` | 上述蕴涵都不能反过来 | 具体语言 |
| `LRServe.stream_online` | 有限语言上，流式的完整服务与 `ILOnline` 的在线解码器同时存在 | 无空报文 |
| `LRServe.over_read`、`LRServe.full_record` | 结局 Finished 不保证记录正确；加上 Tight 就恰好是写出的报文 | 第二条：Valid、Tight，无空报文 |
| `LRServe.hfull_reads` | 按声明的终点完整服务的带状态读方，必定满足 `TDAlphaDef.HReads`；不说明执行到过哪里 | — |
| `LRServe.hfull_record`、`LRServe.hfull_reached`、`LRServe.hfull_not_reached` | 执行记录恰好是写出的报文，每个报文边界都有一次读取从那里开始；去掉 Tight 不成立 | 各状态 Valid、Tight，无空报文 |
| `LRServe.look_end_only` | 声明的终点不需要前瞻时，消费量与关闭仍可随任意远的输入改变 | 具体读方，Valid、Tight |
| `LRServe.conj_not_mixed` | 分别完整服务两种语言，在混合流上仍可能读错 | 具体语言；合并后仍唯一可译 |
| `LRServe.shell_char`、`LRServe.shell_not_part`、`LRServe.agree_iff`、`LRServe.shell_agree`、`LRServe.op_shell` | 完备壳的显式形式；它可以严格小于划分域；一致的充要条件；带操作时的形式 | 最后一条：全操作 |

### LR-II-B：固定基准与任意两方（LR21–LR30）

见 [`lr-v3.md`](lr-v3.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRBaseline.two_base`、`LRBaseline.base_pair` | 任意两方一致推出固定基准一致，反之亦然 | 前者：基准的读数在族内出现，一致关系传递。后者：基准接受两方共同接受的输入，一致关系对称且传递。都是充分条件 |
| `LRBaseline.base_pair_euclid`、`LRBaseline.euclid_exact`、`LRBaseline.cover_not_needed` | 对称加传递可以换成「与同一读数一致的两个读数彼此一致」，它恰是规则普遍成立的条件；覆盖条件对具体实例不是必要的 | — |
| `LRBaseline.base_not_pair`、`LRBaseline.base_not_trans`、`LRBaseline.base_not_sym`、`LRBaseline.two_not_base` | 去掉上述任一条件，规则失效 | 有限例子 |
| `LRBaseline.two_split`、`LRBaseline.silent` | 两种陈述的差额就是基准不接受处的一致；固定基准对那里没有约束 | 前者：基准在族内，是否接受可判定 |
| `LRBaseline.two_top`、`LRBaseline.conflict_no_top` | 族内有最大元时，任意两方一致等价于它的读数唯一；有冲突时不存在读数唯一的上界 | — |
| `LRBaseline.req_top`、`LRBaseline.req_top_rfc` | `Ambiguity.req_unique` 等价于 `lenient` 在 `same1` 下读数唯一；请求方向的合规子域以 `lenient_req` 为最大元，同样成立 | 每个开关只增加可推导的输入；`same1` 不比较连续空格的个数与关闭标志 |
| `LRBaseline.same1_not_eq`、`LRBaseline.close_free` | 同一输入可以读成不相等的请求；关闭标志总可以取真 | 前者：带折行的请求 |
| `LRBaseline.req_framing` | 两组选择都接受时，报文头终点、分帧投影 `framing_of`、正文与剩余字节都相同 | 投影由本仓库定义 |
| `LRBaseline.framing_faithful` | 该投影说明正文实际按分块还是按长度读取 | 方法不是 CONNECT；CONNECT 没有正文 |
| `LRBaseline.lf_not_vh`、`LRBaseline.vh_not_rfc` | verilith-http 的报文头文法与 RFC 文法互不包含 | 前者的文法是手工转写 |

### LR-III-A：抽象解释（LR31–LR40）

见 [`lr-v4.md`](lr-v4.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRAbs.obs_exact`、`LRAbs.obs_coarsest`、`LRAbs.normv_step` | `obs` 相同，当且仅当剩余字节数相同且任何可用的读写续接之后两个目标的答案都相同；其他能续算并给出剩余字节数的观察都不比它粗；它可以自己更新 | 合法执行 |
| `LRAbs.normr_exact` | 只允许续读时的最粗观察 | 合法状态 |
| `LRAbs.joint_not_coarsest`、`LRAbs.joint_coarsest` | `joint` 不是最粗的；没有错误终点时是 | 后者：非 Q-END |
| `LRAbs.no_coarsest`、`LRAbs.no_coarsest_end`、`LRAbs.no_coarsest_both` | 只比较两边都可用的续读，最粗的可续算观察不存在 | 分别对 Q-CROSS、Q-END、两者 |
| `LRAbs.obsc_exact`、`LRAbs.obsc_coarsest`、`LRAbs.obsc_not_enabled` | 比较两边都可用的读写续接，最粗的观察存在；它不能判断读是否可用 | 两个目标合起来 |
| `LRAbs.obs_many`、`LRAbs.states_all` | 剩余 k+1 字节时至少有 2^k 个值；有上界时可以列出 | — |
| `LRAbs.bounded_decides`、`LRAbs.bounded_targets` | 判定积压不超过上界的执行中有没有满足目标的 | 控制状态已列出，事件按长度给出 |
| `LRAbs.runs_all`、`LRAbs.fits_decides`、`LRAbs.bound_hides` | 系统自身有界时，上述执行就是全部执行；是否有界可以判定；不核对这一点，不安全的系统可以被判为安全 | 同上 |
| `LRAbs.sd_adequate`、`LRAbs.sd_decides_all`、`LRAbs.sd_decides_safe`、`LRAbs.sd_decides_unsafe` | 联合命题的表达、可靠与完备、可判定三项同时成立；安全与不安全的系统各一例 | 同上，且系统自身有界；不涉及历史解释与真实组件 |
| `LRAbs.local_iff`、`LRAbs.chain_exact`、`LRAbs.local_propeq`、`LRAbs.alarm_blame` | 一步对所有合法状态集合精确的充要条件；沿运行局部完备推出系统答案相同；有假告警就不可能每步都局部完备 | 操作在合法域内封闭 |
| `LRAbs.obs_no_alarm`、`LRAbs.control_no_alarm`、`LRAbs.answers_alarm`、`LRAbs.sound_enough` | 用 `obs`，对全部可用的读写与对固定的系统都没有假告警；只记两个答案则有；「没有违反」只需可靠 | 起点合法 |
| `LRAbs.grounded_not_local` | 答案正确不推出每一步局部完备 | 具体例子 |
| `LRAbs.dom_both`、`LRAbs.dom_strict` | 单向的违反序严格粗于等价关系 | — |
| `LRAbs.targets_apart`、`LRAbs.both_not_from_each` | 单条执行上两个目标可以分开；系统层面「同一条执行同时违反」不能由各自答案得到 | — |
| `LRAbs.writes_maximal`、`LRAbs.rfc_maximal`、`LRAbs.one_byte_free` | 与语言的全部合同读方都安全的写方，恰好只写该语言的报文 | 语言无空报文、唯一可译、成员关系可判定；写方无空报文；读方遍历全部无状态的 Valid、Tight 合同读方；写出总长不是 1 字节 |
| `LRAbs.parted_tuple` | Parted 结局的元组就是记录中的第一处分歧 | 无空报文；读方 Valid、Tight |

### LR-III-B：异构理论族与公共抽象（LR41–LR50）

见 [`lr-v5.md`](lr-v5.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRHet.emb_inj`、`LRHet.union_universal` | 子理论单射嵌入带标签的不交并；各自的解释唯一地合成 | 单射：标签相等可判定 |
| `LRHet.union_sound`、`LRHet.sound_compatible` | 不交并可靠当且仅当各子理论可靠；可靠的理论不互相矛盾 | 回答同一个问题 |
| `LRHet.ask_sound`、`LRHet.ask_some`、`LRHet.covered_decides` | 依次询问可靠；有回答当且仅当某个适用的理论有回答；每个对象都有回答时可判定 | 适用关系可判定，标签已列出，各理论可靠 |
| `LRHet.ask_order`、`LRHet.ask_more` | 结果与询问顺序无关；加入可靠的理论不改变已有回答 | 同上 |
| `LRHet.parts_complete`、`LRHet.domain_not_answer` | 各理论都不完整，合起来可以完整；有理论适用不等于有回答 | 具体例子 |
| `LRHet.oracle_family`、`LRHet.encodes_iff`、`LRHet.not_encoded` | 任何问题都有标签即答案的理论族；只看单个标签就能回答当且仅当各理论的回答是常数 | 第二条：各理论可靠、完整 |
| `LRHet.pattern_iff`、`LRHet.pattern_not_single` | 适用标签的集合决定答案，当且仅当标签集合相同的对象答案相同；单个标签都不决定时它仍可能决定 | — |
| `LRHet.switch_breaks` | 各理论可续算不推出整体可续算 | 具体例子 |
| `LRHet.keeps_split`、`LRHet.lost_forever`、`LRHet.keeps_trans` | 公共表示保留答案，当且仅当在各理论之内与之间都保留；丢失的不能由它恢复；保留可以传递 | 第一条：标签相等可判定 |
| `LRHet.stage_finer`、`LRHet.stages_coarsest` | 分步提取可以比直接提取细；两者一样粗，当且仅当最后一步在留下的表示上最粗 | 不考虑操作 |
| `LRHet.common_nerode`、`LRHet.no_common`、`LRHet.na_common` | 不交并上最粗的可续算公共抽象存在；把「没有回答」视为与一切相容时可能不存在，作为独立的值则存在 | 第一条：操作处处可用 |
| `LRHet.each_joint_iff`、`LRHet.all_splits` | 各自的解释总能合成共同解释，当且仅当系统是矩形的；「所有执行都满足」可以分开证明 | — |
| `LRHet.tuple_exact`、`LRHet.power_is_tuple` | 成对观察的像恰好回答全部同时出现的问题；它与「给定一侧，另一侧可能的值」互相决定 | 信息层面，不含降基数幂的序与运算 |
| `LRHet.red_same`、`LRHet.red_least`、`LRHet.red_empty`、`LRHet.red_images` | 降积保持含义、最小，为空当且仅当没有共同对象；系统的两个像不能再收紧 | 同一个具体域 |
| `LRHet.http_correlation`、`LRHet.http_origin_lost` | 两组合法执行的降积相同，只有一组有同时违反两个目标的执行；经 `joint` 得到的任何表示都不保留来源 | — |
| `LRHet.glue_iff`、`LRHet.glue_free`、`LRHet.glue_not_each` | 两个具体域有公共接口时，相容的一对描述存在，当且仅当两侧在接口上取同一个值 | 不说有共同对象 |
| `LRHet.realizable_iff`、`LRHet.coarse_interface` | 相容的描述都有共同对象，当且仅当接口值相同的局部对象都来自同一个对象；接口太粗时不成立 | 共同对象的域独立给出 |
| `LRHet.joint_search`、`LRHet.joint_not_computable` | 各自的解释总存在、逐个可检查，共同解释仍可等价于无界搜索；后者不可计算时前者也不可计算 | 第二条：计算模型取 `MTComput.Model`，搜索的不可计算性是前提 |

### LR-III-C：互补性与语义整合（LR51–LR60）

见 [`lr-v6.md`](lr-v6.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRComp.status_iff`、`LRComp.recognised` | 每个对象恰好处于不适用、没有回答、是、否之一；适用关系可以换成只找出部分适用对象的判定 | 各理论可靠；第一条要适用关系可判定 |
| `LRComp.gain_iff`、`LRComp.top_no_gain`、`LRComp.gain_or_top` | 联合严格多于每个理论，当且仅当每个理论都有别人回答而它没有回答的对象；有一个理论包含全部时没有增益；两者可判定 | 理论族非空；最后一条：对象可以列完，范围可判定 |
| `LRComp.sides_complete`、`LRComp.sides_alone` | 一个只说「是」、一个只说「否」的理论何时联合完整；两种对象都存在时各自不完整 | 两者可靠 |
| `LRComp.contract_says`、`LRComp.run_says`、`LRComp.contract_probe` | 「对语言中的每个写方都安全」：合同与执行各说一边，联合有严格增益而不完整 | 读方 `Valid`、`Tight`；增益在三个合成读方上给出 |
| `LRComp.redundant_iff`、`LRComp.remove_ask`、`LRComp.prune` | 可以删去当且仅当范围被其余覆盖；删去后回答逐个不变；总有范围相同而不可再删的子族 | 第二条：各理论可靠；第三条：冗余可判定 |
| `LRComp.redundant_not_dominated`、`LRComp.not_both`、`LRComp.irreducible_not_smallest` | 冗余不等于被某一个支配；两个各自冗余不能同时删；不可再删的子族不一定个数最少 | 具体例子 |
| `LRComp.levels`、`LRComp.pairwise_not_all`、`LRComp.certain_vacuous` | 共同对象推出接口相容，再推出各自存在；两两有共同对象不推出全体有；没有共同解释时「一致」自动成立 | — |
| `LRComp.weak_chain`、`LRComp.strong_chain` | 三个理论成链时，每两个有一对相容取值仍不够；相邻两个的投影集合相等时，任何局部解释都能扩展 | 三个理论的链 |
| `LRComp.http_interface`、`LRComp.http_coarse` | 写方记录与读方记录在总长度上一致时来自同一条合法执行；接口什么都不说时不成立 | D1 的合法记录 |
| `LRComp.switch_iff` | 带标签的观察可以续算，当且仅当下一个标签与新观察都由它决定 | 操作处处可用，每个对象选定一个标签 |
| `LRComp.nerode_stages`、`LRComp.partial_coarsest` | 有操作时分步提取与直接提取相同；部分操作下，把可用的操作计入观察时最粗的可续算关系存在 | 第一条：第一步与操作相容，问题在其结果上有定义 |
| `LRComp.d1_no_gain` | 含有 T1 的理论族，对两个目标没有判断增益 | 单条执行 |
| `LRComp.d1_questions`、`LRComp.d1_gain` | T1 与关系表回答两个目标与来源，`joint` 回答两个目标与合法续读之后的两个目标；T1 与 `joint` 联合严格多于各自，关系表冗余 | D1 的合法执行 |
| `LRComp.d1_one_number`、`LRComp.d1_not_coarsest` | T1 加消费终点单独回答四个问题；它不是最粗的，「来源加 `joint`」更粗 | D1 的合法执行 |
| `LRComp.three_abilities`、`LRComp.later_not_enables` | `joint` 与 T1 加消费终点能判断读取是否合法并随之更新，T1 与关系表都不能；能回答续读之后的问题，不推出能判断读取是否合法 | D1 的合法执行 |
| `LRComp.no_coarsest_four`、`LRComp.coarsest_enabled` | 只要求回答四个问题时没有最粗的观察；把合法的读取计入观察后，最粗的关系存在 | D1 的合法执行，只考虑读取 |
| `LRComp.guar_exec` | TD-α 的保证推出系统的每条执行合法，且没有 Q-CROSS 与 Q-END | v1.0 的 `GuarR` |

### LR-IV-A：保持解释能力的抽象（LR61–LR70）

见 [`lr-v7.md`](lr-v7.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRExpl.some_abduction`、`LRExpl.every_abduction`、`LRExpl.no_rival` | Weak 是加某个假设能解释，Strong 是不加假设能解释；Strong 等价于有解释而没有竞争解释 | 假设取任意谓词；第三条：判断非此即彼 |
| `LRExpl.same_explanations` | 解释不少、不多、判断不变时，Weak 与 Strong 都保持 | — |
| `LRExpl.some_exact`、`LRExpl.every_exact` | 具体判断取为 V′∘f 时，对每个 V′ 都保持，当且仅当抽象层的解释恰好是像 | V′ 取遍任意谓词；对一个指定的判断未必必要（`LRExpl.one_verdict_inexact`） |
| `LRExpl.fake_strong`、`LRExpl.lost_strong` | 每个解释的判断不变，Strong 仍可能由假变真或由真变假 | 具体例子 |
| `LRExpl.levels_free` | 判断、机制与第三类问题（如报文来源）可以各自单独丢失 | 具体例子 |
| `LRExpl.min_inside`、`LRExpl.why_iff`、`LRExpl.verdict_not_why` | 极小事实依据存在；依据相同当且仅当对每组事实判断相同；只在手头的事实上相同不够 | 事实增加时结论保持 |
| `LRExpl.forget_exact`、`LRExpl.forget_fact`、`LRExpl.forget_late` | 去掉词汇后，保留词汇能说的结论不变；用保留词汇的事实可以后加，其他事实不可以 | 结论与事实取任意谓词 |
| `LRExpl.insep_iff` | 用保留词汇的事实与问题分不开两个理论，当且仅当去掉词汇后相同 | 同上 |
| `LRExpl.drop_iff`、`LRExpl.same_cases_more_assumed` | 删去一个理论不损失「案例、机制、假设范围」的能力，当且仅当它的每个解释都有别的理论以同一机制、不更多的假设给出；案例与判断相同不够 | 假设按包含关系比较；能力不含判断 |
| `LRExpl.drop_fake_strong`、`LRExpl.drop_safe`、`LRExpl.drop_by_mech` | 只满足上一条，删去后 Strong 可能虚假地成立；替代的解释判断相同，或机制决定判断，则 Weak 与 Strong 不变 | 后两条是充分条件 |
| `LRExpl.weak_not_mono`、`LRExpl.strong_mono`、`LRExpl.strong_not_mono` | 加入事实后 Weak 可能丢失；Strong 在仍有解释时保持，否则丢失 | 解释取为满足全部事实的取值 |
| `LRExpl.compress`、`LRExpl.core_with_local` | 一族理论换成一个公共理论而保持 Weak 与 Strong 的检查；局部扩展至少要分开什么 | 第二条：答案相等可判定 |
| `LRExpl.http_joint_explains`、`LRExpl.http_joint_source`、`LRExpl.http_late_fact` | `joint` 保持两个目标的 Weak 与 Strong，不保持报文来源，也不能表达报文来源类事实 | D1 的合法执行；抽象层的解释取为像 |

### LR-IV-A 的应用：TD-Σ v0.1 的成员

见 [`lr-v8.md`](lr-v8.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LRSigma.brw_pair`、`LRSigma.time_pair`、`LRSigma.h2_pair`、`LRSigma.dev_pair` | 每个成员各有一对只差一个参数的 Profile，一个安全、一个由已有见证否定 | 具体 Profile |
| `LRSigma.forgets_loses` | 把这样一对 Profile 视为相同的抽象，不能保持安全判断 | — |
| `LRSigma.brw_ms_needed`、`LRSigma.time_sa_needed`、`LRSigma.dev_d_needed`、`LRSigma.h2_body_needed` | 完全遗忘后端的方法表、时机表、偏差或正文分帧所作的区分，判断丢失；保留派生属性即可 | — |
| `LRSigma.mpair_is_mdev` | MPAIR 的系统就是 MDEV 在 RFC 偏差处的系统，安全谓词相同 | 不涉及评价接口 |
| `LRSigma.sd_outside` | MSD 有不来自任何合法执行的 Profile | 只说沿 T1 观察合并不能覆盖 |
| `LRSigma.constant_members` | MRFC、MPS、MRESP 的安全谓词在全部 Profile 上成立，任何抽象都保持判断 | — |
