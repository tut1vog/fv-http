# TD-Σ-I：理论资产与证据审计

本文是 TD-Σ（异构理论族）第一轮 TD-Σ-I 的研究报告，对应任务 TDS01–TDS10。TD-Σ 是 TD 的第二条独立设计路线，与 TD-α（冻结于 `td-alpha-v1.0`）并行，不替代它。

基本原则：**先允许理论具有异构性，再研究哪些异构性可以被严格消除。统一性应当由数学证明获得，而不应由研究者提前规定。**

本轮只做资产审计、证据分层与设计章程。没有新的 Rocq 定理，没有正式候选，没有新的评价，也没有读取 EB 的封存材料。kettle-mapping、EV/EVAL 的历史数据、JDC 契约与 TD-α 冻结文件都没有改动。登记在 `evidence/td-sigma/`，由 `scripts/check-td-sigma.py` 检查一致性与引用完整性（`make check-td-sigma`）。

## 0. 结论

1. **可登记的理论资产是 32 项，不是 715 个 Rocq 文件。** 完整局部理论 17 项，局部语义模块 5 项，证明工具 7 项，证据材料 3 项（第 3 节）。一个模块不自动成为一个理论。
2. **形式表示（H2）普遍成立，H4、H5 没有一项成立。** 完整局部理论的 H2 都是 ESTABLISHED 或 PARTIAL；H3 最多 PARTIAL。在本轮登记的全部资产中，H4、H5 都没有 ESTABLISHED 项；对适用这两个层次的资产，其状态全部为 OPEN，其余为 NOT_APPLICABLE。历史类别的 H4、H5 全部为 OPEN。`independent_evaluations` 为空，只说明本登记中没有满足本项目标准的独立评价记录，不证明从未有过任何形式的独立评价（第 5 节）。
3. **kettle-mapping 的「十类都有覆盖」说的是 H2 与成果类型，不是解释能力。** 按 EVAL 最终矩阵重算，十类加类外共 46 个主分母现象；类外有 7 个，HC-08 没有对应的主分母现象；联合表示只出现在 HC-02，独立前提在所有类上都是 0（第 4 节）。
4. **语义标签多数独立，三项部分依赖历史类别。** TS-DEV、TS-TIME、TS-BROWSER 的部分定义是为某个历史类别加入的（DG-02，SO-06）；TS-SD 的分类直接使用谓词名，评价独立性为 NO（SO-15）（第 6 节）。
5. **理论之间已有可证的关系，也已有可证的不可消除的异构。** 登记关系 34 项（含 TD-Σ-II-A 的更新）：已证 26，论证 6，开放 2。在共同研究域 D1 上，SD 与两个目标在 Q-CROSS 上等价（TR-09），在 Q-END 上分离（TR-10），T1 与 SD 也在 Q-END 上分离（TR-23）：这是 Σ-RQ4 的第一批「不能由某个已有理论消除」的结果。T1 与 T2 没有共同的比较层次（TR-22，NOT_COMPARABLE），这不构成不可归约性的证明。TD-α 到 SD 是系统保证向执行性质的单向条件迁移，经 TD-α v1.0 的正式保证链 `TDAlphaEntry.decideAlpha_sound`、`TDAlphaReach.guarR_sound` 与 `JDCarrier.cross_sd`，TD-Σ-I 时桥接定理尚未写出，登记为 OPEN；TD-Σ-II-A 已证明（`TSProto.alpha_sd`，TR-17 与 SO-03 的状态已更新）（第 8 节）。
6. **退出条件 EX-1 没有触发。** D1 上有六项资产重叠且回答同一问题（TS-SD、TS-TDA、TS-TDB、TS-T1、TS-T2、SM-D1），异构理论族不会退化为互不相关的列表；TD-Σ-II 有研究对象（第 10 节）。

## 1. 设计章程（TDS01）

目标：给定一组具有独立语义、适用域和证明依据的局部理论，能否构造一个保持其已有解释能力的异构理论族，并证明哪些理论结构可以共享、归约或消除。

研究问题按顺序回答，前一个没有回答前不设计后一个的统一结构：

- **Σ-RQ1**：已有局部理论分别能够解释什么？
- **Σ-RQ2**：这些局部理论能否在统一接口下共同存在？
- **Σ-RQ3**：异构理论族能够继承哪些局部性质？
- **Σ-RQ4**：哪些异构性可以在保持指定性质与证据的情况下消除？

原则：

- **Σ-P1 语义标签与历史分类分离**：历史类别只作回顾性分类与研究材料。子理论的标签必须有独立的数学或协议依据：删去历史研究者姓名、案例编号与评价答案后仍能定义和解释。检查：theories.json 的 independence.label；登记中除 historical-correspondence.json 外不出现案例标识。
- **Σ-P2 不交并本身不获得额外科学信用**：自然嵌入与局部结果保持有基础价值；统一接口、结论比较、冲突解释、增加子理论的成本与新的证明复用须单独检验，只有组织价值时如实登记。检查：SO-11。
- **Σ-P3 不同任务可以保留不同公共抽象**：P_guarantee、P_verdict、P_explanation 的信息需求与成本不同，不要求最终归约为同一空间；与 jdc-contract/1.2 的 ET-VERDICT、ET-EXPLAIN 一致。检查：SO-12。

局部理论记录 T_i = (D_i, P_i, O_i, α_i, Q_i, E_i)，各字段对应登记中的字段：

| 符号 | 含义 | 登记字段 |
|---|---|---|
| D_i | 适用研究域 | `domain` |
| P_i | 抽象表示空间 | `carrier` |
| O_i | 观察空间 | `observation` |
| α_i | 具体语义与抽象对象之间的对应 | `semantic_basis` |
| Q_i | 可以讨论的性质 | `properties` |
| E_i | 解释接口及证据要求 | `evidence_status` |

P_Σ = ⊎_i P_i，O_Σ = ⊎_i O_i；允许 D_i ∩ D_j ≠ ∅，使用适用关系 Applicable ⊆ D × I，初期不使用 Select : D → I。字段可以不适用，须写明理由。

范围之内：审计 fv-http 已有的公开形式化成果与既有评价记录；登记局部理论、证据层次、理论关系与待证义务；检查登记的一致性与引用完整性。范围之外：新的漏洞发现、复现或未知研究空间定位；读取 EB 封存材料；修改 kettle-mapping.md、EV/EVAL 历史数据、JDC 契约与 TD-α 冻结文件；提出正式候选；新增 Rocq 定理（第一轮不要求）。

阶段：

| 阶段 | 内容 | 状态 |
|---|---|---|
| TD-Σ-I | 理论资产与证据审计 | THIS_ROUND |
| TD-Σ-II | 不交并、自然嵌入、保守扩展 | NOT_STARTED |
| TD-Σ-III | 性质继承、适用关系、结论一致性 | NOT_STARTED |
| TD-Σ-IV | 公共抽象提取与语义保持 | NOT_STARTED |
| TD-Σ-V | 候选冻结与独立提交 | NOT_STARTED |

退出条件：

- **EX-1**：审计表明可复用的完整局部理论少于两个，或它们的研究域两两不相交且没有共同问题：异构理论族退化为互不相关的列表，TD-Σ 停在 TD-Σ-I 并登记结论
- **EX-2**：TD-Σ-II 只得到自然嵌入与局部保持，且 SO-11 的五项贡献都不能达到：登记为只有组织价值，不继续投入统一结构
- **EX-3**：某项异构性被证明不能在保持指定性质与证据的情况下消除：作为研究结论保留，不视为失败
- **EX-4**：研究负责人决定暂停或合并到其他研究线

## 2. 最低描述规范（TDS02）

一项资产要登记为子理论，必须回答 `charter.json` 的 `minimum_description.required_fields` 中的全部字段；模板见 [theory-template.md](../evidence/td-sigma/theory-template.md)。四类资产：

| 类别 | 判断标准 |
|---|---|
| 完整局部理论（`FULL_THEORY`） | 有独立语义、可以讨论的性质与明确的推理依据（至少一条一般性定理或必要条件定理），研究域登记在 domains 中 |
| 局部语义模块（`SEMANTIC_MODULE`） | 定义了语义对象，可以作为未来理论的组成部分，但没有自己的性质族或解释接口 |
| 证明工具（`PROOF_TOOL`） | 提供协议无关的一般定理，本身不直接解释现象；H1、H3、H5 为 NOT_APPLICABLE |
| 证据材料（`EVIDENCE_MATERIAL`） | 提供实现或历史对应依据，不定义数学对象 |

量词取 `EXECUTION`、`COMPONENT`、`PAIR`、`CHAIN`、`SYSTEM`、`FIXED_INSTANCE`。不算理论的对象：一个 Rocq 模块不自动成为一个理论；同一语义依据下的多个模块合为一项资产，只为证明便利而存在的模块不登记。

## 3. 理论资产清单（TDS03）

证据列依次为 H1–H5：E 为 ESTABLISHED，P 为 PARTIAL，O 为 OPEN，— 为 NOT_APPLICABLE。独立性三列依次为标签、参数、评价。

| 编号 | 名称 | 类别 | 研究域 | 量词 | 证据 | 独立性 | 来源等级 |
|---|---|---|---|---|---|---|---|
| TS-RFC | RFC 9112 选项语义与分帧唯一性 | 完整局部理论 | DM-H1-FRAG | EXECUTION, COMPONENT | PEPOO | YES / YES / OPEN | G-SPEC |
| TS-DEV | 偏差词汇与分歧归因 | 完整局部理论 | DM-H1-FRAG | EXECUTION, FIXED_INSTANCE | PEPOO | PARTIAL / NO / NO | G-SPEC, G-SAME |
| TS-PAIR | 写出类与忠实读方的组合（配对定理） | 完整局部理论 | DM-H1-PAIR | PAIR, EXECUTION | PEPOO | YES / PARTIAL / NO | G-SPEC, G-IMPL |
| TS-SD | SD v1.0：载体上的边界与结构完整性 | 完整局部理论 | DM-CARRIER, DM-D1 | EXECUTION, CHAIN | EPOOO | YES / YES / NO | G-SPEC |
| TS-P3 | Profile 3.0：有状态行为 Profile | 完整局部理论 | DM-H1-FRAG, DM-CHAIN | COMPONENT, SYSTEM | PPPOO | YES / PARTIAL / NO | G-SPEC, G-IMPL |
| TS-IL | 互操作语言（IL v1.0） | 完整局部理论 | DM-H1-FRAG, DM-ABSTRACT | COMPONENT, SYSTEM | —EOO— | YES / YES / NOT_APPLICABLE | G-SPEC |
| TS-IP | 意图保持（IP） | 完整局部理论 | DM-ABSTRACT, DM-CHAIN | SYSTEM, CHAIN | —EOO— | YES / YES / NOT_APPLICABLE | G-SPEC |
| TS-ES | 执行语义（ES/INV v1.0） | 完整局部理论 | DM-CHAIN, DM-H2 | SYSTEM, CHAIN | —EOO— | YES / PARTIAL / NOT_APPLICABLE | G-SPEC, G-ASSUME |
| TS-PS | 协议安全的共同接受理论（PS） | 完整局部理论 | DM-H1-FRAG, DM-H2 | COMPONENT, PAIR | PEOOO | YES / YES / OPEN | G-SPEC |
| TS-TDA | TD-α v1.0：报文语言合同 | 完整局部理论 | DM-D1 | SYSTEM, COMPONENT | OEOOO | YES / YES / YES | G-SPEC |
| TS-TDB | TD-β：端点先后的关系表 | 完整局部理论 | DM-D1 | EXECUTION | OEOOO | YES / YES / YES | G-SPEC |
| TS-T1 | T1：性质导向的最小充分观察 | 完整局部理论 | DM-D1, DM-SYNTH | EXECUTION, COMPONENT | —EOOO | YES / YES / OPEN | G-SPEC |
| TS-T2 | T2：系统可能行为的上下界 | 完整局部理论 | DM-D1 | SYSTEM | —EOOO | YES / OPEN / OPEN | G-OBS |
| TS-TIME | Expect 时机与连接状态 | 完整局部理论 | DM-H1-FRAG, DM-H1-PAIR | EXECUTION, PAIR | PEPOO | PARTIAL / PARTIAL / NO | G-SPEC, G-SAME |
| TS-BROWSER | 浏览器作客户端的配对理论 | 完整局部理论 | DM-BROWSER | PAIR | PEPOO | PARTIAL / PARTIAL / NO | G-SPEC, G-IMPL |
| TS-H2 | HTTP/2、HTTP/3 降级 | 完整局部理论 | DM-H2 | PAIR, EXECUTION | PEPOO | YES / YES / NO | G-SPEC |
| TS-RESP | 响应方向：写出、转发与配对 | 完整局部理论 | DM-RESP | PAIR, EXECUTION | PEPOO | YES / PARTIAL / NO | G-SPEC, G-IMPL |
| SM-D1 | 研究域 D1 与两个目标 | 局部语义模块 | DM-D1 | EXECUTION | —E——— | YES / YES / NOT_APPLICABLE | G-SPEC |
| SM-TDCTX | TD 的上下文等价、联合观察与报文集合合同 | 局部语义模块 | DM-D1, DM-SYNTH | EXECUTION, COMPONENT | —E——— | PARTIAL / YES / NOT_APPLICABLE | G-SPEC |
| SM-WIRE | HTTP/2、HTTP/3 的帧、HPACK 与 QPACK | 局部语义模块 | DM-H2 | COMPONENT | —E——— | YES / YES / NOT_APPLICABLE | G-SPEC |
| SM-IMPL | 实现函数模型（nginx、HAProxy、llhttp、Envoy、Go、Apache、curl） | 局部语义模块 | DM-IMPL | COMPONENT | —EPO— | NOT_APPLICABLE / PARTIAL / NOT_APPLICABLE | G-IMPL, G-SAME |
| SM-CACHE | 缓存与缓存键 | 局部语义模块 | DM-CACHE | COMPONENT, PAIR | OEOOO | YES / PARTIAL / OPEN | G-SPEC, G-IMPL |
| PT-MT | MT 元理论：充分性、迁移与联合命题 | 证明工具 | DM-ABSTRACT | SYSTEM | —E——— | NOT_APPLICABLE / NOT_APPLICABLE / NOT_APPLICABLE | NONE |
| PT-PF | PF：证明、证伪与三值判定 | 证明工具 | DM-ABSTRACT | SYSTEM | —E——— | NOT_APPLICABLE / NOT_APPLICABLE / NOT_APPLICABLE | NONE |
| PT-COMP | 通用组合理论（CompSpec、CompRefine、CompTrace） | 证明工具 | DM-ABSTRACT | SYSTEM | —E——— | NOT_APPLICABLE / NOT_APPLICABLE / NOT_APPLICABLE | NONE |
| PT-INV | INV 不变式框架 | 证明工具 | DM-ABSTRACT | SYSTEM | —E——— | NOT_APPLICABLE / NOT_APPLICABLE / NOT_APPLICABLE | NONE |
| PT-JDC | JDC 比较关系 | 证明工具 | DM-ABSTRACT | SYSTEM | —E——— | NOT_APPLICABLE / NOT_APPLICABLE / NOT_APPLICABLE | NONE |
| PT-LR | LR 文献对应：最大元归约与服务 | 证明工具 | DM-ABSTRACT | SYSTEM | —E——— | NOT_APPLICABLE / NOT_APPLICABLE / NOT_APPLICABLE | NONE |
| PT-PES | PES：Profile、执行与走私定义的桥 | 证明工具 | DM-ABSTRACT | SYSTEM | —E——— | NOT_APPLICABLE / NOT_APPLICABLE / NOT_APPLICABLE | NONE |
| EM-IV | IV：nginx 1.31.10 的实现语义与 VST 证明 | 证据材料 | DM-IMPL | FIXED_INSTANCE | ——P—— | NOT_APPLICABLE / NOT_APPLICABLE / NO | G-IMPL |
| EM-PC | PC：实现迁移系统对连接模型的符合性 | 证据材料 | DM-IMPL | FIXED_INSTANCE | ——P—— | NOT_APPLICABLE / NOT_APPLICABLE / NO | G-IMPL |
| EM-HIST | Kettle 映射、EV 与 EVAL 的历史对应记录 | 证据材料 | DM-HIST | FIXED_INSTANCE | P—POO | NOT_APPLICABLE / NOT_APPLICABLE / NO | G-SAME |

每项的语义依据、载体、观察、性质、前提、定理（含成果类型）、限制与义务见 `theories.json`。审计时把同一语义依据下的多个模块合为一项，例如 TS-H2 包括降级、两跳与 HTTP/3 的配对模块，SM-IMPL 包括七个实现的函数模型。

## 4. 历史分类与形式资产（TDS04）

kettle-mapping 用「有定理」「只有见证」描述十类研究。本轮把它拆成五层重新登记（`historical-correspondence.json`）。现象到类的归入是本轮按标题与映射文字的人工判断，没有第二人核对，只用于回顾，不进入任何理论的定义（Σ-P1）。数目由检查脚本从 [eval-final.md](eval-final.md) 的最终能力矩阵重算。

| 编号 | 历史类别 | 原状态 | 形式资产 | 现象 | L1 | L2 | 联合 | 条件推导 | 独立前提 | H1 | H2 | H3 | H4 | H5 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| HC-01 | TE/CL 混淆（CL.TE、TE.CL、TE.TE、CL.CL） | 有定理 | TS-RFC, SM-IMPL | 7 | 5 | 2 | 0 | 0 | 0 | P | P | O | O | O |
| HC-02 | 行结尾与头部混淆（H-V、V-H） | 单跳有定理；两跳有定理；V-H 只有见证 | TS-RFC, TS-PAIR, SM-IMPL | 4 | 4 | 1 | 1 | 0 | 0 | E | P | P | O | O |
| HC-03 | 响应拆分与响应队列 | 不拆分有定理；投毒只有见证；实现级 1xx 配对未覆盖 | TS-RESP | 6 | 5 | 1 | 0 | 1 | 0 | P | P | P | O | O |
| HC-04 | HTTP/2 降级 | 有定理；各向量只有见证 | TS-H2, SM-WIRE | 12 | 9 | 3 | 0 | 1 | 0 | P | P | P | O | O |
| HC-05 | CL.0、H2.0 | 有定理（必须有偏差）；攻击只有见证 | TS-DEV, TS-RFC | 3 | 3 | 1 | 0 | 1 | 0 | E | P | P | O | O |
| HC-06 | 0.CL 与 double desync | 0.CL 有定理；double desync 安全条件有定理、攻击只有见证 | TS-DEV, TS-TIME | 1 | 1 | 1 | 0 | 1 | 0 | E | E | P | O | O |
| HC-07 | Expect / 100-continue | 分帧一半有定理；等待时机有定理；攻击只有见证 | TS-TIME | 1 | 1 | 1 | 0 | 0 | 0 | E | E | O | O | O |
| HC-08 | 早响应 | H2 与 H1 有定理；H1 攻击只有见证 | TS-TIME, TS-H2 | 0 | 0 | 0 | 0 | 0 | 0 | O | P | O | O | O |
| HC-09 | 连接状态（首请求校验与路由、pause） | RFC 一侧有定理；攻击只有见证；时间粗略建模 | TS-TIME, TS-PAIR | 3 | 2 | 2 | 0 | 2 | 0 | P | P | P | O | O |
| HC-10 | 客户端侧 desync | 服务器与分帧一侧有定理；攻击只有见证；复用策略来自源码 | TS-BROWSER | 2 | 2 | 1 | 0 | 1 | 0 | E | P | P | O | O |
| HC-OUT | Kettle 十类之外的主分母现象 | 不在 kettle-mapping 中 | TS-PAIR, SM-CACHE | 7 | 2 | 1 | 0 | 1 | 0 | P | P | P | O | O |

读法：

- 「有定理」多数是 GENERAL_SAFETY 或 NECESSARY_CONDITION：RFC 内读法不分歧、分歧必须有一方偏离。它们说明某类现象**不能**怎样发生，不说明某个现象**已经**得到解释。
- 「只有见证」是 FIXED_WITNESS：固定模型里的存在性，不升格为一般结论（DG-07）。
- H3 的 PARTIAL 都来自 EVAL 的条件推导或联合表示，且推导前提的独立性没有确认；H4 处处 OPEN。
- HC-OUT 的七个现象中只有请求行注入一项有条件推导，路径、内容格式与绝对形式目标没有完整局部理论适用（SO-10）。
- HC-08 在主分母中没有对应现象：早响应的形式资产存在（TS-TIME、TS-H2），但 EVAL 的现象集没有一项归入它。

## 5. 证据层次（TDS05）

| 层 | 名称 | 问题 | 成立条件 | 不推出 |
|---|---|---|---|---|
| H1 | Classification | 能否对公开现象进行分类？ | 现象可以归入理论的一个类别，归入的依据是理论自己的定义 | 存在形式化对象（H2） |
| H2 | Formal Representation | 是否存在明确的形式化对象？ | 有 Rocq 中的定义或定理承载这一类现象 | 对象与公开证据对应（H3）；对象由推导而不是构造得到 |
| H3 | Evidence Correspondence | 数学对象与公开证据是否具有可核对的对应？ | 有逐条的对应记录，事实、定理前提与结论分开登记，固定实例与来源例子比对过 | 证据独立（H4） |
| H4 | Independent Support | 数学主张是否获得独立证据支持？ | 前提的依据独立于待解释的结论，且覆盖目标实例（I-INSTANCE 或 I-FORMAL） | 冻结理论在独立材料上保持解释能力（H5） |
| H5 | Independent Evaluation | 冻结理论能否在独立材料上保持解释能力？ | 理论冻结后，在设计时未接触的材料上，由独立评价者按事先登记的规则评价 | 安全保证；安全保证仍须可靠性证明 |

状态取 ESTABLISHED、PARTIAL、OPEN、REFUTED、NOT_APPLICABLE。六类数学成果分开登记，不换算为评分：

| 成果类型 | 含义 |
|---|---|
| `GENERAL_SAFETY`（一般性安全定理） | 特定前提下的安全保证 |
| `NECESSARY_CONDITION`（必要条件定理） | 某性质成立时必须满足的条件（例如分歧必须来自偏差） |
| `EXISTENCE`（存在性定理） | 数学模型中存在满足特定性质的对象 |
| `FIXED_WITNESS`（固定模型见证） | 一个具体形式化实例成立 |
| `IMPL_CONFORMANCE`（实现符合性证明） | 在对应范围内连接数学模型与实现（含转写模型对 RFC 的精化，须注明是否到 C 代码） |
| `HISTORICAL_EVALUATION`（独立历史评价） | 理论在既定材料上的解释表现 |

登记规则（检查脚本逐条检查）：

- **LV-1**：五层分别登记，任何一层不由另一层推出；H2 成立不默认 H3、H4 成立
- **LV-2**：定理数量不换算为解释能力评分；登记中不出现分数
- **LV-3**：H3、H4、H5 为 ESTABLISHED 或 PARTIAL 时，依据中必须有 Rocq 之外的记录（docs/ 或 evidence/ 下的文件）；理论资产与历史类别同样适用
- **LV-4**：H5 为 ESTABLISHED 或 PARTIAL 时，必须在 evaluation 字段指明 independent_evaluations 中的一项登记：该登记覆盖当前对象（id 与 version 都相同）与所称的评价任务，并有 Rocq 之外的评价记录；理论资产与历史类别同样适用
- **LV-5**：证明工具的 H1、H3、H5 为 NOT_APPLICABLE：工具不直接解释现象
- **LV-6**：HISTORICAL_EVALUATION 只引用评价记录，不引用 Rocq 定理
- **LV-7**：必要前提，不是推断：完整局部理论与局部语义模块的 H3 或 H4 为 ESTABLISHED 时，H2 必须为 ESTABLISHED，因为证据对应与独立支持是对一个已有形式对象的对应与支持。反方向不成立（LV-1）。证据材料与证明工具不适用

完整局部理论上的分布：H1 ESTABLISHED 1、NOT_APPLICABLE 5、OPEN 2、PARTIAL 9；H2 ESTABLISHED 15、PARTIAL 2；H3 OPEN 9、PARTIAL 8；H4 OPEN 17；H5 NOT_APPLICABLE 3、OPEN 14。证据来源等级 G-SPEC、G-IMPL、G-OBS、G-SAME、G-ASSUME、NONE 见 `evidence-levels.json`。

## 6. 标签独立性（TDS06）

按 Σ-P1，删去历史研究者姓名、案例编号与评价答案后，每项资产的标签、参数与评价是否仍能成立：

- **标签**：YES：TS-RFC, TS-PAIR, TS-SD, TS-P3, TS-IL, TS-IP, TS-ES, TS-PS, TS-TDA, TS-TDB, TS-T1, TS-T2, TS-H2, TS-RESP, SM-D1, SM-WIRE, SM-CACHE；PARTIAL：TS-DEV, TS-TIME, TS-BROWSER, SM-TDCTX；NOT_APPLICABLE：SM-IMPL, PT-MT, PT-PF, PT-COMP, PT-INV, PT-JDC, PT-LR, PT-PES, EM-IV, EM-PC, EM-HIST。
- **参数**：YES：TS-RFC, TS-SD, TS-IL, TS-IP, TS-PS, TS-TDA, TS-TDB, TS-T1, TS-H2, SM-D1, SM-TDCTX, SM-WIRE；NO：TS-DEV；PARTIAL：TS-PAIR, TS-P3, TS-ES, TS-TIME, TS-BROWSER, TS-RESP, SM-IMPL, SM-CACHE；OPEN：TS-T2；NOT_APPLICABLE：PT-MT, PT-PF, PT-COMP, PT-INV, PT-JDC, PT-LR, PT-PES, EM-IV, EM-PC, EM-HIST。
- **评价**：OPEN：TS-RFC, TS-PS, TS-T1, TS-T2, SM-CACHE；NO：TS-DEV, TS-PAIR, TS-SD, TS-P3, TS-TIME, TS-BROWSER, TS-H2, TS-RESP, EM-IV, EM-PC, EM-HIST；NOT_APPLICABLE：TS-IL, TS-IP, TS-ES, SM-D1, SM-TDCTX, SM-WIRE, SM-IMPL, PT-MT, PT-PF, PT-COMP, PT-INV, PT-JDC, PT-LR, PT-PES；YES：TS-TDA, TS-TDB。

标签为 PARTIAL 的三项（TS-DEV、TS-TIME、TS-BROWSER）是 TD-Σ-II 首先要处理的：要么从 RFC 的选择集合或规范之外的改写空间重新说明依据，要么如实登记为历史分类（SO-06）。评价独立性普遍为 NO 或 OPEN，原因是 EVAL 的评价者读过映射文档且没有留出材料；这是 H5 处处 OPEN 的同一个事实。

## 7. 研究域与性质（TDS07）

| 编号 | 研究域 | 与 D1 的关系 | 登记的资产 |
|---|---|---|---|
| DM-D1 | 共同研究域 D1 | D1 本身 | TS-SD, TS-TDA, TS-TDB, TS-T1, TS-T2, SM-D1, SM-TDCTX |
| DM-H1-FRAG | 已形式化的 RFC 9112 请求片段 | 与 D1 重叠：D1 的写出若落在片段内，可用该片段的读法解释读方 | TS-RFC, TS-DEV, TS-P3, TS-IL, TS-PS, TS-TIME |
| DM-H1-PAIR | HTTP/1.1 前后端配对 | 与 D1 重叠：一跳即 D1 的一条连接，但写方由前端的写出模型给出 | TS-PAIR, TS-TIME |
| DM-CARRIER | 协议无关的载体 | D1 是它在 HTTP/1.1 上的一个实例（JDCarrier.sd_hop） | TS-SD |
| DM-CHAIN | 多跳与执行 | 包含 D1 的一跳，但量词在执行与链上 | TS-P3, TS-IP, TS-ES |
| DM-H2 | HTTP/2、HTTP/3 与降级 | 在 D1 之外：前端一侧不是 HTTP/1.1 字节流 | TS-ES, TS-PS, TS-H2, SM-WIRE |
| DM-RESP | 响应方向 | 在 D1 之外：D1 只有请求方向 | TS-RESP |
| DM-BROWSER | 浏览器客户端 | 在 D1 之外：写方能力由 Fetch 标准限定，复用策略参与 | TS-BROWSER |
| DM-CACHE | 缓存 | 在 D1 之外 | SM-CACHE |
| DM-IMPL | 固定版本的实现 | 与 D1 的关系由各实现的符合性证据给出 | SM-IMPL, EM-IV, EM-PC |
| DM-SYNTH | 合成组件语言 | D1 的子集上的构造，不等于真实组件 | TS-T1, SM-TDCTX |
| DM-ABSTRACT | 抽象数学对象 | 不适用 | TS-IL, TS-IP, PT-MT, PT-PF, PT-COMP, PT-INV, PT-JDC, PT-LR, PT-PES |
| DM-HIST | 公开历史材料 | 不适用：材料不是数学研究域 | EM-HIST |

研究域允许重叠（D_i ∩ D_j ≠ ∅）。D1 之外的 TS-H2、TS-RESP、TS-BROWSER 与 SM-CACHE 不计入 D1 上的结论；理论族的研究域是否扩展到这些域由 SO-13 决定。各资产的性质与量词见第 3 节与 `theories.json`。

## 8. 理论关系（TDS08）

关系类型与状态分开登记：`status` 说明关系是否已证，`compatibility` 说明两者在共同问题上的结论是否一致。

关系类型的含义（`relations.json` 的 `kind_definitions`）：

- `INCLUSION`：一方的研究域、观察或结论包含于另一方
- `EQUIVALENCE`：在登记的条件下双方给出相同的回答
- `INSTANCE`：一方是另一方一般定义的实例
- `DEPENDS`：一方的定义或证明使用另一方
- `OVERLAP`：研究域相交，并回答同一个问题
- `SEPARATED`：同一对象上，已证一方能回答而另一方不能回答的问题
- `INCOMPARABLE`：同 jdc-contract/1.2：在共同的比较层次上，双方各有不可替代的优势（已证）
- `NOT_COMPARABLE`：同 jdc-contract/1.2：当前没有适用的共同比较层次；不是不可归约性的证明
- `UNDETERMINED`：关系尚未确定


| 编号 | 理论 | 关系 | 状态 | 一致性 | 义务 | 说明 |
|---|---|---|---|---|---|---|
| TR-01 | TS-DEV — TS-RFC | DEPENDS | PROVED | PROVED |  | 偏差理论以 RFC 读法的唯一性为前提，把分歧归于离开 RFC 的一方 |
| TR-02 | TS-PAIR — TS-RFC | DEPENDS | PROVED | PROVED |  | 后端义务由 TS-RFC 满足 |
| TR-03 | TS-PS — TS-RFC | INSTANCE | PROVED | PROVED |  | PS 的一般定义以 TS-RFC 为一个实例 |
| TR-04 | TS-P3 — TS-RFC | INCLUSION | PROVED | PROVED |  | P3 包含无状态的 RFC Profile 作为特例 |
| TR-05 | TS-TDA — TS-RFC | DEPENDS | PROVED | PROVED |  | TD-α 的语言取自 RFC 文法 |
| TR-06 | TS-TIME — TS-RFC | DEPENDS | PROVED | PROVED |  | 时机与连接状态在 RFC 读法上加排程 |
| TR-07 | PT-LR — TS-RFC | EQUIVALENCE | PROVED | PROVED |  | LR 把 TS-RFC 的量词结构归约到一个读方 |
| TR-08 | SM-IMPL — TS-RFC | DEPENDS | PROVED | PROVED |  | 实现模型与 RFC 读法的一致与偏差逐段证明 |
| TR-09 | TS-SD — SM-D1 | EQUIVALENCE | PROVED | PROVED |  | 只就 Q-CROSS |
| TR-10 | TS-SD — SM-D1 | SEPARATED | PROVED | PROVED |  | 同一载体，不同问题：异构性不可在 Q-END 上由 SD 消除 |
| TR-11 | TS-IL — TS-SD | INCLUSION | PROVED | PROVED |  | 单向：IL 写出 ⊆ SD 安全的执行 |
| TR-12 | TS-IP — TS-SD | EQUIVALENCE | PROVED | PROVED |  | 条件等价 |
| TR-13 | TS-ES — TS-SD | DEPENDS | PROVED | PROVED |  | ES 在 SD 之上加执行 |
| TR-14 | PT-PES — TS-SD | DEPENDS | PROVED | PROVED |  | PES 是 TS-P3 与 TS-SD 之间的桥 |
| TR-15 | TS-P3 — TS-SD | SEPARATED | PROVED | PROVED |  | P3 的观察不足以回答 SD 的问题 |
| TR-16 | PT-MT — TS-SD | DEPENDS | PROVED | PROVED |  | MT 对 SD 的评价 |
| TR-17 | TS-TDA — TS-SD | OVERLAP | PROVED | PROVED |  | 系统保证向执行性质的单向迁移；两个理论在 D1 上回答同一个问题的不同量词形式 |
| TR-18 | TS-T1 — TS-TDA | OVERLAP | PROVED | PROVED | SO-03 | 执行级与系统级回答同一问题 |
| TR-19 | TS-T1 — SM-TDCTX | INCLUSION | PROVED | NOT_APPLICABLE |  | 联合观察严格少于 T1（消费终点等于报文终点） |
| TR-20 | TS-TDB — TS-T1 | INCLUSION | PROVED | NOT_APPLICABLE |  | 关系表严格少于 T1 |
| TR-21 | TS-TDB — SM-TDCTX | INCOMPARABLE | PROVED | NOT_APPLICABLE |  | 安全判定与来源解释需要不同信息 |
| TR-22 | TS-T1 — TS-T2 | NOT_COMPARABLE | ARGUED | NOT_APPLICABLE |  | 执行观察层与知识层；没有共同比较层次，不是不可归约性的证明 |
| TR-23 | TS-T1 — TS-SD | SEPARATED | PROVED | PROVED |  | JDC 的 T₀ 与 T1 比较登记为 INSUFFICIENT；在 Q-END 一维上已分离 |
| TR-24 | TS-TDA — TS-PAIR | UNDETERMINED | OPEN | OPEN | SO-04 | 可能的证明复用关系 |
| TR-25 | TS-TDA — TS-IL | UNDETERMINED | OPEN | OPEN | SO-05 | 可能的共享结构 |
| TR-26 | PT-LR — TS-TDA | DEPENDS | PROVED | PROVED |  | LR 按 TD-α 的原定义研究服务 |
| TR-27 | TS-PAIR — PT-COMP | INSTANCE | PROVED | PROVED |  | 配对定理是一般组合定理的实例 |
| TR-28 | TS-RESP — TS-PAIR | DEPENDS | PROVED | PROVED |  | 两个方向 |
| TR-29 | TS-H2 — TS-PAIR | OVERLAP | ARGUED | ARGUED |  | 跨协议配对 |
| TR-30 | TS-BROWSER — TS-PAIR | OVERLAP | ARGUED | ARGUED |  | 客户端侧配对 |
| TR-31 | TS-TIME — TS-DEV | DEPENDS | ARGUED | ARGUED |  | 连接状态的偏差复用正文分帧的偏差 |
| TR-32 | EM-IV — SM-IMPL | DEPENDS | ARGUED | ARGUED |  | 实现符合性 |
| TR-33 | TS-ES — PT-INV | DEPENDS | ARGUED | NOT_APPLICABLE |  | ES 的不变式由 INV 框架统一归纳 |
| TR-34 | TS-SD — TS-T1 | INCLUSION | PROVED | PROVED |  | 信息序：D1 上 SD 载体是 T1 观察的函数（TD-Σ-II-A 新增） |

三点观察：

- 关系图以 TS-RFC 与 TS-SD 为两个中心（TR-01 至 TR-08、TR-09 至 TR-16）。很多资产以 DEPENDS 或 INSTANCE 连到它们，这是已有的证明复用，不是 TD-Σ 的贡献（Σ-P2）。
- 分离关系（TR-10、TR-15、TR-23）与不可比关系（TR-21）是已证的异构：同一载体上的不同问题需要不同信息。它们支持 Σ-P3，不同任务可以保留不同的公共抽象。TR-22 是 NOT_COMPARABLE（同 jdc-contract/1.2）：T₁ 与 T₂ 在不同层次，没有共同的比较层次；缺少比较层次不是数学上的不可归约性。
- 两项 UNDETERMINED（TR-24、TR-25）与两项 D1 上的重叠（TR-17、TR-18）是 TD-Σ-III、TD-Σ-IV 的直接对象。TR-17 只按单向迁移研究：Guaranteed_α(W,R) ∧ Sys(W,R,e) ∧ Legal(e) ⇒ SDsafe(sd_hop e)，不称 TD-α 与 SD 等价。

## 9. 非循环性与退化风险（TDS09）

| 编号 | 风险 | 内容 | 状态 |
|---|---|---|---|
| DG-01 | 答案编码 | 按公开类别写出的配置把结束位置与判定直接写入对象，表示由构造得到 | OBSERVED |
| DG-02 | 标签依赖 | 为某个历史类别加入的定义（偏差词汇、时机排程、浏览器模型）被当作独立的语义标签 | OBSERVED |
| DG-03 | 证据泄漏 | 同源事实（G-SAME）作为解释前提，又作为待解释结论的依据 | OBSERVED |
| DG-04 | 以适用关系选答案 | 若 Applicable 或 Select 按案例的已知答案选择子理论，理论族就成了答案索引 | PREVENTIVE |
| DG-05 | 不交并的空洞信用 | 把已有理论包装成不交并，嵌入与保持平凡成立，却记作统一的贡献 | PREVENTIVE |
| DG-06 | 空真 | W 或 R 为空时 TD-α 的保证空真成立；有限族的不完整只在合成读方上证明 | OBSERVED |
| DG-07 | 固定实例升格为一般结论 | 固定模型见证被读作一般性解释 | OBSERVED |
| DG-08 | 谓词名的字面含义 | 把谓词名的自然语言含义当作已证性质（Hidden 被读成输出中不可见） | OBSERVED |
| DG-09 | 覆盖的含义漂移 | kettle-mapping 的「十类都有覆盖」被读作历史解释能力 | OBSERVED |

OBSERVED 是在已有记录中出现过的退化，PREVENTIVE 是 TD-Σ-II 引入适用关系与不交并后可能出现的退化。每项的观察记录与应对见 `charter.json`。检查脚本对 Σ-P1 做一项机械检查：除历史对应登记外，登记、模板与本报告都不出现案例标识。

## 10. 交给 TD-Σ-II 的研究对象与义务（TDS10）

状态列在 TD-Σ-II-A 更新，关闭或推进的依据见 `obligations.json` 的 `resolution` 与 [td-sigma-ii-a-v1.md](td-sigma-ii-a-v1.md)。

| 编号 | 问题 | 阶段 | 负责 | 内容 | 依赖 | 状态 |
|---|---|---|---|---|---|---|
| SO-01 | Σ-RQ2 | TD-Σ-II | TD-Σ | 把局部理论记录 T_i = (D_i, P_i, O_i, α_i, Q_i, E_i) 写成 Rocq 中的类型，允许字段不适用；先只登记已审计的完整局部理论 | — | PARTIAL |
| SO-02 | Σ-RQ2 | TD-Σ-II | TD-Σ | 为每个完整局部理论给出适用关系 Applicable ⊆ D × I 的判定方式与识别成本；不使用 Select : D → I | SO-01 | PARTIAL |
| SO-03 | Σ-RQ3 | TD-Σ-III | TD-Σ | 在 D1 上证明 TD-α v1.0 正式保证到执行性质的单向条件桥接：Guaranteed_α(W,R) ∧ Sys(W,R,e) ∧ Legal(e) ⇒ SDsafe(sd_hop e)，经 decideAlpha_sound、guarR_sound 与 cross_sd；须先核对 TD-α 的系统执行与 JDDomain.Legal 的对应。不登记为等价 | SO-01 | PROVED |
| SO-04 | Σ-RQ4 | TD-Σ-IV | TD-Σ | 判断 TD-α 的保证是否 Refine.compose 或 CompRefine.hop_safe 的实例；若是，登记为证明复用 | — | OPEN |
| SO-05 | Σ-RQ4 | TD-Σ-IV | TD-Σ | 研究 IL 的持久语言与 TD-α 的报文语言是否共享前缀码结构，能否由一个定理同时给出 | — | OPEN |
| SO-06 | Σ-RQ1 | TD-Σ-II | TD-Σ | TS-DEV、TS-TIME、TS-BROWSER 的语义标签部分依赖历史类别：从 RFC 的选择集合或规范之外的改写空间重新说明每个偏差的依据，说明不了的登记为历史分类 | — | OPEN |
| SO-07 | Σ-RQ1 | EXTERNAL | EB | 推导定理中的固定字节与来源例子逐字比对（EVAL 为 not_checked）；TD-Σ 不做，不读封存材料 | — | OPEN |
| SO-08 | Σ-RQ1 | EXTERNAL | EB | 为推导前提补充覆盖目标实例的独立依据（H4） | — | OPEN |
| SO-09 | Σ-RQ1 | TD-Σ-V | JDC | 冻结后的 TD-Σ 候选在独立材料上评价（H5）；按 jdc-contract/1.2 的 ET-VERDICT 与 ET-EXPLAIN 分别报告 | SO-01 | OPEN |
| SO-10 | Σ-RQ2 | TD-Σ-II | TD-Σ | Kettle 十类之外的七个主分母现象：只有请求行注入一项有条件推导（配对模型），路径、内容格式与绝对形式目标没有完整局部理论适用（Applicable 为空），缓存只有语义模块；逐项决定是研究范围之外，还是需要新的局部理论 | SO-02 | OPEN |
| SO-11 | Σ-RQ2 | TD-Σ-II | TD-Σ | Σ-P2：不交并的自然嵌入与局部保持之外，TD-Σ-II 须事先写明它争取的贡献（统一接口、结论比较、冲突解释、增加子理论的成本、新的证明复用），并在阶段结束时逐项登记是否达到 | — | PARTIAL |
| SO-12 | Σ-RQ4 | TD-Σ-IV | TD-Σ | Σ-P3：分别研究 P_guarantee、P_verdict、P_explanation；已知执行记录不区分拒绝与关闭（same_record），关系表能答来源而联合观察不能（joint_no_origin） | — | OPEN |
| SO-13 | Σ-RQ2 | TD-Σ-II | TD-Σ | TS-H2、TS-RESP、TS-BROWSER 在 D1 之外：异构理论族的研究域要么扩展到这些域（须登记识别成本与域外统计），要么把它们登记为 D1 之外的子理论，不计入 D1 的结论 | — | PARTIAL |
| SO-14 | Σ-RQ1 | TD-Σ-II | TD-Σ | TD-β 暂停：决定是否作为解释任务的子理论进入理论族（它有来源信息，没有证明复用） | — | PARTIAL |
| SO-15 | Σ-RQ1 | TD-Σ-II | TD-Σ | TS-SD 的分类（EVAL L1）直接使用谓词名，评价独立性为 NO：作为子理论登记时须把 SDControls 的构造对象排除在解释证据之外（X-ENCODED） | — | OPEN |
| SO-16 | Σ-RQ3 | EXTERNAL | LR | LR-III-B 为异构理论族提供数学工具的适用条件：不交并（组织）、积与降积（同一对象上多项性质的联合与关联）、商（公共抽象）分别承担不同职责；只保存各子理论的最终判断可能丢失联合评价需要的关联信息。TD-Σ-II 选择结构前读入这些结论；LR-III-A 尚未合入，本轮不登记其定理 | SO-11 | TOOLS_DELIVERED |
| SO-17 | Σ-RQ2 | TD-Σ-II | TD-Σ | 互补覆盖：把理论族扩到子理论的确定回答区域互不包含的地方（D1 之外的 TS-H2、TS-RESP、TS-BROWSER，或 D1 上的部分理论），检验联合回答区域是否严格大于每个子理论；工具为 LR 的逐对象覆盖判定（待合入） | SO-02, SO-13, SO-16 | OPEN |
| SO-19 | Σ-RQ3 | TD-Σ-III | TD-Σ | TD-α 桥接的逆命题：系统 (W, R) 的每条执行都合法、SD 安全且没有 Q-END，是否推出 GuarR(L_α, W, R)。量词在系统的全部执行上，与单条执行上的 sd_verdict_not_end 不同 | SO-03 | OPEN |
| SO-18 | Σ-RQ4 | TD-Σ-II | TD-Σ | 在 D1 上加入不能由 T1 的判定回答的任务（机制解释、可续算、组合、位置无关的表示），检验 TS-TDB 与 SM-TDCTX 在判定之外是否提供不可替代的信息；D1 原型在 {Q-CROSS, Q-END, 来源} 上已归约到 T1 | SO-12 | OPEN |
| SO-20 | Σ-RQ4 | TD-Σ-III | TD-Σ | Σ-D 信息互补：在 TD-Σ v0.1 的成员之间，判断是否存在某个问题，其答案需要两个成员的信息联合才能确定、而任何一个成员单独不能确定；先固定问题族与「信息」的定义，不预设结论 | SO-17 | OPEN |
| SO-21 | Σ-RQ4 | TD-Σ-III | TD-Σ | 最小观察：对 TD-Σ v0.1 的成员或其子族，研究给定问题族的最粗充分观察是否存在、是否唯一；v0.1 不主张任何最小性 | SO-20 | OPEN |
| SO-22 | Σ-RQ3 | TD-Σ-III | TD-Σ | 跨成员组合：TD-Σ v0.1 只定义同一成员内的系统与安全谓词，跨类型组合（例如浏览器前端接配对后端、HTTP/2 翻译接 RFC 后端）未定义；已有的对应只有 TSCand.dev_is_pair、TSCand.brw_of_pair、TSCand.sd_t1、TSCand.tdb_t1、TSCand.tda_t1。逐项决定是否需要组合以及组合的语义 | SO-01 | OPEN |

建议 TD-Σ-II 的起点：

1. 只把 17 项完整局部理论作为子理论候选；语义模块作为组成部分，证明工具与证据材料不进入理论族（SO-01）。
2. 先在 D1 上研究：六项资产重叠，已有等价、包含、分离与不可比四种关系，最容易检验不交并之外的贡献（SO-03、SO-11）。
3. 适用关系 Applicable 的判定只用协议事实或组件结构，并登记识别成本（SO-02、DG-04）。
4. 结构选择前读入 LR-III-B 关于不交并、积与降积、商的适用条件（SO-16）。只保存各子理论最终判断的组织方式可能丢失联合评价需要的关联信息，这一点在选择不交并之外的结构时要先确认。

## 11. 限制

- 现象到历史类别的归入是一人按标题判断，没有第二人核对；它只影响第 4 节的统计，不影响任何理论登记。
- 资产的合并（哪些模块算同一项理论）是本轮的判断，登记了理由但没有形式标准。
- 理论关系中有 6 项只是论证（ARGUED），没有机器检查（TD-Σ-II-A 证明了 TR-17、TR-18，新增 TR-34）。
- 证据层次全部来自已有记录：本轮没有新做评价，也没有读取 EB 封存材料，因此 H4、H5 的 OPEN 是「没有记录」，不是「已被否定」。
- 本轮没有使用尚未合入 main 的研究成果。

## 12. 交叉评审整改（TDS-F01–F05）

- **TDS-F01**：第 0 节改为「全部资产中 H4、H5 没有 ESTABLISHED 项；适用这两层的资产全部为 OPEN」，并写明 `independent_evaluations` 为空的含义（`independent_evaluations_note`）。
- **TDS-F02**：TR-22 改为 NOT_COMPARABLE，关系类型的含义与 jdc-contract/1.2 一致（`kind_definitions`）；第 0、8 节不再把它算作不可消除的异构。
- **TDS-F03**：TR-17 与 SO-03 改用 TD-α v1.0 的正式保证链（`TDAlphaEntry.decideAlpha_sound`、`TDAlphaReach.guarR_sound`、`JDCarrier.cross_sd`），登记为单向条件迁移，状态 OPEN，等待桥接定理。
- **TDS-F04**：H5 为 ESTABLISHED 或 PARTIAL 时必须指明一项独立评价登记，并与对象、版本、任务逐项相符；LV-3、LV-4 同时检查理论资产与历史类别；评价登记本身的字段、任务与记录也要检查。增加了无关评价、空评价、只有 Rocq 引用、版本不符与任务不符的回归测试。
- **TDS-F05**：原先检查脚本中误标为 LV-2 的条件，现在登记为章程中的新规则 LV-7：它是必要前提，不是推断，只适用于完整局部理论与语义模块。LV-2 只检查不出现评分。

## 13. 检查

```
make check-td-sigma
python3 scripts/test_check_td_sigma.py
```

检查只覆盖登记的一致性与引用完整性：字段、编号唯一、引用存在（Rocq 定义或仓库文件）、规则 LV-2 至 LV-7（LV-1 是读法规则）、H5 与独立评价登记的对象、版本与任务的对应、关系与义务的交叉引用、历史类别对主分母的划分与计数、案例标识的位置、没有评分字段，以及本报告提到全部编号。
