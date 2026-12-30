# EV-VI：最终评价与 EV v1.0 闭合（Final Assessment）

本报告是独立评价分支 EV 的最后一个阶段（EV51–EV60），同时完成 EV-F09、EV-F10、EV-F11；第 9 节是 EV-FINAL 的冻结前勘误（EV-F12–EV-F14），第 7 节的汇总块已反映勘误后的状态。协议见 [ev-protocol-v6.md](ev-protocol-v6.md)，它在任何 EV-VI 结果之前单独提交并推送（5cd246f）。证据文件在 `evidence/ev/`：主张与定理的逐条核对是 `statements-6.json`，修正后的对照评价是 `comparison-2.json`（取代 `comparison.json`），范围、复核、否定分类、效度、可复现材料、对外主张与闭合是 `final-6.json`，评价轮次是 `results.json` 的 `EV-VI-r6`。

**这是最终自评，不是独立评价。** 协议、核对、评分与总结都由同一代理完成；EV-F09、EV-F10、EV-F11 来自研究负责人的复核。本轮没有新增 Rocq 定理：缺少证明的评价主张被降级或保留 UNKNOWN。新增的定理登记（`DAExternal.overread_only` 等四条）只是给已有的 Rocq 定理补登范围。

简短回答：

- **最初问题的回答。**
  - fv-http 能部分解释历史现象，样本有限（FQ1 `PARTLY`）。
  - 它能部分验证已发布防御，给出的是模型中的条件充分性（FQ2 `PARTLY`）。
  - 是否提供原创理论尚不能确定：有一项 N3 候选（CT-12.3），没有独立确认（FQ3 `UNKNOWN`）。
  - 它能为真实软件的部分函数与模型层组合提供机器检查保证，端到端链条没有闭合（FQ4 `PARTLY`）。
  - 在本评价的问题上，它增加了文献与工程材料没有给出的知识：数学分解、条件保证、对保证本身的审计（FQ5 `YES`，范围限于 8 个非抽样问题）。
- **EV52 发现 18 处陈述问题。** 82 个对象（55 条定理登记、14 项贡献、13 条主张）中，8 处与形式陈述不符，10 处不精确。其中包括研究负责人指出的三处，也包括核对中新发现的问题，例如 `stream_comparable` 被写成「互为前缀」。每一处都以 `rev` 或 `supersedes` 登记了更正，旧条目保持冻结。
- **去掉表达形式偏差后，结论下降。**
  - v5 的 B2 回答按新尺度重评：Q01、Q02、Q07 的语义精确性从 2 降到 1，Q08 降到 0。
  - B0、B1 如实说明材料不足的回答上调。
  - Q08 的增量改为 `UNKNOWN`，修正后的分布是：候选理论 1、解释 2、条件保证 2、否定 1、无增量 1、无法判定 1。
  - v5 的「7/8 有增量」不再成立。
- **创新等级只降不升。** CT-13 由 N2 降为 N1，其余保持；没有 N4。
- **三条主张仍然不能对外表述。** 已经确认了原创理论突破（UNKNOWN）；已经完整验证了真实 nginx 程序（REFUTED）；已经获得此前未知且独立确认的现实安全发现（UNKNOWN）。
- **EV v1.0 闭合。** 数据与协议保持冻结，新的审阅或证据以新协议版本与新轮次登记。

## 1. 最终评价范围（EV51）

范围登记在 `final-6.json` 的 `scope`：协议 v1–v6 的哈希（与 `freeze.json` 一致）、EV-I-r1 至 EV-V-r5 五个已冻结轮次、20 个数据文件、版本（fv-http 基准提交、Rocq 9.3、Rocq 9.1.1 + VST 2.17 + CompCert 3.18、nginx 1.31.10、nginx-tests、llhttp、lean-http1）与研究问题 RQ1–RQ51 的来源协议。检查器核对协议哈希与轮次集合（规则 28）。

**VST 的 CI 记录。** 评价时 main e566872 上的 nginx-vst 尚未完成，d3a25c8 上的运行在合并前被取消；最后一次成功记录仍是 0a91624（run 50602386867）。EV-VI 不依赖新的 VST 运行，对 nginx 函数级证明的评价沿用 EV-IV、EV-V 的 Supported。

## 2. 主张与定理逐条核对（EV52、EV-F09、EV-F10）

方法：脚本从 `theories/` 与 `implementations/` 抽取每条登记定理的 Rocq 陈述，逐条与 `theorems.json` 的量词、前提、结论对照；贡献与主张对照所引定理。核对对象是全部有效定理登记、全部有效贡献与 EV-V 的全部主张（另加 CLM-45）。

研究负责人指出的三处：

- **`ILCode.rel_char`（EV-F10）。** `NonEmpty L := ∀w, L w → enc w ≠ []`，意思是每个合法码字的编码非空，不是 L ≠ ∅。登记、CT-09、CLM-60 与 Q07 的 B2 回答都把它写成「非空」或「写出语言非空」。更正为 `ILCode.rel_char@2`、CT-09.2、CLM-68，Q07 采用研究负责人给出的表述，并保留「不证明可计算解码器存在」。
- **`IPLinearBridge.ri_linear`（EV-F10）。** 定理登记本身正确列出两个列表长度前提，但 CT-07、CLM-55 与 Q02 的 B2 回答省略了它们。更正为 CT-07.2、CLM-67。
- **Q08 的过度解释（EV-F09）。** `Hidden W M` 的定义是「存在一条读出消息，它的起点不等于任何写出起点」，不涉及网关输出的观察函数；`bv_iff_readings` 需要排中律与 WellAnchored；`hidden_only` 是一个实例；「可以单独出现」不等于在所有历史中互斥。核对还发现 DAExternal 中另有 `overread_only`、`dupread_only`、`readings_overlap`（三种读法在同一历史中同时成立）与 `hidden_overread_at`（只对同一条读出消息，Hidden 与 Overread 互斥），此前没有登记。补登四条范围，CT-03 更正为 CT-03.2（补上排中律，删去「相互独立」），CLM-61 由 CLM-69 取代（Q08 增量 UNKNOWN）。

核对中新发现的：

- **`Stream.stream_comparable` 被写成「互为前缀」。** `comparable l1 l2 := list_prefix l1 l2 ∨ list_prefix l2 l1`，是「其中一个是另一个的前缀」。「互为前缀」字面上是两个方向都成立，比定理强。这一措辞出现在定理登记、CT-12.2、CLM-45 与 EV-IV 报告中，也出现在主线文档 `docs/theorems.md`、[`docs/profile-design.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-design.md)、`docs/composition.md` 中。EV 数据中的更正是 `Stream.stream_comparable@2`、CT-12.3、CLM-71；主线文档在本 PR 中改为「可比」。
- **「非空」的同类歧义也出现在主线入口文档中。** README、`docs/architecture.md`、`docs/theorems.md` 与 `docs/interoperability-language-summary.md` 写的是「非空、观察一致的前缀码」。`docs/il-v2.md` 把 `NonEmpty` 定义为「没有空码字」，但入口文档没有说明。本 PR 改为「码字非空（没有空码字）」。
- **其余不精确之处。**
  - `ImplRaw.impl_raw_secure` 的结论以「等等」结尾，更正为 `@2`，写出全部六个合取项。
  - `ILCode.layer_witnesses` 中的「非空」同样指 NonEmpty，更正为 `@2`。
  - `LlhttpReq.node_req_agree` 漏写 CONNECT 情形，CT-01 漏写 InRange，CT-06 只写了 Boundary 的一半。这三处只会使陈述变弱，不登记新版本，影响说明写在核对行中。
  - CLM-62 的增量分布依赖 Q08，由 CLM-70 取代。

更正以 `rev` 或 `supersedes` 登记，被取代的条目保持冻结。检查器要求 `MISSTATED` 必须有取代旧条目的更正（规则 29）。

## 3. 创新等级复核（EV53）

- 等级只能保持或降低：本轮没有新的检索或外部审阅。
- **CT-13（`Refine.compose`）由 N2 降为 N1。** 定理是「写出属于合同、后端在合同上忠实」推出前缀性质，数学结构是标准的精化组合；EverParse 与 T-Reqs 只是背景，不是被它统一的两个已知结论。
- **CT-12.3 保持 N3。** 它只针对两点：任意字节上跨选项组合的共同接受边界一致，以及请求流可比。检索范围与优先性限制原样保留：只用了网页搜索与 lean-http1 源码核查，没有学术数据库与引文追踪；没有独立确认。
- 没有 N4。
- 贡献条目本身（`contributions.json`）没有改写。EV-VI 之后，等级以 `final-6.json` 的 `novelty_review` 为准。

## 4. 对照评价的修正（EV54、EV55、EV-F11）

v5 的精确度按「自然语言 1、形式化 2」打分，所以 B2 在每个维度上都得 2，强度与精确度又被要求在组间单调。这奖励的是表达形式，不是正确性。v6 的做法：

- 表达形式（NL、MATH、MACHINE）、语义精确性、证据充分性、事实正确性与支持强度分开登记，不合计，也不要求单调。
- v5 的回答文本不作修改，按新尺度重评，记在 `v5_rescored` 中；变化登记在 `rescoring`。
- B2 的关键术语登记形式依据（`terms`）。依据为空，或者全称读法只有见证支持时，该问题的增量必须是 `UNKNOWN`（规则 30）。

分维矩阵与增量见下面的汇总块。几点说明：

- **Q01、Q02、Q07 的 B2：** v6 的回答已按 EV52 更正，所以各维为 2；v5 回答原文的重评低于 2。
- **Q08 的 B2：**
  - 能回答的部分是三种读法的穷尽分解与它们的共现。
  - 不能回答的部分是可观察性：没有观察语义，术语「从网关输出中可观察」没有依据。
  - 所以语义精确性为 1，强度降为 `STATED`（与 B1 相同），增量为 `UNKNOWN`。
  - B2 在这一问题上的语义精确性低于 B1。
- **B0、B1 的语义精确性：** 如实说明材料不足的回答，在新尺度下是精确的，所以上调。增量的大小由强度与「新增知识」一栏表示，不由精确度表示。
- **知识增量：** 每个问题用一句话陈述 B2 相对 B1 新增的知识，不打分。

## 5. 否定性结果、效度与可复现材料（EV56–EV58）

- **否定性结果。** 共 56 条，分三类：
  - 主张被否定 33 条：REFUTED 结果、两份对照文件的否定登记与 EV52 的 MISSTATED 行；
  - 证据不足 18 条：UNKNOWN 结果与 UNKNOWN 增量；
  - 超出模型范围 5 条：OUT_OF_SCOPE 结果。

  检查器要求全覆盖，并要求类别与来源一致（规则 33）。
- **效度。** 七条，覆盖内部效度、外部效度、构念效度与评价者偏差，每条写明剩余风险（汇总块）。最主要的剩余风险是：评价者与标注者都不独立，所以 EV 只能称为最终自评。
- **可复现。** `final-6.json` 的 `reproducibility` 列出：
  - 固定版本与 7 条检查命令；
  - 覆盖 `evidence/ev/` 全部 20 个文件的证据索引；
  - 独立审阅材料：要读的 8 个文件与 5 个审阅问题；
  - 审阅意见的登记方式：作为 `external_review` 或 `third_party_confirmation` 来源，在新轮次中引用。

  外部审阅状态是 `NOT_PERFORMED`。

## 6. 对外主张清单与闭合（EV59、EV60）

汇总块列出 13 条，分三类：

- **`PUBLIC`，4 条：** 请求完整性的分解、持久读取的充要条件、三种读法的穷尽分解，以及保证可以逐层审计。
- **`CONDITIONAL`，4 条：** Pingora 规则的条件充分性、CT-12.3、nginx 函数级 VST 证明、nginx 模型层组合定理。每条都列出条件。
- **`NOT_YET`，5 条：** 研究负责人要求克制的三条，另加部署安全与输出可观察性。

`PUBLIC` 与 `CONDITIONAL` 的文本不得出现「原创理论突破」「完整验证」「独立确认」「独立专家验证」「首次」（规则 35）。

未解决的义务与重新开启的条件登记在 `final-6.json` 的 `closure`（EV-FINAL 由 `final-7.json` 取代，重开条件见第 9 节）：

- **义务：**
  - O9 模型覆盖；
  - VST 证明到桥接层的内核级连接；
  - 调用方循环的证明与 41 个被调合同；
  - 配置与部署；
  - 观察语义；
  - CT-12.3 的系统检索与外部审阅；
  - 评价本身的独立复核。
- **重新开启：**
  - 收到第三方审阅或确认；
  - 有新的定理解除上述义务；
  - 发现 CT-12.3 的先例；
  - 被评价版本或工具链改变；
  - 在冻结数据中发现错误。

## 7. 汇总

<!-- ev6-summary:begin -->
由 `scripts/check-ev.py --write-summary` 生成，CI 检查一致。各维度分开列出，不合计（协议 v6 第 5 节）。

**EV52 主张与定理逐条核对**

| 对象 | ACCURATE | IMPRECISE | MISSTATED |
| --- | --- | --- | --- |
| 定理登记 | 49 | 3 | 3 |
| 贡献 | 8 | 4 | 2 |
| 主张 | 6 | 3 | 4 |

| 行 | 对象 | 判定 | 问题 | 更正 |
| --- | --- | --- | --- | --- |
| ST-002 | `Stream.stream_comparable` | `MISSTATED` | 登记写「互为前缀」。comparable l1 l2 定义为 list_prefix l1 l2 ∨ list_prefix l2 l1，是「其中一个是另一个的前缀」；「互为前缀」字面上是两个方向都成立（即相等），比定理更强。 | Stream.stream_comparable@2 |
| ST-019 | `LlhttpReq.node_req_agree` | `IMPRECISE` | 「除升级提前退出外」没有写出 CONNECT 的情形：定理的条件是 e ≠ MUpgrade ∨ m = CONNECT。 | 不登记新版本：登记的结论比定理弱（少说了 CONNECT 情形），没有主张因此过强；不登记新版本。 |
| ST-039 | `ILCode.rel_char` | `MISSTATED` | 登记把 NonEmpty L 写成「L 非空」。NonEmpty L 的定义是 ∀w, L w → enc w ≠ []（每个合法码字的编码非空），不是 L ≠ ∅（EV-F10）。 | ILCode.rel_char@2 |
| ST-041 | `ILCode.layer_witnesses` | `IMPRECISE` | 「连一致与非空都不给出」中的「非空」同样指码字编码非空（NonEmpty），不是语言非空。 | ILCode.layer_witnesses@2 |
| ST-048 | `ImplRaw.impl_raw_secure` | `IMPRECISE` | 结论以「等等」结尾，省略了读取位置、NgxPolicy、FromWire 与 Tiles 四个合取项。 | ImplRaw.impl_raw_secure@2 |
| ST-056 | `CT-01` | `IMPRECISE` | 「良构 HTTP/1.1 配置」对应 UWF 与 DWF，没有写出第三个前提 InRange（消息落在范围内）。 | 不登记新版本：CT-01 的创新等级为 NA，EV-VI 的对外主张不使用它；定理登记（SDConsolidate.h1_msg_boundary）已列出 InRange。 |
| ST-061 | `CT-06` | `IMPRECISE` | 边界部分（Boundary）是「每个最终提交有唯一来源，且源与终的内容都存在」，陈述只写了前一半；定理在节内固定的跳与映射上陈述。 | 不登记新版本：省略的合取项只会使陈述更弱；Q02 的 v6 回答写出了完整的 Boundary。不登记新版本。 |
| ST-062 | `CT-07` | `IMPRECISE` | 只写了 WellAnchored，没有写 ri_linear 的两个列表长度前提（length X = length (hr H0)、length Y = length (hr Hn)）（EV-F10）。 | CT-07.2 |
| ST-064 | `CT-09` | `MISSTATED` | 「非空、一致的前缀码」把 NonEmpty（每个码字编码非空）读成写出语言非空（EV-F10）。 | CT-09.2 |
| ST-069 | `CT-12.2` | `IMPRECISE` | 「互为前缀」应为「可比（一个是另一个的前缀）」，见 Stream.stream_comparable 的登记更正。 | CT-12.3 |
| ST-070 | `CLM-45` | `IMPRECISE` | 「互为前缀」应为「可比」。 | CLM-71 |
| ST-072 | `CLM-55` | `IMPRECISE` | 「它和单射授权的等价」省略了 ri_linear 的 WellAnchored 与两个列表长度前提。 | CLM-67 |
| ST-075 | `CLM-58` | `MISSTATED` | 「完整推出」与 EV-IV、EV-V 的审计不符：VST 证明只经共享源文件连接，调用方循环人工核对。 | 已被 RES-60 否定 |
| ST-076 | `CLM-59` | `MISSTATED` | 三组都没有部署证据。 | 已被 RES-61 否定 |
| ST-077 | `CLM-60` | `MISSTATED` | 「写出语言是非空」误读了 NonEmpty；也没有保留「不证明可计算解码器存在」的限制（EV-F10）。 | CLM-68 |
| ST-078 | `CLM-61` | `MISSTATED` | 「只有一种在输出中隐藏」把谓词名 Hidden 的字面含义当成了已证明的性质。Hidden 是读出起点不对应任何写出起点，不涉及网关输出的观察函数；hidden_only 只是一个实例（EV-F09）。 | CLM-69 |
| ST-079 | `CLM-62` | `IMPRECISE` | 分布依赖 Q08 的 EXPLANATORY 判定，而该判定在 EV-VI 改为 UNKNOWN。 | CLM-70 |
| ST7-001 | `ImplSecure.impl_no_smuggle` | `MISSTATED` | EV-F12：登记把 k_fwd 写成「nginx 第 i 次转发」。ImplConn.kst 的 k_fwd 是客户端写出的请求，nginx 转发的是 n_fq；结论是后端第 i 个请求与客户端第 i 次写出满足 R_chain。EV-VI 的 ST-044 误判为 ACCURATE。 | ImplSecure.impl_no_smuggle@2 |
| ST7-002 | `CT-03` | `MISSTATED` | (1) 省略排中律前提（bv_iff_readings、core_readings 都以 LEM 为前提）；(2) 「三种读法可以单独出现」只登记了 hidden_only 一个见证；(3) novelty_basis 写「相互独立」，而 readings_overlap 表明三种读法可以在同一历史中同时出现，只在同一条读出消息上 Hidden 与 Overread 互斥（EV-F09）。 EV-F13：EV-VI 的更正 CT-03.2 仍把 DupRead 写成「两次读同一写出」；定义是两个不同位置的读出具有相同起点，不要求起点对应写出。 | CT-03.3 |

**EV53 创新等级复核**

| 贡献 | EV-V | EV-VI | 理由 |
| --- | --- | --- | --- |
| CT-01 | NA | NA | 没有新的外部证据或检索；EV52 核对陈述一致（或只有不影响等级的措辞问题），等级保持。 |
| CT-02 | N1 | N1 | 没有新的外部证据或检索；EV52 核对陈述一致（或只有不影响等级的措辞问题），等级保持。 |
| CT-04 | NA | NA | 没有新的外部证据或检索；EV52 核对陈述一致（或只有不影响等级的措辞问题），等级保持。 |
| CT-05 | N0 | N0 | 没有新的外部证据或检索；EV52 核对陈述一致（或只有不影响等级的措辞问题），等级保持。 |
| CT-06 | N2 | N2 | 没有新的外部证据或检索；EV52 核对陈述一致（或只有不影响等级的措辞问题），等级保持。 |
| CT-08 | N1 | N1 | 没有新的外部证据或检索；EV52 核对陈述一致（或只有不影响等级的措辞问题），等级保持。 |
| CT-10 | N1 | N1 | 没有新的外部证据或检索；EV52 核对陈述一致（或只有不影响等级的措辞问题），等级保持。 |
| CT-11 | N2 | N2 | 没有新的外部证据或检索；EV52 核对陈述一致（或只有不影响等级的措辞问题），等级保持。 |
| CT-13 | N2 | N1 | 复核：Refine.compose 是「前端写出属于合同、后端在合同上忠实」推出前缀性质的组合定理，数学结构是标准的精化组合；EverParse 与 T-Reqs 只提供背景，不是被统一的两个结论。降为 N1（已有自然语言原则的机器检查）。 |
| CT-14 | N2 | N2 | 没有新的外部证据或检索；EV52 核对陈述一致（或只有不影响等级的措辞问题），等级保持。 |
| CT-03.3 | N2 | N2 | EV-F13 只更正 DupRead 的措辞（两次不同的读出提交具有相同起点，不要求对应写出），数学内容与等级不变。 |
| CT-07.2 | N2 | N2 | 补上前提后等级不变；核心数学结构（单射对应）不新。 |
| CT-09.2 | N2 | N2 | 更正 NonEmpty 的含义后等级不变：两条已知编码理论结论在持久连接上的交点。 |
| CT-12.3 | N3 | N3 | 只改措辞（互为前缀 → 可比），没有新的检索或外部审阅；N3 只针对两点（任意字节上跨选项组合的共同接受边界一致、请求流可比）。 |

**EV54 分维评分**（语义精确性、证据充分性、事实正确性各取 0–2；括号内是 v5 回答原文按新尺度的重评）

| 问题 | 组 | 形式 | 强度 | 语义精确性 | 证据充分性 | 事实正确性 |
| --- | --- | --- | --- | --- | --- | --- |
| Q01 | B0 | NL | `STATED` | 2（2） | 2（2） | 2（2） |
| Q01 | B1 | NL | `TESTED` | 2（2） | 2（2） | 2（2） |
| Q01 | B2 | MACHINE | `CONDITIONAL_PROOF` | 2（1） | 2（1） | 2（1） |
| Q02 | B0 | NL | `STATED` | 2（2） | 2（2） | 2（2） |
| Q02 | B1 | NL | `STATED` | 2（2） | 2（2） | 2（2） |
| Q02 | B2 | MACHINE | `CONDITIONAL_PROOF` | 2（1） | 2（2） | 2（2） |
| Q03 | B0 | NL | `STATED` | 2（2） | 2（2） | 2（2） |
| Q03 | B1 | NL | `TESTED` | 2（2） | 2（2） | 2（2） |
| Q03 | B2 | MACHINE | `CONDITIONAL_PROOF` | 2（2） | 2（2） | 2（2） |
| Q04 | B0 | NL | `NONE` | 2（2） | 2（2） | 2（2） |
| Q04 | B1 | NL | `TESTED` | 2（2） | 2（2） | 2（2） |
| Q04 | B2 | MACHINE | `CONDITIONAL_PROOF` | 2（2） | 2（2） | 2（2） |
| Q05 | B0 | NL | `NONE` | 2（2） | 2（2） | 2（2） |
| Q05 | B1 | NL | `TESTED` | 2（2） | 2（2） | 2（2） |
| Q05 | B2 | MACHINE | `CONDITIONAL_PROOF` | 2（2） | 2（2） | 2（2） |
| Q06 | B0 | NL | `NONE` | 2（2） | 2（2） | 2（2） |
| Q06 | B1 | NL | `NONE` | 2（2） | 2（2） | 2（2） |
| Q06 | B2 | NL | `NONE` | 2（2） | 2（2） | 2（2） |
| Q07 | B0 | NL | `STATED` | 2（2） | 2（2） | 2（2） |
| Q07 | B1 | NL | `TESTED` | 2（2） | 2（2） | 2（2） |
| Q07 | B2 | MACHINE | `CONDITIONAL_PROOF` | 2（1） | 2（1） | 2（1） |
| Q08 | B0 | NL | `STATED` | 2（2） | 2（2） | 2（2） |
| Q08 | B1 | NL | `STATED` | 2（2） | 2（2） | 2（2） |
| Q08 | B2 | MACHINE | `STATED` | 1（0） | 1（1） | 2（1） |

**EV55 增量**

| 问题 | 类型 | B2 相对 B1 新增的知识 |
| --- | --- | --- |
| Q01 | `THEORY_CANDIDATE` | 对任意字节输入的两个 RFC 选项组合，共同接受时边界相同，请求流上读出可比；这是关于全部选项组合的条件陈述，B1 只有两个实现的有限输入。 |
| Q02 | `EXPLANATORY` | 请求完整性有一个机器检查的合取分解与带前提的单射授权刻画，结构完整与语义完整之间是严格包含。 |
| Q03 | `CONDITIONAL_ASSURANCE` | Pingora 的复用前排空规则在模型中条件充分，并且有说明条件不可去掉的反例。 |
| Q04 | `CONDITIONAL_ASSURANCE` | 六个请求解析函数的 C 函数体计算模型函数（部分正确性），条件逐条列出。 |
| Q05 | `NEGATIVE` | 处理链的不走私在实现状态机模型上成立，并精确列出它与 C 代码之间未闭合的连接。 |
| Q06 | `NONE` | 没有新增知识：三组都没有部署证据。 |
| Q07 | `EXPLANATORY` | 持久读取可实现的充要条件（码字编码非空、前缀无关、一致），以及唯一可译与有限状态都不够。 |
| Q08 | `UNKNOWN` | 边界违反的三种读法穷尽且可以同时出现；它们与网关输出可观察性的关系没有形式依据。 |

重评下调 5 项：A2-Q01-B2 semantic_precision 2 → 1；A2-Q02-B2 semantic_precision 2 → 1；A2-Q07-B2 semantic_precision 2 → 1；A2-Q08-B2 strength CONDITIONAL_PROOF → STATED；A2-Q08-B2 semantic_precision 2 → 0。

**EV56 否定性结果分类**

| 类别 | 条数 |
| --- | --- |
| 主张被否定（`refuted`） | 36 |
| 证据不足（`insufficient_evidence`） | 18 |
| 超出模型范围（`out_of_model_scope`） | 5 |

**EV57 效度**

| 编号 | 类型 | 威胁 | 剩余风险 |
| --- | --- | --- | --- |
| VAL-01 | internal | 协议、检查器、数据与判定由同一代理编写；检查器在协议提交之后仍有修改（v5 两处，v6 若干处，均在报告中列出）。 | 变异测试只覆盖想到的错误；git 历史由同一方控制。 |
| VAL-02 | internal | 自然语言主张与 Rocq 陈述的核对由脚本抽取、人工比对，没有机器检查两者等价。 | 核对者与被核对文档的作者相同；没有第二位核对者。 |
| VAL-03 | external | 8 个对照问题由研究负责人与 EV 选定，不是抽样；实现层只有 nginx 有组合定理；历史案例只有 Pingora 与 Node.js（llhttp）。 | 没有对其他 HTTP 实现或问题集合的评价。 |
| VAL-04 | external | 文献检索只用网页搜索与少数源码的直接核查，没有学术数据库与引文追踪。 | 优先性仍未确认。 |
| VAL-05 | construct | 「知识增量」「语义精确性」等构念用 0–2 的序数与类型标签表示；v5 的精确度把形式化当成精确。 | 序数评分仍是主观判断，没有评分者间一致性。 |
| VAL-06 | construct | 谓词名的自然语言含义可能被当作已证明的性质（Hidden → 输出中不可见）。 | 术语清单由同一代理列出，可能遗漏。 |
| VAL-07 | evaluator_bias | 评价者参与了被评价项目的工作，倾向于找到增量；EV-V 把 Q08 判为解释性增量、把 B2 的精确度全部打满。 | 评价者与标注者都不独立（independence 均为 no），EV 只能称为最终自评。 |

**EV58** 外部审阅：`NOT_PERFORMED`。证据索引 23 个文件。

**EV59 对外主张清单**

| 编号 | 类别 | 主张 | 依据 | 条件或缺少的证据 |
| --- | --- | --- | --- | --- |
| PC-01 | `PUBLIC` | fv-http 在 Rocq 中证明：请求完整性等价于独占、端到端独占与提交语义完整的合取；提交语义完整恰好分解为边界部分与逐对策略；在写明的 WellAnchored 与列表长度前提下，它等价于单射式授权。 | RES-69、RES-74 |  |
| PC-02 | `PUBLIC` | 在抽象编码与观察模型中，满足持久读取规约的函数关系存在，当且仅当每个合法码字的编码均非空、编码前缀无关，且相同编码对应相同观察结果；这不证明可计算解码器存在。 | RES-70、RES-75 |  |
| PC-03 | `PUBLIC` | 在排中律与 WellAnchored 下，fv-http 模型中的边界违反恰好是三种读法的析取；三种读法可以单独出现，也可以同时出现。 | RES-80 |  |
| PC-04 | `PUBLIC` | fv-http 的保证可以被逐层审计：证明项依赖审计表明 nginx 组合定理经过七条桥接定理，且不引用 VST 或调用方组合定理；因此该定理不是从 C 代码的 VST 证明在同一内核证明中推出的。 | RES-66、RES-67 |  |
| PC-05 | `CONDITIONAL` | Pingora 的「复用前排空，否则不复用」规则在模型中对单连接前缀性质条件充分（expect_timing_safe：后端读出的是发送方写出序列的前缀）。 | RES-23、RES-25、RES-58 | 任何位置都不早答后跳过：∀ j, sa j ≠ SFinalSkip；每条写出满足 c_ok：qw_ok_ctl（控制字段合法），且中止发送只能发生在请求内部（CAbortClose n 要求 n < 请求字节长度）并随后关闭连接；发送方中止后不复用连接（CAbortReuse 不满足 c_ok；反例表明不可去掉）；只是前缀（安全）性质，没有活性保证：后端读出的请求数 k 可以为 0；修复版本本身没有模型，不是版本保证（R3 NONE） |
| PC-06 | `CONDITIONAL` | 任意两个 RFC 选项组合的读法共同接受同一字节输入时边界相同，请求流上的读出可比；在检索范围内这是候选理论贡献（N3）。 | RES-73 | 真实接收方的读法等于某个 RFC profile（O9）；检索只用网页搜索与 lean-http1 源码核查；没有外部审阅，不是已确认的原创结果 |
| PC-07 | `CONDITIONAL` | nginx 1.31.10 的六个请求解析 C 函数有 VST 函数级证明：函数体计算 model/ 中对应的纯函数。 | RES-53、RES-59 | 部分正确性；67 个被调合同中 41 个没有证明；手写结构调整副本只有差分测试；CompCert 配置与部署 ABI 的对应未论证 |
| PC-08 | `CONDITIONAL` | 在满足规定前提的 nginx 实现状态机模型中，后端读到的第 i 个请求与客户端第 i 次写出的请求满足 R_chain 关系。 | RES-81、RES-51 | 模型层结论：与 C 代码只经共享源文件相连；调用方循环人工核对；R3 为 UNKNOWN |
| PC-09 | `NOT_YET` | 已经确认了原创理论突破。 | RES-77、RES-46 | 学术数据库与引文追踪的优先性检索；独立领域专家审阅（N4）。 |
| PC-10 | `NOT_YET` | 已经完整验证了真实 nginx 程序。 | RES-78、RES-60、RES-52 | VST 证明与桥接层的内核级连接、调用方循环的证明、41 个被调合同、配置与部署环境。 |
| PC-11 | `NOT_YET` | 已经获得此前未知且独立确认的现实安全发现。 | RES-79 | 第三方在本项目之外的独立确认；本项目不做复现与未知漏洞搜寻。 |
| PC-12 | `NOT_YET` | 实际部署是安全的。 | RES-61 | 部署层（R4）证据。 |
| PC-13 | `NOT_YET` | fv-http 说明了哪些解析差异能从网关输出中观察到。 | RES-71 | 网关输出的观察语义与相应定理。 |

**EV60 最终问题**

| 问题 | 回答 | 说明 |
| --- | --- | --- |
| FQ1 fv-http 能否解释历史现象？ | `PARTLY` | 部分能：Pingora 与 Node.js（llhttp）的历史案例中，分帧不一致、修复规则与更正公告的差距都得到模型层解释（RES-02、RES-23、RES-27、NEG-05）；历史版本本身没有模型，结论止于规约层，样本只有少数案例。 |
| FQ2 能否验证已发布防御？ | `PARTLY` | 部分能：Pingora 修复规则在模型中条件充分，并写出不可去掉的发送方条件；llhttp 的单项修复充分性 UNKNOWN；没有修复版本的实现层保证。 |
| FQ3 是否提供原创理论？ | `UNKNOWN` | 有一项 N3 候选（CT-12.3），在有限检索范围内未找到先例，没有独立确认；其余贡献是 N0–N2 的形式化与解释性统一。 |
| FQ4 能否为真实软件提供机器检查保证？ | `PARTLY` | 部分函数（nginx 六个请求解析函数，VST，部分正确性，有未证明的被调合同）与模型层的组合定理有机器检查保证；从 C 代码到处理链安全的端到端链条没有闭合（R3 UNKNOWN）。 |
| FQ5 相比传统研究是否增加了知识？ | `YES` | 在本评价的 8 个问题上：数学分解（请求完整性、持久读取的充要条件）、条件保证（Pingora 规则的条件充分性与不可去掉的条件）与对保证本身的审计（证明项依赖、过强结论的纠正）是文献组与工程组材料没有给出的；Q06 没有增量，Q08 无法判定。评价由同一代理完成，不能外推。 |

状态：`CLOSED`，EV v1.0。

**评价轮次 `EV-VI-r6`**

| 结果 | 主张 | 取代 | 符合程度 | 等级 | 创新 |
| --- | --- | --- | --- | --- | --- |
| RES-68 | CLM-66 | CLM-32 | `SUPPORTED` | C | `EXPLANATORY` |
| RES-69 | CLM-67 | CLM-55 | `SUPPORTED` | C | `UNASSESSED` |
| RES-70 | CLM-68 | CLM-60 | `SUPPORTED` | C | `UNASSESSED` |
| RES-71 | CLM-69 | CLM-61 | `SUPPORTED` | C | `UNASSESSED` |
| RES-72 | CLM-70 | CLM-62 | `SUPPORTED` | C | `UNASSESSED` |
| RES-73 | CLM-71 | CLM-45 | `SUPPORTED` | C | `THEORETICAL` |
| RES-74 | CLM-72 | CLM-36 | `SUPPORTED` | I | `EXPLANATORY` |
| RES-75 | CLM-73 | CLM-38 | `SUPPORTED` | C | `EXPLANATORY` |
| RES-76 | CLM-74 | — | `SUPPORTED` | C | `UNASSESSED` |
| RES-77 | CLM-75 | — | `UNKNOWN` | U | `UNASSESSED` |
| RES-78 | CLM-76 | — | `REFUTED` | C | `UNASSESSED` |
| RES-79 | CLM-77 | — | `UNKNOWN` | U | `UNASSESSED` |

**评价轮次 `EV-FINAL-r7`**

| 结果 | 主张 | 取代 | 符合程度 | 等级 | 创新 |
| --- | --- | --- | --- | --- | --- |
| RES-80 | CLM-78 | CLM-66 | `SUPPORTED` | C | `EXPLANATORY` |
| RES-81 | CLM-79 | — | `SUPPORTED` | C | `UNASSESSED` |
<!-- ev6-summary:end -->

## 8. 检查器与协议的先后

协议 v6 与检查器的规则 27–36 在同一个提交中（5cd246f），先于任何 EV-VI 数据推送。写协议时对照数据草稿做过几处补充，都在推送之前，协议文本与检查器一致：

- 已被 REFUTED 结果否定的主张，可以用 `refuted_by` 代替 `correction`；
- 每条回答增加 `v5_rescored`；强度为 NONE 的 B2 回答可以不登记术语；
- 只由定义支持的全称术语，不受「需要 general 定理」的限制；
- `comparison.json` 被取代之后，它的贡献有效性按 v6 更正之前的状态检查（v6 的更正不重开已冻结的 v5 记录）。

数据提交只改了检查器的测试：新增变异测试 37 个，连同同期修复合同统计快照比对时加的 2 个，共 130 个变异测试与 2 个验收测试；测试目录中放入其他脚本的空占位，以便核对 EV58 的命令。

## 9. EV-FINAL：冻结前勘误（EV-F12–EV-F14）

研究负责人验收 EV-VI 时接受了它的结论，并指出三处陈述与证据不对应。EV-FINAL 只更正这三处，不开启 EV-VII，不新增 Rocq 定理，也不重新评分。协议 [ev-protocol-v7.md](ev-protocol-v7.md)（规则 37–40）在任何勘误数据之前单独提交并推送（8f49e1b）。

| 编号 | 原表述 | 更正 | 登记 |
| --- | --- | --- | --- |
| EV-F12 | `impl_no_smuggle`：后端读到的第 i 个请求对应 nginx 的第 i 次转发 | `ImplConn.kst` 的 `k_fwd` 是客户端写出的请求，nginx 转发的是 `n_fq`。更正为：在满足规定前提的 nginx 实现状态机模型中，后端读到的第 i 个请求与客户端第 i 次写出的请求满足 `R_chain` 关系 | `ImplSecure.impl_no_smuggle@2`；ST7-001（修正 ST-044 的 ACCURATE）；CLM-79、RES-81；`comparison-3.json` 中 Q05 的术语；PC-08 |
| EV-F13 | DupRead 是「两次读同一写出」 | `DupRead M` 是 ∃ j ≠ k，`r_anchor (M[j]) = r_anchor (M[k])`：两次不同的读出提交具有相同起点，不要求这个起点对应任何写出。Q08 仍为 `UNKNOWN` | CT-03.3（取代 CT-03.2）、CLM-78（取代 CLM-66）、RES-80；ST7-002（修正 ST-058）；Q08 回答与术语；PC-03 的依据改为 RES-80 |
| EV-F14 | PC-05 只写了发送方不得停发后复用 | 列出 `expect_timing_safe` 的全部前提：`∀ j, sa j ≠ SFinalSkip`；`Forall c_ok ws`，即每条写出满足 `qw_ok_ctl`，中止发送只能发生在请求内部（`CAbortClose n` 要求 n 小于请求字节长度）并随后关闭，`CAbortReuse` 不满足 `c_ok`。结论只是前缀（安全）性质，没有活性保证：读出的请求数可以为 0 | `final-7.json` 的 PC-05 |

修订方式沿用既有冻结机制：

- 定理登记用 `rev` 加 `supersedes`，贡献与主张用新编号加 `supersedes`；
- `statements-7.json` 只登记两行勘误，每行用 `amends` 指向 `statements-6.json` 中同一对象的行；
- `comparison-3.json` 取代 `comparison-2.json`，`final-7.json` 取代 `final-6.json`；
- 被取代的文件与条目保持冻结，只核对哈希。

两处需要说明：

- **CT-03.2 没有自己的核对行。** ST7-002 修正的是 CT-03 的那一行（ST-058），它的更正指向 CT-03.3。检查器沿取代链 CT-03 → CT-03.2 → CT-03.3 接受这一更正。这是写完协议 v7 之后对检查器的补充，没有改协议文本。
- **已冻结的 EV-VI 结果保留原引用。** RES-68 引用 CT-03.2，它属于已冻结的 EV-VI-r6。检查器的「不得依赖已被取代的贡献」只作用于最新一轮；EV-FINAL-r7 的 RES-80 引用 CT-03.3。

`final-7.json` 的其余变化：范围加入 EV-VI-r6 与协议 v7；否定结果覆盖到 EV-VI-r6，并加入两条勘误行与 comparison-3 的两条新否定（共 59 条：主张被否定 36、证据不足 18、超出模型范围 5）；CT-03.3 的等级为 N2，N 分布不变（N0 1、N1 4、N2 6、N3 1、N4 0、NA 2）；增量分布与五个最终回答不变。

**闭合。** EV v1.0 保持 `CLOSED`，不开启 EV-VII。只有出现下列情形之一，才以新协议（v8 起）与新轮次重新开启：

- 获得独立专家审阅；
- 出现影响创新性判定的新文献证据；
- 主线完成新的源码级证明连接；
- 获得新的独立实现证据或部署证据；
- 发现已有评价有实质性错误。

其他分支新增一批定理，不构成重开条件（规则 40）。

检查：`make check-ev` 通过；`scripts/test_check_ev.py` 共 2 个验收测试与 142 个变异测试（新增 12 个针对规则 37–40；原先针对 comparison-2 与 final-6 的 30 个变异测试改为修改取代链末端的 comparison-3 与 final-7，因为规则 37 让 v6 规则作用于最新版本）。
