# EV 研究协议 v5（EV-V：增量研究价值）

本协议在任何 EV-V 结果之前单独提交，提交后按哈希冻结。它不修改 v1–v4，只增加 EV-V 的规则，并完成 EV-F07、EV-F08。v1–v4 中没有被本协议更正的规则继续有效。

## 1. 研究问题与研究类型

核心问题：在相同的外部证据和研究范围下，使用 fv-http 比只使用传统研究材料，究竟增加了哪些可验证的安全知识？

| 编号 | 问题 | 任务 |
| --- | --- | --- |
| RQ32 | 对照的问题、样本、基准方法与成功标准是什么？ | EV41 |
| RQ33 | 只用 RFC、公开论文、厂商声明，能支持哪些结论？ | EV42 |
| RQ34 | 再加上已有源码说明、设计文档与测试记录，能支持哪些结论？ | EV43 |
| RQ35 | 再加上 fv-http 的规约、定理与实现证明，能支持哪些结论？ | EV44 |
| RQ36 | 引入形式化之后，量词、适用范围、前提与结论是否更精确？ | EV45 |
| RQ37 | 是否得到可复用的统一解释或数学分解？ | EV46 |
| RQ38 | 哪些主张获得了更强的可检查保证？ | EV47 |
| RQ39 | 哪些过度主张被纠正，哪些蕴含被否定，哪些结论无法支持？ | EV48 |
| RQ40 | 证明规模、依赖、外部假设与维护成本是多少？ | EV49 |
| RQ41 | fv-http 当前最有价值的贡献是什么？ | EV50 |

**研究类型：基于现有材料的回顾性对照评价。** 三个评价组由同一代理依次作答，没有相互隔离的研究团队。因此本轮不能称为受控实验，也不能推断安全研究人员的实际效率。EV-V 轮次的主张中不得出现「受控实验」「效率提升」「更快发现」这类表述（规则 25）。

## 2. 评价组（EV41–EV44）

三组回答相同的问题，材料逐级嵌套：

| 组 | 可以使用的材料 | `sources.json` 中允许的 `kind` |
| --- | --- | --- |
| B0 文献组 | RFC、论文、厂商公告与提交、漏洞记录、公开的外部形式化成果 | `standard`、`paper`、`preprint`、`lecture_notes`、`tech_report`、`mailing_list`、`code_repository`、`vendor_report`、`vendor_advisory`、`vulnerability_record`、`vendor_commit` |
| B1 工程组 | B0，加上被评价软件的源码与源码说明、设计文档、既有测试记录 | B0 的全部，加上 `source_code`、`engineering_doc`、`test_record` |
| B2 形式化组 | B1，加上 fv-http 的规约、定理与实现证明 | B1 的全部，加上 `internal_doc`；可以引用 `theorems.json` 登记的定理与 `implementation*.json` 的审计条目 |

- B0、B1 的回答不得引用 fv-http 的定理、审计条目或 `internal_doc` 来源；它们引用的事实，其来源的 `kind` 必须在本组允许的范围内。
- B1 的来源只取被评价软件的上游仓库（nginx、nginx-tests、llhttp 等），由 EV 直接核查并固定提交；fv-http 自己的文档不属于 B1。
- 外部形式化成果（例如 lean-http1）属于 B0，因为它是公开的研究材料。

## 3. 问题与回答格式（EV41）

冻结的问题清单（`comparison.json` 的 `questions` 必须正好是这些编号）：

| 编号 | 研究问题 |
| --- | --- |
| Q01 | 两个 RFC 允许的接收方，读法选项不同时，分帧边界是否一致？ |
| Q02 | 请求完整性由哪些部分组成？ |
| Q03 | 已知的历史修复是否足以消除对应的分帧不一致？ |
| Q04 | nginx 1.31.10 的请求解析实现是否正确？ |
| Q05 | nginx 加后端的处理链在实现层面是否不会走私？ |
| Q06 | 实际部署是否安全？ |
| Q07 | 持久连接上的请求复用在什么条件下可行？ |
| Q08 | 接收方之间的解析差异能否从网关的输出中观察到？ |

每组对每个问题给出一条回答，记录：

- `answer`：回答文本，可以是「不能回答」；
- `evidence`：来源、事实、形式引用（只限 B2）与审计条目（只限 B2）；
- `strength`：支持强度（第 4 节）；
- `precision`：四个维度（量词、适用范围、前提、结论）各取 0（隐含或缺失）、1（自然语言明确）、2（形式化）。

## 4. 支持强度与增量类型（EV45–EV48）

支持强度按序：`NONE` < `STATED`（自然语言陈述）< `TESTED`（有限测试或经验记录）< `CONDITIONAL_PROOF`（机器检查，结论依赖列出的前提或对应 ≤ C）< `PROOF`（机器检查且前提已解除）。B0、B1 只有在引用外部形式化成果（`code_repository` 来源的事实）时才能高于 `TESTED`。

材料嵌套，所以同一问题上 B1 的强度与精确度不低于 B0，B2 不低于 B1。

每个问题登记一条增量（`increments`），`type` 取下列之一：

| 类型 | 最低要求 |
| --- | --- |
| `THEORY_CANDIDATE` 候选理论贡献 | 引用一项 N3 贡献（`contributions.json`，未被取代） |
| `EXPLANATORY` 解释性贡献 | 引用一项 N2 或更高的贡献 |
| `ASSURANCE` 保证贡献 | B2 的强度高于 B1 |
| `CONDITIONAL_ASSURANCE` 条件保证 | B2 的强度为 `CONDITIONAL_PROOF` 且高于 B1，并列出未解除的条件 |
| `NEGATIVE` 否定性贡献 | 引用至少一条否定登记（第 5 节） |
| `NONE` 无增量 | B2 的强度与精确度都不高于 B1 |

- 增量必须引用至少一项 B1 回答没有引用的证据（B2 独有的证据）。
- 每一行的 B2 证据集合互不相同（「每一行必须有独立的证据引用」）。
- 允许判定为 `NONE`。

## 5. 否定性贡献与成本（EV48、EV49）

- `negatives`：被纠正的过度主张、不成立的蕴含与无法支持的结论。每条记录原主张的位置、更正内容，以及证据：`REFUTED` 的结果编号，或被 `supersedes` 取代的贡献、定理范围、来源编号。
- `costs`：证明规模、依赖数量、外部假设与维护成本。每条记录度量、数值、方法与提交；无法测量的值写 `UNKNOWN` 并说明原因。

## 6. EV-F07：实现证据一致性

适用于 `remediation.json` 的全部条目，以及 `protocol` 为 `v5` 或更高的实现保证记录（`implementation-2.json` 起）。`implementation.json`（v4）保持冻结，由 `implementation-2.json` 取代。

1. **证据带类型与对象。** R3 各维度的每项证据写成 `{ref, type, object}`。允许的类型：
   - R3a：`model_theorem`；
   - R3b：`source_proof`、`bridge_theorem`、`refinement_theorem`；
   - R3c：`version_record`、`build_record`、`config_record`；
   - R3d：`contract_proof`、`environment_proof`。
2. **一项证据只服务一个维度。** 同一个 `ref` 不得出现在两个维度中；尤其 R3a 的模型定理不能充当 R3b、R3c、R3d 的证据。
3. **评级不得高于底层证据。** 对修复条目：R3a ≤ `impl_evidence.model_satisfies`，R3b ≤ `impl_evidence.source_refinement`，R3c ≤ `version_alignment`（`same` 至多 ESTABLISHED，`bridged` 至多 CONDITIONAL，其他 UNKNOWN），R3d ≤ `impl_evidence.contracts`（缺失即 UNKNOWN）。证据状态对应：Established → ESTABLISHED，Supported → CONDITIONAL，其他 → UNKNOWN。各维度的 `evidence_status` 也不得高于对应的底层状态。
4. **对实现保证记录：** 每个维度不得高于 `r3_part` 为该维度的各层评级的最小值；主路径上有非 `kernel` 边时 R3b 不得 ESTABLISHED；仍有无证明合同或 A 级调用边时 R3d 不得 ESTABLISHED。
5. **ESTABLISHED 的完整性：** R3c 需要版本、构建、配置三类证据齐全；R3d 需要合同与环境两类证据齐全。
6. 相互矛盾的登记（例如 `source_refinement` 为 OpenS 而 R3b 为 ESTABLISHED）必须被拒绝，并有变异测试覆盖。

## 7. EV-F08：证明依赖审计的精度

- `scripts/ev-term-deps.py` 对 `ImplSecure.impl_no_smuggle`、`impl_chain_secure`、`impl_sat` 与七条桥接定理运行 `Print All Dependencies`。它记录每个根定理到达的受监视引理与桥接定理、到达的 `NginxFV` 模块，以及是否到达 VST 或 Clight 的常量。结果登记在 `evidence/ev/term-deps.json`，CI 的 audit 任务逐次核对。
- 在 v5 实现保证记录中，`FvNgxBridge` 内部的 `kernel` 边必须写 `verified_by: "term-deps"`，并给出 `term_root` 与 `term_targets`；检查器核对 `term_targets` 都在该根定理的到达集合中。
- `source_scan` 的结果不得自动提升为 `kernel`：一条边改记 `kernel` 时，必须有上面的证明项证据。
- 依赖分三类登记：内核证明依赖（`kernel`）、跨工具链的共享源码（`shared_source`）、外部人工对应（`manual`）。VST 证明由另一个 Rocq 版本编译，不在桥接层的加载路径上，所以「没有到达 VST 常量」是结构性事实，不是证明的发现。

## 8. 检查规则（新增）

21. `comparison.json`：问题集合等于第 3 节；每个问题恰有 B0、B1、B2 三条回答；材料范围（第 2 节）；强度与精确度的取值与嵌套单调；增量类型的最低要求（第 4 节）；B2 独有证据与逐行证据互异；整文件冻结。
22. `negatives` 的证据必须是 `REFUTED` 的结果或被取代的登记；`costs` 的值是数字或带原因的 `UNKNOWN`。
23. EV-F07 规则（第 6 节）。
24. EV-F08 规则（第 7 节）：`term-deps.json` 整文件冻结；v5 实现记录的内核边与它一致。
25. EV-V 轮次的主张不得含有第 1 节列出的受控实验或效率表述。
26. `docs/ev-v5.md` 的汇总块与数据一致。

## 9. 独立性

本轮的材料独立性取决于各组的来源：B0、B1 的来源都是外部材料，但选题、问题与评分由同一代理完成，所以标注者与评价者都不独立。协议先于结果推送到远端分支，git 历史仍由同一方控制。成功标准不是「B2 优于 B1」，而是每一行的判定都有可追溯的证据，包括判定为无增量。
