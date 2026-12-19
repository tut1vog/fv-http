# 证明与证伪（PF）：第八阶段报告（PF71–PF80）统一与闭合

问题：PF 七个阶段的结论能否连成一条可以独立复核的可信性论证？本阶段先修正 PA-II 审计暴露的三个保证边界（PF-F08、PF-F09、PF-F10），再给出统一安全保证定理与部分保证定理，重算审计报告，逐条回答最初的研究问题，并固定一份五维可信基清单。本阶段之后，PF 分支原则上闭合。

本阶段不改写已有 HTTP 证明，也不修改已有 PF 文件：新增三个通用文件，`AssureAudit.v` 只在末尾追加。PA-II 中被引用的名字与定理陈述全部不变。

| 文件 | 内容 |
| --- | --- |
| `theories/PFEvidence.v` | PF71–PF74：证据状态、精化强度、非空状态、整合后的报告（通用，只依赖 PF 文件） |
| `theories/PFUnify.v` | PF75、PF76、PF80：统一安全保证定理、部分保证定理、五维可信基（通用） |
| `theories/PFClosure.v` | PF79：研究问题的闭合，每个问题一条推论，只组合已有定理（通用） |
| `theories/AssureAudit.v` | PF77、PF78 以及 PF71–PF73、PF80 在审计上的实例（连接模块，追加） |

`scripts/check-pf.sh` 检查全部 PF 文件与连接模块的结论闭合（合计 822 条）。

## 1. PF71 / PF-F08：证据支持不等于命题成立

PA-II 把有限差分测试登记为解除了「对全部输入的合同」（编号 311）。`cert_cond_sound` 本身没错，但读者可能把 `ConditionalOn [311]` 读成「测试已经确立了全称合同」。

**证据状态**（`PFEvidence.EStatus`），作为与 `Final` 并列的另一维：

| 状态 | 含义 |
| --- | --- |
| `Established` | 证据证明了目标命题（`PFEvidence.EvAdequate`：登记的证据蕴含该编号的命题） |
| `Assumed` | 明确接受为外部假设，没有它自己的证据 |
| `Supported` | 有关于这个命题的证据，但不足以证明它 |
| `OpenS` | 尚未履行（恰好是剩余义务，`PFEvidence.status_open_residual`） |

- 有限支持推不出全称：具体反例 `PFEvidence.finite_not_universal`，一般形式 `PFEvidence.finite_support_general`；测试域支持每一个全称命题，当且仅当它就是全集（`PFEvidence.support_universal_iff`）。
- `Supported` 与 `Assumed` 的编号始终留在「需要信任」的清单里（`PFEvidence.supported_trusted`、`PFEvidence.assumed_trusted`）。有条件保证的可靠性只把 `Established` 的编号换成它们的证据（`PFEvidence.cert_status_sound`）。
- 依赖 `Supported` 编号的报告被标记（`PFEvidence.rests_on_supported_iff`）。反例：唯一的 `Supported` 编号测试全部通过、登记一致，报告被标记，主张不成立（`PFEvidence.supported_not_established`）。
- 四种状态划分了外部证据（`PFEvidence.status_partition`、`PFEvidence.status_disjoint`）。

审计中：宽松解析器在只含一个输入的测试域上满足合同，在全部输入上不满足（`AssureAudit.audit_finite_contract_gap`）；311 改为 `Supported`，报告被标记，测试域上的合同另登记为 `Established` 的 314（`AssureAudit.audit_contract_supported`）。

## 2. PF72 / PF-F09：精化强度

PA-II 中 322、327、336 写成「真实代码 = 函数模型」逐点相等，强于已有桥接所给的「在指定观察下一致」。

**四种关系**：完整语义等价 `PFEvidence.SemEquiv`、指定观察下的等价 `PFEvidence.ObsEquiv`、单向精化 `PFEvidence.Refines`、限定范围的精化 `PFEvidence.ScopedRefines`。

- 蕴含格：完整等价高于观察等价与单向精化，单向精化高于限定范围精化（`PFEvidence.str_le_sound`、`PFEvidence.full_both_ways`）。
- 每条边都严格：观察等价推不出完整等价（`PFEvidence.obs_not_full`），限定范围推不出全范围（`PFEvidence.scoped_not_refines`），单向推不出反向（`PFEvidence.refines_not_converse`），观察等价与单向精化不可比较（`PFEvidence.obs_refines_incomparable`）。
- 迁移复用 PFTransfer：只经过观察的目标在观察等价下迁移（`PFEvidence.obs_goal_transfer`；系统形式 `PFEvidence.obs_covers`、`PFEvidence.obs_safe_transfer`，经 `PFTransfer.safe_transfer_pull`；`PFEvidence.observable_goal_transfer`，经 `PFTransfer.Observable`）。不经过观察的目标可以失败（`PFEvidence.unobservable_goal_fails`）。

审计中按证据实际支持的层次登记（`AssureAudit.audit_refine_registry`）：

| 编号 | 关系 | 状态 |
| --- | --- | --- |
| 323 | nginx 请求行在 `reqline_bridge` 比较的观察（结果、方法、版本、剩余长度、host）下与模型一致 | `Established`，STool |
| 322 | 同一函数逐点相等 | `Assumed`，SHuman（`src_v2` 中由 STool 改为 SHuman：VST 工作不给出它） |
| 328、338 | llhttp、HAProxy 在测试集上与模型一致 | `Established`，限定范围 |
| 327、336 | llhttp、HAProxy 逐点相等 | `Assumed` |

nginx 请求行的主张改写到观察层（`AssureAudit.claim_ngx_obs`，由 `NgxReqLine.ngx_reqline_refines` 与 `PFEvidence.obs_goal_transfer` 证明）。改写后需要信任的只剩 VST 可信基 350–352，原主张还要信任 322（`AssureAudit.audit_ngx_restated`、`AssureAudit.reqline_full_obs`）。llhttp 没有观察层证据，HAProxy 的 `be_stream` 在每个后缀上消费后端的全部输出、确实需要逐点关系，所以这两条没有改写，逐点关系留作 `Assumed`。

## 3. PF73 / PF-F10：非空状态

`cert_nonvac = false` 只说明证书没有携带见证，不能推出 ¬NonVac（`PFEvidence.nonvac_false_not_empty`）。

**非空状态**（`PFEvidence.NVStatus`）：`Witnessed`（已建立非空，`PFEvidence.nv_witnessed_sound`）、`ProvenEmpty`（携带 ¬NonVac 的证明，`PFEvidence.nv_empty_sound`）、`NVUnknown`（没有结论）。三者互斥（`PFEvidence.nv_exclusive`）；`NVUnknown` 与两种情形都相容：两份证书都是 `NVUnknown`，一份范围非空、一份为空（`PFEvidence.nv_unknown_both`）。

SD 主张与 SD 充分性都是 `NVUnknown`（`AssureAudit.audit_sd_nv`）。

## 4. PF74：整合后的报告

`PFEvidence.FReport` 在 PA-II 报告上增加：按状态（Established / Assumed / Supported）与按来源（Rocq / 工具 / 人工）的两种划分、精化编号及其强度、三值非空状态、「依赖 Supported」标记。

- 旧报告是新报告的投影（`PFEvidence.freport_creport`）。
- 两种划分各自覆盖且不交（`PFEvidence.freport_status_partition`、`PFEvidence.freport_source_partition`）；需要信任的恰好是 Assumed 与 Supported（`PFEvidence.freport_trusted_exact`）。
- 可靠性（`PFEvidence.freport_cond_sound`、`PFEvidence.freport_full_sound`）；每个外部编号都可追溯，不论最终保证是什么（`PFEvidence.cert_ext_trace`）。

## 5. PF75：统一安全保证定理

`PFUnify.unified_assurance` 把前七个阶段接成一条链：

| 环节 | 来自 |
| --- | --- |
| 有效的形式化主张 | `PFAssure.Valid`（PF51） |
| 可靠的基础证据、有效的派生历史 | `PFCert.Cert`、`PFCert.valid_history_derived_ok`（PF61–PF62） |
| 非空的适用范围 | `PFEvidence.NVStatus` 为 `Witnessed`（PF73） |
| ⇒ 认证的模型保证 | `PFUnify.certified_model_guarantee`：模型系统上 `PFTrace.Safe`，并有满足性质的允许轨迹 |
| 语义覆盖与性质保持 | `PFTransfer.Covers`、`PFTransfer.Preserves`（PF31–PF40） |
| 外部假设清单 | 报告的 `ConditionalOn` 列表 |
| ⇒ 具体语义下的安全 | 具体系统上 `PFTrace.Safe` |

关键在于模型与现实的对应**不藏在定义里**：覆盖与保持各是具体主张的一个外部假设编号（`PFUnify.TransferIds`：编号 hc 为真 ⇒ Covers，hp 为真 ⇒ Preserves）。具体证书由模型证书加一步派生得到（`PFUnify.conc_cert`），它的最终保证恰好是 `final_of [] (cert_ext c ++ [hc; hp])`：模型证书用到的外部证据，加上两条迁移条件。

- 前提：Checked 证据可靠、`Witnessed`、这份清单中的编号成立。结论：模型安全且非空、具体系统安全、具体主张成立。
- 按状态的形式见 `PFUnify.unified_status`。
- 缺少覆盖或保持都会失败（`PFUnify.unified_needs_covers`、`PFUnify.unified_needs_preserves`，经 PFTransfer 的反例）。
- 违反方向：`Reflects` 与 `ReflectsP` 两个编号给出违反的迁移（`PFUnify.unified_violation`）。
- 全部前提可同时满足的非空实例：最终保证为 `ConditionalOn [1; 2]`，两侧都非空（`PFUnify.unified_instance`）。

## 6. PF76：部分保证定理

未完成的证明仍然给出严格的条件性保证。

- 任何最终保证下：Checked 可靠、剩余义务与外部编号成立 ⇒ 主张成立（`PFUnify.cert_partial_sound`；`Open` 情形 `PFUnify.cert_open_sound`）。证据增加时剩余缩小、保证增强（`PFUnify.partial_mono`）。
- 与 PF-II 的连接：一条证明路线 `PFOblig.Route` 可以写成一条主张（`PFUnify.route_claim`），已证义务成为 Checked 条目（`PFUnify.route_state`）。路线有效即解除状态可靠（`PFUnify.route_checked_ok`），剩余假设成立当且仅当 PF-II 的剩余义务成立（`PFUnify.route_residual_iff`）。所以两套表示给出同一个部分保证（`PFUnify.route_claim_partial`，与 `PFRoute.pf15_partial_valid` 并列）。
- 两条注意：有义务被否定后剩余保证空真（`PFUnify.partial_refuted_vacuous`，经 `PFCons.refuted_residual_vacuous`）；Unknown 不蕴含不安全（`PFUnify.partial_unknown_not_unsafe`，经 `PFVerdict.unknown_on_both`）。

## 7. PF77：审计报告的重算

`AssureAudit.audit_summary_v2` 是十三份报告的新版本，另加改写后的 nginx 请求行主张（324）。值见 `AssureAudit.audit_summary_v2_values`、`AssureAudit.audit_strength_values`。与 PA-II 的差异（`AssureAudit.audit_v2_diff`）：

- 十三份报告的最终保证与外部证据列表都不变：修正的是**读法**，不是计算。
- 外部证据中不是 `Established` 的有 16 个：303、304、311、322、327、350–353、332、333、336、100、101、102、347；是 `Established` 的有 6 个：331、337、341–344。
- 依赖 `Supported` 而被标记的报告：305（规约充分性）、310（真实解析器的合同）、140、130（Envoy 组合）、230（Go）、345（SD 充分性）。
- `NVUnknown` 的恰好是 PA-II 中没有见证的 340、345：它们现在明确是「未知」，不是「空」。
- 来源改变的只有 322。

## 8. PF78：逻辑独立性审计

- **公理依赖。** 本仓库全部 PF 文件与连接模块的结论都闭合（`check-pf.sh`）。审计中唯一的逻辑类外部依据是 VST 的逻辑公理 350，它属于 `implementations/` 的构建，不属于本仓库。
- **模块依赖。** PF 文件只依赖 PF 文件，不引用任何连接模块或 HTTP 模块（`check-pf.sh` 检查）。依赖方向是 PF → 连接模块（ProfileAssure、AssureMatrix、AssureAudit）← HTTP 理论。
- **未履行前提。** 按可信基维度列出全部不是 `Established` 的外部编号与剩余义务（`AssureAudit.audit_open_by_dim`；逐条主张见 `AssureAudit.audit_open_per_claim`）：

| 维度 | 编号 |
| --- | --- |
| 逻辑 | 350 |
| 精化 | 311、322、327、353、336、100、200、101、351 |
| 证据（含显式前提） | 303、304、332、348、347 |
| 部署 | 333、102、352 |

其中 348（SD 定义的外部专家审阅）与 200（Go 的精化）是 `OpenS`，其余是 `Assumed` 或 `Supported`。

## 9. PF79：研究问题的闭合

`theories/PFClosure.v` 对每个问题给出一条推论，证明只组合已有定理。

| 问题 | 结论 | 推论 | 依据 |
| --- | --- | --- | --- |
| 证明失败是否意味着不安全？ | 一般不能推出 | `PFClosure.q1_failure_not_unsafe` | 路线失败不推出违反；单次失败不推出不可证；不可证安全不推出违反 |
| Unknown 是否意味着没有获得知识？ | 否 | `PFClosure.q2_unknown_not_ignorance` | `PFVerdict.unknown_on_both`；压成三值会丢失信息 |
| 部分证明能否提供严格的条件性保证？ | 能 | `PFClosure.q3_partial_conditional` | `PFRoute.pf15_partial_sound`、`PFInfo.stle_entails`、`PFUnify.cert_open_sound` |
| 所有证明义务完成是否必然可信？ | 仍需有效性与非空性检查 | `PFClosure.q4_discharged_not_trustworthy` | `PFAssure.full_vacuous`、`PFCert.computed_full_unsound`、不可满足蕴含一切 |
| 模型安全是否意味着具体系统安全？ | 需要语义迁移条件 | `PFClosure.q5_model_not_concrete` | 缺覆盖或保持都失败；`PFTransfer.safe_transfer`；统一定理的非空实例 |
| 机器检查通过是否意味着部署安全？ | 仍需实现与部署依据 | `PFClosure.q6_checked_not_deployed` | `PFAssure.axiom_closed_not_real`、部署层的分离实例 |
| 证据等级能否完整表达可信程度？ | 单一等级一般不能 | `PFClosure.q7_no_single_level` | `PFAssure.vle_not_total`、`PFAssure.level_not_reflect`、`PFAssure.no_faithful_level` |

最初的研究问题：

| 问题 | 推论 |
| --- | --- |
| RQ1 证不出安全与不安全的关系（PF-I） | `PFClosure.rq1_failure_vs_violation` |
| RQ2 未完成的证明说明了什么（PF-II） | `PFClosure.rq2_partial_knowledge` |
| RQ3 安全在哪里可判定 | `PFClosure.rq3_decidable_scope` |
| RQ4 模型与现实的双向迁移 | `PFClosure.rq4_transfer`（经 PF40 的迁移表与限制） |
| RQ5 候选集合上的三值结论 | `PFClosure.rq5_candidates`（HTTP 无关部分）；Profile 实例在连接模块 ProfileAssure（`ProfileAssure.candidate_assurance_nv`、`ProfileAssure.cjudge_sound`），PF 文件不能引用它 |

## 10. PF80：最终可信基清单

五个维度（`PFUnify.Dim`）：

| 维度 | 内容 | 在表示中 |
| --- | --- | --- |
| 逻辑 | 逻辑系统与证明内核 | `KLogic` 假设；本仓库由 `Print Assumptions` 检查 |
| 充分性 | 规约及安全性质的概念充分性 | 单独的充分性证书（`PFCert.Adequate`）；任何假设种类都不对应它（`PFUnify.dim_of_kind_not_adequacy`） |
| 精化 | 模型与实现之间的语义关系 | `KRefine` 假设及其强度（PF72） |
| 证据 | 外部证据的适用范围与可靠性 | 外部编号的状态（PF71） |
| 部署 | 部署配置、平台和环境 | `KEnv` 假设 |

- 五维都闭合 ⇒ 想要的性质在范围内成立（`PFUnify.five_closed_intended`）。
- **五维互不蕴含**：对每一维，都有一个实例，其余四维闭合、范围非空、想要的性质为假（`PFUnify.five_separation`）。复用的已有反例见 `PFUnify.five_separation_reuse`。
- 十三份审计证书的五维状态见 `AssureAudit.audit_five_values`。**没有一份五维全部闭合。** 规约核心（300）四个编号维度都闭合，只差充分性：它的充分性证书还依赖 `Supported` 的 303、304（`AssureAudit.audit_spec_five`）。充分性一栏为 `None` 的主张，表示没有登记充分性证书，不表示已闭合。

这五个维度可以作为 fv-http 其他分支共同的审计标准：每条结论都应能回答，在这五个维度上分别依赖什么，状态如何。

## 11. 闭合

PF 的结论：一条机器检查通过的定理，给真实系统的保证由五个互不蕴含的维度共同决定。其中只有逻辑一维由内核检查，其余四维都需要显式登记、可以追溯的证据。fv-http 自身的审计结果是：

- 只有模型内部的结论在本仓库内完全闭合；
- 关于真实程序的结论都是有条件的，条件已按维度、状态、来源列出；
- 规范与安全性质的充分性在任何一条结论上都还没有闭合。SD 定义的充分性待外部专家审阅（DA 的 O2-r）。

**边界。**

1. 证据状态、来源与精化强度的登记是人的判断。定理保证的是：登记之后，没有任何一项会被丢失、升级或隐藏。它不保证登记本身正确。哪些编号记为 `Supported`、哪些记为 `Assumed`，见 `AssureAudit.est_audit` 的说明，可以复核与调整。
2. 审计是纵向抽样，十三份报告的比例不是仓库的证明覆盖率。
3. llhttp 与 HAProxy 的逐点关系没有观察层证据，仍是 `Assumed`。
4. `implementations/` 中的证明（VST）与本仓库的逻辑闭合是两件事，审计只能把它们登记为外部工具证据。
5. 原研究问题 RQ1、RQ2 取的是 PF-I、PF-II 两个阶段开头的问题；`pf-v1.md` 中按编号写出的只有 RQ3–RQ5。

PF 分支到此闭合。除非其他分支或外部审阅发现新的实质性理论缺口，不再开启新的轮次。
