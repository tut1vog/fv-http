<!-- 证明与证伪 PF：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry readme-results 600 -->
- **证明与证伪（PF）。** 「证不出安全」与「不安全」之间的精确距离：安全与违反的对偶在构造逻辑下各需要什么原则（¬Safe ⇒ Violation 对所有系统恰好等价于 DNE，在 nat 可判定性质上恰好是 Markov 原则，`PFDual.calib_not_safe_violation_dne`、`PFDual.calib_not_safe_violation_mp`）；可靠且完备的判定器与语义真值等价（`PFDecide.sound_both_iff`），但对全体系统构造它等价于 LPO（`PFDecide.seq_sound_both_lpo`）；`Unknown` 不蕴含不安全（`PFVerdict.unknown_on_both`）。第二阶段把未完成的证明形式化为证明义务与部分证明状态：已证义务给出单调增强的条件性保证（`PFRoute.pf15_partial_sound`、`PFInfo.stle_entails`），路线失败不推出不安全（`PFRoute.pf17_route_failure_not_falsity`），压成三值结果会丢失语义信息（`PFInfo.forget_information_loss`）。第三阶段研究证明状态的一致性：不可满足的状态蕴含一切，并且是信息序的最大元（`PFCons.entails_all_iff_unsat`、`PFCons.top_iff_unsat`）；分别可满足的证据合并后可以不可满足，共同正确的证据合并后仍正确（`PFCons.pf27_indirect_conflict`、`PFCons.merge_valid`）；一旦有义务被否定，「剩余义务 ⇒ 目标」是空真的（`PFCons.refuted_residual_vacuous`）。第四阶段研究模型到系统的迁移：覆盖与性质保持迁移安全（`PFTransfer.safe_transfer`），欠近似迁移违反（`PFTransfer.violation_transfer`），过近似下的违反可以是虚假反例（`PFTransfer.spurious_counterexample`），模型假设不会被迁移自动消去（`PFTransfer.assumption_not_dropped`），多层迁移可以组合（`PFTransfer.safe_transfer_comp`）。第五阶段把已有的 Profile 证据接到 PF：`Upper` 恰好是 PF 的覆盖（`ProfileAssure.upper_covers`），候选集合上实际覆盖与全部候选安全推出实现安全，非空、实际覆盖、全部安全是三种不同的保证责任（`ProfileAssure.candidate_assurance`、`ProfileAssure.c1_c3_not_c2`），接受语言的覆盖不迁移解析结果的性质（`ProfileAssure.accept_not_parse`）。第六阶段统一保证的表示：主张、按种类登记的假设、由证据解除，组合不丢假设（`PFAssure.chain_keeps_hyps`、`PFAssure.drop_unsound`）；证据是偏序而非全序，取最低的工程等级是有损分类（`PFAssure.no_faithful_level`）；逻辑闭合、显式前提、精化、部署四层互不蕴含（`PFAssure.level_separation`），已有配对定理的报告剩下的是精化与部署（`AssureMatrix.report_env_none`）。第七阶段给出带可检查派生历史的保证证书：有效历史加可靠的基础证据推出派生证据可靠（`PFCert.valid_history_derived_ok`），只有认证的 `Full` 才不需要额外的可靠性前提（`PFCert.cert_full_sound`、`PFCert.computed_full_unsound`）；规范充分性与实现满足规范分开（`PFCert.holds_not_intended`）；用同一套表示审计了规约核心、Profile、函数模型、C 层证明、组合、SD 六类语义层，关于真实程序的主张都停在有条件或未决，剩余依据按 Rocq、外部工具、人工与环境三种来源列出（`AssureAudit.audit_summary_values`）。第八阶段闭合：证据支持与命题成立分开（`PFEvidence.supported_not_established`），精化按完整等价、观察等价、单向、限定范围分级（`PFEvidence.str_le_sound`），非空性分为已见证、已证为空、未知；统一安全保证定理把有效主张、可靠证据、有效派生历史、非空范围、覆盖与保持接到具体系统的安全，迁移条件作为显式的外部假设列出（`PFUnify.unified_assurance`）；逻辑、充分性、精化、证据、部署五维可信基互不蕴含（`PFUnify.five_separation`），审计的证书没有一份五维全部闭合（`AssureAudit.audit_five_values`）；最初的研究问题逐条见 `theories/PFClosure.v`。见 [`docs/pf-v1.md`](docs/pf-v1.md) 到 [`docs/pf-v8.md`](docs/pf-v8.md)。

<!-- entry readme-proved 800 -->
  - PF01–PF80；

<!-- entry roadmap-done 900 -->
| 证明与证伪 PF（PF01–PF80） | PF-I（对偶、判定器、三值结果）、PF-II（证明义务与诊断信息）、PF-III（一致性与非空性）、PF-IV（模型到系统的迁移）、PF-V（Profile 证据与安全保证）、PF-VI / PA-I（证明保证的统一表示）、PF-VII / PA-II（具体定理的保证审计）、PF-VIII（统一与闭合）完成，分支闭合 | [`pf-v1.md`](pf-v1.md) 到 [`pf-v8.md`](pf-v8.md) |

<!-- entry roadmap-coverage 1800 -->
| 证明与证伪 PF（闭合后） | 不再开启新轮次；只有其他分支或外部审阅发现实质性理论缺口时重新开启。留下的外部义务：SD 定义充分性的专家审阅（O2-r）、SD 主张的非空见证、llhttp 与 HAProxy 逐点精化的证据、有限测试之外的合同证据；五维可信基可作为其他分支的审计标准 | O2-r、O9 |

<!-- entry limitations-scope 800 -->
| PF | 只在抽象轨迹语义上；尚未实例化到 SD、ES 的具体结论；与 Profile 的连接只到接受语言与只依赖输入的解析层性质，请求边界等解析结果的性质不随 `Upper` 迁移；障碍标签是元数据，不是定理；部分证明状态只在固定路线内比较，跨路线的信息比较未定义；「剩余义务 ⇒ 目标」在有义务被否定后空真；「一致 ⇒ 可满足」在有限可判定框架之外需要 DNE；路线压缩的 VViolated 只承诺 ¬Safe；迁移所需的覆盖与欠近似是关于真实系统的命题，理论内不能检查，必须由外部证据建立；保证表示（`PFAssure`）里外部证据的解除只能声明并列出，理论内不能检查；证据向量的维度与数值是人为设定的，定理只说明偏序的形状；具体定理的保证审计（`theories/AssureAudit.v`）是纵向抽样，`implementations/` 中的桥接定理需要 VST 构建，只能登记为外部工具证据；llhttp 与 HAProxy 的「代码 = 模型」逐点关系只有测试集上的证据，仍是 Assumed（nginx 请求行已改写到观察层）；有限差分测试对全输入合同只是 Supported；SD 主张的非空性是 Unknown，SD 定义的充分性待外部审阅；审计的证书没有一份五维可信基全部闭合；证据状态、来源与精化强度的登记本身是人的判断 | [`pf-v1.md`](pf-v1.md) 第 7 节、[`pf-v2.md`](pf-v2.md) 第 8 节、[`pf-v3.md`](pf-v3.md) 第 8 节、[`pf-v4.md`](pf-v4.md) 第 8 节、[`pf-v5.md`](pf-v5.md) 第 7 节、[`pf-v6.md`](pf-v6.md) 第 10 节、[`pf-v7.md`](pf-v7.md) 第 8 节、[`pf-v8.md`](pf-v8.md) 第 11 节 |

<!-- entry architecture-graph 1500 -->
    PF["证明与证伪 PF<br/>对偶、判定器、三值结果、部分证明、一致性、迁移、保证表示"] -.->|概念：抽象理论；已证：AssureMatrix、AssureAudit（矩阵与六类语义层的审计）| K

<!-- entry architecture-relations 5700 -->
| 证明与证伪 PF → Assurance | 概念（PF 内部已证） | `PFDual.calib_not_safe_violation_dne`、`PFDecide.sound_both_iff`、`PFVerdict.unknown_on_both`、`PFRoute.pf15_partial_sound`、`PFInfo.forget_information_loss`、`PFCons.valid_nv`、`PFCons.top_iff_unsat`、`PFTransfer.safe_transfer`、`PFTransfer.spurious_counterexample`；`PFAssure.chain_keeps_hyps`、`PFAssure.level_separation`、`AssureMatrix.report_env_none`、`PFCert.cert_full_sound`、`AssureAudit.audit_summary_values`、`PFUnify.unified_assurance`、`PFUnify.five_separation`；[`pf-v1.md`](pf-v1.md) 到 [`pf-v8.md`](pf-v8.md) | PF 在抽象轨迹语义上说明验证结论凭什么可信：证不出安全与不安全的距离、Unknown 的含义、部分证明的保证、保证非空的条件（一致性、证据合并），以及模型结论迁移到系统所需的覆盖、欠近似与性质保持。还没有把 SD、Profile 或 ES 的结论套进 PF 的 `Sys`、`Route` 中，迁移条件已在抽象层建立（PF-IV）；与 Profile 的连接见下一行。PF-VI 给出统一的保证表示（主张、假设、证据、四层可信基），`theories/AssureMatrix.v` 把 assurance 矩阵与三条配对定理写成主张；PF-VII 给出带派生历史的证书，并在 `theories/AssureAudit.v` 中审计六类语义层的代表定理；PF-VIII 给出统一安全保证定理与五维可信基，分支闭合 |

<!-- entry architecture-relations 5800 -->
| Profile v1 → 证明与证伪 PF | 已证（接受语言） | `ProfileAssure.upper_covers`、`ProfileAssure.candidate_assurance`、`ProfileAssure.accept_not_parse`、`ProfileAssure.consistency_no_cover`；[`pf-v5.md`](pf-v5.md) | `Upper` 是 PF 的覆盖，候选集合是 PF 的相容世界；结论只关于接受语言与只依赖输入的解析层性质，请求边界等解析结果的性质不随 `Upper` 迁移 |

<!-- entry guide-concepts 3500 -->
| 安全与违反 | `PFTrace.Safe`、`PFTrace.Violation` | 抽象系统上「所有允许轨迹满足 P」与「存在不满足 P 的允许轨迹」；二者的对偶各需要什么逻辑原则见 PF04 |

<!-- entry guide-concepts 3600 -->
| 三值验证结果 | `PFVerdict.Verdict` | Safe、Violated、Unknown；Unknown 不蕴含不安全 |

<!-- entry guide-concepts 3700 -->
| 证明路线与部分证明 | `PFOblig.Route`、`PFOblig.Entails` | 一组充分义务；部分证明状态已经给出的保证 |

<!-- entry guide-concepts 3800 -->
| 非空保证 | `PFCons.SatE`、`PFCons.NVEntails` | 存在与事实相容的世界时，保证才不是空真的 |

<!-- entry guide-concepts 3900 -->
| 覆盖与欠近似 | `PFTransfer.Covers`、`PFTransfer.Reflects` | 模型包含系统的全部观察（迁移安全）；模型的每条轨迹都由系统实现（迁移违反） |

<!-- entry guide-concepts 4100 -->
| 保证主张与报告 | `PFAssure.Claim`、`PFAssure.Report` | 主张 = 对象、范围（输入、配置、语义）、目标、假设；报告列出逻辑、精化、外部假设、剩余义务和最终保证（`Full`、`ConditionalOn`、`Open`） |

<!-- entry guide-concepts 4200 -->
| 保证证书与事实来源 | `PFCert.Cert`、`PFCert.Source`、`PFCert.Adequate` | 证书带可检查的派生历史；外部证据分为 Rocq、外部工具、人工与环境三种来源；规范充分性是单独的证书 |

<!-- entry guide-concepts 4300 -->
| 五维可信基 | `PFUnify.Dim` | 逻辑、规约充分性、模型与实现的关系、外部证据的范围与可靠性、部署；互不蕴含，可作为各分支的审计标准 |

<!-- entry guide-concepts 4400 -->
| 证据状态与精化强度 | `PFEvidence.EStatus`、`PFEvidence.Strength` | Established / Assumed / Supported / Open；完整等价、观察等价、单向、限定范围 |

<!-- entry guide-concepts 4500 -->
| 可信基四层 | `PFAssure.LogicClosed`、`PFAssure.PremiseClosed`、`PFAssure.RefineClosed`、`PFAssure.EnvClosed` | 逻辑闭合、显式前提、精化、部署；互不蕴含，`Print Assumptions` 只检查第一层 |

<!-- entry guide-paths 1100 -->

### 证明与证伪

<!-- entry guide-paths 1200 -->

1. [`pf-v1.md`](pf-v1.md)：证不出安全是否意味着不安全；对偶、判定器、三值结果。第 3、5 节的表是结论。

<!-- entry guide-paths 1300 -->
2. [`pf-v2.md`](pf-v2.md)：证明没完成时已经知道什么；第 8 节是诊断边界。

<!-- entry guide-paths 1400 -->
3. [`pf-v3.md`](pf-v3.md)：保证何时非空、证据何时能合并；第 7 节是各接口「违反」的强度，第 8 节是可信保证的条件。

<!-- entry guide-paths 1500 -->
4. [`pf-v4.md`](pf-v4.md)：模型里的结论何时适用于系统；第 3 节的表是两个迁移方向各自的条件，第 8 节是迁移边界。

<!-- entry guide-paths 1600 -->
5. [`pf-v5.md`](pf-v5.md)：已有的 Profile 证据能支持哪些保证；第 7 节是保证矩阵。

<!-- entry guide-paths 1700 -->
6. [`pf-v6.md`](pf-v6.md)：一条定理通过之后，真实系统得到了什么保证；第 8 节是报告格式与 assurance 矩阵的映射。

<!-- entry guide-paths 1800 -->
7. [`pf-v7.md`](pf-v7.md)：仓库自己的定理有多可信；第 5 节是六类语义层的审计表，第 7 节是综合摘要。

<!-- entry guide-paths 1900 -->
8. [`pf-v8.md`](pf-v8.md)：统一与闭合；第 5 节是统一安全保证定理，第 9 节逐条回答研究问题，第 10 节是五维可信基。只读一篇时读这一篇。

<!-- entry theorems-lines 900 -->

## 8. 证明与证伪 PF（PF01–PF80）

抽象轨迹语义上的定理，不依赖任何 HTTP 定义。经典原则只作显式前提或等价式的一边（`PFLogic.LEM`、`PFLogic.DNE`、`PFLogic.MP`、`PFLogic.LPO`）。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PFTrace.safe_violation_exclusive` | `Safe` 与 `Violation` 互斥 | — |
| `PFDual.calib_not_safe_violation_dne` | 「¬Safe ⇒ Violation」对所有系统成立 ⇔ DNE | — |
| `PFDual.calib_not_safe_violation_mp` | 同一命题在 nat 上可判定性质的全体上 ⇔ Markov 原则 | — |
| `PFDual.calib_dichotomy_lem`、`PFDual.calib_dichotomy_lpo` | 「Safe ∨ Violation」对所有系统 ⇔ LEM；nat 可判定类上 ⇔ LPO | — |
| `PFDual.finite_dec_dual` | 有限轨迹集合、可判定性质上两个对偶都构造地成立 | 有限、可判定 |
| `PFProof.single_failure_not_unprovable` | 有限燃料的证明搜索失败不推出不可证明 | — |
| `PFProof.unprovable_safe_not_implies_violation` | 可靠系统中「安全」不可证不推出违反 | — |
| `PFProof.sound_complete_negcomplete_iff_dec` | 可靠完备系统否定完备 ⇔ 语义可判定 | 可靠、完备 |
| `PFDecide.sound_both_iff` | 两向可靠的判定器：答安全 ⇔ Safe，答违反 ⇔ Violation，且 Safe ∨ Violation | 判定器两向可靠 |
| `PFDecide.seq_sound_both_lpo`、`PFDecide.seq_sound_complete_wlpo` | 对 nat 可判定类构造这样的判定器 ⇒ LPO；只判定安全 ⇒ WLPO | — |
| `PFDecide.upto_not_safe` | 有界观察下的安全不推出完整安全 | — |
| `PFVerdict.unknown_on_both`、`PFVerdict.unknown_at_fuel_uninformative` | 可靠验证器可在安全与违反的系统上都答 Unknown；有限资源下的 Unknown 不区分两者 | — |
| `PFVerdict.vsound_complete_iff` | 可靠完备的三值验证器与语义真值逐值等价 | 可靠、完备 |
| `PFRoute.pf15_partial_sound` | 部分证明给出「剩余义务 ⇒ 目标」 | — |
| `PFRoute.pf14_necessary_refute`、`PFRoute.pf14_sufficient_refute_not_sound` | 否定必要条件推出目标为假；否定充分条件不提供信息 | — |
| `PFRoute.pf17_route_failure_not_falsity`、`PFRoute.pf17_spec_barrier` | 证明路线失败不推出目标为假；不变式太弱时路线失败而系统安全 | — |
| `PFRoute.pf17_model_barrier` | 模型假设允许反例时，只从模型假设推出义务的路线都不存在 | — |
| `PFRoute.pf17_route_refute_violation` | 否定的义务蕴含一条具体轨迹为好时，构造地得到 Violation | 该轨迹在所有世界中允许 |
| `PFInfo.stle_entails` | 增加有效证据不削弱已建立的保证 | 路线与框架不变 |
| `PFInfo.forget_information_loss`、`PFInfo.forget_loses_general` | 两个部分证明状态都压成 Unknown，但一个严格蕴含更多结论 | — |
| `PFCons.sat_not_entails_false`、`PFCons.cons_sat_dne` | 可满足的状态不蕴含 False；「一致 ⇒ 可满足」对所有框架 ⇔ DNE | — |
| `PFCons.entails_all_iff_unsat` | 状态蕴含一切 ⇔ 不可满足（空真蕴含） | — |
| `PFCons.valid_nv` | 对实际世界正确的状态，其保证非空且在实际世界成立 | 状态正确 |
| `PFCons.merge_valid`、`PFCons.pmerge_valid` | 对同一世界正确的证据合并后仍正确；路线状态不冲突 | 同一世界 |
| `PFCons.pf27_indirect_conflict`、`PFCons.pf27_pairwise_not_joint` | 分别（两两）可满足的证据合并后可以不可满足，即使没有同一义务上的冲突 | — |
| `PFCons.top_iff_unsat`、`PFCons.pf28_decided_top` | 信息序的最大元恰好是不可满足状态；完全决定、压成 VSafe 的状态可以不可满足 | — |
| `PFCons.cond_nv_iff`、`PFCons.refuted_residual_vacuous` | 条件性保证在前件与事实相容时等价于非空保证；有义务被否定后「剩余义务 ⇒ 目标」空真 | — |
| `PFCons.forgetx_violated_level`、`PFCons.forgetx_violation_upgrade_dne` | 路线压缩的 VViolated 只承诺 ¬Safe；统一升级为 Violation ⇔ DNE | 路线精确、状态正确 |
| `PFTransfer.safe_transfer` | 模型安全迁移到具体系统 | 覆盖（过近似）、性质保持 |
| `PFTransfer.violation_transfer`、`PFTransfer.notsafe_transfer` | 模型中的违反（¬Safe）迁移到具体系统，构造见证 | 欠近似、违反可见 |
| `PFTransfer.spurious_counterexample`、`PFTransfer.notsafe_not_transfer` | 只有覆盖与保持时，模型中的违反与 ¬Safe 都不迁移 | — |
| `PFTransfer.exact_transfer_iff` | 精确抽象下 Safe 与 Violation 两个方向都等价 | 精确、两种保持 |
| `PFTransfer.transfer_under`、`PFTransfer.assumption_not_dropped` | 迁移保留拉回的模型假设；假设不能自动消去 | 覆盖、性质保持 |
| `PFTransfer.abs_sat_not_conc`、`PFTransfer.transfer_under_vacuous` | 模型非空不推出具体系统非空；迁移后的条件性保证可能空真 | — |
| `PFTransfer.pull_valid_gap` | 抽象状态在某个抽象世界正确，不推出在实际具体世界的像上正确 | — |
| `PFTransfer.safe_transfer_comp`、`PFTransfer.chain_transfer`、`PFTransfer.comp_unproved_layer` | 多层迁移组合成端到端迁移；中间一层缺少保持时失败 | 每层覆盖与保持 |
| `PFExpress.preserves_not_expresses`、`PFExpress.unexpressible_but_transferable` | 性质保持不蕴含精确表达；不可表达的性质仍可有非空的充分保证并迁移安全 | — |
| `ProfileAssure.upper_covers`、`ProfileAssure.upper_safe_transfer` | `Upper` 恰好是 PF 的覆盖；profile 上的安全迁移到实现的接受语言 | — |
| `ProfileAssure.accept_not_parse` | 接受语言的覆盖不给出解析层覆盖，解析结果的性质不迁移 | — |
| `ProfileAssure.consistency_no_cover`、`ProfileAssure.probe_check_needed` | 观察一致的安全 profile 不推出实现安全；合同界限可靠而推断结果不可靠 | — |
| `ProfileAssure.contract_transfer`、`ProfileAssure.hcontract_transfer` | 合同（及探针检查）作为显式前提时安全迁移到实现 | 合同 |
| `ProfileAssure.candidate_assurance`、`ProfileAssure.c1_c3_not_c2`、`ProfileAssure.no_c1_vacuous`、`ProfileAssure.c3_needed` | 候选集合的实际覆盖（C2）与全部安全（C3）推出实现安全；C2 ⇒ C1，三者是三种不同的保证责任而非相互独立的必要条件：缺 C2 时实现可以违反，缺 C1 时 C3 空真，缺 C3 时模型层不安全 | 实际覆盖 |
| `ProfileAssure.cjudge_sound`、`ProfileAssure.cviolated_upper_not_enough` | 候选三值结论在上下界都有时可靠；只有上界时「全部违反」可以是虚假反例 | 上界、下界 |
| `ProfileAssure.pf47_jointly_unsat`、`ProfileAssure.c3_monotone`、`ProfileAssure.c2_lost` | 分别一致的观察证据可以联合不一致；增加证据保持全部安全，可能丢失非空与实际覆盖 | — |
| `PFAssure.reported_holds`、`PFAssure.residual_unsound` | 主张有效、证据可靠、剩余义务为空 ⇒ 主张成立；剩余不空就报告不可靠 | 证据可靠 |
| `PFAssure.chain_valid`、`PFAssure.chain_keeps_hyps`、`PFAssure.chain_report_needs`、`PFAssure.drop_unsound` | A ⇒ P 与 B ∧ P ⇒ Q 组合成 A ∧ B ⇒ Q，假设一个不丢；Q 只有在 A、B 都解除时才能报告；丢掉 A 不可靠 | 结论编号一致 |
| `PFAssure.external_not_dropped`、`PFAssure.derive_keeps_ext`、`PFAssure.circular_unsound` | 外部证据在报告与依赖中都不会被吞掉；循环依赖不给出保证 | — |
| `PFAssure.vle_not_total`、`PFAssure.model_proof_vs_tests`、`PFAssure.no_faithful_level` | 多维证据是偏序不是全序；函数模型的全称证明与真实程序的有限测试不可比较；不存在忠实反映偏序的一维等级 | 维数 ≥ 2 |
| `PFAssure.level_separation`、`PFAssure.axiom_closed_not_real` | 逻辑闭合、显式前提、精化、部署四层互不蕴含；公理闭合的有效主张仍可不成立 | — |
| `PFAssure.mono_report`、`PFAssure.widen_loses` | 增加证据保持报告与外部证据清单；放宽范围或增加假设可能失去保证 | — |
| `PFAssure.report_full_sound_checked`、`PFAssure.report_cond_lists`、`PFAssure.full_vacuous` | 计算得到的 `Full` 在 Checked 与 Derived 证据都可靠时给出主张成立（无派生历史时 Derived 可靠是前提，见下一行 PFCert）；`ConditionalOn` 恰好列出用到的外部证据；`Full` 还需非空 | — |
| `AssureMatrix.nginx_envoy_incomparable`、`AssureMatrix.envoy_nginx_level_lossy`、`AssureMatrix.report_env_none` | assurance 矩阵中 nginx 与 Envoy 的证据不可比较，取最低的等级有损；`EnvoyPair.pair_ngx_env` 的报告剩下两条精化、一条部署假设 | — |
| `PFCert.valid_history_derived_ok`、`PFCert.circular_not_history` | 有效派生历史（每步只用之前的状态）加可靠的基础证据 ⇒ 派生证据可靠；循环派生不是有效历史 | 基础证据可靠 |
| `PFCert.cert_full_sound`、`PFCert.computed_full_unsound` | 认证的 `Full` 只需 Rocq 检查的部分可靠；只计算得到的 `Full` 可以不可靠 | Checked 证据可靠 |
| `PFCert.cert_cond_trace`、`PFCert.src_split_partition` | `ConditionalOn` 的每个外部证据都能沿依赖追溯；外部证据按 Rocq、外部工具、人工与环境三种来源划分 | — |
| `PFCert.intended_holds`、`PFCert.holds_not_intended`、`PFCert.report_blind_to_intent` | 实现满足规范与规范充分表达想要的性质分开：两者合起来才给出想要的性质，报告看不出充分性 | 充分性 |
| `AssureMatrix.na_zero_vs_applicable` | 「不适用」读作零证据与只取适用维度的两种取最低只在规约核心与缓存上不同 | — |
| `AssureAudit.audit_summary_values`、`AssureAudit.reconcile_levels`、`AssureAudit.audit_sd` | 六类语义层十三份认证报告：只有模型层主张到 `Full`；与 assurance 等级一致之处与差异；SD 的充分性待外部审阅 | 登记的外部证据 |
| `PFEvidence.finite_support_general`、`PFEvidence.supported_not_established`、`PFEvidence.cert_status_sound` | 有限支持推不出全称命题；依赖 Supported 证据的报告被标记，这些证据始终需要信任 | — |
| `PFEvidence.str_le_sound`、`PFEvidence.obs_not_full`、`PFEvidence.obs_goal_transfer` | 精化强度的蕴含格及其严格性；只经过观察的目标在观察等价下迁移 | — |
| `PFEvidence.nv_unknown_both`、`PFEvidence.nonvac_false_not_empty` | 没有非空见证不等于范围为空 | — |
| `PFUnify.unified_assurance`、`PFUnify.unified_instance` | 统一安全保证：认证的模型保证加覆盖与保持推出具体系统安全，迁移条件是报告中列出的外部假设；全部前提可同时满足 | 外部假设清单 |
| `PFUnify.cert_partial_sound`、`PFUnify.route_residual_iff` | 未完成的证明在剩余义务下给出保证；与 PF-II 的路线剩余义务一致 | 剩余义务 |
| `PFUnify.five_closed_intended`、`PFUnify.five_separation` | 逻辑、充分性、精化、证据、部署五维都闭合才推出想要的性质；任何一维可以单独失败 | — |
| `AssureAudit.audit_v2_diff`、`AssureAudit.audit_open_by_dim`、`AssureAudit.audit_five_values` | 重算的审计报告与 PA-II 的差异；按维度列出的未履行前提；没有一份证书五维全部闭合 | 登记的外部证据 |
| `PFClosure.q1_failure_not_unsafe`、`PFClosure.q4_discharged_not_trustworthy`、`PFClosure.q7_no_single_level` | 研究问题的闭合：证明失败不推出不安全；义务完成仍需有效性与非空性；单一等级不能完整表达可信程度 | — |
