# 证明与证伪（PF）：第六阶段报告（PF51–PF60）证明保证的统一表示（PA-I）

问题：一条 Rocq 定理全部通过之后，真实系统到底得到了什么保证？前五个阶段分别回答了证伪、诊断、一致性、迁移和 Profile 证据各自的一部分。本阶段把它们统一成一种保证表示：每条结论写成一个**主张**，它的前提按种类登记为**假设**，假设由**证据**解除，组合时不丢假设，报告时把逻辑闭合、显式前提、精化、部署四层分开写。Proof Assurance（PA）并入 PF，沿用 PF 编号：本阶段即 PF-VI / PA-I。

本阶段不改写已有的 HTTP 证明。`AssureMatrix.v` 只引用已有定理，把它们包装成主张。

| 文件 | 内容 |
| --- | --- |
| `theories/PFAssure.v` | PF51–PF59：主张、证据、假设、范围、依赖、组合、证据偏序、可信基、单调性、报告（通用 PF 理论，只依赖 Stdlib，不依赖 HTTP） |
| `theories/AssureMatrix.v` | PF60 连接模块：把 [`assurance.md`](assurance.md) 的四层、多维证据矩阵和三条已有配对定理映射到 `PFAssure` |

依赖方向是单向的：`AssureMatrix.v` 引用 `PFAssure` 与 HTTP 模块；PF 文件不引用它。`scripts/check-pf.sh` 检查两者的全部结论闭合（本阶段 99 条，PF 合计 548 条）、`AssureMatrix.v` 确实引用 `PFAssure`、本文引用的名字都存在。

同时完成 PF-V 审查提出的两项更正：PF-F04、PF-F05（第 8 节）。

## 1. PF51：保证主张

一条主张 `PFAssure.Claim` 有五个分量：

- 对象类型 `cobj`；
- 范围 `cscope`：三个谓词，分别是输入范围、配置范围、语义范围（`PFAssure.Scope`）；
- 目标 `goal : cobj -> Prop`；
- 假设 `hyps`：一组假设编号；
- 结论编号 `cid`：其他主张引用它时用这个编号。

- 主张成立 `PFAssure.Holds`：范围内的每个对象满足目标。
- 主张有效 `PFAssure.Valid den`：在假设的解释 `den` 下，全部假设成立 ⇒ 主张成立。Rocq 定理给出的正是有效性，不是成立。没有假设时两者相同（`PFAssure.valid_closed`）。
- 结论编号与结论一致 `PFAssure.Coherent den c`：`den (cid c) ↔ Holds c`。组合与依赖都要求它。

## 2. PF52–PF53：证据与假设

**证据的三种方式**（`PFAssure.Mode`）：

| 方式 | 含义 | 谁保证 |
| --- | --- | --- |
| `Checked` | 由 Rocq 证明项解除 | 内核 |
| `External` | 由实测、评审、部署确认等解除 | 不由内核保证，只能声明 |
| `Derived l` | 由另一条已报告的主张解除，`l` 是那条主张用到的外部证据 | 那条主张 |

- 一个解除状态可靠（`PFAssure.Sound`），当且仅当三种方式各自可靠（`PFAssure.sound_split`）。Rocq 能检查的只有 `Checked` 那一部分。
- 外部证据不会被吞掉：解除某个假设时用到的 `External` 证据，一定出现在 `PFAssure.ext_used` 里（`PFAssure.external_not_dropped`、`PFAssure.ext_used_spec`）；经 `Derived` 间接用到的也在（`PFAssure.ext_used_in`）。

**假设的四种**（`PFAssure.Kind`）：`KLogic`（逻辑公理）、`KPremise`（显式前提）、`KRefine`（模型与实现的精化）、`KEnv`（部署环境）。

- 剩余义务 `PFAssure.residual`：还没有解除的假设（`PFAssure.residual_spec`）。剩余为空，当且仅当每个假设都已解除（`PFAssure.residual_nil_iff`）。
- 主张有效、解除状态可靠、剩余为空 ⇒ 主张成立（`PFAssure.reported_holds`）。剩余不空时，需要剩余假设本身成立（`PFAssure.residual_holds`）。
- 剩余不空就报告是不可靠的：有效的主张、可靠的解除状态，剩余的假设为假，主张不成立（`PFAssure.residual_unsound`）。

## 3. PF54：范围与非空性

- 收窄范围保持成立与有效，三个分量各自都可以收窄（`PFAssure.narrow_holds`、`PFAssure.narrow_valid`、`PFAssure.narrow_input`、`PFAssure.narrow_config`、`PFAssure.narrow_sem`）。
- 放宽范围不保持：有成立的主张，放宽后不成立（`PFAssure.widen_unsound`）。所以引用一条定理时，三个范围都要随结论一起写出。
- 非空性 `PFAssure.NonVac`：范围里至少有一个对象。范围为空时任何目标都成立，包括 `False`（`PFAssure.vacuous_holds`、`PFAssure.vacuous_false`）。非空时，成立给出一个范围内满足目标的对象（`PFAssure.nonvac_witness`）。这是 PF-III 空真问题在主张层面的形式。

## 4. PF55–PF56：依赖与组合

**依赖**（`PFAssure.Depends`）：主张 c 的假设里有主张 c′ 的结论编号。

- 若 c′ 有效、结论编号一致、在它自己的解除状态下已报告，就可以把 `cid c′` 以 `Derived` 方式加进 c 的解除状态，仍然可靠（`PFAssure.derive_sound`）。
- c 的剩余义务相应减少（`PFAssure.derive_residual`、`PFAssure.derive_discharges`）。
- c′ 用到的外部证据随之出现在 c 的 `ext_used` 里（`PFAssure.derive_keeps_ext`）。
- **循环依赖不给出保证**：p ⇒ q 与 q ⇒ p 都有效、互相依赖、在互相解除的状态下剩余都为空，但 p、q 都为假，两条主张都不成立，这个解除状态也不可靠（`PFAssure.circular_unsound`）。

**组合**（审查要求二）。串联组合 `PFAssure.chain c1 c2`：c1 是 A ⇒ P，c2 是 B ∧ P ⇒ Q，组合后的假设是 A 加上 B 中除 P 以外的部分，结论是 Q。

| 定理 | 内容 |
| --- | --- |
| `PFAssure.chain_valid` | c1、c2 有效且 c1 的结论编号一致 ⇒ 组合有效 |
| `PFAssure.chain_hyps_iff`、`PFAssure.chain_keeps_hyps` | 组合的假设恰好是 A 与 B∖P：一个都不丢 |
| `PFAssure.chain_residual` | 组合的剩余 = c1 的剩余 ++（c2 的剩余去掉 P） |
| `PFAssure.chain_report_needs` | 组合的剩余为空，需要 A 与 B∖P 全部已解除 |
| `PFAssure.drop_unsound` | 丢掉 A 不可靠：A ⇒ P 与 B ∧ P ⇒ Q 都有效，B 真、A 假、Q 假，串联组合有效，而丢掉 A 的 B ⇒ Q 不有效 |

这就是「Q 只有在 A 与 B 都已解除时才能报告」的形式。

并联组合 `PFAssure.pconj`：假设取并集，剩余是两边剩余之和（`PFAssure.pconj_valid`、`PFAssure.pconj_hyps`、`PFAssure.pconj_residual`、`PFAssure.pconj_holds`）。并联的结论要拆回一边，需要另一边非空（`PFAssure.pconj_holds_l`）。

## 5. PF57：证据是偏序，不是全序（审查要求一）

证据写成多维向量 `PFAssure.Vec`，按分量比较（`PFAssure.vle`）。

- `vle` 是偏序（`PFAssure.vle_refl`、`PFAssure.vle_trans`、`PFAssure.vle_antisym`），不是全序（`PFAssure.vle_not_total`）。
- 审查举的三对不可比较的证据，按维度（严格性、范围、独立性）写成向量，都已证明不可比较：

| 一方 | 另一方 | 定理 |
| --- | --- | --- |
| 有限范围的机器证明 `PFAssure.ev_finite_proof` = [4; 1; 1] | 更大范围的观察 `PFAssure.ev_wide_observation` = [1; 3; 2] | `PFAssure.finite_proof_vs_observation` |
| 函数模型上的全称证明 `PFAssure.ev_universal_model` = [4; 4; 1] | 真实程序的有限测试 `PFAssure.ev_real_tests` = [2; 1; 3] | `PFAssure.model_proof_vs_tests` |
| 源码精化证明 `PFAssure.ev_source_refinement` = [4; 3; 0] | 部署配置的独立确认 `PFAssure.ev_deploy_confirmation` = [1; 1; 3] | `PFAssure.refinement_vs_deployment` |

向量里的具体数字是示意；定理说的是这种形状的证据之间没有先后。

**工程等级是有损的分类。** `PFAssure.level` 取各维度的最小值，也就是 [`assurance.md`](assurance.md) 第 4、5 节的「取最低」。

- 它单调（`PFAssure.level_mono`），且不超过任何一维（`PFAssure.level_lower`）。
- 它不反映顺序：等级有先后，向量却不可比较（`PFAssure.level_not_reflect`）。
- 更强的结论：维数至少为 2 时，不存在任何函数 f 使得 a ≤ b ⇔ f a ≤ f b（`PFAssure.no_faithful_level`）。否则按分量的顺序就成了全序。

所以 L1–L4、E1–E4 这类编号保留为工程分类，用来回答「一条结论最弱在哪一环」；比较两份证据的强弱，要看多维向量，而且可能比较不出来。

## 6. PF58：可信基的四层（审查要求三）

公理闭合不是现实闭合。对一条主张和一个解除状态，四层分开判断（`PFAssure.closed_at`）：

| 层 | 定义 | 由什么检查 |
| --- | --- | --- |
| 逻辑闭合 | `PFAssure.LogicClosed`：没有 `KLogic` 假设剩下 | `Print Assumptions`，由脚本做，不是定理的内容 |
| 显式前提 | `PFAssure.PremiseClosed`：`KPremise` 假设全部解除 | 其他定理，或外部证据 |
| 精化 | `PFAssure.RefineClosed`：`KRefine` 假设全部解除 | 实现层证明（VST 等），或外部证据 |
| 部署 | `PFAssure.EnvClosed`：`KEnv` 假设全部解除 | 只能是外部证据 |

- 四层全部闭合，当且仅当剩余为空（`PFAssure.closed_all_residual`）；此时主张成立（`PFAssure.four_levels_holds`）。
- **四层互不蕴含**：对每一层，都有一个实例，这一层不闭合、其余三层闭合、目标为假（`PFAssure.level_separation`）。
- 特例：逻辑闭合、主张有效、解除状态可靠，主张仍不成立（`PFAssure.axiom_closed_not_real`）。「Closed under the global context」只说明第一层。

## 7. PF59：保证的单调性

- 增加证据（扩大解除状态）：剩余缩小（`PFAssure.mono_residual`），每一层的闭合保持（`PFAssure.mono_closed`），已报告的保持（`PFAssure.mono_report`），已用到的外部证据仍然列出（`PFAssure.mono_external_kept`）。
- 增加假设或放宽范围可以失去保证（`PFAssure.add_hyp_loses`、`PFAssure.widen_loses`）。
- 与 PF-V 对照：这里的单调是对**解除状态**而言。PF-V 中 C2 不单调（`ProfileAssure.c2_lost`），是因为新证据改变了候选集合本身，不是在解除已有的假设。

## 8. 报告格式与 PF60：映射到 assurance.md

**报告**（`PFAssure.Report`）由主张和解除状态计算（`PFAssure.report`），字段就是审查要求的十项：

| 字段 | 含义 |
| --- | --- |
| `r_claim` | 主张 |
| `r_sem` | 语义范围 |
| `r_impl` | 实现范围（输入与配置范围） |
| `r_logic` | 逻辑假设 |
| `r_refine` | 精化假设 |
| `r_external` | 用到的外部证据 |
| `r_nonvac` | 非空性 |
| `r_transfer` | 是否依赖模型到实现的迁移（有 `KRefine` 假设） |
| `r_remaining` | 剩余义务 |
| `r_final` | 最终保证：`Full`、`ConditionalOn l`、`Open l` |

- `Full`：剩余为空，且没有用到外部证据（`PFAssure.report_full`）。此时主张成立需要 Rocq 检查的部分可靠，以及 `Derived` 证据可靠（`PFAssure.report_full_sound_checked`；全部证据可靠时见 `PFAssure.report_full_sound`）。第七阶段更正（PF-F06）：`DerivedOK` 是这条定理的前提，计算得到的 `Full` 本身不保证它；只有带可检查派生历史的证书才把它变成定理（`PFCert.cert_derived_ok`、`PFCert.cert_full_sound`），见 [`pf-v7.md`](pf-v7.md) 第 1–2 节。
- `ConditionalOn l`：剩余为空，`l` 恰好是用到的外部证据，且非空（`PFAssure.report_cond_exact`、`PFAssure.report_cond_lists`）。
- `Open l`：剩余不空，`l` 就是剩余义务（`PFAssure.report_open_iff`、`PFAssure.report_open_lists`）。
- 最终保证还要求非空：`Full` 的报告可以属于空范围上的假目标（`PFAssure.full_vacuous`）；`Full` 加非空才给出成立与范围内的见证（`PFAssure.certified_sound`）。

**PF60：`AssureMatrix.v`。**

1. **四层。** [`assurance.md`](assurance.md) 第 0.1 节的逻辑、规范、实现、部署对应 `KLogic`、`KPremise`、`KRefine`、`KEnv`（`AssureMatrix.layer_kind_bij`）。这只是标签之间的一一对应，有一处不完全重合：「规范」层问的是 Rocq 定义是否表达了想要的性质，这是主张的 `goal` 本身是否选对，不是任何一个假设能登记的；映射把它记作显式前提，是为了让它出现在报告里。
2. **多维矩阵。** 第 5 节 S/M/I/V/C/R 表的十三行原样写成向量，「–」记为 `None`（`AssureMatrix.row_nginx` 等）。比较和取最低时把「–」读作 0，即没有该维证据（`AssureMatrix.vec_na_as_zero`；第七阶段更正 PF-F07：「不适用」与「零证据」分开命名，只取适用维度的是 `AssureMatrix.level_applicable`，见 [`pf-v7.md`](pf-v7.md) 第 3 节）。
   - nginx 与 Envoy、Node 与 Pingora、curl 与 Envoy 不可比较（`AssureMatrix.nginx_envoy_incomparable`、`AssureMatrix.node_pingora_incomparable`、`AssureMatrix.curl_envoy_incomparable`）；HAProxy 按分量不高于 nginx（`AssureMatrix.haproxy_le_nginx`）。
   - 每行取最低的结果见 `AssureMatrix.levels`。Envoy 的等级低于 nginx，但 Envoy 的向量并不低于 nginx（`AssureMatrix.envoy_nginx_level_lossy`）：等级比较出来的先后，向量上不成立。
   - 第 4 节「X → Node.js：L1（前端）/ L3（后端）」取最低是 L1（`AssureMatrix.node_pair_grade`）。
   - 注意：矩阵的 0–4 刻度与第 4 节的 L1–L4 不是同一把尺子，这里只形式化了「取最低」这个运算。
3. **已有定理包装成主张**（不修改原定理）：

| 主张 | 原定理 | 假设与种类 |
| --- | --- | --- |
| `AssureMatrix.claim_env` | `EnvoyPair.pair_ngx_env` | 100 真实 Envoy ∈ `envoy_be`（精化）；101 真实 nginx 的写出是模型 `ngx_fwd_set ex` 的写出（精化）；102 部署的 `proxy_set_header` 不碰分帧头（部署） |
| `AssureMatrix.claim_go` | `GoPair.pair_ngx_go` | 200 真实 Go ∈ `go_be`（精化）；101、102 同上 |
| `AssureMatrix.claim_writer`、`AssureMatrix.claim_back` | `NgxTomcat.ngx_front_vis_ok`、`Refine.compose` 与 `EnvoyReq.envoy_faithful` | 写出一步的结论 110 是后端一步的显式前提 |

   - 没有任何证据时，Envoy 主张的报告是 `Open [100; 101; 102]`，其中两条是精化、一条是部署，逻辑假设为空（`AssureMatrix.report_env_none`）。
   - 只有 Envoy 的测试证据时还剩 101、102（`AssureMatrix.report_env_tests`）；三条都由外部证据解除时是 `ConditionalOn [100; 101; 102]`（`AssureMatrix.report_env_deploy`）。
   - Go 没有实测，它的精化假设 200 留在剩余里，部署层与逻辑层闭合（`AssureMatrix.report_go_deploy`）。
   - 串联组合与直接定理给出同样的假设集合（`AssureMatrix.composite_valid`、`AssureMatrix.composite_report`）。把写出一步作为 `Derived` 证据解除 110 之后，它用到的外部证据 101、102 出现在后端一步的报告里（`AssureMatrix.composite_derived`）。
   - 四份报告都不是 `Full`：剩下的是精化与部署，不是逻辑。这正是 [`assurance.md`](assurance.md) 第 4 节等级列所说的情形。

## 9. PF-F04、PF-F05：对第五阶段的更正

- **PF-F04.** C1、C2、C3 不是三个相互独立的必要条件：C2 ⇒ C1（`ProfileAssure.c2_c1`），迁移定理只用 C2 ∧ C3（`ProfileAssure.candidate_assurance`）。三者改述为三种不同的保证责任：C1 排除空真，C2 把模型连到实现，C3 给出模型层的安全。[`pf-v5.md`](pf-v5.md) 第 4 节、`theorems.md`、`theory-guide.md` 中的相应句子已更正。
- **PF-F05.** `ProfileAssure.true_obs_joint` 的前提是 C1 与「两组观察都是全部观察 `E_box (oracle_of I)` 的子集」。正确的读法是：全部观察已有相容候选时，它的任意两个子集联合可满足。观察相容也不等于当前 Profile 语言能表达实现：`no_root` 的观察有相容候选，却没有候选覆盖它（`ProfileAssure.consistency_no_cover`）。[`pf-v5.md`](pf-v5.md) 第 5 节已更正。

## 10. 边界

1. `PFAssure` 只给出保证的**表示**和它的代数性质。一个假设是否真的被某份外部证据解除，理论内不能检查，只能记作 `External` 并在报告里列出。
2. 逻辑闭合由 `Print Assumptions` 检查，不是 `PFAssure` 的定理内容；`KLogic` 只是让报告能写出这一层。
3. 证据向量的维度和数值是人为设定的。定理说明的是偏序的形状（不全序、取最低有损），不说明某个具体数值是否合理。
4. `AssureMatrix.v` 只包装了三条配对定理和第 5 节的矩阵。仓库里其余定理还没有写成主张。逐条审计具体 HTTP 定理的假设与种类，是 PF-VII / PA-II 的任务。
5. 规范层（Rocq 定义是否表达了想要的性质）在这个表示里没有对应物，见第 8 节第 1 点。

**下一阶段。** PF-VII / PA-II：对具体 HTTP 定理做保证审计，逐条给出第 8 节格式的报告。PF-VIII：统一与闭合。
