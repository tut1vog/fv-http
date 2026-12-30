# 证明与证伪（PF）：第五阶段报告（PF41–PF50）Profile 证据与安全保证

> **已退役。** 本阶段的 `theories/ProfileAssure.v` 随 Profile 证明移出 HEAD，由[固定提交](history.md)保存。PF 的其余各阶段不依赖它。

问题：fv-http 已有的闭源 Profile 证据，能支持 PF 理论中的哪些安全保证？本阶段不重建 Profile 理论，而是写一个连接模块，把 `UpperEvidence`、`Approximation`、`Candidates`、`BestApprox`、`ImplContract` 中已有的结论，经 PF 的 `Sys`、`Covers`、`safe_transfer`、证据状态等接到 PF 的迁移与一致性理论上。同时完成 PF-IV 审查提出的 PF-F03。

| 文件 | 内容 |
| --- | --- |
| `theories/ProfileAssure.v` | PF41–PF49 连接模块：同时引用 Profile 模块与 PF 模块 |
| `theories/PFExpress.v` | PF-F03：精确表达与单向性质保持的区别（通用 PF 理论，不依赖 HTTP） |

依赖方向是单向的：`ProfileAssure.v` 引用 PF 模块与 Profile 理论；PF 文件不引用它，也不引用任何 HTTP 模块。`scripts/check-pf.sh` 检查：

- PF 文件与 `ProfileAssure.v` 的全部结论都闭合；
- PF 文件只依赖 PF 文件；
- `ProfileAssure.v` 确实同时引用了 PF 模块与 `UpperEvidence`；
- 本文引用的名字都存在。

## 1. 观察空间（PF41、PF49）

每一条结论都只关于下面三个系统之一：

| 系统 | 轨迹 | 允许 |
| --- | --- | --- |
| `ProfileAssure.acc_sys I` | 输入字节串 | 实现 `I` 接受该输入（接受语言） |
| `ProfileAssure.prof_sys p` | 输入字节串 | 参考解析器 `spec p` 接受该输入（`ProfileAssure.prof_sys_spec`） |
| `ProfileAssure.parse_sys I` | （输入，解析结果） | `I` 在该输入上给出这个接受结果 |

从解析轨迹到接受轨迹的观察映射 `ProfileAssure.obs_acc` 取输入，是精确的（`ProfileAssure.parse_accept_exact`）。系统级（连接、下游组件、部署）不在这里建模，没有任何结论关于它。

## 2. PF42：`Upper` 就是 PF 的覆盖

- `Upper I p`（`I` 接受的输入都被 `p` 接受）恰好是 PF 的 `Covers`，观察映射取恒等（`ProfileAssure.upper_covers`）。
- 因此 profile 上的安全迁移到实现的接受语言（`ProfileAssure.upper_safe_transfer`，证明经 `PFTransfer.safe_transfer`）。
- 反过来，`Upper` 恰好是「`p` 上的每个接受层安全性质都迁移到 `I`」（`ProfileAssure.upper_iff_transfer`）。
- 在解析层，只有拉回的性质（只依赖输入的性质）随 `Upper` 迁移（`ProfileAssure.parse_pull_transfer`）。

**接受行为覆盖的限制（审查要求二）。** `ProfileAssure.accept_not_parse`（实例 `ProfileAssure.accept_not_parse_strict`）给出 `flipped p`：它与 `spec p` 接受同一语言，只把「之后是否关闭连接」取反。它满足：

- `Upper (flipped p) p`，接受层覆盖成立；
- 解析层不覆盖；
- 「解析结果等于 `spec p` 的结果」在 `spec p` 的解析层安全，在 `flipped p` 上被违反；
- 这个性质经 `obs_acc` 不可观察，也不能写成任何接受层性质的拉回（经 `PFTransfer.not_observable_no_factor`）。

所以 Accept_R ⊆ Accept_P 只能解释为接受语言的覆盖，不能解释为完整解析语义或执行轨迹的覆盖。

## 3. PF43–PF44：观察一致性与合同证据

- **观察一致不给出覆盖**（`ProfileAssure.consistency_no_cover`，基于 `UpperEvidence.consistency_not_coverage`）：`no_root` 的探针回答与推断出的 profile 一致，这个 profile 对性质 P0（「被 strict 接受」）安全，`no_root` 却在 `w_skip` 上违反 P0。所以「观察一致的 profile 安全 ⇒ 实现安全」不成立（`ProfileAssure.consistency_no_transfer`）。这是 PF-IV 中「模型安全、系统违反」在 Profile 中的实例。
- **合同作为显式的迁移前提。**
  - 有界合同 `Contract all_inputs I b` 给出覆盖，从而 `b` 上的安全迁移到 `I`（`ProfileAssure.contract_transfer`）。
  - 实现在可接受类中时，推断结果上的安全迁移到 `I`（`ProfileAssure.class_transfer`，经 `UpperEvidence.class_inference`）。
  - 合同类 `HContract b` 中，推断结果与合同界限上的安全等价，并迁移到 `I`（`ProfileAssure.hcontract_transfer`、`ProfileAssure.hcontract_transfer_bound`）。
- **探针检查不能省。** `no_root` 有界限为 `pskip` 的合同，`pskip` 上的安全确实迁移到 `no_root`，但它不通过 24 个探针检查，不在 `HContract` 中。推断出的 profile 安全，`no_root` 却违反（`ProfileAssure.probe_check_needed`）。合同界限可靠，推断结果不可靠，两者需要分别的证据。

## 4. PF45–PF46：候选集合作为相容世界（审查要求三）

- 候选 profile 是世界：框架 `ProfileAssure.cand_frame` 的世界是 profile，目标是「该 profile 上安全」。证据状态 `ProfileAssure.cand_ev` 每个探针观察一条断言（`ProfileAssure.factsE_ev_list`）。
- 证据状态可满足 ⇔ 推断返回一致结果（`ProfileAssure.cand_sat_iff`，经 `UpperEvidence.obs_consistent_iff_infer`）；PF 的保证 ⇔ 所有候选安全（`ProfileAssure.cand_entails_iff`）；某个 profile 是正确世界 ⇔ 它与观察一致（`ProfileAssure.cand_valid_iff`）。

**三种保证责任（第六阶段更正，PF-F04）。** C1、C2、C3 不是三个相互独立的必要条件：C2 ⇒ C1（`ProfileAssure.c2_c1`），迁移定理只用 C2 ∧ C3（`ProfileAssure.candidate_assurance`）。三者的区别在于各自承担的证明责任，以及缺了哪一个会出什么问题：

| 条件 | 定义 | 责任 |
| --- | --- | --- |
| C1 | `ProfileAssure.C1`：候选集合非空 | 排除空真 |
| C2 | `ProfileAssure.C2` = `UpperRepresented`：某个候选覆盖实现 | 实际覆盖，把模型连到实现 |
| C3 | `ProfileAssure.C3`：所有候选在性质上安全 | 模型层的安全 |

- 正面结论：C2 ∧ C3 ⇒ 实现安全（`ProfileAssure.candidate_assurance`）。C1 不是额外前提：C2 已经蕴含它（`ProfileAssure.c2_c1`），此时 PF 意义下的保证非空（`ProfileAssure.candidate_assurance_nv`）。单独列出 C1，是因为在没有覆盖证据时，它仍是能单独检查的一项（候选集合是否为空可以计算），而它不成立时 C3 是空真的。
- C1 ∧ C3 不够，缺少 C2 时实现可以违反（`ProfileAssure.c1_c3_not_c2`，`no_root`）。
- 没有 C1 时 C3 对任何性质都成立，包括处处为假的性质（`ProfileAssure.no_c1_vacuous`，经 `PFCons.unsat_entails_all`）；具体实例里实现确实违反该性质（`ProfileAssure.vacuous_example`）。
- C1 ∧ C2 不够，C3 必须单独建立（`ProfileAssure.c3_needed`）。

**候选的三值结论。** `ProfileAssure.CJudge` 有三种结论：所有候选安全、所有候选违反、未决。

- 「所有候选违反」要迁移到实现，需要下界：profile 接受的输入实现都接受。这对应 PF 的 `Reflects`（`ProfileAssure.lower_reflects`、`ProfileAssure.lower_violation_transfer`，经 `PFTransfer.violation_transfer`）。
- C2 加下界时三值结论可靠（`ProfileAssure.cjudge_sound`）。
- 只有 C2 时，「所有候选违反」可以是虚假反例：拒绝一切的解析器被所有 profile 覆盖，对任何性质空真地安全（`ProfileAssure.cviolated_upper_not_enough`，经 `PFTransfer.safe_empty`）。

## 5. PF47–PF48：证据一致性与保证单调性

- 观察证据的合并就是 PF-III 的 `mergeE`（`ProfileAssure.merge_cand`，经 `Candidates.cand_app`、`PFCons.mergeE_facts`）。
- **分别一致、合并不一致**：E1 = 探针 0 被接受，E2 = 探针 0 被拒绝。两者各有候选（lenient、strict），合并后没有候选，于是蕴含 False（`ProfileAssure.pf47_jointly_unsat`）。这样的证据不可能来自同一个实现（`ProfileAssure.pf47_not_one_impl`）。反过来，`ProfileAssure.true_obs_joint` 说的是一个有前提的结论（第六阶段更正，PF-F05）：若实现 `I` 的全部探针观察 `E_box (oracle_of I)` 已经有一个相容候选（C1），那么它的任意两个子集合并后仍可满足。它不说「同一实现的真实观察总是联合一致」：
  - 前提 C1 是关于全部观察的，不能从两个子集各自可满足推出；
  - 观察之间相容，也不等于当前 Profile 语言能表达实现：`no_root` 的全部探针观察有相容的候选（推断出的 profile），所以 C1 成立，这条定理适用；但没有任何 profile 覆盖 `no_root` 的接受语言，C2 不成立（`ProfileAssure.consistency_no_cover`、`ProfileAssure.c2_lost`）。相容性是证据之间的性质，可表达性是 Profile 语言相对实现的性质，两者要分别建立。
- **单调性**：增加证据只缩小候选集合，所以 C3 保持（`ProfileAssure.c3_monotone`；PF 形式 `ProfileAssure.c3_monotone_pf`，经 `PFCons.merge_entails_l`）。
- **非空性可能丢失**：加入冲突证据后保证变成空真（`ProfileAssure.nv_lost`）。
- **C2 也可能丢失**：
  - 没有证据时，`pskip` 覆盖 `no_root`；
  - 加入 `no_root` 自己的真实探针回答后，所有覆盖它的候选都被排除（`ProfileAssure.c2_lost`）。
  - C2 在新证据下保持的一般条件是：覆盖候选与新证据相容（`ProfileAssure.covercand_app`）。
  - 所以真实的证据可以排除过近似的候选。C3 单调，C2 不单调。

## 6. PF-F03：精确表达与单向保持（`PFExpress.v`）

- 精确表达 `PFExpress.Expresses`：在允许轨迹上 P_R ⇔ P_M ∘ alpha。
- 精确表达 ⇔ 保持 ∧ 反射（`PFExpress.expresses_preserves`、`PFExpress.preserves_reflects_expresses`）。
- 保持不蕴含精确表达（`PFExpress.preserves_not_expresses`）。
- 实例：轨迹 0、1、2，观察只说明是否为 0，具体性质是「不是 1」。
  - 这个性质不可观察，也不可精确表达（`PFExpress.not1_not_observable`、`PFExpress.not1_not_expressible`）；
  - 但「观察为 0」是它的非空充分保证（`PFExpress.is_zero_preserves`、`PFExpress.is_zero_nonvacuous`）；
  - 这个保证对模型覆盖的那部分行为迁移安全（`PFExpress.unexpressible_but_transferable`，经 `PFTransfer.safe_transfer`）。
- 不可表达带来的限制是另一回事：整个系统不安全，任何被模型证明安全的抽象性质都不能保持到它（`PFExpress.unexpressible_whole_unsafe`）。
- [`pf-v4.md`](pf-v4.md) 第 8 节中把精确表达写成必要条件的句子已更正。

## 7. PF49–PF50：保证边界与统一保证矩阵

`ProfileAssure.pf49_boundary` 把边界收在一条定理里：接受层安全随 `Upper` 迁移；解析层只有拉回性质迁移；存在接受层覆盖成立而解析层性质被违反的实例；观察一致的安全 profile 仍允许实现违反。

**保证矩阵。** 每一行：Profile 证据、得到的 PF 条件、能迁移的结论、所在观察空间。

| Profile 证据 | PF 条件 | 能迁移的结论 | 观察空间 | 定理 |
| --- | --- | --- | --- | --- |
| `Upper I p` | `Covers` | p 上的安全 ⇒ I 上的安全 | 接受语言 | `ProfileAssure.upper_safe_transfer` |
| `Upper I p` | `Covers`（经精确的 `obs_acc`） | 只依赖输入的解析层性质 | 解析层（拉回） | `ProfileAssure.parse_pull_transfer` |
| `Upper I p` | 不给出解析层覆盖 | 解析结果的性质不迁移 | 解析层 | `ProfileAssure.accept_not_parse` |
| `ObsConsistent I p` | 不给出 `Covers` | 无 | 接受语言 | `ProfileAssure.consistency_no_cover` |
| `Contract all_inputs I b` | `Covers` | b 上的安全 ⇒ I 上的安全 | 接受语言 | `ProfileAssure.contract_transfer` |
| `HContract b I` + 推断一致 | `Covers`（推断结果等价于 b） | 推断结果上的安全 ⇒ I 上的安全 | 接受语言 | `ProfileAssure.hcontract_transfer` |
| 可接受类成员 + 推断一致 | `Covers` | 同上 | 接受语言 | `ProfileAssure.class_transfer` |
| 候选集合：C2 ∧ C3 | 有一个覆盖的正确世界，所有世界安全 | 实现安全，保证非空 | 接受语言 | `ProfileAssure.candidate_assurance_nv` |
| 候选集合：C1 ∧ C3 | 只有可满足，没有实际覆盖 | 无 | 接受语言 | `ProfileAssure.c1_c3_not_c2` |
| 候选集合全部违反 + 下界 | `Reflects` | 实现违反（构造见证） | 接受语言 | `ProfileAssure.lower_violation_transfer`、`ProfileAssure.cjudge_sound` |
| 候选集合全部违反，只有上界 | 只有 `Covers` | 无（虚假反例） | 接受语言 | `ProfileAssure.cviolated_upper_not_enough` |
| 增加观察证据 | 证据状态合并 | C3 保持；C1、C2 可能丢失 | 候选世界 | `ProfileAssure.c3_monotone`、`ProfileAssure.nv_lost`、`ProfileAssure.c2_lost` |

**边界。**

1. 本阶段的全部结论都关于接受语言或只依赖输入的解析层性质。走私相关的性质（请求边界、剩余字节、连接是否关闭）是解析层性质，`Upper` 不迁移它们；需要 Profile v2 的扩展契约或实现层的精化（如 `ImplDecide.c_req_refines`），不在本阶段范围内。
2. C2（实际覆盖）不能由有限观察建立（`UpperEvidence.consistency_not_coverage`），只能来自合同、可接受类等外部证据。PF 理论说明了它承担的逻辑责任，但不提供它。
3. 系统级保证（多组件、连接、部署）没有在这里建模。

**PF-VI（下一阶段，已调整）。** 原计划是统一理论与阶段闭合：把 PF01–PF49 的结论整理成一份统一的可信保证理论，回答最初的问题，并决定哪些方向留作外部义务。 第六阶段审查后改为：PF-VI / PA-I 先统一保证的表示（[`pf-v6.md`](pf-v6.md)），PF-VII / PA-II 审计具体 HTTP 定理，PF-VIII 统一与闭合。
