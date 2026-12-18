# Profile v1：依赖、可信基与回归基线（BH07、BH08）

本文整理闭源实现 profile 推断（AA–BH，`docs/profile-inference.md`）的核心定理依赖、可信基和尚未解决的假设，并说明冻结的 Profile v1 基线。前提分类沿用 [`trusted-base.md`](trusted-base.md) 的四类：Proved、Model、External、Unresolved。

本项目只做形式化证明和模型中的见证；这里所有「实现」「黑盒」「oracle」都是 Rocq 里的解析器，不运行任何真实程序。

## 1. Profile v1 是什么

- 参数空间：`Spec.v` 的 24 个布尔字段 `Profile`，最宽 `lenient`，最严 `strict`。
- 观察：`H1Infer.v` 的 24 个探针 `probes`，`facc p x` 是 profile `p` 是否接受输入 `x`。
- 行为类：规范形 `nf_list`，共 `3·3·2^20 = 9,437,184` 个（`ClassCount.nf_list_length`）；`canon` 给出规范代表元（`BehaviourOrder.canon_iff`）。
- 冻结：`theories/ProfileV1.v` 的 `profile_v1_baseline`（BH08）。按评审意见，下一阶段（BI，实现可信证据）之前不增加 Profile 参数。

## 2. 核心定理依赖链

每一行依赖它上面的行；括号里是阶段。

| 层 | 结论 | 定理 | 依赖 |
| --- | --- | --- | --- |
| 0 规范层 | 可执行解析器与关系语义一致 | `Main.spec_sound`、`Main.spec_complete`、`Mono.Req_mono` | 规范定义（Model） |
| 0 结构 | 每个 profile 的解析器满足后缀、进展、稳定、消耗前缀充分 | `PrefixSufficient.spec_wellformed_plus`（BC） | 第 0 层 |
| 1 候选 | 候选集合是观察的可靠完全描述 | `Candidates.inference_sound`、`cands_spec`（AA） | 通用（任意语义） |
| 1 辨识 | 观察等价就是不可区分；有限辨识 | `ObsEquiv.identification_complete`、`finite_identification`（AA） | 通用 |
| 1 极限 | 有限观察的下界 | `Limits.*`（AA08）、`ClassCount.fixed_lower_bound`、`adaptive_lower_bound`、`probes_optimal`（BB） | 通用 + `nf_list` |
| 2 推断 | 推断结果：一致时给出摘要，冲突当且仅当无候选 | `InferResult.infer_consistent_exact`、`infer_conflict_iff`（AB） | 第 1 层 + 探针公式 `probe_formula` |
| 2 等价 | 接受等价 ⇔ 规范形相同 | `ProfileEquiv.equiv_iff_norm`、`BehaviourOrder.canon_iff`（AC、BD） | 第 0、1 层 |
| 3 偏序 | 接受偏序由探针读出；格运算 | `BehaviourOrder.accept_le_iff_obs`、`join_least`、`meet_greatest`（BD） | 第 2 层 |
| 3 覆盖 | 覆盖 = 结构部分 + 接受部分 | `CoverDecomp.trace_decomp`、`cover_decomp`（BC） | 第 0 层 |
| 4 近似 | 候选就是最优界；可计算 | `BestApprox.candidate_upper_is_least`、`least_upper_computed`、`AcceptFilter.greatest_lower_computed`（BF、BG） | 第 2、3 层 |
| 4 meet | `meet` 是交集 | `MeetClosure.meet_inter`（BG07） | 可执行层（`Exec.v`）与规范化 |
| 5 滤子 | 每个输入的接受集合是主滤子，`minacc x` 生成 | `AcceptFilter.meet_inter_iff_principal`、`MeetClosure.minacc_least`（BG） | `meet_inter` |
| 5 伽罗瓦 | 关系形式的伽罗瓦连接 | `MeetClosure.upper_iff_minacc_all`、`galois_constructive`、`AcceptFilter.alpha_gamma`（BG） | 第 5 层滤子 |
| 6 闭包 | 可执行 α（上界可判定时）、插入、闭包、不动点、并 | `ProfileClosure.alpha_by_galois`、`galois_insertion`、`rho_idempotent`、`exact_iff_fixpoint`、`galois_union`（BH） | 第 5 层 |
| 6 极限 | 结构化空间里有限观察仍定不了表示 | `ConstrainedSilence.upper_rep_structured_finite_silent` 等（BH06） | 第 0 层 + `H1Ser.ser_all_profiles` |
| 7 冻结 | 以上结论合成一个命题 | `ProfileV1.profile_v1_baseline`（BH08） | 全部 |

## 3. 可信基

| 项目 | 类别 | 说明 |
| --- | --- | --- |
| Rocq 内核与 Stdlib | 可信 | 推断相关定理的 `Print Assumptions` 全部是 closed（`scripts/check-assumptions.sh` 的 inference 块，CI 检查） |
| 规范定义（`Spec.v` 的语法、`Exec.v` 的执行） | Model | 对 RFC 9110/9112 的读法；与关系语义的一致性已证（`spec_sound`、`spec_complete`），读法本身靠人工审查（`docs/rfc-coverage.md`） |
| 探针集合与 24 个字段 | Model | Profile v1 的范围选择；探针公式 `probe_formula` 已证 |
| 排中律 | 只作定理前提 | 只出现在 `Hypothesis em` 或显式参数中（`BestApprox.classical_*`、`AcceptFilter.galois_classical`、`MeetClosure.galois_em`、`minimal_below`），不是全局公理 |
| 抽取（`extraction/`） | 不在可信基内 | 只用于模型内随机搜索，没有定理依赖它 |

## 4. 未解决的假设

| 假设 | 类别 | 现状 |
| --- | --- | --- |
| 被观察实现有上界（下界）表示 | External | 推断的 Confirmed 结论需要它（BE、BF）；有限观察确认不了，即使限定在结构化空间（BG03、BH06）。属于 BI 阶段的实现可信证据 |
| 通用部分 `SemanticCloseCoverage I lenient` | External | 与上界表示合起来是 Confirmed 的充分条件（BD10、BF06）；`PointwiseRep` 推出它（`CoverDecomp.pointwise_close_lenient`） |
| 观察只看接受与否 | Model | 拒绝状态码的观察等价未建模（`profile-inference.md` 第 20 节） |
| 一般语言的抽象函数 | Unresolved（按设计） | 伽罗瓦连接是关系形式的（G01）；只有在上界可判定的语言空间有可执行的 α（BH01） |
| 更快的 α 算法 | Unresolved | `minacc`、`alpha_fin` 是参考语义（G02），新算法要证明与之接受等价（判据：满足同一个 `Galois L _`，`galois_unique`） |
| 扩展后的 `meet` | Unresolved | 增加字段后可能出现新的「或」组合，`meet_inter` 要重新证明；不成立时改用极小上界（`MeetClosure.minimal_upper_least` 只在 v1 上成立，一般情形见 `AcceptFilter.minimal_below`） |

## 5. 回归基线的用法

- `profile_v1_baseline` 的每个合取项都由原定理证明；改动 v1 的任何定义导致其中一项失效时，`ProfileV1.v` 编译失败。
- 语义扩展（新字段、新探针）应当是新的 profile 类型，并写出它自己的基线文件，逐项给出与 v1 对应的定理，或者说明哪一项被有意替换（例如 `meet` 不再是交集）。
- 新的近似算法的验收标准：对同一语言满足 `Galois L _`，因而与参考语义接受等价。
