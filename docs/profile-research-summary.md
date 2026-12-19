# 闭源实现 Profile 研究：成果总览（BX）

本文是闭源 Profile 研究分支（AA–BW）的阶段性总结，回答最初的问题：读不到源码时，能否为实现建立 profile，并在 profile 之下证明安全性质。读者不必从 AA 读到 BW；每条结论都给出定理名，细节见各阶段文档：

- AA–BH：[`profile-inference.md`](profile-inference.md)；
- Profile v1 基线：[`profile-v1.md`](profile-v1.md)；
- BI–BW：[`impl-evidence.md`](impl-evidence.md)（第 24–29 节是 Profile v2）。

**范围。** 本项目只做形式化证明，以及模型中的见证。文中的「实现」「黑盒」「oracle」都是 Rocq 里的解析器。本研究不运行、不复现任何真实软件，也不搭建实验环境。

**状态。** 按 BW 评审意见，BW 是闭源 Profile 理论的阶段性终点。BX 不增加新的数学结论，只做以下几件事：

- 冻结 Profile v2；
- 整理依赖、信任假设、正反例和证据等级；
- 建立回归审计入口。

## 1. 最初的问题与阶段性答案（BX02、BX10）

| 问题 | 答案 | 依据 | 前提 |
|---|---|---|---|
| 能否建立候选 profile？ | 可以 | `Candidates.inference_sound`；`InferResult.infer_conflict_iff` | 观察来自模型 oracle |
| 有限观测能否恢复完整实现语义？ | 一般不能 | `Limits.finite_observation_insufficient`；`ConstrainedSilence.upper_rep_structured_finite_silent`（结构化空间里也不能）；`IndepFamily.not_identified` | — |
| 能否在明确假设下恢复最小接受上界？ | 可以 | `BestApprox.least_upper_computed`；`UpperEvidence.upper_rep_iff_infer`；`ObsEvidence.observed_guarantee` | `UpperRepresented`（可由契约 `ImplContract.contract_upper_rep` 给出）；观测忠实性 |
| 观测一致是否推出覆盖？ | 不推出 | `UpperEvidence.consistency_not_coverage` | — |
| v1 无法表达的实现能否扩展建模？ | 可以，需要额外的残差证据 | `Expressiveness.rep_iff_no_residual`；`CoreResidual.extended_iff`；`ResidualDomain.optimal_extended` | 残差落在有限类别中 |
| 扩展 profile 能否获得生命周期安全保证？ | 可以 | `ExtLifecycle.ext_life_secure` | 扩展契约；残差读取器良构、相容 |
| 结构化最优参考是否总是唯一存在？ | 不保证 | `StructOrder.minimal_not_least`、`no_common_upper`；`StructSelect.extat_no_least` | — |
| 能否保留全部极小候选并认证？ | 可以，限于有限类且比较证据可信 | `StructSelect.fin_cover`、`fin_least_iff`、`verdict_*`；`ExtSelect.verdict_unique_life`、`verdict_many_life` | `CertOK`：证书正确 |
| 能否对任意真实闭源产品给出无条件保证？ | 不能 | 上面各行的前提都是外部证据；`BlindCompare.hap_accept_bound_false` 说明某些前提在全部输入上不可满足 | — |

一句话的结论：profile 推断给出的是**有前提的**结论。观测只能缩小候选、反驳契约，不能独立确立表示。前提一旦以契约、观测记录和比较证书的形式给出，上界、扩展上界、生命周期安全和最优参考的认证都有机器证明。

## 2. Profile v2 基线（BX01）

Profile v2 的组成：

- 一个 v1 profile `b`；
- 一个有限残差域 `D`，以及 `D` 中的一组类别 `S`；
- 一个残差读取器 `Mr`。

扩展参考是 `ext_model b (gamma D S) Mr`：残差类别上由 `Mr` 读，其余输入由 `spec b` 读。

冻结方式与 v1 相同（`profile-v1.md` 第 6 节），分三层：

| 冻结 | 内容 | 机制 |
|---|---|---|
| 定理冻结 | 七个命题 `V2Decomposition`、`V2Abstraction`、`V2Realization`、`V2Contract`、`V2Order`、`V2Selection`、`V2Limits`，由 `ProfileV2.profile_v2_baseline` 汇总；经 EA3 的部分是 `V2Lifecycle`（`implementations/nginx/bridge/ProfileV2Life.v`，`v2_lifecycle_baseline`） | 编译，加 `Print Assumptions` 闭合（推断块、`CheckBU` 块） |
| 接口冻结 | 上面八个命题和 `SLeDecided` 的陈述文本 | `docs/profile-v2-freeze.txt`，由 `scripts/check-profile-v2.py` 检查（CI 的 build 作业） |
| 语义冻结 | v2 概念的定义句：`core`、`residual`、`gamma`、`eacc`、`ExtUp`、`rel_of`、`SRefines`、`SRefinesSim`、`Compatible`、`ext_model`、`ExtContract`、`SLe`、`SLeast`、`SMinimal`、`ExtClass`、`RLe`、`minimals`、`verdict`、`CertOK`、`rmeet`、`FinExt` 等 51 个 | 同一清单；去掉注释、压缩空白后取 SHA-256 |

v2 的定义与证明在同一文件里，所以语义冻结按定义句做，不按整个文件做：证明的改动不改变清单。脚本先对整个文件做词法扫描，只在有效代码中定位定义：注释、字符串里的同名定义不会被取到，同名定义出现多处时报错（BX 评审 P1）。`scripts/test_check_profile_v2.py` 是冻结脚本的回归测试；v1 的接口冻结用同一个定位函数。

冻结的覆盖边界（BX 评审 P2）：

| 冻结层次 | 当前状态 |
|---|---|
| 基线命题陈述（`V2Decomposition` … `V2Limits`、`V2Lifecycle`、`SLeDecided`） | 已冻结（文本） |
| 指定的 51 个核心定义句 | 已冻结（文本） |
| 这些定义的全部传递依赖（例如 `req_sim`、`WellFormedPlus`、`SafeLifeM`、`LifeOK`、`GammaUp`、`spec`） | 未完整冻结；其中 `spec` 及其依赖由 v1 的语义冻结覆盖，其余可以在清单不变时改变 |
| Rocq 证明 | 允许重构；定理冻结只要求基线定理仍然成立 |

所以清单不变不等于语义完全不变。它保证的是：基线陈述的文本不变，所列定义的文本不变，并且基线定理仍可证明。

各命题的内容：

| 命题 | 内容 |
|---|---|
| `V2Decomposition` | A(I) = Core ⊎ Residual 且分解唯一；R 在 A(lenient) 之外时，扩展上界等价于核心 v1 上界加残差包含；R 为空时退化为 v1；v1 可表示当且仅当残差为空 |
| `V2Abstraction` | α/γ 的 Galois 连接；（核心最小上界，α(Residual)）是最优扩展上界 |
| `V2Realization` | 接受语言可流式实现当且仅当后缀封闭且不含空输入；结构化精化推出扩展上界 |
| `V2Contract` | 相容时扩展参考良构；`ExtContract` ⟺ `SRefinesSim`；无类别时 `ExtContract` ⟺ v1 契约 |
| `V2Order` | `SLe` 是预序并推出语言包含；最小参考在 `SEq` 下唯一；A* ⊆ A(M*)；关系的 Join（`runion`）与 Meet（`rmeet`） |
| `V2Selection` | 有限类中的覆盖、极小集刻画、最小元充要条件；`verdict` 四种结果的语义 |
| `V2Limits` | 七个反例，见第 5 节 |
| `V2Lifecycle` | 扩展契约推出生命周期安全；无类别时就是 v1 的 `SafeLife`；`verdict` 认证的参考都给出生命周期安全 |

### 冻结记录

有意修改 v2 时，运行 `python3 scripts/check-profile-v2.py --update`，并在这里登记修改内容与受影响的结论。

| 日期 | 修改 | 受影响的结论 |
|---|---|---|
| 2026-12-19 | 建立清单（BX01） | — |
| 2026-12-19 | 只改路径：`implementations/nginx/bridge/ProfileV2Life.v` 随 nginx 移植移到 `implementations/nginx/bridge/ProfileV2Life.v`，清单里 `V2Lifecycle` 的键随之改名，哈希不变（`docs/nginx-port.md`） | 无 |

## 3. 主要定理依赖图（BX03）

箭头表示「被用于证明」。左列是 v1 路线（AA–BQ），右列是 v2 路线（BR–BW）。两条路线都经 EA3 的前向模拟迁移（`ImplEA3.ea3_transfer`）到达实现状态安全。

```mermaid
flowchart TD
  subgraph V1["Profile v1"]
    A1["接受语言与探针<br/>probe_formula, classes_count"] --> A2["候选与推断<br/>inference_sound, infer_conflict_iff"]
    A2 --> A3["偏序、格与最优界<br/>accept_le_iff_obs, least_upper_computed"]
    A3 --> A4["实现契约<br/>contract_upper_rep, contract_confirmed"]
    A4 --> A5["证据义务<br/>upper_rep_iff_infer, observed_guarantee"]
    A4 --> A6["生命周期安全<br/>contract_life_secure"]
  end
  subgraph V2["Profile v2"]
    B1["核心与残差<br/>decompose, extended_iff"] --> B2["有限残差抽象<br/>galois, optimal_extended"]
    B2 --> B3["流式实现与结构化精化<br/>realizable_iff, srefine_extup"]
    B3 --> B4["扩展契约<br/>ext_model_wfp, ext_contract_iff"]
    B4 --> B5["扩展生命周期安全<br/>ext_life_secure"]
    B4 --> B6["结构化序<br/>SLe, sleast_unique, rmeet_greatest"]
    B6 --> B7["有限类候选认证<br/>fin_cover, fin_least_iff, verdict_*"]
    B7 --> B8["认证参考的生命周期安全<br/>verdict_unique_life, verdict_many_life"]
    B5 --> B8
  end
  A3 --> B1
  A4 -. "无类别时等价<br/>ext_contract_v1" .-> B4
  A6 -. "无类别时等价<br/>safelife_ext_empty" .-> B5
  E["EA3 前向模拟迁移<br/>ea3_transfer"] --> A6
  E --> B5
```

## 4. 信任假设矩阵（BX04）

分三列：

- **机器证明**：Rocq 里证明，`Print Assumptions` 闭合。
- **外部证据**：本项目不证明，由使用者提供。
- **建模假设**：模型对现实的读法，靠人工审查。

| 结论 | 机器证明 | 外部证据 | 建模假设 |
|---|---|---|---|
| 候选与推断正确 | `inference_sound`、`infer_conflict_iff` | 观测记录忠实于被测实现（`ObsEvidence` 的忠实性前提） | 观测只看接受与否；24 个探针 |
| 最小接受上界 | `least_upper_computed`、`upper_rep_iff_infer` | `UpperRepresented`，或可推出它的契约 | `spec` 是 RFC 的正确读法 |
| 契约给出上界与覆盖 | `contract_upper_rep`、`contract_confirmed` | `ReadsAs`、`Bounded`：真实代码与模型 `I` 一致，逐决策点有上界 | 24 个决策点覆盖实现的全部宽松选择 |
| 扩展上界 | `extended_iff`、`galois` | 核心有 v1 上界 `Upper (core_parser I) p`；残差落在所选类别中（`forall x, residual I x = true -> gamma D S x = true`）；所选残差集合在 A(lenient) 之外（`Outside`） | 残差域 `D` 的类别划分 |
| 最优扩展上界 | `optimal_extended` | 核心最小上界 `LeastUpper (core_parser I) P`；残差抽象精确 `IsAlpha D (residual I) S`（S 恰是残差碰到的类别）。只证明残差落在类别中不够 | 同上 |
| 扩展参考良构 | `ext_model_wfp`、`comp_wfp` | `WellFormedPlus Mr`；`Compatible (gamma D S) (spec b) Mr` | 残差读取器 `Mr` 是对残差输入的合理读法 |
| 扩展契约 | `ext_contract_iff` | `ExtContract D S Mr I b` | 同上 |
| 扩展生命周期安全 | `ext_life_secure`、`sim_life_secure` | 三个前提都要：`WellFormedPlus Mr`、`Compatible (gamma D S) (spec b) Mr`、`ExtContract D S Mr I b` | EA3 的连接模型（`ImplLifecycle.lstep`）；`SafeLifeM` 是要求的安全性质 |
| 最优参考认证 | `fin_least_iff`、`verdict_unique`、`verdict_many` | `CertOK g Hs I ci cc`：每个给出的证书对应的 `SLe` 命题有证明 | 参考类 `Hs` 由人固定 |
| 认证参考的生命周期安全 | `verdict_unique_life`、`verdict_many_life` | `CertOK`；类中每个成员 `WellFormedPlus` | 同上 |
| v1、v2 冻结不变 | `profile_v1_baseline`、`profile_v2_baseline` | — | 清单记录的定义就是要冻结的语义 |

排中律只作为显式前提出现（`profile-v1.md` 第 3 节），不是全局公理。`verdict` 本身不检查证书的布尔值对应什么命题，它的输出只在同时给出 `CertOK` 证明时才有表中的语义。对真实闭源实现，最难取得的正是 `ci` 证据（`SLe I M` 的证明）。

## 5. 正反例目录（BX05）

每个反例推翻一条看似合理的命题。下表的「范围」写明它量化在什么之上。

| 反例 | 推翻的命题 | 范围 |
|---|---|---|
| `Limits.finite_observation_insufficient` | 有限观测能确定实现 | 输入空间有新输入、观察至少两值的任何实现 |
| `ConstrainedSilence.upper_rep_structured_finite_silent` | 限定到结构良好的实现后，有限观测能确认上界表示 | `WellFormedPlus` 实现空间 |
| `IndepFamily.not_identified` | 探针答案相同则完整语义相同 | 两个独立实现，最小上界相同 |
| `UpperEvidence.consistency_not_coverage` | 推断一致推出推断结果覆盖实现 | 良构且有契约的 `no_root` |
| `Expressiveness.least_not_ur` | 有最小上界就有上界表示 | `no_root` |
| `Expressiveness.residual_refutes_contract` | 有残差的实现在包含残差的域上有 v1 契约 | 任意 `I`、域 `D`、profile `b` |
| `BlindCompare.hap_accept_bound_false`（及 nginx 版本） | HAProxy、nginx 模型在全部输入上有接受上界 | 两个源码转写模型，任意 profile |
| `CoreResidual.core_parser_not_stable` | 接受投影保持流式稳定性 | 一个具体实现 |
| `StreamRealize.optimal_not_realizable` | 最优扩展语言总能流式实现 | `zpar`、域 `rd3` 的全部扩展上界 |
| `StreamRealize.extup_not_srefine` | 扩展上界推出结构化精化 | `relabel lenient req_b`，任意域与读取器 |
| `StructOrder.ext_model_lang_strict` | 合法的残差读取器使扩展参考的语言达到 A(P) ∪ γ(S) | 读取器 `wait_all` |
| `StructOrder.compatible_not_necessary` | `Compatible` 是组合良构的必要条件 | 一对具体解析器 |
| `StructOrder.no_common_upper` | 语言相同、边界相同的两个参考有共同结构化上界 | `take_one req_a`、`take_one req_b` |
| `StructOrder.runion_not_functional` | 关系的并保持函数性 | 同上 |
| `StructOrder.minimal_not_least` | 有极小参考就有最小参考 | 类 `two`，实现语言为空 |
| `StructSelect.inst_b_many` | 同上，排除空语言 | `ExtClass` 中的两个读取器，实现良构、语言非空 |
| `StructOrder.struct_price` | 语言最优可在结构化参考中达到 | 类 `pair_class` |
| `StructSelect.rinter_not_glb` | 关系交是 `RLe` 的最大下界 | 只差关闭决定的两个良构解析器 |
| `StructSelect.extat_no_least` | 固定 profile 的扩展参考类有候选就有最小参考 | `ExtAt rd_nul lenient rs_ab`，S 任意；profile 可变时未定 |
| `StructSelect.inst_d_unknown` | 「证据不足」意味着「无候选」 | 有候选、缺一项证书 |

正例（非空见证）：

- 独立实现：`indep_life_secure`、`fam_family`；
- 残差非空、超出 v1：`zp_beyond_v1`；
- 实现与参考不同：`zq_core_closed`；
- 唯一最优，且有一个非极小候选：`inst_a_unique`；
- 无候选：`inst_c_none`；
- 一条连接上一个核心请求加一个残差请求：`ib_two_requests`。

## 6. 接口映射：v1、v2 与 EA3（BX06）

| v1 | v2 | 关系 |
|---|---|---|
| profile `p`，语义 `spec p` | `(b, S, Mr)`，语义 `ext_model b (gamma D S) Mr` | `S = empty` 时 `ext_model` 与 `spec b` 逐点相等（`ext_model_empty`） |
| 上界 `Upper I p` | 扩展上界 `ExtendedUpper I p R`、`ExtUp D I (p, S)` | `conservative_empty`：R 为空时就是 `Upper` |
| 契约 `Contract D I b` | `ExtContract D S Mr I b` | `ext_contract_v1`：无类别时等价 |
| 接受序 `accept_le` | 结构化序 `SLe` | `sle_lang`：`SLe` 推出语言包含；反之不成立（`struct_price`） |
| `SafeLife b` | `SafeLifeM M` | `safelife_m_spec`、`safelife_ext_empty` |
| `contract_life_secure` | `ext_life_secure`、`verdict_*_life` | 都是 EA3 `ea3_transfer` 的实例，经 `sim_life_fsim` 给出前向模拟 |

与主线的关系：

- EA3 是主线的实现状态安全迁移框架（`implementations/nginx/bridge/ImplEA3.v`）。v1、v2 都只是提供前向模拟和模型侧安全性质的一方，不修改 EA3。
- `V1Compatible` 是后续模型对 v1 欠下的兼容性义务。v2 通过 `ext_model_empty` 满足它的语义形式：无类别时逐输入与 v1 相同。

## 7. 证据等级（BX07）

本节把实例按「模型离真实软件有多近」分为四级。它与 `assurance.md` 的保证等级 L1–L4 以及 `impl-evidence.md` 第 14 节的独立性维度 I1–I4 是不同的轴，可以一起标注。

| 等级 | 含义 | 本分支的实例 |
|---|---|---|
| E1 合成模型 | 为说明定理而构造的解析器，不对应任何产品 | `zp`、`zq`、`zpar`、`no_root`、`take_one`、`heads`、`rd2`/`en`/`ib`、`IndepParser.indep`、`IndepFamily.fam` |
| E2 源码转写 | 按产品源码手写的函数模型，人工对照 | HAProxy、nginx 的解析器模型（`hap_boundary_agree`、`ngx_boundary_agree`；`BlindCompare` 的冻结记录） |
| E3 源码对应 | 模型与 C 代码之间有机器证明 | nginx 的部分解析函数（主线 IC，L4）；Profile 分支本身没有 E3 实例 |
| E4 真实部署 | 对运行中的真实部署的结论 | 无，按项目范围不做 |

每条结论的证据等级，取它所依赖各部分中的最低一级。Profile v2 的全部实例都是 E1：它们说明定理不空、反例存在，不说明任何产品的性质。

## 8. 术语（BX08）

| 术语 | 含义 | 定义 |
|---|---|---|
| 上界 | profile 的接受语言包含实现的接受语言 | `Upper I p` |
| 最小上界 | 上界中接受序最小的 | `LeastUpper` |
| 核心、残差 | A(I) 中 lenient 接受的部分、不接受的部分 | `core`、`residual` |
| 扩展上界 | 核心在 v1 上界之下，残差在类别集合内 | `ExtendedUpper`、`ExtUp` |
| 扩展参考 | 残差类别上用 `Mr`、其余用 `spec b` 的解析器 | `ext_model` |
| 结构化精化 | 每个接受都被参考以相同剩余字节、相似请求、不更晚的关闭接受 | `SRefinesSim`、`SLe` |
| 候选 | 参考类中在 `SLe` 下位于实现之上的成员 | `cands`、C(I) |
| 极小 / 最小参考 | 候选中没有严格更小的 / 在所有候选之下 | `SMinimal` / `SLeast` |
| 前沿 | 全部极小候选 | `front`、F(I) |
| 证据不足 | 算法要求的证书不齐全；不表示逻辑上无法确定，也不表示无候选 | `VUnknown`、`complete` |

覆盖方向：`minimals_cover` 与 `fin_cover` 说的是每个候选**之下**有一个极小候选（存在 m ⪯ a），不是之上。

## 9. 回归审计入口（BX09）

`scripts/check-profile-research.sh` 依次运行与本分支有关的检查。`--quick` 跳过两项最慢的检查（公理审计与空真审计）。用法：

```
nix develop -c dune build
nix develop -c scripts/check-profile-research.sh [--quick]
```

| 检查 | 脚本 | 内容 |
|---|---|---|
| 冻结 | `check-profile-v1.py`、`test_check_profile_v1.py`、`check-profile-v2.py`、`test_check_profile_v2.py` | v1、v2 的语义与接口冻结 |
| 公理 | `check-assumptions.sh` | 无 `Admitted`、无公理；推断块、`CheckBU` 块等 |
| 依赖 | `check-assurance.sh` | `assurance.md` 清单定理闭合 |
| 空真 | `check-vacuous.py` | 已证伪前提（`hap_contract`、`ngx_contract`）没有下游使用 |
| 独立性 | `check-indep.py`、`check-blind.py` | 独立实现不依赖参考执行器；盲推断不读模型与 profile |
| README | `check-readme-theorems.py` | 文档中的定理陈述与源码一致 |

CI 分别运行这些检查（`.github/workflows/ci.yml`）。这个入口只是本地一次跑全的方式。脚本结束时写出机器可读的摘要 `_build/profile-research-audit.json`，内容包括：

- 提交 SHA、Rocq 版本、v1 与 v2 冻结清单的 SHA-256；
- 各检查的状态与最后一行输出；
- `Print Assumptions` 的条数与其中闭合的条数（来自 `check-assumptions.sh` 的推断块与 `CheckBU` 块，`--quick` 时为空）；
- 被跳过的检查，以及 `complete` 字段：只有没有跳过、全部通过时才为 true，所以 `--quick` 不会被读成完整审计。

退出码与 `complete` 一致：

| 情况 | `complete` | 退出码 |
|---|---|---|
| 完整审计通过 | true | 0 |
| `--quick` 检查通过 | false | 0 |
| 公理条数不符或未全部闭合 | false | 1 |
| 摘要写不出 | — | 1 |
| 任一检查失败 | false | 1 |

## 10. 已解决、开放与非目标（BX10）

**已解决**

- 有限观测下的辨识、下界、推断与冲突（AA–BB）；
- 接受序、格、Galois 连接与最优界的计算（BD–BH）；
- 实现契约及其与覆盖的等价，独立实现，观测记录作为证据（BI–BP）；
- v1 的表达能力边界（BQ）；
- 核心与残差分解、有限残差抽象、流式可实现性、扩展契约与生命周期迁移（BR–BU）；
- 结构化序、Meet 与 Join、有限类中最优候选的认证（BV–BW）。

**开放**

- profile 可变时整个 `ExtClass` 中最小参考的存在条件；
- 比 `Compatible` 弱的组合条件；
- 放宽 `complete`，用自反、传递补出缺失的比较（工程优化，不影响正确性）；
- 关系层的 `rmeet`、`runion` 对确定性、流式良构参考是否封闭；
- 拒绝状态码与等待语义进入迁移；
- HAProxy、nginx 模型在受限部署域上的 `AcceptBound`；
- 同时达到 I2、I3 的实现证据。

**明确的非目标**

- 对任意真实闭源产品的无条件保证；
- 在真实软件或真实环境中复现走私或其他漏洞，以及为此搭建实验环境；
- 自动生成 `SLe` 证书，或声称 `SLe` 一般可判定；
- 在 BW 之后继续增加新的抽象层。
