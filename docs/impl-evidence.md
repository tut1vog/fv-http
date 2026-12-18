# 实现可信证据（BI 阶段，`theories/ImplContract.v`）

闭源 profile 推断的 Confirmed 结论依赖两个全局事实：被观察实现 `I` 有接受上界表示（`UpperRepresented`），以及通用部分 `SemanticCloseCoverage I lenient`（`BestApprox.sound_plus_iff`）。BG03 与 BH06 证明，这两者都无法靠任何预先给定的有限观察确认，即使实现满足全部结构约束。BI 阶段给出另一条证据路线：从逐输入、逐决策点的实现事实推出这两个全局事实。这些事实可以由代码审查、精化证明、厂商文档或配置约束分别确立。

本项目只做形式化证明和模型中的见证；下文的「实现」都是 Rocq 里的解析器或后端模型，不运行任何真实程序。

## 1. 契约的组成（BI02–BI05）

| 组成 | Rocq | 含义 | 典型来源 |
| --- | --- | --- | --- |
| 部署（BI03） | `Deployment`：版本、配置、输入域 `dep_domain`、长度上限 `dep_limit`、关闭模式 `dep_close`；`deploy d I` | 契约在哪个版本、配置、输入范围内陈述；上限与关闭模式是外层包装 | 版本号、配置文件 |
| 读法一致（BI05） | `ReadsAs D I choice` | 在 `D` 上，`I` 接受的输入都按 `choice x` 这个 profile 的读法读出：请求相同（到 `req_sim`），边界相同，关闭不比它少。`choice` 可以随输入变化，即同一决策点在不同输入上可以作不同选择 | 源码级精化证明（如 HAProxy、nginx 模型的 `*_req_agree`） |
| 逐决策点上界（BI04） | `Bounded D choice b` | 在 `D` 上，24 个决策点中的每一个，只在 `b` 宽松的地方取宽松选择 | 厂商行为契约、配置约束、模块审查 |
| 契约（BI02） | `Contract D I b` := 存在 `choice` 使上面两条成立 | | |

它不是把两个全局事实换个名字（评审提醒的那种包装）：

- `reads_generic`：只要读法一致，就推出通用部分，不需要上界。
- `contract_accept`：读法一致加逐决策点上界，推出接受上界。
- `bound_needed`：只有读法一致不够。BH06 的 `up u` 在每个输入上都按 `lenient` 或 `strict` 读，满足 `Contract all_inputs (up u) lenient`，却没有上界表示。
- `reads_needed`：只有接受上界也不够。Coverage.v 的 `shifted` 接受的输入与 `lenient` 完全相同，边界不同，不满足通用部分。

## 2. 契约给出什么（BI06）

| 定理 | 结论 | 需要的观察 |
| --- | --- | --- |
| `contract_generic` | `SemanticCloseCoverage I lenient` | 不需要 |
| `contract_accept_cov` | `AcceptCoverage I b` | 不需要 |
| `contract_confirmed` | 对每个 `t ≥ b`，`TraceCoverage I t` | 不需要 |
| `contract_consistent` | 观察留下的每个候选都在 `b` 之下 | 探针 |
| `contract_refuted` | 若候选 `q` 有 `obs_leb q b = false`，契约不成立（可判定地被观察反驳） | 探针 |
| `contract_upper_rep` | 若 `b ≤ q`（`q` 是候选），则 `I` 有上界表示，且 `b` 与 `q` 等价 | 探针 |
| `contract_sound_plus` | 同上条件下，所有 Confirmed 判定都可靠（`SoundPlus I`） | 探针 |
| `deploy_reads`、`deploy_contract` | 长度上限和「总是关闭」保持契约 | 不需要 |

所以观察与契约分工明确：观察可以反驳契约（`contract_refuted`），但确认不了它；契约直接给出 `t ≥ b` 的覆盖。当契约上界与观察候选一致时，两条路线汇合到 BF06 的统一传递。

## 3. 模块化（BI07）

`BoundedOn G`：一组决策点上的上界。`head_points`（请求行、字段区、目标，12 个）与 `body_points`（分帧、分块、尾部字段、编码，12 个）覆盖全部 24 个点（`points_cover`）。

- `bounded_compose`：覆盖 24 个点的若干组上界合起来就是 `Bounded`。
- `bounded_head_body`：头部和主体两组上界合起来就是 `Bounded`。
- `visible_module`：源码可见、并且在自己的决策点上精化某个已知 profile 的模块，直接给出这一组的上界。仓库里的实例是字段区：`ProfileSets.hap_one_profile_all_inputs`、`node_one_profile_all_inputs`。

于是部分源码可见时，可见模块用精化证明，不可见模块用厂商契约，两部分在决策点层面组合。

## 4. 独立实现模型（BI08）

后端（`ReqFwd.backend`）层面，契约分成两半：

- `BoundaryAgree be q`：`be` 与 `Req q` 都接受时，方法、目标、内容和剩余字节相同。
- `AcceptBound be q`：`be` 接受的输入，`Req q` 也接受。

`backend_contract`：两半合起来，`be` 在它接受的每个输入上都与 `be_spec q` 输出相同，于是适用所有关于 `spec q` 的转发定理。

| 模型 | `BoundaryAgree` | `AcceptBound` |
| --- | --- | --- |
| HAProxy（`be_hap`） | 对每个 `q` 都已证明：`hap_boundary_agree`，由 `HapReq.hap_req_agree` 推出 | 外部前提；一次观察可以反驳它（`accept_bound_obs`） |
| nginx（`be_ngx lim`） | 对每个满足 `ngx_agree_profile q` 的 `q` 已证明：`ngx_boundary_agree`，由 `NgxReq.ngx_req_agree` 推出 | 同上 |

这两个模型在观察路线上都推断冲突（`InferResult.hap_infer_conflict`、`ngx_infer_conflict`），即没有任何 profile 与它们的探针回答一致，所以观察路线给不出 Confirmed。契约路线仍可用：边界一致这一半已由源码模型证明，剩下的只是接受上界。

## 5. 版本与配置变化（BI09）

| 变化 | 定理 | 证据是否复用 |
| --- | --- | --- |
| 上界放宽 | `contract_weaken` | 复用 |
| 输入域缩小（配置收紧） | `contract_domain` | 复用 |
| 新版本或新配置，每个决策点的选择不变宽 | `contract_new_version`：只需为新版本重新证明读法一致，上界义务沿用 | 部分复用 |
| 某个决策点的选择变宽 | `contract_invalidated`：`spec strict` 换成 `spec lenient` 后，`strict` 这个上界和 `strict` 的覆盖结论都失效 | 失效，需重新证明；若新候选不在旧上界之下，观察能发现（`contract_refuted`） |

## 6. 可信证据矩阵（BI10）

| 结论 | 已证明（Rocq） | 模型假设 | 外部假设 | 未解决 |
| --- | --- | --- | --- | --- |
| 通用部分 `SemanticCloseCoverage I lenient` | 由 `ReadsAs` 推出（`reads_generic`） | `spec` 是对 RFC 的正确读法 | `ReadsAs` 本身：真实代码与模型 `I` 一致 | 真实代码到 Rocq 模型的精化（本项目不做） |
| 接受上界 `AcceptCoverage I b` | 由契约推出（`contract_accept`） | 24 个决策点覆盖了实现的全部宽松选择 | `Bounded`：逐决策点上界 | 决策点之外的偏差（`Deviation.v`）进入假设空间 |
| `UpperRepresented I` | 契约加 `b ≤` 候选（`contract_upper_rep`） | 探针观察就是接受与否 | 同上两行 | — |
| Confirmed 对 `t ≥ b` | `contract_confirmed`，不需要观察 | 同上 | 同上 | — |
| 契约被反驳 | `contract_refuted`、`accept_bound_obs` | 观察是模型 oracle | — | — |
| HAProxy、nginx 模型的边界一致 | `hap_boundary_agree`、`ngx_boundary_agree` | 两个模型忠实于各自源码（人工对照） | — | — |
| HAProxy、nginx 模型的接受上界 | — | — | `AcceptBound` | 由各自源码模型证明接受上界 |
| 部署包装（上限、关闭） | `deploy_contract` | 包装就是部署的全部效果 | 部署确实如此配置 | — |
| 版本、配置变化 | `contract_weaken`、`contract_domain`、`contract_new_version`、`contract_invalidated` | — | 新版本的读法一致 | 自动判定版本差异落在哪些决策点 |

## 7. 后续

- 为 HAProxy、nginx 模型证明 `AcceptBound`，或者证明它对某个 `q` 不成立并给出模型内见证。
- 把 `ReadsAs` 拆成按模块的读法一致（请求行、字段区、分帧），与 BI07 的上界分组对应。
- 把契约连到主线的端到端定理（`E2E.v`、`ProfileRefine.v` 的精化）。
