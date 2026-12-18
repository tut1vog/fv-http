# 实现可信证据（BI、BJ 阶段，`theories/ImplContract.v`、`theories/ContractEvidence.v`）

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

## 7. 契约与覆盖等价（BJ01，`theories/ContractEvidence.v`）

评审指出：在全部输入上，契约就是覆盖本身。

- `contract_iff_semantic`：`Contract all_inputs I b ⟺ SemanticCloseCoverage I b`。
- `contract_iff_trace`：再由 `semantic_close_iff_trace` 得 `⟺ TraceCoverage I b`。
- `contract_iff_semantic_on`：限定输入域 `D` 时的同一等价，右边是 `SemanticCloseOn D I b`。

反方向只需取 `choice := fun _ => b`。所以 BI 的契约是把覆盖拆成逐输入义务的写法，本身不是比覆盖更弱或独立的前提。只有当 `choice` 来自实现自己的决策、并且各个义务由局部证明给出时，契约才是独立证据。第 10、12 节给出这样的构造和一个实例。

## 8. 部署绑定（BJ03）

BI 的 `deploy` 只用到上限和关闭方式，版本、配置、域不影响行为。BJ03 把它们接到模型上：

- `run_dep M d`：部署 `d` 实际运行的解析器，即模型 `M (dep_version d) (dep_config d)`，外加域闸门 `gate (dep_domain d)`（域外输入 400），再套上限和关闭包装。
- `Evidence M d b`：该版本、该配置的模型在该域上的契约。
- `evidence_contract`：证据给出 `run_dep M d` 在全部输入上的契约。
- `evidence_transfer`：换到域更小、且模型在新域上与旧模型一致的部署，证据沿用。
- `evidence_not_transfer`：两个只差版本号的部署（`two_versions`），一个有 `strict` 证据，另一个没有。版本确实进入了结论。

## 9. 包装器保持什么（BJ04）

| 包装 | `ReadsAs`／契约 | `Stable` | `WellFormedPlus` | 定理 |
| --- | --- | --- | --- | --- |
| 关闭方式 `close_wrap` | 保持（`deploy_contract`） | 保持 | 保持 | `close_wrap_wf` |
| 消息上限 `msg_limit n`：本条消息已消耗的字节数超过 `n` 时 413 | 保持 | 保持 | 保持 | `msg_limit_wf`、`msg_limit_reads` |
| 缓冲区上限 `limit_wrap`：整个输入缓冲超过 `n` 时 413 | 保持 | 不保持 | 不保持 | `buffer_limit_not_stable`：`probe_at 0` 在 `n = length (probe_at 0)` 时被接受，后面追加一个字节就被拒绝 |
| 已消耗前缀上限 | 即 `msg_limit`：`length x - length rest` 正是被消耗的前缀长度 | — | — | 同上 |
| 字段数、单个字段长度上限 | 未建模 | — | — | 需要在 `Head` 内部加计数，留作后续 |

结论：把实现的上限建模成「整个缓冲」会破坏稳定性，之前依赖 `Stable` 的定理（流式、迹）不能直接用。应当按「本条消息」建模。

## 10. 决策记录与模块组合（BJ05–BJ07）

`ModImpl` 由三部分组成：头部模块 `mi_head`（请求行和字段区）、正文模块 `mi_body`（分帧和正文）、中间检查用的 profile `mi_check`（目标形式）。每个模块在返回结果的同时返回自己这次实际采用的决策，形式是一个 profile。

- `mod_run`：组合。头部的剩余字节交给正文模块，版本、目标、Host、Connection 检查在中间完成，关闭标志在组合层计算。
- `mod_record M x`：组合在输入 `x` 上的决策记录，即各模块记录的按位或（`pjoin`）。`choice` 不再是存在量化的，而是由实现的运行结果算出。
- 局部语义契约：`HeadSound`（头部输出满足记录的 profile 下的 `Head`）和 `BodySound`（正文输出满足 `ReqBody`）。这两个只说本模块的输入输出，不提整条消息。
- 接口一致性由 `mod_run` 的连接方式给出：头部的剩余字节就是正文的输入，正文结果按同一个请求拼回去。
- `mod_req`：局部契约组合成全局的 `Req (mod_record M x) x r rest c`，靠的是 `Head_mono`、`ReqBody_mono`、`target_ok_mono` 把各模块的记录抬到它们的并上。
- `req_reads`：任何满足逐输入 `Req` 的实现都满足 `ReadsAs`，关闭标志由 `Req_close_of` 和 `spec_close_canon` 对齐。
- `HeadBound`、`BodyBound`：每个模块记录的决策都在上界 `b` 之下。
- `mod_contract`：局部契约加局部上界推出全局契约 `Contract all_inputs (mod_run M) b`。

## 11. 后端视图与解析器精化（BJ08）

- `reads_backend`：`ReadsAs` 推出后端视图一致，即 `be_of I x = be_spec (f x) x`。
- `backend_not_parser`：反过来不成立。`drop_fields (spec lenient)` 丢掉全部字段：后端视图与 `be_spec lenient` 完全一致，但它不满足 `SemanticCloseCoverage … lenient`（`probe_at 0` 带 Host 字段）。

| 性质 | 后端视图一致（`BoundaryAgree`、`be_of`） | 解析器精化（`ReadsAs`） |
| --- | --- | --- |
| 方法、目标、正文、剩余字节一致；转发与走私定理（`ReqFwd`） | 支持 | 支持 |
| 字段、尾部字段一致（Host、Connection、缓存键、字段级定理） | 不支持 | 支持 |
| 关闭语义（`close_of`）、迹与流定理 | 不支持 | 支持 |

所以 BI08 的 `hap_boundary_agree`、`ngx_boundary_agree` 只支持表中第一行。

## 12. 不假设覆盖的实例（BJ09）

`hybrid` 是一个组合实现。头部先用 `strict` 的执行器（`Exec.head_loop`）试一次，失败时改用 HAProxy 的选择 `hap_profile` 再解析一次；正文和中间检查都用 `strict`。各模块记录的是自己实际采用的 profile。

`hybrid_contract : Contract all_inputs (mod_run hybrid) hap_profile` 只由下面这些证明：

- `exec_head_sound`、`exec_body_sound`：来自 `Sound.v` 的 `head_loop_sound`、`req_body_exec_sound`，即执行器对 `Head`、`ReqBody` 的可靠性。
- `fallback_sound`：回退组合保持可靠性。
- `exec_head_bound`、`exec_body_bound`、`fallback_bound`、`strict_below`：记录的决策在 `hap_profile` 之下。

证明中没有出现 `TraceCoverage`、`SemanticCloseCoverage`、`AcceptCoverage` 或它们的等价形式。这些都是结论（`hybrid_confirmed`：对每个 `t ≥ hap_profile` 都有 `TraceCoverage`），不是前提。决策记录逐输入变化：在 `strict` 能解析的输入上记录 `strict`，否则记录 `hap_profile`。

局限：`hybrid` 的模块本身是参考执行器，所以它示范的是证据怎样组合，不是一个真实实现的证据。HAProxy、nginx 模型目前还没有带决策记录的模块化版本，它们的接受上界仍是外部前提（第 4 节）。

## 13. 接到精化框架（BJ10）

- `contract_refines`：契约推出开放读取器之间的精化 `RefinesBy req_sim (open_of I) (open_mr b)`（`ProfileRefine`）。
- `contract_hop_safety`：于是 `safety_preservation` 把 `spec b` 的逐跳性质（`prefix_by`）搬到实现上，只差一个 `req_sim`。
- `contract_trace_inv`：迹上的不变式（`CompTrace.trace_covered_safe`）同样适用。

与 `bridge/theories/ImplEA2.v` 中 EA2 框架的对应关系如下。本阶段没有在 bridge 库里实例化 EA2，下表只是名字的对应：

| EA2 | 本仓库 |
| --- | --- |
| 前向模拟 FwdSim | `RefinesBy`（`ProfileRefine`） |
| 观察保持 ObsPreserved | `req_sim`：方法、目标、版本、字段、正文、尾部一致 |
| 部署迁移 DeployTransfer | `Evidence`、`run_dep`、`evidence_transfer` |
| 模型安全 ModelSecure | `spec b` 的逐跳性质与迹不变式 |

## 14. 后续

- 为 HAProxy、nginx 模型写带决策记录的模块化版本，用 `mod_contract` 证明它们的契约，从而去掉 `AcceptBound` 这个外部前提，或者给出模型内反例。
- 在 `Head` 内部建模字段数和字段长度上限，补全第 9 节的表。
- 在 bridge 库里把 `contract_refines` 实例化为 EA2 的 FwdSim。
