# 实现可信证据（BI、BJ、BK 阶段，`theories/ImplContract.v`、`theories/ContractEvidence.v`、`theories/IndepParser.v`、`theories/DeployDomain.v`、`implementations/nginx/bridge/ImplContractEA.v`）

闭源 profile 推断的 Confirmed 结论依赖两个全局事实：被观察实现 `I` 有接受上界表示（`UpperRepresented`），以及通用部分 `SemanticCloseCoverage I lenient`（`BestApprox.sound_plus_iff`）。BG03 和 BH06 表明，即使解析器具有结构约束、逐点可表示性及通用语义覆盖，任何预先给定的有限观察预算仍不足以普遍确认候选上界或下界表示（BH06 的 `Structured` 本身就含 `SemanticCloseCoverage I lenient`，所以它说的是表示性质不可辨识，不是通用覆盖不可辨识）。对不受限制的实现，通用语义覆盖还需独立证据。BI 阶段给出另一条证据路线：从逐输入、逐决策点的实现事实推出这两个全局事实。这些事实可以由代码审查、精化证明、厂商文档或配置约束分别确立。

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
| HAProxy（`be_hap`） | 对每个 `q` 都已证明：`hap_boundary_agree`，由 `HapReq.hap_req_agree` 推出 | 外部前提；一次观察可以反驳它（`accept_bound_obs`）。BP 证明它在全部输入上对任何 `q` 都不成立（`BlindCompare.hap_accept_bound_false`） |
| nginx（`be_ngx lim`） | 对每个满足 `ngx_agree_profile q` 的 `q` 已证明：`ngx_boundary_agree`，由 `NgxReq.ngx_req_agree` 推出 | 同上；对 `lim0` 同样对任何 `q` 都不成立（`ngx_accept_bound_false`） |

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
| HAProxy、nginx 模型的接受上界 | — | — | `AcceptBound`（BP：在全部输入上不可满足） | 只能在排除源码偏差的部署域上成立，且需由源码模型证明 |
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
| 消息上限 `msg_limit n`：本条消息已消耗的字节数超过 `n` 时 413（两种上限的状态码不同：`msg_limit` 回 413，`limit_wrap` 回 431；目前不影响接受方向的结论，研究拒绝状态码的观察等价时要区分） | 保持 | 保持 | 保持 | `msg_limit_wf`、`msg_limit_reads` |
| 缓冲区上限 `limit_wrap`：整个输入缓冲超过 `n` 时 431 | 保持 | 不保持 | 不保持 | `buffer_limit_not_stable`：`probe_at 0` 在 `n = length (probe_at 0)` 时被接受，后面追加一个字节就被拒绝 |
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

BJ 阶段只给出了与 `implementations/nginx/bridge/ImplEA2.v` 中 EA2 框架的名字对应。BK08、BK09 已在 bridge 库里正式实例化（第 17 节）。按 EA3 的改名，对应关系如下：

| EA2/EA3 | 本仓库 |
| --- | --- |
| 带模型步的前向模拟 `FSimStd`（EA3；EA2 的 `FwdSim` 已改名为 `StepCoverage`） | `contract_fsim`：契约推出连接状态机上的 `FSimStd` |
| 观察保持 `ObsPreserved` | `conn_obs_preserved`：观察 `oc` 在 `req_sim` 下不变 |
| 部署迁移 `DeployTransfer` | 部署条件取恒真；部署证据由 `evidence_impl_secure` 经 `Evidence` 传入 |
| 模型安全 `ModelSecure` | `conn_model_secure`：`SafeConn b` |
| 传递定理 `ea3_transfer` | `contract_impl_secure`、`indep_impl_secure` |

## 14. 证据独立性的维度（BK01；BL01 改名为 I1–I4，与 `docs/assurance.md` 的保证等级 L1–L4 无关）

| 等级 | 含义 | `hybrid`（BJ09） | `indep`（BK07） |
| --- | --- | --- | --- |
| I1 | 契约证明不预先假设全局覆盖结论 | 达到 | 达到 |
| I2 | 决策记录来自实现运行，不是固定的单一 profile | 达到（逐输入在 `strict` 与 `hap_profile` 之间变化） | 未达到（只做 `strict` 的选择） |
| I3 | 底层解析算法独立于 RFC 参考执行器（`Exec`）及其证明（`Sound`） | 未达到（模块就是 `Exec.head_loop`、`Exec.req_body_exec`） | 达到，由 `scripts/check-indep.py` 在证明项层面检查 |
| I4 | 算法按真实产品源码转写 | 未达到 | 未达到（按 RFC 手写的保守解析器） |

两个实例各自达到不同的等级；同时达到 I2、I3 并接近 I4 的实例（例如 HAProxy、nginx 模型的模块化版本）仍是后续工作。

## 15. 部署域：结构保持与运行时过滤（BK02、BK03，`DeployDomain.v`）

`gate D I`（域外 400）对结构的影响：

| 包装 | 契约 | `Stable` | `WellFormedPlus` | 定理 |
| --- | --- | --- | --- | --- |
| `close_wrap` | 保持 | 保持 | 保持 | `close_wrap_wf` |
| `msg_limit` | 保持 | 保持 | 保持 | `msg_limit_wf`、`msg_limit_reads` |
| `limit_wrap` | 保持 | 一般不保持 | 一般不保持 | `buffer_limit_not_stable` |
| `gate D` | 保持（`gate_contract`） | 当且仅当 `GateAccept`、`GateRefuse`、`GateStatus`（`gate_stable_iff`） | 再加 `GatePrefix` 即保持（`gate_wfplus`） | 见下 |

- `gate_stable_iff`：在 `I` 稳定的前提下，`gate D I` 稳定，当且仅当：接受后追加输入不会让输入离开域（`GateAccept`）；域外前缀追加后进入域时，`I` 在新输入上回 400（`GateRefuse`）；`I` 的拒绝不因追加输入离开域而改变状态码（`GateStatus`）。
- `msg_domain_wfplus`：按已读请求判定的域（`msg_domain P I`，例如方法白名单、目标前缀）满足全部条件，`gate` 保持 `WellFormedPlus`。
- `gate_not_stable`：按原始缓冲判定的域不满足。长度上界破坏接受稳定，长度下界破坏拒绝稳定。

分析域与运行时过滤：

- `Contract D I b` 只说域 `D` 内的输入；`Filters D I` 是程序的性质，即它拒绝每个域外输入。
- `filter_lift`：两者合起来才给出全部输入上的契约。`deploy_filter_contract`：没有 `gate` 的部署也一样，但 `Filters` 要单独证明。
- `run_dep_filters`：BJ03 的 `run_dep` 带 `gate`，所以按构造过滤；真实部署未必有这样的过滤器，域外输入被拒绝必须有独立的部署证据。
- `analysis_not_runtime`：反例。`leaky` 在域 `dom_probe` 上满足契约，但不过滤，在域外的一个输入上丢掉字段区，全部输入上的契约不成立。

## 16. 独立实现（BK04–BK07，`IndepParser.v`）

`indep` 是新写的保守解析器，不调用 `Exec` 中的任何函数：

- `get_line`：以 CRLF 结束的行，裸 CR、裸 LF 都拒绝。
- `parse_rl`：按 SP 切出方法、目标、版本，各自用 `Abnf.matchb` 对 RFC 语法检查。
- `fields_loop`：每读一行字段就检查名称和值，不用 `Spec` 里「挂起行」的结构。
- `body3`：拒绝 Transfer-Encoding 和 CONNECT；至多一个全数字的 Content-Length，按长度截取内容。

模块返回三值结果 `r3`：`Ok3`、`Need3`（等待更多输入）、`Bad3`（拒绝）。

局部证据（BK05）只对 `Spec` 的关系证明，不经过参考执行器：

- `pline_strict`：`get_line` 的结果就是 `Spec.pline strict`。
- `parse_rl_sound`：`ReqLine strict`。
- `fields_sound`：`Fields strict`。证明对实现的逐行循环归纳，与 `Spec` 的挂起行结构对齐。
- `head_sound`：`Head strict`。
- `lookup_fv`、`digits_pieces`、`body_sound`：`ReqBody strict`。

组合与失败处理（BK06）：

- `indep_mod`：把 `indep` 包成 BJ 的 `ModImpl`，`indep_head_sound`、`indep_body_sound` 是它的局部契约。
- `mod_run_not_stable`：BJ 的 `mod_run` 把「不完整」和「无效」都变成 400，所以拒绝了它接受的输入的前缀。`indep` 在同一前缀上等待。
- `indep_stable`：三值组合下，接受和拒绝在追加输入后都保持。证明靠 `get_line_app`、`fields_app`（含燃料单调）、`head_app`、`body_app` 和对应的 `*_bad` 引理。
- `indep_wellformed`：`Suffix`、`Progress` 由契约给出（`contract_suffix_progress`），`Stable` 由上一条给出。`ConsumedPrefixSufficient` 由 BL02 补上（第 18 节）。

契约（BK07）：

- `indep_contract b`：对每个 `b`，`Contract all_inputs indep b`。由 `mod_contract` 加 `contract_same_accepts` 得到，没有任何前提。
- `indep_trace`：对每个 profile 都有 `TraceCoverage indep t`。

依赖审计（BK04，`scripts/check-indep.py`）在证明项层面沿 FvHttp 常量走完闭包，检查三件事：

- 实现一侧（`indep`、`head3`、`body3`、`head_sound`、`body_sound`、`indep_stable`、`indep_cps`）只用到 `Bytes`、`Abnf`、`Grammar`、`Viable`、`Spec`、`IndepParser` 本身，以及 `Coverage.parser`、`ParserSpace.Stable`、`PrefixSufficient.ConsumedPrefixSufficient` 三个定义。
- `indep_contract` 不触及任何覆盖陈述（`CloseCoverage`、`CoverDecomp`、名字含 `Coverage` 的常量、`contract_iff_*` 等）。它会用到参考的 `spec` 和 `spec_complete`，因为 `ReadsAs` 本来就是相对 `spec` 陈述的。
- 对照：`hybrid_contract` 确实用到 `Exec.head_loop`，说明审计能看到被禁止的依赖。

剩余假设：

- 可信基是 `Spec` 本身（RFC 的形式化读法）和 `Abnf.matchb`（已由 `matchb_spec` 证明与 `matches` 等价）。
- `indep` 是按 RFC 手写的模型，不是从真实产品转写的，所以达不到 I4。
- 它只接受 strict 的一个子集，所以没有宽松决策，达不到 I2。

## 17. 端到端连接（BK08–BK10，`implementations/nginx/bridge/ImplContractEA.v`）

连接状态机 `cstep P`：状态是已收到的字节、待读字节、已读请求、是否已关闭；每一步或者到达新字节，或者由解析器 `P` 从待读字节读出一个请求。

- `contract_fsim`（BK08）：`Contract all_inputs P b` 推出 EA3 的 `FSimStd`，模型是 `cstep (spec b)`。在这个实例里，实现的每一步都由模型侧对应的一步模拟：到达字节对应 `CS_in`，读请求对应 `CS_read`。EA3 框架允许零步或多步模拟，但这个实例不需要停顿步。关系 `crel` 要求字节和待读字节相同、请求逐个 `req_sim`、模型关闭则实现也关闭。这是带模型步的前向模拟，不是 EA3-01 指出的退化 `StepCoverage`。
- `conn_obs_preserved`：观察 `oc` 是字节、待读字节和每个请求的视图（字段值按 `sq` 规范化），`crel` 保持它。
- `conn_model_secure`：模型的每个可达状态满足 `SafeConn b`。已读请求是客户端字节中连续片段的参考读法，每段单独由 `Req b` 读出，待读字节正是其后剩余的部分。
- `contract_impl_secure`（BK09）：用 EA3 的 `ea3_transfer` 得到 `ImplSecure`，结论是关于实现自身状态的：实现切分字节流的位置与参考 `spec b` 完全一致。部署条件这里取恒真；部署证据经 `evidence_impl_secure` 传入（`Evidence M d b` 推出 `run_dep M d` 的同一结论）。
- `indep_impl_secure`（BK10，首个集成实例）：`indep` 的每个可达连接状态都满足 `SafeConn strict`，没有任何前提。从独立实现的局部证据出发，经契约、前向模拟、观察保持和模型安全，到实现状态上的安全结论，整条链都已机器证明。

尚未连接的部分：这里的模型是单连接、单解析器的 `cstep (spec b)`，不是 EA3 的请求/响应模型 `rrs`。接到 `rr_transfer` 需要把解析器状态嵌入 `ImplRR` 的连接池，留作后续。

## 18. 非空性、生命周期与推断整合（BL，`IndepParser.v`、`IndepService.v`、`implementations/nginx/bridge/ImplLifecycle.v`）

评审 K01 指出：一个永远拒绝的解析器也满足全部覆盖定理和 `SafeConn`。所以安全上界之外，还要证明功能下界：

`Required ⊆ A(indep) ⊆ A(strict)`

### 18.1 结构（BL02）

- `indep_cps`：`indep` 满足 `ConsumedPrefixSufficient`。
  - 证明靠各模块的「截断」引理：`get_line_cut`、`fields_cut`、`head_cut`、`body_cut`。
  - 还需要两条辅助引理：`fields_suffix`（剩余部分是输入的后缀）和 `fields_fuel`（燃料只需输入长度加一）。
- `indep_wfplus`：`indep` 满足 `WellFormedPlus`。

### 18.2 服务语言与功能下界（BL03、BL04，`IndepService.v`）

`Required q` 是对请求描述 `SvcReq`（方法、目标、字段、内容）的布尔条件。它不提 `indep`，只用 RFC 语法（`matchb`）和 `Spec` 的谓词：

- HTTP/1.1，方法是 token 且不是 CONNECT；
- 目标满足 `request_target` 与 `target_ok strict`；
- 每个字段名是非空 token，值已去空白，行余部分合法；
- 恰有一个合法 Host（`host_ok 1`），Connection 无控制字符；
- 没有 Transfer-Encoding；
- 内容或者为空且没有 Content-Length，或者由唯一的全数字 Content-Length 给出长度。

`ser q` 是它的线上形式：请求行、`name: value` 字段行、空行、内容。

主要结论：

- `service_complete`（功能下界）：`Required q` 推出 `indep (ser q ++ rest) = OAccept (svc_request q) rest (negb (persistent 1 fs))`，后面跟任何字节都一样。读出的请求就是 `q` 本身，字段按原样保留。
- `service_sandwich`：同一输入既被 `indep` 接受，也被每个 profile 接受。
- `required_witnesses`：一个 GET 和一个带 5 字节内容的 POST 满足 `Required`，用 `vm_compute` 检查。

`indep` 的服务范围（评审 K01 的表）不变：拒绝 Transfer-Encoding、CONNECT 和多个 Content-Length，没有宽松选择。`Required` 把这个范围写成明确的规格；以后若有人把解析器改得更保守，`service_complete` 就会失败，功能退化不会被安全证明掩盖。

### 18.3 推断一侧（BL05、BL06）

- `strict_probes`、`indep_probes`：24 个探针在 `strict` 下全部拒绝。由契约，`indep` 也全部拒绝。
- `indep_cand`：`strict` 是 `indep` 观察下的候选。
- `indep_upper_rep`、`indep_least_upper`、`indep_sound_plus`：分别得到 `UpperRepresented indep`、`LeastUpper indep strict` 和 `SoundPlus indep`。
- `indep_inferred`：可执行推断 `infer_r (oracle_of indep)` 返回一致的摘要，其解码是 `indep` 的最小上界，并与 `strict` 接受等价。

所以有限观察推断出的候选，恰好是源码级证明支持的最优上近似。局限是 `strict` 是格的最小元，这个实例在辨识上是最简单的情形。

### 18.4 生命周期（BL07、BL08，`ImplLifecycle.v`）

连接状态机 `lstep P` 只在 `Open` 状态下走步，共四种步：

- 到达字节；
- 读请求：解析器要求关闭时进入 `Closed`；
- 拒绝：进入 `Failed s`；
- 输入结束：进入 `Ended`。

解析器回 `ONeedMore` 时只能等字节或输入结束。资源上限由解析器自身体现（例如 `msg_limit`），这里不单独建模。

主要结论：

- `lstep_terminal`：`Closed`、`Failed`、`Ended` 都是终止状态。
- `contract_life_fsim`：契约推出 `FSimStd`。状态关系 `st_rel` 是单向的：
  - 实现可以在参考继续时关闭或拒绝，反过来不行；
  - BM 起 `Failed` 只对应参考的 `Open`（原先是任意状态）；
  - 「模型关闭时实现必定关闭」的准确表述见 19.6 的 `read_close` 与 `life_status`。
- `refusal_one_way`：拒绝不被精化。`indep` 对一条 chunked 请求回 400，而 strict 参考接受它。
- `SafeLife b`：`SafeConn` 加上关闭决定。实现已读的请求是客户端字节中连续片段的参考读法，并且除最后一个以外，参考都不会把它们读成「要求关闭」。也就是说，实现绝不会在参考要求关闭的请求之后再读请求。
- `contract_life_secure`、`indep_life_secure`：经 `ea3_transfer`，`SafeLife` 对实现自身的每个可达状态成立。

评审 K02 区分的三类结论在这里分别是：

| 结论 | 性质 | 定理 |
| --- | --- | --- |
| 分帧与读法安全 | `SafeConn` | `indep_impl_secure` |
| 生命周期安全 | `SafeLife` | `indep_life_secure` |
| 服务完整 | `Required ⊆ A(indep)` | `service_complete`、`service_reachable` |

「每条完整合法消息最终都会被读取」在这里只对 `Required` 中的消息成立：可以到达读取后的状态，但不保证每次运行都会读取。等待与拒绝的一致性、多客户端来源、请求与响应关联都不在本阶段范围内。

### 18.5 非空性（BL09）

- `service_reachable`：任意一串满足 `Required` 且保持连接的请求，整段字节到达后可以依次读完。到达的状态里待读为空，已读的请求正是这串请求。
- `nonvacuous`：GET 加 POST 的两请求运行可达，并且在该状态上 `SafeLife strict` 成立。最终安全定理不是空真的。

### 18.6 集成基线（BL10）

`IndepBaseline` 把下面几项合成一个命题，由 `indep_baseline` 证明：

- 对每个 `b` 的契约；
- `WellFormedPlus`；
- 功能下界 `service_complete`；
- `LeastUpper indep strict` 与 `SoundPlus indep`；
- 实现状态上的生命周期安全；
- 两请求的非空见证。

它在 `scripts/check-assumptions.sh` 的 BL 块里检查没有任何公理。

## 19. 实现族、可辨识与不可辨识（BM，`IndepFamily.v`、`implementations/nginx/bridge/ImplFamily.v`）

评审 P1 指出：BL 的推断测试过于特殊，因为 `indep` 对 24 个探针全答 false，而 strict 正是格的最小元。BM 要证明这套方法确实能区分不同实现的语义，并准确刻画它区分不了的部分。

### 19.1 参数化实现族（BM02、BM03）

- `strip x`：跳过开头的若干个 CR LF。
- `fam θ`：`θ = false` 时就是 `indep`；`θ = true` 时先 `strip` 再交给 `indep`。
- `ptheta θ`：`false` 对应 `strict`；`true` 对应 `pskip`，即只打开第 4 个字段 `skip_leading_empty`。

`fam true` 是一个独立的解析器，它的接受语言严格大于 `fam false`：它接受 `probe_at 3`（开头带一个空行的 GET），`indep` 拒绝。

独立性：`scripts/check-indep.py` 的实现一侧新增根 `fam`、`strip`、`fam_stable`，仍只到达语义模块、`IndepParser` 与 `IndepFamily`。契约一侧新增 `fam_contract`、`fam_cps`，不到达任何覆盖结论。

### 19.2 每个成员的结论（BM04–BM07）

| 结论 | 定理 |
| --- | --- |
| 契约：`Req (ptheta θ)` 读出实现读到的请求 | `fam_req`、`fam_contract`、`fam_contract_self` |
| 结构：`Stable`、`ConsumedPrefixSufficient`、`WellFormedPlus` | `fam_stable`、`fam_cps`、`fam_wfplus` |
| 共同功能下界：`Required ⊆ A(fam θ)`，读法相同 | `fam_service` |
| 上界与最小上界 | `fam_upper_rep`、`fam_least_upper`、`fam_sound_plus` |
| 可执行推断：`infer_r` 给出的 profile 与 `ptheta θ` 接受等价 | `fam_inferred` |
| `ptheta true` 严格高于 strict | `fam_nontrivial` |

`fam true` 的契约证明要用 `Req_mono`（strict ≤ pskip）和 `H_skip_empty` 规则：先由 `indep` 的契约得到 `Req strict`，再加上被跳过的空行。

### 19.3 观测能辨识什么（BM08）

- `fam_identify`：24 个探针答案相同，则 θ 相同。区分点是探针 3。
- `obs_iff_upper`：对任意两个 `UpperRepresented` 的实现 I、J，若最小上界分别为 u、v，则

  24 个探针答案全部相同 ⟺ `acc_equiv u v`。

  观测接口恰好辨识最小上界（在接受等价意义下），不多也不少。

### 19.4 观测辨识不了什么（BM09）

`get_only` 是把 `indep` 放在一个只放行 GET 的消息域后面（`gate (msg_domain …) indep`）。`not_identified` 证明：

- `indep` 与 `get_only` 都 `WellFormedPlus`；
- 两者 24 个探针答案全部相同；
- 两者的最小上界都是 strict；
- 但在 `Required` 中的 POST 请求 `ser q_post` 上，`indep` 接受，`get_only` 拒绝。

所以相同的观测不推出相同的完整语义。推断给出的是上界，上界内部实现接受得更少的部分（这里是消息域的过滤）是观测接口看不到的。

### 19.5 总定理（BM10，`ImplFamily.v`）

`FamTotal I P` 合并：`WellFormedPlus I`、`Required` 的功能下界、`LeastUpper I P`、推断结果与 P 接受等价、实现状态上的 `SafeLife P`。

- `fam_total θ`：`FamTotal (fam θ) (ptheta θ)` 对每个 θ 成立。
- `fam_family`：对所有 θ 成立；两成员的最小上界不接受等价；探针答案辨识 θ。

对应评审中的目标：对每个 θ，`WellFormedPlus(I_θ) ∧ Required ⊆ A(I_θ) ∧ LeastUpper(I_θ,P_θ) ∧ A(Infer(Obs(I_θ))) = A(P_θ) ∧ SafeLife(P_θ,I_θ)`，并且存在 θ1、θ2 使 `A(P_θ1) ≠ A(P_θ2)`。

### 19.6 关闭断言（P2，`ImplLifecycle.v`）

- `st_rel` 收紧：实现 `Failed` 只对应参考 `Open`。
- `read_close`：在一次读取上，参考读同样的字节、留下同样的剩余，读出的请求与实现相似；参考要求关闭时，实现也关闭。
- `life_status`：实现的每个可达状态都有一个参考状态，二者线路字节、待读字节、已读请求一致；参考为 `Closed` 时实现为 `Closed`；实现为 `Failed` 时参考为 `Open`。
- `fam_close`：上面的结论对实现族的每个成员成立。

EOF/进展仍未证明：`Ended` 与 `ONeedMore` 下未完成消息的处理留给后续（见第 20 节）。

### 19.7 集成基线的加强（BM01）

`IndepBaseline` 新增三项：`indep_inferred`（推断结果与 strict 接受等价）、`service_reachable`（任意保持连接的服务请求串可达并读完），以及两请求见证上的 `l_pend x = []`。

假设审计：`IndepFamily` 的 36 个引理加入 `scripts/check-assumptions.sh` 的推断块；`ImplLifecycle` 的 BL 块增加到 16 条；新增 BM 块（3 条，`ImplFamily`）。

## 20. 推断可信的证据义务（BN，`theories/UpperEvidence.v`）

评审指出：BM 的 `obs_iff_upper` 以 `UpperRepresented` 为前提，而对闭源软件这个前提从哪里来，是整套方法最需要正面回答的问题。BN 把它拆开，给出必要条件、充分条件、反例与假设类。

与已有结论的关系：

- `upper_needed`、`upper_rep_not_identifiable`（`Approximation.v`、`BestApprox.v`）已经给出过「观测一致但不 UpperRepresented」的实现 `extra`，但它只是在一个输入上换用 lenient 参考，没有结构性质，也没有推断结果的对照。
- `contract_upper_rep`（`ImplContract.v`）给出过「契约加一个候选在契约界之上」推出 `UpperRepresented`。

BN 不重复这些结论，而是在它们之上补齐刻画、类和证据划分。

### 20.1 两个独立命题（BN01）

- `ObsConsistent I p`：p 与 I 的 24 个探针答案一致（就是 `Cand … (E_box (oracle_of I)) p`）。
- `Upper I p`：p 覆盖 I 接受的一切输入。
- `UpperRepresented I` 是二者对同一个 p 的合取。

主要结论：

- `obs_consistent_iff_infer`：存在一致的 p，当且仅当推断返回 `IConsistent`。
- `upper_rep_iff_infer`：`UpperRepresented I` 当且仅当推断返回 `IConsistent s`，并且 `decode s` 是 I 的上界。观测之外，只剩一个命题需要证据：推断出的 profile 覆盖实现。
- 两个命题互不蕴含：
  - `consistent_not_upper`：一致不推出覆盖（见 20.4）；
  - `upper_not_consistent`：覆盖不推出一致（strict 参考与 lenient）。

### 20.2 必要条件（BN02）

- `ProbeLower I p`：p 在探针上接受的，I 也接受。
- `upper_rep_iff_probe_lower`：`UpperRepresented I` 当且仅当存在上界 p 满足 `ProbeLower I p`，即存在一个在探针上不越界的上界。
- `upper_rep_iff_least`：`UpperRepresented I` 当且仅当最小上界存在，并且它在探针上不越界。
- `least_overshoot_not_rep`：最小上界在某个探针上越界，就不可能 `UpperRepresented`。
- `upper_rep_refuted`：可用于反驳。只要观测到一个 I 接受、而 `decode s` 拒绝的输入，就推翻 `UpperRepresented`。反过来，有限观测无法确认它（已有的 `no_finite_confirmation`）。

### 20.3 结构性充分条件（BN03）

- `contract_probe_upper`：契约 `Contract all_inputs I b` 加上 `ProbeLower I b`，推出 `UpperRepresented I`、`LeastUpper I b` 和 `ObsConsistent I b`。条件分成两部分：
  - 契约是源码层面的局部证明，不提覆盖；
  - `ProbeLower I b` 只涉及 24 个输入。
- `strict_contract_upper`：界为 strict 时，`ProbeLower` 自动成立（strict 不接受任何探针），所以只需契约。

### 20.4 一致不推出覆盖（BN05）

`no_root` 是 `fam true` 放在一个拒绝目标 "/" 的消息域后面。`consistency_not_coverage` 证明：

- 它是 `WellFormedPlus`，有无前提的契约（界为 pskip），所以 pskip 是它的上界；
- 探针 3 的目标是 "/"，被拒绝，于是 24 个答案全为 false，推断返回 `IConsistent s`，且 `decode s` 与 strict 接受等价；
- 但它接受开头带空行的 POST 请求 `w_skip`，strict 拒绝。所以推断结果不是上界，`no_root` 也不 `UpperRepresented`。

这是一个结构良好、独立证明、确有 profile 上界的实现，推断却给出错误的上界。原因是部署域恰好挡掉了区分用的探针。

### 20.5 共享功能下界仍不可辨识（BN04）

`v11_only` 是 `indep` 放在只放行 HTTP/1.1 的消息域后面。`shared_required_not_identified` 证明：

- `indep` 与 `v11_only` 都 `WellFormedPlus`；
- 对每个 `Required` 请求，二者的读法完全相同且都接受；
- 24 个探针答案相同；
- 二者都 `UpperRepresented`，最小上界都是 strict；
- 但在 `GET / HTTP/1.0` 上，`indep` 接受，`v11_only` 拒绝。

所以加上完整的功能下界约束，仍不足以从观测恢复实现的接受语言。

### 20.6 假设类与类级推断正确性（BN06、BN07）

- `Admissible H`：H 中每个实现都 `UpperRepresented`。
- `class_inference`：H 可容许、I ∈ H、推断返回 `IConsistent s`，则 `LeastUpper I (decode s)`。这正是评审要的形式 `Admissible(H) ∧ I ∈ H ∧ Infer(Obs(I)) = P ⟹ LeastUpper(I, P)`。
- `admissible_iff`：只要 H 的成员观测一致，「推断在 H 上处处正确」与「H 可容许」等价。所以可容许性不比需要的更强。对外陈述时必须保留这个前提：若有成员推断冲突，右边对它空真，等价不再成立。

`Admissible` 本身仍是语义定义，不降低证明难度；提供结构性价值的是下面的具体类及其归属定理（`hcontract_admissible`、`hstrict_admissible`、`mod_member`、`evidence_member`、`gate_member`）。

### 20.7 归属证据的分离（BN08、BN09）

两个具体的可容许类：

| 类 | 归属条件 | 可容许 |
| --- | --- | --- |
| `HContract b` | 契约 `Contract all_inputs I b`（源码义务）且 `probe_lowerb I b = true`（24 次运行的观测义务，`probe_lowerb_spec`） | `hcontract_admissible` |
| `HStrict` | 契约界为 strict（只有源码义务） | `hstrict_admissible` |

成员：

- `fam_member θ`：`fam θ ∈ HContract (ptheta θ)`；
- `indep_member`、`get_only_member`、`v11_member`：属于 `HStrict`。

非成员：`no_root_excluded`。`no_root` 有源码契约，但 `probe_lowerb no_root pskip = false`，并且它不属于任何可容许类。

归属证据的来源（BN09）：

- `evidence_member`：已有的部署证据 `Evidence M d b`（实现模型在部署域上的契约）加上观测检查，推出 `run_dep M d ∈ HContract b`。
- `mod_member`：模块化实现的局部证明（`HeadSound`、`BodySound`、`HeadBound`、`BodyBound`，经 `mod_contract`）加上观测检查。
- `gate_member`：部署域只要放行 b 接受的探针，就保持归属。

### 20.8 条件保证（BN10）

- `conditional_guarantee b I`：I ∈ `HContract b`，则推断返回 `IConsistent s`，并且
  - `LeastUpper I (decode s)`；
  - `decode s` 与 b 接受等价；
  - `SoundPlus I`，即每个被确认的判定都对 I 成立。
- `evidence_guarantee`：同样的结论，前提换成已有的 `Evidence` 加观测检查。

外部假设，全部列明：

| 假设 | 性质 | 由谁承担 |
| --- | --- | --- |
| 契约 `Contract all_inputs I b`（或 `Evidence`、模块局部证明） | 源码义务 | 对实现模型的 Rocq 证明，独立性由 `scripts/check-indep.py` 一类审计检查 |
| `probe_lowerb I b = true` | 有限观测义务 | 24 次运行；在模型中可计算（`vm_compute`） |
| 模型 I 就是被观测的软件 | 建模假设 | 不形式化；对真实产品需要源码对应（I4，主线 IC/RC） |
| 观测接口忠实（`oracle_of I` 即实际接受与否） | 建模假设 | 不形式化 |

其余步骤都是机器证明，`scripts/check-assumptions.sh` 的推断块检查本文件的 38 条结论都没有公理。

## 21. 观测记录作为证据（BO，`theories/ObsEvidence.v`）

BN 把推断可信拆成源码义务（契约）与观测义务（`ProbeLower`）。BO 让观测义务从一份独立的观测记录中取得，并让记录与数学 oracle 的关系作为显式前提进入定理。

### 21.1 记录、结果与部署身份（BO01、BO02、BO07）

- `Verdict`：`VAccept`、`VReject s`、`VUnknown`、`VError`。未知与观测错误单独成类，不等同于拒绝。
- `DeployId`：部署身份，含版本、配置、长度上限、关闭标志和部署域的名字；部署域经注册表 `Registry` 解释。`dep_of reg i` 由身份唯一确定一个 `Deployment`。
- `ObsRecord`：一个部署身份加一串（输入，结果）。它与 `oracle_of` 是不同的对象。

### 21.2 忠实性与完整性（BO03、BO04）

- `Faithful es I`：记录中每条接受或拒绝都是 I 的实际行为；未知与错误不作任何断言。
- `FaithfulObservation R M reg`：记录忠实于它自己所名的部署上运行的实现。这是外部假设，在下面每个定理里都作为前提出现。
- `answer`：对一个输入，记录给出已知、缺失（只有未知或错误条目，或没有条目）或冲突三种答案。
- `conflict_unfaithful`：有冲突的记录不忠实于任何实现。所以冲突可以直接用来否定忠实性假设。
- `complete R`：24 个探针都有已知答案。`sufficient R b`：b 在探针上接受的，记录都显示为接受。二者以及 `applicable` 都是可计算的检查。

### 21.3 从记录到观测义务（BO05）

- `record_probe_lower`：忠实且充分的记录推出 `ProbeLower I b`。记录不必完整。
- `infer_r_probes`：推断只读 24 个探针。
- `record_infer`：忠实且完整的记录，按普通 oracle 交给已有的 `infer_r`，结果与实现自身 oracle 的推断结果相同。

记录不被逐点汇总成三值 profile：已有的 `three_valued_loses` 说明那样会丢失候选之间的关联。记录只在完整时被读成 oracle，推断算法沿用 `infer_r`。

### 21.4 保守性（BO06）

- `unknown_inert`、`unknown_faithful`：追加未知或错误条目，不改变任何答案，也不改变忠实性。
- `answer_only_inert`：一个输入只有未知或错误条目时，答案是缺失。
- `missing_insufficient`：b 接受的某个探针答案缺失，记录就不充分。所以未知结果永远不会被当作已确认的接受。

### 21.5 证据的适用与复用（BO08）

- `applicable R i`：记录所名的部署身份就是 i（可判定）。
- `reuse_ext`：两个实现在所有输入上接受与否相同，忠实性就可以转移。
- `reuse_domain_ext`：两个身份只差部署域的名字，且注册的部署域逐点相同，则两次运行相同。
- `reuse_needs_identity`：同一份记录 `rec0` 不适用于只差部署域的 `id1`，在那里也不忠实（部署域拒绝探针 3）。一般情况下证据不能跨部署复用。

### 21.6 条件保证（BO09、BO10）

- `record_member`：实现证据 `Evidence` 加上忠实、适用、充分的记录，推出 `HContract b`。
- `partial_guarantee`：记录不完整时，结论是实现自身 oracle 的推断结果为 b 的最小上界。
- `observed_guarantee`：评审要求的总定理。

  `Evidence(M, d, b) ∧ FaithfulObservation(R) ∧ applicable(R, d) ∧ complete(R) ∧ sufficient(R, b)` ⟹ 由记录推断得 `IConsistent s`，`LeastUpper(run_dep M d, decode s)`，`decode s` 与 b 接受等价，且 `SoundPlus`。

- `observed_witness`：模型中的实例，说明前提可以同时满足。`fam true` 部署在全域上，记录含 24 条探针结果，外加一条未知和一条错误。

信任来源：

| 前提 | 性质 | 如何得到 |
| --- | --- | --- |
| `Evidence M d b` | 源码义务 | 对实现模型的机器证明 |
| `FaithfulObservation R M reg` | 外部假设 | 不形式化；冲突记录可否定它（`conflict_unfaithful`） |
| `applicable`、`complete`、`sufficient` | 可判定检查 | 对记录计算 |
| 注册表 `reg` 对部署域的解释 | 外部假设 | 部署配置与模型的对应 |
| 模型 M 就是被观测的软件 | 外部假设 | 源码对应（I4） |

### 21.7 三种使用场景

| 场景 | 能给出的保证 |
| --- | --- |
| 有源码、有契约证明 | 机器证明的条件保证（`observed_guarantee`，外部假设只剩观测忠实性与部署对应） |
| 闭源、有可信厂商契约或其他实现证据 | 建立在外部证据上的条件保证（`Evidence` 由外部提供） |
| 完全黑盒、只有有限观测 | 候选 profile；无法无条件确认覆盖（`consistency_not_coverage`、`no_finite_confirmation`） |

假设审计：本文件 23 条结论加入 `scripts/check-assumptions.sh` 的推断块。

## 22. 模型内盲推断对照（model-level blind comparison，BP，`theories/BlindCompare.v`）

BP 在已有模型上做独立的形式化对照（模型内盲推断对照）：用模型计算出 24 个探针的观测记录，作为字面量冻结；推断只读这些记录，再与源码层面的证据比较。全部在模型中进行，不涉及任何网络测试。

### 22.1 安全的记录推断入口（BP01）

`infer_rec R : RecordInference` 是从记录到结果的唯一入口：

- 某个探针的答案冲突时，返回 `RIConflict k`（`infer_rec_conflict`：此时记录不忠实于任何实现）；
- 某个探针缺失时，返回 `RIIncomplete k`（`infer_rec_incomplete`）；
- 只有其余情况才返回 `RIResult r`。`infer_rec_result` 证明此时记录完整，`infer_rec_sound` 证明忠实时 r 就是实现自身的推断结果，`infer_rec_complete` 证明完整记录必得 `RIResult`。

`oracle_rec` 仍保留，但不完整记录不会经由 `infer_rec` 产生看似有效的结果。

### 22.2 部分记录的加强（BP02）

- `sufficient_record_oracle`、`sufficient_record_infer`：在契约 `Contract all_inputs I b` 下，忠实且充分的记录读成 oracle 后，在 24 个探针上与实现一致，推断结果相同，不需要 `complete`。理由正是评审给出的三点。
- `observed_guarantee_sufficient`：BO 总定理去掉 `complete` 前提。
- `contract_needed`：去掉契约就不成立。空记录对 `fam true` 忠实，对 strict 充分，但读出的推断结果与 `fam true` 的不同。所以这一加强只适用于有契约的场景，不能推广到纯黑盒。

### 22.3 分层忠实性（BP03）

| 层 | 记录的拒绝表示 | 定义 |
| --- | --- | --- |
| 接受忠实 | 实现没有接受（可能是等待） | `Faithful`（BO） |
| 结果忠实 | 实现返回 `OReject`（不是 `ONeedMore`） | `OutcomeFaithful` |
| 状态码忠实 | 实现返回 `OReject s`，s 与记录相同 | `StatusFaithful` |

- `status_outcome`、`outcome_accept`：强层推出弱层。
- `outcome_strict`：`indep` 对空输入等待，记成拒绝时接受忠实但结果不忠实。
- `status_strict`：一次拒绝记成别的状态码时，结果忠实但状态码不忠实。

后端模型（`ReqFwd.backend`）只给出接受与否，所以对它们只用接受忠实。

### 22.4 冻结记录与独立性（BP04、BP07、BP09）

- `rec_hap`、`rec_ngx`：HAProxy、nginx 函数模型在全部输入上的 24 条记录。
- `rec_hap_d`、`rec_ngx_d`：同一模型部署在「不含两个连续空格」的部署域 `in_d` 上的记录（部署域编号 1）。
- `rec_fam θ`：实现族的记录，另含一条未知条目。

每份记录都是字面量。它们对模型的忠实性由 `rec_*_faithful` 对模型计算核对，这是唯一接触模型的地方。

这里证明的是：推断计算不依赖参考答案，冻结记录与模型的接受行为一致。没有证明的是：人工写下记录的过程具有实验盲性，模型与实际运行的二进制对应，外部采集没有引入偏差。

`scripts/check-blind.py` 在证明项层面审计（已加入 CI）：

- `infer_rec` 和全部冻结记录只到达 Bytes、H1Infer、InferResult、ObsEvidence 与本文件；
- 不到达任何模型（Hap*、Ngx*、ReqFwd、InferenceValidation）、独立解析器、`ImplContract`，也不到达任何 profile 记录（`hap_profile`、`strict`、`lenient`、`pskip`、`ptheta`）；
- 对照项：`rec_hap_faithful` 确实到达 HAProxy 模型。

### 22.5 源码证据（BP05、BP06）

- `hap_no_upper`、`ngx_no_upper`：源码层面已证明的偏差 `HapReq.hap_dev_target`（目标含 `"`）和 `NgxReq.ngx_dev_host_pct`（Host 含非法百分号编码）都是模型接受、而任何 profile 都不接受的输入，并且都落在 `in_d` 部署域内。所以无论在全部输入上还是在 `in_d` 上，都没有任何 profile 是模型的上界。
- `hap_accept_bound_false`、`ngx_accept_bound_false`：第 4 节的外部前提 `AcceptBound` 对任何 profile 都不成立，`hap_contract`、`ngx_contract` 在全部输入上是空真的。接受上界只可能在排除这些偏差的部署域上取得。
- `hap_profile_overshoot`：从 HAProxy 源码读出的 profile 记录 `hap_profile` 在两个探针上比模型宽：
  - 探针 10：HTTP/1.0 的 GET 带 chunked 内容，模型按 `h1_handle_headers` 的 413 规则拒绝，这条依赖方法的规则不在 profile 空间里；
  - 探针 12：request-line 中的裸 CR。
  
  所以 `hap_profile` 不是候选。

### 22.6 对照结果（BP08、BP10）

| 实现 | 盲推断（`infer_rec`） | 源码证据 | 结论类别 | 定理 |
| --- | --- | --- | --- | --- |
| `fam false`（`indep`） | `IConsistent s`，`decode s` 与 strict 接受等价 | 契约 `fam_contract_self`，`HContract` 成员 | 推断与源码最小上界接受等价 | `blind_fam` |
| `fam true` | `IConsistent s`，`decode s` 与 pskip 接受等价 | 同上 | 推断与源码最小上界接受等价 | `blind_fam` |
| HAProxy 模型，全部输入 | `IConflict` | 无任何 profile 上界；`AcceptBound` 不可满足；`hap_profile` 不是候选 | 证明不满足 UpperRepresented；推断正确地报告冲突 | `blind_hap` |
| nginx 模型，全部输入 | `IConflict` | 无任何 profile 上界；`AcceptBound` 不可满足 | 同上 | `blind_ngx` |
| HAProxy 模型，`in_d` 部署域 | `IConsistent s` | 无任何 profile 上界，偏差在域内 | 推断一致但不覆盖实现（BN05 现象在真实模型上出现） | `blind_hap_d` |
| nginx 模型，`in_d` 部署域 | `IConsistent s` | 同上 | 同上 | `blind_ngx_d` |

`blind_matrix` 把上面各项合成一个定理。

几点说明：

- 两个模型都没有恢复出源码 profile，这不是推断失败。在全部输入上，冲突结果是正确的；在 `in_d` 上，一致结果之所以错误，是因为实现在 profile 空间之外接受输入，这正是 BN 中 `consistency_not_coverage` 刻画的情形。
- 源码给出的 `hap_profile` 本身也不是模型的上界（`hap_no_upper`），所以与它不相等也不能判为推断失败。
- 「推断覆盖实现、但与源码保守上界不同」这一类，本次实例中没有出现。
- 证据不足的部分：在排除偏差的部署域上，两个模型的 `AcceptBound` 都尚未证明。

### 22.7 证据矩阵

| 证据项 | `fam` | HAProxy 模型 | nginx 模型 |
| --- | --- | --- | --- |
| 实现模型 | 独立解析器（I3，`check-indep.py`） | 按源码转写的函数模型 | 按源码转写的函数模型（IC 有 C 对应） |
| 边界一致 | 由契约给出 | `hap_boundary_agree` | `ngx_boundary_agree` |
| 接受上界 | `fam_contract_self` | 全部输入上不可满足；在受限域上未证明 | 同左 |
| 冻结记录忠实 | `rec_fam_faithful`（接受忠实） | `rec_hap_faithful`、`rec_hap_d_faithful` | `rec_ngx_faithful`、`rec_ngx_d_faithful` |
| 推断独立性 | `check-blind.py` | 同左 | 同左 |
| 未满足的假设 | 模型就是被观测软件 | 受限域上的 `AcceptBound`；模型对应 | 同左 |

假设审计：本文件全部结论加入 `scripts/check-assumptions.sh` 的推断块。

## 23. Profile v1 的表达能力（BQ，`theories/Expressiveness.v`）

BP 显示 nginx、HAProxy 函数模型接受任何 profile 都不接受的输入。BQ 刻画 Profile v1 能表达什么，以及如何显式表达它表达不了的部分。Profile v1 不变。

### 23.1 概念（BQ01–BQ04）

| 概念 | 定义 |
| --- | --- |
| `Representable I` | 存在 profile 上界 |
| `ExactRepresentable I` | 存在接受语言与 I 完全相同的 profile |
| `Residual I x` | I 接受 x，而 lenient 不接受 x |

- `lmax_lenient`：所有 profile 接受语言的并 `L_max` 就是 `A(lenient)`。
- `rep_iff_lenient`：存在上界，当且仅当 lenient 是上界（即已有的 `upper_exists_iff`）。
- `rep_iff_no_residual`：存在上界，当且仅当残差为空。
- `residual_not_rep`：一个残差输入就足以证明不可表示。

所以对残差非空的实现，增加观测无济于事：Profile v1 中不存在覆盖它的上界。

### 23.2 层级（BQ05）

```
ExactRepresentable ⟹ UpperRepresented ⟹ ∃ LeastUpper ⟹ Representable ⟺ Upper I lenient ⟺ 残差为空
```

| 蕴含 | 定理 | 反向 |
| --- | --- | --- |
| 精确 ⟹ UR | `exact_ur` | 不成立：`ur_not_exact`（`get_only`） |
| UR ⟹ 存在最小上界 | `ur_least` | 不成立：`least_not_ur`（`no_root` 的最小上界是 pskip，但它不是 UR） |
| 存在最小上界 ⟹ 可表示 | `least_rep` | 在上界可判定时成立（`rep_least_dec`）；以排中律为前提时成立（`rep_least_em`，排中律只作定理前提，不作公理） |
| 可表示 ⟺ lenient 是上界 ⟺ 残差为空 | `rep_iff_lenient`、`rep_iff_no_residual` | 等价 |

评审担心有限空间只保证极小元、未必有最小元。已有结论排除了这个间隙：

- `MeetClosure.meet_is_intersection`：meet 的接受语言就是交集；
- `minimal_is_least`（即 `MeetClosure.minimal_upper_least`）：每个极小上界都是最小上界。

所以「存在上界 ⟹ 存在最小上界」只差构造性：一般的实现无法判定 `Upper I p`，不用排中律就不能构造出最小上界。在实例上，最小上界通常可以直接证明，例如 `no_root_least`：任一上界与 pskip 的 meet 仍是上界，它接受 `w_skip`，而 strict 不接受 `w_skip`，于是它必须回答探针 3。

### 23.3 严格性见证（BQ06）

| 实现 | 精确 | UR | 最小上界 | 可表示 |
| --- | --- | --- | --- | --- |
| `spec strict` | 是 | 是 | strict | 是 |
| `get_only`、`indep` | 否（`ur_not_exact`） | 是 | strict | 是 |
| `fam θ` | — | 是 | `ptheta θ` | 是 |
| `no_root` | 否 | 否（`least_not_ur`） | pskip（`no_root_least`） | 是 |
| HAProxy、nginx 模型（全部输入或 `in_d` 域） | 否 | 否 | 无 | 否（残差 `w_hap`、`w_ngx`） |

### 23.4 契约成立与前提可满足（BQ07）

- `residual_refutes_contract`：部署域 D 内的一个残差输入，推翻 D 上的任何契约。所以域内残差为空是 D 上存在契约的必要条件。
- `residual_refutes_accept_bound`：后端的一个残差输入，推翻任何 profile 的 `AcceptBound`。
- `hap_vacuous`、`ngx_vacuous`：残差 `w_hap`、`w_ngx` 是源码偏差 `hap_dev_target`、`ngx_dev_host_pct` 的字面量，等式由 `w_hap_eq`、`w_ngx_eq` 核对。
- `hap_d_no_contract`、`ngx_d_no_contract`：BP 的 `in_d` 域上同样不存在任何契约，因为偏差输入落在域内。

条件定理的两件事要分开：一是蕴含本身成立（机器证明），二是前提可满足（需要单独证明非空性）。

### 23.5 已证伪前提的下游审计（BQ08）

`scripts/check-vacuous.py`（已加入 CI）分两遍检查。

- 文本：扫描 `theories/` 与 `implementations/nginx/bridge/` 中 `hap_contract`、`ngx_contract`、`AcceptBound` 的全部使用。它们只允许出现在定义处（`ImplContract.v`）和推翻它们的文件（`BlindCompare.v`、本文件）；任何 Hint 或 Ltac 提及这些名字也算失败。
- 证明项（BR 补充）：以所有直接或间接依赖 `ImplContract` 的模块（含 `implementations/nginx/bridge/`）中每个顶层声明为根，沿 `Print` 出的证明项传递追踪 FvHttp、FvNgxBridge 常量，机制与 `check-indep.py`、`check-blind.py` 相同。这样经由中间引理、记号、提示或策略的间接使用也能看到。检查两件事：除两条定理自身外，没有任何声明到达 `hap_contract`、`ngx_contract`；到达 `AcceptBound` 的声明恰好是脚本中 `PREMISE_USERS` 列出的定义、条件定理和推翻它的定理。

| 结论 | 处理 |
| --- | --- |
| `hap_contract`、`ngx_contract` | 全部输入上空真；没有任何其他定理使用它们 |
| `backend_contract` | 保留：一般的条件定理，前提对 `be_spec q` 一类后端可满足 |
| `accept_bound_obs` | 保留：它正是用来推翻前提的工具 |
| `hap_boundary_agree`、`ngx_boundary_agree` 及主线其余结论 | 不依赖 `AcceptBound`，不受影响 |
| 受限域实例 | 需单独证明前提可满足；`in_d` 已被证明不可满足（23.4） |

### 23.6 抽象范围外的显式结果（BQ09）

`classify R cert : Scope` 有四种结果：

- `SNotRepresentable w`：证书中某个输入 w 被记录显示为接受，而 lenient 拒绝它；
- `SRecordConflict k`：记录本身冲突（探针 k 有两个不同答案），任何确定性实现都不忠实于它；
- `SModelConflict`：记录一致，但推断在 Profile v1 中冲突，即实现超出 v1 的表达范围；
- `SInsufficient k`：探针 k 缺失；
- `SConsistent s`：一致，但只是候选。

证书检查先于推断。相关定理：

- `classify_not_rep`：结果为 `SNotRepresentable` 且记录忠实时，实现不可表示；
- `classify_record_conflict`：结果为 `SRecordConflict k` 时，k < 24，且没有实现忠实于该记录；
- `classify_model_conflict`：结果为 `SModelConflict` 且记录忠实时，实现的推断为 `IConflict`，实现不是 UR；
- `classify_insufficient`：结果为 `SInsufficient k` 时，探针 k 的答案缺失；
- `classify_consistent`：结果为 `SConsistent s` 时，只给出实现自身的推断结果和候选性质，覆盖需要另有 `HContract` 证据。

### 23.7 分类定理（BQ10）

`expressiveness_matrix` 把 23.3 的表与 BP 记录的分类合在一起：

- `rec_hap_d`、`rec_ngx_d` 在不带证书时分类为 `SConsistent`；
- 加上残差条目和证书后（`rec_hap_dc`、`rec_ngx_dc`），分类为 `SNotRepresentable`；
- 全域记录分类为 `SModelConflict`（记录一致，冲突来自模型超出 v1）。

也就是说，一致的推断结果在没有残差证据时会误导，显式结果类型把这种情况分开。

假设审计：本文件全部结论加入 `scripts/check-assumptions.sh` 的推断块。

BR 补充（`CoreResidual.v`）：证书不必手工给出。`record_cert R` 取出记录中所有已记录为接受、而 lenient 拒绝的输入，`classify_auto R = classify R (record_cert R)`。`classify_auto_complete`：只要记录中有一个这样的条目，`classify_auto` 就返回 `SNotRepresentable`，即相对于有限记录完备；`classify_auto_sound`：返回 `SNotRepresentable v` 且记录忠实时，v 是实现的残差，实现不可表示。完备性只相对于记录本身：记录之外的残差看不到。`classify_auto` 先检查残差证书，所以同一记录在别的输入上自相矛盾时也可能先返回 `SNotRepresentable`（其可靠性仍以忠实为前提）。BS 补充了记录质量报告：`classify_report R` 同时给出分类与 `record_conflicts R`（记录中答案自相矛盾的输入，`record_conflicts_spec`）；列表非空时没有实现忠实于记录（`report_unfaithful`），为空时记录中没有冲突答案（`report_clean`）。

## 24. Profile v2 的基础：核心与残差（BR，`theories/CoreResidual.v`）

本节只研究抽象语义，不改变 HTTP 解析规则，Profile v1 的 24 个参数和全部 v1 结论保持冻结。记 L = A(lenient)，即所有 profile 语言的并（`lmax_lenient`）。

### 24.1 分解（BR01–BR04）

- `core I x = acc (I x) && facc lenient x`，即 Core(I) = A(I) ∩ L；
- `residual I x = acc (I x) && negb (facc lenient x)`，即 Residual(I) = A(I) \ L；
- `core_parser I`：只接受核心的解析器（`ContractEvidence.gate` 的实例，`core_parser_acc`）。

定理：`decompose`（A(I) = Core ∪ Residual）、`disjoint`（两者不交）、`residual_spec`（与 BQ 的 `Residual` 一致）、`canonical_unique`（任何把 A(I) 分成 L 内一部分和 L 外一部分的拆分，就是这一个）。

### 24.2 核心的 v1 上界（BR05、BR06）

- `core_representable`：核心总有 v1 上界（lenient）；
- `core_least_dec`、`core_least_em`：在可判定性前提或排中律前提下核心有最小上界（复用 BQ 的 `rep_least_dec`、`rep_least_em`，前提显式给出，不引入公理）；
- `upper_iff_core`：`Upper I p` 当且仅当核心在 p 之下且残差为空；
- `least_upper_core`：I 可表示时，I 的最小上界就是核心的最小上界。

### 24.3 扩展上界（BR07、BR08）

- `ExtendedUpper I P R`：A(I) ⊆ A(P) ∪ R；
- `Outside R`：R ∩ L = ∅。

`extended_iff`：在 `Outside R` 下，`ExtendedUpper I P R` 当且仅当 Core(I) ⊆ A(P) 且 Residual(I) ⊆ R。于是扩展上界的义务拆成核心上的 v1 义务和残差上的义务两部分。

边界：

- `outside_needed`：去掉 `Outside`，拆分不成立。取 R 为全集，`spec lenient` 有扩展上界 `(strict, R)`，但核心不在 strict 之下；
- `residual_outside`、`residual_least`：残差本身满足 `Outside`，并且是可接受的 R 中最小的；
- `trivial_r_iff`（BS 加强，原 `trivial_r_core_empty` 是其中一个方向）：取 R = A(I) 满足 `Outside` 当且仅当核心为空。所以 `Outside` 已排除了“把整个实现语言放进 R”这种平凡做法，除非实现本来就完全在 v1 之外；
- `outside_top_trivial`：但 `Outside` 不排除最大的 R，即 L 的补集 `r_top`。对任何实现，`(lenient, r_top)` 都是扩展上界，没有提供任何接受范围的限制。这一退化情形是 BS（第 25 节）的出发点。

### 24.4 保守扩展（BR09）

- `conservative_empty`：R 为空时，`ExtendedUpper I P R` 就是 v1 的 `Upper I P`；
- `conservative_no_residual`：实现的残差为空时，任何满足 `Outside` 的 R 都不改变结论。

所以 v1 的每个上界结论在 v2 中原样成立。

### 24.5 实例（BR10）

`core_residual_matrix`：

- HAProxy、nginx 模型（`set_parser o_hap`、`set_parser o_ngx`）：核心与残差都非空（`probe_at 0` 在核心中，`w_hap`、`w_ngx` 在残差中）；`(lenient, residual)` 是扩展上界；核心可表示，模型本身不可表示；
- 独立实现族 `fam θ`：残差为空（`fam_no_residual`），对任何满足 `Outside` 的 R，`(ptheta θ, R)` 是扩展上界，且 `ptheta θ` 是核心的最小上界。

### 24.6 限制

- 只涉及接受集合。字节集合 R 不描述读到的请求、剩余字节、关闭决定或轨迹，所以本节的任何结论都不推出 `Contract`、`SafeLife` 或 `SoundPlus`。
- R 在本节中是任意满足 `Outside` 的布尔函数。BS（第 25 节）把它限制为有限个固定类别的并。扩展的解析结果与契约语义（BT），以及现有安全性质的保守扩展与迁移（BU），都尚未开始。
- `core_parser` 只是接受语言的投影，不是流式解析器的投影。`core_parser_not_stable`：`spec lenient` 满足 `ParserSpace.Stable`，但 `core_parser (spec lenient)` 不满足，因为它对一个尚未收齐的合法消息前缀返回 `OReject 400`，而补齐后又接受。所以不能一般地由 `WellFormedPlus I` 推出 `WellFormedPlus (core_parser I)`。本节的接受语言结论不受影响；BT 需要另行设计保留 `ONeedMore` 语义的结构化投影。

假设审计：本文件全部结论加入 `scripts/check-assumptions.sh` 的推断块。

## 25. 受约束的残差抽象与最优近似（BS，`theories/ResidualDomain.v`）

第 24 节的 `Outside` 允许 R 取 L 的补集，这样的扩展上界覆盖任何实现（`outside_top_trivial`）。BS 把 R 限制为有限个预先固定的类别的并，相当于为残差建立一个有限抽象域。本节仍只涉及接受集合，Profile v1 保持冻结。

### 25.1 类别、空间约束与正交性（BS01–BS03）

- `RDom`：类别数 `rn` 与分类器 `rc : bytes -> nat`（取值小于 `rn`）。分类器只读字节，不以任何解析器、profile 或实现为参数；
- `rclass D i x = negb (facc lenient x) && (rc x =? i)`，即 C_i = { x ∉ L | rc x = i }；
- `rclass_outside`、`rgamma_outside`：每个类别以及每个 γ(S) 都满足 `Outside`；
- `rclass_disjoint`：类别两两不相交；`rclass_cover`：类别覆盖 L 的补集。

### 25.2 具体化与抽象（BS04、BS05）

- `gamma D S x = negb (facc lenient x) && S (rc x)`，即 γ(S) = ⋃_{i∈S} C_i；
- `rgamma_spec`、`rgamma_mono`、`rgamma_union`；`rgamma_inter`：γ(S ∩ T) = γ(S) ∩ γ(T)，依赖类别不相交；
- `InAlpha D X i`：类别 i 与 X 相交，这是一个存在性命题；`IsAlpha D X S`：S 恰好是 α(X)。

存在性与可计算性分开：

- `alpha_dec`：给出每个类别的可判定性时，α(X) 存在；
- `alpha_em`：以排中律为前提（假设，不是公理），α(X) 存在。类别有限，所以逐个类别构造，不需要选择公理；
- `alpha_list`：在有限输入列表上 α 可以计算（`alpha_list_spec`）。

### 25.3 Galois 连接与最优残差近似（BS06、BS07）

- `galois`：对 L 之外的 X，α(X) ⊆ S 当且仅当 X ⊆ γ(S)；
- `best_sound`：Residual(I) ⊆ γ(α(Residual(I)))；
- `best_least`：任何覆盖残差的 S 都包含 α(Residual(I))；
- `record_alpha_lower`：忠实记录中残差证书（`record_cert`）所在的类别都属于 α(Residual(I))，所以记录给出最优类别集合的一个可计算下界。

### 25.4 退化与精度（BS08）

- `rgamma_top`、`top_admissible`：全部类别的并就是 L 的补集，`(lenient, top)` 覆盖任何实现；
- `Exact D I S`：γ(S) 恰好等于残差。`exact_iff`：最优类别集合精确，当且仅当残差相交的每个类别都整个落在残差中；
- `Informative D S`：S 排除了某个非空类别。`informative_iff`：等价于 γ(S) 没有取满 L 的补集；`best_informative_iff`：最优类别集合有信息量，当且仅当某个非空类别与残差不相交。

所以一个残差描述可以分成三种：精确（`Exact`），严格的保守近似（覆盖残差、有信息量但不精确），以及退化的最大近似（`top`，没有信息量）。

### 25.5 扩展 Profile 偏序（BS09）

- `Ext = Profile × (nat -> bool)`，`eacc D (P, S) x = facc P x || gamma D S x`，即 A(P⁺) = A(P) ∪ γ(S)；
- `ext_le`：P 上的 `accept_le` 加类别集合的包含（只看小于 `rn` 的类别）；`eacc_mono`：按此序单调；
- `ext_le_iff`：类别都非空（`NonEmpty`）时，这个分量序就是扩展接受语言的包含序；
- `ExtUp D I E`：E 是 I 的扩展上界；`ext_up_iff`：等价于核心在 P 之下且残差在 γ(S) 中（BR 的 `extended_iff` 的实例）；
- `ext_conservative`、`ext_le_v1`、`ext_up_v1`：S 为空时，接受语言、序和上界都退化为 v1。

### 25.6 总定理与实例（BS10）

`optimal_extended`：若 P* 是核心的最小上界、S* = α(Residual(I))，则 (P*, S*) 是 I 的扩展上界，并且在分量序下小于 I 的任何扩展上界；`optimal_language` 是按接受语言包含的版本。核心最小上界存在的前提显式保留（第 24.2 节）；`optimal_exists_em` 在排中律前提下给出存在性。

实例 `rd3`（三个类别，只读字节）：

- 类 0：第一行含有请求目标中不允许的字节（`"`、`<`、`>`、`{`、`}`、`|`、`\`、`^`、`` ` ``）；
- 类 1：否则，含有 `%`；
- 类 2：其余。

`scripts/check-blind.py` 在证明项层面审计 `rc3` 只到达 Bytes 与 ResidualDomain。`residual_domain_matrix`：

- 三个类别都非空（`rd3_nonempty`，见证 `w_hap`、`w_ngx`、空输入）；
- HAProxy 模型的任何扩展上界都含类 0（`hap_needs_class`），nginx 模型的都含类 1（`ngx_needs_class`）。目前尚未建立求取这两个模型完整最优残差类别集合的可执行方法，已有证据只给出了必要类别的下界（对单个输入计算 `residual I x` 是可以的；难点在于判断某个类别中是否存在被接受的输入，这是无限输入空间上的存在性问题，本文没有证明它对这两个模型不可判定）；
- 合成实现 `syn`（L 加类 0）：最优扩展上界是 `(lenient, {0})`，它精确、有信息量，并且严格小于 `(lenient, top)`（`syn_optimal`）；
- 独立实现族 `fam θ`：残差为空，最优扩展上界是 `(ptheta θ, ∅)`，就是 v1 的最小上界（`fam_optimal`）。

### 25.7 限制

- 类别由人选定。`rd3` 只是数学演示，不作为正式的 v2 分类标准：类别越粗，最优近似越不精确。`check-blind.py` 只确认分类器在定义依赖上独立于实现；分类依据是否有合理的语义解释、是否适用于其他实现、是否支持流式语义（第 26 节说明 `rd3` 的类 2 含空输入，因而不支持），都需要另行研究。BS 只给出评价分类的数学标准（精确、有信息量）。
- α 是存在性命题，BS 只给出条件存在性（`alpha_dec`、`alpha_em`）和有限列表上的计算（`alpha_list`）；对两个模型目前只有下界（来自见证或记录）。
- 仍然只涉及接受集合，不推出 `Contract`、`SafeLife` 或 `SoundPlus`。解析结果、剩余字节、等待与关闭语义留给 BT，其中 `core_parser_not_stable` 已说明简单的接受投影不保持流式稳定性。

假设审计：本文件全部结论加入 `scripts/check-assumptions.sh` 的推断块。

## 26. 流式可实现性与结构化精化（BT，`theories/StreamRealize.v`）

BS 的扩展 profile 只是字节串集合。解析器还决定消息在哪里结束、读出什么请求、是否关闭连接、何时等待。BT 研究两个问题：什么样的接受语言能由良构的流式解析器实现；以及如何在接受语言之上加一层结构化语义。本节不改变 Profile v1。

### 26.1 可实现性（BT01–BT03）

- `Realizable A`：存在满足 `WellFormedPlus`（后缀、进展、接受与拒绝的稳定性、消费前缀充分性）的解析器，其接受语言恰好是 A；
- `UpClosed A`：A 中的输入追加任意字节后仍在 A 中；
- `realizable_necessary`：可实现的语言后缀封闭，且不含空输入；
- `realizable_iff`：这两个条件也是充分的。构造 `realize A` 读到最短的被接受前缀为止（`split_acc`），从不拒绝（`realize_wfp`、`realize_acc`）。

所以在接受语言这一层，可实现性完全由两个集合性质刻画。

扩展语言：

- `ext_realizable_iff`：`eacc D E` 可实现，当且仅当它后缀封闭且不含空输入；
- `optimal_not_realizable`：反例。`zpar` 接受 L 以及所有含字节 `Z` 的输入，它是 `WellFormedPlus` 的。它的残差与 `rd3` 的类 2 相交，而类 2 含空输入，所以 `rd3` 上 `zpar` 的任何扩展上界（包括最优的那个）都不可实现。BS 的最优性不推出可实现性；
- `ext_realizable_suff`：条件 `GammaUp`（所选类别在追加字节后仍在类别中或落入 A(P)）加上类别不含空输入是充分的；BU 的 `ExtContract.gammaup_iff` 证明它也是必要的。

### 26.2 结构化接受关系（BT04–BT06）

- `SRel`：输入、请求、剩余字节、关闭决定之间的关系；`rel_of I`：解析器的接受关系；
- `forget`、`forget_rel_of`：投影回接受语言。

消费边界：

- `same_lang_same_boundary`：两个 `WellFormedPlus` 解析器接受语言相同，则在同一输入上剩余字节相同（复用 `PrefixSufficient.wellformed_plus_boundary`）；
- `same_lang_diff_boundary`：去掉消费前缀充分性，边界就不再由语言决定（`take1`、`take2`）；
- 请求与关闭决定不由语言决定（`PrefixSufficient.boundary_not_reading`、`boundary_not_close`）。

两个接受语言相同的解析器，哪些行为由语言决定：

| 性质 | 是否由接受语言决定 |
| --- | --- |
| 接受与否 | 是 |
| 消费边界、剩余字节 | 在 `WellFormedPlus` 下是（`same_lang_same_boundary`），否则不是 |
| 读出的请求 | 否（`boundary_not_reading`） |
| 关闭决定 | 否（`boundary_not_close`） |
| 拒绝状态码、等待与拒绝的区分 | 否：接受语言不涉及它们 |

这里要求两个语言相等；只有包含关系（如 `Upper`）时不给出边界保证。

结构化核心与残差：

- `score`、`sres`：按 `facc lenient x` 划分关系；
- `srel_decompose`、`srel_disjoint`：分解且不交；
- `forget_score`、`forget_sres`：投影后恰好是 BR 的 `core`、`residual`。

### 26.3 流式稳定性义务（BT07）

`SSem` 是结构化语义（接受关系加拒绝关系，等待就是两者都没有，`swait`）。各项义务分开表述：`SSuffix`、`SProgress`、`SStable`（接受与拒绝在追加字节后保持）、`SCps`；`SFunctional` 要求每个输入只有一个答案。

- `sem_of_wfp`：解析器 `WellFormedPlus` 当且仅当它的结构化语义满足这些义务；
- `swait_sem_of`：等待恰好是 `ONeedMore`。等待不要求稳定：追加字节后既可能接受，也可能拒绝；
- `srealizable_necessary`：能由解析器实现的结构化语义必须满足这些义务，并且是函数式的。

### 26.4 结构化精化（BT08）

- `SRefines I R`：I 的每个接受结果在 R 中有对应项，请求相同、剩余字节相同；关闭决定只允许单向偏离，即规范关闭时实现必须关闭，实现可以在规范不关闭时关闭；
- `ext_srel p G Rr`：在 A(p) 上用 v1 的结构化语义，在 G 上用残差关系 Rr；
- `srefine_extup`：结构化精化推出 BS 的扩展上界；
- `extup_not_srefine`：反方向不成立。`relabel lenient req_b` 与 `spec lenient` 接受语言相同、满足 `WellFormedPlus`，是扩展上界，但读出的请求不同，所以不精化。

### 26.5 保守扩展（BT09）

- `ext_srel_empty`：没有残差类别时，`ext_srel` 就是 v1 的结构化语义 `rel_of (spec p)`；
- `srefine_v1`：此时结构化精化就是对 `spec p` 的精化；
- `srefine_v1_upper`：它推出 v1 的 `Upper I p`。

### 26.6 独立实例（BT10）

`zp`：v1（`spec lenient`），再加上所有以 NUL 字节开头的输入。这些输入只读一个字节，并关闭连接。lenient 在第一个字节就拒绝 NUL（`lenient_nul`），所以两部分不相交。`stream_realize_matrix`：

- `zp` 是 `WellFormedPlus` 的（`zp_wfp`）；
- 两类别域 `rd_nul`（NUL 开头 / 其余）上，`zp` 的最优扩展上界是 `(lenient, {0})`。它有信息量，而且可实现，就是 `zp` 自身的语言（`zp_eacc`）；
- `zp` 结构化地精化 `ext_srel lenient (gamma rd_nul {0}) r_nul`（`zp_srefines`）；
- 与之对照，`rd3` 上的 `zpar` 没有可实现的扩展上界，`relabel` 覆盖但不精化。

### 26.7 未解决的问题与限制

- 结构化最优近似：加入请求、剩余字节和关闭决定后，BS 的交封闭与最优近似是否仍然成立，本节不作断言。
- 结构化语义的充分条件：`srealizable_necessary` 只给出必要条件；由一个关系构造解析器需要可判定性或选择，本节没有处理。
- 什么样的分类器同时有语义依据并满足 `GammaUp`，有待研究（BU 证明了 `GammaUp` 是充要条件）。
- 本节不推出 `Contract`、`SafeLife` 或 `SoundPlus`；与这些性质的连接是 BU。

假设审计：本文件全部结论加入 `scripts/check-assumptions.sh` 的推断块。

## 27. 扩展契约与生命周期安全的迁移（BU，`theories/ExtContract.v`、`implementations/nginx/bridge/ExtLifecycle.v`）

BU 把 v1 的契约与生命周期安全迁移到扩展语义上。ImplContract.v、ImplLifecycle.v、ImplContractEA.v 和 Profile v1 都不改动。

### 27.1 可实现性与模拟型精化（BU01、BU02）

- `gammaup_iff`：扩展语言 A(P) ∪ γ(S) 可实现，当且仅当 `GammaUp D P S` 且 γ(S) 不含空输入；
- `SRefinesSim`：与 BT 的 `SRefines` 相同，但请求按 `req_sim` 比较，与 `ImplContract.ReadsAs` 的标准一致；
- `exact_sim`：`SRefines` 推出 `SRefinesSim`；
- `readsas_sim`：对固定 profile，`ReadsAs` 就是 `SRefinesSim` 到 `rel_of (spec p)`；
- `contract_sim`：v1 契约给出到 `spec b` 的模拟型精化。

### 27.2 结构化残差的合法性与组合（BU03、BU04）

残差不再用任意关系表达，而是由一个残差读取器 `Mr`（解析器）给出：

- `ResLegal G Mr`：`Mr` 是 `WellFormedPlus` 的，只接受 G 内的输入；
- `reslegal_obligations`：于是它满足 BT 的全部流式义务（后缀、进展、接受与拒绝稳定、消费前缀充分），是函数式的，投影落在 G 内；
- `rr_top_vacuous`：反过来，如果残差关系是 `True`，结构化层在 G 内不施加任何约束。

组合：

- `compose G Mc Mr`：G 内交给 `Mr`，其余交给 `Mc`；
- `Compatible`：类别由当前负责的解析器已经看到的字节决定。一旦它给出答案，追加字节不改变类别；它消费的前缀与原输入同类；
- `comp_wfp`：两个 `WellFormedPlus` 解析器在 `Compatible` 下组合后仍是 `WellFormedPlus`；
- `comp_not_wfp`：反例。两个分别良构的解析器，类别在残差读取器答复后改变，组合后不再稳定。

### 27.3 扩展契约（BU05、BU06）

- `ext_model b G Mr = compose G (spec b) Mr`：扩展参考解析器。`ext_model_wfp`：`Mr` 良构且相容时它良构；
- `ExtContract D S Mr I b`：在每个被接受的输入上，I 要么像 v1 契约那样按某个选择 profile 读（选择受 b 约束），要么输入在所选类别中并且按 `Mr` 读；两种情况都是请求按 `req_sim`、剩余字节相同、关闭单向；
- `ext_contract_sim`：扩展契约推出到 `ext_model` 的模拟型精化；
- `ext_contract_extup`：推出 BS 的扩展上界；
- `ext_model_empty`、`ext_contract_v1`：没有类别时，扩展参考就是 `spec b`，扩展契约就是 v1 的 `Contract all_inputs I b`。

### 27.4 扩展生命周期安全（BU07–BU09）

- `sim_life_fsim`：任何到良构参考 M 的模拟型精化都给出 EA3 的前向模拟，所用关系是 ImplLifecycle 的 `lrel`（状态单向）；
- `SafeLifeM M`：请求是 M 对客户端字节的连续分段的读取结果，除最后一个外都不关闭连接。它是 `SafeLife` 对参考解析器的推广；
- `life_inv_m`、`sim_life_secure`：M 是 `WellFormedPlus` 时，性质经 `ea3_transfer` 迁移到实现自身的可达状态；
- `ext_life_secure`：总定理。`Mr` 良构、相容，且有扩展契约时，实现的每个可达状态都满足 `SafeLifeM (ext_model b (gamma D S) Mr)`；
- `safelife_m_spec`：`SafeLifeM (spec b)` 就是 `SafeLife b`；
- `safelife_ext_empty`：没有类别时，扩展性质就是 v1 的 `SafeLife b`；`ext_life_v1`：此时总定理就是 `contract_life_secure`。

### 27.5 实例（BU10）

- `zp`（第 26.6 节）：`zp_ext_contract`、`nul_reslegal`、`nul_compatible`；扩展参考与 `zp` 逐点相等（`zp_ext_model`）；`zp` 没有 v1 契约（`ext_contract_matrix`）；
- `zp_life_secure`：`zp` 的每个可达状态满足 `SafeLifeM zp`；
- `zp_beyond_v1`：可达状态 `zp_state`（读了一个以 NUL 开头的残差请求并关闭）满足扩展性质，但对任何 profile b 都不满足 `SafeLife b`。扩展确实覆盖了 v1 不能表达的连接；
- `fam_ext_contract`、`fam_life_ext`：独立实现族没有类别，扩展安全性就是 v1 的安全性。

### 27.6 限制

- 安全性质只到 `SafeLifeM`（分段、请求视图、单向关闭）。拒绝状态码、等待与拒绝的区分没有迁移；`ImplContractEA` 的 `SafeConn` 版本没有单独做，它是 `SafeLifeM` 去掉关闭条件的弱化。
- `ExtContract` 中残差部分的证据（`Mr` 与实现的对应）和 v1 部分一样，来自源码或模型，不来自观测。
- 结构化最优近似见第 28 节（BV）。BV 还补充了本节的三点：扩展参考的接受语言只在残差读取器精确时等于 A(P) ∪ γ(S)（`ext_model_lang_iff`）；`ExtContract` 恰好等价于到扩展参考的 `SRefinesSim`（`ext_contract_iff`）；`Compatible` 只是充分条件（`compatible_not_necessary`）。

假设审计：`ExtContract.v` 的结论加入推断块，`ExtLifecycle.v` 的结论加入单独的 `CheckBU` 块。

## 28. 结构化最优近似（BV，`theories/StructOrder.v`、`implementations/nginx/bridge/ExtInstance.v`）

BS 在接受语言空间中有最优扩展上界。BV 研究结构化参考解析器之间的序：当参考解析器还要决定请求、剩余字节和关闭决定时，最优近似是否仍然存在，以及与接受语言最优相比损失了什么。本节仍用抽象解析器与独立合成实例。

### 28.1 残差精确性与扩展契约的刻画（BV01、BV02）

- `ResidualExact G Mr`：残差读取器恰好接受 G；
- `ext_model_sub`：扩展参考接受的总在 A(P) ∪ G 之内；`ext_model_exact`：读取器精确时恰好相等；
- `ext_model_lang_iff`：在 `ResLegal` 下，扩展参考的语言等于 `eacc D (b, S)`，当且仅当读取器精确；
- `ext_model_lang_strict`：合法但不精确的读取器（什么都不读的 `wait_all`）使参考严格小于 A(P) ∪ γ(S)；
- `ext_contract_iff`：`ExtContract D S Mr I b` 当且仅当 `SRefinesSim I (rel_of (ext_model b (gamma D S) Mr))`。逐输入的选择 profile 不改变语义，只用于拆分实现一侧的证明；
- `compatible_not_necessary`：同一个解析器放在两侧时，组合总是良构的，而 `Compatible` 可以不成立。所以 `Compatible` 是充分条件，不是必要条件。分支选择稳定、最终结果稳定、组合解析器良构三者是不同的性质；更弱的语义条件留待研究。

### 28.2 结构化精化预序（BV03–BV05）

- `SLe I M := SRefinesSim I (rel_of M)`：`sle_refl`、`sle_trans`；`SEq` 是相互 `SLe`；
- `sle_lang`：`SLe` 推出接受语言包含；
- `SLeast H I M`、`SMinimal H I M`：相对于允许的参考类 H 的最小与极小上界；
- `self_least`：如果 H 包含实现自身，实现就是最小参考。所以必须预先固定 H；
- `ExtClass D Rs`：以域 D、残差读取器集合 Rs 构成的扩展参考类；`extclass_wfp`：类中都是良构参考；`extclass_contract`：类中参考的结构化上界给出扩展契约，从而接到 BU。

### 28.3 共同上界、关系语义与最小性（BV06–BV08）

- `no_common_upper`：`take_one req_a` 与 `take_one req_b` 都良构，接受语言相同，边界相同，但读出的请求不 `req_sim`，所以在 `SLe` 下没有任何共同上界；而它们的接受语言当然有共同上界。结构化空间不是上半格；
- 关系语义（`RLe`、`runion`、`rinter`）：并是最小上界（`runion_upper`、`runion_least`），保持接受稳定和消费前缀充分（`runion_stable`），但不保持函数性（`runion_not_functional`）；交是下界，保持函数性、稳定性和消费前缀充分（`rinter_lower`、`rinter_closed`）；良构解析器的关系三者都满足（`rel_of_properties`）。所以确定性参考的共同上界要退到关系语义才存在，再从关系回到确定性实现需要另外的精化；
- `sleast_unique`：最小参考在 `SEq` 意义下唯一；`sleast_minimal`：最小推出极小；
- `minimal_not_least`：类 `two = {take_one req_a, take_one req_b}` 中两者都是极小上界，但没有最小上界。

可计算性：本节不讨论最小参考的计算。

### 28.4 结构的代价（BV09）

- `LangLeast H I M`：在 H 中按接受语言最小的上界；
- `lang_below_struct`：如果语言最小上界和结构化最小上界都存在，前者的语言包含于后者的语言，即 A* ⊆ A(M*)；
- `struct_price`：包含可以是严格的。实现 `headp x41 req_a` 只接受以 `A` 开头的输入，读出 `req_a`。在类 `{headp x41 req_b, take_one req_a}` 中，语言最小上界是 `headp x41 req_b`（语言与实现相同，但读出的请求不同），而唯一的结构化上界 `take_one req_a` 接受所有非空输入（例如 `B`）。

所以保留请求内容会付出接受语言精度的代价：接受语言最优未必能在结构化参考中实现。

### 28.5 实现与参考不同的实例（BV10）

`zq`：`zp` 在每个请求后都关闭连接。

- `zq_sle_ext`、`zq_ext_contract`：`zq` 在 `SLe` 下位于扩展参考之下，因此有扩展契约；
- `zq_differs`：在核心请求 `probe_at 0` 上，`zq` 关闭而参考不关闭，两者不同（单向关闭允许）；
- `zq_residual`：残差非空；
- `zq_life_secure`（bridge）：经 BU 的 `ext_life_secure`，`zq` 的每个可达状态满足 `SafeLifeM`（对扩展参考）；`zq_core_closed`：一个读了核心请求并关闭的可达状态，参考在同一输入上不关闭，安全性质在该状态成立；
- `struct_order_matrix` 汇总本节结论。

### 28.6 限制

- 允许的参考类由人给出；`ExtClass` 是一个自然选择，但类中最小参考的存在条件与计算没有建立。
- `minimal_not_least`、`struct_price` 都是小的抽象见证，说明一般结论不成立，不是对 HTTP 模型的结论。
- 真实闭源实现的对应证明仍依赖实现证据、分类依据和观测忠实性。

假设审计：`StructOrder.v` 的结论加入推断块，`ExtInstance.v` 的结论加入 `CheckBU` 块。

## 29. 固定有限类中的最优候选选择（BW，`theories/StructSelect.v`、`implementations/nginx/bridge/ExtSelect.v`）

BV 说明最小参考是否存在取决于事先固定的参考类 H。BW 把 H 固定为有限列表，问最优候选集合能否计算并认证。本节仍用抽象解析器与独立合成实例；所有实例都是模型内的见证，不对应真实软件的运行。

### 29.1 有限结构化参考类与候选（BW01–BW03）

- `FinExt b D ps`：由（残差类别集合，残差读取器）对的列表给出的有限扩展参考类，每个成员带合法性 `ResLegal` 与相容性 `Compatible`；`finext_extclass`：成员属于 `ExtClass`；`finext_wfp`：成员都良构；
- `HCls g Hs`：列表 `Hs` 中元素 `a` 对应的参考 `g a` 构成的类；候选集合 C(I) 是满足 `SLe I M` 的成员；
- 非退化（BW02）：下面实例中的实现良构、接受语言非空、且不在类中（任何成员都不 `SLe` 于实现，所以类中没有实现的 `SEq` 拷贝；`inst_a_nondegenerate`、`inst_b_nondegenerate`）。

### 29.2 极小候选、覆盖与最小元（BW04–BW06）

一般结论先在任意有限列表与布尔预序上证明：

- `minimals le l`：列表中的极小元；`minimals_spec` 刻画它；
- `minimals_cover`：在 `l` 上自反、传递时，每个元素之下都有一个极小元，即存在极小元 m 满足 m ⪯ a（对“严格更小的元素个数”做强归纳）；
- `least_iff`：存在最小元，当且仅当极小元非空且两两可比。

在显式前提下（布尔函数 `dI`、`d` 在类上判定 `SLe I ·` 与成员之间的 `SLe`）：

- `fin_cover`：∀M ∈ C(I)，∃M' ∈ F(I)，M' ⪯ M；
- `fin_minimal_iff`：`SMinimal` 的参考恰好是计算出的 F(I)；
- `fin_least_iff`：∃M*，`SLeast` ⟺ F(I) 非空且是一个 `SEq` 等价类，即 |F(I)/≃| = 1；
- `fin_none`：没有候选 ⟺ 候选列表为空。

### 29.3 结构化 Meet（BW07）

- `rinter_not_glb`：普通关系交不是 `RLe` 的最大下界。`take_one req_a true` 在 `take_one req_a false` 与自身之下（只差关闭决定，单向关闭允许），但两者的交是空关系，不在它之上；
- `rmeet R1 R2`：请求与两边都 `req_sim`、剩余字节相同、任一边关闭则关闭；`rmeet_lower`、`rmeet_greatest`：它是 `RLe` 下的最大下界；`rmeet_close`：在上述反例上它恰好是关闭的那个解析器。

所以集合交与精化序下的 Meet 是两回事：前者只是下界，后者要把关闭决定取“或”，把请求取到相似类。

### 29.4 证书参数化的选择算法（BW08）

`SLe` 一般不可判定，所以算法不判定它，而以可选证书为输入：`ci a : option bool` 表示 `SLe I (g a)` 是否成立，`cc a b : option bool` 表示成员之间是否 `SLe`。`CertOK` 要求给出的证书都正确。`verdict` 本身不检查输入的布尔值对应的命题：下表的语义只在同时给出 `CertOK` 的证明时成立，对真实闭源实现，最难的一步正是取得可信的 `ci`；`complete` 检查所需证书是否齐全（每个成员的 `ci`，候选两两的 `cc`）。

`verdict Hs ci cc` 是可执行的函数，返回四种结果之一：

| 结果 | 定理 | 含义 |
|---|---|---|
| `VNone` | `verdict_none` | 类中没有候选 |
| `VUnique m` | `verdict_unique` | `g m` 是 `SLeast`，所有极小候选都与它 `SEq` |
| `VMany F` | `verdict_many` | F 恰为全部极小候选，覆盖所有候选，其中有不可比的两个，且没有最小参考 |
| `VUnknown` | `verdict_unknown_iff` | 恰当算法要求的证书不齐全时返回 |

`VUnknown` 是保守策略：`complete` 要求每个成员的 `ci` 和候选两两的 `cc` 都齐全，而有时用自反、传递已能补出缺的比较。所以它的含义是“算法要求的证据尚未齐全”，不是“逻辑上无法确定”；放宽是工程优化，不影响正确性。“证据不足”与“已证明无候选”是不同结论：`inst_d_unknown` 中证书缺一项，算法返回 `VUnknown`，而类中确有候选。

### 29.5 生命周期（BW09）

- `verdict_unique_life`、`verdict_many_life`（bridge）：类中成员都良构时，算法认证的每个参考（唯一最优，或多个极小参考中的每一个）都经 BU 的 `sim_life_secure` 给出 `SafeLifeM` 下的生命周期安全。

### 29.6 实例（BW10）

| 实例 | 实现 | 类 | 结果 |
|---|---|---|---|
| (a) `inst_a_unique` | `heads [A] req_a` | `take_one req_a`、`heads [A;B] req_a`、`take_one req_b` | `VUnique 1`；`take_one req_a` 是候选但不是极小 |
| (b) `inst_b_many` | `ib = en fi`（核心照 lenient，残差 `00 41` 读 `req_b`，`00` 后其他字节拒绝） | `en fa`、`en fb`（同一 `ExtClass`，残差读取器在 `00 42` 上读出不同请求） | `VMany [0;1]`，两者都极小、互不可比、无最小 |
| (c) `inst_c_none` | `heads [A] req_a` | `take_one req_b`、`heads [B] req_a` | `VNone` |
| (d) `inst_d_unknown` | 同 (a) | 同 (a)，缺一项证书 | `VUnknown`，但候选存在 |

- (b) 回答 BV 评审的 P1 与 P2：两个极小参考都在 `ExtClass` 中（`inst_b_class`），接受语言非空，共同下界 `ib` 良构、关系函数性（`inst_b_nondegenerate`）。`extat_no_least` 更进一步：固定 profile 为 `lenient`、读取器取 `rd2 fa` 或 `rd2 fb`、残差类别集合 S 任意时，整个类中有两个候选却没有最小参考。所以在指定的固定 profile 扩展参考类 `ExtAt` 中，候选存在不保证最小参考存在，结论取决于读取器集合 Rs。允许 profile 变化（整个 `ExtClass`）时的结论尚待证明：扩大参考类后，最小参考仍可能出现。
- 多消息实例（bridge，`ib_two_requests`）：`ib` 在一条连接上先读一个核心请求（探针，连接保持打开），再读残差请求 `00 41`（连接关闭），该可达状态有两个请求，对两个极小参考都满足 `SafeLifeM`（`inst_b_life`）。
- `struct_select_matrix` 汇总四个结果，由计算得到。

### 29.7 限制

- 证书是输入，正确性由人给出的证明保证；本节不声称 `SLe` 一般可判定，也不自动生成证书。
- `extat_no_least` 固定了 profile；profile 也可变的整个 `ExtClass` 是否有最小参考没有建立。
- 实例都是小的抽象见证，不是对 HTTP 模型或真实实现的结论。

假设审计：`StructSelect.v` 的结论加入推断块，`ExtSelect.v` 的结论加入 `CheckBU` 块。

## 30. 后续

- 为 HAProxy、nginx 模型写带决策记录、三值失败处理的模块化版本，用 `mod_contract` 证明它们在某个域上的契约，同时达到 I2、I3，并接近 I4。
- 让实现族的决策记录随输入变化（I2），同时保持 I3。BM 的 `fam true` 已使推断不再停在格的最小元，但两层记录都是常量：内部 `indep_mod` 的模块记录 `mod_record` 恒为 `strict`（`mod_record_indep`），外层 `fam_contract` 的见证恒为 `ptheta θ`（`fam true` 时为 `pskip`）。
- 为 HAProxy、nginx 模型在排除源码偏差的部署域上证明 `AcceptBound`（第 22 节说明在全部输入上不可能；第 23.5 节给出必要条件：域内残差为空）。
- Profile v2：BR（第 24 节）给出 `A(I) ⊆ A(P) ∪ R` 的抽象分解，BS（第 25 节）给出有限残差抽象与最优近似，BT（第 26 节）给出可实现性刻画与结构化精化，BU（第 27 节）把契约与生命周期安全迁移到扩展语义，BV（第 28 节）给出结构化序与最优近似的边界，BW（第 29 节）在固定有限类中由证书计算最优候选集合；BX 冻结 Profile v2 基线（`ProfileV2.v`）并给出研究总览 [`docs/profile-research-summary.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-research-summary.md)。后续：按评审建议暂停增加新的抽象层，回到可信证据、可执行推断和已有实现模型的独立验证；仍开放的有 profile 可变时 `ExtClass` 中最小参考的存在条件、比 `Compatible` 弱的组合条件、类别的选择依据，以及把拒绝状态码与等待语义纳入迁移。Profile v1 保持冻结。
- 部署元数据：注册表版本与实现构建标识一并纳入 `DeployId`（BO 评审 P2）。
- 非确定性实现：`conflict_unfaithful` 只对确定性解析器成立。
- 观测忠实性目前是显式外部假设；若要进一步形式化，需要中间层、超时、资源限制的模型（例如 `limit_wrap` 之外的部署包装）。
- 拒绝状态码目前不进入忠实性（只比较接受与否）。
- 部署域对探针的放行条件（`gate_member`）在真实部署配置上的取得方式。
- 等待与拒绝的一致性、EOF 时的未完成消息、多客户端与请求/响应关联（建议由主线 EA3 承担，BN）。
- 把 `cstep` 嵌入 `ImplRR` 的请求/响应模型，实例化 `rr_transfer`。
- 在 `Head` 内部建模字段数和字段长度上限。
