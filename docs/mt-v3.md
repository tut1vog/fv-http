# MT-II-A 补强与 MT-II-B：HTTP 研究域与 Profile v3 实例（MT-F05–MT-F07、MT21–MT30）

MT-II-A（[`mt-v2.md`](mt-v2.md)）把语义终极命题与有效终极命题分开，并给出可表达性的一般理论。本阶段先补三处：有效命题本身的强度（MT-F05）、固定候选的有效命题（MT-F06）、商空间表述（MT-F07）。然后进入第一个 HTTP 研究域（MT21–MT30）。

新增文件：`theories/MTHttp.v`（MT21–MT29，H1 研究域与 Profile v3 后端空间）、`theories/MTHttpHap.v`（HAProxy 实例与 MT30 的机器证明）。修改：`theories/MTEffective.v`（MT-F05、MT-F06）、`theories/MTCharacterization.v`（MT-F07）、`theories/MTRepresentation.v`（注释）、`scripts/check-mt.sh`、`scripts/mt-indep.py`。**不修改任何冻结定义**，PC、P3、PES 的文件都没有改动；没有 `Admitted`，没有新的全局公理。

**范围。** HTTP 研究域中的实现是已有的 Rocq 函数模型（HAProxy 的 `PCHapImpl.IStepH`、nginx 参考读取器），不是对真实产品的直接证明；证据等级沿用 PC 的登记（`docs/pc-evidence.tsv`）。

## 本阶段结论

1. **有效终极命题恰好是原始输入上的有效可判定性**（MT-F05）。`MTEffective.effective_to_raw`、`MTEffective.raw_to_effective` 是两个方向的构造，判定器往返不变（`MTEffective.raw_roundtrip`），命题层等价为 `MTEffective.effective_iff_raw`。和 `SemanticCQ` 一样，`EffectiveCQ` 本身不涉及任何特定 Profile 空间。
2. **对 fv-http 有意义的是固定候选的命题**（MT-F06）。`MTEffective.EffectiveCQFor U R PS SD` 固定研究域、原始表示、Profile 空间与 SD；它推出 `EffectiveCQ`（`MTEffective.for_to_effective`），任何 `EffectiveCQ` 实例都是其所选候选的 `EffectiveCQFor`（`MTEffective.effective_to_for`、`MTEffective.for_roundtrip`）。对退化候选（研究域自身、oracle），固定命题又回到原始可判定性（`MTEffective.for_id_iff_raw`）。项目的目标命题因此写作 `EffectiveCQFor U_HTTP R_HTTP P3 SD_v1.0`。
3. **类区分、等价保持、商对应是三件事**（MT-F07）。全的安全关系只给出类区分；加上满射才给出等价保持，两者合起来才诱导良定义的单射商映射（`MTCharacterization.quot_corr`）。缺少满射时等价保持可以失败（`MTCharacterization.eqpres_needs_onto`）。`mt-v2.md` 中「商的上下文精确嵌入」已降级。
4. **第一个 HTTP 研究域** `MTHttp.H1`：HTTP/1.1 后端角色的连接组件，上下文有「单独」与「位于 nginx 参考前端之后」两种，公共观察是端口事件序列。实现对象是带自身状态、内部事件与部署环境的迁移系统，不是 P3 profile。
5. **Profile v3 后端空间** `MTHttp.P3B`：profile 是读取器 `mr`，行为是 `PCComp.BStep mr`。单独上下文的轨迹就是 P3 的有序观察（`MTHttp.p3_alone`）；前端上下文的 profile 组合就是 PC 对联合 profile 的拆分（`MTHttp.ppar_is_parchain`）。
6. **过近似在两种上下文中都成立。** 模拟关系 `MTHttp.SimTo` 是 `CompOver` 关系（`MTHttp.simto_over`），前端上下文用的是 PC 的替换定理。在可模拟子域上得到 `Overapprox`（`MTHttp.h1s_overapprox`）。
7. **一条贯通的机器证明**（MT30）。HAProxy 分阶段连接模型 `PCHapImpl.IStepH` 被后端 profile `BStep hap_full_mr` 模拟（`MTHttpHap.hap_simto`）。由此，在单独与 nginx 参考前端两种上下文中，它的每个观察都是 profile 的观察（`MTHttpHap.hap_over`），profile 安全迁移到实现（`MTHttpHap.hap_safe`）。同一包含关系的 Profile v3 读法见 `MTHttpHap.hap_p3`。实例非空：实现的一次单独运行提交了一个请求，profile 也有这条观察（`MTHttpHap.hap_alone_read`）。
8. **模拟关系 `SimTo` 在整个研究域上不是全关系。** 一个组件在什么都没收到时就交付 5 个字节，没有任何后端 profile 能模拟它（`MTHttp.h1_not_total`、`MTHttp.h1_simto_not_total`）。这只排除了 `SimTo` 这一个关系；整个研究域不可表达的正式证明与范围见 [`mt-v4.md`](mt-v4.md) MT-F08（`MTHttp.h1_not_expressive`）。
9. **静默自循环对一切上下文不可见。** 给组件加不改变状态的静默步，在两种上下文中都不改变观察，组件与其加步版本 `ICE` 等价（`MTHttp.stutter_ice`）。改变状态的内部步（例如 HAProxy 的 stage 调用）不在此列，见 [`mt-v4.md`](mt-v4.md) MT-F09。单独上下文已经能区分不同的轨迹类（`MTHttp.ice_alone`）。
10. **距离 Exact 还缺什么。** 单独上下文中，反向的有限轨迹包含就给出 `CompUnder`，精确等于轨迹集合相等（`MTHttp.rev_alone_under`、`MTHttp.exact_alone`）。前端上下文中，反向需要 profile 被组件的可见步模拟，这还没有证明；HAProxy 是否满足反向包含也还没有证明。

## MT-F05：有效命题的约化

| 方向 | 构造 | 说明 |
| --- | --- | --- |
| `EffectiveCQ ⇒ RawDecidable` | `MTEffective.effective_to_raw` | `fun r => e_D (e_tr r)` |
| `RawDecidable ⇒ EffectiveCQ` | `MTEffective.raw_to_effective` | Profile 空间取 `MTCentral.idspace`，SD 取 oracle，Profile 代码取原始代码，转换取恒等，安全关系取相等（`MTEffective.id_secrel`） |
| 往返 | `MTEffective.raw_roundtrip` | 判定器按定义相等 |
| 命题层 | `MTEffective.effective_iff_raw` | `inhabited` 两边等价 |

两层元理论刻画因此闭合：

| 命题 | 数学强度 |
| --- | --- |
| `SemanticCQ U` | 实现安全性的逻辑可判定性（`MTSemanticStrength.cq_iff_logical`） |
| `EffectiveCQ U R` | 实现安全性在 `R` 上的有效可判定性（`MTEffective.effective_iff_raw`） |
| `EffectiveCQFor U R PS SD` | 指定的 Profile 空间与 SD 能否完成上述任务 |

## MT-F06：固定候选

`MTEffective.EffectiveCQFor` 的字段与 `EffectiveCQ` 相同，只是 `PS`、`SD` 成为参数。

| 结论 | 定理 |
| --- | --- |
| 固定候选推出有效命题 | `MTEffective.for_to_effective` |
| 有效实例取出所选候选 | `MTEffective.effective_to_for`、`MTEffective.effective_for_candidates` |
| 往返恒等 | `MTEffective.for_roundtrip` |
| 推出语义层的固定候选命题 `MTCentral.CQFor` | `MTEffective.for_cq_for` |
| 退化候选上回到原始可判定性 | `MTEffective.for_id_iff_raw` |

`P3` 在目标命题中应取有有效表示的受限子空间：本阶段的 `MTHttp.P3B` 以读取器函数为 profile，就是这样一个子空间的第一个例子。HTTP 原始表示 `R_HTTP` 与 SD v1.0 的接入还没有做。

## MT-F07：商空间表述

| 性质 | 定义 | 成立条件 | 定理 |
| --- | --- | --- | --- |
| 类区分 | `MTCharacterization.ClassSep` | Total、SecRel | `MTCharacterization.secrel_classsep` |
| 等价保持 | `MTCharacterization.EqPres` | Onto、SecRel | `MTCharacterization.secrel_eqpres` |
| 商对应（双向） | `MTCharacterization.QuotCorr` | Total、SecRel、Onto | `MTCharacterization.quot_corr`、`MTCharacterization.quot_corr_split` |
| 商映射良定义 | 同一实现的两个像等价 | QuotCorr | `MTCharacterization.quot_well_defined` |
| 函数形式 | `ICE i j ↔ PCE (f i) (f j)` | 函数图精确且满射 | `MTCharacterization.quot_function` |

**反例** `MTCharacterization.eqpres_needs_onto`：研究域只有一个实现，Profile 空间有 0、1、2 三个 profile，组合中同时出现 2 与 0 时观察为 `false`。关系 `MTCharacterization.r01` 把实现同时关联到 0 与 1，它是全的安全关系，但不满射（2 不是像）。实现与自身 `ICE`，0 与 1 却不 `PCE`（2 放在旁边就能区分它们），所以等价保持失败，关系不诱导商映射。

关系形式的商对应（`QuotCorr`）与构造出的商映射是两回事：前者只说相关的对两边等价一致，后者还需要选出像；对函数 `f` 两者一致（`MTCharacterization.quot_function`）。

## MT21：HTTP 研究域 H1

| 成分 | 定义 | 说明 |
| --- | --- | --- |
| 实现 | `MTHttp.HComp` | 自己的状态与事件类型、初始状态、迁移、到端口事件 `PCComp.bev` 的标签、部署环境 `henv` |
| 定义域 | `MTHttp.HDom` | 环境沿迁移向后封闭（同 `PCEvid.EnvBack`），与安全无关 |
| 上下文 | `MTHttp.hctx` | `CAlone`：组件单独位于端口；`CFront f`：nginx 参考前端 `PCComp.NStep`（参数 `f`）经转发端口与组件组合 |
| 执行 | `MTHttp.ctrace` | 停留在环境内的有限运行（`MTHttp.hstepE`）；`CFront` 用 `PCCore.Par` 与端口同步条件 |
| 公共观察 | `MTHttp.hobs` | 端口事件序列 `list (pev nev bev)` |
| 标准 | 参数 `Q` | 随研究域固定，独立于候选 |

`HComp` 中没有 `BStep`、读取器或 P3 的任何定义，实现域不是 profile 的重新包装。`scripts/mt-indep.py` 检查 `MTHttp.H1`、`MTHttp.ctrace`、`MTHttp.HComp` 的定义闭包不含 `PCComp.BStep` 与候选 profile 空间的定义。

## MT22：合法组合与角色

现有 `LegalI` 只检查上下文、元数、定义域与环境，不能表达「第 k 个槽位必须是后端」这样逐槽的角色约束。本阶段不改 `Universe`，而是把角色放进上下文：每个上下文只有一个槽位，角色固定为后端；前端是上下文的一部分。

| 结论 | 定理 |
| --- | --- |
| H1 的合法组合恰好是一个属于定义域的组件 | `MTHttp.h1_legal` |
| Profile 一侧恰好是一个读取器 | `MTHttp.p3b_legal` |

这样没有不合法的组合。（复审更正：这**不**排除靠空执行得到的平凡等价，`HDom` 不要求初始状态或执行，见 [`mt-v4.md`](mt-v4.md) MT-F09。）代价是：两个**都可变**的组件（例如前端实现与后端实现同时替换）不在本研究域中，需要带逐槽兼容条件的研究域（见「尚未解决的问题」）。

## MT23：公共观察与对应

| 信息 | H1 观察中的事件 | P3 | PES | 说明 |
| --- | --- | --- | --- | --- |
| 输入交付（客户端到前端） | `NWrite w`、`NAbort w k`、`NDlv d` | `P3PC.lsp` 的输入 | 外部输入 | 只在 `CFront` |
| 前端转发 | `PS (NFwd q c) (BRecv w)`，`w` 是 `fwd_of q` | 同步事件 | 转发观察 | 转发的请求与写出的字节都可见 |
| 后端收到的字节 | `BRecv w`、`BDlv d` | 输入、输出 | 线路字节 | `BDlv` 只给交付位置 |
| 后端提交 | `BRead got c` | 输出 | 提交 | `got` 是到此为止提交的全部请求 |
| 连接关闭 | `NClose`、`BClose`、`BRead _ true` | 输出 | 关闭 | |
| 事件顺序 | 序列本身 | `P3Ord.OObs`（有序观察） | 执行顺序 | |
| 请求身份与边界 | `got` 中的位置；`BRecv` 的写出内容 | 同左 | 归属 | 没有单独的请求标识 |

单独上下文的观察就是 P3 的有序观察（`MTHttp.p3_alone`，经 `P3PC.oobs_fintrace`）。PES 的外部观察接口以 PC 链为输入（`PESChain.pes140_impl`），与 `CFront` 的组合是同一个 PC 拆分；二者的形式化对应本阶段没有证明。

**缺失。** 响应方向（PC 的通道是单向的）、多个后端与连接复用、时间与调度、请求的独立身份。这些信息都不在 H1 观察中；依赖它们的标准不能在 H1 上陈述。

## MT24：Profile v3 候选子空间

`MTHttp.P3B`：profile 是读取器 `mr : mreader request byte`，行为是 `PCComp.BStep mr`（后端加上它前面的通道），与组件使用同样的组合。

| 项 | 内容 |
| --- | --- |
| 成员资格 | 一切读取器（`InP` 恒真） |
| 状态 | `CompTrace.st`（写出、交付位置、已提交请求、关闭标志） |
| 输入、输出 | `BRecv` 为输入，其余为输出（`MTHttp.bio`） |
| 与一般 P3 的关系 | 是 `P3PC.lsp` 下 P3 `SP` 的一个子类；一般 P3 的状态是任意类型、迁移是命题 |
| 有效编码 | 读取器是字节上的函数，闭合项即一阶数据（例如 `HapFull.hap_full_mr`）；状态与迁移仍只有关系语义 |

## MT25：实现语义接入

| 模型 | 接入 | 证据等级与剩余假设 |
| --- | --- | --- |
| HAProxy 分阶段连接 `PCHapImpl.IStepH` | `MTHttpHap.hapC`，环境 `PCHapImpl.IEnv` | PC107 函数模型；HAProxy 的 C 阶段函数就是 `PCHapStage.scall` 是局部合同 H8a–H8g，未证 |
| nginx 参考读取器 `PCComp.NStep` | 作为 `CFront` 上下文的前端 | 参考模型，不是 nginx 实现证据 |
| nginx 实现模型 `PCNgxConn.IStep` | 未接入 | 在 `implementations/nginx/bridge`（依赖 nginx 模型库），MT 文件在主库中；接入需要把 H1 实例放到 bridge 一侧 |
| RFC 参考后端 | 未作为实现接入 | 参考后端对自身的证据（`P3NgxRfc.bref_evidence`）是模型的自反事实，不是实现证据 |

## MT26：HTTP 过近似

`MTHttp.SimTo c mr`：组件在环境内的迁移被 `BStep mr` 观察前向模拟（`INVEvent.ObsFwdSim`）。

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| 两种上下文中的轨迹包含 | `MTHttp.simto_ctx` | `SimTo` |
| `CompOver` | `MTHttp.simto_over` | — |
| profile 安全推出实现安全 | `MTHttp.simto_safe` | `SimTo`、合法 |
| 可模拟子域上 `Overapprox` | `MTHttp.h1s_overapprox` | 域取 `MTHttp.Simulable` |
| PC 证据接上中间模型的模拟 | `MTHttp.evidence_then_sim` | `PCEvid.Evidence`、中间模型在其域内被模拟 |
| HAProxy 被 `BStep hap_full_mr` 模拟 | `MTHttpHap.hap_simto` | 由 `PCHapImpl.hap_stage_evidence` 与 `PCHap.hap_backend_obs_sim` |

`CFront` 的情形用 PC 的替换定理 `PCComp.subst_r`：它要求模拟，而不是轨迹包含，因为一般的轨迹符合性在乘积下不能直接组合。环境（`IEnv`）、局部合同 H8a–H8g 都作为前提保留。

## MT27：HTTP 上下文等价

| 结论 | 定理 | 适用 |
| --- | --- | --- |
| `ICE` 组件的单独轨迹相同 | `MTHttp.ice_alone` | 单组件上下文已经区分轨迹类 |
| 加入静默自循环，单独轨迹不变 | `MTHttp.stutter_alone` | 单独 |
| 同上，位于前端之后 | `MTHttp.stutter_front` | 组合 |
| 组件与其加步版本 `ICE` | `MTHttp.stutter_ice` | 两种上下文 |

复审更正：这里加入的静默步不改变状态（`None => s' = s`），定理只说明静默自循环不可见。HAProxy 的 stage 调用改变解析阶段与缓冲区，不是自循环；它是否 `ICE` 于某个 profile 由端口轨迹是否相等决定（[`mt-v4.md`](mt-v4.md) `MTHttpCompose.ice_iff_traceeq`）。

反过来，单独轨迹相同是否推出 `ICE` 本阶段没有证明；MT-II-C 已证明它成立（[`mt-v4.md`](mt-v4.md) MT36）。

## MT28：表达性证明义务

| 义务 | 要求 | 当前状态 | 依据 |
| --- | --- | --- | --- |
| Total | 每个域内实现都有候选 profile | `SimTo` 在整个 H1 上不是全关系；可模拟子域上成立（定义） | `MTHttp.h1_not_total`、`MTHttp.h1s_overapprox` |
| DomPreserving | 对应保持定义域 | 成立 | `MTHttp.simto_dom` |
| CompOver | 实现观察包含于模型观察 | 成立，两种上下文 | `MTHttp.simto_over` |
| CompUnder | 模型观察有实现对应 | 单独上下文：给定反向包含时成立；前端上下文：未证 | `MTHttp.rev_alone_under` |
| CompExact | 双向观察等价 | 单独上下文：等于轨迹集合相等；前端上下文：未证 | `MTHttp.exact_alone` |
| SecRel | 全局一致的对应关系 | 未证（依赖 CompExact） | — |
| Expressive | 整个研究域 | 原文写「不成立（Total 失败）」，推理有缺口：`SimTo` 不全不排除其他关系。MT-II-C 用观察见证正式证明不成立（`MTHttp.h1_not_expressive`），并给出精确可表达的最大子域（[`mt-v4.md`](mt-v4.md) MT40） | — |
| HAProxy 实例 | | Over：已证（两种上下文）；Under：未证 | `MTHttpHap.hap_over` |

## MT29：反向对应

| 结果 | 定理 |
| --- | --- |
| 单独上下文：反向有限轨迹包含 `MTHttp.RevAlone` 推出 `CompUnder` | `MTHttp.rev_alone_under` |
| 单独上下文：Over 加反向包含就是精确等价 | `MTHttp.exact_alone` |

前端上下文还缺的条件：

（MT-II-C 已闭合 1–2：只需要端口轨迹的反向包含，见 [`mt-v4.md`](mt-v4.md) MT37。）

1. **反向模拟。** `PCComp.subst_r` 的反向用法要求 profile `BStep mr` 被组件模拟，而组件有不可观察步，被模拟一侧必须是组件的「可见步」系统（内部步闭包），再证明可见步系统与组件在 `Par` 下轨迹相同。
2. **有限轨迹语义的组合性。** 若能证明「组件的单独轨迹集合决定其在 `Par` 中的轨迹集合」，单独上下文的精确等价就提升到前端上下文，MT27 的逆命题也随之成立。这是下一阶段的首要引理。
3. **环境一致。** 反向方向的 profile 运行必须落在组件的环境内（例如 HAProxy 的 `IEnv` 要求写出良构、没有放弃）；profile 一侧需要对应的环境，或者 profile 的读取器只在环境内被使用。
4. **HAProxy 的反向包含。** `BStep hap_full_mr` 的每条有限轨迹是否都是 `IStepH` 在 `IEnv` 内的轨迹，本阶段没有证明，也没有证否。

## MT30：第一份 HTTP Profile v3 表达能力评估

| 项 | 当前结论 |
| --- | --- |
| 研究域 | `MTHttp.H1`：HTTP/1.1 后端角色组件，单独或位于 nginx 参考前端之后，有限运行，端口事件观察 |
| 候选空间 | `MTHttp.P3B`：以读取器为参数的 Profile v3 后端 profile |
| 公共观察 | 端口事件序列；与 P3 有序观察一致（单独上下文）；响应方向与请求身份缺失 |
| 已证层级 | `CompOver`（两种上下文）；可模拟子域上 `Overapprox`；`SimTo` 在整个研究域上不是全关系 |
| 单组件与组合 | 过近似两者都成立（组合用模拟）；精确等价只在单独上下文中化为轨迹相等 |
| 贯通证明 | HAProxy `IStepH` → PC 证据 → `PCHap.HBStep` → `BStep hap_full_mr` → H1 两种上下文的 `CompOver` 与安全迁移 → P3 有序观察包含（`MTHttpHap.hap_simto`、`MTHttpHap.hap_over`、`MTHttpHap.hap_safe`、`MTHttpHap.hap_p3`），实例非空（`MTHttpHap.hap_alone_read`） |
| 未完成 | 反向对应（前端上下文、HAProxy 实例）；可变的双组件组合；SD v1.0 在 H1 观察上的接入；`R_HTTP` 与 `EffectiveCQFor` |
| 与 SD v1.0、PES 的关系 | SD v1.0 的载体是跳的读写边界（`MTBridge.sd_v10`），H1 观察中有 `BRecv` 写出与 `BRead` 提交，但从 H1 观察到 SD 载体的映射未定义；PES 链级接口与 `CFront` 共用 PC 拆分，形式对应未证 |

结论：在当前 HTTP 研究域中，Profile v3 后端空间**过近似**可模拟的实现（含 HAProxy 分阶段模型），并且这对组合上下文同样成立；**精确可表达性**还缺反向对应与有限轨迹组合性两步。（复审更正：原文「整个研究域上则因 Total 失败而不可能」推理有缺口；整个研究域不可表达由 [`mt-v4.md`](mt-v4.md) MT-F08 正式证明，且该研究域比现实 HTTP 后端宽得多。组合性与反向对应在 MT-II-C 中闭合。）

## 检查

- `scripts/check-mt.sh`：无 `Admitted`、无公理；基础文件依赖检查；全部定理、引理、例子与 Σ 类型定义闭合；本文与 `mt-v1.md`、`mt-v2.md` 引用的 MT 名字存在。
- `scripts/mt-indep.py`：新增：`MTHttp.HComp`、`MTHttp.ctrace`、`MTHttp.H1` 的定义闭包不含 `PCComp.BStep` 与 `MTHttp` 的候选空间定义。

## 尚未解决的问题

- 有限轨迹语义在 `PCCore.Par` 下的组合性（MT27 逆命题、MT29 前端情形）。
- HAProxy 实例的反向包含或其反例。
- 带逐槽角色兼容条件的研究域（两个可变组件）；nginx 实现模型 `PCNgxConn.IStep` 作为前端组件接入（在 bridge 一侧）。
- 从 H1 观察到 SD v1.0 载体的映射；HTTP 原始表示 `R_HTTP` 与 `EffectiveCQFor`。
