# PES-F04 与 PES-R01–R07：双端有状态实例与 F001 跨层语义充分性审查

本报告有两部分。PES-F04 给 PES48 补上一个两端都发生状态变化的实例，处理 PES-O20。PES-R01–R07 按 F001 的四个反馈事项（G1–G4）审查 Profile、ES、SD 之间的跨层对应，分别给出反馈基线和当前版本的评价。

- 反馈基线：`fv-http@6a12ac2`。PES 线当时有 `PESH1`、`PESContracts`、`PESWriter`、`PESState`（PES01–PES30），P3 线到 P3-II-C（`P3Stable`）。
- 当前版本：`main`，包含 PR #422（`PESInc`，PES31–PES40、PES-F02、PES-F03）、PR #424（P3-III-A）、PR #426（`PESJoint`，PES41–PES50），以及本报告所在的 PR（`PESJointInstance`）。

本轮没有修改任何冻结定义（Profile v1/v2、ES v1.0、SD v1.0、INV v1.0、IL v1.0），没有重新设计 ES 执行策略，没有推进 PES-III-B。新增证明不含 `Admitted`，不引入公理。按要求，本报告独立完成，没有与 P3 线程的审查（Agent 1）对齐结论。材料中没有 F001 的实验事实或原始反馈正文，本报告只按四个事项的标题审查理论的覆盖范围。需要实验事实才能判断的地方记为 `UNKNOWN`，不自行补全。

## 第一部分：PES-F04，双端有状态定理的实例充分性

新增文件 `theories/PESJointInstance.v`，共 11 条定理与引理，全部闭合。`scripts/check-pes.sh` 合计 199 条。组件都是抽象的合成对象，不对应任何真实产品。

| 编号 | 结果 | 定理 |
| --- | --- | --- |
| PES-F04a | 写出方 `wh`：状态 `bool`，初始 `false`。对同一输入 `tt`，在状态 `false` 写出 `w_ok`（目标 `/`），在状态 `true` 写出 `w_b`（目标 `/b`），之后状态为 `true`。它的观察不等于任何无状态写出方的观察 | `wh`、`wh_not_stateless` |
| PES-F04b | `WSContract wh qw_ok` 成立。写出语言 `WOut wh` 恰好是 `{w_ok, w_b}` | `wh_contract`、`wh_wout`、`w_b_ok` |
| PES-F04c | 读取方取已有的 `two_req strict`：第一个请求按 `spec strict` 读，第二个请求读后关闭连接。合同是 `PESState.two_req_contract strict`，相容条件是 `PESH1.compatB_ok strict`，即 `CompatB strict qw_ok` | 复用 |
| PES-F04d | 一个 `JExec`，共六步：写 `w_ok`、交付、读（提交 `v1`）、写 `w_b`、交付、读（提交 `v2` 并关闭）。写出方状态由 `false` 变为 `true`，读取方状态由 `false` 变为 `true` | `jh`、`jh_exec` |
| PES-F04e | `pes48` 实例化：`SDSafeSt`、`Attr`、`SObs wh [tt; tt] [w_ok; w_b]` | `pesf04` |
| PES-F04f | 历史依赖是真实存在的：两次提交不同（`v1 ≠ v2`）；两端状态都发生变化；同一输入在两个状态下产生不同的输出；第二次提交只能归属于第一个输入之后到达的状态；`wh` 不是无状态写出方 | `pesf04_history` |

**各假设的来源与适用范围。**

| 假设 | 来源 | 适用范围 |
| --- | --- | --- |
| `WSContract wh qw_ok` | `wh_contract`：两个状态的输出都满足发送方的 `qw_ok`（`w_ok_ok`、`w_b_ok`，`vm_compute`） | 只针对这个合成写出方 |
| `SContract (two_req strict) (fun _ => strict) strict` | `PESState.two_req_contract`（PES-II-B） | 只针对这个合成读取方 |
| `CompatB strict qw_ok` | `PESH1.compatB_ok`：任意 profile 上界都与 `qw_ok` 相容 | 一般定理 |
| `JExec` | `jh_exec`：逐步构造，读取结果用 `vm_compute` 计算 | 这一条有限执行 |

**PES-O20 的处理结论：已解决。** 原先的不足是 PES48 只有无状态写出方的实例（`PESJoint.pes48_instance`）。现在 `pesf04` 给出一个写出方、读取方都有状态，并且两者的状态都确实发生变化的实例。实例的非平凡性由 `pesf04_history` 与 `wh_not_stateless` 证明。这个实例说明 PES48 的前提可以同时满足，并且在有状态写出方上，结论中的 `Attr` 给出的归属比 PES18 的无状态影子更强（对照 `PESJoint.pes41_gap`）。它不说明任何真实前端具有这种行为。

## 第二部分：PES-R01–R07

### PES-R01：P3 与 ES 的事件、缓冲、等待、拒绝、关闭、EOF 与观察对应

| 方面 | P3（`P3Core`、`P3Inc`） | ES（`CompTrace`、`PESState`） | 对应 | 依据 | 状态 |
| --- | --- | --- | --- | --- | --- |
| 输入事件 | `I_in y`：块到达 | `EDeliver d` | 块 = 新交付的字节 | `PESInc.chunk`、`deliver_facts` | 已证（单连接、后端打开） |
| 读取事件 | `I_read`：接受，输出请求 | `SReadAcc`：提交，消费位置前进 | 同一输出，`avail` 变为剩余 | `PESInc.sim_step`、`consume_facts` | 已证（另需 `LSuffix`） |
| 缓冲区 | `i_buf` | `avl s` | 相等 | `PESInc.Corr`、`pes37` | 已证 |
| 等待 | 没有事件 | `SReadMore`：状态不变 | 停顿 | `PESInc.sim_step` | 已证 |
| 拒绝 | `I_rej`，进入 `IFailed` | `SReadRej`，后端关闭 | 同一输出 | `PESInc.sim_step` | 已证 |
| 后端关闭 | 运行保持打开 | `EBClose` | 之后两边都不前进 | `PESInc.sim_step` | 已证 |
| 前端写出、中止 | 没有事件 | `EWrite`、`EAbort` | 线路增长，块为空 | `PESInc.other_facts` | 已证 |
| EOF | `I_end`（只在等待时） | 没有对应事件 | 不对应 | PES-O16 | 开放 |
| 观察 | `IPObs`：增量前缀观察 | 提交序列 `s_got` | `accv os = s_got` | `PESInc.pes37_ipobs` | 已证 |
| 完整输入观察 | `VPObs` | — | 需要稳定性前提 | `PESInc.pes39_pf`（活状态 `PFStable`）、`pes39_complete`、`pes39_simpl` | 条件成立 |
| 写出方事件 | `SRun`：每个输入一个输出 | `EWrite`、`EAbort` | 一次写出 = 一次写出方迁移 | `PESJoint.JStep`、`pes44` | 已证（当前版本） |

反方向：`PESInc.pes38` 只覆盖写出全部在前、不以输入结束收尾的增量路径（PES-O17）。两个方向不构成等价。基线版本只有 P3-I 风格的读取步对应（`PESState.SStep`），没有增量事件、缓冲与 EOF 的对应（当时登记为 PES-O12）。

### PES-R02：三类执行的区分

| 层次 | 定义 | 由什么约束 | 已有安全定理覆盖的范围 |
| --- | --- | --- | --- |
| E1 迁移关系允许的执行 | `CompTrace.Step`（任意读取器 `mr`、任意语言 `P`）；`PESState.SStep`；`PESJoint.JStep`；ES350 的 `Tr`、`YR`、`ZR` | 只有迁移规则 | 无。迁移规则本身不保证安全（`PESH1.contract_not_compat` 中的执行在规则内） |
| E2 满足组件合同的执行 | `ExecH1 I L` 且 `PContract I b`；`SExec P L` 且 `SContract P prof b`；`JExec W B` 且 `WSContract W Lw`、`SContract B prof b`；ES350 在 `E2EContracts` 记录下 | 组件合同 | 加上组合条件（`CompatB`）后被覆盖 |
| E3 已有安全定理覆盖的执行 | E2 再加 `CompatB b L`（或 `CompatB b (WOut W)`），单跳单连接请求方向；ES350 则是 `E2EContracts` 下两条路径的可达状态 | 组件合同 + 组合条件 | `pes09_h1`、`pes09_ext`、`pes18`、`pes28`、`pes29_writer`、`pes39`、`pes48`；`es_final` |

几条精确关系：

- E2 ⊄ E3：组件合同成立而组合条件不成立时，结论不成立。`PESH1.contract_not_compat` 与 `PESWriter.compat_independent` 是见证。
- E3 中的结论只是安全性质：拒绝一切的读取器也在 E3 中（`PESH1.pes_vacuous`），所以覆盖不等于活性。
- E1 中满足合同的执行与 E3 的关系是单向的：`pes48` 等定理只说明 E3 中的执行安全，不说明 E1 \ E3 中的执行不安全。不能证明安全，不等于已经证明不安全。
- 基线与当前的差别：当前版本的 E2、E3 多了有状态写出方（`JExec`）与增量语义（`pes39`），E1 没有变化。

### PES-R03：`ESFinal.es_final` 与 `E2EContracts` 的 16 项合同

`es_final (Cs : C)` 中的 `C` 就是 `ESE2E.E2EContracts` 的 16 项合同（Section 参数包括编解码 `enc`、`dec`、`Sy`，客户端 `info`，读取器 `mr`、`bp`，翻译 `Tf`、`Tp`，验证 `sfin`、`iv`，扣留上限 `slim`，响应 `ser`、`rd`、`rf`、`ef` 等）。结论是：两条路径（完整缓冲 `YR`、流式 `ZR`）的每个可达状态满足 `EndToEndSafe`，每条流至多交付一次。这是有限执行上的安全性，不是活性，也不是 SD 谓词。

PES06 与 PES-F01 已经给出逐字段的分类与两维证明状态（[`pes-v1.md`](pes-v1.md)）。本次复核没有发现需要更正的字段，只按当前版本补充 Profile 推导状态的变化：

| # | 字段 | 来源组件 | 合同自身的证明状态 | Profile 推导状态（基线） | Profile 推导状态（当前） | 适用范围 |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | `c_sy_init` | 代理编码器 × 客户端解码器 | 实例 `ESXSyncWitness.hsy_init` | 尚未建立 | 尚未建立 | 一项动态表 |
| 2 | `c_sy_step` | 同上 | 实例 `ESXSyncWitness.hsy_step` | 尚未建立 | 尚未建立（P3 已能表达有状态对象，PES 尚未建立编解码对象的桥） | 同上 |
| 3 | `c_info` | 客户端（环境） | 定义相等 | 尚未建立 | 尚未建立 | 环境假设 |
| 4 | `c_faithful` | 后端读取器 × 写出语言 | 一般定理 `CompInst.spec_view_faithful` | 条件证明 `PESH1.pes_faithful` | 同左；有状态写出方一侧：`CompatB b (WOut W)` 等价于“存在写出方契约 `Lw` 且 `CompatB b Lw`”（`PESJoint.pes46`），写出方契约单独不推出相容（`PESJointInstance.pesf05_contract_not_compat`） | 单跳 HTTP/1.1 |
| 5 | `c_stable` | 后端读取器 | 一般定理 `PESH1.pes_stable` | 已证明 | 已证明 | 良构实现 |
| 6 | `c_online` | 后端响应写出 × 代理响应读取 | 实例 `ESBytesRFC.rfc_online` | 尚未建立 | 尚未建立 | 响应方向 |
| 7 | `c_ctx` | 代理派发 × 后端读取 | 实例 `ESXHttp.hx_hcx` | 尚未建立 | 尚未建立 | — |
| 8 | `c_mono` | 代理流式翻译 | 一般定理 `ESStream.hdet_contract`，实例 `ESStreamLifeH2.contract2` | 尚未建立 | 尚未建立 | 首部决定的翻译 |
| 9 | `c_prefix` | 代理流式翻译 | 同上；反例 `ESStreamH2.base_not_prefixc` | 尚未建立 | 尚未建立 | 同上 |
| 10 | `c_fin` | 代理最终验证 | 实例 `ESStreamLifeH2.fin2_ok` | 尚未建立 | 尚未建立 | — |
| 11 | `c_iv` | 代理增量验证 | 实例 `ESStreamLifeH2.iv2_sound` | 尚未建立 | 尚未建立 | — |
| 12 | `c_lim` | 代理扣留策略 | 实例 `ESStreamLifeH2.lim2_ok` | 尚未建立 | 尚未建立 | ES290 保守策略的参数 |
| 13 | `c_faith` | 后端读取器 × 翻译输出 | 实例 `ESStreamLifeH2.faith2`，条件一般定理 `PESH1.pes_faith` | 条件证明 | 条件证明 | 翻译输出落在 `L` 中 |
| 14 | `c_stab` | 后端读取器 | 一般定理 `PESH1.pes_stab` | 已证明 | 已证明 | 良构实现 |
| 15 | `c_ef` | 后端提前响应 | 实例 `ESStreamRespH2.efc2` | 尚未建立 | 尚未建立 | 响应方向 |
| 16 | `c_hv` | 代理流式前端 × HTTP/2 接收 | 实例 `ESXStreamWitness.hvc2` | 尚未建立 | 尚未建立 | 同一组件的两个子模型 |

`PESContracts.pes06_contracts` 与 `pes06_es_final`：在 `PContract I b`、`CompatB b L`、翻译输出落在 `L` 中，并且其余 12 项成立时，得到 `E2EContracts` 与 `es_final` 的结论。这是条件桥接，不是由 Profile 推出全部合同。有状态读取方合同（`SContract`）还没有接到 `E2EContracts` 第 4、13 项，因为 `E2EContracts` 中的读取器是固定函数 `mr`、`bp`。这一点基线与当前相同。

### PES-R04：ES 到 SD 的观察投影

| 执行模型 | 投影 | 迁移到 SD 的性质 | 投影中被隐藏的信息 | 未证明的对应 |
| --- | --- | --- | --- | --- |
| `CompTrace`，固定读取器 | `ends (s_fwd)`、`recm`/`recf`、`ctrace`、`h1hop` | 提交是写出视图的前缀；`ProvFree P_h1`、`HopSI`、`Exclusive`、`¬ BoundaryViolation`（`pes09_h1`） | 视图之外的请求内容（`ILExec.bad_full`）；读取器内部状态；时间与活性 | — |
| `CompTrace`，有状态读取器 | 同上，消费记录 `recf` | 同上（`pes28`、`pes29_sd`：`SDSafeH1 ⇒ SDSafeSt`） | 同上，加上读取器状态 | — |
| 增量语义（当前） | `dch`、`Corr` | 同一执行上增量观察与 `SDSafeSt` 同时成立（`pes39`） | EOF | 输入结束（PES-O16） |
| 双端执行（当前） | `proj` 到 `SExec`，`j_es` 到 `SDSafeSt` | `SDSafeSt` 加上按实际写出方运行的归属（`pes48`） | 写出方的输入与客户端一跳的关系 | 写出方输入的来源（PES-O9） |
| 连接池 | 逐连接投影 | 逐连接 `SmugglingFree`（`ESPool.es_pool_sd`） | 跨连接来源 | 全局来源（`ESResWitness.w_sd_not_prov` 是反例）；`pes09_h1` 到连接池的推广（PES-O1） |
| ES270、ES348 | IP 观察 | `BridgeScope` 内的衔接（`ESE2EBridge.es348`） | `BridgeScope` 外的帧（`bound_rst`） | `BridgeScope` 外 |
| ES350 两条路径 | **没有定义** | 无；`EndToEndSafe` 不是 SD 谓词 | — | 投影本身（PES-O2） |

各命题的状态（PES-F06 更正：区分已有反例与尚未建立的蕴含）：

| 命题 | 状态 | 依据 |
| --- | --- | --- |
| 逐连接 SD 安全推出全局来源 | 已有反例 | `ESResWitness.w_sd_not_prov` |
| SD 边界安全推出完整内容忠实 | 已有反例 | `ILSD.integrity_boundary`（边界正确、观察之外的内容错误，`ILExec.bad_full`） |
| 一般的 `EndToEndSafe` 推出 SD 边界安全 | OPEN | 缺少 ES350 路径到 SD 观察的统一投影（PES-O2）。观察对象不同只说明需要额外的对应关系，不构成不蕴含的证明 |
| 特定范围内 ES 与 SD 的衔接 | 条件成立 | `ESE2EBridge.es348`：ES270 的可达状态、`rt_ok`、`BridgeScope`，一条前端连接、请求方向 |

这些在基线与当前相同。

### PES-R05：四类证据的要求

| 类别 | 内容 | 需要的证据 | PES 线现有的证据 |
| --- | --- | --- | --- |
| 模型内结构性质 | 模型中的定理：`pes09_h1`、`pes28`、`pes39`、`pes48` 等 | Rocq 证明，`Print Assumptions` 闭合 | 全部闭合（`scripts/check-pes.sh`） |
| 实现观察 | 真实程序在某些输入上的行为 | 实测或差分测试，记录版本与配置 | PES 线没有。其他线有（例如 nginx、HAProxy 的单元测试与差分记录），但没有接到 PES 定理的前提 |
| 实现精化证据 | 真实程序满足 `PContract`、`SContract`、`WSContract` | 代码层证明（VST/Clight）或对函数模型的全称精化 | PES 线没有。仓库中 nginx 请求行解析等有 VST 证明，但没有证明它们满足 PES 的合同形状 |
| 现实安全影响 | 某个部署确实存在或不存在走私 | 版本、配置、拓扑与定理前提一致的证据（部署层） | 不在本项目范围内 |

按 `docs/smuggling-evidence-levels.md` 的含义，`pes09_h1`、`pes28`、`pes48` 是 L6 形态的全称定理，`pes48_instance`、`pesf04`、`pes41_gap` 是模型中的实例或见证，没有 L7（实现精化）。PES 结果目前没有登记在资产登记表（`docs/asset-registry.md`）中，建议登记，并标为模型层结论。实验观察不能升级为机器证明。本报告也没有把任何实验观察当作证明。

### PES-R06：跨版本、跨组件、跨协议与跨抽象层结论所需的外部证据

| 跨越 | 现有定理能说明什么 | 还需要的外部证据 |
| --- | --- | --- |
| 跨版本 | 合同是关于读取函数或 P3 对象的。同一模型对应哪个版本，定理不涉及 | 每个版本的实现满足合同的证据（A3）；版本与配置记录（A6） |
| 跨组件 | `pes18`、`pes29_writer`、`pes48` 组合一个写出方与一个读取方；`es_final` 在 16 项合同下组合整条路径 | 每个组件的合同各自成立；组合条件 `CompatB` 成立（模型内可证，但要求写出方模型正确） |
| 跨协议 | PES 定理只在 HTTP/1.1 请求方向。HTTP/2 → HTTP/1.1 由 ES350 在合同记录下处理，`pes06_contracts` 只把 4 项合同接到 Profile | 翻译器、编解码器、增量验证器的 Profile 对象与推导（PES-O4）；实现对应 |
| 跨抽象层 | Profile → ES 读取器合同 → SD（单跳）；P3 ↔ ES 增量语义（单连接，后端打开） | ES350 到 SD 的投影（PES-O2）；连接池推广（PES-O1）；EOF 对应（PES-O16） |

### PES-R07：F001-G1 至 G4 的评价

```yaml
id: F001-G1
claim: 既有解析行为抽象（Profile v1/v2 及其在 PES 中的使用）足以表达单跳 HTTP/1.1 请求接收方的读取行为，并据此推出 SD 边界安全
claim_level: A1、A2、A4、A5
baseline_commit: 6a12ac2
current_commit: 本 PR 合入后的 main（包含 PR #422、#424、#426）
definitions: Spec.spec, ImplContract.Contract, ExtContract.ExtContract, PESH1.PContract, PESH1.CompatB, PESState.SContract, PESState.Graph, PESJoint.WSContract
theorems: PESH1.pes09_h1, PESH1.pes09_ext, PESState.pes28, PESInc.pes39, PESJoint.pes48, PESH1.contract_not_compat, PESH1.pes_vacuous
proved_conclusions: 单跳单连接请求方向上，满足 Profile v1/v2 契约（或有状态合同）的读取器与相容的写出语言组合，任意执行满足 SD v1.0 边界结论；当前版本还覆盖增量到达（pes39）与有状态写出方（pes48）
required_assumptions: WellFormed；CompatB b L（或 CompatB b (WOut W)）；v2 另需 ReadSoundOn；有状态读取器每个状态是确定函数（Graph）；单连接，请求方向
undischarged_obligations: 响应方向、HTTP/2 与翻译器没有 Profile 对象（PES-O4）；非确定读取器状态（PES-O11）；Profile v2 逐状态契约（PES-O13）；EOF（PES-O16）；CompatB 在读取方一侧的最弱性（PES-O5、PES-O10）
evidence_source: Rocq 定理（scripts/check-pes.sh）；PES06 字段分类
evidence_level: 模型层全称定理（SD-L L6 形态）；无实现精化
baseline_verdict: CONDITIONAL
current_verdict: CONDITIONAL
affects_frozen_theory: 否
recommended_action: 保持现有定义。范围扩展（响应方向、翻译器）放在 P3 与 PES 的后续阶段，以新对象的形式加入，不修改 Profile v1/v2
```

**理由。** 在声明的范围内，表达与推导都有定理支撑，前提明确，所以是 `CONDITIONAL`，不是 `COVERED`。在范围外（响应、HTTP/2、翻译），现有对象不能表达，这在 PES06 中已经登记为能力缺口，不是定义错误：Profile v1/v2 从未声称覆盖这些对象。基线已有有状态读取器（`PESState`），当前版本增加了增量语义与有状态写出方，覆盖范围扩大，但评价等级不变。

```yaml
id: F001-G2
claim: ES 的保守执行策略（扣留、部分写入后关闭、新连接代）与外部可观察行为之间的关系是清楚的，安全结论不依赖未声明的策略假设
claim_level: A4、A5、A6
baseline_commit: 6a12ac2
current_commit: 本 PR 合入后的 main（包含 PR #422、#424、#426）
definitions: ESE2E.E2EContracts（c_lim 等）, ESFinal.es_final, CompTrace.Step（EAbort 即关闭）, PESJoint.JStep
theorems: ESFinal.es_final, ESStreamLifeH2.no_withhold_commit, ESStreamLifeH2.no_close_misattribution, PESState.pes28, PESJoint.pes48
proved_conclusions: 在保守策略下，ES350 两条路径的可达状态满足 EndToEndSafe；扣留与关闭各自必要（去掉任一项都有误归属的见证）；单跳 PES 定理只用 CompTrace 的规则（中止即关闭），没有额外策略假设
required_assumptions: 保守策略本身是执行模型的一部分；c_lim 是策略参数的约束；单跳定理中前端中止即关闭连接
undischarged_obligations: 真实代理是否采用等价策略（实现与部署证据）；ES350 到 SD 观察的投影（PES-O2）；活性与重试；外部观察（客户端、后端可见的行为）与 ES 内部事件之间没有一般的对应定理
evidence_source: Rocq 定理；docs/limitations.md 的 ES 行；docs/es-final.md
evidence_level: 模型层定理与必要性见证；无实现证据
baseline_verdict: CONDITIONAL
current_verdict: CONDITIONAL
affects_frozen_theory: 否
recommended_action: 不重新打开 ES。在入口文档中保持“安全结论以保守策略为前提”的表述；若 F001 的实验材料表明真实代理不采用这种策略，应把它记为 EVIDENCE_GAP 或 OUT_OF_SCOPE，而不是 ES 的定义错误
```

**理由。** 策略是显式建模选择，并且有必要性见证，所以定理在策略内成立，在策略外不作声明。“外部观察与策略的关系”中，模型层的部分是 `CONDITIONAL`。真实系统是否遵循策略需要实验或实现证据，材料中没有，这部分属于 `EVIDENCE_GAP`。本轮没有发现需要重新打开 ES 的一般性逻辑问题：没有一条定理在其声明的前提下被反例推翻。PES 线本身（`CompTrace`、`SExec`、`JExec`）只依赖“中止即关闭”这一条规则，它写在 `CompTrace.SAbort` 中。

```yaml
id: F001-G3
claim: 协议转换模型（HTTP/2 → HTTP/1.1 翻译、编解码、增量验证）与具体实现版本相对应
claim_level: A3、A6
baseline_commit: 6a12ac2
current_commit: 本 PR 合入后的 main（包含 PR #422、#424、#426）
definitions: ESE2E.E2EContracts（c_sy_init、c_sy_step、c_mono、c_prefix、c_fin、c_iv、c_hv）, ESStream, ESXSync
theorems: ESStream.hdet_contract, ESStreamH2.base_not_prefixc, ESXSyncWitness.hsy_step, PESContracts.pes06_contracts
proved_conclusions: 翻译与编解码合同有一般定理（首部决定的翻译）或 HTTP 参考实例；按数据计算 content-length 的翻译不满足前缀合同（反例）；这些合同没有一项由 Profile 推出
required_assumptions: 合同记录中的 7 项翻译与编解码合同
undischarged_obligations: 任何具体实现版本的翻译器、编解码器满足这些合同的证据；PES-O4（在 P3 对象上推导第 8–11、15 项）
evidence_source: Rocq 定理与实例；PES06
evidence_level: 模型层实例与一般定理；无实现精化，无版本记录
baseline_verdict: EVIDENCE_GAP
current_verdict: EVIDENCE_GAP
affects_frozen_theory: 否
recommended_action: 不修改 ES。若要对具体版本作声明，需要为该版本补充实现证据（A3）与版本、配置记录（A6）；在此之前，入口文档不应把翻译模型的结论说成某个实现的性质
```

**理由。** 模型中的合同有证明，但模型与具体实现版本之间没有任何对应证据，这正是 `EVIDENCE_GAP` 的定义。本轮的 PES 工作（增量语义、有状态写出方）没有涉及翻译器，所以当前评价不变。F001 中涉及的具体版本行为不在材料中，本报告不对它们作判断。

```yaml
id: F001-G4
claim: 组件模型（单跳读取器、写出方、翻译器）的结论可以推广到完整代理实现
claim_level: A3、A4、A5
baseline_commit: 6a12ac2
current_commit: 本 PR 合入后的 main（包含 PR #422、#424、#426）
definitions: PESWriter.ExecFB, PESState.SExec, PESJoint.JExec, ESE2E.E2EContracts, ESPool
theorems: PESWriter.pes18, PESState.pes29_writer, PESJoint.pes48, PESJointInstance.pesf04, ESFinal.es_final, ESPool.es_pool_sd, ESResWitness.w_sd_not_prov
proved_conclusions: 两组件（写出方 + 读取方）单连接组合的 SD 安全，当前版本包括两端都有状态的情形及其非平凡实例；ES350 在 16 项合同下的整条路径安全；连接池上的逐连接 SmugglingFree
required_assumptions: 每个组件的合同；组合条件 CompatB；单连接（PES）或合同记录（ES350）
undischarged_obligations: 完整代理实现到组件模型的精化（A3）；多连接与连接池上的 PES 推广（PES-O1）；写出方输入与客户端一跳的连接（PES-O9）；写出方输出形状（PES-O19）；全局来源在连接池上不成立（w_sd_not_prov）
evidence_source: Rocq 定理与见证
evidence_level: 模型层组合定理；无完整代理的实现精化
baseline_verdict: CONDITIONAL
current_verdict: CONDITIONAL
affects_frozen_theory: 否
recommended_action: 不把单跳或两组件结论表述为完整代理的性质。组件到系统的推广按 PES-O1、PES-O9 逐项推进；完整代理实现的精化属于实现证据，需要单独的 A3 工作
```

**理由。** 在模型内，组件到系统的组合有定理（`pes48`、`es_final`），前提明确，所以模型层是 `CONDITIONAL`。完整代理实现与这些组件模型之间没有精化证明。把局部组件精化推广为完整系统精化不成立，也没有被声称。基线时组合只有无状态写出方（`pes18`、`pes29_writer`），当前版本加入了有状态写出方与实例，但没有消除实现层的缺口，所以评价不变。

**汇总。**

| 事项 | 基线 | 当前 | 是否存在 `DEFINITION_ERROR` | 是否需要重新打开 ES 或 SD |
| --- | --- | --- | --- | --- |
| F001-G1 | CONDITIONAL | CONDITIONAL | 否 | 否 |
| F001-G2 | CONDITIONAL | CONDITIONAL | 否 | 否 |
| F001-G3 | EVIDENCE_GAP | EVIDENCE_GAP | 否 | 否 |
| F001-G4 | CONDITIONAL | CONDITIONAL | 否 | 否 |

结论：在现有材料下，PES 线没有发现要求重新打开 ES 或 SD 的一般性逻辑问题，也没有已确认的定义错误。现有理论不需要修改。差距集中在两处：一是表达范围（响应方向、翻译器、多连接），已作为开放义务登记；二是实现与版本证据，属于 A3、A6 层，不由模型定理提供。

## 入口文档声明审计

逐条核对 README、`docs/architecture.md`、`docs/results.md`、`docs/limitations.md`、`docs/assurance.md` 中与 PES 相关的声明（它们由 [`docs/entry/pes.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/entry/pes.md) 生成）：

| 文档 | 声明 | 核对结果 |
| --- | --- | --- |
| README | 没有 PES 专门声明 | 无越界 |
| `docs/results.md` | “研究在什么条件下可以从一个实现的 Profile 严格推出它参与的系统满足 SD 安全性质” | 这是研究问题，不是结论。随后的结论都限定为单跳或单连接，没有越界 |
| `docs/results.md` | `pes09_h1`：“任意执行都满足 SD v1.0 的边界结论” | 上下文限定为单跳 HTTP/1.1 模型，并列出前提，没有越界 |
| `docs/architecture.md` | 关系表各行 | 每行都写明条件与“单跳”或“单连接”，并区分“不是等价”，没有越界 |
| `docs/limitations.md` | PES 行 | 原先没有说明 PES-III-A 的写出方限制，已在 PR #426 中补上；本次补上 PES-F04 实例只覆盖合成组件，并补充指向本报告 |
| `docs/assurance.md` | 没有 PES 声明 | PES 结论尚未进入 Assurance Matrix，与其模型层地位一致 |

本次没有发现超出实际证明范围的声明。为避免误读，本 PR 在入口文档中加入两点说明：`pesf04` 只是合成实例；F001 审查的结论是“不需要修改”，不是“已覆盖全部反馈”。

## PES-F05、PES-F06：交叉评审后的更正

| 编号 | 原表述 | 更正 | 位置 |
| --- | --- | --- | --- |
| PES-F05 | `CompatB` 可以由（有状态）写出方契约推出 | `PESJoint.pes46` 是“存在与 `b` 相容的写出方契约上界”与“实际写出语言与 `b` 相容”之间的等价；写出方契约单独不推出相容。新增见证 `PESJointInstance.pesf05_contract_not_compat`：`ws2` 满足 `WSContract`，但 `CompatB strict (WOut ws2)` 不成立。无状态写出方的同类表述（`PESWriter.compat_of_components` 需要 `CompatB b Lw`）一并更正 | PES-R03 第 4 项；[`pes-v5.md`](pes-v5.md) PES46、PES50；[`pes-v1.md`](pes-v1.md) PES-F01 表第 4 项；入口文档关系表 |
| PES-F06 | `EndToEndSafe` 不推出 SD 边界安全（观察对象不同） | 未建立的蕴含与已证明的不蕴含分开：逐连接 SD 安全推出全局来源、边界安全推出完整内容忠实，这两条已有反例；一般的 `EndToEndSafe` 推出 SD 边界安全，在没有统一投影时保持 OPEN；特定范围内的衔接是 `ESE2EBridge.es348` | PES-R04；[`pes-v1.md`](pes-v1.md) PES08 |

其他位置的检查：`PESJoint.v` 的文件说明、`pes-v2.md` 的 PES15 表、入口文档的定理表都写成了带前提的形式，没有同样的概括。

## 剩余义务

| 编号 | 状态 |
| --- | --- |
| PES-O20 | 已解决（PES-F04，`pesf04`、`pesf04_history`） |
| PES-O21 | 新增：把 PES 结果登记到资产登记表，标为模型层结论（PES-R05） |
| PES-O1、PES-O2、PES-O4、PES-O5、PES-O8–PES-O11、PES-O13、PES-O15–PES-O19 | 不变 |
