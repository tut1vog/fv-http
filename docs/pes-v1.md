# PES-I：Profile、执行与走私定义的对应关系审计（PES01–PES10）

PES（Profile–Execution–Smuggling Correspondence）研究线回答一个问题：

> 给定一个实现的 Profile，在什么条件下，可以严格推出该实现参与的系统满足某项 SD 安全性质？

PES-I 是这条研究线的第一阶段：先审计现有理论（Profile v1/v2、ES v1.0、SD v1.0、IL、IP、INV）之间已经存在的对应关系，再在现有 HTTP/1.1 模型中建立第一条统一桥接定理。本阶段**不修改任何冻结定义**，新增内容只有 `theories/PESH1.v`、`theories/PESContracts.v`、检查脚本 `scripts/check-pes.sh` 与本文。两个文件共 21 条定理、引理与推论，全部在全局上下文下闭合，没有 `Admitted`、公理或参数（`scripts/check-pes.sh`，CI 审计任务）。

三条理论的分工保持不变：Profile 描述实现允许的行为，ES 描述行为如何组成执行，SD 判断执行满足哪些安全性质。PES 只陈述它们之间的对应，不把一层的结论当作另一层的定义。

**本阶段结论（PES10 的摘要）。**

1. 在单跳 HTTP/1.1 模型中，第一条统一定理已经成立（`PESH1.pes09_h1`）：Profile v1 实现契约 + 前端写出语言与 profile 上界相容 + 一次 `CompTrace` 执行 ⇒ SD v1.0 的全部边界结论。Profile v2 扩展契约的对应版本是 `PESH1.pes09_ext`，残差读取器需要在残差类上承担同样的读法义务。
2. `ESE2E.E2EContracts` 的 16 项合同中，只有 4 项能从现有 Profile 契约推出（2 项 PROFILE、2 项 MIXED，`PESContracts.pes06_contracts`）；其余 12 项分别属于组合（5）、执行（1）、环境（1）与尚未建立对应（5）。后者都是 HTTP/2 前端、响应方向、流式翻译或编解码状态上的单组件行为，现有 Profile 没有能表达它们的对象。这就是 Profile 3.0 需要增加的表达能力（第 10 节）。
3. 执行到 SD 观察的映射只在 HTTP/1.1 单跳（及 ES-V 的逐连接投影）上有定义；ES350 的 HTTP/2 → HTTP/1.1 路径只有 ES348 在 `BridgeScope` 内经 IP 接到 SD，`EndToEndSafe` 本身不是 SD 谓词。

## PES01：Profile 接口审计

| 对象 | 版本 | 定义 | 语义 |
| --- | --- | --- | --- |
| `Spec.Profile` | v1 | 24 个决策点的记录 | 一个 RFC 9112 允许的选择组合 |
| `Spec.spec : Profile -> parser` | v1 | `parser = bytes -> outcome` | 从字节读出**一个**请求：`OAccept r rest close`、`OReject`、`ONeedMore` |
| `H1Infer.probes`、`acc_equiv`、`ProfileV1.V1Identification` | v1 | 24 个探针 | 接受语言的识别、等价类与最少探针数 |
| `accept_le`、`join`、`ProfileV1.V1Algebra` | v1 | 接受语言上的序与格 | profile 之间的精化（语言包含） |
| `ImplContract.ReadsAs D I choice` | v1 | 实现 `I` 接受的每个输入，都按某个 profile `choice x` 的读法读（`req_sim`、相同剩余、至少同样关闭） | 实现契约的读法部分 |
| `ImplContract.Bounded D choice b`、`ImplContract.Contract D I b` | v1 | `choice x` 的每个宽松选择 `b` 也取 | 实现契约 = 读法 + 上界 |
| `ProfileV1.V1Compatible` | v1 | 后续模型在嵌入的 v1 profile 上逐输入同读 | 保守扩展的义务 |
| `ParserSpace.WellFormed`、`PrefixSufficient.WellFormedPlus` | v1/v2 | `Suffix`、`Progress`、`Stable`（接受与拒绝在延长下保持）、已消费前缀充分 | 读取函数的良构性 |
| `CoreResidual.core`、`residual`、`ProfileV2.V2Decomposition` | v2 | `A(I) = Core ⊎ Residual` | 接受语言分为 lenient 内与 lenient 外 |
| `ResidualDomain.RDom`、`ResidualDomain.gamma D S` | v2 | 有限残差类及其选择 | 残差的抽象 |
| `ExtContract.ext_model b G Mr`、`ExtContract.ExtContract D S Mr I b` | v2 | profile 读法或（残差类内）残差读取器 `Mr` 的读法 | v2 实现契约；`S` 为空时等价于 v1 契约（`ExtContract.ext_contract_v1`） |
| `StructOrder.SLe`、`ProfileV2.V2Order`、`V2Selection` | v2 | 结构化精化序、最优参考 | profile 之间的结构精化 |
| `ProfileV2Life.V2Lifecycle`（`implementations/nginx/bridge/`） | v2 | 生命周期迁移 `SafeLifeM` | 唯一涉及连接生命周期的 Profile 对象 |

**审计发现。**

- Profile 的语义对象是**单次读取函数**。除剩余字节 `rest` 与关闭标志外，没有内部状态，也没有执行历史；同一实现对同一字节串总给出同一结果。生命周期只在 `V2Lifecycle` 中以外部迁移关系出现。
- Profile 只覆盖 **HTTP/1.1 请求方向的接收方**。没有写出方（发送、转发、翻译）的 profile，没有响应方向的 profile，没有 HTTP/2/3 的 profile（`H2Msg.mprofile` 是 ES 的协议参数，不是 Profile v1/v2 的对象）。
- 精化关系有三种，方向都是“实现 ⊑ 参考”：接受语言包含（`accept_le`）、结构精化（`SLe`）、逐输入读法（`ReadsAs`、`SRefinesSim`）。只有最后一种保留边界，PES09 用的就是它。
- 实现契约只约束**接受时的读法**（可靠性方向），不要求实现接受任何输入。

## PES02：ES 接口审计

| 对象 | 位置 | 内容 |
| --- | --- | --- |
| 读取器 `mreader Q A` | `CompStream` | `list A -> mres`：`MAcc q rest close`、`MRej`、`MMore` |
| 写出方 `(W, wbytes, view, P)` | `CompTrace` | 写出项、其字节、观察视图、允许写出的语言 |
| 读取器合同 `faithful_tr`、`accept_stable` | `CompTrace` | 一次写出后接任意字节时读回该写出（或读过后关闭）；接受在延长下稳定 |
| 单跳执行 `st`、`Step`、`Reach` | `CompTrace` | 写、中止并关闭、交付、读（接受、拒绝、等待）、后端关闭，任意交错 |
| 执行历史 `SDMsg.Exec`、`SDH1.RunRec`、`ESE2EOnce.Tr` | SD、ES | 状态序列；记录每次提交时的位置 |
| HTTP/1.1 双向联合 | `ESJoint`、`ESJointMain.es180_joint` | 请求、响应、生成、交付的身份映射 |
| 连接池、资源、共享 | `ESPool`、`ESRes`、`ESShare`、`ESUnify` | 多连接；逐连接投影为单跳执行 |
| HTTP/2 双向帧执行 | `ESBi`、`ESBiMain.es240` | 流、帧、字段块、窗口 |
| 跨协议执行 | `ESXMain.es250`、`ESXResp`、`ESXSync`、`ESXStream` | 完整缓冲与流式两条路径 |
| 合同记录 | `ESE2E.E2EContracts` | 16 项，见 PES06 |
| 统一入口 | `ESFinal.es_final` | 两条路径的可达状态满足 `EndToEndSafe`，每流至多一次交付 |

**审计发现。** ES 的读取器合同 `faithful_tr` 与 Profile 的 `ReadsAs` 是不同的东西：前者相对**写出方的语言**陈述（读回写出的视图），后者相对**参考 profile** 陈述（读法与某个 profile 相同）。两者之间缺的正是“profile 读到的就是写出的”这一条，它属于写出语言与 profile 族的组合性质（IL 的 `ILp`），PES09 把它显式写成 `PESH1.CompatB`。

## PES03：SD 接口审计

| 对象 | 位置 | 内容 |
| --- | --- | --- |
| SD 轨迹 | `SDExecution` | 接受事件与提交事件；提交带来源 `d_src`、语义、来源组织 |
| 策略 `policy`、`P_h1` | `SDExecution`、`SDH1` | 扇入扇出、顺序、自生成 |
| `ProvFree` | `SDCorrespondence` | 七项：完全性、纯度、函数性、单射性、来源已接受、保序、因果 |
| `Integrity`、`CorrLegal` | `SDCorrespondence` | 语义与来源组织一致；与 `ProvFree` 分开 |
| 载体 `wmsg`、`rmsg`、`Owns`、`StructIntegrity`、`Exclusive`、`Complete` | `SDGeneric` | 字节足迹与锚点 |
| `hop`、`HopSI` | `SDTrans` | 一跳的写出消息与读出消息 |
| `BoundaryViolation` | `SDAudit` | `¬ HopSI ∨ ¬ Exclusive` |
| 消息末端 `me`、`MsgFaithful`、`MsgStable` | `SDMsg` | 从读取器的接受读出消息末端的两个前提 |
| `SDSpec.SmugglingFree` | `SDSpec` | 位置序列形式的无走私 |

**良构前提。** SD 结论在执行上成立需要：写出非空（`forall w, P w -> wb w <> []`）、消息末端忠实且稳定、读取器忠实且稳定。最后一项来自 ES 的读取器合同；前两项是 SD 自己的观察前提。

**审计发现。** SD 判断的是**边界与来源**，不是全部端到端安全：`SDAudit.boundary_not_integrity`、`ILExec.bad_full`（边界对、版本错）、`ESResWitness.w_sd_not_prov`（逐连接 `SmugglingFree` 而来源错）都说明这一点。

## PES04：已有桥接定理盘点

| 定理 | 方向 | 前提 | 适用范围 |
| --- | --- | --- | --- |
| `CompInst.spec_view_faithful`、`CompInst.spec_view_stable` | Profile（RFC profile 本身）→ ES 读取器合同 | `qw_ok` 写出 | 单跳 HTTP/1.1，读取器就是 `spec q` |
| `CompInst.h1_trace_safe` | Profile → ES 执行安全 | 同上 | 同上 |
| `ILExec.es_contract_iff` | IL ⇔ ES 读取器合同 | `CompatP L (fone (pkeep mr))` 与稳定 | 任意读取器 |
| `ILExec.il_trace_safe` | IL → ES 执行安全 | 同上 | 单跳 |
| `ILSD.il_sd_safe` | IL → SD | 同上 | 单跳 |
| `ILSD.spec_sd_safe`、`ILSD.e2e_recv` | RFC profile + 接收语法 → SD | 读取器是 `spec q` | 单跳 |
| `SDMsg.h1_exec_msg_provfree`、`SDTransChain.exec_hop_si`、`SDTransChain.exec_hop_excl` | ES 执行 → SD | 读取器合同、消息末端前提 | 单跳 |
| `SDH1.h1_run_provfree_open`、`SDH1.closing_read_inadequate` | ES 执行 → SD 观察 | 读取器合同 | 单跳；关闭读取时派生来源不充分 |
| `ESPool.es_pool_sd`、`ESRes.res_sd` | ES 连接池 → SD | 同上，加逐连接投影 | 有限连接池 |
| `ESReach.contract_layer`、`ESReach.da_to_es` | ES ⇔ DA | 读方合同 | HTTP/1.1 历史 |
| `ESBridgeIP.es260`、`ESBridgeJoint.es270` | IP ⇔ ES（单向精化） | `BridgeScope` | 一条前端连接、请求方向 |
| `ESE2EBridge.es348` | IP、SD、ES 衔接 | `BridgeScope` | 同上，加 ES330 的抽象响应方向 |
| `ESE2EWitness.contracts` | ES 合同可满足 | — | HTTP 参考实例 |
| `PSH1.ps1_conditional_framing` | Profile 覆盖 → 分帧唯一 | 两个读方 `Covered` | 单输入、不含执行 |
| `ImplContract.contract_accept`、`ExtContract.ext_contract_v1` | 实现契约 → 接受上界；v2 ⊇ v1 | — | 单输入 |

**审计发现。** 在 PES-I 之前，没有一条定理以 **Profile 实现契约**（`Contract` 或 `ExtContract`）为前提推出 ES 或 SD 的结论。已有的 Profile → ES/SD 桥接都以 RFC profile 本身为读取器（`spec q`），即只覆盖“实现就是某个 profile”的情形；覆盖其他实现的是 IL 路线，而它以 IL 相容性为前提，不经过 Profile 契约。PES09 补上了这一环。

## PES05：类型与投影对应

| Profile | ES | SD | 投影 / 对应 |
| --- | --- | --- | --- |
| `parser = bytes -> outcome` | `mreader V byte` | — | `PESH1.impl_mr`：`OAccept r rest c ↦ MAcc (method, target, body) rest c`；`OReject ↦ MRej`；`ONeedMore ↦ MMore`。对 RFC profile 就是 `CompInst.spec_view_mr`（`PESH1.impl_mr_spec`） |
| `request` | 视图 `V = bytes * bytes * bytes` | 提交的语义 | `req_sim` 保持方法、目标、正文，所以经 `impl_mr` 投影后相等 |
| `rest` | `MAcc` 的剩余 | 消息末端 `me_rem` | `me_rem mr x = length x - length rest`（`ILSD.me_rem`） |
| 关闭标志 | `MAcc` 的关闭位、`s_bclosed` | 最后一次提交 | 契约只要求“至少同样关闭” |
| 写出语言（无对应） | `P : W -> Prop` | 写出消息 `hw` | `PESH1.CompatB b L`：Profile 侧没有写出方，只能作为组合前提 |
| `Bounded D choice b` | — | — | 决定 `CompatB` 只需对 `b` 之下的 profile 成立 |
| 残差读取器 `Mr` | — | — | `PESH1.ReadSoundOn (gamma D S) Mr L` |
| `WellFormed` 的 `Stable` | `accept_stable` | `MsgStable` | `PESH1.pes_stable`、`ILSD.stable_msgstable` |
| `WellFormed` 的 `Progress` | 空输入不接受 | — | `PESH1.wf_nil` |
| （无） | 执行历史 `list st` | SD 轨迹 `SDCarrier.ctrace`、跳 `h1hop` | 见 PES07 |

## PES06：E2EContracts 十六项合同的对应分类

分类只记“现在能从什么推出”，不判断“将来能否推出”。“由 Profile 推出”指由 `PESH1` 中以 Profile 契约为前提的定理推出；不把合同本身当作 Profile 字段。组件：客户端（`dec`、`info`，ES240 的接收方）、代理（HTTP/2 接收 `qdec`、响应编码 `enc`、流式前端 `hv`、`sfin`、`iv`、`Tp`、`Tf`、`slim`、响应读取 `rd`）、后端（请求读取 `mr` 或 `bp`、响应写出 `ser`、提前响应 `ef`）。

| # | 字段 | 分类 | 所属组件 | 依据 / 缺失的义务 |
| --- | --- | --- | --- | --- |
| 1 | `c_sy_init` | COMPOSITION | 代理编码器 × 客户端解码器 | 两端初始状态相关。HTTP 实例 `ESXSyncWitness.hsy_init`。没有 Profile 对象描述编解码状态 |
| 2 | `c_sy_step` | COMPOSITION | 同上 | 编码后解码得到原字段并保持相关；依赖动态表历史，需要**有状态**的两端行为描述。实例 `ESXSyncWitness.hsy_step`（一项动态表） |
| 3 | `c_info` | ENVIRONMENT | 客户端 | 客户端对信息响应的判定等于 `info_st`。是对系统外客户端的假设，定义相等时成立 |
| 4 | `c_faithful` | MIXED（PROFILE + COMPOSITION） | 后端读取器 × 代理写出语言 | **已推出**：`PESH1.pes_faithful`，前提是后端的 Profile 契约 `Contract all_inputs I b` 与写出语言相容 `CompatB b L`（`Pw = L`）。后者不是后端的性质 |
| 5 | `c_stable` | PROFILE | 后端读取器 | **已推出**：`PESH1.pes_stable`，由 `WellFormed I` 的 `Stable` |
| 6 | `c_online` | COMPOSITION | 后端响应写出 × 代理响应读取 | 响应方向在线分帧。实例 `ESBytesRFC.rfc_online`。Profile v1/v2 没有响应方向 |
| 7 | `c_ctx` | COMPOSITION | 代理派发 × 后端读取 | 后端读到的请求与派发请求的上下文一致；`Rv = eq` 时化为上下文只依赖视图。实例 `ESXHttp.hx_hcx` |
| 8 | `c_mono` | UNKNOWN | 代理流式翻译 | 部分翻译单调。单组件行为，但现有 Profile 没有翻译器对象。实例 `ESStreamLifeH2.contract2` |
| 9 | `c_prefix` | UNKNOWN | 代理流式翻译 | 前缀合同 p ≼ q ⇒ T_partial(p) ≼ T_full(q)；按数据计算 content-length 的翻译不满足（`ESStreamH2.base_not_prefixc`）。实例 `ESStreamLifeH2.contract2` |
| 10 | `c_fin` | UNKNOWN | 代理最终验证 | 最终验证保持首部与正文。实例 `ESStreamLifeH2.fin2_ok` |
| 11 | `c_iv` | UNKNOWN | 代理增量验证 | 增量验证可靠（接受的前缀可实现）。依赖已收前缀的历史。实例 `ESStreamLifeH2.iv2_sound` |
| 12 | `c_lim` | EXECUTION | 代理扣留策略 | 扣留上限小于每个合法翻译的长度；是 ES290 保守策略的参数约束。实例 `ESStreamLifeH2.lim2_ok` |
| 13 | `c_faith` | MIXED（PROFILE + COMPOSITION） | 后端读取器 × 代理翻译输出 | **已推出**：`PESH1.pes_faith`，前提是 Profile 契约、`CompatB`，以及翻译的合法输出是 `L` 中的写出（`tw`） |
| 14 | `c_stab` | PROFILE | 后端读取器 | **已推出**：`PESH1.pes_stab` |
| 15 | `c_ef` | UNKNOWN | 后端提前响应 | 空字节不产生提前响应。后端响应方向行为，Profile 不描述。实例 `ESStreamRespH2.efc2` |
| 16 | `c_hv` | COMPOSITION | 代理流式前端 × 代理 HTTP/2 接收 | 首部验证给出的方法与 ES240 验证的方法一致；同一组件两个子模型之间的一致性。实例 `ESXStreamWitness.hvc2` |

合计：PROFILE 2、MIXED 2、COMPOSITION 5、EXECUTION 1、ENVIRONMENT 1、UNKNOWN 5。

### PES-F01：合同自身的证明状态与 Profile 推导状态分开

上表的「分类」只说明合同涉及哪些层次；其中的 UNKNOWN 只表示**尚未建立从 Profile 推出该合同的对应**，不表示合同本身没有证明。下表把两件事分成两个维度（PES-F01 更正）。

- 合同自身的证明状态：**一般定理**（对一类参数证明）、**已有实例**（在某个具体参数上证明，主要是 `ESE2EWitness.contracts` 所用的 HTTP 参考实例）、**开放**（没有任何证明）。
- Profile 推导状态：**已证明**（只用 Profile 前提）、**条件证明**（Profile 前提加显式的组合前提）、**尚未建立**、**已证明不可推出**（目前没有这一类）。

| # | 字段 | 分类 | 合同自身的证明状态 | Profile 推导状态 |
| --- | --- | --- | --- | --- |
| 1 | `c_sy_init` | COMPOSITION | 已有实例：`ESXSyncWitness.hsy_init`（一项动态表） | 尚未建立（Profile 中没有编解码对象） |
| 2 | `c_sy_step` | COMPOSITION | 已有实例：`ESXSyncWitness.hsy_step` | 尚未建立（需要有状态的两端描述） |
| 3 | `c_info` | ENVIRONMENT | 已有实例：定义相等 | 尚未建立（客户端是环境） |
| 4 | `c_faithful` | MIXED | 一般定理：`CompInst.spec_view_faithful`（任意 RFC profile、`qw_ok` 写出） | 条件证明：`PESH1.pes_faithful`（加 `CompatB`）；PES-II-A 起，写出方契约 `WContract F Lw` 与规范相容 `CompatB b Lw` 一起推出实现语言的相容 `CompatB b (WLang F)`（`PESWriter.compat_of_components`）；写出方契约单独不推出相容（`PESWriter.compat_independent`），只有规范为 `qw_ok` 或 `RecvL` 时相容对每个 `b` 自动成立（`PESWriter.compat_rfc_writer`）（PES-F05 更正） |
| 5 | `c_stable` | PROFILE | 一般定理：`PESH1.pes_stable`（任意良构实现） | 已证明：`PESH1.pes_stable` |
| 6 | `c_online` | COMPOSITION | 已有实例：`ESBytesRFC.rfc_online`（RFC 写方与参考读方） | 尚未建立（Profile 没有响应方向） |
| 7 | `c_ctx` | COMPOSITION | 已有实例：`ESXHttp.hx_hcx` | 尚未建立 |
| 8 | `c_mono` | UNKNOWN | 一般定理：`ESStream.hdet_contract`（首部决定的翻译）；实例 `ESStreamLifeH2.contract2` | 尚未建立（Profile 没有翻译器对象） |
| 9 | `c_prefix` | UNKNOWN | 一般定理：`ESStream.hdet_contract`；实例 `ESStreamLifeH2.contract2`；反例 `ESStreamH2.base_not_prefixc` | 尚未建立 |
| 10 | `c_fin` | UNKNOWN | 已有实例：`ESStreamLifeH2.fin2_ok` | 尚未建立 |
| 11 | `c_iv` | UNKNOWN | 已有实例：`ESStreamLifeH2.iv2_sound` | 尚未建立（需要部分输入与历史） |
| 12 | `c_lim` | EXECUTION | 已有实例：`ESStreamLifeH2.lim2_ok` | 尚未建立（执行策略的参数） |
| 13 | `c_faith` | MIXED | 已有实例：`ESStreamLifeH2.faith2`；条件一般定理 `PESH1.pes_faith` | 条件证明：`PESH1.pes_faith`（加 `CompatB` 与翻译输出落在 `L` 中） |
| 14 | `c_stab` | PROFILE | 一般定理：`PESH1.pes_stab` | 已证明：`PESH1.pes_stab` |
| 15 | `c_ef` | UNKNOWN | 已有实例：`ESStreamRespH2.efc2` | 尚未建立（Profile 没有响应方向） |
| 16 | `c_hv` | COMPOSITION | 已有实例：`ESXStreamWitness.hvc2` | 尚未建立 |

合同自身：一般定理 6 项（4、5、8、9、13 的条件形式、14），其余 10 项都有 HTTP 参考实例，没有开放项。Profile 推导：已证明 2 项、条件证明 2 项、尚未建立 12 项、已证明不可推出 0 项。「尚未建立」的 12 项中，当前的 Profile 前提（`PContract`、`CompatB`）根本不涉及这些合同的参数，所以在现有前提形状下不可能推出；但这不是“已证明不可推出”，扩展 Profile（P3）之后结论可能改变。

`PESContracts.pes06_contracts` 把第 4、5、13、14 项替换为 Profile 前提：后端读取器取 `PESH1.impl_mr I`，只要 `PContract I b`、`CompatB b L`、翻译输出落在 `L` 中，再加上其余 12 项，就得到完整的 `E2EContracts`；`PESContracts.pes06_es_final` 接着得到 `ESFinal.es_final` 的结论。这是 Profile → ES 合同迁移的第一个实例，不是全部。

**UNKNOWN 与 COMPOSITION 的共同特征。** 第 1、2、8–11、15、16 项都描述 HTTP/1.1 请求接收方以外的行为：编解码器、流式翻译器、增量验证器、提前响应。其中第 2、11 项明确依赖历史（动态表、已收前缀）。这些是 P3 需要表达、而 Profile v2 无法表达的对象。

## PES07：执行历史到 SD 观察的映射

| 执行模型 | 观察映射 | SD 结论 | 适用域 |
| --- | --- | --- | --- |
| `CompTrace`（单跳 HTTP/1.1） | 写出末端 `SDH1.ends (s_fwd s)`；提交位置 `recf`（消费记录）；消息末端记录 `recm me`；SD 轨迹 `SDCarrier.ctrace`；跳 `h1hop` | `ProvFree P_h1`、`HopSI`、`Exclusive`、`¬ BoundaryViolation` | 读取器忠实、稳定；消息末端忠实、稳定；写出非空 |
| 同上，`me = me_rem mr` | `recm (me_rem mr) = recf`（`ILSD.recm_rem_recf`，任意读取器） | 同上 | 另需 `NoDiscard`（`ILSD.rem_faithful_iff`）；读后丢弃并关闭的读取器不满足（`ILSD.skip_needs_me`） |
| 同上，派生来源 | `SDH1.RunRec` | `ProvFree`（连接仍打开时） | 关闭读取的最后一次提交不充分（`SDH1.closing_read_inadequate`） |
| `ESPool`、`ESRes`（连接池） | 逐连接投影为 `SDMsg.Exec` | 逐连接 `SDSpec.SmugglingFree` | 不推出全局来源（`ESResWitness.w_sd_not_prov`） |
| ES270 的字节级 HTTP/2 执行 | IP 的观察，`IPSDBridge`、`SDObsH23` | ES348 的衔接 | `BridgeScope`、一条前端连接、请求方向 |
| ES350 的两条路径（`YR`、`ZR`） | **没有** SD 观察映射 | `EndToEndSafe`（七项性质），不是 SD 谓词 | — |

PES09 使用第二行：`me_rem` 由读取器的接受读出，在 `NoDiscard` 下忠实；`NoDiscard` 由 Profile 契约与 `CompatB` 推出（`PESH1.pes_nodiscard`）。

## PES08：定理依赖与状态审计

| 命题 | 状态 | 依据 |
| --- | --- | --- |
| RFC profile 作为后端时单跳执行 SD 安全 | 已证明 | `ILSD.spec_sd_safe`、`PESH1.pes09_spec` |
| 满足 Profile v1 实现契约的任意实现作为后端时单跳执行 SD 安全 | 已证明（条件：`CompatB`、`WellFormed`） | `PESH1.pes09_h1` |
| 满足 Profile v2 扩展契约时同上 | 已证明（另需 `ReadSoundOn`） | `PESH1.pes09_ext` |
| Profile 契约单独推出读取器忠实 | 已有反例 | `PESH1.contract_not_compat`：`spec strict` 满足契约，在 `CompatB` 外的写出上读到不同的请求 |
| Profile 契约推出读取器稳定 | 不成立；`WellFormed` 推出 | `ImplContract.Contract` 不含稳定性；`ILExec.unstable_pers` 是满足 IL 相容而不稳定的读取器 |
| SD 安全推出读取进展 | 不成立（只是安全性质） | `PESH1.pes_vacuous`：拒绝一切的实现满足全部前提、从不提交 |
| E2EContracts 的 4 项由 Profile 推出 | 已证明 | `PESContracts.pes06_contracts` |
| 其余 12 项由 Profile 推出 | 未证明（现有 Profile 无对应对象） | PES06 |
| ES350 的执行投影到 SD 观察 | 未证明（映射未定义） | PES07 |
| ES350 的 `EndToEndSafe` 推出 SD 边界安全 | OPEN：未证明，也未否定。观察对象不同只说明需要一个统一投影（PES-O2），不构成不蕴含的证明（PES-F06 更正） | — |
| 逐连接 SD 安全推出全局来源 | 已有反例 | `ESResWitness.w_sd_not_prov` |
| SD 边界安全推出完整内容忠实 | 已有反例 | `ILSD.integrity_boundary`（`ILExec.bad_full`：边界正确、观察之外的内容错误） |
| 模型中的 `I` 对应真实实现 | 外部义务（O9） | 不由 Rocq 证明 |

## PES09：受限 HTTP/1.1 模型中的统一桥接定理

文件 `theories/PESH1.v`。目标陈述的数学草案

```
ProfileContract(I, P) ∧ Compatible(P, L) ∧ ExecutionAssumptions(E) ∧ Exec(I, L, E)  ⇒  SDSafe(observe(E))
```

在现有对象上的精确形式：

| 草案 | Rocq 对象 | 来源 |
| --- | --- | --- |
| `ProfileContract(I, P)` | `PESH1.PContract I b := WellFormed I ∧ Contract all_inputs I b`；v2：`PESH1.PContractExt D S Mr I b` | Profile v1 `ImplContract.Contract`、v2 `ExtContract.ExtContract`，`ParserSpace.WellFormed` |
| `Compatible(P, L)` | `PESH1.CompatB b L`：`b` 之下的每个 profile 一旦接受 `L` 中的写出后接任意字节，就读出该写出并停在其末尾；写出非空。v2 另需 `PESH1.ReadSoundOn (gamma D S) Mr L` | 新定义，只用已有对象；`PESH1.compatB_of_ilp`：IL 的 `ILp fam_spec` 蕴含它；`PESH1.compatB_ok`：发送方的 `qw_ok` 蕴含它 |
| `ExecutionAssumptions(E)` | `CompTrace.Step` 的规则本身：前端只写 `L` 中的写出，中止即关闭连接，交付与读取任意交错 | 不增加任何 ES 合同 |
| `Exec(I, L, E)` | `PESH1.ExecH1 I L h := SDMsg.Exec … L (impl_mr I) h` | ES/SD 已有执行 |
| `SDSafe(observe(E))` | `PESH1.SDSafeH1 I s t`：提交是写出视图的前缀、`ProvFree P_h1`、`HopSI`、`Exclusive`、`¬ BoundaryViolation`、`recm = recf` | SD v1.0 |

```coq
Theorem pes09_h1 I b L s t :
  PContract I b -> CompatB b L -> ExecH1 I L (s :: t) -> SDSafeH1 I s t.
```

证明链（全部复用）：

```
Contract（ReadsAs + Bounded） ∧ CompatB ⇒ NoDiscard ∧ faithful_tr        PESH1.pes_nodiscard, pes_faithful
WellFormed ⇒ accept_stable                                             PESH1.pes_stable
NoDiscard ∧ faithful_tr ⇒ MsgFaithful (me_rem)                         ILSD.rem_faithful_iff
accept_stable ⇒ MsgStable (me_rem)                                     ILSD.stable_msgstable
⇒ ProvFree ∧ HopSI ∧ Exclusive ∧ ¬ BoundaryViolation                   ILSD.sd_safe_me（SDMsg、SDTransChain、SDConsolidate）
⇒ 提交是写出视图的前缀                                                  CompTrace.trace_prefix
```

**附加前提一览。** 除三项草案前提外没有其他前提：没有 `Admitted`、没有公理、不假设 ES 合同。`CompatB` 是唯一的组合前提，它是写出语言与 profile 上界之间的关系，与 `I` 无关。

**与已有结果的区别。** `ILSD.il_sd_safe` 要求读取器在 `L` 上**持久接受**（`CompatP`，完备方向）；`pes09_h1` 只要求实现的接受是**可靠的**（Profile 契约，可靠方向），实现可以拒绝或等待 `L` 中的写出。`ILSD.spec_sd_safe` 只覆盖读取器就是某个 RFC profile；`pes09_h1` 覆盖任意满足契约的实现，`Bounded` 使相容条件只需对 `b` 之下的 profile 成立。

**边界与非空性。**

| 定理 | 内容 |
| --- | --- |
| `PESH1.pes09_spec` | 非空：任意 RFC profile 与发送方的 `qw_ok` 写出是实例（`PESH1.pcontract_spec`） |
| `PESH1.contract_not_compat` | `CompatB` 不能去掉：`spec strict` 满足自己的契约与良构性，但对一个视图与字节不一致的写出 `w_short`（视图带一字节正文，字节没有 Content-Length），读取器读出空正文并把那一字节留作剩余，`faithful_tr` 不成立 |
| `PESH1.pes_vacuous` | 结论只是安全性质：拒绝一切的实现满足全部前提，执行中从不提交 |
| `ILExec.unstable_pers`（已有） | 稳定性不能由相容性代替；`WellFormed` 不能去掉 |

**流式后端。** `PESH1.pes_faith`、`PESH1.pes_stab` 在同样前提下给出 ES290/ES350 流式路径的后端合同 `ESStreamLife.Faith`、`ESStreamLife.Stab`，条件是翻译的合法输出是 `L` 中的写出（`tw`，观察关系取 `PESH1.tobs`）。

**不说明的事。** `pes09_h1` 只关于模型中的单跳：一个前端、一条连接、一个后端，请求方向。它不说明任何真实程序满足 `PContract`（O9），不涉及响应方向、HTTP/2/3、多跳与连接池（后者可经 `ESPool.es_pool_sd` 的逐连接投影组合，未在本阶段证明），也不推出请求内容在视图以外的完整性（`ILExec.bad_full`）。

## PES10：阶段总结与 P3 所需的最小表达能力

**已建立的对应链（单跳 HTTP/1.1）。**

```
Profile v1 契约 ─┐
Profile v2 契约 ─┼─(WellFormed, CompatB, [ReadSoundOn])→ ES 读取器合同 → SD 观察 → SD v1.0 边界安全
                 └─ pes06_contracts：E2EContracts 中的 4 项 → ESFinal.es_final
```

**P3 所需的最小表达能力清单。** 下列每一项都对应 PES06 中一项不能由现有 Profile 推出的合同；P3 的接口（P303–P305）应至少能表达它们，否则 PES 的后续阶段无法把这些合同改为由 Profile 推出：

| 能力 | 需要它的合同 | 说明 |
| --- | --- | --- |
| 写出方（发送、转发、翻译）的行为 | `c_faithful`、`c_faith` 的 `CompatB` 部分；`c_mono`、`c_prefix` | Profile v1/v2 只有接收方；`CompatB` 现在是组合前提 |
| 部分输入与增量判定 | `c_iv`、`c_fin`、`c_lim` | 对前缀的判断及其与最终判断的关系 |
| 有状态、依赖历史的行为 | `c_sy_init`、`c_sy_step`、`c_iv` | 编解码动态表、已收前缀 |
| 响应方向 | `c_online`、`c_ef`、`c_info` | 响应写出、响应读取、提前响应 |
| 同一组件的子模型一致性 | `c_hv`、`c_ctx` | 同一实现在两个层次上的描述一致 |
| 可观察输出 | 全部 | 观察域需先固定（P3 的保守性与严格性问题） |

**待证义务（登记，不在 PES-I 中处理）。**

| 编号 | 义务 |
| --- | --- |
| PES-O1 | 把 `pes09_h1` 经 `ESPool.es_pool_sd` 推广到有限连接池 |
| PES-O2 | 定义 ES350 路径到 SD 观察的投影（PES07 最后一行），并在 `BridgeScope` 外研究其适用域 |
| PES-O3 | `CompatB` 的写出方表述：由前端（写出方）的 profile 推出 `CompatB`，而不是作为组合前提 |
| PES-O4 | 第 8–11、15 项合同在 P3 对象上的推导 |
| PES-O5 | 必要性：在固定的观察域上，`CompatB` 是否是 `pes09_h1` 结论成立的必要条件（对所有满足契约的实现量化） |
| PES-O6 | 模型中的 `I` 与真实实现的一致性（O9，外部义务） |

## 验收对照

- Profile v1、v2、ES v1.0、INV v1.0、SD v1.0、IL v1.0 的冻结内容没有改动；新文件只 `Require` 它们。
- 没有重复建立 LTS、模拟或轨迹语义：执行是 `CompTrace`，观察是 SD 已有的 `recm`、`ctrace`、`h1hop`。
- 新增证明不含 `Admitted`，不引入公理。
- 充分条件与必要条件分开：`pes09_h1` 是充分条件；`contract_not_compat` 只说明 `CompatB` 不能整体去掉，不说明它是最弱的（PES-O5）。
- 模型可表达性、模型正确性与真实实现一致性分开：PES-I 只处理前两者。
- 边界安全没有被当作端到端安全：见 PES08 最后两行。
