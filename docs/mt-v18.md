# MT-V-C：跨分支综合与联合命题的当前证据边界（MT-F59–MT-F62、MT171–MT180）

> 复审更正 MT-F63 至 MT-F66 已写入第 0、6、9、10 节（清单见第 11 节）。最终状态以 [`mt-final.md`](mt-final.md) 为准，它的基线晚于本文，并计入 EVAL-IV。

问题：把 MT、P3、PES、PC、PS、SD、DA、ES、INV、PF、IL、EV、EVAL、IV 已有的结论放在一起，对固定候选 Profile 3.0 加 SD v1.0，联合命题的哪些部分已经证明，哪些有条件，哪些被否定，哪些没有答案？

本文只综合已冻结或已合并的结果。不修改任何冻结定义，不改历史评分，不重做历史评价，不设计下一代 Profile。新增的 Rocq 内容只有 MT-F60、MT-F62 的小定理（`theories/MTEval.v`），没有 `Admitted`，没有新的全局公理。

## 0. 结论

1. **联合命题对 Profile 3.0 加 SD v1.0 是 OPEN：没有证明，也没有否定；固定候选只是 PARTIALLY_INSTANTIATED。** 这两件事要分开记（MT-F65）。目前首先不是某一项目标失败，而是命题的对象没有全部给定：同一个 `alpha`、事实读取 `read`、判定域 `dom` 和判定器 `dec` 都还不存在（第 9 节 J3、J8、J9、J11）。
2. **四项目标各有真实进展，但它们的对象不同，不能拼接。** 表达结果主要在缓冲式后端与 `H1` 上，充分性结果在 SD 载体上，判定结果在合成系统与单条写出上，解释评价在 46 个历史现象上（第 2 至 8 节）。
3. **SD v1.0 相对 `DToken` 的充分性最强：任意跳上双向成立，没有前提。** 它不等于对所有独立标准都充分：对计数完整性只可靠，对语义完整性两个方向都不成立（第 4 节）。
4. **同一个 `alpha` 是目前最具体的数学缺口。** 在缓冲式后端上，端口观察能表达提交类性质，却不能跨读取器决定 SD 载体的 `HopSI`；SD 载体能表达 SD 性质，却不能跨读取器决定请求内容的对应（第 2 节）。读取器合同能消除这一差别，但合同内每条执行都已安全，标准在那里没有区分力（第 4 节）。
5. **历史评价没有验证联合命题。** 冻结数据说明，已登记的形式化资产对历史材料的表示有限，且分类、描述与表示的达到程度差别很大；它既不给出 Profile 3.0 表达能力的上界，也没有计算过强解释覆盖率（第 7 节）。
6. **没有证据表明必须更换 Profile。** 没有一项 OPEN 义务已被证明来自 Profile 3.0 语义的缺陷；同样，也没有证据表明现有 Profile 足够。决策依据见第 10 节。

## 1. MT171：评价基线

本文每条结论都相对下列版本。之后合并的结果不计入；要计入须另开综合轮次。

| 对象 | 版本 | 指纹或锚点 |
| --- | --- | --- |
| 仓库 | main `8812e8e`（理论内容同 `7dc74e5`，PR 506）；加上本 PR 的 MT-F59–MT-F62 | — |
| Profile 3.0 | 冻结于 `73285fd`（PR 473） | `docs/p3-v3-frozen.txt`，SHA-256 前缀 `a3f1f107b737` |
| SD v1.0 | [`smuggling-core-v1.md`](smuggling-core-v1.md) | 接口指纹前缀 `906c8e586a93` |
| PES 1.0 | `db62101`（PR 481） | `docs/pes-v1-frozen.txt`，`da5d8b2dca41` |
| PC v1.0 | `1bc3afe`（PR 478）；证据表含 IV-II-A 的更新 | `docs/pc-evidence.tsv`，`aac7bcf10469` |
| ES、INV v1.0 | [`es-final.md`](es-final.md)、[`inv-final.md`](inv-final.md) | `93db7e676bad`、`49765be07839` |
| IL v1.0 | [`il-v19.md`](il-v19.md) | `docs/il-v1-freeze.txt`，`c4193a6d2e4a` |
| PS、PF、DA | [`ps-final.md`](ps-final.md)、[`pf-v8.md`](pf-v8.md)、[`da-external-v2.md`](da-external-v2.md) | 随仓库版本 |
| EV v1.0 | [`ev-v6.md`](ev-v6.md)（含 EV-FINAL 勘误），协议 v7 | `evidence/ev/freeze.json`，`d0c9985ef07b` |
| EVAL | 协议 v4；基准 `a322ea9`；`round-2b` 与 `round-3` 锚定 `da3f337`；被评价对象 `db2cf1b` | `evidence/eval/freeze.json`，`f60ae0d6b923` |
| IV | IV-I（IV01–IV10）与 IV-II-A（IV11–IV20，`116dc73`，PR 494） | — |
| 实现版本 | nginx 1.31.10、HAProxy 3.5.0 | 源码审计见 PC |

写作时的两点状态：`116dc73` 在 main 上的整仓构建仍在运行，本文没有引用它的结果；IV-II-B（PR 508）没有合并，不计入。

**证据来源。** ROCQ：Rocq 定理。AUDIT：对照源码或定义的人工审计，以及脚本核对。REVIEW：对规范、文献或定义来源的人工判断。EMPIRICAL：在有限样本上的评分或测试。EXTERNAL：仓库之外的事实。后四种都不会因为与某条定理相邻而升级为机器证明。

**状态。** PROVED、DISPROVED、CONDITIONAL、PARTIAL、OPEN、NOT COMPARABLE 的含义同 [`mt-v17.md`](mt-v17.md) 第 7 节；待评价：EVAL 协议有此维度，但冻结数据没有评价它。状态说的是「主张」一栏写出的命题。

**评价单位。**

| 目标 | 单位 | 不能用来代替它的东西 |
| --- | --- | --- |
| 表达 | 指定研究域上，一个独立给出的性质族 | 历史案例的覆盖数 |
| 充分 | SD 与一个指定的独立标准 | SD 内部分类的穷尽 |
| 判定 | 预先固定的系统组合域及其编码 | 单个实例，或单条消息的判定 |
| 解释 | 预先固定的案例集、读取规则与阈值 | 可分类或可描述的案例数 |

## 2. MT172：表达能力

两种命题共用「可表达」一词：

- **精确表达**（`MTExpressiveness.Expressive`）：研究域中每个组件都有一个 Profile，在每个合法上下文中观察双向相等。
- **性质表达**（`MTJoint.Expressive`，研究目标第 1 项）：性质族中每个性质在合法执行上都由抽象值决定。它就是 `MTSufficiency.ObsSufficient` 对性质族的逐项形式（按定义对照，没有单独的桥接定理）。

| ID | Claim | Source | Candidate | Domain | Observation | Standard | Assumptions | Status | Joint relevance |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| X1 | 全 `H1` 可精确表达 | ROCQ `MTHttp.h1_not_expressive` | `P3B` | `H1` 的全部域内组件 | 端口观察 | 上下文等价 | — | DISPROVED | 不是性质表达；推不出目标 1 失败 |
| X2 | `H1X` 可精确表达，且是此类限制中最大的 | ROCQ `MTHttpCompose.h1x_expressive`、`MTHttpCompose.h1x_maximal` | `P3BX` | 可表示组件 | 同上 | 同上 | 域按「有对应 Profile」定义 | PROVED | 域的定义已含可表示性，不是独立覆盖证据 |
| X3 | `H1E` 可精确表达，并有原始表示 | ROCQ `MTHttpEff.h1e_expressive`、`MTHttpEff.h1e_rawrep` | `MTHttpEff.P3BE` | 给定族的缓冲式后端 | 同上 | 同上 | 族 `rf`、`ff` 已给定 | PROVED | 可作判定域的输入编码 |
| X4 | 提交类性质由端口观察决定 | ROCQ `MTHttpCrit.buf_commit_sufficient` | `alpha` 取端口观察 | 固定读取器的缓冲式后端 | 端口事件列表 | `CommitOK Rq`，任意 `Rq` | 读取器固定 | PROVED | 与 `ExpressiveAt` 同形的单项正面结果 |
| X5 | 跨读取器时，端口观察仍决定载体的 `HopSI` | ROCQ `MTSDCarrier.no_obs_decider` | 同上 | 两个读取器的可达执行 | 同上 | `HopSI` | — | DISPROVED | `alpha` 不能只取端口观察 |
| X6 | 跨读取器时，SD 载体决定请求视图的对应 | ROCQ `MTBaseline.view_not_on_carrier` | `alpha` 取 SD 载体 | 两个读取器的可达执行 | SD 载体 | `CommitCorrespondence` | — | DISPROVED | `alpha` 不能只取 SD 载体 |
| X7 | 载体由端口观察决定 | ROCQ `MTSDCarrier.carrier_factor` | `alpha` 取端口观察 | 缓冲式后端 | 端口事件列表 | SD 载体 | 读取器忠实、稳定、`MsgFaithful` | CONDITIONAL | 合同内可用一个 `alpha`；代价见 A7 |
| X8 | Profile 3.0 在多组件域上表达一个预先指定的性质族 | — | Profile 3.0 | 未固定 | 未固定 | 未固定 | — | OPEN | 目标 1 本身 |

| | 精确表达 | 性质表达 |
| --- | --- | --- |
| 正面结果 | X2、X3 | X4；X7 有条件 |
| 否定结果 | X1 | X5、X6，各对一个指定的 `alpha` |
| 固定候选的结论 | 分域已定 | OPEN（X8） |

**两者的关系。** ¬精确表达推不出 ¬性质表达：观察等价可以严格细于性质等价（`MTPropExpr.strict_aq`，抽象模型）。对 `P3B` 与 `H1`，X1 与目标 1 的对应没有定理，记 NOT COMPARABLE。

**X5 与 X6 合起来说明什么。** 要用一个 `alpha` 同时表达 SD 性质与请求内容的对应，并覆盖多个读取器，两种现成的观察单独都不够。把两者配成一对在信息上是够的（更细的观察保持充分性，`MTSufficiency.refine_sufficient`），保留更多信息本身也是合理的选择；但这样的 `alpha` 是否仍由 Profile 3.0 的语义产生，没有研究。这是 J3。

## 3. MT173：P3、PES、PC、PS 的候选语义与符合性

| ID | Claim | Source | Candidate | Domain | Observation | Standard | Assumptions | Status | Joint relevance |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| C1 | Profile 3.0 的冻结陈述与 v1、v2 兼容性成立 | ROCQ `P3Final.p3_final` | Profile 3.0 | 各陈述自带的域 | P3 各观察 | — | 逐条陈述的前提 | PROVED | 候选语义是确定的对象；不是表达充分性 |
| C2 | P3 的精化给出单向过近似 | ROCQ `MTBridge.p3_obsle_over`；反向不成立 `MTBridge.p3_obsle_not_under` | Profile 3.0 | 一元组合 | `Obs` | 观察包含 | 元数为 1 | PROVED | 相当于 `Linked` 的关系版 |
| C3 | HAProxy 实现侧模型的观察含于后端 Profile | ROCQ `MTHttpHap.hap_p3`、`MTHttpHap.hap_over` | `BStep hap_full_mr` | `IEnv`；单独与前端上下文 | 顺序观察、端口观察 | 观察包含 | 分别见两条陈述 | CONDITIONAL | 单向；反向包含 OPEN |
| C4 | nginx 与 HAProxy 实现侧模型的组合含于联合 Profile | ROCQ `PCFinal.pcf_p3o45` | `P3Chain.JProf` | `Env` 与 `IGave` | 顺序观察 | 观察包含 | nginx 局部合同、配置 | CONDITIONAL | `Linked` 最接近的两组件实例 |
| C5 | 两个 C 程序的组合符合联合 Profile | ROCQ + AUDIT + EMPIRICAL，[`pc-statements.md`](pc-statements.md) P3 | `PCChain.JStepL` | 同上，另有配置与输入域 | 有限观察迹 | 符合性（包含） | 依赖 80 行：机器证明 43、审查 16、经验检查 2、前提 14、开放 5 | CONDITIONAL | 不能当作机器证明的 `Linked` |
| C6 | 第二跳提交是转发的前缀，且不超前 | ROCQ `IVNgxHap.nh_pes` | 参考双端系统 `PESSys.JSys` | 同 C4 | 第二跳的输入与输出 | `GuarE`、`CausalE` | 同 C4 | CONDITIONAL | 性质不是 SD；与 J7 NOT COMPARABLE |
| C7 | 双端执行的 SD 安全推出归属 | ROCQ `PESRel.rel_sd_attr` | PES 1.0 | `JExec` | 内部执行状态 | `Attr` | — | PROVED | 反向 UNKNOWN（PES159），记 OPEN |
| C8 | 任意长度的已认证中继链保持请求视图 | ROCQ `PSH1Chain.http_chain_integrity`，非空 `PSH1Chain.chain_nonempty` | 函数模型的中继 | 有限链 | 方法、目标、内容 | 前缀完整性 | 每跳合同、写出类闭合、后端忠实 | CONDITIONAL | 有多跳，但对象是函数，不是 `SP` |
| C9 | 符合 `Allowed` 的两个读取器共同接受时边界相同 | ROCQ `PSH1Conform.h1_intrinsic_framing` | RFC 读取器类 | 同一输入 | 请求与剩余字节 | 共同接受唯一 | 相对 `Allowed` | PROVED | `Allowed` 与 RFC 必须级条文的对应是 REVIEW |

C3 至 C6 都是单向包含，只支持安全性质从 Profile 迁移到实现侧模型。它们不给出判定对实现的完备方向（J10），不涉及活性，也不涉及响应方向。C8 覆盖任意长度的链，C4 覆盖两个有状态组件；没有结果同时覆盖两者。

## 4. MT174：SD 与独立标准

| ID | Claim | Source | Candidate | Domain | Observation | Standard | Assumptions | Status | Joint relevance |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A1 | SD 对 `DToken` 可靠且完备 | ROCQ `MTSDAssess.sd_dtoken_faithful`、`MTBridge.sd_v10_dtoken_adequate` | SD v1.0 | 任意跳 | SD 载体 | `DADefs.DToken` | — | PROVED | 目标 2 最强的结果；载体已给定 |
| A2 | SD 对 `DAuth` 可靠且完备 | ROCQ `MTSDAssess.sd_dauth_faithful` | SD v1.0 | 写方成对覆盖的跳 | SD 载体 | `DADefs.DAuth` | `PairCover` | CONDITIONAL | 域比 A1 小 |
| A3 | SD 违反恰好是三种文献读法的并 | ROCQ `MTSDAssess.sd_internal` | SD v1.0 | `WellAnchored` 的跳 | SD 载体 | `Hidden`、`Overread`、`DupRead` | 写方锚定；排中律作前提 | CONDITIONAL | 内部穷尽，不是外部完备 |
| A4 | SD 对计数完整性可靠 | ROCQ `MTSDAssess.sd_count_sound` | SD v1.0 | 缓冲式后端 | 执行记录的载体 | `CountIntegrity` | — | PROVED | 只有一个方向 |
| A5 | SD 对计数完整性完备 | ROCQ `MTSDAssess.sd_count_not_complete` | SD v1.0 | 同上 | 同上 | `CountIntegrity` | — | DISPROVED | 以它为标准时目标 2 不成立 |
| A6 | SD 对语义完整性可靠；SD 对它完备 | ROCQ `MTSDAssess.sd_sem_neither` | SD v1.0 | 同上 | 同上 | `SemanticIntegrity` | — | 两条都 DISPROVED | 以它为标准时目标 2 不成立 |
| A7 | 合同内每条可达执行都满足 `SDsafe` | ROCQ `MTSDCarrier.contract_sdsafe` | SD v1.0 | 忠实、稳定、`MsgFaithful` 的读取器 | 载体与端口观察 | `SDsafe` | 同「域」 | PROVED | 域内标准恒真，充分性在那里没有区分力（J7） |
| A8 | `DToken`、`DAuth` 的规范来源独立于 SD | REVIEW，[`mt-v8.md`](mt-v8.md) 第 3 节；源码不互相引用由 `scripts/da-indep.py` 核对（AUDIT） | — | — | 与 SD 共用载体 | — | — | OPEN | 目标 2 要求两者各自独立提出 |
| A9 | SD 刻画了现实中一切被称为走私的现象 | EXTERNAL，[`da-external-v2.md`](da-external-v2.md) | SD v1.0 | 公开文献 | — | 文献用法 | — | OPEN | 仓库不主张；数学不能证明 |

选 `DToken` 作标准时，A1 已经给出目标 2 在载体层的数学部分。仍缺三样：执行到载体的 `alpha`（J3）、标准来源的审查（A8），以及一个标准有区分力的研究域。选请求内容类标准时，A6 说明 SD v1.0 本身不够；这不是 SD 的错误，它本来就不看请求内容，但在联合命题里标准必须先选定。

## 5. MT175：ES、INV、PF 的保证与边界

| ID | Claim | Source | Candidate | Domain | Observation | Standard | Assumptions | Status | Joint relevance |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| G1 | 两条代理路径的每个可达状态满足七项端到端性质 | ROCQ `ESFinal.es_final`、`ESE2E.es350`；合同可满足 `ESE2EWitness.contracts` | ES v1.0 | HTTP/2 前端、HTTP/1.1 后端的执行模型 | 执行状态 | `ESE2E.EndToEndSafe` | `ESE2E.E2EContracts` 十六项 | CONDITIONAL | 与 Profile 3.0 之间没有投影，NOT COMPARABLE |
| G2 | 支撑 G1 的不变量在每个可达状态成立 | ROCQ `ESFinal.inv_final` | INV v1.0 | 同上 | 同上 | 各联合不变量 | 同上 | CONDITIONAL | 只有安全性，没有活性 |
| G3 | 字节级 HTTP/2 执行接到完整缓冲路径 | ROCQ `ESE2EBridge.es348` | IP、ES、SD 的衔接 | `BridgeScope`，一条前端连接 | 请求方向 | 该陈述的结论 | `BridgeScope` 与规范分帧 | CONDITIONAL | IP、SD、ES 之间的执行级衔接，不涉及 Profile 3.0 |
| G4 | 模型证书加覆盖与保持给出具体系统的安全 | ROCQ `PFUnify.unified_assurance` | 任意 | 抽象系统 | 抽象 | 任意安全性质 | 证据可靠、非空有见证、覆盖与保持 | CONDITIONAL | 一般迁移层，与 `MTJoint.impl_guarantee` 同类 |
| G5 | 十三份审计证书中有一份在五个可信维度上全部闭合 | ROCQ `AssureAudit.audit_five_values`；维度状态的登记是 AUDIT，[`pf-v8.md`](pf-v8.md) 第 10 节 | 各证书 | 各主张 | — | 五维可信基 | 登记的证据状态 | DISPROVED | 一份都没有，包括 SD 充分性的证书 |
| G6 | SD 主张的非空性有见证 | ROCQ `AssureAudit.audit_sd_nv` | SD 证书 | — | — | `NVStatus` | — | OPEN（登记为 `NVUnknown`） | 影响 J16 |

分层来看，G4 是一般迁移层，不含 HTTP；G1 至 G3 是具体协议模型上的条件性安全；G5、G6 是对证据本身的审计。ES 的结论不能算作 Profile 3.0 的充分性：两者的对象之间没有定义过投影（PES-O2）。

## 6. MT176：可判定性

| ID | Claim | Source | Candidate | Domain | Observation | Standard | Assumptions | Status | Joint relevance |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| D1 | 全 `H1` 有有效原始表示 | ROCQ `MTHttpEff.h1_no_rawrep` | `P3B` | `H1` | — | — | — | DISPROVED | 只排除以 `RawRep (H1 Q)` 为输入表示；不排除更弱的编码（下文，MT-F63） |
| D2 | `H1E` 的闭合族有可运行的原始表示 | ROCQ `MTHttpEff.h1c_rawrep` | `MTHttpEff.P3BE` | 给定的闭合族 | — | — | — | PROVED | 有输入编码，没有判定器 |
| D3 | 抽象充分、抽象值可判定、像有精确列表 ⇒ 系统级判定 | ROCQ `MTSynth.system_dec` | 任意 | 给定系统族 | 抽象值 | 任意性质 | 三项数据都给定 | CONDITIONAL | 装配判定器的一条充分路线 |
| D4 | 有限状态系统的不变量可判定 | ROCQ `MTFinite.reach_dec` | 任意 | 有状态列表的迁移系统 | 状态 | 布尔不变量 | 状态相等可判定 | CONDITIONAL | 候选子域，未接到 Profile 3.0 |
| D5 | 单条写出属于持久互操作语言可判定 | ROCQ `ILProfile.ilp_dec_ok`、`ILRepr.repr_b_spec` | RFC Profile 族 | 单条写出 | 方法、目标、内容 | `ILCore.ILp` | — | PROVED | 判定的是消息，不是系统组合 |
| D6 | 单条写出属于弱互操作语言可判定 | ROCQ `ILWeak.ilw_b_ok`、`ILDecide.ilw_dec_cert_exact` | 同上 | 单条写出 | 同上 | `ILCore.ILw` | 等待输入的可延伸性可判定 | CONDITIONAL | 同上 |
| D7 | 良构 HTTP/1.1 跳上 `HopSI` 二选一 | ROCQ `DALogic.h1_si_dec` | SD v1.0 | 良构单跳 | SD 载体 | `HopSI` | `DWF` | CONDITIONAL | 判定一个观察，不是系统的全部观察 |
| D8 | 有正确 Rocq 判定器 ⇒ 模型内有程序 | ROCQ `MTAdmit.correct_not_computable`、`MTAdmit.diag_has_decider` | 对角实例 | 自然数 | — | 对角谓词 | — | DISPROVED | 两层判定要分别证明；只相对参考模型 |
| D9 | Profile 3.0 加 SD v1.0 在一个非空组合域上有统一判定器 | — | 固定候选 | 未固定 | 未固定 | `SDsafe` | — | OPEN | 目标 3 本身 |

四层分开看（「—」表示没有对应结果）：

| 对象 | 输入表示 | 逻辑上二选一 | Rocq 判定函数 | 计算模型内的程序 |
| --- | --- | --- | --- | --- |
| 合成系统（`MTToy.toy_decidable`、`MTSynth.all_even_runs`） | 有 | 有 | 有 | — |
| 对角实例 | 有 | 有 | 有（`MTAdmit.diag_has_decider`） | 已证 `modnM` 内没有 |
| 持久语言，单条写出 | 有 | 有 | 有（D5） | — |
| 弱语言，单条写出 | 有 | 有条件 | 有条件（D6） | — |
| 良构单跳的 `HopSI` | 区间足迹 | 有（D7） | 未在此登记 | — |
| `H1E` 闭合族上的安全问题 | 有（D2） | OPEN | OPEN | OPEN |
| 全 `H1` | 完整对象编码与等价类编码已证没有（D1）；性质相关编码 OPEN | OPEN | 前两种编码下不适用；其余 OPEN | 同左 |
| Profile 3.0 加 SD v1.0 的组合 | OPEN | OPEN | OPEN（D9） | OPEN |

**D1 的范围（MT-F63）。** 三种编码要分开：

| 编码 | 要求 | 全 `H1` 上的状态 |
| --- | --- | --- |
| 完整对象编码 | 代码触到每个合法组合，包括上下文（`MTEffective.RawRep`） | 已证没有：`MTHttpEff.h1_no_rawrep`。障碍来自前端上下文含有任意布尔函数 |
| 等价类编码 | 代码触到组件的每个上下文等价类 | 已证没有：`MTHttpEff.h1_no_class_code`（以 `list nat` 为代码） |
| 性质相关编码 | 代码只区分指定性质需要的信息 | OPEN，没有研究 |

D1 对 `MTEval.JointModel` 没有直接约束：`JointModel` 编码的是 Profile 组合 `Sys`，不是实现组合。`MTEval.joint_model_without_impl_code` 给出一个合成实例（计算模型是参考模型 `modM`，程序只做整除检查，不是标准计算模型）：上下文良构，任何代码都不能触到全部实现，候选仍满足 `JointModel`，而且判定对每个实现都是双向正确的。所以完整对象没有有效表示，推不出每个性质都不可判定。

仓库没有标准计算模型下的不可判定性结论，D1、D8 都不能这样引用（[`mt-v14.md`](mt-v14.md) 第 6 节）。`MTEval.JointModel` 以编码为参数，只要求每个系统有代码（`MTAdmit.DomCovers`），没有求代码的有效数据，也没有从实现组合到代码的转换，所以即使成立也不是端到端的算法保证。

## 7. MT177：EV 与 EVAL 的历史评价

本节只引用冻结数据与已发布报告，没有重新评分。分母都是 46 个主现象。

| ID | Claim | Source | Candidate | Domain | Observation | Standard | Assumptions | Status | Joint relevance |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| H1 | 34 至 36 个现象可归入已有类别 | EMPIRICAL，[`eval-v2b.md`](eval-v2b.md) | 登记的定理与类别 | EVAL 基准 | 协议 v4 的 category | 协议判据 | 评价者不独立 | PARTIAL | 分类不是解释 |
| H2 | 14 个现象有形式描述（独立维度） | EMPIRICAL，同上 | 登记的 62 条定理 | 同上 | description | 同上 | 同上 | PARTIAL | 描述不是推导 |
| H3 | 3 个现象达到三项表示判据，协议区间 3 至 5 | EMPIRICAL，[`eval-v3.md`](eval-v3.md) | Profile 3.0 的已有项 | 同上 | component、composition、observation | 同上 | 3 个都用到为来源加入的定义 | PARTIAL | 都是局部或角色表示，不是完整现象 |
| H4 | 组件 8 至 10，组合 13，观察 31 | EMPIRICAL，同上 | 同上 | 同上 | 三项分别判定 | 同上 | 观察中 9 个只凭说明 | PARTIAL | 三项能否由同一见证同时满足未检查（J15） |
| H5 | 某个基准现象已证不可由 Profile 3.0 表示 | EMPIRICAL，同上 | Profile 3.0 | 同上 | 同上 | `proven_inexpressible` | — | OPEN（0 个登记） | 「未找到表示」不是否定证明 |
| H6 | 登记的定理严格蕴含某现象的历史主张 | EMPIRICAL + REVIEW，[`eval-v2b.md`](eval-v2b.md) | 登记的定理 | 238 个主张级三元组 | 主张对应 | 协议 v4 S1 至 S8 | — | PARTIAL：严格 0，主张级条件蕴含 13（主分母现象 11，对照 2） | 描述与推导之间有明显差距 |
| H7 | 独立推导与 SD 判定一致性 | — | 固定候选 | 同上 | 更高等级 | 协议 v4 | — | 待评价 | 没有它就没有强解释的分子 |
| H8 | 强解释覆盖率不低于 τ | — | 固定候选 | 案例集与 τ 未为联合命题固定 | `Strong` | 独立结论 | 需要 `Holds`、`read` | OPEN | 目标 4 本身 |
| H9 | fv-http 能部分解释历史现象 | REVIEW（自评），[`ev-v6.md`](ev-v6.md) FQ1 | 当时的 fv-http | 小样本 | EV 协议 | 自评规则 | 不是独立评价 | PARTIAL | 背景证据，与 EVAL 的分数不合并 |

**能支持的结论。**

- 冻结候选已登记的资产对历史材料的表示有限。
- 分类与描述的达到程度明显不同；描述、推导与强解释是不同命题，前者达到不推出后者。
- 现有历史评价没有验证联合命题。

**不能推出的结论。**

- 5/46 是 Profile 3.0 的理论上限。
- 未达到的现象都是 Profile 的缺陷。26 个是本轮没有找到已有表示，15 个在明文声明的建模范围之外，2 个证据不足。
- SD v1.0 不能解释其余现象。这一维度还没有评价。
- 换一个新 Profile 就能解决这些问题。

EVAL 的等级也不能代入 `MTJoint.Strong`：EVAL 评价的是有没有合适的表示与定理，`Strong` 要求遍历符合事实的全部合法解释。两者的对应没有定义，记 NOT COMPARABLE。

## 8. MT178：IV 的实现级结果

| ID | Claim | Source | Candidate | Domain | Observation | Standard | Assumptions | Status | Joint relevance |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| I1 | 实现侧模型的组合满足第二跳性质，前提可同时满足 | ROCQ `IVNgxHap.nh_pes`、`IVNgxHap.nh_pes_witness` | 参考双端系统 | `Env` 与 `IGave` | 第二跳输入输出 | `GuarE`、`CausalE` | nginx 局部合同、配置 | CONDITIONAL | 模型层；结论是 PES 性质，不是 `SDsafe` |
| I2 | nginx 的保持连接决策与模型一致 | ROCQ `KeepLink.keepalive_close`、`KeepLink.close_contract`；字段传递 AUDIT（N8k2、N8k3） | `CloseR` 合同 | `ngx_http_handler` 的 Clight 执行 | 关闭标志 | 局部合同 | CompCert 的 Clight 语义与源码切取 | CONDITIONAL | 消去一条局部合同，不是整个组件的 `Linked` |
| I3 | nginx、HAProxy 的 C 程序符合各自的实现侧模型 | AUDIT + ROCQ + EMPIRICAL，[`pc-statements.md`](pc-statements.md) | `IStep`、`IStepH` | 登记的配置与输入域 | 有限迹 | 证据表各行 | 审查行与前提行；开放行 N13、N8n、H12、H8g、H8h1 | OPEN | 从 C5 到机器证明的 `Linked` 所缺的一层 |
| I4 | 部署的二进制符合 C 源码语义 | — | — | — | — | — | 编译器、系统、构建 | OPEN | 仓库中没有证明 |

从 C 程序到联合命题里的 `Linked`，依次还差：

1. C 源码到实现侧模型的机器证明（I3）。
2. 从「存在一个 Profile 组合包含它」（C4 的关系形式）到固定的映射 `rep`（J4）。
3. 把顺序观察或端口观察换成联合命题的 `alpha`（J3）。
4. 实现组合属于判定域 `dom`（J8）。

IV 对若干函数已有源码级证明，但没有一个组件完成了整体符合性，所以 IV 符合性在联合命题里记 OPEN。

## 9. MT179：联合命题的证明义务总表

最终命题应把下列对象分开写明，不能合并成一个「存在 Profile」：

- $W$：研究域中的合法执行。
- $C_{\mathrm{adm}}$：准入的候选类，在看到案例之前固定。
- $\mathcal D$：判定域，连同它的编码。
- $\mathcal Q$ 与 $Q_s\in\mathcal Q$：性质族与走私标准。
- $\mathcal H$、$\tau$：固定的历史案例集与阈值。

```math
\exists\,c\in C_{\mathrm{adm}},\quad
\mathrm{Linked}(c)\land\mathrm{Expressive}_{\mathcal Q,W}(c)\land\mathrm{Adequate}_{Q_s,W}(c)
\land\mathrm{Decides}_{\mathcal D}(c)\land\mathrm{Explanatory}_{\mathcal H,\tau}(c)
```

对应的 Rocq 形式是 `MTAdmit.ResearchGoal`，其中 $W$、$\mathcal Q$、$\mathcal H$、$\tau$ 与必覆盖组合在 `MTJoint.Context` 中， $C_{\mathrm{adm}}$ 是参数， $\mathcal D$ 目前属于候选（`dom`）。固定候选的版本是 `MTJoint.Joint`。

五个类别可以多重标注（MT-F64）：

| 类别 | 含义 |
| --- | --- |
| CORE | 当前联合命题直接要求 |
| WELL-POSEDNESS | 防止真空成立与循环论证 |
| TRANSFER | 把抽象保证迁移到实现 |
| STRENGTHENING | 比联合命题更强的保证 |
| EVIDENCE | 外部有效性与经验评价 |

| 编号 | 义务 | 状态 | 已有依据 | 还缺什么 | 类别 |
| --- | --- | --- | --- | --- | --- |
| J1 | 固定 $W$、 $\mathcal Q$、 $Q_s$、 $\mathcal H$、 $\tau$ | OPEN | EVAL 基准已冻结；`DToken` 可选 | 一份冻结的 `Context`；阈值 | WELL-POSEDNESS、CORE |
| J2 | 固定 $C_{\mathrm{adm}}$ | OPEN | `MTAdmit.AdmMath`；`MTEval.admission_changes_joint` 说明它影响结论 | 构造依赖的审查规则 | WELL-POSEDNESS |
| J3 | 一个 `alpha` 同时服务表达、充分与连接 | OPEN；两种现成选择各有否定结果（X5、X6），合同内 CONDITIONAL（X7） | X4 至 X7 | 由 Profile 语义产生、在有区分力的域上足够的 `alpha` | CORE |
| J4 | 任意元数的 `Sys`、`sem` 与函数 `rep` | PARTIAL | C1、C2、C4 | 一般拓扑；每个实现所选的 Profile | CORE（所需元数内）；任意元数与拓扑为 STRENGTHENING |
| J5 | `Linked` | CONDITIONAL（两组件实现侧模型的关系版）；C 程序 OPEN | C3 至 C5、I3 | J3、J4 与源码到模型的证明 | CORE、TRANSFER |
| J6 | `Expressive`，对指定的 $\mathcal Q$ | OPEN | X4（单项） | J1、J3 | CORE |
| J7 | `Adequate` | 载体层对 `DToken` PROVED；执行层 OPEN | A1、A2、A7 | J3；标准有区分力的域 | CORE |
| J8 | 非空的 `dom`、编码、必覆盖组合 | OPEN | D2 给出一个输入编码 | 与 Profile 3.0 组合的对应 | CORE、WELL-POSEDNESS |
| J9 | 正确的 `dec` | OPEN | D3、D4 给出充分路线 | 固定候选上的数据或否定证明 | CORE |
| J9a | 模型内的程序与有效转换 | OPEN | `MTEval.JointModel` 给出规约的一部分 | 求代码的数据、实现到代码的转换 | STRENGTHENING（相对 `Joint`）；`JointModel` 的 CORE |
| J10 | 判定对实现完备：`Preserving` 或精确覆盖 | OPEN；`Joint` 推不出它，已证（`MTEval.joint_not_preserving`） | X2、X3 只在后端子域有双向结果 | C3、C4 的反向包含 | STRENGTHENING、TRANSFER |
| J11 | 事实语义 `Holds` 与读取 `read` | OPEN | `MTAdmit.ReadDerived` 给出接口 | 对象本身，且先于案例答案固定 | CORE、WELL-POSEDNESS |
| J12 | `Explanatory` | OPEN | H1 至 H6 都不能代替它 | J3、J11，逐案例的 `Strong` | CORE |
| J13 | 标准来源的独立性、事实记录的忠实性 | OPEN | A8 | 独立审查 | EVIDENCE、WELL-POSEDNESS |
| J14 | C 到模型、二进制到 C | OPEN | I2、I3 | 见第 8 节 | TRANSFER、EVIDENCE |
| J15 | EVAL 的组件、组合、观察三项由同一个见证同时满足 | OPEN | H4：三项分别判定 | 对同一现象给出一组共同见证 | EVIDENCE |
| J16 | `WellPosed`：必覆盖组合有执行，案例集非空 | PARTIAL | `PCNgxHapStageRun.nh_stage_witness` 给出一条联合执行 | 随 J1 固定后重述 | WELL-POSEDNESS |

**不能相互代替的组合。** X4 加 A1 不推出 J6 与 J7：两者的 `alpha` 不同（端口观察与 SD 载体）。C4 加 A1 不推出实现的 SD 安全：C4 的观察不是 SD 载体。D5 加 A1 不推出 J9：判定对象不同。H3 不推出 J6，也不推出 J12。一般原因是分别满足推不出联合满足（`MTJoint.separate_not_joint`）。

**逻辑依赖。** 陈述 J5、J6、J7 需要 `alpha`（J3）与上下文（J1）；J5 还需要 J4 的 `Sys`、`sem`、`rep`。判定一项（J8、J9、J9a）读 `Sys`、`sem`、`rep`、`sd`，不读 `alpha`（`MTEval.dep_decides_dom_alpha`）。解释一项（J12）读 `read` 与 `sd`，也不直接读 `alpha`（`MTEval.dep_explanatory_alpha`）；只有要求读取由事实派生时，J11 才经 `alpha` 与 J3 相关。

**项目顺序是另一回事（MT-F64）。** J1 至 J4 没有完成时，判定、解释与实现验证都可以独立推进并产生有效成果。限制只有一条：在证明它们与同一个候选对应之前，不能计入联合命题。任意元数、双向判定、二进制验证与 EVAL 共同见证都不是受限判定域上联合命题的必要条件。

**装配状态（MT-F65）。** 与 PROVED、DISPROVED、OPEN 正交：INSTANTIATED（对象已给出）、PARTIALLY_INSTANTIATED（部分字段或部分域给出）、NOT_INSTANTIATED（没有对象）。

| 问题 | 状态 |
| --- | --- |
| 一般联合命题能否形式化 | 已有定义（`MTJoint.Joint`、`MTAdmit.ResearchGoal`） |
| 不受约束的候选类能否有平凡解 | CONDITIONAL：在 `MTJoint.trivial_joint` 的前提下有 |
| 固定候选是否已装配为 `Candidate` | PARTIALLY_INSTANTIATED；逐字段见 [`mt-final.md`](mt-final.md) 第 8 节 |
| 固定候选是否满足联合命题 | OPEN |

第三项没有完成，所以「Profile 3.0 加 SD v1.0 满足 `Joint`」目前还不是一条写得出来的 Rocq 陈述；第四项的 OPEN 指它的数学内容没有答案。

## 10. MT180：四个问题的回答与冻结

| 研究目标 | 当前最强的可引用结论 | 对固定候选的联合地位 |
| --- | --- | --- |
| 安全表达能力 | 缓冲式后端、固定读取器时，端口观察表达提交类性质（X4） | OPEN |
| 可靠性与完备性 | SD v1.0 在任意跳上与 `DToken` 等价（A1） | 载体层 PROVED，执行层 OPEN |
| 保证与可判定范围 | 有判定数据的一般充分条件（D3）；单条写出的判定（D5） | OPEN |
| 历史解释能力 | 3 个现象有局部表示，0 个有严格蕴含（H3、H6） | OPEN，强解释覆盖率从未计算 |

**联合命题：OPEN。** MT 可以在这一状态下闭合：它的产出是命题的精确形式、每项义务的状态与已排除的推理路线，不要求命题已解决。

**关于更换 Profile。** 本文不作决定，只把已有障碍按来源分类：

| 障碍 | 换 Profile 能否解决 |
| --- | --- |
| J1、J2、J11、J13：选择、事实语义与来源审查 | 不能，它们不属于 Profile |
| J5、J14 的源码到模型部分 | 不能，换后还要重做 |
| J8、J9：判定域与判定器 | 不确定；先在 Profile 3.0 的有效子域上尝试的代价更小 |
| J3、J4：公共 `alpha`、一般拓扑 | 不确定；没有证明 Profile 3.0 做不到，也没有证明扩展它就够 |
| EVAL 中 15 个超出声明范围的现象 | 若把它们纳入 $W$，需要扩展语义范围；能否由 Profile 3.0 的扩展完成没有研究 |

当前没有建立 Profile v3 在目标研究域上的一般不可能性结论。是否采用其他候选，还可以依据独立、预先规定的理论与经验评价标准决定（MT-F66 更正；原文把不可能性证明列为必要条件，过严）。可用的依据包括：

- 维护成本、定义的复杂程度与可理解性。
- 与独立标准的语义一致性。
- 证明义务是否可管理。
- 相同评价协议下可复现的比较结果，以及外部有效性。

Profile v3 继续作为冻结基线；其他候选可以在同一评价标准下独立比较。

**冻结。** 本文的基线、各节主张表的状态与 J1 至 J16 的状态即 MT-V-C 的最终基线。后续结果改变某一行时，在新的综合轮次中登记，不改写本文（复审更正 MT-F63 至 MT-F66 除外）。

## 11. MT-F59 至 MT-F62 的更正

| 编号 | 更正 | 位置 |
| --- | --- | --- |
| MT-F59 | 精确表达与性质表达分开；`h1_not_expressive` 不再读作研究目标第 1 项的失败 | [`mt-v17.md`](mt-v17.md) 第 7、8、10 节，本文第 2 节 |
| MT-F60 | 「归因可以判定」改为「在明确前提下可以建立归因」；六个蕴含方向逐条登记，补上 `MTEval.settled_not_strong`、`MTEval.strongE_not_strong`、`MTEval.strongE_not_settled` | [`mt-v17.md`](mt-v17.md) 第 0、3、5 节 |
| MT-F61 | 撤回「不蕴含任何目标」「查表候选被挡住」；撤回「排除复制候选等于限制抽象保留的信息」 | [`mt-v16.md`](mt-v16.md) 第 0、8、9、10 节 |
| MT-F62 | `impl_exact`、`preserving_exact_verdict` 改为 CONDITIONAL，`MTEval.joint_not_preserving` 说明所缺前提不由 `Joint` 得到；`DomCovers` 与有效编码分开；补上 `MTEval.dep_decides_dom_alpha`、`MTEval.dep_explanatory_alpha`；Soundness 注明前提 | [`mt-v17.md`](mt-v17.md) 第 2、6、7、10 节 |

下面四项是对本文初版的更正：

| 编号 | 更正 | 位置 |
| --- | --- | --- |
| MT-F63 | 有效表示的否定结果只针对 `RawRep` 与等价类编码；新增 `MTEval.joint_model_without_impl_code` | 第 6 节 |
| MT-F64 | J1 至 J16 标注五个类别；逻辑依赖与项目顺序分开 | 第 9 节 |
| MT-F65 | 装配状态与逻辑状态分开 | 第 0、9 节 |
| MT-F66 | 更换 Profile 不以不可能性证明为必要条件 | 第 10 节 |

## 12. 八维评价

| 维度 | 结论 | 状态（证据） |
| --- | --- | --- |
| Expressiveness | 精确表达分域已定；性质表达只有后端单项结果 | OPEN（固定候选） |
| Adequacy | 载体层对 `DToken` 等价；其他标准各有不同结果 | PROVED（载体层，ROCQ）；执行层 OPEN |
| Soundness | 判定为真 ⇒ 实现安全。前提：连接、充分、判定正确、组合必覆盖 | CONDITIONAL（ROCQ） |
| Completeness | 判定对实现完备另需 `Preserving`，不由联合命题给出 | CONDITIONAL（ROCQ） |
| Effectiveness | 有效表示只在 `H1E` 上；端到端转换没有 | PARTIAL（ROCQ） |
| Decidability | 固定候选的组合域没有判定器，也没有不可判定证明 | OPEN |
| External Validity | 标准来源、事实记录、源码对应都依赖人工审查 | OPEN（AUDIT、REVIEW、EXTERNAL） |
| Limitations | 只综合第 1 节的版本；EVAL 与 EV 都不是独立评价；综合由同一代理完成 | — |
