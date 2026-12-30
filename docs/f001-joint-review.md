# P3-F05：F001 联合审查归档

本文汇总两份独立的 F001 审查，并记录用户在交叉评审中给出的联合评价：

- P3 部分：[`p3-f001-review.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/p3-f001-review.md)（P3-R01–R07），组合理论审计 [`p3-composition-audit.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/p3-composition-audit.md)（P3-F04），PR #428。
- PES 部分：[`docs/pes-f001-review.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/pes-f001-review.md)（PES-R01–R07，PES-F04），PR #429。

两份原报告保留各自的独立评价，本文不改写它们。本文只做三件事：按主张的抽象层次把评价拆成独立条目；解释两份报告结论不同的原因；登记后续义务与归属。

## 一、固定基线

| 项目 | 值 |
| --- | --- |
| 反馈基线 | `fv-http@6a12ac2` |
| P3 报告的当前版本 | `b18ca27`（main，含 P3-III-A），报告本身合入为 `3be862f` |
| PES 报告的当前版本 | PR #429 的头提交 `ddec472`（含 PES-III-A、PES-F04） |
| 联合审查时的 main | `22b674b` |
| F001 原文 | 两份报告都没有取得。四个事项只按标题审查 |

**材料限制。** 本文评价的是四项反馈所涉及的**理论充分性**。F001 中具体的实验行为是否被现有模型覆盖，所有条目一律是 `UNKNOWN`（见第三节末的 `F001-X`）。本文不补全任何 F001 事实。

## 二、两份报告的结论与联合评价

| 事项 | P3 报告（当前） | PES 报告（当前） | 联合评价 |
| --- | --- | --- | --- |
| G1 解析行为表达范围 | CONDITIONAL | CONDITIONAL | **CONDITIONAL** |
| G2 ES 策略与外部观察 | OUT_OF_SCOPE | CONDITIONAL | **CONDITIONAL + EVIDENCE_GAP** |
| G3 协议转换与具体版本 | OUT_OF_SCOPE | EVIDENCE_GAP | **EVIDENCE_GAP** |
| G4 组件模型与完整代理 | EVIDENCE_GAP | CONDITIONAL | **CONDITIONAL + EVIDENCE_GAP** |

两份报告的基线评价：P3 为 G1 CONDITIONAL、G2 与 G3 OUT_OF_SCOPE、G4 OUT_OF_SCOPE；PES 为 G1 CONDITIONAL、G2 CONDITIONAL、G3 EVIDENCE_GAP、G4 CONDITIONAL。

### 结论不同的原因

差异不是对同一命题的矛盾判断，而是两份报告评价的主张所在的层次不同（层次记号见 [`p3-f001-review.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/p3-f001-review.md) R07：A1 可表达性、A2 契约成立、A3 实现精化、A4 Profile 与执行对应、A5 执行上的安全性质、A6 版本与部署证据）。

| 事项 | P3 评价的主张 | PES 评价的主张 | 为什么不矛盾 |
| --- | --- | --- | --- |
| G2 | P3 自身是否声明了「Profile 观察与 ES 外部观察一致」（A4）。P3 没有建模 ES 策略，所以不在 P3 的声明范围内 | ES 的安全结论是否以显式的策略假设为前提（A4、A5），以及真实系统是否遵循策略（A6） | OUT_OF_SCOPE 说的是「P3 不作此声明」，不是「此声明不成立」。PES 评价的是 ES 层本身，它有定理支持（条件成立），实现侧缺证据 |
| G3 | P3 是否对协议转换实现作出声明（A6）。P3 只在接口层能表达转换器，没有 HTTP 实例 | ES 的翻译与编解码合同是否对应到某个具体版本（A3、A6） | 两者的实际判断一致：模型内的转换定理不能确立具体版本符合模型。P3 从「无声明」的角度记为 OUT_OF_SCOPE，PES 从「有声明、缺证据」的角度记为 EVIDENCE_GAP |
| G4 | 完整代理实现是否满足组件组合给出的 Profile（A3）。没有实现精化证据，当前记为 EVIDENCE_GAP（基线 OUT_OF_SCOPE，因为当时 P3 还没有组合定理） | 模型内组件组合到系统的安全结论（A4、A5）。`pes48`、`es_final` 在合同下成立 | 一个评价实现层（A3），一个评价模型层（A4、A5）。两者同时成立 |

按用户的决定，双重评价拆成独立条目登记（第三节），继续只用六种状态。

## 三、联合评价条目

字段与两份原报告一致。`current_commit` 统一为联合审查时的 main `22b674b`，加上 PR #429 的 `ddec472`。

```yaml
id: F001-G1
claim: 现有解析行为抽象（Profile v1/v2 与 P3）能表达需要研究的单跳 HTTP/1.1 请求接收方读取行为，包括依赖连接历史的行为；在声明的组合条件下据此推出 SD 边界安全
claim_level: A1、A2、A4、A5
baseline_commit: 6a12ac2
current_commit: 22b674b + ddec472
definitions:
  - P3Core.SP, P3Embed.HP3, P3Embed.of_parser, P3Embed.iota1, P3Embed.iota2, P3Inc.IObs
  - P3Contract.SImplContract, P3PContract.SImplPContract
  - PESH1.PContract, PESH1.CompatB, PESState.SContract, PESJoint.WSContract
theorems:
  - P3Embed.of_parser_obs, P3Embed.p3_strict, P3Core.first_obs_collapse
  - P3RefineH.obsLe_reader, P3Contract.sle_tle, P3Contract.scontract_inc
  - P3Stable.fstable_inc_iff, P3PContract.spcontract_inc
  - PESH1.pes09_h1, PESState.pes28, PESInc.pes39, PESJoint.pes48
proved_conclusions:
  - v1、v2 保守嵌入 P3；P3 在连接观察域上严格更强，在单次读取域上不更强
  - 有状态读取器可以参与安全证明（pes28、pes39、pes48）
  - 完整行为精化与前缀行为精化分别建立，互不蕴含
required_assumptions:
  - 观察域：单跳 HTTP/1.1 请求接收方的连接观察或增量观察
  - 严格性只在连接观察域上；obsLe_reader、sle_tle 需要两个读取器都有进展
  - 增量提升需要活状态 FStable（完整）或 PFStable（前缀）
  - SD 结论需要 CompatB 与单连接
undischarged_obligations:
  - 一个行为能被 SP 表达，与它能满足现有实现契约，是两回事：契约的覆盖范围（P3-III-B）
  - P3-O3（写出方、编解码器、响应方向的 HTTP 实例）；P3-O11（FStable 的必要性）
  - PES-O4、PES-O11、PES-O13、PES-O16
evidence_source: Rocq 定理；见证为合成模型
evidence_level: E1 / SD-L L6 形态；无实现精化
baseline_verdict: CONDITIONAL
current_verdict: CONDITIONAL
affects_frozen_theory: false
recommended_action: P3 抽象框架暂不重新设计；继续研究契约的覆盖范围；需要连接历史的行为用 P3 对象表述，不回改 v1、v2
```

```yaml
id: F001-G2-M
claim: ES 的安全结论以显式的保守执行策略为前提，在策略与合同内成立
claim_level: A4、A5
baseline_commit: 6a12ac2
current_commit: 22b674b + ddec472
definitions: ESE2E.E2EContracts, ESFinal.es_final, CompTrace.Step, PESJoint.JStep
theorems:
  - ESFinal.es_final
  - ESStreamLifeH2.no_withhold_commit, ESStreamLifeH2.no_close_misattribution（策略各部分的必要性见证）
  - PESState.pes28, PESJoint.pes48
proved_conclusions:
  - E2EContracts 下 ES350 两条路径的可达状态满足 EndToEndSafe
  - 扣留与关闭各自必要
  - 单跳 PES 定理只依赖「中止即关闭」这一条执行规则
required_assumptions: 保守策略是执行模型的一部分；c_lim 约束策略参数
undischarged_obligations:
  - 一般性的外部观察对应：ES 内部事件到客户端、后端可见行为的投影（PES-O2，PES-III-B 的 PES51–PES56）
  - P3 不建模 ES 策略；P3 增量语义与 lstep 的结束语义只在读取器等待时一致（P3LifeBridge.life_eof_early）
evidence_source: Rocq 定理与必要性见证
evidence_level: 模型层定理
baseline_verdict: CONDITIONAL
current_verdict: CONDITIONAL
affects_frozen_theory: false
recommended_action: 不重新打开 ES；观察对应与合同适用性交给 PES-III-B
```

```yaml
id: F001-G2-E
claim: 具体代理实现遵循与 ES 等价的执行策略，其外部观察与 ES 模型对应
claim_level: A6
baseline_commit: 6a12ac2
current_commit: 22b674b + ddec472
definitions: 无（实现侧）
theorems: 无
proved_conclusions: 无
required_assumptions: —
undischarged_obligations:
  - 任何具体实现满足策略的证据（实现精化或观测记录，含版本与配置）
evidence_source: 无
evidence_level: 无
baseline_verdict: EVIDENCE_GAP
current_verdict: EVIDENCE_GAP
affects_frozen_theory: false
recommended_action: 若有材料表明某实现不采用这种策略，记为该实现的 EVIDENCE_GAP 或 OUT_OF_SCOPE，不作为 ES 的定义错误
```

```yaml
id: F001-G3
claim: 协议转换模型（HTTP/2 → HTTP/1.1 翻译、编解码、增量验证）与具体实现版本相对应
claim_level: A3、A6
baseline_commit: 6a12ac2
current_commit: 22b674b + ddec472
definitions: ESE2E.E2EContracts（c_sy_init、c_sy_step、c_mono、c_prefix、c_fin、c_iv、c_hv）；P3Core.SP（接口层）；P3Core.table
theorems:
  - ESStream.hdet_contract, ESStreamH2.base_not_prefixc, ESXSyncWitness.hsy_step
  - P3Core.table_strict
proved_conclusions:
  - 模型内翻译与编解码合同有一般定理或参考实例；按数据计算长度的翻译不满足前缀合同
  - 一项动态表编码器在外部输入观察域上不是无状态的
required_assumptions: 合同记录中的 7 项翻译与编解码合同
undischarged_obligations:
  - 版本化的实现契约及证据管理（P3-III-B 的 P352、P353、P360）
  - 翻译器、编解码器的 Profile 对象（P3-III-C；PES-O4）
evidence_source: Rocq 定理与实例
evidence_level: 模型层；无实现精化，无版本记录
baseline_verdict: EVIDENCE_GAP
current_verdict: EVIDENCE_GAP
affects_frozen_theory: false
recommended_action: 建立版本化的实现契约与证据管理机制，并与后续翻译器 Profile 衔接；入口文档不把翻译模型的结论说成某个实现的性质
```

```yaml
id: F001-G4-M
claim: 在模型内，组件结论在明确的组合条件下可以组合为更大系统的结论
claim_level: A4、A5（P3 组合为 A1、A2）
baseline_commit: 6a12ac2
current_commit: 22b674b + ddec472
definitions: P3Compose.seq, P3Compose.SObsLe, P3Compose.StepSim, PESJoint.JExec, ESE2E.E2EContracts
theorems:
  - P3Compose.seq_sobs, P3Compose.seq_mono_by, P3Compose.stepsim_seq
  - P3Compose.shared_breaks, P3Compose.resp_needed, P3Compose.fwdsim_product, P3Audit.sobsle_not_stepsim
  - PESJoint.pes48, PESJointInstance.pesf04, ESFinal.es_final, ESPool.es_pool_sd
proved_conclusions:
  - P3：同步、单向、状态封装的串行组合下，轨迹包含、轨迹等价与步调模拟可组合；按关系放宽的包含需要接口条件
  - PES：单连接请求方向上，两端都有状态的写出方与读取方组合满足 SD 安全
  - ES：16 项合同下整条路径安全；连接池上逐连接 SmugglingFree
required_assumptions: 状态封装与接口条件（P3）；CompatB 与单连接（PES）；E2EContracts（ES）
undischarged_obligations:
  - 系统分解合同、接口关系、状态对应与系统级精化（P3-III-B 的 P355–P357）
  - 多连接推广（PES-O1）；写出方输入来源（PES-O9）
  - 逐连接安全不推出全局来源（ESResWitness.w_sd_not_prov，已有反例，不是待证义务）
evidence_source: Rocq 定理与反例
evidence_level: 模型层组合定理
baseline_verdict: CONDITIONAL
current_verdict: CONDITIONAL
affects_frozen_theory: false
recommended_action: 下一阶段优先加强组件到系统的理论联系（P3-III-B、PES-III-B）
```

```yaml
id: F001-G4-E
claim: 完整代理实现精化到组件组合给出的模型
claim_level: A3
baseline_commit: 6a12ac2
current_commit: 22b674b + ddec472
definitions: 无（实现侧）
theorems: 无
proved_conclusions: 无
required_assumptions: —
undischarged_obligations:
  - 实现的组件划分与模型分解一致的证据；每个组件满足其契约的证据
evidence_source: 无
evidence_level: 无
baseline_verdict: OUT_OF_SCOPE
current_verdict: EVIDENCE_GAP
affects_frozen_theory: false
recommended_action: 不把单跳、两组件或串行组合的结论表述为完整代理的性质；系统分解合同只作为前提，不把系统精化结论写进合同
```

`baseline_verdict` 为 OUT_OF_SCOPE 是因为基线时 P3 还没有组合定理，也就没有可供实现满足的系统模型。

```yaml
id: F001-X
claim: F001 中报告的具体实验行为被现有模型覆盖
claim_level: A6
baseline_commit: 6a12ac2
current_commit: 22b674b + ddec472
definitions: —
theorems: —
proved_conclusions: —
required_assumptions: —
undischarged_obligations: 取得 F001 原文后，逐项归类到上面的条目
evidence_source: 无（两份报告都没有取得原文）
evidence_level: 无
baseline_verdict: UNKNOWN
current_verdict: UNKNOWN
affects_frozen_theory: false
recommended_action: 不推断 F001 的实验事实
```

## 四、已证明、条件成立、已否定与未证明

| 分类 | 命题 | 依据 |
| --- | --- | --- |
| 已证明（无额外前提） | 完整输入观察总是增量观察 | `P3Inc.inc_complete` |
| 已证明 | 串行组合的观察恰是组件观察的关系复合（状态封装由 `seq` 的定义保证） | `P3Compose.seq_sobs` |
| 条件成立 | 增量观察等于完整观察 | 活状态 `FStable`：`P3Stable.fstable_inc_iff` |
| 条件成立 | 有状态契约推出每种分段上的增量精化 | `P3Contract.scontract_inc` |
| 条件成立 | 按关系放宽的轨迹包含在组合下保持 | `Resp` 与传递性：`P3Compose.seq_mono_by` |
| 条件成立 | 两端有状态组件的单连接 SD 安全 | `WSContract`、`SContract`、`CompatB b (WOut W)`：`PESJoint.pes48` |
| 条件成立 | 特定范围内 ES 与 SD 的衔接 | `BridgeScope` 等前提：`ESE2EBridge.es348` |
| 已否定（有反例） | 共享状态下组合观察等于组件观察的复合 | `P3Compose.shared_breaks` |
| 已否定 | 去掉接口条件后放宽包含仍可组合 | `P3Compose.resp_needed` |
| 已否定 | 停顿模拟在乘积关系下组合 | `P3Compose.fwdsim_product` |
| 已否定 | 轨迹包含推出某个步调模拟 | `P3Audit.sobsle_not_stepsim` |
| 已否定 | `SImplContract` 推出增量前缀精化 | `P3PContract.scontract_not_prefix` |
| 已否定 | 逐连接 SD 安全推出全局来源 | `ESResWitness.w_sd_not_prov` |
| 已否定 | 边界安全推出完整内容忠实性 | `ILSD.integrity_boundary` |
| 未证明（OPEN） | 一般 `EndToEndSafe` 推出 SD 边界安全 | 没有统一投影（PES-O2）。观察对象不同只说明需要额外的对应关系，不构成不蕴含的证明 |
| 未证明 | 任意关系下 `StepSim` 的组合；去掉传递性的放宽包含组合 | [`p3-composition-audit.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/p3-composition-audit.md) F04a |
| 未证明 | 一般有状态对象上 `FStable` 的必要性 | P3-O11 |

**两处表述的收紧**（PES-F05、PES-F06，由 PES 线程在原报告中修正；本文按修正后的含义引用）：

- `PESJoint.pes46` 是 `CompatB b WOut <-> exists Lw, WSContract Lw /\ CompatB b Lw`。它说的是：实际写出语言相容，等价于存在一个相容的写出语言上界。单独的 `WSContract` 不推出 `CompatB`。
- 「`EndToEndSafe` 不推出 SD 边界安全」应读作「尚未建立」，不是「已证明不蕴含」。上表把它归为 OPEN。

## 五、实现证据缺口

| 缺口 | 层次 | 现状 | 归属 |
| --- | --- | --- | --- |
| 任何实现满足 P3 契约（`SImplContract`、`SImplPContract`、`FStable`） | A3 | 无 | P3-III-B 定义证据义务（P353、P360）；证据本身属于 IV 阶段 |
| 任何实现满足 PES 合同（`PContract`、`SContract`、`WSContract`） | A3 | 无；nginx 的 VST 证明未接到这些合同形状 | PES-III-B（PES57、PES60） |
| 版本、配置、构建条件 | A6 | P3 与 PES 的定义里都没有，也不应加入行为对象 | P3-III-B 的 P352：作为证据的适用范围登记 |
| 真实代理遵循 ES 策略 | A6 | 无 | PES-III-B（PES57） |
| 完整代理的组件划分与模型分解一致 | A3 | 无 | P3-III-B（P355）定义分解合同；证据属于 IV 阶段 |
| PES 结果登记到资产登记表 | — | 未登记 | PES-O21 |

实验观察不升级为证明，任何一条缺口也不能由模型定理填补。

## 六、冻结版本

ES v1.0、SD v1.0、INV v1.0、IL v1.0、Profile v1 与 Profile v2 保持冻结。两份报告和本文都没有发现 `DEFINITION_ERROR`，也没有一条已证定理在其声明的前提下被推翻。所有新工作以新对象、新定理的形式加入。

## 七、后续义务与归属

| 义务 | 归属 | 来源 |
| --- | --- | --- |
| 实现契约与系统 Profile：适用范围、三种满足关系、组件契约、分解合同、局部到系统的精化提升 | P3-III-B（P351–P360） | G1、G3、G4 |
| 系统执行与外部观察：观察投影、可靠性、非唯一性、合同分层、统一入口 | PES-III-B（PES51–PES60） | G2、G4 |
| 修正 PES 报告中两处表述 | PES-F05、PES-F06 | 本次交叉评审 |
| 翻译器、编解码器 Profile | P3-III-C；ES 翻译合同迁移 | G3 |
| 异步组件组合；多组件执行对应 | P3-III-D；PES-III-D | G4 |
| 实现证据与契约充分性 | IV 阶段 | G2-E、G3、G4-E |
| 取得 F001 原文后逐项归类 | 待材料 | F001-X |
