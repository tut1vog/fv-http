# 意图保持（IP）研究总结（IP-VI-B）

> **IP v1.0 — Frozen.** IP 分支（IP01–IP120，`theories/IP*.v` 共 54 个文件、1139 条结论）在本阶段冻结。冻结记录是 [`ip-v1-freeze.txt`](ip-v1-freeze.txt)，由 `scripts/ip-freeze.py` 生成，由 `scripts/check-ip.sh` 检查（第 11 节）。本阶段不增加研究性证明，也不修改任何 Rocq 文件。

本文是意图保持研究分支的总结，读者不必从 [`ip-v1.md`](ip-v1.md) 读到 [`ip-v12.md`](ip-v12.md)。每条结论都给出 Rocq 定理名，细节见各阶段报告（第 12 节的索引）。本文对应 IP-VI-B 的五项任务：

| 任务 | 内容 | 本文位置 |
| --- | --- | --- |
| IP-F01 | 理论总结：核心问题与回答、与 SD 的关系、核心定义与定理地图、资源敏感意图保持的条件等价、精确组合与抽象组合、H2/H3 统一定理 | 第 1–7 节 |
| IP-F02 | 信息损失与理论边界对照表 | 第 8 节 |
| IP-F03 | 可信基与假设审计 | 第 9 节 |
| IP-F04 | 开放问题登记与主线交接 | 第 10 节 |
| IP-F05 | 冻结与回归检查 | 第 11 节 |

**范围。** 本项目只做形式化证明，以及模型中的见证。下文的「HTTP 请求完整性」「H2/H3 联合执行」「nginx」都是 Rocq 中的定义与函数模型（SD 与主线的冻结定义）。所有结论都限定在形式化模型及其明确前提之内，不涉及任何真实软件，也不说明任何真实部署是否安全（第 9.4 节）。

## 1. 核心研究问题与最终回答

**问题（自 IP01 起）。** 一个请求经过解析、转换、规范化、重新序列化与多跳转发之后，如何证明它仍然表达原始发送者的协议意图？SD 分支独立建立的请求完整性（`SDSemPolicy.CommitSemIntegrity`、`SDAudit.RequestIntegrity`、`SDChainInt.ChainIntegrity3`）是不是一种意图保持？如果是，是哪一种、需要什么前提、丢失了什么？

**分步回答。**

1. 单消息的意图保持（IP-I）不足以表达请求完整性：`CommitSemIntegrity` 恰是「边界部分 ∧ IP 内容保持」（`IPBridge.csi_decompose`），边界部分不是任何只依赖转换关系的性质（`IPBridge.csi_not_relational`）。
2. 让意图携带消息身份（位置）与归属（IP-IV-A、IP-IV-B）后，内容、来源存在与源有效统一为带身份意图上的授权可靠性；但在集合语义下，来源唯一与来源排他仍是授权关系的结构条件，不是保持性质（`IPSDBridge.ri_identity_min`、`IPSeqIntent.idsound_mono`）。
3. 把「存在一个授权见证」换成「单射见证」（每个输入至多被使用一次）即资源敏感的授权可靠性 `IPLinear.LinearSound`，在明确前提下与 SD 的请求完整性**等价**（IP-IV-D，`IPLinearBridge.ri_linear`；第 5 节）。
4. 这一等价落在主线 H2/H3→H1 联合执行的**实际**归属上，不增加主线之外的前提（IP-V-A，`IPH23Bridge.h2lin_sound`、`IPH23Bridge.h3lin_sound`），其 HTTP 字段含义逐项可审计（IP-V-B），抽象组合规约丢失的成帧一致性由精确组合在联合执行上补足（IP-VI-A），最终合并为统一定理 `IPXUnify.ipu_h2`、`IPXUnify.ipu_h3`（第 7 节）。

**最终回答（核心结论）。**

> 在明确的结构良构性与内容表示假设下——最后一跳写方报文良锚定（`WellAnchored (hw Hn)`），且源内容列表 `X`、最终内容列表 `Y` 的长度分别等于源跳与最后一跳的读方报文数（`length X = length (hr H0)`、`length Y = length (hr Hn)`，内容以 `nth_error X`、`nth_error Y` 表示）——SD 形式模型中的请求完整性 `RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol` **等价于** `LinearSound Pol X Y (OriginP Hn s)`（`IPLinearBridge.ri_linear`）。后者是一种协议无关（`IPLinear` 不依赖任何 HTTP 定义）、携带消息身份（以位置与模型给出的实际归属 `OriginP Hn s` 为对象）、允许授权改写（`Pol` 是任意授权关系，例如 `SDChainInt.EConf` 与 `SDAudit.HopSpec` 的 `auth`）、限制来源重复使用（见证是从输出位置到输入位置的单射）的资源敏感意图保持性质；源与终点同一内容类型时，它恰是带身份意图上单射见证选择的 IP-III-B 授权可靠性（`IPLinearBridge.ri_linear_ident`、`IPLinear.idlsound_linear`）。

这一结论的精确边界：

- **前提不可去掉。** 三个前提各有反例（`IPInstance9.ri_linear_needs_wa`、`IPInstance9.ri_linear_needs_lx`、`IPInstance9.ri_linear_needs_ly`）。去掉 `WellAnchored` 后只有 `RequestIntegrity ⇔ Exclusive ∧ O3Unique ∧ LinearSound`（`IPLinearBridge.ri_linear_general`），其中双重唯一 `O3Unique` 不是资源性质，三元归属上任何「唯一性 ∧ 线性可靠性」都不能刻画请求完整性（`IPInstance9.ri_not_linear3`）。
- **单向方向更弱的前提。** `RequestIntegrity ⇒ LinearSound` 只需要表示条件与 `length Y ≤ length (hr Hn)`，不需要 `WellAnchored`（`IPH23Bridge.ri_lsound`）。
- **链级请求完整性不只是 `LinearSound`。** 主线的 `ChainIntegrity3` 恰是三跳边界完整性 ∧ `LinearSound` ∧ 迹性质（`IPH23Bridge.cilin_iff`，前提同上）；端到端与逐跳完整性互不蕴含（`IPXUnify.ipu_local_e2e`）。
- **证明的性质。** `ri_linear` 本身的证明是已有等价（`IPSDBridge.ri_lists_min`）与匹配引理（`IPLinear.linear_lists_iff`）的组合；有内容的部分在于陷阱（存在合法匹配不等于实际归属排他，`IPLinear.linear_trap`）、唯一性下的精确关系（`IPLinear.linear_unique_iff`）与前提的极小性。
- **HTTP 实例只到所建模的层次。** 在主线联合执行上，内容保证恰是组合策略（或精确组合）的保持集合与授权关系所给出的；完整的 HTTP 字段语义**不**被保持（第 7.2 节、第 8 节）。

**关于原创性。** 上述结论是否具有学术原创性，需要与资源敏感逻辑、线性类型、多重集与匹配理论、协议翻译正确性、HTTP 请求走私形式化等方向的文献单独对照，本文与本分支都没有做这一对照，不主张新颖性。

## 2. IP 与 SD 的关系

| 方面 | 关系 | 依据 |
| --- | --- | --- |
| 依赖方向 | IP 依赖 SD 与主线，SD 与主线不依赖 IP；38 个抽象 IP 文件只依赖 Stdlib 与彼此，16 个桥接文件（`scripts/check-ip.sh` 的白名单）导入 SD 与主线定义，**不修改**它们 | `scripts/check-ip.sh`、`scripts/check-sd.sh`（SD 冻结定义检查） |
| 单消息层 | `CommitSemIntegrity` = 边界部分 ∧ IP 内容保持；`EPol` 是 IP 可靠性，解码确定时是精确保持 | `IPBridge.csi_decompose`、`IPBridge.csi_epol_sound`、`IPBridge.epol_not_exact`、`IPBridge.dec2_exact` |
| `HopSpec` | `Conforms P` = 受保护族上意图等价 ∧ `auth` 授权可靠；`seq` 是两跳链的严格过近似；`EConf` 是单见证授权可靠 | `IPAuthBridge.conforms_apres`、`IPAuthBridge.seq_not_chain`、`IPAuthBridge.econf_asound`、`IPAuthBridge.econf_not_split` |
| 边界与归属 | 三元归属上 `CommitSemIntegrity`、`RequestIntegrity` 无前提地是 IP 归属性质；二元投影需要 `WellAnchored` | `IPSDBridge.csi_seqcsi_plus`、`IPSDBridge.ri_ternary`、`IPSDBridge.ri_lists`、`IPSDBridge.ri_identity_min` |
| 多跳 | `SDTransMulti.Path` 恰是 IP 多跳路径；`OwnerFaithful` 下逐跳请求完整性组合为端到端请求完整性 | `IPMultiBridge.e2e3_e3`、`IPMultiBridge.e2e3_srcN`、`IPMultiBridge.chain_ri` |
| 资源敏感 | `RequestIntegrity ⇔ LinearSound`（第 5 节） | `IPLinearBridge.ri_linear` |
| 主线链级定理 | 主线 `SDChainInt.h2_joint_chain_integrity`、`SDChainInt.h3_joint_chain_integrity` 在逐字相同的前提下对更强的精确策略成立；IP 统一定理是主线结论的加强与 IP 各层结论的合并 | `IPXJoint.xj_h2_chain`、`IPXJoint.xj_h3_chain`、`IPXUnify.ipu_h2` |
| 规约精度 | `SDChainInt.chain_spec` 是 `seq` 的左折叠，丢失中间请求的 `Preserve`；这是规约表达精度问题，不是主线执行上的反例 | `IPXComp.xc_chain_spec_eq`、`IPXComp.xc_strict`、`IPXComp.frm_chain_gap` |
| 其他分支 | ES 的终止定理用到 IP 的意图等价（`ESTermRFC.hcx_of_ieq`） | [`execution-semantics-v16.md`](execution-semantics-v16.md) |

一句话：SD 回答「请求完整性是什么」，IP 回答「它是哪一种意图保持、需要哪些前提、丢失了什么」。IP 不重新定义请求完整性，也不改动 SD 的冻结定义。

## 3. 核心定义

| 概念 | Rocq | 阶段 | 说明 |
| --- | --- | --- | --- |
| 解释、观察者、意图等价 | `IPIntent.Sem`、`IPIntent.Observer`、`IPIntent.Seen`、`IPIntent.IEq`、`IPIntent.ISub` | IP-I | 解释可为空或有歧义；观察者是意图上的等价关系；`IEq` 可跨消息空间 |
| 三种保持 | `IPPreserve.IPExact`、`IPPreserve.IPSound`、`IPPreserve.IPComplete`、`IPPreserve.IPAccept` | IP-I | 精确 = 可靠 ∧ 完备（`IPPreserve.ip_exact_iff`）；`IPAccept` 排除空真 |
| 联合观察与矩形 | `IPJoint.JSeen`、`IPRect.JRect`、`IPRect.JThin` | IP-II-A | 联合保持 = 交观察者下的保持（`IPJoint.jeq_meet`） |
| 有限族提升 | `IPFLift.FLifts`、`IPFLift.FThin`、`IPFLift.FIndep`、`IPFLift.ODec` | IP-II-B | 族提升 ⇔ 两两细（`IPFLift.flifts_iff`） |
| 非对称提升 | `IPRelRect.FRelRect`、`IPAsym.FSoundLifts`、`IPDual.FNoEscape` | IP-III-A | 可靠性提升 ⇔ 相对矩形（`IPRelRect.fsound_relrect_iff`） |
| 授权改写 | `IPAuth.ASound`、`IPAuth.AExact`、`IPAuth.APres`、`IPAuth.AFixes` | IP-III-B | 授权关系不必对称；`APres` 即 SD 的 `Conforms` |
| 多消息归属 | `IPSeq.OExists`、`IPSeq.OUnique`、`IPSeq.OExcl`、`IPSeq.OCover`、`IPSeq.AttrWF` | IP-IV-A | 一次执行 = 输入序列、输出序列、位置之间的归属 |
| 三元归属与带身份意图 | `IPOrigin3.O3Unique`、`IPSeqCSI.SeqCSIPlus`、`IPSeqIntent.IdASound`、`IPSDBridge.OriginP` | IP-IV-B | 保留写方标识的归属；二元投影 |
| 归属复合与精确组合层次 | `IPAttrComp.acomp`、`IPPathN.acompN`、`IPSeqRIComp.PairsInVia` | IP-IV-C | 层次 (3) 实际中间内容 ⊊ (2) 存在中间请求 ⊊ (1) `seq` |
| 资源敏感保持 | `IPLinear.LinearSound`、`IPLinear.LMatch`、`IPLinear.IdLSound` | IP-IV-D | 单射见证；允许合法拒绝 |
| 字段观察者 | `IPFieldObs.obs_fname`、`IPFieldObs.obs_O`、`IPFieldAudit.NgxFinal` | IP-V-B | `Preserve k` = 方法、目标、正文与保留名字规范化值的投影观察者之交 |
| 精确组合与成帧 | `IPXComp.xc_list`、`IPXComp.xc_chain`、`IPXComp.XEConf`、`IPXComp.FrameOK` | IP-VI-A | 逐跳 `Conforms` 的关系复合（层次 (2)） |

## 4. 定理地图

### 4.1 理论结构图

```mermaid
flowchart TD
    A["抽象意图与观察者<br/>IPPreserve.ip_exact_iff · IPRefine.finer_iff_ip<br/>IPJoint.indep_loss · IPFLift.flifts_iff · IPRelRect.fsound_relrect_iff"] --> B["授权意图保持<br/>IPAuth.ieq_of_aexact · IPAuthJoint.fauth_lifts_iff<br/>IPAuthBridge.conforms_apres"]
    B --> C["多消息身份与资源匹配<br/>IPSeq.origin_le · IPSDBridge.ri_identity_min<br/>IPLinear.linear_unique_iff · IPLinear.linear_trap"]
    C --> D["请求完整性等价定理<br/>IPLinearBridge.ri_linear · IPLinearBridge.ri_linear_general<br/>IPH23Bridge.ri_lsound · IPH23Bridge.cilin_iff"]
    D --> E["多跳精确组合<br/>IPMultiBridge.chain_ri · IPXComp.xc_list_sound<br/>IPXComp.xc_strict · IPXComp.frm_xc_ngx"]
    E --> F["H2 → H1 联合执行<br/>IPH23Bridge.h2lin_sound · IPXJoint.xj_h2_chain<br/>IPFieldChain.fsem_h2 · IPXJoint.fsx_h2"]
    E --> G["H3 → H1 联合执行<br/>IPH23Bridge.h3lin_sound · IPXJoint.xj_h3_chain<br/>IPFieldChain.fsem_h3 · IPXJoint.fsx_h3"]
    F --> H["统一完整性与字段语义保证<br/>IPXUnify.ipu_h2 · IPXUnify.ipu_h3<br/>IPXUnify.ipu_h2_nonempty · IPXUnify.ipu_h3_nonempty"]
    G --> H
```

**箭头的含义。** 图中的箭头表示「后一层在前一层的定义与定理之上建立」，不表示逻辑蕴含。具体每一步由哪条定理支撑：

| 边 | 支撑定理 | 说明 |
| --- | --- | --- |
| A → B | `IPAuth.aexact_oeq`、`IPAuth.asound_isub_char` | 授权关系取观察者的等价关系时，授权可靠、精确退化为 IP-I 的 `ISub`、`IEq` |
| B → C | `IPSeqBridge.taexact_induced`、`IPSeqIntent.seqri_identity`、`IPLinear.linear_idsound` | 关系层的授权精确 = 沿归属的授权内容；带身份意图上的授权可靠性；线性可靠 ⇒ 普通授权可靠 |
| C → D | `IPSDBridge.ri_lists_min`、`IPLinear.linear_lists_iff`、`IPLinearBridge.ri_linear` | 请求完整性 ⇔ 列表形式归属性质 ⇔ `LinearSound` |
| D → E | `IPMultiBridge.chain_ri`、`IPLinearComp.linear_N`、`IPXComp.xc_model_conforms` | 逐跳完整性组合（`OwnerFaithful`）；线性可靠沿共享中间列表组合；主线前提给出逐跳 `Conforms` |
| E → F、G | `IPH23Bridge.originp_chain2`、`IPXJoint.xj_h2_chain`、`IPXJoint.xj_h3_chain` | 模型的复合来源映射恰是两段实际归属的复合；主线联合执行满足精确策略 |
| F、G → H | `IPXUnify.ipu_h2`、`IPXUnify.ipu_h3` | 同一组执行见证与来源见证上的合并 |

### 4.2 各阶段的主要结论

| 阶段 | 问题 | 主要结论 | 报告 |
| --- | --- | --- | --- |
| IP-I（IP01–IP10） | 与协议无关的意图保持 | 三种保持、组合（中间读法一致的充要条件 `IPCompose.ip_exact_comp_agree_iff`）、精化序 = 保持序（`IPRefine.finer_iff_ip`）、`CommitSemIntegrity` 的分解 | [`ip-v1.md`](ip-v1.md) |
| IP-II-A（IP11–IP20） | 逐字段保持何时推出联合保持 | 关联丢失是一般现象（`IPJoint.indep_loss`）；矩形与细（`IPRect.rect_lift_iff`、`IPRect.thin_l_lift`）；二元充要条件（`IPLift.lifts_iff`） | [`ip-v2.md`](ip-v2.md) |
| IP-II-B（IP21–IP30） | 有限观察者族 | 两两细 ⇒ 族提升，无需独立（`IPFLift.fthin_flifts`）；整体独立、可判定下充要（`IPFLift.flifts_iff`）；两两独立不够（`IPFDep.xor_boundary`） | [`ip-v3.md`](ip-v3.md) |
| IP-III-A（IP31–IP40） | 非对称提升 | 可靠性提升 ⇔ 相对矩形，无前提（`IPRelRect.fsound_relrect_iff`）；独立时 ⇔ 族矩形（`IPAsym.fsound_lifts_iff`）；完备性对偶在目标侧（`IPDual.fcomplete_into_iff`） | [`ip-v4.md`](ip-v4.md) |
| IP-III-B（IP41–IP50） | 授权改写 | 受保护维度的保持（`IPAuth.ieq_of_aexact`）；逐字段授权提升 ⇔ 族矩形（`IPAuthJoint.fauth_lifts_iff`）；与 `HopSpec` 的对应 | [`ip-v5.md`](ip-v5.md) |
| IP-IV-A（IP51–IP60） | 多消息意图与消息身份 | 四个来源性质独立；存在 ∧ 排他 ⇒ m ≤ n（`IPSeq.origin_le`）；数量、双射、身份不是关系性质（`IPSeqBridge.idpres_not_relational`） | [`ip-v6.md`](ip-v6.md) |
| IP-IV-B（IP61–IP70） | 与 SD 边界定义的形式对应 | `CommitSemIntegrity` ⇔ `SeqCSIPlus`（`IPSDBridge.csi_seqcsi_plus`）；投影损失（`IPInstance7.proj_loss_sd`）；`Exclusive` 在归属层不可表达（`IPInstance7.ri_not_attributional`） | [`ip-v7.md`](ip-v7.md) |
| IP-IV-C（IP71–IP80） | 多跳归属与精确组合 | `Path` = IP 多跳路径（`IPMultiBridge.e2e3_e3`）；逐跳组合（`IPMultiBridge.chain_ri`）；三个层次的严格分离（`IPMultiBridge.level2_not_level3`） | [`ip-v8.md`](ip-v8.md) |
| IP-IV-D（IP81–IP90） | 资源敏感的意图保持 | `RequestIntegrity ⇔ LinearSound`（`IPLinearBridge.ri_linear`）；陷阱（`IPLinear.linear_trap`）；无 `WellAnchored` 的边界（`IPLinearBridge.ri_resource`） | [`ip-v9.md`](ip-v9.md) |
| IP-V-A（IP91–IP100） | H2/H3→H1 联合执行实例化 | 实际复合归属上的 `LinearSound`（`IPH23Bridge.h2lin_sound`、`IPH23Bridge.h3lin_sound`）；`ChainIntegrity3` 的精确分解（`IPH23Bridge.cilin_iff`） | [`ip-v10.md`](ip-v10.md) |
| IP-V-B（IP101–IP110） | HTTP 字段语义与授权策略审计 | `Preserve k` 的观察者分解（`IPFieldObs.fobs_preserve_iff`）；`AFixes` 判定（`IPFieldAudit.ngxa_not_fixes`）；成帧缺口（`IPFieldAudit.ngxa_framing_gap`）；共享见证（`IPFieldChain.fsem_h2`） | [`ip-v11.md`](ip-v11.md) |
| IP-VI-A（IP111–IP120） | 精确组合与联合执行统一 | `XEConf ⇒ EConf ⇒ EPol`，严格（`IPXUnify.ipu_pol_chain`、`IPXUnify.ipu_pol_strict`）；联合执行上成帧一致（`IPXJoint.fsx_h2`）；统一定理（`IPXUnify.ipu_h2`） | [`ip-v12.md`](ip-v12.md) |
| IP-VI-B | 总结与冻结 | 本文；无新证明 | 本文 |

## 5. 资源敏感意图保持的条件等价定理

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| `LinearSound Q X Y R`：存在单射 `f`，每个输出 `j` 满足 `R (f j) j` 且 `Q X[f j] Y[j]` | `IPLinear.LinearSound` | 定义 |
| 线性可靠 ⇒ 普通授权可靠；输出数 ≤ 输入数 | `IPLinear.linear_srcauth`、`IPLinear.linear_le` | 无 |
| 普通授权可靠 ⇏ 线性可靠 | `IPLinear.idsound_not_linear` | — |
| 陷阱：存在合法匹配 ⇏ 实际归属排他或唯一 | `IPLinear.linear_trap`、`IPInstance9.ri_trap_sd` | — |
| `OUnique` 下：`LinearSound ⇔ OExclIn (length Y) ∧ SrcAuth` | `IPLinear.linear_unique_iff_in` | `OUnique` |
| 再加 `DstIn`：`LinearSound ⇔ OExcl ∧ IdASound` | `IPLinear.linear_unique_iff`（`DstIn` 必要：`IPLinear.linear_needs_dstin`） | `OUnique`、`DstIn (length Y)` |
| 无唯一性时：存在良构部分单射子归属，其上 `IdASound`；即授权归属图上饱和输出的匹配（Hall 型） | `IPLinear.linear_sub_iff`、`IPLinear.linear_amatch` | 无（Hall 定理本身未证） |
| **`RequestIntegrity ⇔ LinearSound`** | `IPLinearBridge.ri_linear` | `WellAnchored`、两个长度等式 |
| 同一内容类型时的意图形式 | `IPLinearBridge.ri_linear_ident`、`IPLinear.idlsound_linear` | 同上 |
| 不要 `WellAnchored` | `IPLinearBridge.ri_linear_general`（⇔ `Exclusive ∧ O3Unique ∧ LinearSound`）、`IPLinearBridge.ri_resource`（`Exclusive` ⇔ 锚点匹配） | 两个长度等式 |
| 单向桥接 | `IPH23Bridge.ri_lsound` | 表示条件、`length Y ≤ length (hr Hn)` |
| 链级分解 | `IPH23Bridge.cilin_iff`：`ChainIntegrity3` ⇔ 三跳边界 ∧ `LinearSound` ∧ 迹性质 | `WellAnchored`（后端）、两个长度等式 |
| 完备与精确 | `IPLinear.complete_flip`、`IPLinear.linear_exact_iff`、`IPLinear.exact_unique_iff` | 精确与 `Bij` 需 `OUnique`、`AttrWF` |
| 组合 | `IPLinearComp.linear_acomp`、`IPLinearComp.linear_N`（反向不成立：`IPLinearComp.linear_not_reflect`） | 共享中间列表 |
| 多重集包含 = 忘掉归属的线性可靠，不表达身份 | `IPMultiset.msub_iff`、`IPMultiset.msub_not_identity` | 内容相等可判定（仅计数用） |

**为什么是「资源敏感」。** 集合语义的授权可靠性对归属向上封闭（`IPSeqIntent.idsound_mono`），唯一与排他向下封闭，所以排他无法写进集合语义的保持性质（`IPSDBridge.ri_identity_min` 中残留的 `OExcl`）。单射见证把「每个输入至多被使用一次」写进保持本身，于是在 `WellAnchored`（给出唯一性 `IPSDBridge.wa_ounique`）下排他性被吸收。双重唯一 `O3Unique` 在没有 `WellAnchored` 时仍不能被吸收：任何匹配性质在归属上向上封闭（`IPLinear.linear_mono`），而唯一性向下封闭（`IPSeqIntent.ounique_antimono`）。

## 6. 精确组合与抽象组合

\[
\mathrm{XEConf} \;\Longrightarrow\; \mathrm{EConf}\,(\texttt{chain\_spec}) \;\Longrightarrow\; \mathrm{EPol}\,(\texttt{ngx\_kept})
\]

| 层次 | 对象 | 定理 |
| --- | --- | --- |
| (1) 抽象组合规约 | `Conforms (seq P Q)`；`SDChainInt.chain_spec` 是 `seq` 的左折叠 | `IPAuthBridge.conforms_seq_iff`、`IPXComp.xc_chain_spec_eq` |
| (2) 精确组合 | 存在中间请求使每一跳都 `Conforms`：`IPXComp.xc_list`、`IPXComp.XEConf` | `IPXComp.xc_chain_iff` |
| (3) 实际中间内容 | 中间请求是中间跳实际位置上的内容：`IPSeqRIComp.PairsInVia` | `IPXComp.xc_via`、`IPXComp.xc_pinf` |
| 联合执行 | 主线 H2/H3 联合执行的每个最终提交 | `IPXJoint.xj_h2_chain`、`IPXJoint.xj_h3_chain` |

| 关系 | 结论 | 定理 |
| --- | --- | --- |
| (2) ⇒ (1)（n 跳，任意 `HopSpec`） | 成立，无前提 | `IPXComp.xc_list_sound`、`IPXComp.xc_chain_sound`、`IPXComp.xeconf_econf` |
| (1) ⇒ (2) | 不成立（一般：`IPAuthBridge.seq_not_chain`；具体 nginx 组合：缺口对 `rE`、`cE`） | `IPMultiBridge.seq_not_level2`、`IPXComp.xc_strict`、`IPXUnify.ipu_pol_strict` |
| (3) ⇒ (2) | 成立 | `IPXComp.xc_via`、`IPXComp.xc_via_seq` |
| (2) ⇒ (3) | 不成立，即使中间位置由归属唯一确定 | `IPMultiBridge.level2_not_level3`、`IPSeqRIComp.mcomp_not_via` |
| (1) = (2) 的充分条件 | 每跳授权固定自己的保留字段（`AFixes`）；不必要；对 nginx 组合不适用 | `IPMultiBridge.seq_level2_fixed`、`IPMultiBridge.seq_level2_free`、`IPFieldAudit.ngxa_not_fixes` |
| `EConf ⇒ EPol` | 成立 | `SDChainInt.econf_epol`、`IPXUnify.ipu_pol_chain` |

**成帧一致性（`FrameOK`：`chunked` 且无 `content-length`，或无 `transfer-encoding` 且 `content-length` 等于最终正文长度）。**

| 层次 | 结论 | 定理 |
| --- | --- | --- |
| 单跳 nginx | 成立 | `IPXComp.frm_ngx`、`IPFieldAudit.ngxa_cl_consistent` |
| 精确组合 | 成立（一般规约需 `P2` 建立或保留、`P3` 保留两个成帧名字；两个前提都有反例） | `IPXComp.frm_xc`、`IPXComp.frm_xc_ngx`、`IPXComp.frm_needs_p2`、`IPXComp.frm_needs_p3` |
| 抽象组合规约 | 不成立 | `IPXComp.frm_chain_gap`、`IPFieldAudit.ngxa_framing_gap` |
| 主线联合执行 | 成立，前提与主线逐字相同，不增加成帧假设 | `IPXJoint.fsx_h2`、`IPXJoint.fsx_h3` |

结论：IP-V-B 发现的成帧缺口是抽象组合规约 `EConf (chain_spec …)` 的表达精度损失（`seq` 丢失中间请求的 `Preserve`），不是主线执行上的反例；主线执行满足更强的 `XEConf`。精确到抽象的方向是保守的、严格的；`XEConf` 是层次 (2)，它的中间请求是否就是实际中间位置上的内容（层次 (3)）没有在 HTTP 执行的陈述中写出（第 10 节 O1）。

## 7. H2/H3 统一定理及其证明范围

### 7.1 陈述

`IPXUnify.ipu_h2`（H3 同形：`IPXUnify.ipu_h3`）。在主线 `SDChainInt.h2_joint_chain_integrity` 的全部前提下（`faithful_tr`、`accept_stable`、`MsgFaithful`、写出非空、`host` 合法、分片拼回，以及中间方转发满足 `ngx_spec hostv'` 的 `HF`、后端读出满足 `sim_spec` 的 `HR3`），对每个可达联合执行存在同一组执行见证 `hx t1 t3`，记 `XP := XEConf Dec2 hostv (ngx_spec hostv') sim_spec`、`AP := EConf Dec2 (chain_spec hostv (ngx_spec hostv') sim_spec)`：

```
(1) 三跳边界完整性：forall k, k <= 2 -> HopSI (H3f A B1 B2 k) /\ Exclusive (hr (H3f A B1 B2 k))
(2) RequestIntegrity A B2 s (ca2 S) (nth_error Y) XP
(3) ChainIntegrity3 … XP tr  /\  ChainIntegrity3 … AP tr        （后者即主线结论）
(4) 实际归属复合：OriginP B2 s i j <-> acomp (OriginP B1 s0) (OriginP B2 s1) i j
(5) LinearSound XP (h_log S) Y (OriginP B2 s)  /\  LinearSound AP (h_log S) Y (OriginP B2 s)
(6) 每个最终提交 c（位置 j）有同一组 i e x：
      OriginP B2 s i j /\ ca2 S i = Some e /\ Dec2 e x /\
      xc_chain … x c /\ Conforms (chain_spec …) x c /\ oeq (obs_O ngx_kept) x c /\
      NgxFinal hostv' c /\ FrameOK c /\ i 唯一 /\ i 不被其他提交复用 /\ x 唯一
```

非空：`IPXUnify.ipu_h2_nonempty`、`IPXUnify.ipu_h3_nonempty`（SD140 的两个具体联合执行，后端两条提交、两个不同来源，前提 `HF`、`HR3` 由 `SDChainInt.hf_ngx_spec`、`SDChainInt.hr3_sim_spec` 解除）。

### 7.2 证明范围

| 结论 | 范围 | 不在范围 |
| --- | --- | --- |
| 边界、来源、计数、不复用 | 主线联合执行模型（nginx 作 H2/H3 前端，HTTP/1.1 中间方，后端），两段 HTTP/1.1 连接上的实际归属 | 其他前端实现；合并与拆分（一条 H2 流对应多条 H1 消息）；前端拒绝的正确性；时间、调度、连接状态（ES） |
| 内容 | 方法、目标、正文与 `ngx_kept` 名字的规范化值（`fnorm`）保持；版本、`host`、成帧形状、被移除字段、尾部字段由 `NgxFinal` 约束；`FrameOK` | 原始字段表示（OWS、SP 串）、跨名顺序、名字大小写（`IPFieldObs.fobs_blind_order`、`IPFieldObs.fobs_blind_case`、`IPFieldObs.fobs_blind_ows`）；`ngx_kept` 之外字段的值；伪首部到 `host` 的映射；解码器 `Dec2`/`Dec3` 本身与 RFC 9113/9114 的对应 |
| 策略 | 具体组合 `ngx_spec hostv'`、`sim_spec`；一般 `P2`、`P3s` 时只剩保持集合之交上的字段与（另需前提的）成帧（`IPXJoint.fsx_h2_gen`、`IPFieldChain.fsem_h2_gen`） | 规约本身是否反映 RFC 9110 的转发要求（外部审阅义务） |
| 中间请求 | `XEConf` 断言存在满足各跳要求的中间请求 | 这些中间请求逐一绑定到实际执行中的中间位置（层次 (3)） |

**如实说明。** 统一定理的数学内容主要来自主线 `ChainIntegrity3`、IP-IV-D 的 `ri_linear` 与 IP-V/VI 的逐跳构造；`IPXJoint.xj_h2_chain` 是主线证明把最后一步 `chain_conforms` 换成 `IPXComp.xc_model_conforms`，本身没有新思想，它的内容在于说明主线证明已经蕴含更强的策略。字段观察不是请求完整性的组成部分，而是其策略子句在具体规约下的读法。

## 8. 信息损失与理论边界（IP-F02）

每行列出：较粗的表示丢失了什么（严格分离的 Rocq 见证），以及在什么条件下不丢失（恢复定理）。「严格」都指存在模型内的反例，不是元定理。

| 维度 | 较细 → 较粗 | 严格分离（丢失的信息） | 恢复条件 |
| --- | --- | --- | --- |
| 单字段观察 vs 联合观察 | 联合观察 → 逐字段观察 | 非确定解释下逐字段等价 ⇏ 联合等价：`IPRefine.meet_not_ieq`；独立、非平凡的两个字段必有关联丢失：`IPJoint.indep_loss`；三个字段两两联合保持 ⇏ 整体保持：`IPFamily.parity_pairwise`、`IPFamily.parity_not_joint`；两两独立 ⇏ 整体独立：`IPFDep.xor_not_findep` | 矩形 / 细：`IPRect.rect_lift_iff`、`IPFLift.fthin_flifts`；充要：`IPFLift.flifts_iff`（`FIndep`、`ODec`）；可靠方向：`IPRelRect.fsound_relrect_iff`（无前提）；授权方向：`IPAuthJoint.fauth_lifts_iff` |
| 有限字段族 vs 按名字索引的字段族 | 名字索引之交 → 任意有限名字表 | 保留全部名字时任何有限名字表都不足：`IPFieldObs.fobs_not_finite` | 保持集合有限时回到有限族：`IPFieldObs.fobs_finite_meets` |
| 规范化观察 vs 读方关系 vs 原始字段 | `req_sim` → `obs_O kall` | `req_sim` 严格细于规范化观察：`IPFieldObs.fobs_sim_strict`；`sim_spec`、`mid_spec` 不固定原始字段：`IPFieldAudit.sima_not_raw`、`IPFieldAudit.mida_not_raw` | `req_sim` 恰是一个有序投影的核：`IPFieldObs.fobs_sim_ker` |
| 内容关系 vs 消息序列 | 一次执行 → 诱导的内容关系 | 边界不是诱导关系的性质：`IPBridge.csi_not_relational`；数量、双射、身份保持不是诱导关系的性质：`IPSeqBridge.count_not_relational`、`IPSeqBridge.bij_not_relational`、`IPSeqBridge.idpres_not_relational`；内容授权与数量互不蕴含：`IPSeqAuth.auth_not_count`、`IPSeqAuth.count_not_auth`；内容序列相同 ⇏ 身份保持：`IPSeqOrder.swap_same_content`、`IPSeqOrder.idpres_not_content` | 意图携带位置后诱导关系恢复归属，`Bij` 成为关系性质：`IPSeqIntent.inducedid_attr`、`IPSeqIntent.bij_relational_id`（`AttrWF`） |
| 分离见证 vs 共享见证 | 共享见证 → 分离见证 | 即使归属是恒等双射，「每条输出被某条输入授权」⇏「被自己的来源授权」：`IPSeqAuth.sep_not_shared`；歧义解码下 `EConf` ⇏ 拆开的「`EPol` ∧ 授权可靠」：`IPAuthBridge.econf_not_split` | 单条输入：`IPSeqAuth.sep_shared_single`；唯一性：`IPSeqAuth.srcauth_unique_iff`；解码是函数：`IPH23Bridge.dec2_fun` |
| 二元归属 vs 三元归属 | (源, 写方, 终点) → (源, 终点) | 投影丢失写方唯一性：`IPOrigin3.proj_loses`、`IPInstance7.proj_loss_sd`；双重唯一不能由投影的任何外延不变性质表达：`IPOrigin3.o3unique_not_proj`；`Exclusive` 不能由三元归属表达：`IPInstance7.ri_not_attributional` | `WUnique` / `WellAnchored` 下无损：`IPOrigin3.proj_lossless`、`IPSDBridge.wa_o3unique` |
| 端到端归属 vs 中间路径 | 完整路径 → 端到端三元归属 → 二元投影 | 中间写方共享锚点时路径不唯一而端到端归属是单点恒等：`IPPathN.path_loses`、`IPInstance8.mid_writer_loss`；路径唯一性不能由端到端归属表达：`IPPathN.pathunique_not_e3`；`OwnerFaithful` 不成立时 `Path` ≠ `srcN`：`IPInstance8.srcN_needs_faithful` | 逐段双重唯一 ⇒ 路径唯一：`IPPathN.pathunique_segs`；`OwnerFaithful`：`IPMultiBridge.e2e3_srcN` |
| 端到端完整性 vs 逐跳完整性 | 逐跳 → 端到端 | 端到端 ⇏ 逐跳：`IPSeqRIComp.listri_not_local`、`IPMultiBridge.e2e_not_local_ip`、`IPLinearComp.linear_not_reflect`、`IPAttrComp.acomp_not_reflect`、`SDChainInt.e2e_not_local`；逐跳边界 ⇏ 端到端：`SDChainInt.local_not_e2e`（汇总：`IPXUnify.ipu_local_e2e`） | 逐跳 ⇒ 端到端：`IPMultiBridge.chain_ri`（`OwnerFaithful`）、`IPSeqRIComp.seqri_acomp`（共享中间内容映射与计数） |
| 普通集合 vs 多重集 vs 资源匹配 | 资源匹配 → 多重集包含；资源匹配 → 集合授权 | 集合授权 ⇏ 线性可靠：`IPLinear.idsound_not_linear`；集合授权 ⇏ 多重集包含：`IPMultiset.idsound_not_msub`；多重集包含（含置换）⇏ 身份与归属：`IPMultiset.msub_not_identity`、`IPMultiset.msub_not_attributional`；存在匹配 ⇏ 实际归属排他：`IPLinear.linear_trap`；唯一性不是资源性质：`IPLinear.linear_mono`、`IPSeqIntent.ounique_antimono`、`IPInstance9.ri_not_linear3` | 线性 ⇒ 集合：`IPLinear.linear_srcauth`；线性（`eq`）⇒ 多重集：`IPMultiset.linear_msub`；多重集 = 忘掉归属的线性：`IPMultiset.msub_iff`；`OUnique`、`DstIn` 下线性 ⇔ 排他 ∧ 集合授权：`IPLinear.linear_unique_iff` |
| 抽象策略 vs 精确组合 vs 实际执行 | 实际中间内容 (3) → 精确组合 (2) → 抽象组合 (1) | (1) ⇏ (2)：`IPAuthBridge.seq_not_chain`、`IPMultiBridge.seq_not_level2`、`IPXComp.xc_strict`、`IPXUnify.ipu_pol_strict`；(2) ⇏ (3)：`IPMultiBridge.level2_not_level3`、`IPSeqRIComp.mcomp_not_via`；抽象组合丢失成帧一致：`IPXComp.frm_chain_gap`、`IPFieldAudit.ngxa_framing_gap` | (3) ⇒ (2) ⇒ (1)：`IPXComp.xc_via_seq`、`IPXComp.xc_list_sound`；`AFixes` 下 (1) = (2)：`IPMultiBridge.seq_level2_fixed`；联合执行满足 (2)：`IPXJoint.xj_h2_chain`、`IPXJoint.xj_h3_chain` |
| 可靠 vs 精确 | 精确 → 可靠 | `EPol` 在歧义解码下不是精确保持：`IPBridge.epol_not_exact`；单侧矩形不给出精确：`IPRect.one_rect_not_exact` | 解码确定：`IPBridge.epol_exact`、`IPBridge.dec2_exact`；单侧细：`IPRect.thin_l_lift` |
| 组件各自正确 vs 整体正确 | 整体 → 各段 | 两段读法不一致时各段精确而整体不精确：`IPCompose.ip_exact_comp_needs_agree`；中间内容读法不一致时完整性组合失败：`IPSeqRIComp.seqri_acomp_needs_agree`、`IPLinearComp.linear_acomp_needs_agree` | 中间读法一致（精确段的充要条件）：`IPCompose.ip_exact_comp_agree_iff` |

## 9. 可信基与假设审计（IP-F03）

### 9.1 机器检查的可信基

- Rocq 内核与 Stdlib（`Setoid`、`List`、`Bool`、`Arith`、`Lia` 等，均不含公理）；
- 1139 条结论在 `Print Assumptions` 下闭合：无 `Admitted`、`Axiom`、`Parameter`，不引入经典逻辑、函数外延、命题外延、证明无关、选择公理（`scripts/check-ip.sh`）；
- 桥接文件依赖的 SD 与主线定义由 SD 冻结检查（`scripts/sd-freeze.py`）与主线审计负责，不在 IP 的可信基内重新审计；
- 文档中的定理名由 `scripts/check-ip.sh` 检查存在（第 11 节），陈述的中文转述不由机器检查。

### 9.2 结论的三种类别

| 类别 | 含义 | 代表 |
| --- | --- | --- |
| 定义展开与接近定义 | 展开、存在量词重排、对称性、已有定理的直接组合或汇总 | `IPRelRect.fsound_relrect_iff`（接近定义，[`ip-v4.md`](ip-v4.md) 第 6.3 节）、`IPAuthBridge.conforms_seq_iff`、`IPSDBridge.e2e_exclusive_iff`、`IPSDBridge.ri_ternary`、`IPSeqIntent.idsound_srcauth`、`IPMultiBridge.e2e3_e3`、`IPMultiBridge.e2ep_acompN`、`IPMultiBridge.seq_not_level2`、`IPLinear.complete_flip`、`IPLinear.idlsound_linear`、`IPLinearBridge.exclusive_amatch`、`IPLinearBridge.ri_resource`、`IPH23Bridge.cilin_iff`、`IPH23Bridge.hop2_wa`、`IPFieldObs.fobs_preserve_split`、`IPFieldObs.fobs_preserve_iff`、`IPFieldAudit.ngxa_guar`、`IPFieldAudit.ngxa_chain_keep`、`IPXComp.xc_chain_spec_eq`、`IPXComp.xc_chain_iff`、`IPXComp.xeconf_econf`、`IPXJoint.ci_pol_mono`、`IPXUnify.ipu_local_e2e`、`IPXUnify.ipu_lsound_chain` |
| 一般数学定理 | 与协议无关的抽象定理（38 个抽象文件，798 条结论），以及 SD 抽象跳模型（任意 `hop`、任意策略）上的对应定理 | `IPJoint.indep_loss`、`IPFLift.flifts_iff`、`IPAsym.fsound_lifts_iff`、`IPAuthJoint.fauth_lifts_iff`、`IPSeq.origin_le`、`IPSeqCount.bij_funs`、`IPAttrComp.acomp_assoc`、`IPSeqRIComp.seqri_acomp`、`IPLinear.linear_unique_iff`、`IPLinear.linear_sub_iff`、`IPLinearComp.linear_acomp`、`IPMultiset.msub_iff`；SD 对应：`IPBridge.csi_decompose`、`IPSDBridge.csi_seqcsi_plus`、`IPSDBridge.ri_lists`、`IPMultiBridge.chain_ri`、`IPLinearBridge.ri_linear`、`IPLinearBridge.ri_linear_general`、`IPH23Bridge.ri_lsound`、`IPXComp.xc_list_sound` |
| 协议实例定理 | 关于 HTTP 请求类型、具体规约（`ngx_spec`、`sim_spec`、`mid_spec`）与主线 H2/H3 联合执行模型的定理，以及具体见证 | `IPFieldObs.fobs_not_finite`、`IPFieldObs.fobs_sim_ker`、`IPFieldAudit.ngxa_conf_final`、`IPFieldAudit.ngxa_not_fixes`、`IPFieldAudit.ngxa_framing_gap`、`IPXComp.frm_xc_ngx`、`IPXComp.xc_strict`、`IPH23Bridge.h2lin_sound`、`IPH23Bridge.h3lin_sound`、`IPFieldChain.fsem_h2`、`IPXJoint.xj_h2_chain`、`IPXJoint.fsx_h2`、`IPXUnify.ipu_h2`、`IPXUnify.ipu_h3` 与全部 `*_nonempty` |

各阶段报告逐项列出了「哪些接近定义」：[`ip-v4.md`](ip-v4.md) 第 6.3 节、[`ip-v5.md`](ip-v5.md) 第 12 节、[`ip-v6.md`](ip-v6.md) 第 14 节、[`ip-v7.md`](ip-v7.md) 第 14 节、[`ip-v8.md`](ip-v8.md) 第 12 节、[`ip-v9.md`](ip-v9.md) 第 13 节、[`ip-v10.md`](ip-v10.md) 第 10 节、[`ip-v11.md`](ip-v11.md) 第 11.2 节、[`ip-v12.md`](ip-v12.md) 第 10.3 节。

### 9.3 关键定理的显式前提

| 前提 | 含义 | 依赖它的关键结论 | 去掉时 |
| --- | --- | --- | --- |
| `WellAnchored`（`SDGeneric.WellAnchored`） | 最后一跳（多跳时每个中间跳）写方报文由锚点确定 | `IPLinearBridge.ri_linear`、`IPLinearBridge.ri_linear_ident`、`IPSDBridge.ri_lists`、`IPSDBridge.ri_identity_min`、`IPSDBridge.wa_o3unique`、`IPH23Bridge.cilin_iff`、`IPMultiBridge.chain_unique_ip`；主线实例上由 `IPH23Bridge.hop2_wa` 给出 | 反例 `IPInstance9.ri_linear_needs_wa`、`IPInstance7.ri_lists_needs_wa`、`IPInstance8.mid_writer_loss`；只剩 `IPLinearBridge.ri_linear_general` |
| 长度等式（内容表示） | `length X = length (hr H0)`、`length Y = length (hr Hn)` | 同上 | 反例 `IPInstance9.ri_linear_needs_lx`、`IPInstance9.ri_linear_needs_ly`；单向只需 `length Y ≤ length (hr Hn)`（`IPH23Bridge.ri_lsound`，反例 `IPH23Instance.lsound_needs_ly`、`IPH23Instance.lsound_needs_rep`） |
| `OwnerFaithful`（`SDTransMulti.OwnerFaithful`） | 中间跳的属主函数与 `Own` 一致 | `IPMultiBridge.e2e3_srcN`、`IPMultiBridge.chain_ri`、`IPH23Bridge.originp_chain2` | 反例 `IPInstance8.srcN_needs_faithful` |
| `FIndep`（`IPFLift.FIndep`） | 观察者族整体独立 | `IPFLift.flifts_iff`（必要性方向）、`IPAsym.fsound_lifts_iff`、`IPDual.fcomplete_degenerate_iff` | 两两独立不够 `IPFDep.xor_boundary`；二元独立必要 `IPLift.lifts_needs_indep`；充分性不需要（`IPFLift.fthin_flifts`） |
| `ODec`（`IPFLift.ODec`） | 成员等价关系可判定 | `IPFLift.flifts_iff`、`IPFLift.notwo_fthin`、`IPDual.fcomplete_lifts_iff` | 只给出构造性可证部分；无 `ODec` 时的不可证性未形式化（元定理） |
| `AmbDec` | 歧义可判定 | `IPFLift.fthin_fone`、`IPFLift.flifts_iff_one` | 同上 |
| `AFixes`（`IPAuth.AFixes`） | 授权固定受保护维度 | `IPAuth.ieq_of_aexact`、`IPAuthBridge.conforms_fixed`、`IPMultiBridge.seq_level2_fixed` | 不可一致地减弱 `IPAuth.afixes_iff`；`ngx_spec`、`chain_spec` 不满足 `IPFieldAudit.ngxa_not_fixes`、`IPFieldAudit.chain_not_fixes` |
| `OUnique`、`DstIn` | 来源唯一；归属目标在输出范围内 | `IPLinear.linear_unique_iff` | 反例 `IPLinear.linear_trap`、`IPLinear.linear_needs_dstin` |
| `HopSI H0`、源有效 | 源跳结构完整、来源在源跳有属主 | `IPSDBridge.oexists_e2e` | 反例 `IPInstance7.srcvalid_needed`、`IPInstance7.oexists_not_e2e_anch` |
| 中间内容存在 / 中间界 | 第二段只读第一段产生的位置 | `IPAttrComp.acomp_exists`、`IPXComp.xc_pinf` | 反例 `IPAttrComp.acomp_exists_needs_bound` |
| 成帧名字前提 | `P2` 建立或保留、`P3` 保留 `transfer-encoding` 与 `content-length` | `IPXComp.frm_xc`、`IPXJoint.fsx_h2_gen` | 反例 `IPXComp.frm_needs_p2`、`IPXComp.frm_needs_p3` |
| 具体规约 `P2 = ngx_spec hostv'`、`P3s = sim_spec` | 中间方与后端规约 | `IPFieldAudit.ngxa_conf_final`、`IPFieldChain.fsem_h2`、`IPXUnify.ipu_h2` | 反例 `IPFieldAudit.ngxa_needs_p2`、`IPFieldAudit.ngxa_needs_p3` |
| 主线联合执行前提（`faithful_tr`、`accept_stable`、`MsgFaithful`、`HF`、`HR3` 等） | 主线定理的模型前提，逐字保留 | 全部 IP-V、IP-VI 实例定理 | 不在 IP 中讨论；在 SD140 具体执行上可满足（`IPXUnify.ipu_h2_nonempty`、`IPFieldChain.fsem_h2_nonempty`） |

本分支没有引入任何未证明的假设作为全局前提；所有前提都是定理的显式假设或 `Section` 假设，`Print Assumptions` 闭合。

### 9.4 模型、实现与部署之间的证明边界

| 层 | 本分支证明了什么 | 没有证明什么 |
| --- | --- | --- |
| 抽象理论 | 解释、观察者、保持、授权、归属、资源匹配之间的定理（与协议无关） | 某个具体协议中「发送者意图」应该是什么：意图空间与解释是外部建模决定 |
| SD 形式定义 | SD 的请求完整性在什么前提下恰是哪一种意图保持 | SD 定义本身是否充分刻画「请求走私」：属于 SD 与 PF 分支的外部审阅（O2-r） |
| 主线 HTTP 模型 | 主线联合执行模型上的归属、计数、授权内容、字段观察、成帧 | 模型与 RFC 9110/9113/9114 的完整对应；解码器正确性；被隐藏字段与原始表示 |
| 实现 | — | 任何真实 nginx、HAProxy 或其他软件的行为；实现到模型的精化（属于主线与实现分支） |
| 部署 | — | 任何真实部署、配置或网络环境的安全性 |

## 10. 开放问题登记与主线交接（IP-F04）

下列问题都**不阻碍** IP 分支闭合：它们或者超出 IP 的研究问题，或者是可选的理论深化。「归属」一栏说明后续应在哪里研究：IP 后续研究（只有在重新开启 IP 时）、主线（SD 与 HTTP 模型）、ES（执行语义）、协议解码器研究，或外部义务。

| 编号 | 问题 | 来源 | 归属 | 说明 |
| --- | --- | --- | --- | --- |
| O1 | 把 `XEConf` 的中间请求逐一绑定到实际执行中的中间位置（层次 (3) 的 `PairsInVia` 形式） | [`ip-v12.md`](ip-v12.md) 10.5 第 1 项 | **主线（SD）** | 需要把 `SDTransMulti.path_sem` 证明中的中间内容提升到陈述中；属于主线陈述加强。成帧结论不需要它 |
| O2 | 主线链级定理直接以精确策略 `XEConf` 陈述 | [`ip-v12.md`](ip-v12.md) 第 2 节 | **主线（SD）** | `IPXJoint.xj_h2_chain` 说明无需新前提；是否改写冻结的主线陈述由主线决定 |
| O3 | 逐段 `LinearSound` 经 `IPMultiBridge.chain_ri`、`IPLinearComp.linear_N` 重新组合出端到端结论；中间方各段自己的 `LinearSound` | [`ip-v12.md`](ip-v12.md) 10.5 第 2 项、[`ip-v10.md`](ip-v10.md) 第 13、14 节 | IP 后续（需主线给出逐段完整性陈述） | 端到端结论已由主线直接给出 |
| O4 | 原始字段值保持的充分条件（如值两端无 OWS、无 SP 串时 `MidR` 是否固定原始字段） | [`ip-v11.md`](ip-v11.md) 11.5 第 2 项 | 主线 HTTP/1.1 读方与中间方模型（`SpRun`、`MidR`） | 目前只有反例方向（`IPFieldAudit.mida_not_raw`） |
| O5 | 完整 RFC 9113/9114 解码器正确性：伪首部、`cookie` 拆分、`:authority` 与 `host` 的对应 | [`ip-v10.md`](ip-v10.md) 第 14 节第 4 项、[`ip-v11.md`](ip-v11.md) 11.5 第 3 项 | **协议解码器研究** | IP 的字段观察者可直接复用为规约 |
| O6 | 无 `WellAnchored` 条件的单一资源性质统一（锚点作为意图分量，`O3Unique` 的最小非单调补充） | [`ip-v9.md`](ip-v9.md) 第 15 节第 4 项 | IP 后续 | 已知边界：`IPLinearBridge.ri_resource`、`IPInstance9.ri_not_linear3` |
| O7 | Hall 定理的构造性形式化（无唯一性时线性可靠的可判定组合判据） | [`ip-v9.md`](ip-v9.md) 第 15 节第 5 项 | IP 后续（纯数学） | 已有 Hall 型刻画 `IPLinear.linear_amatch` |
| O8 | `FCompleteEq` 的结构刻画（独立、可判定时是否等价于 `FThin`） | [`ip-v4.md`](ip-v4.md) 第 14 节第 2 项、[`ip-v5.md`](ip-v5.md) 第 14 节第 4 项 | IP 后续（纯数学） | 精确提升 = 可靠提升 ∧ `FCompleteEq`（`IPDual.flifts_sound_completeeq`） |
| O9 | 更多 HTTP 实现的实例化（HAProxy 等其他前端、HTTP/1.1 → HTTP/1.1 链） | [`ip-v10.md`](ip-v10.md) 第 14 节第 6 项、[`ip-v12.md`](ip-v12.md) 10.5 第 5 项 | 主线与实现分支 | 需要主线先有相应的联合执行定理 |
| O10 | 非独立观察者族上提升的充要条件（XOR 型函数依赖、定义域依赖） | [`ip-v2.md`](ip-v2.md) 第 14 节第 4 项、[`ip-v3.md`](ip-v3.md) 第 15 节第 3 项 | IP 后续 | 只有充分性方向与冗余成员的约化（`IPFDep.flifts_drop`） |
| O11 | 固定授权列表的逐字段提升条件；「W 以外精确、整族可靠」的混合提升 | [`ip-v4.md`](ip-v4.md) 第 14 节第 1 项、[`ip-v5.md`](ip-v5.md) 第 14 节第 5 项 | IP 后续 | `IPAuthJoint.fauth_lifts_iff` 只对一切相容授权量化 |
| O12 | 偏序（非对称）观察者，与授权关系的统一 | [`ip-v4.md`](ip-v4.md) 第 14 节第 3 项、[`ip-v5.md`](ip-v5.md) 第 14 节第 6 项 | IP 后续 | 目前不对称需求用 `ISub` 与授权关系表达 |
| O13 | 带流标识的身份保持（用协议给出的对应替代 `OrderPres`，H2 多路复用下的重排） | [`ip-v6.md`](ip-v6.md) 第 16 节第 7 项 | ES（多路复用）与 IP 后续 | ES-VI-A 已有抽象流模型 |
| O14 | 合并与拆分（多对一、一对多）的资源模型；带权或可用 k 次的资源 | [`ip-v9.md`](ip-v9.md) 第 14 节、第 15 节第 3 项、[`ip-v10.md`](ip-v10.md) 第 13 节 | IP 后续；实例需主线模型支持 | 主线模型一条提交对应一条写，单射匹配足够 |
| O15 | 时间、调度、连接状态与顺序 | [`ip-v10.md`](ip-v10.md) 第 13 节 | **ES** | `LinearSound` 不含顺序与时序 |
| O16 | 前端拒绝的正确性（`h_log` 是否完整记录应被接受的流） | [`ip-v10.md`](ip-v10.md) 第 13 节 | 主线 | `LinearSound` 不要求覆盖 |
| O17 | 端到端完整性加上哪些中间可观察量才推出逐跳完整性 | [`ip-v8.md`](ip-v8.md) 第 13 节、第 14 节第 3 项 | IP 后续 / 主线（SD） | 已给出可恢复部分（[`ip-v8.md`](ip-v8.md) 第 9 节） |
| O18 | 多跳内容组合在一般 `Mid`（`SemSegs`/`MidSafe`）上的实例化；`SDTransMulti` 生命周期部分与 IP 的对应 | [`ip-v8.md`](ip-v8.md) 第 13 节 | 主线（SD）与 ES | 目前只处理 `Mid = eq` |
| O19 | `CompSpec.rewrites` 与逐字段授权的桥接定理 | [`ip-v5.md`](ip-v5.md) 第 13 节 | IP 后续（低优先级） | 只有文字对应 |
| O20 | 无穷观察者族、依赖类型字段 | [`ip-v3.md`](ip-v3.md) 第 13 节 | IP 后续 | 字段名族已按名字索引处理（`IPFieldObs.fobs_not_finite`），一般理论只到有限族 |
| O21 | 意图空间与真实发送者意图的对应；SD 定义充分性 | [`ip-v1.md`](ip-v1.md) 第 12 节 | 外部义务（建模决定、专家审阅） | 不是可证明的数学问题 |
| O22 | 与相关文献的对照（判断原创性） | 第 1 节 | 外部义务 | 本分支不主张新颖性 |

**已解决、不再登记**（供查阅）：族上的充要条件（`IPFLift.flifts_iff`，原 [`ip-v2.md`](ip-v2.md) 第 14 节第 3 项）；`seq` 的精确版本（`IPXComp.XEConf`，原 [`ip-v5.md`](ip-v5.md) 第 14 节第 3 项）；带重数的统一表达（`IPLinearBridge.ri_linear`，原 [`ip-v8.md`](ip-v8.md) 第 14 节第 1 项）；异类内容（`ri_linear` 允许 `CA ≠ CF`）；H2/H3 实例化（IP-V-A）；成帧缺口（IP-VI-A）。

**主线交接摘要。** 交给主线（SD）的是 O1、O2、O4、O9、O16、O17、O18；交给 ES 的是 O13、O15、O18；交给协议解码器研究的是 O5。IP 侧可复用的接口：`IPLinear.LinearSound`（资源敏感保持）、`IPXComp.XEConf` 与 `IPXComp.FrameOK`（精确组合与成帧不变量）、`IPFieldObs.obs_O`（字段观察者）、`IPXUnify.ipu_h2`/`IPXUnify.ipu_h3`（统一陈述的模板）。

## 11. 冻结与回归检查（IP-F05）

**状态：IP v1.0 — Frozen。**

| 项 | 内容 |
| --- | --- |
| 冻结范围 | `theories/IP*.v` 全部 54 个文件（38 个抽象文件、16 个桥接文件） |
| 证明统计基线 | 1139 条结论（`Theorem`、`Lemma`、`Corollary`、`Example`，按 `scripts/check-ip.sh` 的计数方式）；抽象文件 798 条，桥接文件 341 条 |
| 冻结记录 | [`ip-v1-freeze.txt`](ip-v1-freeze.txt)：每个文件的字节 SHA-256 与结论数、文件数与结论总数、每条结论的限定名 |
| 生成与检查 | `scripts/ip-freeze.py --write` 生成；`scripts/ip-freeze.py`（由 `scripts/check-ip.sh` 在 CI 中调用）检查 |
| 失败条件 | 任何冻结文件的任何字节改变（证明与注释也算）、冻结文件消失、出现新的 `theories/IP*.v`、结论名单或计数改变、记录本身被手改 |
| 提交 SHA | 记录不含提交 SHA，是自包含的：文件哈希与计数就是基线；合并提交的 SHA 记录在 PR 中 |
| 阶段报告 | [`ip-v1.md`](ip-v1.md) 到 [`ip-v12.md`](ip-v12.md) 保留原文（只在标题下加一行冻结说明），其中引用的名字仍由 `scripts/check-ip.sh` 检查 |
| 本文引用 | 本文以反引号引用的每个 `模块.名字`（模块在 `theories/` 中时，含 SD 与主线名字）由 `scripts/check-ip.sh` 检查存在 |

**解冻。** 若以后需要修改 IP 文件（例如主线定义变化迫使桥接证明调整），应运行 `scripts/ip-freeze.py --write` 重新生成记录，并在提交说明与本文中写明原因；这是一次有意的、可审计的解冻，不是静默修改。主线或 SD 的变化如果破坏了 IP 证明，`dune build` 与 `scripts/check-ip.sh` 会失败。

**回归检查（本阶段运行）。** `dune build`；`scripts/check-ip.sh`、`scripts/check-sd.sh`、`scripts/check-assurance.sh`、`scripts/check-legacy.sh`、`scripts/check-il.sh`；`python3 scripts/check-readme-theorems.py`；`python3 scripts/check-vacuous.py --text-only`。冻结检查的有效性已演示：向一个冻结文件追加一行注释后 `scripts/check-ip.sh` 失败，还原后通过。

## 12. 阶段报告索引

| 阶段 | 编号 | 报告 | 结论数（累计） |
| --- | --- | --- | --- |
| IP-I | IP01–IP10 | [`ip-v1.md`](ip-v1.md) | 153 |
| IP-II-A | IP11–IP20 | [`ip-v2.md`](ip-v2.md) | 263 |
| IP-II-B | IP21–IP30 | [`ip-v3.md`](ip-v3.md) | 329 |
| IP-III-A | IP31–IP40 | [`ip-v4.md`](ip-v4.md) | 416 |
| IP-III-B | IP41–IP50 | [`ip-v5.md`](ip-v5.md) | 549 |
| IP-IV-A | IP51–IP60 | [`ip-v6.md`](ip-v6.md) | 638 |
| IP-IV-B | IP61–IP70 | [`ip-v7.md`](ip-v7.md) | 762 |
| IP-IV-C | IP71–IP80 | [`ip-v8.md`](ip-v8.md) | 889 |
| IP-IV-D | IP81–IP90 | [`ip-v9.md`](ip-v9.md) | 989 |
| IP-V-A | IP91–IP100 | [`ip-v10.md`](ip-v10.md) | 1015 |
| IP-V-B | IP101–IP110 | [`ip-v11.md`](ip-v11.md) | 1089 |
| IP-VI-A | IP111–IP120 | [`ip-v12.md`](ip-v12.md) | 1139 |
| IP-VI-B | 总结与冻结 | 本文 | 1139（冻结） |
