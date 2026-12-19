# 请求走私核心定义 v1.0（SD171–SD176）

本文是 SD 分支的发布清单，供其他研究分支稳定引用。v1.0 之后 SD 核心分支转入维护状态：清单中的定义不再修改；新结论只能新增，不能改动已发布的定义。演进过程见 `smuggling-core-v19.md`（v19）和 `smuggling-audit-v18.md`（v18）。理论总结与复现步骤见 `smuggling-theory-summary.md`。

类别标注同前：**定理**、**模型假设**、**规范选择**、**外部义务**。

## 1. SD171：稳定接口与冻结范围

下表第一列是 v1.0 的稳定接口。每一项都在 `docs/smuggling-candidates-frozen.txt` 中有哈希，指纹是按表中顺序对这些哈希做的 sha256。`scripts/sd-core.py --check`（由 `check-sd.sh` 调用）检查表中每一项都已冻结，且指纹与当前源码一致。所以只要改动了任何一项，检查就会失败。

v1.0 fingerprint: `906c8e586a930f8b47bddb4404e219057c9babf7d78b28355ec815eecf6dcb84`

<!-- sd-core:interface:begin -->

| 定义 | 层次 | 含义 |
| --- | --- | --- |
| `SDGeneric.wmsg` | 载体 | 写方报文：编号、锚点、足迹 |
| `SDGeneric.rmsg` | 载体 | 读方报文：锚点、足迹 |
| `SDGeneric.Owns` | 载体 | 读方报文归属写方报文：锚点相同，足迹包含 |
| `SDGeneric.StructIntegrity` | 边界 | 每个读方报文都有写方报文拥有 |
| `SDGeneric.Exclusive` | 边界 | 不同读方报文的锚点不同 |
| `SDGeneric.WellAnchored` | 边界 | 写方报文由锚点唯一确定 |
| `SDTrans.hop` | 载体 | 一跳 = 写方报文表 + 读方报文表 |
| `SDTrans.HopSI` | 边界 | 一跳的 `StructIntegrity` |
| `SDAudit.BoundaryViolation` | **走私（一跳）** | ¬`HopSI` ∨ ¬`Exclusive` |
| `SDCore.ChainSmuggling` | **走私（有限链）** | 存在 k ≤ n，第 k 跳 `BoundaryViolation` |
| `SDCore.ChainBoundary` | 边界 | 链上每一跳 `HopSI` 且 `Exclusive` |
| `SDSpec.SmugglingFree` | HTTP/1.1 | 冻结的 K3 定义 |
| `SDControls.MsgViolation` | HTTP/1.1 | K3 违反（报文来源） |
| `SDTrans.TransSource` | 来源 | 后一跳写方报文都有前一跳来源 |
| `SDTrans.TransInj` | 来源 | 来源映射单射 |
| `SDTrans.E2EOrigin` | 来源 | 末跳读方报文可追溯到首跳读方报文 |
| `SDTrans.E2EExclusive` | 来源 | 末跳不同读方报文的来源不同 |
| `SDTransMulti.Own` | 来源 | 读方报文 p 由写方报文 j 拥有 |
| `SDTransMulti.srcN` | 来源 | 多跳组合来源函数 |
| `SDSemPolicy.fnorm` | 内容 | 字段值归一化 |
| `SDSemPolicy.Preserve` | 内容 | 规范化保持（method、target、content、选定字段） |
| `SDAudit.PreserveRaw` | 内容 | 原始保持 |
| `SDConsolidate.PreserveSem` | 内容 | 按字段解释的语义保持 |
| `SDAudit.rfc_rewritable` | 内容 | 允许中间节点改写的字段名 |
| `SDAudit.Kreq` | 内容 | 最低保留字段范围 |
| `SDAudit.HopSpec` | 改写 | 保留范围 + 授权改写 |
| `SDAudit.Conforms` | 改写 | 满足一跳规范 |
| `SDChainInt.chain_spec` | 改写 | 三跳链的组合规范 |
| `SDChainInt.EConf` | 改写 | 端到端满足规范 |
| `SDSemPolicy.CommitSemIntegrity` | 完整性 | 每个最终提交有唯一来源，且满足策略 |
| `SDAudit.RequestIntegrity` | 完整性 | 末跳 `HopSI`、`Exclusive`、`E2EExclusive`、`CommitSemIntegrity` |
| `SDTransMulti.CommitOnce` | 生命周期 | 每个结构提交在轨迹中只出现一次 |
| `SDTransStrong.CommitCover` | 生命周期 | 每个读方报文都在轨迹中提交 |
| `SDTransMulti.GlobalCoherence` | 生命周期 | 提交有归属，开始有来源 |
| `SDTrans.LifeSafe` | 生命周期 | 后端提交前已开始且源已提交 |
| `SDTransMulti.Back` | 生命周期 | 最终提交到源提交的先后路径 |
| `SDChainInt.ChainIntegrity3` | 链级 | 各跳边界 + 端到端 `RequestIntegrity` + `CommitOnce` + `CommitCover` |
| `SDCore.ChainLife3` | 链级 | 三跳链的生命周期部分 |
| `SDCore.ChainIntegrityFull` | 链级 | `ChainIntegrity3` ∧ `ChainLife3` |

<!-- sd-core:interface:end -->

冻结范围：

- 表中各项，以及 `smuggling-candidates-frozen.txt` 中它们闭包里的全部定义（目前共 105 个候选）。
- v1–v19 的旧冻结哈希保持不变。

不属于稳定接口的内容：

- 具体实例，如 `Hna`、`Hx`、`tr5`、`tr6`、`H2Run`、`H3Run` 的运行。
- 协议专用的写方与读方构造，如 `h1_w`、`h2A`、`h3A`。它们虽已冻结，但只是模型的一部分，不属于定义。

## 2. SD172：核心定理

「适用域」说明定理在哪一层成立：抽象跳、良构 H1 跳、有限链、可达 H2/H3 联合执行，或具体反例。`sd-core.py` 检查下表每一项都是所在模块中的结论；`check-sd` 检查它们都闭合（无 Admitted、无公理）。

<!-- sd-core:theorems:begin -->

| 定理 | 前提 | 结论 | 适用域 |
| --- | --- | --- | --- |
| `SDSpec.smuggling_iff` | `UWF`、`DWF`、`InRange` | `MsgViolation` ⇔ ¬`SmugglingFree` | 良构 H1 跳 |
| `SDGenericH1.h1_conservative` | 同上 | `HopSI` ⇔ `SmugglingFree` | 良构 H1 跳 |
| `SDConsolidate.h1_exclusive` | `DWF` | `Exclusive (h1_r ce me)` | 良构 H1 读方 |
| `SDConsolidate.h1_msg_boundary` | `UWF`、`DWF`、`InRange` | `MsgViolation` ⇔ `BoundaryViolation` | 良构 H1 跳 |
| `SDCore.h1_smuggling_chain` | 每跳良构 | `ChainSmuggling` ⇔ ∃ 跳 `MsgViolation` | H1 有限链 |
| `SDCore.no_smuggling_iff` | — | ¬`ChainSmuggling` ⇔ 每跳 ¬`BoundaryViolation` | 有限链 |
| `SDCore.smuggling_S` | — | 链长加一时按最后一跳拆分 | 有限链 |
| `SDCore.boundary_no_smuggling` | `ChainBoundary` | ¬`ChainSmuggling` | 有限链 |
| `SDCore.boundary_strong_premises` | `ChainBoundary`、中间跳 `WellAnchored` | `chain_e2e_strong` 的边界前提 | 有限链 |
| `SDCore.strong_premises_first_hop` | — | `chain_e2e_strong` 的边界前提不排除第 0 跳的走私 | 具体反例 |
| `SDTrans.e2e_origin` | 两跳 `HopSI`、`TransSource` | `E2EOrigin` | 抽象两跳 |
| `SDTrans.e2e_exclusive` | `TransInj`、末跳 `Exclusive` | `E2EExclusive` | 抽象两跳 |
| `SDTransStrong.chain_e2e_strong` | 各段、桥、语义段、生命周期、`CommitOnce`、`CommitCover` | 端到端来源、排他、语义与先后 | 有限链 |
| `SDSemPolicy.commit_integrity` | `E2EOrigin`、`WellAnchored`、`SemFull`、读方桥、精化 | `CommitSemIntegrity` | 抽象末跳 |
| `SDAudit.integrity_si` | `CommitSemIntegrity` | 末跳 `HopSI` | 抽象末跳 |
| `SDConsolidate.integrity_exclusive` | `CommitSemIntegrity`、`E2EExclusive`、`WellAnchored` | `Exclusive` | 抽象末跳 |
| `SDConsolidate.ri_general` | — | `RequestIntegrity` ⇔ `Exclusive` ∧ `E2EExclusive` ∧ `CommitSemIntegrity` | 抽象末跳 |
| `SDConsolidate.ri_anchored` | `WellAnchored` | `RequestIntegrity` ⇔ `E2EExclusive` ∧ `CommitSemIntegrity` | 抽象末跳 |
| `SDAudit.boundary_not_integrity` | `BoundaryViolation` | ¬`RequestIntegrity` | 抽象末跳 |
| `SDConsolidate.corruption_strict` | — | 边界、来源全部成立，只有内容失败 | 具体反例 |
| `SDConsolidate.raw_sem` | `PreserveRaw` | 任意 `PreserveSem I` | 两个请求 |
| `SDConsolidate.norm_sem` | `Preserve`，`I` 经由 `fnorm` 分解 | `PreserveSem I` | 两个请求 |
| `SDConsolidate.norm_not_sem` | — | 规范化 ⇏ 语义 | 具体反例 |
| `SDConsolidate.sem_not_norm` | — | 语义 ⇏ 规范化 | 具体反例 |
| `SDChainInt.chain_conforms` | `HF`、`HR3` | 链上来源与最终提交满足 `EConf chain_spec` | 三跳关系链 |
| `SDChainInt.chain_final_auth` | `EConf`，中间节点为 nginx，后端为 `sim_spec` | 最终请求的版本、Host、逐跳字段、trailer | 三跳关系链 |
| `SDChainInt.chain_local` | `ChainIntegrity3` | 各跳边界完整 | 三跳 |
| `SDChainInt.chain_e2e` | `ChainIntegrity3` | `RequestIntegrity` | 三跳 |
| `SDChainInt.e2e_not_local` | — | 端到端 ⇏ 各跳边界 | 具体反例 |
| `SDChainInt.local_not_e2e` | — | 各跳边界 + `CommitOnce` + `CommitCover` ⇏ 端到端 | 具体反例 |
| `SDCore.ci3_no_smuggling` | `ChainIntegrity3` | ¬`ChainSmuggling` | 三跳 |
| `SDCore.ci3_not_life` | — | `ChainIntegrity3` ⇏ `ChainLife3` | 具体反例 |
| `SDCore.life_not_ci3` | — | `ChainLife3` ⇏ `ChainIntegrity3` | 具体反例 |
| `SDCore.full_nonvacuous` | — | `ChainIntegrityFull` 有非空实例 | 具体实例 |
| `SDCoreJoint.h2_joint_full` | 读写契约、`rt_ok`、`HF`、`HR3` | `ChainIntegrityFull` 与 ¬`ChainSmuggling` | 可达 H2 联合执行 |
| `SDCoreJoint.h3_joint_full` | 同上 | 同上 | 可达 H3 联合执行 |
| `SDCoreJoint.h2_joint_full_nonvacuous` | — | 上一条在 SD140 运行上成立，2 个最终提交 | 具体运行 |
| `SDCoreJoint.h3_joint_full_nonvacuous` | — | 同上 | 具体运行 |

<!-- sd-core:theorems:end -->

## 3. SD173：任意有限链上的走私

形式定义（规范选择）。设 `H : ∀k, hop (U k)`，即每一跳可以使用不同的载体：

- `ChainSmuggling H n` ≡ ∃ k ≤ n，`BoundaryViolation (H k)`；
- `ChainBoundary H n` ≡ ∀ k ≤ n，`HopSI (H k)` ∧ `Exclusive (hr (H k))`。

与已有组合定理的关系：

- `boundary_strong_premises`：`ChainBoundary` 加上中间跳的 `WellAnchored`，给出 `chain_e2e_strong` 所需的全部边界前提，即 `Bridges`、首跳 `HopSI`、末跳 `HopSI` 与 `Exclusive`。
- `strong_premises_first_hop`：反方向不成立。`chain_e2e_strong` 不要求首跳 `Exclusive`，所以它的前提允许第 0 跳发生走私。链级走私定义比组合定理的前提更严。
- `ci3_no_smuggling`：`ChainIntegrity3` 排除了它三跳上的 `ChainSmuggling`。

构造性说明：Rocq 中 ¬`ChainSmuggling` 与「每跳 ¬`BoundaryViolation`」等价（`no_smuggling_iff`），但推不出 `ChainBoundary`，因为后者要用排中律。`ChainBoundary` 是更强的正面陈述，联合执行定理证明的就是它。

## 4. SD174：链级完整性与完整生命周期

- `ChainLife3` 收集 `E2E3` 中与生命周期有关的各项：
  - `GlobalCoherence`；
  - 两条共享流的 `LifeSafe`；
  - 每个结构提交有归属且只出现一次；
  - 每个最终提交晚于其源提交，并有 `Back` 路径。
- `ChainIntegrityFull` = `ChainIntegrity3` ∧ `ChainLife3`。
- 两者互不蕴含：`ci3_not_life` 与 `life_not_ci3`。所以 `ChainIntegrity3` 本身不保证完整生命周期。
- 统一加强版：`h2_joint_full`、`h3_joint_full` 在同一次运行上同时给出 `ChainIntegrityFull` 与 ¬`ChainSmuggling`。此前这些性质分别由 `h2_joint_e2e` 和 `h2_joint_chain_integrity` 给出，存在量化的执行见证彼此独立；现在合并到同一组见证上。

## 5. SD175：证明义务清单

| 义务 | 内容 | 类别 | 当前状态 | 出处 |
| --- | --- | --- | --- | --- |
| O1 定义 ↔ K3 | 跨协议定义在良构 H1 上与 K3 一致 | 定理 | 已证 | `h1_msg_boundary` |
| O2 定义 ↔ 现实走私类别 | 定义覆盖现实中被称为走私的现象 | 外部义务 | 未完成，需独立的充分性论证 | `kettle-mapping.md` |
| O3 执行模型 ↔ 定义 | 联合执行满足链级定义 | 定理 | 已证，限当前执行模型 | `h2_joint_full`、`h3_joint_full` |
| O4 执行模型的范围 | 一对一立即转发；不含重试、扇出、异步（R57） | 模型假设 | 已声明 | `KStep` |
| O5 读方契约 | `faithful_tr`、`MsgFaithful` 在实际读方上成立 | 外部义务 | 未完成 | `smuggling-trusted-base.md` |
| O6 前端解码 | H2/H3 解码符合 RFC 9113/9114 | 外部义务 | 部分（解码唯一性已证：`dec2_unique`、`dec3_unique`） | v18 |
| O7 中间节点规范 | `HF`：中间节点满足其 `HopSpec` | 外部义务 | nginx 模型已证（`fwd_of_policy`） | v17 |
| O8 后端规范 | `HR3`：后端读方满足其 `HopSpec` | 外部义务 | RFC 读方已证（`req_sim`） | v17 |
| O9 Profile ↔ 实现 | 各实现 Profile 覆盖真实行为 | 外部义务 | 另两个分支在做 | `modeling-gaps.md` |
| O10 调度覆盖 | 执行模型覆盖现实调度 | 外部义务 | 未完成 | `modeling-gaps.md` |
| O11 字段语义 | 一般字段语义下的保持 | 规范选择 | v1.0 只保证规范化层级 | `norm_not_sem` |

## 6. 三条必须保留的限制

1. **生命周期**：`ChainIntegrity3` 不含 `GlobalCoherence`、`LifeSafe`、`Back`；需要这些时使用 `ChainIntegrityFull`（`ci3_not_life`）。
2. **内容**：端到端内容保证是规范化完整性（`Preserve`），不是一般字段语义完整性（`norm_not_sem`、`sem_not_norm`）。
3. **实现一致性**：第 5 节 O2、O5、O6、O9、O10 都是外部义务，不由本仓库的定理覆盖。

## 7. 依赖图

下表由 `scripts/sd-depgraph.py` 生成，`check-sd.sh` 检查它与源码一致。

<!-- sd-depgraph:begin -->

| 文件 | 层 | 定义 | 结论 | 直接依赖的 SD 文件 |
| --- | --- | --- | --- | --- |
| `JointRun` | 0 | 4 | 2 | — |
| `SDExecution` | 0 | 23 | 19 | — |
| `SDGeneric` | 0 | 13 | 12 | — |
| `SDObsPos` | 0 | 5 | 2 | — |
| `SDCorrespondence` | 1 | 25 | 23 | SDExecution |
| `SDObsJoint` | 1 | 8 | 19 | SDObsPos |
| `SDTrans` | 1 | 30 | 16 | SDGeneric |
| `SDSanity` | 2 | 24 | 18 | SDCorrespondence, SDExecution |
| `SDRelations` | 3 | 15 | 31 | SDCorrespondence, SDExecution, SDSanity |
| `SDLayers` | 4 | 14 | 17 | SDCorrespondence, SDExecution, SDRelations, SDSanity |
| `SDCarrier` | 5 | 11 | 31 | SDCorrespondence, SDExecution, SDLayers |
| `SDH1` | 6 | 9 | 12 | SDCarrier, SDCorrespondence, SDExecution |
| `SDMsg` | 7 | 28 | 27 | SDCarrier, SDCorrespondence, SDExecution, SDH1 |
| `SDContract` | 8 | 3 | 8 | SDCarrier, SDCorrespondence, SDExecution, SDH1, SDMsg |
| `SDObs` | 8 | 4 | 23 | SDCarrier, SDCorrespondence, SDExecution, SDH1, SDMsg |
| `SDObsH1` | 9 | 3 | 5 | SDCarrier, SDContract, SDCorrespondence, SDExecution, SDH1, SDMsg, SDObsPos |
| `SDSyntax` | 9 | 18 | 25 | SDCarrier, SDCorrespondence, SDExecution, SDLayers, SDObs |
| `SDUnique` | 9 | 4 | 14 | SDCarrier, SDCorrespondence, SDExecution, SDH1, SDMsg, SDObs |
| `SDPoint` | 10 | 14 | 19 | SDCarrier, SDCorrespondence, SDExecution, SDLayers, SDObs, SDSyntax |
| `SDSynObs` | 11 | 12 | 18 | SDCarrier, SDContract, SDCorrespondence, SDExecution, SDH1, SDLayers, SDMsg, SDObs, SDPoint, SDSyntax |
| `SDControls` | 12 | 36 | 34 | SDCarrier, SDContract, SDCorrespondence, SDExecution, SDH1, SDLayers, SDMsg, SDObs, SDPoint, SDSynObs, SDSyntax |
| `SDBridge` | 13 | 4 | 4 | SDControls, SDPoint |
| `SDCausal` | 13 | 2 | 8 | SDCarrier, SDControls, SDCorrespondence, SDExecution, SDLayers, SDPoint, SDSyntax |
| `SDNegative` | 13 | 5 | 1 | SDControls, SDPoint |
| `SDSpec` | 14 | 1 | 3 | SDCarrier, SDCausal, SDContract, SDControls, SDCorrespondence, SDExecution, SDH1, SDLayers, SDMsg, SDPoint, SDSynObs, SDSyntax |
| `SDGenericH1` | 15 | 3 | 3 | SDCorrespondence, SDGeneric, SDSpec, SDSyntax |
| `SDGenericWF` | 16 | 10 | 8 | SDCorrespondence, SDGeneric, SDGenericH1, SDSyntax |
| `SDTransChain` | 16 | 10 | 23 | SDCarrier, SDContract, SDCorrespondence, SDExecution, SDGeneric, SDGenericH1, SDH1, SDMsg, SDObsJoint, SDSyntax, SDTrans |
| `SDGenericH2` | 17 | 18 | 24 | SDGeneric, SDGenericWF |
| `SDGenericH3` | 17 | 14 | 17 | SDGeneric, SDGenericWF |
| `SDTransMulti` | 17 | 36 | 47 | SDGeneric, SDTrans, SDTransChain |
| `SDGenericH2T` | 18 | 2 | 6 | SDGeneric, SDGenericH2, SDGenericWF |
| `SDObsInst` | 18 | 3 | 18 | SDGeneric, SDGenericH2, SDGenericH3, SDGenericWF, SDObsPos |
| `SDTransStrong` | 18 | 6 | 13 | SDGeneric, SDTrans, SDTransChain, SDTransMulti |
| `SDObsH23` | 19 | 14 | 27 | SDGeneric, SDGenericH2, SDGenericH2T, SDGenericH3, SDGenericWF, SDObsInst, SDObsJoint, SDObsPos |
| `SDTransH23` | 20 | 17 | 16 | SDCarrier, SDContract, SDCorrespondence, SDExecution, SDGeneric, SDGenericH1, SDGenericH2, SDGenericH2T, SDGenericH3, SDGenericWF, SDH1, SDMsg, SDObsH23, SDObsInst, SDObsJoint, SDObsPos, SDSyntax, SDTrans, SDTransChain |
| `SDTransInst` | 20 | 0 | 2 | SDGeneric, SDGenericH2, SDObsH23, SDTrans |
| `SDTransJoint` | 21 | 18 | 31 | SDGeneric, SDGenericH1, SDH1, SDMsg, SDObsJoint, SDTrans, SDTransChain, SDTransH23, SDTransMulti, SDTransStrong |
| `SDTransRun` | 21 | 1 | 9 | SDGeneric, SDGenericH1, SDGenericH2, SDGenericH2T, SDGenericH3, SDMsg, SDObsH23, SDObsInst, SDObsJoint, SDTrans, SDTransChain, SDTransH23 |
| `SDSemPolicy` | 22 | 9 | 16 | SDGeneric, SDGenericH1, SDH1, SDMsg, SDTrans, SDTransChain, SDTransJoint, SDTransMulti |
| `SDTransJointH` | 22 | 10 | 23 | JointRun, SDGeneric, SDGenericH1, SDGenericH2, SDGenericH2T, SDGenericH3, SDH1, SDMsg, SDObsH23, SDObsInst, SDObsJoint, SDTrans, SDTransChain, SDTransH23, SDTransJoint, SDTransMulti, SDTransRun, SDTransStrong |
| `SDSemJoint` | 23 | 2 | 8 | SDGeneric, SDGenericH1, SDGenericH2, SDGenericH2T, SDGenericH3, SDH1, SDMsg, SDObsH23, SDObsInst, SDObsJoint, SDSemPolicy, SDTrans, SDTransChain, SDTransH23, SDTransJoint, SDTransJointH, SDTransMulti, SDTransRun, SDTransStrong |
| `SDAudit` | 24 | 17 | 23 | SDControls, SDGeneric, SDGenericH1, SDGenericH2, SDGenericH2T, SDGenericH3, SDH1, SDMsg, SDObsH23, SDObsInst, SDObsJoint, SDSemJoint, SDSemPolicy, SDSpec, SDSyntax, SDTrans, SDTransChain, SDTransH23, SDTransJoint, SDTransJointH, SDTransMulti, SDTransRun, SDTransStrong |
| `SDConsolidate` | 25 | 10 | 27 | SDAudit, SDControls, SDCorrespondence, SDGeneric, SDGenericH1, SDGenericH2, SDGenericH2T, SDGenericH3, SDH1, SDMsg, SDObsH23, SDObsInst, SDObsJoint, SDSemJoint, SDSemPolicy, SDSpec, SDSyntax, SDTrans, SDTransChain, SDTransH23, SDTransJoint, SDTransJointH, SDTransMulti, SDTransRun, SDTransStrong |
| `SDChainInt` | 26 | 6 | 14 | SDAudit, SDConsolidate, SDGeneric, SDGenericH1, SDGenericH2, SDGenericH2T, SDGenericH3, SDH1, SDMsg, SDObsH23, SDObsInst, SDObsJoint, SDSemJoint, SDSemPolicy, SDSpec, SDTrans, SDTransChain, SDTransH23, SDTransJoint, SDTransJointH, SDTransMulti, SDTransRun, SDTransStrong |
| `SDCore` | 27 | 9 | 17 | SDAudit, SDChainInt, SDConsolidate, SDControls, SDGeneric, SDGenericH1, SDSemPolicy, SDSyntax, SDTrans, SDTransJoint, SDTransJointH, SDTransMulti, SDTransStrong |
| `SDCoreJoint` | 28 | 0 | 4 | SDAudit, SDChainInt, SDConsolidate, SDCore, SDGeneric, SDGenericH1, SDGenericH2, SDGenericH2T, SDGenericH3, SDH1, SDMsg, SDObsH23, SDObsInst, SDObsJoint, SDSemJoint, SDSemPolicy, SDSpec, SDTrans, SDTransChain, SDTransH23, SDTransJoint, SDTransJointH, SDTransMulti, SDTransRun, SDTransStrong |

<!-- sd-depgraph:end -->
