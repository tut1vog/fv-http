# 请求走私核心定义：收敛版（v19，SD161–SD170）

本阶段回应 v18 复核的 R62–R65：补齐 v18 中强于定理的说法，并给出核心定义的候选稳定版。执行模型不扩展，v13–v18 的冻结定义与哈希全部不变。新证明在 `theories/SDConsolidate.v`（SD161–SD167）和 `theories/SDChainInt.v`（SD168–SD169）。v18 报告中的错误已在原处标「v19 更正」。

类别标注与 v18 相同：**定理**（Rocq 已证）、**模型假设**、**规范选择**、**外部义务**。充分性与必要性分开给出依据。

## 1. 依赖图

下表由 `scripts/sd-depgraph.py` 生成，`check-sd.sh` 检查它与源码一致。「层」是该文件在 SD 依赖图中的最长依赖链长度。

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

<!-- sd-depgraph:end -->

## 2. SD161–SD162：边界违反与 K3 的完整等价（R62）

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| 良构读方的报文锚点严格递增，因而 `Exclusive (h1_r ce me)` | `h1_exclusive` | `DWF` |
| `MsgViolation` ⇔ `BoundaryViolation (Hop (h1_w cs) (h1_r ce me))` | `h1_msg_boundary` | `UWF`、`DWF`、`InRange` |
| `HopSI` 与 `Exclusive` ⇒ 无 `MsgViolation` | `h1_free_boundary` | 同上 |
| 读方排他的任一跳上，`BoundaryViolation` ⇔ ¬`HopSI` | `bv_excl` | `Exclusive` |

- 充分性与必要性：`h1_msg_boundary` 是双向等价，两个方向都由定理给出。
- `Exclusive` 一项的必要性：良构条件下它恒成立，所以在 H1 跳上第二个析取项永远不会单独触发。它在 `BoundaryViolation` 中的作用体现在非良构或非 H1 的跳上（`SDGeneric.si_not_exclusive`）。
- H2、H3 前端与联合执行中的各跳：`SDChainInt` 的 `h2_joint_chain_integrity`、`h3_joint_chain_integrity` 对三跳都证明了 `HopSI` 与 `Exclusive`。

## 3. SD163–SD164：只有内容失败的严格包含反例（R63）

`corruption_strict` 只用一个两报文的跳 `Hna`，它同时充当源跳和末跳：

- 源映射 `s2` 恰好定义在写方编号 0、1 上，取值在源跳范围内。
- 策略取 `Preserve Kreq`，也取内容相等 `eq`。
- `cf_good` 在同一结构上满足这两个策略，因此策略可满足。
- `cf_bad` 只把提交 1 的方法由 POST 改为 GET，其余提交与 `cf_good` 相同。

同一定理中证明：`HopSI`、`Exclusive`、`WellAnchored`、¬`BoundaryViolation`、`TransSource`、`TransInj`、`E2EOrigin`、`E2EExclusive` 全部成立；`cf_good` 下 `RequestIntegrity` 成立；`cf_bad` 下 `CommitSemIntegrity`（两种策略）与 `RequestIntegrity` 都不成立。唯一的失败原因是内容。v18 的 `corruption_not_boundary` 保留不动，但它的策略恒为假、源映射越界，不再作为严格性的依据。

## 4. SD165–SD166：可导出性与最小独立集（R64）

可导出性（定理）：

- `integrity_exclusive`：`CommitSemIntegrity` ∧ `E2EExclusive` ∧ `WellAnchored` ⇒ `Exclusive`。证明：锚点相同的两个读方报文，由 `WellAnchored` 归属同一写方报文，因而来源相同，再由 `E2EExclusive` 得到是同一报文。
- `exclusive_needs_anchored`：去掉 `WellAnchored` 就不成立。反例 `Hx` 有两个同锚点、不同足迹的写方报文，`CommitSemIntegrity` 与 `E2EExclusive` 成立，`Exclusive` 不成立。
- `SDAudit.integrity_si`：`CommitSemIntegrity` ⇒ 末跳 `HopSI`。

三个层次的 `RequestIntegrity` 最小集合：

| 层次 | 等价的最小形式 | 依据 | 每一项不能省的反例 |
| --- | --- | --- | --- |
| 无约束抽象模型 | `Exclusive` ∧ `E2EExclusive` ∧ `CommitSemIntegrity` | `ri_general` | `exclusive_needs_anchored`（缺 `Exclusive`）、`indep_e2e`（缺 `E2EExclusive`）、`indep_integrity`（缺 `CommitSemIntegrity`） |
| 写方 `WellAnchored` 的模型 | `E2EExclusive` ∧ `CommitSemIntegrity` | `ri_anchored` | `indep_e2e`、`indep_integrity`（两者的 `Hna` 都是 `WellAnchored`） |
| 具体可达联合执行 | 全部成立，由契约推出 | `h2_joint_chain_integrity`、`h3_joint_chain_integrity` | 不适用：这一层只剩读写契约、`rt_ok`、`HF`、`HR3` 这些前提，见第 7 节 |

- 每个反例都满足同一行中其余各项的合取，而不只是满足其中一项，所以上表给出的是对合取的独立性。
- 规范选择：`RequestIntegrity` 的冻结定义不改。它比最小形式多出 `HopSI`，`WellAnchored` 时还多出 `Exclusive`；多出的项是冗余的，保留是为了与 K3 对应关系直观。
- 可达执行上，`WellAnchored` 来自 `h1_bridge`（模型假设：`MsgFaithful` 契约）。

## 5. SD167：三级字段等价（R65）

`PreserveSem I keep a c` 比较的是字段值经过解释 `I` 后的结果。method、target、content 仍要求相等。

| 层级 | 定义 | 关系 |
| --- | --- | --- |
| 原始（Raw） | `PreserveRaw` = `PreserveSem (fun _ vs => vs)` | `sem_id_raw` |
| 规范化（Normalized） | `Preserve` = `PreserveSem (fun _ => fnorm)` | `sem_fnorm` |
| 字段语义（Semantic） | `PreserveSem I`，`I` 按字段给出（规范选择） | 见下 |

- 原始 ⇒ 任意语义：`raw_sem`。
- 规范化 ⇒ 语义：`norm_sem`。只要 `I` 经由 `fnorm` 分解（`fnorm` 相同则 `I` 相同），这一方向就成立。
- 规范化 ⇏ 语义：`norm_not_sem`。`I = Itrim` 只去掉值两端的 OWS（RFC 9110 §5.5），保留引号内的内容（§5.6.4）。`"a  b"` 与 `"a b"` 满足 `Preserve`，但语义不同。
- 语义 ⇏ 规范化：`sem_not_norm`。`I = Ilower` 按 content-coding 不区分大小写（§8.4.1），`Gzip` 与 `gzip` 语义相同，但 `Preserve` 区分它们。

v17–v18 的端到端结论处在**规范化**层级。nginx 一跳是原始相等（`SDAudit.ngx_raw`），归一化来自 HTTP/1.1 读方契约 `req_sim`。字段语义层级只对能经由 `fnorm` 分解的解释成立，对一般的字段语义不成立。

## 6. SD168：授权改写接入联合执行（R60）

- `mid_spec`：第一跳的 HTTP/1.1 读方，保留全部字段名，授权 `MidR`。
- `chain_spec hostv P2 P3`：依次为 `ngx_spec hostv`、`mid_spec`、中间节点 `P2`、后端 `P3`。
- `EConf Dec P e c`：前端把来源 `e` 解码为某个请求，最终提交 `c` 对它满足 `Conforms P`。`econf_epol`：它精化 v17 的 `EPol`。
- `chain_conforms`：在 `SDSemJoint.chain_policy` 的同一条关系链上得到 `EConf`。前提 `HF`（中间节点满足 `P2`）与 `HR3`（后端读方满足 `P3`）是外部义务。
- `chain_final_auth`：中间节点为 nginx、后端为 `sim_spec` 时，最终请求是 HTTP/1.1，Host 归一后为中间节点配置的值，不含被移除的逐跳字段，没有 trailer。

## 7. SD169：链级完整性及其与局部、端到端的关系（R61）

`ChainIntegrity3 H0 H1 H2 s c0 cf Pol tr`（规范选择）要求以下四项同时成立：

- 三跳中每一跳都有 `HopSI` 与 `Exclusive`，也就是没有 `BoundaryViolation`；
- 末跳对首跳有 `RequestIntegrity`；
- `CommitOnce tr`；
- `CommitCover`。

| 结论 | 定理 |
| --- | --- |
| 链级 ⇒ 各跳局部边界完整 | `chain_local` |
| 链级 ⇒ 端到端 `RequestIntegrity` | `chain_e2e` |
| 任一跳 `BoundaryViolation` ⇒ 链级违反 | `chain_boundary` |
| 端到端 ⇏ 链级：中间跳有边界违反时，`RequestIntegrity` 仍可成立 | `e2e_not_local` |
| 各跳边界完整 + `CommitOnce` + `CommitCover` ⇏ 端到端 | `local_not_e2e` |
| 可达 H2/H3 联合执行满足 `ChainIntegrity3`，策略为 `EConf Dec (chain_spec …)` | `h2_joint_chain_integrity`、`h3_joint_chain_integrity` |
| 非空见证：SD140 的两个运行（各 2 个最终提交） | `h2_joint_chain_nonvacuous`、`h3_joint_chain_nonvacuous` |

由此，局部与端到端两类条件互不蕴含，链级定义必须同时包含两者。

## 8. SD170：核心定义候选稳定版

| 定义 | 文件 | 类别 | 作用 |
| --- | --- | --- | --- |
| `SDSpec.SmugglingFree`（K3）、`MsgViolation` | SDSpec、SDControls | 规范选择 | HTTP/1.1 跳上的走私定义 |
| `StructIntegrity`/`HopSI`、`Exclusive`、`WellAnchored` | SDGeneric、SDTrans | 规范选择 | 跨协议的边界完整性 |
| `BoundaryViolation` | SDAudit | 规范选择 | 走私 = 某一跳的边界违反；H1 上与 K3 等价（`h1_msg_boundary`） |
| `TransSource`、`TransInj`、`E2EOrigin`、`E2EExclusive` | SDTrans | 规范选择 | 跨跳来源 |
| `Preserve`、`PreserveRaw`、`PreserveSem`、`Kreq` | SDSemPolicy、SDAudit、SDConsolidate | 规范选择 | 三级内容保持与最低字段范围 |
| `HopSpec`、`Conforms`、`chain_spec`、`EConf` | SDAudit、SDChainInt | 规范选择 | 保留与授权改写 |
| `CommitSemIntegrity`、`RequestIntegrity` | SDSemPolicy、SDAudit | 规范选择 | 末跳请求完整性 |
| `CommitOnce`、`CommitCover`、`ChainIntegrity3` | SDTransMulti、SDTransStrong、SDChainInt | 规范选择 | 链级完整性 |

- 模型假设：`KStep` 一对一立即转发；`CompTrace` 连接模型；足迹与锚点的构造；nginx 行为模型。
- 外部义务：前端解码符合 RFC 9113/9114；读方契约（`faithful_tr`、`MsgFaithful`）和 `HF`、`HR3` 在实现上成立；模型与实现一致。
- 不在本版范围：异步转发、重试、扇出（R57）；一般字段语义层级的保持。

## 9. v19 冻结根

`SDConsolidate.PreserveSem`、`SDChainInt.mid_spec`、`chain_spec`、`EConf`、`ChainIntegrity3`。闭包中新增 `SDAudit.seq`、`ngx_spec`。共 101 个候选；旧哈希不变。
