# SD 定义充分性审计（v18，SD151–SD160）

本阶段不扩展执行模型，只审计 SD1–SD150 各项定义的强度、独立性和适用边界。v13–v17 的冻结定义全部不变。新的证明都在 `theories/SDAudit.v` 中。

文中每条声明都标出类别：

- **定理**：已在 Rocq 中证明。
- **模型假设**：模型本身的构造选择。
- **规范选择**：由我们决定的定义取舍。
- **外部义务**：本仓库不证明，需要另行证明的内容。

## 1. SD151：依赖图

下表由 `scripts/sd-depgraph.py` 生成，`check-sd.sh` 会检查它与源码是否一致。「层」指该文件在 SD 依赖图中的最长依赖链长度。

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

<!-- sd-depgraph:end -->

主干依赖链如下：

`SDGeneric` → `SDGenericH1`（`h1_conservative`：HTTP/1.1 跳的 `HopSI` ⇔ K3 `SmugglingFree`）→ `SDTrans`（两跳）→ `SDTransMulti` → `SDTransStrong`（有限多跳）→ `SDTransJoint` → `SDTransJointH`（具体联合执行）→ `SDSemPolicy` → `SDSemJoint`（语义策略）→ `SDAudit`。

## 2. SD152：核心性质审计

| 性质 | 量词形式 | 定义域 | 空集上 | 非空见证 | 隐含假设 |
| --- | --- | --- | --- | --- | --- |
| `SDSpec.SmugglingFree`（K3） | ∀ 下游报文 j，`MClean` | 下游报文 | 空真 | K3 文档中的实例 | `UWF`、`DWF`、`InRange`（良构） |
| `HopSI`（`StructIntegrity`） | ∀ 读方报文 ∃ 写方报文，`Owns` | 一跳的读方报文 | 空真 | v14–v17 各实例 | 足迹（footprint）由模型给出（模型假设） |
| `Exclusive` | ∀ 两个读方报文，锚点相同 ⇒ 是同一个 | 读方报文 | 空真 | 同上 | — |
| `TransSource`、`TransInj` | ∀ B 跳写方报文 | 写方报文 | 空真 | v14 | `src` 由执行导出 |
| `E2EOrigin`、`E2EExclusive` | ∀ 末跳读方报文 | 末跳读方报文 | 空真 | SD140 | — |
| `SemFull` | ∀ 末跳写方报文 | 写方报文 | 空真 | SD122、SD140 | 强度完全取决于关系（v17：函数图关系不够） |
| `GlobalCoherence` | ∀ 事件 | 轨迹事件 | 空轨迹也成立 | — | 不约束事件个数（v16） |
| `CommitOnce`、`CommitCover` | ∀ 事件对；∀ 结构提交 | 轨迹、结构 | 前者空真；后者在无提交时空真 | SD140 | 轨迹与结构必须取自同一执行前缀（定理中已写明） |
| `CommitSemIntegrity` | ∀ 最终提交 ∃! 来源，满足 `Pol` | 最终提交 | 空真 | SD150（2 个提交） | 推出末跳 `HopSI`（SD157） |
| `Preserve keep` | method、target、content，加 ∀ 选定字段 | 两个请求 | — | SD150 | 字段值按 `fnorm` 归一（SD155） |

审计结论：

- 所有安全性质都是对某个有限集合的全称命题，在空集上平凡成立。因此每条性质都必须配一个非空见证。v14–v17 已对各项给出见证，见证所在位置列在上表。
- 「无请求」时这些性质也成立；请求丢失要由 `CommitCover` 和 `Complete` 这类覆盖性质单独表达。

## 3. 本阶段的定理（`theories/SDAudit.v`）

- **SD153（R59）**：
  - `dec2_unique`、`dec3_unique`：两种前端解码都是函数，同一来源只能解码出一个请求。
  - `epol_unique_source`：因此 `EPol` 确定了唯一的来源请求。
  - 前端解码是否符合 RFC 9113/9114，仍是外部义务。
- **SD154（R58）**：
  - `Kreq` 的定义（规范选择）：除 `rfc_rewritable` 列出的字段外，其余字段名都必须保留。`rfc_rewritable` 包括：
    - Host；
    - RFC 9110 §7.6.1 的连接相关字段：Connection、Proxy-Connection、Keep-Alive、TE、Transfer-Encoding、Upgrade；
    - 分帧字段 Content-Length；
    - Via（§7.6.3 要求代理追加）；
    - Expect（这是选择，不是 RFC 的硬性规定）。
  - `kreq_ngx`：nginx 保留全部必需字段。
  - `kreq_cover`：组合后的范围覆盖 `Kreq`，当且仅当每一跳的范围都覆盖 `Kreq`。
  - `kreq_cover_fails`：只要有一跳丢掉 Content-Type，组合后就不再覆盖。因此组合不会悄悄弱化，可以逐跳检查。
  - `h2_required`、`h3_required`：两个 SD150 实例在 `Kreq` 上满足策略。
- **SD155**：
  - `PreserveRaw` 要求字段值按字节完全相等。
  - `raw_preserve`：原始相等推出归一相等。
  - `ngx_raw`：nginx 这一跳保持原始相等。
  - `sim_not_raw`：读方关系 `req_sim` 只保证归一相等。例如 `"a  b"` 与 `"a b"`，按 RFC 9110 §5.6.4，引号内的空格属于值本身。
  - 结论：端到端策略里的归一化来自 HTTP/1.1 读方契约，而不是来自中间节点。对含 quoted-string 的字段，`Preserve` 比原始相等弱。这是一个规范选择，在此明确记录。
- **SD156（R60）**：
  - `HopSpec` 由保留范围 `keep` 和授权改写 `auth` 两部分组成；`Conforms` 是两者的合取。
  - `conforms_seq`：两个满足规范的跳按顺序组合后，仍满足组合规范。
  - `ngx_conforms`：`NgxPolicy` 满足 `ngx_spec`。`sim_conforms`：`req_sim` 满足 `sim_spec`。
  - `last_hop_auth`：经过 nginx 一跳和 `req_sim` 读方之后，最终请求是 HTTP/1.1，Host 为 nginx 配置的值，不含被移除的逐跳字段，也没有 trailer。
  - 尚未把授权改写接入 `SDSemJoint` 的联合执行定理（见第 6 节）。
- **SD157、SD158**：见第 4 节。
- **SD159（R61）**：见第 5 节。

## 4. SD157、SD158：蕴含与独立性

蕴含（定理）：

| 前提 | 结论 | 定理 |
| --- | --- | --- |
| HTTP/1.1 跳良构 | `HopSI` ⇔ K3 `SmugglingFree` | `SDGenericH1.h1_conservative` |
| HTTP/1.1 跳良构 | K3 `MsgViolation` ⇔ ¬`HopSI` | `h1_smuggling_boundary` |
| `HopSI(A)`、`HopSI(B)`、`TransSource` | `E2EOrigin` | `SDTrans.e2e_origin` |
| `TransInj`、`Exclusive(B)` | `E2EExclusive` | `SDTrans.e2e_exclusive` |
| 多跳局部条件 + `CommitOnce` + `CommitCover` | 端到端性质与生命周期 | `SDTransStrong.chain_e2e_strong` |
| `E2EOrigin`、`WellAnchored`、`SemFull`、`ReadBridge`、精化 | `CommitSemIntegrity` | `SDSemPolicy.commit_integrity` |
| `CommitSemIntegrity` | 末跳 `HopSI` | `integrity_si` |

独立性（反例，每个都是定理）：

| 成立 | 不成立 | 反例 |
| --- | --- | --- |
| `HopSI` | `Exclusive` | `SDGeneric.si_not_exclusive` |
| `Exclusive` | `HopSI` | `SDGeneric.exclusive_not_si` |
| `HopSI` | `Complete`（覆盖） | `SDGeneric.si_not_complete` |
| `HopSI` | `CommitSemIntegrity` | `si_not_integrity` |
| `CommitSemIntegrity` | `E2EExclusive` | `integrity_not_exclusive` |
| 各段排他 | 中间跳排他 | `SDTransMulti.bridge_needs_exclusive` |
| `GlobalCoherence`、`LifeSafe`、`CommitOnce` | `CommitCover` | `SDTransStrong.coherence_not_cover` |
| `GlobalCoherence`、`LifeSafe`、`CommitCover` | `CommitOnce` | `SDTransStrong.coherence_not_once` |
| 边界、来源、排他、函数图 `SemFull` | 独立策略 | `SDSemPolicy.const_fwd_violates`、`corruption_not_boundary` |

结论：

- 在 `RequestIntegrity` 的四个组成部分中，`CommitSemIntegrity` 蕴含末跳 `HopSI`，所以末跳 `HopSI` 这一项是冗余的；保留它只是为了与 K3 的对应关系一目了然。
- 其余各项两两独立，没有冗余。

## 5. SD159：请求完整性与请求走私

定义（规范选择）：

- **请求完整性** `RequestIntegrity` 包括：
  - 末跳的边界完整（`HopSI`）与排他（`Exclusive`）；
  - `E2EExclusive`；
  - `CommitSemIntegrity`。

  多跳情形下，再加上各跳的 `BridgeSafe`，以及生命周期性质 `CommitOnce`、`CommitCover`（v16）。
- **请求走私**：某一跳出现 `BoundaryViolation`，即读方报文没有写方报文拥有，或两个读方报文对应同一个写方报文。在 HTTP/1.1 跳上，这正是冻结的 K3 违反（`h1_smuggling_boundary`）。

定理：

- `boundary_not_integrity`：边界违反蕴含完整性违反，所以请求走私包含在请求完整性理论之内。
- `corruption_not_boundary`：存在边界完整、来源排他，但内容违反策略的情形。它是完整性违反，却不是走私，所以上述包含是严格的。

据此对其他现象分类：

| 现象 | 违反的性质 | 是否属于走私 |
| --- | --- | --- |
| 边界不一致（CL.TE、TE.TE、H2 降级等） | `HopSI` 或 `Exclusive`（K3） | 是 |
| 内容损坏、错误改写 | `CommitSemIntegrity` 或 `HopSpec` | 否 |
| 重复提交 | `CommitOnce`，或 `E2EExclusive` 而各跳边界都完整 | 否：属于重试或扇出 |
| 请求丢失 | `CommitCover` 或 `Complete` | 否：属于活性 |

如果某一跳边界不一致，并因此导致 `E2EExclusive` 或 `E2EOrigin` 失败，就归为走私。判断依据是定位到出现违反的那一跳。

这与复核建议的框架一致：以 HTTP 请求完整性作为上层理论，请求走私是其中的「边界」子类。

## 6. SD160：分类清单

| 类别 | 内容 |
| --- | --- |
| 定理 | 第 3–5 节，以及 v13–v17 的全部结论。`check-sd` 检查全部闭合 |
| 模型假设 | `KStep` 的一对一立即转发；`CompTrace` 连接模型；足迹与锚点的构造；nginx 行为模型 `ngx_fwd`（对应 C 代码的部分见 `docs/trusted-base.md`） |
| 规范选择 | `Preserve` 的范围（method、target、content、`keep`）；`fnorm` 归一化（来自 `req_sim`）；`Kreq` 中包含 Expect 和 Via；请求走私 = 边界违反 |
| 外部义务 | 前端解码符合 RFC 9113/9114；读方契约（`faithful_tr`、`MsgFaithful`）在真实实现上成立；模型与实现一致 |
| 未完成 | 授权改写接入联合执行定理（目前只有 `last_hop_auth`）；异步转发、重试、扇出（R57） |

## 7. 理论覆盖矩阵

| 维度 | 状态 | 依据 |
| --- | --- | --- |
| 边界完整性（走私） | 已证，并与 K3 等价 | `h1_conservative`、`h1_smuggling_boundary` |
| 来源与排他 | 已证 | v13–v16 |
| 生命周期 | 已证，限当前执行模型 | v16 |
| 语义保持 | 已证，限 `Kreq` 和 `fnorm` | v17、SD154 |
| 授权改写 | 已有接口和末跳结论，尚未端到端接入 | SD156 |
| 定义的独立性 | 已证，第 4 节 | SD158 |
| 走私与完整性的包含关系 | 已证，且为严格包含 | SD159 |
| 实现一致性 | 外部义务 | `smuggling-trusted-base.md` |

## 8. v18 冻结根

`SDAudit.Kreq`、`rfc_rewritable`、`PreserveRaw`、`HopSpec`、`Conforms`、`NgxAuth`、`BoundaryViolation`、`RequestIntegrity`。旧哈希不变。
