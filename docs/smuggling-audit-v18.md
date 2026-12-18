# SD 定义充分性审计（v18，SD151–SD160）

本阶段不扩展执行模型，只审计 SD1–SD150 各项定义的强度、独立性和适用边界。v13–v17 的冻结定义全部不变。新的证明都在 `theories/SDAudit.v` 中。

> v19 修订（`smuggling-core-v19.md`）：第 4、5、7 节有几处说法强于当时的定理，第 6 节关于 Expect、Via 的说法有误。已在原处改正，改动处标「v19 更正」。

文中每条声明都标出类别：

- **定理**：已在 Rocq 中证明。
- **模型假设**：模型本身的构造选择。
- **规范选择**：由我们决定的定义取舍。
- **外部义务**：本仓库不证明，需要另行证明的内容。

## 1. SD151：依赖图

依赖图已移到 `smuggling-core-v19.md` 第 1 节，那里的表包含 v19 新增的文件。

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
- ~~其余各项两两独立，没有冗余。~~ v19 更正：这一句过强。上表只说明每个反例里某一项不由某一项推出，没有逐项对「其余各项的合取」作独立性检查。而且在 `WellAnchored` 的跳上，`Exclusive` 可由 `CommitSemIntegrity` 与 `E2EExclusive` 推出（`SDConsolidate.integrity_exclusive`）。分三个层次的最小集合见 v19 第 4 节。

## 5. SD159：请求完整性与请求走私

定义（规范选择）：

- **请求完整性** `RequestIntegrity` 包括：
  - 末跳的边界完整（`HopSI`）与排他（`Exclusive`）；
  - `E2EExclusive`；
  - `CommitSemIntegrity`。

  多跳情形下，再加上各跳的 `BridgeSafe`，以及生命周期性质 `CommitOnce`、`CommitCover`（v16）。
- **请求走私**：某一跳出现 `BoundaryViolation`，即读方报文没有写方报文拥有，或两个读方报文对应同一个写方报文。在 HTTP/1.1 跳上，`h1_smuggling_boundary` 只证明了 K3 违反 ⇔ ¬`HopSI`，即第一个析取项。v19 更正：完整的 K3 违反 ⇔ `BoundaryViolation` 由 `SDConsolidate.h1_msg_boundary` 给出，它用到良构读方的 `Exclusive`（`h1_exclusive`）。

定理：

- `boundary_not_integrity`：边界违反蕴含完整性违反，所以请求走私包含在请求完整性理论之内。
- `corruption_not_boundary`：存在边界完整、来源排他，但内容违反策略的情形。它是完整性违反，却不是走私，所以上述包含是严格的。v19 更正：这个反例的策略恒为假，且源映射超出了源跳范围，失败原因不止内容一项。只有内容失败、策略可满足的反例见 `SDConsolidate.corruption_strict`。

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
| 规范选择 | `Preserve` 的范围（method、target、content、`keep`）；`fnorm` 归一化（来自 `req_sim`）；`Kreq` 不含 Expect 和 Via（两者列在 `rfc_rewritable` 中，允许改写；v19 更正，原文误写为包含）；请求走私 = 边界违反 |
| 外部义务 | 前端解码符合 RFC 9113/9114；读方契约（`faithful_tr`、`MsgFaithful`）在真实实现上成立；模型与实现一致 |
| 未完成 | ~~授权改写接入联合执行定理~~（v19 已完成：`SDChainInt`）；异步转发、重试、扇出（R57） |

## 7. 理论覆盖矩阵

| 维度 | 状态 | 依据 |
| --- | --- | --- |
| 边界完整性（走私） | 已证；v18 只证了 K3 违反 ⇔ ¬`HopSI`，与 `BoundaryViolation` 的完整等价在 v19 | `h1_conservative`、`h1_smuggling_boundary`、`SDConsolidate.h1_msg_boundary` |
| 来源与排他 | 已证 | v13–v16 |
| 生命周期 | 已证，限当前执行模型 | v16 |
| 语义保持 | 已证，限 `Kreq` 和 `fnorm`（归一化层级，见 v19 第 5 节） | v17、SD154 |
| 授权改写 | 已有接口和末跳结论；v19 接入联合执行定理 | SD156、SD168 |
| 定义的独立性 | 已证若干对；最小集合见 v19 第 4 节 | SD158、SD166 |
| 走私与完整性的包含关系 | 已证，且为严格包含 | SD159 |
| 实现一致性 | 外部义务 | `smuggling-trusted-base.md` |

## 8. v18 冻结根

`SDAudit.Kreq`、`rfc_rewritable`、`PreserveRaw`、`HopSpec`、`Conforms`、`NgxAuth`、`BoundaryViolation`、`RequestIntegrity`。旧哈希不变。
