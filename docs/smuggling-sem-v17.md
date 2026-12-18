# 端到端语义充分性（v17，SD141–SD150）

目标：处理 SD-R55、SD-R56。给出一个不依赖任何转发函数的端到端策略，并证明 H2/H3 → H1 → H1 联合执行中，后端实际提交的每个请求都有唯一来源，且来源与提交内容满足该策略。v13–v16 的定义全部不变，旧冻结哈希不变。SD-R57（延迟转发、缓冲、拒绝等）按建议列为后续模型扩展，本阶段不处理。

## 1. SD141：已有语义关系审计

| 关系 | 位置 | 类别 | 说明 |
| --- | --- | --- | --- |
| `NgxPolicy hostv rin rout` | `NgxPolicy.v` | 规范 | 按字段声明 nginx 可改与不可改的部分。它不提到 `ngx_fwd`；nginx 满足它由 `ngx_fwd_policy` 单独证明 |
| `req_sim` | `SpRun.v` | 规范 | 请求等价，只允许空格串（SP run）的差别 |
| `R_h2`、`R_e2e` | `H2Chain.v`、`NgxE2E.v` | 规范 | 由 `NgxPolicy` 和 `req_sim` 组合而成 |
| `Rel2`、`Rel3` | `SDTransH23.v` | 混合 | 前端解码（`h2_req`、`H3Req`，描述 nginx 前端怎样解码）再接 `NgxPolicy`（规范） |
| `MidR` | `SDTransJoint.v` | 混合 | 中间节点读到的请求与拥有它的写方视图满足 `req_sim`，由读方契约推出 |
| `RelF fwd cv3` | `SDTransJoint.v` | 行为描述 | `fwd` 的函数图，对任何 `fwd` 都成立（SD-R55） |
| `RelN` | `SDTransMulti.v` | 组合 | 强度取决于各分量；只要含有一个 `RelF`，就不能推出规范性质 |

结论：v16 的 `SemFull … (RelN …)` 说明终端写出是组合行为的结果，并不说明它符合任何独立策略。

## 2. 定义与定理（`theories/SDSemPolicy.v`）

- **SD142 `Preserve keep a c`**：`c` 保留 `a` 的 method、target、content，以及 `keep` 选中的每个字段名的值；字段值在 OWS 修剪和空格串归一（`fnorm`）意义下相等。定义中不出现转发函数、读方或载体。`EPol Dec keep e c`：来源 `e` 解码为 `rin`，且 `Preserve keep rin c`。
- **SD143 精化与组合**：
  - `Preserve` 是等价关系（`preserve_refl`、`preserve_sym`、`preserve_trans`），并且对 `keep` 反单调（`preserve_mono`、`preserve_meet`）。
  - `ngx_preserve`：`NgxPolicy` 在 `ngx_kept` 上精化为 `Preserve`。
  - `sim_preserve`、`trim_preserve`：`req_sim` 和 `trim_req` 对任意字段名都精化为 `Preserve`。
  - `relN_refines`：对任意 n，只要一个策略族包含第一跳的关系，并且在追加一个 `Mid` 和一个 `Rel` 后仍然成立，它就包含 `RelN n`。
- **SD144 反例**：
  - `graph_insufficient`：只要某个关系不是处处为真，就存在一个函数，它的函数图被 `SemFull` 接受，但违反该关系。
  - `const_fwd_violates`：常值中间节点 `fwd_const` 总是转发同一个 `GET /`。它的每次写出都满足 `qw_ok`，也满足自身的 `RelF`，但不能保留 `POST` 请求的 method。
  - `h2_joint_e2e` 对 `fwd` 参数化，所以它的结论对这个中间节点同样成立。这说明 v16 的语义结论不足以表达安全要求。
- **SD145 `h1_read_bridge`**：在一次执行中的 HTTP/1.1 跳上，读方在位置 p 提交的请求与拥有它的写方视图满足读方关系 `R`。
- **SD146 `CommitSemIntegrity`**：每个最终提交都满足以下三点：
  - 经由唯一的拥有者，追溯到唯一的来源提交；
  - 来源与提交的内容都存在；
  - 两者的内容满足策略。
- **SD147 `commit_integrity`**：前提为 `E2EOrigin`、末跳写方 `WellAnchored`、组合 `SemFull`、末跳读方桥接（`ReadBridge`），以及「组合关系 ∘ 读方关系 ⊆ 策略」，结论是 `CommitSemIntegrity`。

## 3. 联合执行实例（`theories/SDSemJoint.v`）

- **SD148 `h2_joint_integrity`、SD149 `h3_joint_integrity`**：在 `h2_joint_e2e`、`h3_joint_e2e` 的前提上增加两条策略假设：
  - `HF`：中间节点的转发在 `k2` 上满足 `Preserve`。这是关于 `fwd` 的策略，而不是 `fwd` 的函数图；
  - `HR3`：第 2 跳读方关系在 `k3` 上满足 `Preserve`。

  结论有两部分：
  - 后端实际提交的每个请求（`s_got` of hop 2）都满足 `CommitSemIntegrity`，策略为 `EPol Dec (ngx_kept ∧ k2 ∧ k3)`；
  - 不同的提交有不同的来源（`E2EExclusive`）。

  `chain_policy` 给出策略链：`NgxPolicy`、`trim_req`、`req_sim`、`HF`、`HR3`。
- **SD150 `h2_joint_integrity_nonvacuous`、`h3_joint_integrity_nonvacuous`**：取 v16 的两个联合运行，中间节点为 nginx（`fwd_of_policy` 给出 `HF`，`k2 = ngx_kept`），后端为 RFC 后端（`req_sim` 给出 `HR3`）。在这两个运行上，后端的 2 个提交都在 `ngx_kept` 上满足策略。

## 4. 仍需外部提供的假设

| 假设 | 状态 |
| --- | --- |
| 中间节点策略 `HF` | 抽象定理中是假设；在 nginx 实例中已证 |
| 末跳读方策略 `HR3` | 抽象定理中是假设；在 RFC 后端实例中已证 |
| 来源解码 `Dec2`、`Dec3` | 使用 nginx 前端的解码。前端解码与 RFC 9113/9114 是否一致，不在本阶段范围内 |
| 策略范围 | 只覆盖 `ngx_kept` 选中的字段，以及 method、target、content。版本、Host、分帧、逐跳字段和 trailer 属于各跳已声明的改写（`NgxPolicy`），不在端到端保留范围内 |
| v16 的读方契约、配置、立即转发模型 | 不变 |

## 5. 覆盖矩阵（更新）

| 维度 | 状态 |
| --- | --- |
| 端到端语义充分性 | 已证：最终提交满足独立策略，限于 `ngx_kept` 字段与一对一立即转发模型 |
| 授权改写本身的正确性（Host、分帧等） | 逐跳由 `NgxPolicy` 给出，未做端到端组合 |
| 延迟转发、缓冲、拒绝、转发前关闭（SD-R57） | 后续模型扩展 |

## 6. v17 冻结根

`SDSemPolicy.fnorm`、`Preserve`、`Graph`、`CommitSemIntegrity`、`ReadBridge`、`EPol`；`SDSemJoint.Dec2`、`Dec3`。旧哈希不变。

> v18（`smuggling-audit-v18.md`）：解码唯一性、最低字段要求 `Kreq`、`fnorm` 的来源、授权改写接口与请求走私在完整性理论中的位置。
