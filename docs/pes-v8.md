# PES-III-C1-B：合同适用域与跨层对应充分性（PES71–PES80）

PES-III-C1（[`pes-v7.md`](pes-v7.md)）留下两个边界。第一个是 `PESCodec.pes64_domain`：如果组件合同只覆盖一个合法输入域，就推不出全称量化的 ES 合同。第二个是 `PESTrans.pes66_gap`：输入层、请求层的对应不能推出接受与拒绝层的对应。本阶段研究什么时候受限域上的合同已经够用，以及各层观察之间的对应怎样组合。

新增文件 `theories/PESDomain.v`（11 条定理与引理）与 `theories/PESJointInv.v`（4 条，PES78，引用 P3-III-C1-B 的 `P3Joint`），全部闭合，没有新增公理。没有修改任何冻结定义：ES v1.0、ES-FINAL 的策略、SD v1.0、INV v1.0、IL v1.0、Profile v1/v2 都不变。

**结论的形式。**

```
∀x, D(x) ⇒ C(x)               受限域合同（组件给出）
∧ ∀x, Reachable(x) ⇒ D(x)     可达输入都在域内（执行给出）
⇒ ∀x, Reachable(x) ⇒ C(x)     可达域上的合同                          PESDomain.pes73
```

这一结论**不**推出 `∀x, C(x)`（`PESDomain.pes75_not_global`）。所以凡是把全称合同作为前提的既有定理（包括 ES350 和 `ESFinal.es_final`），都不能直接用受限形式代替那个前提。哪些定理的证明只在可达输入上使用合同，需要逐条审计（PES74）。

## PES71：Profile 到 ES 合同迁移中的全称量化

| 字段 | 量化范围 | 组件实际给出的范围 | 执行实际用到的范围 |
| --- | --- | --- | --- |
| `c_sy_step` | 所有编码器状态、解码器状态、`list field` | 合法性谓词 `Ok` 内的字段块（`P3Codec.EncContract … Ok`） | 代理在响应方向规划的字段块：`cv_final`、`cv_info` 的输出（`ESXSync.pev`） |
| `c_info` | 所有 `list field` | 判定 Profile 在一个全状态上的所有输入（`PESCross.TotalAt`） | 客户端收到的响应首部块 |
| `c_ctx` | 所有 `q`、`l` 满足 `Rv q (view (fwd l))` | 两个局部合同在各自消息上；`XIntent` 在 `Rv` 相关的对上 | 后端实际提交与代理实际派发的请求对 |
| `c_hv` | 所有 `fs`、`h` 满足 `hv fs = Some h` | `HvRefines` 同一范围（等价改写） | 前端实际验证通过的首部 |
| `c_faithful`、`c_faith` | 写出语言 `L` 中的所有写出 | Profile 契约在 `b` 之下的所有输入、`CompatB b L` | 实际发送的写出（PES-III-A 起由 `WOut` 给出） |
| `c_stable`、`c_stab` | 读取器的所有输入 | `WellFormed` 的所有输入 | 实际到达的字节 |

审计结论：只有 `c_sy_step` 同时满足两个条件，一是组件合同天然带有真子集的合法域，二是执行只在一个可描述的子域上使用它。`c_info`、`c_hv` 的组件形式与原字段同一量化范围。`c_ctx` 的范围由 `Rv` 限定，已经是一种按执行关系限制的形式。PES-I 起的 Profile 字段（`c_faithful` 等）由 `CompatB` 处理域的问题。

## PES72：三种输入域

| 域 | 定义 | 对编解码合同 |
| --- | --- | --- |
| 组件合法输入域 | 组件合同承诺正确处理的输入 | `Ok`（`P3Codec.EncContract … Ok`） |
| 执行可达输入域 | 可达执行中某一步实际交给组件的输入 | 代理规划的字段块：`ESXSync.pev p m fn r` 中的块 |
| 合同量化域 | ES 合同字段量化的范围 | 所有 `list field`（`E2EContracts.c_sy_step`） |

关系：组件合同能推出原合同，当且仅当合法域等于量化域（`PESCodec.pes64`，反例 `PESCodec.pes64_domain`）。执行性质只需要可达域落在合法域之内（PES73、PES74）。可达域与量化域之间没有一般的包含关系可以利用：量化域总是更大，这正是 ES 合同比执行需要的更强的原因。

## PES73：受限域合同向执行性质迁移的一般充分条件

| 结论 | 内容 | 方向 |
| --- | --- | --- |
| `PESDomain.pes73` | `(∀x, D x ⇒ C x) ∧ (∀x, R x ⇒ D x) ⇒ ∀x, R x ⇒ C x` | 单向（充分条件） |
| `PESDomain.pes75_not_global` | 前提都成立而 `∀x, C x` 不成立的例子 | 反例 |

## PES74：可达性不变量与局部合同的组合

**一般形式。** 很多执行定理是由归纳不变量证明的：初始状态满足 `Inv`，并且每一步在当前状态满足 `Inv`、该步的标签满足合同 `C` 时保持 `Inv`。这样的定理只在可达步骤的标签上使用合同。

| 结论 | 内容 | 方向 |
| --- | --- | --- |
| `PESDomain.pes74` | `inv_init ∧ inv_step ∧ (∀x, D x ⇒ C x) ∧（每个可达步骤的标签都在 D 中）⇒` 所有可达状态满足 `Inv` | 单向 |
| `PESDomain.pes74_dom_needed` | 去掉“可达步骤的标签在域内”：一步标签在域外，不变量被破坏 | 反例 |

**ES 中的实例。** ES 的响应编码只在 `ESXSync` 中使用 `c_sy_step`（ES321–ES324）。`ESXSync.canon_rpc`、`ESXSync.pframes_rpc` 把它作为对所有字段块量化的 Section 假设，但证明只把它用在正在成帧的那条消息的块上。PES74 给出受限版本：

| 结论 | 内容 |
| --- | --- |
| `PESDomain.canon_rpc_on` | 编解码合同只在 `Ok` 上成立、消息的每个块（中间响应、首部、非空尾部）都在 `Ok` 中（`BlocksOk`）时，`canon` 的帧被重放为消息的事件，并保持同步 |
| `PESDomain.pes74_pframes` | 代理对一个响应规划的块都在 `Ok` 中（`PlanOk`）时，`pframes` 的结论成立 |
| `PESDomain.pes74_components` | 由 P3-III-C1 的组件合同（合法域 `Ok`）与 `PlanOk` 直接得到上一条 |

ES 的陈述没有改动。ES350 的证明链中，`pframes_rpc` 之上还有 `csync_lift`、`csync_recv` 等不变量引理，它们仍然以全称合同为 Section 假设。要把整条 ES350 链改写为受限域版本，需要逐条重做这些引理，本轮没有做（PES-O30）。所以目前的结论是：**ES 的响应编码这一层**只需要可达块上的合同；**ES350 和 ES-FINAL 这两个定理本身**仍然需要全称合同。

## PES75：受限域定理与原 `E2EContracts` 的逻辑关系

| 关系 | 结论 |
| --- | --- |
| 受限域合同 ⇒ 原字段 | 当且仅当合法域覆盖全部字段块（`PESCodec.pes64`；反例 `PESCodec.pes64_domain`） |
| 受限域合同 + 可达域在合法域内 ⇒ 原字段 | 不成立（`pes75_not_global`；可达域通常是量化域的真子集） |
| 受限域合同 + 可达域在合法域内 ⇒ ES 响应编码的结论 | 成立（`pes74_pframes`、`pes74_components`） |
| 受限域合同 + 可达域在合法域内 ⇒ ES350 / ES-FINAL 的结论 | 未证明；需要把 ES350 链改写为受限域版本（PES-O30） |

所以，在合法域是真子集时，`PESMigrate.pes69_final` 不能直接使用：它需要 `CodecContracts` 中的 `EncContract … (fun _ => True)`。不能把可达域上的成立提升为原全称合同的成立。

## PES76：四层观察关系

| 层次 | 对象 | 两层之间的关系 |
| --- | --- | --- |
| 输入 | 组件读入的消息（HTTP/2 首部、DATA、尾部） | 由输入可以确定抽象请求，但要经过接受判断 |
| 请求 | 抽象请求（`H2Msg.h2req`，或降级后的 `request`） | 请求层的一致性不确定接受与拒绝 |
| 行为 | 接受、拒绝、派发 | 行为层一致不确定输出字节 |
| 输出 | 线路上的字节序列 | 是最终可观察的层 |

翻译器与 ES 路径的例子（`pes-v7.md` PES-F09）：输入层、请求层有单向对应（`PESTrans.pes66`）。行为层不一致（`PESTrans.pes66_gap`）。输出层没有对应。

## PES77：观察投影复合时的性质保持

| 结论 | 内容 | 方向 |
| --- | --- | --- |
| `PESDomain.pes77` | 每层对应都把一个性质带到下一层时，复合对应把第一层的性质带到最后一层 | 单向 |
| `PESDomain.pes77_layer` | 在一层（请求投影 `fst`）上一致的两个观察，在另一层（接受 `snd`）上可以不同 | 反例 |

条件：复合需要**每一层**都有传递性质的对应。翻译器与 ES 路径在行为层断开（`pes66_gap`），所以输入层、请求层上的结论不能经 `pes77` 带到输出层。

## PES78：联合状态不变量对合同迁移的支持

P3-III-C1-B 的联合不变量 `P3Joint.JointInv P1 P2 J` 要求两点：初始状态对满足 `J`；组合的每一步（共享中间消息）保持 `J`。`P3Joint.jinv_reach` 说明，组合的每个可达状态都满足 `J`。对编解码器，`SyAbs ae ad`（两端状态在抽象下相等）就是这样的联合不变量。

| 结论 | 内容 | 方向 |
| --- | --- | --- |
| `PESJointInv.pes78_jinv` | 编码器合同 + 解码器可靠性（`P3Joint.DecSound`：解码出的就是共同语义读到的，并且按共同语义更新表）+ 两个初始事实 ⇒ `SyAbs` 是 `seq (EncP enc en0 Ok) (DecP dec d0)` 的联合不变量 | 单向 |
| `PESJointInv.pes78_reach` | 由此，组合的每个可达状态都同步 | 单向 |
| `PESJointInv.pes78_jinv_contract` | 把解码器可靠性换成解码器完整性（`P3Codec.DecContract`）也得到同一联合不变量，因为解码器是函数 | 单向 |
| `PESJointInv.pes78_not_field` | 从不解码的解码器满足可靠性；联合不变量成立；组合对象逐步精化恒等对象（`P3Joint.codec_joint`）；但 `c_sy_step` 不成立 | 反例 |

**联合不变量机制能迁移什么。** 它迁移的是编解码合同的**安全部分**：只要解码成功，解码结果就是编码前的块，并且两端状态保持同步，对所有可达状态成立。它不迁移**存在部分**，即“解码一定成功”。`c_sy_step` 同时要求这两部分，所以仍需要解码器的完整性（`DecContract`，经 `PESCodec.pes64`）。联合不变量只限制可达状态，这一点与 PES74 一致：它给出的是可达域上的结论，不是对所有 `Sy` 相关状态对的全称合同。`P3Codec.codec_not_product` 说明这种同步不能由两个独立的单端关系相乘得到；`SyAbs` 正是联合关系。

## PES79：合成组件上的验证

`PESDomain.pes79` 使用 `PESCodec.pes64_domain` 的合成编解码器：合法块只有空块，编码器什么也不发，解码器总是返回空块。这个编解码器不满足全称 `c_sy_step`。但对所有块都为空的消息，`canon` 的帧仍被重放为消息的事件（经 `canon_rpc_on`）。这说明受限形式严格弱于原字段，并且在可达块落在合法域内时仍然够用。

## PES80：更新

来源矩阵（[`pes-v7.md`](pes-v7.md) PES70）中 `c_sy_step` 一行的附加前提：合法域是真子集时，ES 响应编码层的结论可以由 `pes74_components` 得到，但 ES350、ES-FINAL 层仍需要全称合同（PES-O30）。`derivation_kind` 不变（DERIVED，条件是合法域覆盖全部字段块）。

## 充分、必要与等价

- 单向（充分）：`pes73`、`pes74`、`canon_rpc_on`、`pes74_pframes`、`pes74_components`、`pes77`、`pes78_jinv`、`pes78_reach`、`pes78_jinv_contract`。
- 反例与边界：`pes75_not_global`、`pes74_dom_needed`、`pes77_layer`、`pes79` 的第一项、`pes78_not_field`。
- 必要性（PES-F10 更正）：`PlanOk`（可达块在合法域内）是当前受限域迁移定理的充分前提，其必要性尚未确定（OPEN）。`pes79` 证明的是全称编解码合同可以不成立而受限域上的响应编码结论仍然成立，它没有证明 `PlanOk` 非必要。

## 未决义务

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| PES-O30 | 把 ES350 链（`csync_lift`、`csync_recv` 及其上层）改写为受限域版本，使 `pes69_final` 能接受真子集合法域的编解码组件合同 | OPEN |
| PES-O25 | 证明代理规划的块都在编码器合法域内（`PlanOk`）：来自响应转换 `cv_final`、`cv_info` 的输出性质 | OPEN，范围已由 PES74 缩小到 `PlanOk` |
| PES-O28 | 翻译器 Profile 与 ES 路径的行为层、输出层对应 | 不变 |
| PES-O31 | `PlanOk` 对响应编码层结论是否必要（PES-F10） | OPEN |
