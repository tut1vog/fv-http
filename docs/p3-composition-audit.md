# P3-F04：组合定理适用范围审计

反馈基线 `6a12ac2`（P3-II-C 已合并，P3-III-A 尚未合并）；当前版本是含 P3-III-A（PR #424）的 main。本文不新增组合能力，只说明 P3 已有组合定理的准确前提、适用范围与不能支持的系统级声明。辅助引理在 `theories/P3Audit.v`。

**状态标记。** `PROVED`：已有定理证明，无附加前提。`CONDITIONAL`：在列出的前提下已证。`DISPROVED`：有反例证明该一般命题不成立（只否定一般命题，不否定在额外前提下的特例）。`OPEN`：未证明，也未否定。`NOT_APPLICABLE`：命题在现有定义下无法表述。

## F04a：精化关系组合性矩阵

组合指 `P3Compose.seq`：有限执行、单向、步调一致的串行组合，状态取乘积，内部消息隐藏。「同侧」指两个组件各自精化，问组合是否精化。

| 精化关系 | 定义位置 | 观察 | 串行组合下的状态 | 依据 |
| --- | --- | --- | --- | --- |
| `ObsLe` | `P3Refine` | `cont` 驱动的完整观察 `Obs` | `NOT_APPLICABLE` | `Obs` 由 `cont : Out -> option In` 从输出取下一个输入。`seq P1 P2 : SP In Out` 需要 `Out -> option In`，含义是把第二级的输出反馈给第一级，现有定义没有给出这种组合；HTTP 实例中 `HP3 = SP bytes outcome`，两个 `HP3` 的 `seq` 类型不匹配（中间类型须同为 `outcome` 与 `bytes`）。登记为 P3-O14 |
| `PObsLe` | `P3Refine` | `cont` 驱动的前缀观察 | `NOT_APPLICABLE` | 同上 |
| `ObsLeBy TLe` | `P3RefineH` | HTTP 完整观察，按 `TLe` 放宽 | `NOT_APPLICABLE` | 同上；它只对 `HP3` 定义 |
| `SObsLe`（轨迹包含） | `P3Compose` | 外部输入轨迹 `SObs`（有限输入序列，不区分是否结束） | `PROVED` | `seq_mono` |
| `SObsEq`（轨迹等价） | `P3Compose` | 同上 | `PROVED` | `seq_cong` |
| `SObsLeBy R`（按输出关系放宽） | `P3Compose` | 同上 | `CONDITIONAL` | `seq_mono_by`：`R2` 传递，且 `Resp R1 R2 Q2`；`R1 = eq` 时两者都不需要（`P3Audit.seq_mono_by_eq`，`P3Audit.resp_eq`） |
| `SObsLeBy R`，去掉 `Resp` | — | — | `DISPROVED` | `resp_needed`：`R1` 恒真、`R2 = eq` |
| `SObsLeBy R`，去掉 `R2` 的传递性、保留 `Resp` | — | — | `OPEN` | 证明用到传递性；没有反例 |
| `FLe`（终态轨迹包含） | `P3Compose` | 结束于终态的轨迹 `FObs` | `CONDITIONAL` | `fseq_mono`：组合的终态取两个组件终态的乘积 |
| `StepSim`（保持事件的步调模拟） | `P3Compose` | 状态关系 | `CONDITIONAL` | `stepsim_seq`：组合关系取乘积关系 |
| `StepSim`，任意组合关系 | — | — | `OPEN` | 只证明了乘积关系 |
| `INVCore.FwdSim`（抽象可停顿） | `INVCore` | 状态关系 | `DISPROVED`（乘积关系） | `fwdsim_product` |
| `INVCore.FwdSim`，任意组合关系 | — | — | 平凡成立，无意义 | 抽象侧总停顿、关系取恒真即得一个 `FwdSim`；P3-F01（`P3Refine.fwdsim_not_obsLe`）已说明这种模拟不推出观察包含 |
| `VisSim`、`ISim` | `P3Refine` | `cont` 驱动的运行系统 | `NOT_APPLICABLE` | 定义在 `RunLTS` 上，依赖 `cont`，同 `ObsLe` |

**关系之间的强弱（与组合无关，便于读矩阵）。**

| 命题 | 状态 | 依据 |
| --- | --- | --- |
| `StepSim P Q Rel` ⇒ `SObsLe P Q` | `PROVED` | `stepsim_sobs` |
| `SObsLe P Q` ⇒ 存在 `StepSim` | `DISPROVED` | `P3Audit.sobsle_not_stepsim`（输出后分支与分支后输出） |
| `SObsLeBy eq` ⟺ `SObsLe` | `PROVED` | `P3Audit.sobsLeBy_eq_iff` |
| `ObsLe`、`PObsLe` 与 `SObsLe` 之间 | `OPEN` | 观察不同：`Obs` 的后续输入由 `cont` 决定，`SObs` 的输入外部给出；没有在两者之间建立对应 |

## F04b：三个定理的准确前提

以下前提都写出了 Section 中的隐含参数。

**`P3Compose.seq_sobs`**

```coq
Section Seq. Context {In Mid Out : Type}.
Theorem seq_sobs P1 P2 xs os : SObs (seq P1 P2) xs os <-> comp (SObs P1) (SObs P2) xs os.
```

- 隐含参数：三个类型 `In`、`Mid`、`Out`；`P1 : @SP In Mid`、`P2 : @SP Mid Out`。
- 无其他前提，是等价。
- 范围：`SObs` 是外部给定的有限输入序列上的输出序列，不区分运行是否结束（空输入总有观察 `SNil`；截断一条运行仍得到运行，本文没有把它单独写成定理）；步调一致（每个输入一步，每步恰好一个中间消息）。
- 依赖的结构性质：组合状态是乘积，两个组件的迁移各自只读写自己的分量（`seq` 的定义）。这是定义的一部分，不是可以违反的前提。违反时不再是 `seq`，而是 `shared` 一类对象，见 `shared_breaks`。

**`P3Compose.seq_mono_by`**

```coq
Theorem seq_mono_by R1 R2 P1 Q1 P2 Q2 : (forall a b c, R2 a b -> R2 b c -> R2 a c) ->
  SObsLeBy R1 P1 Q1 -> SObsLeBy R2 P2 Q2 -> Resp R1 R2 Q2 -> SObsLeBy R2 (seq P1 P2) (seq Q1 Q2).
```

- `R1 : Mid -> Mid -> Prop` 是中间消息上的关系，`R2 : Out -> Out -> Prop` 是输出上的关系，都逐项作用（`Forall2`）。
- `Resp R1 R2 Q2`：参考第二级对逐项 `R1` 相关的消息序列给出逐项 `R2` 相关的输出序列。它约束的是参考对象 `Q2`，不是实现 `P2`。
- `R2` 传递：把「`P2` 的输出 ≤ `Q2` 在实现消息上的输出」与「`Q2` 在实现消息上的输出 ≤ `Q2` 在参考消息上的输出」连起来。
- 充分条件，不是等价：`R1 = eq` 时 `Resp` 自动成立（`resp_eq`，要求 `R2` 自反），而且连传递性都不需要（`seq_mono_by_eq`）。
- `resp_needed` 只否定「去掉 `Resp`」这一一般命题，不说明 `Resp` 对每一组具体对象都必要。

**`P3Compose.stepsim_seq`**

```coq
Theorem stepsim_seq P1 Q1 P2 Q2 R1 R2 : StepSim P1 Q1 R1 -> StepSim P2 Q2 R2 ->
  StepSim (seq P1 P2) (seq Q1 Q2) (fun s t => R1 (fst s) (fst t) /\ R2 (snd s) (snd t)).
```

- `StepSim`：初始状态相关；相关状态上的每个具体步骤由一个带**相同输入、相同输出**的抽象步骤匹配，不允许停顿，不允许多步。
- 组件模拟必须保持中间消息本身（第一级的输出、第二级的输入）。只在 `R1` 意义下相关的中间消息不够。
- 结论是乘积关系上的模拟；由 `stepsim_sobs` 推出轨迹包含。

## F04c：证明义务清单

把一个系统性质归结到组件性质时，下面四项要分别证明。

| 义务 | 内容 | 在 P3 中的形式 | 未满足时 |
| --- | --- | --- | --- |
| 状态封装 | 每个组件的迁移只读写自己的状态 | `seq` 的定义（乘积状态） | `shared_breaks`：局部观察的复合给不出组合观察 |
| 接口一致 | 第一级发出的中间消息，第二级按同一类型、同一含义读取；放宽的精化要求参考第二级尊重放宽关系 | 类型 `Mid` 一致；`Resp R1 R2 Q2` | `resp_needed`；类型不一致时 `seq` 无法构造（`HP3` 与 `HP3`） |
| 接口可读 | 第一级在活状态发出的每个消息，第二级都能读 | `Ready cont P1 P2`，`seq_total` | 组合在该处没有迁移：轨迹包含仍成立，但组合可能在实现中走不下去（只影响活性，不影响 `SObs` 上的安全包含） |
| 同步步调 | 每个外部输入恰好驱动每个组件一步 | `seq` 的定义 | 异步缓冲、一个输入多个中间消息、内部步骤都不在范围内（P3-O15）；停顿模拟在乘积下不组合（`fwdsim_product`） |
| 内部事件隐藏 | 系统观察不含中间消息 | `seq = hide snd (seqv …)`（`seq_hide`） | 隐藏后的等价不推出隐藏前的等价（`hide_loses`）：系统级等价不能用来断言内部消息相同 |

## F04d：四个反例的逻辑结论与范围

| 反例 | 否定的一般命题 | 不否定的命题 | 模型 |
| --- | --- | --- | --- |
| `shared_breaks` | 「组件共享状态时，组合观察等于组件单独运行观察的复合」 | 共享状态下另行刻画组合观察；乘积状态下的 `seq_sobs` | `flag1` 置位，`flag2` 输出位；单独运行的 `flag2` 只输出 `false`，共享时输出 `true` |
| `resp_needed` | 「两级各自按关系放宽精化，组合就按第二级的关系精化」 | 有 `Resp` 时的组合（`seq_mono_by`）；`R1 = eq` 时的组合（`seq_mono_by_eq`） | 第一级把 `0` 当作 `1`（`R1` 恒真），第二级对 `0`、`1` 回答不同，`R2 = eq` |
| `fwdsim_product` | 「两个 `FwdSim` 在乘积关系下组合成 `FwdSim`」 | 别的组合关系；无停顿的 `StepSim`（`stepsim_seq`） | 第一级抽象（计数器、相等关系）必须前进，第二级抽象没有迁移 |
| `hide_loses` | 「隐藏内部消息后观察等价的两个组合，隐藏前也等价」 | 隐藏前等价推出隐藏后等价（`hide_sobs` 的直接推论） | 内部消息分别为 `0`、`1`，第二级忽略它 |

四个反例都是合成的有限模型（E1），不对应任何产品。它们说明的是「仅凭所列前提推不出结论」，不说明任何具体系统不安全。

## F04e：能支持与不能支持的系统级声明

| 声明 | 状态 | 说明 |
| --- | --- | --- |
| 两个封装的组件各自轨迹包含于参考，则步调一致的串联轨迹包含于参考串联 | `PROVED` | `seq_mono` |
| 同上，按输出关系放宽 | `CONDITIONAL` | 需要 `Resp` 与 `R2` 传递（或 `R1 = eq`） |
| 任意多级串联、任意结合方式 | `PROVED`（轨迹等价下） | `seq_assoc`、`seq_cong` 归纳得到；状态空间不同，不是相等 |
| 组件之间有共享状态（例如连接级标志、共享缓存）时的组合结论 | `OPEN` | 需要另行刻画；`shared_breaks` 只说明不能直接复用 `seq_sobs` |
| HTTP 实例：两个 `HP3`（字节到结果）串联 | `NOT_APPLICABLE` | 类型不匹配；要串联 HTTP 组件，需要先定义中间表示（例如第一级输出写出的字节），这超出本轮范围 |
| 前端与后端（写出方到读取方）的组合安全 | 不由 P3Compose 支持 | 这是 PES-III-A（`PESJoint`）的对象，P3 组合定理不推出它 |
| 带反馈、异步缓冲、多路复用、连接池的系统 | `OPEN` | 不在 `seq` 的范围内（P3-O5 剩余、P3-O14、P3-O15） |
| 完整代理实现满足某 Profile | 不由组合定理支持 | 组合定理把组件精化推到组合精化，前提是每个组件的精化已证，且组件划分、接口与状态封装与实现一致；这些对应在实现侧都没有证据（见 `p3-f001-review.md` R05、R06） |
| 组合活性（组合不卡住、请求最终得到处理） | `OPEN` | 所有组合定理都是安全方向；`Ready` 只给出单步存在性 |
