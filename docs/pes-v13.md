# PES-IV-A：构造系统对应（PES121–PES130）

PES-III-D2（[`pes-v12.md`](pes-v12.md)）的统一定理 `PESSysEntry.pes119` 把参考系统 `Q` 与双端执行 `JSys` 的对应（`ObsCorr`、`OrdCorr`、`StateCorr`）当作假设。合成实例中这些对应是枚举证明的（PES-O39）。本阶段研究如何独立构造这些对应。构造的对象是 P3 系统定理给出的参考形状，即带缓冲的组合 `aseq P1 P2`（P3-III-D1）。

新增文件：

- `theories/PESCorr.v`：PES123–PES127。
- `theories/PESCorrEntry.v`：PES128–PES130。

两个文件全部闭合，没有新增公理。冻结定义与定理没有修改，只被引用。被引用的有 `PESSys`、`PESSysEntry`、`PESObs`、`PESJoint`、`PESJointInstance`、`P3ADec`、`P3Ord`、`P3PC`。

**结论。**

- 对参考形状 `aseq P1 P2`，下面四项一起推出 `StateCorr`，从而推出 `OrdCorr` 与 `ObsCorr`（`PESCorr.pes125_state`、`PESCorr.pes125`）：
  - 两个组件各自的局部义务 `WSim`、`RAcc`；
  - 两个参考模型之间的视图一致 `P2View`；
  - 系统契约 `SysC`。
- 证明是对运行的归纳，不枚举执行：
  - 缓冲组合的左步（前端取得输入、把消息放入缓冲）对应一次 `JWrite`；
  - 右步（后端从缓冲取出消息并给出视图）对应一次交付加一次读取。
- 在这一构造下，PES119 的“参考系统一致性”和“联合不变量”两个前提对 `Q = aseq P1 P2` 一次性成立。统一定理的前提于是全部变成局部义务：
  - P3 一侧：异步分解、局部 `KStep` 精化；
  - PES 一侧：`WSim`、`RAcc`、`P2View`、`SysC`。
  
  见 `PESCorrEntry.pes129`、`pes129_vis`、`pes129_state`。
- 非空合成实例 `PESCorrEntry.pes128_instance` 有无界多个请求。对每个 `k`，`k` 个请求、`k` 个回答的观察都存在，并且都满足 PES 保证。对应由 `pes125` 得到，没有枚举。
- 关闭事件不在 P3 顺序观察中（`PESCorr.oseq_close_blind`、`PESCorr.pes127_close`），构造出的对应只覆盖两端都未关闭的执行（`PESCorr.crel_open`）。

PES-O39 的状态：对 `aseq` 形状的参考系统，已由局部义务构造。对一般 `Q`，只有经由 `OObsLe Q (aseq P1 P2)` 的充分条件（PES126）。见 PES130。

## PES121：三种对应合同的关系与已有证明来源

| 关系 | 方向 | 证明 | 状态 |
| --- | --- | --- | --- |
| `StateCorr Q Rel ⇒ OrdCorr Q` | 单向 | `PESSys.pes118` | 已证 |
| `OrdCorr Q ⇒ ObsCorr Q` | 单向 | `PESSys.pes118`（经 `P3Ord.oobsle_vobsle`） | 已证 |
| `OrdCorr Q ⇒ ∃ Rel, StateCorr Q Rel` | — | 没有研究 | UNKNOWN |
| `ObsCorr Q ⇒ OrdCorr Q` | — | 没有研究 | UNKNOWN |
| `OObsLe Q Q' ∧ OrdCorr Q' ⇒ OrdCorr Q` | 单向 | `P3Ord.oobsle_trans` | 已证 |
| `VObsLe Q Q' ∧ OrdCorr Q' ⇒ ObsCorr Q` | 单向 | `PESCorr.pes126_obs` 的证明 | 已证 |

PES-III-D2 之前已有的证明来源：

| 合同 | 已有证明 | 方式 |
| --- | --- | --- |
| `ObsCorr`、`OrdCorr` | `PESSysEntry.si_corr`（PES119 合成实例） | 对 `aseq si_P1 si_P2` 的运行逐个写出双端执行，参考模型是一次性的，运行有界 |
| `StateCorr` | 没有实例 | — |

本阶段的构造（PES125）对任意满足局部义务的 `P1`、`P2` 给出 `StateCorr`。被构造的是最强的那一个合同，另外两个经 `pes118` 得到。这不是改名：`StateCorr` 的定义（`StepSim Q (ohide JSys) Rel`）不变，`pes125_state` 的证明构造了具体的关系 `CRel`，并逐步构造了双端执行。

## PES122：可局部证明的条件与必须独立提供的条件

| 条件 | 可局部证明 | 涉及的对象 | 说明 |
| --- | --- | --- | --- |
| `WSim W P1 mu Rw` | 是 | 前端 Profile `P1`、PES 写出方 `W` | 写出方在相关状态上，对 `P1` 的每一步给出写出 `mu m` |
| `RAcc B P2 mu Rr` | 是 | 后端 Profile `P2`、PES 读取器 `B` | 读取器在相关的活状态上，对 `P2` 消费的每个消息 `m` 恰好接受 `mu m` 的字节，余下为空，连接不关闭 |
| `P2View P2 mu` | 是 | `P2`、`mu` | `P2` 的输出是所消费消息的写出视图 |
| `SysC W B Lw prof b` | 是（组件契约 + 相容） | `W`、`B` | 系统契约（PES-III-B） |
| 缓冲组合的形状 `aseq` | 否，是系统结构 | 两个组件之间的连接 | 由 P3 系统定理给出（P3-III-D1） |
| 观察投影 `jin`、`jout` | 否，是定义 | `JSys` | PES113 |
| `ADecomp`、`OrdDec`、局部 `KStep` 精化 | P3 一侧的局部义务 | 实现系统 `I` | P3-III-D2、P3-III-D3 |
| 真实程序的行为如 `W`、`B` | 否 | 实现 | 实现证据，本项目之外 |

`RAcc` 中的“接受”是局部接受存在性条件（PES-F12，见 [`pes-v14.md`](pes-v14.md)）：在相关的活状态上存在一次接受且不关闭连接的读取迁移。它不说任何执行最终会走这一步，不是活性性质。Profile 契约不给出它：拒绝一切的读取器满足契约（`PESH1.pes_vacuous`）。所以 `RAcc` 不能由 `SysC` 推出，必须作为后端组件的独立义务。`RAcc` 能否去掉没有研究，这里不宣称它必要。

## PES123：初始状态的对应接口

`PESCorr.CRel` 把缓冲组合的状态 `(t1, q, t2)` 与双端状态 `j` 联系起来：

- `Rw t1 (j_w j)`、`WReach W (j_w j)`：写出方状态相关且可达；
- `Rr t2 (j_r j)`、`SLive B (j_r j)`：读取器状态相关且活着；
- `Forall (Sat Lw) (map mu q)`：缓冲中消息的写出满足写出契约；
- 执行状态是 `CSt (done ++ map mu q) [] false n got n false`，其中 `n = length (carrier done)`。即：已发送的写出是已提交部分加缓冲，已提交部分全部交付并消费，两端都未关闭。

`PESCorr.crel_init`：`WSim` 与 `RAcc` 的初始部分给出：参考系统的每个初始状态都对应 `JSys` 的一个初始状态。

## PES124：由局部步构造有限执行

| 缓冲组合的步 | 双端执行 | 定理 |
| --- | --- | --- |
| 左步：`P1` 取得输入 `x`、产出消息 `m`，`m` 入缓冲 | 一次 `JWrite`，写出 `mu m`；可见标签 `(Some x, None)` | `PESCorr.crel_left` |
| 右步：`P2` 消费队首 `n`、输出 `o` | 交付 `mu n` 的字节，再读取一次；可见标签依次为 `(None, None)`、`(None, Some o)` | `PESCorr.crel_right` |

右步中的读取由 `PESState.live_reads` 给出：读取器接受的视图恰好是 `qw_view (mu n)`，余下为空。用到的是 `SContract`、`CompatB b (Sat Lw)`（由 `PESWriter.compatB_sat`）和 `RAcc` 给出的接受。读取后读取器状态仍活着，因为接受的结果不关闭连接。

`PESCorr.pes124`：`aseq P1 P2` 的每条有限运行都有一条双端执行，输入、提交相同，且 SD 安全、有归属。

## PES125：由局部模拟与观察保持构造 OrdCorr

\[
\mathit{SysC}(W,B)\land \mathit{WSim}(W,P_1)\land \mathit{RAcc}(B,P_2)\land \mathit{P2View}(P_2)\Rightarrow \mathit{StateCorr}(\mathit{aseq}\,P_1\,P_2,\ \mathit{CRel})
\]

`PESCorr.pes125_state`：按 `aseq` 的步分情况（`P3ADec.astep_inv`），用 PES124 的两个引理。`StepSim` 要求可见标签相同：左步的标签是 `(Some x, None)`，右步的标签是 `(None, Some o)`，在 `ohide` 下等于双端执行的标签。`P2View` 保证 `o` 等于提交的视图。

`PESCorr.pes125`：`OrdCorr (aseq P1 P2)`，由 `pes118` 得到。

## PES126：从顺序对应恢复 ObsCorr，以及更弱的充分条件

| 定理 | 对参考系统 `Q` 的条件 | 结论 |
| --- | --- | --- |
| `PESCorr.pes126_ord` | `OObsLe Q (aseq P1 P2)` | `OrdCorr Q` |
| `PESCorr.pes126_obs` | `VObsLe Q (aseq P1 P2)` | `ObsCorr Q` |

两者都只是充分条件。`Q` 不必是缓冲组合本身，只要观察包含于一个满足局部义务的缓冲组合。`VObsLe` 弱于 `OObsLe`（`P3Ord.oobsle_vobsle`），所以 `pes126_obs` 对 `Q` 的要求更弱。

## PES127：关闭事件的观察范围（PES-O38 审计）

| 事实 | 定理 |
| --- | --- |
| 在外部观察末尾加一个 `XBClose` 或 `XFClose`，P3 顺序观察 `oseq` 不变 | `PESCorr.oseq_close_blind` |
| 存在一条双端执行，唯一的外部观察是后端关闭；它与初始状态的 `oseq` 相同，后端关闭标志不同 | `PESCorr.pes127_close` |
| 构造出的对应只到达两端都未关闭的状态 | `PESCorr.crel_open` |

适用边界：

- PES119 与 PES129 只迁移顺序观察上的性质。涉及关闭的性质，例如“关闭之后不再提交”，不能经此迁移，因为两条关闭标志不同的执行有相同的顺序观察。
- PES125 的构造只用 `JWrite`、交付、读取三种事件，不构造中止与关闭。所以它给出的对应覆盖“参考系统的每条运行都有未关闭的双端执行”这一方向，与 `OrdCorr` 所需的方向一致。

PES-O38 状态：审计完成，结论是局限仍然存在（OPEN）。要消除它，需要把关闭作为 P3 的可见事件，属于 P3 一侧的模型扩展。

## PES128：不枚举执行的合成实例

`PESCorrEntry` 中的实例：

| 层 | 内容 | 定理 | 前提来源 |
| --- | --- | --- | --- |
| 写出方 `sc_W` | 无状态，总是写 `w_ok` | 定义 | — |
| 读取器 `sc_B` | 无状态的严格解析器 `spec strict` | 定义 | — |
| 前端 Profile `sc_P1`、后端 Profile `sc_P2` | 无状态；`sc_P2` 输出 `qw_view w_ok` | 定义 | — |
| 写出方模拟 | `WSim sc_W sc_P1 sc_mu` | `PESCorrEntry.sc_wsim` | 组件契约 |
| 读取器接受 | `RAcc sc_B sc_P2 sc_mu`（`spec strict` 接受 `w_ok`，余下为空） | `PESCorrEntry.sc_racc` | 组件契约（局部接受存在性） |
| 视图一致 | `P2View sc_P2 sc_mu` | `PESCorrEntry.sc_view` | 观察投影 |
| 系统契约 | `SysC sc_W sc_B qw_ok (fun _ => strict) strict` | `PESCorrEntry.sc_sysc` | 组件契约 + 相容 |
| 实现 | 同步计数器 `sc_sync`，分解为 `sc_I1`、`sc_I2`，满足 `OrdDec` | `PESCorrEntry.sc_dec`、`sc_adec` | 系统结构 |
| 局部精化 | `sc_I1 ⊑ sc_P1`、`sc_I2 ⊑ sc_P2` | `PESCorrEntry.sc_local1`、`sc_local2` | 组件契约（P3） |
| 运行 | 对每个 `k`，`k` 步运行，输入 `k` 个、提交 `k` 个 | `PESCorrEntry.sc_runto`（对 `k` 归纳） | — |
| PES 可观察安全 | `sc_sys` 的每条顺序观察满足 `Guar sc_W` 与 `Causal`；`JSys` 的任何顺序性质迁移；对每个 `k`，观察 `reps k` 存在 | `PESCorrEntry.pes128_instance` | — |
| 内部性质 | 对每个 `k`，有一条输入 `k` 个、提交 `k` 个的双端执行，SD 安全且有归属 | `PESCorrEntry.pes128_state` | — |

与 PES119 实例的区别：

- PES119 实例中的对应由 `si_runs`、`si_corr` 枚举证明，运行长度有界。
- 本实例的对应由 `PESCorr.pes125` 得到，观察长度无界，证明是对 `k` 的归纳。

实例中的组件是抽象合成的，不对应任何产品。

## PES129：接入统一定理

| 定理 | 额外前提（除 `ADecomp`、局部 `KStep` 精化、`SysC`） | 结论 |
| --- | --- | --- |
| `PESCorrEntry.pes129` | `OrdDec`、`WSim`、`RAcc`、`P2View` | `OObsLe I JSys`、`OObsLe I (aseq W Vview)`；`JSys` 的任何顺序性质迁移到 `I`；`Guar`、`Causal` |
| `PESCorrEntry.pes129_vis` | `WSim`、`RAcc`、`P2View` | `I` 的每条顺序观察满足 `Guar`、`Causal` |
| `PESCorrEntry.pes129_state` | `WSim`、`RAcc`、`P2View` | `I` 的每条有限运行有一条输入、提交相同的双端执行，SD 安全且有归属 |

证明把 `PESSysEntry.pes119_ord`、`pes119`、`pes119_state` 实例化在 `Q = aseq P1 P2` 上，并用三个事实填上原来的前提：

- 联合不变量取 `True`（`PESCorrEntry.ajinv_true`）；
- 参考系统一致性取相等关系（`PESCorrEntry.aconf_self`）；
- 对应由 `pes125` 或 `pes125_state` 构造。

PES119 中的 `ObsCorr`、`OrdCorr`、`StateCorr` 假设在这里不再出现。

### 前提来源

| 前提 | 来源 | 由谁提供 |
| --- | --- | --- |
| `WSim`（写出方模拟前端 Profile） | 组件契约 | 前端组件 |
| `RAcc`（读取器接受后端 Profile 消费的写出） | 组件契约（局部接受存在性条件，不由 Profile 契约给出） | 后端组件 |
| `SysC`：`WSContract`、`SContract`、`CompatB` | 组件契约；`CompatB` 是两个组件规范之间的相容 | 前端、后端组件，以及两者的规范 |
| 局部 `KStep` 精化 `I1 ⊑ P1`、`I2 ⊑ P2` | 组件契约（P3） | 组件实现模型 |
| `ADecomp`、`OrdDec` | 系统结构 | 实现系统的组合方式 |
| 参考形状 `aseq P1 P2`（单向 FIFO 缓冲） | 系统结构 | P3 异步系统定理 |
| `P2View`、`mu` | 观察投影：把后端 Profile 的输出、前端 Profile 的消息对到 PES 的视图与写出 | 两个参考模型之间的约定 |
| `jin`、`jout`、`ohide`、`oseq` | 观察投影 | 定义（PES113） |
| 真实程序的行为如 `I1`、`I2`、`W`、`B` | 实现证据 | 本项目之外（PES-O35、P3 的 O9） |

## PES130：汇总与 P3-IV-A 的连接

`PESCorrEntry.pes130_on`：设实现 `I` 在终态域 `D` 上的顺序观察包含于 `aseq P1 P2`，即 `P3PC.OObsLeOn I (aseq P1 P2) D`，并且 PES 的局部义务成立。则：

- `OObsLeOn I JSys D`；
- `I` 在 `D` 上的每条顺序观察都满足 `Guar` 与 `Causal`。

这里不需要 `I` 的异步分解。P3-IV-A 的 `P3PC.conforms_oobs` 由一致性证据给出 `OObsLeOn`，`pes130_on` 把它接到 PES 保证上。

### 一般定理链

\[
\begin{aligned}
&\mathit{crel\_init}\land\mathit{WSim}\land\mathit{RAcc}\land\mathit{P2View}\land\mathit{SysC}\Rightarrow \mathit{StateCorr}(\mathit{aseq}\,P_1\,P_2)\Rightarrow\mathit{OrdCorr}(\mathit{aseq}\,P_1\,P_2)\\
&\mathit{SystemRefinement}(I,\mathit{aseq}\,P_1\,P_2)\land\mathit{OrdCorr}\land\mathit{SysC}\Rightarrow\mathit{ObservableSecurity}(I)
\end{aligned}
\]

- 第一行：`PESCorr.pes125_state`、`PESCorr.pes125`。
- 第二行有两种形式：
  - 经 P3 的异步分解：`PESCorrEntry.pes129`；
  - 经 P3-IV-A 的终态域包含：`PESCorrEntry.pes130_on`。

### 尚待连接的义务

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| PES-O39 | 对应合同的独立构造 | `aseq` 形状已解决（`pes125`）；一般 `Q` 只有 PES126 的充分条件，见 PES-O42 |
| PES-O42 | 不是缓冲组合形状、也不包含于某个满足局部义务的缓冲组合的参考系统 `Q`，例如多连接、响应方向、一个输入产生多个写出 | OPEN |
| PES-O43 | `RAcc` 的接受部分是局部接受存在性条件（PES-F12），需要后端实现证据；`RAcc` 能否弱化（例如允许等待更多输入，或一次读取跨多个写出） | OPEN；必要性没有研究 |
| PES-O44 | P3-IV-A 的实例（`P3PCNgx`）的抽象模型不是 `aseq P1 P2` 形状，输出也不是 PES 的视图。要用 `pes130_on`，还需要从该抽象模型到某个缓冲组合的 `OObsLe`，以及 `WSim`、`RAcc`、`P2View` | OPEN |
| PES-O38 | 关闭事件不在 P3 顺序观察中 | 审计完成（PES127），仍 OPEN |
| PES-O40 | `PESSys.pes112` 的反方向 | UNKNOWN，不变 |
| PES-O41 | 实现系统 `I` 自身状态上的内部性质 | OPEN，不变；`pes129_state` 仍只陈述对应的参考执行 |
| PES-O35 | 实际实现满足组件合同 | EVIDENCE_GAP，不变 |

适用范围：

- 一条连接，请求方向；
- 有限运行，只有安全性质；
- 两组件、单向 FIFO 缓冲；
- 前端每个消息恰好对应一次写出，后端每次读取恰好消费一次写出；
- 合成实例中组件是抽象的。

## 充分、必要与等价

- 单向（充分）：
  - `PESCorr.crel_init`、`crel_left`、`crel_right`；
  - `PESCorr.pes124`、`pes125_state`、`pes125`、`pes126_ord`、`pes126_obs`；
  - `PESCorrEntry.pes129`、`pes129_vis`、`pes129_state`、`pes130_on`。
- 实例：`PESCorrEntry.pes128_instance`、`pes128_state`。
- 见证：`PESCorr.pes127_close` 说明顺序观察不区分关闭与未关闭。它不是安全反例。
- 必要性：`WSim`、`RAcc`、`P2View` 是否必要没有研究（PES-O43）。`OrdCorr` 与 `StateCorr` 之间、`ObsCorr` 与 `OrdCorr` 之间的反方向是 UNKNOWN。
