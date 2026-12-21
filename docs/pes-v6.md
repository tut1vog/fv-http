# PES-III-B：系统契约与执行观察对应（PES51–PES60）

PES-III-A（[`pes-v5.md`](pes-v5.md)）在双端执行 `JExec` 上证明了 SD 安全与写出归属（`PESJoint.pes48`）。那些结论都陈述在**内部执行**上：轨迹状态、两个组件的状态、线路上的字节。本阶段固定系统在有限执行前缀上向外部展示的内容（外部观察），证明哪些保证经过观察投影后仍然成立，并说明哪些内部事实不能从观察恢复。

新增文件 `theories/PESObs.v`（34 条定理与引理，全部闭合；`scripts/check-pes.sh`：PES 线合计 233 条）。没有修改任何冻结定义（Profile v1/v2、ES v1.0 及 ES-FINAL 的策略、SD v1.0、INV v1.0、IL v1.0）。

**结论（目标定理的形式）。**

```
SysC(W, B, Lw, prof, b)              系统契约：WSContract W Lw ∧ SContract B prof b ∧ CompatB b Lw
∧ JExec W B (j :: h)                 执行合同：双端执行（ES 迁移规则 + 组件迁移）
∧ O = ohist (j :: h)                 对应：O 是这条执行的外部观察
⇒ Guar O ∧ Causal O                  可观察保证（只用 O 中保留的信息）          PESObs.pes55
```

`Guar O`：写出方在 `O` 中观察到的输入序列上有一次运行，其输出的视图延伸了 `O` 中观察到的提交序列。`Causal O`：`O` 的每个前缀中，提交数不超过输入数。两者都只引用观察中保留的信息（输入、提交），不引用内部字节、位置或组件状态。`PESObs.pes59` 把内部结论（`SDSafeSt`、`Attr`）、对应（`ohist` 保留输入与提交）和可观察保证放在同一个入口。

## PES51：已有执行的系统边界与观察对象

| 执行 | 系统边界 | 内部状态 | 已有结论的观察对象 |
| --- | --- | --- | --- |
| `PESH1.ExecH1`（PES-I） | 写出语言 `L` 之内的任意前端 + 线路 + 一个读取器 | 轨迹状态 | 提交序列与消费位置（`SDSafeH1`） |
| `PESState.SExec`（PES-II-B） | 同上，读取器带状态 | 轨迹状态 + 读取器状态 | 同上（`SDSafeSt`） |
| `PESJoint.JExec`（PES-III-A） | 写出方（含输入）+ 线路 + 读取器 | 轨迹状态 + 两个组件状态 + 输入、输出历史 | 内部：`SDSafeSt`、`Attr`、`SObs` |
| `ESFinal.es_final`（ES-FINAL） | HTTP/2 客户端连接 → 代理（两条路径）→ HTTP/1.1 后端 | ES350 的联合状态 | `EndToEndSafe`（按路径定义），每流至多一次交付 |

审计结论：PES 之前的结论都没有区分“内部”与“外部”。`SDSafeSt` 的前缀性质讲提交与已发送写出的关系，已发送写出是接口事件，不是系统外部能看到的事件。ES-FINAL 的 `EndToEndSafe` 在 ES350 的联合状态上陈述，同样不是外部观察上的谓词。本阶段只处理 `JExec` 的边界，ES-FINAL 的外部观察投影仍是 PES-O2。

## PES52：内部事件、接口事件与外部观察

| 事件 | 层次 | 在 `ohist` 中 |
| --- | --- | --- |
| 写出方取得一个输入 | 外部（系统前沿） | `XIn x` |
| 写出方状态迁移、产生输出 `w` | 内部 | 不出现 |
| `EWrite w`、`EAbort w k`：写出方把输出交给线路 | 接口（写出方 ↔ 连接） | 只出现其输入 `XIn x`；中止时另有 `XFClose` |
| `EDeliver d`：字节到达后端 | 接口（连接 ↔ 读取方） | 不出现 |
| 读取：等待更多输入 | 内部 | 不出现 |
| 读取：接受，提交消息 `v` | 外部（后端应用看到的请求） | `XCommit v` |
| 读取：拒绝；`EBClose` | 外部（连接关闭） | `XBClose` |
| 读取器状态迁移 | 内部 | 不出现 |

定义：`PESObs.xo`（四种外部观察）、`PESObs.xobs j j'`（一步新增的观察，由前后两个状态计算：新取得的输入、新的前端关闭、新的提交、新的后端关闭）。

## PES53：有限前缀上的外部观察投影

`PESObs.ohist h`：执行前缀 `h`（新状态在前）的外部观察，逐步拼接 `xobs`。执行前缀本身是有限的，不要求它结束，也不补出输入结束。这与 PES-II-C 的约定一致。

## PES54：投影保留与隐藏的信息

`PESObs.pes54`：对每个 `JExec W B (j :: t)`：

| 保留 | 等式 |
| --- | --- |
| 输入序列（含顺序） | `ins_of (ohist) = j_ins j` |
| 提交序列（含顺序） | `commits_of (ohist) = s_got (j_es j)` |
| 前端关闭 | `fcl_of (ohist) = s_fclosed (j_es j)` |
| 后端关闭 | `bcl_of (ohist) = s_bclosed (j_es j)` |

`PESObs.jstep_shape`：一步只增加输入或只增加提交，不会两者都增加；两个关闭标志都是单调的。因此 `ohist` 中输入与提交的交错顺序就是它们在执行中发生的顺序。

| 隐藏 | 依据 |
| --- | --- |
| 写出方的输出与状态 | 一般情况下不可恢复；写出方确定时可恢复（PES56） |
| 线路字节、交付量、消费位置 | `pes56_nonunique`：两条执行观察相同、交付量不同 |
| 中止点 `k` | 观察中只有 `XFClose` |
| 读取器状态 | 不在观察中；本阶段没有给出由观察确定它的条件 |
| 身份（哪个输入对应哪个提交） | 观察中没有直接给出；在系统契约下由 `Guar` 的序号对应给出（PES55） |

## PES55：内部执行到外部观察的可靠性

`PESObs.pes55`：`SysC W B Lw prof b ∧ JExec W B (j :: h) ⇒ Guar (ohist (j :: h)) ∧ Causal (ohist (j :: h))`。

证明链：`pes54` 把观察中的输入与提交换成执行中的 `j_ins` 与 `s_got`；`pes44` 给出写出方在 `j_ins` 上的运行（`SObs`）；`pes48` 的 `SDSafeSt` 给出 `s_got` 是 `map qw_view s_fwd` 的前缀，`Hist` 把 `s_fwd` 接到写出方的输出（`got_outs`）。`Causal` 对执行归纳：每一步只增加一种观察，而每个状态上提交数不超过输入数（`got_outs` 的第二部分）。

**只说明保留的信息。** `Guar` 的输出序列 `os` 是存在量化的，没有声称观察者能看到它；`Causal` 只讲计数与顺序。SD 的位置、来源与边界结论（`SDSafeSt` 的后四项）留在内部，没有被说成可观察的性质。

**方向。** 这是单向的可靠性：从内部执行和系统契约推出观察上的性质。观察满足 `Guar ∧ Causal` 不推出存在满足系统契约的执行，更不推出实现精化。

## PES56：非唯一性与可辨识条件

| 定理 | 内容 |
| --- | --- |
| `PESObs.pes56_nonunique` | PES-F04 系统（`wh`、`two_req strict`）的两条执行 `[j1; j0]`、`[j2; j1; j0]` 有相同的外部观察 `[XIn tt]`，但最后状态的交付量不同。外部观察不能唯一恢复内部执行 |
| `PESObs.pes56_ident` | 写出方确定（`WDet`：初始状态唯一、迁移是函数）时，观察相同的两条执行有相同的输入、提交、关闭标志、写出方输出与写出方状态 |

`WDet` 是可辨识写出方一侧的充分条件，没有证明它是必要的。交付量与位置在 `WDet` 下仍然不可辨识：`pes56_nonunique` 中的写出方满足 `WDet`（`PESObs.wh_det`）。读取器状态在 `WDet` 下是否可辨识，本阶段没有回答（PES-O22）。

## PES57：执行策略假设与组件合同的分层

| 层 | 假设 | 位置 | 性质 |
| --- | --- | --- | --- |
| 执行策略（单跳 ES） | 前端中止即关闭连接 | `CompTrace.SAbort` | 迁移规则的一部分，不是组件合同 |
| | 交付是线路的前缀，按序到达 | `CompTrace.SDeliver` | 同上 |
| | 读取需要更多输入时读取器状态不变；只有继续读取的输出才迁移 | `PESState.SRead` | 同上（PES-II-B 的约定） |
| | 写出方每个输入一次迁移，输出全部写出或中止 | `PESJoint.JStep` | 同上（PES-O19） |
| 执行策略（ES-FINAL） | 扣留、部分写入后关闭、新连接代；无重试；一代一个未回答请求 | ES350、`c_lim` | 冻结的 ES 策略，本阶段不修改 |
| 组件合同 | 写出方：`WSContract W Lw` | `PESJoint` | 写出方的性质 |
| | 读取方：`SContract B prof b`（逐状态 `PContract`） | `PESState` | 读取方的性质 |
| | ES-FINAL：`E2EContracts` 中的组件项（第 5、8–11、14、15 项等） | `ESE2E` | 单组件性质 |
| 组合条件 | `CompatB b Lw` | `PESH1` | 写出方上界与读取方上界之间的关系 |
| | ES-FINAL：`E2EContracts` 中的组合项（第 1、2、4、6、7、13、16 项） | `ESE2E` | 两个组件之间的关系 |
| 环境 | 客户端信息响应判定（第 3 项） | `ESE2E` | 系统外部 |

分层的作用：PES55 只用到单跳执行策略、两个组件合同与一个组合条件；它不依赖 ES-FINAL 的策略。合同之外的执行（不满足 `SysC`）不被定义为违反安全性质，定理对它们不作声明。

## PES58：系统契约到 ES 执行合同的条件迁移

`PESObs.pes58`：在 `SysC` 下，对执行经过的每个读取器状态 `r`，存在读取函数 `M` 使 `Graph B r M`、`PContract M b`，并且 `impl_mr M` 满足 ES 的读取器合同：`faithful_tr`、`accept_stable`、`NoDiscard`（语言为 `Sat Lw`）；同时所有已发送写出都在 `Sat Lw` 中。

这是 `E2EContracts` 第 4、5 项（`c_faithful`、`c_stable`）形状的合同逐状态成立，是条件迁移：

- 条件：`SysC`。
- 范围：单跳、单连接、请求方向；每个状态各自的读取函数，而不是 `E2EContracts` 中固定的 `mr`。
- 未建立：迁移到 ES-FINAL 的合同记录本身。`E2EContracts` 的读取器是固定函数，有状态读取器要接进去，需要 ES-FINAL 的读取器参数允许随状态变化，而这会改动冻结的接口，本阶段不做。

## PES59：统一证明入口

```coq
Theorem pes59 Lw prof b j h : SysC W B Lw prof b -> JExec W B (j :: h) ->
  (SDSafeSt (j_es j) (map j_es (j :: h)) /\ Attr W B j) /\                         (* 内部 *)
  (ins_of (ohist (j :: h)) = j_ins j /\ commits_of (ohist (j :: h)) = s_got (j_es j)) /\ (* 对应 *)
  Guar (ohist (j :: h)) /\ Causal (ohist (j :: h)).                                (* 可观察 *)
```

三部分分开陈述：内部结论只在内部对象上，可观察保证只在观察上，对应部分说明两者通过哪些信息相连。

## PES60：汇总

```
系统契约 SysC ──pes58──> 逐状态 ES 读取器合同（faithful_tr、accept_stable、NoDiscard）
     │
     ├─ pes48 ──> 内部：SDSafeSt、Attr
     │
JExec ──ohist──> 外部观察 O ── pes54：O 保留输入、提交、关闭及其顺序
     │                      └─ pes56_nonunique：O 不确定交付、位置、读取器状态
     └─ pes55 ──> Guar O ∧ Causal O（只在 O 保留的信息上）
写出方确定（WDet）──pes56_ident──> O 确定写出方输出与状态
```

**充分、必要与等价。** `pes55`、`pes58`、`pes59` 都是充分条件（单向）。`pes54` 是等式（对应）。`pes56_ident` 是充分条件，没有证明 `WDet` 必要。`pes56_nonunique` 是反例：外部观察一致不推出内部执行一致。

**不能推出的东西。** 外部观察一致不推出实现精化；观察满足 `Guar` 不推出系统契约成立；SD 的位置与来源结论没有被移到观察上。

**模型表达能力、模型正确性与实现一致性。** 外部观察是模型中系统边界上的事件，不是网络抓包，也不是任何实现的日志。真实系统的输入、提交与关闭是否与 `xo` 对应，是实现证据的问题。

**剩余义务。**

| 编号 | 义务 |
| --- | --- |
| PES-O2 | 不变：ES-FINAL（ES350 两条路径）的外部观察投影。本阶段只为 `JExec` 定义了投影 |
| PES-O22 | 新增：读取器状态的可辨识条件（类似 `WDet` 的读取方条件，及其与 `Graph` 的关系） |
| PES-O23 | 新增：有状态读取器接入 ES-FINAL 的合同记录（`E2EContracts` 的固定 `mr`、`bp`），需要不改动冻结接口的包装方式 |
| PES-O24 | 新增：观察上的完整性方向，即由满足 `Guar ∧ Causal` 的观察构造执行（需要读取方的可实现性前提） |
| PES-O9、PES-O19、PES-O21 及其余 | 不变 |

**不说明的事。** 单连接、请求方向；只有安全性质，没有活性；外部观察的定义是本项目对系统边界的选择，换一种边界（例如把交付视为可见）需要重新证明 PES54–PES56。
