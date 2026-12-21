# PES-III-A：有状态写出方与双端单连接执行（PES41–PES50）

PES-II-A（[`pes-v2.md`](pes-v2.md)）用一个关系 `F : In → qwrite → Prop` 描述前端，双组件执行 `ExecFB F B ins s t` 只要求执行中的写出与某个输入列表逐项满足 `F`。这个输入列表可以在执行之后补出（`PESWriter.exec_inputs`），与前端的实际运行没有联系。PES-II-B、PES-II-C（[`pes-v3.md`](pes-v3.md)、[`pes-v4.md`](pes-v4.md)）让后端读取器带状态，前端仍是无状态的。

本阶段让写出方也带状态。写出方写成 P3 对象，输入由环境提供（`P3Core.SP`、`P3Core.SRun`）。它和有状态读取器在同一条连接上一起运行，执行本身记录写出方的状态、输入历史和输出历史。在这个执行上证明 SD 安全，并证明每个提交都来自写出方实际运行中对应序号的那次迁移。

新增文件 `theories/PESJoint.v`（49 条定理、引理与推论，全部闭合；`scripts/check-pes.sh`：PES 线合计 188 条）。没有修改任何冻结定义，也没有修改 `PESWriter`、`PESState`、`PESInc`、`P3Core`。

**结论。**

```
WSContract(W, Lw) ∧ SContract(B, prof, b) ∧ CompatB(b, Lw) ∧ JExec(W, B, j :: h)
  ⇒ SDSafeSt(j_es j, map j_es (j :: h))                       SD 结论（与 PES28 相同的陈述）
   ∧ SObs W (j_ins j) (j_outs j)                               记录的输入、输出是写出方的一次运行
   ∧ Attr j                                                     PESJoint.pes48
```

`Attr j`：第 `n` 个提交的消息 `v` 满足：存在初始状态 `w0`、状态 `s`、`s'`，使得 `WRun W w0 (firstn n ins) (firstn n outs) s`（写出方从 `w0` 出发、在前 `n` 个已记录输入上运行到 `s`），`sp_step W s x w s'`，`x` 是第 `n` 个已记录输入，`w` 是第 `n` 个已记录输出，也是第 `n` 个已发送的写出，并且 `qw_view w = v`。这里的输入历史与状态都来自执行记录本身，不是事后补出的。

## PES41：审计 PES18 的无状态假设

PES18 的前端是一个关系 `F`。一个有状态写出方 `W` 对应的最自然的关系是它的**无状态影子**：所有可达状态上输入输出关系的并。

```
WRel W x w := ∃ s s'. WReach W s ∧ sp_step W s x w s'
```

| 性质 | 结论 | 定理 |
| --- | --- | --- |
| 语言上界 | 相同：`WSContract W Lw ⇔ WContract (WRel W) Lw` | `pes41_bound` |
| 运行 ⇒ 影子 | 每次运行的输入、输出逐项满足 `WRel W` | `pes41_sound` |
| 影子 ⇒ 运行 | 不成立 | `pes41_gap` |

`pes41_gap` 的见证是两状态写出方 `ws2`：第一次输入时写 `w_ok`，之后每次写 `w_short`。影子接受写出记录 `[w_short; w_short]`（`Forall2 (WRel ws2) [tt; tt] [w_short; w_short]`），但 `ws2` 的任何运行都不会产生它，`ws2` 的运行只能产生 `[w_ok; w_short]`。

**审计结论。** 只看语言上界时，PES18 的无状态假设没有损失：有状态写出方的契约等价于其影子的契约，所以 PES18 的 SD 结论可以直接用于影子。损失在于归属：PES18 的第二个结论只说明每个提交是“某个可达状态在某个输入上可能写出的内容”。它不说明这个提交来自写出方实际运行的第 `n` 步。`pes41_gap` 表明这两种说法确实不同。PES48 给出第二种（更强的）归属。

## PES42：有状态写出方作为 P3 对象

写出方是 `W : @SP X qwrite`：状态类型、初始状态、迁移 `sp_step W s x w s'`（在输入 `x` 上写出 `w`）。输入类型 `X` 是任意的，与 PES-II-A 相同。

| 定义或定理 | 内容 |
| --- | --- |
| `WRun W s xs os s'` | 从 `s` 出发、在输入 `xs` 上产生输出 `os`、到达 `s'` 的运行（尾部追加形式） |
| `srun_wrun` | `P3Core.SRun W s xs os ⇔ ∃ s'. WRun W s xs os s'`：与 P3 已有的输入供给语义一致 |
| `sobs_wrun` | `SObs W xs os ⇔ ∃ s0 s. sp_init W s0 ∧ WRun W s0 xs os s` |
| `wreach_iff` | 可达状态（`INVCore.Reach`，步为 `P3Core.Step`）恰是某次运行的终点 |
| `wrun_nth` | 第 `n` 个输出来自在前 `n` 个输入上运行到的状态，所用输入是第 `n` 个输入 |

无状态写出方是 `P3Core.of_rel F`，`of_rel_sobs` 说明它的观察恰是 `Forall2 F`。

## PES43：可达状态上的写出方契约

```
WSContract W Lw := ∃ J. (∀ s. sp_init W s → J s)
                       ∧ (∀ s e s'. J s → P3Core.Step W s e s' → J s')
                       ∧ (∀ s x w s'. J s → sp_step W s x w s' → Sat Lw w)
```

形式与 PES22 的读取方合同相同：初始成立、沿迁移保持、蕴含局部条件。局部条件是写出在 `oeq` 下属于 `Lw`，与 PES13 的 `WContract` 相同。

`WOut W` 是所有可达状态能写出的写出组成的集合，即写出方自己的语言。`wscontract_iff`：`WSContract W Lw ⇔ WOut W ⊆ Sat Lw`。`wscontract_live`：契约成立时，每个可达状态的每个输出都在 `Sat Lw` 中。

## PES44：写出历史与实际写出记录

双端执行的状态是记录：

| 分量 | 含义 |
| --- | --- |
| `j_es` | `CompTrace` 的轨迹状态（已发送写出 `s_fwd`、线路尾部、交付、提交、消费位置、两端关闭标志） |
| `j_w` | 写出方状态 |
| `j_r` | 读取方状态 |
| `j_ins` | 写出方已经收到的输入，按顺序 |
| `j_outs` | 写出方已经产生的输出，按顺序 |

`pes44`：对每个双端执行 `JExec W B (j :: h)`：

- `WHist j`：存在初始状态 `w0`，使 `WRun W w0 (j_ins j) (j_outs j) (j_w j)`。写出方的当前状态就是从初始状态在已记录输入上实际运行到的状态。
- `Hist j`：已发送的写出与输出一致。或者 `j_outs = s_fwd` 且线路没有残留字节；或者前端已关闭，`j_outs = s_fwd ++ [w]`，最后一个输出 `w` 被中止，线路尾部是 `w` 的前 `k` 个字节（`k < |w|`）。

推论：`pes44_sobs`（`SObs W (j_ins j) (j_outs j)`）、`pes44_reach`（写出方状态可达）、`pes44_live`（读取方状态是 `Live`）、`pes44_wire`（线路字节是输出字节串联的前缀）。

这些关系是由执行的每一步维持的不变量，不是从最终的写出列表反推出来的。写出步与中止步都恰好是写出方的一次迁移。其余步不改变写出方状态、输入、输出、`s_fwd`、线路尾部和前端关闭标志（`sstep_front`）。

## PES45：局部写出契约推出全局语言上界

`pes45`：在 `WSContract W Lw` 下，从初始状态出发的每次运行的全部输出都在 `Sat Lw` 中。`pes45_wout`：不需要契约时，全部输出都在 `WOut W` 中。`pes45_joint`：在双端执行中，全部输出与全部已发送写出都在 `Sat Lw` 中。

## PES46：写出方与读取方的相容条件

`pes46`：`CompatB b (WOut W) ⇔ ∃ Lw. WSContract W Lw ∧ CompatB b Lw`。

右边是“写出方满足某个契约，并且这个契约与读取方共享的 profile 上界相容”。左边只依赖写出方本身。因此在写出方一侧，`CompatB b (WOut W)` 是这一组合下最弱的相容条件，对应 PES-O10 在写出方一侧的部分。注意方向（PES-F05）：`pes46` 说的是“存在与 `b` 相容的写出方契约上界”与“写出方实际语言与 `b` 相容”等价；写出方契约 `WSContract W Lw` 单独不推出任何相容条件，`PESJointInstance.pesf05_contract_not_compat` 是见证。读取方一侧仍然是 PES28 的共享上界 `b`。

## PES47：双端有状态执行与投影

```
JWrite : sp_step W ws x w ws' → HStep AllW _ s (EWrite w) s'
         → JStep (s, ws, r, ins, outs) (EWrite w) (s', ws', r, ins ++ [x], outs ++ [w])
JAbort : sp_step W ws x w ws' → HStep AllW _ s (EAbort w k) s'
         → JStep (s, ws, r, ins, outs) (EAbort w k) (s', ws', r, ins ++ [x], outs ++ [w])
JBack  : e 不是写出或中止 → SStep B AllW (s, r) e (s', r')
         → JStep (s, ws, r, ins, outs) e (s', ws, r', ins, outs)
```

执行语义没有预设跳的写出语言（`AllW` 接受所有写出），写出范围由写出方决定。后端事件（交付、读取、后端关闭）沿用 `PESState.SStep`，读取时读取器做一次 P3 迁移。

`pes47`：每个双端执行投影（`proj j = (j_es j, j_r j)`）为 `SExec B (WOut W)`。`pes47_sat`：在 `WSContract W Lw` 下投影为 `SExec B (Sat Lw)`。因此读取方一侧的全部已有结论（`pes28`、`pes37`、`pes39`）都适用于双端执行的投影。

## PES48：双端单连接 SD 安全

| 定理 | 前提 | 结论 |
| --- | --- | --- |
| `pes48_wout` | `SContract B prof b`、`CompatB b (WOut W)` | `SDSafeSt` 与 `Attr` |
| `pes48` | `WSContract W Lw`、`SContract B prof b`、`CompatB b Lw` | `SDSafeSt`、`Attr`、`SObs W (j_ins j) (j_outs j)` |
| `pes48_instance` | — | 存在双端执行（写出方每次写 `w_ok`，读取方 `two_req strict`），有两个提交，`SDSafeSt` 与 `Attr` 成立 |

证明链：`pes47` 给出 `SExec`，`pes28` 给出 `SDSafeSt`；`SDSafeSt` 的第一项是提交序列是 `map qw_view s_fwd` 的前缀。`Hist` 把 `s_fwd` 接到写出方的输出列表，`WHist` 把输出列表接到实际运行，`wrun_nth` 取出第 `n` 步的状态与输入。归属的依据是执行中记录的运行，不是 `Forall2 F ins` 的事后匹配。

`pes48_instance` 说明归属结论不是空的：执行中确实有提交。这一实例的写出方是无状态的。有状态写出方的非平凡实例只在 `pes41_gap` 中出现（`ws2` 写出的 `w_short` 与 `strict` 不相容，见 `PESWriter.compat_independent`）。

## PES49：恢复 PES18 与 PES28

| 定理 | 内容 |
| --- | --- |
| `wscontract_of_rel` | `WSContract (of_rel F) Lw ⇔ WContract F Lw` |
| `pes49_lift` | 每个写出属于 `WLang F` 的 `SExec B` 执行都是某个双端执行（写出方 `of_rel F`）的投影 |
| `pes49_fb` | 写出方 `of_rel F`、读取方 `of_parser I` 的双端执行给出 `ExecFB F I ins`，`ins` 是记录输入去掉被中止写出的输入后的前缀 |
| `pes49_of_fb` | 反过来，每个 `ExecFB F I` 执行的轨迹都是某个双端执行的投影（输入记录由提升重新选取，不一定等于原来的 `ins`） |
| `pes49_18` | PES18 的 SD 结论由双端执行推出 |
| `pes49_28` | PES28 由 PES48 推出：取写出方为“可以写出 `L` 中任意写出”的无状态写出方 |

所以双端执行在无状态写出方下与 PES-II-A、PES-II-B 的执行一一对应（轨迹层面），PES48 是 PES18 与 PES28 的共同推广。归属的强度不同：PES18 的归属在 `of_rel F` 下与 PES48 的归属相同，因为无状态写出方只有一个状态。差别只在有状态写出方上出现（PES41）。

## PES50：汇总

```
写出方 W（P3 对象，输入由环境提供）
   │  WSContract W Lw ⇔ WOut W ⊆ Sat Lw                     PES43
   │  WRun / SObs：记录的输入、输出、状态是一次实际运行        PES42、PES44
   ▼
JExec W B ──pes47──> SExec B (WOut W) ──pes28──> SDSafeSt   PES47、PES48
   │                                     └─ pes37 / pes39：P3 增量语义（PES-II-C）
   └─ Hist + WHist + wrun_nth ──> Attr：第 n 个提交 = 实际运行第 n 步的输出   PES48
读取方 B：SContract B prof b；相容：CompatB b (WOut W) ⇔ ∃ Lw. WSContract ∧ CompatB   PES46
无状态特例：of_rel F、of_parser I ⇒ ExecFB；PES18、PES28 是推论                    PES49
```

**充分、必要与等价。** `pes48` 是充分条件。`pes46` 是等价：`CompatB b (WOut W)` 当且仅当存在与 `b` 相容的写出方契约 `Lw`；`WSContract` 本身不推出相容。`pes41_bound` 是等价，`pes41_sound` 是单向，`pes41_gap` 说明反向不成立。`pes49_fb` 与 `pes49_of_fb` 在轨迹层面互逆，但输入记录不一定相同。

**模型表达能力、模型正确性与实现一致性。** 本阶段扩展的是模型的表达能力：有状态写出方可以写进执行语义，执行记录其状态与输入历史。证明的是模型中的安全性与归属。真实前端的写出是否按某个 P3 对象运行，属于实现一致性，是外部义务。

**剩余义务。**

| 编号 | 义务 |
| --- | --- |
| PES-O14 | 已解决：有状态写出方（`WSContract`、`JExec`、`pes48`） |
| PES-O9 | 主要部分不变：写出方的输入类型仍然是任意的，没有接到前端读取客户端请求的那一跳。本阶段解决了其中“输入在执行之后补出”的部分：双端执行记录输入，归属基于记录的运行 |
| PES-O10 | 写出方一侧已解决（`pes46`）；读取方一侧共享上界 `b` 的最弱性不变 |
| PES-O19 | 写出方的输出形状：现在每个输入恰好产生一个写出，且必须写出或中止。不写、把一个输出拆成多次写出、拒绝输入，都需要扩展 `JStep` |
| PES-O20 | 有状态写出方的非平凡安全实例：需要一个各状态写出不同、且都与某个 `b` 相容的写出方（例如按连接历史改变头部的前端模型） |
| PES-O16、PES-O17、PES-O18 剩余部分、PES-O11、PES-O13、PES-O15、PES-O8、PES-O1、PES-O2、PES-O5 | 不变 |

**不说明的事。** 结论只是安全性质与归属，单连接、请求方向。`ws2` 是模型中的审计见证，不是对任何真实实现的断言。
