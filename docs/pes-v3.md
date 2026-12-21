# PES-II-B：有状态读取器合同（PES21–PES30）

PES-I（[`pes-v1.md`](pes-v1.md)）与 PES-II-A（[`pes-v2.md`](pes-v2.md)）的统一定理都假定后端在每次读取时用**同一个**读取器 `impl_mr I`：`PESH1.ExecH1 I L` 就是固定读取器下的 `SDMsg.Exec`。PES-II-B 让读取器带状态。状态机用 P3-I 的接口给出（`P3Core.SP`，HTTP 事件见 `P3Embed.HP3`）。本阶段证明：只要可达状态都满足 Profile v1 的局部契约，并且整个执行共用一个 profile 上界与相容条件，执行就满足与 PES09 相同的 SD 结论。

新增文件 `theories/PESState.v`（44 条定理、引理与推论，全部闭合，`scripts/check-pes.sh`：PES 线合计 89 条）。没有修改任何冻结定义（Profile v1/v2、ES v1.0、INV v1.0、SD v1.0、IL v1.0），也没有修改 `PESH1`、`PESWriter`、`P3Core`、`P3Embed`。没有新建 LTS：读取器状态的可达集合就是 P3-I 的 `Live`（`INVCore.Reach`），执行的每一步都是已有的 `CompTrace.Step`。

**结论。**

```
SContract(P, prof, b) ∧ CompatB(b, L) ∧ SExec(P, L, E)  ⇒  SDSafeSt(E)              PESState.pes28
WContract(F, Lw) ∧ SContract(P, prof, b) ∧ CompatB(b, Lw) ∧ SExec(P, WLang F, E) ∧ 输入记录
  ⇒ SDSafeSt(E) ∧ 每个提交都是 F 在同一序号输入上的输出的视图                         PESState.pes29_writer
```

`SContract` 只约束每个状态的读取器满足哪个 Profile 契约，不包含 `SDSafeH1` 或任何执行层面的结论。SD 结论由证明推出。

**与 P3-II-B 的关系。** PES21–PES26 只用到 P3-I 的接口（`SP`、`CStep`、`Live`、`phase`、`keep1`、`of_parser`）。PES27–PES29 的执行语义按下面的约定写成：读取需要更多输入时读取器状态不变；只有在输出允许继续读取时（`goes_on hcont`）才迁移到新状态。这一约定与 P3-I 的 `Run` 一致：`Run` 在 `cont` 拒绝的输出处结束。缓冲区与连接生命周期仍沿用 `CompTrace` 的语义。P3-II-B 给出增量事件、有状态精化与缓冲语义之后，需要把 `SExec` 与之对齐（PES-O12）。这里的最终陈述以 P3-I 接口为准。

## PES21：审计 PES09、PES18 对无状态读取器的依赖

| 位置 | 依赖 |
| --- | --- |
| `PESH1.ExecH1 I L` | `SDMsg.Exec … (impl_mr I)`：读取器是执行的**参数**，每次读取都调用同一个函数 |
| `PESH1.pes09_h1` | `pes_faithful`、`pes_stable` 作用在这一个函数上，然后由 `ILSD.sd_safe_me` 得到结论。`sd_safe_me`、`SDMsg.exec_ends`、`SDTransChain.exec_hop_si` 都以 `Exec` 中的固定读取器为前提 |
| `PESWriter.ExecFB`、`PESWriter.pes18` | 第一个合取项就是 `ExecH1 B (WLang F)`，依赖相同 |
| `CompTrace.inv_step` | 只在单步上使用读取器（`faithful_tr mr`、`accept_stable mr`）。这是本阶段可以复用的部分 |
| `ImplContract.Contract` | 契约中的 `choice : bytes -> Profile` 允许参考 profile 随**输入**变化，但不能随连接历史变化 |

| 定理 | 内容 |
| --- | --- |
| `PESState.pes21_not_h1` | `two_req strict` 在第一个请求后保持连接，在第二个请求后关闭连接（每条连接最多两个请求）。它的一次执行两次读取同样的字节（`w_ok`），第一次 `close = false`，第二次 `close = true`。这次执行的投影对任何 `I` 和任何写出语言 `L'` 都不是 `ExecH1 I L'` |
| `PESState.pes21_not_fb` | 因此对任何前端 `F`、后端 `B`，它也不是 `ExecFB F B` |

**审计结论。** PES09 与 PES18 的前提无法描述这类执行，结论也就不覆盖它们。但证明中真正用到读取器的只有单步引理与提交位置的计算，所以可以按状态替换读取器，不需要新的执行语义。

## PES22：有状态读取方的契约与可达状态

| 定义 | 内容 |
| --- | --- |
| `PESState.Graph P s M` | 状态 `s` 的每个转移都按解析器 `M` 给出输出：`sp_step P s x o s' ⇒ M x = o` |
| `PESState.LocalC P prof s` | 存在 `M`，`PContract M (prof s)` 且 `Graph P s M`：状态 `s` 的读取器是一个满足 Profile v1 实现契约（含良构）的实现，参考 profile 为 `prof s` |
| `PESState.SLive P` | `P3Core.Live hcont P`：从初始状态经继续读取的步（`CStep`）可达 |
| `PESState.SContract P prof b` | 存在 `J`：`Init ⇒ J`；`J ∧ CStep ⇒ J`；`J ⇒ LocalC ∧ PBelow (prof s) b` |

合同形式与草案一致：先给出 `Init(s) ⇒ Inv(s)`、`Inv(s) ∧ Step(s, e, s') ⇒ Inv(s')`、`Inv(s) ⇒ LocalContract(s)`，再由 PES24 得到 `Reachable(s) ⇒ LocalContract(s)`。

## PES23：读取状态与参考 Profile 的关系

| 对象 | 内容 |
| --- | --- |
| `prof : sp_st P -> Profile` | 状态到参考 profile 的映射。不同状态可以对应不同的 profile |
| 状态间的转换约束 | `J` 在 `CStep` 下保持。`PESState.Tighten`（继续读取的步不放宽 profile）是一个具体约束 |
| 整个执行共享的组合条件 | 一个上界 `b`：每个可达状态 `PBelow (prof s) b`，并且 `CompatB b L` |
| `PESState.tighten_below` | `Tighten prof` 加上初始状态在 `b` 之下，推出所有可达状态在 `b` 之下：共享条件化归到初始状态 |

共享条件只要求一个上界 `b`，不要求各状态的 profile 相同。原因是 `CompatB b L` 已经对 `b` 之下的**所有** profile 成立：一旦某个状态的读取器接受了写出后接任意字节，它读出的请求和剩余字节就与状态无关。状态只影响接受、拒绝、等待以及是否关闭连接。

## PES24：局部契约的不变量保持

| 定理 | 内容 | 类型 |
| --- | --- | --- |
| `PESState.scontract_live` | `SContract ⇒ ∀ s, SLive s ⇒ LocalC s ∧ PBelow (prof s) b` | 由 `INVCore.ind_invariant` |
| `PESState.scontract_iff` | `SContract ⇔ ∀ s, SLive s ⇒ LocalC s ∧ PBelow (prof s) b` | 等价（反方向取 `J := Live`） |

归纳形式没有比“所有可达状态满足局部契约”更强或更弱，只是更容易验证：给出一个归纳不变量即可，不必枚举可达状态。

## PES25：可达状态上的读取忠实性

| 定理 | 内容 |
| --- | --- |
| `PESState.live_faithful` | 可达状态 `s` 有 `M`，`Graph s M`，`PContract M b`，并且 `impl_mr M` 满足 `faithful_tr`、`accept_stable`、`NoDiscard` |
| `PESState.live_reads` | 可达状态的一次转移如果接受 `L` 中的写出后接 `y`，就读出该写出的视图，剩余字节恰为 `y` |

证明由 `PESWriter.pcontract_up` 把 `prof s` 放宽到 `b`，再使用 PES-I 的 `pes_faithful`、`pes_stable`、`pes_nodiscard`。

## PES26：状态变化下的接受稳定性

| 定理 | 内容 |
| --- | --- |
| `PESState.live_accept_stable`、`PESState.live_reject_stable` | 同一可达状态内，对 `x` 接受（拒绝）则对 `x ++ z` 以相同方式接受（拒绝） |
| `PESState.keep1_contract`、`PESState.two_req_contract` | `P3Embed.keep1 q`（第一个请求后拒绝一切）与 `two_req q` 满足 `SContract`，参考 profile 恒为 `q` |
| `PESState.cross_state_unstable` | `keep1 strict` 在一个可达状态接受 `w_ok`，在另一个可达状态拒绝同样的字节：**跨状态的接受不稳定**，契约也不要求它稳定 |
| `PESState.sstep_state` | 执行中读取器状态只在输出允许继续读取的读取步上改变；等待（`ONeedMore`）、拒绝、关闭连接的接受都保持状态 |

**附加前提。** 证明只需要单个状态内的稳定性，而不需要跨状态稳定性。稳定性用在一次读取上：在已到达的字节上做出的决定，与在整个载体上做出的决定一致。等待更多输入时状态不变，等待前后的读取由同一个读取器完成，因此单状态内的稳定性已经足够。如果允许在 `ONeedMore` 上改变状态，等待后读取的状态就不在 `Live` 中（`Live` 只沿继续读取的步），需要把可达集合扩展到包括等待步，本阶段不讨论这种情况。

## PES27：有状态执行与 H1 执行语义的对应

| 定义 / 定理 | 内容 |
| --- | --- |
| `PESState.SStep`、`PESState.SExec` | 执行状态是 `CompTrace` 的轨迹状态加读取器状态。非读取事件是 `CompTrace.Step`。读取在已到达的字节 `avail` 上做一次 P3 转移，读取器输出 `o`，轨迹状态按 `CompTrace.Step` 在读取器 `omr o` 下前进；输出允许继续读取时读取器状态迁移，否则不变 |
| `PESState.sexec_live` | 执行中出现的每个读取器状态都是 P3 对象的可达状态（`Live`） |
| `PESState.hstep_ext` | `CompTrace.Step` 只在读取事件、且只在 `avail` 上查看读取器 |
| `PESState.sstep_h1` | 每一步都投影为当前状态的读取器 `impl_mr M` 下的一个 `CompTrace.Step` |
| `PESState.pes27` | 在 `SContract` 下，执行的每一步都是已有 H1 语义的一步，所用读取器满足当前状态参考 profile 的 `PContract` |

有状态执行的投影因此是 H1 轨迹语义的一次运行，只是读取器可以在读取之间更换。`pes21_not_h1` 表明，这样的运行一般不是任何固定读取器的运行。

## PES28：有状态读取方的单跳 SD 安全

```coq
Theorem pes28 P prof b L (C : SContract P prof b) (Cb : CompatB b L) s r t :
  SExec P L ((s, r) :: t) -> SDSafeSt s (map fst ((s, r) :: t)).
```

| 定义 / 定理 | 内容 |
| --- | --- |
| `PESState.SDSafeSt s h` | 提交是写出视图的前缀；`ProvFree P_h1`；`HopSI`、`Exclusive`、无 `BoundaryViolation`。三者都在消费记录 `recf h` 上，跳为 `Hop (h1_w (ends …)) (h1_r recf recf)` |
| `PESState.commit_exact` | 读取器忠实、稳定且不丢弃时，一次提交恰好消费到下一个写出的末尾 |
| `PESState.step_facts`、`PESState.sexec_facts` | 沿执行归纳：`CompTrace.Inv` 成立（每一步用当前状态的读取器调用 `CompTrace.inv_step`），读取器状态可达，第 `j` 个消费记录等于第 `j` 个写出的末尾 |
| `PESState.facts_sd` | 只由记录事实推出 `ProvFree`、`HopSI`、`Exclusive`、无 `BoundaryViolation`（与 `SDTransChain.exec_hop_si`、`exec_hop_excl` 相同的论证，但不以固定读取器的 `Exec` 为前提） |
| `PESState.pes28_boundary` | 连接打开时读取方停在写出边界上 |
| `PESState.pes28_two_req` | PES21 的执行（`two_req strict`、写出 `w_ok`）是 `pes28` 的实例：前提可满足，结论非空 |
| `PESState.pes29_writer` | PES18 的有状态版本：前端写出方契约加有状态后端契约 |

**为什么用消费记录。** PES09 的 `SDSafeH1` 用消息记录 `recm (me_rem (impl_mr I))`，它依赖一个固定读取器。有状态执行没有这样一个函数。`NoDiscard` 使每次提交的消费恰好等于消息长度，因此 PES28 直接在消费记录上陈述。PES29 证明，在无状态情况下两者一致。

## PES29：无状态特例与兼容性

| 定理 | 内容 | 类型 |
| --- | --- | --- |
| `PESState.stateless_exec` | `SExec (of_parser I) L h ⇒ ExecH1 I L (map fst h)` | 一个方向 |
| `PESState.exec_stateless` | `ExecH1 I L h ⇒ SExec (of_parser I) L (map (·, tt) h)` | 另一个方向 |
| `PESState.pes29` | `PContract I b ⇔ SContract (of_parser I) (fun _ => b) b` | 等价 |
| `PESState.pes29_sd` | `ExecH1 I L (s :: t) ∧ SDSafeH1 I s t ⇒ SDSafeSt s (s :: t)` | PES09 的结论蕴含 PES28 的结论 |
| `PESState.pes29_via_pes28` | `PContract I b ∧ CompatB b L ∧ ExecH1 I L (s :: t) ⇒ SDSafeSt s (s :: t)`：PES09 的安全结论可以经有状态定理得到 | 兼容 |
| `PESState.pes29_writer` | `pes18` 的读取方换成有状态契约后仍成立 | 推广 |

P3-I 的嵌入 `P3Embed.of_parser` 因此在执行层面保守：无状态 profile 的有状态执行恰好是原来的执行，有状态契约恰好是原来的契约。Profile v2 的扩展契约（`PESH1.pes09_ext`）可以按同样方式逐状态使用，本阶段没有单独陈述（PES-O13）。

## PES30：汇总

**证明依赖。**

```
P3 对象 P（P3-I：SP、CStep、Live）
  │ SContract（Init ⇒ J，J 在 CStep 下保持，J ⇒ LocalC ∧ prof ≤ b）
  ▼ scontract_live（INVCore.ind_invariant）
可达状态都有 PContract M (prof s)，prof s ≤ b
  │ pcontract_up，PES-I 的 pes_faithful / pes_stable / pes_nodiscard（CompatB b L）
  ▼ live_faithful
每个可达状态的读取器忠实、稳定、不丢弃
  │ sstep_h1：每一步是该状态读取器下的 CompTrace.Step
  │ CompTrace.inv_step（单步），commit_exact
  ▼ sexec_facts
CompTrace.Inv ∧ 消费记录 = 写出末尾
  │ facts_sd（SDCarrier.h1_no_desync_provfree，SDConsolidate.bv_excl）
  ▼ pes28
SDSafeSt
```

**充分、必要与等价。** `scontract_iff`、`pes29` 和执行对应（`stateless_exec` 加 `exec_stateless`）是等价。`pes28`、`pes29_writer` 是充分条件。`cross_state_unstable` 表明跨状态的稳定性不是必要条件。`pes21_not_h1` 表明有状态执行在执行层面严格多于无状态执行。本阶段没有证明 `SContract` 是安全所必需的条件：拒绝一切的读取器满足它，许多不满足它的读取器也可以是安全的。

**模型表达能力、模型正确性与实现一致性。** `pes21_not_h1` 是关于模型表达能力的结论。`pes28` 是关于模型正确性的结论：满足合同的模型执行是安全的。真实程序是否表现为这样一个 P3 对象，以及每个状态的读取器是否满足 Profile v1 契约，是实现一致性问题，属于外部义务（O9），本阶段不讨论。

**剩余义务。**

| 编号 | 义务 |
| --- | --- |
| PES-O11 | 非确定的读取器状态：`Graph` 要求每个状态的读取是一个函数。非确定的 P3 对象需要先精化到确定对象（P3-II-A 的行为精化），再判断精化是否保持 `SContract` |
| PES-O12 | 与 P3-II-B 对齐：增量事件、有状态精化、缓冲与连接生命周期语义给出后，证明 `SExec` 的读取步与之对应，必要时把等待步纳入可达集合（PES26） |
| PES-O13 | Profile v2 扩展契约的逐状态版本：`LocalC` 中的 `PContract` 换成 `PContractExt`，需要残差读取器在残差类上同读（与 `pes09_ext` 相同的前提） |
| PES-O14 | 有状态的写出方：前端的写出依赖连接历史（P3 的 `SRun`、`P3Core.table`）时，`WContract` 的形式与 `CompatB` 的对应 |
| PES-O15 | 局部契约的最弱性：只在执行实际经过的状态上要求局部契约是否足够，以及 `Live` 中有哪些状态在 `L` 的写出下不可能到达 |
| PES-O9、PES-O8、PES-O10、PES-O1、PES-O2、PES-O5 | 不变 |

**不说明的事。** 结论只是安全性质：拒绝一切的读取器满足全部前提，从不提交。这里只讨论单连接、请求方向，读取器状态只属于这一条连接。`two_req`、`keep1` 是 P3 模型中的见证，不是对任何真实实现的断言。
