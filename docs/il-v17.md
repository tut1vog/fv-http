# 互操作语言 IL-V-A（IL161–IL170）：IL 与 ES 执行语义的连接

源文件：`theories/ILExec.v`（导入 `CompTrace`、`CompInst`、`InstH1`、`ESObs`、`ESObsDec`、`ILCore`、`ILProfile`，不修改它们）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

IL 的结论关于一个写出与它之后的任意后缀，由一个接收者（`ReqFwd.backend`）读取。ES 的结论关于运行：前端写出，字节分批送达，后端读取已到的字节，然后等待、拒绝，或提交一个请求并可能关闭连接；尝试、逻辑请求与重试在此之上（`CompTrace`、`ESRetryConc`、`ESObs`、`ESObsDec`）。本轮没有在 IL 中重新定义执行语义：ES 一侧全部是现有定义与定理，实例化为 `A := byte`、`W := qwrite`、`wb := qw_bytes`、`view := qw_view`、`R := eq`，写出类 `P` 取一个 IL 语言。

| 问题 | 结论 | 定理 |
| --- | --- | --- |
| 接口审计 | 现有嵌入 `be_mr` 把 IL 的 `None` 变成拒绝、关闭标志置为假；空输入上 `be_mr (be_spec q)` 拒绝，而 `spec_view_mr q` 等待 | `ILExec.be_mr_audit` |
| 接收者投影 | `pkeep` 保留剩余、丢弃关闭标志；`pclose` 把关闭读作「无剩余」；`pkeep (spec_view_mr q) = be_spec q`；`be_mr ∘ pkeep` 恰好清除关闭标志并把等待变成拒绝 | `ILExec.keep_spec`、`ILExec.be_mr_keep`、`ILExec.keep_norm` |
| 投影丢失的信息 | 投影相同的两个读取器，空连接上的第一次读取一个关闭连接、一个保持原状 | `ILExec.proj_exec_split` |
| 写出与观察 | 写出序列的载体就是 `qstream`；完整请求读取器（`R := req_sim`）的忠实性投影到 IL 观察；反方向不成立 | `ILExec.carrier_qstream`、`ILExec.faithful_vmap`、`ILExec.vmap_not_lift` |
| 接受性桥 | `pkeep` 或 `pclose` 下的 Strong（因而 Persistent）推出 `AccAll`；`AccAll` 严格更弱，只涉及裸写出 | `ILExec.strong_accall`、`ILExec.strong_accall_close`、`ILExec.fam_accall`、`ILExec.accall_not_strong` |
| 精确桥 | ES 合同（`faithful_tr ∧ accept_stable ∧ AccAll`）⇔ `pkeep` 下的 `CompatP ∧ accept_stable`；所以在 `WF` 与稳定性下，`ILp` 是 ES 合同成立的最大写出类 | `ILExec.es_contract_iff`、`ILExec.es_contract_greatest`、`ILExec.fam_es_contract` |
| Weak 层 | `faithful_tr` ⇔ `WF ∧ pclose` 下的 `ILw ∧ CloseOK`（关闭标志诚实）；没有 `CloseOK` 时即使 Strong 也不推出忠实 | `ILExec.faithful_iff_weak`、`ILExec.drain_strong_not_faithful` |
| 反向桥 | ES 合同推出 `pclose` 下的 Strong | `ILExec.es_contract_strong_close` |
| 执行保持 | IL Persistent + 稳定性 ⇒ 每个可达状态的前缀不变式与边界不变式；O2 级有精确的可执行重试策略；AMO 可靠的策略不超出 `SafeRetry`；RFC profile 在 `qw_ok` 上的实例由 `ok_pers_spec` 重新得到 | `ILExec.il_trace_safe`、`ILExec.il_trace_safe_w`、`ILExec.il_exec_o2`、`ILExec.il_amo_safe`、`ILExec.spec_il_trace`、`ILExec.spec_il_exec_o2` |
| 关闭语义 | 在稳定性下，`pclose` 持久 ⇔ `pkeep` 持久且从不关闭；总是关闭的 RFC 读取器满足 ES 合同与 `pkeep` 下的 `ILp`，但每次运行至多提交一个请求 | `ILExec.pers_close_noclose`、`ILExec.pers_close_iff_stable`、`ILExec.cl_at_most_one`、`ILExec.cl_not_pers_close`、`ILExec.cl_contrast` |
| 假设审计 | 稳定性、`CloseOK`、后缀接受、不关闭四项各自不可省略 | `ILExec.unstable_pers`、`ILExec.rej_faithful_stable`、`ILExec.assumption_audit` |

汇总：`ILExec.exec_closure`。

**语言兼容与执行完整性分开陈述。** 语言兼容是 IL 的 `CompatX`/`ILX`，只关于单个写出与任意后缀。执行完整性是 ES 的不变式（`CompTrace.trace_prefix`、`trace_boundary`）与重试安全（`ESObsDec.es_exec_o2`、`es_amo_safe`），关于任意交错的运行。后者由前者推出，需要额外合同：

| 层 | 额外合同 |
| --- | --- |
| Persistent（`pkeep`） | `accept_stable` |
| Weak（`pclose`） | `accept_stable`、`CloseOK` |
| 持续读取（每个转发的请求都被提交） | 再加不关闭：`pclose` 下的 Persistent |

## 1. IL161：接口审计

| 方面 | IL | ES |
| --- | --- | --- |
| 写出 | `qwrite`，字节 `qw_bytes` | 任意 `W` 与 `wb : W -> list A`；HTTP 实例 `W := qwrite`、`wb := qw_bytes`（`CompInst`、`InstH1`） |
| 写出类 | 语言 `lang := qwrite -> Prop` | `P : W -> Prop`（如 `qw_ok`） |
| 接收者 | `backend := bytes -> option (m, t, b, rest)` | `mreader Q' A := list A -> MAcc q rest close / MRej / MMore` |
| 观察 | 方法、目标、内容 | `view : W -> Q` 与关系 `R : Q' -> Q -> Prop`；`spec_view_mr` 用三元组与 `eq`，`spec_full_mr` 用完整请求与 `req_sim` |
| 拒绝与等待 | 都是 `None` | `MRej` 关闭读侧；`MMore` 不改变状态（`SReadMore`） |
| 关闭 | `weak_at` 中的 `r = []` | 标志 `close`：为真时后端关闭连接，不再读取 |
| 连接、请求身份 | 无 | 尝试编号、逻辑请求编号、提交事件、生命周期（`ESRetryConc`、`ESObs`） |

`ILExec.be_mr_audit`：现有嵌入 `ReqFwd.be_mr` 对 IL 接收者返回 `MRej` 代替 `None`。空输入上 `be_spec q [] = None`，`be_mr (be_spec q) [] = MRej`，而 `spec_view_mr q [] = MMore`。所以经过 `be_mr` 的 IL 接收者在 ES 中把「等待更多字节」执行为「拒绝并关闭」。这是两个不同的执行模型，不是同一个模型的两种写法。

## 2. IL162：接收者投影

```
pkeep  mr x := match mr x with MAcc (m,t,b) r _ => Some (m,t,b,r)                     | _ => None end
pclose mr x := match mr x with MAcc (m,t,b) r c => Some (m,t,b, if c then [] else r) | _ => None end
```

- `ILExec.keep_spec`：`pkeep (spec_view_mr q) x = be_spec q x`，逐点成立。IL 已有的关于 `fam_spec` 的结论因此都是关于 `pkeep (spec_view_mr q)` 的结论。
- `ILExec.be_mr_keep`、`ILExec.keep_norm`：`be_mr (pkeep mr) = norm mr`，即清除关闭标志、把 `MMore` 变成 `MRej`；`pkeep (norm mr) = pkeep mr`。`pkeep` 丢弃的恰好是关闭标志与等待/拒绝的区别。
- `ILExec.proj_exec_split`：`be_mr (be_spec q)` 与 `spec_view_mr q` 投影相同（经 `norm`），但在初始状态上读取时，前者进入 `s_bclosed = true`，后者状态不变。

所以，在投影上证明的性质不能自动提升为执行性质。下面每一条执行结论都标出它用到的额外合同。

## 3. IL163：写出与观察

- `ILExec.carrier_qstream`：`CompRefine.carrier qw_bytes ws = ReqFwd.qstream ws`。
- `ILExec.full_view`：完整请求 `qw_full w` 的三元组就是 `qw_view w`。
- `ILExec.vmap_spec`：把完整请求读取器投影到三元组，`vmap (spec_full_mr q) = spec_view_mr q`。
- `ILExec.faithful_vmap`：`R := req_sim` 下忠实 ⇒ 投影后 `R := eq` 下忠实。
- `ILExec.vmap_not_lift`：读取器 `bad_full q` 把版本报告为 0.9，投影后在全部 `qw_ok` 上忠实，但对每个 `qw_ok` 写出，完整观察下的忠实都不成立。

IL 观察比 ES 的完整请求观察少：版本、字段、尾部字段都不在 IL 中。IL 的结论只能给出三元组上的执行结论。

## 4. IL164：接受性桥

`ESObsDec.AccAll P mr := ∀ w, P w → ∃ q r c, mr (wb w) = MAcc q r c`，只关于裸写出。

- `ILExec.strong_accall`、`ILExec.strong_accall_close`：`L ⊆ ILs (fone (pkeep mr))`（或 `pclose`）⇒ `AccAll L mr`。取后缀为空即可。
- `ILExec.pers_accall`：Persistent 同理（`ILp ⊆ ILs`）。
- `ILExec.fam_accall`：族的形式，每个成员都满足。
- `ILExec.accall_not_strong`：`mr_bare` 只接受裸写出 `w0`，其余都拒绝。它在 `{w0}` 上忠实、满足 `AccAll`，但不是 Strong，也不稳定。`AccAll` 严格弱于 Strong：它不说后缀之后的行为。

## 5. IL165–IL166：精确桥

**`ILExec.es_contract_iff`**：

```
faithful_tr qw_bytes qw_view eq L mr ∧ accept_stable mr ∧ AccAll L mr
  ⇔  CompatP L (fone (pkeep mr)) ∧ accept_stable mr
```

这是 `ESObsDec` 中 `Contract3`（`es_kd2_complete`、`es_exec_o2`、`es_amo_safe` 的前提）与 IL Persistent 的精确对应。证明的要点：稳定性把裸写出上的接受推到每个后缀，忠实性在空后缀上迫使剩余为空，所以剩余恰好是后缀。

- `ILExec.es_contract_greatest`：ES 合同 ⇔ `WF ∧ accept_stable ∧ L ⊆ ILp (fone (pkeep mr))`。所以在 `WF` 与稳定性下，`ILp` 是 ES 合同成立的最大写出类。
- `ILExec.fam_es_contract`：族的形式。

**Weak 层**，`ILExec.faithful_iff_weak`：

```
faithful_tr qw_bytes qw_view eq L mr  ⇔  WF (fone (pclose mr)) ∧ L ⊆ ILw (fone (pclose mr)) ∧ CloseOK L mr
CloseOK L mr := ∀ w y q r c, L w → mr (qw_bytes w ++ y) = MAcc q r c →
                  (c = false → r = [] → y = []) ∧ (c = true → ∃ y1, y = y1 ++ r)
```

`CloseOK` 要求关闭标志诚实：保持连接时不能吞掉后缀，关闭时剩余是后缀的后缀。`ILExec.drain_strong_not_faithful`：`mr_drain` 接受 `w0` 后吞掉全部后缀且保持连接，在两个投影下都是 Strong 且 `WF`，但不满足 `CloseOK`，也不忠实。IL 的 `r = []` 分支在 ES 中只有带关闭标志才是安全的。

**反向**，`ILExec.es_contract_strong_close`：ES 合同 ⇒ `pclose` 下的 Strong。ES 合同推不出 `pclose` 下的 Persistent（见第 7 节）。

## 6. IL167：执行保持

- `ILExec.il_trace_safe`：`CompatP L (fone (pkeep mr))` 与 `accept_stable mr` ⇒ 以 `L` 为写出类的 `CompTrace` 运行，每个可达状态满足 `prefix_by eq got (map qw_view fwd)`，读侧未关闭时位置恰在第 `|got|` 个写出的末尾。
- `ILExec.il_trace_safe_w`：Weak 形式，额外需要 `CloseOK`。
- `ILExec.il_exec_o2`：同样前提下，O2 观察级有精确的可执行重试策略 `KDb2`（`ESObsDec.es_exec_o2`）。
- `ILExec.il_amo_safe`：再加每个逻辑请求可写（`∀ r, L (fwd r)`），AMO 可靠的策略只在 `SafeRetry` 允许处重试（`ESObsDec.es_amo_safe`）。
- `ILExec.spec_il_trace`、`ILExec.spec_il_exec_o2`：RFC profile 在 `qw_ok` 上的实例。前提由 `ILCore.ok_pers_spec`（IL）与 `CompInst.spec_view_stable` 给出，结论与 `CompInst.h1_trace_safe` 相同，但这里经 IL 得到。

## 7. IL168：关闭语义

- `ILExec.pers_close_noclose`：`pclose` 下持久 ⇒ 对每个非空后缀，接受时不关闭，读出 `qw_view w`，剩余恰为后缀。
- `ILExec.pers_close_iff_stable`：在稳定性下，`pers_at (pclose mr) w ⇔ pers_at (pkeep mr) w ∧ mr 在 w 的任何延伸上都不以关闭接受`。
- `mr_cl q`：RFC 读取器，接受时总设关闭标志。`ILExec.cl_contrast`：
  - 满足 ES 合同（在 `qw_ok` 上），且 `qw_ok ⊆ ILp (fone (pkeep (mr_cl q)))`；
  - 每次运行至多提交一个请求（`ILExec.cl_at_most_one`）；
  - 没有 `qw_ok` 写出在 `pclose` 下持久（`ILExec.cl_not_pers_close`）。

`ILCore.ilp_exact` 说 Persistent 下每个转发的请求都被读出；它的模型 `be_stream` 不看关闭标志。在 ES 中，连接关闭后不再读取。所以 `pkeep` 下的 Persistent 是语言保证（每个写出、每个后缀上的读法），不是持续读取的执行保证。要得到后者，需要 `pclose` 下的 Persistent，即不关闭。

三层与关闭的关系：

| 层 | `pkeep` | `pclose` |
| --- | --- | --- |
| Weak | 允许关闭，剩余可以不是后缀 | 关闭读作 `r = []`；与 `CloseOK` 合起来恰为 `faithful_tr` |
| Strong | 总接受 | 总接受，关闭读作 `r = []` |
| Persistent | 剩余恰为后缀，可能关闭 | 剩余恰为后缀，非空后缀上不关闭 |

## 8. IL169：假设审计

`ILExec.assumption_audit` 汇总了下面五个见证，每个对应桥中的一个额外合同：

| 合同 | 见证 | 说明 |
| --- | --- | --- |
| `accept_stable` | `mr_unst`（`ILExec.unstable_pers`） | 在 `{w0}` 上 `pkeep` 持久且 `WF`，但在一个非写出前缀上接受后，追加字节变成等待 |
| `CloseOK` | `mr_drain`（`ILExec.drain_strong_not_faithful`） | Strong 而不忠实 |
| 后缀接受 | `mr_bare`（`ILExec.accall_not_strong`） | 忠实且 `AccAll`，不是 Strong |
| `AccAll` | `mr_rej`（`ILExec.rej_faithful_stable`） | 忠实且稳定，对一切写出是 Weak，`AccAll` 不成立 |
| 不关闭 | `mr_cl q`（`ILExec.cl_contrast`） | ES 合同与 `pkeep` 持久都成立，每次运行至多一个请求 |

见证 `w0 := ILProfile.w_empty` 只是检验读取器用的写出（字节非空、长度至少 2）；见证读取器是抽象构造，不是实现模型。

没有新增公理、经典逻辑或外延性。ES 一侧没有新的假设：`faithful_tr`、`accept_stable`、`AccAll` 是 `ESObsDec` 已有的前提，本轮证明它们与 IL 性质的关系。

## 9. IL170：汇总与登记的开放问题

`ILExec.exec_closure` 汇总了精确桥、Weak 层刻画、接受性桥、反向桥、关闭刻画、`keep_spec`、RFC 实例与接口审计。

**IL-Open-01（Weak 全域判定）**。IL-IV-E 阶段闭合，留下的问题：

- 在 chunked 正文中等待的写出是否总可延伸，有三个位置：块数据或其后的 CR LF、未完成的块长行、未完成的尾部字段（[`il-v16.md`](il-v16.md) 第 8 节）。
- `ILDecide.ilw_dec_cert ys ks w = ilw_b (dead_b ks) w` 的返回值不使用 `ys`。已证的是可靠性（`true ⇒ ILw fam_spec`）与覆盖域上的精确性。任意 `qwrite` 上的完整 Weak 判定算法尚未得到。

这些问题不影响前面的主要结果，暂不继续推进，确有需要时重新开启。

## 10. 局限

- 只连接了单连接的 `CompTrace` 运行与 `ESObsDec` 的重试层（O2 精确策略、AMO 最大性）。ES 的 H2/H3 链（`ESCore`）、中止、关闭链、连接池没有逐一实例化；这些文件的前提同样是 `faithful_tr` 与 `accept_stable`，本轮的精确桥适用于它们的 H1 一跳，但没有逐条写出。
- 只观察方法、目标与内容。完整请求观察下的忠实性不能由 IL 推出（`ILExec.vmap_not_lift`）。
- 只证明安全性（前缀、边界、重试安全），没有证明活性：即使 `pclose` 持久，ES 运行是否最终读出每个请求还取决于调度。
- `CloseOK` 与稳定性是对读取器的要求。本轮没有在实现模型上验证 `CloseOK`（`CompInst` 已对 nginx 模型证明 `faithful_tr` 与稳定性：`CompInst.ngx_mr_faithful`、`CompInst.ngx_accept_stable`）。
- SD 未动，profile 与观察不变。
