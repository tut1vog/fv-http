# 互操作语言 IL-V-B（IL171–IL180）：IL 与 SD 请求走私定义的连接

源文件：`theories/ILSD.v`（导入 `SDMsg`、`SDTransChain`、`SDAudit`、`SDConsolidate`、`ILExec`、`ILRecv`、`ILSender`，不修改它们）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

SD v1.0 在执行上的边界安全结论，都依赖一个消息结束位置函数 `me` 及其两个前提：`SDMsg.MsgFaithful` 与 `SDMsg.MsgStable`。依赖这对前提的结论有：
- `SDMsg.h1_exec_msg_provfree`：每次执行的 SD 轨迹满足 `ProvFree P_h1`；
- `SDTransChain.exec_hop_si`、`SDTransChain.exec_hop_excl`：执行对应的跳满足 `HopSI` 与 `Exclusive`；
- `SDConsolidate.bv_excl`：无 `BoundaryViolation`。

本轮从 IL 性质**推出**这对前提，没有把它们作为假设，SD 定义也没有改动。

| 问题 | 结论 | 定理 |
| --- | --- | --- |
| 三种边界 | 用解析器剩余定义 `me_rem mr x := |x| - |r|` 时，任意读取器的每次执行中，SD 消息记录都等于消费记录 | `ILSD.recm_rem_recf` |
| 消息忠实 | 对忠实读取器：`me_rem` 是忠实的消息结束 ⇔ 接受时不丢弃写出之后的字节（`NoDiscard`）；`pkeep` 下的 Persistent 推出 `NoDiscard` | `ILSD.rem_faithful_iff`、`ILSD.pers_nodiscard`、`ILSD.pers_msgfaithful` |
| 消息稳定 | `accept_stable` ⇒ `me_rem` 满足 `MsgStable`，对任意读取器 | `ILSD.stable_msgstable` |
| 执行桥与边界桥 | `CompatP L (fone (pkeep mr))` 与 `accept_stable mr` ⇒ 对每次以 `L` 为写出类的执行：`ProvFree P_h1`、`HopSI`、`Exclusive`、无 `BoundaryViolation`，且消息记录等于消费记录 | `ILSD.il_sd_safe`、`ILSD.il_sd_boundary` |
| 三层比较 | 在稳定性下，`pkeep` 的 Strong 等于 Persistent，所以 Strong 已足够；Weak 层得到忠实、稳定的读取器，但得不到消息结束位置，需要另外给出 | `ILSD.strong_stable_pers`、`ILSD.il_sd_safe_strong`、`ILSD.il_sd_safe_w`、`ILSD.skip_needs_me` |
| RFC 实例 | 每个 profile 在 `ILp fam_spec` 及其任意子语言（`qw_ok`、`Sat qw_ok`）上都满足上述结论 | `ILSD.spec_sd_safe`、`ILSD.spec_sd_safe_sub`、`ILSD.spec_sd_ok`、`ILSD.spec_sd_sat` |
| 端到端 | 从独立接收语法 `ILRecv.RecvBO` 出发，任意 profile 的每次执行都满足前缀不变式与 `ProvFree`，且无 `BoundaryViolation` | `ILSD.e2e_recv` |
| 完整性边界 | 边界正确不推出观察之外的内容正确，也不推出持续读取；Weak 层缺少消息结束位置 | `ILSD.integrity_boundary` |

汇总：`ILSD.sd_closure`。

端到端链条：

```
RecvBO（独立语法） ⇔ ILp fam_spec                     ILRecv.ilp_recv
  ⇒ CompatP L (fone (pkeep (spec_view_mr q)))          ILSD.spec_compat_ilp, keep_spec
  ⇒ ESContract（与 accept_stable）                     ILExec.es_contract_iff
  ⇒ MsgFaithful ∧ MsgStable（me := me_rem）            ILSD.pers_msgfaithful, stable_msgstable
  ⇒ ProvFree P_h1 ∧ HopSI ∧ Exclusive                  SDMsg.h1_exec_msg_provfree, SDTransChain.exec_hop_si/excl
  ⇒ ¬ BoundaryViolation                                SDConsolidate.bv_excl
```

## 1. IL171：接口审计与三种边界

| 边界 | 定义 | 位置 |
| --- | --- | --- |
| 解析器剩余 | `mr x = MAcc q r c` 中的 `r` | 读取器 |
| 实际消费位置 | `CompTrace.SReadAcc` 把 `s_pos` 增加 `|avail| - |r|`；执行记录 `SDMsg.recf` | 执行 |
| SD 消息结束 | `me : list A -> nat`；执行记录 `SDMsg.recm` | SD |

`ILSD.recm_rem_recf`：取 `me := me_rem mr`，对任意读取器、任意执行，`recm = recf`。也就是说，用剩余定义的消息结束就是消费结束。所以问题变成：消费结束是否就是写出的结束。SD20/SD21 已经说明一般不是：关闭连接的读取可能多消费并丢弃字节，这时消费记录不满足 `ProvFree`，见 `SDMsg.closing_read_adequate`、`SDMsg.consumption_not_msgfaithful`。

## 2. IL172–IL174：消息结束位置

```
me_rem mr x := match mr x with MAcc _ r _ => |x| - |r| | _ => 0 end
NoDiscard P mr := ∀ w y q r c, P w → mr (wb w ++ y) = MAcc q r c → r = y
```

- `ILSD.rem_faithful_iff`：对 `faithful_tr` 读取器，`MsgFaithful (me_rem mr) ⇔ NoDiscard`。`faithful_tr` 允许关闭时剩余是后缀的真后缀，正是这一点使 `me_rem` 越过写出的结束。
- `ILSD.pers_nodiscard`：`pkeep` 下的 Persistent 要求剩余恰为后缀，即使关闭也如此，所以推出 `NoDiscard`。
- `ILSD.pers_msgfaithful`：`CompatP` 加稳定性 ⇒ `MsgFaithful (me_rem mr)`。
- `ILSD.stable_msgstable`：`accept_stable` ⇒ `MsgStable (me_rem mr)`，不需要其他条件。

`me_rem` 只在接受时有意义，未接受时取 0；两个前提都只对接受的输入量化。

## 3. IL175–IL176：执行桥与边界桥

`ILSD.il_sd_safe`：在 `CompatP L (fone (pkeep mr))` 与 `accept_stable mr` 下，对每个 `SDMsg.Exec (s :: t)`：

- `ProvFree P_h1 (ctrace (ends …) (recm … (me_rem mr) (s :: t)))`；
- `HopSI` 与 `Exclusive`；
- `¬ BoundaryViolation`；
- `recm = recf`：关闭的读取也不丢弃字节，消费记录就是消息记录，SD20 中的丢弃区间为空。

写出非空由 `WF` 推出（`ILSD.compat_ne`），不另作假设。`ILSD.sd_safe_me` 是对任意 `me` 的通用形式。

## 4. IL177：三层比较

| 层 | 推出 SD 边界安全所需的条件 | 定理 |
| --- | --- | --- |
| Persistent（`pkeep`） | 稳定性 | `ILSD.il_sd_safe` |
| Strong（`pkeep`） | `WF` 与稳定性；此时它等于 Persistent | `ILSD.strong_stable_pers`、`ILSD.il_sd_safe_strong` |
| Weak（`pclose`） | `CloseOK`、稳定性，以及一个外部给出的满足 `MsgFaithful`、`MsgStable` 的 `me` | `ILSD.il_sd_safe_w` |

`ILSD.skip_needs_me`：`mr_skip1` 在写出之后多读一个字节并关闭。它在 `{w0}` 上满足：
- 忠实、稳定；
- `pclose` 下的 Weak、`CloseOK`。

但它不是 Strong，而且 `me_rem` 对它不是忠实的消息结束。另一个函数 `me_w0` 则同时满足 `MsgFaithful` 与 `MsgStable`。所以 Weak 层只能在给出消息结束位置时推出 SD 结论，而这个位置不能从接受结果中读出。

## 5. IL178：RFC 实例与端到端定理

- `ILSD.spec_compat_ilp`：每个 profile `q`，`CompatP (ILp fam_spec) (fone (pkeep (spec_view_mr q)))`。
- `ILSD.spec_sd_safe`：写出类取 `ILp fam_spec`，也就是最大的语言。
- `ILSD.spec_sd_safe_sub`：任意 `L ⊆ ILp fam_spec`。它的实例：
  - `ILSD.spec_sd_ok`（`qw_ok`，由 `ILCore.ok_pers_spec` 得到）；
  - `ILSD.spec_sd_sat`（`Sat qw_ok`，由 `ILSender.sat_ok_ilp` 得到）。
- `ILSD.e2e_recv`：写出类取独立接收语法 `RecvL w := RecvBO (qw_bytes w) (qw_view w)`（`ILRecv.ilp_recv`）。任意 profile 的每次执行都满足：
  - 前缀不变式；
  - `ProvFree P_h1`；
  - 无 `BoundaryViolation`。

## 6. IL179：完整性边界

`ILSD.integrity_boundary` 汇总三个见证：

| 性质 | IL 能推出 | IL 不能推出 | 见证 |
| --- | --- | --- | --- |
| 边界与归属 | `¬ BoundaryViolation` | — | 第 3 节 |
| 观察之外的内容（版本、字段、尾部字段） | — | 完整请求下的忠实性 | `ILExec.bad_full`：边界安全，版本错误 |
| 持续读取、请求最终提交 | — | 每个请求都被提交 | `ILExec.mr_cl`：边界安全，每次运行至多一个请求 |
| Weak 层的消息结束 | — | `me_rem` 的忠实性 | `ILSD.mr_skip1` |

其余完整性性质需要的额外条件：

- **字段语义保持**：IL 只观察方法、目标与内容，需要 IP 分支的字段级定理，例如 `SDConsolidate.sem_fnorm` 一类的保持定义。本轮不由 IL 推出。
- **请求身份**：单跳上归属关系是恒等，由 `SDTransJoint.h1_bridge` 给出（在完整请求类型上）。IL 的三元组实例经 `SDTransChain` 得到同样的 `HopSI`、`Exclusive`。
- **授权转换**：不在 IL 范围内。
- **重试与重复提交**：`ILExec.il_amo_safe` 另需每个逻辑请求可写。
- **连接生命周期**：见 `ILExec.cl_contrast`。

## 7. IL180：汇总

`ILSD.sd_closure` 汇总以下结论：
- 三种边界的等式；
- Persistent 加稳定性推出两个 SD 前提；
- 边界桥；
- Strong 与 Persistent 在稳定性下相等；
- 从接收语法出发的端到端结论；
- Weak 层的反例。

**Persistent IL 保证的是解析结果与剩余字节的一致性。** 由它加稳定性可以推出 SD 的消息归属与边界安全。连接持续可用、每个请求最终被提交，还需要生命周期与进展方面的假设（`ILExec.cl_contrast`）。

## 8. 局限

- 只连接单跳 HTTP/1.1 执行（`SDMsg.Exec`）。H2/H3 链（`SDCoreJoint`、`ESCore`）中的 H1 跳可以用同一座桥实例化，本轮没有逐一写出。
- 只观察方法、目标与内容。SD 的跳用三元组观察实例化，完整请求类型上的实例（`SDTransJoint.h1_bridge`）需要完整请求下的忠实性，IL 推不出它。
- 只证明安全性，没有证明活性。
- `mr_skip1`、`me_w0` 是抽象见证，不是实现模型。
- SD v1.0 未改动，profile 与观察不变，没有加入公理。
