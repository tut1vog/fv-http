# 互操作语言 IL-IV-E2-A（IL141–IL150）：等待语义与可延伸性

源文件：`theories/ILPending.v`（导入 `ILWeak`、`Dead`、`Sound`、`Prefix` 等，不修改它们）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

本轮回答的问题：`spec` 的等待结果 `ONeedMore` 在多大程度上反映了接受语言的前缀闭包？

答案：**完备但不可靠。**

- 完备：接受语言中每条报文的每个真前缀，`spec` 都报告 `ONeedMore`，既不会提前接受，也不会提前拒绝。
- 不可靠：存在 `ONeedMore` 但任何延伸都不会被接受的输入。
- 两者之差恰好是「等待且注定失败」的输入。

| 问题 | 结论 | 定理 |
| --- | --- | --- |
| `More` 与 `OutOfFuel` | 标准 fuel 下 `OutOfFuel` 不可达，`ONeedMore ⇔ More`；fuel 为 0 时 `OutOfFuel` 可达，两者确实是不同结果 | `ILPending.spec_pending_more`、`ILPending.oof_zero` |
| fuel 充分性 | 等待的输入在任何 fuel 下都不会被接受；较小的 fuel 不会把它判为接受或拒绝；已判定的结果在更多 fuel 下不变 | `ILPending.pending_never_accepts`、`ILPending.pending_low_fuel`、`ILPending.settled_fuel` |
| 独立于执行器的等待语义 | 接受语言 `LAcc p` 由 RFC 关系 `Req` 定义；`Extendable p` 恰好是它的前缀闭包；语义等待 `SemWait p` = 真前缀 | `ILPending.lacc_spec`、`ILPending.extendable_rel` |
| 等待的完备性 | `SemWait p x ⇒ spec p x = ONeedMore` | `ILPending.semwait_pending` |
| 等待的可靠性 | 不成立：未完成的 Connection 字段值中已有控制字符时，在每个 profile 下所有延伸都不被接受 | `ILPending.conn_doomed`、`ILPending.x_conn_pending`、`ILPending.x_conn_doomed` |
| 等待的分解 | 等待时：`SemWait ⇔ Extendable`，`¬ Extendable ⇔ Doomed`（不交并只在经典读法下成立，见 [`il-v16.md`](il-v16.md)） | `ILPending.pending_char` |
| `LiveP` | `LiveP lenient` 与 `LiveP strict` 都不成立 | `ILPending.not_live_lenient`、`ILPending.not_live_strict` |
| 执行器已有的活性保证 | 不排除这个反例：`x_conn` 既不是 `HeadDead` 也不是 `BodyDead` | `ILPending.x_conn_not_dead` |
| 写出上的归约 | 在 `qwrite` 上，`ILw fam_spec` 可判定 ⇔ 等待的 `qw_bytes` 上不可延伸性可判定（双向，HTTP 层） | `ILPending.ilw_dec_of_dead`、`ILPending.dead_dec_of_ilw` |
| 判定桥 | `ilw_b` 配可靠的死亡检测是 Weak 的可靠下近似，配完备的死亡检测是完备上近似；`conn_b` 是一个可判定的可靠死亡检测 | `ILPending.ilw_b_sound`、`ILPending.ilw_b_complete`、`ILPending.conn_b_doomed`、`ILPending.ilw_sandwich` |

汇总：`ILPending.pending_closure`。

## 1. IL141：执行审计

`Exec.spec` 把执行器的四种结果映射成三种：

| `exec_fuel` | `spec` |
| --- | --- |
| `Ok (r, c) rest` | `OAccept r rest c` |
| `Err s` | `OReject s` |
| `More` | `ONeedMore` |
| `OutOfFuel` | `ONeedMore` |

`spec p x` 使用的 fuel 是 `S (length x)`。仓库中已有 `Dead.exec_fuel_no_oof`：在这一 fuel 下执行器从不耗尽。所以 `spec p x = ONeedMore ⇔ exec_fuel p (S (length x)) x = More`（`ILPending.spec_pending_more`）。资源耗尽与协议等待在 `spec` 层面没有混淆。

`OutOfFuel` 本身是可达的：fuel 为 0 时执行器对任何输入都耗尽（`ILPending.oof_zero`）。所以区分它们的只是 fuel。

执行器在等待前做的「早期死亡」检查（`Spec.start_dead`、`Spec.name_dead`、`Spec.chunk_line_dead`、块数据后必须是 CR、`Exec.early` 对已完成行的版本、目标、Host、Connection 检查），由已有定理 `Dead.exec_wait_not_dead` 保证：等待时输入既不是 `HeadDead` 也不是 `BodyDead`。这些检查针对的是：

- 未完成的请求行；
- 未完成字段行的字段名；
- 未完成的块长行；
- 已完成的行。

它们不检查未完成字段行的**值**。

## 2. IL142：fuel 充分性

- `ILPending.pending_never_accepts`：若 `spec p x = ONeedMore`，则对任何 fuel `n`，`exec_fuel p n x` 都不是 `Ok`。证明经过可靠性（`Sound.exec_fuel_sound`）与完备性（`Main.spec_complete`），与 fuel 无关。
- `ILPending.pending_low_fuel`：对 `n ≤ S (length x)`，等待的输入在 fuel `n` 下只能是 `More` 或 `OutOfFuel`。
- `ILPending.settled_fuel`：已经判定（`Ok` 或 `Err`）的结果在更多 fuel 下不变（由 `Prefix.exec_fuel_prefix` 取空后缀得到）。

限制：没有证明「fuel 大于 `S (length x)` 时等待的输入不会得到 `Err`」。本轮所有结论都只用标准 fuel，因此这一点不影响它们。

## 3. IL143–IL144：独立于执行器的等待语义

```
LAcc p z     := ∃ r c, Req p z r [] c                 （接受语言，由 RFC 关系定义）
Extendable p := PrefL (LAcc p)                       （ILPending.extendable_rel）
SemWait p x  := PrefL (LAcc p) x ∧ ¬ LAcc p x        （语义等待：真前缀）
```

`ILPending.lacc_spec` 说明 `LAcc` 与 `spec` 的完整接受一致。这里的「等待」不是 `ONeedMore` 的定义，而是接受语言的前缀条件。按验收要求，`ONeedMore` 没有被定义为「存在合法延伸」。

## 4. IL145–IL146：两个方向

**完备性（IL146）**：`ILPending.semwait_pending`：`SemWait p x ⇒ spec p x = ONeedMore`。由 `ILWeak.ext_pending` 与 `spec` 的后缀稳定性得到，对每个 profile 成立。

**可靠性（IL145）不成立**：`ILPending.conn_doomed`。设：

- 输入是 `"GET / HTTP/1.1" CRLF "Connection:" r`，即 `conn_pre r`；
- `r` 不含 LF；
- `r` 中有一个字节 `b`，它是 NUL、CR、LF、HTAB 之外的控制字符（`no_ctl b = false`）。

那么在**每个** profile 下，`conn_pre r ++ y` 对任何 `y` 都不被接受（剩余是否为空都一样）。

证明只用 RFC 关系 `Req`：

1. 接受意味着头部完整，于是这一行以某个 LF 结束。
2. 字段名是第一个冒号之前的部分，即 `Connection`，值以 `r` 开头。
3. 字节 `b` 经过裸 CR 替换、NUL 替换、OWS 修剪、obs-fold 展开后仍在值中（`ILPending.fields_keep`）。
4. 而 `Req` 要求 `conn_noctl fs = true`。

`x_conn = conn_pre [SP; 0x01]` 在 `lenient` 与 `strict` 下都是 `ONeedMore`（`ILPending.x_conn_pending`），但不可延伸（`ILPending.x_conn_doomed`）。它也不在已有活性保证的范围内（`ILPending.x_conn_not_dead`）。

## 5. IL147：`LiveP` 的判明

- `ILPending.pending_char`：等待时，`SemWait ⇔ Extendable`，`¬ Extendable ⇔ Doomed`。在经典逻辑下，这两个等价式给出「`ONeedMore` = 语义等待 ⊎ 等待且注定失败」的集合解释；在构造逻辑下，只证明了这两个等价式，以及并集不可被否定、两部分互斥（`ILDecide.pending_nn`、`ILDecide.semwait_doomed_disjoint`）。析取本身需要 `Extendable` 在该输入上的排中律（`ILDecide.pending_split_lem`），见 [`il-v16.md`](il-v16.md) 第 1 节。
- `ILPending.not_live_lenient`、`ILPending.not_live_strict`：`LiveP` 在两个代表 profile 上都不成立。

无法成立的语义条件：执行器的等待只用局部可行性（未完成行的语法可行性）检查，而接受还依赖「字段值的语义约束」。至少 Connection 值不得含控制字符这一约束（`conn_noctl`），在值尚未结束时已经可以判定失败，执行器却继续等待。

本轮没有判明其他同类约束是否也有这一现象，也没有给出完整的死亡等待分类。候选包括：

- Host 值；
- 第二个 Host 字段；
- Transfer-Encoding 的元素；
- 请求行的版本与目标。

## 6. IL148：限制到写出

抽象层的 `ILWeak.dead_dec_of` 对任意输入与观察量化。HTTP 的 `ILw fam_spec` 只对 `qwrite` 定义，而 `qw_bytes` 不是满射（`ILPending.qw_bytes_not_onto`：空串不是任何写出的字节）。所以本轮在 HTTP 层直接证明限制后的双向归约：

```
(∀ w, PendW w → {¬ Extendable lenient (qw_bytes w)} + {¬¬ Extendable lenient (qw_bytes w)})
  ⇔ (∀ w, {ILw fam_spec w} + {¬ ILw fam_spec w})
```

（两个方向分别是 `ILPending.ilw_dec_of_dead`、`ILPending.dead_dec_of_ilw`，其中 `PendW w` 指 `spec lenient (qw_bytes w) = ONeedMore`。）判定的对象是「不可延伸」，与 `ILWeak.dead_dec_of` 的形式一致。

`x_conn` 是否是某个写出的字节，本轮没有研究。`qw_bytes` 在头部之后总有空行，看起来使「头部未完成的等待」不可达，但这一论证没有形式化。

## 7. IL149：判定桥

- `ILPending.ilw_b_sound`：若 `dd` 只在等待且不可延伸的输入上为真，则 `ilw_b dd w = true ⇒ ILw fam_spec w`。
- `ILPending.ilw_b_complete`：若 `dd` 在每个等待且不可延伸的输入上为真，则 `ILw fam_spec w ⇒ ilw_b dd w = true`。
- `ILPending.conn_b` 是可判定的语法检查（前缀匹配，加上「无 LF、有坏控制字符」），并且可靠（`ILPending.conn_b_doomed`），所以 `ilw_b conn_b` 是 Weak 的可靠下近似（`ILPending.ilw_conn_sound`）。
- `ILPending.ilw_sandwich`：`ilw_b (fun _ => false) ⊆ ILw fam_spec ⊆ ilw_b (fun _ => true)`，两端只在 `lenient` 等待的写出上不同。

## 8. IL150：汇总

`ILPending.pending_closure` 汇总了以下内容：

- 执行审计与 fuel；
- 等待的完备性与分解；
- 可靠性的反例族及其不在已有活性保证内；
- `LiveP` 的否定；
- `qw_bytes` 非满射；
- `conn_b` 判定桥。

判定性的双向归约用 `sumbool` 表述，不能放进 `Prop` 合取，单独见 `ilw_dec_of_dead`、`dead_dec_of_ilw`。

已解决：

- `ONeedMore` 的执行器语义；
- 前缀闭包的完备性；
- `LiveP` 的成立问题（否定）；
- 写出上的双向归约。

剩余义务：

- 判定 `lenient` 等待输入的不可延伸性，或者至少在 `qw_bytes` 的等待像上判定；
- 完整列出死亡等待的类别；
- 判断写出能否落入死亡等待。

## 9. 局限

- 死亡等待只给出一个族（Connection 值中的控制字符），不是完整分类。
- fuel 大于标准值时没有证明结果不变（不影响结论，见第 2 节）。
- `LiveP` 只对 `lenient` 与 `strict` 判明，其他 profile 只有 `conn_doomed` 的「注定失败」一半（等待需逐个计算）。
- 写出能否落入死亡等待未研究。
- 没有高效算法。观察与 profile 定义未改，SD 未动，没有加入公理。
