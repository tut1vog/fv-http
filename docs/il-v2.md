# 互操作语言 IL 第二阶段（IL11–IL20）：编码结构与唯一解码性

源文件：`theories/ILCode.v`（抽象码论，不依赖任何 HTTP 定义）、`theories/ILByte.v`（以 `qw_bytes` 为编码、`qw_view` 为观察的实例化）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

- Persistent IL 在非空族上是**前缀码**（模观察）：一个码字后接 `s` 仍是码字，只能 `s = []`，且观察相同（`ILByte.ilp_prefix_view`）。证明只用到一个成员是确定性的函数。
- Persistent IL 是**唯一可解码的**：字节流相同，观察序列相同。有两条互相独立的证明：一条只用码性质（`ILCode.code_ud`），一条只运行解码器（`ILCode.decoder_ud`、`ILByte.ilp_ud_exact`）。
- 反方向成立：一个语言能被某个确定性接收者以 Persistent 语义实现，**当且仅当**它是非空、观察一致的前缀码。在数学层面（函数关系）无条件成立（`ILCode.rel_char`）；在 Rocq 可计算层面，有限语言只需要符号的可判定相等（`ILCode.finite_char`），无限语言另需一张可计算的精确码表（`ILCode.table_char`）。
- Persistent 互操作严格强于唯一可解码：`{1, 10}` 唯一可解码，但不是前缀码，所以没有解码器实现它（`ILCode.ud_not_prefix_free`）。
- Strong 层只保留观察一致性与码字非空，前缀性与唯一可解码性都可以失败；Weak 层这四条性质都可以失败。

## 1. 三种唯一性

全文区分三种相等：写出相等 `w1 = w2`，编码相等 `enc w1 = enc w2`，观察相等 `view w1 = view w2`。所有结论都只推出观察相等。`ILByte.ilp_writes_not_unique` 给出两个不同的写出（只在当前观察不覆盖的 `qw_hx` 上不同），它们字节相同、观察相同，并且都在同一个 Persistent IL 中。

## 2. IL11：字节语言与码性质

| 定义 | 含义 |
| --- | --- |
| `ILCode.blang`、`ILByte.BLp` | 语言的字节投影；`BLp B` 是 `ILp B` 的字节语言 |
| `ILCode.Coherent` | 编码相同 ⇒ 观察相同 |
| `ILCode.NonEmpty` | 没有空码字 |
| `ILCode.PrefixFree`、`ILCode.BPrefixFree` | 写出层与字节层的前缀无歧义，二者等价（`ILCode.prefix_free_blang`） |
| `ILCode.UD` | 两个写出序列的拼接相同 ⇒ 观察序列相同 |

## 3. IL12–IL14：Persistent 的必要结构

抽象层（任意符号、观察、写出类型）：解码器 `D` 实现语言 `L`（`ILCode.Realizes`：`D [] = None`，并且 `L` 中每个写出都按 Persistent 语义读出），或者更一般地，一个函数关系实现 `L`（`ILCode.RRealizes`），就推出：

| 定理 | 结论 | 用到的前提 |
| --- | --- | --- |
| `ILCode.rreal_coherent` | `Coherent L` | 函数性 |
| `ILCode.rreal_nonempty` | `NonEmpty L` | 函数性 + 空输入不读出 |
| `ILCode.rreal_prefix_free` | `PrefixFree L` | 函数性 |

HTTP 实例（族里有一个成员 `i` 即可）：`ILByte.ilp_coherent`、`ILByte.ilp_prefix_free`、`ILByte.blp_prefix_free`、`ILByte.ilp_prefix_view`；`ILByte.ilp_nonempty` 另需 `WF B`。直观理由与猜想一致：同一个确定性接收者面对同一输入，不能同时留下 `s ++ y` 与 `y`。

## 4. IL15–IL16：唯一可解码，两条证明

| 证明路线 | 抽象层 | HTTP 层 |
| --- | --- | --- |
| 码论：非空 + 前缀 + 一致 ⇒ UD（经典前缀码论证，对第一个码字用 `app_eq_app` 分情形） | `ILCode.code_ud` | `ILByte.ilp_ud_code` |
| 执行：运行解码器，读出全部码字（`ILCode.dstream_pers`） | `ILCode.decoder_ud` | `ILByte.ilp_ud_exact`（经 IL-I 的 `ILCore.ilp_exact`） |

两条路线互不引用：第一条不提解码器，第二条不提前缀性。`ILCode.code_ud_premises` 说明 `code_ud` 的三个前提各自不可少（各有一个只缺它的反例）。

## 5. IL17：Weak、Strong 的分离

| 性质 | Persistent | Strong | Weak |
| --- | --- | --- | --- |
| 观察一致 | 是（`ILByte.ilp_coherent`） | 是（`ILCode.strong_coherent`、`ILByte.ils_coherent`） | 否（`ILByte.ilw_not_coherent`、`ILCode.layer_witnesses`） |
| 码字非空（`WF`） | 是 | 是（`ILCode.strong_nonempty`、`ILByte.ils_nonempty`） | 抽象层否（`ILCode.layer_witnesses`）；HTTP 写出的字节本来非空 |
| 前缀无歧义 | 是 | 否（`ILByte.ils_not_prefix_free`、`ILCode.layer_witnesses`） | 否（`ILByte.ilw_not_prefix_free`） |
| 唯一可解码 | 是 | 否（`ILCode.layer_witnesses`） | 否（`ILCode.layer_witnesses`） |

Strong 层失去前缀性的原因：允许关闭的接收者读完一个写出就丢弃后面的字节，所以一个码字后面接什么都无所谓。HTTP 见证是 `w0` 与它的分块版本 `w0c`（观察相同，字节是 `w0` 的严格扩展），二者都被「读出 `w0` 后关闭」的抽象接收者接受。Weak 层失去一致性的 HTTP 见证是两个分块写出：分块时 `qw_bytes` 不读 `qw_body`，所以字节相同而内容不同；写出器的 `qw_ok` 排除了这种情况，拒绝一切的接收者的 Weak IL 不排除。

## 6. IL18–IL19：解码器规约与构造

**规约**（IL18，与 HTTP 无关）：`ILCode.dec` 是 `list A -> option (V * list A)`；`ILCode.dpers`、`ILCode.dstrong`、`ILCode.dweak` 是三层的逐写出语义；`ILCode.Realizes D L` 是 Persistent 实现。解码器的确定性来自它是函数，不是额外假设。

**构造**（IL19），三个层次：

| 层次 | 构造 | 前提 | 定理 |
| --- | --- | --- | --- |
| 数学函数 | 规范关系 `ILCode.Rcan`：输入以某个码字开头时给出该码字的观察与剩余，否则给出 `None` | 非空、前缀、一致 | `ILCode.rcan_realizes`；函数性 `ILCode.rcan_functional` |
| 数学函数的全域性 | 同上 | 对每个输入，「以码字开头」成立或不成立（排中律的这一实例） | `ILCode.rcan_total_iff`（等价，不多不少） |
| Rocq 可计算，有限语言 | `ILCode.fdec`：按列表顺序试每个码字 | 非空、前缀、一致；符号相等可判定 | `ILCode.fdec_realizes` |
| Rocq 可计算，任意语言 | `ILCode.tdec`：从短到长找码表认识的前缀 | 非空、前缀、一致；可计算的精确码表 `ILCode.ExactTable` | `ILCode.table_realizes` |

没有一处预设一个已经满足 Persistent 语义的解码器：`Rcan` 由语言直接定义，`fdec`、`tdec` 是程序，它们满足 Persistent 语义是定理。前缀性在构造中的作用是保证「第一个匹配的码字」就是正确的码字（`ILCode.split_unique`）。有限资源下的流式实现留给 IL-III。

## 7. IL20：刻画汇总

| 层次 | 必要条件 | 充分条件 | 等价 |
| --- | --- | --- | --- |
| 函数关系 | 非空、前缀、一致 | 同左 | `ILCode.rel_char` |
| Rocq 函数，有限语言 | 非空、前缀、一致 | 同左 + 符号相等可判定 | `ILCode.finite_char` |
| Rocq 函数，任意语言 | 非空、前缀、一致（`ILCode.realizes_code`） | 同左 + 可计算的精确码表 | `ILCode.table_char`（两个方向分开陈述） |

**缺失的条件。** 对无限语言，精确码表是充分的，但是否必要没有回答：一个解码器只约束以码字开头的输入，它不必判定一个字节串是不是码字，所以从解码器得不到码表。真正的必要且充分的可计算条件仍然开放。

**与 IL-I 的关系。** 一个解码器实现的语言恰好是它 `dpers` 的子语言（`ILCode.realizes_iff`），即单成员族的 Persistent IL；所以本阶段的刻画回答了「哪些语言可以是某个接收者的 Persistent IL 的子集」：恰好是非空、观察一致的前缀码。这是一个不提任何接收者的结构性质。

**实例。** 写出器自己的写出 `qw_ok` 是非空、观察一致、唯一可解码的前缀码（`ILByte.qw_ok_code`）。这个结论经由 IL 得到：`qw_ok` 在全体 profile 族的 Persistent IL 中（`ILCore.ok_pers_spec`），再套用本阶段的必要条件。

## 8. 边界

- 观察仍然只是方法、请求目标、内容；唯一性只是观察的唯一性。
- 有限语言的构造需要符号相等可判定，不需要观察或写出的相等可判定。
- 无限语言的可计算刻画只有充分条件；精确码表是否必要未知。
- 流式、有限资源的实现（IL-III），具体 RFC profile 族的独立语言刻画（IL-IV），以及与 ES、SD 的连接（IL-V）都没有做。
- 所有接收者见证都是抽象函数，不对应任何真实实现。
