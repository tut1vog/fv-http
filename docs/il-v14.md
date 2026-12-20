# 互操作语言 IL-IV-E1（IL131–IL140）：Weak 语言的语言论刻画

源文件：`theories/ILWeak.v`（导入 `ILProfile`、`ILResidual` 等，不修改它们）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

| 问题 | 结论 | 定理 |
| --- | --- | --- |
| `weak_at` 的关闭分支 | 只要接受对后缀稳定，`r = []` 这一分支没有用：Weak 等价于每个接受的延伸都读出写出的观察，并且恰好停在写出的边界 | `ILWeak.weak_exact`、`ILWeak.weak_close_redundant` |
| 前缀语言 | 前缀闭包 `PrefL` 包含原语言、对前缀封闭、幂等；`Ext` 是完整接受语言 `Full` 的前缀闭包，IL-III 的剩余 `ILResidual.Ext` 是其中非空延伸的部分 | `ILWeak.pref_incl`、`ILWeak.pref_closed`、`ILWeak.pref_idem`、`ILWeak.ext_residual` |
| 接受与延伸 | 已接受的输入可延伸 ⇔ 没有剩余字节；接受后留下剩余字节的输入不可延伸，但不是注定失败；可延伸而未完整接受的输入一定在等待 | `ILWeak.acc_ext`、`ILWeak.leftover_dead`、`ILWeak.ext_pending` |
| 拒绝与不可延伸 | 拒绝 ⇒ 注定失败 ⇒ 不可延伸；注定失败 ⇔ 不可延伸且当前未接受；不可延伸不推出拒绝 | `ILWeak.rej_doomed`、`ILWeak.doomed_dead`、`ILWeak.doomed_iff`、`ILWeak.http_leftover` |
| `ONeedMore` 的含义 | 在等待的输入上，不可延伸 ⇔ 注定失败；等待不推出可延伸 | `ILWeak.pending_dead_doomed`、`ILWeak.sep_live` |
| Weak 的刻画 | Weak ⇔（单次解析恰好接受且观察一致）∨ 注定失败；三分支形式中等待分支恰好是「不可延伸」 | `ILWeak.weak_char`、`ILWeak.weak_cases`、`ILWeak.ilw_char`、`ILWeak.ilw_pers_or_doomed`、`ILWeak.ilw_cases` |
| 判定性 | Weak 成员可判定 ⇔ 等待输入上的不可延伸性可判定；给定这样的判定，`ilw_b` 精确；若等待总可延伸（`LiveP lenient`），一次 `lenient` 解析就够 | `ILWeak.weak_dec_of`、`ILWeak.dead_dec_of`、`ILWeak.ilw_b_ok`、`ILWeak.ilw_live`、`ILWeak.ilw_live_dec` |
| 假设的必要性 | 四个性质各有一个抽象解码器满足其余三个而刻画失败 | `ILWeak.sep_acc`、`ILWeak.sep_trim`、`ILWeak.sep_rej`、`ILWeak.sep_sfx` |

汇总：`ILWeak.weak_closure`。

一句话：Weak 语言里，视图（方法、目标、正文）只通过一次 `lenient` 解析起作用；剩下的后缀量化只落在一个与视图无关的谓词上，即「这个前缀还能不能被完整接受」。

```
ILw fam_spec w  ⇔  pers_at (be_spec lenient) w  ∨  ∀ y, be_spec lenient (qw_bytes w ++ y) = None
```

## 1. IL131：审计

`ILCore.weak_at be w` 对每个后缀 `y` 要求：接受时读出写出的观察，剩余是 `y`（停在边界）或 `[]`（关闭）。`ILProfile.ilw_spec_cases` 把 `ILw fam_spec` 归约到 `lenient` 一次解析，但等待分支保留了全部后缀。

审计结论：

- 关闭分支在后缀稳定的接收者上没有作用（`ILWeak.weak_close_redundant`）。证明：若 `be (x ++ y)` 接受且剩余 `r`，那么 `be (x ++ y ++ [b])` 接受且剩余 `r ++ [b]`，它既不是空串，所以只能等于 `y ++ [b]`，于是 `r = y`。
- 所以 Weak 的含义是：**每个**被接受的延伸都恰好消费写出本身，并读出写出的观察（抽象版本 `ILWeak.weak_exact`，需要字母表中至少有一个符号）。
- 刻画所需的 `spec` 的性质都已在仓库中证明：接受的后缀稳定（`Prefix.spec_prefix_accept`）、拒绝的后缀稳定（`Prefix.spec_prefix_reject`）、剩余是输入的后缀（`SpecStructure.spec_suffix`）、被消费的前缀单独完整接受（`SpecStructure.spec_cps`）。本轮把它们收成抽象性质 `AccStable`、`RejStable`、`Sfx`、`Trim`（`ILWeak.f_spec_acc`、`ILWeak.f_spec_rej`、`ILWeak.f_spec_sfx`、`ILWeak.f_spec_trim`，对每个 profile 成立）。

## 2. IL132–IL133：前缀语言与三个概念

抽象层：符号类型 `A`、观察类型 `V`、三值解码器 `f : list A -> tri A V`（`TAcc v r` 接受并剩余 `r`，`TRej` 拒绝，`TMore` 等待）。

| 概念 | 定义 | 含义 |
| --- | --- | --- |
| `Pending x` | `f x = TMore` | 执行器尚未给出最终结果 |
| `Full x` | `∃ v, f x = TAcc v []` | 完整接受，完整消费 |
| `Ext x` | `PrefL Full x`，即 `∃ y, Full (x ++ y)` | 存在使输入完整接受的延伸（用户定义的 `Extendable`） |
| `Dead x` | `¬ Ext x` | 不可延伸 |
| `Doomed x` | `∀ y v r, f (x ++ y) ≠ TAcc v r` | 所有延伸都无法产生接受结果 |
| `Live` | `∀ x, Pending x → Ext x` | 等待的输入都还能被完成 |

HTTP 上用户的定义 `Extendable p x ⇔ ∃ y rq c, spec p (x ++ y) = OAccept rq [] c` 就是 `Ext (f_spec p) x`（`ILWeak.extendable_ext`）。

前缀闭包的基本性质：`ILWeak.pref_incl`、`ILWeak.pref_closed`、`ILWeak.pref_idem`、`ILWeak.pref_nil`。`Dead`、`Doomed` 对延伸封闭（`ILWeak.dead_closed`、`ILWeak.doomed_closed`），`Doomed ⇒ Dead`（`ILWeak.doomed_dead`）。

与 IL-III 的连接：把 `Full` 看作以恒等映射编码的语言，`ILResidual.Ext` 是带非空延伸的活前缀，于是 `Ext x ⇔ Full x ∨ ILResidual.Ext … Full x`（`ILWeak.ext_residual`）。

「已经接受某条报文并留下剩余字节」与「完整报文前缀」被明确区分：前者是 `TAcc v (b :: r)`，它不可延伸（`ILWeak.leftover_dead`），却不是注定失败。

## 3. IL134：接受、剩余与延伸

- `ILWeak.acc_ext`：`f x = TAcc v r` 时，`Ext x ⇔ r = []`（只需 `AccStable`）。
- `ILWeak.acc_not_doomed`：接受的输入不是注定失败。
- `ILWeak.ext_pending`：可延伸但未完整接受 ⇒ 等待（需 `AccStable`、`RejStable`）。
- `ILWeak.acc_boundary`：延伸被接受且剩余恰为延伸部分 ⇒ 原输入完整接受（需 `Trim`）。

HTTP 见证：`x_pend = "GET / HTTP/1.0" CRLF`，`lenient` 等待，加上 `CRLF` 后完整接受（`ILWeak.http_pending_ext`）；`x_left = x_pend ++ CRLF "A"`，`lenient` 接受并剩余 `"A"`，所以不可延伸，但既不是拒绝也不是注定失败（`ILWeak.http_leftover`）。

## 4. IL135：拒绝的闭包

| 方向 | 结论 | 条件 |
| --- | --- | --- |
| 拒绝 ⇒ 注定失败 | `ILWeak.rej_doomed` | `RejStable` |
| 注定失败 ⇒ 不可延伸 | `ILWeak.doomed_dead` | 无 |
| 不可延伸 ∧ 当前未接受 ⇒ 注定失败 | `ILWeak.doomed_iff` | `AccStable`、`Sfx`、`Trim` |
| 不可延伸 ⇏ 拒绝 | `ILWeak.http_leftover`（接受并留下剩余字节） | — |
| 注定失败 ⇏ 拒绝 | `ILWeak.sep_live`（永远等待的解码器） | — |

`doomed_iff` 的证明：若某个延伸 `x ++ y` 被接受、剩余 `r`，`Sfx` 给出被消费的前缀 `u`，`Trim` 给出 `f u = TAcc v []`；`u` 要么延伸 `x`（于是 `x` 可延伸），要么是 `x` 的前缀（于是由 `AccStable`，`x` 本身已被接受）。

## 5. IL136：`ONeedMore` 的语义

- 在等待的输入上，不可延伸与注定失败重合（`ILWeak.pending_dead_doomed`）。
- 可延伸与注定失败互斥（`ILWeak.pending_ext_not_doomed`）。
- 等待不推出可延伸：`f_more` 永远等待，满足全部四个性质，但没有任何输入可延伸（`ILWeak.sep_live`）。所以「等待」不能当作「还有合法延伸」使用。
- 对 `spec lenient` 是否有 `LiveP lenient`（每个等待的输入都可延伸）本轮没有证明，也没有反例，作为开放义务留下。

## 6. IL137：Weak 的刻画

抽象（`AccStable`、`Trim`，加一个符号）：

```
Weak x v  ⇔  f x = TAcc v []  ∨  Doomed x                      (ILWeak.weak_char)
```

三分支形式（再加 `RejStable`、`Sfx`）：

| `f x` | Weak 的条件 |
| --- | --- |
| `TAcc v' r` | `v' = v ∧ r = []` |
| `TRej` | 恒成立 |
| `TMore` | `Dead x`，即不可延伸 |

（`ILWeak.weak_cases`；等待时与观察无关，`ILWeak.weak_pending`。）在 `Live` 下等待分支为假，一次解析决定成员（`ILWeak.weak_live`）。

HTTP 实例：

- `ILWeak.ilw_char`：`ILw fam_spec w ⇔ be_spec lenient (qw_bytes w) = Some (qw_m w, qw_t w, qw_body w, []) ∨ ∀ y, be_spec lenient (qw_bytes w ++ y) = None`。
- `ILWeak.ilw_pers_or_doomed`：前一个析取支恰好是 `pers_at (be_spec lenient) w`。所以 Weak 语言 = `lenient` 一个 profile 的 Persistent 语言 ∪ `lenient` 下注定被拒的写出。
- `ILWeak.ilw_cases`：`ILProfile.ilw_spec_cases` 的等待分支现在是 `¬ Extendable lenient (qw_bytes w)`，不再提观察。

Weak 与 Strong、Persistent 的区别就在第二个析取支：允许拒绝，使得「注定失败的前缀」也成为成员，而这一部分由前缀闭包的补集决定。

## 7. IL138：判定性的归约

- `ILWeak.weak_dec_of`：观察有可判定相等时，若等待输入上的 `Dead` 可判定，则 `Weak` 可判定。
- `ILWeak.dead_dec_of`：反过来，若 `Weak` 可判定，则等待输入上的 `Dead` 可判定。两者等价。
- `ILWeak.weak_pi1`、`ILWeak.wok_dec`：`Weak x v ⇔ ∀ y, WOk v y (f (x ++ y))`，矩阵可判定。所以非成员有有限证书（一个后缀），成员一般没有。
- `ILWeak.full_dec`：`Full` 对单个输入可判定；`Dead x ⇔ ∀ y, ¬ Full (x ++ y)`。
- HTTP：`ILWeak.ilw_b dd` 是以 `dd` 为不可延伸性判定的布尔判定函数，`dd` 在 `lenient` 等待的输入上正确时 `ilw_b dd w = true ⇔ ILw fam_spec w`（`ILWeak.ilw_b_ok`）。若 `LiveP lenient` 成立，`dd` 取常值 `false` 即可（`ILWeak.ilw_live_dec`）。

剩余的计算性前提因此只有一个，且与观察无关：**`spec lenient` 在等待输入上的不可延伸性**。这里只说数学可判定性，没有讨论算法效率。

## 8. IL139：抽象分离

每个性质都有一个 `bool` 上的解码器满足其余三个，而刻画失败：

| 去掉的性质 | 解码器 | 失败的结论 | 定理 |
| --- | --- | --- | --- |
| `AccStable` | `f_noacc`：只接受长度为 2 的输入 | `Weak [false] true`，但既未接受也非注定失败（`weak_char` 失败） | `ILWeak.sep_acc` |
| `Trim` | `f_look`：读到两个符号后接受、只消费一个（一个符号的前瞻） | `Weak [true] true` 而右边为假（`weak_char` 失败）；`[true]` 等待、不可延伸，但 `¬ Weak [true] false`（`weak_cases` 失败） | `ILWeak.sep_trim` |
| `RejStable` | `f_rej`：空输入拒绝，其余接受 | `f [] = TRej` 但 `¬ Weak [] false`（`weak_cases` 的拒绝分支失败） | `ILWeak.sep_rej` |
| `Sfx` | `f_grow`：剩余比输入长 | `[true]` 等待、不可延伸，但 `¬ Weak [true] true`（`weak_cases` 失败） | `ILWeak.sep_sfx` |
| （`Live` 不由四者推出） | `f_more`：永远等待 | 四个性质都成立，`[]` 等待而不可延伸 | `ILWeak.sep_live` |

`weak_char` 只用 `AccStable` 与 `Trim`；`RejStable` 和 `Sfx` 只在三分支形式里出现。

## 9. IL140：汇总

`ILWeak.weak_closure` 汇总：`spec` 的四个性质，关闭分支的冗余，HTTP 上的两种刻画，以不可延伸性判定为参数的精确判定函数，`LiveP lenient` 下的无参判定，三个概念互不相同的见证，以及四个性质各自的必要性。

## 10. 局限

- `LiveP lenient`（等待总可延伸）没有证明也没有反驳；等待输入上的不可延伸性是否可判定也未解决。所以 Weak 成员判定目前是条件性的。
- HTTP 上没有构造出「等待且不可延伸」的见证，也没有构造出处于等待分支的 Weak 成员。
- `dead_dec_of` 只在抽象层成立：`qw_bytes` 不是满射，HTTP 层从 Weak 判定反推不可延伸性判定需要另外的论证。
- 判定只讨论数学可判定性，没有算法与效率。
- 观察仍是方法、目标、正文；SD 未改动；没有加入公理。
