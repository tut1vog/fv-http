# 互操作语言 IL-III-A（IL21–IL30）：在线解码与分块不变性

源文件：`theories/ILOnline.v`（只依赖 `ILCode`，不依赖任何 HTTP 定义）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

- 对**任意**在线解码器，任意分块方式（包括空块、任意切点、逐字节）得到的提交序列与最终状态都和整段输入相同，结论是等式（`ILOnline.chunk_invariance`、`ILOnline.bytes_invariance`）。追加输入不会撤销已提交的观察（`ILOnline.output_monotone`），拒绝不可恢复（`ILOnline.reject_absorbing`）。这些都由 `ILOnline.run_app` 归纳证明，没有写进定义。
- 在线可实现（`ILOnline.OnlineRealizes`）要求零额外前瞻：码字最后一个符号到达时恰好提交它的观察，并回到初始状态；任何真前缀都不提交；对语言之外的输入也只提交由开头的码字序列得到的观察。
- 有限语言：在线可实现 ⇔ 非空、前缀码、观察一致 ⇔ 离线（IL-II 意义）可实现（`ILOnline.finite_online_char`、`ILOnline.finite_online_offline`）。构造的解码器在没有码字能接上时立即拒绝。
- 任意语言：在线可实现推出这三条码性质（经 `ILOnline.online_offline` 化为离线解码器）；给定可计算的精确码表时可以构造在线解码器（`ILOnline.online_table_char`）。精确码表是否必要仍开放。

## 1. IL21：模型

在线解码器 `ILOnline.odec` 由状态类型、初始状态和单符号步进组成。步进的结果 `ILOnline.ores` 有三种，互不相同：

| 结果 | 含义 |
| --- | --- |
| `RNeed s` | 继续读，进入状态 `s` |
| `RCommit v s` | 提交观察 `v`（不可撤销），以状态 `s` 继续读下一条 |
| `RReject` | 拒绝；之后不再提交任何东西 |

模型里没有输入结束信号：解码器不能「缓存全部输入等 EOF」，提交只能发生在某一步之内。本阶段允许无界状态（缓存），有限资源留给 IL-III-B。

## 2. IL22–IL24：执行语义与不变性

| 定义 | 含义 |
| --- | --- |
| `ILOnline.run` | 整段输入：返回提交序列与最终状态（`SRun s` 或 `SRej`） |
| `ILOnline.feed` | 在已有结果上再喂一块；已拒绝则不变 |
| `ILOnline.run_chunks`、`ILOnline.run_bytes` | 按块、按字节喂 |

| 定理 | 结论 |
| --- | --- |
| `ILOnline.run_app` | `run (x ++ y) = feed (run x) y`（核心引理，对输入归纳） |
| `ILOnline.chunk_invariance` | `run_chunks cs = run (concat cs)`：提交序列与剩余状态都相等 |
| `ILOnline.bytes_invariance`、`ILOnline.chunkings_agree` | 逐字节与整段相同；拼接相同的两种分块结果相同 |
| `ILOnline.output_monotone` | `run x` 的提交序列是 `run (x ++ y)` 的前缀 |
| `ILOnline.reject_absorbing` | 拒绝后再多输入，结果不变 |

这些对任何解码器成立，不依赖语言或码性质。

## 3. 在线可实现与 IL25–IL26

`ILOnline.OnlineRealizes D L` 三条：

1. **完备、零前瞻**：`L` 中每个写出，`run init (enc w) = ([view w], SRun init)`。
2. **不提前提交**：码字的任何真前缀上提交序列为空。
3. **对所有输入可靠**（包括语言之外的输入）：任意输入 `x` 上的提交序列等于某个 `L` 中写出序列的观察序列，并且这些写出的编码依次位于 `x` 的开头。

| 定理 | 结论 |
| --- | --- |
| `ILOnline.online_seq` | 任意码字序列的拼接被完整读出，观察序列等于写出序列的观察，结束于初始状态（在线完备） |
| `ILOnline.online_boundary` | 码字恰好在最后一个符号到达时提交，在此之前不提交 |
| `ILOnline.online_sound_prefix` | 在线可靠：提交的一定是开头的码字 |

语言之外的输入上，定义只约束「不提交非码字」；何时拒绝由构造决定（第 4 节）。

## 4. IL27–IL28：构造

`ILOnline.odec_of tbl ext`：状态是上次提交以来读到的符号。每读一个符号，缓存是码表认识的码字就提交并清空，否则若 `ext` 说还可能接成码字就继续，否则拒绝。

| 构造 | 前提 | 拒绝行为 | 定理 |
| --- | --- | --- | --- |
| 一般 | 非空、前缀、一致；精确码表；`ext` 在码字的真前缀上为真（`ILOnline.ExtOk`） | 由 `ext` 决定 | `ILOnline.odec_realizes` |
| 只有码表（IL28） | 非空、前缀、一致；精确码表 | 从不拒绝 | `ILOnline.tbl_odec_realizes` |
| 有限语言（IL27） | 非空、前缀、一致；符号相等可判定 | 缓存不是任何码字的前缀时立即拒绝（`ILOnline.fext_exact`） | `ILOnline.fin_odec_realizes` |

有限语言的码表 `ILOnline.ftbl` 在观察一致时是精确码表（`ILOnline.ftbl_exact`）；扩展测试 `ILOnline.fext` 恰好判定「某个码字以缓存为前缀」。可靠性的证明对缓存做不变式归纳（`ILOnline.odec_sound_gen`）；「不提前提交」由可靠性加前缀性得到：提前提交意味着一个码字是另一个码字的真前缀。

## 5. IL29–IL30：桥接与刻画

**在线到离线**：`ILOnline.offline_of` 运行到第一次提交为止，返回观察与剩余输入。`ILOnline.online_offline`：在线实现 `L` 的解码器给出 IL-II 意义下实现 `L` 的离线解码器。于是在线可实现推出非空、前缀、一致（`ILOnline.online_code`）。

**刻画**：

| 范围 | 必要 | 充分 | 定理 |
| --- | --- | --- | --- |
| 有限语言 | 非空、前缀、一致 | 同左（符号相等可判定） | `ILOnline.finite_online_char`（⇔） |
| 有限语言 | — | — | `ILOnline.finite_online_offline`：在线可实现 ⇔ 离线可实现 |
| 任意语言 | 非空、前缀、一致 | 同左 + 可计算精确码表 | `ILOnline.online_table_char` |

所以对有限语言，Persistent 可实现、在线可实现、非空观察一致前缀码三者等价；在线并不比离线多要求任何东西，因为前缀码本身就保证「码字完整到达时已经可以判定」。

## 6. 验收要求的对应

| 要求 | 处理 |
| --- | --- |
| 区分 NeedMore、Reject、Commit | `ores` 的三个构造子；拒绝不可恢复 |
| 不允许缓存全部输入等 EOF | 模型没有 EOF；完备性要求在码字最后一个符号处提交，且回到初始状态 |
| 分块不变性覆盖空块与任意切点 | 对任意 `list (list A)` 证明，空块与任意切点都包含在内 |
| 不把分块不变性写进定义 | `run_chunks` 用 `fold_left feed` 定义，等式由 `run_app` 归纳证明 |
| 明确语言之外输入的行为 | 可靠性条件对所有输入；有限构造在无码字可接时立即拒绝 |
| 允许无界缓存 | 缓存是 `list A`，长度不受限 |
| 复用 IL-II、与 HTTP 解耦 | 只依赖 `ILCode`（码性质、`ExactTable`、`cstrip`、`Realizes`） |

## 7. 边界

- 缓存无界，没有讨论状态数、缓存大小、观察输出空间与延迟（IL-III-B）。
- 完备性要求提交后回到初始状态；允许回到「等价状态」的更弱版本没有研究。
- 无限语言的在线可计算刻画在本阶段只有充分条件；必要性（精确码表必要）由 IL-III-B 的 `ILFinite.online_exact_table` 补上，见 `il-v4.md`。
- 本阶段没有 HTTP 实例：`qw_ok` 是无限语言，它的精确码表需要判定「一个字节串恰好是某个 `qw_ok` 写出的编码」，没有构造。
