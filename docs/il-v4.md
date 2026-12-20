# 互操作语言 IL-III-B（IL31–IL40）：一般在线刻画与有限资源

源文件：`theories/ILFinite.v`（只依赖 `ILCode`、`ILOnline`，不依赖任何 HTTP 定义）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

- **精确码表是必要的**（IL31）。任何在线实现 `L` 的解码器 `D` 都给出一张精确码表 `ILFinite.tbl_of D`：`tbl_of D x = Some v` 当且仅当从初始状态读 `x` 时，第一次提交恰好发生在 `x` 的最后一个符号、观察为 `v`（`ILFinite.online_exact_table`）。证明用到的是 `OnlineRealizes` 对**所有输入**的可靠性条件和输出单调性；IL-II 的离线 `Realizes` 没有这一条，推不出同样的结论。
- **任意语言的在线刻画**（IL32）。在线可实现 ⇔ 非空、前缀、观察一致，并且存在精确码表（`ILFinite.online_char`）。IL-III-A 只对有限语言给出等价，对任意语言只有充分条件；IL31 补上了必要方向，IL-III-A 留下的「精确码表是否必要」由此关闭。
- **有限状态、有限缓存、有限输出是三个不同的问题**，本阶段分别处理：
  - 缓存：有限语言构造 `fin_odec` 的缓存始终是空或某个码字的非空真前缀，长度至多 `M − 1`，`M` 为最长码字长度；一步之内的临时缓存可以到 `M`（IL34–IL35）。
  - 状态：可达状态落在 `[] :: P` 中，`P` 是码字非空真前缀的无重复列表，所以至多 `1 + |P|` 个；并有一个状态类型就是 `Fin.t (1 + |P|)` 的解码器 `ILFinite.fsd`（IL36–IL37）。
  - 输出：观察值的大小不受限制。IL39 表明，帧（码字边界）是有限状态的，观察却可以迫使状态数无界。
- **即时拒绝**（IL38）与精确码表（完备性）分开表述：`fin_odec` 在某一步拒绝，当且仅当没有码字以「已缓存 + 当前符号」开头（`ILFinite.fin_prompt_reject`）。精确码表本身不要求拒绝：只用码表的构造 `ILOnline.tbl_odec_realizes` 从不拒绝，同样在线实现 `L`。
- **识别、帧、观察、存储四者分离**（IL39）：
  - `{0ⁿ1ⁿ2 | n ≥ 1}`，观察为常量：在线可实现，但没有任何有限状态解码器实现它（`ILFinite.l1_online`、`ILFinite.l1_not_finite`）。识别本身需要无界存储。
  - `{0ⁿ1 | n ≥ 0}`，观察为常量：语言无限（`ILFinite.l2_infinite`），有一个单状态解码器实现它（`ILFinite.l2_finite`）。
  - 同样的码字，观察为 `n`：在线可实现，但没有有限状态解码器（`ILFinite.l3_online`、`ILFinite.l3_not_finite`）。帧是正则的；必须把长度带进观察，才迫使状态无界。
- IL40 把以上合成一条定理 `ILFinite.finite_resource_char`。

## 1. IL31：精确码表的必要性

`ILFinite.fc_end D s x`：从状态 `s` 读 `x`，若第一次提交的剩余输入为空，就返回该观察，否则返回 `None`。`ILFinite.tbl_of D := fc_end D (oinit D)`。

| 定理 | 结论 |
| --- | --- |
| `ILFinite.fc_end_first` | `fc_end D s x = Some v` ⇔ `first_commit D s x = Some (v, [])` |
| `ILFinite.first_commit_split` | 第一次提交把输入切成「提交点之前」与剩余输入，前一段上的提交序列恰为 `[v]` |
| `ILFinite.online_exact_table` | `OnlineRealizes D L` ⇒ `ExactTable L (tbl_of D)` |

两个方向：

- 码字 `enc w`：完备性给出整段读完提交 `[view w]`，不提前提交给出任何真前缀上提交为空，所以第一次提交恰在末尾，`tbl_of D (enc w) = Some (view w)`。
- `tbl_of D x = Some v`：`x` 上的提交序列是 `[v]`。可靠性条件对**任意**输入成立，得到 `x = encs ws ++ z`，`map view ws = [v]`，即 `x = enc w ++ z`、`view w = v`。若 `z ≠ []`，读 `enc w` 时就已提交，与「第一次提交在 `x` 的末尾」矛盾，所以 `z = []`。

`tbl_of D` 是由 `D` 直接算出来的 Rocq 函数，所以这里的「精确码表」就是可计算的精确码表，和 IL-III-A 中充分条件所用的码表是同一个概念。

## 2. IL32：任意语言的在线刻画

`ILFinite.online_char`：对任意 `A V W enc view L`，

(∃ D, OnlineRealizes D L) ⇔ NonEmpty ∧ PrefixFree ∧ Coherent ∧ ∃ tbl, ExactTable L tbl。

必要方向是 `ILOnline.online_code` 加 IL31；充分方向是 IL-III-A 的 `ILOnline.tbl_odec_realizes`。没有对语言作有限性或可判定性假设，也没有用排中律：可判定性体现为码表是 Rocq 函数。

## 3. IL33：可达状态与有限状态

| 定义 | 含义 |
| --- | --- |
| `ILFinite.Reach D s` | 存在输入 `x`，从初始状态读 `x` 后仍在运行，处于状态 `s` |
| `ILFinite.FiniteState D` | 存在 `N` 与 `idx : ost D → nat`，可达状态的 `idx` 都 `< N`，且 `idx` 在可达状态上单射 |

用「单射编号到 `{0..N−1}`」表述有限状态，不需要状态类型上的可判定相等，鸽巢论证（`ILFinite.php`）也就是构造性的。`ILFinite.reach_init`、`ILFinite.reach_run`：初始状态可达，可达状态继续运行得到的状态可达。

## 4. IL34–IL35：缓存不变式与缓存上界

以下对 IL-III-A 的有限语言构造 `fin_odec ws`（`ws` 是码字对应写出的有限列表，符号相等可判定）证明，**不需要**任何码性质。

| 定理 | 结论 |
| --- | --- |
| `ILFinite.fin_step` | 单步展开：新缓存 `buf ++ [a]` 是码字则提交并清空；否则是某码字前缀则继续；否则拒绝 |
| `ILFinite.fin_reach_inv` | 可达缓存满足 `ILFinite.Inv`：为空，或非空且是某个码字的**真**前缀 |
| `ILFinite.fin_buffer_bound` | 可达缓存长度 `≤ M − 1`，`M` 为 `ILFinite.M`（最长码字长度） |
| `ILFinite.fin_step_bound` | 一步之内，未拒绝时的临时缓存 `s ++ [a]` 长度 `≤ M` |

两个界都可以取到（这一点没有形式化）：读到长度为 `M` 的码字的倒数第二个符号时缓存长度为 `M − 1`，读最后一个符号的那一步临时缓存长度为 `M`，随即提交清空。所以「步与步之间的缓存」与「步内的临时缓存」分开陈述。

## 5. IL36：状态数上界

| 定义或定理 | 内容 |
| --- | --- |
| `ILFinite.pfx c` | `c` 的非空真前缀 `firstn k c`，`1 ≤ k < |c|` |
| `ILFinite.P` | 所有码字的 `pfx` 去重后的列表 |
| `ILFinite.Sts` | `[] :: P` |
| `ILFinite.fin_state_bound` | 可达状态都在 `Sts` 中 |
| `ILFinite.fin_finite_state` | `fin_odec` 是有限状态的，`N = 1 + |P|`，编号为在 `Sts` 中的位置 |

所以可达状态至多 `1 + |P|` 个（另外 `|P| ≤ Σ (|enc w| − 1)` 显然成立，没有形式化）。

## 6. IL37：显式有限载体

`ILFinite.fsd` 的状态类型是 `Fin.t n`，`n = ILFinite.n = 1 + |P|`。状态 `f` 表示缓存 `nth f Sts`（`ILFinite.dec_st`）；步进先解码出缓存，按 `fin_odec` 走一步，再把新缓存编码回 `Fin.t n`（`ILFinite.enc_st`；新缓存满足 `Inv`，所以必在 `Sts` 中）。

| 定理 | 结论 |
| --- | --- |
| `ILFinite.fsd_sim` | 对任意输入，`fsd` 与 `fin_odec` 的提交序列相同，最终状态按 `dec_st` 对应 |
| `ILFinite.fsd_realizes` | 非空、前缀、一致的有限码，`fsd` 在线实现它 |
| `ILFinite.fsd_carrier` | `Fin.t n` 的全部元素在列表 `fin_all n` 中，且该列表长度为 `1 + |P|` |
| `ILFinite.fsd_finite_state` | `fsd` 是有限状态的 |

载体本身就是有限类型，不只是「可达部分有限」。

## 7. IL38：即时拒绝

`ILFinite.fin_prompt_reject`：对任意缓存 `buf` 与符号 `a`，`fin_odec` 在这一步拒绝 ⇔ 没有码字以 `buf ++ [a]` 为前缀。也就是说，一旦输入不可能再扩展成码字序列的开头，`fin_odec` 在这个符号上就拒绝，不多读。

这一性质属于具体构造，不属于 `OnlineRealizes`：在线可实现只要求不提交非码字。精确码表（IL31–IL32）只涉及完备性与可靠性，与何时拒绝无关；只用码表的构造从不拒绝，也在线实现同一语言。

## 8. IL39：识别、帧、观察、存储的分离

字母表为 `nat`。四个概念：

- **识别**：判定输入是否为码字序列的开头。
- **帧**：确定码字边界，即在何处提交。
- **观察**：提交的值。
- **存储**：解码器的状态。

| 语言 | 观察 | 结论 | 定理 |
| --- | --- | --- | --- |
| `{0ⁿ1ⁿ2 | n ≥ 1}`（`ILFinite.enc1`、`ILFinite.L1`） | 常量 | 非空、前缀、一致，有精确码表 `ILFinite.tbl1`，所以在线可实现；任何实现它的解码器都不是有限状态的 | `ILFinite.l1_code`、`ILFinite.l1_online`、`ILFinite.l1_not_finite` |
| `{0ⁿ1 | n ≥ 0}`（`ILFinite.enc2`、`ILFinite.L2`） | 常量（`ILFinite.view2`） | 语言无限；单状态解码器 `ILFinite.d2` 实现它 | `ILFinite.l2_infinite`、`ILFinite.l2_finite` |
| 同上 | `n`（`ILFinite.view3`） | 在线可实现（码表 `ILFinite.tbl3`）；任何实现它的解码器都不是有限状态的 | `ILFinite.l3_code`、`ILFinite.l3_online`、`ILFinite.l3_not_finite` |

两条「非有限状态」的证明都是同一个鸽巢论证（`ILFinite.pump_states`）：码字的真前缀 `0^k` 上解码器仍在运行且未提交（`ILFinite.prefix_running`），有限状态时存在 `1 ≤ i < j` 使读 `0^i` 与 `0^j` 后处于同一状态 `s`（`ILFinite.run_after` 把之后的执行接到 `s` 上）。

- 对 `L1`：从 `s` 读 `1^i 2` 会提交（因为 `0^i 1^i 2` 是码字），于是 `0^j 1^i 2` 上也提交；可靠性要求它以某个码字 `0^m 1^m 2` 开头，得 `m = j = i`，矛盾。
- 对 `L2` 观察为 `n`：从 `s` 读 `1` 时，既要提交 `i`，又要提交 `j`，矛盾。

后一个例子说明，观察携带整个长度（或更一般地，整个消息体）时，即使帧是正则的，解码器也不能是有限状态的；「有限状态」必须同时谈帧与观察，不能只看帧。

## 9. IL40：资源刻画

`ILFinite.finite_resource_char` 是以下结论的合取：

1. 任意语言：在线可实现 ⇔ 非空、前缀、一致 ∧ 存在精确码表。
2. 有限的非空、前缀、一致码：`fsd` 在线实现它且是有限状态的（载体 `Fin.t (1 + |P|)`），`fin_odec` 的可达缓存长度 `≤ M − 1`。
3. `L1`：在线可实现，但没有有限状态的实现。
4. `L2`（观察为常量）：语言无限，有有限状态的实现。
5. `L2`（观察为 `n`）：在线可实现，但没有有限状态的实现。

于是：有限语言 ⇒ 有限状态；有限状态不推出有限语言（4）；在线可实现不推出有限状态（3、5）；帧有限状态不推出解码器有限状态（4 对 5）。

## 10. 验收要求的对应

| 要求 | 处理 |
| --- | --- |
| IL31、IL32 优先 | `online_exact_table`、`online_char` 对任意语言成立，没有有限性假设 |
| 不把结论写进定义 | `tbl_of` 只是「第一次提交恰在末尾」；精确性由完备、不提前提交、可靠三条推出 |
| 有限状态、有限缓存、有限输出分开 | 缓存界（IL35）、状态界与有限载体（IL36–IL37）、观察无界的反例（IL39 第三行）分别陈述 |
| 精确码表与即时拒绝分开 | IL31–IL32 不涉及拒绝；IL38 只对 `fin_odec` |
| 临时缓存可以到 `M` | `fin_step_bound` 单独陈述 |
| 无限语言的分离例子 | `L1`（在线但非有限状态）、`L2`（无限但有限状态） |
| 识别、帧、观察、存储分开 | 第 8 节；`L2` 与 `L2`/`view3` 只差观察 |
| 不用公理、不用经典逻辑 | `scripts/check-il.sh` 对全部 IL 结论做 `Print Assumptions` |

## 11. 边界

- 有限状态只就「可达状态单射编号」定义；`1 + |P|` 只是上界，最小状态数见 `il-v5.md`。
- 没有研究延迟（提交在码字末尾，零前瞻已由 `OnlineRealizes` 规定），也没有研究观察值的表示大小：`L2`/`view3` 只说明观察无界会迫使状态无界。
- 即时拒绝只对 `fin_odec` 证明；对任意语言，「输入不可扩展即拒绝」需要判定「是否某码字序列的前缀」，本阶段没有给出对应的一般刻画。
- 有限状态的刻画（哪些无限语言有有限状态实现）没有给出；`L2` 只是存在性例子。
- 完备性仍要求提交后回到初始状态。
- 仍没有 HTTP 实例：`qw_ok` 的精确码表没有构造，IL32 把它的在线可实现性归结为这张码表的存在。
