# 互操作语言 IL-III-D（IL51–IL60）：计算性边界与有限状态刻画

源文件：`theories/ILCompute.v`（只依赖 `ILCode`、`ILOnline`、`ILFinite`、`ILResidual`；字节只作为有限字母表的一个实例出现，不涉及 HTTP 语义）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

本轮回答三个问题。

1. **有限状态实现与剩余表等价吗？** 在有限字母表上等价（`ILCompute.finite_state_iff`）：存在有限状态在线解码器 ⇔ 非空、前缀、一致，且存在合法剩余表。新的方向是从已有的有限状态解码器构造剩余表（`ILCompute.table_ok`），靠的是对短于状态数的字的有界搜索。不需要判定剩余等价，也不需要字母表上的可判定相等。
2. **离线与在线有严格差异吗？** 离线可实现对子语言封闭（`ILCompute.offline_downward`），在线不封闭。`L_P = {0ⁿ1 | P(n)}` 对任意谓词 `P` 都离线可实现（`ILCompute.lp_offline`），在线可实现当且仅当 `P` 可判定（`ILCompute.lp_online`）。所以在这一族中，无条件的严格分离恰好等价于存在不可判定谓词（`ILCompute.separation_iff`）；没有把这一存在性当作公理。
3. **在线可实现足以保证即时拒绝吗？** 不够。即时拒绝可实现 ⇔ 在线可实现 ∧ 非空前缀的可延伸性可判定（`ILCompute.prompt_char`）。`{0ⁿ1 0ᵐ1 | Q(n,m)}` 对任意布尔函数 `Q` 都在线可实现，但即时拒绝要求 `∃m, Q(n,m)` 可判定（`ILCompute.lq_separation`）。

IL60 把 IL-III 的各层合成一条定理 `ILCompute.realizability_hierarchy`（第 7 节）。

## 1. IL51：有限字母表

| 定义或定理 | 内容 |
| --- | --- |
| `ILCompute.FinAlph alph` | 每个符号都在列表 `alph` 中 |
| `ILCompute.byte_fin` | 字节是有限字母表（`ILCompute.all_bytes`，256 个） |
| `ILCompute.words`、`ILCompute.upto` | 长度为 `n` 的全部字；长度小于 `N` 的全部字，短的在前 |
| `ILCompute.upto_in` | 长度 `< N` 的字都在 `upto N` 中 |

只用到可枚举性，没有用到符号相等的可判定性。

## 2. IL52：首次提交前的可达状态

`ILCompute.shorten`：设 `D` 是有限状态的（可达状态单射编号到 `{0..N−1}`）。若读 `x` 后 `D` 仍在运行且未提交、处于状态 `s`，则存在长度 `< N` 的字 `y`，读 `y` 后同样未提交、处于 `s`。证明对 `|x|` 归纳：`|x| ≥ N` 时，`x` 的前 `N+1` 个前缀都未提交（`ILCompute.quiet_prefix`），鸽巢给出两个前缀到达同一状态，删去中间一段。

只保留首次提交之前的状态：「未提交且在运行」是 `run` 的输出为空、状态为 `SRun`。提交之后回到初始状态的部分不参与搜索。

## 3. IL53：由有限状态解码器构造剩余表

设 `D` 在线实现 `L`，是有限状态的，字母表有限。`ILCompute.table`：

| 部分 | 定义 |
| --- | --- |
| 编号 | `ILCompute.idx0`：交换编号使初始状态为 0 |
| 代表 `trep j` | 在 `upto N` 中找第一个读后未提交、到达编号为 `j` 的状态的字；找不到则取 `[]` |
| 状态 `tst j` | 代表到达的状态（找不到时为初始状态） |
| 转移 | 按 `D` 在 `tst j` 上的一步：继续到 `s'` 记为 `RNeed (idx0 s')`，提交记为 `RCommit v 0`，拒绝照抄 |

`ILCompute.table_ok`：这张表满足 `RtabOk`。关键是 `ILCompute.tst_hit`：凡是未提交可达的状态 `s`，由 IL52 它被某个短字达到，搜索一定找到代表，且代表到达的就是 `s`（编号单射）。条件中的剩余都由 `ILResidual.state_res` 从状态读出。

编号没有被达到的 `j` 退化为初始状态的副本，仍满足 `RtabOk`。所以这张表一般不是约化的，状态数是 `N` 而不是最小值；要得到最小表还需判定剩余等价（第 8 节）。

没有用到的东西：剩余等价的可判定性、`V` 上的可判定相等、字母表上的可判定相等、即时拒绝。`NeedMore` 到永远不能完成码字的状态也照常处理：它在表里是一个代表，剩余为空。

## 4. IL54：有限状态刻画

`ILCompute.finite_state_iff`：对任意满足 `FinAlph alph` 的字母表，

(∃ D, OnlineRealizes D L ∧ FiniteState D) ⇔ NonEmpty ∧ PrefixFree ∧ Coherent ∧ ∃ t, RtabOk t。

→ 由 `ILFinite.online_char` 与 IL53；← 由 `ILResidual.rt_realizes`、`ILResidual.rt_finite`。这补上了 IL50 的缺口，前提是字母表有限；HTTP 字节满足这个前提（`ILCompute.byte_fin`）。

## 5. IL55–IL56：离线与在线

| 定理 | 结论 |
| --- | --- |
| `ILCompute.offline_downward` | `L' ⊆ L` 且 `D` 离线实现 `L` ⇒ `D` 离线实现 `L'` |
| `ILCompute.lp_offline` | 对任意 `P : nat → Prop`，`{0ⁿ1 | P(n)}` 离线可实现（用 `{0ⁿ1}` 的在线解码器转成的离线解码器） |
| `ILCompute.lp_online` | `{0ⁿ1 | P(n)}` 在线可实现 ⇔ `P` 可判定（存在 `f : nat → bool`，`P n ↔ f n = true`） |
| `ILCompute.lp_separation` | `P` 不可判定 ⇒ 离线可实现但不在线可实现 |
| `ILCompute.separation_iff` | 这一族中存在「离线可实现而不在线可实现」的语言 ⇔ 存在不可判定谓词 |

离线 `Realizes` 只约束码字开头的输入，对语言之外的输入不要求任何东西，所以对子语言封闭。在线实现对所有输入都要求可靠（IL25），于是精确码表必要（IL31），码表就是判定程序。

无条件分离为什么不证：`separation_iff` 右边「存在不可判定谓词」在不加公理的 Rocq 中不可证。加上经典逻辑与构造性不定描述（这两条公理与 Rocq 的一致性是已知的）之后，每个谓词都可判定，右边为假。所以这里把它写成等价，不把它当作公理。

## 6. IL57–IL59：即时拒绝

| 定义 | 含义 |
| --- | --- |
| `ILCompute.Extendable p` | 存在码字 `w` 与 `z`，`enc w = p ++ z`（`p` 本身是码字也算） |
| `ILCompute.Viable x` | `x` 是若干码字之后跟一个空串或可延伸前缀 |
| `ILCompute.PromptRealizes D` | `D` 在线实现 `L`，且对每个输入，`D` 仍在运行 ⇔ 输入可行 |

`Viable` 按码字序列定义，所以提交之后重新开始解码的情况自动包含在内。空输入总是可行的，空语言也一样：此时解码器在初始状态运行，不需要知道 `L` 是否为空。

| 定理 | 结论 |
| --- | --- |
| `ILCompute.prompt_ext_dec` | 即时拒绝的解码器给出非空前缀可延伸性的判定程序：码表有值，或读后未提交且在运行 |
| `ILCompute.pdec_prompt` | 码表 + 非空前缀的可延伸性判定程序 ⇒ `odec_of` 构造是即时拒绝的 |
| `ILCompute.prompt_char` | 即时拒绝可实现 ⇔ 在线可实现 ∧ 非空前缀的可延伸性可判定 |

只要求非空前缀：空前缀是否可延伸就是「`L` 非空」，这是一个命题，不是解码器能判定的东西，也不影响拒绝行为（解码器从不在读入第一个符号之前拒绝）。

严格性：`ILCompute.encq` 编码 `(n, m)` 为 `0ⁿ 1 0ᵐ 1`，语言 `ILCompute.LQ Q` 为 `Q n m = true`。

| 定理 | 结论 |
| --- | --- |
| `ILCompute.lq_code`、`ILCompute.lq_online` | 对任意布尔函数 `Q`，非空、前缀、一致，有精确码表，在线可实现 |
| `ILCompute.lq_ext` | `0ⁿ1` 可延伸 ⇔ `∃ m, Q n m = true` |
| `ILCompute.lq_prompt_dec` | 即时拒绝可实现 ⇒ `λ n. ∃ m, Q n m = true` 可判定 |
| `ILCompute.lq_separation` | 该谓词不可判定 ⇒ 在线可实现但不能即时拒绝 |

精确码表判定「完整的串是不是码字」（这里是 `Q n m` 的值），即时拒绝还要判定「这个前缀能不能接成码字」（这里是 `∃ m`），后者一般更难。

## 7. IL60：IL-III 可实现性层次

`ILCompute.realizability_hierarchy` 的各项：

| 层 | 刻画 | 与下一层的关系 |
| --- | --- | --- |
| 即时拒绝 | 在线 ∧ 非空前缀可延伸性可判定 | ⊆ 在线；`LQ Q` 在 `∃m Q` 不可判定时严格 |
| 有限状态（有限字母表） | 三条码性质 ∧ 剩余表 | ⊆ 在线；`{0ⁿ1ⁿ2}` 严格（`ILFinite.l1_not_finite`） |
| 在线 | 三条码性质 ∧ 精确码表 | ⊆ 离线（`ILOnline.online_offline`）；`L_P` 在 `P` 不可判定时严格 |
| 离线 | 对子语言封闭 | — |

另有：有限状态不推出有限语言（`ILFinite.l2_infinite`、`ILFinite.l2_finite`）。有限语言的有限状态实现见 IL37，最小状态见 IL48。

即时拒绝与有限状态之间的关系没有在本轮研究。

## 8. 边界

- 「在线 ⊊ 离线」与「即时拒绝 ⊊ 在线」都以存在不可判定谓词为条件，没有无条件结论；理由见第 5 节。
- `lq_prompt_dec` 只给出一个方向；`∃m Q` 可判定时 `LQ Q` 能否即时拒绝没有证明（还需要判定 `0ⁿ`、`0ⁿ1 0ᵏ` 等前缀的可延伸性）。
- IL53 构造的剩余表不是约化的；在有限字母表上构造最小表需要判定剩余等价，没有做。
- 有限状态刻画要求有限字母表；无限字母表上 IL50 的缺口依旧。
- 仍没有 HTTP 实例：`qw_ok` 是否有精确码表、可延伸性是否可判定、是否有有限状态实现，留给 IL-IV。
