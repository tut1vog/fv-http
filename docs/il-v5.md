# 互操作语言 IL-III-C（IL41–IL50）：剩余等价与最小状态

源文件：`theories/ILResidual.v`（只依赖 `ILCode`、`ILOnline`、`ILFinite`，不依赖任何 HTTP 定义）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

- **带观察的剩余等价**（IL41–IL43）：前缀 `p` 的剩余 `Res p z v` 表示 `p ++ z` 恰是某个码字、观察为 `v`；两个前缀剩余等价（`ILResidual.REq`）当且仅当对所有 `z`、`v` 剩余相同。它是等价关系，并对追加输入同余（`ILResidual.req_congr`）。
- **一个状态只对应一个剩余类**（IL45）：对任意在线实现 `L` 的解码器，读入后处于同一运行状态（且尚未提交）的两个前缀剩余等价（`ILResidual.same_state_req`）。原因是剩余可以从状态读出：`Res p z v` ⇔ 从该状态读 `z` 第一次提交恰在末尾且观察为 `v`（`ILResidual.state_res`），这一步用到 IL31 的精确码表。
- **通用状态下界**（IL46）：`k` 个两两不等价的活前缀到达 `k` 个两两不同的可达运行状态，对**任意**满足 `OnlineRealizes` 的解码器成立（`ILResidual.state_lower_bound`）；有限状态时 `k ≤ N`（`ILResidual.state_count_bound`）。两两不等价的活前缀可以任意多时，没有有限状态实现（`ILResidual.unbounded_not_finite`）。
- **剩余表构造**（IL47）：给定有限的剩余表（状态 `0..n−1`，每个状态有一个代表前缀，转移满足剩余条件），表解码器在线实现 `L` 且是有限状态的（`ILResidual.rt_realizes`、`ILResidual.rt_finite`）。
- **最小性**（IL48）：剩余表约化（代表都是活前缀、两两不等价）时，表解码器恰有 `n` 个可达运行状态，每个活前缀恰与一个代表等价，任何在线实现 `L` 的解码器都至少有 `n` 个不同的可达运行状态（`ILResidual.rt_minimal`）。所以在有约化剩余表的条件下，

  min_D |Reach(D)| = n = |LivePrefix(L)/≡_L|，

  只数运行状态，拒绝状态不计。
- **统一重推 IL39，并给出状态压缩实例**（IL49）：`{0ⁿ1ⁿ2}` 与「`{0ⁿ1}` 观察为 `n`」都有任意多两两不等价的活前缀，所以没有有限状态实现；`{0ⁿ1}` 观察为常量时最小状态数为 1。`{00, 10}` 观察为常量时最小状态数为 2，而 IL36 的前缀构造用 3 个；两个码字观察不同时最小状态数为 3。
- **有限状态可实现性**（IL50）：必要条件是三条码性质、精确码表，以及两两不等价活前缀的个数有上界；充分条件是三条码性质加一张合法剩余表（`ILResidual.finite_state_char`）。两者之间的缺口在第 9 节说明。
- **拒绝不在必要条件里**：在没有码字能接上的输入上，两个正确解码器可以一个拒绝、一个继续读（`ILResidual.reject_free`）。

## 1. IL41–IL43：活前缀、剩余、剩余等价

| 定义 | 含义 |
| --- | --- |
| `ILResidual.Res p z v` | 存在 `w ∈ L`，`enc w = p ++ z`，`view w = v` |
| `ILResidual.Ext p` | 存在非空 `z` 与 `v` 使 `Res p z v`，即 `p` 是某码字的真前缀 |
| `ILResidual.Live p` | `p = []` 或 `Ext p` |
| `ILResidual.REq p q` | 对所有 `z`、`v`，`Res p z v ↔ Res q z v` |

`ILResidual.req_refl`、`ILResidual.req_sym`、`ILResidual.req_trans`：等价关系。剩余带着观察：两个前缀即使能接上的后缀完全相同，观察不同也不等价。这正是第 8 节 `{00, 10}` 两种观察下最小状态数不同的原因。

## 2. IL44：转移同余

语言层：

| 定理 | 结论 |
| --- | --- |
| `ILResidual.res_app` | `Res (p ++ y) z v ↔ Res p (y ++ z) v` |
| `ILResidual.req_congr` | `REq p q ⇒ REq (p ++ y) (q ++ y)` |
| `ILResidual.req_ext` | 等价保持「是码字真前缀」 |

解码器层，对实现 `L` 的解码器 `D`，`p`、`q` 等价，读入后分别处于运行状态 `sp`、`sq`（未提交）。后缀分三类：

| 后缀 | 行为 | 定理 |
| --- | --- | --- |
| 完成码字（`Res p z v`） | 从 `sp`、`sq` 读 `z` 都提交 `[v]` 并回到初始状态 | `ILResidual.trans_complete` |
| 码字的真延伸（`Res p (y ++ z) v`，`z ≠ []`） | 读 `y` 都不提交、都在运行，且 `p ++ y`、`q ++ y` 仍等价 | `ILResidual.trans_extend` |
| 不可延伸 | 不作任何断言 | `ILResidual.reject_free` 给出两个都正确、行为不同的解码器 |

`OnlineRealizes` 允许解码器在不可能完成的输入上一直 NeedMore，所以第三类上不同解码器可以有不同的拒绝策略，同余也就只能对前两类陈述。

## 3. IL45：同状态 ⇒ 剩余等价

| 定理 | 结论 |
| --- | --- |
| `ILResidual.running_of_live` | 活前缀读入后解码器仍在运行，且未提交 |
| `ILResidual.fc_end_after` | 先读 `p` 到状态 `s` 且未提交，则「第一次提交在末尾」的判定从 `s` 接着做 |
| `ILResidual.state_res` | `Res p z v ↔ fc_end D s z = Some v` |
| `ILResidual.same_state_req` | `p`、`q` 读入后处于同一状态 ⇒ `REq p q` |

证明不需要状态类型上的可判定相等：剩余完全由状态与 `fc_end` 决定。

## 4. IL46：状态下界

`ILResidual.state_lower_bound`：设 `ps` 中都是活前缀且两两不等价（`ForallOrdPairs (λ p q, ¬ REq p q) ps`），则对任意实现 `L` 的 `D`，`map (stat D) ps` 无重复，且每一项都是可达的运行状态。这里 `ILResidual.stat D p` 是读 `p` 后的状态（含运行/拒绝）。

`ILResidual.state_count_bound`：若 `D` 是有限状态的（`ILFinite.FiniteState`，编号上界 `N`），则 `|ps| ≤ N`。`ILResidual.unbounded_not_finite`：若对每个 `k` 都有至少 `k` 个两两不等价的活前缀，则没有有限状态的实现。

## 5. IL47：剩余表构造

`ILResidual.rtab`：状态数 `nst`、转移 `rstep : nat → A → ores V nat`、代表 `rrep : nat → list A`。`ILResidual.RtabOk`：`0 < nst`，`rrep 0 = []`，且对 `i < nst`：

| 转移 | 条件 |
| --- | --- |
| `RNeed j` | `j < nst`；`rrep i ++ [a]` 不是码字；对所有 `z v`，`Res (rrep i) (a :: z) v ↔ Res (rrep j) z v` |
| `RCommit v j` | `j = 0`；`rrep i ++ [a]` 是码字、观察为 `v` |
| `RReject` | 没有码字以 `rrep i ++ [a]` 开头 |

条件只用剩余，不要求剩余等价可判定，也不要求即时拒绝：没有码字能接上时也可以 `RNeed` 到一个「死」代表（`ILResidual.tcn` 的状态 2）。

| 定理 | 结论 |
| --- | --- |
| `ILResidual.rt_path` | 读码字真前缀时不提交，到达的状态 `j` 满足剩余对应 |
| `ILResidual.rt_complete` | 读完码字恰提交其观察并回到状态 0（用前缀性与一致性） |
| `ILResidual.rt_sound` | 对任意输入，提交的是开头若干码字的观察 |
| `ILResidual.rt_realizes` | 非空、前缀、一致 + `RtabOk` ⇒ 表解码器在线实现 `L` |
| `ILResidual.rt_finite` | 表解码器是有限状态的，`N = nst` |
| `ILResidual.rt_covers` | 每个活前缀到达某个状态 `j`，并与 `rrep j` 等价 |

## 6. IL48：最小性

`ILResidual.Reduced`：代表都是活前缀，且 `REq (rrep i) (rrep j) ⇒ i = j`。

`ILResidual.rt_minimal`（非空、前缀、一致、`RtabOk`、`Reduced`）：

1. 表解码器实现 `L`，是有限状态的，可达状态恰为 `{0, …, n−1}`；
2. 每个活前缀恰与一个代表等价（所以 `n` 就是活前缀的剩余类数）；
3. 任何实现 `L` 的解码器都有长度为 `n` 的、无重复的可达运行状态列表；
4. 任何实现 `L` 的有限状态解码器，编号上界 `N ≥ n`。

第 3、4 条由 IL46 对代表列表 `map rrep (seq 0 n)` 得到（`ILResidual.rt_pairs`）。

## 7. IL49：重推 IL39

| 语言与观察 | 结论 | 定理 |
| --- | --- | --- |
| `{0ⁿ1ⁿ2 | n ≥ 1}`，常量 | `0^(i+1)`（`i < k`）两两不等价：后缀 `1^(i+1) 2` 只完成其中一个；所以没有有限状态实现 | `ILResidual.l1_unbounded`、`ILResidual.l1_not_finite_res` |
| `{0ⁿ1}`，观察为 `n` | `0^i` 两两不等价：后缀 `[1]` 给出不同观察；所以没有有限状态实现 | `ILResidual.l3_unbounded`、`ILResidual.l3_not_finite_res` |
| `{0ⁿ1}`，常量 | 单状态约化表 `ILResidual.t2`；最小状态数为 1 | `ILResidual.t2_ok`、`ILResidual.l2_minimal` |

IL39 的原证明是针对具体语言的鸽巢论证；这里两条「非有限状态」都由同一个下界定理得到，只需为每个 `k` 给出 `k` 个两两不等价的活前缀。

## 8. 状态压缩实例：`{00, 10}`

写出类型为 `bool`：`ILResidual.encb true = [0;0]`，`ILResidual.encb false = [1;0]`。

| 观察 | 剩余类 | 最小状态数 | 定理 |
| --- | --- | --- | --- |
| 常量（`ILResidual.viewc`） | `{[]}`、`{[0], [1]}`：`[0]` 与 `[1]` 的剩余都是「后缀 `[0]`，观察 `tt`」 | 2（表 `ILResidual.tc`） | `ILResidual.compress_const` |
| `viewb b = b` | `{[]}`、`{[0]}`、`{[1]}`：后缀 `[0]` 的观察不同 | 3（表 `ILResidual.tb`） | `ILResidual.compress_view` |

`ILResidual.compress_const` 还证明 IL36 中 `P` 在这里的长度为 2，即前缀构造 `fin_odec` 有 `1 + |P| = 3` 个状态，比最小值多一个；观察不同时，前缀构造恰好达到最小。码字完全相同，最小状态数却由观察语义决定。

## 9. IL50：有限状态可实现性

`ILResidual.finite_state_char`：

- **必要**：若某个有限状态解码器在线实现 `L`，则 `L` 非空、前缀、一致，有精确码表，并且存在 `N`，任意两两不等价的活前缀列表长度 `≤ N`。
- **充分**：`L` 非空、前缀、一致，且有一张 `RtabOk` 的剩余表，则表解码器是有限状态的在线实现。

两者之间的缺口（有限字母表上已由 IL54 `ILCompute.finite_state_iff` 补上，见 `il-v6.md`）：从「两两不等价活前缀个数有界」构造一张剩余表，需要列出代表、判定剩余等价、算出转移目标。这些在 Rocq 的构造性逻辑里不能从有界性推出，本阶段没有加这样的可计算性前提，也就没有声称两者等价。

## 10. 验收要求的对应

| 要求 | 处理 |
| --- | --- |
| IL45、IL46、IL48 为重点 | `same_state_req`、`state_lower_bound`、`rt_minimal` 对任意满足 `OnlineRealizes` 的解码器成立 |
| 不把即时拒绝放进必要条件 | IL44 只对完成与真延伸陈述；`reject_free` 给出拒绝策略不同的两个正确解码器 |
| 不引入经典公理来构造商集 | 用代表前缀、`nat` 编号、显式转移函数；剩余等价不要求可判定 |
| 抽象有限与可计算表示分开 | 必要条件是有界性（第 4 节），充分条件是剩余表（第 5 节），缺口写在第 9 节 |
| 只数运行状态 | 下界与最小性都只数 `SRun` 状态 |
| 状态压缩实例 | `{00, 10}`：常量观察 2 态、不同观察 3 态 |
| 不用公理、不用经典逻辑 | `scripts/check-il.sh` 对全部 IL 结论做 `Print Assumptions` |

## 11. 边界

- 「最小状态数 = 剩余类数」只在存在约化剩余表时证明；一般的有界剩余类数推不出剩余表（第 9 节）。
- 剩余等价没有给出判定算法，有限语言的约化表也没有自动构造（只有 IL36 的前缀构造与第 8 节的手写表）。
- 最小性比较的是可达运行状态数；没有比较缓存长度或观察表示的大小。
- 仍没有 HTTP 实例。
