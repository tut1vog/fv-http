<!-- entry results-main 2045 -->

- **标准读取规则下，SD 2.2 的判定不依赖假设的后续执行（FS-V-A，已闭合）。** HTTP/1.1 的冻结定义登记“请求承诺”，它由没有发生的后续执行、读取规则和双方配置决定。去掉承诺后，标准读取规则下每条执行的 `Viol`、`Pending`、`Safe` 都不变（`FSPledge.free_exact`、`FSPledge.free_states`），九种代理组合同样成立（`FSPledgeNine.final_free_states`）。任意 `Solid` 规则下，判定不同，当且仅当 `FSPledge.Misbound` 成立而且去掉承诺后没有失步（由 `FSPledge.free_split`）；`Misbound` 指服务器被约束取走的区间，与任何一个已开始的请求都不能在起点和长度上同时相等。三个版本的正式合规入口上，RFC 解释只决定哪些执行进入讨论范围：被一种解释拒绝的执行里，`Safe` 与失步都有（`FSVerdictH1.h1_apart`、`FSVerdictH2.h2_apart`、`FSVerdictH3.h3_apart`）；HTTP/3 的对照包含尚未正式认可的解释。冻结定义没有改动。见[报告](fs-v-a.md)。

<!-- entry theorems-lines 4545 -->
## SD 2.2 的判定与请求承诺（FS-V-A）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSPledge.pledge_all` | SD 2.2 的事实恰好是实际发生的事实加上请求承诺 | 无 |
| `FSPledge.pledge_asked` | 承诺的区间就是当前执行中已经开始的一个请求 | 标准读取规则 |
| `FSPledge.more_message`、`FSPledge.pledge_message`、`FSPledge.more_parts` | 整体取走整体写出的消息，不产生任何一种失步 | 各见陈述 |
| `FSPledge.free_exact`、`FSPledge.free_core` | SD 2.2 失步 ⇔ 去掉承诺后失步；核心同样等价。没有双重否定 | 标准读取规则，`RRun` 的执行 |
| `FSPledge.free20_exact` | SD 2.0 上的直接形式，加强 `HSDPledge.desync1_iff` | 标准读取规则 |
| `FSPledge.free_states` | `Viol`、`Pending`、`Safe` 分别保持 | 同 `free_exact` |
| `FSPledge.free_split`、`FSPledge.free_when`、`FSPledge.free_not_all` | 任意规则下，SD 2.2 失步 ⇔ 去掉承诺后失步或 `Misbound`；所以判定不同 ⇔ `Misbound ∧ ¬Desync0`；确有不同的例子 | 读取规则满足 `Solid` |
| `FSPledgeNine.free_gap`、`FSPledgeNine.final_free`、`FSPledgeNine.final_free_states` | 九种代理组合上的精确条件、等价与状态保持 | `JRun` 与 `Goods`；后两项要求标准读取规则 |
| `FSPledgeEx.held_stands` | 标准规则下承诺确实出现，而判定相同 | 具体执行 |
| `FSVerdictH1.h1_apart`、`FSVerdictH2.h2_apart`、`FSVerdictH3.h3_apart` | 一种解释接纳、另一种拒绝的执行中，`Safe` 与失步都有。HTTP/1.1 是两条连接，HTTP/2 与 HTTP/3 是同一条连接 | 正式合规入口 |
| `FSVerdictH1.config_kept`、`FSVerdictH1.config_shared` | 同一条执行在两组配置下都可达时，三种状态相同；这样的执行存在 | 单条连接，各自的标准读取规则 |
| `FSVerdictH1.reader_changes` | 改变实际的读取规则可以改变判定 | 具体执行 |

<!-- entry limitations-scope 4225 -->
- **SD 2.2 的判定与请求承诺（FS-V-A）**：等价只对标准读取规则成立，不推广到任意 `Solid` 规则。实现的读取方式偏离标准时，要检查 `FSPledge.Misbound`，不能直接引用 `FSPledge.free_exact`。`FSPledge.Desync0` 是对照谓词，不是新的安全定义。配置保持性只在单条连接上陈述，并要求两组配置都能产生这条执行。HTTP/3 的四种作答时刻中只有一种是正式解释，`FSVerdictH3.h3_apart` 比较的不都是正式解释。

<!-- entry roadmap-done 2825 -->
| FS-V-A：SD 2.2 的判定不依赖请求承诺 | 标准读取规则下的等价与三种状态保持、非标准规则下的精确条件、三个版本上解释与判定的分离；已闭合 | [报告](fs-v-a.md) |

<!-- entry architecture-relations 7865 -->
| SD 2.2 的请求承诺 → 实际发生的事实 | 已证：标准读取规则下判定与承诺无关（`FSPledge.free_exact`），九种代理组合同样成立 | `theories/FSPledge.v`、`theories/FSPledgeNine.v`、`theories/FSPledgeEx.v` | 实现的读取规则是否标准，由 DELTA 提供 |
| RFC 解释 → 执行范围；SD → 判定 | 已证：三个版本上，被解释拒绝与失步互不蕴含 | `theories/FSVerdictH1.v`、`theories/FSVerdictH2.v`、`theories/FSVerdictH3.v` | 无 |

<!-- entry guide-paths 9275 -->
- 想知道 SD 2.2 的判定是否取决于假设的后续执行、配置或 RFC 解释：读 [`fs-v-a.md`](fs-v-a.md)，证明从 `theories/FSPledge.v` 的 `pledge_asked` 读起，非标准读取规则的例外见同一文件的 `free_split`。
