<!-- entry results-main 2055 -->

- **一条 HTTP/1.1 连接上，响应文法至多通过一条响应影响 SD 2.2 的判定（FS-V-D）。** HF 与 SD 2.2 用同一个关系判断 HTTP/1.1 响应在哪里结束。给定一条执行，只有服务器已经关闭、客户端恰好停在写停处、而这条响应还没有写完时，这个关系才参与判定（`FSGrammar.by_split`、`FSGrammar.off_close`）；九种代理组合按连接分别计算，可能涉及多条连接（`FSGrammarNine.final_ends`）。在那条响应上，设生成的内容有自己的终点，只需要请求方法、状态码，以及已写出的部分是否恰好到第一个空行（`FSGrammar.whole_is`、`FSGrammar.blank_deeds`）。在原有其他适用条件下，记录补上这项事实，[FS-V-B](fs-v-b.md) 发现的 HEAD 误报就消失，真实的截断仍判为失步（`FactWhole.states_whole`、`FactWhole.closed_fixed`、`FactWhole.short_kept`）。文法仍然决定哪些执行存在。见[报告](fs-v-d.md)；FS 已冻结并转入按需维护（2027-01-01），全部交付见 [`fs-final.md`](fs-final.md)。

<!-- entry theorems-lines 4555 -->
## SD 2.2 与响应文法的共同依赖（FS-V-D）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSGrammar.by_split`、`FSGrammar.bare_exact`、`FSGrammar.bare_split` | 无论怎样规定“有自己的终点”与“是否完整”，失步 ⇔ 动作本身失步，或那条响应被判为放弃；后两条是 SD 2.2 的实例 | `RRun` 的执行；`bare_exact` 要求标准读取规则，其余要求 `Solid` |
| `FSGrammar.one_response`、`FSGrammar.off_close`、`FSGrammar.states_any` | 一条连接上这样的响应至多一条；没有它时三种状态都与文法无关 | 同上 |
| `FSGrammar.whole_is` | 真前缀对某个方法完整 ⇔ 该方法的响应没有内容，并且前缀恰好到第一个空行 | 整条内容有自己的终点 |
| `FSGrammar.close_asks` | 有那条响应而没有其他错误时，失步 ⇔ 它有自己的终点并且被判为放弃 | 标准读取规则 |
| `FSGrammar.blank_deeds`、`FSGrammar.blank_verdict` | 换成只看方法、状态码与第一个空行的判断，提取的动作逐项相同，三种状态不变 | 前一条无；后一条要求标准读取规则 |
| `FSGrammar.std_cut_other` | HF 的客户端只有把这条响应用于另一个编号的请求，才会使它被判为放弃 | HF 的执行 |
| `FSGrammarNine.final_ends`、`FSGrammarNine.final_off` | 九种代理组合上的对应形式，每条连接各自至多一条 | `JRun` 与 `Goods`，标准读取规则 |
| `FSGrammarEx.three_apart` | HEAD 正常完成、HEAD 只写头部后关闭、普通响应截断，用上述判断即可区分 | 具体执行 |
| `FSGrammarEx.judge_decides`、`FSGrammarEx.loose_misses` | 方法取错会误报，判断过宽会漏报 | 具体执行 |
| `FactWhole.states_whole`、`FactWhole.blank_states` | 实现的记录说明哪条响应在写停处已经完整时，三种状态分别等价，不再需要 `FactBack.Cut_there` | 单条 HTTP/1.1 连接。前一条要求 `FactWhole.SeenW` 与 `Solid` 规则；后一条要求标准读取规则、`FactWhole.Method_there`、`Made_in_turn`、使用与归档一致、响应有自己的终点、没有协议切换 |
| `FactWhole.closed_fixed`、`FactWhole.short_kept` | HEAD 误报消失，真实截断仍判为失步 | 具体执行，记录由 HF 的执行构造 |

<!-- entry limitations-scope 4235 -->
- **SD 2.2 与响应文法（FS-V-D）**：结论固定一条执行，只说明判定不再另外依赖文法。服务器能生成什么、客户端读到哪里算结束，仍由 HF 的文法规定，文法有误会改变执行域。在服务器中途关闭而客户端恰好停在那里的那条响应上，仍须知道请求方法，以及生成的内容是否有自己的终点。只涉及 HTTP/1.1 连接。`FactWhole` 中的记录由 HF 的执行构造，没有为任何实现证明它提供了这项完整性事实。

<!-- entry roadmap-done 2835 -->
| FS-V-D：SD 2.2 的共同依赖 | 评审 A−，FS-F27 至 FS-F29 已整改：响应文法的影响限定到每条连接至多一条响应，九种组合、三项对照、HEAD 误报的消除与 DELTA 的证据清单。**FS 已冻结，转入按需维护** | [报告](fs-v-d.md)、[最终交付](fs-final.md) |

<!-- entry architecture-relations 7875 -->
| HF 的响应文法 → SD 2.2 的判定 | 已证：给定执行时，每条 HTTP/1.1 连接至多在服务器中途关闭的一条响应上参与判定；生成的内容有自己的终点时，只需方法、状态码与第一个空行 | `theories/FSGrammar.v`、`theories/FSGrammarNine.v`、`theories/FSGrammarEx.v`、`implementations/whole/FactWhole.v` | 文法对执行域的影响由 HF 的条文审查负责 |

<!-- entry guide-paths 9285 -->
- 想知道 HF 与 SD 共用的定义会不会让两边一起出错，或者修改底层定义后要复核什么：读 [`fs-v-d.md`](fs-v-d.md)，证明从 `theories/FSGrammar.v` 的 `ends_split` 读起，依赖清单由 `scripts/sd2-deps.py` 提取。
- 想引用 FS 的成果：从 [`fs-final.md`](fs-final.md) 开始，它列出 RFC 解释的分类、三个版本的合规域、交给 SK 与 DELTA 的接口、剩余义务，以及何时重新启动 FS。
