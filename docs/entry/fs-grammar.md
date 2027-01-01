<!-- entry results-main 2055 -->

- **响应文法至多在一条响应上影响 SD 2.2 的判定（FS-V-D）。** HF 与 SD 2.2 用同一个关系判断 HTTP/1.1 响应在哪里结束。给定一条执行，只有服务器已经关闭、客户端恰好停在写停处、而这条响应还没有写完时，这个关系才参与判定（`FSGrammar.by_split`、`FSGrammar.off_close`）；九种代理组合同样成立（`FSGrammarNine.final_ends`）。在那条响应上，也只需要请求方法、状态码，以及已写出的部分是否恰好到第一个空行（`FSGrammar.whole_is`、`FSGrammar.blank_verdict`）。方法取错时判定确实会变（`FSGrammarEx.judge_decides`）。文法仍然决定哪些执行存在。见[报告](fs-v-d.md)。

<!-- entry theorems-lines 4555 -->
## SD 2.2 与响应文法的共同依赖（FS-V-D）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSGrammar.by_split`、`FSGrammar.bare_exact`、`FSGrammar.bare_split` | 无论怎样规定“有自己的终点”与“是否完整”，失步 ⇔ 动作本身失步，或那条响应被判为放弃；后两条是 SD 2.2 的实例 | `RRun` 的执行；`bare_exact` 要求标准读取规则，其余要求 `Solid` |
| `FSGrammar.one_response`、`FSGrammar.off_close`、`FSGrammar.states_any` | 这样的响应至多一条；没有它时三种状态都与文法无关 | 同上 |
| `FSGrammar.whole_is` | 真前缀对某个方法完整 ⇔ 该方法的响应没有内容，并且前缀恰好到第一个空行 | 整条内容有自己的终点 |
| `FSGrammar.blank_verdict` | 换成只看方法、状态码与第一个空行的判断，三种状态不变 | 标准读取规则 |
| `FSGrammar.std_cut_other` | HF 的客户端只有把这条响应用于另一个编号的请求，才会使它被判为放弃 | HF 的执行 |
| `FSGrammarNine.final_ends`、`FSGrammarNine.final_off` | 九种代理组合上的对应形式 | `JRun` 与 `Goods`，标准读取规则 |
| `FSGrammarEx.judge_decides`、`FSGrammarEx.loose_misses` | 方法取错会误报，判断过宽会漏报 | 具体执行 |

<!-- entry limitations-scope 4235 -->
- **SD 2.2 与响应文法（FS-V-D）**：结论固定一条执行，只说明判定不再另外依赖文法。服务器能生成什么、客户端读到哪里算结束，仍由 HF 的文法规定，文法有误会改变执行域。在服务器中途关闭而客户端恰好停在那里的那条响应上，仍须知道请求方法，以及生成的内容是否有自己的终点。只涉及 HTTP/1.1 连接。

<!-- entry roadmap-done 2835 -->
| FS-V-D：SD 2.2 的共同依赖 | 响应文法的影响限定到一条响应，九种组合与对照执行，四项重点依赖的清单；待评审。最终独立性审查是草案 | [报告](fs-v-d.md) |

<!-- entry architecture-relations 7875 -->
| HF 的响应文法 → SD 2.2 的判定 | 已证：给定执行时，至多在服务器中途关闭的一条响应上参与判定，并且只需方法、状态码与第一个空行 | `theories/FSGrammar.v`、`theories/FSGrammarNine.v`、`theories/FSGrammarEx.v` | 文法对执行域的影响由 HF 的条文审查负责 |

<!-- entry guide-paths 9285 -->
- 想知道 HF 与 SD 共用的定义会不会让两边一起出错，或者修改底层定义后要复核什么：读 [`fs-v-d.md`](fs-v-d.md)，证明从 `theories/FSGrammar.v` 的 `ends_split` 读起，依赖清单由 `scripts/sd2-deps.py` 提取。
