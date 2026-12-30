<!-- IV-XV（客户端、nginx 代理、nginx 源站的安全证明）：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-proved 1476 -->
- IV-XV（客户端、nginx 代理、nginx 源站没有 SD 2.0 失步）：在函数模型上，对执行域 `ClientRun.Domain_w` 内任意长的执行，一个自己生成请求、自己读取响应、自己判断归属的 HTTP/1.1 客户端，与 nginx 代理、nginx 源站的行为合在一起，不构成 `TRUnits.Desync_u`（`WholeSafe.whole_safe`）。边界一致、归属正确与核心都不是前提。客户端数出的归属与代理的相同，是两边各自推出之后才证明的（`WholeSafe.whole_right`）；每个通信事实都进入了判断（`WholeSafe.whole_seen`），每个转发都绑定到自己的来源与请求（`WholeBound.whole_apart`），客户端的每一步都有对应的事实（`ClientTold.step_told`）。代理的状态不需要任何计数的条件（IV-O600 已消除，`BodyCount.length_ends`）；源站一侧的上限在 DELTA 的角色里（DELTA-O13）。两次交换的见证非空，把一个字节算给另一个请求就构成失步（`WholeWit.whole_two`、`WholeWit.whole_sharp`）。见 [`iv-xv.md`](iv-xv.md)。

<!-- entry roadmap-done 2076 -->
| 具体实现验证 IV-XV（IV1200–IV1244） | 验收为 A，`WholeSafe.whole_safe` 冻结为第二个实现组合的安全定理：nginx 接 nginx 的 SD 2.0 映射覆盖与安全证明。第一步是上游连接与代理内部，第二步接上独立的客户端。验收后消除了代理与源站正文计数的条件（IV-O600、DELTA-O13）。余下的部分登记为 IV-O601 至 IV-O604 | `implementations/pair/`、[`iv-xv.md`](iv-xv.md) |

<!-- entry limitations-scope 3506 -->
| 客户端、nginx、nginx 没有失步（IV-XV） | 只在函数模型上成立，执行域与 DELTA-II-B 相同。已删除两个连接总字节数前提。旧执行域包含于新执行域，尚未证明该包含关系为严格包含。只有一个客户端、一条客户端连接（IV-O601）。客户端按严格文法发请求，发送任意字节的客户端不在内（DELTA-O14）。代理与源站都没有正文计数的条件；响应正文的长度小于 $2^{63}$ 是源站角色自己的规则（DELTA-O13-D，见 [`delta-ii-a.md`](delta-ii-a.md#delta-o13)）。不含分块、以关闭定界的响应、拒绝之后的错误响应（回归对象登记为 IV-O603）与 HTTP/0.9 形式的请求。响应的来源是模型在写出时记下的，它与 C 程序实际生成过程的对应是前提（IV-O604，见 [`iv-xv.md`](iv-xv.md#o604)）；以冻结的 SD 2.0 为基线。101 与隧道在模型之外，所以两个 nginx “没有离开 HTTP”是模型范围。清单见 [`iv-xv.md`](iv-xv.md) 第七节 |

<!-- entry architecture-relations 7093 -->
| 客户端、nginx 代理与 nginx 源站的执行 → 没有 SD 2.0 失步（IV-XV） | 一般定理，域内任意历史，含未完成与中止的；函数模型 | `PairLined.no_desync_lined`、`PairSafe.pair_safe`、`WholeSafe.whole_safe`、`WholeSafe.whole_right`、`WholeSafe.whole_seen`、`WholeBound.whole_apart`、`ClientTold.octet_is`；见证 `WholeWit.whole_two` | 建立在 DELTA-II-C 的事实与 HF 的客户端之上；客户端的事实不使用 nginx 模型的常量，见 [`iv-xv.md`](iv-xv.md) |

<!-- entry guide-concepts 6026 -->
| 各自数出的归属 | [`iv-xv.md`](iv-xv.md) | 客户端只用自己的计数决定响应属于哪个请求，代理用自己的记录。两者相同是定理，不能由一方继承另一方的结果 |

<!-- entry guide-paths 8435 -->
- [`iv-xv.md`](iv-xv.md)：客户端、nginx 代理、nginx 源站没有 SD 2.0 失步。先读第一节的前提与第五节的覆盖表。代码先读 `implementations/pair/PairLined.v` 的 `Lined`，再读 `ClientRun.v` 的 `wstep` 与 `client_facts`，然后读 `WholeSafe.v` 开头的说明，最后读 `WholeWit.v`。

<!-- entry theorems-lines 3629 -->

## 客户端、nginx 代理与 nginx 源站没有失步 IV-XV（IV1200–IV1244）

见 [`iv-xv.md`](iv-xv.md)。都在函数模型上；条件“域内”，第一步指 `ReuseAgree.Domain`，第二步指 `ClientRun.Domain_w`；另有两个 nginx 的函数合同。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PairLined.no_desync_lined` | 满足 `Lined` 的事实给出的行为不构成 `TRUnits.Desync_u`；不使用任何实现的常量 | `PairLined.Lined` |
| `PairInst.pair_lined`、`WholeLined.whole_lined` | 两个 nginx 的事实、加上客户端之后的事实，都满足 `Lined` | 域内 |
| `PairSafe.pair_safe`、`PairSafe.pair_core`、`PairSafe.pair_backed` | 上游连接与代理内部没有失步，核心与 `Backed` 成立 | 域内；不涉及客户端 |
| `PairCover.all_shown`、`PairCover.response_asked` | 两个 nginx 的每个事实都有对应的声明与行为，或有不产生行为的依据；每条响应都有服务器读过的请求 | 域内 |
| `WireLen.request_len`、`BodyCount.length_ends` | 按长度读的请求与原文对应，nginx 算出的正文结尾就是请求原文的结尾 | 请求按长度定界；没有计数的条件 |
| `BodyCount.ip_place`、`BodyCount.hand_klog`、`NgxReadsAs.origin_hand` | 正在读的请求在哪里、是哪一个；对代理与源站都成立 | 没有拒绝，也不是正停在分块正文中间（`BodyCount.Goes`）；没有计数的条件 |
| `BodyCount.begins_at`、`BodyCount.life_ends`、`BodyCount.life_holds` | 连接上每个请求从哪里开始、到哪里结束、内容是什么，对连接的总字节数没有上限 | 没有计数的条件，不论正文按长度还是按分块读；还没有读完的请求须满足 `BodyCount.Goes` |
| `FrontReads.span_in` | 代理读到的第 `j` 个请求是客户端生成的第 `j` 个，部分读取时也一样 | 域内 |
| `ClientTexts.read_whole`、`ClientTexts.read_part` | 客户端按 RFC 9112 读 nginx 的响应，恰好在结尾结束；只到一部分时知道没有完 | nginx 源站的响应域与 100 |
| `ClientRun.wrun_joint` | 去掉客户端之后，是 DELTA 的执行 | 无另外条件 |
| `ClientOwn.reads_all` | 客户端读走的第 `i` 条消息是代理写的第 `i` 条，计数等于代理的编号 | 域内 |
| `WholeSafe.whole_safe`、`WholeSafe.whole_core`、`WholeSafe.whole_backed` | 整条链路没有失步，核心与 `Backed` 成立 | 域内 |
| `WholeBefore.domain_before_included`、`WholeBefore.whole_safe_before_O13BC` | 删除两个总字节数上限之前的执行域包含于现在的执行域；旧域上的安全结论由现在的 `whole_safe` 得到 | 没有证明包含是严格的 |
| `WholeBefore.whole_hist_same`、`WholeBefore.domain_w_same`、`WholeBefore.whole_safe_before_O13D` | 响应长度的上限写进源站角色之前与之后，整条链路的历史与执行域相同，两个方向；旧源站上的安全结论由现在的 `whole_safe` 得到 | 无另外条件；安全结论的条件与 `whole_safe` 相同 |
| `WholeSafe.whole_right` | 客户端与代理把响应归给同一个请求；来自源站的响应，回答的是由它生成的上游请求 | 域内 |
| `WholeSafe.client_reads`、`WholeSafe.client_stays` | 客户端不拒绝、不跳过响应，不丢弃字节，不离开 HTTP | 域内 |
| `WholeSafe.whole_seen`、`WholeSafe.did_into` | 三方的每个事实都进入判断；第一步的行为都在整条链路中 | 域内 |
| `PairBound.passed_only`、`PairBound.behalf_only`、`PairBound.own_only` | 登记在一个位置上的转发、代表与自产，只能来自这个位置上的那条消息 | `Lined` 与 `PairBound.Sourced`；两个 nginx 满足（`PairBound.pair_sourced`） |
| `WholeBound.source_bound`、`WholeBound.behalf_bound`、`WholeBound.own_bound`、`WholeBound.whole_apart` | 整条链路中，每个行为绑定到编号所指的消息与客户端自己写出的请求；响应、来源、请求的位置一一对应，不比较内容 | 域内 |
| `ClientTold.octet_is` | 到达客户端的每个字节恰好处于已读走、读到一半、只是到达之一 | 域内 |
| `ClientTold.head_open`、`ClientTold.head_open_none`、`ClientTold.held_later` | 响应头部不完整时，客户端不能读出也不能拒绝，没有任何行为涉及这些字节；以后读到时从同一位置开始，归属不变 | 域内 |
| `ClientTold.step_told`、`ClientTold.quit_told` | 客户端的每一步产生哪些事实；放弃时一定有 `Quit` | 域内 |
| `WholeWit.open_whole` | 客户端只有响应前五个字节的执行 | 具体执行 |
| `WholeWit.whole_two`、`WholeWit.whole_sharp`、`PairSafe.two_sharp` | 两次交换的执行；多算一个字节的归属就构成失步 | 具体执行 |
