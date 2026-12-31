<!-- IV-XV（客户端、nginx 代理、nginx 源站的安全证明）：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-proved 1476 -->
- IV-XV（客户端、nginx 代理、nginx 源站没有 SD 2.0 失步）：在函数模型上，对执行域 `ClientRun.Domain_w` 内任意长的执行，一个自己生成请求、自己读取响应、自己判断归属的 HTTP/1.1 客户端，与 nginx 代理、nginx 源站的行为合在一起，不构成 `TRUnits.Desync_u`（`WholeSafe.whole_safe`）。边界一致、归属正确与核心都不是前提。客户端数出的归属与代理的相同，是两边各自推出之后才证明的（`WholeSafe.whole_right`）；每个通信事实都进入了判断（`WholeSafe.whole_seen`），每个转发都绑定到自己的来源与请求（`WholeBound.whole_apart`），客户端的每一步都有对应的事实（`ClientTold.step_told`）。代理的状态不需要任何计数的条件（IV-O600 已消除，`BodyCount.length_ends`）；源站一侧的上限在 DELTA 的角色里（DELTA-O13）。两次交换的见证非空，把一个字节算给另一个请求就构成失步（`WholeWit.whole_two`、`WholeWit.whole_sharp`）。见 [`iv-xv.md`](iv-xv.md)。

<!-- entry results-proved 1477 -->
- IV-XVI（nginx 接 nginx 的 SD 2.1 迁移）：同一批历史转换成 `TRLink.JRun` 的执行，登记齐全。nginx + nginx 在指定函数模型及执行域内，依据 `ConnSide.conn_side` 提取的通信事实，满足 SD 2.1 的无失步性质（`WholeLinks.whole_run`、`WholeLinks.whole_record`、`WholeLinks.whole_sd21`）；客户端用于某个请求的每个八位组，取材都来自源站为同一请求生成的内容（`WholeLinks.whole_source`）。取材只看代理每一步从缓冲区实际取走了什么（`ConnDrawn.drawn`），“为第几个请求而作”另用处理程序的启动次数核对（`JobNo.job_answer`）。每条连接的事件不变、只把取材登记错，就被判为失步（`LinkWit.link_wrong`）。来源真实性在模型的步骤这一层成立，C 程序这一层仍是前提。结论只登记在这个专用接口上，没有与正式接口 `TRLinks.pledge1` 统一（IV-O605）。见 [`iv-xvi.md`](iv-xvi.md)。

<!-- entry results-proved 1478 -->
- IV-XVII（源站拒绝请求之后的 SD 2.0 判定）：nginx 源站可以拒绝请求时，代理与源站之间以及代理内部的转发仍没有 SD 2.0 失步，核心与 `Backed` 成立；对任意长的执行、任意一条拒绝规则成立（`RefusedLined.refused_safe`）。DELTA-III-B 的拒绝见证是它的实例，部分读取、错误响应与随后的关闭都在事实里（`RefusedWit.refused_told`）；把错误页的一个字节算给另一个请求就构成失步（`RefusedWit.refused_sharp`）。没有接上独立的客户端（IV-O607）。见 [`iv-xvii.md`](iv-xvii.md)。

<!-- entry results-proved 1484 -->
- IV-XXII（多个客户端共用上游连接时的跨客户端事务归属；一般理论评审通过，nginx 实例仍有对应前提）：任意多个客户端、任意多条上游连接的交错执行中，若每条连接自身没有失步，给出的内容都有登记、都曾被当作某个响应读取，则整体没有 SD 2.1 失步，当且仅当代理的账目正确，即给某个请求的内容取自它为同一个请求读到的响应（`PoolRight.ledger_exact`）。借用式连接池的三条规则保证账目，少任何一条都有反例（`PoolRule.lent_right`、`PoolRule.each_counts`）；按队列分发的做法不满足这三条，同样正确（`PoolRule.queue_right`）。在单位级的抽象模型上，源站与代理各自的保证合起来推出每个客户端只得到为它产生的内容；只要有一条连接自身会出错，就有客户端得到别人的内容（`PoolSource.whole_right`、`PoolSource.whole_exact`）。nginx 代理模型的共享连接池不增加失步（`PoolNgx.ngx_pool_exact`），前提是模型执行与 SD 执行的对应 `PoolNgx.Told`，这个对应还没有构造。见 [`iv-xxii.md`](iv-xxii.md)。

<!-- entry roadmap-done 2076 -->
| 具体实现验证 IV-XV（IV1200–IV1244） | 验收为 A，`WholeSafe.whole_safe` 冻结为第二个实现组合的安全定理：nginx 接 nginx 的 SD 2.0 映射覆盖与安全证明。第一步是上游连接与代理内部，第二步接上独立的客户端。验收后消除了代理与源站正文计数的条件（IV-O600、DELTA-O13）。登记的 IV-O603、IV-O604 由 IV-XVII、IV-XVI 完成，IV-O601、IV-O602 推迟 | `implementations/pair/`、[`iv-xv.md`](iv-xv.md) |

<!-- entry roadmap-done 2077 -->
| 具体实现验证 IV-XVI（IV1245–IV1261） | 裁决 B，SD 2.1 接口的对应尚未完成。nginx + nginx 在指定函数模型及执行域内，依据 `ConnSide.conn_side` 提取的通信事实，满足 SD 2.1 的无失步性质。IV-O604 在函数模型的步骤级来源真实性范围内关闭。`WholeLinks.whole_sd21` 与 SD 2.0 的 `WholeSafe.whole_safe` 分开登记。余下的部分登记为 IV-O605（与 `TRLinks.pledge1` 的对应）与 IV-O606（C 程序一层的来源） | `implementations/pair/`、[`iv-xvi.md`](iv-xvi.md) |

<!-- entry roadmap-done 2078 -->
| 具体实现验证 IV-XVII（IV1262–IV1267） | 裁决 A，限定源站拒绝子任务，IV-O603 关闭：源站拒绝请求之后，上游连接与代理内部的 SD 2.0 判定（IV-O603）。余下的部分登记为 IV-O607（客户端一侧）与 IV-O608（拒绝之前没有读取事实时，错误响应的归属） | `implementations/pair/`、[`iv-xvii.md`](iv-xvii.md) |

<!-- entry roadmap-done 2084 -->
| 具体实现验证 IV-XXII（IV1344–IV1363） | 评审通过：一般理论取 A，nginx 实例的 SD 2.1 安全证明取 B，仍以 `PoolNgx.Told` 为前提，由 A4 承接。多客户端连接池的事务归属：代理账目充分且必要；两种保持账目的机制；源站保证与代理保证的组合；nginx 代理模型与 Node.js 源站模型的实例 | `implementations/pair/`、[`iv-xxii.md`](iv-xxii.md) |

<!-- entry limitations-scope 3506 -->
| 客户端、nginx、nginx 没有失步（IV-XV） | 只在函数模型上成立，执行域与 DELTA-II-B 相同。已删除两个连接总字节数前提。旧执行域包含于新执行域，尚未证明该包含关系为严格包含。只有一个客户端、一条客户端连接（IV-O601；多个客户端见 IV-XXII）。客户端按严格文法发请求，发送任意字节的客户端不在内（DELTA-O14）。代理与源站都没有正文计数的条件；响应正文的长度小于 $2^{63}$ 是源站角色自己的规则（DELTA-O13-D，见 [`delta-ii-a.md`](delta-ii-a.md#delta-o13)）。不含分块、以关闭定界的响应、拒绝之后的错误响应（上游一侧见 IV-XVII，客户端一侧登记为 IV-O607）与 HTTP/0.9 形式的请求。响应的来源是模型在写出时记下的，它与 C 程序实际生成过程的对应是前提（IV-O606，见 [`iv-xvi.md`](iv-xvi.md)）；以冻结的 SD 2.0 为基线。101 与隧道在模型之外，所以两个 nginx “没有离开 HTTP”是模型范围。清单见 [`iv-xv.md`](iv-xv.md) 第七节 |

<!-- entry limitations-scope 3507 -->
| nginx 接 nginx 的 SD 2.1 结论（IV-XVI） | 执行域与前提同上一行。来源登记取自模型的步骤，登记正确已证明；C 程序写出时使用的请求对象、上游缓冲区与模型的对应没有证明（IV-O606）。结论只在流式执行的专用接口 `ConnSide.conn_side` 上成立，没有与正式接口 `TRLinks.pledge1` 统一：后者要求写出前已知响应全文，两者裁决一致没有证明（IV-O605）。取材列表以代理的一步为单位，空列表不能单独说明内容是自产的。见 [`iv-xvi.md`](iv-xvi.md) 第四、六节 |

<!-- entry limitations-scope 3508 -->
| 源站拒绝请求之后没有失步（IV-XVII） | 只到代理写给客户端的响应为止，不含独立的客户端，也不含代理自己拒绝客户端的执行（IV-O607）；`WholeSafe.whole_safe` 与 `WholeLinks.whole_sd21` 仍不含拒绝。拒绝之前没有登记读取事实的执行也在域内，但其中错误响应的归属没有被检查，缺少读取事实不等于没有发生读取（IV-O608）。拒绝规则的依据见 [`delta-iii-b.md`](delta-iii-b.md)，见 [`iv-xvii.md`](iv-xvii.md) 第四节 |

<!-- entry limitations-scope 3510 -->
| 多个客户端共用上游连接（IV-XXII） | 每条连接自身没有失步是前提；单客户端的 nginx + nginx 结论还没有推广到共用的连接上。nginx 模型的执行与 SD 2.1 执行的对应写成前提 `PoolNgx.Told`，还没有构造出满足它的多客户端 SD 执行。nginx 代理模型只含普通步骤，不含错误页、分块与升级。`PoolNode` 的代理是抽象规则，不能登记为 nginx 与 Node.js 的组合结论。`PoolNgx.Told` 只说已登记的取材有对应的步骤，没有证明实际取材全部得到登记。归属正确不包括各响应的发送事件在时间上不交错，也不包括响应最终交付。正在使用的连接不被别的请求取用（`PoolView.Alone`）是可信前提。模型与 C 程序的对应来自源码阅读。见 [`iv-xxii.md`](iv-xxii.md) 第五至七节 |

<!-- entry architecture-relations 7093 -->
| 客户端、nginx 代理与 nginx 源站的执行 → 没有 SD 2.0 失步（IV-XV） | 一般定理，域内任意历史，含未完成与中止的；函数模型 | `PairLined.no_desync_lined`、`PairSafe.pair_safe`、`WholeSafe.whole_safe`、`WholeSafe.whole_right`、`WholeSafe.whole_seen`、`WholeBound.whole_apart`、`ClientTold.octet_is`；见证 `WholeWit.whole_two` | 建立在 DELTA-II-C 的事实与 HF 的客户端之上；客户端的事实不使用 nginx 模型的常量，见 [`iv-xv.md`](iv-xv.md) |

<!-- entry architecture-relations 7094 -->
| 客户端、nginx 代理与 nginx 源站的执行 → `TRLink.JRun`，在 `ConnSide.conn_side` 接口上没有 SD 2.1 失步（IV-XVI） | 一般定理，域内历史的每个时刻；函数模型 | `ConnRun.conn_lawful`、`LinkRun.links_right`、`WholeLinks.whole_sd21`、`WholeLinks.whole_source`、`JobNo.job_answer`；见证 `LinkWit.link_two`、`LinkWit.link_wrong` | 建立在 IV-XV 的 `Lined` 与 SD-2.1-C 的 `TRLink` 之上；C 程序一层的来源与 `pledge1` 的对应未证明，见 [`iv-xvi.md`](iv-xvi.md) |

<!-- entry architecture-relations 7095 -->
| nginx 代理与可以拒绝的 nginx 源站的执行 → 没有 SD 2.0 失步（IV-XVII） | 一般定理，任意历史，含拒绝与随后的关闭；函数模型；不含客户端 | `RefusedLined.refused_lined`、`RefusedLined.refused_safe`；见证 `RefusedWit.refused_told`、`RefusedWit.refused_sharp` | 建立在 DELTA-III-B 的 `Refused.refusing_origin` 与 IV-XV 的 `PairLined.Lined` 之上，见 [`iv-xvii.md`](iv-xvii.md) |

<!-- entry architecture-relations 7101 -->
| 一条连接上的源站保证与代理保证（DELTA-IV-B1）＋连接借用规则 → 多个客户端的归属（IV-XXII） | 充分且必要，与实现无关 | `PoolSource.whole_exact`、`PoolRight.ledger_exact`；实例 `PoolNgx.ngx_pool_exact`、`PoolNode.node_pool_quiet` | 建立在 SD 研究线的 `TRMany` 与 `implementations/models/source/` 之上；归属的对象是（客户端连接，请求次序），见 [`iv-xxii.md`](iv-xxii.md) |

<!-- entry guide-concepts 6026 -->
| 各自数出的归属 | [`iv-xv.md`](iv-xv.md) | 客户端只用自己的计数决定响应属于哪个请求，代理用自己的记录。两者相同是定理，不能由一方继承另一方的结果 |

<!-- entry guide-concepts 6027 -->
| 取材的登记 | [`iv-xvi.md`](iv-xvi.md) | 写出一个八位组时，从上游缓冲区实际取走了哪些八位组。登记可以是错的，登记正确是定理，不是执行的条件 |

<!-- entry guide-paths 8435 -->
- [`iv-xv.md`](iv-xv.md)：客户端、nginx 代理、nginx 源站没有 SD 2.0 失步。先读第一节的前提与第五节的覆盖表。代码先读 `implementations/pair/PairLined.v` 的 `Lined`，再读 `ClientRun.v` 的 `wstep` 与 `client_facts`，然后读 `WholeSafe.v` 开头的说明，最后读 `WholeWit.v`。

<!-- entry guide-paths 8436 -->
- [`iv-xvi.md`](iv-xvi.md)：nginx 接 nginx 迁移到 SD 2.1。先读第三节（来源登记为什么不是假设）与第四节（为什么没有使用 `pledge1`）。代码先读 `ConnSide.v` 的 `conn_side`，再读 `LinkRun.v` 的 `Chained`、`ConnDrawn.v` 的 `drawn`，最后读 `WholeLinks.v`。

<!-- entry guide-paths 8437 -->
- [`iv-xvii.md`](iv-xvii.md)：源站拒绝请求之后的 SD 2.0 判定。先读第二节（见证里保留的事实）与第四节（没有包括什么）。代码先读 `RefusedWit.v` 的 `refused_told`，再读 `RefusedLined.v` 的 `refused_lined`，最后读 `RefusedFacts.v` 的 `tail_reads`。

<!-- entry guide-paths 8442 -->
- [`iv-xxii.md`](iv-xxii.md)：多个客户端共用上游连接。先读开头的两部分保证与第三节，再读第五节（登记的覆盖方向）与第七节（没有证明的）。代码先读 `PoolSource.v` 与 `PoolRight.v`，两者都不涉及实现；再读 `PoolView.v` 的 `mrun`。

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
| `BodyCount.ip_place`、`BodyCount.hand_klog`、`NgxReadsAs.origin_hand` | 正在读的请求在哪里、是哪一个；对代理与源站都成立 | 没有拒绝；对按分块读的请求，从它开始的整个剩余字节串须在范围内（`BodyCount.Fit`），两个 nginx 的执行都满足它 |
| `BodyCount.begins_at`、`BodyCount.life_ends`、`BodyCount.life_holds` | 连接上每个请求从哪里开始、到哪里结束、内容是什么，对连接的总字节数没有上限 | `BodyCount.Fit`：按长度读的请求没有条件 |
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

<!-- entry theorems-lines 3630 -->

## nginx 接 nginx 的 SD 2.1 结论 IV-XVI（IV1245–IV1261）

见 [`iv-xvi.md`](iv-xvi.md)。执行域与前提同 IV-XV；`WholeSafe.whole_safe` 仍是 SD 2.0 的裁决。这里的 SD 2.1 结论只在流式执行的专用接口 `ConnSide.conn_side` 上成立，没有与 `TRLinks.pledge1` 统一（IV-O605）。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ConnSide.conn_fair`、`ConnSide.conn_quiet`、`ConnSide.conn_grows` | 一条连接的事实、来源与使用满足 `TRRelay` 的要求，自己没有失步，随历史增长而保留 | `PairLined.Lined` 与 `ConnSide.Firm` |
| `ConnRun.conn_lawful` | 这种连接满足 `TRLink.Lawful` | 同上，对实现的每段执行 |
| `ConnRun.bound_settled` | 服务器确定的请求结尾，在以后任何执行中都不变 | 同上 |
| `ConnDrawn.step_drawn`、`ConnDrawn.head_taken` | 代理一步中取走的八位组，都属于它正在写的那条转发响应的来源；转发响应的第一个八位组有取材 | 代理的步骤 |
| `FrontEnd.end_in`、`WholeConn.firm_down`、`WholeConn.firm_up` | 代理与源站确定的结尾，就是写方那条请求的结尾 | 域内 |
| `LinkRun.links_run`、`LinkRun.links_right`、`LinkRun.links_source` | 各条连接合成 `TRLink.JRun`；没有失步，来源齐全且正确；不使用任何实现的常量 | `LinkRun.Possible`、`LinkRun.Chained` |
| `WholeLinks.whole_run`、`WholeLinks.whole_record` | nginx 接 nginx 的历史是 SD 2.1 的执行，登记齐全 | 域内 |
| `WholeLinks.whole_sd21`、`WholeLinks.whole_core21` | 每个时刻都没有 SD 2.1 的失步，五项核心成立 | 域内；`conn_side` 接口 |
| `WholeLinks.whole_source`、`WholeLinks.source_first` | 客户端使用的每个八位组，取材来自源站为同一请求生成的内容；转发响应的第一个八位组取材不为空 | 域内 |
| `JobNo.job_answer`、`JobNo.job_sent` | 响应与上游请求的编号，等于另外数出的处理程序启动次数 | 历史中的每一步 |
| `LinkWit.link_two`、`LinkWit.link_wrong` | 有取材的正常执行；连接事件不变、取材登记错误时构成失步 | 具体执行 |

<!-- entry theorems-lines 3631 -->

## 源站拒绝请求之后没有失步 IV-XVII（IV1262–IV1267）

见 [`iv-xvii.md`](iv-xvii.md)。条件“拒绝域”指 `RefusedFacts.RDom`；另有两个 nginx 的函数合同。结论不含独立的客户端。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RefusedFacts.r_says_grows`、`RefusedFacts.tail_reads` | 说过的事实在拒绝与关闭之后仍然成立；源站关于请求的事实，拒绝之前都已有 | 拒绝域 |
| `RefusedLined.refused_lined` | 可以拒绝的源站与代理的历史满足 `PairLined.Lined` | 拒绝域 |
| `RefusedLined.refused_core`、`RefusedLined.refused_backed`、`RefusedLined.refused_safe` | 核心与 `Backed` 成立，不构成 `TRUnits.Desync_u` | 拒绝域 |
| `RefusedWit.header_begun` | 处于头部中的 nginx 已取用当前请求的字节 | 源站的执行 |
| `RefusedWit.refused_told` | DELTA 的拒绝见证：部分读取、错误响应、放弃与关闭都有事实，以上结论对它成立 | 具体执行 |
| `RefusedWit.refused_sharp` | 错误页的一个字节算给另一个请求，就构成失步 | 具体执行 |

<!-- entry theorems-lines 3636 -->

## 多个客户端共用上游连接 IV-XXII（IV1344–IV1363）

见 [`iv-xxii.md`](iv-xxii.md)。多客户端的执行域是 `TRMany`。归属正确的含义见报告开头。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PoolRight.ledger_safe`、`PoolRight.ledger_exact` | 代理账目正确则没有失步；第二项是当且仅当 | 每条连接自身没有失步；第二项另需内容都有登记、都曾被当作某个响应读取 |
| `PoolRule.lent_right`、`PoolRule.each_counts`、`PoolRule.queue_right` | 三条借用规则保证账目，少一条就有反例；按队列分发也保证账目 | 机制本身；不使用实现的常量 |
| `PoolSource.whole_right`、`PoolSource.whole_exact` | 每个客户端只得到为它的请求产生的内容；条件充分且必要 | 代理守序并遵守借用规则；每条连接自身归属正确 |
| `PoolSource.once_whole`、`PoolSource.late_whole` | 由源站自己的保证推出上一行 | 源站在最终响应之后沉默；或代理不在有正文的请求之后复用连接 |
| `PoolView.pool_seen`、`PoolView.pool_source`、`PoolDraw.pool_drawn` | 每个客户端看到的是独占代理时的执行；每个字节取自为自己的请求读到的响应 | nginx 代理模型的多客户端执行 `PoolView.mrun` |
| `PoolNgx.ngx_ledger`、`PoolNgx.ngx_pool_safe`、`PoolNgx.ngx_pool_exact` | nginx 代理模型保持账目；整体没有失步，当且仅当每条连接自身没有失步 | 对应条件 `PoolNgx.Told` |
| `PoolNode.node_pool_quiet`、`PoolNode.node_pool_bare`、`PoolNode.node_pool_wrong` | Node.js 源站模型的两个正面结论与一个反面执行 | 源站机制来自源码阅读 |
| `PoolWit.pool_two` | 两个客户端先后使用同一条连接，内容相同，各自归给自己的请求 | 具体执行 |
