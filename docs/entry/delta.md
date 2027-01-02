<!-- 独立的实现差分语义库 DELTA：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-proved 1471 -->
- DELTA-I（独立的实现差分语义库）：nginx 1.31.10 源站与 HAProxy 3.5.0 代理各有一个不加载对端、不依赖安全判定的执行模型，nginx 代理有一个部分模型。前两者的组合与 IV 的组合有可达状态的双向受限对应，主要通信观察一致：IV 的每个可达状态都有对应，除非其中有 nginx 写不出的长度（`JointCorr.iv_there`）；限于 IV 的响应域与初态时，反向也成立（`JointCorr.iv_back`），多出来的只有源站更宽的响应与首次读取的分段。同一个源站模型不加改动就能接在 nginx 代理后面（`RoleRun.nginx_nginx`）。都是函数模型上的结论。见 [`delta-i.md`](delta-i.md)。

<!-- entry results-proved 1472 -->
- DELTA-II-A（nginx 接 nginx 的消息对应）：两个独立的 nginx 角色模型只通过字节传输组合，在写明的执行域内，对任意可达的联合状态，双方对消息的理解一致。请求方向：源站读完的每个请求，与代理写出的同序号请求边界、方法、目标、字段与正文相同（`ReqAgree.request_agree`）；响应方向：代理读到的每个响应，与源站给出的同序号响应边界相同，都是同一个请求的最终响应（`RespAgree.response_agree`）。一致性是结论，不在前提里。`PairRun.exchange` 是一次完整通信的见证，途中有三个非静止时刻。都是函数模型上的结论，不是 SD 2.0 的安全结论。见 [`delta-ii-a.md`](delta-ii-a.md)。

<!-- entry results-proved 1473 -->
- DELTA-II-B（nginx 接 nginx 的连续事务）：在同一条上游连接上依次处理多个事务时，消息、连接与因果关系保持一致。代理与源站读完整的每个请求、每次上游尝试都恰好处于完成、进行中、放弃之一（`NgxProxyLife.request_conserved`、`NgxProxyLife.attempt_conserved`、`ReuseAgree.origin_conserved`）；连接被再次使用时，前一个事务已经结算，两者的字节分开，这是由执行推出的，不是复用的前提（`ReuseAgree.reuse_settled`）；写给客户端的响应可以追溯到上游响应、上游请求与它回答的客户端请求（`PassOn.passed_on`）。`PairTwo.two_exchanges` 是 `HEAD` 之后接 `POST` 的见证。都是函数模型上的结论，不是 SD 2.0 的安全结论。见 [`delta-ii-b.md`](delta-ii-b.md)。

<!-- entry results-proved 1474 -->
- DELTA-III-A（解除默认配置建模的人为限制，第一批）：nginx 源站模型加入 204、304、拒绝请求时的错误响应与 HTTP/0.9 形式的请求，代理模型改正了没有正文的响应之后的连接保持；nginx 接 nginx 的一致性定理在扩大的响应域上保持。带拒绝的任意联合执行，都是原来的执行到某一时刻，加源站的最后一个响应（`Refused.joint_split`、`Refused.refused_at`）。代理结算与源站读完请求是两件事（`EarlyRun.early_answer`、`NgxEnds.one_end`）；部分读取的结论不再需要源站没有拒绝这个前提（`PartAll.part_every`）。余下的限制逐项登记。都是函数模型上的结论，不是 SD 2.0 的安全结论。见 [`delta-iii-a.md`](delta-iii-a.md)。

<!-- entry results-proved 1475 -->
- DELTA-II-C（nginx 接 nginx 的通信事实）：对执行域内的每一次执行，从两个角色的状态直接读出字节、消息、定界决定、归属、转发与关闭的事实，每个事实有唯一的首次时刻，历史延长时保持（`Hist.run_hist`、`PairFacts.fact_kept`）。读方一旦作出定界决定就与写方一致（`PairFacts.decided_right`）；源站即使在请求正文没有读完时就给出响应，它回答的也是代理为那个客户端请求写出的请求（`PairCause.gave_cause`）；没有写完的消息在任何时刻都不会被当作完整（`PairStop.broken_never_whole`）；反过来，一步之后没有新事实，两侧的字节、消息、来源与连接这些通信状态分量就没有变化（`PairAll.nothing_silent`）。事实已映射到 SD 2.0，两个交换的见证非空（`PairSDWit.two_told`）。没有失步的证明不在其中，由 IV 完成。见 [`delta-ii-c.md`](delta-ii-c.md)。

<!-- entry results-proved 1476 -->
- DELTA-III-B（拒绝与错误响应的语义）：nginx 的代理与源站都可以拒绝请求，拒绝之后的错误响应、丢弃与关闭都在执行之内。双方对响应的编号、归属与边界的理解仍然一致（`RefusedReads.refused_agree`、`BothRefuse.both_agree`）；代理的拒绝不向源站泄露字节（`BothRefuse.wide_split`）。**源站会拒绝代理写出的合法请求**：`RefusedRun.refused_run` 中代理改写一行头部，使它越过双方相同的默认上限，源站返回 400，代理照常读完并转发。请求行的语法与版本则从不是原因（`RefusedReads.refused_shape`）。HTTP/0.9 形式的客户端请求只有代理一侧的结论。都是函数模型上的结论，不是 SD 2.0 的安全结论。见 [`delta-iii-b.md`](delta-iii-b.md)。

<!-- entry results-proved 1477 -->
- DELTA-III-C（分块的请求正文）：nginx 源站与代理的模型都加入分块请求正文的完整生命周期：读取、等待、读完、丢弃、拒绝与中止。连接上的字节与正文内容分开记录，已到达的每个内容字节恰好是已处理、等待、已丢弃之一（`NgxBodies.content_conserved`）。nginx 接 nginx 时，代理把分块正文改写成定长，源站读到的正文就是客户端那条消息的内容（`ChunkPass.body_kept`），双方对请求的理解一致（`ChunkPass.body_agree`）；没有读完的正文不会产生上游请求（`NgxProxyChunk.unread_unsent`）。原来的执行逐状态包含在内（`ChunkPass.old_pair_is_body`）。响应方向与通信事实见 DELTA-III-C2。都是函数模型上的结论，不是 SD 2.0 的安全结论。见 [`delta-iii-c.md`](delta-iii-c.md)。

<!-- entry results-proved 1478 -->
- DELTA-III-C2（分块正文执行域上的一般证明）：定长与分块的请求正文、双方的拒绝在同一个执行域里，DELTA-II-B、II-C 的一般结论在其上全部成立：源站的每个响应对应代理的同序号请求（`BodyAgree.body_gave`、`BodyAgree.body_response_agree`），复用连接时前一个事务已结算且字节分开（`BodyAgree.body_settled`），写给客户端的响应各有完整的因果链（`BodyAgree.body_passed_on`），通信事实与到 SD 2.0 的映射使用同一个接口（`BodyFacts.says`、`BodySD.exchange_told`）。正文的每个位置在连接上都有对应的字节，它们全部被取用，没有丢弃，恰好是内容或编码之一（`BodyBytes.body_all`）。原来的执行域包含在内（`BodyAgree.old_domain_body`）；双方都可以拒绝的联合执行，每个可达状态在新的联合执行中可达（`BodyAgree.both_is_body`）。`MixedRun.mixed_run` 是同一连接上先分块、后定长的见证。都是函数模型上的结论，不是 SD 2.0 的安全结论。见 [`delta-iii-c2.md`](delta-iii-c2.md)。

<!-- entry results-proved 1479 -->
- DELTA-IV-B1（源站提前响应时的组合安全）：源站保证与代理保证各自只说自己一侧的历史，归属由两者推出，不依赖具体实现。源站只答已开始读的请求、最终响应之后不再给出内容，则与每个守序的代理组合，归属都正确（`EarlySafe.right_once`）；源站在正文读完之前可能再给一次，则代理不在有正文的请求之后复用连接时正确（`EarlySafe.right_late`），而且对这一类源站，这条复用规则是准确的界线（`EarlyExact.exact_weak`）：请求已写完、缓冲区为空、源站随后关闭，都不能代替它。Node.js 26.15.1 的默认配置属于后一类，前提是第一个请求及时到达；`clientError` 监听器只关闭时属于前一类（`NodeSource.node_weak`、`NodeSource.node_quiet_once`）。Node.js 的机制来自源码阅读，双方对消息边界的一致是假设。见 [`delta-iv-b1.md`](delta-iv-b1.md)
- DELTA-IV-B2（单连接归属到 SD 2.1）：在守序的代理与源站的任一可达执行上，SD 2.1 判这条连接没有失步，当且仅当两个方向的消息边界都相合、且每个被取用的响应单位来源正确（`ConnSide.conn_safe_is`）。DELTA-IV-B1 的 `right` 只是其中一部分，单独不能推出没有失步（`ConnCases.right_not_sd`）。源站只答已开始读的请求、最终响应之后不再给出内容时，SD 2.1 判失步当且仅当消息边界失步（`ConnSafe.once_exact`）；源站较弱时，只有消息边界一致不够（`ConnCases.lines_not_enough`）；已证的充分条件是两端读法逐段相同加上复用规则（`ConnSafe.late_safe`），更弱的充分条件见 DELTA-IV-B3。对应建立在 `TRLink` 的单连接接口上，单位是抽象的，没有得出任何真实组合的结论。见 [`delta-iv-b2.md`](delta-iv-b2.md)。
- DELTA-IV-B3（实现需要提供哪些证明）：实现的模型证明五项只说自己状态与记录的义务，就得到一条连接没有 SD 2.1 失步，并且响应来源由实现自己的记录决定（`ConnDuty.impl_conn`）。nginx 1.31.10 接 nginx 1.31.10 的函数模型满足全部五项：单个客户端、第一条上游连接、任意可达状态，包括分块的客户端正文与两侧的拒绝；请求与响应的边界一致、代理守序、源站保证都由模型推出，不再是假设（`NgxReal.nginx_duties`、`NgxBook.nginx_conn_safe`）。对会重复回答的源站，边界一致加上头部终点一致仍不够（`WeakCases.heads_not_enough`），源站及时承认请求已经结束时才够（`WeakReads.heads_safe`）。没有连接池的结论。见 [`delta-iv-b3.md`](delta-iv-b3.md)。
- DELTA-III-D（客户端可以发送任意字节）：nginx 1.31.10 接 nginx 1.31.10 时，不论客户端发送什么，两端对每个请求的边界一致，第一条上游连接没有 SD 2.1 失步（`NgxAnyClient.same_ends`、`NgxAnyClient.any_client_safe`）。以前要求客户端请求能由严格发送方写出；现在由 nginx 自己的解析代码推出它会转发的范围（`NgxPassed.Passable`、`WidePass.run_passed`），HTTP/0.9 形式的请求也在内。只留下对配置的要求与分块正文累计长度小于 $2^{63}$。见证 `LooseRun.loose_run` 是一次不严格的请求被原样转发并完整读入的执行。见 [`delta-iii-d.md`](delta-iii-d.md)。
- DELTA-IV-B4（整链与上游连接合到一个执行）：遵守 RFC 9112 的单个客户端接 nginx 1.31.10 代理与源站的函数模型，两侧都可以拒绝请求。同一个 SD 2.1 执行上，上游连接就是 DELTA-IV-B3 的历史，来源是 nginx 自己的记录，`TRLinkReal.Registers` 五项全部成立，没有登记层的失步，也没有实际取材的失步（`OneRegister.one_registers`）。对上游连接不再假设它满足保持条件。没有多连接、连接池或多客户端的结论。见 [`delta-iv-b4.md`](delta-iv-b4.md)。

<!-- entry results-proved 1481 -->
- DELTA-IV-D（Tomcat 作为第二个源站）：Tomcat 11.0.30 的非异步 servlet 提供较强的一种源站保证，对任何对端都成立（`TomcatSource.tomcat_strong`），所以在代理守序与联合执行的共同前提下，不需要额外的归属条件（`TomcatSource.tomcat_right`）。用的是与 Node.js 相同的组合定理 `EarlySafe.right_once`，两种机制不同的源站由同一组保证覆盖。归属正确不包括每个请求都得到响应（`TwoSources.cut_run`）。机制来自源码阅读。见 [`delta-iv-d.md`](delta-iv-d.md)

<!-- entry results-proved 1482 -->
- DELTA-IV-Q1（真实代理接提前响应的源站）：在 Node.js 26.15.1 默认配置的机制模型上，代理守序并允许在请求写完、响应用完之后复用时，全部联合执行的响应归属都正确，当且仅当不允许有请求在响应结束之后剩余部分才被解析器拒绝或超时（`NodeCause.node_exact_in`）。这是对执行集合的充要条件，不是对单次执行的判定。nginx 1.31.10 代理模型写出的请求在头部读完后不会再被 llhttp 拒绝（`LlhttpSent.no_refusal`、`NodeNgx.nginx_sized`），条件于是只剩超时（`NodeNgx.node_sized`）。所以在这个模型中不需要 DELTA-IV-B1 的严格复用规则。连接行为的机制来自源码阅读，超时情形没有排除，不是对真实部署的结论。见 [`delta-iv-q1.md`](delta-iv-q1.md)

<!-- entry roadmap-done 2071 -->
| 实现差分语义库 DELTA-I（DELTA01–DELTA10） | 完成，结果 B：三个角色独立加载，各有正常通信的见证；HAProxy 与 nginx 源站的组合同 IV 的模型有可达状态的双向受限对应；通信事实接口；R、D、E、G、U 差分清单与 IV-XII-A 中 D6–D8 的重审。nginx 代理余下的部分登记为 DELTA-O6 至 DELTA-O9 | `implementations/models/`、[`delta-i.md`](delta-i.md) |

<!-- entry roadmap-done 2072 -->
| 实现差分语义库 DELTA-II-A（DELTA11–DELTA20） | 完成，结果 A：nginx 接 nginx 的完整见证与非静止见证，请求与响应两个方向的一般一致性定理。余下的部分登记为 DELTA-O13 至 DELTA-O18；连接复用见 DELTA-II-B，SD 2.0 的映射见 DELTA-II-C | `implementations/models/joint/`、[`delta-ii-a.md`](delta-ii-a.md) |

<!-- entry roadmap-done 2073 -->
| 实现差分语义库 DELTA-II-B（DELTA21–DELTA30） | 完成，结果 A：同一条上游连接上两个事务的见证，生命周期守恒、事务隔离与下游因果三条一般定理，部分读取的对应，生命周期的源码审计。余下的部分登记为 DELTA-O19 至 DELTA-O23，其中 O23 已由 IV-XV 在限定域内关闭；SD 2.0 的映射见 DELTA-II-C | `implementations/models/`、[`delta-ii-b.md`](delta-ii-b.md) |

<!-- entry roadmap-done 2074 -->
| 实现差分语义库 DELTA-III-A（DELTA41–DELTA50） | 完成，结果 B：长期目标是固定软件的默认配置下的全部真实执行；32 项限制的审计与分类；O19、O20、O21 关闭；源站的拒绝、204、304 进入模型。余下的部分登记为 DELTA-O31 至 DELTA-O36，其中拒绝、错误响应与客户端协议版本见 DELTA-III-B | `implementations/models/`、[`delta-iii-a.md`](delta-iii-a.md) |

<!-- entry roadmap-done 2076 -->
| 实现差分语义库 DELTA-III-B（DELTA51–DELTA60） | 完成，结果 B：两个角色的拒绝与错误响应接入同一个联合执行，联合拒绝有可达见证；O32、O36 关闭，O31 以否定的答案关闭，O34 的模型一侧关闭。余下的部分登记为 DELTA-O37、DELTA-O38；分块的请求正文见 DELTA-III-C | `implementations/models/`、[`delta-iii-b.md`](delta-iii-b.md) |

<!-- entry roadmap-done 2077 -->
| 实现差分语义库 DELTA-III-C（DELTA61–DELTA70） | 完成，结果 A：分块的请求正文进入两个 nginx 角色的生命周期；内容位置的守恒；正文保持与请求方向的联合对应；正常、部分读取、拒绝与丢弃的见证。响应方向与通信事实（DELTA-O39）由 DELTA-III-C2 完成 | `implementations/models/`、[`delta-iii-c.md`](delta-iii-c.md) |

<!-- entry roadmap-done 2078 -->
| 实现差分语义库 DELTA-III-C2（DELTA71–DELTA80） | 完成，结果 A：响应方向、事务结算、因果链、通信事实与到 SD 2.0 的映射接到分块正文的执行域；DELTA-O39 关闭；原执行域的定理成为推论。余下的条件是原有的 DELTA-O37、O9、O35（O14、O38 由 DELTA-III-D 去掉）与来自分块的正文的累计内容长度（DELTA-O41）。验收后的长度专题（DELTA-F27 至 F31）已结束：读完的请求，边界与内容的证明不受连接总字节数限制；没有读完的分块正文登记为 DELTA-O42 | `implementations/models/`、[`delta-iii-c2.md`](delta-iii-c2.md) |
| 实现差分语义库 DELTA-III-D（DELTA101–DELTA113） | 完成：nginx 接 nginx 的结论不再要求客户端严格。DELTA-O14 在代理到源站一侧关闭，DELTA-O38 在分块正文的执行域上关闭。余下 DELTA-O61（客户端到代理的连接）、DELTA-O62（其他源站）、DELTA-O63（上游连接写成 HF-X 执行的定理仍要求代理写出的请求是严格的） | `theories/NgxPassed.v`、`implementations/models/joint/`、`implementations/conn/`、[`delta-iii-d.md`](delta-iii-d.md) |

<!-- entry roadmap-done 2079 -->
| 实现差分语义库 DELTA-IV-B1（选题 B 第一阶段） | 用户裁决 A：跨实现的组合安全定理，两种源站保证与各自足够的代理规则，较弱一类的准确界线；Node.js 作为第一个源站接入；三个性质任何两个推不出第三个。余下的部分登记为 DELTA-O43 至 DELTA-O47。到 SD 2.1 的对应见 DELTA-IV-B2 | `implementations/models/source/`、[`delta-iv-b1.md`](delta-iv-b1.md) |
| 实现差分语义库 DELTA-IV-B2（选题 B 第二阶段） | 用户裁决 A：单连接归属到 SD 2.1 的映射与失步分解，两条充分性定理的提升，已有见证的判定保持，供多客户端使用的单连接定理。DELTA-O43、DELTA-O44 有了准确的统一接口；新登记 DELTA-O50 | `implementations/models/attribution/`、[`delta-iv-b2.md`](delta-iv-b2.md) |
| 实现差分语义库 DELTA-IV-B3（选题 B 第三阶段） | 用户裁决 A：O43、O44 分解为逐项义务；从实现状态到单连接历史的一般定理；nginx + nginx 满足全部义务，它的单连接结论不再假设边界一致；较弱源站的较弱条件与反例。DELTA-O43、DELTA-O44 在 nginx + nginx 的当前单连接域内关闭，其他实现接入时仍须证明；DELTA-O50 后来拆为四项，只有 O50-D 仍开放（[FS-V-B](fs-v-b.md#o50)）；DELTA-O51 列为 P2，暂缓；DELTA-O52 列为 P0 | `implementations/conn/`、`implementations/models/attribution/`、[`delta-iv-b3.md`](delta-iv-b3.md) |
| 实现差分语义库 DELTA-IV-B4（统一 nginx 实现证明） | 用户裁决 A：IV-XXIV 的执行都在 DELTA-IV-B3 的适用域内；整链执行使用 B3 的上游连接历史与 nginx 自己的来源记录；单个客户端、第一条上游连接上 `Registers` 五项成立。DELTA-O52 在当前单连接域内完成，多连接部分继续开放。`one_real_source` 单独登记，供安全知识研究引用 | `implementations/whole/`、[`delta-iv-b4.md`](delta-iv-b4.md) |

<!-- entry roadmap-done 2080 -->
| 实现差分语义库 DELTA-IV-D（选题 D） | 待评审：Tomcat 作为第二个源站接入，复用 DELTA-IV-B1 的组合定理；与 Node.js 的共同历史与分岔的见证。异步 servlet 等登记为 DELTA-O48、DELTA-O49 | `implementations/models/source/`、[`delta-iv-d.md`](delta-iv-d.md) |
| 实现差分语义库 DELTA-IV-Q1（真实代理接提前响应的源站） | 用户裁决 B+：Node.js 机制模型上全部执行归属正确的充要条件；nginx 写出的请求排除了其中的解析错误，只剩超时；Tomcat 作对照。DELTA-F42、DELTA-F43 已处理；DELTA-O53 至 DELTA-O55 登记，暂缓 | `theories/LlhttpSent.v`、`implementations/models/source/`、`implementations/conn/`、[`delta-iv-q1.md`](delta-iv-q1.md) |

<!-- entry roadmap-done 2075 -->
| 实现差分语义库 DELTA-II-C（DELTA31–DELTA40） | 完成，结果 A：在已建模的角色与执行域内，通信事实接口、带时刻的联合历史、消息身份与因果、字节与定界的时刻、中止与关闭、状态中的消息与字节都有事实、到 SD 2.0 的映射与非空见证。下游的客户端与安全证明由 IV-XV 在限定域内完成（DELTA-O23） | `implementations/models/`、[`delta-ii-c.md`](delta-ii-c.md) |

<!-- entry limitations-scope 3501 -->
| 实现差分语义库 DELTA-I | 三个模型都是函数模型：nginx 的 upstream、proxy、keepalive 模块与两个程序的控制流程由人工审查源码写出，没有证明 C 程序的执行落在模型里。HAProxy 不含随到随转发、分块与以关闭定界的响应、多条上游连接；nginx 源站不含分块响应（204、304 与错误响应见 DELTA-III-A 一行）；nginx 代理不含 101、缓存、多个上游服务器，nginx 接 nginx 的结论见 DELTA-II-A 一行。HAProxy 的桥接文件为几条引理加载五个关于 nginx 解析器的理论文件，模型与定理没有用到它们的定义（DELTA-O1）。与 IV 的对应只到可达状态，不是执行轨迹的对应（DELTA-O12）；IV 到独立模型的方向还排除了长度达到 $2^{63}$ 的响应，两个模型的整数范围不同（DELTA-O40）。这一阶段的通信事实不含时刻；nginx 接 nginx 的完整事实见 DELTA-II-C 一行，HAProxy 接 nginx 没有做。清单见 [`delta-i.md`](delta-i.md) 第七节 |

<!-- entry limitations-scope 3502 -->
| nginx 接 nginx 的消息对应（DELTA-II-A） | 只在函数模型上成立。对客户端的字节没有要求（DELTA-III-D，DELTA-O14 在代理到源站一侧关闭），以 `Content-Length` 定界或没有正文，分块的请求正文见 DELTA-III-C 一行；响应限于源站模型的 `NgxOrigin.resp_ok`，不含分块与 1xx（DELTA-O16）；数的上限都不再是前提，响应正文的长度小于 $2^{63}$ 是源站角色的规则（DELTA-O13）。已删除两个连接总字节数前提。旧执行域包含于新执行域，尚未证明该包含关系为严格包含；只比较一条上游连接，跨连接的归属没有结论（DELTA-O15）；连续事务与写给客户端的响应见 DELTA-II-B 一行。不是安全结论，到 SD 2.0 的映射见 DELTA-II-C 一行。清单见 [`delta-ii-a.md`](delta-ii-a.md) 第七节 |

<!-- entry limitations-scope 3503 -->
| nginx 接 nginx 的连续事务（DELTA-II-B） | 执行域与 DELTA-II-A 相同，只在函数模型上成立。只有一条上游连接：重试后换到另一条连接的尝试，与源站的对应没有结论（DELTA-O22）。事务结算不表示源站已读完那个请求，两者的区分见 DELTA-III-A 一行；写出的响应是否到达客户端，本阶段没有模型，IV-XV 只在限定域内补上（DELTA-O23）。生命周期规则与源码的对照是人工审查。清单见 [`delta-ii-b.md`](delta-ii-b.md) 第九节 |

<!-- entry limitations-scope 3504 -->
| 默认配置的建模范围（DELTA-III-A） | 目标是覆盖默认配置下的全部真实执行，现在没有达到。nginx 两个角色的覆盖情况与余下的缺口见 [DELTA-D2-FINAL](delta-d2-final.md)：nginx 与 nginx 的联合执行没有覆盖所有响应生成与部分写出之间的交互（DELTA-O101）；静态文件源站已由 DELTA-D3-B 接入联合执行，那里还缺 HAProxy 边收边发的响应（DELTA-O97）。多条客户端连接、连接池与多条上游连接后来由 DELTA-D1、D2 各阶段补上，只有执行模型，没有安全结论。任意字节的客户端见 DELTA-III-D 一行。拒绝与错误响应见 DELTA-III-B 一行，分块的请求正文见 DELTA-III-C 一行。标为源码限制的各项只有阅读依据。清单见 [`delta-iii-a.md`](delta-iii-a.md) 第三节 |

<!-- entry limitations-scope 3506 -->
| 拒绝与错误响应（DELTA-III-B） | 模型允许一次拒绝，不表示程序在那里会拒绝：十条规则中三条依赖函数合同，一条为覆盖而放宽，其余多数只有阅读依据；除 `RfLine`（不可达）与 `RfBig`（可达）外，各条在联合执行中是否可达没有决定（DELTA-O37）。客户端用 HTTP/0.9 形式提出的请求，本阶段的联合对应除外（DELTA-O38）；在分块正文的执行域上已由 DELTA-III-D 证明。没有证明错误响应一定会给出。没有 HTTP/2、HTTP/3 只对固定的 nginx 构建成立。清单见 [`delta-iii-b.md`](delta-iii-b.md) 第二、八、九节 |

<!-- entry limitations-scope 3507 -->
| 分块的请求正文（DELTA-III-C） | 响应方向、事务结算、因果与通信事实见 DELTA-III-C2 一行。对客户端的字节与版本没有要求（DELTA-III-D），来自分块的正文长度有上限（DELTA-O41）。停在分块正文中间时的读取位置与拒绝的对应没有完成（DELTA-O42）。413 与 400 的条件是对源码的阅读，模型说的是允许，不是必然。限于默认的 `client_max_body_size` 与 `proxy_request_buffering`。没有证明正文最终会读完。与客户端原始正文相同（`ChunkPass.body_kept`）还要求客户端发出的是一串消息，每条是严格的，或在 `NgxPassed.Passable` 之内；双方一致（`ChunkPass.body_agree`）不要求。以 SD 2.0 为基线，到它的映射不含分块正文；响应的来源取自模型中当前处理的请求，是使用映射的前提。清单见 [`delta-iii-c.md`](delta-iii-c.md) 第五、八、九节 |

<!-- entry limitations-scope 3508 -->
| 分块正文执行域上的联合结论（DELTA-III-C2） | 限于 nginx 接 nginx、HTTP/1、第一条上游连接。对客户端的字节与版本没有要求（DELTA-III-D）；来自分块的请求正文，累计内容长度有上限（DELTA-O41），没有读完时，读取位置与拒绝的对应没有完成（DELTA-O42）；响应正文的长度小于 $2^{63}$ 是源站角色的规则，连接的总字节数没有上限。响应属于哪个请求依据角色模型，没有对 C 程序的证明；事实与行为互相一致不说明来源忠实。映射按消息说，不含正文的哪些字节是内容；源站没有取用任何字节就拒绝时，映射中没有这条回答，通信事实中有。没有证明正文会读完或响应会给出。见 [`delta-iii-c2.md`](delta-iii-c2.md) 第七、八节 |

<!-- entry limitations-scope 3509 -->
| 提前响应的组合安全（DELTA-IV-B1） | 限于 HTTP/1.1 的一条上游连接、不使用流水线的代理。双方对请求边界与响应定界的一致是假设（DELTA-O43、DELTA-O44）；以关闭定界或截断的响应没有研究。Node.js 的机制是对源码的阅读，没有证明；默认配置的结论以第一个请求及时到达为前提。到 SD 2.1 的对应见下一行；字节级的 nginx 角色只接上了 nginx + nginx 的一条连接（DELTA-IV-B3，DELTA-O46）。`EarlyExact.exact_weak` 的必要性只对它写明的一类源站与代理成立 |
| 单连接归属到 SD 2.1（DELTA-IV-B2） | 单位是抽象的段与项，对应建立在 `TRLink` 的连接接口上，不是字节级的 HTTP/1.1 结论（DELTA-O46）。两个方向的边界一致由定理列为需要证明的条件，目前只为 nginx + nginx 的一条连接证明过（DELTA-IV-B3，DELTA-O43、DELTA-O44）。中间响应与最终响应的区别不在映射之内（DELTA-O50）。源站较弱时使用的 `Same_words` 是充分条件，不是最弱的条件；只增加头部终点一致不够。`ConnSafe.late_exact` 是对一类源站说的，不是对某个具体源站 |
| 一条 nginx + nginx 连接的 SD 2.1 结论（DELTA-IV-B3） | 函数模型上的结论，限于单个客户端与第一条上游连接，执行域与前提同 DELTA-III-C2。没有连接池或多客户端的结论：各连接的共同历史仍须证明；`TRLinkReal.Registers` 的五项只对单个客户端、第一条上游连接证明过（DELTA-IV-B4，DELTA-O52）。以关闭定界的响应与转发中间响应不在内（DELTA-O46、DELTA-O50）。拒绝之后，源站看了被拒请求的多少内容没有记录，只记第一个八位组。五项义务须与执行对应（`ConnBook.runs`）一起证明才能得到结论；两者合起来充分，没有证明必要；较弱源站的最弱条件未知（DELTA-O51）。Node.js 与 Tomcat 没有接入 |
| nginx + nginx 整链的登记与实际取材（DELTA-IV-B4） | 函数模型上的结论，执行域同 IV-XXIV：单个遵守 RFC 9112 的客户端、定长正文，客户端连接满足保持条件。对上游连接不再要求保持条件。第一条之后的上游连接在这个域内没有响应，所以没有连接池或多连接的结论（DELTA-O52）。B3 适用域中的分块正文没有进入整链结论 |
| 任意字节的客户端（DELTA-III-D） | 只说代理到源站的第一条连接。IV-XV 的定理同时谈客户端到代理的连接，仍要求严格的客户端（DELTA-O61）。源站换成别的软件时，转发范围内不严格的字节要另外判断（DELTA-O62）。上游主机名须非空并能写进字段行；分块正文累计长度小于 $2^{63}$（DELTA-O41）。函数合同与到 C 源码的对应同 DELTA-III-C2。见 [`delta-iii-d.md`](delta-iii-d.md) 第三、六节 |

<!-- entry limitations-scope 3510 -->
| Tomcat 源站（DELTA-IV-D） | 限于 11.0.30 的 HTTP/1.1 连接器与非异步 servlet；机制是对源码的阅读，没有证明。异步 servlet 没有覆盖，可能改变结论（DELTA-O48）。其余限定同 DELTA-IV-B1。结论是归属正确，不是每个请求都得到响应 |
| nginx、HAProxy 接 Node.js（DELTA-IV-Q1） | 限于 HTTP/1.1 的一条上游连接。Node.js 的出错路径、超时与两个代理的复用条件是对源码的阅读，没有证明。超时情形没有排除（DELTA-O53）；HAProxy 的结论以完整请求能被 llhttp 接受为前提（DELTA-O54）；不是字节级的联合执行（DELTA-O55） |

<!-- entry limitations-scope 3505 -->
| nginx 接 nginx 的通信事实（DELTA-II-C） | 执行域与 DELTA-II-B 相同。上游连接的事实是双方的，下游连接只有代理一方：客户端写了哪几条消息、怎样读取响应在本阶段都没有模型，IV-XV 只在限定域内补上（DELTA-O23）。源站拒绝或中断请求的那一步里，解析器看过多远没有记录；源站拒绝之后的错误响应、HTTP/0.9 形式的请求没有接入事实（DELTA-O32、DELTA-O34）；第二条以后的上游连接没有源站一侧的事实（DELTA-O9、DELTA-O22）。关闭的原因不区分。101 与隧道在模型之外，所以“没有离开 HTTP”是模型范围，不是已证明的性质。映射到 SD 2.0 的事实是否满足它的核心，由 IV-XV 在限定域内证明。清单见 [`delta-ii-c.md`](delta-ii-c.md) 第八节与第十节的行为覆盖表 |

<!-- entry architecture-relations 7088 -->
| IV 的 HAProxy 与 nginx 组合执行 ↔ 两个独立角色模型的组合（DELTA-I） | 一般定理，可达状态的对应，两个方向；IV 到独立模型只排除长度达到 $2^{63}$ 的响应，反向限于 IV 的响应域与初态 | `JointCorr.iv_there`、`JointCorr.iv_back`、`JointCorr.same_view`、`HapCorr.hap_there`、`HapCorr.hap_back`、`NgxCorr.ngx_there`、`NgxCorr.ngx_back` | 同 IV-X-E1 的函数模型；不用任何安全判定，见 [`delta-i.md`](delta-i.md) |

<!-- entry architecture-relations 7089 -->
| nginx 代理的上游事务 ↔ nginx 源站的请求与响应（DELTA-II-A） | 一般定理，任意可达的联合状态，两个方向；限于写明的执行域 | `ReqAgree.request_agree`、`ReqAgree.request_facts`、`RespAgree.response_agree`、`RespAgree.response_head`、`RespAgree.response_facts`；见证 `PairRun.exchange`、`PairRun.exchange_fits` | 两个独立角色模型；读方复用 IV 的 nginx 读取证明；不用任何安全判定，见 [`delta-ii-a.md`](delta-ii-a.md) |

<!-- entry architecture-relations 7090 -->
| nginx 代理的连续事务 ↔ nginx 源站的连续事务，以及客户端看到的响应（DELTA-II-B） | 一般定理，任意可达的联合状态；执行域对前缀封闭 | `ReuseAgree.reuse_settled`、`ReuseAgree.reuse_moment`、`ReuseAgree.idle_quiet`、`ReuseAgree.domain_all`、`PartRead.part_response`、`PartRead.part_request`、`PassOn.passed_on`；见证 `PairTwo.two_exchanges`、`PairTwo.two_fit` | 建立在 DELTA-II-A 的两条定理之上；生命周期守恒只用角色自己的执行，见 [`delta-ii-b.md`](delta-ii-b.md) |

<!-- entry architecture-relations 7091 -->
| 带拒绝的 nginx 接 nginx 执行 ↔ 原来的执行（DELTA-III-A） | 一般定理，两个方向：原来的执行都在其中；其余的归结到原来的执行加一个最后的响应 | `Refused.old_is_wide`、`Refused.joint_split`、`Refused.refused_at`、`RoleEnds.closed_stays`、`RoleEnds.reuse_ends`、`PartAll.part_every`；见证 `EarlyRun.early_answer`、`NgxRefuseNormal.refused_400` | 建立在 DELTA-II-B 的执行域之上，见 [`delta-iii-a.md`](delta-iii-a.md) |

<!-- entry architecture-relations 7092 -->
| nginx 接 nginx 的联合执行 ↔ SD 2.0 的事实与行为（DELTA-II-C） | 事实提取与映射；任意历史，随历史延长保持；没有安全结论 | `Hist.run_hist`、`PairFacts.lined_up`、`PairFacts.decided_right`、`PairCause.passed_cause`、`PairCause.cause_moments`、`PairStop.shut_for_ever`、`PairSD.facts_d_kept`、`PairSD.exchange_told`；见证 `PairSDWit.two_told` | 只有 `PairSD` 与 `PairSDWit` 引用 SD 2.0；核心与没有失步由 IV 证明，见 [`delta-ii-c.md`](delta-ii-c.md) |

<!-- entry architecture-relations 7093 -->
| 都可以拒绝的 nginx 代理 ↔ nginx 源站（DELTA-III-B） | 一般定理，任意可达的联合状态；客户端用 HTTP/0.9 形式的请求除外 | `BothRefuse.wide_split`、`BothRefuse.both_agree`、`BothRefuse.both_placed`、`RefusedReads.refused_agree`、`RefusedLook.joint_look`；见证 `RefusedRun.refused_run`、`RefusedRun.refused_run_agrees` | 建立在 DELTA-III-A 的归结定理之上，见 [`delta-iii-b.md`](delta-iii-b.md) |

<!-- entry architecture-relations 7094 -->
| 客户端的分块正文 ↔ nginx 代理的上游请求 ↔ nginx 源站读到的正文（DELTA-III-C） | 一般定理，任意可达的联合状态，请求方向 | `ChunkPass.body_made`、`ChunkPass.body_agree`、`ChunkPass.body_kept`、`ChunkPass.old_pair_is_body`、`ChunkReads.places`；见证 `ChunkRun.chunk_exchange`、`ChunkRun.chunk_exchange_fits`、`ChunkRun.half_proxy` | 两个角色的客户端一侧共用同一组步骤，见 [`delta-iii-c.md`](delta-iii-c.md) |

<!-- entry architecture-relations 7095 -->
| 分块正文执行域：nginx 代理 ↔ nginx 源站的响应、事务、因果与通信事实（DELTA-III-C2） | 一般定理，任意可达的联合状态与历史；条件是 `BodyPair.BodyDomain` | `BodyPair.pair_inv`、`BodyAgree.body_response_agree`、`BodyAgree.body_settled`、`BodyAgree.body_passed_on`、`BodyFacts.lined_up`、`BodyCause.passed_cause`、`BodySD.exchange_told`；见证 `MixedRun.mixed_run`、`MixedRun.mixed_fit` | DELTA-II-B、II-C 的联合定理是它的推论（`OldPair`），见 [`delta-iii-c2.md`](delta-iii-c2.md) |

<!-- entry architecture-relations 7096 -->
| 守序的代理 ↔ 给出行为保证的源站（DELTA-IV-B1） | 一般定理，任意可达的联合历史；条件是双方各自的保证，不提具体实现 | `EarlySafe.right_once`、`EarlySafe.right_late`、`EarlyExact.exact_weak`、`NodeSource.node_right`、`NodeSource.node_quiet_right` |
| 一条连接的两份历史 ↔ SD 2.1 的连接接口（DELTA-IV-B2） | 一般定理，两端可以各自切分的任意可达执行；代理守序 | `ConnSide.conn_desync`、`ConnEngine.conn_lawful`、`ConnSafe.once_exact`、`ConnEngine.upstream_core` |
| 实现的状态 ↔ 一条连接的历史 ↔ SD 2.1（DELTA-IV-B3） | 一般定理，前提是五项义务，不提具体实现；nginx + nginx 的第一条上游连接是实例，逐八位组 | `ConnBook.book_run`、`ConnDuty.impl_conn`、`NgxReal.nginx_duties`、`NgxReal.nginx_real` |
| 任意字节的客户端 ↔ nginx 代理写出的请求 ↔ nginx 源站（DELTA-III-D） | 一般定理，任意可达的联合状态，对客户端没有要求 | `WidePass.run_passed`、`WidePass.wide_domain`、`NgxAnyClient.same_ends`、`NgxAnyClient.any_client_safe`；见证 `LooseRun.loose_run` |

<!-- entry architecture-relations 7097 -->
| 守序的代理 ↔ Tomcat 源站（DELTA-IV-D） | 一般定理，任意可达的联合历史；由 `EarlySafe.right_once` 推出 | `TomcatSource.tomcat_strong`、`TomcatSource.tomcat_right` |
| nginx 代理 ↔ Node.js 的归属（DELTA-IV-Q1） | 一般定理，对执行集合的充要条件；请求文本取自 nginx 代理模型，解析取自 llhttp 模型，两侧的连接行为是抽象历史 | `NodeCause.node_exact_in`、`LlhttpSent.no_refusal`、`NodeNgx.node_sized` |

<!-- entry guide-concepts 6021 -->
| 独立角色模型 | [`delta-i.md`](delta-i.md) | 固定版本与配置的一个程序在一个角色上的状态、初态、步骤与端口；不提对端，读到什么由组合规定。通信事实只说这个角色做了什么 |

<!-- entry guide-concepts 6022 -->
| 消息对应 | [`delta-ii-a.md`](delta-ii-a.md) | 写方与读方各由自己的执行说出消息在哪里开始、在哪里结束、属于谁；两者相同是定理的结论，不是组合的条件 |

<!-- entry guide-concepts 6023 -->
| 事务结算 | [`delta-ii-b.md`](delta-ii-b.md) | 请求已全部写出，对应的响应已生成、写出、到达并读完。逻辑请求与上游尝试分开计数；连接能否复用由实现的规则决定，结算是推出的结论 |

<!-- entry guide-concepts 6024 -->
| 限制的四种来源 | [`delta-iii-a.md`](delta-iii-a.md) | 源码限制、模型限制、证明限制、外部环境。只有第一种与第四种可以保留；模型里没有某种行为，不说明程序没有 |

<!-- entry guide-concepts 6025 -->
| 通信事实与时刻 | [`delta-ii-c.md`](delta-ii-c.md) | 事实说一个角色在某一时刻做了或持有什么，不说双方是否一致。首次时刻由历史唯一确定；定界决定与读完是两个时刻 |

<!-- entry guide-concepts 6026 -->
| 拒绝 | [`delta-iii-b.md`](delta-iii-b.md) | 请求的一种正常结果。被拒绝的请求有实例，没有终点；解析器看过的字节不等于取用的字节。模型允许的拒绝与程序会做出的拒绝要分开说 |

<!-- entry guide-concepts 6027 -->
| 内容位置 | [`delta-iii-c.md`](delta-iii-c.md) | 正文的每个内容字节在连接上的位置。承载正文的字节含块大小与行尾，不是正文；转发可以改变编码，保持的是内容。守恒按内容位置计数，没有到达的内容不计入任何一类 |

<!-- entry guide-concepts 6028 -->
| 取用、内容与丢弃 | [`delta-iii-c2.md`](delta-iii-c2.md) | 取用说字节属于一条被读走的消息，内容说它属于正文，丢弃说它不属于任何消息。块大小与行尾被取用而不是内容，也不是丢弃 |

<!-- entry guide-concepts 6029 -->
| 源站保证与代理保证 | [`delta-iv-b1.md`](delta-iv-b1.md) | 各自只说一侧的历史，都不提归属；归属是两者合起来的定理。新的实现只要证明自己一侧的保证，就能使用同一条定理 |
| 来源缺失与来源错误 | [`delta-iv-b2.md`](delta-iv-b2.md) | 前者是响应不为代理的任何请求产生，后者是为代理的另一个请求产生。两者与消息边界失步合起来，就是这个映射下 SD 2.1 在一条连接上的全部失步 |
| 实现义务 | [`delta-iv-b3.md`](delta-iv-b3.md) | 实现的模型为使用单连接定理要证明的五项内容：状态的外观逐步合规、两条线切分相合、取用记录、来源记录、没有无来源的内容。都不提归属正确 |

<!-- entry guide-paths 8430 -->
- [`delta-i.md`](delta-i.md)：独立的实现差分语义库。先读第一节的范围与第三节的差分清单，再读第六节与 IV 的对应。代码先读 `implementations/models/common/Compose.v` 的端口与 `jo_step`，再读 `implementations/models/nginx/NgxOrigin.v`、`implementations/models/haproxy/HapProxy.v` 开头的说明与步骤，最后读 `implementations/models/joint/JointCorr.v`。

<!-- entry guide-paths 8431 -->
- [`delta-ii-a.md`](delta-ii-a.md)：nginx 接 nginx 的消息对应。先读第一节的执行域与前提、结论的划分，再读第四、五节。代码先读 `implementations/models/joint/ReqAgree.v` 与 `RespAgree.v` 开头的说明和主定理，再读 `PairRun.v` 的四个时刻。

<!-- entry guide-paths 8432 -->
- [`delta-ii-b.md`](delta-ii-b.md)：nginx 接 nginx 的连续事务。先读第二节的审计与第五节的复用条件，再读第八节的三条定理。代码先读 `implementations/models/joint/ReuseAgree.v` 与 `PassOn.v` 开头的说明，再读 `PairTwo.v` 的三个时刻。

<!-- entry guide-paths 8433 -->
- [`delta-iii-a.md`](delta-iii-a.md)：默认配置建模的限制与第一批扩展。先读第一、二节与第三节的清单，再读第四节的拒绝。代码先读 `implementations/models/nginx/NgxRefuse.v` 开头的说明与 `refuses`，再读 `implementations/models/joint/Refused.v`。

<!-- entry guide-paths 8434 -->
- [`delta-ii-c.md`](delta-ii-c.md)：nginx 接 nginx 的通信事实。先读第二节的接口与第九节的 IV 交接表。代码先读 `implementations/models/common/CommFacts.v`，再读 `implementations/models/joint/PairFacts.v` 的 `says`，然后读 `PairCause.v`、`PairStop.v` 开头的说明，最后读 `PairSD.v` 的两组规则。

<!-- entry guide-paths 8435 -->
- [`delta-iii-b.md`](delta-iii-b.md)：拒绝与错误响应。先读第二节的规则登记表与第六节的见证，再读第七节。代码先读 `implementations/models/nginx/NgxRefuse.v` 的 `refuses` 与 `implementations/models/nginx-proxy/NgxProxyWide.v` 的 `pwide`，再读 `implementations/models/joint/RefusedReads.v` 与 `BothRefuse.v` 开头的说明，最后读 `RefusedRun.v` 的 `Ready`、`Relayed`。

<!-- entry guide-paths 8436 -->
- [`delta-iii-c.md`](delta-iii-c.md)：分块的请求正文。先读第二节的两种字节与第三节的守恒，再读第五节的条件。代码先读 `implementations/models/nginx/NgxContent.v` 与 `implementations/models/nginx/NgxChunk.v` 开头的说明与 `chunk`，再读 `implementations/models/nginx/NgxBodies.v` 的 `content_conserved`，最后读 `implementations/models/joint/ChunkPass.v` 与 `ChunkRun.v`。

<!-- entry guide-paths 8437 -->
- [`delta-iii-c2.md`](delta-iii-c2.md)：分块正文执行域上的一般证明。先读第一节的执行域与第五节的三种字节，再读第七节的限定。代码先读 `implementations/models/joint/BodyPair.v` 与 `BodyAgree.v` 开头的说明，再读 `BodyFacts.v` 的 `says`、`BodyBytes.v`，最后读 `MixedRun.v`。

<!-- entry guide-paths 8438 -->
- [`delta-iv-b1.md`](delta-iv-b1.md)：源站提前响应时的组合安全。先读第一、三节，再读第四节的见证表。代码先读 `implementations/models/source/EarlyConn.v`，再读 `EarlySafe.v` 与 `EarlyExact.v` 的定理陈述，然后读 `NodeSource.v` 开头的机制说明。
- [`delta-iv-b2.md`](delta-iv-b2.md)：单连接归属与 SD 2.1 的关系。先读第一、三节，再读第五节的接口与第九节的剩余假设。代码先读 `implementations/models/attribution/ConnSide.v`，再读 `ConnSafe.v` 的定理陈述。
- [`delta-iv-b3.md`](delta-iv-b3.md)：实现要证明什么才能使用单连接定理，以及 nginx + nginx 的实例。先读第一节与第十节。代码先读 `implementations/models/attribution/ConnDuty.v` 与 `implementations/conn/NgxBook.v` 的定理陈述。
- [`delta-iv-b4.md`](delta-iv-b4.md)：nginx + nginx 的整链结论与上游连接结论怎样合到一个执行上。先读第一、二节。代码先读 `implementations/whole/OneRegister.v` 开头的说明与 `one_registers`。

<!-- entry guide-paths 8439 -->
- [`delta-iv-d.md`](delta-iv-d.md)：Tomcat 与 Node.js 的对照。先读 [`delta-iv-b1.md`](delta-iv-b1.md)，再读第二节的机制表与第三节。代码先读 `TomcatSource.v` 开头，再读 `TwoSources.v`。
- [`delta-iv-q1.md`](delta-iv-q1.md)：nginx、HAProxy 接 Node.js、Tomcat 时，提前响应会不会交错。先读第一节的条件与证据等级。代码先读 `implementations/models/source/NodeCause.v` 开头，再读 `implementations/conn/NodeNgx.v`。

<!-- entry theorems-lines 3625 -->

## 实现差分语义库 DELTA-I（DELTA01–DELTA10）

见 [`delta-i.md`](delta-i.md)。证明不依赖任何安全定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JointCorr.iv_there` | IV 的组合的每个可达状态，在两个独立模型的组合中都有对应的可达状态 | 例外：IV 的源站给出过长度达到 $2^{63}$ 的响应（`NgxCorr.Long`） |
| `JointCorr.iv_back` | 反向 | 源站只给出 IV 的响应；HAProxy 首次读取拿到客户端已发送的全部字节 |
| `JointCorr.same_view` | 对应的状态在四个方向上字节相同，读写事件、响应与请求的记录相同 | 状态对应 |
| `JointCorr.more_responses` | 源站有 IV 的 nginx 不给出的响应 | 具体响应 |
| `HapCorr.hap_there`、`HapCorr.hap_back` | HAProxy 的两个模型逐步相同 | 状态对应 |
| `NgxCorr.ngx_there`、`NgxCorr.ngx_back` | nginx 的两个模型逐步相同 | 后者限于 IV 的响应 |
| `RoleRun.haproxy_nginx`、`RoleRun.nginx_nginx` | 每一时刻，每个程序读到的都是对方所写的前面一部分 | 无另外条件；不表示双方对消息边界看法一致 |
| `NgxOrigin.origin_grows`、`HapFacts.hap_grows`、`NgxProxyFacts.px_grows` | 通信事实沿每一步只增加 | 任意状态 |
| `HapFacts.hap_paired`、`NgxProxyFacts.px_paired` | 转发给一个请求的响应，回答的是由它生成的上游请求 | 可达状态 |
| `NgxProxyFacts.px_wire`、`NgxProxyFacts.px_request` | nginx 代理每条上游连接上是依次相接的完整请求，每个由一个读完整的客户端请求生成 | 可达状态 |
| `NgxNormal.origin_normal`、`HapNormal.hap_normal`、`NgxProxyNormal.proxy_normal`、`RoleRun.normal_run` | 三个角色与 HAProxy 接 nginx 的正常通信 | 具体执行 |

<!-- entry theorems-lines 3626 -->

## 实现差分语义库 DELTA-II-A（DELTA11–DELTA20）

见 [`delta-ii-a.md`](delta-ii-a.md)。证明不使用 SD 2.0 的定义；一致性不在前提里。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ReqAgree.request_agree` | 源站读完的请求与代理写出的同序号请求，边界、方法、目标、版本、字段与正文相同 | 两侧的函数合同；`ReqAgree.Reach` |
| `ReqAgree.request_facts` | 同一结论的通信事实写法 | 同上 |
| `RespAgree.response_agree` | 代理读到的响应与源站给出的同序号响应，边界相同，都是同一个请求的最终响应 | 同上；`RespAgree.Expecting`；数的上限 |
| `RespAgree.response_head` | 代理读到的头部就是源站给出的头部 | 同上 |
| `RespAgree.response_facts` | 边界与归属的通信事实写法 | 同上 |
| `ReqMade.made_whole` | 代理生成的上游请求是严格文法下的一条完整消息 | `ReqMade.InDomain`；数的上限 |
| `NgxReadsAs.origin_place`、`NgxReadsAs.origin_holds` | 源站对任意一串合法请求读出的边界与内容 | 源站的函数合同；数的上限 |
| `RespHead.head_read`、`RespHead.frame_len` | nginx 源站的任意响应，由代理读出的头部与正文长度 | 源站的响应域 |
| `PairRun.exchange`、`PairRun.exchange_fits` | 一次完整通信，途中三个非静止时刻，都满足上面各定理的条件 | 具体执行 |

<!-- entry theorems-lines 3627 -->

## 实现差分语义库 DELTA-II-B（DELTA21–DELTA30）

见 [`delta-ii-b.md`](delta-ii-b.md)。执行域是 `ReuseAgree.Domain`，函数合同与 DELTA-II-A 相同。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxProxyLife.request_conserved`、`ReuseAgree.origin_conserved` | 读完整的每个请求恰好是完成、进行中、放弃之一 | 角色自己的可达状态 |
| `NgxProxyLife.attempt_conserved` | 每次上游尝试恰好是已答复、进行中、已丢弃之一；除最后一次外都已答复 | 代理的可达状态 |
| `NgxProxyLife.answered_once`、`NgxProxyLife.passed_once`、`NgxProxyLife.source_whole` | 一个请求至多一次尝试得到最终响应；每条最终响应转发一次；下游完整当且仅当上游读到结尾 | 同上 |
| `ReuseAgree.reuse_settled`、`ReuseAgree.settled_stays` | 同一连接上后面的事务出现时，前面的都已结算，并且两者分开；结算之后不再改变 | 执行域 |
| `ReuseAgree.reuse_moment`、`ReuseAgree.idle_quiet`、`ReuseAgree.done_clean` | 复用时、空闲时、用完一条响应时，连接上没有多余的字节 | 同上 |
| `ReuseAgree.stages`、`ReuseAgree.response_conserved` | 已生成、已写出、已到达、已读的位置依次不增；源站的每条响应都有去向 | 同上 |
| `PartRead.part_response`、`PartRead.part_request`、`PartRead.part_handed` | 读到一半的消息，已读部分就是对方那条消息的前面一部分 | 同上；第二条另要求源站没有拒绝请求，DELTA-III-A 去掉了它 |
| `PassOn.passed_on`、`PassOn.passed_same`、`PassOn.passed_apart` | 下游响应的完整因果链；归属不变；不同的请求不共用一条上游响应 | 同上 |
| `PassOn.own_made` | 代理自己的响应是完整的错误响应，没有上游来源 | 代理的可达状态 |
| `ReuseAgree.domain_front`、`ReuseAgree.domain_all` | 执行域对前缀封闭 | 无另外条件 |
| `PairTwo.two_exchanges`、`PairTwo.two_fit` | 同一条上游连接上 `HEAD` 之后接 `POST`，两者都完成，满足上面各定理的条件 | 具体执行 |

<!-- entry theorems-lines 3628 -->

## 实现差分语义库 DELTA-III-A（DELTA41–DELTA50）

见 [`delta-iii-a.md`](delta-iii-a.md)。函数合同与 DELTA-II-A 相同。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxRefuse.refused_split` | 源站带拒绝的执行，是原来的执行，或原来的执行加一个最后的响应与不再读入请求的尾部 | 源站的可达状态 |
| `NgxOrigin.unmodified_text` | 304 没有长度、正文与被清掉的字段，连接的决定不变 | 源站的响应域 |
| `Refused.old_is_wide`、`Refused.joint_split` | 联合执行的同一归结，两个方向 | 无另外条件 |
| `Refused.refused_at` | 拒绝之后：恰好多一个完整的最终响应，它的编号，它回答代理的哪个请求，以及之后的请求都不会读完 | `ReqAgree.Reach`；函数合同 |
| `NgxEnds.one_end`、`NgxEnds.completed_stays`、`NgxEnds.abandoned_stays` | 源站的每个请求恰好是已读完、已放弃、仍开放之一；前两种不再改变 | 任意状态；后两条沿每一步 |
| `NgxProxyOctets.octet_class`、`NgxProxyOctets.drop_only`、`Octets.none_dropped` | 代理从服务器收到的每个字节恰好是读作消息、丢弃、仍在缓冲区之一；只有一种步骤丢弃字节；nginx 接 nginx 的执行域内不丢弃 | 前两条对任意服务器；后一条用 `ReuseAgree.Domain` |
| `RoleEnds.settled_open`、`RoleEnds.next_closes`、`RoleEnds.closed_stays` | 代理结算后，联合事务已关闭或在源站仍开放；源站处理下一个请求时已关闭；关闭后不再改变 | 无另外条件 |
| `EarlyRun.early_answer` | 代理已结算而源站没有读完；之后既可以读完，也可以放弃 | 具体执行 |
| `PartAll.goes_iff`、`PartAll.part_every` | 部分读取的结论对域内每个状态成立，不要求源站没有拒绝 | `ReuseAgree.Domain`；函数合同 |
| `NgxRefuseNormal.refused_400`、`NgxRefuseNormal.refused_head`、`NgxRefuseNormal.refused_nine`、`NgxRefuseNormal.served_nine` | 四种错误响应与 HTTP/0.9 形式的见证 | 具体执行，单个角色 |

<!-- entry theorems-lines 3629 -->

## 实现差分语义库 DELTA-II-C（DELTA31–DELTA40）

见 [`delta-ii-c.md`](delta-ii-c.md)。执行域与函数合同与 DELTA-II-B 相同。没有安全结论。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Hist.run_hist`、`Hist.hist_run` | 可达状态恰好是某个历史的最后一个状态 | 无另外条件 |
| `Hist.since_some`、`Hist.since_one`、`Hist.since_same` | 出现过的事实有唯一的首次时刻，历史延长后不变 | 无另外条件 |
| `PairFacts.lasting_along`、`PairFacts.fact_kept` | 持久的事实一直成立；曾经成立的事实在更长的历史中仍然曾经成立 | 前者在执行域内 |
| `PairFacts.lined_up`、`PairFacts.octet_moments` | 上游连接上字节的五个位置依次不增；每个取用的字节，五个时刻依次不减 | 执行域 |
| `PairFacts.decided_right`、`PairFacts.decided_moment` | 定界决定与写方的边界相同，不晚于读完，不改变 | 执行域 |
| `PairFacts.away_split`、`PairFacts.in_msg_is` | 代理移走的上游字节恰好是取用与丢弃之一；取用只由消息的区间决定 | 任意状态 |
| `PairAll.put_there`、`PairAll.taken_there`、`PairAll.nothing_silent` | 生成的、源站取用的每个字节都属于一条消息；一步之后没有新事实，所列的通信状态分量就没有变化 | 依次为代理的可达状态、执行域、任意一步 |
| `PairAll.stop_seen`、`PairAll.stop_facts` | 源站中断请求之后，此前取用的字节仍是历史中的事实，属于代理的那条请求 | 执行域 |
| `PairOctets.none_lost`、`PairOctets.away_consumed` | 代理不丢弃响应的字节，移走的每个字节都属于某条响应 | 执行域 |
| `PairCause.gave_cause`、`PairCause.passed_cause`、`PairCause.all_caused` | 上游响应与下游响应的完整因果，含提前响应；没有遗漏 | 执行域 |
| `PairCause.cause_moments`、`PairCause.body_read` | 因果各环的时刻依次不减；转发的正文字节先已读到 | 同上 |
| `PairCause.answer_there`、`PairCause.gave_got`、`PairCause.passed_got` | 最终响应所回答的请求实例存在 | 同上 |
| `PairCause.start_one`、`PairCause.spans_apart`、`PairCause.request_fate` | 消息的身份固定，互不重叠；请求恰好处于三种状态之一 | 同上 |
| `PairStop.shut_for_ever`、`PairStop.broken_never_whole`、`PairStop.given_up_from` | 关闭之后不再写出；没有写完的消息不会被当作完整；下游截断的来源 | 同上 |
| `PairSD.facts_d_kept`、`PairSD.deeds_d_kept`、`PairSD.exchange_told` | 到 SD 2.0 的映射随历史延长保持；完整的交换在映射中每一环都在 | 前两条无另外条件 |
| `PairSDWit.two_told`、`PairSDWit.two_units` | 两个交换的映射结果 | 具体执行 |

<!-- entry theorems-lines 3630 -->

## 实现差分语义库 DELTA-III-B（DELTA51–DELTA60）

见 [`delta-iii-b.md`](delta-iii-b.md)。函数合同与 DELTA-II-A 相同。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `CallerBody.small_run`、`WireLen.request_any` | nginx 取过数据的块小于 $2^{59}$ 字节；nginx 接受的请求就是 HF 读出的请求，正文按长度或按分块读都可以 | 函数合同；没有总字节数的条件 |
| `RefusedReads.refused_agree` | 代理读到的响应与源站给出的同序号响应一致，也包括拒绝时的错误响应 | `ReqAgree.Reach`；函数合同 |
| `RefusedReads.refused_shape` | 源站从不因请求行的语法或版本拒绝代理的请求；错误响应按代理的方法定界，总有头部 | `ReuseAgree.Domain`；函数合同 |
| `RefusedRun.refused_history`、`RefusedRun.refused_run_agrees` | 源站拒绝代理写出的合法请求，代理读完错误响应并转发 | 具体执行 |
| `BothRefuse.wide_split` | 双方都可拒绝的执行，在上游连接上与代理没有拒绝的某个执行相同；或者客户端有过 HTTP/0.9 形式的请求 | 函数合同 |
| `BothRefuse.both_agree`、`BothRefuse.both_placed` | 响应的一致性与拒绝的定位在这个更大的集合上成立 | 同上；`ReqAgree.Reach` |
| `NgxProxyWide.wide_good`、`NgxProxyWide.wide_source` | 代理拒绝时，请求、上游尝试与响应来源的守恒继续成立 | 代理的可达状态 |
| `NgxProxyWide.refusal_local`、`NgxProxyWide.refused_tail` | 代理的拒绝恰好给出一个自己的响应，不接触服务器；之后不再读入请求 | 同上 |
| `NgxInst.one_state`、`NgxInst.next_state`、`NgxInst.response_started` | 请求实例的四种状态恰好一种成立；状态的先后；每个响应都属于已有的实例 | 前一条任意状态 |
| `NgxLook.refusal_looks`、`RefusedLook.open_look`、`RefusedLook.joint_look` | 拒绝那一步里解析器看到了哪里，以及它是代理哪个请求的哪一段 | 后一条在 `ReuseAgree.Domain` 内 |
| `RefusedLook.nine_ends`、`RefusedReads.origin_not_nine` | HTTP/0.9 形式的请求的终点；代理写出的请求不会被读成这种形式 | 前者无另外条件 |
| `NgxProxyVersions.proxy_refuses`、`NgxProxyVersions.proxy_nine`、`NgxProxyVersions.proxy_ten`、`NgxProxyVersions.proxy_ten_kept` | 代理的拒绝、HTTP/0.9 形式与 HTTP/1.0 的见证 | 具体执行，单个角色 |

<!-- entry theorems-lines 3631 -->

## 实现差分语义库 DELTA-III-C（DELTA61–DELTA70）

见 [`delta-iii-c.md`](delta-iii-c.md)。函数合同与 DELTA-II-A 相同。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ChunkPass.body_agree` | 源站读完的请求与代理写出的同序号请求，边界、方法、目标、版本、字段与正文相同；客户端可以用分块正文，双方都可以拒绝 | `ChunkPass.Sent`；代理与源站的函数合同；上游名不为空 |
| `ChunkPass.body_kept` | 源站读到的正文就是客户端那条消息的内容，没有 trailer | 同上；客户端的字节是一串消息，每条严格或在 `NgxPassed.Passable` 之内 |
| `ChunkPass.body_made`、`NgxProxyChunk.sent_content`、`NgxProxyChunk.sent_read` | 上游请求由已读完的客户端请求生成，正文是它的全部内容，长度字段正确 | 第一条为 `ChunkPass.Sent`、上游名不为空；后两条为代理的可达状态 |
| `NgxProxyChunk.unread_unsent` | 正文被拒绝或停在中途的请求，以后也不会有上游请求 | 代理的可达状态 |
| `NgxBodies.content_conserved`、`NgxBodies.absent_no_class`、`NgxBodies.not_come_no_class`、`NgxBodies.pending_behind`、`NgxBodies.one_way` | 已到达的内容恰好是已处理、等待、已丢弃之一；没有到达的位置与分块的编码不属于任何一类；同一请求只有一种取用方式 | 任一角色的可达状态 |
| `NgxBodies.completed_none_pending`、`NgxBodies.content_whole`、`NgxBodies.abandoned_stays_pending`、`NgxBodies.content_bounded` | 读完则没有等待；程序持有的就是全部内容；停止之后等待的内容不再被取用；内容不超过 1 MiB | 同上 |
| `NgxContent.content_at`、`NgxContent.reads_star`、`NgxContent.received_split` | 内容与它在连接上的位置；读取循环取到的恰好是越过的内容 | 只涉及字节 |
| `NgxWire.wire_end`、`NgxWire.grammar_end` | 逐字节解码的结束与内容，就是整段解析与文法的结束与内容 | nginx 的数的上限；后一条排除块中单独的 CR |
| `ChunkReads.places` | 角色读完的第 $n$ 个请求就是对端第 $n$ 条消息，边界与内容相同 | 对端的字节是合法请求串的前面一段；函数合同 |
| `NgxChunk.body_old`、`NgxProxyChunk.old_is_body`、`ChunkPass.old_pair_is_body` | 原来的执行都在新的执行中，状态相同 | 无另外条件 |
| `ChunkRun.chunk_exchange`、`ChunkRun.chunk_exchange_fits` | 分块进、定长出、应答返回的完整通信，满足上面各定理的条件 | 具体执行 |
| `ChunkRun.half_proxy`、`NgxChunkNormal.chunk_normal`、`NgxChunkNormal.chunk_partial`、`NgxChunkNormal.chunk_refused`、`NgxChunkNormal.chunk_discarded` | 中途放弃、读完、部分读取、拒绝、丢弃的见证 | 具体执行，单个角色 |

<!-- entry theorems-lines 3632 -->

## 实现差分语义库 DELTA-III-C2（DELTA71–DELTA80）

见 [`delta-iii-c2.md`](delta-iii-c2.md)。执行域是 `BodyPair.BodyDomain`；函数合同与 DELTA-II-A 相同。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `BodyAgree.old_domain_body`、`BodyAgree.both_is_body`、`OldPair.old_hist` | 状态不变：原来执行域的状态在新执行域中；双方都可以拒绝的联合执行，可达状态在新的联合执行中可达（不说它们满足新执行域的其他条件）；原来执行域的历史是新的联合执行的历史 | 第一条为函数合同；后两条无另外条件 |
| `BodyPair.sent_no_chunk`、`BodyPair.pair_inv` | 源站读不到分块的正文；它或者是原来的源站，或者以一次拒绝结束了连接 | 执行域 |
| `BodyAgree.body_gave`、`BodyAgree.body_response_agree`、`BodyAgree.body_request_agree` | 请求与响应两个方向的边界与归属一致 | 执行域 |
| `BodyAgree.body_settled`、`BodyAgree.body_settled_stays`、`BodyAgree.body_moment`、`BodyAgree.body_conserved` | 复用时之前的事务已结算且字节分开，以后不变；响应的守恒 | 执行域 |
| `BodyAgree.body_passed_on`、`BodyAgree.body_passed_apart`、`BodyAgree.body_own_made` | 写给客户端的响应的来源 | 执行域 |
| `BodyFacts.says_grows`、`BodyFacts.fact_moment`、`BodyFacts.octet_moments`、`BodyFacts.decided_right` | 事实的保持与首次时刻；字节的次序；读方持有的终点正确 | 执行域内的历史 |
| `BodyCause.gave_cause`、`BodyCause.passed_cause`、`BodyCause.cause_moments`、`BodyCause.request_fate` | 用通信事实陈述的因果链、它的时序与请求的结束状态 | 执行域内的状态或历史 |
| `BodyStop.shut_for_ever`、`BodyStop.broken_never_whole`、`BodyAll.nothing_silent`、`BodyAll.stop_facts` | 关闭与截断；没有遗漏的字节、请求与响应 | 同上 |
| `BodyBytes.message_taken`、`BodyBytes.body_all`、`BodyBytes.open_all` | 消息的字节全部被取用，没有丢弃；正文的每个位置在连接上都有字节，恰好是内容或编码之一 | 新的联合执行的可达状态；后两条另需函数合同 |
| `BodySD.facts_d_kept`、`BodySD.deeds_d_kept`、`BodySD.none_unsent`、`BodySD.exchange_told` | 到 SD 2.0 的映射随历史延长保持；没有来源不明的字节；完整的交换每一环都在 | 前两条无另外条件；后两条为执行域 |
| `MixedRun.mixed_run`、`MixedRun.mixed_fit`、`MixedRun.mixed_told`、`MixedRun.mixed_octets` | 同一连接上先分块、后定长的两个事务，以及上面各定理在其上的结论 | 具体执行 |

<!-- entry theorems-lines 3633 -->

## 实现差分语义库 DELTA-IV-B1（选题 B 第一阶段）

见 [`delta-iv-b1.md`](delta-iv-b1.md)。范围是一条上游连接；双方对消息边界的一致是假设。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `EarlySafe.right_once`、`EarlySafe.one_final` | 归属正确；一个请求至多一个最终响应 | 代理 `orderly`；源站 `begun`、`once` |
| `EarlySafe.right_late`、`EarlySafe.right_bare`、`EarlySafe.bare_runs` | 归属正确 | 代理 `orderly`、不在有正文的请求之后复用；源站 `begun`、`late` |
| `EarlyExact.reuse_wrong` | 与 `wrun` 组合时归属总是正确的代理，从不在有正文的请求之后复用；源站多给之后只关闭时也一样 | 代理 `orderly`、`eager` |
| `EarlyExact.exact_weak` | 与每个较弱源站的归属都正确，当且仅当与每个较弱源站的执行都遵守复用规则 | 代理 `orderly`、`eager` |
| `NodeSource.node_item`、`NodeSource.node_weak`、`NodeSource.node_quiet_once`、`NodeSource.node_closes` | Node.js 给出的每个响应单位属于哪一类；多给之后不再读 | Node.js 的机制（源码阅读）；`node_weak` 另需第一个请求及时，或监听器只关闭 |
| `NodeSource.node_right`、`NodeSource.node_quiet_right` | 与守序的代理组合，归属正确 | 前者另需复用规则与第一个请求及时 |
| `NodeSource.node_wrong`、`EarlyCases.first_run`、`EarlyCases.idle_run`、`EarlyCases.spare_run`、`EarlyCases.on_run`、`EarlyCases.good_run` | 归属错误与正确的可达执行 | 具体执行 |
| `EarlyCases.two_not_right`、`EarlyCases.two_not_settled`、`EarlyCases.two_not_unique` | 响应唯一、额外响应后的读取终止、归属正确，任何两个推不出第三个 | 代理 `orderly`，任意源站 |
| `EarlyStops.exact_halts`、`EarlyStops.exact_halts_both`、`EarlyStops.node_wrong_halts` | 关闭之后不再有事件时，充要性与错误归属的见证仍成立 | 同 `EarlyExact.exact_weak`；最后一条为具体执行 |

## 实现差分语义库 DELTA-IV-B2（选题 B 第二阶段）

见 [`delta-iv-b2.md`](delta-iv-b2.md)。范围是一条上游连接，代理 `orderly`；除注明外，两端可以各自切分消息。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LineCuts.line_exact`、`LineCuts.fit_is` | 一条线上，断言互不矛盾、没有消息失步、切分相合三者等价 | 读到的不多于写出的 |
| `ConnSide.conn_desync`、`ConnSide.conn_safe_is` | SD 2.1 在这条连接上的失步，分解为两个方向的消息失步、来源缺失、来源错误 | 任意可达执行 |
| `ConnSafe.attributed_right` | 来源正确等于 `right` 加上源站写出时已读到该请求 | 请求边界相合 |
| `ConnSafe.once_safe`、`ConnSafe.once_exact` | 失步当且仅当某个方向的消息失步 | 源站 `begun`、`once` |
| `ConnSafe.late_safe`、`ConnSafe.late_exact` | 没有失步；复用规则对这一类源站是准确的界线 | 源站 `begun`、`late`；两端读法逐段相同（`Same_words`，充分条件）；前一条另需复用规则，后一条另需 `eager` |
| `ConnSafe.single_exact`、`ConnSafe.single_once`、`ConnSafe.single_late` | 单连接上，失步当且仅当 `right` 不成立；两种保证各自足够 | `joint` 的执行，源站 `begun` |
| `ConnSafe.part_taken`、`ConnSafe.cut_not_whole` | 已取用的每个单位都有正确来源；被放弃的响应不当作完整 | 没有失步 |
| `ConnEngine.conn_lawful`、`ConnEngine.upstream_core`、`ConnEngine.upstream_source` | 可以作为 SD 2.1 中间方的上游连接；整体结论的分解与来源 | 客户端一侧满足 `TRLink.Lawful` |
| `ConnCases.right_not_sd`、`ConnCases.lines_not_enough` | `right` 不足以推出没有失步；较弱源站之下，消息边界相合也不足以推出 | 反例 |

## 实现差分语义库 DELTA-IV-B3（选题 B 第三阶段）

见 [`delta-iv-b3.md`](delta-iv-b3.md)。前五行不提任何实现；后五行是 nginx 接 nginx 的第一条上游连接，执行域是 `BodyPair.BodyDomain`，前提是函数合同、主机名不为空与 `Expecting`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `LineDuty.request_duties`、`LineDuty.response_duties` | 一个方向没有消息失步，等价于三项义务 | 读到的不多于写出的 |
| `LineDuty.request_starts`、`LineDuty.response_order` | 请求起点与响应顺序由终点的义务推出 | 前两项义务 |
| `WeakReads.reads_safe`、`WeakReads.heads_safe`、`WeakCases.heads_not_enough` | 较弱源站的两个充分条件；边界、头部终点与复用规则合起来不够 | 代理守序，源站 `begun`、`late` |
| `ConnBook.book_run`、`ConnBook.book_safe` | 逐步合规的执行，每个状态都有一份 `crun` 历史；切分相合时没有失步 | `Good` 与 `Move` |
| `ConnDuty.impl_conn`、`ConnDuty.impl_safe` | 由实现记录构成的连接与历史的连接相同，没有失步；用于中间方 | `Duties`；后一条另需共同历史与其余登记义务 |
| `NgxBook.nginx_book`、`NgxBook.nginx_same` | 每个可达状态都有历史；每一侧读到的是对方所写的前一段，标记相同 | 上述执行域与前提 |
| `NgxBook.nginx_conn_safe` | 这条连接没有 SD 2.1 失步，每个取用的八位组来源正确 | 同上 |
| `NgxBook.nginx_no_inter` | 这条连接上没有中间响应 | 同上 |
| `NgxReal.nginx_duties`、`NgxReal.nginx_real`、`NgxReal.nginx_source` | 满足全部义务；结论用 nginx 自己的来源记录陈述 | 同上 |
| `NgxBoth.nginx_both`、`NgxBoth.nginx_told` | IV-XV 的每个状态上新旧结论同时成立，旧的消息事实都在新的里 | IV-XV 上游连接定理的执行域 |

## 实现差分语义库 DELTA-III-D（客户端可以发送任意字节）

见 [`delta-iii-d.md`](delta-iii-d.md)。nginx 接 nginx 的第一条上游连接；前提是函数合同、可以写进字段行的非空主机名与 `Expecting`，对客户端没有要求。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxPassed.headers_passed`、`NgxPassed.text_read` | nginx 的头部解析只给出范围内的字段；范围内的文本若被接受，读回的就是写出的各部分 | 无；后一条是函数读法 |
| `WidePass.run_passed` | 任意执行中读完的每个请求都在转发范围内，包括没有版本的请求 | 函数合同，`HostOk` |
| `WidePass.wide_domain` | `BodyPair.BodyDomain` 等于可达的联合状态加分块长度条件 `ChunkSized` | 同上 |
| `NgxAnyClient.same_ends` | 源站读完的第 n 个请求就是代理写出的第 n 个请求，首尾位置相同 | 上述前提与 `ChunkSized` |
| `NgxAnyClient.any_client_safe` | 没有 SD 2.1 失步；用于请求 n 的响应内容来自源站对第 n 个请求的响应 | 同上 |
| `LooseRun.not_strict`、`LooseRun.loose_run`、`NgxAnyClient.loose_client_safe` | 存在这样的执行：请求不是任何严格请求，被原样转发，完整读入，没有失步 | 具体执行 |

## 实现差分语义库 DELTA-IV-B4（统一 nginx 实现证明）

见 [`delta-iv-b4.md`](delta-iv-b4.md)。执行域是 IV-XXIV 的 `FrontRun.front_hist` 与 `BDom`，前提是函数合同、主机名不为空与 `Expecting`。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `OneDomain.body_at` | 整链历史的每个时刻，两个 nginx 都在 `BodyPair.BodyDomain` 内 | 上述执行域与前提 |
| `PartLink.fits_near`、`PartLink.join_run`、`PartLink.join_quiet` | 上游连接的历史只要不超出整链的事实，就能与客户端连接合成一个 `TRLink.JRun`，没有登记层的失步 | `Within`，登记满足 `Rightly` |
| `OneConnUp.up_near`、`OneConnUp.up_same` | DELTA-IV-B3 的历史满足 `Within`，并与 nginx 自己的记录一致 | 上述执行域与前提 |
| `OneRegister.one_registers` | 一个执行上同时有 `JRun`、`Registers` 五项、没有 `Link_desync`、没有 `Real_desync` | 另需客户端连接满足 `Kept_down` |
| `OneRegister.one_real_source` | 客户端用于请求 i 的八位组，实际取自上游的内容都是为代理替请求 i 发出的请求生成的 | 同上 |
| `OneWit.passed_page_one` | 源站拒绝、代理转发错误页的执行满足全部条件，并且确有取自上游的八位组 | 见证 |

<!-- entry theorems-lines 3634 -->

## 实现差分语义库 DELTA-IV-D（选题 D）

见 [`delta-iv-d.md`](delta-iv-d.md)。范围与 DELTA-IV-B1 相同。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TomcatSource.tomcat_strong` | Tomcat 只答已开始读的请求，最终响应之后不再给出内容 | Tomcat 的机制（源码阅读）；对端任意 |
| `TomcatSource.tomcat_right`、`TomcatSource.tomcat_one` | 归属正确；一个请求至多一个最终响应 | 代理 `orderly` |
| `TwoSources.same_good`、`TwoSources.apart` | 两个源站共有的一段历史；只属于 Node.js 默认配置的一段历史 | 具体执行 |
| `TwoSources.cut_run` | 提前响应后关闭，下一个请求丢失而归属仍然正确 | 具体执行 |

## 实现差分语义库 DELTA-IV-Q1（真实代理接提前响应的源站）

见 [`delta-iv-q1.md`](delta-iv-q1.md)。范围与 DELTA-IV-B1 相同。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NodeCause.node_exact_in` | 全部联合执行的归属都正确，当且仅当不允许有请求在响应结束后剩余部分被拒绝或超时；不判定单次执行 | 代理 `orderly`，且允许在请求写完、响应用完之后复用；Node.js 的机制（源码阅读） |
| `LlhttpSent.head_whole`、`LlhttpSent.no_refusal` | 头部读完后，正文必定读完并停在末尾，没有哪一部分被拒绝 | 长度字段正确，没有 `Transfer-Encoding` 与 `Upgrade` |
| `NodeNgx.nginx_sized`、`NodeNgx.nginx_writes_sized` | nginx 代理模型写出的请求满足上一条 | 请求在 `ReqMade.InDomain` 内（DELTA-III-D：任意执行中读完的请求都在） |
| `NodeNgx.node_sized` | 于是只剩超时，仍是对执行集合的充要条件 | 同 `NodeCause.node_exact_in` |
| `NodeNgx.node_whole` | 其他写法的代理同样只剩超时 | 每个完整请求都能被 llhttp 接受 |

