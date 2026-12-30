<!-- 独立的实现差分语义库 DELTA：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-proved 1471 -->
- DELTA-I（独立的实现差分语义库）：nginx 1.31.10 源站与 HAProxy 3.5.0 代理各有一个不加载对端、不依赖安全判定的执行模型，nginx 代理有一个部分模型。前两者的组合与 IV 的组合有可达状态的双向受限对应，主要通信观察一致：IV 的每个可达状态都有对应（`JointCorr.iv_there`）；限于 IV 的响应域与初态时，反向也成立（`JointCorr.iv_back`），多出来的只有源站更宽的响应与首次读取的分段。同一个源站模型不加改动就能接在 nginx 代理后面（`RoleRun.nginx_nginx`）。都是函数模型上的结论。见 [`delta-i.md`](delta-i.md)。

<!-- entry results-proved 1472 -->
- DELTA-II-A（nginx 接 nginx 的消息对应）：两个独立的 nginx 角色模型只通过字节传输组合，在写明的执行域内，对任意可达的联合状态，双方对消息的理解一致。请求方向：源站读完的每个请求，与代理写出的同序号请求边界、方法、目标、字段与正文相同（`ReqAgree.request_agree`）；响应方向：代理读到的每个响应，与源站给出的同序号响应边界相同，都是同一个请求的最终响应（`RespAgree.response_agree`）。一致性是结论，不在前提里。`PairRun.exchange` 是一次完整通信的见证，途中有三个非静止时刻。都是函数模型上的结论，不是 SD 2.0 的安全结论。见 [`delta-ii-a.md`](delta-ii-a.md)。

<!-- entry results-proved 1473 -->
- DELTA-II-B（nginx 接 nginx 的连续事务）：在同一条上游连接上依次处理多个事务时，消息、连接与因果关系保持一致。代理与源站读完整的每个请求、每次上游尝试都恰好处于完成、进行中、放弃之一（`NgxProxyLife.request_conserved`、`NgxProxyLife.attempt_conserved`、`ReuseAgree.origin_conserved`）；连接被再次使用时，前一个事务已经结算，两者的字节分开，这是由执行推出的，不是复用的前提（`ReuseAgree.reuse_settled`）；写给客户端的响应可以追溯到上游响应、上游请求与它回答的客户端请求（`PassOn.passed_on`）。`PairTwo.two_exchanges` 是 `HEAD` 之后接 `POST` 的见证。都是函数模型上的结论，不是 SD 2.0 的安全结论。见 [`delta-ii-b.md`](delta-ii-b.md)。

<!-- entry results-proved 1474 -->
- DELTA-III-A（解除默认配置建模的人为限制，第一批）：nginx 源站模型加入 204、304、拒绝请求时的错误响应与 HTTP/0.9 形式的请求，代理模型改正了没有正文的响应之后的连接保持；nginx 接 nginx 的一致性定理在扩大的响应域上保持。带拒绝的任意联合执行，都是原来的执行到某一时刻，加源站的最后一个响应（`Refused.joint_split`、`Refused.refused_at`）。代理结算与源站读完请求是两件事（`EarlyRun.early_answer`、`NgxEnds.one_end`）；部分读取的结论不再需要源站没有拒绝这个前提（`PartAll.part_every`）。余下的限制逐项登记。都是函数模型上的结论，不是 SD 2.0 的安全结论。见 [`delta-iii-a.md`](delta-iii-a.md)。

<!-- entry results-proved 1475 -->
- DELTA-II-C（nginx 接 nginx 的通信事实）：对执行域内的每一次执行，从两个角色的状态直接读出字节、消息、定界决定、归属、转发与关闭的事实，每个事实有唯一的首次时刻，历史延长时保持（`Hist.run_hist`、`PairFacts.fact_kept`）。读方一旦作出定界决定就与写方一致（`PairFacts.decided_right`）；源站即使在请求正文没有读完时就给出响应，它回答的也是代理为那个客户端请求写出的请求（`PairCause.gave_cause`）；没有写完的消息在任何时刻都不会被当作完整（`PairStop.broken_never_whole`）；反过来，一步之后没有新事实，两侧的字节、消息、来源与连接这些通信状态分量就没有变化（`PairAll.nothing_silent`）。事实已映射到 SD 2.0，两个交换的见证非空（`PairSDWit.two_told`）。没有失步的证明不在其中，由 IV 完成。见 [`delta-ii-c.md`](delta-ii-c.md)。

<!-- entry roadmap-done 2071 -->
| 实现差分语义库 DELTA-I（DELTA01–DELTA10） | 完成，结果 B：三个角色独立加载，各有正常通信的见证；HAProxy 与 nginx 源站的组合同 IV 的模型有可达状态的双向受限对应；通信事实接口；R、D、E、G、U 差分清单与 IV-XII-A 中 D6–D8 的重审。nginx 代理余下的部分登记为 DELTA-O6 至 DELTA-O9 | `implementations/models/`、[`delta-i.md`](delta-i.md) |

<!-- entry roadmap-done 2072 -->
| 实现差分语义库 DELTA-II-A（DELTA11–DELTA20） | 完成，结果 A：nginx 接 nginx 的完整见证与非静止见证，请求与响应两个方向的一般一致性定理。余下的部分登记为 DELTA-O13 至 DELTA-O18；连接复用见 DELTA-II-B，SD 2.0 的映射见 DELTA-II-C | `implementations/models/joint/`、[`delta-ii-a.md`](delta-ii-a.md) |

<!-- entry roadmap-done 2073 -->
| 实现差分语义库 DELTA-II-B（DELTA21–DELTA30） | 完成，结果 A：同一条上游连接上两个事务的见证，生命周期守恒、事务隔离与下游因果三条一般定理，部分读取的对应，生命周期的源码审计。余下的部分登记为 DELTA-O19 至 DELTA-O23，其中 O23 已由 IV-XV 在限定域内关闭；SD 2.0 的映射见 DELTA-II-C | `implementations/models/`、[`delta-ii-b.md`](delta-ii-b.md) |

<!-- entry roadmap-done 2074 -->
| 实现差分语义库 DELTA-III-A（DELTA41–DELTA50） | 完成，结果 B：长期目标是固定软件的默认配置下的全部真实执行；32 项限制的审计与分类；O19、O20、O21 关闭；源站的拒绝、204、304 进入模型。余下的部分登记为 DELTA-O31 至 DELTA-O36，下一批 DELTA-III-B 处理拒绝、错误响应与客户端协议版本 | `implementations/models/`、[`delta-iii-a.md`](delta-iii-a.md) |

<!-- entry roadmap-done 2075 -->
| 实现差分语义库 DELTA-II-C（DELTA31–DELTA40） | 完成，结果 A：在已建模的角色与执行域内，通信事实接口、带时刻的联合历史、消息身份与因果、字节与定界的时刻、中止与关闭、状态中的消息与字节都有事实、到 SD 2.0 的映射与非空见证。下游的客户端与安全证明由 IV-XV 在限定域内完成（DELTA-O23） | `implementations/models/`、[`delta-ii-c.md`](delta-ii-c.md) |

<!-- entry limitations-scope 3501 -->
| 实现差分语义库 DELTA-I | 三个模型都是函数模型：nginx 的 upstream、proxy、keepalive 模块与两个程序的控制流程由人工审查源码写出，没有证明 C 程序的执行落在模型里。HAProxy 不含随到随转发、分块与以关闭定界的响应、多条上游连接；nginx 源站不含分块响应（204、304 与错误响应见 DELTA-III-A 一行）；nginx 代理不含分块的请求正文、101、缓存、多个上游服务器，nginx 接 nginx 的结论见 DELTA-II-A 一行。HAProxy 的桥接文件为几条引理加载五个关于 nginx 解析器的理论文件，模型与定理没有用到它们的定义（DELTA-O1）。与 IV 的对应只到可达状态，不是执行轨迹的对应（DELTA-O12）。这一阶段的通信事实不含时刻；nginx 接 nginx 的完整事实见 DELTA-II-C 一行，HAProxy 接 nginx 没有做。清单见 [`delta-i.md`](delta-i.md) 第七节 |

<!-- entry limitations-scope 3502 -->
| nginx 接 nginx 的消息对应（DELTA-II-A） | 只在函数模型上成立。客户端请求须能由严格的发送方写出（`ReqMade.InDomain`，DELTA-O14），以 `Content-Length` 定界或没有正文；响应限于源站模型的 `NgxOrigin.resp_ok`，不含分块与 1xx（DELTA-O16）；数的上限是前提（DELTA-O13）；只比较一条上游连接，跨连接的归属没有结论（DELTA-O15）；连续事务与写给客户端的响应见 DELTA-II-B 一行。不是安全结论，到 SD 2.0 的映射见 DELTA-II-C 一行。清单见 [`delta-ii-a.md`](delta-ii-a.md) 第七节 |

<!-- entry limitations-scope 3503 -->
| nginx 接 nginx 的连续事务（DELTA-II-B） | 执行域与 DELTA-II-A 相同，只在函数模型上成立。只有一条上游连接：重试后换到另一条连接的尝试，与源站的对应没有结论（DELTA-O22）。事务结算不表示源站已读完那个请求，两者的区分见 DELTA-III-A 一行；写出的响应是否到达客户端，本阶段没有模型，IV-XV 只在限定域内补上（DELTA-O23）。生命周期规则与源码的对照是人工审查。清单见 [`delta-ii-b.md`](delta-ii-b.md) 第九节 |

<!-- entry limitations-scope 3504 -->
| 默认配置的建模范围（DELTA-III-A） | 目标是覆盖默认配置下的全部真实执行，现在没有达到。没有完成的主要各项：分块的请求正文（DELTA-O33）、代理拒绝客户端与 HTTP/0.9 形式的客户端请求（DELTA-O34）、多条客户端连接与连接池（DELTA-O35）、任意字节的客户端（DELTA-O14）、多条上游连接（DELTA-O9）。源站拒绝代理的请求时，双方对错误响应有没有正文的判断一致没有证明，联合执行中也没有见证（DELTA-O32）。标为源码限制的各项只有阅读依据。清单见 [`delta-iii-a.md`](delta-iii-a.md) 第三节 |

<!-- entry limitations-scope 3505 -->
| nginx 接 nginx 的通信事实（DELTA-II-C） | 执行域与 DELTA-II-B 相同。上游连接的事实是双方的，下游连接只有代理一方：客户端写了哪几条消息、怎样读取响应在本阶段都没有模型，IV-XV 只在限定域内补上（DELTA-O23）。源站拒绝或中断请求的那一步里，解析器看过多远没有记录；源站拒绝之后的错误响应、HTTP/0.9 形式的请求没有接入事实（DELTA-O32、DELTA-O34）；第二条以后的上游连接没有源站一侧的事实（DELTA-O9、DELTA-O22）。关闭的原因不区分。101 与隧道在模型之外，所以“没有离开 HTTP”是模型范围，不是已证明的性质。映射到 SD 2.0 的事实是否满足它的核心，由 IV-XV 在限定域内证明。清单见 [`delta-ii-c.md`](delta-ii-c.md) 第八节与第十节的行为覆盖表 |

<!-- entry architecture-relations 7088 -->
| IV 的 HAProxy 与 nginx 组合执行 ↔ 两个独立角色模型的组合（DELTA-I） | 一般定理，可达状态的对应，两个方向；IV 到独立模型无条件，反向限于 IV 的响应域与初态 | `JointCorr.iv_there`、`JointCorr.iv_back`、`JointCorr.same_view`、`HapCorr.hap_there`、`HapCorr.hap_back`、`NgxCorr.ngx_there`、`NgxCorr.ngx_back` | 同 IV-X-E1 的函数模型；不用任何安全判定，见 [`delta-i.md`](delta-i.md) |

<!-- entry architecture-relations 7089 -->
| nginx 代理的上游事务 ↔ nginx 源站的请求与响应（DELTA-II-A） | 一般定理，任意可达的联合状态，两个方向；限于写明的执行域 | `ReqAgree.request_agree`、`ReqAgree.request_facts`、`RespAgree.response_agree`、`RespAgree.response_head`、`RespAgree.response_facts`；见证 `PairRun.exchange`、`PairRun.exchange_fits` | 两个独立角色模型；读方复用 IV 的 nginx 读取证明；不用任何安全判定，见 [`delta-ii-a.md`](delta-ii-a.md) |

<!-- entry architecture-relations 7090 -->
| nginx 代理的连续事务 ↔ nginx 源站的连续事务，以及客户端看到的响应（DELTA-II-B） | 一般定理，任意可达的联合状态；执行域对前缀封闭 | `ReuseAgree.reuse_settled`、`ReuseAgree.reuse_moment`、`ReuseAgree.idle_quiet`、`ReuseAgree.domain_all`、`PartRead.part_response`、`PartRead.part_request`、`PassOn.passed_on`；见证 `PairTwo.two_exchanges`、`PairTwo.two_fit` | 建立在 DELTA-II-A 的两条定理之上；生命周期守恒只用角色自己的执行，见 [`delta-ii-b.md`](delta-ii-b.md) |

<!-- entry architecture-relations 7091 -->
| 带拒绝的 nginx 接 nginx 执行 ↔ 原来的执行（DELTA-III-A） | 一般定理，两个方向：原来的执行都在其中；其余的归结到原来的执行加一个最后的响应 | `Refused.old_is_wide`、`Refused.joint_split`、`Refused.refused_at`、`RoleEnds.closed_stays`、`RoleEnds.reuse_ends`、`PartAll.part_every`；见证 `EarlyRun.early_answer`、`NgxRefuseNormal.refused_400` | 建立在 DELTA-II-B 的执行域之上，见 [`delta-iii-a.md`](delta-iii-a.md) |

<!-- entry architecture-relations 7092 -->
| nginx 接 nginx 的联合执行 ↔ SD 2.0 的事实与行为（DELTA-II-C） | 事实提取与映射；任意历史，随历史延长保持；没有安全结论 | `Hist.run_hist`、`PairFacts.lined_up`、`PairFacts.decided_right`、`PairCause.passed_cause`、`PairCause.cause_moments`、`PairStop.shut_for_ever`、`PairSD.facts_d_kept`、`PairSD.exchange_told`；见证 `PairSDWit.two_told` | 只有 `PairSD` 与 `PairSDWit` 引用 SD 2.0；核心与没有失步由 IV 证明，见 [`delta-ii-c.md`](delta-ii-c.md) |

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

<!-- entry theorems-lines 3625 -->

## 实现差分语义库 DELTA-I（DELTA01–DELTA10）

见 [`delta-i.md`](delta-i.md)。证明不依赖任何安全定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JointCorr.iv_there` | IV 的组合的每个可达状态，在两个独立模型的组合中都有对应的可达状态 | 无另外条件 |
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
